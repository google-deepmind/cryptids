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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB.SolutionPart0

/-!
# Exact 28-State, 46-Edge `G_bounce` Crossing-Sequence Bridge (`GBounceBridge`)

Formalizes the exact 28-state, 46-edge letter-to-letter crossing-sequence transducer `G_bounce`
(`GBState`, `GBStep`, `GBRun`, `GBounceRel`) directly against raw `tm31`, plus the 13 odd-length
`TERM` crossing states (`EMPTY`/`HALT`) and the 16-state determinized totality DFA proving that
every canonical bitstring `w ∈ {0,1}^* 1` either transitions via `G_bounce` or reaches `EmpR`/halts.

Main exported hook:
```lean
theorem bounce_terminates_of_gbounce_wf
    (hwf : WellFounded (fun w' w => GBounceRel w w')) :
    ∀ Z : List ℕ, EmpRReachableGB (enc31 ⟨.mAL, [], Z⟩)
```
Zero `sorry`, zero fuel, zero `stepSeg31`, zero `CallFTBridge`, zero `fin_cases`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB

/-! ## 1. Reachability, Tape Encodings, and Atomic 1-Step `tm31` Lemmas -/

/-- Reachability from `cfg` to either an `Empty-R` segmented configuration (`Z = []`)
or a halting raw `tm31` configuration. -/
def EmpRReachableGB (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ m P, ReachesStar tm31 cfg (enc31 ⟨m, P, []⟩)) ∨
  (∃ cfg', ReachesStar tm31 cfg cfg' ∧ step tm31 cfg' = none)

private theorem empR_of_empty (m : Mode31) (P : List PElem31) :
    EmpRReachableGB (enc31 ⟨m, P, []⟩) :=
  Or.inl ⟨m, P, ReachesStar.refl tm31 _⟩

private theorem empR_of_reachesStar {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : ReachesStar tm31 c1 c2) (hr : EmpRReachableGB c2) : EmpRReachableGB c1 := by
  rcases hr with ⟨m, P, h2⟩ | ⟨cf, h2, hnone⟩
  · exact Or.inl ⟨m, P, ReachesStar.trans h h2⟩
  · exact Or.inr ⟨cf, ReachesStar.trans h h2, hnone⟩

private theorem empR_of_reachesPlus {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : ReachesPlus tm31 c1 c2) (hr : EmpRReachableGB c2) : EmpRReachableGB c1 :=
  empR_of_reachesStar (ReachesPlus.to_star h) hr

/-- Pure term-mode case split on `Fin 2` (no `fin_cases`). -/
private theorem fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ b : Fin 2, P b
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Head entering the first cell of `R` from the left (moving right in state `q`). -/
def mkCfgR (q : Fin 6) (L R : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨R.head, L, R.tail⟩⟩

/-- Head entering the first cell of `L` from the right (moving left in state `r`). -/
def mkCfgL (r : Fin 6) (L R : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some r, ⟨L.head, L.tail, R⟩⟩

private theorem empR_of_halt_41 (L R : ListBlank (Fin 2)) :
    EmpRReachableGB (mkCfgR 4 L (ListBlank.cons 1 R)) :=
  Or.inr ⟨mkCfgR 4 L (ListBlank.cons 1 R), ReachesStar.refl tm31 _, by
    simp [mkCfgR, step, tm31]⟩

private theorem step_to_reachesPlus {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : step tm31 c1 = some c2) : ReachesPlus tm31 c1 c2 :=
  ⟨1, by simpa [multiStep] using h⟩

private theorem tm31_r_0_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 0 L (ListBlank.cons 0 R))
      (mkCfgR 1 (ListBlank.cons 1 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_l_0_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 0 L (ListBlank.cons 1 R))
      (mkCfgL 3 L (ListBlank.cons 0 R)) := by
  apply step_to_reachesPlus
  simp [mkCfgR, mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_r_1_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 1 L (ListBlank.cons 0 R))
      (mkCfgR 2 (ListBlank.cons 1 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_r_1_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 1 L (ListBlank.cons 1 R))
      (mkCfgR 5 (ListBlank.cons 0 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_l_2_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 2 L (ListBlank.cons 0 R))
      (mkCfgL 0 L (ListBlank.cons 1 R)) := by
  apply step_to_reachesPlus
  simp [mkCfgR, mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_r_2_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 2 L (ListBlank.cons 1 R))
      (mkCfgR 5 (ListBlank.cons 1 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_l_3_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 3 L (ListBlank.cons 0 R))
      (mkCfgL 0 L (ListBlank.cons 0 R)) := by
  apply step_to_reachesPlus
  simp [mkCfgR, mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_r_3_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 3 L (ListBlank.cons 1 R))
      (mkCfgR 4 (ListBlank.cons 0 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_l_4_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 4 L (ListBlank.cons 0 R))
      (mkCfgL 3 L (ListBlank.cons 1 R)) := by
  apply step_to_reachesPlus
  simp [mkCfgR, mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_r_5_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 5 L (ListBlank.cons 0 R))
      (mkCfgR 0 (ListBlank.cons 0 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31_r_5_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgR 5 L (ListBlank.cons 1 R))
      (mkCfgR 3 (ListBlank.cons 0 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31L_r_0_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgL 0 (ListBlank.cons 0 L) R)
      (mkCfgR 1 (ListBlank.cons 1 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31L_l_0_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgL 0 (ListBlank.cons 1 L) R)
      (mkCfgL 3 L (ListBlank.cons 0 R)) := by
  apply step_to_reachesPlus
  simp [mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31L_l_3_0 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgL 3 (ListBlank.cons 0 L) R)
      (mkCfgL 0 L (ListBlank.cons 0 R)) := by
  apply step_to_reachesPlus
  simp [mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]
private theorem tm31L_r_3_1 (L R : ListBlank (Fin 2)) :
    ReachesPlus tm31 (mkCfgL 3 (ListBlank.cons 1 L) R)
      (mkCfgR 4 (ListBlank.cons 0 L) R) := by
  apply step_to_reachesPlus
  simp [mkCfgR, mkCfgL, step, tm31, Turing.Tape.move, Turing.Tape.write]

/-! ## 2. Bitlist Tape Encoding (`pushBits`, `encBits`, `stripZeros`) -/

def pushBits : List (Fin 2) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], R => R
  | b :: bs, R => ListBlank.cons b (pushBits bs R)

theorem pushBits_append (u v : List (Fin 2)) (R : ListBlank (Fin 2)) :
    pushBits (u ++ v) R = pushBits u (pushBits v R) := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [pushBits, ih]

def encBits : List ℕ → List (Fin 2)
  | [] => []
  | k :: Zs => List.replicate k 0 ++ (1 :: encBits Zs)

private theorem pushBits_replicate_zero (k : ℕ) (R : ListBlank (Fin 2)) :
    pushBits (List.replicate k 0 ++ [1]) R = pushZerosOne k R := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pushBits, pushZerosOne, ih]

theorem pushBits_encBits (Z : List ℕ) : pushBits (encBits Z) default = encZ31 Z := by
  induction Z with
  | nil => rfl
  | cons k Zs ih =>
    have h1 : List.replicate k 0 ++ (1 :: encBits Zs) = (List.replicate k 0 ++ [1]) ++ encBits Zs := by
      simp [List.append_assoc]
    rw [encBits, h1, pushBits_append, ih, pushBits_replicate_zero]
    rfl

theorem encBits_ends_one (Z : List ℕ) (hZ : Z ≠ []) : ∃ p, encBits Z = p ++ [1] := by
  induction Z with
  | nil => exact absurd rfl hZ
  | cons k Zs ih =>
    cases Zs with
    | nil => exact ⟨List.replicate k 0, by simp [encBits]⟩
    | cons k2 Zs2 =>
      rcases ih (by simp) with ⟨p, hp⟩
      exact ⟨List.replicate k 0 ++ (1 :: p), by
        rw [encBits, hp]
        simp [List.append_assoc]⟩

def stripZeros : List (Fin 2) → List (Fin 2)
  | [] => []
  | b :: bs =>
    match b, stripZeros bs with
    | 0, [] => []
    | b, rest => b :: rest

theorem pushBits_stripZeros (w : List (Fin 2)) :
    pushBits (stripZeros w) default = pushBits w default := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    refine @fin2_elim (fun b => pushBits (stripZeros (b :: bs)) default = pushBits (b :: bs) default) ?_ ?_ b
    · simp only [stripZeros]
      cases h : stripZeros bs with
      | nil =>
        rw [h] at ih
        simp only [pushBits] at ih ⊢
        rw [← ih]
        exact BusyBeaver.zero_cons_default.symm
      | cons c cs =>
        rw [h] at ih
        simp only [pushBits] at ih ⊢
        rw [ih]
    · simp only [stripZeros]
      cases h : stripZeros bs with
      | nil =>
        rw [h] at ih
        simp only [pushBits] at ih ⊢
        exact congrArg (ListBlank.cons 1) ih
      | cons c cs =>
        rw [h] at ih
        simp only [pushBits] at ih ⊢
        exact congrArg (ListBlank.cons 1) ih

theorem stripZeros_ne_nil_ends_one (w : List (Fin 2)) (h : stripZeros w ≠ []) :
    ∃ p, stripZeros w = p ++ [1] := by
  induction w with
  | nil => exact absurd rfl h
  | cons b bs ih =>
    revert h
    refine @fin2_elim (fun b => stripZeros (b :: bs) ≠ [] → ∃ p, stripZeros (b :: bs) = p ++ [1]) ?_ ?_ b
    · intro h
      simp only [stripZeros] at h ⊢
      cases hs : stripZeros bs with
      | nil => rw [hs] at h; exact absurd rfl h
      | cons c cs =>
        rw [hs] at ih
        rcases ih (by simp) with ⟨p, hp⟩
        exact ⟨0 :: p, by change 0 :: c :: cs = 0 :: (p ++ [1]); rw [hp]⟩
    · intro _
      simp only [stripZeros]
      cases hs : stripZeros bs with
      | nil => exact ⟨[], rfl⟩
      | cons c cs =>
        rw [hs] at ih
        rcases ih (by simp) with ⟨p, hp⟩
        exact ⟨1 :: p, by rw [hp]; rfl⟩

/-! ## 3. Left-Tape Invariant `LValid*` and Crossing-Sequence Semantics (`RightRound`, `RightTerm`) -/

private def LValid0 (L : ListBlank (Fin 2)) : Prop := ∃ d P, L = pushOnes d (encP31 P)
private def LValid1 (L : ListBlank (Fin 2)) : Prop := ∃ d P, L = ListBlank.cons 0 (pushOnes d (encP31 P))
private def LValid2 (L : ListBlank (Fin 2)) : Prop := ∃ d P, L = ListBlank.cons 0 (ListBlank.cons 0 (pushOnes d (encP31 P)))
private def LValid01 (L : ListBlank (Fin 2)) : Prop := LValid0 L ∨ LValid1 L
private def LValid12 (L : ListBlank (Fin 2)) : Prop := LValid1 L ∨ LValid2 L
private def LValidAny (_ : ListBlank (Fin 2)) : Prop := True

private theorem lvalid12_to_encP31 {L : ListBlank (Fin 2)} (h : LValid12 L) : ∃ P, L = encP31 P := by
  rcases h with ⟨d, P, rfl⟩ | ⟨d, P, rfl⟩
  · exact ⟨(false, d) :: P, rfl⟩
  · exact ⟨(true, d) :: P, rfl⟩

private theorem lvalid_LValid0_to_LValid0_1 {L} (h : LValid0 L) : LValid0 (ListBlank.cons 1 L) := by
  rcases h with ⟨d, P, rfl⟩; exact ⟨d + 1, P, rfl⟩

private theorem lvalid_LValid0_to_LValid01_0 {L} (h : LValid0 L) : LValid01 (ListBlank.cons 0 L) := by
  rcases h with ⟨d, P, rfl⟩; exact Or.inr ⟨d, P, rfl⟩

private theorem lvalid_LValid0_to_LValid12_0 {L} (h : LValid0 L) : LValid12 (ListBlank.cons 0 L) := by
  rcases h with ⟨d, P, rfl⟩; exact Or.inl ⟨d, P, rfl⟩

private theorem lvalid_LValid01_to_LValid0_1 {L} (h : LValid01 L) : LValid0 (ListBlank.cons 1 L) := by
  rcases h with ⟨d, P, rfl⟩ | ⟨d, P, rfl⟩
  · exact ⟨d + 1, P, rfl⟩
  · exact ⟨0, (false, d) :: P, rfl⟩

private theorem lvalid_LValid01_to_LValid12_0 {L} (h : LValid01 L) : LValid12 (ListBlank.cons 0 L) := by
  rcases h with ⟨d, P, rfl⟩ | ⟨d, P, rfl⟩
  · exact Or.inl ⟨d, P, rfl⟩
  · exact Or.inr ⟨d, P, rfl⟩

private theorem lvalid_LValid12_to_LValid0_1 {L} (h : LValid12 L) : LValid0 (ListBlank.cons 1 L) := by
  rcases h with ⟨d, P, rfl⟩ | ⟨d, P, rfl⟩
  · exact ⟨0, (false, d) :: P, rfl⟩
  · exact ⟨0, (true, d) :: P, rfl⟩

private theorem lvalid_LValid12_to_LValidAny_0 {L} (_ : LValid12 L) : LValidAny (ListBlank.cons 0 L) := trivial

private theorem lvalid_LValid0_to_LValid01_1 {L} (h : LValid0 L) : LValid01 (ListBlank.cons 1 L) :=
  Or.inl (lvalid_LValid0_to_LValid0_1 h)

private def RightRound : List (Fin 6 × Fin 6) → ListBlank (Fin 2) → ListBlank (Fin 2) → Prop
  | [], R0, Rfin => R0 = Rfin
  | (q, r) :: rest, R0, Rfin =>
    ∃ R1, (∀ L, ReachesPlus tm31 (mkCfgR q L R0) (mkCfgL r L R1)) ∧ RightRound rest R1 Rfin

private def RightTerm : List (Fin 6 × Fin 6) → Fin 6 → (ListBlank (Fin 2) → Prop) → ListBlank (Fin 2) → Prop
  | [], qLast, PL, R0 => ∀ L, PL L → EmpRReachableGB (mkCfgR qLast L R0)
  | (q, r) :: rest, qLast, PL, R0 =>
    ∃ R1, (∀ L, ReachesPlus tm31 (mkCfgR q L R0) (mkCfgL r L R1)) ∧ RightTerm rest qLast PL R1

/-! ## 4. Public 28-State, 46-Edge `G_bounce` Transducer Definition -/

inductive GBState where
  | s0  -- EMPTY
  | s1  -- >A<D
  | s2  -- >B<A
  | s3  -- >C<A
  | s4  -- >F<A
  | s5  -- >F<D
  | s6  -- >A<A>B<A
  | s7  -- >A<D>C<A
  | s8  -- >C<A>F<A
  | s9  -- >C<D>E<D
  | s10  -- >D<A>B<A
  | s11  -- >E<D>C<A
  | s12  -- >F<D>E<D
  | s13  -- >A<A>B<D>E<D
  | s14  -- >B<D>E<D>C<A
  | s15  -- >C<A>F<D>E<D
  | s16  -- >D<A>B<D>E<D
  | s17  -- >E<D>C<A>F<A
  | s18  -- >E<D>C<D>E<D
  | s19  -- >F<A>B<A>F<A
  | s20  -- >F<A>B<D>E<D
  | s21  -- >F<D>E<D>A<D
  | s22  -- >B<D>E<D>C<A>F<A
  | s23  -- >B<D>E<D>C<D>E<D
  | s24  -- >C<A>F<D>E<D>A<D
  | s25  -- >D<A>B<D>E<D>C<A
  | s26  -- >A<A>B<D>E<D>C<D>E<D>A<D
  | s27  -- >D<A>B<D>E<D>C<D>E<D>A<D
  deriving DecidableEq

def gbStart : GBState → Option (List (Fin 2))
  | .s2 => some [0, 0]
  | .s22 => some [0, 0, 0, 1]
  | .s23 => some [0, 0, 0]
  | _ => none

inductive GBStep : GBState → Fin 2 → Fin 2 → GBState → Prop where
  | e0 : GBStep .s0 0 0 .s0  -- EMPTY -(0/0)-> EMPTY
  | e1 : GBStep .s0 1 1 .s0  -- EMPTY -(1/1)-> EMPTY
  | e2 : GBStep .s1 0 0 .s2  -- >A<D -(0/0)-> >B<A
  | e3 : GBStep .s1 1 0 .s0  -- >A<D -(1/0)-> EMPTY
  | e4 : GBStep .s2 0 0 .s9  -- >B<A -(0/0)-> >C<D>E<D
  | e5 : GBStep .s2 1 0 .s5  -- >B<A -(1/0)-> >F<D
  | e6 : GBStep .s2 1 0 .s20  -- >B<A -(1/0)-> >F<A>B<D>E<D
  | e7 : GBStep .s3 0 1 .s0  -- >C<A -(0/1)-> EMPTY
  | e8 : GBStep .s3 1 0 .s12  -- >C<A -(1/0)-> >F<D>E<D
  | e9 : GBStep .s4 0 0 .s1  -- >F<A -(0/0)-> >A<D
  | e10 : GBStep .s4 0 0 .s13  -- >F<A -(0/0)-> >A<A>B<D>E<D
  | e11 : GBStep .s4 1 0 .s16  -- >F<A -(1/0)-> >D<A>B<D>E<D
  | e12 : GBStep .s5 0 0 .s6  -- >F<D -(0/0)-> >A<A>B<A
  | e13 : GBStep .s5 1 0 .s10  -- >F<D -(1/0)-> >D<A>B<A
  | e14 : GBStep .s6 0 0 .s23  -- >A<A>B<A -(0/0)-> >B<D>E<D>C<D>E<D
  | e15 : GBStep .s7 0 1 .s2  -- >A<D>C<A -(0/1)-> >B<A
  | e16 : GBStep .s7 1 1 .s0  -- >A<D>C<A -(1/1)-> EMPTY
  | e17 : GBStep .s8 0 0 .s16  -- >C<A>F<A -(0/0)-> >D<A>B<D>E<D
  | e18 : GBStep .s8 1 0 .s21  -- >C<A>F<A -(1/0)-> >F<D>E<D>A<D
  | e19 : GBStep .s9 1 1 .s4  -- >C<D>E<D -(1/1)-> >F<A
  | e20 : GBStep .s10 0 0 .s9  -- >D<A>B<A -(0/0)-> >C<D>E<D
  | e21 : GBStep .s10 1 0 .s18  -- >D<A>B<A -(1/0)-> >E<D>C<D>E<D
  | e22 : GBStep .s11 0 0 .s12  -- >E<D>C<A -(0/0)-> >F<D>E<D
  | e23 : GBStep .s12 0 1 .s6  -- >F<D>E<D -(0/1)-> >A<A>B<A
  | e24 : GBStep .s12 1 1 .s10  -- >F<D>E<D -(1/1)-> >D<A>B<A
  | e25 : GBStep .s13 0 1 .s14  -- >A<A>B<D>E<D -(0/1)-> >B<D>E<D>C<A
  | e26 : GBStep .s14 0 0 .s15  -- >B<D>E<D>C<A -(0/0)-> >C<A>F<D>E<D
  | e27 : GBStep .s15 0 1 .s10  -- >C<A>F<D>E<D -(0/1)-> >D<A>B<A
  | e28 : GBStep .s16 0 1 .s3  -- >D<A>B<D>E<D -(0/1)-> >C<A
  | e29 : GBStep .s16 1 1 .s11  -- >D<A>B<D>E<D -(1/1)-> >E<D>C<A
  | e30 : GBStep .s17 0 0 .s21  -- >E<D>C<A>F<A -(0/0)-> >F<D>E<D>A<D
  | e31 : GBStep .s18 0 1 .s4  -- >E<D>C<D>E<D -(0/1)-> >F<A
  | e32 : GBStep .s19 0 0 .s26  -- >F<A>B<A>F<A -(0/0)-> >A<A>B<D>E<D>C<D>E<D>A<D
  | e33 : GBStep .s19 1 0 .s27  -- >F<A>B<A>F<A -(1/0)-> >D<A>B<D>E<D>C<D>E<D>A<D
  | e34 : GBStep .s20 0 1 .s7  -- >F<A>B<D>E<D -(0/1)-> >A<D>C<A
  | e35 : GBStep .s20 1 1 .s25  -- >F<A>B<D>E<D -(1/1)-> >D<A>B<D>E<D>C<A
  | e36 : GBStep .s21 0 0 .s6  -- >F<D>E<D>A<D -(0/0)-> >A<A>B<A
  | e37 : GBStep .s21 1 0 .s10  -- >F<D>E<D>A<D -(1/0)-> >D<A>B<A
  | e38 : GBStep .s22 0 0 .s24  -- >B<D>E<D>C<A>F<A -(0/0)-> >C<A>F<D>E<D>A<D
  | e39 : GBStep .s23 0 1 .s8  -- >B<D>E<D>C<D>E<D -(0/1)-> >C<A>F<A
  | e40 : GBStep .s23 1 1 .s19  -- >B<D>E<D>C<D>E<D -(1/1)-> >F<A>B<A>F<A
  | e41 : GBStep .s24 0 0 .s10  -- >C<A>F<D>E<D>A<D -(0/0)-> >D<A>B<A
  | e42 : GBStep .s25 0 0 .s15  -- >D<A>B<D>E<D>C<A -(0/0)-> >C<A>F<D>E<D
  | e43 : GBStep .s26 0 0 .s22  -- >A<A>B<D>E<D>C<D>E<D>A<D -(0/0)-> >B<D>E<D>C<A>F<A
  | e44 : GBStep .s27 0 0 .s8  -- >D<A>B<D>E<D>C<D>E<D>A<D -(0/0)-> >C<A>F<A
  | e45 : GBStep .s27 1 0 .s17  -- >D<A>B<D>E<D>C<D>E<D>A<D -(1/0)-> >E<D>C<A>F<A

inductive GBRun : GBState → List (Fin 2) → List (Fin 2) → GBState → Prop where
  | nil (st : GBState) : GBRun st [] [] st
  | cons {st1 st2 st3 : GBState} {ib ob : Fin 2} {ws os : List (Fin 2)} :
      GBStep st1 ib ob st2 → GBRun st2 ws os st3 → GBRun st1 (ib :: ws) (ob :: os) st3

/-- Exact 1-step relation of the 28-state, 46-edge `G_bounce` transducer on `{0,1}^* 1`. -/
def GBounceRel (w w' : List (Fin 2)) : Prop :=
  ∃ st0 pref out, gbStart st0 = some pref ∧ GBRun st0 w out .s0 ∧
    w' = stripZeros (pref ++ out) ∧ w' ≠ []

/-! ## 5. 46 1-Cell Soundness Lemmas for `G_bounce` -/

private def gbRounds : GBState → List (Fin 6 × Fin 6)
  | .s0 => []
  | .s1 => [(0, 3)]
  | .s2 => [(1, 0)]
  | .s3 => [(2, 0)]
  | .s4 => [(5, 0)]
  | .s5 => [(5, 3)]
  | .s6 => [(0, 0), (1, 0)]
  | .s7 => [(0, 3), (2, 0)]
  | .s8 => [(2, 0), (5, 0)]
  | .s9 => [(2, 3), (4, 3)]
  | .s10 => [(3, 0), (1, 0)]
  | .s11 => [(4, 3), (2, 0)]
  | .s12 => [(5, 3), (4, 3)]
  | .s13 => [(0, 0), (1, 3), (4, 3)]
  | .s14 => [(1, 3), (4, 3), (2, 0)]
  | .s15 => [(2, 0), (5, 3), (4, 3)]
  | .s16 => [(3, 0), (1, 3), (4, 3)]
  | .s17 => [(4, 3), (2, 0), (5, 0)]
  | .s18 => [(4, 3), (2, 3), (4, 3)]
  | .s19 => [(5, 0), (1, 0), (5, 0)]
  | .s20 => [(5, 0), (1, 3), (4, 3)]
  | .s21 => [(5, 3), (4, 3), (0, 3)]
  | .s22 => [(1, 3), (4, 3), (2, 0), (5, 0)]
  | .s23 => [(1, 3), (4, 3), (2, 3), (4, 3)]
  | .s24 => [(2, 0), (5, 3), (4, 3), (0, 3)]
  | .s25 => [(3, 0), (1, 3), (4, 3), (2, 0)]
  | .s26 => [(0, 0), (1, 3), (4, 3), (2, 3), (4, 3), (0, 3)]
  | .s27 => [(3, 0), (1, 3), (4, 3), (2, 3), (4, 3), (0, 3)]

private theorem gb_edge_0 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s0) R0 Rfin →
    RightRound (gbRounds .s0) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  intro hR; subst hR
  rfl

private theorem gb_edge_1 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s0) R0 Rfin →
    RightRound (gbRounds .s0) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  intro hR; subst hR
  rfl

private theorem gb_edge_2 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s2) R0 Rfin →
    RightRound (gbRounds .s1) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_0_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), rfl⟩

private theorem gb_edge_3 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s0) R0 Rfin →
    RightRound (gbRounds .s1) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  intro hR; subst hR
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_0_1 L R0, rfl⟩

private theorem gb_edge_4 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s9) R0 Rfin →
    RightRound (gbRounds .s2) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), rfl⟩

private theorem gb_edge_5 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s5) R0 Rfin →
    RightRound (gbRounds .s2) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), rfl⟩

private theorem gb_edge_6 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s20) R0 Rfin →
    RightRound (gbRounds .s2) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩

private theorem gb_edge_7 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s0) R0 Rfin →
    RightRound (gbRounds .s3) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  intro hR; subst hR
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, rfl⟩

private theorem gb_edge_8 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s12) R0 Rfin →
    RightRound (gbRounds .s3) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), rfl⟩

private theorem gb_edge_9 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s1) R0 Rfin →
    RightRound (gbRounds .s4) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), rfl⟩

private theorem gb_edge_10 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s13) R0 Rfin →
    RightRound (gbRounds .s4) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩

private theorem gb_edge_11 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s16) R0 Rfin →
    RightRound (gbRounds .s4) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩

private theorem gb_edge_12 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s6) R0 Rfin →
    RightRound (gbRounds .s5) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), rfl⟩

private theorem gb_edge_13 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s10) R0 Rfin →
    RightRound (gbRounds .s5) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), rfl⟩

private theorem gb_edge_14 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s23) R0 Rfin →
    RightRound (gbRounds .s6) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, hRend⟩⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_0_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), ⟨ListBlank.cons 0 R4, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R2) (hR3 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R3)) (hR4 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R4), rfl⟩⟩

private theorem gb_edge_15 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s2) R0 Rfin →
    RightRound (gbRounds .s7) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_0_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_2_0 L R1, rfl⟩⟩

private theorem gb_edge_16 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s0) R0 Rfin →
    RightRound (gbRounds .s7) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  intro hR; subst hR
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_0_1 L R0, ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, rfl⟩⟩

private theorem gb_edge_17 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s16) R0 Rfin →
    RightRound (gbRounds .s8) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩⟩

private theorem gb_edge_18 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s21) R0 Rfin →
    RightRound (gbRounds .s8) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R2) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩⟩

private theorem gb_edge_19 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s4) R0 Rfin →
    RightRound (gbRounds .s9) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, rfl⟩⟩

private theorem gb_edge_20 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s9) R0 Rfin →
    RightRound (gbRounds .s10) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_3_0 L R0, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), rfl⟩⟩

private theorem gb_edge_21 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s18) R0 Rfin →
    RightRound (gbRounds .s10) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_3_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩⟩

private theorem gb_edge_22 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s12) R0 Rfin →
    RightRound (gbRounds .s11) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_4_0 L R0, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), rfl⟩⟩

private theorem gb_edge_23 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s6) R0 Rfin →
    RightRound (gbRounds .s12) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, rfl⟩⟩

private theorem gb_edge_24 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s10) R0 Rfin →
    RightRound (gbRounds .s12) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, rfl⟩⟩

private theorem gb_edge_25 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s14) R0 Rfin →
    RightRound (gbRounds .s13) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_0_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R2) (hR3 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R3), ⟨ListBlank.cons 1 R3, fun L => tm31_l_4_0 L R3, rfl⟩⟩⟩

private theorem gb_edge_26 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s15) R0 Rfin →
    RightRound (gbRounds .s14) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩⟩⟩

private theorem gb_edge_27 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s10) R0 Rfin →
    RightRound (gbRounds .s15) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, rfl⟩⟩⟩

private theorem gb_edge_28 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s3) R0 Rfin →
    RightRound (gbRounds .s16) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_3_0 L R0, ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, rfl⟩⟩⟩

private theorem gb_edge_29 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s11) R0 Rfin →
    RightRound (gbRounds .s16) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_3_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, rfl⟩⟩⟩

private theorem gb_edge_30 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s21) R0 Rfin →
    RightRound (gbRounds .s17) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_4_0 L R0, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R2) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩⟩⟩

private theorem gb_edge_31 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s4) R0 Rfin →
    RightRound (gbRounds .s18) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_4_0 L R0, ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, rfl⟩⟩⟩

private theorem gb_edge_32 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s26) R0 Rfin →
    RightRound (gbRounds .s19) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, ⟨R5, hR5, ⟨R6, hR6, hRend⟩⟩⟩⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), ⟨ListBlank.cons 0 R5, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R3) (hR4 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R4)) (hR5 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R5), ⟨ListBlank.cons 0 R6, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R5) (hR6 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R6), rfl⟩⟩⟩

private theorem gb_edge_33 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s27) R0 Rfin →
    RightRound (gbRounds .s19) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, ⟨R5, hR5, ⟨R6, hR6, hRend⟩⟩⟩⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), ⟨ListBlank.cons 0 R5, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R3) (hR4 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R4)) (hR5 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R5), ⟨ListBlank.cons 0 R6, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R5) (hR6 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R6), rfl⟩⟩⟩

private theorem gb_edge_34 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s7) R0 Rfin →
    RightRound (gbRounds .s20) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, rfl⟩⟩⟩

private theorem gb_edge_35 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s25) R0 Rfin →
    RightRound (gbRounds .s20) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, hRend⟩⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), ⟨ListBlank.cons 0 R4, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R3) (hR4 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R4), ⟨ListBlank.cons 1 R4, fun L => tm31_l_4_0 L R4, rfl⟩⟩⟩

private theorem gb_edge_36 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s6) R0 Rfin →
    RightRound (gbRounds .s21) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, ⟨ListBlank.cons 0 R2, fun L => tm31_l_0_1 L R2, rfl⟩⟩⟩

private theorem gb_edge_37 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s10) R0 Rfin →
    RightRound (gbRounds .s21) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, ⟨ListBlank.cons 0 R2, fun L => tm31_l_0_1 L R2, rfl⟩⟩⟩

private theorem gb_edge_38 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s24) R0 Rfin →
    RightRound (gbRounds .s22) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, hRend⟩⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), ⟨ListBlank.cons 0 R4, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R3) (hR4 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R4), rfl⟩⟩⟩⟩

private theorem gb_edge_39 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s8) R0 Rfin →
    RightRound (gbRounds .s23) (ListBlank.cons 0 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, rfl⟩⟩⟩⟩

private theorem gb_edge_40 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s19) R0 Rfin →
    RightRound (gbRounds .s23) (ListBlank.cons 1 R0) (ListBlank.cons 1 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R2) (hR3 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R3), ⟨ListBlank.cons 1 R3, fun L => tm31_l_4_0 L R3, rfl⟩⟩⟩⟩

private theorem gb_edge_41 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s10) R0 Rfin →
    RightRound (gbRounds .s24) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, ⟨ListBlank.cons 0 R2, fun L => tm31_l_0_1 L R2, rfl⟩⟩⟩⟩

private theorem gb_edge_42 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s15) R0 Rfin →
    RightRound (gbRounds .s25) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_3_0 L R0, ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), rfl⟩⟩⟩⟩

private theorem gb_edge_43 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s22) R0 Rfin →
    RightRound (gbRounds .s26) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, hRend⟩⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_0_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R2) (hR3 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R3), ⟨ListBlank.cons 1 R3, fun L => tm31_l_4_0 L R3, ⟨ListBlank.cons 0 R4, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R3) (hR4 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R4), ⟨ListBlank.cons 1 R4, fun L => tm31_l_4_0 L R4, ⟨ListBlank.cons 0 R4, fun L => tm31_l_0_1 L R4, rfl⟩⟩⟩⟩⟩⟩

private theorem gb_edge_44 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s8) R0 Rfin →
    RightRound (gbRounds .s27) (ListBlank.cons 0 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, hRend⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_3_0 L R0, ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, ⟨ListBlank.cons 0 R2, fun L => tm31_l_0_1 L R2, rfl⟩⟩⟩⟩⟩⟩

private theorem gb_edge_45 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s17) R0 Rfin →
    RightRound (gbRounds .s27) (ListBlank.cons 1 R0) (ListBlank.cons 0 Rfin) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hRend⟩⟩⟩
  subst hRend
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_3_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R1) (hR2 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R2), ⟨ListBlank.cons 1 R2, fun L => tm31_l_4_0 L R2, ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_2_1 L R2) (hR3 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R3), ⟨ListBlank.cons 1 R3, fun L => tm31_l_4_0 L R3, ⟨ListBlank.cons 0 R3, fun L => tm31_l_0_1 L R3, rfl⟩⟩⟩⟩⟩⟩

private theorem gbStep_sound {st1 st2 : GBState} {ib ob : Fin 2}
    (h : GBStep st1 ib ob st2) (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds st2) R0 Rfin →
    RightRound (gbRounds st1) (ListBlank.cons ib R0) (ListBlank.cons ob Rfin) := by
  cases h with
  | e0 => exact gb_edge_0 R0 Rfin
  | e1 => exact gb_edge_1 R0 Rfin
  | e2 => exact gb_edge_2 R0 Rfin
  | e3 => exact gb_edge_3 R0 Rfin
  | e4 => exact gb_edge_4 R0 Rfin
  | e5 => exact gb_edge_5 R0 Rfin
  | e6 => exact gb_edge_6 R0 Rfin
  | e7 => exact gb_edge_7 R0 Rfin
  | e8 => exact gb_edge_8 R0 Rfin
  | e9 => exact gb_edge_9 R0 Rfin
  | e10 => exact gb_edge_10 R0 Rfin
  | e11 => exact gb_edge_11 R0 Rfin
  | e12 => exact gb_edge_12 R0 Rfin
  | e13 => exact gb_edge_13 R0 Rfin
  | e14 => exact gb_edge_14 R0 Rfin
  | e15 => exact gb_edge_15 R0 Rfin
  | e16 => exact gb_edge_16 R0 Rfin
  | e17 => exact gb_edge_17 R0 Rfin
  | e18 => exact gb_edge_18 R0 Rfin
  | e19 => exact gb_edge_19 R0 Rfin
  | e20 => exact gb_edge_20 R0 Rfin
  | e21 => exact gb_edge_21 R0 Rfin
  | e22 => exact gb_edge_22 R0 Rfin
  | e23 => exact gb_edge_23 R0 Rfin
  | e24 => exact gb_edge_24 R0 Rfin
  | e25 => exact gb_edge_25 R0 Rfin
  | e26 => exact gb_edge_26 R0 Rfin
  | e27 => exact gb_edge_27 R0 Rfin
  | e28 => exact gb_edge_28 R0 Rfin
  | e29 => exact gb_edge_29 R0 Rfin
  | e30 => exact gb_edge_30 R0 Rfin
  | e31 => exact gb_edge_31 R0 Rfin
  | e32 => exact gb_edge_32 R0 Rfin
  | e33 => exact gb_edge_33 R0 Rfin
  | e34 => exact gb_edge_34 R0 Rfin
  | e35 => exact gb_edge_35 R0 Rfin
  | e36 => exact gb_edge_36 R0 Rfin
  | e37 => exact gb_edge_37 R0 Rfin
  | e38 => exact gb_edge_38 R0 Rfin
  | e39 => exact gb_edge_39 R0 Rfin
  | e40 => exact gb_edge_40 R0 Rfin
  | e41 => exact gb_edge_41 R0 Rfin
  | e42 => exact gb_edge_42 R0 Rfin
  | e43 => exact gb_edge_43 R0 Rfin
  | e44 => exact gb_edge_44 R0 Rfin
  | e45 => exact gb_edge_45 R0 Rfin

private theorem gbRun_sound {st1 st2 : GBState} {w out : List (Fin 2)}
    (h : GBRun st1 w out st2) (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds st2) R0 Rfin →
    RightRound (gbRounds st1) (pushBits w R0) (pushBits out Rfin) := by
  induction h with
  | nil _ => intro hr; exact hr
  | cons he _ ih =>
    intro hr
    exact gbStep_sound he _ _ (ih hr)

/-! ## 6. 13 `TERM` Crossing States, 19 `TERM` + 1 `HALT` Edges, & 3 Empty-Right Ends -/

private inductive TMState where
  | t0  -- >A
  | t1  -- >B
  | t2  -- >C
  | t3  -- >D
  | t4  -- >E
  | t5  -- >F
  | t6  -- >A<A>B
  | t7  -- >C<A>F
  | t8  -- >D<A>B
  | t9  -- >E<D>C
  | t10  -- >F<A>B
  | t11  -- >B<D>E<D>C
  | t12  -- >D<A>B<D>E<D>C
  deriving DecidableEq

private def tmRounds : TMState → List (Fin 6 × Fin 6)
  | .t0 => []
  | .t1 => []
  | .t2 => []
  | .t3 => []
  | .t4 => []
  | .t5 => []
  | .t6 => [(0, 0)]
  | .t7 => [(2, 0)]
  | .t8 => [(3, 0)]
  | .t9 => [(4, 3)]
  | .t10 => [(5, 0)]
  | .t11 => [(1, 3), (4, 3)]
  | .t12 => [(3, 0), (1, 3), (4, 3)]

private def tmLast : TMState → Fin 6
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 4
  | .t5 => 5
  | .t6 => 1
  | .t7 => 5
  | .t8 => 1
  | .t9 => 2
  | .t10 => 1
  | .t11 => 2
  | .t12 => 2

private def tmPL : TMState → ListBlank (Fin 2) → Prop
  | .t0 => LValid12
  | .t1 => LValid0
  | .t2 => LValid0
  | .t3 => LValid12
  | .t4 => LValidAny
  | .t5 => LValid01
  | .t6 => LValid0
  | .t7 => LValid0
  | .t8 => LValid0
  | .t9 => LValid0
  | .t10 => LValid0
  | .t11 => LValid0
  | .t12 => LValid0

private def TMRight (u : TMState) (R : ListBlank (Fin 2)) : Prop :=
  RightTerm (tmRounds u) (tmLast u) (tmPL u) R

private theorem tm_edge_0 (R0 : ListBlank (Fin 2)) :
    TMRight .t1 R0 → TMRight .t0 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_0_0 L R0) (hTerm (ListBlank.cons 1 L) (lvalid_LValid12_to_LValid0_1 hL))
private theorem tm_edge_1 (R0 : ListBlank (Fin 2)) :
    TMRight .t2 R0 → TMRight .t1 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_1_0 L R0) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))
private theorem tm_edge_2 (R0 : ListBlank (Fin 2)) :
    TMRight .t5 R0 → TMRight .t1 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_1_1 L R0) (hTerm (ListBlank.cons 0 L) (lvalid_LValid0_to_LValid01_0 hL))
private theorem tm_edge_3 (R0 : ListBlank (Fin 2)) :
    TMRight .t10 R0 → TMRight .t1 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact fun L hL => empR_of_reachesPlus (ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))
private theorem tm_edge_4 (R0 : ListBlank (Fin 2)) :
    TMRight .t5 R0 → TMRight .t2 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_2_1 L R0) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid01_1 hL))
private theorem tm_edge_5 (R0 : ListBlank (Fin 2)) :
    TMRight .t4 R0 → TMRight .t3 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_3_1 L R0) (hTerm (ListBlank.cons 0 L) (lvalid_LValid12_to_LValidAny_0 hL))
private theorem tm_edge_6 (R0 : ListBlank (Fin 2)) :
    TMRight .t0 R0 → TMRight .t5 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_5_0 L R0) (hTerm (ListBlank.cons 0 L) (lvalid_LValid01_to_LValid12_0 hL))
private theorem tm_edge_7 (R0 : ListBlank (Fin 2)) :
    TMRight .t6 R0 → TMRight .t5 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact fun L hL => empR_of_reachesPlus (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_0 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hTerm (ListBlank.cons 1 L) (lvalid_LValid01_to_LValid0_1 hL))
private theorem tm_edge_8 (R0 : ListBlank (Fin 2)) :
    TMRight .t3 R0 → TMRight .t5 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact fun L hL => empR_of_reachesPlus (tm31_r_5_1 L R0) (hTerm (ListBlank.cons 0 L) (lvalid_LValid01_to_LValid12_0 hL))
private theorem tm_edge_9 (R0 : ListBlank (Fin 2)) :
    TMRight .t8 R0 → TMRight .t5 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact fun L hL => empR_of_reachesPlus (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hTerm (ListBlank.cons 1 L) (lvalid_LValid01_to_LValid0_1 hL))
private theorem tm_edge_10 (R0 : ListBlank (Fin 2)) :
    TMRight .t11 R0 → TMRight .t6 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, ⟨R2, hR2, hTerm⟩⟩
  exact ⟨ListBlank.cons 0 R2, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_0_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R1)) (hR2 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R2), fun L hL => empR_of_reachesPlus (tm31_r_1_0 L R2) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩
private theorem tm_edge_11 (R0 : ListBlank (Fin 2)) :
    TMRight .t3 R0 → TMRight .t7 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, fun L hL => empR_of_reachesPlus (tm31_r_5_1 L R0) (hTerm (ListBlank.cons 0 L) (lvalid_LValid0_to_LValid12_0 hL))⟩
private theorem tm_edge_12 (R0 : ListBlank (Fin 2)) :
    TMRight .t8 R0 → TMRight .t7 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_2_0 L R0, fun L hL => empR_of_reachesPlus (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩
private theorem tm_edge_13 (R0 : ListBlank (Fin 2)) :
    TMRight .t2 R0 → TMRight .t8 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_3_0 L R0, fun L hL => empR_of_reachesPlus (tm31_r_1_0 L R0) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩
private theorem tm_edge_14 (R0 : ListBlank (Fin 2)) :
    TMRight .t9 R0 → TMRight .t8 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_3_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R1), fun L hL => empR_of_reachesPlus (tm31_r_1_0 L R1) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩
private theorem tm_edge_15 (R0 : ListBlank (Fin 2)) :
    TMRight .t5 R0 → TMRight .t9 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro hTerm
  exact ⟨ListBlank.cons 1 R0, fun L => tm31_l_4_0 L R0, fun L hL => empR_of_reachesPlus (tm31_r_2_1 L R0) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid01_1 hL))⟩
private theorem tm_edge_16 (R0 : ListBlank (Fin 2)) :
    TMRight .t12 R0 → TMRight .t10 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, hTerm⟩⟩⟩
  exact ⟨ListBlank.cons 0 R3, fun L => ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31_r_5_1 L R0) (hR1 (ListBlank.cons 0 L))) (tm31L_r_0_0 L R1)) (hR2 (ListBlank.cons 1 L))) (tm31L_r_3_1 L R2)) (hR3 (ListBlank.cons 0 L))) (tm31L_l_3_0 L R3), fun L hL => empR_of_reachesPlus (tm31_r_1_0 L R3) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩
private theorem tm_edge_17 (R0 : ListBlank (Fin 2)) :
    TMRight .t7 R0 → TMRight .t11 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, fun L hL => empR_of_reachesPlus (tm31_r_2_1 L R1) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩⟩
private theorem tm_edge_18 (R0 : ListBlank (Fin 2)) :
    TMRight .t7 R0 → TMRight .t12 (ListBlank.cons 0 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, hTerm⟩
  exact ⟨ListBlank.cons 0 R0, fun L => tm31_l_3_0 L R0, ⟨ListBlank.cons 0 R1, fun L => ReachesPlus.trans (ReachesPlus.trans (tm31_r_1_0 L R0) (hR1 (ListBlank.cons 1 L))) (tm31L_l_0_1 L R1), ⟨ListBlank.cons 1 R1, fun L => tm31_l_4_0 L R1, fun L hL => empR_of_reachesPlus (tm31_r_2_1 L R1) (hTerm (ListBlank.cons 1 L) (lvalid_LValid0_to_LValid0_1 hL))⟩⟩⟩

private theorem tm_halt_0 (R0 : ListBlank (Fin 2)) :
    TMRight .t4 (ListBlank.cons 1 R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro L _
  exact empR_of_halt_41 L R0

-- 3 Empty-Right Boundary Lemmas (`R = default`): >D, >F, >E<D>C
private theorem tm_accept_D : TMRight .t3 default := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro L hL
  rcases lvalid12_to_encP31 hL with ⟨P, rfl⟩
  have heq : mkCfgR 3 (encP31 P) default = enc31 ⟨.mDR, P, []⟩ := rfl
  rw [heq]
  exact empR_of_empty .mDR P

private theorem tm_accept_F : TMRight .t5 default := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  intro L hL
  have h1 : ReachesPlus tm31 (mkCfgR 5 L default) (mkCfgR 0 (ListBlank.cons 0 L) default) := by
    have hz : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := BusyBeaver.zero_cons_default.symm
    conv_lhs => rw [hz]
    exact tm31_r_5_0 L default
  rcases lvalid12_to_encP31 (lvalid_LValid01_to_LValid12_0 hL) with ⟨P, hP⟩
  rw [hP] at h1
  have heq : mkCfgR 0 (encP31 P) default = enc31 ⟨.mAR, P, []⟩ := rfl
  rw [heq] at h1
  exact empR_of_reachesPlus h1 (empR_of_empty .mAR P)

private theorem tm_accept_EDC : TMRight .t9 default := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  refine ⟨ListBlank.cons 1 default, ?_, ?_⟩
  · intro L
    have hz : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := BusyBeaver.zero_cons_default.symm
    conv_lhs => rw [hz]
    exact tm31_l_4_0 L default
  · intro L hL
    have h1 := tm31_r_2_1 L default
    have h2 : ReachesPlus tm31 (mkCfgR 5 (ListBlank.cons 1 L) default)
        (mkCfgR 0 (ListBlank.cons 0 (ListBlank.cons 1 L)) default) := by
      have hz : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := BusyBeaver.zero_cons_default.symm
      conv_lhs => rw [hz]
      exact tm31_r_5_0 (ListBlank.cons 1 L) default
    have h12 := ReachesPlus.trans h1 h2
    rcases lvalid12_to_encP31 (lvalid_LValid0_to_LValid12_0 (lvalid_LValid0_to_LValid0_1 hL)) with ⟨P, hP⟩
    rw [hP] at h12
    have heq : mkCfgR 0 (encP31 P) default = enc31 ⟨.mAR, P, []⟩ := rfl
    rw [heq] at h12
    exact empR_of_reachesPlus h12 (empR_of_empty .mAR P)


/-! ## 7. 5 Start-Boundary Lemmas (`3 NEXT` + `2 TERM`) -/

private theorem start_next_0 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s2) R0 Rfin →
    ReachesPlus tm31 (mkCfgL 0 default R0) (mkCfgL 0 default (pushBits [0, 0] Rfin)) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, hRend⟩
  subst hRend
  have hdefL : (default : ListBlank (Fin 2)) = ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))) := by
    simp [BusyBeaver.zero_cons_default]
  have hchain := ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31L_r_0_0 (ListBlank.cons 0 (ListBlank.cons 0 (default))) (R0)) (hR1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))))) (tm31L_l_0_1 (ListBlank.cons 0 (ListBlank.cons 0 (default))) (R1))) (tm31L_l_3_0 (ListBlank.cons 0 (default)) (ListBlank.cons 0 (R1)))
  simp only [pushBits]
  have hdefR : ListBlank.cons 0 (default) = (default : ListBlank (Fin 2)) := by
    simp [BusyBeaver.zero_cons_default]
  rw [← hdefL] at hchain
  rw [hdefR] at hchain
  exact hchain
private theorem start_next_1 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s22) R0 Rfin →
    ReachesPlus tm31 (mkCfgL 0 default R0) (mkCfgL 0 default (pushBits [0, 0, 0, 1] Rfin)) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, hRend⟩⟩⟩⟩
  subst hRend
  have hdefL : (default : ListBlank (Fin 2)) = ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) := by
    simp [BusyBeaver.zero_cons_default]
  have hchain := ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31L_r_0_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R0)) (hR1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))))))) (tm31L_r_3_1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R1))) (hR2 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))))))) (tm31L_l_3_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R2))) (tm31L_r_0_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (ListBlank.cons 0 (R2)))) (tm31_r_1_0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R2))) (hR3 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))))))) (tm31L_l_0_1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R3))) (tm31L_r_3_1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (ListBlank.cons 0 (R3)))) (tm31_l_4_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R3))) (tm31L_l_3_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (ListBlank.cons 1 (R3)))) (tm31L_r_0_0 (ListBlank.cons 0 (ListBlank.cons 0 (default))) (ListBlank.cons 0 (ListBlank.cons 1 (R3))))) (tm31_r_1_0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (ListBlank.cons 1 (R3)))) (tm31_r_2_1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R3))) (hR4 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))))))) (tm31L_l_0_1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R4))) (tm31L_r_3_1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (ListBlank.cons 0 (R4)))) (tm31_l_4_0 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (R4))) (tm31L_l_3_0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (ListBlank.cons 1 (R4)))) (tm31L_l_0_1 (ListBlank.cons 0 (ListBlank.cons 0 (default))) (ListBlank.cons 0 (ListBlank.cons 1 (R4))))) (tm31L_l_3_0 (ListBlank.cons 0 (default)) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (R4)))))
  simp only [pushBits]
  have hdefR : ListBlank.cons 0 (default) = (default : ListBlank (Fin 2)) := by
    simp [BusyBeaver.zero_cons_default]
  rw [← hdefL] at hchain
  rw [hdefR] at hchain
  exact hchain
private theorem start_next_2 (R0 Rfin : ListBlank (Fin 2)) :
    RightRound (gbRounds .s23) R0 Rfin →
    ReachesPlus tm31 (mkCfgL 0 default R0) (mkCfgL 0 default (pushBits [0, 0, 0] Rfin)) := by
  dsimp [gbRounds, RightRound]
  rintro ⟨R1, hR1, ⟨R2, hR2, ⟨R3, hR3, ⟨R4, hR4, hRend⟩⟩⟩⟩
  subst hRend
  have hdefL : (default : ListBlank (Fin 2)) = ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) := by
    simp [BusyBeaver.zero_cons_default]
  have hchain := ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31L_r_0_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (R0)) (hR1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))))) (tm31L_r_3_1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (R1))) (hR2 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default))))))) (tm31L_l_3_0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (R2))) (tm31L_r_0_0 (ListBlank.cons 0 (ListBlank.cons 0 (default))) (ListBlank.cons 0 (R2)))) (tm31_r_1_0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (R2))) (hR3 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default))))))) (tm31L_r_3_1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (R3))) (hR4 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default))))))) (tm31L_l_3_0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (default)))) (R4))) (tm31L_l_0_1 (ListBlank.cons 0 (ListBlank.cons 0 (default))) (ListBlank.cons 0 (R4)))) (tm31L_l_3_0 (ListBlank.cons 0 (default)) (ListBlank.cons 0 (ListBlank.cons 0 (R4))))
  simp only [pushBits]
  have hdefR : ListBlank.cons 0 (default) = (default : ListBlank (Fin 2)) := by
    simp [BusyBeaver.zero_cons_default]
  rw [← hdefL] at hchain
  rw [hdefR] at hchain
  exact hchain
private theorem start_term_0 (R0 : ListBlank (Fin 2)) :
    TMRight .t1 R0 → EmpRReachableGB (mkCfgL 0 default R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro hTerm
  have hdefL : (default : ListBlank (Fin 2)) = ListBlank.cons 0 (default) := by
    simp [BusyBeaver.zero_cons_default]
  have hchain := tm31L_r_0_0 (default) (R0)
  rw [← hdefL] at hchain
  have hLval : LValid0 (ListBlank.cons 1 (default)) := by
    refine ⟨0, [], ?_⟩
    simp [pushOnes, pushOnesAux, encP31]
  exact empR_of_reachesPlus hchain (hTerm (ListBlank.cons 1 (default)) hLval)
private theorem start_term_1 (R0 : ListBlank (Fin 2)) :
    TMRight .t11 R0 → EmpRReachableGB (mkCfgL 0 default R0) := by
  dsimp [TMRight, tmRounds, tmLast, tmPL, RightTerm]
  rintro ⟨R1, hR1, ⟨R2, hR2, hTerm⟩⟩
  have hdefL : (default : ListBlank (Fin 2)) = ListBlank.cons 0 (ListBlank.cons 0 (default)) := by
    simp [BusyBeaver.zero_cons_default]
  have hchain := ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans (tm31L_r_0_0 (ListBlank.cons 0 (default)) (R0)) (hR1 (ListBlank.cons 1 (ListBlank.cons 0 (default))))) (tm31L_r_3_1 (ListBlank.cons 0 (default)) (R1))) (hR2 (ListBlank.cons 0 (ListBlank.cons 0 (default))))) (tm31L_l_3_0 (ListBlank.cons 0 (default)) (R2))) (tm31L_r_0_0 (default) (ListBlank.cons 0 (R2)))) (tm31_r_1_0 (ListBlank.cons 1 (default)) (R2))
  rw [← hdefL] at hchain
  have hLval : LValid0 (ListBlank.cons 1 (ListBlank.cons 1 (default))) := by
    refine ⟨1, [], ?_⟩
    simp [pushOnes, pushOnesAux, encP31]
  exact empR_of_reachesPlus hchain (hTerm (ListBlank.cons 1 (ListBlank.cons 1 (default))) hLval)

/-! ## 8. 16-State `G_total` Totality DFA (`∀ w ∈ {0,1}^* 1`) & Main Theorem -/

private inductive TMRun : TMState → List (Fin 2) → Prop where
  | accD : TMRun .t3 []
  | accF : TMRun .t5 []
  | accEDC : TMRun .t9 []
  | halt0 (ws : List (Fin 2)) : TMRun .t4 (1 :: ws)
  | step0 {ws : List (Fin 2)} : TMRun .t1 ws → TMRun .t0 (0 :: ws)
  | step1 {ws : List (Fin 2)} : TMRun .t2 ws → TMRun .t1 (0 :: ws)
  | step2 {ws : List (Fin 2)} : TMRun .t5 ws → TMRun .t1 (1 :: ws)
  | step3 {ws : List (Fin 2)} : TMRun .t10 ws → TMRun .t1 (1 :: ws)
  | step4 {ws : List (Fin 2)} : TMRun .t5 ws → TMRun .t2 (1 :: ws)
  | step5 {ws : List (Fin 2)} : TMRun .t4 ws → TMRun .t3 (1 :: ws)
  | step6 {ws : List (Fin 2)} : TMRun .t0 ws → TMRun .t5 (0 :: ws)
  | step7 {ws : List (Fin 2)} : TMRun .t6 ws → TMRun .t5 (0 :: ws)
  | step8 {ws : List (Fin 2)} : TMRun .t3 ws → TMRun .t5 (1 :: ws)
  | step9 {ws : List (Fin 2)} : TMRun .t8 ws → TMRun .t5 (1 :: ws)
  | step10 {ws : List (Fin 2)} : TMRun .t11 ws → TMRun .t6 (0 :: ws)
  | step11 {ws : List (Fin 2)} : TMRun .t3 ws → TMRun .t7 (0 :: ws)
  | step12 {ws : List (Fin 2)} : TMRun .t8 ws → TMRun .t7 (0 :: ws)
  | step13 {ws : List (Fin 2)} : TMRun .t2 ws → TMRun .t8 (0 :: ws)
  | step14 {ws : List (Fin 2)} : TMRun .t9 ws → TMRun .t8 (1 :: ws)
  | step15 {ws : List (Fin 2)} : TMRun .t5 ws → TMRun .t9 (0 :: ws)
  | step16 {ws : List (Fin 2)} : TMRun .t12 ws → TMRun .t10 (1 :: ws)
  | step17 {ws : List (Fin 2)} : TMRun .t7 ws → TMRun .t11 (0 :: ws)
  | step18 {ws : List (Fin 2)} : TMRun .t7 ws → TMRun .t12 (0 :: ws)

private theorem tmRun_sound {u : TMState} {w : List (Fin 2)} (h : TMRun u w) :
    TMRight u (pushBits w default) := by
  induction h with
  | accD => exact tm_accept_D
  | accF => exact tm_accept_F
  | accEDC => exact tm_accept_EDC
  | halt0 ws => exact tm_halt_0 (pushBits ws default)
  | step0 _ ih => exact tm_edge_0 _ ih
  | step1 _ ih => exact tm_edge_1 _ ih
  | step2 _ ih => exact tm_edge_2 _ ih
  | step3 _ ih => exact tm_edge_3 _ ih
  | step4 _ ih => exact tm_edge_4 _ ih
  | step5 _ ih => exact tm_edge_5 _ ih
  | step6 _ ih => exact tm_edge_6 _ ih
  | step7 _ ih => exact tm_edge_7 _ ih
  | step8 _ ih => exact tm_edge_8 _ ih
  | step9 _ ih => exact tm_edge_9 _ ih
  | step10 _ ih => exact tm_edge_10 _ ih
  | step11 _ ih => exact tm_edge_11 _ ih
  | step12 _ ih => exact tm_edge_12 _ ih
  | step13 _ ih => exact tm_edge_13 _ ih
  | step14 _ ih => exact tm_edge_14 _ ih
  | step15 _ ih => exact tm_edge_15 _ ih
  | step16 _ ih => exact tm_edge_16 _ ih
  | step17 _ ih => exact tm_edge_17 _ ih
  | step18 _ ih => exact tm_edge_18 _ ih

private inductive GBRunFromStart (w : List (Fin 2)) (st : GBState) : Prop where
  | mk {st0 : GBState} {pref out : List (Fin 2)} :
      gbStart st0 = some pref → GBRun st0 w out st → GBRunFromStart w st

private theorem gbRun_append {st1 st2 st3 : GBState} {w1 w2 o1 o2 : List (Fin 2)}
    (h1 : GBRun st1 w1 o1 st2) (h2 : GBRun st2 w2 o2 st3) :
    GBRun st1 (w1 ++ w2) (o1 ++ o2) st3 := by
  induction h1 with
  | nil _ => exact h2
  | cons he _ ih => exact GBRun.cons he (ih h2)

private theorem gbRunFromStart_snoc {w : List (Fin 2)} {st1 st2 : GBState} {ib ob : Fin 2}
    (h : GBRunFromStart w st1) (he : GBStep st1 ib ob st2) :
    GBRunFromStart (w ++ [ib]) st2 := by
  rcases h with ⟨hs0, hrun⟩
  exact ⟨hs0, gbRun_append hrun (GBRun.cons he (GBRun.nil st2))⟩

private inductive TMPath : TMState → List (Fin 2) → TMState → Prop where
  | nil (u : TMState) : TMPath u [] u
  | e0 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t1 ws u3 → TMPath .t0 (0 :: ws) u3
  | e1 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t2 ws u3 → TMPath .t1 (0 :: ws) u3
  | e2 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t5 ws u3 → TMPath .t1 (1 :: ws) u3
  | e3 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t10 ws u3 → TMPath .t1 (1 :: ws) u3
  | e4 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t5 ws u3 → TMPath .t2 (1 :: ws) u3
  | e5 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t4 ws u3 → TMPath .t3 (1 :: ws) u3
  | e6 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t0 ws u3 → TMPath .t5 (0 :: ws) u3
  | e7 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t6 ws u3 → TMPath .t5 (0 :: ws) u3
  | e8 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t3 ws u3 → TMPath .t5 (1 :: ws) u3
  | e9 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t8 ws u3 → TMPath .t5 (1 :: ws) u3
  | e10 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t11 ws u3 → TMPath .t6 (0 :: ws) u3
  | e11 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t3 ws u3 → TMPath .t7 (0 :: ws) u3
  | e12 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t8 ws u3 → TMPath .t7 (0 :: ws) u3
  | e13 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t2 ws u3 → TMPath .t8 (0 :: ws) u3
  | e14 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t9 ws u3 → TMPath .t8 (1 :: ws) u3
  | e15 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t5 ws u3 → TMPath .t9 (0 :: ws) u3
  | e16 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t12 ws u3 → TMPath .t10 (1 :: ws) u3
  | e17 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t7 ws u3 → TMPath .t11 (0 :: ws) u3
  | e18 {ws : List (Fin 2)} {u3 : TMState} : TMPath .t7 ws u3 → TMPath .t12 (0 :: ws) u3

private theorem tmPath_append {u1 u2 u3 : TMState} {w1 w2 : List (Fin 2)}
    (h1 : TMPath u1 w1 u2) (h2 : TMPath u2 w2 u3) : TMPath u1 (w1 ++ w2) u3 := by
  induction h1 with
  | nil _ => exact h2
  | e0 _ ih => exact TMPath.e0 (ih h2)
  | e1 _ ih => exact TMPath.e1 (ih h2)
  | e2 _ ih => exact TMPath.e2 (ih h2)
  | e3 _ ih => exact TMPath.e3 (ih h2)
  | e4 _ ih => exact TMPath.e4 (ih h2)
  | e5 _ ih => exact TMPath.e5 (ih h2)
  | e6 _ ih => exact TMPath.e6 (ih h2)
  | e7 _ ih => exact TMPath.e7 (ih h2)
  | e8 _ ih => exact TMPath.e8 (ih h2)
  | e9 _ ih => exact TMPath.e9 (ih h2)
  | e10 _ ih => exact TMPath.e10 (ih h2)
  | e11 _ ih => exact TMPath.e11 (ih h2)
  | e12 _ ih => exact TMPath.e12 (ih h2)
  | e13 _ ih => exact TMPath.e13 (ih h2)
  | e14 _ ih => exact TMPath.e14 (ih h2)
  | e15 _ ih => exact TMPath.e15 (ih h2)
  | e16 _ ih => exact TMPath.e16 (ih h2)
  | e17 _ ih => exact TMPath.e17 (ih h2)
  | e18 _ ih => exact TMPath.e18 (ih h2)

private theorem tmPath_to_tmRun {u1 u2 : TMState} {w1 w2 : List (Fin 2)}
    (h1 : TMPath u1 w1 u2) (h2 : TMRun u2 w2) : TMRun u1 (w1 ++ w2) := by
  induction h1 with
  | nil _ => exact h2
  | e0 _ ih => exact TMRun.step0 (ih h2)
  | e1 _ ih => exact TMRun.step1 (ih h2)
  | e2 _ ih => exact TMRun.step2 (ih h2)
  | e3 _ ih => exact TMRun.step3 (ih h2)
  | e4 _ ih => exact TMRun.step4 (ih h2)
  | e5 _ ih => exact TMRun.step5 (ih h2)
  | e6 _ ih => exact TMRun.step6 (ih h2)
  | e7 _ ih => exact TMRun.step7 (ih h2)
  | e8 _ ih => exact TMRun.step8 (ih h2)
  | e9 _ ih => exact TMRun.step9 (ih h2)
  | e10 _ ih => exact TMRun.step10 (ih h2)
  | e11 _ ih => exact TMRun.step11 (ih h2)
  | e12 _ ih => exact TMRun.step12 (ih h2)
  | e13 _ ih => exact TMRun.step13 (ih h2)
  | e14 _ ih => exact TMRun.step14 (ih h2)
  | e15 _ ih => exact TMRun.step15 (ih h2)
  | e16 _ ih => exact TMRun.step16 (ih h2)
  | e17 _ ih => exact TMRun.step17 (ih h2)
  | e18 _ ih => exact TMRun.step18 (ih h2)

private def IsTMStart (u : TMState) : Prop :=
  u = .t1 ∨ u = .t11

private def TMFromStart (w : List (Fin 2)) (u : TMState) : Prop :=
  ∃ u0, IsTMStart u0 ∧ TMPath u0 w u

private def HaltedFromStart (w : List (Fin 2)) : Prop :=
  ∃ u0, IsTMStart u0 ∧ ∀ suf, TMRun u0 (w ++ suf)

private theorem halted_snoc {w : List (Fin 2)} (h : HaltedFromStart w) (b : Fin 2) :
    HaltedFromStart (w ++ [b]) := by
  rcases h with ⟨u0, hu0, hrun⟩
  exact ⟨u0, hu0, fun suf => by simpa [List.append_assoc] using hrun (b :: suf)⟩

private inductive DFAState where
  | q0
  | q1
  | q2
  | q3
  | q4
  | q5
  | q6
  | q7
  | q8
  | q9
  | q10
  | q11
  | q12
  | q13
  | q14
  | q15
  deriving DecidableEq

private def dfaStep : DFAState → Fin 2 → DFAState
  | .q0, 0 => .q1
  | .q0, 1 => .q2
  | .q1, 0 => .q3
  | .q1, 1 => .q4
  | .q2, 0 => .q5
  | .q2, 1 => .q6
  | .q3, 0 => .q7
  | .q3, 1 => .q8
  | .q4, 0 => .q9
  | .q4, 1 => .q3
  | .q5, 0 => .q0
  | .q5, 1 => .q10
  | .q6, 0 => .q11
  | .q6, 1 => .q12
  | .q7, 0 => .q10
  | .q7, 1 => .q13
  | .q8, 0 => .q13
  | .q8, 1 => .q14
  | .q9, 0 => .q15
  | .q9, 1 => .q10
  | .q10, 0 => .q10
  | .q10, 1 => .q10
  | .q11, 0 => .q3
  | .q11, 1 => .q4
  | .q12, 0 => .q4
  | .q12, 1 => .q14
  | .q13, 0 => .q9
  | .q13, 1 => .q3
  | .q14, 0 => .q14
  | .q14, 1 => .q14
  | .q15, 0 => .q11
  | .q15, 1 => .q2

private def dfaRun : DFAState → List (Fin 2) → DFAState
  | q, [] => q
  | q, b :: bs => dfaRun (dfaStep q b) bs

private def DFAInv (q : DFAState) (w : List (Fin 2)) : Prop :=
  match q with
  | .q0 => GBRunFromStart w .s2 ∧ GBRunFromStart w .s22 ∧ GBRunFromStart w .s23 ∧ TMFromStart w .t1 ∧ TMFromStart w .t11
  | .q1 => GBRunFromStart w .s8 ∧ GBRunFromStart w .s9 ∧ GBRunFromStart w .s24 ∧ TMFromStart w .t2 ∧ TMFromStart w .t7
  | .q2 => GBRunFromStart w .s5 ∧ GBRunFromStart w .s19 ∧ GBRunFromStart w .s20 ∧ TMFromStart w .t5 ∧ TMFromStart w .t10
  | .q3 => GBRunFromStart w .s10 ∧ GBRunFromStart w .s16 ∧ TMFromStart w .t3 ∧ TMFromStart w .t8
  | .q4 => GBRunFromStart w .s4 ∧ GBRunFromStart w .s21 ∧ TMFromStart w .t5
  | .q5 => GBRunFromStart w .s6 ∧ GBRunFromStart w .s7 ∧ GBRunFromStart w .s26 ∧ TMFromStart w .t0 ∧ TMFromStart w .t6
  | .q6 => GBRunFromStart w .s10 ∧ GBRunFromStart w .s25 ∧ GBRunFromStart w .s27 ∧ TMFromStart w .t3 ∧ TMFromStart w .t8 ∧ TMFromStart w .t12
  | .q7 => GBRunFromStart w .s3 ∧ GBRunFromStart w .s9 ∧ TMFromStart w .t2
  | .q8 => GBRunFromStart w .s11 ∧ GBRunFromStart w .s18 ∧ TMFromStart w .t4 ∧ TMFromStart w .t9
  | .q9 => GBRunFromStart w .s1 ∧ GBRunFromStart w .s6 ∧ GBRunFromStart w .s13 ∧ TMFromStart w .t0 ∧ TMFromStart w .t6
  | .q10 => GBRunFromStart w .s0
  | .q11 => GBRunFromStart w .s8 ∧ GBRunFromStart w .s9 ∧ GBRunFromStart w .s15 ∧ TMFromStart w .t2 ∧ TMFromStart w .t7
  | .q12 => GBRunFromStart w .s17 ∧ GBRunFromStart w .s18 ∧ TMFromStart w .t4 ∧ TMFromStart w .t9
  | .q13 => GBRunFromStart w .s4 ∧ GBRunFromStart w .s12 ∧ TMFromStart w .t5
  | .q14 => HaltedFromStart w
  | .q15 => GBRunFromStart w .s2 ∧ GBRunFromStart w .s14 ∧ GBRunFromStart w .s23 ∧ TMFromStart w .t1 ∧ TMFromStart w .t11

private theorem dfaInv_init : DFAInv .q0 [] := by
  exact ⟨⟨rfl, GBRun.nil .s2⟩, ⟨rfl, GBRun.nil .s22⟩, ⟨rfl, GBRun.nil .s23⟩, ⟨.t1, Or.inl rfl, TMPath.nil .t1⟩, ⟨.t11, Or.inr rfl, TMPath.nil .t11⟩⟩

private theorem dfaInv_step (q : DFAState) (b : Fin 2) (w : List (Fin 2))
    (h : DFAInv q w) : DFAInv (dfaStep q b) (w ++ [b]) := by
  revert h
  refine @fin2_elim (fun b => DFAInv q w → DFAInv (dfaStep q b) (w ++ [b])) ?_ ?_ b
  · -- bit 0
    intro h; cases q with
    | q0 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.2.1 GBStep.e39, gbRunFromStart_snoc h.1 GBStep.e4, gbRunFromStart_snoc h.2.1 GBStep.e38, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e1 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e17 (TMPath.nil _))⟩)⟩
    | q1 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.2.1 GBStep.e41, gbRunFromStart_snoc h.1 GBStep.e17, (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e11 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e12 (TMPath.nil _))⟩)⟩
    | q2 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e12, gbRunFromStart_snoc h.2.2.1 GBStep.e34, gbRunFromStart_snoc h.2.1 GBStep.e32, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e6 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e7 (TMPath.nil _))⟩)⟩
    | q3 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e28, gbRunFromStart_snoc h.1 GBStep.e20, (let ⟨u0, hu0, hp⟩ := h.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e13 (TMPath.nil _))⟩)⟩
    | q4 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e9, gbRunFromStart_snoc h.2.1 GBStep.e36, gbRunFromStart_snoc h.1 GBStep.e10, (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e6 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e7 (TMPath.nil _))⟩)⟩
    | q5 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e15, gbRunFromStart_snoc h.2.2.1 GBStep.e43, gbRunFromStart_snoc h.1 GBStep.e14, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e0 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e10 (TMPath.nil _))⟩)⟩
    | q6 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.2.1 GBStep.e44, gbRunFromStart_snoc h.1 GBStep.e20, gbRunFromStart_snoc h.2.1 GBStep.e42, (let ⟨u0, hu0, hp⟩ := h.2.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e13 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e18 (TMPath.nil _))⟩)⟩
    | q7 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact gbRunFromStart_snoc h.1 GBStep.e7
    | q8 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e31, gbRunFromStart_snoc h.1 GBStep.e22, (let ⟨u0, hu0, hp⟩ := h.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e15 (TMPath.nil _))⟩)⟩
    | q9 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e2, gbRunFromStart_snoc h.2.2.1 GBStep.e25, gbRunFromStart_snoc h.2.1 GBStep.e14, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e0 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e10 (TMPath.nil _))⟩)⟩
    | q10 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact gbRunFromStart_snoc h GBStep.e0
    | q11 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.2.1 GBStep.e27, gbRunFromStart_snoc h.1 GBStep.e17, (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e11 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e12 (TMPath.nil _))⟩)⟩
    | q12 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e31, gbRunFromStart_snoc h.1 GBStep.e30, (let ⟨u0, hu0, hp⟩ := h.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e15 (TMPath.nil _))⟩)⟩
    | q13 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e9, gbRunFromStart_snoc h.2.1 GBStep.e23, gbRunFromStart_snoc h.1 GBStep.e10, (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e6 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e7 (TMPath.nil _))⟩)⟩
    | q14 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact halted_snoc h 0
    | q15 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.2.1 GBStep.e39, gbRunFromStart_snoc h.1 GBStep.e4, gbRunFromStart_snoc h.2.1 GBStep.e26, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e1 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e17 (TMPath.nil _))⟩)⟩
  · -- bit 1
    intro h; cases q with
    | q0 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e5, gbRunFromStart_snoc h.2.2.1 GBStep.e40, gbRunFromStart_snoc h.1 GBStep.e6, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e2 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e3 (TMPath.nil _))⟩)⟩
    | q1 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e19, gbRunFromStart_snoc h.1 GBStep.e18, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e4 (TMPath.nil _))⟩)⟩
    | q2 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e13, gbRunFromStart_snoc h.2.2.1 GBStep.e35, gbRunFromStart_snoc h.2.1 GBStep.e33, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e8 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e9 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e16 (TMPath.nil _))⟩)⟩
    | q3 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e29, gbRunFromStart_snoc h.1 GBStep.e21, (let ⟨u0, hu0, hp⟩ := h.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e5 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e14 (TMPath.nil _))⟩)⟩
    | q4 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e37, gbRunFromStart_snoc h.1 GBStep.e11, (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e8 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e9 (TMPath.nil _))⟩)⟩
    | q5 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact gbRunFromStart_snoc h.2.1 GBStep.e16
    | q6 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.2.1 GBStep.e45, gbRunFromStart_snoc h.1 GBStep.e21, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e5 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e14 (TMPath.nil _))⟩)⟩
    | q7 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e19, gbRunFromStart_snoc h.1 GBStep.e8, (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e4 (TMPath.nil _))⟩)⟩
    | q8 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact (let ⟨u0, hu0, hp⟩ := h.2.2.1; ⟨u0, hu0, fun suf => by simpa [List.append_assoc] using tmPath_to_tmRun hp (TMRun.halt0 suf)⟩)
    | q9 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact gbRunFromStart_snoc h.1 GBStep.e3
    | q10 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact gbRunFromStart_snoc h GBStep.e1
    | q11 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e19, gbRunFromStart_snoc h.1 GBStep.e18, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e4 (TMPath.nil _))⟩)⟩
    | q12 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact (let ⟨u0, hu0, hp⟩ := h.2.2.1; ⟨u0, hu0, fun suf => by simpa [List.append_assoc] using tmPath_to_tmRun hp (TMRun.halt0 suf)⟩)
    | q13 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.2.1 GBStep.e24, gbRunFromStart_snoc h.1 GBStep.e11, (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e8 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2; ⟨u0, hu0, tmPath_append hp (TMPath.e9 (TMPath.nil _))⟩)⟩
    | q14 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact halted_snoc h 1
    | q15 =>
      dsimp only [dfaStep, DFAInv] at h ⊢
      exact ⟨gbRunFromStart_snoc h.1 GBStep.e5, gbRunFromStart_snoc h.2.2.1 GBStep.e40, gbRunFromStart_snoc h.1 GBStep.e6, (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e2 (TMPath.nil _))⟩), (let ⟨u0, hu0, hp⟩ := h.2.2.2.1; ⟨u0, hu0, tmPath_append hp (TMPath.e3 (TMPath.nil _))⟩)⟩

private theorem dfaInv_run (w : List (Fin 2)) :
    ∀ (p : List (Fin 2)) (q : DFAState), DFAInv q p → DFAInv (dfaRun q w) (p ++ w) := by
  induction w with
  | nil => intro p q h; simpa [dfaRun] using h
  | cons b bs ih =>
    intro p q h
    have h1 := dfaInv_step q b p h
    have h2 := ih (p ++ [b]) (dfaStep q b) h1
    simpa [dfaRun, List.append_assoc] using h2

private theorem dfaInv_of_word (w : List (Fin 2)) : DFAInv (dfaRun .q0 w) w := by
  simpa using dfaInv_run w [] .q0 dfaInv_init

private theorem tmStart_empR {u0 : TMState} {w : List (Fin 2)}
    (hu0 : IsTMStart u0) (hrun : TMRun u0 w) :
    EmpRReachableGB (mkCfgL 0 default (pushBits w default)) := by
  have hrt := tmRun_sound hrun
  rcases hu0 with rfl | rfl
  · exact start_term_0 _ hrt
  · exact start_term_1 _ hrt

private theorem gbStart_step {w : List (Fin 2)} (h : GBRunFromStart w .s0) :
    EmpRReachableGB (mkCfgL 0 default (pushBits w default)) ∨
    ∃ w', GBounceRel w w' ∧
      ReachesPlus tm31 (mkCfgL 0 default (pushBits w default))
        (mkCfgL 0 default (pushBits w' default)) := by
  rcases h with ⟨hs0, hrun⟩
  rename_i st0 pref out
  have hrr := gbRun_sound hrun default default rfl
  have hreach : ReachesPlus tm31 (mkCfgL 0 default (pushBits w default))
      (mkCfgL 0 default (pushBits (pref ++ out) default)) := by
    rw [pushBits_append]
    cases st0 with
    | s2 => cases hs0; exact start_next_0 _ _ hrr
    | s22 => cases hs0; exact start_next_1 _ _ hrr
    | s23 => cases hs0; exact start_next_2 _ _ hrr
    | _ => cases hs0
  rw [← pushBits_stripZeros (pref ++ out)] at hreach
  by_cases hne : stripZeros (pref ++ out) = []
  · rw [hne] at hreach
    have heq : mkCfgL 0 default (pushBits [] default) = enc31 ⟨.mAL, [], []⟩ := rfl
    rw [heq] at hreach
    exact Or.inl (empR_of_reachesPlus hreach (empR_of_empty .mAL []))
  · exact Or.inr ⟨stripZeros (pref ++ out), ⟨st0, pref, out, hs0, hrun, rfl, hne⟩, hreach⟩

/-- Every canonical bitstring `w = p ++ [1]` either reaches `EmpR`/halts directly OR takes a
valid `GBounceRel w w'` step on raw `tm31`! -/
theorem gb_total_step (p : List (Fin 2)) :
    EmpRReachableGB (mkCfgL 0 default (pushBits (p ++ [1]) default)) ∨
    ∃ w', GBounceRel (p ++ [1]) w' ∧
      ReachesPlus tm31 (mkCfgL 0 default (pushBits (p ++ [1]) default))
        (mkCfgL 0 default (pushBits w' default)) := by
  have hinv := dfaInv_step (dfaRun .q0 p) 1 p (dfaInv_of_word p)
  generalize hq : dfaRun .q0 p = q at hinv
  cases q with
  | q0 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.2.1 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accF))
  | q1 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accF))
  | q2 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.2.1 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accD))
  | q3 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.2 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accEDC))
  | q4 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.1 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accD))
  | q5 =>
    dsimp only [dfaStep, DFAInv] at hinv
    exact gbStart_step hinv
  | q6 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.2 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accEDC))
  | q7 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accF))
  | q8 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv with ⟨u0, hu0, hrun⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using hrun []))
  | q9 =>
    dsimp only [dfaStep, DFAInv] at hinv
    exact gbStart_step hinv
  | q10 =>
    dsimp only [dfaStep, DFAInv] at hinv
    exact gbStart_step hinv
  | q11 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accF))
  | q12 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv with ⟨u0, hu0, hrun⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using hrun []))
  | q13 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.1 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accD))
  | q14 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv with ⟨u0, hu0, hrun⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using hrun []))
  | q15 =>
    dsimp only [dfaStep, DFAInv] at hinv
    rcases hinv.2.2.2.1 with ⟨u0, hu0, hpath⟩
    exact Or.inl (tmStart_empR hu0 (by simpa using tmPath_to_tmRun hpath TMRun.accF))

/-- **MAIN EXPORTED HOOK**: Any well-founded termination proof of the 28-state, 46-edge
`G_bounce` transducer (`WellFounded (fun w' w => GBounceRel w w')`) immediately proves
`bounce_terminates` (`∀ Z, EmpRReachableGB (enc31 ⟨.mAL, [], Z⟩)`)! -/
theorem bounce_terminates_of_gbounce_wf
    (hwf : WellFounded (fun w' w => GBounceRel w w')) :
    ∀ Z : List ℕ, EmpRReachableGB (enc31 ⟨.mAL, [], Z⟩) := by
  have hmain : ∀ w : List (Fin 2), (∃ p, w = p ++ [1]) →
      EmpRReachableGB (mkCfgL 0 default (pushBits w default)) := by
    intro w
    induction w using hwf.induction with
    | h w ih =>
      rintro ⟨p, rfl⟩
      rcases gb_total_step p with hemp | ⟨w', hrel, hreach⟩
      · exact hemp
      · rcases hrel with ⟨st0, pref, out, hs0, hrun, rfl, hne⟩
        have hnext := ih (stripZeros (pref ++ out)) ⟨st0, pref, out, hs0, hrun, rfl, hne⟩
          (stripZeros_ne_nil_ends_one (pref ++ out) hne)
        exact empR_of_reachesPlus hreach hnext
  intro Z
  by_cases hZ : Z = []
  · subst hZ; exact empR_of_empty .mAL []
  · have heq : enc31 ⟨.mAL, [], Z⟩ = mkCfgL 0 default (pushBits (encBits Z) default) := by
      rw [pushBits_encBits]; rfl
    rw [heq]
    exact hmain (encBits Z) (encBits_ends_one Z hZ)

/-! ## 12. Exact Universal 3-State Weighted-Automaton Conservation Law `Φ_E` (`phiE`)

Formalizes `Lane2-Crystal`'s exact 3-state × 8-bucket weighted automaton `Φ_E(w) ∈ ℕ`
and proves `phiE w' ≤ phiE w` on EVERY `GBounceRel` step (`s2`, `s22`, `s23`) over ALL
canonical `List (Fin 2)` words (zero `Image^3` assumption) via 1-phase Bellman-Ford
potential tables kernel-checked by `decide`.
-/

/-- 24-state bit-automaton step for `Φ_E`: `s = st * 8 + z` (`st ∈ {0=ODD_0, 1=PENDING, 2=EV_0}`, `z ∈ {0..7}`). -/
def phiEBit (s : Fin 24) (b : Fin 2) : Fin 24 × ℕ :=
  if b.val = 0 then
    if h8 : s.val % 8 + 1 ≥ 8 then
      (⟨(s.val / 8) * 8 + (s.val % 8 - 1), by have := s.isLt; omega⟩, 1)
    else
      (⟨(s.val / 8) * 8 + (s.val % 8 + 1), by have := s.isLt; omega⟩, 0)
  else
    if s.val % 8 = 1 then
      (if s.val / 8 = 2 then ⟨0, by decide⟩ else ⟨8, by decide⟩, 0)
    else
      let psi : ℕ := match s.val % 8 with
        | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 1 | 6 => 3 | _ => 2
      let pen : ℕ := if s.val / 8 = 1 ∧ s.val % 8 ≠ 0 then 1 else 0
      (if (s.val % 8) % 2 = 0 then ⟨16, by decide⟩ else ⟨0, by decide⟩, pen + psi)

def phiEFlush (s : Fin 24) : ℕ :=
  if s.val / 8 = 1 then 1 else 0

def phiERun (s : Fin 24) (acc : ℕ) : List (Fin 2) → Fin 24 × ℕ
  | [] => (s, acc)
  | b :: bs =>
    let r := phiEBit s b
    phiERun r.1 (acc + r.2) bs

/-- Raw `Φ_E` value on an arbitrary bitlist (without stripping trailing zeros). -/
def phiERaw (w : List (Fin 2)) : ℕ :=
  let r := phiERun ⟨0, by decide⟩ 0 w
  r.2 + phiEFlush r.1

/-- Canonical `Φ_E(w)` on `List (Fin 2)` (evaluated after `stripZeros`). -/
def phiE (w : List (Fin 2)) : ℕ := phiERaw (stripZeros w)

private theorem phiERun_append (s : Fin 24) (acc : ℕ) (u v : List (Fin 2)) :
    phiERun s acc (u ++ v) = phiERun (phiERun s acc u).1 (phiERun s acc u).2 v := by
  induction u generalizing s acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, phiERun]
    exact ih (phiEBit s b).1 (acc + (phiEBit s b).2)

private theorem phiEBit_zero_preserves_st (s : Fin 24) :
    (phiEBit s 0).1.val / 8 = s.val / 8 := by
  revert s; decide

private theorem phiERun_replicate_zero (s : Fin 24) (acc k : ℕ) :
    (phiERun s acc (List.replicate k 0)).1.val / 8 = s.val / 8 ∧
    acc ≤ (phiERun s acc (List.replicate k 0)).2 := by
  induction k generalizing s acc with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ k ih =>
    simp only [List.replicate_succ, phiERun]
    have hst := phiEBit_zero_preserves_st s
    rcases ih (phiEBit s 0).1 (acc + (phiEBit s 0).2) with ⟨h1, h2⟩
    exact ⟨h1.trans hst, Nat.le_trans (Nat.le_add_right acc _) h2⟩

private theorem stripZeros_split (w : List (Fin 2)) :
    ∃ k, w = stripZeros w ++ List.replicate k 0 := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    rcases ih with ⟨k, hk⟩
    refine @fin2_elim (fun b => ∃ k', b :: bs = stripZeros (b :: bs) ++ List.replicate k' 0) ?_ ?_ b
    · simp only [stripZeros]
      cases hs : stripZeros bs with
      | nil =>
        rw [hs, List.nil_append] at hk
        exact ⟨k + 1, by simp [List.replicate_succ, hk]⟩
      | cons c cs =>
        rw [hs] at hk
        exact ⟨k, by simp [hk]⟩
    · simp only [stripZeros]
      cases hs : stripZeros bs with
      | nil =>
        rw [hs, List.nil_append] at hk
        exact ⟨k, by simp [hk]⟩
      | cons c cs =>
        rw [hs] at hk
        exact ⟨k, by simp [hk]⟩

theorem phiERaw_stripZeros_le (w : List (Fin 2)) : phiERaw (stripZeros w) ≤ phiERaw w := by
  rcases stripZeros_split w with ⟨k, hk⟩
  conv_rhs => rw [hk]
  dsimp only [phiERaw]
  rw [phiERun_append]
  rcases phiERun_replicate_zero (phiERun ⟨0, by decide⟩ 0 (stripZeros w)).1
      (phiERun ⟨0, by decide⟩ 0 (stripZeros w)).2 k with ⟨hst, hacc⟩
  simp only [phiEFlush, hst]
  exact Nat.add_le_add_right hacc _

/-- A canonical bitlist is either empty or ends with `1` (so `stripZeros w = w` and `phiERun` ends at `z = 0`). -/
def EndsOneOrNil (w : List (Fin 2)) : Prop :=
  w = [] ∨ ∃ p, w = p ++ [1]

private theorem stripZeros_append_one_eq (p : List (Fin 2)) : stripZeros (p ++ [1]) = p ++ [1] := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
    refine @fin2_elim (fun b => stripZeros (b :: (bs ++ [1])) = b :: (bs ++ [1])) ?_ ?_ b
    · simp only [stripZeros, ih]
      cases h : bs ++ [1] with
      | nil => exact absurd h (List.append_ne_nil_of_right_ne_nil bs (by decide))
      | cons c cs => rfl
    · simp only [stripZeros, ih]

theorem stripZeros_eq_of_endsOneOrNil {w : List (Fin 2)} (hw : EndsOneOrNil w) :
    stripZeros w = w := by
  rcases hw with rfl | ⟨p, rfl⟩
  · rfl
  · exact stripZeros_append_one_eq p

private theorem phiEBit_one_mod8 (s : Fin 24) : (phiEBit s 1).1.val % 8 = 0 := by
  revert s; decide

theorem phiERun_endsOneOrNil_mod8 {w : List (Fin 2)} (hw : EndsOneOrNil w) :
    (phiERun ⟨0, by decide⟩ 0 w).1.val % 8 = 0 := by
  rcases hw with rfl | ⟨p, rfl⟩
  · decide
  · rw [phiERun_append]
    simp only [phiERun]
    exact phiEBit_one_mod8 _

theorem stripZeros_endsOneOrNil (w : List (Fin 2)) : EndsOneOrNil (stripZeros w) := by
  by_cases h : stripZeros w = []
  · exact Or.inl h
  · exact Or.inr (stripZeros_ne_nil_ends_one w h)

private def gbEdges46 : List (GBState × Fin 2 × Fin 2 × GBState) :=
  [ (.s0,0,0,.s0),(.s0,1,1,.s0),(.s1,0,0,.s2),(.s1,1,0,.s0),(.s2,0,0,.s9),(.s2,1,0,.s5),(.s2,1,0,.s20),
    (.s3,0,1,.s0),(.s3,1,0,.s12),(.s4,0,0,.s1),(.s4,0,0,.s13),(.s4,1,0,.s16),(.s5,0,0,.s6),(.s5,1,0,.s10),
    (.s6,0,0,.s23),(.s7,0,1,.s2),(.s7,1,1,.s0),(.s8,0,0,.s16),(.s8,1,0,.s21),(.s9,1,1,.s4),(.s10,0,0,.s9),
    (.s10,1,0,.s18),(.s11,0,0,.s12),(.s12,0,1,.s6),(.s12,1,1,.s10),(.s13,0,1,.s14),(.s14,0,0,.s15),
    (.s15,0,1,.s10),(.s16,0,1,.s3),(.s16,1,1,.s11),(.s17,0,0,.s21),(.s18,0,1,.s4),(.s19,0,0,.s26),
    (.s19,1,0,.s27),(.s20,0,1,.s7),(.s20,1,1,.s25),(.s21,0,0,.s6),(.s21,1,0,.s10),(.s22,0,0,.s24),
    (.s23,0,1,.s8),(.s23,1,1,.s19),(.s24,0,0,.s10),(.s25,0,0,.s15),(.s26,0,0,.s22),(.s27,0,0,.s8),(.s27,1,0,.s17) ]

private theorem gbStep_mem_gbEdges46 {q1 : GBState} {bi bo : Fin 2} {q2 : GBState}
    (h : GBStep q1 bi bo q2) : (q1, bi, bo, q2) ∈ gbEdges46 := by
  cases h <;> decide

private def phiPotRows2 : GBState → Fin 24 → List (Fin 24 × Int)
  | .s0, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0), (⟨2, by decide⟩, -3), (⟨8, by decide⟩, -5), (⟨10, by decide⟩, -5), (⟨16, by decide⟩, 0)]
    | 1 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, -3), (⟨9, by decide⟩, -5), (⟨11, by decide⟩, -5), (⟨17, by decide⟩, 0)]
    | 2 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, -3), (⟨10, by decide⟩, -5), (⟨12, by decide⟩, -5), (⟨16, by decide⟩, -1), (⟨18, by decide⟩, 0)]
    | 3 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -3), (⟨11, by decide⟩, -5), (⟨13, by decide⟩, -5), (⟨17, by decide⟩, -1), (⟨19, by decide⟩, 0)]
    | 4 => [(⟨4, by decide⟩, 0), (⟨6, by decide⟩, -3), (⟨12, by decide⟩, -5), (⟨14, by decide⟩, -5), (⟨18, by decide⟩, -1), (⟨20, by decide⟩, 0)]
    | 5 => [(⟨5, by decide⟩, 0), (⟨7, by decide⟩, -3), (⟨13, by decide⟩, -5), (⟨15, by decide⟩, -5), (⟨19, by decide⟩, -1), (⟨21, by decide⟩, 0)]
    | 6 => [(⟨6, by decide⟩, 0), (⟨14, by decide⟩, -4), (⟨16, by decide⟩, 1), (⟨17, by decide⟩, -3), (⟨18, by decide⟩, 0), (⟨19, by decide⟩, -4), (⟨20, by decide⟩, -1), (⟨21, by decide⟩, -5), (⟨22, by decide⟩, 0), (⟨23, by decide⟩, -6)]
    | 7 => [(⟨7, by decide⟩, 0), (⟨15, by decide⟩, -4), (⟨16, by decide⟩, -2), (⟨17, by decide⟩, 1), (⟨18, by decide⟩, -3), (⟨19, by decide⟩, 0), (⟨20, by decide⟩, -4), (⟨21, by decide⟩, -1), (⟨22, by decide⟩, -5), (⟨23, by decide⟩, 0)]
    | 8 => [(⟨0, by decide⟩, 0), (⟨2, by decide⟩, 0), (⟨8, by decide⟩, 0), (⟨10, by decide⟩, -1), (⟨16, by decide⟩, 0)]
    | 9 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, 0), (⟨9, by decide⟩, 0), (⟨11, by decide⟩, -1), (⟨17, by decide⟩, 0)]
    | 10 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, 0), (⟨10, by decide⟩, 0), (⟨12, by decide⟩, -1), (⟨16, by decide⟩, -2), (⟨18, by decide⟩, 0)]
    | 11 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, 0), (⟨11, by decide⟩, 0), (⟨13, by decide⟩, -1), (⟨17, by decide⟩, -2), (⟨19, by decide⟩, 0)]
    | 12 => [(⟨4, by decide⟩, 0), (⟨6, by decide⟩, 0), (⟨12, by decide⟩, 0), (⟨14, by decide⟩, -1), (⟨18, by decide⟩, -2), (⟨20, by decide⟩, 0)]
    | 13 => [(⟨5, by decide⟩, 0), (⟨7, by decide⟩, 0), (⟨13, by decide⟩, 0), (⟨15, by decide⟩, -1), (⟨19, by decide⟩, -2), (⟨21, by decide⟩, 0)]
    | 14 => [(⟨6, by decide⟩, 1), (⟨14, by decide⟩, 0), (⟨16, by decide⟩, -1), (⟨18, by decide⟩, -2), (⟨20, by decide⟩, -2), (⟨22, by decide⟩, 0)]
    | 15 => [(⟨7, by decide⟩, 1), (⟨15, by decide⟩, 0), (⟨17, by decide⟩, -1), (⟨19, by decide⟩, -2), (⟨21, by decide⟩, -2), (⟨23, by decide⟩, 0)]
    | 16 => [(⟨0, by decide⟩, -5), (⟨2, by decide⟩, -3), (⟨10, by decide⟩, -3), (⟨16, by decide⟩, 0)]
    | 17 => [(⟨1, by decide⟩, -5), (⟨3, by decide⟩, -3), (⟨11, by decide⟩, -3), (⟨17, by decide⟩, 0)]
    | 18 => [(⟨2, by decide⟩, -5), (⟨4, by decide⟩, -3), (⟨12, by decide⟩, -3), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, 0)]
    | 19 => [(⟨3, by decide⟩, -5), (⟨5, by decide⟩, -3), (⟨13, by decide⟩, -3), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, 0)]
    | 20 => [(⟨4, by decide⟩, -5), (⟨6, by decide⟩, -3), (⟨14, by decide⟩, -3), (⟨16, by decide⟩, -1), (⟨18, by decide⟩, 0), (⟨20, by decide⟩, 0)]
    | 21 => [(⟨5, by decide⟩, -5), (⟨7, by decide⟩, -3), (⟨15, by decide⟩, -3), (⟨17, by decide⟩, -1), (⟨19, by decide⟩, 0), (⟨21, by decide⟩, 0)]
    | 22 => [(⟨6, by decide⟩, -2), (⟨14, by decide⟩, -2), (⟨16, by decide⟩, 1), (⟨17, by decide⟩, -2), (⟨18, by decide⟩, 0), (⟨19, by decide⟩, -3), (⟨20, by decide⟩, 0), (⟨21, by decide⟩, -4), (⟨22, by decide⟩, 0), (⟨23, by decide⟩, -5)]
    | 23 => [(⟨7, by decide⟩, -2), (⟨15, by decide⟩, -2), (⟨16, by decide⟩, -1), (⟨17, by decide⟩, 1), (⟨18, by decide⟩, -2), (⟨19, by decide⟩, 0), (⟨20, by decide⟩, -3), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -4), (⟨23, by decide⟩, 0)]
    | _ => []
  | .s1, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 2 => [(⟨9, by decide⟩, -3)]
    | 9 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -5)]
    | 18 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s2, si => match si.val with
    | 0 => [(⟨2, by decide⟩, 0)]
    | 2 => [(⟨2, by decide⟩, 0), (⟨10, by decide⟩, -1), (⟨16, by decide⟩, 0)]
    | 3 => [(⟨10, by decide⟩, -3)]
    | 10 => [(⟨2, by decide⟩, 0), (⟨10, by decide⟩, -2)]
    | 18 => [(⟨2, by decide⟩, -3), (⟨10, by decide⟩, -5), (⟨16, by decide⟩, 0)]
    | 19 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -2)]
    | _ => []
  | .s3, si => match si.val with
    | 1 => [(⟨8, by decide⟩, -2)]
    | 5 => [(⟨8, by decide⟩, 0)]
    | 6 => [(⟨8, by decide⟩, -3)]
    | 9 => [(⟨8, by decide⟩, -3)]
    | 13 => [(⟨8, by decide⟩, -2)]
    | 17 => [(⟨8, by decide⟩, -1)]
    | 19 => [(⟨0, by decide⟩, -2)]
    | 21 => [(⟨8, by decide⟩, 0)]
    | 22 => [(⟨8, by decide⟩, -2)]
    | _ => []
  | .s4, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 1 => [(⟨8, by decide⟩, -3)]
    | 8 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -2)]
    | 16 => [(⟨0, by decide⟩, -3), (⟨8, by decide⟩, -5)]
    | 17 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s5, si => match si.val with
    | 0 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2), (⟨17, by decide⟩, -1)]
    | _ => []
  | .s6, si => match si.val with
    | 1 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, -2), (⟨8, by decide⟩, -1), (⟨10, by decide⟩, -1), (⟨12, by decide⟩, -2)]
    | 2 => [(⟨8, by decide⟩, -3)]
    | 9 => [(⟨8, by decide⟩, -2)]
    | 17 => [(⟨2, by decide⟩, -4), (⟨4, by decide⟩, -1), (⟨8, by decide⟩, -5), (⟨10, by decide⟩, -4), (⟨12, by decide⟩, -2), (⟨18, by decide⟩, -1)]
    | 18 => [(⟨4, by decide⟩, -3), (⟨8, by decide⟩, -2), (⟨12, by decide⟩, -4)]
    | _ => []
  | .s7, si => match si.val with
    | 1 => [(⟨0, by decide⟩, -1)]
    | 17 => [(⟨0, by decide⟩, -1)]
    | _ => []
  | .s8, si => match si.val with
    | 3 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 4 => [(⟨8, by decide⟩, -3)]
    | 11 => [(⟨8, by decide⟩, -2)]
    | 17 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -3)]
    | 19 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -5)]
    | 20 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s9, si => match si.val with
    | 1 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨13, by decide⟩, -4)]
    | 3 => [(⟨3, by decide⟩, 0), (⟨11, by decide⟩, -1), (⟨17, by decide⟩, 0)]
    | 4 => [(⟨11, by decide⟩, -3)]
    | 5 => [(⟨5, by decide⟩, -2), (⟨9, by decide⟩, 0), (⟨13, by decide⟩, -2)]
    | 6 => [(⟨9, by decide⟩, -3)]
    | 9 => [(⟨9, by decide⟩, -3)]
    | 11 => [(⟨3, by decide⟩, 0), (⟨11, by decide⟩, -2)]
    | 13 => [(⟨9, by decide⟩, 0)]
    | 17 => [(⟨3, by decide⟩, -1), (⟨5, by decide⟩, -2), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -2), (⟨13, by decide⟩, -3), (⟨19, by decide⟩, -2)]
    | 19 => [(⟨3, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -5), (⟨17, by decide⟩, 0)]
    | 20 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -2)]
    | 21 => [(⟨5, by decide⟩, -1), (⟨9, by decide⟩, -3), (⟨13, by decide⟩, -2)]
    | 22 => [(⟨9, by decide⟩, -2)]
    | _ => []
  | .s10, si => match si.val with
    | 0 => [(⟨4, by decide⟩, -3), (⟨8, by decide⟩, -2), (⟨12, by decide⟩, -4)]
    | 4 => [(⟨4, by decide⟩, -2), (⟨8, by decide⟩, 0), (⟨12, by decide⟩, -2)]
    | 5 => [(⟨8, by decide⟩, -3)]
    | 8 => [(⟨8, by decide⟩, -3)]
    | 12 => [(⟨8, by decide⟩, 0)]
    | 16 => [(⟨2, by decide⟩, -1), (⟨4, by decide⟩, -2), (⟨8, by decide⟩, -2), (⟨10, by decide⟩, -2), (⟨12, by decide⟩, -3), (⟨18, by decide⟩, -2)]
    | 18 => [(⟨8, by decide⟩, -2)]
    | 20 => [(⟨4, by decide⟩, -1), (⟨8, by decide⟩, -3), (⟨12, by decide⟩, -2)]
    | 21 => [(⟨8, by decide⟩, -2)]
    | _ => []
  | .s11, si => match si.val with
    | 0 => [(⟨8, by decide⟩, -3)]
    | 16 => [(⟨0, by decide⟩, -3), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s12, si => match si.val with
    | 0 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -1)]
    | 1 => [(⟨9, by decide⟩, -3)]
    | 8 => [(⟨9, by decide⟩, -2)]
    | 16 => [(⟨9, by decide⟩, -5)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s13, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 2 => [(⟨9, by decide⟩, -3)]
    | 9 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -5)]
    | 18 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s14, si => match si.val with
    | 2 => [(⟨8, by decide⟩, 0)]
    | 3 => [(⟨8, by decide⟩, -3)]
    | 10 => [(⟨8, by decide⟩, 0)]
    | 18 => [(⟨8, by decide⟩, -3)]
    | 19 => [(⟨8, by decide⟩, -2)]
    | _ => []
  | .s15, si => match si.val with
    | 3 => [(⟨9, by decide⟩, 0)]
    | 4 => [(⟨9, by decide⟩, -3)]
    | 11 => [(⟨9, by decide⟩, 0)]
    | 17 => [(⟨1, by decide⟩, -2)]
    | 19 => [(⟨9, by decide⟩, -3)]
    | 20 => [(⟨9, by decide⟩, -2)]
    | _ => []
  | .s16, si => match si.val with
    | 0 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | 4 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 5 => [(⟨9, by decide⟩, -3)]
    | 8 => [(⟨9, by decide⟩, -3)]
    | 12 => [(⟨9, by decide⟩, -2)]
    | 16 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | 18 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -3)]
    | 20 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -5)]
    | 21 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s17, si => match si.val with
    | 16 => [(⟨2, by decide⟩, -3), (⟨10, by decide⟩, -4)]
    | _ => []
  | .s18, si => match si.val with
    | 0 => [(⟨9, by decide⟩, -3)]
    | 16 => [(⟨3, by decide⟩, -2), (⟨5, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -3), (⟨13, by decide⟩, -4), (⟨19, by decide⟩, -3)]
    | _ => []
  | .s19, si => match si.val with
    | 0 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -2)]
    | 16 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s20, si => match si.val with
    | 0 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2), (⟨17, by decide⟩, -1)]
    | _ => []
  | .s21, si => match si.val with
    | 0 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, -2), (⟨9, by decide⟩, -1), (⟨11, by decide⟩, -3)]
    | 16 => [(⟨1, by decide⟩, -4), (⟨9, by decide⟩, -4)]
    | 17 => [(⟨3, by decide⟩, -3), (⟨11, by decide⟩, -4)]
    | _ => []
  | .s22, si => match si.val with
    | 2 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -2)]
    | 18 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -2)]
    | _ => []
  | .s23, si => match si.val with
    | 2 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -2), (⟨9, by decide⟩, -1), (⟨11, by decide⟩, -1), (⟨13, by decide⟩, -2)]
    | 3 => [(⟨9, by decide⟩, -3)]
    | 10 => [(⟨9, by decide⟩, -2)]
    | 18 => [(⟨3, by decide⟩, -4), (⟨5, by decide⟩, -1), (⟨9, by decide⟩, -5), (⟨11, by decide⟩, -4), (⟨13, by decide⟩, -2), (⟨19, by decide⟩, -1)]
    | 19 => [(⟨5, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨13, by decide⟩, -4)]
    | _ => []
  | .s24, si => match si.val with
    | 3 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -2)]
    | 19 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | _ => []
  | .s25, si => match si.val with
    | 16 => [(⟨0, by decide⟩, -2)]
    | _ => []
  | .s26, si => match si.val with
    | 1 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s27, si => match si.val with
    | 16 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -3)]
    | _ => []

private def phiPotRows22 : GBState → Fin 24 → List (Fin 24 × Int)
  | .s0, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0), (⟨2, by decide⟩, -3), (⟨8, by decide⟩, -5), (⟨10, by decide⟩, -4), (⟨16, by decide⟩, 0)]
    | 1 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, -3), (⟨9, by decide⟩, -5), (⟨11, by decide⟩, -4), (⟨17, by decide⟩, 0)]
    | 2 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, -3), (⟨10, by decide⟩, -5), (⟨12, by decide⟩, -4), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, 0)]
    | 3 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -3), (⟨11, by decide⟩, -5), (⟨13, by decide⟩, -4), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, 0)]
    | 4 => [(⟨4, by decide⟩, 0), (⟨6, by decide⟩, -3), (⟨12, by decide⟩, -5), (⟨14, by decide⟩, -4), (⟨18, by decide⟩, 0), (⟨20, by decide⟩, 0)]
    | 5 => [(⟨5, by decide⟩, 0), (⟨7, by decide⟩, -3), (⟨13, by decide⟩, -5), (⟨15, by decide⟩, -4), (⟨19, by decide⟩, 0), (⟨21, by decide⟩, 0)]
    | 6 => [(⟨6, by decide⟩, 0), (⟨14, by decide⟩, -3), (⟨16, by decide⟩, 1), (⟨17, by decide⟩, -3), (⟨18, by decide⟩, 0), (⟨19, by decide⟩, -4), (⟨20, by decide⟩, 0), (⟨21, by decide⟩, -5), (⟨22, by decide⟩, 0), (⟨23, by decide⟩, -6)]
    | 7 => [(⟨7, by decide⟩, 0), (⟨15, by decide⟩, -3), (⟨16, by decide⟩, -2), (⟨17, by decide⟩, 1), (⟨18, by decide⟩, -3), (⟨19, by decide⟩, 0), (⟨20, by decide⟩, -4), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -5), (⟨23, by decide⟩, 0)]
    | 8 => [(⟨0, by decide⟩, 0), (⟨2, by decide⟩, 0), (⟨8, by decide⟩, 0), (⟨10, by decide⟩, -1), (⟨16, by decide⟩, 0)]
    | 9 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, 0), (⟨9, by decide⟩, 0), (⟨11, by decide⟩, -1), (⟨17, by decide⟩, 0)]
    | 10 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, 0), (⟨10, by decide⟩, 0), (⟨12, by decide⟩, -1), (⟨16, by decide⟩, -1), (⟨18, by decide⟩, 0)]
    | 11 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, 0), (⟨11, by decide⟩, 0), (⟨13, by decide⟩, -1), (⟨17, by decide⟩, -1), (⟨19, by decide⟩, 0)]
    | 12 => [(⟨4, by decide⟩, 0), (⟨6, by decide⟩, 0), (⟨12, by decide⟩, 0), (⟨14, by decide⟩, -1), (⟨18, by decide⟩, -1), (⟨20, by decide⟩, 0)]
    | 13 => [(⟨5, by decide⟩, 0), (⟨7, by decide⟩, 0), (⟨13, by decide⟩, 0), (⟨15, by decide⟩, -1), (⟨19, by decide⟩, -1), (⟨21, by decide⟩, 0)]
    | 14 => [(⟨6, by decide⟩, 1), (⟨14, by decide⟩, 0), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, -1), (⟨20, by decide⟩, -1), (⟨22, by decide⟩, 0)]
    | 15 => [(⟨7, by decide⟩, 1), (⟨15, by decide⟩, 0), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, -1), (⟨21, by decide⟩, -1), (⟨23, by decide⟩, 0)]
    | 16 => [(⟨0, by decide⟩, -5), (⟨2, by decide⟩, -2), (⟨10, by decide⟩, -3), (⟨16, by decide⟩, 0)]
    | 17 => [(⟨1, by decide⟩, -5), (⟨3, by decide⟩, -2), (⟨11, by decide⟩, -3), (⟨17, by decide⟩, 0)]
    | 18 => [(⟨2, by decide⟩, -5), (⟨4, by decide⟩, -2), (⟨12, by decide⟩, -3), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, 0)]
    | 19 => [(⟨3, by decide⟩, -5), (⟨5, by decide⟩, -2), (⟨13, by decide⟩, -3), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, 0)]
    | 20 => [(⟨4, by decide⟩, -5), (⟨6, by decide⟩, -2), (⟨14, by decide⟩, -3), (⟨16, by decide⟩, -1), (⟨18, by decide⟩, 0), (⟨20, by decide⟩, 0)]
    | 21 => [(⟨5, by decide⟩, -5), (⟨7, by decide⟩, -2), (⟨15, by decide⟩, -3), (⟨17, by decide⟩, -1), (⟨19, by decide⟩, 0), (⟨21, by decide⟩, 0)]
    | 22 => [(⟨6, by decide⟩, -1), (⟨14, by decide⟩, -2), (⟨16, by decide⟩, 1), (⟨17, by decide⟩, -2), (⟨18, by decide⟩, 0), (⟨19, by decide⟩, -3), (⟨20, by decide⟩, 0), (⟨21, by decide⟩, -4), (⟨22, by decide⟩, 0), (⟨23, by decide⟩, -5)]
    | 23 => [(⟨7, by decide⟩, -1), (⟨15, by decide⟩, -2), (⟨16, by decide⟩, -1), (⟨17, by decide⟩, 1), (⟨18, by decide⟩, -2), (⟨19, by decide⟩, 0), (⟨20, by decide⟩, -3), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -4), (⟨23, by decide⟩, 0)]
    | _ => []
  | .s1, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 2 => [(⟨9, by decide⟩, -2)]
    | 9 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -4)]
    | 18 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s2, si => match si.val with
    | 2 => [(⟨2, by decide⟩, 0), (⟨10, by decide⟩, -1), (⟨16, by decide⟩, 0)]
    | 3 => [(⟨10, by decide⟩, -2)]
    | 10 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -2)]
    | 18 => [(⟨2, by decide⟩, -3), (⟨10, by decide⟩, -4), (⟨16, by decide⟩, 0)]
    | 19 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -2)]
    | _ => []
  | .s3, si => match si.val with
    | 1 => [(⟨8, by decide⟩, -1)]
    | 5 => [(⟨8, by decide⟩, 0)]
    | 6 => [(⟨8, by decide⟩, -3)]
    | 9 => [(⟨8, by decide⟩, -2)]
    | 13 => [(⟨8, by decide⟩, -1)]
    | 17 => [(⟨8, by decide⟩, -1)]
    | 19 => [(⟨0, by decide⟩, -2)]
    | 21 => [(⟨8, by decide⟩, 0)]
    | 22 => [(⟨8, by decide⟩, -2)]
    | _ => []
  | .s4, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 1 => [(⟨8, by decide⟩, -2)]
    | 8 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -2)]
    | 16 => [(⟨0, by decide⟩, -3), (⟨8, by decide⟩, -4)]
    | 17 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s5, si => match si.val with
    | 0 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2), (⟨17, by decide⟩, -1)]
    | _ => []
  | .s6, si => match si.val with
    | 1 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, -1), (⟨8, by decide⟩, -1), (⟨10, by decide⟩, -1), (⟨12, by decide⟩, -2)]
    | 2 => [(⟨8, by decide⟩, -3)]
    | 9 => [(⟨8, by decide⟩, -1)]
    | 17 => [(⟨2, by decide⟩, -4), (⟨4, by decide⟩, -1), (⟨8, by decide⟩, -5), (⟨10, by decide⟩, -4), (⟨12, by decide⟩, -2), (⟨18, by decide⟩, -1)]
    | 18 => [(⟨4, by decide⟩, -3), (⟨8, by decide⟩, -2), (⟨12, by decide⟩, -4)]
    | _ => []
  | .s7, si => match si.val with
    | 1 => [(⟨0, by decide⟩, -1)]
    | 17 => [(⟨0, by decide⟩, -1)]
    | _ => []
  | .s8, si => match si.val with
    | 3 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 4 => [(⟨8, by decide⟩, -3)]
    | 11 => [(⟨8, by decide⟩, -1)]
    | 17 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -3)]
    | 19 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -5)]
    | 20 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s9, si => match si.val with
    | 1 => [(⟨5, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨13, by decide⟩, -4)]
    | 3 => [(⟨3, by decide⟩, 0), (⟨11, by decide⟩, -1), (⟨17, by decide⟩, 0)]
    | 4 => [(⟨11, by decide⟩, -2)]
    | 5 => [(⟨5, by decide⟩, -2), (⟨9, by decide⟩, 0), (⟨13, by decide⟩, -2)]
    | 6 => [(⟨9, by decide⟩, -2)]
    | 9 => [(⟨9, by decide⟩, -3)]
    | 11 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -2)]
    | 13 => [(⟨9, by decide⟩, -2)]
    | 17 => [(⟨3, by decide⟩, -1), (⟨5, by decide⟩, -2), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -2), (⟨13, by decide⟩, -3), (⟨19, by decide⟩, -2)]
    | 19 => [(⟨3, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -4), (⟨17, by decide⟩, 0)]
    | 20 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 21 => [(⟨5, by decide⟩, -1), (⟨9, by decide⟩, -3), (⟨13, by decide⟩, -2)]
    | 22 => [(⟨9, by decide⟩, -1)]
    | _ => []
  | .s10, si => match si.val with
    | 0 => [(⟨4, by decide⟩, -3), (⟨8, by decide⟩, -2), (⟨12, by decide⟩, -4)]
    | 2 => [(⟨2, by decide⟩, 0)]
    | 4 => [(⟨4, by decide⟩, -2), (⟨8, by decide⟩, 0), (⟨12, by decide⟩, -2)]
    | 5 => [(⟨8, by decide⟩, -2)]
    | 8 => [(⟨8, by decide⟩, -3)]
    | 12 => [(⟨8, by decide⟩, -2)]
    | 16 => [(⟨2, by decide⟩, -1), (⟨4, by decide⟩, -2), (⟨8, by decide⟩, -2), (⟨10, by decide⟩, -2), (⟨12, by decide⟩, -3), (⟨18, by decide⟩, -2)]
    | 18 => [(⟨8, by decide⟩, -2)]
    | 20 => [(⟨4, by decide⟩, -1), (⟨8, by decide⟩, -3), (⟨12, by decide⟩, -2)]
    | 21 => [(⟨8, by decide⟩, -1)]
    | _ => []
  | .s11, si => match si.val with
    | 0 => [(⟨8, by decide⟩, -3)]
    | 16 => [(⟨0, by decide⟩, -3), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s12, si => match si.val with
    | 0 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -1)]
    | 1 => [(⟨9, by decide⟩, -3)]
    | 8 => [(⟨9, by decide⟩, -1)]
    | 16 => [(⟨9, by decide⟩, -5)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s13, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 2 => [(⟨9, by decide⟩, -2)]
    | 9 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -4)]
    | 18 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s14, si => match si.val with
    | 2 => [(⟨8, by decide⟩, 0)]
    | 3 => [(⟨8, by decide⟩, -2)]
    | 10 => [(⟨8, by decide⟩, -2)]
    | 18 => [(⟨8, by decide⟩, -3)]
    | 19 => [(⟨8, by decide⟩, -1)]
    | _ => []
  | .s15, si => match si.val with
    | 3 => [(⟨9, by decide⟩, 0)]
    | 4 => [(⟨9, by decide⟩, -2)]
    | 11 => [(⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -2)]
    | 19 => [(⟨9, by decide⟩, -3)]
    | 20 => [(⟨9, by decide⟩, -1)]
    | _ => []
  | .s16, si => match si.val with
    | 0 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | 4 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 5 => [(⟨9, by decide⟩, -3)]
    | 8 => [(⟨9, by decide⟩, -2)]
    | 12 => [(⟨9, by decide⟩, -1)]
    | 16 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | 18 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -3)]
    | 20 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -5)]
    | 21 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s17, si => match si.val with
    | 16 => [(⟨2, by decide⟩, -3), (⟨10, by decide⟩, -4)]
    | _ => []
  | .s18, si => match si.val with
    | 0 => [(⟨9, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨5, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -3), (⟨13, by decide⟩, -4), (⟨19, by decide⟩, -3)]
    | _ => []
  | .s19, si => match si.val with
    | 0 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -2)]
    | 16 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s20, si => match si.val with
    | 0 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2), (⟨17, by decide⟩, -1)]
    | _ => []
  | .s21, si => match si.val with
    | 0 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, -2), (⟨9, by decide⟩, -1), (⟨11, by decide⟩, -3)]
    | 16 => [(⟨1, by decide⟩, -4), (⟨9, by decide⟩, -4)]
    | 17 => [(⟨3, by decide⟩, -3), (⟨11, by decide⟩, -4)]
    | _ => []
  | .s22, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0)]
    | 2 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -2)]
    | 18 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -2)]
    | _ => []
  | .s23, si => match si.val with
    | 2 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -1), (⟨9, by decide⟩, -1), (⟨11, by decide⟩, -1), (⟨13, by decide⟩, -2)]
    | 3 => [(⟨9, by decide⟩, -3)]
    | 10 => [(⟨9, by decide⟩, -1)]
    | 18 => [(⟨3, by decide⟩, -4), (⟨5, by decide⟩, -1), (⟨9, by decide⟩, -5), (⟨11, by decide⟩, -4), (⟨13, by decide⟩, -2), (⟨19, by decide⟩, -1)]
    | 19 => [(⟨5, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨13, by decide⟩, -4)]
    | _ => []
  | .s24, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0)]
    | 3 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -2)]
    | 19 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | _ => []
  | .s25, si => match si.val with
    | 16 => [(⟨0, by decide⟩, -2)]
    | _ => []
  | .s26, si => match si.val with
    | 1 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -2)]
    | 17 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s27, si => match si.val with
    | 16 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -3)]
    | _ => []

private def phiPotRows23 : GBState → Fin 24 → List (Fin 24 × Int)
  | .s0, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0), (⟨2, by decide⟩, -3), (⟨8, by decide⟩, -4), (⟨10, by decide⟩, -4), (⟨16, by decide⟩, 0)]
    | 1 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, -3), (⟨9, by decide⟩, -4), (⟨11, by decide⟩, -4), (⟨17, by decide⟩, 0)]
    | 2 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, -3), (⟨10, by decide⟩, -4), (⟨12, by decide⟩, -4), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, 0)]
    | 3 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -3), (⟨11, by decide⟩, -4), (⟨13, by decide⟩, -4), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, 0)]
    | 4 => [(⟨4, by decide⟩, 0), (⟨6, by decide⟩, -3), (⟨12, by decide⟩, -4), (⟨14, by decide⟩, -4), (⟨16, by decide⟩, 1), (⟨18, by decide⟩, 0), (⟨20, by decide⟩, 0)]
    | 5 => [(⟨5, by decide⟩, 0), (⟨7, by decide⟩, -3), (⟨13, by decide⟩, -4), (⟨15, by decide⟩, -4), (⟨17, by decide⟩, 1), (⟨19, by decide⟩, 0), (⟨21, by decide⟩, 0)]
    | 6 => [(⟨6, by decide⟩, 0), (⟨14, by decide⟩, -3), (⟨16, by decide⟩, 2), (⟨17, by decide⟩, -2), (⟨18, by decide⟩, 1), (⟨19, by decide⟩, -3), (⟨20, by decide⟩, 0), (⟨21, by decide⟩, -4), (⟨22, by decide⟩, 0), (⟨23, by decide⟩, -5)]
    | 7 => [(⟨7, by decide⟩, 0), (⟨15, by decide⟩, -3), (⟨16, by decide⟩, -1), (⟨17, by decide⟩, 2), (⟨18, by decide⟩, -2), (⟨19, by decide⟩, 1), (⟨20, by decide⟩, -3), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -4), (⟨23, by decide⟩, 0)]
    | 8 => [(⟨0, by decide⟩, 0), (⟨2, by decide⟩, 0), (⟨8, by decide⟩, 0), (⟨10, by decide⟩, -1), (⟨16, by decide⟩, 0)]
    | 9 => [(⟨1, by decide⟩, 0), (⟨3, by decide⟩, 0), (⟨9, by decide⟩, 0), (⟨11, by decide⟩, -1), (⟨17, by decide⟩, 0)]
    | 10 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, 0), (⟨10, by decide⟩, 0), (⟨12, by decide⟩, -1), (⟨16, by decide⟩, -1), (⟨18, by decide⟩, 0)]
    | 11 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, 0), (⟨11, by decide⟩, 0), (⟨13, by decide⟩, -1), (⟨17, by decide⟩, -1), (⟨19, by decide⟩, 0)]
    | 12 => [(⟨4, by decide⟩, 0), (⟨6, by decide⟩, 0), (⟨12, by decide⟩, 0), (⟨14, by decide⟩, -1), (⟨18, by decide⟩, -1), (⟨20, by decide⟩, 0)]
    | 13 => [(⟨5, by decide⟩, 0), (⟨7, by decide⟩, 0), (⟨13, by decide⟩, 0), (⟨15, by decide⟩, -1), (⟨19, by decide⟩, -1), (⟨21, by decide⟩, 0)]
    | 14 => [(⟨6, by decide⟩, 1), (⟨14, by decide⟩, 0), (⟨16, by decide⟩, 1), (⟨18, by decide⟩, 0), (⟨20, by decide⟩, -1), (⟨22, by decide⟩, 0)]
    | 15 => [(⟨7, by decide⟩, 1), (⟨15, by decide⟩, 0), (⟨17, by decide⟩, 1), (⟨19, by decide⟩, 0), (⟨21, by decide⟩, -1), (⟨23, by decide⟩, 0)]
    | 16 => [(⟨0, by decide⟩, -4), (⟨2, by decide⟩, -2), (⟨10, by decide⟩, -3), (⟨16, by decide⟩, 0)]
    | 17 => [(⟨1, by decide⟩, -4), (⟨3, by decide⟩, -2), (⟨11, by decide⟩, -3), (⟨17, by decide⟩, 0)]
    | 18 => [(⟨2, by decide⟩, -4), (⟨4, by decide⟩, -2), (⟨12, by decide⟩, -3), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, 0)]
    | 19 => [(⟨3, by decide⟩, -4), (⟨5, by decide⟩, -2), (⟨13, by decide⟩, -3), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, 0)]
    | 20 => [(⟨4, by decide⟩, -4), (⟨6, by decide⟩, -2), (⟨14, by decide⟩, -3), (⟨16, by decide⟩, 0), (⟨18, by decide⟩, 0), (⟨20, by decide⟩, 0)]
    | 21 => [(⟨5, by decide⟩, -4), (⟨7, by decide⟩, -2), (⟨15, by decide⟩, -3), (⟨17, by decide⟩, 0), (⟨19, by decide⟩, 0), (⟨21, by decide⟩, 0)]
    | 22 => [(⟨6, by decide⟩, -1), (⟨14, by decide⟩, -2), (⟨16, by decide⟩, 1), (⟨17, by decide⟩, -1), (⟨18, by decide⟩, 0), (⟨19, by decide⟩, -2), (⟨20, by decide⟩, 0), (⟨21, by decide⟩, -3), (⟨22, by decide⟩, 0), (⟨23, by decide⟩, -4)]
    | 23 => [(⟨7, by decide⟩, -1), (⟨15, by decide⟩, -2), (⟨16, by decide⟩, 0), (⟨17, by decide⟩, 1), (⟨18, by decide⟩, -1), (⟨19, by decide⟩, 0), (⟨20, by decide⟩, -2), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -3), (⟨23, by decide⟩, 0)]
    | _ => []
  | .s1, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 2 => [(⟨9, by decide⟩, -2)]
    | 9 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -1)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -4)]
    | 18 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s2, si => match si.val with
    | 2 => [(⟨2, by decide⟩, 0), (⟨10, by decide⟩, -1), (⟨16, by decide⟩, 0)]
    | 3 => [(⟨10, by decide⟩, -2)]
    | 10 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -1)]
    | 18 => [(⟨2, by decide⟩, -3), (⟨10, by decide⟩, -4), (⟨16, by decide⟩, 0)]
    | 19 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -2)]
    | _ => []
  | .s3, si => match si.val with
    | 1 => [(⟨8, by decide⟩, -1)]
    | 3 => [(⟨8, by decide⟩, 0)]
    | 5 => [(⟨8, by decide⟩, 1)]
    | 6 => [(⟨8, by decide⟩, -2)]
    | 9 => [(⟨8, by decide⟩, -2)]
    | 13 => [(⟨8, by decide⟩, 0)]
    | 17 => [(⟨8, by decide⟩, -1)]
    | 19 => [(⟨0, by decide⟩, -1)]
    | 21 => [(⟨8, by decide⟩, 0)]
    | 22 => [(⟨8, by decide⟩, -1)]
    | _ => []
  | .s4, si => match si.val with
    | 0 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 1 => [(⟨8, by decide⟩, -2)]
    | 8 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -1)]
    | 16 => [(⟨0, by decide⟩, -3), (⟨8, by decide⟩, -4)]
    | 17 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -2)]
    | _ => []
  | .s5, si => match si.val with
    | 0 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2), (⟨17, by decide⟩, -1)]
    | _ => []
  | .s6, si => match si.val with
    | 1 => [(⟨2, by decide⟩, 1), (⟨4, by decide⟩, -1), (⟨8, by decide⟩, 0), (⟨10, by decide⟩, 0), (⟨12, by decide⟩, -2)]
    | 2 => [(⟨8, by decide⟩, -2)]
    | 9 => [(⟨2, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 17 => [(⟨2, by decide⟩, -3), (⟨4, by decide⟩, -1), (⟨8, by decide⟩, -4), (⟨10, by decide⟩, -3), (⟨12, by decide⟩, -2), (⟨18, by decide⟩, -1)]
    | 18 => [(⟨4, by decide⟩, -2), (⟨8, by decide⟩, -1), (⟨12, by decide⟩, -3)]
    | _ => []
  | .s7, si => match si.val with
    | 1 => [(⟨0, by decide⟩, -1)]
    | 17 => [(⟨0, by decide⟩, -1)]
    | _ => []
  | .s8, si => match si.val with
    | 1 => [(⟨0, by decide⟩, 0)]
    | 3 => [(⟨0, by decide⟩, 1), (⟨8, by decide⟩, 0)]
    | 4 => [(⟨8, by decide⟩, -2)]
    | 11 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | 17 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -2)]
    | 19 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -4)]
    | 20 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -1)]
    | _ => []
  | .s9, si => match si.val with
    | 1 => [(⟨5, by decide⟩, -2), (⟨9, by decide⟩, -1), (⟨13, by decide⟩, -3)]
    | 3 => [(⟨3, by decide⟩, 0), (⟨11, by decide⟩, -1), (⟨17, by decide⟩, 0)]
    | 4 => [(⟨11, by decide⟩, -2)]
    | 5 => [(⟨5, by decide⟩, -1), (⟨9, by decide⟩, 0), (⟨13, by decide⟩, -1)]
    | 6 => [(⟨9, by decide⟩, -2)]
    | 9 => [(⟨9, by decide⟩, -2)]
    | 11 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -1)]
    | 13 => [(⟨9, by decide⟩, -1)]
    | 17 => [(⟨3, by decide⟩, 0), (⟨5, by decide⟩, -2), (⟨9, by decide⟩, -1), (⟨11, by decide⟩, -1), (⟨13, by decide⟩, -3), (⟨19, by decide⟩, -2)]
    | 19 => [(⟨3, by decide⟩, -3), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -4), (⟨17, by decide⟩, 0)]
    | 20 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 21 => [(⟨5, by decide⟩, 0), (⟨9, by decide⟩, -3), (⟨13, by decide⟩, -1)]
    | 22 => [(⟨9, by decide⟩, -1)]
    | _ => []
  | .s10, si => match si.val with
    | 0 => [(⟨4, by decide⟩, -2), (⟨8, by decide⟩, -1), (⟨12, by decide⟩, -3)]
    | 4 => [(⟨4, by decide⟩, -1), (⟨8, by decide⟩, 0), (⟨12, by decide⟩, -1)]
    | 5 => [(⟨8, by decide⟩, -2)]
    | 8 => [(⟨8, by decide⟩, -2)]
    | 12 => [(⟨8, by decide⟩, -1)]
    | 16 => [(⟨2, by decide⟩, 0), (⟨4, by decide⟩, -2), (⟨8, by decide⟩, -1), (⟨10, by decide⟩, -1), (⟨12, by decide⟩, -3), (⟨18, by decide⟩, -2)]
    | 18 => [(⟨8, by decide⟩, -2)]
    | 20 => [(⟨4, by decide⟩, 0), (⟨8, by decide⟩, -3), (⟨12, by decide⟩, -1)]
    | 21 => [(⟨8, by decide⟩, -1)]
    | _ => []
  | .s11, si => match si.val with
    | 0 => [(⟨8, by decide⟩, -2)]
    | 16 => [(⟨0, by decide⟩, -2), (⟨8, by decide⟩, -1)]
    | _ => []
  | .s12, si => match si.val with
    | 0 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, 0)]
    | 1 => [(⟨9, by decide⟩, -2)]
    | 8 => [(⟨9, by decide⟩, -1)]
    | 16 => [(⟨9, by decide⟩, -4)]
    | 17 => [(⟨1, by decide⟩, -2), (⟨9, by decide⟩, -1)]
    | _ => []
  | .s13, si => match si.val with
    | 1 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 2 => [(⟨9, by decide⟩, -2)]
    | 9 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -1)]
    | 17 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -4)]
    | 18 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []
  | .s14, si => match si.val with
    | 2 => [(⟨8, by decide⟩, 0)]
    | 3 => [(⟨8, by decide⟩, -2)]
    | 10 => [(⟨8, by decide⟩, -1)]
    | 18 => [(⟨8, by decide⟩, -3)]
    | 19 => [(⟨8, by decide⟩, -1)]
    | _ => []
  | .s15, si => match si.val with
    | 3 => [(⟨9, by decide⟩, 0)]
    | 4 => [(⟨9, by decide⟩, -2)]
    | 11 => [(⟨9, by decide⟩, -1)]
    | 17 => [(⟨1, by decide⟩, -2)]
    | 19 => [(⟨9, by decide⟩, -3)]
    | 20 => [(⟨9, by decide⟩, -1)]
    | _ => []
  | .s16, si => match si.val with
    | 0 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | 2 => [(⟨1, by decide⟩, 0)]
    | 4 => [(⟨1, by decide⟩, 1), (⟨9, by decide⟩, 0)]
    | 5 => [(⟨9, by decide⟩, -2)]
    | 8 => [(⟨9, by decide⟩, -2)]
    | 12 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 16 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | 18 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 20 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -4)]
    | 21 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -1)]
    | _ => []
  | .s17, si => match si.val with
    | 16 => [(⟨2, by decide⟩, -2), (⟨10, by decide⟩, -3)]
    | _ => []
  | .s18, si => match si.val with
    | 0 => [(⟨9, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨5, by decide⟩, -2), (⟨9, by decide⟩, -2), (⟨11, by decide⟩, -2), (⟨13, by decide⟩, -3), (⟨19, by decide⟩, -3)]
    | _ => []
  | .s19, si => match si.val with
    | 0 => [(⟨0, by decide⟩, -1), (⟨8, by decide⟩, -1)]
    | 16 => [(⟨0, by decide⟩, 0), (⟨8, by decide⟩, -1)]
    | _ => []
  | .s20, si => match si.val with
    | 0 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2)]
    | 16 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -2), (⟨17, by decide⟩, -1)]
    | _ => []
  | .s21, si => match si.val with
    | 0 => [(⟨1, by decide⟩, 1), (⟨3, by decide⟩, -1), (⟨9, by decide⟩, 0), (⟨11, by decide⟩, -2)]
    | 8 => [(⟨1, by decide⟩, 0)]
    | 16 => [(⟨1, by decide⟩, -3), (⟨9, by decide⟩, -3)]
    | 17 => [(⟨3, by decide⟩, -2), (⟨11, by decide⟩, -3)]
    | _ => []
  | .s22, si => match si.val with
    | 2 => [(⟨2, by decide⟩, -1), (⟨10, by decide⟩, -1)]
    | 18 => [(⟨2, by decide⟩, 0), (⟨10, by decide⟩, -1)]
    | _ => []
  | .s23, si => match si.val with
    | 0 => [(⟨3, by decide⟩, 0)]
    | 2 => [(⟨3, by decide⟩, 1), (⟨5, by decide⟩, -1), (⟨9, by decide⟩, 0), (⟨11, by decide⟩, 0), (⟨13, by decide⟩, -2)]
    | 3 => [(⟨9, by decide⟩, -2)]
    | 10 => [(⟨3, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | 18 => [(⟨3, by decide⟩, -3), (⟨5, by decide⟩, -1), (⟨9, by decide⟩, -4), (⟨11, by decide⟩, -3), (⟨13, by decide⟩, -2), (⟨19, by decide⟩, -1)]
    | 19 => [(⟨5, by decide⟩, -2), (⟨9, by decide⟩, -1), (⟨13, by decide⟩, -3)]
    | _ => []
  | .s24, si => match si.val with
    | 3 => [(⟨3, by decide⟩, -1), (⟨11, by decide⟩, -1)]
    | 19 => [(⟨3, by decide⟩, 0), (⟨11, by decide⟩, -1)]
    | _ => []
  | .s25, si => match si.val with
    | 16 => [(⟨0, by decide⟩, -2)]
    | _ => []
  | .s26, si => match si.val with
    | 1 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -1)]
    | 17 => [(⟨1, by decide⟩, 0), (⟨9, by decide⟩, -1)]
    | _ => []
  | .s27, si => match si.val with
    | 16 => [(⟨1, by decide⟩, -1), (⟨9, by decide⟩, -2)]
    | _ => []


private def lookupPair (k : Fin 24) : List (Fin 24 × Int) → Option Int
  | [] => none
  | (k', v) :: rest => if k = k' then some v else lookupPair k rest

private theorem mem_of_lookupPair_eq_some {k : Fin 24} {v : Int} {l : List (Fin 24 × Int)}
    (h : lookupPair k l = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [lookupPair] at h
    split at h
    · rename_i heq
      cases h
      subst heq
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private def lookupPot (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (q : GBState) (si so : Fin 24) : Option Int :=
  lookupPair so (rows q si)

private def allFin24 : List (Fin 24) := List.finRange 24

private def checkPhiPotEdge (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (q1 : GBState) (bi bo : Fin 2) (q2 : GBState) : Bool :=
  allFin24.all fun si =>
    let ri := phiEBit si bi
    (rows q1 si).all fun (so, d) =>
      let ro := phiEBit so bo
      match lookupPot rows q2 ri.1 ro.1 with
      | none => false
      | some d2 => decide (d + (ro.2 : Int) - (ri.2 : Int) ≤ d2)

private def checkPhiPotAll (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (q0 : GBState) (so0 : Fin 24) (w0 : Int) : Bool :=
  (match lookupPot rows q0 ⟨0, by decide⟩ so0 with
   | some d0 => decide (w0 ≤ d0)
   | none => false) &&
  gbEdges46.all (fun e => checkPhiPotEdge rows e.1 e.2.1 e.2.2.1 e.2.2.2) &&
  ([⟨0, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩] : List (Fin 24)).all fun si =>
    (rows .s0 si).all fun (so, d) =>
      decide (d + (phiEFlush so : Int) - (phiEFlush si : Int) ≤ 0)

private theorem checkPhiPotAll_2 : checkPhiPotAll phiPotRows2 .s2 ⟨2, by decide⟩ 0 = true := by decide
private theorem checkPhiPotAll_22 : checkPhiPotAll phiPotRows22 .s22 ⟨0, by decide⟩ 0 = true := by decide
private theorem checkPhiPotAll_23 : checkPhiPotAll phiPotRows23 .s23 ⟨3, by decide⟩ 0 = true := by decide

private theorem phiE_gbRun_pot (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (hedge : ∀ q1 bi bo q2, GBStep q1 bi bo q2 →
      ∀ si so d, lookupPot rows q1 si so = some d →
        ∃ d2, lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 = some d2 ∧
          d + ((phiEBit so bo).2 : Int) - ((phiEBit si bi).2 : Int) ≤ d2)
    {q qf : GBState} {w out : List (Fin 2)} (hrun : GBRun q w out qf) :
    ∀ (si so : Fin 24) (acci acco : ℕ) (d : Int), lookupPot rows q si so = some d →
      (acco : Int) - (acci : Int) ≤ d →
      ∃ df, lookupPot rows qf (phiERun si acci w).1 (phiERun so acco out).1 = some df ∧
        ((phiERun so acco out).2 : Int) - ((phiERun si acci w).2 : Int) ≤ df := by
  induction hrun with
  | nil st =>
    intro si so acci acco d hlk hle
    exact ⟨d, hlk, hle⟩
  | cons he hrest ih =>
    intro si so acci acco d hlk hle
    rcases hedge _ _ _ _ he si so d hlk with ⟨d2, hlk2, hd2⟩
    simp only [phiERun]
    apply ih _ _ _ _ d2 hlk2
    omega

private theorem phiE_of_checkPhiPotAll (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (q0 : GBState) (pref : List (Fin 2)) (so0 : Fin 24) (w0 : ℕ)
    (hpref : phiERun ⟨0, by decide⟩ 0 pref = (so0, w0))
    (hchk : checkPhiPotAll rows q0 so0 (w0 : Int) = true)
    {w out : List (Fin 2)} (hw : EndsOneOrNil w) (hrun : GBRun q0 w out .s0) :
    phiERaw (pref ++ out) ≤ phiERaw w := by
  simp only [checkPhiPotAll, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hinit, hall⟩, hexit⟩
  have hinit' : ∃ d0, lookupPot rows q0 ⟨0, by decide⟩ so0 = some d0 ∧ (w0 : Int) ≤ d0 := by
    cases h : lookupPot rows q0 ⟨0, by decide⟩ so0 with
    | none => rw [h] at hinit; cases hinit
    | some d0 => rw [h] at hinit; exact ⟨d0, rfl, of_decide_eq_true hinit⟩
  have hedge : ∀ q1 bi bo q2, GBStep q1 bi bo q2 →
      ∀ si so d, lookupPot rows q1 si so = some d →
        ∃ d2, lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 = some d2 ∧
          d + ((phiEBit so bo).2 : Int) - ((phiEBit si bi).2 : Int) ≤ d2 := by
    intro q1 bi bo q2 he si so d hlk
    have hmem := gbStep_mem_gbEdges46 he
    have hechk := List.all_eq_true.mp hall _ hmem
    simp only [checkPhiPotEdge] at hechk
    have hsichk := List.all_eq_true.mp hechk si (List.mem_finRange si)
    have hpair := mem_of_lookupPair_eq_some hlk
    have hpchk := List.all_eq_true.mp hsichk (so, d) hpair
    dsimp only at hpchk
    cases h2 : lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 with
    | none => rw [h2] at hpchk; cases hpchk
    | some d2 => rw [h2] at hpchk; exact ⟨d2, rfl, of_decide_eq_true hpchk⟩
  rcases hinit' with ⟨d0, hlk0, hd0⟩
  rcases phiE_gbRun_pot rows hedge hrun ⟨0, by decide⟩ so0 0 w0 d0 hlk0 (by omega) with ⟨df, hlkf, hdf⟩
  have hmod8 := phiERun_endsOneOrNil_mod8 hw
  have hsi_mem : (phiERun ⟨0, by decide⟩ 0 w).1 ∈ ([⟨0, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩] : List (Fin 24)) := by
    have hlt := (phiERun ⟨0, by decide⟩ 0 w).1.isLt
    have hcases : (phiERun ⟨0, by decide⟩ 0 w).1.val = 0 ∨
        (phiERun ⟨0, by decide⟩ 0 w).1.val = 8 ∨
        (phiERun ⟨0, by decide⟩ 0 w).1.val = 16 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with h0 | h8 | h16
    · left; exact Fin.ext h0
    · right; left; exact Fin.ext h8
    · right; right; exact Fin.ext h16
  have hex1 := List.all_eq_true.mp hexit _ hsi_mem
  have hex2 := List.all_eq_true.mp hex1 _ (mem_of_lookupPair_eq_some hlkf)
  have hfl : df + (phiEFlush (phiERun so0 w0 out).1 : Int) -
      (phiEFlush (phiERun ⟨0, by decide⟩ 0 w).1 : Int) ≤ 0 := of_decide_eq_true hex2
  dsimp only [phiERaw]
  rw [phiERun_append, hpref]
  dsimp only
  omega

/-- **EXACT UNIVERSAL `Φ_E` MONOTONICITY ON ALL OF `G_bounce` (`s2`, `s22`, `s23`)**:
For every canonical (`EndsOneOrNil`) word `w`, every `GBounceRel w w'` step satisfies `phiE w' ≤ phiE w`! -/
theorem phiE_gbounce_le {w w' : List (Fin 2)} (hw : EndsOneOrNil w) (h : GBounceRel w w') :
    phiE w' ≤ phiE w := by
  rcases h with ⟨st0, pref, out, hst, hrun, rfl, _⟩
  have hraw : phiERaw (pref ++ out) ≤ phiERaw w := by
    cases st0 with
    | s2 =>
      cases hst
      exact phiE_of_checkPhiPotAll phiPotRows2 .s2 [0, 0] ⟨2, by decide⟩ 0 rfl checkPhiPotAll_2 hw hrun
    | s22 =>
      cases hst
      exact phiE_of_checkPhiPotAll phiPotRows22 .s22 [0, 0, 0, 1] ⟨0, by decide⟩ 0 rfl checkPhiPotAll_22 hw hrun
    | s23 =>
      cases hst
      exact phiE_of_checkPhiPotAll phiPotRows23 .s23 [0, 0, 0] ⟨3, by decide⟩ 0 rfl checkPhiPotAll_23 hw hrun
    | _ => cases hst
  dsimp only [phiE]
  rw [stripZeros_eq_of_endsOneOrNil hw]
  exact Nat.le_trans (phiERaw_stripZeros_le (stripZeros (pref ++ out)))
    (Nat.le_trans (phiERaw_stripZeros_le (pref ++ out)) hraw)


/-- **GENERAL `ΔΦ_E == 0` TIGHT-SUBGRAPH PEELING REDUCTION FOR `E1=31`**:
Because `phiE w' ≤ phiE w` on EVERY `GBounceRel` step over canonical (`EndsOneOrNil`) words,
proving well-foundedness of `GBounceRel` restricted to `EndsOneOrNil w ∧ phiE w' = phiE w`
immediately proves `∀ Z, EmpRReachableGB (enc31 ⟨.mAL, [], Z⟩)`. -/
theorem bounce_terminates_of_phiE_tight_wf
    (hwf : WellFounded (fun w' w => EndsOneOrNil w ∧ GBounceRel w w' ∧ phiE w' = phiE w)) :
    ∀ Z : List ℕ, EmpRReachableGB (enc31 ⟨.mAL, [], Z⟩) := by
  apply bounce_terminates_of_gbounce_wf
  have hMain : ∀ a : ℕ, ∀ w : List (Fin 2), EndsOneOrNil w → phiE w = a →
      Acc (fun w' w => GBounceRel w w') w := by
    intro a
    induction a using Nat.lt_wfRel.wf.induction with
    | h a ihPhi =>
      intro w
      induction w using hwf.induction with
      | h w ihTight =>
        intro hend hphi
        refine Acc.intro _ (fun w1 hrel1 => ?_)
        have hend1 : EndsOneOrNil w1 := by
          rcases hrel1 with ⟨_, _, _, _, _, rfl, _⟩
          exact stripZeros_endsOneOrNil _
        have hle := phiE_gbounce_le hend hrel1
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact ihTight w1 ⟨hend, hrel1, heq⟩ hend1 (heq.trans hphi)
        · rw [hphi] at hlt
          exact ihPhi (phiE w1) hlt w1 hend1 rfl
  refine ⟨fun w0 => Acc.intro w0 (fun w1 h1 => ?_)⟩
  have hend1 : EndsOneOrNil w1 := by
    rcases h1 with ⟨_, _, _, _, _, rfl, _⟩
    exact stripZeros_endsOneOrNil _
  exact hMain (phiE w1) w1 hend1 rfl

/-! ## 13. Complete Closing Proof of `E1=31` (`Theorem L2-10`: `phiE_tight_wf` & `bounce_terminates_gb`)

Proves `WellFounded (fun w' w => EndsOneOrNil w ∧ GBounceRel w w' ∧ phiE w' = phiE w)` over ALL
`List (Fin 2)` words (`s2`, `s22`, `s23`; zero `Image^3` assumption) via:
1. Unified `.s0` tight-suffix table `canTightS0` certifying all 4 local exit invariants (zero
   trailing-0 stripping, right-of-exit parity invariance, strict 3-valued exit rank jump
   `ρ ∈ {0, 1, 2}`, and the `[0, 1, 0, 0, 0, 1]` drop on `ρ_out = 1`) directly from
   `phiPotRows{2, 22, 23}`.
2. Case A (`lim inf rb < ∞`): `ρ(w_t, R*) ∈ {0, 1, 2}` jumps strictly on every visit to `R*`.
3. Case B (`lim inf rb = ∞`): bounded monotone `minW(R)` stabilizes, forcing a 22-bit zero-weight
   window around the last minimum `rb(t*) = R*` (`208` zero-weight paths checked by `decide`),
   which forces `ρ_out = 1` before `[0, 1, 0, 0, 0, 1]`, contradicting the local exit invariant.
-/

private theorem phiERun_acc (s : Fin 24) (acc : ℕ) (w : List (Fin 2)) :
    phiERun s acc w = ((phiERun s 0 w).1, acc + (phiERun s 0 w).2) := by
  induction w generalizing s acc with
  | nil => simp [phiERun]
  | cons b bs ih =>
    simp only [phiERun]
    rw [ih (phiEBit s b).1 (acc + (phiEBit s b).2), ih (phiEBit s b).1 (0 + (phiEBit s b).2)]
    ext
    · rfl
    · simp; omega

private theorem phiERun_snd_append (s : Fin 24) (u v : List (Fin 2)) :
    (phiERun s 0 (u ++ v)).2 = (phiERun s 0 u).2 + (phiERun (phiERun s 0 u).1 0 v).2 := by
  rw [phiERun_append, phiERun_acc]

private theorem phiEBit_zodd_congr (s1 s2 : Fin 24) (b : Fin 2)
    (h : s1.val % 8 % 2 = s2.val % 8 % 2) :
    (phiEBit s1 b).1.val % 8 % 2 = (phiEBit s2 b).1.val % 8 % 2 := by
  revert s1 s2 b h; decide

private theorem phiERun_zodd_congr (s1 s2 : Fin 24) (a1 a2 : ℕ) (v : List (Fin 2))
    (h : s1.val % 8 % 2 = s2.val % 8 % 2) :
    (phiERun s1 a1 v).1.val % 8 % 2 = (phiERun s2 a2 v).1.val % 8 % 2 := by
  induction v generalizing s1 s2 a1 a2 with
  | nil => exact h
  | cons b bs ih =>
    simp only [phiERun]
    exact ih _ _ _ _ (phiEBit_zodd_congr s1 s2 b h)

private theorem phiERun_zodd_of_mem_one (s1 s2 : Fin 24) (a1 a2 : ℕ) (v : List (Fin 2))
    (h1 : (1 : Fin 2) ∈ v) :
    (phiERun s1 a1 v).1.val % 8 % 2 = (phiERun s2 a2 v).1.val % 8 % 2 := by
  induction v generalizing s1 s2 a1 a2 with
  | nil => cases h1
  | cons b bs ih =>
    simp only [phiERun]
    rcases List.mem_cons.mp h1 with rfl | hmem
    · exact phiERun_zodd_congr _ _ _ _ bs (by rw [phiEBit_one_mod8, phiEBit_one_mod8])
    · exact ih _ _ _ _ hmem

private theorem phiEBit_zero_st1 (s : Fin 24) (b : Fin 2)
    (hst : s.val / 8 = 1) (hw : (phiEBit s b).2 = 0) :
    (phiEBit s b).1.val / 8 = 1 := by
  revert s b hst hw; decide

private def exitRank (zodd : ℕ) (b : Fin 2) : ℕ :=
  if zodd = 1 then (if b = 1 then 0 else 1) else (if b = 1 then 2 else 3)

private def bitR (w : List (Fin 2)) (k : ℕ) : Fin 2 :=
  (w.reverse[k]?).getD 0

private def zOddR (w : List (Fin 2)) (k : ℕ) : ℕ :=
  (phiERun ⟨0, by decide⟩ 0 (w.take (w.length - 1 - k))).1.val % 8 % 2

private def exitRankR (w : List (Fin 2)) (k : ℕ) : ℕ :=
  exitRank (zOddR w k) (bitR w k)

private def canTightS0 (si : Fin 24) : List (Fin 24) :=
  match si.val with
  | 0 => [⟨0, by decide⟩, ⟨16, by decide⟩]
  | 1 => [⟨1, by decide⟩, ⟨17, by decide⟩]
  | 2 => [⟨2, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩]
  | 3 => [⟨3, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩]
  | 4 => [⟨4, by decide⟩, ⟨16, by decide⟩, ⟨20, by decide⟩]
  | 5 => [⟨5, by decide⟩, ⟨17, by decide⟩, ⟨21, by decide⟩]
  | 6 => [⟨6, by decide⟩, ⟨16, by decide⟩, ⟨22, by decide⟩]
  | 7 => [⟨7, by decide⟩, ⟨17, by decide⟩, ⟨23, by decide⟩]
  | 8 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨16, by decide⟩]
  | 9 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩]
  | 10 => [⟨4, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩]
  | 11 => [⟨5, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩]
  | 12 => [⟨6, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
  | 13 => [⟨7, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩]
  | 14 => [⟨6, by decide⟩, ⟨14, by decide⟩]
  | 15 => [⟨7, by decide⟩, ⟨15, by decide⟩]
  | 16 => [⟨16, by decide⟩]
  | 17 => [⟨17, by decide⟩]
  | 18 => [⟨16, by decide⟩, ⟨18, by decide⟩]
  | 19 => [⟨17, by decide⟩, ⟨19, by decide⟩]
  | 20 => [⟨20, by decide⟩]
  | 21 => [⟨21, by decide⟩]
  | 22 => [⟨22, by decide⟩]
  | 23 => [⟨23, by decide⟩]
  | _ => []

private def isCanTightS0 (si so : Fin 24) : Bool :=
  (canTightS0 si).elem so

private def isTightS0Word (rows : GBState → Fin 24 → List (Fin 24 × Int)) :
    Fin 24 → Fin 24 → Int → List (Fin 2) → Bool
  | _, _, _, [] => true
  | si, so, d, b :: bs =>
    let ri := phiEBit si b
    let ro := phiEBit so b
    match lookupPot rows .s0 ri.1 ro.1 with
    | none => false
    | some d2 =>
      decide (d + (ro.2 : Int) - (ri.2 : Int) = d2) &&
      isTightS0Word rows ri.1 ro.1 d2 bs

private def checkCanTightClosed (rows : GBState → Fin 24 → List (Fin 24 × Int)) : Bool :=
  allFin24.all fun si =>
    (rows .s0 si).all fun (so, d) =>
      (if si.val % 8 = 0 ∧ d + (phiEFlush so : Int) - (phiEFlush si : Int) = 0 then
        isCanTightS0 si so else true) &&
      ([0, 1] : List (Fin 2)).all fun b =>
        let ri := phiEBit si b
        let ro := phiEBit so b
        match lookupPot rows .s0 ri.1 ro.1 with
        | none => true
        | some d2 =>
          if d + (ro.2 : Int) - (ri.2 : Int) = d2 ∧ isCanTightS0 ri.1 ro.1 = true then
            isCanTightS0 si so
          else true

private def gbExitEdges3 : List (GBState × Fin 2 × Fin 2) :=
  [(.s1, 1, 0), (.s3, 0, 1), (.s7, 1, 1)]

private def checkTightExitRows (rows : GBState → Fin 24 → List (Fin 24 × Int)) : Bool :=
  gbExitEdges3.all fun (qe, bi, bo) =>
    allFin24.all fun si =>
      (rows qe si).all fun (so, d1) =>
        let ri := phiEBit si bi
        let ro := phiEBit so bo
        match lookupPot rows .s0 ri.1 ro.1 with
        | none => true
        | some d2 =>
          if d1 + (ro.2 : Int) - (ri.2 : Int) = d2 ∧ isCanTightS0 ri.1 ro.1 = true then
            let r_in := exitRank (si.val % 8 % 2) bi
            let r_out := exitRank (so.val % 8 % 2) bo
            (if ri.1.val % 8 = 0 ∧ d2 + (phiEFlush ro.1 : Int) - (phiEFlush ri.1 : Int) = 0 then
              decide (bo = 1) else true) &&
            decide (ri.1.val % 8 % 2 = ro.1.val % 8 % 2) &&
            decide (r_in < r_out ∧ (r_out = 1 ∨ r_out = 2)) &&
            (if r_out = 1 then !(isTightS0Word rows ri.1 ro.1 d2 [0, 1, 0, 0, 0, 1]) else true)
          else true

private theorem checkCanTightClosed_2 : checkCanTightClosed phiPotRows2 = true := by decide
private theorem checkCanTightClosed_22 : checkCanTightClosed phiPotRows22 = true := by decide
private theorem checkCanTightClosed_23 : checkCanTightClosed phiPotRows23 = true := by decide

private theorem checkTightExitRows_2 : checkTightExitRows phiPotRows2 = true := by decide
private theorem checkTightExitRows_22 : checkTightExitRows phiPotRows22 = true := by decide
private theorem checkTightExitRows_23 : checkTightExitRows phiPotRows23 = true := by decide

private theorem gbRun_s0_eq_both_aux {q qf : GBState} {w out : List (Fin 2)}
    (h : GBRun q w out qf) (hq : q = .s0) : out = w ∧ qf = .s0 := by
  induction h with
  | nil st => subst hq; exact ⟨rfl, rfl⟩
  | cons he hrest ih =>
    subst hq
    cases he with
    | e0 =>
      rcases ih rfl with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | e1 =>
      rcases ih rfl with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem gbRun_s0_eq_both {w out : List (Fin 2)} {qf : GBState}
    (h : GBRun .s0 w out qf) : out = w ∧ qf = .s0 :=
  gbRun_s0_eq_both_aux h rfl

private theorem gbRun_split_exit_aux {q0 qf : GBState} {w out : List (Fin 2)}
    (h : GBRun q0 w out qf) (hq0 : q0 ≠ .s0) (hqf : qf = .s0) :
    ∃ qe bi bo u uo suf,
      qe ≠ .s0 ∧ GBStep qe bi bo .s0 ∧ GBRun q0 u uo qe ∧
      w = u ++ bi :: suf ∧ out = uo ++ bo :: suf ∧ uo.length = u.length := by
  induction h with
  | nil st => exact absurd hqf hq0
  | @cons st1 st2 _ ib ob ws os he hrest ih =>
    subst hqf
    by_cases hs2 : st2 = .s0
    · subst hs2
      rcases gbRun_s0_eq_both hrest with ⟨hwo, _⟩
      exact ⟨st1, ib, ob, [], [], ws, hq0, he, GBRun.nil st1, rfl, by rw [hwo]; rfl, rfl⟩
    · rcases ih hs2 rfl with ⟨qe, bi, bo, u, uo, suf, hqe, hstep, hru, hw, ho, hlen⟩
      exact ⟨qe, bi, bo, ib :: u, ob :: uo, suf, hqe, hstep, GBRun.cons he hru,
        by simp [hw], by simp [ho], by simp [hlen]⟩

private theorem gbRun_split_exit {q0 : GBState} {w out : List (Fin 2)}
    (hq0 : q0 ≠ .s0) (h : GBRun q0 w out .s0) :
    ∃ qe bi bo u uo suf,
      qe ≠ .s0 ∧ GBStep qe bi bo .s0 ∧ GBRun q0 u uo qe ∧
      w = u ++ bi :: suf ∧ out = uo ++ bo :: suf ∧ uo.length = u.length :=
  gbRun_split_exit_aux h hq0 rfl

private theorem gbStep_to_s0_mem {qe : GBState} {bi bo : Fin 2}
    (hqe : qe ≠ .s0) (h : GBStep qe bi bo .s0) :
    (qe, bi, bo) ∈ gbExitEdges3 := by
  cases h <;> first | exact absurd rfl hqe | decide

private theorem phiE_gbRun_pot_slack (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (hedge : ∀ q1 bi bo q2, GBStep q1 bi bo q2 →
      ∀ si so d, lookupPot rows q1 si so = some d →
        ∃ d2, lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 = some d2 ∧
          d + ((phiEBit so bo).2 : Int) - ((phiEBit si bi).2 : Int) ≤ d2)
    {q qf : GBState} {w out : List (Fin 2)} (hrun : GBRun q w out qf) :
    ∀ (si so : Fin 24) (d : Int), lookupPot rows q si so = some d →
      ∃ df, lookupPot rows qf (phiERun si 0 w).1 (phiERun so 0 out).1 = some df ∧
        d + ((phiERun so 0 out).2 : Int) - ((phiERun si 0 w).2 : Int) ≤ df := by
  induction hrun with
  | nil st => intro si so d hlk; exact ⟨d, hlk, by simp [phiERun]⟩
  | cons he hrest ih =>
    intro si so d hlk
    rcases hedge _ _ _ _ he si so d hlk with ⟨d2, hlk2, hd2⟩
    rcases ih _ _ d2 hlk2 with ⟨df, hlkf, hdf⟩
    refine ⟨df, ?_, ?_⟩
    · dsimp only [phiERun]
      rw [phiERun_acc (phiEBit si _).1 (0 + (phiEBit si _).2),
          phiERun_acc (phiEBit so _).1 (0 + (phiEBit so _).2)]
      exact hlkf
    · dsimp only [phiERun]
      rw [phiERun_acc (phiEBit si _).1 (0 + (phiEBit si _).2),
          phiERun_acc (phiEBit so _).1 (0 + (phiEBit so _).2)]
      dsimp only; push_cast; omega

private theorem phiE_s0_run_tight (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (hedge : ∀ q1 bi bo q2, GBStep q1 bi bo q2 →
      ∀ si so d, lookupPot rows q1 si so = some d →
        ∃ d2, lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 = some d2 ∧
          d + ((phiEBit so bo).2 : Int) - ((phiEBit si bi).2 : Int) ≤ d2)
    (hclosed : checkCanTightClosed rows = true)
    (hexit : ∀ si so d, si.val % 8 = 0 → lookupPot rows .s0 si so = some d →
      d + (phiEFlush so : Int) - (phiEFlush si : Int) ≤ 0)
    (suf : List (Fin 2)) (si so : Fin 24) (d : Int)
    (hlk : lookupPot rows .s0 si so = some d)
    (hmod8 : (phiERun si 0 suf).1.val % 8 = 0)
    (htight : d + ((phiERun so 0 suf).2 : Int) + (phiEFlush (phiERun so 0 suf).1 : Int) =
      ((phiERun si 0 suf).2 : Int) + (phiEFlush (phiERun si 0 suf).1 : Int)) :
    isCanTightS0 si so = true ∧
    (∀ p r, suf = p ++ r → isTightS0Word rows si so d p = true) := by
  induction suf generalizing si so d with
  | nil =>
    simp only [phiERun] at hmod8 htight
    have hfl : d + (phiEFlush so : Int) - (phiEFlush si : Int) = 0 := by omega
    have hcan : isCanTightS0 si so = true := by
      have h1 := List.all_eq_true.mp hclosed si (List.mem_finRange si)
      have h2 := List.all_eq_true.mp h1 (so, d) (mem_of_lookupPair_eq_some hlk)
      simp only [Bool.and_eq_true] at h2
      have h2a := h2.1
      rw [if_pos ⟨hmod8, hfl⟩] at h2a
      exact h2a
    refine ⟨hcan, fun p r hpr => ?_⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hpr
  | cons b bs ih =>
    have hstep0 : GBStep .s0 b b .s0 := by
      refine @fin2_elim (fun b => GBStep .s0 b b .s0) GBStep.e0 GBStep.e1 b
    rcases hedge .s0 b b .s0 hstep0 si so d hlk with ⟨d2, hlk2, hd2⟩
    have hgb_bs : GBRun .s0 bs bs .s0 := by
      clear hlk hmod8 htight hlk2 hd2 ih hstep0
      induction bs with
      | nil => exact GBRun.nil .s0
      | cons c cs ihc =>
        exact GBRun.cons (@fin2_elim (fun c => GBStep .s0 c c .s0) GBStep.e0 GBStep.e1 c) ihc
    rcases phiE_gbRun_pot_slack rows hedge hgb_bs (phiEBit si b).1 (phiEBit so b).1 d2 hlk2 with
      ⟨df, hlkf, hdf⟩
    dsimp only [phiERun] at hmod8 htight
    rw [phiERun_acc (phiEBit si b).1 (0 + (phiEBit si b).2)] at hmod8 htight
    rw [phiERun_acc (phiEBit so b).1 (0 + (phiEBit so b).2)] at htight
    dsimp only at hmod8 htight
    have hflf := hexit _ _ df hmod8 hlkf
    have hdeq : d + ((phiEBit so b).2 : Int) - ((phiEBit si b).2 : Int) = d2 := by
      push_cast at htight; omega
    have htight2 : d2 + ((phiERun (phiEBit so b).1 0 bs).2 : Int) +
        (phiEFlush (phiERun (phiEBit so b).1 0 bs).1 : Int) =
        ((phiERun (phiEBit si b).1 0 bs).2 : Int) +
        (phiEFlush (phiERun (phiEBit si b).1 0 bs).1 : Int) := by
      push_cast at htight; omega
    rcases ih (phiEBit si b).1 (phiEBit so b).1 d2 hlk2 hmod8 htight2 with ⟨hcan2, hpref2⟩
    have hcan : isCanTightS0 si so = true := by
      have h1 := List.all_eq_true.mp hclosed si (List.mem_finRange si)
      have h2 := List.all_eq_true.mp h1 (so, d) (mem_of_lookupPair_eq_some hlk)
      simp only [Bool.and_eq_true] at h2
      have h2b := List.all_eq_true.mp h2.2 b (by
        refine @fin2_elim (fun b => b ∈ ([0, 1] : List (Fin 2))) (by decide) (by decide) b)
      simp only [hlk2] at h2b
      rw [if_pos ⟨hdeq, hcan2⟩] at h2b
      exact h2b
    refine ⟨hcan, fun p r hpr => ?_⟩
    cases p with
    | nil => rfl
    | cons c cs =>
      simp only [List.cons_append, List.cons.injEq] at hpr
      rcases hpr with ⟨rfl, rfl⟩
      simp only [isTightS0Word, hlk2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdeq, hpref2 cs r rfl⟩

private theorem phiE_tight_step_info_aux (rows : GBState → Fin 24 → List (Fin 24 × Int))
    (q0 : GBState) (hq0 : q0 ≠ .s0) (pref : List (Fin 2)) (so0 : Fin 24) (w0 : ℕ)
    (hpref : phiERun ⟨0, by decide⟩ 0 pref = (so0, w0))
    (hchk : checkPhiPotAll rows q0 so0 (w0 : Int) = true)
    (hclosed : checkCanTightClosed rows = true)
    (hexits : checkTightExitRows rows = true)
    {w out : List (Fin 2)} (hw : EndsOneOrNil w) (hrun : GBRun q0 w out .s0)
    (htight : phiE (stripZeros (pref ++ out)) = phiE w) :
    ∃ u uo suf bi bo,
      w = u ++ bi :: suf ∧
      out = uo ++ bo :: suf ∧
      uo.length = u.length ∧
      stripZeros (pref ++ out) = pref ++ out ∧
      (phiERun ⟨0, by decide⟩ 0 (u ++ [bi])).1.val % 8 % 2 =
        (phiERun ⟨0, by decide⟩ 0 (pref ++ uo ++ [bo])).1.val % 8 % 2 ∧
      exitRank ((phiERun ⟨0, by decide⟩ 0 u).1.val % 8 % 2) bi <
        exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo ∧
      (exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo = 1 ∨
       exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo = 2) ∧
      (exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo = 1 →
        ¬ ∃ r, suf = [0, 1, 0, 0, 0, 1] ++ r) := by
  have hraw_eq : phiERaw (pref ++ out) = phiERaw w := by
    have hle1 : phiERaw (pref ++ out) ≤ phiERaw w :=
      phiE_of_checkPhiPotAll rows q0 pref so0 w0 hpref hchk hw hrun
    have hle2 : phiE (stripZeros (pref ++ out)) ≤ phiERaw (pref ++ out) := by
      dsimp only [phiE]
      exact Nat.le_trans (phiERaw_stripZeros_le _) (phiERaw_stripZeros_le _)
    have hw_eq : phiE w = phiERaw w := by
      dsimp only [phiE]; rw [stripZeros_eq_of_endsOneOrNil hw]
    omega
  simp only [checkPhiPotAll, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hinit, hall⟩, hexit⟩
  have hinit' : ∃ d0, lookupPot rows q0 ⟨0, by decide⟩ so0 = some d0 ∧ (w0 : Int) ≤ d0 := by
    cases h : lookupPot rows q0 ⟨0, by decide⟩ so0 with
    | none => rw [h] at hinit; cases hinit
    | some d0 => rw [h] at hinit; exact ⟨d0, rfl, of_decide_eq_true hinit⟩
  have hedge : ∀ q1 bi bo q2, GBStep q1 bi bo q2 →
      ∀ si so d, lookupPot rows q1 si so = some d →
        ∃ d2, lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 = some d2 ∧
          d + ((phiEBit so bo).2 : Int) - ((phiEBit si bi).2 : Int) ≤ d2 := by
    intro q1 bi bo q2 he si so d hlk
    have hmem := gbStep_mem_gbEdges46 he
    have hechk := List.all_eq_true.mp hall _ hmem
    simp only [checkPhiPotEdge] at hechk
    have hsichk := List.all_eq_true.mp hechk si (List.mem_finRange si)
    have hpair := mem_of_lookupPair_eq_some hlk
    have hpchk := List.all_eq_true.mp hsichk (so, d) hpair
    dsimp only at hpchk
    cases h2 : lookupPot rows q2 (phiEBit si bi).1 (phiEBit so bo).1 with
    | none => rw [h2] at hpchk; cases hpchk
    | some d2 => rw [h2] at hpchk; exact ⟨d2, rfl, of_decide_eq_true hpchk⟩
  have hexit_le : ∀ si so d, si.val % 8 = 0 → lookupPot rows .s0 si so = some d →
      d + (phiEFlush so : Int) - (phiEFlush si : Int) ≤ 0 := by
    intro si so d hmod hlk
    have hlt := si.isLt
    have hsi_mem : si ∈ ([⟨0, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩] : List (Fin 24)) := by
      have hcases : si.val = 0 ∨ si.val = 8 ∨ si.val = 16 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hcases with h0 | h8 | h16
      · left; exact Fin.ext h0
      · right; left; exact Fin.ext h8
      · right; right; exact Fin.ext h16
    have hex1 := List.all_eq_true.mp hexit _ hsi_mem
    have hex2 := List.all_eq_true.mp hex1 _ (mem_of_lookupPair_eq_some hlk)
    exact of_decide_eq_true hex2
  rcases gbRun_split_exit hq0 hrun with ⟨qe, bi, bo, u, uo, suf, hqe, hstep, hru, hweq, hoeq, hlen⟩
  rcases hinit' with ⟨d0, hlk0, hd0⟩
  rcases phiE_gbRun_pot rows hedge hru ⟨0, by decide⟩ so0 0 w0 d0 hlk0 (by omega) with ⟨d1, hlk1, hd1⟩
  set si := (phiERun ⟨0, by decide⟩ 0 u).1
  set acci := (phiERun ⟨0, by decide⟩ 0 u).2
  set so := (phiERun so0 w0 uo).1
  set acco := (phiERun so0 w0 uo).2
  rcases hedge qe bi bo .s0 hstep si so d1 hlk1 with ⟨d2, hlk2, hd2⟩
  have hgb_suf : GBRun .s0 suf suf .s0 := by
    clear hlk0 hd0 hlk1 hd1 hlk2 hd2 hrun hru hstep hweq hoeq hw htight hraw_eq
    induction suf with
    | nil => exact GBRun.nil .s0
    | cons c cs ihc =>
      exact GBRun.cons (@fin2_elim (fun c => GBStep .s0 c c .s0) GBStep.e0 GBStep.e1 c) ihc
  set ni := (phiEBit si bi).1
  set acci2 := acci + (phiEBit si bi).2
  set nj := (phiEBit so bo).1
  set acco2 := acco + (phiEBit so bo).2
  rcases phiE_gbRun_pot_slack rows hedge hgb_suf ni nj d2 hlk2 with ⟨df, hlkf, hdf⟩
  have hw_run : phiERun ⟨0, by decide⟩ 0 w = ((phiERun ni 0 suf).1, acci2 + (phiERun ni 0 suf).2) := by
    rw [hweq, phiERun_append]; dsimp only [phiERun]; rw [phiERun_acc]
  have ho_run : phiERun ⟨0, by decide⟩ 0 (pref ++ out) = ((phiERun nj 0 suf).1, acco2 + (phiERun nj 0 suf).2) := by
    rw [hoeq, phiERun_append, hpref, phiERun_append]; dsimp only [phiERun]; rw [phiERun_acc]
  have hmod8 : (phiERun ni 0 suf).1.val % 8 = 0 := by
    have hm := phiERun_endsOneOrNil_mod8 hw
    rw [hw_run] at hm
    exact hm
  have hflf := hexit_le _ _ df hmod8 hlkf
  have hraw_eq' : ((acco2 + (phiERun nj 0 suf).2 : ℕ) : Int) + (phiEFlush (phiERun nj 0 suf).1 : Int) =
      ((acci2 + (phiERun ni 0 suf).2 : ℕ) : Int) + (phiEFlush (phiERun ni 0 suf).1 : Int) := by
    dsimp only [phiERaw] at hraw_eq
    rw [hw_run, ho_run] at hraw_eq
    exact_mod_cast hraw_eq
  have hdeq : d1 + ((phiEBit so bo).2 : Int) - ((phiEBit si bi).2 : Int) = d2 := by
    dsimp only [acci2, acco2] at hraw_eq'; push_cast at hraw_eq'; omega
  have htight_suf : d2 + ((phiERun nj 0 suf).2 : Int) + (phiEFlush (phiERun nj 0 suf).1 : Int) =
      ((phiERun ni 0 suf).2 : Int) + (phiEFlush (phiERun ni 0 suf).1 : Int) := by
    dsimp only [acci2, acco2] at hraw_eq'; push_cast at hraw_eq'; omega
  rcases phiE_s0_run_tight rows hedge hclosed hexit_le suf ni nj d2 hlk2 hmod8 htight_suf with
    ⟨hcan2, hpref_tight⟩
  have hmem_ex := gbStep_to_s0_mem hqe hstep
  have hex_all := List.all_eq_true.mp hexits (qe, bi, bo) hmem_ex
  have hex_si := List.all_eq_true.mp hex_all si (List.mem_finRange si)
  have hex_so := List.all_eq_true.mp hex_si (so, d1) (mem_of_lookupPair_eq_some hlk1)
  dsimp only at hex_so
  have hlk2' : lookupPot rows .s0 (phiEBit si bi).1 (phiEBit so bo).1 = some d2 := hlk2
  rw [hlk2'] at hex_so
  dsimp only at hex_so
  rw [if_pos ⟨hdeq, hcan2⟩] at hex_so
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hex_so
  rcases hex_so with ⟨⟨⟨hbo_empty, hpar⟩, hrank⟩, hno6⟩
  have hpref_uo : phiERun ⟨0, by decide⟩ 0 (pref ++ uo) = (so, acco) := by
    rw [phiERun_append, hpref]
  have hu_bi : (phiERun ⟨0, by decide⟩ 0 (u ++ [bi])).1 = ni := by
    rw [phiERun_append]; rfl
  have hpuo_bo : (phiERun ⟨0, by decide⟩ 0 (pref ++ uo ++ [bo])).1 = nj := by
    rw [phiERun_append, hpref_uo]; rfl
  have hstrip : stripZeros (pref ++ out) = pref ++ out := by
    cases suf with
    | nil =>
      simp only [phiERun] at hmod8 htight_suf
      have hfl2 : d2 + (phiEFlush nj : Int) - (phiEFlush ni : Int) = 0 := by omega
      rw [if_pos ⟨hmod8, hfl2⟩, decide_eq_true_eq] at hbo_empty
      subst hbo_empty
      have hcat : pref ++ out = (pref ++ uo) ++ [1] := by
        rw [hoeq]; simp [List.append_assoc]
      rw [hcat]
      exact stripZeros_append_one_eq _
    | cons c cs =>
      have hw_end : ∃ p, c :: cs = p ++ [1] := by
        rcases hw with hnil | ⟨p, hp⟩
        · rw [hweq] at hnil; simp at hnil
        · have hlast_opt : (c :: cs).getLast? = some 1 := by
            have h1 : (u ++ [bi] ++ (c :: cs)).getLast? = some 1 := by
              have hcat : u ++ [bi] ++ (c :: cs) = p ++ [1] := by
                simpa [List.append_assoc] using hweq.symm.trans hp
              rw [hcat]; simp
            simpa [List.getLast?_append_of_ne_nil] using h1
          have hlast2 : (c :: cs).getLast (by simp) = 1 := by
            rw [List.getLast?_eq_some_getLast (by simp)] at hlast_opt
            exact Option.some.inj hlast_opt
          refine ⟨(c :: cs).dropLast, ?_⟩
          have hdl := List.dropLast_append_getLast (l := c :: cs) (by simp)
          rw [hlast2] at hdl
          exact hdl.symm
      rcases hw_end with ⟨p, hp⟩
      have hcat : pref ++ out = (pref ++ uo ++ [bo] ++ p) ++ [1] := by
        rw [hoeq, hp]; simp [List.append_assoc]
      rw [hcat]
      exact stripZeros_append_one_eq _
  refine ⟨u, uo, suf, bi, bo, hweq, hoeq, hlen, hstrip, ?_, ?_, ?_, ?_⟩
  · rw [hu_bi, hpuo_bo]; exact hpar
  · rw [hpref_uo]; exact hrank.1
  · rw [hpref_uo]; exact hrank.2
  · rw [hpref_uo]
    intro hr1 ⟨r, hr⟩
    rw [if_pos hr1] at hno6
    have ht6 := hpref_tight [0, 1, 0, 0, 0, 1] r hr
    rw [ht6] at hno6
    cases hno6

private theorem bitR_append_cons_eq (u suf : List (Fin 2)) (b : Fin 2) :
    bitR (u ++ b :: suf) suf.length = b := by
  simp only [bitR, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem bitR_append_cons_lt (u suf : List (Fin 2)) (b : Fin 2) {k : ℕ}
    (hk : k < suf.length) :
    bitR (u ++ b :: suf) k = bitR suf k := by
  simp only [bitR, List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [List.getElem?_append_left (by simp [hk])]

private theorem zOddR_append_cons_eq (u suf : List (Fin 2)) (b : Fin 2) :
    zOddR (u ++ b :: suf) suf.length = (phiERun ⟨0, by decide⟩ 0 u).1.val % 8 % 2 := by
  dsimp only [zOddR]
  have hlen : (u ++ b :: suf).length - 1 - suf.length = u.length := by simp
  rw [hlen, List.take_left]

private theorem zOddR_append_cons_lt (u suf : List (Fin 2)) (b : Fin 2) {k : ℕ}
    (hk : k < suf.length) :
    zOddR (u ++ b :: suf) k =
      (phiERun (phiERun ⟨0, by decide⟩ 0 (u ++ [b])).1 0 (suf.take (suf.length - 1 - k))).1.val % 8 % 2 := by
  dsimp only [zOddR]
  have hcat : u ++ b :: suf = (u ++ [b]) ++ suf := by simp [List.append_assoc]
  have hlen : ((u ++ [b]) ++ suf).length - 1 - k = (u ++ [b]).length + (suf.length - 1 - k) := by
    simp; omega
  rw [hcat, hlen, List.take_append]
  have htake : (u ++ [b]).take ((u ++ [b]).length + (suf.length - 1 - k)) = u ++ [b] :=
    List.take_of_length_le (by omega)
  have hdrop : ((u ++ [b]).length + (suf.length - 1 - k)) - (u ++ [b]).length = suf.length - 1 - k := by
    omega
  rw [htake, hdrop, phiERun_append, phiERun_acc]

private theorem phiE_tight_step_summary {w w' : List (Fin 2)}
    (hw : EndsOneOrNil w) (hrel : GBounceRel w w') (htight : phiE w' = phiE w) :
    ∃ r : ℕ, ∃ suf : List (Fin 2),
      suf.length = r ∧
      r < w.length ∧
      (∃ pre, w = pre ++ suf) ∧
      (∀ k < r, bitR w' k = bitR w k ∧ zOddR w' k = zOddR w k) ∧
      exitRankR w r < exitRankR w' r ∧
      (exitRankR w' r = 1 ∨ exitRankR w' r = 2) ∧
      (exitRankR w' r = 1 → ¬ ∃ rest, suf = [0, 1, 0, 0, 0, 1] ++ rest) := by
  rcases hrel with ⟨st0, pref, out, hst, hrun, rfl, _⟩
  have hinfo :
      ∃ u uo suf bi bo,
        w = u ++ bi :: suf ∧
        out = uo ++ bo :: suf ∧
        uo.length = u.length ∧
        stripZeros (pref ++ out) = pref ++ out ∧
        (phiERun ⟨0, by decide⟩ 0 (u ++ [bi])).1.val % 8 % 2 =
          (phiERun ⟨0, by decide⟩ 0 (pref ++ uo ++ [bo])).1.val % 8 % 2 ∧
        exitRank ((phiERun ⟨0, by decide⟩ 0 u).1.val % 8 % 2) bi <
          exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo ∧
        (exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo = 1 ∨
         exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo = 2) ∧
        (exitRank ((phiERun ⟨0, by decide⟩ 0 (pref ++ uo)).1.val % 8 % 2) bo = 1 →
          ¬ ∃ rest, suf = [0, 1, 0, 0, 0, 1] ++ rest) := by
    cases st0 with
    | s2 =>
      cases hst
      exact phiE_tight_step_info_aux phiPotRows2 .s2 (by decide) [0, 0] ⟨2, by decide⟩ 0
        rfl checkPhiPotAll_2 checkCanTightClosed_2 checkTightExitRows_2 hw hrun htight
    | s22 =>
      cases hst
      exact phiE_tight_step_info_aux phiPotRows22 .s22 (by decide) [0, 0, 0, 1] ⟨0, by decide⟩ 0
        rfl checkPhiPotAll_22 checkCanTightClosed_22 checkTightExitRows_22 hw hrun htight
    | s23 =>
      cases hst
      exact phiE_tight_step_info_aux phiPotRows23 .s23 (by decide) [0, 0, 0] ⟨3, by decide⟩ 0
        rfl checkPhiPotAll_23 checkCanTightClosed_23 checkTightExitRows_23 hw hrun htight
    | _ => cases hst
  rcases hinfo with ⟨u, uo, suf, bi, bo, hweq, hoeq, _, hstrip, hpar, hlt, hr12, hno6⟩
  refine ⟨suf.length, suf, rfl, ?_, ⟨u ++ [bi], by simp [hweq, List.append_assoc]⟩, ?_, ?_, ?_, ?_⟩
  · rw [hweq]; simp; omega
  · intro k hk
    have hw' : stripZeros (pref ++ out) = (pref ++ uo) ++ bo :: suf := by
      rw [hstrip, hoeq]; simp [List.append_assoc]
    rw [hw', hweq]
    refine ⟨?_, ?_⟩
    · rw [bitR_append_cons_lt _ _ _ hk, bitR_append_cons_lt _ _ _ hk]
    · rw [zOddR_append_cons_lt _ _ _ hk, zOddR_append_cons_lt _ _ _ hk]
      exact phiERun_zodd_congr _ _ 0 0 _ hpar.symm
  · have hw' : stripZeros (pref ++ out) = (pref ++ uo) ++ bo :: suf := by
      rw [hstrip, hoeq]; simp [List.append_assoc]
    dsimp only [exitRankR]
    rw [hw', hweq, bitR_append_cons_eq, bitR_append_cons_eq,
        zOddR_append_cons_eq, zOddR_append_cons_eq]
    exact hlt
  · have hw' : stripZeros (pref ++ out) = (pref ++ uo) ++ bo :: suf := by
      rw [hstrip, hoeq]; simp [List.append_assoc]
    dsimp only [exitRankR]
    rw [hw', bitR_append_cons_eq, zOddR_append_cons_eq]
    exact hr12
  · have hw' : stripZeros (pref ++ out) = (pref ++ uo) ++ bo :: suf := by
      rw [hstrip, hoeq]; simp [List.append_assoc]
    dsimp only [exitRankR]
    rw [hw', bitR_append_cons_eq, zOddR_append_cons_eq]
    exact hno6

private def checkZeroPathAux : ℕ → Fin 24 → Fin 24 → List (Fin 2) → Bool
  | 0, s0, _, revBits =>
    let bs := revBits.reverse
    let p9 := bs.take 9
    let s9 := (phiERun s0 0 p9).1
    let s16 := (phiERun s0 0 (bs.take 16)).1
    let b9 := (bs[9]?).getD 0
    let r := exitRank (s9.val % 8 % 2) b9
    let suf6 := (bs.drop 10).take 6
    p9.elem (1 : Fin 2) &&
    (if s0.val / 8 = 1 then decide (r ≠ 1 ∧ r ≠ 2) else true) &&
    (if s16.val / 8 ≠ 1 ∧ (r = 1 ∨ r = 2) then decide (r = 1 ∧ suf6 = [0, 1, 0, 0, 0, 1]) else true)
  | fuel + 1, s0, s, revBits =>
    let r0 := phiEBit s 0
    let r1 := phiEBit s 1
    (if r0.2 = 0 then checkZeroPathAux fuel s0 r0.1 ((0 : Fin 2) :: revBits) else true) &&
    (if r1.2 = 0 then checkZeroPathAux fuel s0 r1.1 ((1 : Fin 2) :: revBits) else true)

private theorem checkZeroPaths22 :
    allFin24.all (fun s0 => checkZeroPathAux 22 s0 s0 []) = true := by decide

private theorem checkZeroPathAux_spec (fuel : ℕ) (s0 : Fin 24) :
    ∀ (s : Fin 24) (revBits bs : List (Fin 2)),
      bs.length = fuel →
      (phiERun s 0 bs).2 = 0 →
      checkZeroPathAux fuel s0 s revBits = true →
      let full := revBits.reverse ++ bs
      let p9 := full.take 9
      let s9 := (phiERun s0 0 p9).1
      let s16 := (phiERun s0 0 (full.take 16)).1
      let b9 := (full[9]?).getD 0
      let r := exitRank (s9.val % 8 % 2) b9
      let suf6 := (full.drop 10).take 6
      (1 : Fin 2) ∈ p9 ∧
      (s0.val / 8 = 1 → r ≠ 1 ∧ r ≠ 2) ∧
      (s16.val / 8 ≠ 1 → (r = 1 ∨ r = 2) → r = 1 ∧ suf6 = [0, 1, 0, 0, 0, 1]) := by
  induction fuel with
  | zero =>
    intro s revBits bs hlen _ hchk
    cases bs with
    | nil =>
      simp only [checkZeroPathAux, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨h1, h2⟩, h3⟩
      simp only [List.append_nil]
      refine ⟨by simpa using h1, ?_, ?_⟩
      · intro hst
        rw [if_pos hst, decide_eq_true_eq] at h2
        exact h2
      · intro hst16 hr12
        rw [if_pos ⟨hst16, hr12⟩, decide_eq_true_eq] at h3
        exact h3
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro s revBits bs hlen hzero hchk
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [phiERun] at hzero
      rw [phiERun_acc] at hzero
      have hwb : (phiEBit s b).2 = 0 := by omega
      have hwr : (phiERun (phiEBit s b).1 0 rest).2 = 0 := by omega
      simp only [checkZeroPathAux, Bool.and_eq_true] at hchk
      have hnext : checkZeroPathAux fuel s0 (phiEBit s b).1 (b :: revBits) = true := by
        refine @fin2_elim (fun b => (phiEBit s b).2 = 0 → checkZeroPathAux fuel s0 (phiEBit s b).1 (b :: revBits) = true)
          (fun h0 => by have := hchk.1; rw [if_pos h0] at this; exact this)
          (fun h1 => by have := hchk.2; rw [if_pos h1] at this; exact this) b hwb
      have hres := ih (phiEBit s b).1 (b :: revBits) rest hlen hwr hnext
      simpa [List.reverse_cons, List.append_assoc] using hres

private theorem zeroPath22_spec (s0 : Fin 24) (bs : List (Fin 2))
    (hlen : bs.length = 22) (hzero : (phiERun s0 0 bs).2 = 0) :
    let p9 := bs.take 9
    let s9 := (phiERun s0 0 p9).1
    let s16 := (phiERun s0 0 (bs.take 16)).1
    let b9 := (bs[9]?).getD 0
    let r := exitRank (s9.val % 8 % 2) b9
    let suf6 := (bs.drop 10).take 6
    (1 : Fin 2) ∈ p9 ∧
    (s0.val / 8 = 1 → r ≠ 1 ∧ r ≠ 2) ∧
    (s16.val / 8 ≠ 1 → (r = 1 ∨ r = 2) → r = 1 ∧ suf6 = [0, 1, 0, 0, 0, 1]) := by
  have hchk := List.all_eq_true.mp checkZeroPaths22 s0 (List.mem_finRange s0)
  simpa using checkZeroPathAux_spec 22 s0 s0 [] bs hlen hzero hchk

private theorem exists_min_nat {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · push Not at hlt
      exact ⟨n, hn, hlt⟩

private theorem exists_max_nat_le {P : ℕ → Prop} {B : ℕ} (h : ∃ n ≤ B, P n) :
    ∃ m ≤ B, P m ∧ ∀ k, m < k → k ≤ B → ¬ P k := by
  induction B with
  | zero =>
    rcases h with ⟨n, hn0, hpn⟩
    have : n = 0 := by omega
    subst this
    exact ⟨0, le_refl _, hpn, fun k hk1 hk2 => by omega⟩
  | succ B ih =>
    by_cases hB : P (B + 1)
    · exact ⟨B + 1, le_refl _, hB, fun k hk1 hk2 => by omega⟩
    · have h' : ∃ n ≤ B, P n := by
        rcases h with ⟨n, hn, hpn⟩
        refine ⟨n, ?_, hpn⟩
        by_cases heq : n = B + 1
        · subst heq; exact absurd hpn hB
        · omega
      rcases ih h' with ⟨m, hmB, hpm, hmax⟩
      refine ⟨m, by omega, hpm, fun k hmk hkB1 => ?_⟩
      by_cases heq : k = B + 1
      · subst heq; exact hB
      · exact hmax k hmk (by omega)

private theorem monotone_bounded_stabilizes (g : ℕ → ℕ) (C : ℕ)
    (hmono : ∀ n, g n ≤ g (n + 1)) (hbnd : ∀ n, g n ≤ C) :
    ∃ R0, ∀ R ≥ R0, g R = g R0 := by
  have hle : ∀ a b, a ≤ b → g a ≤ g b := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_refl _
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_refl _
      · exact Nat.le_trans (ih (by omega)) (hmono b)
  have hex : ∃ m ≤ C, ∃ n, g n = m := ⟨g 0, hbnd 0, 0, rfl⟩
  rcases exists_max_nat_le hex with ⟨M, _, ⟨R0, hR0⟩, hmax⟩
  refine ⟨R0, fun R hR => ?_⟩
  have h1 : M ≤ g R := hR0 ▸ hle R0 R hR
  have h2 : g R ≤ M := by
    by_contra hgt
    have hlt : M < g R := by omega
    exact hmax (g R) hlt (hbnd R) ⟨R, rfl⟩
  omega

private theorem wf_of_no_desc_seq {α : Type*} {r : α → α → Prop}
    (hno : ¬ ∃ f : ℕ → α, ∀ n, r (f (n + 1)) (f n)) : WellFounded r := by
  refine ⟨fun x => ?_⟩
  by_contra hnot
  have hstep : ∀ y, ¬ Acc r y → ∃ z, r z y ∧ ¬ Acc r z := by
    intro y hy
    by_contra hall
    push Not at hall
    exact hy (Acc.intro y hall)
  let seq : ℕ → { y : α // ¬ Acc r y } :=
    Nat.rec ⟨x, hnot⟩ (fun _ cur =>
      ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.2⟩)
  have hrel : ∀ n, r (seq (n + 1)).1 (seq n).1 := fun n =>
    (hstep (seq n).1 (seq n).2).choose_spec.1
  exact hno ⟨fun n => (seq n).1, hrel⟩

private def minPhiW (w : List (Fin 2)) : ℕ :=
  allFin24.foldl (fun acc s => min acc (phiERun s 0 w).2) (phiERun ⟨0, by decide⟩ 0 w).2

private theorem foldl_min_le {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    (l.foldl (fun acc a => min acc (f a)) init ≤ init) ∧
    (∀ a ∈ l, l.foldl (fun acc a => min acc (f a)) init ≤ f a) ∧
    (l.foldl (fun acc a => min acc (f a)) init = init ∨
      ∃ a ∈ l, l.foldl (fun acc a => min acc (f a)) init = f a) := by
  induction l generalizing init with
  | nil => exact ⟨le_refl _, (fun _ h => nomatch h), Or.inl rfl⟩
  | cons x xs ih =>
    rcases ih (min init (f x)) with ⟨h1, h2, h3⟩
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact Nat.le_trans h1 (Nat.min_le_right _ _)
      · exact h2 a hmem
    · rcases h3 with heq | ⟨a, ha, heq⟩
      · rcases Nat.le_total init (f x) with hle | hle
        · exact Or.inl (heq.trans (Nat.min_eq_left hle))
        · exact Or.inr ⟨x, List.mem_cons_self .., heq.trans (Nat.min_eq_right hle)⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, heq⟩

private theorem minPhiW_le (w : List (Fin 2)) (s : Fin 24) :
    minPhiW w ≤ (phiERun s 0 w).2 :=
  (foldl_min_le allFin24 (fun s => (phiERun s 0 w).2) _).2.1 s (List.mem_finRange s)

private theorem minPhiW_exists (w : List (Fin 2)) :
    ∃ s : Fin 24, (phiERun s 0 w).2 = minPhiW w := by
  rcases (foldl_min_le allFin24 (fun s => (phiERun s 0 w).2) _).2.2 with heq | ⟨s, _, heq⟩
  · exact ⟨⟨0, by decide⟩, heq.symm⟩
  · exact ⟨s, heq.symm⟩

private theorem list_eq_of_bitR_eq (u v : List (Fin 2))
    (hlen : u.length = v.length) (hbit : ∀ k < u.length, bitR u k = bitR v k) :
    u = v := by
  apply List.reverse_injective
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    have hku : k < u.length := by simpa using hk1
    have hb := hbit k hku
    simp only [bitR, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
      Option.getD_some] at hb
    exact hb

private theorem suffix_eq_of_bitR_eq {w suf : List (Fin 2)} (hpre : ∃ pre, w = pre ++ suf) :
    ∀ k < suf.length, bitR w k = bitR suf k := by
  rcases hpre with ⟨pre, rfl⟩
  intro k hk
  simp only [bitR, List.reverse_append]
  rw [List.getElem?_append_left (by simp [hk])]

/-- **THEOREM L2-10 (`phiE_tight_wf`)**:
`GBounceRel` restricted to `EndsOneOrNil w ∧ phiE w' = phiE w` is universally well-founded
over ALL `List (Fin 2)` words (`s2`, `s22`, `s23`; zero `Image^3` assumption). -/
theorem phiE_tight_wf :
    WellFounded (fun w' w => EndsOneOrNil w ∧ GBounceRel w w' ∧ phiE w' = phiE w) := by
  apply wf_of_no_desc_seq
  rintro ⟨f, hf⟩
  have hstep : ∀ t,
      ∃ r : ℕ, ∃ suf : List (Fin 2),
        suf.length = r ∧
        r < (f t).length ∧
        (∃ pre, f t = pre ++ suf) ∧
        (∀ k < r, bitR (f (t + 1)) k = bitR (f t) k ∧ zOddR (f (t + 1)) k = zOddR (f t) k) ∧
        exitRankR (f t) r < exitRankR (f (t + 1)) r ∧
        (exitRankR (f (t + 1)) r = 1 ∨ exitRankR (f (t + 1)) r = 2) ∧
        (exitRankR (f (t + 1)) r = 1 → ¬ ∃ rest, suf = [0, 1, 0, 0, 0, 1] ++ rest) := fun t =>
    phiE_tight_step_summary (hf t).1 (hf t).2.1 (hf t).2.2
  let rb : ℕ → ℕ := fun t => (hstep t).choose
  let sufOf : ℕ → List (Fin 2) := fun t => (hstep t).choose_spec.choose
  have hrb_spec : ∀ t,
      (sufOf t).length = rb t ∧
      rb t < (f t).length ∧
      (∃ pre, f t = pre ++ sufOf t) ∧
      (∀ k < rb t, bitR (f (t + 1)) k = bitR (f t) k ∧ zOddR (f (t + 1)) k = zOddR (f t) k) ∧
      exitRankR (f t) (rb t) < exitRankR (f (t + 1)) (rb t) ∧
      (exitRankR (f (t + 1)) (rb t) = 1 ∨ exitRankR (f (t + 1)) (rb t) = 2) ∧
      (exitRankR (f (t + 1)) (rb t) = 1 → ¬ ∃ rest, sufOf t = [0, 1, 0, 0, 0, 1] ++ rest) :=
    fun t => (hstep t).choose_spec.choose_spec
  -- Invariance of bitR and zOddR across intervals where k < rb t
  have hinv_interval : ∀ k a b, a ≤ b → (∀ t, a ≤ t → t < b → k < rb t) →
      bitR (f b) k = bitR (f a) k ∧ zOddR (f b) k = zOddR (f a) k := by
    intro k a b hab hall
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ⟨rfl, rfl⟩
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact ⟨rfl, rfl⟩
      · have ih' := ih (by omega) (fun t ht1 ht2 => hall t ht1 (by omega))
        have h1 := (hrb_spec b).2.2.2.1 k (hall b (by omega) (by omega))
        exact ⟨h1.1.trans ih'.1, h1.2.trans ih'.2⟩
  -- Monotonicity of exitRankR along intervals where R ≤ rb t
  have hrank_mono : ∀ R a b, a ≤ b → (∀ t, a ≤ t → t < b → R ≤ rb t) →
      exitRankR (f a) R ≤ exitRankR (f b) R := by
    intro R a b hab hall
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_refl _
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_refl _
      · have ih' := ih (by omega) (fun t ht1 ht2 => hall t ht1 (by omega))
        have hrb_b := hall b (by omega) (by omega)
        by_cases hlt : R < rb b
        · have h1 := (hrb_spec b).2.2.2.1 R hlt
          have heqR : exitRankR (f (b + 1)) R = exitRankR (f b) R := by
            simp only [exitRankR, h1.1, h1.2]
          omega
        · have heqR : rb b = R := by omega
          have hjump := (hrb_spec b).2.2.2.2.1
          rw [heqR] at hjump
          omega
  by_cases hinf : ∀ R : ℕ, ∃ T : ℕ, ∀ t ≥ T, R ≤ rb t
  · -- Case B: lim inf rb(t) = ∞
    have hphi_const : ∀ t, phiE (f t) = phiE (f 0) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => exact (hf t).2.2.trans ih
    let Tfreeze : ℕ → ℕ := fun k => (hinf (k + 1)).choose
    have hTfreeze : ∀ k t, t ≥ Tfreeze k → k + 1 ≤ rb t := fun k => (hinf (k + 1)).choose_spec
    let Sinf : ℕ → Fin 2 := fun k => bitR (f (Tfreeze k)) k
    let Zinf : ℕ → ℕ := fun k => zOddR (f (Tfreeze k)) k
    have hfrozen : ∀ k t, (∀ t' ≥ t, k < rb t') →
        bitR (f t) k = Sinf k ∧ zOddR (f t) k = Zinf k := by
      intro k t ht
      by_cases hle : t ≤ Tfreeze k
      · have hi := hinv_interval k t (Tfreeze k) hle (fun u hu1 _ => ht u hu1)
        exact ⟨hi.1.symm, hi.2.symm⟩
      · have hi := hinv_interval k (Tfreeze k) t (by omega)
          (fun u hu1 _ => by have := hTfreeze k u hu1; omega)
        exact hi
    let sufWord : ℕ → List (Fin 2) := Nat.rec [] (fun k acc => Sinf k :: acc)
    have hsufWord_len : ∀ R, (sufWord R).length = R := by
      intro R
      induction R with
      | zero => rfl
      | succ R ih => simp [sufWord, ih]
    have hsufWord_bitR : ∀ R k, k < R → bitR (sufWord R) k = Sinf k := by
      intro R
      induction R with
      | zero => intro k hk; omega
      | succ R ih =>
        intro k hk
        by_cases heq : k = R
        · subst heq
          have h1 := bitR_append_cons_eq [] (sufWord k) (Sinf k)
          rw [hsufWord_len k] at h1
          simpa [sufWord] using h1
        · have hlt : k < R := by omega
          have h1 := bitR_append_cons_lt [] (sufWord R) (Sinf R) (by rw [hsufWord_len]; exact hlt)
          simpa [sufWord, ih k hlt] using h1
    have hf_ends_sufWord : ∀ R t, (∀ t' ≥ t, R ≤ rb t') →
        ∃ pre, f t = pre ++ sufWord R := by
      intro R t ht
      have hlen_t : R ≤ (f t).length := by
        have := (hrb_spec t).2.1
        have := ht t (le_refl t)
        omega
      refine ⟨(f t).take ((f t).length - R), ?_⟩
      have hsplit := List.take_append_drop ((f t).length - R) (f t)
      have hdrop_len : ((f t).drop ((f t).length - R)).length = R := by
        simp; omega
      have hdrop_eq : (f t).drop ((f t).length - R) = sufWord R := by
        apply list_eq_of_bitR_eq
        · rw [hdrop_len, hsufWord_len]
        · intro k hk
          rw [hdrop_len] at hk
          have h1 := suffix_eq_of_bitR_eq ⟨(f t).take ((f t).length - R), hsplit.symm⟩ k
            (by rw [hdrop_len]; exact hk)
          have h2 := (hfrozen k t (fun t' ht' => by have := ht t' ht'; omega)).1
          rw [← h1, h2, hsufWord_bitR R k hk]
      rw [← hdrop_eq]
      exact hsplit.symm
    have hmin_mono : ∀ R, minPhiW (sufWord R) ≤ minPhiW (sufWord (R + 1)) := by
      intro R
      rcases minPhiW_exists (sufWord (R + 1)) with ⟨s, hs⟩
      rw [← hs]
      change minPhiW (sufWord R) ≤ (phiERun s 0 (Sinf R :: sufWord R)).2
      simp only [phiERun]
      rw [phiERun_acc]
      exact Nat.le_trans (minPhiW_le (sufWord R) (phiEBit s (Sinf R)).1) (Nat.le_add_left _ _)
    have hmin_bnd : ∀ R, minPhiW (sufWord R) ≤ phiE (f 0) := by
      intro R
      rcases hinf R with ⟨T, hT⟩
      rcases hf_ends_sufWord R T hT with ⟨pre, hpre⟩
      have h1 : minPhiW (sufWord R) ≤ (phiERun (phiERun ⟨0, by decide⟩ 0 pre).1 0 (sufWord R)).2 :=
        minPhiW_le _ _
      have h2 : (phiERun (phiERun ⟨0, by decide⟩ 0 pre).1 0 (sufWord R)).2 ≤ phiERaw (f T) := by
        dsimp only [phiERaw]
        rw [hpre, phiERun_snd_append]
        omega
      have h3 : phiERaw (f T) = phiE (f 0) := by
        rw [← hphi_const T]
        dsimp only [phiE]
        rw [stripZeros_eq_of_endsOneOrNil (hf T).1]
      omega
    rcases monotone_bounded_stabilizes (fun R => minPhiW (sufWord R)) (phiE (f 0))
        hmin_mono hmin_bnd with ⟨R0, hstab⟩
    set M := minPhiW (sufWord R0)
    let hasSt1 : ℕ → Prop := fun R =>
      ∃ s : Fin 24, s.val / 8 = 1 ∧ (phiERun s 0 (sufWord R)).2 = M
    have hst1_down : ∀ R ≥ R0, hasSt1 (R + 1) → hasSt1 R := by
      intro R hR ⟨s, hst, hs⟩
      change (phiERun s 0 (Sinf R :: sufWord R)).2 = M at hs
      simp only [phiERun] at hs
      rw [phiERun_acc] at hs
      have hleR : M ≤ (phiERun (phiEBit s (Sinf R)).1 0 (sufWord R)).2 := by
        rw [← hstab R hR]; exact minPhiW_le _ _
      have hw0 : (phiEBit s (Sinf R)).2 = 0 := by omega
      have hrem : (phiERun (phiEBit s (Sinf R)).1 0 (sufWord R)).2 = M := by omega
      exact ⟨(phiEBit s (Sinf R)).1, phiEBit_zero_st1 s (Sinf R) hst hw0, hrem⟩
    have hst1_down_le : ∀ a b, R0 ≤ a → a ≤ b → hasSt1 b → hasSt1 a := by
      intro a b ha hab hb
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact hb
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; exact hb
        · exact ih (by omega) (hst1_down b (by omega) hb)
    have hR1_exists : ∃ R1 ≥ R0, (∀ R ≥ R1, hasSt1 R) ∨ (∀ R ≥ R1, ¬ hasSt1 R) := by
      by_cases hall : ∀ R ≥ R0, hasSt1 R
      · exact ⟨R0, le_refl _, Or.inl hall⟩
      · push Not at hall
        rcases hall with ⟨R1, hR1, hnot1⟩
        refine ⟨R1, hR1, Or.inr fun R hR hstR => hnot1 (hst1_down_le R1 R hR1 hR hstR)⟩
    rcases hR1_exists with ⟨R1, hR1_ge, hst1_dich⟩
    rcases hinf (R1 + 25) with ⟨t1, ht1⟩
    have hex_rb : ∃ r, ∃ t ≥ t1, rb t = r := ⟨rb t1, t1, le_refl _, rfl⟩
    rcases exists_min_nat hex_rb with ⟨Rstar, ⟨t_wit, ht_wit, hrb_wit⟩, hRstar_min⟩
    have hRstar_ge : R1 + 25 ≤ Rstar := by
      have := ht1 t_wit ht_wit; omega
    have hRstar_le : ∀ t ≥ t1, Rstar ≤ rb t := by
      intro t ht
      by_contra hlt
      exact hRstar_min (rb t) (by omega) ⟨t, ht, rfl⟩
    rcases hinf (Rstar + 1) with ⟨Tpast, hTpast⟩
    have h_last_ex : ∃ t ≤ Tpast, t ≥ t1 ∧ rb t = Rstar := by
      refine ⟨t_wit, ?_, ht_wit, hrb_wit⟩
      by_contra hgt
      have := hTpast t_wit (by omega)
      omega
    rcases exists_max_nat_le h_last_ex with ⟨tstar, _, ⟨htstar_ge, hrb_tstar⟩, htstar_last⟩
    have hafter_tstar : ∀ t ≥ tstar + 1, Rstar + 1 ≤ rb t := by
      intro t ht
      by_cases hleP : t ≤ Tpast
      · have hne : rb t ≠ Rstar := fun heq =>
          htstar_last t (by omega) hleP ⟨by omega, heq⟩
        have hge := hRstar_le t (by omega)
        omega
      · exact hTpast t (by omega)
    -- Step tstar exits at Rstar and freezes Rstar!
    have hrank_tstar : exitRankR (f (tstar + 1)) Rstar = 1 ∨ exitRankR (f (tstar + 1)) Rstar = 2 := by
      rw [← hrb_tstar]; exact (hrb_spec tstar).2.2.2.2.2.1
    have hfrozen_Rstar : bitR (f (tstar + 1)) Rstar = Sinf Rstar ∧
        zOddR (f (tstar + 1)) Rstar = Zinf Rstar :=
      hfrozen Rstar (tstar + 1) (fun t' ht' => by have := hafter_tstar t' ht'; omega)
    -- Construct the 22-bit window bs = sufWord(Rstar + 10) dropped to length 22
    -- Notice sufWord (Rstar + 10) = bs ++ sufWord (Rstar - 12)
    have hsplit_sufWord : ∀ n k, ∃ bs : List (Fin 2),
        bs.length = k ∧ sufWord (n + k) = bs ++ sufWord n := by
      intro n k
      induction k with
      | zero => exact ⟨[], rfl, rfl⟩
      | succ k ih =>
        rcases ih with ⟨bs, hbl, hbeq⟩
        refine ⟨Sinf (n + k) :: bs, by simp [hbl], ?_⟩
        change Sinf (n + k) :: sufWord (n + k) = Sinf (n + k) :: (bs ++ sufWord n)
        rw [hbeq]
    rcases hsplit_sufWord (Rstar - 12) 22 with ⟨bs, hbs_len, hbs_eq⟩
    have hadd22 : Rstar - 12 + 22 = Rstar + 10 := by omega
    rw [hadd22] at hbs_eq
    -- Pick s0 ∈ Good(Rstar + 10), with s0.val / 8 = 1 if Case B1 holds
    have hs0_ex : ∃ s0 : Fin 24,
        (phiERun s0 0 (sufWord (Rstar + 10))).2 = M ∧
        ((∀ R ≥ R1, hasSt1 R) → s0.val / 8 = 1) := by
      rcases hst1_dich with hall1 | hno1
      · rcases hall1 (Rstar + 10) (by omega) with ⟨s0, hst, hs0⟩
        exact ⟨s0, hs0, fun _ => hst⟩
      · rcases minPhiW_exists (sufWord (Rstar + 10)) with ⟨s0, hs0⟩
        rw [hstab (Rstar + 10) (by omega)] at hs0
        exact ⟨s0, hs0, fun hall1 => absurd (hall1 R1 (le_refl _)) (hno1 R1 (le_refl _))⟩
    rcases hs0_ex with ⟨s0, hs0_M, hs0_st1⟩
    have hbs_zero : (phiERun s0 0 bs).2 = 0 := by
      rw [hbs_eq, phiERun_snd_append] at hs0_M
      have hle_tail : M ≤ (phiERun (phiERun s0 0 bs).1 0 (sufWord (Rstar - 12))).2 := by
        rw [← hstab (Rstar - 12) (by omega)]; exact minPhiW_le _ _
      omega
    rcases zeroPath22_spec s0 bs hbs_len hbs_zero with ⟨h1_in_p9, hcase_st1, hcase_not_st1⟩
    -- Identify bs[9] = Sinf Rstar, and Zinf Rstar = s9.val % 8 % 2, and (bs.drop 10).take 6
    have hbs_get : ∀ i (hi : i < 22), (bs[i]?).getD 0 = Sinf (Rstar + 9 - i) := by
      intro i hi
      have hlt_bs : i < bs.length := by omega
      have hpos : Rstar + 9 - i < Rstar + 10 := by omega
      have hb1 := hsufWord_bitR (Rstar + 10) (Rstar + 9 - i) hpos
      rw [hbs_eq] at hb1
      have hrev_idx : (sufWord (Rstar - 12)).length ≤ Rstar + 9 - i := by
        rw [hsufWord_len]; omega
      simp only [bitR, List.reverse_append] at hb1
      rw [List.getElem?_append_right (by simpa [hsufWord_len] using hrev_idx)] at hb1
      have hidx_eq : Rstar + 9 - i - (sufWord (Rstar - 12)).reverse.length = bs.length - 1 - i := by
        rw [List.length_reverse, hsufWord_len, hbs_len]; omega
      rw [hidx_eq] at hb1
      have hrev_get : bs.reverse[bs.length - 1 - i]? = bs[i]? := by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hlt_bs,
            List.getElem_reverse]
        congr 2; omega
      rw [hrev_get] at hb1
      exact hb1
    have hb9_eq : (bs[9]?).getD 0 = Sinf Rstar := by
      have := hbs_get 9 (by omega)
      simpa using this
    -- Prove Zinf Rstar = (phiERun s0 0 (bs.take 9)).1.val % 8 % 2 using t2 where rb >= Rstar + 10!
    have hZinf_eq : Zinf Rstar = (phiERun s0 0 (bs.take 9)).1.val % 8 % 2 := by
      rcases hinf (Rstar + 10) with ⟨t2, ht2⟩
      have hf2_Rstar := (hfrozen Rstar t2 (fun t' ht' => by have := ht2 t' ht'; omega)).2
      rcases hf_ends_sufWord (Rstar + 10) t2 ht2 with ⟨pre2, hpre2⟩
      have hlen2 : (f t2).length - 1 - Rstar = pre2.length + 9 := by
        have hsl := hsufWord_len (Rstar + 10)
        rw [hpre2, List.length_append]
        omega
      have htake2 : (f t2).take ((f t2).length - 1 - Rstar) = pre2 ++ bs.take 9 := by
        rw [hlen2, hpre2, hbs_eq, List.take_append]
        have h1 : pre2.take (pre2.length + 9) = pre2 := List.take_of_length_le (by omega)
        have h2 : pre2.length + 9 - pre2.length = 9 := by omega
        rw [h1, h2, List.take_append_of_le_length (by omega)]
      rw [← hf2_Rstar]
      dsimp only [zOddR]
      rw [htake2, phiERun_append, phiERun_acc]
      exact phiERun_zodd_of_mem_one _ s0 0 0 (bs.take 9) h1_in_p9
    have hrank_eq : exitRank ((phiERun s0 0 (bs.take 9)).1.val % 8 % 2) ((bs[9]?).getD 0) =
        exitRankR (f (tstar + 1)) Rstar := by
      dsimp only [exitRankR]
      rw [hfrozen_Rstar.1, hfrozen_Rstar.2, hb9_eq, hZinf_eq]
    rw [← hrank_eq] at hrank_tstar
    rcases hst1_dich with hall1 | hno1
    · have hbad := hcase_st1 (hs0_st1 hall1)
      rcases hrank_tstar with h1 | h2
      · exact hbad.1 h1
      · exact hbad.2 h2
    · -- Prove s16.val / 8 ≠ 1 since s16 ∈ Good(Rstar - 6) and Rstar - 6 ≥ R1!
      have hs16_good : (phiERun (phiERun s0 0 (bs.take 16)).1 0 (sufWord (Rstar - 6))).2 = M := by
        have hsplit16 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
        have hdrop16_eq : bs.drop 16 ++ sufWord (Rstar - 12) = sufWord (Rstar - 6) := by
          apply list_eq_of_bitR_eq
          · simp [hbs_len, hsufWord_len]; omega
          · intro k hk
            have hk_lt : k < Rstar - 6 := by simp [hbs_len, hsufWord_len] at hk; omega
            have h1 := suffix_eq_of_bitR_eq
              (w := sufWord (Rstar + 10)) (suf := bs.drop 16 ++ sufWord (Rstar - 12))
              ⟨bs.take 16, by rw [hbs_eq, ← List.append_assoc, List.take_append_drop]⟩ k hk
            rw [← h1, hsufWord_bitR (Rstar + 10) k (by omega), hsufWord_bitR (Rstar - 6) k hk_lt]
        have hfull : sufWord (Rstar + 10) = bs.take 16 ++ sufWord (Rstar - 6) :=
          calc sufWord (Rstar + 10)
            _ = bs ++ sufWord (Rstar - 12) := hbs_eq
            _ = (bs.take 16 ++ bs.drop 16) ++ sufWord (Rstar - 12) := by rw [List.take_append_drop]
            _ = bs.take 16 ++ (bs.drop 16 ++ sufWord (Rstar - 12)) := List.append_assoc _ _ _
            _ = bs.take 16 ++ sufWord (Rstar - 6) := by rw [hdrop16_eq]
        rw [hfull, phiERun_snd_append] at hs0_M
        have hle16 : M ≤ (phiERun (phiERun s0 0 (bs.take 16)).1 0 (sufWord (Rstar - 6))).2 := by
          rw [← hstab (Rstar - 6) (by omega)]; exact minPhiW_le _ _
        omega
      have hs16_ne : (phiERun s0 0 (bs.take 16)).1.val / 8 ≠ 1 := fun hst =>
        hno1 (Rstar - 6) (by omega) ⟨_, hst, hs16_good⟩
      rcases hcase_not_st1 hs16_ne hrank_tstar with ⟨hr1, hsuf6⟩
      -- Show sufOf tstar = sufWord Rstar = [0, 1, 0, 0, 0, 1] ++ sufWord (Rstar - 6)!
      have hsuf_tstar_eq : sufOf tstar = sufWord Rstar := by
        apply list_eq_of_bitR_eq
        · rw [(hrb_spec tstar).1, hrb_tstar, hsufWord_len]
        · intro k hk
          rw [(hrb_spec tstar).1, hrb_tstar] at hk
          have h1 := suffix_eq_of_bitR_eq (hrb_spec tstar).2.2.1 k
            (by rw [(hrb_spec tstar).1, hrb_tstar]; exact hk)
          have h2 := (hfrozen k tstar (fun t' ht' => by
            have := hRstar_le t' (by omega); omega)).1
          rw [← h1, h2, hsufWord_bitR Rstar k hk]
      have hsuf_starts6 : sufWord Rstar = (bs.drop 10).take 6 ++ sufWord (Rstar - 6) := by
        apply list_eq_of_bitR_eq
        · simp [hbs_len, hsufWord_len]; omega
        · intro k hk
          rw [hsufWord_len] at hk
          by_cases hlt6 : k < Rstar - 6
          · rw [hsufWord_bitR Rstar k hk]
            have h1 := suffix_eq_of_bitR_eq
              (w := (bs.drop 10).take 6 ++ sufWord (Rstar - 6)) (suf := sufWord (Rstar - 6))
              ⟨(bs.drop 10).take 6, rfl⟩ k (by rw [hsufWord_len]; exact hlt6)
            rw [h1, hsufWord_bitR (Rstar - 6) k hlt6]
          · rw [hsufWord_bitR Rstar k hk]
            simp only [bitR, List.reverse_append]
            rw [List.getElem?_append_right (by simp [hsufWord_len]; omega)]
            have hlen6 : ((bs.drop 10).take 6).length = 6 := by simp [hbs_len]
            have hidx_r : k - (sufWord (Rstar - 6)).reverse.length = 5 - (Rstar - 1 - k) := by
              rw [List.length_reverse, hsufWord_len]; omega
            rw [hidx_r]
            have hrev6 : ((bs.drop 10).take 6).reverse[5 - (Rstar - 1 - k)]? =
                ((bs.drop 10).take 6)[Rstar - 1 - k]? := by
              rw [List.getElem?_eq_getElem (by rw [List.length_reverse, hlen6]; omega),
                  List.getElem?_eq_getElem (by rw [hlen6]; omega), List.getElem_reverse]
              congr 2; rw [hlen6]; omega
            rw [hrev6, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
            have hb := hbs_get (10 + (Rstar - 1 - k)) (by omega)
            have hk_eq : Rstar + 9 - (10 + (Rstar - 1 - k)) = k := by omega
            rw [hk_eq] at hb
            exact hb.symm
      rw [hsuf6] at hsuf_starts6
      have hno6_tstar := (hrb_spec tstar).2.2.2.2.2.2
      rw [hrb_tstar] at hno6_tstar
      exact hno6_tstar (hrank_eq.symm.trans hr1) ⟨sufWord (Rstar - 6), hsuf_tstar_eq.trans hsuf_starts6⟩
  · -- Case A: lim inf rb(t) < ∞
    push Not at hinf
    rcases hinf with ⟨Rbound, hRbound⟩
    have hex_le : ∃ R, ∀ T, ∃ t ≥ T, rb t ≤ R :=
      ⟨Rbound, fun T => by rcases hRbound T with ⟨t, ht, hlt⟩; exact ⟨t, ht, by omega⟩⟩
    rcases exists_min_nat hex_le with ⟨Rstar, hRstar_io, hRstar_min⟩
    have hT1_ex : ∃ T1, ∀ t ≥ T1, Rstar ≤ rb t := by
      cases Rstar with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ Rprev =>
        have hnot := hRstar_min Rprev (by omega)
        push Not at hnot
        rcases hnot with ⟨T1, hT1⟩
        exact ⟨T1, fun t ht => by have := hT1 t ht; omega⟩
    rcases hT1_ex with ⟨T1, hT1⟩
    have hhit : ∀ T ≥ T1, ∃ t ≥ T, rb t = Rstar := by
      intro T hT
      rcases hRstar_io T with ⟨t, ht, hle⟩
      have hge := hT1 t (by omega)
      exact ⟨t, ht, by omega⟩
    rcases hhit T1 (le_refl _) with ⟨t1, ht1, hrb1⟩
    rcases hhit (t1 + 1) (by omega) with ⟨t2, ht2, hrb2⟩
    rcases hhit (t2 + 1) (by omega) with ⟨t3, ht3, hrb3⟩
    have h1 : 1 ≤ exitRankR (f (t1 + 1)) Rstar := by
      have := (hrb_spec t1).2.2.2.2.2.1; rw [hrb1] at this; omega
    have h12 : exitRankR (f (t1 + 1)) Rstar ≤ exitRankR (f t2) Rstar :=
      hrank_mono Rstar (t1 + 1) t2 ht2 (fun t ht _ => hT1 t (by omega))
    have h2 : exitRankR (f t2) Rstar < exitRankR (f (t2 + 1)) Rstar := by
      have := (hrb_spec t2).2.2.2.2.1; rw [hrb2] at this; exact this
    have h23 : exitRankR (f (t2 + 1)) Rstar ≤ exitRankR (f t3) Rstar :=
      hrank_mono Rstar (t2 + 1) t3 ht3 (fun t ht _ => hT1 t (by omega))
    have h3 : exitRankR (f t3) Rstar < exitRankR (f (t3 + 1)) Rstar := by
      have := (hrb_spec t3).2.2.2.2.1; rw [hrb3] at this; exact this
    have h3_bnd : exitRankR (f (t3 + 1)) Rstar = 1 ∨ exitRankR (f (t3 + 1)) Rstar = 2 := by
      have := (hrb_spec t3).2.2.2.2.2.1; rw [hrb3] at this; exact this
    omega

/-- **UNCONDITIONAL TERMINATION OF `G_bounce` ON ALL `Z : List ℕ`** (Zero `sorry`, zero fuel). -/
theorem bounce_terminates_gb : ∀ Z : List ℕ, EmpRReachableGB (enc31 ⟨.mAL, [], Z⟩) :=
  bounce_terminates_of_phiE_tight_wf phiE_tight_wf


end BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB
