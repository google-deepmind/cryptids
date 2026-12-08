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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD.SolutionPart0

/-!
# Zero-`P` Exact 4-Function Recursion (`CallF / CallT / alT / bounceFast`) & Soundness Bridge

Proves total computable zero-`P` functions `callF`, `callT`, `alTOnF`, `alTOnT`, `alTOnEmpty`,
and `bounceFast` by well-founded recursion on `bitLenZ Z` (zero fuel!), certifies their exact
`stepSeg31` raw-TM soundness (`bounceFast_sound`), and exposes the 1-line termination hook
`bounce_terminates_of_measure`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD

/-! ## 1. Reachability & Basic Helpers -/

/-- Reachability from `cfg` to either an `Empty-R` segmented configuration (`Z = []`)
or a halting raw `tm31` configuration. -/
def EmpRReachable (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ m P, ReachesStar tm31 cfg (enc31 ⟨m, P, []⟩)) ∨
  (∃ cfg', ReachesStar tm31 cfg cfg' ∧ step tm31 cfg' = none)

theorem empR_of_empty (m : Mode31) (P : List PElem31) :
    EmpRReachable (enc31 ⟨m, P, []⟩) :=
  Or.inl ⟨m, P, ReachesStar.refl tm31 _⟩

theorem empR_of_reachesStar {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : ReachesStar tm31 c1 c2) (hr : EmpRReachable c2) : EmpRReachable c1 := by
  rcases hr with ⟨m, P, h2⟩ | ⟨cf, h2, hnone⟩
  · exact Or.inl ⟨m, P, ReachesStar.trans h h2⟩
  · exact Or.inr ⟨cf, ReachesStar.trans h h2, hnone⟩

theorem empR_of_reachesPlus {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : ReachesPlus tm31 c1 c2) (hr : EmpRReachable c2) : EmpRReachable c1 :=
  empR_of_reachesStar (ReachesPlus.to_star h) hr

theorem reachesStar_of_stepSeg31 {s s' : SegState31} {dt : ℕ}
    (hs : stepSeg31 s = some (s', dt)) :
    ReachesStar tm31 (enc31 s) (enc31 s') :=
  ReachesPlus.to_star (stepSeg31_reachesPlus hs)

theorem empR_of_stepSeg31 {s s' : SegState31} {dt : ℕ}
    (hs : stepSeg31 s = some (s', dt)) (hr : EmpRReachable (enc31 s')) :
    EmpRReachable (enc31 s) :=
  empR_of_reachesStar (reachesStar_of_stepSeg31 hs) hr

theorem empR_of_haltSeg31 {s : SegState31} (hs : stepSeg31 s = none) :
    EmpRReachable (enc31 s) := by
  rcases stepSeg31_halt s hs with ⟨cf, hm, hnone⟩
  exact Or.inr ⟨cf, ⟨1, hm⟩, hnone⟩

/-- Unwind `q` pairs of `1`s from `(false, 2 * q + r)` onto `Z` in `mAL`. -/
theorem unwind_false_even (q r : ℕ) (Ps : List PElem31) (Z : List ℕ) :
    ReachesStar tm31 (enc31 ⟨.mAL, (false, 2 * q + r) :: Ps, Z⟩)
      (enc31 ⟨.mAL, (false, r) :: Ps, List.replicate q 1 ++ Z⟩) := by
  induction q generalizing Z with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact ReachesStar.refl tm31 _
  | succ q ih =>
    have hstep : stepSeg31 ⟨.mAL, (false, 2 * (q + 1) + r) :: Ps, Z⟩ =
        some (⟨.mAL, (false, 2 * q + r) :: Ps, 1 :: Z⟩, 4) := by
      have heq : 2 * (q + 1) + r = (2 * q + r) + 2 := by omega
      rw [heq]; rfl
    have h1 := reachesStar_of_stepSeg31 hstep
    have h2 := ih (1 :: Z)
    have hrep : List.replicate (q + 1) 1 ++ Z = List.replicate q 1 ++ (1 :: Z) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    exact ReachesStar.trans h1 h2

/-! ## 2. Exact Zero-`P` Result Types, Bit-Length Bounds, & Soundness Combinators -/

def bitLenZ : List ℕ → ℕ
  | [] => 0
  | z :: Zs => z + 1 + bitLenZ Zs

theorem bitLenZ_append (A B : List ℕ) : bitLenZ (A ++ B) = bitLenZ A + bitLenZ B := by
  induction A with
  | nil => simp [bitLenZ]
  | cons a As ih => simp [bitLenZ, ih]; omega

theorem bitLenZ_replicate_one (q : ℕ) : bitLenZ (List.replicate q 1) = 2 * q := by
  induction q with
  | zero => simp [bitLenZ]
  | succ q ih => simp [List.replicate_succ, bitLenZ, ih]; omega

theorem bitLenZ_push0Z_le (Z : List ℕ) : bitLenZ (push0Z Z) ≤ bitLenZ Z + 1 := by
  cases Z with
  | nil => simp [push0Z, bitLenZ]
  | cons z Zs => simp [push0Z, bitLenZ]; omega

theorem bitLenZ_push0Z2_le (Z : List ℕ) : bitLenZ (push0Z (push0Z Z)) ≤ bitLenZ Z + 2 := by
  have h1 := bitLenZ_push0Z_le (push0Z Z)
  have h2 := bitLenZ_push0Z_le Z
  omega

inductive CallFRes where
  | halt : CallFRes
  | empty : CallFRes
  | r0 : List ℕ → CallFRes
  | r1 : List ℕ → CallFRes
  deriving DecidableEq, Repr

inductive CallTRes where
  | halt : CallTRes
  | empty : CallTRes
  | rT : List ℕ → CallTRes
  | rF0 : List ℕ → CallTRes
  | rF1 : List ℕ → CallTRes
  deriving DecidableEq, Repr

inductive BounceRes where
  | halt : BounceRes
  | empty : BounceRes
  | next : List ℕ → BounceRes
  deriving DecidableEq, Repr

def callFBound (b : ℕ) : CallFRes → Prop
  | .halt => True
  | .empty => True
  | .r0 W => bitLenZ W ≤ b + 1
  | .r1 W => bitLenZ W ≤ b

def callTBound (b : ℕ) : CallTRes → Prop
  | .halt => True
  | .empty => True
  | .rT W => bitLenZ W ≤ b + 1
  | .rF0 W => bitLenZ W ≤ b + 2
  | .rF1 W => bitLenZ W ≤ b + 1

def CallFSound (dBot : ℕ) (Ps : List PElem31) (c : Cfg (Fin 2) (Fin 6)) : CallFRes → Prop
  | .halt => EmpRReachable c
  | .empty => EmpRReachable c
  | .r0 W => ReachesStar tm31 c (enc31 ⟨.mAL, (false, dBot) :: Ps, W⟩)
  | .r1 W => ReachesStar tm31 c (enc31 ⟨.mAL, (false, dBot + 1) :: Ps, W⟩)

def CallTSound (dBot : ℕ) (Ps : List PElem31) (c : Cfg (Fin 2) (Fin 6)) : CallTRes → Prop
  | .halt => EmpRReachable c
  | .empty => EmpRReachable c
  | .rT W => ReachesStar tm31 c (enc31 ⟨.mAL, (true, dBot) :: Ps, W⟩)
  | .rF0 W => ReachesStar tm31 c (enc31 ⟨.mAL, (false, dBot) :: Ps, W⟩)
  | .rF1 W => ReachesStar tm31 c (enc31 ⟨.mAL, (false, dBot + 1) :: Ps, W⟩)

def BounceSound (c : Cfg (Fin 2) (Fin 6)) : BounceRes → Prop
  | .halt => EmpRReachable c
  | .empty => EmpRReachable c
  | .next W => ReachesStar tm31 c (enc31 ⟨.mAL, [], W⟩)

theorem callFSound_of_reachesStar {dBot : ℕ} {Ps : List PElem31}
    {c1 c2 : Cfg (Fin 2) (Fin 6)} {r : CallFRes}
    (h : ReachesStar tm31 c1 c2) (hr : CallFSound dBot Ps c2 r) : CallFSound dBot Ps c1 r := by
  cases r with
  | halt => exact empR_of_reachesStar h hr
  | empty => exact empR_of_reachesStar h hr
  | r0 W => exact ReachesStar.trans h hr
  | r1 W => exact ReachesStar.trans h hr

theorem callTSound_of_reachesStar {dBot : ℕ} {Ps : List PElem31}
    {c1 c2 : Cfg (Fin 2) (Fin 6)} {r : CallTRes}
    (h : ReachesStar tm31 c1 c2) (hr : CallTSound dBot Ps c2 r) : CallTSound dBot Ps c1 r := by
  cases r with
  | halt => exact empR_of_reachesStar h hr
  | empty => exact empR_of_reachesStar h hr
  | rT W => exact ReachesStar.trans h hr
  | rF0 W => exact ReachesStar.trans h hr
  | rF1 W => exact ReachesStar.trans h hr

theorem bounceSound_of_reachesStar {c1 c2 : Cfg (Fin 2) (Fin 6)} {r : BounceRes}
    (h : ReachesStar tm31 c1 c2) (hr : BounceSound c2 r) : BounceSound c1 r := by
  cases r with
  | halt => exact empR_of_reachesStar h hr
  | empty => exact empR_of_reachesStar h hr
  | next W => exact ReachesStar.trans h hr

def shift3F : CallFRes → CallFRes
  | .halt => .halt
  | .empty => .empty
  | .r0 W => .r1 (1 :: W)
  | .r1 W => .r0 (1 :: 1 :: W)

def wrapAddOnes3T : CallFRes → CallTRes
  | .halt => .halt
  | .empty => .empty
  | .r0 W => match W with | [] => .empty | _ :: _ => .rF0 (3 :: W)
  | .r1 W =>
    match W with
    | [] => .empty
    | w :: Ws => .rF1 (1 :: (w + 2) :: Ws)

def castFToT : CallFRes → CallTRes
  | .halt => .halt
  | .empty => .empty
  | .r0 W => .rF0 W
  | .r1 W => .rF1 W

/-- Closed-form `alF` on `P_F` for `d = 0` or `d ≥ 2` (ZERO recursion!). -/
def alFOnFClosed (d : ℕ) (Z : List ℕ) : CallFRes :=
  match Z with
  | [] => .empty
  | _ :: _ =>
    if d % 2 = 0 then
      match push0Z (push0Z (List.replicate (d / 2) 1 ++ Z)) with
      | [] => .empty
      | z' :: Zs' => .r0 (z' :: Zs')
    else
      match push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ Z)) with
      | [] => .empty
      | z' :: Zs' => .r1 (1 :: z' :: Zs')

/-- Closed-form `alF` on `P_T` for `d = 0` or `d ≥ 2` (ZERO recursion!). -/
def alFOnTClosed (d : ℕ) (Z : List ℕ) : CallTRes :=
  match Z with
  | [] => .empty
  | _ :: _ =>
    if d % 2 = 0 then
      match push0Z (push0Z (List.replicate (d / 2) 1 ++ Z)) with
      | [] => .empty
      | z' :: Zs' => .rT (z' :: Zs')
    else
      match push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ Z)) with
      | [] => .empty
      | z' :: Zs' => .rF0 (3 :: z' :: Zs')

/-- Closed-form `alF` on `P = []` for `d = 0` or `d ≥ 2` (ZERO recursion!). -/
def alFOnEmptyClosed (d : ℕ) (Z : List ℕ) : BounceRes :=
  match Z with
  | [] => .empty
  | _ :: _ =>
    if d % 2 = 0 then
      match push0Z (push0Z (List.replicate (d / 2) 1 ++ Z)) with
      | [] => .empty
      | z' :: Zs' => .next (z' :: Zs')
    else
      match push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ Z)) with
      | [] => .empty
      | z' :: Zs' => .next (3 :: z' :: Zs')

theorem shift3F_bound {b : ℕ} {r : CallFRes} (h : callFBound b r) :
    callFBound (b + 3) (shift3F r) := by
  cases r with
  | halt | empty => trivial
  | r0 W => simp only [callFBound, shift3F, bitLenZ] at h ⊢; omega
  | r1 W => simp only [callFBound, shift3F, bitLenZ] at h ⊢; omega

theorem castFToT_shift3F_bound {b : ℕ} {r : CallFRes} (h : callFBound b r) :
    callTBound (b + 2) (castFToT (shift3F r)) := by
  cases r with
  | halt | empty => trivial
  | r0 W => simp only [callFBound, shift3F, castFToT, callTBound, bitLenZ] at h ⊢; omega
  | r1 W => simp only [callFBound, shift3F, castFToT, callTBound, bitLenZ] at h ⊢; omega

theorem wrapAddOnes3T_bound {b : ℕ} {r : CallFRes} (h : callFBound b r) :
    callTBound (b + 3) (wrapAddOnes3T r) := by
  cases r with
  | halt | empty => trivial
  | r0 W =>
    cases W with
    | nil => trivial
    | cons w Ws => simp only [callFBound, wrapAddOnes3T, callTBound, bitLenZ] at h ⊢; omega
  | r1 W =>
    cases W with
    | nil => trivial
    | cons w Ws => simp only [callFBound, wrapAddOnes3T, callTBound, bitLenZ] at h ⊢; omega

theorem alFOnFClosed_bound (d : ℕ) (hd : d = 0 ∨ 2 ≤ d) (Z : List ℕ) :
    callFBound (bitLenZ Z + d + 1) (alFOnFClosed d Z) := by
  cases Z with
  | nil => trivial
  | cons z Zs =>
    simp only [alFOnFClosed]
    by_cases hev : d % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hp := bitLenZ_push0Z2_le (List.replicate (d / 2) 1 ++ (z :: Zs))
      rw [bitLenZ_append, bitLenZ_replicate_one] at hp
      cases heq : push0Z (push0Z (List.replicate (d / 2) 1 ++ (z :: Zs))) with
      | nil => trivial
      | cons z' Zs' =>
        rw [heq] at hp
        simp only [callFBound]
        omega
    · simp only [hev, ↓reduceIte]
      have hp := bitLenZ_push0Z2_le (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))
      rw [bitLenZ_append, bitLenZ_replicate_one] at hp
      cases heq : push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))) with
      | nil => trivial
      | cons z' Zs' =>
        rw [heq] at hp
        simp only [callFBound, bitLenZ] at hp ⊢
        omega

theorem alFOnTClosed_bound (d : ℕ) (hd : d = 0 ∨ 2 ≤ d) (Z : List ℕ) :
    callTBound (bitLenZ Z + d + 1) (alFOnTClosed d Z) := by
  cases Z with
  | nil => trivial
  | cons z Zs =>
    simp only [alFOnTClosed]
    by_cases hev : d % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hp := bitLenZ_push0Z2_le (List.replicate (d / 2) 1 ++ (z :: Zs))
      rw [bitLenZ_append, bitLenZ_replicate_one] at hp
      cases heq : push0Z (push0Z (List.replicate (d / 2) 1 ++ (z :: Zs))) with
      | nil => trivial
      | cons z' Zs' =>
        rw [heq] at hp
        simp only [callTBound]
        omega
    · simp only [hev, ↓reduceIte]
      have hp := bitLenZ_push0Z2_le (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))
      rw [bitLenZ_append, bitLenZ_replicate_one] at hp
      cases heq : push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))) with
      | nil => trivial
      | cons z' Zs' =>
        rw [heq] at hp
        simp only [callTBound, bitLenZ] at hp ⊢
        omega

theorem callFBound_mono {a b : ℕ} (hab : a ≤ b) {r : CallFRes} (h : callFBound a r) :
    callFBound b r := by
  cases r with
  | halt | empty => trivial
  | r0 W => simp only [callFBound] at h ⊢; omega
  | r1 W => simp only [callFBound] at h ⊢; omega

theorem callTBound_mono {a b : ℕ} (hab : a ≤ b) {r : CallTRes} (h : callTBound a r) :
    callTBound b r := by
  cases r with
  | halt | empty => trivial
  | rT W => simp only [callTBound] at h ⊢; omega
  | rF0 W => simp only [callTBound] at h ⊢; omega
  | rF1 W => simp only [callTBound] at h ⊢; omega

theorem shift3F_sound {dBot : ℕ} {Ps : List PElem31} {c : Cfg (Fin 2) (Fin 6)}
    {r : CallFRes} (hr : CallFSound (dBot + 3) Ps c r) : CallFSound dBot Ps c (shift3F r) := by
  cases r with
  | halt => exact hr
  | empty => exact hr
  | r0 W =>
    have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, dBot + 3) :: Ps, W⟩)
        (enc31 ⟨.mAL, (false, dBot + 1) :: Ps, 1 :: W⟩) :=
      reachesStar_of_stepSeg31 (by show stepSeg31 ⟨.mAL, (false, (dBot + 1) + 2) :: Ps, W⟩ = _; rfl)
    exact ReachesStar.trans hr h1
  | r1 W =>
    have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, dBot + 4) :: Ps, W⟩)
        (enc31 ⟨.mAL, (false, dBot + 2) :: Ps, 1 :: W⟩) :=
      reachesStar_of_stepSeg31 (by show stepSeg31 ⟨.mAL, (false, (dBot + 2) + 2) :: Ps, W⟩ = _; rfl)
    have h2 : ReachesStar tm31 (enc31 ⟨.mAL, (false, dBot + 2) :: Ps, 1 :: W⟩)
        (enc31 ⟨.mAL, (false, dBot) :: Ps, 1 :: 1 :: W⟩) :=
      reachesStar_of_stepSeg31 rfl
    exact ReachesStar.trans hr (ReachesStar.trans h1 h2)

theorem castFToT_sound {dBot : ℕ} {Ps : List PElem31} {c : Cfg (Fin 2) (Fin 6)}
    {r : CallFRes} (hr : CallFSound dBot Ps c r) : CallTSound dBot Ps c (castFToT r) := by
  cases r with
  | halt => exact hr
  | empty => exact hr
  | r0 W => exact hr
  | r1 W => exact hr

theorem wrapAddOnes3T_sound {dBot : ℕ} {Ps : List PElem31} {c : Cfg (Fin 2) (Fin 6)}
    {r : CallFRes} (hr : CallFSound 2 ((false, dBot) :: Ps) c r) :
    CallTSound dBot Ps c (wrapAddOnes3T r) := by
  cases r with
  | halt => exact hr
  | empty => exact hr
  | r0 W =>
    cases W with
    | nil => exact empR_of_reachesStar hr (empR_of_empty .mAL ((false, 2) :: (false, dBot) :: Ps))
    | cons w Ws =>
      have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 2) :: (false, dBot) :: Ps, w :: Ws⟩)
          (enc31 ⟨.mAL, (false, 0) :: (false, dBot) :: Ps, 1 :: w :: Ws⟩) :=
        reachesStar_of_stepSeg31 rfl
      have h2 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 0) :: (false, dBot) :: Ps, 1 :: w :: Ws⟩)
          (enc31 ⟨.mAL, (false, dBot) :: Ps, 3 :: w :: Ws⟩) :=
        reachesStar_of_stepSeg31 rfl
      exact ReachesStar.trans hr (ReachesStar.trans h1 h2)
  | r1 W =>
    cases W with
    | nil => exact empR_of_reachesStar hr (empR_of_empty .mAL ((false, 3) :: (false, dBot) :: Ps))
    | cons w Ws =>
      have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 3) :: (false, dBot) :: Ps, w :: Ws⟩)
          (enc31 ⟨.mAL, (false, 1) :: (false, dBot) :: Ps, 1 :: w :: Ws⟩) :=
        reachesStar_of_stepSeg31 rfl
      have h2 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 1) :: (false, dBot) :: Ps, 1 :: w :: Ws⟩)
          (enc31 ⟨.mAR, (false, dBot + 3) :: Ps, 0 :: w :: Ws⟩) :=
        reachesStar_of_stepSeg31 rfl
      have h3 : ReachesStar tm31 (enc31 ⟨.mAR, (false, dBot + 3) :: Ps, 0 :: w :: Ws⟩)
          (enc31 ⟨.mAL, (false, dBot + 3) :: Ps, (w + 2) :: Ws⟩) :=
        reachesStar_of_stepSeg31 rfl
      have h4 : ReachesStar tm31 (enc31 ⟨.mAL, (false, dBot + 3) :: Ps, (w + 2) :: Ws⟩)
          (enc31 ⟨.mAL, (false, dBot + 1) :: Ps, 1 :: (w + 2) :: Ws⟩) :=
        reachesStar_of_stepSeg31
          (by show stepSeg31 ⟨.mAL, (false, (dBot + 1) + 2) :: Ps, (w + 2) :: Ws⟩ = _; rfl)
      exact ReachesStar.trans hr (ReachesStar.trans h1 (ReachesStar.trans h2 (ReachesStar.trans h3 h4)))

theorem alF_odd_step (d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 ≠ 0)
    (Pbot : List PElem31) (W : List ℕ) :
    ReachesStar tm31 (enc31 ⟨.mAL, (false, d) :: Pbot, W⟩)
      (enc31 ⟨.mAL, addOnes3 Pbot, push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ W))⟩) := by
  have hdeq : d = 2 * (d / 2 - 1) + 3 := by omega
  have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, d) :: Pbot, W⟩)
      (enc31 ⟨.mAL, (false, 3) :: Pbot, List.replicate (d / 2 - 1) 1 ++ W⟩) := by
    have h0 := unwind_false_even (d / 2 - 1) 3 Pbot W
    rwa [← hdeq] at h0
  have h2 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 3) :: Pbot, List.replicate (d / 2 - 1) 1 ++ W⟩)
      (enc31 ⟨.mAL, (false, 1) :: Pbot, 1 :: (List.replicate (d / 2 - 1) 1 ++ W)⟩) :=
    reachesStar_of_stepSeg31 rfl
  have h3 : ReachesStar tm31
      (enc31 ⟨.mAL, (false, 1) :: Pbot, 1 :: (List.replicate (d / 2 - 1) 1 ++ W)⟩)
      (enc31 ⟨.mAR, addOnes3 Pbot, 0 :: (List.replicate (d / 2 - 1) 1 ++ W)⟩) :=
    reachesStar_of_stepSeg31 rfl
  have h4 : ReachesStar tm31
      (enc31 ⟨.mAR, addOnes3 Pbot, 0 :: (List.replicate (d / 2 - 1) 1 ++ W)⟩)
      (enc31 ⟨.mAL, addOnes3 Pbot, push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ W))⟩) :=
    reachesStar_of_stepSeg31 rfl
  exact ReachesStar.trans h1 (ReachesStar.trans h2 (ReachesStar.trans h3 h4))

theorem alF_even_step (d : ℕ) (hev : d % 2 = 0)
    (Pbot : List PElem31) (W : List ℕ) :
    ReachesStar tm31 (enc31 ⟨.mAL, (false, d) :: Pbot, W⟩)
      (enc31 ⟨.mAL, Pbot, push0Z (push0Z (List.replicate (d / 2) 1 ++ W))⟩) := by
  have hdeq : d = 2 * (d / 2) + 0 := by omega
  have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, d) :: Pbot, W⟩)
      (enc31 ⟨.mAL, (false, 0) :: Pbot, List.replicate (d / 2) 1 ++ W⟩) := by
    have h0 := unwind_false_even (d / 2) 0 Pbot W
    rwa [← hdeq] at h0
  have h2 : ReachesStar tm31
      (enc31 ⟨.mAL, (false, 0) :: Pbot, List.replicate (d / 2) 1 ++ W⟩)
      (enc31 ⟨.mAL, Pbot, push0Z (push0Z (List.replicate (d / 2) 1 ++ W))⟩) :=
    reachesStar_of_stepSeg31 rfl
  exact ReachesStar.trans h1 h2

theorem alFOnFClosed_sound (d : ℕ) (hd : d = 0 ∨ 2 ≤ d) (Z : List ℕ)
    (dBot : ℕ) (Ps : List PElem31) :
    CallFSound dBot Ps (enc31 ⟨.mAL, (false, d) :: (false, dBot) :: Ps, Z⟩) (alFOnFClosed d Z) := by
  cases Z with
  | nil => exact empR_of_empty .mAL ((false, d) :: (false, dBot) :: Ps)
  | cons z Zs =>
    simp only [alFOnFClosed]
    by_cases hev : d % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hr := alF_even_step d hev ((false, dBot) :: Ps) (z :: Zs)
      cases heq : push0Z (push0Z (List.replicate (d / 2) 1 ++ (z :: Zs))) with
      | nil => rw [heq] at hr; exact empR_of_reachesStar hr (empR_of_empty _ _)
      | cons z' Zs' => rw [heq] at hr; exact hr
    · simp only [hev, ↓reduceIte]
      have hd3 : 3 ≤ d := by omega
      have hr := alF_odd_step d hd3 hev ((false, dBot) :: Ps) (z :: Zs)
      cases heq : push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))) with
      | nil => rw [heq] at hr; exact empR_of_reachesStar hr (empR_of_empty _ _)
      | cons z' Zs' =>
        rw [heq] at hr
        have hstep : ReachesStar tm31 (enc31 ⟨.mAL, (false, dBot + 3) :: Ps, z' :: Zs'⟩)
            (enc31 ⟨.mAL, (false, dBot + 1) :: Ps, 1 :: z' :: Zs'⟩) :=
          reachesStar_of_stepSeg31
            (by show stepSeg31 ⟨.mAL, (false, (dBot + 1) + 2) :: Ps, z' :: Zs'⟩ = _; rfl)
        exact ReachesStar.trans hr hstep

theorem alFOnTClosed_sound (d : ℕ) (hd : d = 0 ∨ 2 ≤ d) (Z : List ℕ)
    (dBot : ℕ) (Ps : List PElem31) :
    CallTSound dBot Ps (enc31 ⟨.mAL, (false, d) :: (true, dBot) :: Ps, Z⟩) (alFOnTClosed d Z) := by
  cases Z with
  | nil => exact empR_of_empty .mAL ((false, d) :: (true, dBot) :: Ps)
  | cons z Zs =>
    simp only [alFOnTClosed]
    by_cases hev : d % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hr := alF_even_step d hev ((true, dBot) :: Ps) (z :: Zs)
      cases heq : push0Z (push0Z (List.replicate (d / 2) 1 ++ (z :: Zs))) with
      | nil => rw [heq] at hr; exact empR_of_reachesStar hr (empR_of_empty _ _)
      | cons z' Zs' => rw [heq] at hr; exact hr
    · simp only [hev, ↓reduceIte]
      have hd3 : 3 ≤ d := by omega
      have hr := alF_odd_step d hd3 hev ((true, dBot) :: Ps) (z :: Zs)
      cases heq : push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))) with
      | nil => rw [heq] at hr; exact empR_of_reachesStar hr (empR_of_empty _ _)
      | cons z' Zs' =>
        rw [heq] at hr
        have h1 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 2) :: (false, dBot) :: Ps, z' :: Zs'⟩)
            (enc31 ⟨.mAL, (false, 0) :: (false, dBot) :: Ps, 1 :: z' :: Zs'⟩) :=
          reachesStar_of_stepSeg31 rfl
        have h2 : ReachesStar tm31 (enc31 ⟨.mAL, (false, 0) :: (false, dBot) :: Ps, 1 :: z' :: Zs'⟩)
            (enc31 ⟨.mAL, (false, dBot) :: Ps, 3 :: z' :: Zs'⟩) :=
          reachesStar_of_stepSeg31 rfl
        exact ReachesStar.trans hr (ReachesStar.trans h1 h2)

theorem alFOnEmptyClosed_sound (d : ℕ) (hd : d = 0 ∨ 2 ≤ d) (Z : List ℕ) :
    BounceSound (enc31 ⟨.mAL, [(false, d)], Z⟩) (alFOnEmptyClosed d Z) := by
  cases Z with
  | nil => exact empR_of_empty .mAL [(false, d)]
  | cons z Zs =>
    simp only [alFOnEmptyClosed]
    by_cases hev : d % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hr := alF_even_step d hev [] (z :: Zs)
      cases heq : push0Z (push0Z (List.replicate (d / 2) 1 ++ (z :: Zs))) with
      | nil => rw [heq] at hr; exact empR_of_reachesStar hr (empR_of_empty _ _)
      | cons z' Zs' => rw [heq] at hr; exact hr
    · simp only [hev, ↓reduceIte]
      have hd3 : 3 ≤ d := by omega
      have hr := alF_odd_step d hd3 hev [] (z :: Zs)
      cases heq : push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ (z :: Zs))) with
      | nil => rw [heq] at hr; exact empR_of_reachesStar hr (empR_of_empty _ _)
      | cons z' Zs' =>
        rw [heq] at hr
        have h1 : ReachesStar tm31 (enc31 ⟨.mAL, [(false, 2)], z' :: Zs'⟩)
            (enc31 ⟨.mAL, [(false, 0)], 1 :: z' :: Zs'⟩) :=
          reachesStar_of_stepSeg31 rfl
        have h2 : ReachesStar tm31 (enc31 ⟨.mAL, [(false, 0)], 1 :: z' :: Zs'⟩)
            (enc31 ⟨.mAL, [], 3 :: z' :: Zs'⟩) :=
          reachesStar_of_stepSeg31 rfl
        exact ReachesStar.trans hr (ReachesStar.trans h1 h2)

/-! ## 3. Well-Founded Total Computable `evalFTCore` (Bounds + Soundness Simultaneously) -/

inductive FTQuery where
  | callF (isDR : Bool) (Z : List ℕ)
  | callT (isDR : Bool) (Z : List ℕ)
  | alTOnF (d : ℕ) (Z : List ℕ)
  | alTOnT (d : ℕ) (Z : List ℕ)

def FTQuery.resType : FTQuery → Type
  | .callF _ _ => CallFRes
  | .callT _ _ => CallTRes
  | .alTOnF _ _ => CallFRes
  | .alTOnT _ _ => CallTRes

def FTQuery.measure : FTQuery → ℕ
  | .callF _ Z => bitLenZ Z
  | .callT _ Z => bitLenZ Z
  | .alTOnF _ Z => bitLenZ Z
  | .alTOnT _ Z => bitLenZ Z

def FTQuery.bound : (q : FTQuery) → q.resType → Prop
  | .callF _ Z, r => callFBound (bitLenZ Z) r
  | .callT _ Z, r => callTBound (bitLenZ Z) r
  | .alTOnF d Z, r => callFBound (bitLenZ Z + d + 2) r
  | .alTOnT d Z, r => callTBound (bitLenZ Z + d + 2) r

def FTQuery.sound : (q : FTQuery) → q.resType → Prop
  | .callF isDR Z, r =>
    ∀ dBot Ps, CallFSound dBot Ps (enc31 ⟨if isDR then .mDR else .mAR, (false, dBot) :: Ps, Z⟩) r
  | .callT isDR Z, r =>
    ∀ dBot Ps, CallTSound dBot Ps (enc31 ⟨if isDR then .mDR else .mAR, (true, dBot) :: Ps, Z⟩) r
  | .alTOnF d Z, r =>
    ∀ dBot Ps, CallFSound dBot Ps (enc31 ⟨.mAL, (true, d) :: (false, dBot) :: Ps, Z⟩) r
  | .alTOnT d Z, r =>
    ∀ dBot Ps, CallTSound dBot Ps (enc31 ⟨.mAL, (true, d) :: (true, dBot) :: Ps, Z⟩) r

def evalFTCore : (q : FTQuery) → { r : q.resType // q.bound r ∧ q.sound r }
  | .callF false [] =>
    ⟨.empty, trivial, fun dBot Ps => empR_of_empty .mAR ((false, dBot) :: Ps)⟩
  | .callF false (0 :: Zs) =>
    match heq : push0Z (push0Z Zs) with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (by rw [heq]; exact empR_of_empty .mAL ((false, dBot) :: Ps))⟩
    | w :: Ws =>
      ⟨.r0 (w :: Ws),
        by
          have hp := bitLenZ_push0Z2_le Zs
          rw [heq] at hp
          simp only [FTQuery.bound, callFBound, bitLenZ] at hp ⊢
          omega,
        fun dBot Ps => by
          have h1 : ReachesStar tm31 (enc31 ⟨.mAR, (false, dBot) :: Ps, 0 :: Zs⟩)
              (enc31 ⟨.mAL, (false, dBot) :: Ps, push0Z (push0Z Zs)⟩) :=
            reachesStar_of_stepSeg31 rfl
          rw [heq] at h1; exact h1⟩
  | .callF false (1 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((true, 0) :: (false, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (1 :: 0 :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnF 0 Z1)
        ⟨r2,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        ⟨alFOnFClosed 0 Z1,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound 0 (Or.inl rfl) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps)))
              (alFOnFClosed_sound 0 (Or.inl rfl) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        match Z1, h1, hs1 with
        | [], _, hs1' =>
          ⟨.empty, trivial, fun dBot Ps =>
            empR_of_reachesStar
              (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' 0 ((false, dBot) :: Ps)))
              (empR_of_empty .mAL ((false, 1) :: (false, dBot) :: Ps))⟩
        | 0 :: Z1', h1', hs1' =>
          have hlt : bitLenZ Z1' < bitLenZ (1 :: 0 :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
          ⟨shift3F r2,
            callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (shift3F_bound hr2),
            fun dBot Ps =>
              callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (shift3F_sound (hs2 (dBot + 3) Ps))⟩
        | (k1 + 1) :: Z1', h1', hs1' =>
          have hlt : bitLenZ (k1 :: Z1') < bitLenZ (1 :: 0 :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
          ⟨shift3F r2,
            callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (shift3F_bound hr2),
            fun dBot Ps =>
              callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (shift3F_sound (hs2 (dBot + 3) Ps))⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (1 :: (k + 1) :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnF 0 Z1)
        ⟨r2,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        ⟨alFOnFClosed 0 Z1,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound 0 (Or.inl rfl) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((false, dBot) :: Ps)))
              (alFOnFClosed_sound 0 (Or.inl rfl) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        match Z1, h1, hs1 with
        | [], _, hs1' =>
          ⟨.empty, trivial, fun dBot Ps =>
            empR_of_reachesStar
              (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' 0 ((false, dBot) :: Ps)))
              (empR_of_empty .mAL ((false, 1) :: (false, dBot) :: Ps))⟩
        | 0 :: Z1', h1', hs1' =>
          have hlt : bitLenZ Z1' < bitLenZ (1 :: (k + 1) :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
          ⟨shift3F r2,
            callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (shift3F_bound hr2),
            fun dBot Ps =>
              callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (shift3F_sound (hs2 (dBot + 3) Ps))⟩
        | (k1 + 1) :: Z1', h1', hs1' =>
          have hlt : bitLenZ (k1 :: Z1') < bitLenZ (1 :: (k + 1) :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
          ⟨shift3F r2,
            callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (shift3F_bound hr2),
            fun dBot Ps =>
              callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (shift3F_sound (hs2 (dBot + 3) Ps))⟩
  | .callF false (2 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, 2) :: (false, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnFClosed 2 Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound 2 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps)))
              (alFOnFClosed_sound 2 (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnFClosed 3 Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound 3 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps)))
              (alFOnFClosed_sound 3 (Or.inr (by omega)) Z1 dBot Ps)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnFClosed 2 Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound 2 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps)))
              (alFOnFClosed_sound 2 (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnFClosed 3 Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound 3 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((false, dBot) :: Ps)))
              (alFOnFClosed_sound 3 (Or.inr (by omega)) Z1 dBot Ps)⟩
  | .callF false ((k + 3) :: Zs) =>
    let ⟨r, hr, hs⟩ := evalFTCore (.callF true (k :: Zs))
    ⟨shift3F r,
      callFBound_mono (by simp only [bitLenZ]; omega) (shift3F_bound hr),
      fun dBot Ps =>
        callFSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (reachesStar_of_stepSeg31 rfl))
          (shift3F_sound (hs (dBot + 3) Ps))⟩
  | .callF true [] =>
    ⟨.empty, trivial, fun dBot Ps => empR_of_empty .mDR ((false, dBot) :: Ps)⟩
  | .callF true (0 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, dBot + 3) :: Ps))⟩
    | 0 :: _ =>
      ⟨.halt, trivial, fun dBot Ps => empR_of_haltSeg31 rfl⟩
    | 1 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      ⟨shift3F r,
        callFBound_mono (by simp only [bitLenZ]; omega) (shift3F_bound hr),
        fun dBot Ps =>
          callFSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (shift3F_sound (hs (dBot + 3) Ps))⟩
    | (k + 2) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      ⟨shift3F r,
        callFBound_mono (by simp only [bitLenZ]; omega) (shift3F_bound hr),
        fun dBot Ps =>
          callFSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (shift3F_sound (hs (dBot + 3) Ps))⟩
  | .callF true (1 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, dBot + 3) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      ⟨shift3F r,
        callFBound_mono (by simp only [bitLenZ]; omega) (shift3F_bound hr),
        fun dBot Ps =>
          callFSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (shift3F_sound (hs (dBot + 3) Ps))⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      ⟨shift3F r,
        callFBound_mono (by simp only [bitLenZ]; omega) (shift3F_bound hr),
        fun dBot Ps =>
          callFSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (shift3F_sound (hs (dBot + 3) Ps))⟩
  | .callF true ((k + 2) :: Zs) =>
    ⟨.r0 (1 :: 0 :: k :: Zs),
      by simp only [FTQuery.bound, callFBound, bitLenZ]; omega,
      fun dBot Ps =>
        ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (reachesStar_of_stepSeg31 rfl)⟩
  | .callT false [] =>
    ⟨.empty, trivial, fun dBot Ps => empR_of_empty .mAR ((true, dBot) :: Ps)⟩
  | .callT false (0 :: Zs) =>
    match heq : push0Z (push0Z Zs) with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (by rw [heq]; exact empR_of_empty .mAL ((true, dBot) :: Ps))⟩
    | w :: Ws =>
      ⟨.rT (w :: Ws),
        by
          have hp := bitLenZ_push0Z2_le Zs
          rw [heq] at hp
          simp only [FTQuery.bound, callTBound, bitLenZ] at hp ⊢
          omega,
        fun dBot Ps => by
          have h1 : ReachesStar tm31 (enc31 ⟨.mAR, (true, dBot) :: Ps, 0 :: Zs⟩)
              (enc31 ⟨.mAL, (true, dBot) :: Ps, push0Z (push0Z Zs)⟩) :=
            reachesStar_of_stepSeg31 rfl
          rw [heq] at h1; exact h1⟩
  | .callT false (1 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((true, 0) :: (true, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (1 :: 0 :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnT 0 Z1)
        ⟨r2,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        ⟨alFOnTClosed 0 Z1,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound 0 (Or.inl rfl) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps)))
              (alFOnTClosed_sound 0 (Or.inl rfl) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        match Z1, h1, hs1 with
        | [], _, hs1' =>
          ⟨.empty, trivial, fun dBot Ps =>
            empR_of_reachesStar
              (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' 0 ((true, dBot) :: Ps)))
              (empR_of_empty .mAL ((false, 1) :: (true, dBot) :: Ps))⟩
        | 0 :: Z1', h1', hs1' =>
          have hlt : bitLenZ Z1' < bitLenZ (1 :: 0 :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
          ⟨wrapAddOnes3T r2,
            callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (wrapAddOnes3T_bound hr2),
            fun dBot Ps =>
              callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
        | (k1 + 1) :: Z1', h1', hs1' =>
          have hlt : bitLenZ (k1 :: Z1') < bitLenZ (1 :: 0 :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
          ⟨wrapAddOnes3T r2,
            callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (wrapAddOnes3T_bound hr2),
            fun dBot Ps =>
              callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (1 :: (k + 1) :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnT 0 Z1)
        ⟨r2,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        ⟨alFOnTClosed 0 Z1,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound 0 (Or.inl rfl) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 0 ((true, dBot) :: Ps)))
              (alFOnTClosed_sound 0 (Or.inl rfl) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        match Z1, h1, hs1 with
        | [], _, hs1' =>
          ⟨.empty, trivial, fun dBot Ps =>
            empR_of_reachesStar
              (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' 0 ((true, dBot) :: Ps)))
              (empR_of_empty .mAL ((false, 1) :: (true, dBot) :: Ps))⟩
        | 0 :: Z1', h1', hs1' =>
          have hlt : bitLenZ Z1' < bitLenZ (1 :: (k + 1) :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
          ⟨wrapAddOnes3T r2,
            callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (wrapAddOnes3T_bound hr2),
            fun dBot Ps =>
              callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
        | (k1 + 1) :: Z1', h1', hs1' =>
          have hlt : bitLenZ (k1 :: Z1') < bitLenZ (1 :: (k + 1) :: Zs') := by
            simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
          let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
          ⟨wrapAddOnes3T r2,
            callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
              (wrapAddOnes3T_bound hr2),
            fun dBot Ps =>
              callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                (ReachesStar.trans (hs1' 0 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
  | .callT false (2 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, 2) :: (true, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnTClosed 2 Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound 2 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps)))
              (alFOnTClosed_sound 2 (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnTClosed 3 Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound 3 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps)))
              (alFOnTClosed_sound 3 (Or.inr (by omega)) Z1 dBot Ps)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnTClosed 2 Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound 2 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps)))
              (alFOnTClosed_sound 2 (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnTClosed 3 Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound 3 (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 2 ((true, dBot) :: Ps)))
              (alFOnTClosed_sound 3 (Or.inr (by omega)) Z1 dBot Ps)⟩
  | .callT false ((k + 3) :: Zs) =>
    let ⟨r, hr, hs⟩ := evalFTCore (.callF true (k :: Zs))
    ⟨wrapAddOnes3T r,
      callTBound_mono (by simp only [bitLenZ]; omega) (wrapAddOnes3T_bound hr),
      fun dBot Ps =>
        callTSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (reachesStar_of_stepSeg31 rfl))
          (wrapAddOnes3T_sound (hs 2 ((false, dBot) :: Ps)))⟩
  | .callT true [] =>
    ⟨.empty, trivial, fun dBot Ps => empR_of_empty .mDR ((true, dBot) :: Ps)⟩
  | .callT true (0 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, 2) :: (false, dBot) :: Ps))⟩
    | 0 :: _ =>
      ⟨.halt, trivial, fun dBot Ps => empR_of_haltSeg31 rfl⟩
    | 1 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      ⟨wrapAddOnes3T r,
        callTBound_mono (by simp only [bitLenZ]; omega) (wrapAddOnes3T_bound hr),
        fun dBot Ps =>
          callTSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (wrapAddOnes3T_sound (hs 2 ((false, dBot) :: Ps)))⟩
    | (k + 2) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      ⟨wrapAddOnes3T r,
        callTBound_mono (by simp only [bitLenZ]; omega) (wrapAddOnes3T_bound hr),
        fun dBot Ps =>
          callTSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (wrapAddOnes3T_sound (hs 2 ((false, dBot) :: Ps)))⟩
  | .callT true (1 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, 2) :: (false, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      ⟨wrapAddOnes3T r,
        callTBound_mono (by simp only [bitLenZ]; omega) (wrapAddOnes3T_bound hr),
        fun dBot Ps =>
          callTSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (wrapAddOnes3T_sound (hs 2 ((false, dBot) :: Ps)))⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      ⟨wrapAddOnes3T r,
        callTBound_mono (by simp only [bitLenZ]; omega) (wrapAddOnes3T_bound hr),
        fun dBot Ps =>
          callTSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
            (wrapAddOnes3T_sound (hs 2 ((false, dBot) :: Ps)))⟩
  | .callT true ((k + 2) :: Zs) =>
    let ⟨r, hr, hs⟩ := evalFTCore (.callF true (k :: Zs))
    ⟨castFToT (shift3F r),
      callTBound_mono (by simp only [bitLenZ]; omega) (castFToT_shift3F_bound hr),
      fun dBot Ps =>
        callTSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (reachesStar_of_stepSeg31 rfl))
          (castFToT_sound (shift3F_sound (hs (dBot + 3) Ps)))⟩
  | .alTOnF d [] =>
    ⟨.empty, trivial, fun dBot Ps => empR_of_empty .mAL ((true, d) :: (false, dBot) :: Ps)⟩
  | .alTOnF d (0 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((true, d + 1) :: (false, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (0 :: 0 :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnF (d + 1) Z1)
        ⟨r2,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        match d, hs1 with
        | 0, hs1' =>
          match Z1, h1, hs1' with
          | [], _, hs1'' =>
            ⟨.empty, trivial, fun dBot Ps =>
              empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1'' 1 ((false, dBot) :: Ps)))
                (empR_of_empty .mAL ((false, 1) :: (false, dBot) :: Ps))⟩
          | 0 :: Z1', h1', hs1'' =>
            have hlt : bitLenZ Z1' < bitLenZ (0 :: 0 :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
            ⟨shift3F r2,
              callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (shift3F_bound hr2),
              fun dBot Ps =>
                callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (shift3F_sound (hs2 (dBot + 3) Ps))⟩
          | (k1 + 1) :: Z1', h1', hs1'' =>
            have hlt : bitLenZ (k1 :: Z1') < bitLenZ (0 :: 0 :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
            ⟨shift3F r2,
              callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (shift3F_bound hr2),
              fun dBot Ps =>
                callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (shift3F_sound (hs2 (dBot + 3) Ps))⟩
        | d' + 1, hs1' =>
          ⟨alFOnFClosed (d' + 2) Z1,
            callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
              (alFOnFClosed_bound (d' + 2) (Or.inr (by omega)) Z1),
            fun dBot Ps =>
              callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' (d' + 2) ((false, dBot) :: Ps)))
                (alFOnFClosed_sound (d' + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        ⟨alFOnFClosed (d + 2) Z1,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound (d + 2) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps)))
              (alFOnFClosed_sound (d + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (0 :: (k + 1) :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnF (d + 1) Z1)
        ⟨r2,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        match d, hs1 with
        | 0, hs1' =>
          match Z1, h1, hs1' with
          | [], _, hs1'' =>
            ⟨.empty, trivial, fun dBot Ps =>
              empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1'' 1 ((false, dBot) :: Ps)))
                (empR_of_empty .mAL ((false, 1) :: (false, dBot) :: Ps))⟩
          | 0 :: Z1', h1', hs1'' =>
            have hlt : bitLenZ Z1' < bitLenZ (0 :: (k + 1) :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
            ⟨shift3F r2,
              callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (shift3F_bound hr2),
              fun dBot Ps =>
                callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (shift3F_sound (hs2 (dBot + 3) Ps))⟩
          | (k1 + 1) :: Z1', h1', hs1'' =>
            have hlt : bitLenZ (k1 :: Z1') < bitLenZ (0 :: (k + 1) :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
            ⟨shift3F r2,
              callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (shift3F_bound hr2),
              fun dBot Ps =>
                callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((false, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (shift3F_sound (hs2 (dBot + 3) Ps))⟩
        | d' + 1, hs1' =>
          ⟨alFOnFClosed (d' + 2) Z1,
            callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
              (alFOnFClosed_bound (d' + 2) (Or.inr (by omega)) Z1),
            fun dBot Ps =>
              callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' (d' + 2) ((false, dBot) :: Ps)))
                (alFOnFClosed_sound (d' + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        ⟨alFOnFClosed (d + 2) Z1,
          callFBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound (d + 2) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((false, dBot) :: Ps)))
              (alFOnFClosed_sound (d + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
  | .alTOnF d (1 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, d + 3) :: (false, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnFClosed (d + 3) Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound (d + 3) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps)))
              (alFOnFClosed_sound (d + 3) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnFClosed (d + 4) Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound (d + 4) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps)))
              (alFOnFClosed_sound (d + 4) (Or.inr (by omega)) Z1 dBot Ps)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnFClosed (d + 3) Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound (d + 3) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps)))
              (alFOnFClosed_sound (d + 3) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnFClosed (d + 4) Z1,
          callFBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnFClosed_bound (d + 4) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callFSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((false, dBot) :: Ps)))
              (alFOnFClosed_sound (d + 4) (Or.inr (by omega)) Z1 dBot Ps)⟩
  | .alTOnF d ((k + 2) :: Zs) =>
    ⟨alFOnFClosed (d + 2) (0 :: k :: Zs),
      callFBound_mono (by simp only [bitLenZ]; omega)
        (alFOnFClosed_bound (d + 2) (Or.inr (by omega)) (0 :: k :: Zs)),
      fun dBot Ps =>
        callFSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
          (alFOnFClosed_sound (d + 2) (Or.inr (by omega)) (0 :: k :: Zs) dBot Ps)⟩
  | .alTOnT d [] =>
    ⟨.empty, trivial, fun dBot Ps => empR_of_empty .mAL ((true, d) :: (true, dBot) :: Ps)⟩
  | .alTOnT d (0 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((true, d + 1) :: (true, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (0 :: 0 :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnT (d + 1) Z1)
        ⟨r2,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        match d, hs1 with
        | 0, hs1' =>
          match Z1, h1, hs1' with
          | [], _, hs1'' =>
            ⟨.empty, trivial, fun dBot Ps =>
              empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1'' 1 ((true, dBot) :: Ps)))
                (empR_of_empty .mAL ((false, 1) :: (true, dBot) :: Ps))⟩
          | 0 :: Z1', h1', hs1'' =>
            have hlt : bitLenZ Z1' < bitLenZ (0 :: 0 :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
            ⟨wrapAddOnes3T r2,
              callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (wrapAddOnes3T_bound hr2),
              fun dBot Ps =>
                callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
          | (k1 + 1) :: Z1', h1', hs1'' =>
            have hlt : bitLenZ (k1 :: Z1') < bitLenZ (0 :: 0 :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
            ⟨wrapAddOnes3T r2,
              callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (wrapAddOnes3T_bound hr2),
              fun dBot Ps =>
                callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
        | d' + 1, hs1' =>
          ⟨alFOnTClosed (d' + 2) Z1,
            callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
              (alFOnTClosed_bound (d' + 2) (Or.inr (by omega)) Z1),
            fun dBot Ps =>
              callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' (d' + 2) ((true, dBot) :: Ps)))
                (alFOnTClosed_sound (d' + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        ⟨alFOnTClosed (d + 2) Z1,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound (d + 2) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps)))
              (alFOnTClosed_sound (d + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps))⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (0 :: (k + 1) :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hr2, hs2⟩ := evalFTCore (.alTOnT (d + 1) Z1)
        ⟨r2,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega) hr2,
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps)))
              (hs2 dBot Ps)⟩
      | .rF0 Z1, h1, hs1 =>
        match d, hs1 with
        | 0, hs1' =>
          match Z1, h1, hs1' with
          | [], _, hs1'' =>
            ⟨.empty, trivial, fun dBot Ps =>
              empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1'' 1 ((true, dBot) :: Ps)))
                (empR_of_empty .mAL ((false, 1) :: (true, dBot) :: Ps))⟩
          | 0 :: Z1', h1', hs1'' =>
            have hlt : bitLenZ Z1' < bitLenZ (0 :: (k + 1) :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF true Z1')
            ⟨wrapAddOnes3T r2,
              callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (wrapAddOnes3T_bound hr2),
              fun dBot Ps =>
                callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
          | (k1 + 1) :: Z1', h1', hs1'' =>
            have hlt : bitLenZ (k1 :: Z1') < bitLenZ (0 :: (k + 1) :: Zs') := by
              simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega
            let ⟨r2, hr2, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
            ⟨wrapAddOnes3T r2,
              callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1' ⊢; omega)
                (wrapAddOnes3T_bound hr2),
              fun dBot Ps =>
                callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 ((true, dBot) :: Ps)) (reachesStar_of_stepSeg31 rfl)))
                  (wrapAddOnes3T_sound (hs2 2 ((false, dBot) :: Ps)))⟩
        | d' + 1, hs1' =>
          ⟨alFOnTClosed (d' + 2) Z1,
            callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
              (alFOnTClosed_bound (d' + 2) (Or.inr (by omega)) Z1),
            fun dBot Ps =>
              callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' (d' + 2) ((true, dBot) :: Ps)))
                (alFOnTClosed_sound (d' + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .rF1 Z1, h1, hs1 =>
        ⟨alFOnTClosed (d + 2) Z1,
          callTBound_mono (by simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound (d + 2) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) ((true, dBot) :: Ps)))
              (alFOnTClosed_sound (d + 2) (Or.inr (by omega)) Z1 dBot Ps)⟩
  | .alTOnT d (1 :: Zs) =>
    match Zs with
    | [] =>
      ⟨.empty, trivial, fun dBot Ps =>
        empR_of_stepSeg31 rfl (empR_of_empty .mAR ((false, d + 3) :: (true, dBot) :: Ps))⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnTClosed (d + 3) Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound (d + 3) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps)))
              (alFOnTClosed_sound (d + 3) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnTClosed (d + 4) Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound (d + 4) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps)))
              (alFOnTClosed_sound (d + 4) (Or.inr (by omega)) Z1 dBot Ps)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps))⟩
      | .empty, _, hs1 =>
        ⟨.empty, trivial, fun dBot Ps =>
          empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps))⟩
      | .r0 Z1, h1, hs1 =>
        ⟨alFOnTClosed (d + 3) Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound (d + 3) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps)))
              (alFOnTClosed_sound (d + 3) (Or.inr (by omega)) Z1 dBot Ps)⟩
      | .r1 Z1, h1, hs1 =>
        ⟨alFOnTClosed (d + 4) Z1,
          callTBound_mono (by simp only [FTQuery.bound, callFBound, bitLenZ] at h1 ⊢; omega)
            (alFOnTClosed_bound (d + 4) (Or.inr (by omega)) Z1),
          fun dBot Ps =>
            callTSound_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) ((true, dBot) :: Ps)))
              (alFOnTClosed_sound (d + 4) (Or.inr (by omega)) Z1 dBot Ps)⟩
  | .alTOnT d ((k + 2) :: Zs) =>
    ⟨alFOnTClosed (d + 2) (0 :: k :: Zs),
      callTBound_mono (by simp only [bitLenZ]; omega)
        (alFOnTClosed_bound (d + 2) (Or.inr (by omega)) (0 :: k :: Zs)),
      fun dBot Ps =>
        callTSound_of_reachesStar (reachesStar_of_stepSeg31 rfl)
          (alFOnTClosed_sound (d + 2) (Or.inr (by omega)) (0 :: k :: Zs) dBot Ps)⟩
termination_by q => q.measure
decreasing_by
  all_goals simp only [FTQuery.measure, bitLenZ] at *
  all_goals omega

def callF (isDR : Bool) (Z : List ℕ) : CallFRes := (evalFTCore (.callF isDR Z)).1
def callT (isDR : Bool) (Z : List ℕ) : CallTRes := (evalFTCore (.callT isDR Z)).1
def alTOnF (d : ℕ) (Z : List ℕ) : CallFRes := (evalFTCore (.alTOnF d Z)).1
def alTOnT (d : ℕ) (Z : List ℕ) : CallTRes := (evalFTCore (.alTOnT d Z)).1

theorem callF_sound (isDR : Bool) (Z : List ℕ) (dBot : ℕ) (Ps : List PElem31) :
    CallFSound dBot Ps (enc31 ⟨if isDR then .mDR else .mAR, (false, dBot) :: Ps, Z⟩) (callF isDR Z) :=
  (evalFTCore (.callF isDR Z)).2.2 dBot Ps

theorem callT_sound (isDR : Bool) (Z : List ℕ) (dBot : ℕ) (Ps : List PElem31) :
    CallTSound dBot Ps (enc31 ⟨if isDR then .mDR else .mAR, (true, dBot) :: Ps, Z⟩) (callT isDR Z) :=
  (evalFTCore (.callT isDR Z)).2.2 dBot Ps

theorem alTOnF_sound (d : ℕ) (Z : List ℕ) (dBot : ℕ) (Ps : List PElem31) :
    CallFSound dBot Ps (enc31 ⟨.mAL, (true, d) :: (false, dBot) :: Ps, Z⟩) (alTOnF d Z) :=
  (evalFTCore (.alTOnF d Z)).2.2 dBot Ps

theorem alTOnT_sound (d : ℕ) (Z : List ℕ) (dBot : ℕ) (Ps : List PElem31) :
    CallTSound dBot Ps (enc31 ⟨.mAL, (true, d) :: (true, dBot) :: Ps, Z⟩) (alTOnT d Z) :=
  (evalFTCore (.alTOnT d Z)).2.2 dBot Ps

/-! ## 4. `alTOnEmptyCore`, `bounceFast`, Soundness, & 1-Line Termination Hook -/

def alTOnEmptyCore (d : ℕ) (Z : List ℕ) :
    { r : BounceRes // BounceSound (enc31 ⟨.mAL, [(true, d)], Z⟩) r } :=
  match Z with
  | [] => ⟨.empty, empR_of_empty .mAL [(true, d)]⟩
  | 0 :: Zs =>
    match Zs with
    | [] => ⟨.empty, empR_of_stepSeg31 rfl (empR_of_empty .mAR [(true, d + 1)])⟩
    | 0 :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT true Zs')
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) [])⟩
      | .empty, _, hs1 =>
        ⟨.empty, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) [])⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (0 :: 0 :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hs2⟩ := alTOnEmptyCore (d + 1) Z1
        ⟨r2, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) [])) hs2⟩
      | .rF0 Z1, _, hs1 =>
        match d, hs1 with
        | 0, hs1' =>
          match Z1, hs1' with
          | [], hs1'' =>
            ⟨.empty, empR_of_reachesStar
              (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1'' 1 []))
              (empR_of_empty .mAL [(false, 1)])⟩
          | 0 :: Z1', hs1'' =>
            let ⟨r2, _, hs2⟩ := evalFTCore (.callF true Z1')
            match r2, hs2 with
            | .halt, hs2' =>
              ⟨.halt, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .empty, hs2' =>
              ⟨.empty, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .r0 W, hs2' =>
              ⟨alFOnEmptyClosed 2 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 2 (Or.inr (by omega)) W)⟩
            | .r1 W, hs2' =>
              ⟨alFOnEmptyClosed 3 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 3 (Or.inr (by omega)) W)⟩
          | (k1 + 1) :: Z1', hs1'' =>
            let ⟨r2, _, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
            match r2, hs2 with
            | .halt, hs2' =>
              ⟨.halt, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .empty, hs2' =>
              ⟨.empty, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .r0 W, hs2' =>
              ⟨alFOnEmptyClosed 2 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 2 (Or.inr (by omega)) W)⟩
            | .r1 W, hs2' =>
              ⟨alFOnEmptyClosed 3 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 3 (Or.inr (by omega)) W)⟩
        | d' + 1, hs1' =>
          ⟨alFOnEmptyClosed (d' + 2) Z1, bounceSound_of_reachesStar
            (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' (d' + 2) []))
            (alFOnEmptyClosed_sound (d' + 2) (Or.inr (by omega)) Z1)⟩
      | .rF1 Z1, _, hs1 =>
        ⟨alFOnEmptyClosed (d + 2) Z1, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) []))
          (alFOnEmptyClosed_sound (d + 2) (Or.inr (by omega)) Z1)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, hr, hs⟩ := evalFTCore (.callT false (k :: Zs'))
      match r, hr, hs with
      | .halt, _, hs1 =>
        ⟨.halt, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) [])⟩
      | .empty, _, hs1 =>
        ⟨.empty, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) [])⟩
      | .rT Z1, h1, hs1 =>
        have hlt : bitLenZ Z1 < bitLenZ (0 :: (k + 1) :: Zs') := by
          simp only [FTQuery.bound, callTBound, bitLenZ] at h1 ⊢; omega
        let ⟨r2, hs2⟩ := alTOnEmptyCore (d + 1) Z1
        ⟨r2, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) [])) hs2⟩
      | .rF0 Z1, _, hs1 =>
        match d, hs1 with
        | 0, hs1' =>
          match Z1, hs1' with
          | [], hs1'' =>
            ⟨.empty, empR_of_reachesStar
              (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1'' 1 []))
              (empR_of_empty .mAL [(false, 1)])⟩
          | 0 :: Z1', hs1'' =>
            let ⟨r2, _, hs2⟩ := evalFTCore (.callF true Z1')
            match r2, hs2 with
            | .halt, hs2' =>
              ⟨.halt, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .empty, hs2' =>
              ⟨.empty, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .r0 W, hs2' =>
              ⟨alFOnEmptyClosed 2 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 2 (Or.inr (by omega)) W)⟩
            | .r1 W, hs2' =>
              ⟨alFOnEmptyClosed 3 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 3 (Or.inr (by omega)) W)⟩
          | (k1 + 1) :: Z1', hs1'' =>
            let ⟨r2, _, hs2⟩ := evalFTCore (.callF false (k1 :: Z1'))
            match r2, hs2 with
            | .halt, hs2' =>
              ⟨.halt, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .empty, hs2' =>
              ⟨.empty, empR_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 []) (reachesStar_of_stepSeg31 rfl)))
                (hs2' 2 [])⟩
            | .r0 W, hs2' =>
              ⟨alFOnEmptyClosed 2 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 2 (Or.inr (by omega)) W)⟩
            | .r1 W, hs2' =>
              ⟨alFOnEmptyClosed 3 W, bounceSound_of_reachesStar
                (ReachesStar.trans (reachesStar_of_stepSeg31 rfl)
                  (ReachesStar.trans (hs1'' 1 [])
                    (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs2' 2 []))))
                (alFOnEmptyClosed_sound 3 (Or.inr (by omega)) W)⟩
        | d' + 1, hs1' =>
          ⟨alFOnEmptyClosed (d' + 2) Z1, bounceSound_of_reachesStar
            (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1' (d' + 2) []))
            (alFOnEmptyClosed_sound (d' + 2) (Or.inr (by omega)) Z1)⟩
      | .rF1 Z1, _, hs1 =>
        ⟨alFOnEmptyClosed (d + 2) Z1, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 1) []))
          (alFOnEmptyClosed_sound (d + 2) (Or.inr (by omega)) Z1)⟩
  | 1 :: Zs =>
    match Zs with
    | [] => ⟨.empty, empR_of_stepSeg31 rfl (empR_of_empty .mAR [(false, d + 3)])⟩
    | 0 :: Zs' =>
      let ⟨r, _, hs⟩ := evalFTCore (.callF true Zs')
      match r, hs with
      | .halt, hs1 =>
        ⟨.halt, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) [])⟩
      | .empty, hs1 =>
        ⟨.empty, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) [])⟩
      | .r0 Z1, hs1 =>
        ⟨alFOnEmptyClosed (d + 3) Z1, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) []))
          (alFOnEmptyClosed_sound (d + 3) (Or.inr (by omega)) Z1)⟩
      | .r1 Z1, hs1 =>
        ⟨alFOnEmptyClosed (d + 4) Z1, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) []))
          (alFOnEmptyClosed_sound (d + 4) (Or.inr (by omega)) Z1)⟩
    | (k + 1) :: Zs' =>
      let ⟨r, _, hs⟩ := evalFTCore (.callF false (k :: Zs'))
      match r, hs with
      | .halt, hs1 =>
        ⟨.halt, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) [])⟩
      | .empty, hs1 =>
        ⟨.empty, empR_of_reachesStar (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) [])⟩
      | .r0 Z1, hs1 =>
        ⟨alFOnEmptyClosed (d + 3) Z1, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) []))
          (alFOnEmptyClosed_sound (d + 3) (Or.inr (by omega)) Z1)⟩
      | .r1 Z1, hs1 =>
        ⟨alFOnEmptyClosed (d + 4) Z1, bounceSound_of_reachesStar
          (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) (hs1 (d + 3) []))
          (alFOnEmptyClosed_sound (d + 4) (Or.inr (by omega)) Z1)⟩
  | (k + 2) :: Zs =>
    ⟨alFOnEmptyClosed (d + 2) (0 :: k :: Zs), bounceSound_of_reachesStar
      (reachesStar_of_stepSeg31 rfl)
      (alFOnEmptyClosed_sound (d + 2) (Or.inr (by omega)) (0 :: k :: Zs))⟩
termination_by bitLenZ Z

end BusyBeaver.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD
