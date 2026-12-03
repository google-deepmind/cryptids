/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.CGB2Calc
public import Cryptids.Semantics.Zf173.CGB2Core

/-!
# Constructive Calculus Isomorphism (`Cryptids.Zf173.CGB2Iso`)

Proves `CGB2Calc.CGB2Inconsistent ↔ Logic.CGB2Inconsistent` constructively
(`permitted_axioms = ["propext", "Quot.sound"]`, no `Classical.choice`) via the
self-inverse `+4`-shifted Cantor-pair-swapping involution `sw : ℕ → ℕ` for
`C_NEQ + G_B2`.
-/

@[expose] public section

namespace ConjectureMachines.Zf173.CGB2Iso

open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Zf173.CGB2Calc
    (cFst cSnd cFst_le cSnd_le cFst_cPair cSnd_cPair cPair_cFst_cSnd)

private theorem tri_eq_calc (n : Nat) : ConjectureMachines.Zf173.CGB2Calc.tri n = tri n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ConjectureMachines.Zf173.CGB2Calc.tri, tri, ih]

private theorem cPair_eq_calc (x y : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.cPair x y = cPair x y := by
  simp only [ConjectureMachines.Zf173.CGB2Calc.cPair, cPair, tri_eq_calc]

private theorem left_le_cI_calc (a b : Nat) : a ≤ ConjectureMachines.Zf173.CGB2Calc.cI a b := by
  unfold ConjectureMachines.Zf173.CGB2Calc.cI
  have := ConjectureMachines.Zf173.CGB2Calc.right_le_cPair b a; omega

private theorem right_le_cI_calc (a b : Nat) : b ≤ ConjectureMachines.Zf173.CGB2Calc.cI a b := by
  unfold ConjectureMachines.Zf173.CGB2Calc.cI
  have := ConjectureMachines.Zf173.CGB2Calc.left_le_cPair b a; omega

private theorem left_le_cI_logic (a b : Nat) : a ≤ cI a b := by
  unfold cI; have := left_le_cPair a b; omega

private theorem right_le_cI_logic (a b : Nat) : b ≤ cI a b := by
  unfold cI; have := right_le_cPair a b; omega

/-! ## 1. Self-Contained Unconstrained `cAxA7` in BOTH `CGB2Calc.CGB2Proof` and `Logic.CGB2Proof` -/

private theorem sw_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2)
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0)
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v0))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem sw_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v3)) (ConjectureMachines.Zf173.CGB2Calc.cI v4
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v3))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v3) v0 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1)) v4
    (Nat.le_trans (left_le_cI_calc v0 v1) (left_le_cI_calc _ _))) (sw_luk1 v1 v3 v0 v2 h0)

private theorem sw_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v4 v1)))
      (ConjectureMachines.Zf173.CGB2Calc.cI v5 (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v1)))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1)
    (ConjectureMachines.Zf173.CGB2Calc.cI v4 v1)) (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) v5
    (right_le_cI_calc v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))) (sw_luk2 v3 v1 v4 v2 v0 h0)

private theorem sw_luk4 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk3 (ConjectureMachines.Zf173.CGB2Calc.cI v1 0) v1 v2
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3 v0 (right_le_cI_calc v1 v2))
    (sw_luk1 v1 0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3 (Nat.zero_le _))

private theorem sw_luk5 (v0 v1 v2 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v0)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk4 0 v0 v1 v2) ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.ax0

private theorem sw_luk6 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) (ConjectureMachines.Zf173.CGB2Calc.cI v3
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v1
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v3 (right_le_cI_calc v0 v1)) (sw_luk5 v1 v2 v0)

private theorem sw_luk7 (v0 v1 v2 v3 v4 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1)
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) (ConjectureMachines.Zf173.CGB2Calc.cI v0
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) v4
    (right_le_cI_calc v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))) (sw_luk6 v3 v1 v2 v0)

private theorem sw_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) (ConjectureMachines.Zf173.CGB2Calc.cI v3
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v4))) (ConjectureMachines.Zf173.CGB2Calc.cI v5
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 (ConjectureMachines.Zf173.CGB2Calc.cI v2 v4)))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v3 (ConjectureMachines.Zf173.CGB2Calc.cI v2 v4))
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) (ConjectureMachines.Zf173.CGB2Calc.cI v0
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) v5
    (right_le_cI_calc v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))) (sw_luk7 v3 v2 v4 v1 v0)

private theorem sw_luk9 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v3))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk8 (ConjectureMachines.Zf173.CGB2Calc.cI v3 0) v1 v2 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3) v3 v0)
    (sw_luk1 v3 0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v2 (Nat.zero_le _))

private theorem sw_luk10 (v0 v1 v2 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2)
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk9 0 v0 v1 v2) ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.ax0

private theorem sw_luk11 (v0 v1 v2 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk10 (ConjectureMachines.Zf173.CGB2Calc.cI v1 0) v0 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1)))
    (sw_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem sw_luk12 (v0 v1 v2 v3 v4 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2)
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v2)) v0)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v0)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 v0 v1 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v2))
    v4
    (Nat.le_trans (Nat.le_trans (right_le_cI_calc v0 v1) (left_le_cI_calc _ _))
      (left_le_cI_calc _ _)))
    (sw_luk11 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2 v3)

private theorem sw_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v3))) (ConjectureMachines.Zf173.CGB2Calc.cI v5
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v3)))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3) (ConjectureMachines.Zf173.CGB2Calc.cI v4 v3))
    v1 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v5
    (right_le_cI_calc v0 v1)) (sw_luk12 v1 v2 v3 v4 v0)

private theorem sw_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v3))) (ConjectureMachines.Zf173.CGB2Calc.cI v5 v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI v6 (ConjectureMachines.Zf173.CGB2Calc.cI v5 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v5 v1) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
    (ConjectureMachines.Zf173.CGB2Calc.cI v4 v3))
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v3))) v6
    (right_le_cI_calc v0 _)) (sw_luk13 v5 v1 v2 v3 v4 v0)

private theorem sw_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) (ConjectureMachines.Zf173.CGB2Calc.cI v3
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v4) v5)
      (ConjectureMachines.Zf173.CGB2Calc.cI v6 v5))))
      (ConjectureMachines.Zf173.CGB2Calc.cI v7 (ConjectureMachines.Zf173.CGB2Calc.cI v3
        (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
        (ConjectureMachines.Zf173.CGB2Calc.cI v2 v4) v5)
        (ConjectureMachines.Zf173.CGB2Calc.cI v6 v5))))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v3 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v2 v4) v5)
    (ConjectureMachines.Zf173.CGB2Calc.cI v6 v5))) (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)) v7
      (right_le_cI_calc v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)))
      (sw_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem sw_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v4))
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v5) v4)
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v4)))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk15 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v3 v4) 0)
    v1 v2 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)
    (ConjectureMachines.Zf173.CGB2Calc.cI v3 v4)) v5 v4 v3 v0)
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI v3 v4) 0
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v5) v4) (Nat.zero_le _))

private theorem sw_luk17 (v0 v1 v2 v3 v4 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v3)) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v1 v4) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v3))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk16 0 v0 v1 v2 v3 v4) ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.ax0

private theorem sw_luk18 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v3)) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v3))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk17 (ConjectureMachines.Zf173.CGB2Calc.cI v3 0) v0
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v3) v1)
    (sw_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem sw_luk19 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) v2)
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk18 v0 v3 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) v2) (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))
    (sw_luk11 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) v2 v1)

private theorem sw_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v0)) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0) (ConjectureMachines.Zf173.CGB2Calc.cI v4 v0))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk19 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2)
    (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0) (ConjectureMachines.Zf173.CGB2Calc.cI v4 v0) v3)
    (sw_luk1 v0 v1 v2 v4 h0)

private theorem sw_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v3) v0) v4))
      (ConjectureMachines.Zf173.CGB2Calc.cI v5 (ConjectureMachines.Zf173.CGB2Calc.cI
        (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v1 v3) v0)
        v4))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk1 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v3) v0) v4)
    (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1)) v5
    (right_le_cI_calc (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v1))) (sw_luk20 v1 v3 v0 v4 v2 h0)

private theorem sw_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤
    ConjectureMachines.Zf173.CGB2Calc.cI v4 v2) (h1 : v5 ≤ v4) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v4 v2)) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v2 v5) v4)
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk21 (ConjectureMachines.Zf173.CGB2Calc.cI v4 v2)
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v2 v5) v4) v3
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v2 v5) v4) (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2))
      v0 h0)
    (sw_luk21 v4 v2 v1 v5 (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2)
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v2) v3) (ConjectureMachines.Zf173.CGB2Calc.cI v4 v2))
      h1)

private theorem sw_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤
    ConjectureMachines.Zf173.CGB2Calc.cI v3 v1) (h1 : v4 ≤ v3) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v4) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk22 0 v0 v1 v2 v3 v4 h0 h1) ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.ax0

private theorem sw_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v1 v4) v0)
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk17 (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1) 0)
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v4) v0) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1)
    v2)
    (sw_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem sw_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) v3) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk24 v3 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1)
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI v3 v1) v2 h0)
    (sw_luk18 v3 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v0 v1)

private theorem sw_luk26 (v0 v1 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
    (ConjectureMachines.Zf173.CGB2Calc.cI v1 v1)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk6 (ConjectureMachines.Zf173.CGB2Calc.cI v1 0) v1 v1 v0) (sw_luk5 v1 0 v1)

private theorem sw_cId (a : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI a a) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk26 0 a) ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.ax0

private theorem sw_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2)
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0) v0)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk24 v2 v0 v0 (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0) v1 h0)
    (sw_cId (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v2 v0) v0))

private theorem sw_luk29 (v0 v1 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI v0
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v1)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk10 (ConjectureMachines.Zf173.CGB2Calc.cI v1 0) v0 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v1)) (sw_luk28 v1 0 v0 (Nat.zero_le _))

private theorem sw_luk30 (v0 v1 v2 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v2) v1) v1)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk18 v0 v2 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI v0 v2) v1) v1)
    (sw_luk29 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v2) v1)

private theorem sw_luk31 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) v1) v1))
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) v1) v1)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk30 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v3) v1) v1) v2)
    (sw_luk30 v0 v1 v3)

private theorem sw_luk32 (v0 v1 v2 v3 : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) v2) v3)
      (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v2) v3)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk25 (ConjectureMachines.Zf173.CGB2Calc.cI v0 v2) v3 (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) v2)
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI v0 v1) v2) v2) (Nat.le_refl _)) (sw_luk31 v0 v2 v3 v1)

private theorem sw_cB (a b c : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI a b) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI b c) (ConjectureMachines.Zf173.CGB2Calc.cI a c))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk32 a c b (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI b c)
    (ConjectureMachines.Zf173.CGB2Calc.cI a c))) (sw_luk25 a c b b (Nat.le_refl _))

private theorem sw_cPeirce (a b : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI a b) a) a) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp (sw_luk30 a a b) (sw_cId a)

private theorem sw_cK (a b : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI a
    (ConjectureMachines.Zf173.CGB2Calc.cI b a)) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_luk10 (ConjectureMachines.Zf173.CGB2Calc.cI 0 b) a
    (ConjectureMachines.Zf173.CGB2Calc.cI b a)) (sw_luk10 0 b a)

private theorem sw_cComp {a b c : Nat} (hab : ConjectureMachines.Zf173.CGB2Calc.CGB2Proof
    (ConjectureMachines.Zf173.CGB2Calc.cI a b)) (hbc : ConjectureMachines.Zf173.CGB2Calc.CGB2Proof
    (ConjectureMachines.Zf173.CGB2Calc.cI b c)) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI a c) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp (ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_cB a b c) hab) hbc

private theorem sw_cSwap (a b c : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI a (ConjectureMachines.Zf173.CGB2Calc.cI b c))
    (ConjectureMachines.Zf173.CGB2Calc.cI b (ConjectureMachines.Zf173.CGB2Calc.cI a c))) :=
  sw_cComp (sw_cB a (ConjectureMachines.Zf173.CGB2Calc.cI b c) c)
    (ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_cB b (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI b c) c)
    (ConjectureMachines.Zf173.CGB2Calc.cI a c)) (sw_luk29 b c))

private theorem sw_cB' (a b c : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI b c) (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI a b) (ConjectureMachines.Zf173.CGB2Calc.cI a c))) :=
  ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
    (sw_cSwap (ConjectureMachines.Zf173.CGB2Calc.cI a b) (ConjectureMachines.Zf173.CGB2Calc.cI b c)
    (ConjectureMachines.Zf173.CGB2Calc.cI a c)) (sw_cB a b c)

theorem sw_axA7_any (a d h u : Nat) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cAxA7 a d h u) :=
    by
  unfold ConjectureMachines.Zf173.CGB2Calc.cAxA7
  -- cB : ((a -> u) -> d) -> (d -> a) -> ((a -> u) -> a)
  -- cComp (cPeirce a u) (cK a h) : ((a -> u) -> a) -> (h -> a)
  -- Compose inside the second argument via cB' twice!
  have hpeirK :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI a u) a)
    (ConjectureMachines.Zf173.CGB2Calc.cI h a)) :=
    sw_cComp (sw_cPeirce a u) (sw_cK a h)
  have hstep :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (ConjectureMachines.Zf173.CGB2Calc.cI
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI d a)
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI a u) a))
    (ConjectureMachines.Zf173.CGB2Calc.cI (ConjectureMachines.Zf173.CGB2Calc.cI d a)
    (ConjectureMachines.Zf173.CGB2Calc.cI h a))) :=
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof.mp
      (sw_cB' (ConjectureMachines.Zf173.CGB2Calc.cI d a) (ConjectureMachines.Zf173.CGB2Calc.cI
      (ConjectureMachines.Zf173.CGB2Calc.cI a u) a) (ConjectureMachines.Zf173.CGB2Calc.cI h a))
      hpeirK
  exact sw_cComp (sw_cB (ConjectureMachines.Zf173.CGB2Calc.cI a u) d a) hstep


private theorem lg_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem lg_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  CGB2Proof.mp (lg_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI_logic v0 v1) (left_le_cI_logic _ _))) (lg_luk1 v1 v3 v0 v2 h0)

private theorem lg_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  CGB2Proof.mp (lg_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI_logic v0 (cI v1 v2))) (lg_luk2 v3 v1 v4 v2 v0 h0)

private theorem lg_luk4 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  CGB2Proof.mp (lg_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI_logic v1 v2))
    (lg_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem lg_luk5 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  CGB2Proof.mp (lg_luk4 0 v0 v1 v2) CGB2Proof.ax0

private theorem lg_luk6 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  CGB2Proof.mp (lg_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI_logic v0 v1)) (lg_luk5 v1 v2 v0)

private theorem lg_luk7 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  CGB2Proof.mp (lg_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI_logic v0 (cI v1 v2))) (lg_luk6 v3 v1 v2 v0)

private theorem lg_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  CGB2Proof.mp (lg_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI_logic v0 (cI v1 v2))) (lg_luk7 v3 v2 v4 v1 v0)

private theorem lg_luk9 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  CGB2Proof.mp (lg_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (lg_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem lg_luk10 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  CGB2Proof.mp (lg_luk9 0 v0 v1 v2) CGB2Proof.ax0

private theorem lg_luk11 (v0 v1 v2 : Nat) :
    CGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  CGB2Proof.mp (lg_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (lg_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem lg_luk12 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  CGB2Proof.mp (lg_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI_logic v0 v1) (left_le_cI_logic _ _))
      (left_le_cI_logic _ _)))
    (lg_luk11 (cI v0 v1) v2 v3)

private theorem lg_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  CGB2Proof.mp (lg_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI_logic v0 v1)) (lg_luk12 v1 v2 v3 v4 v0)

private theorem lg_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  CGB2Proof.mp (lg_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI_logic v0 _)) (lg_luk13 v5 v1 v2 v3 v4 v0)

private theorem lg_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  CGB2Proof.mp (lg_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2)
    (cI v0 (cI v1 v2)) v7 (right_le_cI_logic v0 (cI v1 v2))) (lg_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem lg_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  CGB2Proof.mp (lg_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (lg_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem lg_luk17 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  CGB2Proof.mp (lg_luk16 0 v0 v1 v2 v3 v4) CGB2Proof.ax0

private theorem lg_luk18 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  CGB2Proof.mp (lg_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (lg_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem lg_luk19 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  CGB2Proof.mp (lg_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (lg_luk11 (cI v0 v3) v2 v1)

private theorem lg_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  CGB2Proof.mp (lg_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (lg_luk1 v0 v1 v2 v4 h0)

private theorem lg_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  CGB2Proof.mp (lg_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI_logic (cI v0 v1) (cI v2 v1))) (lg_luk20 v1 v3 v0 v4 v2 h0)

private theorem lg_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    CGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  CGB2Proof.mp (lg_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (lg_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem lg_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  CGB2Proof.mp (lg_luk22 0 v0 v1 v2 v3 v4 h0 h1) CGB2Proof.ax0

private theorem lg_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  CGB2Proof.mp (lg_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (lg_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem lg_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  CGB2Proof.mp (lg_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (lg_luk18 v3 (cI v0 v1) v0 v1)

private theorem lg_luk26 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI v1 v1)) :=
  CGB2Proof.mp (lg_luk6 (cI v1 0) v1 v1 v0) (lg_luk5 v1 0 v1)

private theorem lg_cId (a : Nat) : CGB2Proof (cI a a) :=
  CGB2Proof.mp (lg_luk26 0 a) CGB2Proof.ax0

private theorem lg_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  CGB2Proof.mp (lg_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (lg_cId (cI (cI v2 v0) v0))

private theorem lg_luk29 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  CGB2Proof.mp (lg_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (lg_luk28 v1 0 v0 (Nat.zero_le _))

private theorem lg_luk30 (v0 v1 v2 : Nat) : CGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  CGB2Proof.mp (lg_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (lg_luk29 (cI v0 v2) v1)

private theorem lg_luk31 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  CGB2Proof.mp (lg_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (lg_luk30 v0 v1 v3)

private theorem lg_luk32 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  CGB2Proof.mp (lg_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (lg_luk31 v0 v2 v3 v1)

private theorem lg_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  CGB2Proof.mp (lg_luk32 a c b (cI (cI b c) (cI a c))) (lg_luk25 a c b b (Nat.le_refl _))

private theorem lg_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  CGB2Proof.mp (lg_luk30 a a b) (lg_cId a)

private theorem lg_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  CGB2Proof.mp (lg_luk10 (cI 0 b) a (cI b a)) (lg_luk10 0 b a)

private theorem lg_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (lg_cB a b c) hab) hbc

private theorem lg_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  lg_cComp (lg_cB a (cI b c) c) (CGB2Proof.mp (lg_cB b (cI (cI b c) c) (cI a c)) (lg_luk29 b c))

private theorem lg_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (lg_cSwap (cI a b) (cI b c) (cI a c)) (lg_cB a b c)

theorem logic_axA7_any (a d h u : Nat) : CGB2Proof (cAxA7 a d h u) := by
  unfold cAxA7
  -- cB : ((a -> u) -> d) -> (d -> a) -> ((a -> u) -> a)
  -- cComp (cPeirce a u) (cK a h) : ((a -> u) -> a) -> (h -> a)
  -- Compose inside the second argument via cB' twice!
  have hpeirK : CGB2Proof (cI (cI (cI a u) a) (cI h a)) :=
    lg_cComp (lg_cPeirce a u) (lg_cK a h)
  have hstep : CGB2Proof (cI (cI (cI d a) (cI (cI a u) a)) (cI (cI d a) (cI h a))) :=
    CGB2Proof.mp (lg_cB' (cI d a) (cI (cI a u) a) (cI h a)) hpeirK
  exact lg_cComp (lg_cB (cI a u) d a) hstep


/-! ## 2. Self-Inverse Constructive Involution `sw : Nat → Nat` (`MUL4P4` `+4`-shifted) -/

def sw (n : Nat) : Nat :=
  if h : n < 4 then n
  else 4 * cPair (sw (cSnd ((n - 4) / 4))) (sw (cFst ((n - 4) / 4))) + 4 + (n - 4) % 4
termination_by n
decreasing_by
  · have hle : cSnd ((n - 4) / 4) ≤ (n - 4) / 4 := cSnd_le _
    omega
  · have hle : cFst ((n - 4) / 4) ≤ (n - 4) / 4 := cFst_le _
    omega

theorem sw_lt4 {n : Nat} (h : n < 4) : sw n = n := by
  rw [sw, dite_eq_left h]

theorem sw_zero : sw 0 = 0 := sw_lt4 (by decide)
theorem sw_one : sw 1 = 1 := sw_lt4 (by decide)
theorem sw_two : sw 2 = 2 := sw_lt4 (by decide)

theorem sw_invol (n : Nat) : sw (sw n) = n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [sw_lt4 h, sw_lt4 h]
  · have hge : ¬ (n < 4) := by omega
    have hsw : sw n = 4 * cPair (sw (cSnd ((n - 4) / 4))) (sw (cFst ((n - 4) / 4))) + 4 +
      (n - 4) % 4 := by
      rw [sw, dite_eq_right hge]
    rw [hsw]
    let q := (n - 4) / 4
    let r := (n - 4) % 4
    have hr_lt : r < 4 := Nat.mod_lt (n - 4) (by decide)
    have hge4 : ¬ (4 * cPair (sw (cSnd q)) (sw (cFst q)) + 4 + r < 4) := by omega
    rw [sw, dite_eq_right hge4]
    have hdiv : (4 * cPair (sw (cSnd q)) (sw (cFst q)) + 4 + r - 4) / 4 =
        ConjectureMachines.Zf173.CGB2Calc.cPair (sw (cSnd q)) (sw (cFst q)) := by
      rw [cPair_eq_calc]; omega
    have hmod : (4 * cPair (sw (cSnd q)) (sw (cFst q)) + 4 + r - 4) % 4 = r := by omega
    rw [hdiv, hmod, cSnd_cPair, cFst_cPair]
    have hlt1 : cFst q < n := by have := cFst_le q; omega
    have hlt2 : cSnd q < n := by have := cSnd_le q; omega
    rw [sw_invol (cFst q), sw_invol (cSnd q), ← cPair_eq_calc, cPair_cFst_cSnd]
    omega
termination_by n

theorem sw_inj {a b : Nat} (h : sw a = sw b) : a = b := by
  have h1 := congrArg sw h
  rwa [sw_invol, sw_invol] at h1

private theorem sw_tag (x y t : Nat) (ht : t < 4) :
    sw (4 * cPair x y + 4 + t) = 4 * cPair (sw y) (sw x) + 4 + t := by
  have hge4 : ¬ (4 * cPair x y + 4 + t < 4) := by omega
  rw [sw, dite_eq_right hge4]
  have hdiv : (4 * cPair x y + 4 + t - 4) / 4 = ConjectureMachines.Zf173.CGB2Calc.cPair x y := by
    rw [cPair_eq_calc]; omega
  have hmod : (4 * cPair x y + 4 + t - 4) % 4 = t := by omega
  rw [hdiv, hmod, cSnd_cPair, cFst_cPair]

theorem sw_cI_sw (a b : Nat) : sw (ConjectureMachines.Zf173.CGB2Calc.cI a b) = cI (sw a) (sw b) :=
  by
  simpa [ConjectureMachines.Zf173.CGB2Calc.cI, cI, cPair_eq_calc] using sw_tag b a 0 (by decide)

theorem sw_cQ_sw (x a : Nat) : sw (ConjectureMachines.Zf173.CGB2Calc.cQ x a) = cQ (sw x) (sw a) :=
  by
  simpa [ConjectureMachines.Zf173.CGB2Calc.cQ, cQ, cPair_eq_calc,
    Nat.add_assoc] using sw_tag x a 1 (by decide)

theorem sw_cM_sw (a b : Nat) : sw (ConjectureMachines.Zf173.CGB2Calc.cM a b) = cM (sw a) (sw b) :=
  by
  simpa [ConjectureMachines.Zf173.CGB2Calc.cM, cM, cPair_eq_calc,
    Nat.add_assoc] using sw_tag b a 2 (by decide)

theorem sw_cE_sw (a b : Nat) : sw (ConjectureMachines.Zf173.CGB2Calc.cE a b) = cE (sw a) (sw b) :=
  by
  simpa [ConjectureMachines.Zf173.CGB2Calc.cE, cE, cPair_eq_calc,
    Nat.add_assoc] using sw_tag b a 3 (by decide)

theorem sw_cI (a b : Nat) : sw (cI a b) = ConjectureMachines.Zf173.CGB2Calc.cI (sw a) (sw b) := by
  simpa [cI, ConjectureMachines.Zf173.CGB2Calc.cI, cPair_eq_calc] using sw_tag a b 0 (by decide)

theorem sw_cQ (x a : Nat) : sw (cQ x a) = ConjectureMachines.Zf173.CGB2Calc.cQ (sw x) (sw a) := by
  simpa [cQ, ConjectureMachines.Zf173.CGB2Calc.cQ, cPair_eq_calc,
    Nat.add_assoc] using sw_tag a x 1 (by decide)

theorem sw_cM (a b : Nat) : sw (cM a b) = ConjectureMachines.Zf173.CGB2Calc.cM (sw a) (sw b) := by
  simpa [cM, ConjectureMachines.Zf173.CGB2Calc.cM, cPair_eq_calc,
    Nat.add_assoc] using sw_tag a b 2 (by decide)

theorem sw_cE (a b : Nat) : sw (cE a b) = ConjectureMachines.Zf173.CGB2Calc.cE (sw a) (sw b) := by
  simpa [cE, ConjectureMachines.Zf173.CGB2Calc.cE, cPair_eq_calc,
    Nat.add_assoc] using sw_tag a b 3 (by decide)

theorem logic_of_sw {n : Nat} (hp : ConjectureMachines.Zf173.CGB2Calc.CGB2Proof n) :
    CGB2Proof (sw n) := by
  induction hp with
  | ax0 => rw [sw_zero]; exact .ax0
  | axA16 a d h =>
    simp only [ConjectureMachines.Zf173.CGB2Calc.cAxA16, sw_cI_sw, sw_cQ_sw, sw_two]
    exact .axA16 (sw a) (sw d) (sw h)
  | axA5' a d h =>
    simp only [ConjectureMachines.Zf173.CGB2Calc.cAxA5', sw_cI_sw, sw_cQ_sw]
    exact .axA5' (sw a) (sw d) (sw h)
  | axA2 d h =>
    simp only [ConjectureMachines.Zf173.CGB2Calc.cAxA2, sw_cI_sw, sw_cQ_sw, sw_cE_sw, sw_two]
    exact .axA2 (sw d) (sw h)
  | axA7 a d h u _ =>
    simp only [ConjectureMachines.Zf173.CGB2Calc.cAxA7, sw_cI_sw]
    exact logic_axA7_any (sw a) (sw d) (sw h) (sw u)
  | axG a d h had hah =>
    simp only [ConjectureMachines.Zf173.CGB2Calc.cAxG, ConjectureMachines.Zf173.CGB2Calc.cVMQ,
      ConjectureMachines.Zf173.CGB2Calc.cA34Q, ConjectureMachines.Zf173.CGB2Calc.cCoreQ,
      ConjectureMachines.Zf173.CGB2Calc.cHP, ConjectureMachines.Zf173.CGB2Calc.cHS,
      ConjectureMachines.Zf173.CGB2Calc.cSubQ, ConjectureMachines.Zf173.CGB2Calc.cHB,
      sw_cI_sw, sw_cQ_sw, sw_cM_sw, sw_cE_sw, sw_two]
    exact .axG (sw a) (sw d) (sw h) (fun heq => had (sw_inj heq)) (fun heq => hah (sw_inj heq))
  | mp _ _ ih₁ ih₂ =>
    rw [sw_cI_sw] at ih₁
    exact .mp ih₁ ih₂
  | gen d _ ih =>
    rw [sw_cQ_sw]
    exact .gen (sw d) ih

theorem sw_of_logic {n : Nat} (hp : CGB2Proof n) :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Proof (sw n) := by
  induction hp with
  | ax0 => rw [sw_zero]; exact .ax0
  | axA16 a d h =>
    simp only [cAxA16, sw_cI, sw_cQ, sw_two]
    exact .axA16 (sw a) (sw d) (sw h)
  | axA5' a d h =>
    simp only [cAxA5', sw_cI, sw_cQ]
    exact .axA5' (sw a) (sw d) (sw h)
  | axA2 d h =>
    simp only [cAxA2, sw_cI, sw_cQ, sw_cE, sw_two]
    exact .axA2 (sw d) (sw h)
  | axA7 a d h u _ =>
    simp only [cAxA7, sw_cI]
    exact sw_axA7_any (sw a) (sw d) (sw h) (sw u)
  | axG a d h had hah =>
    simp only [cAxG, cVMQ, cA34Q, cCoreQ, cHP, cHS, cSubQ, cHB,
      sw_cI, sw_cQ, sw_cM, sw_cE, sw_two]
    exact .axG (sw a) (sw d) (sw h) (fun heq => had (sw_inj heq)) (fun heq => hah (sw_inj heq))
  | mp _ _ ih₁ ih₂ =>
    rw [sw_cI] at ih₁
    exact .mp ih₁ ih₂
  | gen d _ ih =>
    rw [sw_cQ]
    exact .gen (sw d) ih

theorem cGB2Inconsistent_iff :
    ConjectureMachines.Zf173.CGB2Calc.CGB2Inconsistent ↔ Logic.CGB2Inconsistent :=
  ⟨fun h => by have h1 := logic_of_sw h; rwa [sw_one] at h1,
   fun h => by have h1 := sw_of_logic h; rwa [sw_one] at h1⟩

/-- info: 'ConjectureMachines.Zf173.CGB2Iso.cGB2Inconsistent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cGB2Inconsistent_iff

end ConjectureMachines.Zf173.CGB2Iso
