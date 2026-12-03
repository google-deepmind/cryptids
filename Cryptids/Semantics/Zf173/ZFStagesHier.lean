/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesBase

/-!
# Stages inside one hierarchy (`Cryptids.Semantics.Zf173.ZFStagesHier`)

For `IsHier(H)` (base `B`, free arguments `≥ B + 4`): stages are not self-membered-through
(`wns`), `H`-transitivity (`hier_t1`), transitivity (`hier_t3`) and closure under subsets of
elements (`hier_t4`).
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

/-! ## `fSub` reflexivity / transitivity -/

theorem fSub_refl_core (C a w : Nat) (haC : a ≠ C) (hwa : w ≠ a) (hwC : w ≠ C) :
    ND ZFAx [] (fSub C a a) :=
  fSub_I_at C a a w (by nhyp)

theorem fSub_refl (C a : Nat) {Γ : List FOFormula} (haC : a ≠ C := by omega) :
    ND ZFAx Γ (fSub C a a) :=
  ND.weakenNil (fSub_refl_core C a (a + C + 1) haC (by omega) (by omega))

theorem fSub_trans_core (C D E a b c w : Nat) (haC : a ≠ C) (hbC : b ≠ C) (hbD : b ≠ D)
    (hcD : c ≠ D) (haE : a ≠ E) (hcE : c ≠ E) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c)
    (hwC : w ≠ C) (hwD : w ≠ D) (hwE : w ≠ E) :
    ND ZFAx [] (.imp (fSub C a b) (.imp (fSub D b c) (fSub E a c))) := by
  refine .impI (.impI ?_)
  exact fSub_I_at E a c w (fSub_E D b c w (by nhyp) (fSub_E C a b w (by nhyp) (by nhyp)))

theorem fSub_trans (C D E a b c : Nat) {Γ : List FOFormula}
    (d1 : ND ZFAx Γ (fSub C a b)) (d2 : ND ZFAx Γ (fSub D b c))
    (haC : a ≠ C := by omega) (hbC : b ≠ C := by omega) (hbD : b ≠ D := by omega)
    (hcD : c ≠ D := by omega) (haE : a ≠ E := by omega) (hcE : c ≠ E := by omega) :
    ND ZFAx Γ (fSub E a c) :=
  app2 (fSub_trans_core C D E a b c (a + b + c + C + D + E + 1) haC hbC hbD hcD haE hcE
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) d1 d2

/-! ## Stage `x ∈ S ∈ H` with `x ∈ x` is impossible -/

theorem wns_core (kB : BasicSetsKit) (B M H S x : Nat)
    (hH : B + 4 ≤ H) (hS : B + 4 ≤ S) (hx : B + 4 ≤ x) (hM : B + 4 ≤ M)
    (hHM : H < M) (hSM : S < M) (hxM : x < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.imp (.mem S H) (.imp (.mem x S) (.not (.mem x x))))) := by
  refine .impI (.impI (.impI (.impI ?_)))
  refine exE_self (kB.sep _ H M (M + 1) (.mem x (M + 1)) (by omega) (by omega) (by omega)
    (by fo_simp) (by fo_simp)) ?_
  refine ND.cut (φ := fSub (B + 1) M H) (sep_sub (B + 1) M H (M + 1) (M + 2) (.mem x (M + 1))
    (by nhyp)) ?_
  refine exE_at (M + 3) (.and (.mem (M + 3) H) (.and (.mem (M + 3) S) (fSub (B + 3) x (M + 3))))
    (hier_cumE B H S x (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .mem x (M + 3))
    (fSub_E (B + 3) x (M + 3) x (ND.andER (ND.andER (by nhyp))) (by nhyp)) ?_
  refine ND.cut (φ := .mem (M + 3) M) (sep_intro M H (M + 1) (M + 3) (.mem x (M + 1))
    (.mem x (M + 3)) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)) ?_
  refine exE_at (M + 4) (.and (.mem (M + 4) M)
      (.all (B + 2) (.imp (.mem (B + 2) M) (.not (.mem (B + 2) (M + 4))))))
    (hier_reg B H M (M + 3) (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .and (.mem (M + 4) H) (.mem x (M + 4))) (sep_in M H (M + 1) (M + 4)
    (.mem x (M + 1)) (.mem x (M + 4)) (by nhyp) (ND.andEL (by nhyp))) ?_
  refine exE_at (M + 5) (.and (.mem (M + 5) H) (.and (.mem (M + 5) (M + 4))
      (fSub (B + 3) x (M + 5))))
    (hier_cumE B H (M + 4) x (by nhyp) (ND.andEL (by nhyp)) (ND.andER (by nhyp))) ?_
  refine ND.cut (φ := .mem x (M + 5))
    (fSub_E (B + 3) x (M + 5) x (ND.andER (ND.andER (by nhyp))) (by nhyp)) ?_
  refine ND.cut (φ := .mem (M + 5) M) (sep_intro M H (M + 1) (M + 5) (.mem x (M + 1))
    (.mem x (M + 5)) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)) ?_
  exact ND.notE (.impE (allE_at (M + 5) (.imp (.mem (M + 5) M) (.not (.mem (M + 5) (M + 4))))
      (x := B + 2) (φ := .imp (.mem (B + 2) M) (.not (.mem (B + 2) (M + 4))))
      (ND.andER (by nhyp))) (by nhyp))
    (ND.andEL (ND.andER (by nhyp)))

theorem wns (kB : BasicSetsKit) (B H S x : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier B H)) (dS : ND ZFAx Γ (.mem S H)) (dx : ND ZFAx Γ (.mem x S))
    (dxx : ND ZFAx Γ (.mem x x))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega) :
    ND ZFAx Γ .bot :=
  .impE (app3 (wns_core kB B (B + 4 + H + S + x) H S x hH hS hx (by omega) (by omega)
    (by omega) (by omega)) dH dS dx) dxx

/-! ## `H`-transitivity: `S, T, V ∈ H`, `V ∈ T ∈ S → V ∈ S` -/

/-- `Good(z) := ∀ t ∈ H, t ∈ z → ∀ v ∈ H, v ∈ t → v ∈ z`. -/
abbrev goodF (H z t v : Nat) : FOFormula :=
  .all t (.imp (.mem t H) (.imp (.mem t z) (.all v (.imp (.mem v H) (.imp (.mem v t) (.mem v z))))))

theorem hier_good_core (kB : BasicSetsKit) (B M H : Nat) (hH : B + 4 ≤ H) (hM : B + 4 ≤ M)
    (hHM : H < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.all M (.imp (.mem M H) (goodF H M (M + 1) (M + 2))))) := by
  refine .impI (ND.byContra ?_)
  refine exE_at (M + 5) (.not (.imp (.mem (M + 5) H) (goodF H (M + 5) (M + 1) (M + 2))))
    (notAll_ex (by nhyp)) ?_
  refine exE_self (kB.sep _ H (M + 3) (M + 4) (.not (goodF H (M + 4) (M + 1) (M + 2)))
    (by omega) (by omega) (by omega) (by fo_simp) (by fo_simp)) ?_
  refine ND.cut (φ := .mem (M + 5) (M + 3)) (sep_intro (M + 3) H (M + 4) (M + 5)
    (.not (goodF H (M + 4) (M + 1) (M + 2))) (.not (goodF H (M + 5) (M + 1) (M + 2)))
    (by nhyp) (notImp_L (by nhyp)) (notImp_R (by nhyp))) ?_
  refine ND.cut (φ := fSub (B + 1) (M + 3) H) (sep_sub (B + 1) (M + 3) H (M + 4) (M + 6)
    (.not (goodF H (M + 4) (M + 1) (M + 2))) (by nhyp)) ?_
  refine exE_at (M + 7) (.and (.mem (M + 7) (M + 3))
      (.all (B + 2) (.imp (.mem (B + 2) (M + 3)) (.not (.mem (B + 2) (M + 7))))))
    (hier_reg B H (M + 3) (M + 5) (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .and (.mem (M + 7) H) (.not (goodF H (M + 7) (M + 1) (M + 2))))
    (sep_in (M + 3) H (M + 4) (M + 7) (.not (goodF H (M + 4) (M + 1) (M + 2)))
      (.not (goodF H (M + 7) (M + 1) (M + 2))) (by nhyp) (ND.andEL (by nhyp))) ?_
  refine ND.notE (ND.andER (by nhyp)) ?_
  -- prove Good(m), m = M+7
  refine allI_at (M + 8) (.imp (.mem (M + 8) H) (.imp (.mem (M + 8) (M + 7))
    (.all (M + 2) (.imp (.mem (M + 2) H) (.imp (.mem (M + 2) (M + 8)) (.mem (M + 2) (M + 7)))))))
    (.impI (.impI ?_))
  refine allI_at (M + 9) (.imp (.mem (M + 9) H) (.imp (.mem (M + 9) (M + 8))
    (.mem (M + 9) (M + 7)))) (.impI (.impI ?_))
  -- context: V∈T, V∈H, T∈m, T∈H, ...
  refine ND.cut (φ := goodF H (M + 8) (M + 1) (M + 2)) (ND.byContra ?_) ?_
  · refine ND.notE (.impE (allE_at (M + 8) (.imp (.mem (M + 8) (M + 3)) (.not (.mem (M + 8) (M +
      7))))
      (x := B + 2) (φ := .imp (.mem (B + 2) (M + 3)) (.not (.mem (B + 2) (M + 7))))
      (ND.andER (by nhyp))) ?_) (by nhyp)
    exact sep_intro (M + 3) H (M + 4) (M + 8) (.not (goodF H (M + 4) (M + 1) (M + 2)))
      (.not (goodF H (M + 8) (M + 1) (M + 2))) (by nhyp) (by nhyp) (by nhyp)
  · refine hier_cumI B H (M + 7) (M + 8) (M + 9) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)
      (by nhyp) ?_
    refine fSub_I_at (B + 3) (M + 9) (M + 8) (M + 10) ?_
    refine exE_at (M + 11) (.and (.mem (M + 11) H) (.and (.mem (M + 11) (M + 9))
        (fSub (B + 3) (M + 10) (M + 11))))
      (hier_cumE B H (M + 9) (M + 10) (by nhyp) (by nhyp) (by nhyp)) ?_
    refine hier_cumI B H (M + 8) (M + 11) (M + 10) (by nhyp) (by nhyp)
      (ND.andEL (by nhyp)) ?_ (ND.andER (ND.andER (by nhyp)))
    refine .impE (.impE (allE_at (M + 11) (.imp (.mem (M + 11) H) (.imp (.mem (M + 11) (M + 9))
        (.mem (M + 11) (M + 8))))
      (x := M + 2) (φ := .imp (.mem (M + 2) H) (.imp (.mem (M + 2) (M + 9)) (.mem (M + 2) (M + 8))))
      (.impE (.impE (allE_at (M + 9) (.imp (.mem (M + 9) H) (.imp (.mem (M + 9) (M + 8))
          (.all (M + 2) (.imp (.mem (M + 2) H) (.imp (.mem (M + 2) (M + 9)) (.mem (M + 2) (M +
            8)))))))
        (x := M + 1) (φ := .imp (.mem (M + 1) H) (.imp (.mem (M + 1) (M + 8))
          (.all (M + 2) (.imp (.mem (M + 2) H) (.imp (.mem (M + 2) (M + 1)) (.mem (M + 2) (M +
            8)))))))
        (by nhyp)) (by nhyp)) (by nhyp))) (ND.andEL (by nhyp))) (ND.andEL (ND.andER (by nhyp)))

theorem hier_t1_core (kB : BasicSetsKit) (B M H S T V : Nat) (hH : B + 4 ≤ H) (hM : B + 4 ≤ M)
    (_hS : B + 4 ≤ S) (_hT : B + 4 ≤ T) (_hV : B + 4 ≤ V)
    (hHM : H < M) (hSM : S < M) (hTM : T < M) (_hVM : V < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.imp (.mem S H) (.imp (.mem T H) (.imp (.mem T S)
      (.imp (.mem V H) (.imp (.mem V T) (.mem V S))))))) := by
  refine .impI (.impI (.impI (.impI (.impI (.impI ?_)))))
  have hall := app1 (Γ := [.mem V T, .mem V H, .mem T S, .mem T H, .mem S H, fIsHier B H])
    (hier_good_core kB B M H hH hM hHM) (by nhyp)
  have h1 := allE_at S (.imp (.mem S H) (goodF H S (M + 1) (M + 2))) hall
  have h2 := allE_at T (.imp (.mem T H) (.imp (.mem T S) (.all (M + 2) (.imp (.mem (M + 2) H)
    (.imp (.mem (M + 2) T) (.mem (M + 2) S)))))) (.impE h1 (by nhyp))
  have h3 := allE_at V (.imp (.mem V H) (.imp (.mem V T) (.mem V S)))
    (.impE (.impE h2 (by nhyp)) (by nhyp))
  exact .impE (.impE h3 (by nhyp)) (by nhyp)

theorem hier_t1 (kB : BasicSetsKit) (B H S T V : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier B H)) (dS : ND ZFAx Γ (.mem S H)) (dT : ND ZFAx Γ (.mem T H))
    (dTS : ND ZFAx Γ (.mem T S)) (dV : ND ZFAx Γ (.mem V H)) (dVT : ND ZFAx Γ (.mem V T))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hT : B + 4 ≤ T := by omega)
    (hV : B + 4 ≤ V := by omega) :
    ND ZFAx Γ (.mem V S) :=
  app6 (hier_t1_core kB B (B + 4 + H + S + T + V) H S T V hH (by omega) hS hT hV
    (by omega) (by omega) (by omega) (by omega)) dH dS dT dTS dV dVT

/-! ## Transitivity and subset-closure of stages -/

theorem hier_t3_core (kB : BasicSetsKit) (B M H S x y : Nat) (hH : B + 4 ≤ H) (hM : B + 4 ≤ M)
    (hS : B + 4 ≤ S) (hx : B + 4 ≤ x) (hy : B + 4 ≤ y)
    (hHM : H < M) (hSM : S < M) (hxM : x < M) (hyM : y < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.imp (.mem S H) (.imp (.mem x S) (.imp (.mem y x)
      (.mem y S))))) := by
  refine .impI (.impI (.impI (.impI ?_)))
  refine exE_at M (.and (.mem M H) (.and (.mem M S) (fSub (B + 3) x M)))
    (hier_cumE B H S x (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .mem y M) (fSub_E (B + 3) x M y (ND.andER (ND.andER (by nhyp)))
    (by nhyp)) ?_
  refine exE_at (M + 1) (.and (.mem (M + 1) H) (.and (.mem (M + 1) M) (fSub (B + 3) y (M + 1))))
    (hier_cumE B H M y (by nhyp) (ND.andEL (by nhyp)) (by nhyp)) ?_
  refine hier_cumI B H S (M + 1) y (by nhyp) (by nhyp) (ND.andEL (by nhyp)) ?_
    (ND.andER (ND.andER (by nhyp)))
  exact hier_t1 kB B H S M (M + 1) (by nhyp) (by nhyp) (ND.andEL (by nhyp))
    (ND.andEL (ND.andER (by nhyp))) (ND.andEL (by nhyp)) (ND.andEL (ND.andER (by nhyp)))

theorem hier_t3 (kB : BasicSetsKit) (B H S x y : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier B H)) (dS : ND ZFAx Γ (.mem S H)) (dx : ND ZFAx Γ (.mem x S))
    (dy : ND ZFAx Γ (.mem y x))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega)
    (hy : B + 4 ≤ y := by omega) :
    ND ZFAx Γ (.mem y S) :=
  app4 (hier_t3_core kB B (B + 4 + H + S + x + y) H S x y hH (by omega) hS hx hy
    (by omega) (by omega) (by omega) (by omega)) dH dS dx dy

theorem hier_t4_core (B M H S x y : Nat) (hH : B + 4 ≤ H) (hM : B + 4 ≤ M)
    (hS : B + 4 ≤ S) (hx : B + 4 ≤ x) (hy : B + 4 ≤ y)
    (hHM : H < M) (hSM : S < M) (hxM : x < M) (hyM : y < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.imp (.mem S H) (.imp (.mem x S) (.imp (fSub (B + 3) y x)
      (.mem y S))))) := by
  refine .impI (.impI (.impI (.impI ?_)))
  refine exE_at M (.and (.mem M H) (.and (.mem M S) (fSub (B + 3) x M)))
    (hier_cumE B H S x (by nhyp) (by nhyp) (by nhyp)) ?_
  exact hier_cumI B H S M y (by nhyp) (by nhyp) (ND.andEL (by nhyp))
    (ND.andEL (ND.andER (by nhyp)))
    (fSub_trans (B + 3) (B + 3) (B + 3) y x M (by nhyp) (ND.andER (ND.andER (by nhyp))))

theorem hier_t4 (B H S x y C : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier B H)) (dS : ND ZFAx Γ (.mem S H)) (dx : ND ZFAx Γ (.mem x S))
    (dy : ND ZFAx Γ (fSub C y x))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega)
    (hy : B + 4 ≤ y := by omega) (hyC : y ≠ C := by omega) (hxC : x ≠ C := by omega) :
    ND ZFAx Γ (.mem y S) :=
  app4 (hier_t4_core B (B + 4 + H + S + x + y) H S x y hH (by omega) hS hx hy
    (by omega) (by omega) (by omega) (by omega)) dH dS dx (fSub_shift C (B + 3) y x dy)

end ZFStages

end ConjectureMachines.Semantics.Zf173
