/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SOps

/-!
# `S`-set generation (`Cryptids.Semantics.Zf173.CGB2SOps2`)

`nd_sgen`: for an `M`-set `T` and a family `R` (`Fam2 R K`), there is `C` with
* `∀ w ∈ T, (∃ y, R w y) → ∃ y, y ∈_S C ∧ R w y`, and
* `∀ y ∈_S C, ∃ w ∈ T, R w y`.
-/

@[expose] public section


namespace ConjectureMachines.Zf173.Logic

namespace SOps

set_option hygiene false in
/-- `hasFree` discharger for `nd_sgen` (refers to local `hR`). -/
local macro "hz0" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM, hasFree_foEmpty, hasFree_foSubM,
  hasFree_foMemS, foHullP, foHullB, foHullS, foSub, natEq_false_of_ne, natEq_self, sgenPhi, sgenC1,
  sgenC2, hR.free])

set_option hygiene false in
/-- `hasFree` discharger for `nd_sgen` (refers to local `hR`, `Hs`). -/
local macro "hz" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM, hasFree_foEmpty, hasFree_foSubM,
  hasFree_foMemS, foHullP, foHullB, foHullS, foSub, natEq_false_of_ne, natEq_self, sgenPhi, sgenC1,
  sgenC2, hR.free, Hs])

/-- Hull formula of `nd_sgen`: `t = U ∧ q = e`, or `q = {w'}` for some `w' ∈ T` and `t = {y'}` with
`R w' y'`. -/
def sgenPhi (R : Nat → Nat → FOFormula) (T U e w' y' t q : Nat) : FOFormula :=
  .or (.and (.eq t U) (.eq q e))
    (.ex w' (.and (.mem w' T) (.and (foSingM q w') (.ex y' (.and (R w' y') (foSingM t y'))))))

def sgenC1 (R : Nat → Nat → FOFormula) (T C w y : Nat) : FOFormula :=
  .all w (.imp (.mem w T) (.imp (.ex y (R w y)) (.ex y (.and (foMemS y C) (R w y)))))

def sgenC2 (R : Nat → Nat → FOFormula) (T C w y : Nat) : FOFormula :=
  .all y (.imp (foMemS y C) (.ex w (.and (.mem w T) (R w y))))

theorem rcg {R : Nat → Nat → FOFormula} {K : Nat} (hR : Fam2 R K) {Γ : List FOFormula}
    {a₁ a₂ b₁ b₂ : Nat} (h1 : K ≤ a₁) (h2 : K ≤ a₂) (h3 : K ≤ b₁) (h4 : K ≤ b₂)
    (ha : ND CGB2Ax Γ (.eq a₁ a₂)) (hb : ND CGB2Ax Γ (.eq b₁ b₂)) :
    ND CGB2Ax Γ (.iff (R a₁ b₁) (R a₂ b₂)) :=
  .impE (.impE (ND.weakenNil (hR.congr a₁ a₂ b₁ b₂ h1 h2 h3 h4)) ha) hb

theorem sgenPhi_congr_t (R : Nat → Nat → FOFormula) (T U e w' y' : Nat) {t₁ t₂ q : Nat}
    (h1 : t₁ ≠ w') (h2 : t₂ ≠ w') (h3 : t₁ ≠ y') (h4 : t₂ ≠ y') :
    ND CGB2Ax [] (.imp (.eq t₁ t₂) (.iff (sgenPhi R T U e w' y' t₁ q)
      (sgenPhi R T U e w' y' t₂ q))) :=
  .impI (ND.orCongr (ND.andCongr (ND.eq_congr_iff ND.hyp0 (.eqRefl U)) (ND.iffRefl _))
    (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _) (ND.andCongr (ND.iffRefl _)
      (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _) (foSingM_congr ND.hyp0
        (.eqRefl y'))))))))

theorem sgenPhi_congr_q (R : Nat → Nat → FOFormula) (T U e w' y' : Nat) {t q₁ q₂ : Nat}
    (h1 : q₁ ≠ w') (h2 : q₂ ≠ w') :
    ND CGB2Ax [] (.imp (.eq q₁ q₂) (.iff (sgenPhi R T U e w' y' t q₁)
      (sgenPhi R T U e w' y' t q₂))) :=
  .impI (ND.orCongr (ND.andCongr (ND.iffRefl _) (ND.eq_congr_iff ND.hyp0 (.eqRefl e)))
    (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _)
      (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl w')) (ND.iffRefl _)))))

/-- Weaken a derivation from a singleton context into any context containing its hypothesis. -/
theorem wkHs {Ax : FOFormula → Prop} {Γ : List FOFormula} {H φ : FOFormula} (hm : H ∈ Γ)
    (d : ND Ax [H] φ) : ND Ax Γ φ :=
  ND.weaken (fun χ hχ => by cases hχ with | head => exact hm | tail _ ht => cases ht) d

/-- The `S`-generation hull. -/
theorem nd_sgen {Γ : List FOFormula} (R : Nat → Nat → FOFormula) (K T C w y : Nat) (hR : Fam2 R K)
    (hT : T < K) (hC : K ≤ C) (hw : K ≤ w) (hy : K ≤ y) (hCw : C ≠ w) (hCy : C ≠ y) (hwy : w ≠ y) :
    ND CGB2Ax Γ (.ex C (.and (sgenC1 R T C w y) (sgenC2 R T C w y))) := by
  let B := max (max K T) (max C (max w y)) + 1
  let e := B
  let U := B + 1
  let tb := B + 2
  let d := B + 3
  let h := B + 4
  let w' := B + 5
  let y' := B + 6
  let p := B + 7
  let sy := B + 8
  let c := max (B + 9) (sgenPhi R T U e w' y' d h).freshVar + 1
  have hcB : B + 9 < c := by omega
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hz0) (nd_empty_ex e) ?_
  refine ND.exE_free (by hz0) (by hz0)
    (nd_supply (U := U) (A := T) (t := tb) (by omega) (by omega) (by omega)) ?_
  have hhull : ND CGB2Ax [.and (foSubM T U) (.all tb (.not (foSingM U tb))), foEmpty e]
      (.ex c (.and (foHullP (sgenPhi R T U e w' y' d h) c d h)
        (foHullB (sgenPhi R T U e w' y' d e) c d))) :=
    hull_seed _ _ c d h e (FOFormula.usesVar_of_ge_freshVar _ (by omega))
      (sgenPhi_congr_q R T U e w' y' (by omega) (by omega)) (by hz0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free (by hz0) (by hz0) hhull ?_
  -- Bundle the context.
  let Hs : FOFormula := .and (foEmpty e) (.and (.and (foSubM T U) (.all tb (.not (foSingM U tb))))
    (.and (foHullP (sgenPhi R T U e w' y' d h) c d h) (foHullB (sgenPhi R T U e w' y' d e) c d)))
  have hHs :
    ND CGB2Ax [.and (foHullP (sgenPhi R T U e w' y' d h) c d h)
    (foHullB (sgenPhi R T U e w' y' d e) c d),
      .and (foSubM T U) (.all tb (.not (foSingM U tb))), foEmpty e] Hs :=
    ND.andI ND.hyp2 (ND.andI ND.hyp1 ND.hyp0)
  refine .impE (ND.weakenNil (show ND CGB2Ax [] (.imp Hs _) from .impI ?_)) hHs
  have hE : ND CGB2Ax [Hs] (foEmpty e) := ND.andEL ND.hyp0
  have hSL : ND CGB2Ax [Hs] (foSubM T U) := ND.andEL (ND.andEL (ND.andER ND.hyp0))
  have hSR : ND CGB2Ax [Hs] (.all tb (.not (foSingM U tb))) :=
    ND.andER (ND.andEL (ND.andER ND.hyp0))
  have hP : ND CGB2Ax [Hs] (foHullP (sgenPhi R T U e w' y' d h) c d h) :=
    ND.andEL (ND.andER (ND.andER ND.hyp0))
  have hBe : ND CGB2Ax [Hs] (foHullB (sgenPhi R T U e w' y' d e) c d) :=
    ND.andER (ND.andER (ND.andER ND.hyp0))
  -- U ∈ c
  have hUc : ND CGB2Ax [Hs] (.mem U c) := by
    have hex : ND CGB2Ax [Hs] (.ex d (sgenPhi R T U e w' y' d e)) :=
      ND.exI_via_eq (x := d) (y := U) (sgenPhi_congr_t R T U e w' y' (by omega) (by omega)
        (by omega) (by omega))
        (by hz0) (ND.orIL (ND.andI (.eqRefl U) (.eqRefl e)))
    refine ND.exE_free (by hz) (by hz0) (hullB_elim hBe hex) ?_
    refine ND.orE (ND.andEL ND.hyp0) (ND.eqMemLE (ND.andEL ND.hyp0) (ND.andER ND.hyp1)) ?_
    refine ND.exE_free (by hz) (by hz0) ND.hyp0 ?_
    exact ND.efqE (foEmpty_elim' (wkHs (by simp) hE) (foSingM_mem_self (ND.andEL
      (ND.andER ND.hyp0))))
  -- Clause 1.
  have hC1 : ND CGB2Ax [Hs] (sgenC1 R T c w y) := by
    refine ND.allI_free (by hz) (.impI (.impI ?_))
    refine ND.exE_free (by hz) (by hz0) (nd_sing_ex (w := p) (x := w) (by omega)) ?_
    have hsub : ND CGB2Ax [foSingM p w, .ex y (R w y), .mem w T, Hs] (foSubM p U) :=
      foSubM_of_sing ND.hyp0 (foSubM_elim (wkHs (by simp) hSL) ND.hyp2)
    have hBp : ND CGB2Ax [foSingM p w, .ex y (R w y), .mem w T,
      Hs] (foHullB (sgenPhi R T U e w' y' d p) c d) :=
      hullP_hullB' _ _ (u := U) (sgenPhi_congr_q R T U e w' y' (by omega) (by omega)) (by hz0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (wkHs (by simp) hP) (wkHs (by simp) hUc) hsub
    refine ND.exE_free (by hz) (by hz0) ND.hyp1 ?_
    refine ND.exE_free (by hz) (by hz0) (nd_sing_ex (w := sy) (x := y) (by omega)) ?_
    have hY : ND CGB2Ax [foSingM sy y, R w y, foSingM p w, .ex y (R w y), .mem w T, Hs]
        (.ex y' (.and (R w y') (foSingM sy y'))) :=
      ND.exI_via_eq (x := y') (y := y)
        (.impI (ND.andCongr (rcg hR (by omega) (by omega) (by omega) (by omega) (.eqRefl w) ND.hyp0)
          (foSingM_congr (.eqRefl sy) ND.hyp0))) (by hz0) (ND.andI ND.hyp1 ND.hyp0)
    have hW : ND CGB2Ax [foSingM sy y, R w y, foSingM p w, .ex y (R w y), .mem w T, Hs]
        (.ex w' (.and (.mem w' T) (.and (foSingM p w')
          (.ex y' (.and (R w' y') (foSingM sy y')))))) :=
      ND.exI_via_eq (x := w') (y := w)
        (.impI (ND.andCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl T)) (ND.andCongr (foSingM_congr
          (.eqRefl p) ND.hyp0)
          (ND.exCongr_free (by hz0) (ND.andCongr
            (rcg hR (by omega) (by omega) (by omega) (by omega) ND.hyp0 (.eqRefl y'))
              (ND.iffRefl _))))))
        (by hz0) (ND.andI ND.hyp4 (ND.andI ND.hyp2 hY))
    have hex : ND CGB2Ax [foSingM sy y, R w y, foSingM p w, .ex y (R w y), .mem w T, Hs]
        (.ex d (sgenPhi R T U e w' y' d p)) :=
      ND.exI_via_eq (x := d) (y := sy) (sgenPhi_congr_t R T U e w' y' (by omega) (by omega)
        (by omega) (by omega))
        (by hz0) (ND.orIR hW)
    refine ND.exE_free (by hz) (by hz0) (hullB_elim (ND.weaken1 (ND.weaken1 hBp)) hex) ?_
    refine ND.orE (ND.andEL ND.hyp0) ?_ ?_
    · exact ND.efqE (foEmpty_elim' (wkHs (by simp) hE) (ND.eqMemRE (ND.andER ND.hyp0)
        (foSingM_mem_self ND.hyp4)))
    · refine ND.exE_free (by hz) (by hz0) ND.hyp0 ?_
      refine ND.exE_free (by hz) (by hz0) (ND.andER (ND.andER ND.hyp0)) ?_
      have hw'w : ND CGB2Ax [.and (R w' y') (foSingM d y'),
          .and (.mem w' T) (.and (foSingM p w') (.ex y' (.and (R w' y') (foSingM d y')))),
          .ex w' (.and (.mem w' T) (.and (foSingM p w') (.ex y' (.and (R w' y') (foSingM d y'))))),
          .and (sgenPhi R T U e w' y' d p) (.mem d c), foSingM sy y, R w y, foSingM p w,
            .ex y (R w y),
          .mem w T, Hs] (.eq w' w) :=
        foSingM_eq_of_mem (ND.weaken1 (ND.weaken1 ND.hyp4)) (foSingM_mem_self (ND.andEL
          (ND.andER ND.hyp1)))
      have hR' :=
        ND.impE (ND.iffEL (rcg hR (by omega) (by omega) (by omega) (by omega) hw'w (.eqRefl y')))
        (ND.andEL ND.hyp0)
      exact ND.exI_via_eq (x := y) (y := y')
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl c))
          (rcg hR (by omega) (by omega) (by omega) (by omega) (.eqRefl w) ND.hyp0)))
        (by hz0) (ND.andI (foMemS_intro (ND.andER ND.hyp0) (ND.andER ND.hyp3)) hR')
  -- Clause 2.
  have hC2 : ND CGB2Ax [Hs] (sgenC2 R T c w y) := by
    refine ND.allI_free (by hz) (.impI ?_)
    refine foMemS_elim (w := sy) (by hz) (by hz0) (by omega) (by omega) ND.hyp0 ?_
    have hex : ND CGB2Ax [.and (foSingM sy y) (.mem sy c), foMemS y c,
      Hs] (.ex h (sgenPhi R T U e w' y' sy h)) :=
      hullP_upper' _ _ (u := sy) (sgenPhi_congr_t R T U e w' y' (by omega) (by omega) (by omega)
        (by omega))
        (by hz0) (by omega) (by omega) (by omega) (by omega) (wkHs (by simp) hP) (ND.andER ND.hyp0)
    refine ND.exE_free (by hz) (by hz0) hex ?_
    refine ND.orE ND.hyp0 ?_ ?_
    · have hUy : ND CGB2Ax [.and (.eq sy U) (.eq h e), sgenPhi R T U e w' y' sy h,
          .and (foSingM sy y) (.mem sy c), foMemS y c, Hs] (foSingM U y) :=
        .impE (ND.iffEL (foSingM_congr (ND.andEL ND.hyp0) (.eqRefl y))) (ND.andEL ND.hyp2)
      have hn : ND CGB2Ax [.and (.eq sy U) (.eq h e), sgenPhi R T U e w' y' sy h,
          .and (foSingM sy y) (.mem sy c), foMemS y c, Hs] (.not (foSingM U y)) :=
        ND.allE_via_eq (x := tb) (y := y) (.impI (ND.notCongr (foSingM_congr (.eqRefl U) ND.hyp0)))
          (by hz0) (wkHs (by simp) hSR)
      exact ND.efqE (ND.notE hn hUy)
    · refine ND.exE_free (by hz) (by hz0) ND.hyp0 ?_
      refine ND.exE_free (by hz) (by hz0) (ND.andER (ND.andER ND.hyp0)) ?_
      have hyy' : ND CGB2Ax [.and (R w' y') (foSingM sy y'),
          .and (.mem w' T) (.and (foSingM h w') (.ex y' (.and (R w' y') (foSingM sy y')))),
          .ex w' (.and (.mem w' T) (.and (foSingM h w') (.ex y' (.and (R w' y') (foSingM sy y'))))),
          sgenPhi R T U e w' y' sy h, .and (foSingM sy y) (.mem sy c), foMemS y c, Hs] (.eq y y') :=
        foSingM_eq_of_mem (ND.andER ND.hyp0) (foSingM_mem_self (ND.andEL ND.hyp4))
      have hRw := ND.impE (ND.iffEL (rcg hR (by omega) (by omega) (by omega) (by omega) (.eqRefl w')
        (ND.eqSymm hyy'))) (ND.andEL ND.hyp0)
      exact ND.exI_via_eq (x := w) (y := w')
        (.impI (ND.andCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl T))
          (rcg hR (by omega) (by omega) (by omega) (by omega) ND.hyp0 (.eqRefl y))))
        (by hz0) (ND.andI (ND.andEL ND.hyp1) hRw)
  exact ND.exI_via_eq (x := C) (y := c)
    (.impI (ND.andCongr
      (ND.allCongr_free (by hz0) (ND.impCongr (ND.iffRefl _) (ND.impCongr (ND.iffRefl _)
        (ND.exCongr_free (by hz0) (ND.andCongr (foMemS_congr (.eqRefl y) ND.hyp0)
          (ND.iffRefl _))))))
      (ND.allCongr_free (by hz0) (ND.impCongr (foMemS_congr (.eqRefl y) ND.hyp0) (ND.iffRefl _)))))
    (by hz0) (ND.andI hC1 hC2)

end SOps

end ConjectureMachines.Zf173.Logic
