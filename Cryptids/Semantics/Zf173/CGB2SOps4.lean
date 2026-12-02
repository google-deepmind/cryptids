/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SOps3

/-!
# Kit fields `sep`, `inf`, and `sOpsKit` (`Cryptids.Semantics.Zf173.CGB2SOps4`)
-/

@[expose] public section


namespace ConjectureMachines.Zf173.Logic

namespace SOps

theorem h5 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b c d e φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: φ :: Γ) φ := ND.weaken1 ND.hyp4

theorem h6 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b c d e f φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: φ :: Γ) φ := ND.weaken1 h5

theorem h7 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b c d e f g φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: φ :: Γ) φ := ND.weaken1 h6

theorem psc {ψ : Nat → FOFormula} {K : Nat} (hψ : Fam1 ψ K) {Γ : List FOFormula} {a b : Nat}
    (h1 : K ≤ a) (h2 : K ≤ b) (h : ND CGB2Ax Γ (.eq a b)) : ND CGB2Ax Γ (.iff (ψ a) (ψ b)) :=
  .impE (ND.weakenNil (hψ.congr a b h1 h2)) h

/-! ## `sep` -/

/-- Hull formula for separation in the non-singleton case. -/
def sepPhi (ψ : Nat → FOFormula) (A e z₀ t q : Nat) : FOFormula :=
  .or (.and (.eq t A) (.eq q e))
    (.and (.mem t A) (.and (foSingM q t) (.ex z₀ (.and (foSingM t z₀) (ψ z₀)))))

theorem sepPhi_congr_t (ψ : Nat →
    FOFormula) (A e z₀ : Nat) {t₁ t₂ q : Nat} (h1 : t₁ ≠ z₀) (h2 : t₂ ≠ z₀) :
    ND CGB2Ax [] (.imp (.eq t₁ t₂) (.iff (sepPhi ψ A e z₀ t₁ q) (sepPhi ψ A e z₀ t₂ q))) :=
  .impI (ND.orCongr (ND.andCongr (ND.eq_congr_iff ND.hyp0 (.eqRefl A)) (ND.iffRefl _))
    (ND.andCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl A)) (ND.andCongr (foSingM_congr
      (.eqRefl q) ND.hyp0)
      (ND.exCongr_free (by hfl) (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl z₀))
        (ND.iffRefl _))))))

theorem sepPhi_congr_q (ψ : Nat → FOFormula) (A e z₀ : Nat) {t q₁ q₂ : Nat} :
    ND CGB2Ax [] (.imp (.eq q₁ q₂) (.iff (sepPhi ψ A e z₀ t q₁) (sepPhi ψ A e z₀ t q₂))) :=
  .impI (ND.orCongr (ND.andCongr (ND.iffRefl _) (ND.eq_congr_iff ND.hyp0 (.eqRefl e)))
    (ND.andCongr (ND.iffRefl _) (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl t)) (ND.iffRefl _))))

set_option hygiene false in
/-- `hasFree` discharger for `kit_sep` (refers to local `hψ`). -/
local macro "hzs" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM, hasFree_foEmpty, hasFree_foMemS,
  foHullP, foHullB, foHullS, foSub, natEq_false_of_ne, natEq_self, sepPhi, hψ.free])

theorem sep_final {Γ : List FOFormula} (ψ : Nat → FOFormula) (K B A z u X : Nat) (hψ : Fam1 ψ K)
    (hBK : K ≤ B) (hBz : B ≠ z) (hBu : B ≠ u) (hAB : A ≠ B) (hXB : X ≠ B) (hXz : X ≠ z) (hXu : X ≠
      u)
    (hb : ND CGB2Ax Γ (.and (.all u (.imp (.mem u X) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (foMemS z X) (.and (foMemS z A) (ψ z)))))) :
    ND CGB2Ax Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (foMemS z B) (.and (foMemS z A) (ψ z)))))) :=
  ND.exI_via_eq (x := B) (y := X)
    (.impI (ND.andCongr (ND.allCongr_free (by hfl) (ND.impCongr (ND.mem_congr_iff
      (.eqRefl u) ND.hyp0)
        (ND.iffRefl _)))
      (ND.allCongr_free (by hfl) (ND.iffCongr (foMemS_congr (.eqRefl z) ND.hyp0) (ND.iffRefl _)))))
    (by hzs) hb

theorem kit_sep (Γ : List FOFormula) (ψ : Nat → FOFormula) (K B A z u : Nat) (hψ : Fam1 ψ K)
    (hBK : K ≤ B) (_hzK : K ≤ z) (_huK : K ≤ u) (hBz : B ≠ z) (hBu : B ≠ u) (_hzu : z ≠
      u) (hAB : A ≠ B)
    (hAz : A ≠ z) (hAu : A ≠ u) :
    ND CGB2Ax Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (foMemS z B) (.and (foMemS z A) (ψ z)))))) := by
  let Bb := max (max K A) (max B (max z u)) + 1
  let e := Bb
  let w₀ := Bb + 1
  let z₁ := Bb + 2
  let d := Bb + 3
  let h := Bb + 4
  let z₀ := Bb + 5
  let ww := Bb + 6
  let p := Bb + 7
  let c := max (Bb + 8) (sepPhi ψ A e z₀ d h).freshVar + 1
  have hcB : Bb + 8 < c := by omega
  apply ND.weakenNil
  refine ND.byCases (φ := .ex w₀ (foSingM A w₀)) ?_ ?_
  · -- `A` is an `M`-singleton `{w₀}`.
    refine ND.exE_free (by hzs) (by hzs) ND.hyp0 ?_
    refine ND.byCases (φ := .ex z₁ (.and (foSingM w₀ z₁) (ψ z₁))) ?_ ?_
    · refine ND.exE_free (by hzs) (by hzs) ND.hyp0 ?_
      refine sep_final ψ K B A z u A hψ hBK hBz hBu hAB hAB hAz hAu
        (ND.andI (ND.allI_free (by hzs) (.impI (ND.orIL ND.hyp0)))
          (ND.allI_free (by hzs) (ND.iffI (.impI (ND.andI ND.hyp0 ?_)) (.impI (ND.andEL ND.hyp0)))))
      refine foMemS_elim (w := ww) (by hzs) (by hzs) (by omega) (by omega) ND.hyp0 ?_
      have hww : ND CGB2Ax [.and (foSingM ww z) (.mem ww A), foMemS z A,
        .and (foSingM w₀ z₁) (ψ z₁),
          .ex z₁ (.and (foSingM w₀ z₁) (ψ z₁)), foSingM A w₀, .ex w₀ (foSingM A w₀)] (.eq ww w₀) :=
        foSingM_eq_of_mem ND.hyp4 (ND.andER ND.hyp0)
      have hzz₁ : ND CGB2Ax [.and (foSingM ww z) (.mem ww A), foMemS z A,
        .and (foSingM w₀ z₁) (ψ z₁),
          .ex z₁ (.and (foSingM w₀ z₁) (ψ z₁)), foSingM A w₀, .ex w₀ (foSingM A w₀)] (.eq z z₁) :=
        foSingM_eq_of_mem (ND.andEL ND.hyp2) (ND.eqMemRE hww (foSingM_mem_self (ND.andEL ND.hyp0)))
      exact .impE (ND.iffER (psc hψ (by omega) (by omega) hzz₁)) (ND.andER ND.hyp2)
    · refine ND.exE_free (by hzs) (by hzs) (nd_empty_ex e) ?_
      refine sep_final ψ K B A z u e hψ hBK hBz hBu hAB (by omega) (by omega) (by omega)
        (ND.andI (ND.allI_free (by hzs) (.impI (ND.efqE (foEmpty_elim' ND.hyp1 ND.hyp0))))
          (ND.allI_free (by hzs) (ND.iffI (.impI ?_) (.impI ?_))))
      · refine foMemS_elim (w := ww) (by hzs) (by hzs) (by omega) (by omega) ND.hyp0 ?_
        exact ND.efqE (foEmpty_elim' ND.hyp2 (ND.andER ND.hyp0))
      · refine foMemS_elim (w := ww) (by hzs) (by hzs) (by omega) (by omega) (ND.andEL ND.hyp0) ?_
        have hww : ND CGB2Ax [.and (foSingM ww z) (.mem ww A), .and (foMemS z A) (ψ z), foEmpty e,
            .not (.ex z₁ (.and (foSingM w₀ z₁) (ψ z₁))), foSingM A w₀,
              .ex w₀ (foSingM A w₀)] (.eq ww w₀) :=
          foSingM_eq_of_mem ND.hyp4 (ND.andER ND.hyp0)
        have hw₀z : ND CGB2Ax [.and (foSingM ww z) (.mem ww A), .and (foMemS z A) (ψ z), foEmpty e,
            .not (.ex z₁ (.and (foSingM w₀ z₁) (ψ z₁))), foSingM A w₀,
              .ex w₀ (foSingM A w₀)] (foSingM w₀ z) :=
          .impE (ND.iffEL (foSingM_congr hww (.eqRefl z))) (ND.andEL ND.hyp0)
        exact ND.efqE (ND.notE ND.hyp3 (ND.exI_via_eq (x := z₁) (y := z)
          (.impI (ND.andCongr (foSingM_congr (.eqRefl w₀) ND.hyp0) (psc hψ (by omega)
            (by omega) ND.hyp0)))
          (by hzs) (ND.andI hw₀z (ND.andER ND.hyp1))))
  · -- `A` is not an `M`-singleton: hull.
    refine ND.exE_free (by hzs) (by hzs) (nd_empty_ex e) ?_
    have hhull : ND CGB2Ax [foEmpty e, .not (.ex w₀ (foSingM A w₀))]
        (.ex c (.and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d))) :=
      hull_seed _ _ c d h e (FOFormula.usesVar_of_ge_freshVar _ (by omega))
        (sepPhi_congr_q ψ A e z₀)
        (by hzs) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ND.exE_free (by hzs) (by hzs) hhull ?_
    have hAc :
      ND CGB2Ax [.and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
        foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.mem A c) := by
      have hex :
        ND CGB2Ax [.and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
          foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.ex d (sepPhi ψ A e z₀ d e)) :=
        ND.exI_via_eq (x := d) (y := A) (sepPhi_congr_t ψ A e z₀ (by omega) (by omega)) (by hzs)
          (ND.orIL (ND.andI (.eqRefl A) (.eqRefl e)))
      refine ND.exE_free (by hzs) (by hzs) (hullB_elim (ND.andER ND.hyp0) hex) ?_
      exact ND.orE (ND.andEL ND.hyp0) (ND.eqMemLE (ND.andEL ND.hyp0) (ND.andER ND.hyp1))
        (ND.efqE (foEmpty_elim' ND.hyp3 (foSingM_mem_self (ND.andEL (ND.andER ND.hyp0)))))
    refine sep_final ψ K B A z u c hψ hBK hBz hBu hAB (by omega) (by omega) (by omega)
      (ND.andI (ND.allI_free (by hzs) (.impI ?_)) (ND.allI_free (by hzs) (ND.iffI (.impI ?_)
        (.impI ?_))))
    · have hex : ND CGB2Ax [.mem u c,
          .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
          foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.ex h (sepPhi ψ A e z₀ u h)) :=
        hullP_upper' _ _ (u := u) (sepPhi_congr_t ψ A e z₀ (by omega) (by omega)) (by hzs)
          (by omega) (by omega) (by omega) (by omega) (ND.andEL ND.hyp1) ND.hyp0
      refine ND.exE_free (by hzs) (by hzs) hex ?_
      exact ND.orE ND.hyp0 (ND.orIR (ND.andEL ND.hyp0)) (ND.orIL (ND.andEL ND.hyp0))
    · refine foMemS_elim (w := ww) (by hzs) (by hzs) (by omega) (by omega) ND.hyp0 ?_
      have hex : ND CGB2Ax [.and (foSingM ww z) (.mem ww c), foMemS z c,
          .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
          foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.ex h (sepPhi ψ A e z₀ ww h)) :=
        hullP_upper' _ _ (u := ww) (sepPhi_congr_t ψ A e z₀ (by omega) (by omega)) (by hzs)
          (by omega) (by omega) (by omega) (by omega) (ND.andEL ND.hyp2) (ND.andER ND.hyp0)
      refine ND.exE_free (by hzs) (by hzs) hex ?_
      refine ND.orE ND.hyp0 ?_ ?_
      · have hAz : ND CGB2Ax [.and (.eq ww A) (.eq h e), sepPhi ψ A e z₀ ww h,
            .and (foSingM ww z) (.mem ww c), foMemS z c,
            .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
            foEmpty e, .not (.ex w₀ (foSingM A w₀))] (foSingM A z) :=
          .impE (ND.iffEL (foSingM_congr (ND.andEL ND.hyp0) (.eqRefl z))) (ND.andEL ND.hyp2)
        exact ND.efqE (ND.notE h6 (ND.exI_via_eq (x := w₀) (y := z)
          (.impI (foSingM_congr (.eqRefl A) ND.hyp0)) (by hzs) hAz))
      · refine ND.exE_free (by hzs) (by hzs) (ND.andER (ND.andER ND.hyp0)) ?_
        have hzz₀ : ND CGB2Ax [.and (foSingM ww z₀) (ψ z₀),
            .and (.mem ww A) (.and (foSingM h ww) (.ex z₀ (.and (foSingM ww z₀) (ψ z₀)))),
            sepPhi ψ A e z₀ ww h, .and (foSingM ww z) (.mem ww c), foMemS z c,
            .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
            foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.eq z z₀) :=
          foSingM_eq_of_mem (ND.andEL ND.hyp0) (foSingM_mem_self (ND.andEL ND.hyp3))
        exact ND.andI (foMemS_intro (ND.andEL ND.hyp3) (ND.andEL ND.hyp1))
          (.impE (ND.iffER (psc hψ (by omega) (by omega) hzz₀)) (ND.andER ND.hyp0))
    · refine foMemS_elim (w := ww) (by hzs) (by hzs) (by omega) (by omega) (ND.andEL ND.hyp0) ?_
      refine ND.exE_free (by hzs) (by hzs) (nd_sing_ex (w := p) (x := ww) (by omega)) ?_
      have hBp : ND CGB2Ax [foSingM p ww, .and (foSingM ww z) (.mem ww A), .and (foMemS z A) (ψ z),
          .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
          foEmpty e, .not (.ex w₀ (foSingM A w₀))] (foHullB (sepPhi ψ A e z₀ d p) c d) :=
        hullP_hullB' _ _ (u := A) (sepPhi_congr_q ψ A e z₀) (by hzs)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.andEL ND.hyp3) (ND.weaken1 (ND.weaken1 (ND.weaken1 hAc)))
          (foSubM_of_sing ND.hyp0 (ND.andER ND.hyp1))
      have hex : ND CGB2Ax [foSingM p ww, .and (foSingM ww z) (.mem ww A), .and (foMemS z A) (ψ z),
          .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
          foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.ex d (sepPhi ψ A e z₀ d p)) :=
        ND.exI_via_eq (x := d) (y := ww) (sepPhi_congr_t ψ A e z₀ (by omega) (by omega)) (by hzs)
          (ND.orIR (ND.andI (ND.andER ND.hyp1) (ND.andI ND.hyp0
            (ND.exI_via_eq (x := z₀) (y := z)
              (.impI (ND.andCongr (foSingM_congr (.eqRefl ww) ND.hyp0) (psc hψ (by omega)
                (by omega) ND.hyp0)))
              (by hzs) (ND.andI (ND.andEL ND.hyp1) (ND.andER ND.hyp2))))))
      refine ND.exE_free (by hzs) (by hzs) (hullB_elim hBp hex) ?_
      refine ND.orE (ND.andEL ND.hyp0) ?_ ?_
      · exact ND.efqE (foEmpty_elim' h6 (ND.eqMemRE (ND.andER ND.hyp0) (foSingM_mem_self ND.hyp2)))
      · have hdww :
          ND CGB2Ax [.and (.mem d A) (.and (foSingM p d) (.ex z₀ (.and (foSingM d z₀) (ψ z₀)))),
            .and (sepPhi ψ A e z₀ d p) (.mem d c), foSingM p ww, .and (foSingM ww z) (.mem ww A),
            .and (foMemS z A) (ψ z),
            .and (foHullP (sepPhi ψ A e z₀ d h) c d h) (foHullB (sepPhi ψ A e z₀ d e) c d),
            foEmpty e, .not (.ex w₀ (foSingM A w₀))] (.eq d ww) :=
          foSingM_eq_of_mem ND.hyp2 (foSingM_mem_self (ND.andEL (ND.andER ND.hyp0)))
        exact foMemS_intro (ND.andEL ND.hyp3) (ND.eqMemLE hdww (ND.andER ND.hyp1))

/-! ## `inf` -/

/-- Hull formula for infinity: seed `{x}`; step `q ↦ {{q}}` for inhabited `q`. -/
def infPhi (x e m s₀ t q : Nat) : FOFormula :=
  .or (.and (foSingM t x) (.eq q e))
    (.and (.ex m (.mem m q)) (.ex s₀ (.and (foSingM t s₀) (foSingM s₀ q))))

theorem infPhi_congr_t (x e m s₀ : Nat) {t₁ t₂ q : Nat} (h1 : t₁ ≠ s₀) (h2 : t₂ ≠ s₀) :
    ND CGB2Ax [] (.imp (.eq t₁ t₂) (.iff (infPhi x e m s₀ t₁ q) (infPhi x e m s₀ t₂ q))) :=
  .impI (ND.orCongr (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl x)) (ND.iffRefl _))
    (ND.andCongr (ND.iffRefl _) (ND.exCongr_free (by hfl)
      (ND.andCongr (foSingM_congr ND.hyp0 (.eqRefl s₀)) (ND.iffRefl _)))))

theorem infPhi_congr_q (x e m s₀ : Nat) {t q₁ q₂ : Nat} (h1 : q₁ ≠ s₀) (h2 : q₂ ≠ s₀) (h3 : q₁ ≠ m)
    (h4 : q₂ ≠ m) :
    ND CGB2Ax [] (.imp (.eq q₁ q₂) (.iff (infPhi x e m s₀ t q₁) (infPhi x e m s₀ t q₂))) :=
  .impI (ND.orCongr (ND.andCongr (ND.iffRefl _) (ND.eq_congr_iff ND.hyp0 (.eqRefl e)))
    (ND.andCongr (ND.exCongr_free (by hfl) (ND.mem_congr_iff (.eqRefl m) ND.hyp0))
      (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _) (foSingM_congr (.eqRefl s₀) ND.hyp0)))))

/-- `hasFree` discharger for `kit_inf`. -/
local macro "hzi" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM, hasFree_foEmpty, hasFree_foMemS,
  foHullP, foHullB, foHullS, foSub, natEq_false_of_ne, natEq_self, infPhi])

theorem kit_inf (Γ : List FOFormula) (I x u s z : Nat) (hIx : I ≠ x) (huI : u ≠ I) (hux : u ≠ x)
    (hsI : s ≠ I) (hsx : s ≠ x) (hsu : s ≠ u) (hzI : z ≠ I) (hzx : z ≠ x) (hzu : z ≠ u) (hzs : z ≠
      s) :
    ND CGB2Ax Γ (.ex I (.and (foMemS x I) (.all u (.imp (foMemS u I)
      (.ex s (.and (foMemS s I) (.all z (.iff (foMemS z s) (.eq z u))))))))) := by
  let Bb := max (max I x) (max u (max s z)) + 1
  let e := Bb
  let sx := Bb + 1
  let d := Bb + 2
  let h := Bb + 3
  let m := Bb + 4
  let s₀ := Bb + 5
  let ww := Bb + 6
  let s₁ := Bb + 7
  let d₁ := Bb + 8
  let wz := Bb + 9
  let c := max (Bb + 10) (infPhi x e m s₀ d h).freshVar + 1
  have hcB : Bb + 10 < c := by omega
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hzi) (nd_empty_ex e) ?_
  have hhull : ND CGB2Ax [foEmpty e]
      (.ex c (.and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d))) :=
    hull_seed _ _ c d h e (FOFormula.usesVar_of_ge_freshVar _ (by omega))
      (infPhi_congr_q x e m s₀ (by omega) (by omega) (by omega) (by omega))
      (by hzi) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free (by hzi) (by hzi) hhull ?_
  -- `x ∈_S c`
  have hxc :
    ND CGB2Ax [.and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d),
      foEmpty e] (foMemS x c) := by
    refine ND.exE_free (by hzi) (by hzi) (nd_sing_ex (w := sx) (x := x) (by omega)) ?_
    have hex : ND CGB2Ax [foSingM sx x,
        .and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d), foEmpty e]
        (.ex d (infPhi x e m s₀ d e)) :=
      ND.exI_via_eq (x := d) (y := sx) (infPhi_congr_t x e m s₀ (by omega) (by omega)) (by hzi)
        (ND.orIL (ND.andI ND.hyp0 (.eqRefl e)))
    refine ND.exE_free (by hzi) (by hzi) (hullB_elim (ND.andER ND.hyp1) hex) ?_
    refine ND.orE (ND.andEL ND.hyp0) (foMemS_intro (ND.andEL ND.hyp0) (ND.andER ND.hyp1)) ?_
    refine ND.exE_free (by hzi) (by hzi) (ND.andEL ND.hyp0) ?_
    exact ND.efqE (foEmpty_elim' h5 ND.hyp0)
  -- closure
  have hcl :
    ND CGB2Ax [.and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d),
      foEmpty e] (.all u (.imp (foMemS u c)
        (.ex s (.and (foMemS s c) (.all z (.iff (foMemS z s) (.eq z u))))))) := by
    refine ND.allI_free (by hzi) (.impI ?_)
    refine foMemS_elim (w := ww) (by hzi) (by hzi) (by omega) (by omega) ND.hyp0 ?_
    have hBw : ND CGB2Ax [.and (foSingM ww u) (.mem ww c), foMemS u c,
        .and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d), foEmpty e]
        (foHullB (infPhi x e m s₀ d ww) c d) :=
      hullP_hullB' _ _ (u := ww) (infPhi_congr_q x e m s₀ (by omega) (by omega) (by omega)
        (by omega))
        (by hzi) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andEL ND.hyp2) (ND.andER ND.hyp0) (foSubM_refl ww)
    refine ND.exE_free (by hzi) (by hzi) (nd_sing_ex (w := s₁) (x := ww) (by omega)) ?_
    refine ND.exE_free (by hzi) (by hzi) (nd_sing_ex (w := d₁) (x := s₁) (by omega)) ?_
    have hex : ND CGB2Ax [foSingM d₁ s₁, foSingM s₁ ww, .and (foSingM ww u) (.mem ww c), foMemS u c,
        .and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d), foEmpty e]
        (.ex d (infPhi x e m s₀ d ww)) :=
      ND.exI_via_eq (x := d) (y := d₁) (infPhi_congr_t x e m s₀ (by omega) (by omega)) (by hzi)
        (ND.orIR (ND.andI
          (ND.exI_via_eq (x := m) (y := u) (.impI (ND.mem_congr_iff ND.hyp0 (.eqRefl ww))) (by hzi)
            (foSingM_mem_self (ND.andEL ND.hyp2)))
          (ND.exI_via_eq (x := s₀) (y := s₁)
            (.impI (ND.andCongr (foSingM_congr (.eqRefl d₁) ND.hyp0) (foSingM_congr ND.hyp0
              (.eqRefl ww))))
            (by hzi) (ND.andI ND.hyp0 ND.hyp1))))
    refine ND.exE_free (by hzi) (by hzi) (hullB_elim (ND.weaken1 (ND.weaken1 hBw)) hex) ?_
    refine ND.orE (ND.andEL ND.hyp0) ?_ ?_
    · exact ND.efqE (foEmpty_elim' h7 (ND.eqMemRE (ND.andER ND.hyp0)
        (foSingM_mem_self (ND.andEL ND.hyp4))))
    · refine ND.exE_free (by hzi) (by hzi) (ND.andER ND.hyp0) ?_
      -- [and (foSingM d s₀) (foSingM s₀ ww), case2, and (infPhi d ww) (mem d c), d₁, s₁, and(ww u),
      -- foMemS u c, hull, e]
      have hbody : ND CGB2Ax [.and (foSingM d s₀) (foSingM s₀ ww),
          .and (.ex m (.mem m ww)) (.ex s₀ (.and (foSingM d s₀) (foSingM s₀ ww))),
          .and (infPhi x e m s₀ d ww) (.mem d c), foSingM d₁ s₁, foSingM s₁ ww,
          .and (foSingM ww u) (.mem ww c), foMemS u c,
          .and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d), foEmpty e]
          (.and (foMemS s₀ c) (.all z (.iff (foMemS z s₀) (.eq z u)))) := by
        refine ND.andI (foMemS_intro (ND.andEL ND.hyp0) (ND.andER ND.hyp2))
          (ND.allI_free (by hzi) (ND.iffI (.impI ?_) (.impI ?_)))
        · refine foMemS_elim (w := wz) (by hzi) (by hzi) (by omega) (by omega) ND.hyp0 ?_
          -- [and (foSingM wz z) (mem wz s₀), foMemS z s₀, and(d s₀, s₀ ww), ..., and (foSingM ww u)
          -- .. at 7]
          have hwz : ND CGB2Ax [.and (foSingM wz z) (.mem wz s₀), foMemS z s₀,
              .and (foSingM d s₀) (foSingM s₀ ww),
              .and (.ex m (.mem m ww)) (.ex s₀ (.and (foSingM d s₀) (foSingM s₀ ww))),
              .and (infPhi x e m s₀ d ww) (.mem d c), foSingM d₁ s₁, foSingM s₁ ww,
              .and (foSingM ww u) (.mem ww c), foMemS u c,
              .and (foHullP (infPhi x e m s₀ d h) c d h) (foHullB (infPhi x e m s₀ d e) c d),
                foEmpty e]
              (.eq wz ww) :=
            foSingM_eq_of_mem (ND.andER ND.hyp2) (ND.andER ND.hyp0)
          exact foSingM_eq_of_mem (ND.andEL h7) (ND.eqMemRE hwz (foSingM_mem_self
            (ND.andEL ND.hyp0)))
        · exact foMemS_intro (.impE (ND.iffER (foSingM_congr (.eqRefl ww) ND.hyp0)) (ND.andEL h6))
            (foSingM_mem_self (ND.andER ND.hyp1))
      exact ND.exI_via_eq (x := s) (y := s₀)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl c))
          (ND.allCongr_free (by hfl) (ND.iffCongr (foMemS_congr (.eqRefl z) ND.hyp0)
            (ND.iffRefl _)))))
        (by hzi) hbody
  exact ND.exI_via_eq (x := I) (y := c)
    (.impI (ND.andCongr (foMemS_congr (.eqRefl x) ND.hyp0)
      (ND.allCongr_free (by hfl) (ND.impCongr (foMemS_congr (.eqRefl u) ND.hyp0)
        (ND.exCongr_free (by hfl) (ND.andCongr (foMemS_congr (.eqRefl s) ND.hyp0)
          (ND.iffRefl _)))))))
    (by hzi) (ND.andI hxc hcl)

/-! ## The kit -/

theorem sOpsKit : SOpsKit where
  sing := kit_sing
  pair := kit_pair
  wrap := kit_wrap
  unionSup := kit_unionSup
  union := kit_union
  sep := kit_sep
  coll := kit_coll
  tc := kit_tc
  inf := kit_inf

end SOps

end ConjectureMachines.Zf173.Logic
