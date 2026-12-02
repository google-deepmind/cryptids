/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SOps2

/-!
# Kit fields `wrap`, `sing`, `pair`, `union`, `coll` (`Cryptids.Semantics.Zf173.CGB2SOps3`)
-/

@[expose] public section


namespace ConjectureMachines.Zf173.Logic

namespace SOps

/-- Equality as a binary family. -/
def eqR : Nat → Nat → FOFormula := fun a b => .eq a b

theorem fam2_eqR (K : Nat) : Fam2 eqR K :=
  ⟨fun a b v _ h1 h2 => by simp [eqR, FOFormula.hasFree, natEq_false_of_ne h1,
    natEq_false_of_ne h2],
   fun _ _ _ _ _ _ _ _ => .impI (.impI (ND.eq_congr_iff ND.hyp1 ND.hyp0))⟩

theorem kit_wrap (Γ : List FOFormula) (W X z : Nat) (hWX : W ≠ X) (hzW : z ≠ W) (hzX : z ≠ X) :
    ND CGB2Ax Γ (.ex W (.all z (.iff (foMemS z W) (.mem z X)))) := by
  let K := max (max W X) z + 1
  let w := K + 1
  let y := K + 2
  let c := K + 3
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfsx [sgenC1, sgenC2, eqR])
    (nd_sgen eqR K X c w y (fam2_eqR K) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) ?_
  have hbody : ND CGB2Ax [.and (sgenC1 eqR X c w y) (sgenC2 eqR X c w y)]
      (.all z (.iff (foMemS z c) (.mem z X))) := by
    refine ND.allI_free (by hflx [sgenC1, sgenC2, eqR]) (ND.iffI (.impI ?_) (.impI ?_))
    · have h2 : ND CGB2Ax [foMemS z c, .and (sgenC1 eqR X c w y) (sgenC2 eqR X c w y)]
          (.imp (foMemS z c) (.ex w (.and (.mem w X) (.eq w z)))) :=
        ND.allE_via_eq (x := y) (y := z)
          (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl c))
            (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _) (ND.eq_congr_iff
              (.eqRefl w) ND.hyp0)))))
          (by hfs) (ND.andER ND.hyp1)
      refine ND.exE_free (by hflx [sgenC1, sgenC2, eqR]) (by hfs) (.impE h2 ND.hyp0) ?_
      exact ND.eqMemLE (ND.andER ND.hyp0) (ND.andEL ND.hyp0)
    · have h1 : ND CGB2Ax [.mem z X, .and (sgenC1 eqR X c w y) (sgenC2 eqR X c w y)]
          (.imp (.mem z X) (.imp (.ex y (.eq z y)) (.ex y (.and (foMemS y c) (.eq z y))))) :=
        ND.allE_via_eq (x := w) (y := z)
          (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl X))
            (ND.impCongr (ND.exCongr_free (by hfl) (ND.eq_congr_iff ND.hyp0 (.eqRefl y)))
              (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _) (ND.eq_congr_iff ND.hyp0
                (.eqRefl y)))))))
          (by hfs) (ND.andEL ND.hyp1)
      have hex : ND CGB2Ax [.mem z X,
        .and (sgenC1 eqR X c w y) (sgenC2 eqR X c w y)] (.ex y (.eq z y)) :=
        ND.exI_via_eq (x := y) (y := z) (.impI (ND.eq_congr_iff (.eqRefl z) ND.hyp0)) (by hfs)
          (.eqRefl z)
      refine ND.exE_free (by hflx [sgenC1, sgenC2, eqR]) (by hfs) (.impE (.impE h1 ND.hyp0) hex) ?_
      exact .impE (ND.iffER (foMemS_congr (ND.andER ND.hyp0) (.eqRefl c))) (ND.andEL ND.hyp0)
  exact ND.exI_via_eq (x := W) (y := c)
    (.impI (ND.allCongr_free (by hfl) (ND.iffCongr (foMemS_congr (.eqRefl z) ND.hyp0)
      (ND.iffRefl _))))
    (by hfs) hbody

theorem kit_sing (Γ : List FOFormula) (s x z : Nat) (hsx : s ≠ x) (hzs : z ≠ s) (hzx : z ≠ x) :
    ND CGB2Ax Γ (.ex s (.all z (.iff (foMemS z s) (.eq z x)))) := by
  let B := max (max s x) z + 1
  let X := B
  let W := B + 1
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_sing_ex (w := X) (x := x) (by omega)) ?_
  refine ND.exE_free (by hfl) (by hfs) (kit_wrap [foSingM X x] W X z (by omega) (by omega)
    (by omega)) ?_
  have hbody : ND CGB2Ax [.all z (.iff (foMemS z W) (.mem z X)), foSingM X x]
      (.all z (.iff (foMemS z W) (.eq z x))) :=
    ND.allI_free (by hfl) (ND.iffTrans (ND.allE_same_any ND.hyp0) (foSingM_elim ND.hyp1))
  exact ND.exI_via_eq (x := s) (y := W)
    (.impI (ND.allCongr_free (by hfl) (ND.iffCongr (foMemS_congr (.eqRefl z) ND.hyp0)
      (ND.iffRefl _))))
    (by hfs) hbody

theorem kit_pair (Γ : List FOFormula) (p x y z : Nat) (hpx : p ≠ x) (hpy : p ≠ y) (hzp : z ≠ p)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ND CGB2Ax Γ (.ex p (.all z (.iff (foMemS z p) (.or (.eq z x) (.eq z y))))) := by
  let B := max (max p x) (max y z) + 1
  let X := B
  let W := B + 1
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_pair_ex' (p := X) (x := x) (y := y) (by omega)
    (by omega)) ?_
  refine ND.exE_free (by hfl) (by hfs) (kit_wrap [foPairM X x y] W X z (by omega) (by omega)
    (by omega)) ?_
  have hbody : ND CGB2Ax [.all z (.iff (foMemS z W) (.mem z X)), foPairM X x y]
      (.all z (.iff (foMemS z W) (.or (.eq z x) (.eq z y)))) :=
    ND.allI_free (by hfl) (ND.iffTrans (ND.allE_same_any ND.hyp0) (foPairM_elim ND.hyp1))
  exact ND.exI_via_eq (x := p) (y := W)
    (.impI (ND.allCongr_free (by hfl) (ND.iffCongr (foMemS_congr (.eqRefl z) ND.hyp0)
      (ND.iffRefl _))))
    (by hfs) hbody

/-! ### `S`-union -/

def unionR (X y₀ : Nat) : Nat → Nat → FOFormula := fun a b =>
  .and (foSingM a b) (.ex y₀ (.and (foMemS y₀ X) (foMemS b y₀)))

theorem unionR_congr (X y₀ : Nat) {a₁ a₂ b₁ b₂ : Nat} (h1 : a₁ ≠ y₀) (h2 : a₂ ≠ y₀) (h3 : b₁ ≠ y₀)
    (h4 : b₂ ≠ y₀) :
    ND CGB2Ax [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (unionR X y₀ a₁ b₁)
      (unionR X y₀ a₂ b₂)))) :=
  .impI (.impI (ND.andCongr (foSingM_congr ND.hyp1 ND.hyp0)
    (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _) (foMemS_congr ND.hyp0 (.eqRefl y₀))))))

theorem fam2_unionR (X y₀ K : Nat) (hX : X < K) (hy₀ : y₀ < K) : Fam2 (unionR X y₀) K :=
  ⟨fun a b v hv h1 h2 => by simp (disch := omega) [unionR, FOFormula.hasFree, hasFree_foSingM,
      hasFree_foMemS, natEq_false_of_ne],
   fun _ _ _ _ h1 h2 h3 h4 => unionR_congr X y₀ (by omega) (by omega) (by omega) (by omega)⟩

theorem uRc {Γ : List FOFormula} (X y₀ : Nat) {a₁ a₂ b₁ b₂ : Nat} (h1 : a₁ ≠ y₀) (h2 : a₂ ≠ y₀)
    (h3 : b₁ ≠ y₀) (h4 : b₂ ≠ y₀) (ha : ND CGB2Ax Γ (.eq a₁ a₂)) (hb : ND CGB2Ax Γ (.eq b₁ b₂)) :
    ND CGB2Ax Γ (.iff (unionR X y₀ a₁ b₁) (unionR X y₀ a₂ b₂)) :=
  .impE (.impE (ND.weakenNil (unionR_congr X y₀ h1 h2 h3 h4)) ha) hb

theorem kit_union (Γ : List FOFormula) (U X y z : Nat) (hUX : U ≠ X) (hyU : y ≠ U) (hyX : y ≠ X)
    (hzU : z ≠ U) (hzX : z ≠ X) (hzy : z ≠ y) :
    ND CGB2Ax Γ (.ex U (.all z (.iff (foMemS z U) (.ex y (.and (foMemS y X) (foMemS z y)))))) := by
  let B := max (max U X) (max y z) + 1
  let t := B
  let T := B + 1
  let y₀ := B + 2
  let K := B + 3
  let c := K
  let w := K + 1
  let yv := K + 2
  let ww := K + 3
  let v := K + 4
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_transHull (C := T) (x := X) (t := t) (by omega) (by omega)
    (by omega)) ?_
  refine ND.exE_free (by hfl) (by hfsx [sgenC1, sgenC2, unionR])
    (nd_sgen (unionR X y₀) K T c w yv (fam2_unionR X y₀ K (by omega) (by omega)) (by omega)
      (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  have hbody : ND CGB2Ax [.and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
      .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))]
      (.all z (.iff (foMemS z c) (.ex y (.and (foMemS y X) (foMemS z y))))) := by
    refine ND.allI_free (by hflx [sgenC1, sgenC2, unionR]) (ND.iffI (.impI ?_) (.impI ?_))
    · have h2 : ND CGB2Ax [foMemS z c,
        .and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
          .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))]
          (.imp (foMemS z c) (.ex w (.and (.mem w T) (unionR X y₀ w z)))) :=
        ND.allE_via_eq (x := yv) (y := z)
          (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl c))
            (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _)
              (uRc X y₀ (by omega) (by omega) (by omega) (by omega) (.eqRefl w) ND.hyp0)))))
          (by hfsx [unionR]) (ND.andER ND.hyp1)
      refine ND.exE_free (by hflx [sgenC1, sgenC2, unionR]) (by hfs) (.impE h2 ND.hyp0) ?_
      refine ND.exE_free (by hflx [sgenC1, sgenC2, unionR]) (by hfs)
        (ND.andER (ND.andER ND.hyp0)) ?_
      exact ND.exI_via_eq (x := y) (y := y₀)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl X)) (foMemS_congr (.eqRefl z) ND.hyp0)))
        (by hfs) ND.hyp0
    · refine ND.exE_free (by hflx [sgenC1, sgenC2, unionR]) (by hfs) ND.hyp0 ?_
      refine foMemS_elim (w := ww) (by hflx [sgenC1, sgenC2, unionR]) (by hfs) (by omega) (by omega)
        (ND.andER ND.hyp0) ?_
      refine foMemS_elim (w := v) (by hflx [sgenC1, sgenC2, unionR]) (by hfs) (by omega) (by omega)
        (ND.andEL ND.hyp1) ?_
      have hT : ND CGB2Ax [.and (foSingM v y) (.mem v X), .and (foSingM ww z) (.mem ww y),
          .and (foMemS y X) (foMemS z y), .ex y (.and (foMemS y X) (foMemS z y)),
          .and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
          .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))]
          (.all t (.imp (.mem t T) (foSubM t T))) :=
        ND.andER (ND.weaken1 ND.hyp4)
      have hXT : ND CGB2Ax [.and (foSingM v y) (.mem v X), .and (foSingM ww z) (.mem ww y),
          .and (foMemS y X) (foMemS z y), .ex y (.and (foMemS y X) (foMemS z y)),
          .and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
          .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))] (.mem X T) :=
        ND.andEL (ND.weaken1 ND.hyp4)
      have hvT := foSubM_elim (th_inst (by omega) hT hXT) (ND.andER ND.hyp0)
      have hyT := foSubM_elim (th_inst (by omega) hT hvT) (foSingM_mem_self (ND.andEL ND.hyp0))
      have hwwT := foSubM_elim (th_inst (by omega) hT hyT) (ND.andER ND.hyp1)
      have h1 : ND CGB2Ax [.and (foSingM v y) (.mem v X), .and (foSingM ww z) (.mem ww y),
          .and (foMemS y X) (foMemS z y), .ex y (.and (foMemS y X) (foMemS z y)),
          .and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
          .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))]
          (.imp (.mem ww T) (.imp (.ex yv (unionR X y₀ ww yv))
            (.ex yv (.and (foMemS yv c) (unionR X y₀ ww yv))))) :=
        ND.allE_via_eq (x := w) (y := ww)
          (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl T))
            (ND.impCongr (ND.exCongr_free (by hfl)
                (uRc X y₀ (by omega) (by omega) (by omega) (by omega) ND.hyp0 (.eqRefl yv)))
              (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _)
                (uRc X y₀ (by omega) (by omega) (by omega) (by omega) ND.hyp0 (.eqRefl yv)))))))
          (by hfsx [unionR]) (ND.andEL ND.hyp4)
      have hexR : ND CGB2Ax [.and (foSingM v y) (.mem v X), .and (foSingM ww z) (.mem ww y),
          .and (foMemS y X) (foMemS z y), .ex y (.and (foMemS y X) (foMemS z y)),
          .and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
          .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))] (.ex yv (unionR X y₀ ww yv)) :=
        ND.exI_via_eq (x := yv) (y := z)
          (.impI (uRc X y₀ (by omega) (by omega) (by omega) (by omega) (.eqRefl ww) ND.hyp0))
          (by hfsx [unionR])
          (ND.andI (ND.andEL ND.hyp1)
            (ND.exI_via_eq (x := y₀) (y := y)
              (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl X)) (foMemS_congr
                (.eqRefl z) ND.hyp0)))
              (by hfs) ND.hyp2))
      refine ND.exE_free (by hflx [sgenC1, sgenC2, unionR]) (by hfs) (.impE (.impE h1 hwwT) hexR) ?_
      have hzyv : ND CGB2Ax [.and (foMemS yv c) (unionR X y₀ ww yv), .and (foSingM v y) (.mem v X),
          .and (foSingM ww z) (.mem ww y),
          .and (foMemS y X) (foMemS z y), .ex y (.and (foMemS y X) (foMemS z y)),
          .and (sgenC1 (unionR X y₀) T c w yv) (sgenC2 (unionR X y₀) T c w yv),
          .and (.mem X T) (.all t (.imp (.mem t T) (foSubM t T)))] (.eq z yv) :=
        foSingM_eq_of_mem (ND.andEL (ND.andER ND.hyp0)) (foSingM_mem_self (ND.andEL ND.hyp2))
      exact .impE (ND.iffER (foMemS_congr hzyv (.eqRefl c))) (ND.andEL ND.hyp0)
  exact ND.exI_via_eq (x := U) (y := c)
    (.impI (ND.allCongr_free (by hfl) (ND.iffCongr (foMemS_congr (.eqRefl z) ND.hyp0)
      (ND.iffRefl _))))
    (by hfs) hbody

/-! ### `S`-collection -/

def collR (θ : Nat → Nat → FOFormula) (u₀ : Nat) : Nat → Nat → FOFormula := fun a b =>
  .ex u₀ (.and (foSingM a u₀) (θ u₀ b))

theorem cRc {θ : Nat → Nat → FOFormula} {K : Nat} (hθ : Fam2 θ K) (u₀ : Nat) (hu₀ : K ≤ u₀)
    {Γ : List FOFormula} {a₁ a₂ b₁ b₂ : Nat}
    (ha1 : a₁ ≠ u₀) (ha2 : a₂ ≠ u₀) (hb1 : b₁ ≠ u₀) (hb2 : b₂ ≠ u₀) (hb1K : K ≤ b₁) (hb2K : K ≤ b₂)
    (ha : ND CGB2Ax Γ (.eq a₁ a₂)) (hb : ND CGB2Ax Γ (.eq b₁ b₂)) :
    ND CGB2Ax Γ (.iff (collR θ u₀ a₁ b₁) (collR θ u₀ a₂ b₂)) := by
  have h :
    ND CGB2Ax [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (collR θ u₀ a₁ b₁)
    (collR θ u₀ a₂ b₂)))) :=
    .impI (.impI (ND.exCongr_free (by hfl) (ND.andCongr (foSingM_congr ND.hyp1 (.eqRefl u₀))
      (rcg hθ hu₀ hu₀ hb1K hb2K (.eqRefl u₀) ND.hyp0))))
  exact .impE (.impE (ND.weakenNil h) ha) hb

theorem fam2_collR {θ : Nat → Nat →
    FOFormula} {K : Nat} (hθ : Fam2 θ K) (u₀ K' : Nat) (hu₀ : K ≤ u₀)
    (hK' : u₀ < K') : Fam2 (collR θ u₀) K' :=
  ⟨fun a b v hv h1 h2 => by simp (disch := omega) [collR, FOFormula.hasFree, hasFree_foSingM,
      natEq_false_of_ne, hθ.free],
   fun _ _ _ _ h1 h2 h3 h4 =>
     .impI (.impI (cRc hθ u₀ hu₀ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ND.hyp1 ND.hyp0))⟩

set_option hygiene false in
/-- `hasFree` discharger for `kit_coll` (refers to local `hθ`). -/
local macro "hzc" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM, hasFree_foMemS,
    natEq_false_of_ne,
  natEq_self, sgenC1, sgenC2, collR, hθ.free])

theorem kit_coll (Γ : List FOFormula) (θ : Nat → Nat → FOFormula) (K Bv A u y : Nat) (hθ : Fam2 θ K)
    (hBK : K ≤ Bv) (huK : K ≤ u) (hyK : K ≤ y) (hBu : Bv ≠ u) (hBy : Bv ≠ y) (huy : u ≠ y)
    (hAB : A ≠ Bv) (hAu : A ≠ u) (hAy : A ≠ y) :
    ND CGB2Ax Γ (.imp (.all u (.imp (foMemS u A) (.ex y (θ u y))))
      (.ex Bv (.and (.all u (.imp (foMemS u A) (.ex y (.and (foMemS y Bv) (θ u y)))))
        (.all y (.imp (foMemS y Bv) (.ex u (.and (foMemS u A) (θ u y)))))))) := by
  let B := max (max K A) (max Bv (max u y)) + 1
  let u₀ := B
  let K' := B + 1
  let c := K'
  let w := K' + 1
  let yv := K' + 2
  let ww := K' + 3
  apply ND.weakenNil
  refine .impI ?_
  refine ND.exE_free (by hzc) (by hzc)
    (nd_sgen (collR θ u₀) K' A c w yv (fam2_collR hθ u₀ K' (by omega) (by omega)) (by omega)
      (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  have hC1 : ND CGB2Ax [.and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
      .all u (.imp (foMemS u A) (.ex y (θ u y)))]
      (.all u (.imp (foMemS u A) (.ex y (.and (foMemS y c) (θ u y))))) := by
    refine ND.allI_free (by hzc) (.impI ?_)
    refine foMemS_elim (w := ww) (by hzc) (by hzc) (by omega) (by omega) ND.hyp0 ?_
    have h1 : ND CGB2Ax [.and (foSingM ww u) (.mem ww A), foMemS u A,
        .and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
        .all u (.imp (foMemS u A) (.ex y (θ u y)))]
        (.imp (.mem ww A) (.imp (.ex yv (collR θ u₀ ww yv))
          (.ex yv (.and (foMemS yv c) (collR θ u₀ ww yv))))) :=
      ND.allE_via_eq (x := w) (y := ww)
        (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl A))
          (ND.impCongr (ND.exCongr_free (by hfl)
              (cRc hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
                ND.hyp0 (.eqRefl yv)))
            (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _)
              (cRc hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
                ND.hyp0 (.eqRefl yv)))))))
        (by hzc) (ND.andEL ND.hyp2)
    have hθex : ND CGB2Ax [.and (foSingM ww u) (.mem ww A), foMemS u A,
        .and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
        .all u (.imp (foMemS u A) (.ex y (θ u y)))] (.ex y (θ u y)) :=
      .impE (ND.allE_same_any ND.hyp3) ND.hyp1
    refine ND.exE_free (by hzc) (by hzc) hθex ?_
    have hexR : ND CGB2Ax [θ u y, .and (foSingM ww u) (.mem ww A), foMemS u A,
        .and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
        .all u (.imp (foMemS u A) (.ex y (θ u y)))] (.ex yv (collR θ u₀ ww yv)) :=
      ND.exI_via_eq (x := yv) (y := y)
        (.impI (cRc hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (.eqRefl ww) ND.hyp0))
        (by hzc)
        (ND.exI_via_eq (x := u₀) (y := u)
          (.impI (ND.andCongr (foSingM_congr (.eqRefl ww) ND.hyp0)
            (rcg hθ (by omega) (by omega) (by omega) (by omega) ND.hyp0 (.eqRefl y))))
          (by hzc) (ND.andI (ND.andEL ND.hyp1) ND.hyp0))
    refine ND.exE_free (by hzc) (by hzc) (.impE (.impE (ND.weaken1 h1) (ND.andER ND.hyp1)) hexR) ?_
    refine ND.exE_free (by hzc) (by hzc) (ND.andER ND.hyp0) ?_
    have hu₀u : ND CGB2Ax [.and (foSingM ww u₀) (θ u₀ yv), .and (foMemS yv c) (collR θ u₀ ww yv),
        θ u y, .and (foSingM ww u) (.mem ww A), foMemS u A,
        .and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
        .all u (.imp (foMemS u A) (.ex y (θ u y)))] (.eq u₀ u) :=
      foSingM_eq_of_mem (ND.andEL ND.hyp3) (foSingM_mem_self (ND.andEL ND.hyp0))
    have hθu :=
      ND.impE (ND.iffEL (rcg hθ (by omega) (by omega) (by omega) (by omega) hu₀u (.eqRefl yv)))
      (ND.andER ND.hyp0)
    exact ND.exI_via_eq (x := y) (y := yv)
      (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl c))
        (rcg hθ (by omega) (by omega) (by omega) (by omega) (.eqRefl u) ND.hyp0)))
      (by hzc) (ND.andI (ND.andEL ND.hyp1) hθu)
  have hC2 : ND CGB2Ax [.and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
      .all u (.imp (foMemS u A) (.ex y (θ u y)))]
      (.all y (.imp (foMemS y c) (.ex u (.and (foMemS u A) (θ u y))))) := by
    refine ND.allI_free (by hzc) (.impI ?_)
    have h2 : ND CGB2Ax [foMemS y c,
      .and (sgenC1 (collR θ u₀) A c w yv) (sgenC2 (collR θ u₀) A c w yv),
        .all u (.imp (foMemS u A) (.ex y (θ u y)))]
        (.imp (foMemS y c) (.ex w (.and (.mem w A) (collR θ u₀ w y)))) :=
      ND.allE_via_eq (x := yv) (y := y)
        (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl c))
          (ND.exCongr_free (by hfl) (ND.andCongr (ND.iffRefl _)
            (cRc hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (.eqRefl w) ND.hyp0)))))
        (by hzc) (ND.andER ND.hyp1)
    refine ND.exE_free (by hzc) (by hzc) (.impE h2 ND.hyp0) ?_
    refine ND.exE_free (by hzc) (by hzc) (ND.andER ND.hyp0) ?_
    exact ND.exI_via_eq (x := u) (y := u₀)
      (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl A))
        (rcg hθ (by omega) (by omega) (by omega) (by omega) ND.hyp0 (.eqRefl y))))
      (by hzc) (ND.andI (foMemS_intro (ND.andEL ND.hyp0) (ND.andEL ND.hyp1)) (ND.andER ND.hyp0))
  exact ND.exI_via_eq (x := Bv) (y := c)
    (.impI (ND.andCongr
      (ND.allCongr_free (by hfl) (ND.impCongr (ND.iffRefl _)
        (ND.exCongr_free (by hfl) (ND.andCongr (foMemS_congr (.eqRefl y) ND.hyp0) (ND.iffRefl _)))))
      (ND.allCongr_free (by hfl) (ND.impCongr (foMemS_congr (.eqRefl y) ND.hyp0) (ND.iffRefl _)))))
    (by hzc) (ND.andI hC1 hC2)

end SOps

end ConjectureMachines.Zf173.Logic
