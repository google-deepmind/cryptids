/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesWF

/-!
# Relativized Collection and minimal witnesses (`Cryptids.Semantics.Zf173.ZFStagesColl`)

Relativized Collection (Scott's trick) and minimal-rank witnesses over well-founded stages.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

variable {Ax : FOFormula → Prop}

/-! ## Relativized Collection (Scott's trick) -/

/-- `a` is a least stage containing a `ψ`-witness `w`. -/
abbrev lsWitF (K w : Nat) (ψ : FOFormula) (a t : Nat) : FOFormula :=
  .and (fStg K a) (.and (.ex w (.and (.mem w a) ψ))
    (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (.ex w (.and (.mem w t) ψ)))))))

theorem coll_core (kB : BasicSetsKit) (K X W p w : Nat) (ψ : FOFormula)
    (hX : X < K) (hW : W < K) (hp : p < K) (hw : w < K) (hψK : ψ.freshVar ≤ K)
    (hXW : X ≠ W) (hXp : X ≠ p) (hXw : X ≠ w) (hWp : W ≠ p) (hWw : W ≠ w) (hpw : p ≠ w)
    (hψW : ψ.usesVar W = false) (hψX : ψ.usesVar X = false) (hψp : ψ.hasBound p = false)
    (hψw : ψ.hasBound w = false) :
    ND ZFAx [] (.ex W (.and (fWF K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWF K w) ψ)) (.ex w (.and (.mem w W) ψ))))))) := by
  have v0 : ψ.usesVar (K + 5) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v1 : ψ.usesVar (K + 6) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v2 : ψ.usesVar (K + 7) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v3 : ψ.usesVar (K + 8) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v4 : ψ.usesVar (K + 9) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v5 : ψ.usesVar (K + 10) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v6 : ψ.usesVar (K + 11) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v7 : ψ.usesVar (K + 12) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v8 : ψ.usesVar (K + 13) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v9 : ψ.usesVar (K + 14) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v10 : ψ.usesVar (K + 15) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v11 : ψ.usesVar (K + 16) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v12 : ψ.usesVar (K + 17) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have c0 : ψ.hasBound (K + 5) = false := FOFormula.hasBound_eq_false_of_usesVar v0
  have c1 : ψ.hasBound (K + 6) = false := FOFormula.hasBound_eq_false_of_usesVar v1
  have c2 : ψ.hasBound (K + 7) = false := FOFormula.hasBound_eq_false_of_usesVar v2
  have c3 : ψ.hasBound (K + 8) = false := FOFormula.hasBound_eq_false_of_usesVar v3
  have c4 : ψ.hasBound (K + 9) = false := FOFormula.hasBound_eq_false_of_usesVar v4
  have c5 : ψ.hasBound (K + 10) = false := FOFormula.hasBound_eq_false_of_usesVar v5
  have c6 : ψ.hasBound (K + 11) = false := FOFormula.hasBound_eq_false_of_usesVar v6
  have c7 : ψ.hasBound (K + 12) = false := FOFormula.hasBound_eq_false_of_usesVar v7
  have c8 : ψ.hasBound (K + 13) = false := FOFormula.hasBound_eq_false_of_usesVar v8
  have c9 : ψ.hasBound (K + 14) = false := FOFormula.hasBound_eq_false_of_usesVar v9
  have c10 : ψ.hasBound (K + 15) = false := FOFormula.hasBound_eq_false_of_usesVar v10
  have c11 : ψ.hasBound (K + 16) = false := FOFormula.hasBound_eq_false_of_usesVar v11
  have c12 : ψ.hasBound (K + 17) = false := FOFormula.hasBound_eq_false_of_usesVar v12
  have cW : ψ.hasBound W = false := FOFormula.hasBound_eq_false_of_usesVar hψW
  have cX : ψ.hasBound X = false := FOFormula.hasBound_eq_false_of_usesVar hψX
  -- `b := {least stage with a ψ(p, ·)-witness : p ∈ X}` (`b = K+5`, `s = K+7`, `t = K+8`)
  refine exE_self (ND.weakenNil (ls_coll_core kB K (K + 9) X (K + 5) p (K + 7) (K + 8)
    (.ex w (.and (.mem w (K + 7)) ψ)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [FOFormula.freshVar]; omega) (by fo_simp) (by fo_simp) (by fo_simp)
    (by fo_simp))) ?_
  -- `W₀ := ⋃ b` (`K+9`)
  refine exE_self (kB.union _ (K + 5) (K + 9) (K + 10) (K + 11) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine exI_at (K + 9) (.and (fWF K (K + 9)) (.all p (.imp (.mem p X)
    (.imp (.ex w (.and (fWF K w) ψ)) (.ex w (.and (.mem w (K + 9)) ψ)))))) (ND.andI ?_ ?_)
  · -- `WF(W₀)`
    refine wfset kB K (K + 9) (K + 12) (allI_self (.impI ?_))
    refine exE_at (K + 13) (.and (.mem (K + 12) (K + 13)) (.mem (K + 13) (K + 5)))
      (.impE (ND.iffEL (uni_iff (K + 9) (K + 5) (K + 10) (K + 11) (K + 12) (by nhyp)))
        ND.hyp0) ?_
    refine exE_at (K + 14) (.and (.mem (K + 14) X)
        (lsWitF K w (ψ.subst p (K + 14)) (K + 13) (K + 8)))
      (.impE (ND.iffEL (allE_at (K + 13) (.iff (.mem (K + 13) (K + 5)) (.ex p (.and (.mem p X)
          (lsWitF K w ψ (K + 13) (K + 8)))))
        (x := K + 7) (φ := .iff (.mem (K + 7) (K + 5)) (.ex p (.and (.mem p X)
          (lsAt K (.ex w (.and (.mem w (K + 7)) ψ)) (K + 7) (K + 8) (K + 7))))) (by nhyp)))
        (ND.andER (by nhyp))) ?_
    refine stg_elim K (K + 13) (K + 15) (ND.andEL (ND.andER (by nhyp))) ?_
    exact wf_intro K (K + 15) (K + 13) (K + 12) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
      (ND.andEL (by nhyp))
  · -- the collection property, with eigenvariable `p₀ = K+12`
    refine allI_at (K + 12) (.imp (.mem (K + 12) X)
      (.imp (.ex w (.and (fWF K w) (ψ.subst p (K + 12))))
        (.ex w (.and (.mem w (K + 9)) (ψ.subst p (K + 12)))))) (.impI (.impI ?_))
    refine exE_at (K + 13) (.and (fWF K (K + 13)) ((ψ.subst p (K + 12)).subst w (K + 13)))
      ND.hyp0 ?_
    refine wf_elim K (K + 13) (K + 14) (K + 15) (ND.andEL ND.hyp0) ?_
    refine exE_at (K + 16) (lsWitF K w (ψ.subst p (K + 12)) (K + 16) (K + 8))
      (ls_exists kB K (K + 7) (K + 8) (K + 15) (.ex w (.and (.mem w (K + 7)) (ψ.subst p (K + 12))))
        (.ex w (.and (.mem w (K + 15)) (ψ.subst p (K + 12))))
        (stg_intro K (K + 14) (K + 15) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)))
        (exI_at (K + 13) (.and (.mem (K + 13) (K + 15)) ((ψ.subst p (K + 12)).subst w (K + 13)))
          (ND.andI (ND.andER (by nhyp)) (ND.andER (by nhyp))))) ?_
    refine exE_at (K + 17) (.and (.mem (K + 17) (K + 16)) ((ψ.subst p (K + 12)).subst w (K + 17)))
      (ND.andEL (ND.andER ND.hyp0)) ?_
    refine exI_at (K + 17) (.and (.mem (K + 17) (K + 9)) ((ψ.subst p (K + 12)).subst w (K + 17)))
      (ND.andI ?_ (ND.andER ND.hyp0))
    refine uni_intro (K + 9) (K + 5) (K + 10) (K + 11) (K + 17) (K + 16) (by nhyp)
      (ND.andEL ND.hyp0) ?_
    exact .impE (ND.iffER (allE_at (K + 16) (.iff (.mem (K + 16) (K + 5)) (.ex p (.and (.mem p X)
        (lsWitF K w ψ (K + 16) (K + 8)))))
      (x := K + 7) (φ := .iff (.mem (K + 7) (K + 5)) (.ex p (.and (.mem p X)
        (lsAt K (.ex w (.and (.mem w (K + 7)) ψ)) (K + 7) (K + 8) (K + 7))))) (by nhyp)))
      (exI_at (K + 12) (.and (.mem (K + 12) X) (lsWitF K w (ψ.subst p (K + 12)) (K + 16) (K + 8)))
        (ND.andI (by nhyp) (by nhyp)))

/-! ## Minimal witnesses -/

/-- `a` is a least stage containing a witness `v` of `ψ[w := v]`. -/
abbrev lsWit2F (K w v : Nat) (ψ : FOFormula) (a t : Nat) : FOFormula :=
  .and (fStg K a) (.and (.ex v (.and (.mem v a) (ψ.subst w v)))
    (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (.ex v (.and (.mem v t) (ψ.subst w v))))))))

theorem minwit_core (kB : BasicSetsKit) (K w v H S : Nat) (ψ : FOFormula)
    (hw : w < K) (hv : v < K) (hH : H < K) (hS : S < K) (hψK : ψ.freshVar ≤ K)
    (hwv : w ≠ v) (hwH : w ≠ H) (hwS : w ≠ S) (hvH : v ≠ H) (hvS : v ≠ S) (hHS : H ≠ S)
    (hψv : ψ.usesVar v = false) (hψH : ψ.usesVar H = false) (hψS : ψ.usesVar S = false)
    (hψw : ψ.hasBound w = false) :
    ND ZFAx [] (.imp (.ex w (.and (fWF K w) ψ))
      (.ex w (.and (fWF K w) (.and ψ
        (.all H (.imp (fIsHier K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S)))))))))) := by
  have v0 : ψ.usesVar (K + 5) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v1 : ψ.usesVar (K + 6) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v2 : ψ.usesVar (K + 7) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v3 : ψ.usesVar (K + 8) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v4 : ψ.usesVar (K + 9) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v5 : ψ.usesVar (K + 10) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v6 : ψ.usesVar (K + 11) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v7 : ψ.usesVar (K + 12) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have v8 : ψ.usesVar (K + 13) = false := FOFormula.usesVar_of_ge_freshVar ψ (by omega)
  have c0 : ψ.hasBound (K + 5) = false := FOFormula.hasBound_eq_false_of_usesVar v0
  have c1 : ψ.hasBound (K + 6) = false := FOFormula.hasBound_eq_false_of_usesVar v1
  have c2 : ψ.hasBound (K + 7) = false := FOFormula.hasBound_eq_false_of_usesVar v2
  have c3 : ψ.hasBound (K + 8) = false := FOFormula.hasBound_eq_false_of_usesVar v3
  have c4 : ψ.hasBound (K + 9) = false := FOFormula.hasBound_eq_false_of_usesVar v4
  have c5 : ψ.hasBound (K + 10) = false := FOFormula.hasBound_eq_false_of_usesVar v5
  have c6 : ψ.hasBound (K + 11) = false := FOFormula.hasBound_eq_false_of_usesVar v6
  have c7 : ψ.hasBound (K + 12) = false := FOFormula.hasBound_eq_false_of_usesVar v7
  have c8 : ψ.hasBound (K + 13) = false := FOFormula.hasBound_eq_false_of_usesVar v8
  have cv : ψ.hasBound v = false := FOFormula.hasBound_eq_false_of_usesVar hψv
  have cH : ψ.hasBound H = false := FOFormula.hasBound_eq_false_of_usesVar hψH
  have cS : ψ.hasBound S = false := FOFormula.hasBound_eq_false_of_usesVar hψS
  refine .impI ?_
  -- w₀ = K+5, h₀ = K+6, S₀ = K+9 (s = K+7, t = K+8 are binder names)
  refine exE_at (K + 5) (.and (fWF K (K + 5)) (ψ.subst w (K + 5))) ND.hyp0 ?_
  refine wf_elim K (K + 5) (K + 6) (K + 9) (ND.andEL ND.hyp0) ?_
  refine exE_at (K + 10) (lsWit2F K w v ψ (K + 10) (K + 8))
    (ls_exists kB K (K + 7) (K + 8) (K + 9) (.ex v (.and (.mem v (K + 7)) (ψ.subst w v)))
      (.ex v (.and (.mem v (K + 9)) (ψ.subst w v)))
      (stg_intro K (K + 6) (K + 9) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)))
      (exI_at (K + 5) (.and (.mem (K + 5) (K + 9)) (ψ.subst w (K + 5)))
        (ND.andI (ND.andER (by nhyp)) (ND.andER (by nhyp))))) ?_
  refine exE_at (K + 11) (.and (.mem (K + 11) (K + 10)) (ψ.subst w (K + 11)))
    (ND.andEL (ND.andER ND.hyp0)) ?_
  refine exI_at (K + 11) (.and (fWF K (K + 11)) (.and (ψ.subst w (K + 11))
    (.all H (.imp (fIsHier K H) (.all S (.imp (.mem S H)
      (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem (K + 11) S))))))))
    (ND.andI ?_ (ND.andI (ND.andER ND.hyp0) ?_))
  · refine stg_elim K (K + 10) (K + 12) (ND.andEL (by nhyp)) ?_
    exact wf_intro K (K + 12) (K + 10) (K + 11) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
      (ND.andEL (by nhyp))
  · refine allI_at (K + 12) (.imp (fIsHier K (K + 12)) (.all S (.imp (.mem S (K + 12))
      (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem (K + 11) S))))) (.impI ?_)
    refine allI_at (K + 13) (.imp (.mem (K + 13) (K + 12))
      (.imp (.ex v (.and (.mem v (K + 13)) (ψ.subst w v))) (.mem (K + 11) (K + 13))))
      (.impI (.impI ?_))
    refine ND.cut (φ := fIsHier (K + 1) (K + 12)) (hier_shift K (K + 1) (K + 12) (by nhyp)) ?_
    refine ND.orE (stg_tri kB K (K + 10) (K + 13) (ND.andEL (by nhyp))
      (stg_intro K (K + 12) (K + 13) (by nhyp) (by nhyp))) ?_ (ND.orE ND.hyp0 ?_ ?_)
    · exact hier_t3 kB (K + 1) (K + 12) (K + 13) (K + 10) (K + 11) (by nhyp) (by nhyp) (by nhyp)
        (ND.andEL (by nhyp))
    · exact ND.eqMemRE (by nhyp) (ND.andEL (by nhyp))
    · refine ND.efqE (ND.notE (.impE (.impE (allE_at (K + 13) (.imp (fStg K (K + 13))
        (.imp (.mem (K + 13) (K + 10)) (.not (.ex v (.and (.mem v (K + 13)) (ψ.subst w v))))))
        (x := K + 8) (φ := .imp (fStg K (K + 8)) (.imp (.mem (K + 8) (K + 10))
          (.not (.ex v (.and (.mem v (K + 8)) (ψ.subst w v))))))
        (ND.andER (ND.andER (by nhyp))))
        (stg_intro K (K + 12) (K + 13) (by nhyp) (by nhyp))) (by nhyp)) (by nhyp))

end ZFStages

end ConjectureMachines.Semantics.Zf173
