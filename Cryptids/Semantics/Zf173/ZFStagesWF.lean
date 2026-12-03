/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesLeast

/-!
# `WF`-level theorems (`Cryptids.Semantics.Zf173.ZFStagesWF`)

Binder-base shift of cumulative hierarchies, union helpers, and `WFSet`
(a set of well-founded sets is well-founded).
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

variable {Ax : FOFormula → Prop}

/-! ## Hierarchies do not depend on the binder base -/

theorem hier_shift_core (B B' M h : Nat) (hh : B + 4 ≤ h) (hh' : B' + 4 ≤ h)
    (hM : B + 4 ≤ M) (hM' : B' + 4 ≤ M) (hhM : h < M) :
    ND ZFAx [] (.imp (fIsHier B h) (fIsHier B' h)) := by
  refine .impI (hier_intro ?_ ?_)
  · refine regOn_intro ?_
    refine allI_at M (.imp (.and (fSub (B' + 1) M h) (.ex (B' + 1) (.mem (B' + 1) M)))
      (minF B' M)) (.impI ?_)
    refine exE_at (M + 1) (.mem (M + 1) M) (ND.andER ND.hyp0) ?_
    refine exE_at (M + 2) (.and (.mem (M + 2) M)
        (.all (B + 2) (.imp (.mem (B + 2) M) (.not (.mem (B + 2) (M + 2))))))
      (hier_reg B h M (M + 1) (by nhyp) (fSub_shift (B' + 1) (B + 1) M h (ND.andEL (by nhyp)))
        (by nhyp)) ?_
    refine exI_at (M + 2) (.and (.mem (M + 2) M)
      (.all (B' + 2) (.imp (.mem (B' + 2) M) (.not (.mem (B' + 2) (M + 2))))))
      (ND.andI (ND.andEL (by nhyp)) ?_)
    refine allI_at (M + 3) (.imp (.mem (M + 3) M) (.not (.mem (M + 3) (M + 2)))) ?_
    exact allE_at (M + 3) _ (x := B + 2) (φ := .imp (.mem (B + 2) M) (.not (.mem (B + 2) (M + 2))))
      (ND.andER (by nhyp))
  · refine allI_at M (.imp (.mem M h) (.all (B' + 1) (.iff (.mem (B' + 1) M)
      (.ex (B' + 2) (.and (.mem (B' + 2) h) (.and (.mem (B' + 2) M)
        (fSub (B' + 3) (B' + 1) (B' + 2)))))))) (.impI ?_)
    refine allI_at (M + 1) (.iff (.mem (M + 1) M) (.ex (B' + 2) (.and (.mem (B' + 2) h)
      (.and (.mem (B' + 2) M) (fSub (B' + 3) (M + 1) (B' + 2)))))) (ND.iffI (.impI ?_) (.impI ?_))
    · refine exE_at (M + 2) (.and (.mem (M + 2) h) (.and (.mem (M + 2) M)
          (fSub (B + 3) (M + 1) (M + 2))))
        (hier_cumE B h M (M + 1) (by nhyp) (by nhyp) (by nhyp)) ?_
      exact exI_at (M + 2) (.and (.mem (M + 2) h) (.and (.mem (M + 2) M)
        (fSub (B' + 3) (M + 1) (M + 2))))
        (ND.andI (ND.andEL (by nhyp)) (ND.andI (ND.andEL (ND.andER (by nhyp)))
          (fSub_shift (B + 3) (B' + 3) (M + 1) (M + 2) (ND.andER (ND.andER (by nhyp))))))
    · refine exE_at (M + 2) (.and (.mem (M + 2) h) (.and (.mem (M + 2) M)
          (fSub (B' + 3) (M + 1) (M + 2)))) ND.hyp0 ?_
      exact hier_cumI B h M (M + 2) (M + 1) (by nhyp) (by nhyp) (ND.andEL (by nhyp))
        (ND.andEL (ND.andER (by nhyp)))
        (fSub_shift (B' + 3) (B + 3) (M + 1) (M + 2) (ND.andER (ND.andER (by nhyp))))

theorem hier_shift (B B' h : Nat) {Γ : List FOFormula} (d : ND ZFAx Γ (fIsHier B h))
    (hh : B + 4 ≤ h := by omega) (hh' : B' + 4 ≤ h := by omega) : ND ZFAx Γ (fIsHier B' h) :=
  app1 (hier_shift_core B B' (B + B' + h + 5) h hh hh' (by omega) (by omega) (by omega)) d

/-! ## Union helpers -/

theorem uni_iff (U a z y v : Nat) {Γ : List FOFormula}
    (D : ND Ax Γ (.all z (.iff (.mem z U) (.ex y (.and (.mem z y) (.mem y a))))))
    (hUz : U ≠ z := by omega) (haz : a ≠ z := by omega) (hyz : y ≠ z := by omega)
    (hvy : v ≠ y := by omega) :
    ND Ax Γ (.iff (.mem v U) (.ex y (.and (.mem v y) (.mem y a)))) :=
  allE_at v _ D

theorem uni_intro (U a z y v Y : Nat) {Γ : List FOFormula}
    (D : ND Ax Γ (.all z (.iff (.mem z U) (.ex y (.and (.mem z y) (.mem y a))))))
    (dv : ND Ax Γ (.mem v Y)) (dY : ND Ax Γ (.mem Y a))
    (hUz : U ≠ z := by omega) (haz : a ≠ z := by omega) (hyz : y ≠ z := by omega)
    (hvy : v ≠ y := by omega) (hay : a ≠ y := by omega) (_hYy : Y ≠ y := by omega) :
    ND Ax Γ (.mem v U) :=
  .impE (ND.iffER (uni_iff U a z y v D)) (exI_at Y (.and (.mem v Y) (.mem Y a)) (ND.andI dv dY))

/-! ## `WFSet` -/

/-- `a` is the least stage containing `p`. -/
abbrev lsMemF (K p a t : Nat) : FOFormula :=
  .and (fStg K a) (.and (.mem p a) (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (.mem p t))))))

theorem wfset_core (kB : BasicSetsKit) (K M c u : Nat) (hc : K + 5 ≤ c) (hu : u < K ∨ K + 5 ≤ u)
    (hcu : c ≠ u) (hM : K + 5 ≤ M) (hcM : c < M) (huM : u < M) :
    ND ZFAx [] (.imp (.all u (.imp (.mem u c) (fWF K u))) (fWF K c)) := by
  refine .impI ?_
  refine exE_self (ND.weakenNil (ls_coll_core kB K (M + 4) c M (M + 1) (M + 2) (M + 3)
    (.mem (M + 1) (M + 2)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [FOFormula.freshVar]; omega) (by fo_simp) (by fo_simp) (by fo_simp)
    (by fo_simp))) ?_
  refine exE_self (kB.union _ M (M + 4) (M + 5) (M + 6) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine exE_self (kB.sep _ (M + 4) (M + 7) (M + 8) (fStg K (M + 8)) (by omega) (by omega)
    (by omega) (by fo_simp) (by fo_simp)) ?_
  -- `X := {T ∈ ⋃ b : Stg T}` is a hierarchy
  refine ND.cut (φ := fIsHier (K + 1) (M + 7)) (uh kB K (M + 7) (M + 9) (M + 9) (M + 10) ?_ ?_) ?_
  · refine allI_self (.impI ?_)
    exact ND.andER (sep_in (M + 7) (M + 4) (M + 8) (M + 9) (fStg K (M + 8)) (fStg K (M + 9))
      (by nhyp) ND.hyp0)
  · refine allI_self (.impI (allI_self (.impI (.impI ?_))))
    refine exE_at (M + 11) (.and (.mem (M + 9) (M + 11)) (.mem (M + 11) M))
      (.impE (ND.iffEL (uni_iff (M + 4) M (M + 5) (M + 6) (M + 9) (by nhyp)))
        (ND.andEL (sep_in (M + 7) (M + 4) (M + 8) (M + 9) (fStg K (M + 8)) (fStg K (M + 9))
          (by nhyp) (by nhyp)))) ?_
    refine exE_at (M + 12) (.and (.mem (M + 12) c) (lsMemF K (M + 12) (M + 11) (M + 3)))
      (.impE (ND.iffEL (allE_at (M + 11) (.iff (.mem (M + 11) M) (.ex (M + 1) (.and (.mem (M + 1) c)
          (lsMemF K (M + 1) (M + 11) (M + 3)))))
        (x := M + 2) (φ := .iff (.mem (M + 2) M) (.ex (M + 1) (.and (.mem (M + 1) c)
          (lsAt K (.mem (M + 1) (M + 2)) (M + 2) (M + 3) (M + 2))))) (by nhyp)))
        (ND.andER (by nhyp))) ?_
    refine stg_elim K (M + 11) (M + 13) (ND.andEL (ND.andER (by nhyp))) ?_
    refine ND.cut (φ := .mem (M + 9) (M + 13)) (stg_dc kB K (M + 13) (M + 11) (M + 9)
      (ND.andEL (by nhyp)) (ND.andER (by nhyp))
      (ND.andER (sep_in (M + 7) (M + 4) (M + 8) (M + 9) (fStg K (M + 8)) (fStg K (M + 9))
        (by nhyp) (by nhyp))) (ND.andEL (by nhyp))) ?_
    refine ND.cut (φ := .mem (M + 10) (M + 13)) (stg_dc kB K (M + 13) (M + 9) (M + 10)
      (ND.andEL (by nhyp)) (by nhyp) (by nhyp) (by nhyp)) ?_
    refine ND.cut (φ := .mem (M + 10) (M + 11)) (hier_t1 kB (K + 1) (M + 13) (M + 11) (M + 9)
      (M + 10) (ND.andEL (by nhyp)) (ND.andER (by nhyp)) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)
      (by nhyp)) ?_
    exact sep_intro (M + 7) (M + 4) (M + 8) (M + 10) (fStg K (M + 8)) (fStg K (M + 10)) (by nhyp)
      (uni_intro (M + 4) M (M + 5) (M + 6) (M + 10) (M + 11) (by nhyp) (by nhyp)
        (ND.andER (by nhyp))) (by nhyp)
  · -- two successor steps
    refine exE_self (app1 (succ_exists_core kB K (M + 15) (M + 7) (M + 9) (M + 10) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) (by nhyp)) ?_
    refine exE_at (M + 11) (.and (.mem (M + 11) (M + 9)) (sigmaF K (M + 7) (M + 11)))
      (ND.andER (ND.andER ND.hyp0)) ?_
    refine exE_self (app1 (succ_exists_core kB K (M + 15) (M + 9) (M + 12) (M + 13) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) (ND.andEL (by nhyp))) ?_
    refine exE_at (M + 14) (.and (.mem (M + 14) (M + 12)) (sigmaF K (M + 9) (M + 14)))
      (ND.andER (ND.andER ND.hyp0)) ?_
    refine wf_intro K (M + 12) (M + 14) c (ND.andEL (by nhyp)) (ND.andEL (by nhyp)) ?_
    refine sig_I K (M + 9) (M + 14) c (M + 11) (ND.andER (by nhyp)) (ND.andEL (by nhyp)) ?_
    -- c ⊆ σ₁
    refine fSub_I_at (K + 4) c (M + 11) (M + 15) ?_
    refine wf_elim K (M + 15) (M + 16) (M + 17) (.impE (allE_at (M + 15)
      (.imp (.mem (M + 15) c) (fWF K (M + 15))) (x := u) (φ := .imp (.mem u c) (fWF K u))
      (by nhyp)) (by nhyp)) ?_
    refine exE_at (M + 18) (lsMemF K (M + 15) (M + 18) (M + 3))
      (ls_exists kB K (M + 2) (M + 3) (M + 17) (.mem (M + 15) (M + 2)) (.mem (M + 15) (M + 17))
        (stg_intro K (M + 16) (M + 17) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)))
        (ND.andER (by nhyp))) ?_
    refine stg_elim K (M + 18) (M + 19) (ND.andEL (by nhyp)) ?_
    refine exE_at (M + 20) (.and (.mem (M + 20) (M + 19)) (.and (.mem (M + 20) (M + 18))
        (fSub (K + 4) (M + 15) (M + 20))))
      (hier_cumE (K + 1) (M + 19) (M + 18) (M + 15) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
        (ND.andEL (ND.andER (by nhyp)))) ?_
    refine sig_I K (M + 7) (M + 11) (M + 15) (M + 20) (ND.andER (by nhyp)) ?_
      (ND.andER (ND.andER (by nhyp)))
    refine sep_intro (M + 7) (M + 4) (M + 8) (M + 20) (fStg K (M + 8)) (fStg K (M + 20))
      (by nhyp) (uni_intro (M + 4) M (M + 5) (M + 6) (M + 20) (M + 18) (by nhyp)
        (ND.andEL (ND.andER (by nhyp))) ?_)
      (stg_intro K (M + 19) (M + 20) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)))
    exact .impE (ND.iffER (allE_at (M + 18) (.iff (.mem (M + 18) M) (.ex (M + 1)
        (.and (.mem (M + 1) c) (lsMemF K (M + 1) (M + 18) (M + 3)))))
      (x := M + 2) (φ := .iff (.mem (M + 2) M) (.ex (M + 1) (.and (.mem (M + 1) c)
        (lsAt K (.mem (M + 1) (M + 2)) (M + 2) (M + 3) (M + 2))))) (by nhyp)))
      (exI_at (M + 15) (.and (.mem (M + 15) c) (lsMemF K (M + 15) (M + 18) (M + 3)))
        (ND.andI (by nhyp) (by nhyp)))

theorem wfset (kB : BasicSetsKit) (K c u : Nat) {Γ : List FOFormula}
    (d : ND ZFAx Γ (.all u (.imp (.mem u c) (fWF K u))))
    (hc : K + 5 ≤ c := by omega) (hu : u < K ∨ K + 5 ≤ u := by omega) (hcu : c ≠ u := by omega) :
    ND ZFAx Γ (fWF K c) :=
  app1 (wfset_core kB K (K + 5 + c + u) c u hc hu hcu (by omega) (by omega) (by omega)) d

end ZFStages

end ConjectureMachines.Semantics.Zf173
