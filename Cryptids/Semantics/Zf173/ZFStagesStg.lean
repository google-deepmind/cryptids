/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesTri

/-!
# Stage-level lemmas (`Cryptids.Semantics.Zf173.ZFStagesStg`)

Base `K` (hierarchies are `fIsHier (K + 1) _`), free arguments `≥ K + 5`.
`Stg(x)`, `WF(x)` intro/elim, trichotomy of stages, downward closure, every nonempty set of
stages has an `∈`-minimal element (`rs`), and down-closed sets of stages are hierarchies (`uh`).
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

variable {Ax : FOFormula → Prop}

theorem stg_intro (K H x : Nat) {Γ : List FOFormula}
    (dH : ND Ax Γ (fIsHier (K + 1) H)) (dx : ND Ax Γ (.mem x H))
    (hH : K + 5 ≤ H := by omega) (hx : K + 5 ≤ x := by omega) : ND Ax Γ (fStg K x) := by
  unfold fStg
  exact exI_at H (.and (fIsHier (K + 1) H) (.mem x H)) (ND.andI dH dx)

theorem stg_elim (K x h : Nat) {Γ : List FOFormula} {θ : FOFormula}
    (d : ND Ax Γ (fStg K x)) (k : ND Ax (.and (fIsHier (K + 1) h) (.mem x h) :: Γ) θ)
    (hfr : freshIn h Γ = true := by fo_simp) (hθ : θ.usesVar h = false := by fo_simp)
    (hx : K + 5 ≤ x := by omega) (hh : K + 5 ≤ h := by omega) (hxh : x ≠ h := by omega) :
    ND Ax Γ θ := by
  unfold fStg at d
  exact exE_at h _ d k (hfr := hfr) (hθ := hθ)

theorem wf_intro (K H S x : Nat) {Γ : List FOFormula}
    (dH : ND Ax Γ (fIsHier (K + 1) H)) (dS : ND Ax Γ (.mem S H)) (dx : ND Ax Γ (.mem x S))
    (hH : K + 5 ≤ H := by omega) (_hS : K + 5 ≤ S := by omega) (hx : K + 5 ≤ x := by omega) :
    ND Ax Γ (fWF K x) := by
  unfold fWF
  exact exI_at H (.and (fIsHier (K + 1) H) (.ex (K + 1) (.and (.mem (K + 1) H) (.mem x (K + 1)))))
    (ND.andI dH (exI_at S (.and (.mem S H) (.mem x S)) (ND.andI dS dx)))

theorem wf_elim (K x h S : Nat) {Γ : List FOFormula} {θ : FOFormula}
    (d : ND Ax Γ (fWF K x))
    (k : ND Ax (.and (.mem S h) (.mem x S) ::
      .and (fIsHier (K + 1) h) (.ex (K + 1) (.and (.mem (K + 1) h) (.mem x (K + 1)))) :: Γ) θ)
    (hfr : freshIn h Γ = true := by fo_simp) (hfrS : freshIn S Γ = true := by fo_simp)
    (hθ : θ.usesVar h = false := by fo_simp) (hθS : θ.usesVar S = false := by fo_simp)
    (hx : K + 5 ≤ x := by omega) (hh : K + 5 ≤ h := by omega) (hS : K + 5 ≤ S := by omega)
    (hxh : x ≠ h := by omega) (hxS : x ≠ S := by omega) (hhS : h ≠ S := by omega) :
    ND Ax Γ θ := by
  unfold fWF at d
  exact exE_at h _ d (exE_at S (.and (.mem S h) (.mem x S)) (ND.andER ND.hyp0) k
    (hfr := by fo_simp_with [hfrS]) (hθ := hθS)) (hfr := hfr) (hθ := hθ)

/-- `∀ z ∈ A, Stg(z)`. -/
abbrev allStgF (K A z : Nat) : FOFormula := .all z (.imp (.mem z A) (fStg K z))

/-- Down-closure: `∀ s ∈ X, ∀ t, Stg(t) → t ∈ s → t ∈ X`. -/
abbrev dcStgF (K X s t : Nat) : FOFormula :=
  .all s (.imp (.mem s X) (.all t (.imp (fStg K t) (.imp (.mem t s) (.mem t X)))))

/-- `RegOn` conclusion: some `m ∈ A` has no element in `A` (binders `B+1, B+2`). -/
abbrev minF (B A : Nat) : FOFormula :=
  .ex (B + 1) (.and (.mem (B + 1) A) (.all (B + 2) (.imp (.mem (B + 2) A) (.not (.mem (B + 2) (B +
    1))))))

theorem allStg_at (K A z y : Nat) {Γ : List FOFormula}
    (d : ND Ax Γ (allStgF K A z)) (dy : ND Ax Γ (.mem y A))
    (hz : K + 5 ≤ z := by omega) (hy : K + 5 ≤ y := by omega) (hzA : z ≠ A := by omega) :
    ND Ax Γ (fStg K y) :=
  .impE (allE_at y (.imp (.mem y A) (fStg K y)) d) dy

theorem dcStg_at (K X s t S T : Nat) {Γ : List FOFormula}
    (d : ND Ax Γ (dcStgF K X s t)) (dS : ND Ax Γ (.mem S X)) (dT : ND Ax Γ (fStg K T))
    (dTS : ND Ax Γ (.mem T S))
    (hs : K + 5 ≤ s := by omega) (ht : K + 5 ≤ t := by omega) (hS : K + 5 ≤ S := by omega)
    (hT : K + 5 ≤ T := by omega) (_hX : K + 5 ≤ X := by omega)
    (hst : s ≠ t := by omega) (hsX : s ≠ X := by omega) (htX : t ≠ X := by omega)
    (hSt : S ≠ t := by omega) :
    ND Ax Γ (.mem T X) :=
  .impE (.impE (allE_at T (.imp (fStg K T) (.imp (.mem T S) (.mem T X)))
    (.impE (allE_at S (.imp (.mem S X) (.all t (.imp (fStg K t) (.imp (.mem t S) (.mem t X)))))
      d) dS)) dT) dTS

/-! ## Trichotomy and downward closure for stages -/

theorem stg_tri_core (kB : BasicSetsKit) (K M S T : Nat) (hS : K + 5 ≤ S) (hT : K + 5 ≤ T)
    (hM : K + 5 ≤ M) (hSM : S < M) (hTM : T < M) :
    ND ZFAx [] (.imp (fStg K S) (.imp (fStg K T) (triF S T))) := by
  refine .impI (.impI ?_)
  refine stg_elim K S M (by nhyp) ?_
  refine stg_elim K T (M + 1) (by nhyp) ?_
  exact hier_tri kB (K + 1) M (M + 1) S T (ND.andEL (by nhyp)) (ND.andEL (by nhyp))
    (ND.andER (by nhyp)) (ND.andER (by nhyp))

theorem stg_tri (kB : BasicSetsKit) (K S T : Nat) {Γ : List FOFormula}
    (dS : ND ZFAx Γ (fStg K S)) (dT : ND ZFAx Γ (fStg K T))
    (hS : K + 5 ≤ S := by omega) (hT : K + 5 ≤ T := by omega) : ND ZFAx Γ (triF S T) :=
  app2 (stg_tri_core kB K (K + 5 + S + T) S T hS hT (by omega) (by omega) (by omega)) dS dT

theorem stg_dc_core (kB : BasicSetsKit) (K M H S T : Nat) (hH : K + 5 ≤ H) (hS : K + 5 ≤ S)
    (hT : K + 5 ≤ T) (hM : K + 5 ≤ M) (hHM : H < M) (hSM : S < M) (hTM : T < M) :
    ND ZFAx [] (.imp (fIsHier (K + 1) H) (.imp (.mem S H) (.imp (fStg K T) (.imp (.mem T S)
      (.mem T H))))) := by
  refine .impI (.impI (.impI (.impI ?_)))
  refine stg_elim K T M (by nhyp) ?_
  exact hier_dc kB (K + 1) H M S T (by nhyp) (ND.andEL (by nhyp)) (by nhyp) (ND.andER (by nhyp))
    (by nhyp)

theorem stg_dc (kB : BasicSetsKit) (K H S T : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier (K + 1) H)) (dS : ND ZFAx Γ (.mem S H)) (dT : ND ZFAx Γ (fStg K T))
    (dTS : ND ZFAx Γ (.mem T S))
    (hH : K + 5 ≤ H := by omega) (hS : K + 5 ≤ S := by omega) (hT : K + 5 ≤ T := by omega) :
    ND ZFAx Γ (.mem T H) :=
  app4 (stg_dc_core kB K (K + 5 + H + S + T) H S T hH hS hT (by omega) (by omega) (by omega)
    (by omega)) dH dS dT dTS

/-! ## Every nonempty set of stages has an `∈`-minimal element -/

theorem rs_core (kB : BasicSetsKit) (K M A a z : Nat) (hA : K + 5 ≤ A) (ha : K + 5 ≤ a)
    (hz : K + 5 ≤ z) (hM : K + 5 ≤ M) (hAM : A < M) (haM : a < M) (hzM : z < M) (hzA : z ≠ A) :
    ND ZFAx [] (.imp (allStgF K A z) (.imp (.mem a A) (minF (K + 1) A))) := by
  refine .impI (.impI ?_)
  refine ND.cut (φ := fStg K a) (allStg_at K A z a (by nhyp) (by nhyp)) ?_
  refine stg_elim K a M (by nhyp) ?_
  refine exE_self (kB.sep _ A (M + 1) (M + 2) (.or (.mem (M + 2) a) (.eq (M + 2) a))
    (by omega) (by omega) (by omega) (by fo_simp) (by fo_simp)) ?_
  refine ND.cut (φ := fSub (K + 2) (M + 1) M) (fSub_I_at (K + 2) (M + 1) M (M + 3) ?_) ?_
  · refine ND.cut (φ := .and (.mem (M + 3) A) (.or (.mem (M + 3) a) (.eq (M + 3) a)))
      (sep_in (M + 1) A (M + 2) (M + 3) (.or (.mem (M + 2) a) (.eq (M + 2) a))
        (.or (.mem (M + 3) a) (.eq (M + 3) a)) (by nhyp) (by nhyp)) ?_
    refine ND.orE (ND.andER (by nhyp)) ?_ ?_
    · exact stg_dc kB K M a (M + 3) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
        (allStg_at K A z (M + 3) (by nhyp) (ND.andEL (by nhyp))) (by nhyp)
    · exact ND.eqMemLE (ND.eqSymm (by nhyp)) (ND.andER (by nhyp))
  · refine ND.cut (φ := .mem a (M + 1)) (sep_intro (M + 1) A (M + 2) a
      (.or (.mem (M + 2) a) (.eq (M + 2) a)) (.or (.mem a a) (.eq a a)) (by nhyp) (by nhyp)
      (ND.orIR (ND.eqRefl a))) ?_
    refine exE_at (M + 4) (.and (.mem (M + 4) (M + 1))
        (.all (K + 3) (.imp (.mem (K + 3) (M + 1)) (.not (.mem (K + 3) (M + 4))))))
      (hier_reg (K + 1) M (M + 1) a (ND.andEL (by nhyp)) (by nhyp) (by nhyp)) ?_
    refine ND.cut (φ := .and (.mem (M + 4) A) (.or (.mem (M + 4) a) (.eq (M + 4) a)))
      (sep_in (M + 1) A (M + 2) (M + 4) (.or (.mem (M + 2) a) (.eq (M + 2) a))
        (.or (.mem (M + 4) a) (.eq (M + 4) a)) (by nhyp) (ND.andEL (by nhyp))) ?_
    refine exI_at (M + 4) (.and (.mem (M + 4) A)
      (.all (K + 3) (.imp (.mem (K + 3) A) (.not (.mem (K + 3) (M + 4))))))
      (ND.andI (ND.andEL (by nhyp)) ?_)
    refine allI_at (M + 5) (.imp (.mem (M + 5) A) (.not (.mem (M + 5) (M + 4)))) (.impI (.impI ?_))
    refine ND.cut (φ := .mem (M + 5) a) (ND.orE (ND.andER (by nhyp)) ?_ ?_) ?_
    · exact hier_t1 kB (K + 1) M a (M + 4) (M + 5) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
        (fSub_E (K + 2) (M + 1) M (M + 4) (by nhyp) (ND.andEL (by nhyp))) (by nhyp)
        (stg_dc kB K M (M + 4) (M + 5) (ND.andEL (by nhyp))
          (fSub_E (K + 2) (M + 1) M (M + 4) (by nhyp) (ND.andEL (by nhyp)))
          (allStg_at K A z (M + 5) (by nhyp) (by nhyp)) (by nhyp)) (by nhyp)
    · exact ND.eqMemRE (by nhyp) (by nhyp)
    · refine ND.notE (.impE (allE_at (M + 5) (.imp (.mem (M + 5) (M + 1)) (.not (.mem (M + 5) (M +
        4))))
        (x := K + 3) (φ := .imp (.mem (K + 3) (M + 1)) (.not (.mem (K + 3) (M + 4))))
        (ND.andER (by nhyp))) ?_) (by nhyp)
      exact sep_intro (M + 1) A (M + 2) (M + 5) (.or (.mem (M + 2) a) (.eq (M + 2) a))
        (.or (.mem (M + 5) a) (.eq (M + 5) a)) (by nhyp) (by nhyp) (ND.orIL (by nhyp))

theorem rs (kB : BasicSetsKit) (K A a z : Nat) {Γ : List FOFormula}
    (dA : ND ZFAx Γ (allStgF K A z)) (da : ND ZFAx Γ (.mem a A))
    (hA : K + 5 ≤ A := by omega) (ha : K + 5 ≤ a := by omega) (hz : K + 5 ≤ z := by omega)
    (hzA : z ≠ A := by omega) : ND ZFAx Γ (minF (K + 1) A) :=
  app2 (rs_core kB K (K + 5 + A + a + z) A a z hA ha hz (by omega) (by omega) (by omega)
    (by omega) hzA) dA da

/-! ## A down-closed set of stages is a hierarchy -/

theorem uh_core (kB : BasicSetsKit) (K M X z s t : Nat) (hX : K + 5 ≤ X) (hz : K + 5 ≤ z)
    (hs : K + 5 ≤ s) (ht : K + 5 ≤ t) (hM : K + 5 ≤ M) (hXM : X < M) (hzM : z < M)
    (hsM : s < M) (htM : t < M) (hzX : z ≠ X) (hsX : s ≠ X) (htX : t ≠ X) (hst : s ≠ t) :
    ND ZFAx [] (.imp (allStgF K X z) (.imp (dcStgF K X s t) (fIsHier (K + 1) X))) := by
  refine .impI (.impI ?_)
  unfold fIsHier
  refine ND.andI ?_ ?_
  · unfold fRegOn
    refine allI_at M (.imp (.and (fSub (K + 2) M X) (.ex (K + 2) (.mem (K + 2) M)))
      (minF (K + 1) M)) (.impI ?_)
    refine exE_at (M + 1) (.mem (M + 1) M) (ND.andER ND.hyp0) ?_
    refine rs kB K M (M + 1) (M + 2) ?_ (by nhyp)
    refine allI_self (.impI ?_)
    exact allStg_at K X z (M + 2) (by nhyp) (fSub_E (K + 2) M X (M + 2) (ND.andEL (by nhyp))
      (by nhyp))
  · refine allI_at M (.imp (.mem M X) (.all (K + 2) (.iff (.mem (K + 2) M)
      (.ex (K + 3) (.and (.mem (K + 3) X) (.and (.mem (K + 3) M) (fSub (K + 4) (K + 2) (K +
        3))))))))
      (.impI ?_)
    refine allI_at (M + 1) (.iff (.mem (M + 1) M)
      (.ex (K + 3) (.and (.mem (K + 3) X) (.and (.mem (K + 3) M) (fSub (K + 4) (M + 1) (K + 3))))))
      ?_
    refine stg_elim K M (M + 2) (allStg_at K X z M (by nhyp) (by nhyp)) ?_
    refine ND.iffI (.impI ?_) (.impI ?_)
    · refine exE_at (M + 3) (.and (.mem (M + 3) (M + 2)) (.and (.mem (M + 3) M)
          (fSub (K + 4) (M + 1) (M + 3))))
        (hier_cumE (K + 1) (M + 2) M (M + 1) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
          (by nhyp)) ?_
      refine exI_at (M + 3) (.and (.mem (M + 3) X) (.and (.mem (M + 3) M)
        (fSub (K + 4) (M + 1) (M + 3)))) (ND.andI ?_ (ND.andER (by nhyp)))
      exact dcStg_at K X s t M (M + 3) (by nhyp) (by nhyp)
        (stg_intro K (M + 2) (M + 3) (ND.andEL (by nhyp)) (ND.andEL (by nhyp)))
        (ND.andEL (ND.andER (by nhyp)))
    · refine exE_at (M + 3) (.and (.mem (M + 3) X) (.and (.mem (M + 3) M)
          (fSub (K + 4) (M + 1) (M + 3)))) ND.hyp0 ?_
      exact hier_cumI (K + 1) (M + 2) M (M + 3) (M + 1) (ND.andEL (by nhyp))
        (ND.andER (by nhyp))
        (stg_dc kB K (M + 2) M (M + 3) (ND.andEL (by nhyp)) (ND.andER (by nhyp))
          (allStg_at K X z (M + 3) (by nhyp) (ND.andEL (by nhyp)))
          (ND.andEL (ND.andER (by nhyp))))
        (ND.andEL (ND.andER (by nhyp))) (ND.andER (ND.andER (by nhyp)))

theorem uh (kB : BasicSetsKit) (K X z s t : Nat) {Γ : List FOFormula}
    (dA : ND ZFAx Γ (allStgF K X z)) (dD : ND ZFAx Γ (dcStgF K X s t))
    (hX : K + 5 ≤ X := by omega) (hz : K + 5 ≤ z := by omega) (hs : K + 5 ≤ s := by omega)
    (ht : K + 5 ≤ t := by omega) (hzX : z ≠ X := by omega) (hsX : s ≠ X := by omega)
    (htX : t ≠ X := by omega) (hst : s ≠ t := by omega) : ND ZFAx Γ (fIsHier (K + 1) X) :=
  app2 (uh_core kB K (K + 5 + X + z + s + t) X z s t hX hz hs ht (by omega) (by omega)
    (by omega) (by omega) (by omega) hzX hsX htX hst) dA dD

end ZFStages

end ConjectureMachines.Semantics.Zf173
