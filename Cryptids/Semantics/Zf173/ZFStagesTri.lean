/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesHier

/-!
# Cross-hierarchy trichotomy and downward closure (`Cryptids.Semantics.Zf173.ZFStagesTri`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

/-- `∀ t ∈ G, tri(s, t)`. -/
abbrev allTriF (G s t : Nat) : FOFormula := .all t (.imp (.mem t G) (triF s t))

theorem hier_tri_core (kB : BasicSetsKit) (B M H G : Nat) (hH : B + 4 ≤ H) (hG : B + 4 ≤ G)
    (hM : B + 4 ≤ M) (hHM : H < M) (hGM : G < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.imp (fIsHier B G)
      (.all M (.imp (.mem M H) (allTriF G M (M + 1)))))) := by
  refine .impI (.impI (ND.byContra ?_))
  refine exE_at (M + 2) (.not (.imp (.mem (M + 2) H) (allTriF G (M + 2) (M + 1))))
    (notAll_ex (by nhyp)) ?_
  refine exE_self (kB.sep _ H (M + 3) (M + 4) (.not (allTriF G (M + 4) (M + 1)))
    (by omega) (by omega) (by omega) (by fo_simp) (by fo_simp)) ?_
  refine ND.cut (φ := .mem (M + 2) (M + 3)) (sep_intro (M + 3) H (M + 4) (M + 2)
    (.not (allTriF G (M + 4) (M + 1))) (.not (allTriF G (M + 2) (M + 1)))
    (by nhyp) (notImp_L (by nhyp)) (notImp_R (by nhyp))) ?_
  refine ND.cut (φ := fSub (B + 1) (M + 3) H) (sep_sub (B + 1) (M + 3) H (M + 4) (M + 5)
    (.not (allTriF G (M + 4) (M + 1))) (by nhyp)) ?_
  refine exE_at (M + 6) (.and (.mem (M + 6) (M + 3))
      (.all (B + 2) (.imp (.mem (B + 2) (M + 3)) (.not (.mem (B + 2) (M + 6))))))
    (hier_reg B H (M + 3) (M + 2) (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .and (.mem (M + 6) H) (.not (allTriF G (M + 6) (M + 1))))
    (sep_in (M + 3) H (M + 4) (M + 6) (.not (allTriF G (M + 4) (M + 1)))
      (.not (allTriF G (M + 6) (M + 1))) (by nhyp) (ND.andEL (by nhyp))) ?_
  refine exE_at (M + 7) (.not (.imp (.mem (M + 7) G) (triF (M + 6) (M + 7))))
    (notAll_ex (ND.andER (by nhyp))) ?_
  refine exE_self (kB.sep _ G (M + 8) (M + 9) (.not (triF (M + 6) (M + 9)))
    (by omega) (by omega) (by omega) (by fo_simp) (by fo_simp)) ?_
  refine ND.cut (φ := .mem (M + 7) (M + 8)) (sep_intro (M + 8) G (M + 9) (M + 7)
    (.not (triF (M + 6) (M + 9))) (.not (triF (M + 6) (M + 7)))
    (by nhyp) (notImp_L (by nhyp)) (notImp_R (by nhyp))) ?_
  refine ND.cut (φ := fSub (B + 1) (M + 8) G) (sep_sub (B + 1) (M + 8) G (M + 9) (M + 10)
    (.not (triF (M + 6) (M + 9))) (by nhyp)) ?_
  refine exE_at (M + 11) (.and (.mem (M + 11) (M + 8))
      (.all (B + 2) (.imp (.mem (B + 2) (M + 8)) (.not (.mem (B + 2) (M + 11))))))
    (hier_reg B G (M + 8) (M + 7) (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .and (.mem (M + 11) G) (.not (triF (M + 6) (M + 11))))
    (sep_in (M + 8) G (M + 9) (M + 11) (.not (triF (M + 6) (M + 9)))
      (.not (triF (M + 6) (M + 11))) (by nhyp) (ND.andEL (by nhyp))) ?_
  -- n1 : ¬ S₀ ∈ S₀', n2 : ¬ S₀ = S₀', n3 : ¬ S₀' ∈ S₀
  refine ND.cut (φ := .not (.mem (M + 6) (M + 11))) (notImp_L (ND.andER (by nhyp))) ?_
  refine ND.cut (φ := .not (.eq (M + 6) (M + 11)))
    (notImp_L (notImp_R (ND.andER (by nhyp)))) ?_
  refine ND.cut (φ := .not (.mem (M + 11) (M + 6)))
    (notImp_R (notImp_R (ND.andER (by nhyp)))) ?_
  refine ND.notE (φ := .eq (M + 6) (M + 11)) (by nhyp) ?_
  refine .impE (kB.ext _ (M + 6) (M + 11) (M + 12) (by omega) (by omega)) ?_
  refine allI_self (ND.iffI (.impI ?_) (.impI ?_))
  · -- z ∈ S₀ → z ∈ S₀'
    refine exE_at (M + 13) (.and (.mem (M + 13) H) (.and (.mem (M + 13) (M + 6))
        (fSub (B + 3) (M + 12) (M + 13))))
      (hier_cumE B H (M + 6) (M + 12) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)) ?_
    refine ND.cut (φ := allTriF G (M + 13) (M + 1)) (ND.byContra ?_) ?_
    · refine ND.notE (.impE (allE_at (M + 13)
          (.imp (.mem (M + 13) (M + 3)) (.not (.mem (M + 13) (M + 6))))
          (x := B + 2) (φ := .imp (.mem (B + 2) (M + 3)) (.not (.mem (B + 2) (M + 6))))
          (ND.andER (by nhyp))) ?_) (ND.andEL (ND.andER (by nhyp)))
      exact sep_intro (M + 3) H (M + 4) (M + 13) (.not (allTriF G (M + 4) (M + 1)))
        (.not (allTriF G (M + 13) (M + 1))) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)
    · refine ND.orE (.impE (allE_at (M + 11) (.imp (.mem (M + 11) G) (triF (M + 13) (M + 11)))
          (x := M + 1) (φ := .imp (.mem (M + 1) G) (triF (M + 13) (M + 1))) (by nhyp))
          (ND.andEL (by nhyp))) ?_ (ND.orE (by nhyp) ?_ ?_)
      · exact hier_t4 B G (M + 11) (M + 13) (M + 12) (B + 3) (by nhyp) (ND.andEL (by nhyp))
          (by nhyp) (ND.andER (ND.andER (by nhyp)))
      · exact ND.absurd (ND.eqMemLE (by nhyp) (ND.andEL (ND.andER (by nhyp)))) (by nhyp)
      · exact ND.absurd (hier_t3 kB B H (M + 6) (M + 13) (M + 11) (by nhyp)
          (ND.andEL (by nhyp)) (ND.andEL (ND.andER (by nhyp))) (by nhyp)) (by nhyp)
  · -- z ∈ S₀' → z ∈ S₀
    refine exE_at (M + 13) (.and (.mem (M + 13) G) (.and (.mem (M + 13) (M + 11))
        (fSub (B + 3) (M + 12) (M + 13))))
      (hier_cumE B G (M + 11) (M + 12) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)) ?_
    refine ND.cut (φ := triF (M + 6) (M + 13)) (ND.byContra ?_) ?_
    · refine ND.notE (.impE (allE_at (M + 13)
          (.imp (.mem (M + 13) (M + 8)) (.not (.mem (M + 13) (M + 11))))
          (x := B + 2) (φ := .imp (.mem (B + 2) (M + 8)) (.not (.mem (B + 2) (M + 11))))
          (ND.andER (by nhyp))) ?_) (ND.andEL (ND.andER (by nhyp)))
      exact sep_intro (M + 8) G (M + 9) (M + 13) (.not (triF (M + 6) (M + 9)))
        (.not (triF (M + 6) (M + 13))) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)
    · refine ND.orE (by nhyp) ?_ (ND.orE (by nhyp) ?_ ?_)
      · exact ND.absurd (hier_t3 kB B G (M + 11) (M + 13) (M + 6) (by nhyp)
          (ND.andEL (by nhyp)) (ND.andEL (ND.andER (by nhyp))) (by nhyp)) (by nhyp)
      · exact ND.absurd (ND.eqMemLE (ND.eqSymm (by nhyp)) (ND.andEL (ND.andER (by nhyp))))
          (by nhyp)
      · exact hier_t4 B H (M + 6) (M + 13) (M + 12) (B + 3) (by nhyp) (ND.andEL (by nhyp))
          (by nhyp) (ND.andER (ND.andER (by nhyp)))

theorem hier_tri (kB : BasicSetsKit) (B H G S T : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier B H)) (dG : ND ZFAx Γ (fIsHier B G))
    (dS : ND ZFAx Γ (.mem S H)) (dT : ND ZFAx Γ (.mem T G))
    (hH : B + 4 ≤ H := by omega) (hG : B + 4 ≤ G := by omega) (hS : B + 4 ≤ S := by omega)
    (hT : B + 4 ≤ T := by omega) :
    ND ZFAx Γ (triF S T) := by
  have hc := app2 (hier_tri_core kB B (B + 4 + H + G + S + T) H G hH hG (by omega) (by omega)
    (by omega)) dH dG
  have h1 := allE_at S (.imp (.mem S H) (allTriF G S (B + 4 + H + G + S + T + 1))) hc
  exact .impE (allE_at T (.imp (.mem T G) (triF S T)) (.impE h1 dS)) dT

/-- `∀ t ∈ G, t ∈ s → t ∈ H`. -/
abbrev dcF (H G s t : Nat) : FOFormula := .all t (.imp (.mem t G) (.imp (.mem t s) (.mem t H)))

theorem hier_dc_core (kB : BasicSetsKit) (B M H G : Nat) (hH : B + 4 ≤ H) (hG : B + 4 ≤ G)
    (hM : B + 4 ≤ M) (hHM : H < M) (hGM : G < M) :
    ND ZFAx [] (.imp (fIsHier B H) (.imp (fIsHier B G)
      (.all M (.imp (.mem M H) (dcF H G M (M + 1)))))) := by
  refine .impI (.impI (ND.byContra ?_))
  refine exE_at (M + 2) (.not (.imp (.mem (M + 2) H) (dcF H G (M + 2) (M + 1))))
    (notAll_ex (by nhyp)) ?_
  refine exE_self (kB.sep _ H (M + 3) (M + 4) (.not (dcF H G (M + 4) (M + 1)))
    (by omega) (by omega) (by omega) (by fo_simp) (by fo_simp)) ?_
  refine ND.cut (φ := .mem (M + 2) (M + 3)) (sep_intro (M + 3) H (M + 4) (M + 2)
    (.not (dcF H G (M + 4) (M + 1))) (.not (dcF H G (M + 2) (M + 1)))
    (by nhyp) (notImp_L (by nhyp)) (notImp_R (by nhyp))) ?_
  refine ND.cut (φ := fSub (B + 1) (M + 3) H) (sep_sub (B + 1) (M + 3) H (M + 4) (M + 5)
    (.not (dcF H G (M + 4) (M + 1))) (by nhyp)) ?_
  refine exE_at (M + 6) (.and (.mem (M + 6) (M + 3))
      (.all (B + 2) (.imp (.mem (B + 2) (M + 3)) (.not (.mem (B + 2) (M + 6))))))
    (hier_reg B H (M + 3) (M + 2) (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .and (.mem (M + 6) H) (.not (dcF H G (M + 6) (M + 1))))
    (sep_in (M + 3) H (M + 4) (M + 6) (.not (dcF H G (M + 4) (M + 1)))
      (.not (dcF H G (M + 6) (M + 1))) (by nhyp) (ND.andEL (by nhyp))) ?_
  refine exE_at (M + 7) (.not (.imp (.mem (M + 7) G) (.imp (.mem (M + 7) (M + 6))
      (.mem (M + 7) H))))
    (notAll_ex (ND.andER (by nhyp))) ?_
  refine ND.cut (φ := .not (.mem (M + 7) H)) (notImp_R (notImp_R (by nhyp))) ?_
  refine exE_at (M + 8) (.and (.mem (M + 8) H) (.and (.mem (M + 8) (M + 6))
      (fSub (B + 3) (M + 7) (M + 8))))
    (hier_cumE B H (M + 6) (M + 7) (by nhyp) (ND.andEL (by nhyp))
      (notImp_L (notImp_R (by nhyp)))) ?_
  refine ND.orE (hier_tri kB B G H (M + 7) (M + 8) (by nhyp) (by nhyp)
    (notImp_L (by nhyp)) (ND.andEL (by nhyp))) ?_ (ND.orE (by nhyp) ?_ ?_)
  · refine ND.cut (φ := dcF H G (M + 8) (M + 1)) (ND.byContra ?_) ?_
    · refine ND.notE (.impE (allE_at (M + 8)
          (.imp (.mem (M + 8) (M + 3)) (.not (.mem (M + 8) (M + 6))))
          (x := B + 2) (φ := .imp (.mem (B + 2) (M + 3)) (.not (.mem (B + 2) (M + 6))))
          (ND.andER (by nhyp))) ?_) (ND.andEL (ND.andER (by nhyp)))
      exact sep_intro (M + 3) H (M + 4) (M + 8) (.not (dcF H G (M + 4) (M + 1)))
        (.not (dcF H G (M + 8) (M + 1))) (by nhyp) (ND.andEL (by nhyp)) (by nhyp)
    · refine ND.notE (φ := .mem (M + 7) H) (by nhyp) ?_
      exact .impE (.impE (allE_at (M + 7) (.imp (.mem (M + 7) G) (.imp (.mem (M + 7) (M + 8))
          (.mem (M + 7) H))) (x := M + 1)
          (φ := .imp (.mem (M + 1) G) (.imp (.mem (M + 1) (M + 8)) (.mem (M + 1) H)))
          (by nhyp)) (notImp_L (by nhyp))) (by nhyp)
  · exact ND.absurd (ND.eqMemLE (ND.eqSymm (by nhyp)) (ND.andEL (by nhyp))) (by nhyp)
  · exact ND.efqE (wns kB B H (M + 6) (M + 8) (by nhyp) (ND.andEL (by nhyp))
      (ND.andEL (ND.andER (by nhyp)))
      (fSub_E (B + 3) (M + 7) (M + 8) (M + 8) (ND.andER (ND.andER (by nhyp))) (by nhyp)))

theorem hier_dc (kB : BasicSetsKit) (B H G S T : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier B H)) (dG : ND ZFAx Γ (fIsHier B G))
    (dS : ND ZFAx Γ (.mem S H)) (dT : ND ZFAx Γ (.mem T G)) (dTS : ND ZFAx Γ (.mem T S))
    (hH : B + 4 ≤ H := by omega) (hG : B + 4 ≤ G := by omega) (hS : B + 4 ≤ S := by omega)
    (hT : B + 4 ≤ T := by omega) :
    ND ZFAx Γ (.mem T H) := by
  have hc := app2 (hier_dc_core kB B (B + 4 + H + G + S + T) H G hH hG (by omega) (by omega)
    (by omega)) dH dG
  have h1 := allE_at S (.imp (.mem S H) (dcF H G S (B + 4 + H + G + S + T + 1))) hc
  exact .impE (.impE (allE_at T (.imp (.mem T G) (.imp (.mem T S) (.mem T H)))
    (.impE h1 dS)) dT) dTS

end ZFStages

end ConjectureMachines.Semantics.Zf173
