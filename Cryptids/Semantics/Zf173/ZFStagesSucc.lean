/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesStg

/-!
# Successor hierarchies (`Cryptids.Semantics.Zf173.ZFStagesSucc`)

`σ(H) := ⋃_{T ∈ H} 𝒫(T)` exists, `H ∪ {σ(H)}` exists, and is again a hierarchy.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

variable {Ax : FOFormula → Prop}

/-- `∀ x, x ∈ σ ↔ ∃ t ∈ H, x ⊆ t` (binders `K, K+1, K+4`). -/
abbrev sigmaF (K H σ : Nat) : FOFormula :=
  .all K (.iff (.mem K σ) (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) K (K + 1)))))

/-- `∀ z, z ∈ G ↔ z ∈ H ∨ z = σ` (binder `K`). -/
abbrev adjF (K H σ G : Nat) : FOFormula := .all K (.iff (.mem K G) (.or (.mem K H) (.eq K σ)))

theorem sig_at (K H σ y : Nat) {Γ : List FOFormula} (d : ND Ax Γ (sigmaF K H σ))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) (hy : K + 5 ≤ y := by omega) :
    ND Ax Γ (.iff (.mem y σ) (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) y (K + 1))))) :=
  allE_at y _ d

theorem sig_I (K H σ y T : Nat) {Γ : List FOFormula} (d : ND Ax Γ (sigmaF K H σ))
    (dT : ND Ax Γ (.mem T H)) (dy : ND Ax Γ (fSub (K + 4) y T))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) (hy : K + 5 ≤ y := by omega)
    (hT : K + 5 ≤ T := by omega) : ND Ax Γ (.mem y σ) :=
  .impE (ND.iffER (sig_at K H σ y d))
    (exI_at T (.and (.mem T H) (fSub (K + 4) y T)) (ND.andI dT dy))

theorem adj_at (K H σ G y : Nat) {Γ : List FOFormula} (d : ND Ax Γ (adjF K H σ G))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) (hG : K + 5 ≤ G := by omega)
    (_hy : K + 5 ≤ y := by omega) :
    ND Ax Γ (.iff (.mem y G) (.or (.mem y H) (.eq y σ))) :=
  allE_at y _ d

theorem adj_I (K H σ G y : Nat) {Γ : List FOFormula} (d : ND Ax Γ (adjF K H σ G))
    (dy : ND Ax Γ (.mem y H))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) (hG : K + 5 ≤ G := by omega)
    (hy : K + 5 ≤ y := by omega) : ND Ax Γ (.mem y G) :=
  .impE (ND.iffER (adj_at K H σ G y d)) (ND.orIL dy)

theorem regOn_intro {B H : Nat} {Γ : List FOFormula}
    (d : ND Ax Γ (.all B (.imp (.and (fSub (B + 1) B H) (.ex (B + 1) (.mem (B + 1) B)))
      (.ex (B + 1) (.and (.mem (B + 1) B)
        (.all (B + 2) (.imp (.mem (B + 2) B) (.not (.mem (B + 2) (B + 1)))))))))) :
    ND Ax Γ (fRegOn B H) := d

theorem hier_intro {B H : Nat} {Γ : List FOFormula} (d1 : ND Ax Γ (fRegOn B H))
    (d2 : ND Ax Γ (.all B (.imp (.mem B H) (.all (B + 1) (.iff (.mem (B + 1) B)
      (.ex (B + 2) (.and (.mem (B + 2) H) (.and (.mem (B + 2) B)
        (fSub (B + 3) (B + 1) (B + 2)))))))))) :
    ND Ax Γ (fIsHier B H) := ND.andI d1 d2

/-! ## `σ(H)` is not in a stage of `H`, nor in itself -/

theorem sig_notin_stage_core (kB : BasicSetsKit) (K M H σ m : Nat) (hH : K + 5 ≤ H)
    (hσ : K + 5 ≤ σ) (hm : K + 5 ≤ m) (hM : K + 5 ≤ M) (hHM : H < M) (hσM : σ < M)
    (hmM : m < M) :
    ND ZFAx [] (.imp (fIsHier (K + 1) H) (.imp (sigmaF K H σ) (.imp (.mem m H)
      (.not (.mem σ m))))) := by
  refine .impI (.impI (.impI (.impI ?_)))
  refine exE_at M (.and (.mem M H) (.and (.mem M m) (fSub (K + 4) σ M)))
    (hier_cumE (K + 1) H m σ (by nhyp) (by nhyp) (by nhyp)) ?_
  refine ND.cut (φ := .mem M σ) (sig_I K H σ M M (by nhyp) (ND.andEL (by nhyp))
    (fSub_refl (K + 4) M)) ?_
  exact wns kB (K + 1) H m M (by nhyp) (by nhyp) (ND.andEL (ND.andER (by nhyp)))
    (fSub_E (K + 4) σ M M (ND.andER (ND.andER (by nhyp))) (by nhyp))

theorem sig_notin_stage (kB : BasicSetsKit) (K H σ m : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier (K + 1) H)) (dσ : ND ZFAx Γ (sigmaF K H σ))
    (dm : ND ZFAx Γ (.mem m H)) (dσm : ND ZFAx Γ (.mem σ m))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) (hm : K + 5 ≤ m := by omega) :
    ND ZFAx Γ .bot :=
  .impE (app3 (sig_notin_stage_core kB K (K + 5 + H + σ + m) H σ m hH hσ hm (by omega)
    (by omega) (by omega) (by omega)) dH dσ dm) dσm

theorem sig_notin_self_core (kB : BasicSetsKit) (K M H σ : Nat) (hH : K + 5 ≤ H)
    (hσ : K + 5 ≤ σ) (hM : K + 5 ≤ M) (hHM : H < M) (hσM : σ < M) :
    ND ZFAx [] (.imp (fIsHier (K + 1) H) (.imp (sigmaF K H σ) (.not (.mem σ σ)))) := by
  refine .impI (.impI (.impI ?_))
  refine exE_at M (.and (.mem M H) (fSub (K + 4) σ M))
    (.impE (ND.iffEL (sig_at K H σ σ (by nhyp))) (by nhyp)) ?_
  refine ND.cut (φ := .mem M σ) (sig_I K H σ M M (by nhyp) (ND.andEL (by nhyp))
    (fSub_refl (K + 4) M)) ?_
  refine ND.cut (φ := .mem M M) (fSub_E (K + 4) σ M M (ND.andER (by nhyp)) (by nhyp)) ?_
  exact wns kB (K + 1) H M M (by nhyp) (ND.andEL (by nhyp)) (by nhyp) (by nhyp)

theorem sig_notin_self (kB : BasicSetsKit) (K H σ : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier (K + 1) H)) (dσ : ND ZFAx Γ (sigmaF K H σ))
    (dσσ : ND ZFAx Γ (.mem σ σ))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) : ND ZFAx Γ .bot :=
  .impE (app2 (sig_notin_self_core kB K (K + 5 + H + σ) H σ hH hσ (by omega) (by omega)
    (by omega)) dH dσ) dσσ

/-! ## `H ∪ {σ(H)}` is a hierarchy -/

theorem succ_core (kB : BasicSetsKit) (K M H σ G : Nat) (hH : K + 5 ≤ H) (hσ : K + 5 ≤ σ)
    (hG : K + 5 ≤ G) (hM : K + 5 ≤ M) (hHM : H < M) (hσM : σ < M) (hGM : G < M) :
    ND ZFAx [] (.imp (fIsHier (K + 1) H) (.imp (sigmaF K H σ) (.imp (adjF K H σ G)
      (fIsHier (K + 1) G)))) := by
  refine .impI (.impI (.impI ?_))
  refine hier_intro ?_ ?_
  · refine regOn_intro ?_
    refine allI_at M (.imp (.and (fSub (K + 2) M G) (.ex (K + 2) (.mem (K + 2) M)))
      (minF (K + 1) M)) (.impI ?_)
    refine ND.byCases (φ := .ex (M + 1) (.and (.mem (M + 1) M) (.mem (M + 1) H))) ?_ ?_
    · refine exE_at (M + 2) (.and (.mem (M + 2) M) (.mem (M + 2) H)) ND.hyp0 ?_
      refine exE_self (kB.sep _ M (M + 3) (M + 4) (.mem (M + 4) H) (by omega) (by omega)
        (by omega) (by fo_simp) (by fo_simp)) ?_
      refine ND.cut (φ := .mem (M + 2) (M + 3)) (sep_intro (M + 3) M (M + 4) (M + 2)
        (.mem (M + 4) H) (.mem (M + 2) H) (by nhyp) (ND.andEL (by nhyp))
        (ND.andER (by nhyp))) ?_
      refine ND.cut (φ := fSub (K + 2) (M + 3) H) (fSub_I_at (K + 2) (M + 3) H (M + 5)
        (ND.andER (sep_in (M + 3) M (M + 4) (M + 5) (.mem (M + 4) H) (.mem (M + 5) H)
          (by nhyp) (by nhyp)))) ?_
      refine exE_at (M + 6) (.and (.mem (M + 6) (M + 3))
          (.all (K + 3) (.imp (.mem (K + 3) (M + 3)) (.not (.mem (K + 3) (M + 6))))))
        (hier_reg (K + 1) H (M + 3) (M + 2) (by nhyp) (by nhyp) (by nhyp)) ?_
      refine ND.cut (φ := .and (.mem (M + 6) M) (.mem (M + 6) H)) (sep_in (M + 3) M (M + 4)
        (M + 6) (.mem (M + 4) H) (.mem (M + 6) H) (by nhyp) (ND.andEL (by nhyp))) ?_
      refine exI_at (M + 6) (.and (.mem (M + 6) M)
        (.all (K + 3) (.imp (.mem (K + 3) M) (.not (.mem (K + 3) (M + 6))))))
        (ND.andI (ND.andEL (by nhyp)) ?_)
      refine allI_at (M + 7) (.imp (.mem (M + 7) M) (.not (.mem (M + 7) (M + 6))))
        (.impI (.impI ?_))
      refine ND.orE (.impE (ND.iffEL (adj_at K H σ G (M + 7) (by nhyp)))
        (fSub_E (K + 2) M G (M + 7) (ND.andEL (by nhyp)) (by nhyp))) ?_ ?_
      · refine ND.notE (.impE (allE_at (M + 7)
          (.imp (.mem (M + 7) (M + 3)) (.not (.mem (M + 7) (M + 6))))
          (x := K + 3) (φ := .imp (.mem (K + 3) (M + 3)) (.not (.mem (K + 3) (M + 6))))
          (ND.andER (by nhyp))) ?_) (by nhyp)
        exact sep_intro (M + 3) M (M + 4) (M + 7) (.mem (M + 4) H) (.mem (M + 7) H) (by nhyp)
          (by nhyp) (by nhyp)
      · exact sig_notin_stage kB K H σ (M + 6) (by nhyp) (by nhyp) (ND.andER (by nhyp))
          (ND.eqMemLE (by nhyp) (by nhyp))
    · refine exE_at (M + 2) (.mem (M + 2) M) (ND.andER ND.hyp1) ?_
      refine exI_at (M + 2) (.and (.mem (M + 2) M)
        (.all (K + 3) (.imp (.mem (K + 3) M) (.not (.mem (K + 3) (M + 2))))))
        (ND.andI (by nhyp) ?_)
      refine allI_at (M + 3) (.imp (.mem (M + 3) M) (.not (.mem (M + 3) (M + 2))))
        (.impI (.impI ?_))
      refine ND.orE (.impE (ND.iffEL (adj_at K H σ G (M + 3) (by nhyp)))
        (fSub_E (K + 2) M G (M + 3) (ND.andEL (by nhyp)) (by nhyp))) ?_ ?_
      · exact ND.notE (by nhyp) (exI_at (M + 3) (.and (.mem (M + 3) M) (.mem (M + 3) H))
          (ND.andI (by nhyp) (by nhyp)))
      · refine ND.orE (.impE (ND.iffEL (adj_at K H σ G (M + 2) (by nhyp)))
          (fSub_E (K + 2) M G (M + 2) (ND.andEL (by nhyp)) (by nhyp))) ?_ ?_
        · exact ND.notE (by nhyp) (exI_at (M + 2) (.and (.mem (M + 2) M) (.mem (M + 2) H))
            (ND.andI (by nhyp) (by nhyp)))
        · exact sig_notin_self kB K H σ (by nhyp) (by nhyp)
            (ND.eqMemRE (x := M + 2) (by nhyp) (ND.eqMemLE (x := M + 3) (by nhyp) (by nhyp)))
  · refine allI_at M (.imp (.mem M G) (.all (K + 2) (.iff (.mem (K + 2) M)
      (.ex (K + 3) (.and (.mem (K + 3) G) (.and (.mem (K + 3) M) (fSub (K + 4) (K + 2) (K +
        3))))))))
      (.impI ?_)
    refine allI_at (M + 1) (.iff (.mem (M + 1) M)
      (.ex (K + 3) (.and (.mem (K + 3) G) (.and (.mem (K + 3) M) (fSub (K + 4) (M + 1) (K + 3))))))
      ?_
    refine ND.orE (.impE (ND.iffEL (adj_at K H σ G M (by nhyp))) (by nhyp)) ?_ ?_
    · refine ND.iffI (.impI ?_) (.impI ?_)
      · refine exE_at (M + 2) (.and (.mem (M + 2) H) (.and (.mem (M + 2) M)
            (fSub (K + 4) (M + 1) (M + 2))))
          (hier_cumE (K + 1) H M (M + 1) (by nhyp) (by nhyp) (by nhyp)) ?_
        exact exI_at (M + 2) (.and (.mem (M + 2) G) (.and (.mem (M + 2) M)
          (fSub (K + 4) (M + 1) (M + 2))))
          (ND.andI (adj_I K H σ G (M + 2) (by nhyp) (ND.andEL (by nhyp))) (ND.andER (by nhyp)))
      · refine exE_at (M + 2) (.and (.mem (M + 2) G) (.and (.mem (M + 2) M)
            (fSub (K + 4) (M + 1) (M + 2)))) ND.hyp0 ?_
        refine ND.orE (.impE (ND.iffEL (adj_at K H σ G (M + 2) (by nhyp)))
          (ND.andEL (by nhyp))) ?_ ?_
        · exact hier_cumI (K + 1) H M (M + 2) (M + 1) (by nhyp) (by nhyp) (by nhyp)
            (ND.andEL (ND.andER (by nhyp))) (ND.andER (ND.andER (by nhyp)))
        · exact ND.efqE (sig_notin_stage kB K H σ M (by nhyp) (by nhyp) (by nhyp)
            (ND.eqMemLE (by nhyp) (ND.andEL (ND.andER (by nhyp)))))
    · refine ND.iffI (.impI ?_) (.impI ?_)
      · refine exE_at (M + 2) (.and (.mem (M + 2) H) (fSub (K + 4) (M + 1) (M + 2)))
          (.impE (ND.iffEL (sig_at K H σ (M + 1) (by nhyp)))
            (ND.eqMemRE (by nhyp) (by nhyp))) ?_
        refine exI_at (M + 2) (.and (.mem (M + 2) G) (.and (.mem (M + 2) M)
          (fSub (K + 4) (M + 1) (M + 2))))
          (ND.andI (adj_I K H σ G (M + 2) (by nhyp) (ND.andEL (by nhyp)))
            (ND.andI ?_ (ND.andER (by nhyp))))
        exact ND.eqMemRE (ND.eqSymm (by nhyp)) (sig_I K H σ (M + 2) (M + 2) (by nhyp)
          (ND.andEL (by nhyp)) (fSub_refl (K + 4) (M + 2)))
      · refine exE_at (M + 2) (.and (.mem (M + 2) G) (.and (.mem (M + 2) M)
            (fSub (K + 4) (M + 1) (M + 2)))) ND.hyp0 ?_
        refine exE_at (M + 3) (.and (.mem (M + 3) H) (fSub (K + 4) (M + 2) (M + 3)))
          (.impE (ND.iffEL (sig_at K H σ (M + 2) (by nhyp)))
            (ND.eqMemRE (by nhyp) (ND.andEL (ND.andER (by nhyp))))) ?_
        exact ND.eqMemRE (ND.eqSymm (by nhyp)) (sig_I K H σ (M + 1) (M + 3) (by nhyp)
          (ND.andEL (by nhyp))
          (fSub_trans (K + 4) (K + 4) (K + 4) (M + 1) (M + 2) (M + 3)
            (ND.andER (ND.andER (by nhyp))) (ND.andER (by nhyp))))

theorem succ (kB : BasicSetsKit) (K H σ G : Nat) {Γ : List FOFormula}
    (dH : ND ZFAx Γ (fIsHier (K + 1) H)) (dσ : ND ZFAx Γ (sigmaF K H σ))
    (dG : ND ZFAx Γ (adjF K H σ G))
    (hH : K + 5 ≤ H := by omega) (hσ : K + 5 ≤ σ := by omega) (hG : K + 5 ≤ G := by omega) :
    ND ZFAx Γ (fIsHier (K + 1) G) :=
  app3 (succ_core kB K (K + 5 + H + σ + G) H σ G hH hσ hG (by omega) (by omega) (by omega)
    (by omega)) dH dσ dG

/-! ## Existence of `σ(H)` and of `H ∪ {σ}` -/

theorem sigma_exists_core (kB : BasicSetsKit) (K M H S : Nat) (hH : K + 5 ≤ H)
    (hS : K + 5 ≤ S) (hM : K + 5 ≤ M) (hHM : H < M) (hSM : S < M) (hSH : S ≠ H) :
    ND ZFAx [] (.ex S (sigmaF K H S)) := by
  refine exE_self (kB.union _ H M (M + 1) (M + 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) ?_
  refine exE_self (kB.pow _ M (M + 3) (M + 4) (M + 5) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine exE_self (kB.sep _ (M + 3) (M + 6) K
    (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) K (K + 1))))
    (by omega) (by omega) (by omega) (by fo_simp) (by fo_simp)) ?_
  refine exI_at (M + 6) (sigmaF K H (M + 6)) ?_
  refine allI_at (M + 7) (.iff (.mem (M + 7) (M + 6))
    (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) (M + 7) (K + 1)))))
    (ND.iffI (.impI ?_) (.impI ?_))
  · exact ND.andER (sep_in (M + 6) (M + 3) K (M + 7)
      (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) K (K + 1))))
      (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) (M + 7) (K + 1)))) (by nhyp) (by nhyp))
  · refine sep_intro (M + 6) (M + 3) K (M + 7)
      (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) K (K + 1))))
      (.ex (K + 1) (.and (.mem (K + 1) H) (fSub (K + 4) (M + 7) (K + 1)))) (by nhyp) ?_ (by nhyp)
    refine .impE (ND.iffER (allE_at (M + 7) (.iff (.mem (M + 7) (M + 3))
      (.all (M + 5) (.imp (.mem (M + 5) (M + 7)) (.mem (M + 5) M))))
      (x := M + 4) (φ := .iff (.mem (M + 4) (M + 3))
        (.all (M + 5) (.imp (.mem (M + 5) (M + 4)) (.mem (M + 5) M)))) (by nhyp))) ?_
    refine allI_at (M + 8) (.imp (.mem (M + 8) (M + 7)) (.mem (M + 8) M)) (.impI ?_)
    refine exE_at (M + 9) (.and (.mem (M + 9) H) (fSub (K + 4) (M + 7) (M + 9))) ND.hyp1 ?_
    refine .impE (ND.iffER (allE_at (M + 8) (.iff (.mem (M + 8) M)
      (.ex (M + 2) (.and (.mem (M + 8) (M + 2)) (.mem (M + 2) H))))
      (x := M + 1) (φ := .iff (.mem (M + 1) M) (.ex (M + 2) (.and (.mem (M + 1) (M + 2))
        (.mem (M + 2) H)))) (by nhyp))) ?_
    exact exI_at (M + 9) (.and (.mem (M + 8) (M + 9)) (.mem (M + 9) H))
      (ND.andI (fSub_E (K + 4) (M + 7) (M + 9) (M + 8) (ND.andER (by nhyp)) (by nhyp))
        (ND.andEL (by nhyp)))

theorem adj_exists_core (kB : BasicSetsKit) (K M H σ G : Nat) (hH : K + 5 ≤ H)
    (hσ : K + 5 ≤ σ) (hG : K + 5 ≤ G) (hM : K + 5 ≤ M) (hHM : H < M) (hσM : σ < M)
    (hGM : G < M) (hGH : G ≠ H) (hGσ : G ≠ σ) :
    ND ZFAx [] (.ex G (adjF K H σ G)) := by
  refine exE_self (kB.pair _ M σ σ (M + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega)) ?_
  refine exE_self (kB.pair _ (M + 2) H M (M + 3) (by omega) (by omega) (by omega) (by omega)
    (by omega)) ?_
  refine exE_self (kB.union _ (M + 2) (M + 4) (M + 5) (M + 6) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine exI_at (M + 4) (adjF K H σ (M + 4)) ?_
  refine allI_at (M + 7) (.iff (.mem (M + 7) (M + 4)) (.or (.mem (M + 7) H) (.eq (M + 7) σ)))
    (ND.iffI (.impI ?_) (.impI ?_))
  · refine exE_at (M + 8) (.and (.mem (M + 7) (M + 8)) (.mem (M + 8) (M + 2)))
      (.impE (ND.iffEL (allE_at (M + 7) (.iff (.mem (M + 7) (M + 4))
        (.ex (M + 6) (.and (.mem (M + 7) (M + 6)) (.mem (M + 6) (M + 2)))))
        (x := M + 5) (φ := .iff (.mem (M + 5) (M + 4)) (.ex (M + 6) (.and (.mem (M + 5) (M + 6))
          (.mem (M + 6) (M + 2))))) (by nhyp))) (by nhyp)) ?_
    refine ND.orE (.impE (ND.iffEL (allE_at (M + 8) (.iff (.mem (M + 8) (M + 2))
      (.or (.eq (M + 8) H) (.eq (M + 8) M)))
      (x := M + 3) (φ := .iff (.mem (M + 3) (M + 2)) (.or (.eq (M + 3) H) (.eq (M + 3) M)))
      (by nhyp))) (ND.andER (by nhyp))) ?_ ?_
    · exact ND.orIL (ND.eqMemRE (by nhyp) (ND.andEL (by nhyp)))
    · refine ND.orE (.impE (ND.iffEL (allE_at (M + 7) (.iff (.mem (M + 7) M)
        (.or (.eq (M + 7) σ) (.eq (M + 7) σ)))
        (x := M + 1) (φ := .iff (.mem (M + 1) M) (.or (.eq (M + 1) σ) (.eq (M + 1) σ)))
        (by nhyp))) (ND.eqMemRE (by nhyp) (ND.andEL (by nhyp)))) ?_ ?_
      · exact ND.orIR (by nhyp)
      · exact ND.orIR (by nhyp)
  · refine .impE (ND.iffER (allE_at (M + 7) (.iff (.mem (M + 7) (M + 4))
      (.ex (M + 6) (.and (.mem (M + 7) (M + 6)) (.mem (M + 6) (M + 2)))))
      (x := M + 5) (φ := .iff (.mem (M + 5) (M + 4)) (.ex (M + 6) (.and (.mem (M + 5) (M + 6))
        (.mem (M + 6) (M + 2))))) (by nhyp))) ?_
    refine ND.orE ND.hyp0 ?_ ?_
    · refine exI_at H (.and (.mem (M + 7) H) (.mem H (M + 2))) (ND.andI (by nhyp) ?_)
      exact .impE (ND.iffER (allE_at H (.iff (.mem H (M + 2)) (.or (.eq H H) (.eq H M)))
        (x := M + 3) (φ := .iff (.mem (M + 3) (M + 2)) (.or (.eq (M + 3) H) (.eq (M + 3) M)))
        (by nhyp))) (ND.orIL (ND.eqRefl H))
    · refine exI_at M (.and (.mem (M + 7) M) (.mem M (M + 2))) (ND.andI ?_ ?_)
      · exact .impE (ND.iffER (allE_at (M + 7) (.iff (.mem (M + 7) M)
          (.or (.eq (M + 7) σ) (.eq (M + 7) σ)))
          (x := M + 1) (φ := .iff (.mem (M + 1) M) (.or (.eq (M + 1) σ) (.eq (M + 1) σ)))
          (by nhyp))) (ND.orIL (by nhyp))
      · exact .impE (ND.iffER (allE_at M (.iff (.mem M (M + 2)) (.or (.eq M H) (.eq M M)))
          (x := M + 3) (φ := .iff (.mem (M + 3) (M + 2)) (.or (.eq (M + 3) H) (.eq (M + 3) M)))
          (by nhyp))) (ND.orIR (ND.eqRefl M))

/-- Successor package: from a hierarchy `H` obtain a hierarchy `G ⊇ H` containing `σ(H)`. -/
abbrev succPkgF (K H G S : Nat) : FOFormula :=
  .and (fIsHier (K + 1) G) (.and (fSub (K + 4) H G) (.ex S (.and (.mem S G) (sigmaF K H S))))

theorem succ_exists_core (kB : BasicSetsKit) (K M H G S : Nat) (hH : K + 5 ≤ H)
    (hG : K + 5 ≤ G) (hS : K + 5 ≤ S) (hM : K + 5 ≤ M) (hHM : H < M) (hGM : G < M)
    (hSM : S < M) (hGH : G ≠ H) (hSH : S ≠ H) (hSG : S ≠ G) :
    ND ZFAx [] (.imp (fIsHier (K + 1) H) (.ex G (succPkgF K H G S))) := by
  refine .impI ?_
  refine exE_at M (sigmaF K H M)
    (ND.weakenNil (sigma_exists_core kB K (M + 1) H S hH hS (by omega) (by omega) (by omega)
      hSH)) ?_
  refine exE_at (M + 1) (adjF K H M (M + 1))
    (ND.weakenNil (adj_exists_core kB K (M + 2) H M G hH (by omega) hG (by omega) (by omega)
      (by omega) (by omega) hGH (by omega))) ?_
  refine exI_at (M + 1) (succPkgF K H (M + 1) S) (ND.andI ?_ (ND.andI ?_ ?_))
  · exact succ kB K H M (M + 1) (by nhyp) (by nhyp) (by nhyp)
  · exact fSub_I_at (K + 4) H (M + 1) (M + 2) (adj_I K H M (M + 1) (M + 2) (by nhyp) (by nhyp))
  · refine exI_at M (.and (.mem M (M + 1)) (sigmaF K H M)) (ND.andI ?_ (by nhyp))
    exact .impE (ND.iffER (adj_at K H M (M + 1) M (by nhyp))) (ND.orIR (ND.eqRefl M))

end ZFStages

end ConjectureMachines.Semantics.Zf173
