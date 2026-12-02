/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFDecode
public import Cryptids.Semantics.Zf173.CGB2SKit
public import Cryptids.Semantics.Zf173.InterpCongr

/-!
# ZF axioms under the bisimulation interpretation (`Cryptids.Semantics.Zf173.ZFToCGB2Ax`)

Given `SOpsKit` and `BisimKit`, validates in `ND CGB2Ax []` the interpretations of O'Rear's ZF
axioms `axExt`, `axUni`, `axPow`, `axInf` under `(foBisim, foMemQ)`.
-/


attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

open FOFormula

-- Simp set for `hasFree` side conditions (unhygienic: uses the local `kB`).
set_option hygiene false in
local macro "hf" : tactic => `(tactic| simp (disch := omega) [FOFormula.hasFree, hasFree_foMemS,
    hasFree_foSingM,
  hasFree_foPairM, hasFree_foSubM, hasFree_foEmpty, natEq_false_of_ne, List.forall_mem_cons,
  kB.hasFree_memQ, kB.hasFree_bisim])

/-! ## 1. Derived bisimulation facts -/

theorem fresh_of_ge {Γ : List FOFormula} {v : Nat} (h : FOFormula.freshVarList Γ ≤ v) :
    ∀ χ ∈ Γ, χ.hasFree v = false := fun χ hχ =>
  FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList h χ hχ)

section Derived

variable (kB : BisimKit)
include kB

theorem memQ_of_memS {Γ : List FOFormula} {x y : Nat} (h : ND CGB2Ax Γ (foMemS x y)) :
    ND CGB2Ax Γ (foMemQ x y) :=
  kB.memQ_intro Γ x y x h (kB.refl Γ x)

theorem memQ_congrL {Γ : List FOFormula} {x x' y : Nat}
    (hb : ND CGB2Ax Γ (foBisim x x')) (hm : ND CGB2Ax Γ (foMemQ x y)) : ND CGB2Ax Γ (foMemQ x' y) :=
      by
  let u := max (max x x') (max y (FOFormula.freshVarList Γ)) + 1
  refine kB.memQ_elim Γ x y u _ (fresh_of_ge (by omega))
    (by rw [kB.hasFree_memQ]; simp [show u ≠ x' by omega, show u ≠ y by omega, natEq])
    (by omega) (by omega) hm ?_
  exact kB.memQ_intro _ x' y u (ND.andEL ND.hyp0)
    (kB.trans _ x' x u (kB.symm _ x x' (ND.weaken1 hb)) (ND.andER ND.hyp0))

theorem memQ_congrR {Γ : List FOFormula} {x y y' : Nat}
    (hb : ND CGB2Ax Γ (foBisim y y')) (hm : ND CGB2Ax Γ (foMemQ x y)) : ND CGB2Ax Γ (foMemQ x y') :=
      by
  let u := max (max x y) (max y' (FOFormula.freshVarList Γ)) + 1
  let v := u + 1
  refine kB.memQ_elim Γ x y u _ (fresh_of_ge (by omega))
    (by rw [kB.hasFree_memQ]; simp [show u ≠ x by omega, show u ≠ y' by omega, natEq])
    (by omega) (by omega) hm ?_
  have hfw :
    ND CGB2Ax ((.and (foMemS u y) (foBisim x u)) :: Γ) (.ex v (.and (foMemS v y') (foBisim u v))) :=
    kB.fwd _ y y' u v (by omega) (by omega) (by omega) (ND.weaken1 hb) (ND.andEL ND.hyp0)
  refine ND.exE_free (fun χ hχ => ?_) ?_ hfw ?_
  · cases hχ with
    | head =>
      simp (disch := omega) [FOFormula.hasFree, hasFree_foMemS, kB.hasFree_bisim, natEq_false_of_ne]
    | tail _ ht => exact fresh_of_ge (by omega) χ ht
  · rw [kB.hasFree_memQ]; simp [show v ≠ x by omega, show v ≠ y' by omega, natEq]
  · exact kB.memQ_intro _ x y' v (ND.andEL ND.hyp0)
      (kB.trans _ x u v (ND.andER ND.hyp1) (ND.andER ND.hyp0))

end Derived

/-! ## 2. Extensionality -/

/-- `(decodeZF axExt)` interpreted. -/
theorem decode_axExt_interp :
    (decodeZF ConjectureMachines.axExt).interp foBisim foMemQ =
      .imp (.all 2 (.and (.imp (foMemQ 2 0) (foMemQ 2 1)) (.imp (foMemQ 2 1) (foMemQ 2 0))))
        (foBisim 0 1) := by
  simp [ConjectureMachines.axExt, FOFormula.interp]

theorem nd_ext (kB : BisimKit) :
    ND CGB2Ax [] ((decodeZF ConjectureMachines.axExt).interp foBisim foMemQ) := by
  rw [decode_axExt_interp]
  refine .impI (kB.unfold _ 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    ?_ ?_)
  · refine ND.allI_free (by hf) (.impI ?_)
    have hq0 : ND CGB2Ax [foMemS 2 0,
      .all 2 (.and (.imp (foMemQ 2 0) (foMemQ 2 1)) (.imp (foMemQ 2 1) (foMemQ 2 0)))]
        (foMemQ 2 0) := memQ_of_memS kB ND.hyp0
    have hq1 : ND CGB2Ax [foMemS 2 0,
      .all 2 (.and (.imp (foMemQ 2 0) (foMemQ 2 1)) (.imp (foMemQ 2 1) (foMemQ 2 0)))]
        (foMemQ 2 1) := ND.impE (ND.andEL (ND.allE_same_any ND.hyp1)) hq0
    exact kB.memQ_elim _ 2 1 3 _ (by hf) (by hf) (by decide) (by decide) hq1
      (ND.exI_same ND.hyp0)
  · refine ND.allI_free (by hf) (.impI ?_)
    have hq1 : ND CGB2Ax [foMemS 3 1,
      .all 2 (.and (.imp (foMemQ 2 0) (foMemQ 2 1)) (.imp (foMemQ 2 1) (foMemQ 2 0)))]
        (foMemQ 3 1) := memQ_of_memS kB ND.hyp0
    have hx3 : ND CGB2Ax [foMemS 3 1,
      .all 2 (.and (.imp (foMemQ 2 0) (foMemQ 2 1)) (.imp (foMemQ 2 1) (foMemQ 2 0)))]
        (.and (.imp (foMemQ 3 0) (foMemQ 3 1)) (.imp (foMemQ 3 1) (foMemQ 3 0))) :=
      ND.allE_via_eq (x := 2) (y := 3)
        (.impI (ND.andCongr
          (ND.impCongr (kB.memQ_congr _ 2 3 0 0 ND.hyp0 (.eqRefl 0))
            (kB.memQ_congr _ 2 3 1 1 ND.hyp0 (.eqRefl 1)))
          (ND.impCongr (kB.memQ_congr _ 2 3 1 1 ND.hyp0 (.eqRefl 1))
            (kB.memQ_congr _ 2 3 0 0 ND.hyp0 (.eqRefl 0)))))
        (by hf) ND.hyp1
    have hq0 : ND CGB2Ax [foMemS 3 1,
      .all 2 (.and (.imp (foMemQ 2 0) (foMemQ 2 1)) (.imp (foMemQ 2 1) (foMemQ 2 0)))]
        (foMemQ 3 0) := ND.impE (ND.andER hx3) hq1
    exact kB.memQ_elim _ 3 0 2 _ (by hf) (by hf) (by decide) (by decide) hq0
      (ND.exI_same (ND.andI (ND.andEL ND.hyp0) (kB.symm _ 3 2 (ND.andER ND.hyp0))))

/-! ## 3. Union -/

theorem decode_axUni_interp :
    (decodeZF ConjectureMachines.axUni).interp foBisim foMemQ =
      .ex 1 (.all 2 (.imp (.ex 3 (.and (foMemQ 2 3) (foMemQ 3 0))) (foMemQ 2 1))) := by
  simp [ConjectureMachines.axUni, FOFormula.interp]

theorem nd_uni (kS : SOpsKit) (kB : BisimKit) :
    ND CGB2Ax [] ((decodeZF ConjectureMachines.axUni).interp foBisim foMemQ) := by
  rw [decode_axUni_interp]
  have hU :=
    kS.union [] 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ND.exE_free (fun _ h => by cases h) (by hf) hU ?_
  refine ND.exI_same (ND.allI_free (by hf) (.impI ?_))
  refine ND.exE_free (by hf) (by hf) ND.hyp0 ?_
  -- ctx: [M 2 3 ∧ M 3 0, ∃3 .., Ud]
  refine kB.memQ_elim _ 3 0 4 _ (by hf) (by hf) (by decide) (by decide)
    (ND.andER ND.hyp0) ?_
  refine ND.cut (memQ_congrR kB (ND.andER ND.hyp0) (ND.andEL ND.hyp1)) ?_
  refine kB.memQ_elim _ 2 4 5 _ (by hf) (by hf) (by decide) (by decide) ND.hyp0 ?_
  refine kB.memQ_intro _ 2 1 5 ?_ (ND.andER ND.hyp0)
  refine ND.impE (ND.iffER (ND.allE_via_eq (x := 2) (y := 5)
      (φ := .iff (foMemS 2 1) (.ex 3 (.and (foMemS 3 0) (foMemS 2 3))))
      (ψ := .iff (foMemS 5 1) (.ex 3 (.and (foMemS 3 0) (foMemS 5 3))))
      (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl 1))
        (ND.exCongr_free (by hf) (ND.andCongr (ND.iffRefl _) (foMemS_congr ND.hyp0 (.eqRefl 3))))))
      (by hf) (ND.hyp (by simp)))) ?_
  exact ND.exI_via_eq (x := 3) (y := 4)
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl 0)) (foMemS_congr (.eqRefl 5) ND.hyp0)))
    (by hf) (ND.andI (ND.andEL ND.hyp2) (ND.andEL ND.hyp0))

/-! ## 4. Power set -/

theorem decode_axPow_interp :
    (decodeZF ConjectureMachines.axPow).interp foBisim foMemQ =
      .ex 1 (.all 2 (.imp (.all 3 (.imp (foMemQ 3 2) (foMemQ 3 0))) (foMemQ 2 1))) := by
  simp [ConjectureMachines.axPow, FOFormula.interp]

theorem nd_pow (kS : SOpsKit) (kB : BisimKit) :
    ND CGB2Ax [] ((decodeZF ConjectureMachines.axPow).interp foBisim foMemQ) := by
  rw [decode_axPow_interp]
  refine ND.exE_free (fun _ h => by cases h) (by hf)
    (nd_sing_ex (Γ := []) (w := 10) (x := 0) (by decide)) ?_
  refine ND.exE_free (by hf) (by hf)
    (nd_pair_ex (p := 11) (x := 0) (y := 10) (by decide) (by decide)) ?_
  refine ND.exE_free (by hf) (by hf)
    (kS.unionSup _ 12 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)) ?_
  refine ND.exE_free (by hf) (by hf)
    (nd_pow_ex (P := 15) (z := 16) (X := 12) (by decide) (by decide) (by decide)) ?_
  refine ND.exE_free (by hf) (by hf)
    (kS.wrap _ 1 15 16 (by decide) (by decide) (by decide)) ?_
  refine ND.exI_same (ND.allI_free (by hf) (.impI ?_))
  have hfam : Fam1 (fun z => foMemQ z 2) 20 :=
    ⟨fun a v hv hva => by rw [kB.hasFree_memQ]; simp [natEq, hva, show v ≠ 2 by omega],
     fun a₁ a₂ _ _ => .impI (kB.memQ_congr _ a₁ a₂ 2 2 ND.hyp0 (.eqRefl 2))⟩
  refine ND.exE_free (by hf) (by hf)
    (kS.sep _ (fun z => foMemQ z 2) 20 21 0 22 23 hfam (by decide) (by decide) (by decide)
      (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  -- ctx C1 = [hB, hsub, W, P, U, pair, sing]
  have hUgen : ∀ (Δ : List FOFormula) (a b : Nat),
      FOFormula.all 13 (.all 14 (.imp (.mem 13 11) (.imp (.mem 14 13) (.mem 14 12)))) ∈ Δ →
      a ≠ 13 → a ≠ 14 → b ≠ 14 → ND CGB2Ax Δ (.imp (.mem a 11) (.imp (.mem b a) (.mem b 12))) := by
    intro Δ a b hmem ha13 ha14 hb14
    have h1 := ND.allE_via_eq (Ax := CGB2Ax) (x := 13) (y := a)
      (φ := .all 14 (.imp (.mem 13 11) (.imp (.mem 14 13) (.mem 14 12))))
      (ψ := .all 14 (.imp (.mem a 11) (.imp (.mem 14 a) (.mem 14 12))))
      (.impI (ND.allCongr_free (by hf)
        (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl 11))
          (ND.impCongr (ND.mem_congr_iff (.eqRefl 14) ND.hyp0) (ND.iffRefl _)))))
      (by hf) (ND.hyp hmem)
    exact ND.allE_via_eq (x := 14) (y := b)
      (.impI (ND.impCongr (ND.iffRefl _)
        (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl a)) (ND.mem_congr_iff ND.hyp0
          (.eqRefl 12)))))
      (by hf) h1
  have hB22 : ∀ (Δ : List FOFormula) (c : Nat),
      FOFormula.and (.all 23 (.imp (.mem 23 21) (.or (.mem 23 0) (.eq 23 0))))
        (.all 22 (.iff (foMemS 22 21) (.and (foMemS 22 0) (foMemQ 22 2)))) ∈ Δ → c ≠ 22 →
      ND CGB2Ax Δ (.iff (foMemS c 21) (.and (foMemS c 0) (foMemQ c 2))) := by
    intro Δ c hmem hc
    exact ND.allE_via_eq (x := 22) (y := c)
      (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl 21))
        (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl 0)) (kB.memQ_congr _ 22 c 2 2 ND.hyp0
          (.eqRefl 2)))))
      (by hf) (ND.andER (ND.hyp hmem))
  have hsubAt : ∀ (Δ : List FOFormula) (c : Nat),
      FOFormula.all 3 (.imp (foMemQ 3 2) (foMemQ 3 0)) ∈ Δ → c ≠ 3 →
      ND CGB2Ax Δ (.imp (foMemQ c 2) (foMemQ c 0)) := by
    intro Δ c hmem hc
    exact ND.allE_via_eq (x := 3) (y := c)
      (.impI (ND.impCongr (kB.memQ_congr _ 3 c 2 2 ND.hyp0 (.eqRefl 2))
        (kB.memQ_congr _ 3 c 0 0 ND.hyp0 (.eqRefl 0))))
      (by hf) (ND.hyp hmem)
  -- `B ⊆_M U`
  have hBsub : ND CGB2Ax
      [.and (.all 23 (.imp (.mem 23 21) (.or (.mem 23 0) (.eq 23 0))))
        (.all 22 (.iff (foMemS 22 21) (.and (foMemS 22 0) (foMemQ 22 2)))),
       .all 3 (.imp (foMemQ 3 2) (foMemQ 3 0)),
       .all 16 (.iff (foMemS 16 1) (.mem 16 15)),
       .all 16 (.iff (.mem 16 15) (foSubM 16 12)),
       .all 13 (.all 14 (.imp (.mem 13 11) (.imp (.mem 14 13) (.mem 14 12)))),
       foPairM 11 0 10, foSingM 10 0] (foSubM 21 12) := by
    refine foSubM_intro (z := 30) (by hf) (by decide) (by decide) ?_
    refine ND.orE (ND.impE (ND.allE_via_eq (x := 23) (y := 30)
      (φ := .imp (.mem 23 21) (.or (.mem 23 0) (.eq 23 0)))
      (ψ := .imp (.mem 30 21) (.or (.mem 30 0) (.eq 30 0)))
      (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl 21))
        (ND.orCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl 0)) (ND.eq_congr_iff ND.hyp0 (.eqRefl 0)))))
      (by hf) (ND.andEL ND.hyp1)) ND.hyp0) ?_ ?_
    · exact ND.impE (ND.impE (hUgen _ 0 30 (by simp) (by decide) (by decide) (by decide))
        (foPairM_mem_left (ND.hyp (φ := foPairM 11 0 10) (by simp)))) ND.hyp0
    · exact ND.impE (ND.impE (hUgen _ 10 30 (by simp) (by decide) (by decide) (by decide))
        (foPairM_mem_right (ND.hyp (φ := foPairM 11 0 10) (by simp)))) (foSingM_mem_of_eq
          (ND.hyp (φ := foSingM 10 0) (by simp)) ND.hyp0)
  refine ND.cut hBsub ?_
  refine ND.cut (ND.impE (ND.iffER (ND.allE_via_eq (x := 16) (y := 21)
    (φ := .iff (.mem 16 15) (foSubM 16 12)) (ψ := .iff (.mem 21 15) (foSubM 21 12))
    (.impI (ND.iffCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl 15)) (foSubM_congr ND.hyp0
      (.eqRefl 12))))
    (by hf) ND.hyp4)) ND.hyp0) ?_
  refine ND.cut (ND.impE (ND.iffER (ND.allE_via_eq (x := 16) (y := 21)
    (φ := .iff (foMemS 16 1) (.mem 16 15)) (ψ := .iff (foMemS 21 1) (.mem 21 15))
    (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl 1)) (ND.mem_congr_iff ND.hyp0 (.eqRefl 15))))
    (by hf) ND.hyp4)) ND.hyp0) ?_
  refine kB.memQ_intro _ 2 1 21 ND.hyp0 (kB.unfold _ 2 21 24 25 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_)
  · refine ND.allI_free (by hf) (.impI ?_)
    refine ND.cut (memQ_of_memS kB ND.hyp0) ?_
    refine ND.cut (ND.impE (hsubAt _ 24 (by simp) (by decide)) ND.hyp0) ?_
    refine kB.memQ_elim _ 24 0 25 _ (by hf) (by hf) (by decide) (by decide) ND.hyp0 ?_
    exact ND.exI_same (ND.andI
      (ND.impE (ND.iffER (hB22 _ 25 (by simp) (by decide)))
        (ND.andI (ND.andEL ND.hyp0) (memQ_congrL kB (ND.andER ND.hyp0) ND.hyp2)))
      (ND.andER ND.hyp0))
  · refine ND.allI_free (by hf) (.impI ?_)
    refine ND.cut (ND.impE (ND.iffEL (hB22 _ 25 (by simp) (by decide))) ND.hyp0) ?_
    refine kB.memQ_elim _ 25 2 24 _ (by hf) (by hf) (by decide) (by decide) (ND.andER ND.hyp0) ?_
    exact ND.exI_same (ND.andI (ND.andEL ND.hyp0) (kB.symm _ 25 24 (ND.andER ND.hyp0)))

/-! ## 5. Infinity -/

theorem decode_axInf_interp :
    (decodeZF ConjectureMachines.axInf).interp foBisim foMemQ =
      .ex 1 (.and (foMemQ 0 1) (.all 0 (.imp (foMemQ 0 1) (.ex 2 (.and (foMemQ 2 1)
        (.all 1 (.and (.imp (foMemQ 1 2) (foBisim 1 0)) (.imp (foBisim 1 0) (foMemQ 1 2))))))))) :=
          by
  simp [ConjectureMachines.axInf, ConjectureMachines.axInfSingleton, FOFormula.interp]

theorem nd_inf (kS : SOpsKit) (kB : BisimKit) :
    ND CGB2Ax [] ((decodeZF ConjectureMachines.axInf).interp foBisim foMemQ) := by
  rw [decode_axInf_interp]
  have hI :=
    kS.inf [] 1 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ND.exE_free (fun _ h => by cases h) (by hf) hI ?_
  refine ND.exI_same (ND.andI (kB.memQ_intro _ 0 1 0 (ND.andEL ND.hyp0) (kB.refl _ 0)) ?_)
  -- the closure part only depends on `clF`
  have hmain : ND CGB2Ax
      [.all 3 (.imp (foMemS 3 1) (.ex 4 (.and (foMemS 4 1) (.all 5 (.iff (foMemS 5 4)
        (.eq 5 3))))))]
      (.all 0 (.imp (foMemQ 0 1) (.ex 2 (.and (foMemQ 2 1)
        (.all 1 (.and (.imp (foMemQ 1 2) (foBisim 1 0)) (.imp (foBisim 1 0) (foMemQ 1 2)))))))) :=
          by
    refine ND.allI_free (by hf) (.impI ?_)
    refine kB.memQ_elim _ 0 1 3 _ (by hf) (by hf)
      (by decide) (by decide) ND.hyp0 ?_
    refine ND.exE_free (by hf) (by hf) (ND.impE (ND.allE_same_any ND.hyp2) (ND.andEL ND.hyp0)) ?_
    -- ctx [(4 ∈S 1 ∧ ∀5 (5 ∈S 4 ↔ 5 = 3)), (3 ∈S 1 ∧ 0 ≈ 3), M 0 1, clF]
    have hcore : ND CGB2Ax [.all 5 (.iff (foMemS 5 4) (.eq 5 3)), foBisim 0 3]
        (.all 1 (.and (.imp (foMemQ 1 4) (foBisim 1 0)) (.imp (foBisim 1 0) (foMemQ 1 4)))) := by
      refine ND.allI_free (by hf) (ND.andI (.impI ?_) (.impI ?_))
      · refine kB.memQ_elim _ 1 4 6 _ (by hf) (by hf) (by decide) (by decide) ND.hyp0 ?_
        exact kB.trans _ 1 3 0
          (ND.impE (ND.iffEL (kB.bisim_congr _ 1 1 6 3 (.eqRefl 1)
            (ND.impE (ND.iffEL (ND.allE_via_eq (x := 5) (y := 6)
              (φ := .iff (foMemS 5 4) (.eq 5 3)) (ψ := .iff (foMemS 6 4) (.eq 6 3))
              (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl 4)) (ND.eq_congr_iff ND.hyp0
                (.eqRefl 3))))
              (by hf) ND.hyp2)) (ND.andEL ND.hyp0)))) (ND.andER ND.hyp0))
          (kB.symm _ 0 3 ND.hyp3)
      · exact kB.memQ_intro _ 1 4 3
          (ND.impE (ND.iffER (ND.allE_via_eq (x := 5) (y := 3)
            (φ := .iff (foMemS 5 4) (.eq 5 3)) (ψ := .iff (foMemS 3 4) (.eq 3 3))
            (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl 4)) (ND.eq_congr_iff ND.hyp0
              (.eqRefl 3))))
            (by hf) ND.hyp1)) (.eqRefl 3))
          (kB.trans _ 1 0 3 ND.hyp0 ND.hyp2)
    refine ND.exI_via_eq (x := 2) (y := 4)
      (.impI (ND.andCongr (kB.memQ_congr _ 2 4 1 1 ND.hyp0 (.eqRefl 1))
        (ND.allCongr_free (by hf)
          (ND.andCongr (ND.impCongr (kB.memQ_congr _ 1 1 2 4 (.eqRefl 1) ND.hyp0) (ND.iffRefl _))
            (ND.impCongr (ND.iffRefl _) (kB.memQ_congr _ 1 1 2 4 (.eqRefl 1) ND.hyp0))))))
      (by hf) (ND.andI (memQ_of_memS kB (ND.andEL ND.hyp0))
        (ND.impE (ND.impE (ND.weakenNil (.impI (.impI hcore))) (ND.andER ND.hyp1))
          (ND.andER ND.hyp0)))
  exact ND.impE (ND.weakenNil (.impI hmain)) (ND.andER ND.hyp0)

end ConjectureMachines.Zf173.Logic
