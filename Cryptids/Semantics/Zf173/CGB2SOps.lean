/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SKit

/-!
# `∈_S`-level set existence principles in `ND CGB2Ax` (`Cryptids.Semantics.Zf173.CGB2SOps`)

Proves `sOpsKit : SOpsKit` constructively (no `Classical.choice` or `sorry`).

Key constructions (all from single `G_B2` hull instances):
* `nd_transHull`: an `M`-transitive set containing `x` (gives `tc`, `unionSup`).
* `nd_supply`: a non-singleton `M`-superset of any `A`.
* `nd_sgen`: generation of `S`-sets `{y | ∃ w ∈ T, R w y}` (gives `wrap`, `sing`, `pair`, `union`,
  `coll`).
* `sep` by object-level case analysis on whether `A` is an `M`-singleton.
* `inf` by a hull closed under `p ↦ {{p}}`.
-/

@[expose] public section


namespace ConjectureMachines.Zf173.Logic

namespace SOps

/-- Discharge `hasFree` side conditions (variables distinct by `omega`). -/
scoped macro "hfs" : tactic => `(tactic| simp (disch := omega) [FOFormula.hasFree, hasFree_foSingM,
  hasFree_foPairM, hasFree_foEmpty, hasFree_foSubM, hasFree_foMemS, hasFree_foKPairM, foHullP,
    foHullB,
  foHullS, foSub, natEq_false_of_ne, natEq_self])

scoped syntax "hfsx" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
scoped macro_rules
  | `(tactic| hfsx [$ts,*]) => `(tactic| simp (disch := omega) [FOFormula.hasFree, hasFree_foSingM,
      hasFree_foPairM, hasFree_foEmpty, hasFree_foSubM, hasFree_foMemS, hasFree_foKPairM, foHullP,
        foHullB,
      foHullS, foSub, natEq_false_of_ne, natEq_self, $ts,*])

/-- Discharge `∀ χ ∈ Γ, χ.hasFree v = false` for literal lists. -/
scoped macro "hfl" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM,
  hasFree_foPairM, hasFree_foEmpty, hasFree_foSubM, hasFree_foMemS, hasFree_foKPairM, foHullP,
    foHullB,
  foHullS, foSub, natEq_false_of_ne, natEq_self])

scoped syntax "hflx" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
scoped macro_rules
  | `(tactic| hflx [$ts,*]) =>
    `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, FOFormula.hasFree, hasFree_foSingM,
      hasFree_foPairM, hasFree_foEmpty, hasFree_foSubM, hasFree_foMemS, hasFree_foKPairM, foHullP,
        foHullB,
      foHullS, foSub, natEq_false_of_ne, natEq_self, $ts,*])

theorem hf_nil {v : Nat} : ∀ χ ∈ ([] : List FOFormula), χ.hasFree v = false :=
  fun _ h => by cases h

theorem hf_cons {v : Nat} {φ : FOFormula} {Γ : List FOFormula} (h1 : φ.hasFree v = false)
    (h2 : ∀ χ ∈ Γ, χ.hasFree v = false) : ∀ χ ∈ φ :: Γ, χ.hasFree v = false := fun χ hχ => by
  cases hχ with
  | head => exact h1
  | tail _ ht => exact h2 χ ht

/-- Clean `foEmpty_elim` via `ND.allE_any` (avoids `↓reduceIte` / `Classical.choice`). -/
theorem foEmpty_elim' {Ax : FOFormula → Prop} {Γ : List FOFormula} {e x : Nat}
    (he : ND Ax Γ (foEmpty e)) (hm : ND Ax Γ (.mem x e)) : ND Ax Γ .bot := by
  have himp : ND Ax Γ (.not (.mem x e)) :=
    ND.allE_any (x := e + 1) (y := x) (φ := .not (.mem (e + 1) e)) (ψ := .not (.mem x e))
      (.impI (ND.notCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl e))))
      (fun h => by subst h; rfl)
      (fun hne => by simp [FOFormula.hasFree, natEq_false_of_ne hne,
        natEq_false_of_ne (show e + 1 ≠ e by omega)])
      he
  exact ND.notE himp hm

/-! ## 0. Hull unpackers with instance-only congruence hypotheses -/

section HullPrime
variable {Ax : FOFormula → Prop}

/-- Seeded `G_B2` hull: `Φ` has `d, h` free, `Φa` is its instance at `h := a`. -/
theorem hull_seed {Γ : List FOFormula} (Φ Φa : FOFormula) (c d h a : Nat)
    (hΦc : Φ.usesVar c = false)
    (hcongr : ND CGB2Ax [] (.imp (.eq h a) (.iff Φ Φa)))
    (hΦa : Φa.hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hca : c ≠ a) (hdh : d ≠ h) (hda : d ≠ a) :
    ND CGB2Ax Γ (.ex c (.and (foHullP Φ c d h) (foHullB Φa c d))) := by
  have hraw : ND CGB2Ax [] (.all h (.ex c (.and (foHullP Φ c d h) (foHullB Φ c d)))) :=
    ND.allI (fun _ hm => by cases hm) (nd_gb2_hull Φ c d h hΦc hcd hch)
  have heq : ND CGB2Ax [] (.imp (.eq h a)
      (.iff (.ex c (.and (foHullP Φ c d h) (foHullB Φ c d)))
            (.ex c (.and (foHullP Φ c d h) (foHullB Φa c d))))) := by
    refine .impI (ND.exCongr_free (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne hch, natEq_false_of_ne hca]
      | tail _ ht => cases ht) ?_)
    refine ND.andCongr (ND.iffRefl _) ?_
    refine ND.allCongr_free (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hda]
      | tail _ ht => cases ht) ?_
    have hφiff : ND CGB2Ax [.eq h a] (.iff Φ Φa) := .impE (ND.weakenNil hcongr) ND.hyp0
    refine ND.impCongr hφiff (ND.notCongr (ND.allCongr_free (fun χ hχ => by cases hχ with
      | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hda]
      | tail _ ht => cases ht) (ND.impCongr hφiff (ND.iffRefl _))))
  have hfree : (FOFormula.ex c (.and (foHullP Φ c d h) (foHullB Φa c d))).hasFree h = false := by
    simp [foHullP, foHullB, FOFormula.hasFree, natEq_false_of_ne (Ne.symm hch), hΦa]
  exact ND.weakenNil (ND.allE_via_eq heq hfree hraw)

/-- Upper bound: `u ∈ c` gives `∃ h, Φu` (`Φu` = instance of `Φ` at `d := u`). -/
theorem hullP_upper' {Γ : List FOFormula} (Φ Φu : FOFormula) {c d h u : Nat}
    (hcongr : ND Ax [] (.imp (.eq d u) (.iff Φ Φu)))
    (hΦu_d : Φu.hasFree d = false)
    (hdc : d ≠ c) (hdh : d ≠ h) (hdu : d ≠ u) (hhu : h ≠ u)
    (hP : ND Ax Γ (foHullP Φ c d h)) (hm : ND Ax Γ (.mem u c)) :
    ND Ax Γ (.ex h Φu) := by
  have hall : ND Ax [foHullP Φ c d h] (.all d (.imp (.mem d c) (.ex h Φ))) :=
    ND.allI_free
      (fun χ hχ => by
        cases hχ with
        | head => simp [foHullP, FOFormula.hasFree]
        | tail _ ht => cases ht)
      (.impI (hullP_upper ND.hyp1 ND.hyp0))
  have h1 : ND Ax Γ (.all d (.imp (.mem d c) (.ex h Φ))) :=
    .impE (ND.weakenNil (.impI hall)) hP
  have himp : ND Ax Γ (.imp (.mem u c) (.ex h Φu)) :=
    ND.allE_via_eq (x := d) (y := u)
      (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl c))
        (ND.exCongr_free (fun χ hχ => by cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh), natEq_false_of_ne hhu]
          | tail _ ht => cases ht) (.impE (ND.weakenNil hcongr) ND.hyp0))))
      (by simp [FOFormula.hasFree, natEq_false_of_ne hdu, natEq_false_of_ne hdc, hΦu_d])
      h1
  exact .impE himp hm

/-- Closure: `u ∈ c`, `p ⊆ u` give `foHullB Φp c d` (`Φp` = instance of `Φ` at `h := p`). -/
theorem hullP_hullB' {Γ : List FOFormula} (Φ Φp : FOFormula) {c d h u p : Nat}
    (hcongr : ND Ax [] (.imp (.eq h p) (.iff Φ Φp)))
    (hΦp_h : Φp.hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hdu : d ≠ u) (hdp : d ≠ p) (hdh : d ≠ h) (hhu : h ≠ u) (hhp : h ≠
      p)
    (hP : ND Ax Γ (foHullP Φ c d h)) (hm : ND Ax Γ (.mem u c)) (hsub : ND Ax Γ (foSubM p u)) :
    ND Ax Γ (foHullB Φp c d) := by
  have hall1 : ND Ax [foHullP Φ c d h]
      (.all d (.imp (.mem d c) (.all h (.imp (foSubM h d) (foHullB Φ c d))))) := by
    refine ND.allI_free
      (fun χ hχ => by
        cases hχ with
        | head => simp [foHullP, FOFormula.hasFree]
        | tail _ ht => cases ht)
      (.impI (ND.allI_free (fun χ hχ => ?_) (.impI ?_)))
    · cases hχ with
      | head =>
        simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh), natEq_false_of_ne (Ne.symm hch)]
      | tail _ ht => cases ht with
        | head =>
          simp [foHullP, FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh),
            natEq_false_of_ne (Ne.symm hch)]
        | tail _ ht2 => cases ht2
    · exact hullS_elim hcd hch (hullP_hullS ND.hyp2 ND.hyp1) ND.hyp0
  have hall2 : ND Ax Γ (.all h (.imp (foSubM h u) (foHullB Φ c d))) := by
    have hstep := ND.allE_via_eq (x := d) (y := u)
      (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl c))
        (ND.allCongr_free (fun χ hχ => by cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hdh), natEq_false_of_ne hhu]
          | tail _ ht =>
            cases ht) (ND.impCongr (foSubM_congr (.eqRefl h) ND.hyp0) (ND.iffRefl _)))))
      (by simp [FOFormula.hasFree, hasFree_foSubM, foHullB, natEq_false_of_ne hdu,
            natEq_false_of_ne (Ne.symm hcd)])
      (.impE (ND.weakenNil (.impI hall1)) hP)
    exact .impE hstep hm
  have himp : ND Ax Γ (.imp (foSubM p u) (foHullB Φp c d)) :=
    ND.allE_via_eq (x := h) (y := p)
      (.impI (ND.impCongr (foSubM_congr ND.hyp0 (.eqRefl u))
        (ND.allCongr_free (fun χ hχ => by cases hχ with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hdp]
          | tail _ ht => cases ht) (by
            have hφiff : ND Ax [.eq h p] (.iff Φ Φp) := .impE (ND.weakenNil hcongr) ND.hyp0
            exact ND.impCongr hφiff (ND.notCongr (ND.allCongr_free (fun χ hχ => by cases hχ with
              | head => simp [FOFormula.hasFree, natEq_false_of_ne hdh, natEq_false_of_ne hdp]
              | tail _ ht => cases ht) (ND.impCongr hφiff (ND.iffRefl _))))))))
      (by simp [FOFormula.hasFree, hasFree_foSubM, foHullB, natEq_false_of_ne hhp,
            natEq_false_of_ne hhu, natEq_false_of_ne (Ne.symm hch), hΦp_h])
      hall2
  exact .impE himp hsub

end HullPrime

/-! ## 1. `M`-transitive hull (`tc`, `unionSup`) -/

/-- An `M`-transitive set containing `x`: `∃ C, x ∈ C ∧ ∀ t, t ∈ C → t ⊆ C`. -/
theorem nd_transHull {Γ : List FOFormula} (C x t : Nat) (hCx : C ≠ x) (htC : t ≠ C) (htx : t ≠ x) :
    ND CGB2Ax Γ (.ex C (.and (.mem x C) (.all t (.imp (.mem t C) (foSubM t C))))) := by
  let B := max (max C x) t + 1
  let sX := B
  let d := B + 1
  let h := B + 2
  let c := B + 4
  let p := B + 5
  let y := B + 6
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_sing_ex (w := sX) (x := x) (by omega)) ?_
  have hhull : ND CGB2Ax [foSingM sX x]
      (.ex c (.and (foHullP (foSingM h d) c d h) (foHullB (foSingM sX d) c d))) :=
    hull_seed (foSingM h d) (foSingM sX d) c d h sX
      (by simp (disch := omega) [foSingM, FOFormula.usesVar, natEq_false_of_ne])
      (.impI (foSingM_congr ND.hyp0 (.eqRefl d))) (by hfs)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free (hf_cons (by hfs) hf_nil) (by hfs) hhull ?_
  have hxc : ND CGB2Ax [.and (foHullP (foSingM h d) c d h) (foHullB (foSingM sX d) c d),
    foSingM sX x]
      (.mem x c) := by
    have hex : ND CGB2Ax [.and (foHullP (foSingM h d) c d h) (foHullB (foSingM sX d) c d),
      foSingM sX x]
        (.ex d (foSingM sX d)) :=
      ND.exI_via_eq (x := d) (y := x) (.impI (foSingM_congr (.eqRefl sX) ND.hyp0)) (by hfs) ND.hyp1
    refine ND.exE_free (hf_cons (by hfs) (hf_cons (by hfs) hf_nil)) (by hfs)
      (hullB_elim (ND.andER ND.hyp0) hex) ?_
    exact ND.eqMemLE (foSingM_eq_of_mem ND.hyp2 (foSingM_mem_self (ND.andEL ND.hyp0)))
      (ND.andER ND.hyp0)
  have hcl : ND CGB2Ax [.and (foHullP (foSingM h d) c d h) (foHullB (foSingM sX d) c d),
    foSingM sX x]
      (.all t (.imp (.mem t c) (foSubM t c))) := by
    refine ND.allI_free (hf_cons (by hfs) (hf_cons (by hfs) hf_nil)) (.impI ?_)
    refine foSubM_intro (z := y) (hf_cons (by hfs) (hf_cons (by hfs) (hf_cons (by hfs) hf_nil)))
      (by omega) (by omega) ?_
    refine ND.exE_free (hf_cons (by hfs) (hf_cons (by hfs) (hf_cons (by hfs)
      (hf_cons (by hfs) hf_nil))))
      (by hfs) (nd_sing_ex (w := p) (x := y) (by omega)) ?_
    have hB : ND CGB2Ax [foSingM p y, .mem y t, .mem t c,
        .and (foHullP (foSingM h d) c d h) (foHullB (foSingM sX d) c d), foSingM sX x]
        (foHullB (foSingM p d) c d) :=
      hullP_hullB' (foSingM h d) (foSingM p d) (u := t) (.impI (foSingM_congr ND.hyp0 (.eqRefl d)))
        (by hfs)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andEL ND.hyp3) ND.hyp2 (foSubM_of_sing ND.hyp0 ND.hyp1)
    have hex : ND CGB2Ax [foSingM p y, .mem y t, .mem t c,
        .and (foHullP (foSingM h d) c d h) (foHullB (foSingM sX d) c d), foSingM sX x]
        (.ex d (foSingM p d)) :=
      ND.exI_via_eq (x := d) (y := y) (.impI (foSingM_congr (.eqRefl p) ND.hyp0)) (by hfs) ND.hyp0
    refine ND.exE_free (hf_cons (by hfs) (hf_cons (by hfs) (hf_cons (by hfs) (hf_cons (by hfs)
      (hf_cons (by hfs) hf_nil))))) (by hfs) (hullB_elim hB hex) ?_
    exact ND.eqMemLE (foSingM_eq_of_mem ND.hyp1 (foSingM_mem_self (ND.andEL ND.hyp0)))
      (ND.andER ND.hyp0)
  refine ND.exI_via_eq (x := C) (y := c) ?_ (by hfs) (ND.andI hxc hcl)
  exact .impI (ND.andCongr (ND.mem_congr_iff (.eqRefl x) ND.hyp0)
    (ND.allCongr_free (hf_cons (by hfs) hf_nil)
      (ND.impCongr (ND.mem_congr_iff (.eqRefl t) ND.hyp0) (foSubM_congr (.eqRefl t) ND.hyp0))))

/-- Instantiate the transitivity clause at `t'`. -/
theorem th_inst {Γ : List FOFormula} {C t t' : Nat} (htC : t ≠ C)
    (hcl : ND CGB2Ax Γ (.all t (.imp (.mem t C) (foSubM t C)))) (hm : ND CGB2Ax Γ (.mem t' C)) :
    ND CGB2Ax Γ (foSubM t' C) := by
  have h := ND.allE_any (x := t) (y := t') (φ := .imp (.mem t C) (foSubM t C))
    (ψ := .imp (.mem t' C) (foSubM t' C))
    (.impI (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl C)) (foSubM_congr ND.hyp0 (.eqRefl C))))
    (fun h => by subst h; rfl) (fun hne => by hfs) hcl
  exact .impE h hm

/-! ## 2. Kit fields `tc`, `unionSup` -/

theorem kit_tc (Γ : List FOFormula) (T x y z : Nat) (hTx : T ≠ x) (hyT : y ≠ T) (hyx : y ≠ x)
    (hzT : z ≠ T) (hzx : z ≠ x) (hzy : z ≠ y) :
    ND CGB2Ax Γ (.ex T (.and (.mem x T)
      (.all y (.all z (.imp (.mem y T) (.imp (foMemS z y) (.mem z T))))))) := by
  let B := max (max T x) (max y z) + 1
  let t := B
  let c := B + 1
  let w := B + 2
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_transHull (C := c) (x := x) (t := t) (by omega) (by omega)
    (by omega)) ?_
  have hbody : ND CGB2Ax [.and (.mem x c) (.all t (.imp (.mem t c) (foSubM t c)))]
      (.and (.mem x c) (.all y (.all z (.imp (.mem y c) (.imp (foMemS z y) (.mem z c)))))) := by
    refine ND.andI (ND.andEL ND.hyp0) (ND.allI_free (by hfl) (ND.allI_free (by hfl)
      (.impI (.impI ?_))))
    refine foMemS_elim (w := w) (by hfl) (by hfs) (by omega) (by omega) ND.hyp0 ?_
    have hy : ND CGB2Ax [.and (foSingM w z) (.mem w y), foMemS z y, .mem y c,
        .and (.mem x c) (.all t (.imp (.mem t c) (foSubM t c)))] (foSubM y c) :=
      th_inst (by omega) (ND.andER ND.hyp3) ND.hyp2
    have hwc : ND CGB2Ax [.and (foSingM w z) (.mem w y), foMemS z y, .mem y c,
        .and (.mem x c) (.all t (.imp (.mem t c) (foSubM t c)))] (.mem w c) :=
      foSubM_elim hy (ND.andER ND.hyp0)
    exact foSubM_elim (th_inst (t := t) (by omega) (ND.andER ND.hyp3) hwc) (foSingM_mem_self
      (ND.andEL ND.hyp0))
  exact ND.exI_via_eq (x := T) (y := c) (.impI (ND.andCongr (ND.mem_congr_iff (.eqRefl x) ND.hyp0)
      (ND.allCongr_free (by hfl) (ND.allCongr_free (by hfl)
        (ND.impCongr (ND.mem_congr_iff (.eqRefl y) ND.hyp0)
          (ND.impCongr (ND.iffRefl _) (ND.mem_congr_iff (.eqRefl z) ND.hyp0)))))))
    (by hfs) hbody

theorem kit_unionSup (Γ : List FOFormula) (U X y z : Nat) (hUX : U ≠ X) (hyU : y ≠ U) (hyX : y ≠ X)
    (hzU : z ≠ U) (hzX : z ≠ X) (hzy : z ≠ y) :
    ND CGB2Ax Γ (.ex U (.all y (.all z (.imp (.mem y X) (.imp (.mem z y) (.mem z U)))))) := by
  let B := max (max U X) (max y z) + 1
  let t := B
  let c := B + 1
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_transHull (C := c) (x := X) (t := t) (by omega) (by omega)
    (by omega)) ?_
  have hbody : ND CGB2Ax [.and (.mem X c) (.all t (.imp (.mem t c) (foSubM t c)))]
      (.all y (.all z (.imp (.mem y X) (.imp (.mem z y) (.mem z c))))) := by
    refine ND.allI_free (by hfl) (ND.allI_free (by hfl) (.impI (.impI ?_)))
    have hX : ND CGB2Ax [.mem z y, .mem y X,
      .and (.mem X c) (.all t (.imp (.mem t c) (foSubM t c)))]
        (foSubM X c) :=
      th_inst (by omega) (ND.andER ND.hyp2) (ND.andEL ND.hyp2)
    exact foSubM_elim (th_inst (t := t) (by omega) (ND.andER ND.hyp2) (foSubM_elim hX ND.hyp1))
      ND.hyp0
  exact ND.exI_via_eq (x := U) (y := c) (.impI (ND.allCongr_free (by hfl) (ND.allCongr_free (by hfl)
      (ND.impCongr (ND.iffRefl _) (ND.impCongr (ND.iffRefl _) (ND.mem_congr_iff
        (.eqRefl z) ND.hyp0))))))
    (by hfs) hbody

/-! ## 3. Non-singleton supply set -/

theorem foSubM_of_empty' {Ax : FOFormula → Prop} {Γ : List FOFormula} {e a : Nat}
    (he : ND Ax Γ (foEmpty e)) : ND Ax Γ (foSubM e a) := by
  let z := max (max e a) (FOFormula.freshVarList Γ) + 1
  refine foSubM_intro (z := z) (fun χ hχ => FOFormula.hasFree_eq_false_of_usesVar
    (FOFormula.usesVar_mem_of_ge_freshVarList (by omega) χ hχ)) (by omega) (by omega) ?_
  exact ND.efqE (foEmpty_elim' (ND.weaken1 he) ND.hyp0)

theorem foSingM_ne_empty' {Ax : FOFormula → Prop} {Γ : List FOFormula} {w x e : Nat}
    (hs : ND Ax Γ (foSingM w x)) (he : ND Ax Γ (foEmpty e)) (heq : ND Ax Γ (.eq w e)) :
    ND Ax Γ .bot :=
  foEmpty_elim' he (ND.eqMemRE heq (foSingM_mem_self hs))

theorem nd_pair_ex' {Γ : List FOFormula} {p x y : Nat} (hpx : p ≠ x) (hpy : p ≠ y) :
    ND CGB2Ax Γ (.ex p (foPairM p x y)) := by
  let base := max p (max x y) + 1
  let e₀ := base; let sx := base + 1; let c := base + 2; let d := base + 3; let h := base + 4
  refine ND.weakenNil (ND.exE_free hf_nil (by hfs) (nd_empty_ex e₀) ?_)
  refine ND.exE_free (by hfl) (by hfs) (nd_sing_ex (w := sx) (x := x) (by omega)) ?_
  let φ : Nat → Nat → FOFormula := fun u q =>
    .or (.and (.eq u x) (.eq q sx)) (.and (.eq u y) (.eq q e₀))
  have hcongr : ∀ d₁ d₂ h₁ h₂,
    ND CGB2Ax [] (.imp (.eq d₁ d₂) (.imp (.eq h₁ h₂) (.iff (φ d₁ h₁) (φ d₂ h₂)))) :=
    fun _ _ _ _ => .impI (.impI (ND.orCongr
      (ND.andCongr (ND.eq_congr_iff ND.hyp1 (.eqRefl x)) (ND.eq_congr_iff ND.hyp0 (.eqRefl sx)))
      (ND.andCongr (ND.eq_congr_iff ND.hyp1 (.eqRefl y)) (ND.eq_congr_iff ND.hyp0 (.eqRefl e₀)))))
  have hhull := nd_gb2_hull_at (Γ := [foSingM sx x, foEmpty e₀]) φ c d h sx hcongr
    (by simp (disch := omega) [φ, FOFormula.usesVar, natEq_false_of_ne]) (by hfsx [φ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free (by hfl) (by hfs) hhull ?_
  have hxc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
    foEmpty e₀]) (.mem x c) := by
    refine hullB_elim_uniq (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d),
      foSingM sx x, foEmpty e₀])) (φ := fun u => φ u sx)
      (fun d₁ d₂ => .impI (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ sx sx)) ND.hyp0) (.eqRefl sx)))
      (by hfl) (by hfsx [φ]) (by omega) (by omega) (ND.andER ND.hyp0) (ND.orIL (ND.andI (.eqRefl x)
        (.eqRefl sx))) ?_
    exact ND.orE ND.hyp0 (ND.andEL ND.hyp0) (ND.efqE (foSingM_ne_empty' ND.hyp3 ND.hyp4
      (ND.andER ND.hyp0)))
  have hyc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
    foEmpty e₀]) (.mem y c) := by
    have hBe0 : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
      foEmpty e₀]) (foHullB (φ d e₀) c d) :=
      hullP_hullB_at hcongr (by hfsx [φ]) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (ND.andEL ND.hyp0) hxc (foSubM_of_empty' ND.hyp2)
    refine hullB_elim_uniq (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d),
      foSingM sx x, foEmpty e₀])) (φ := fun u => φ u e₀)
      (fun d₁ d₂ => .impI (.impE (.impE (ND.weakenNil (hcongr d₁ d₂ e₀ e₀)) ND.hyp0) (.eqRefl e₀)))
      (by hfl) (by hfsx [φ]) (by omega) (by omega) hBe0 (ND.orIR (ND.andI (.eqRefl y) (.eqRefl e₀)))
        ?_
    exact ND.orE ND.hyp0 (ND.efqE (foSingM_ne_empty' ND.hyp3 ND.hyp4
      (ND.eqSymm (ND.andER ND.hyp0)))) (ND.andEL ND.hyp0)
  have hpc : ND CGB2Ax ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
    foEmpty e₀]) (foPairM c x y) := by
    refine foPairM_intro (Γ := ([.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d), foSingM sx x,
      foEmpty e₀]))
      (z := d) (by hfl) (by omega) (by omega) (by omega) (ND.iffI (.impI ?_) (.impI ?_))
    · have hex : ND CGB2Ax (.mem d c :: [.and (foHullP (φ d h) c d h) (foHullB (φ d sx) c d),
        foSingM sx x, foEmpty e₀]) (.ex h (φ d h)) :=
        hullP_upper (ND.andEL ND.hyp1) ND.hyp0
      refine ND.exE_free (by hflx [φ]) (by hfs) hex ?_
      exact ND.orE ND.hyp0 (ND.orIL (ND.andEL ND.hyp0)) (ND.orIR (ND.andEL ND.hyp0))
    · exact ND.orE ND.hyp0 (ND.eqMemLE (ND.eqSymm ND.hyp0) (ND.weaken1 (ND.weaken1 hxc)))
        (ND.eqMemLE (ND.eqSymm ND.hyp0) (ND.weaken1 (ND.weaken1 hyc)))
  exact ND.exI_via_eq (x := p) (y := c) (.impI (foPairM_congr ND.hyp0 (.eqRefl x) (.eqRefl y)))
    (by hfs) hpc

/-- `∃ U, A ⊆ U ∧ U` is not an `M`-singleton. -/
theorem nd_supply {Γ : List FOFormula} (U A t : Nat) (hUA : U ≠ A) (htU : t ≠ U) (htA : t ≠ A) :
    ND CGB2Ax Γ (.ex U (.and (foSubM A U) (.all t (.not (foSingM U t))))) := by
  let B := max (max U A) t + 1
  let e := B
  let s := B + 1
  let P := B + 2
  let Q := B + 3
  let c := B + 4
  let t' := B + 5
  apply ND.weakenNil
  refine ND.exE_free hf_nil (by hfs) (nd_empty_ex e) ?_
  refine ND.exE_free (by hfl) (by hfs) (nd_sing_ex (w := s) (x := e) (by omega)) ?_
  refine ND.exE_free (by hfl) (by hfs) (nd_pair_ex' (p := P) (x := e) (y := s) (by omega)
    (by omega)) ?_
  refine ND.exE_free (by hfl) (by hfs) (nd_pair_ex' (p := Q) (x := A) (y := P) (by omega)
    (by omega)) ?_
  refine ND.exE_free (by hfl) (by hfs)
    (nd_transHull (C := c) (x := Q) (t := t') (by omega) (by omega) (by omega)) ?_
  have hQ : ND CGB2Ax [.and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))), foPairM Q A P,
      foPairM P e s, foSingM s e, foEmpty e] (foSubM Q c) :=
    th_inst (by omega) (ND.andER ND.hyp0) (ND.andEL ND.hyp0)
  have hP : ND CGB2Ax [.and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))), foPairM Q A P,
      foPairM P e s, foSingM s e, foEmpty e] (foSubM P c) :=
    th_inst (by omega) (ND.andER ND.hyp0) (foSubM_elim hQ (foPairM_mem_right ND.hyp1))
  have hec : ND CGB2Ax [.and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))), foPairM Q A P,
      foPairM P e s, foSingM s e, foEmpty e] (.mem e c) :=
    foSubM_elim hP (foPairM_mem_left ND.hyp2)
  have hsc : ND CGB2Ax [.and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))), foPairM Q A P,
      foPairM P e s, foSingM s e, foEmpty e] (.mem s c) :=
    foSubM_elim hP (foPairM_mem_right ND.hyp2)
  have hbody : ND CGB2Ax [.and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))), foPairM Q A P,
      foPairM P e s, foSingM s e, foEmpty e] (.and (foSubM A c) (.all t (.not (foSingM c t)))) := by
    refine ND.andI (th_inst (by omega) (ND.andER ND.hyp0) (foSubM_elim hQ
      (foPairM_mem_left ND.hyp1)))
      (ND.allI_free (by hfl) (ND.notI ?_))
    have het : ND CGB2Ax [foSingM c t, .and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))),
        foPairM Q A P, foPairM P e s, foSingM s e, foEmpty e] (.eq e t) :=
      foSingM_eq_of_mem ND.hyp0 (ND.weaken1 hec)
    have hst : ND CGB2Ax [foSingM c t, .and (.mem Q c) (.all t' (.imp (.mem t' c) (foSubM t' c))),
        foPairM Q A P, foPairM P e s, foSingM s e, foEmpty e] (.eq s t) :=
      foSingM_eq_of_mem ND.hyp0 (ND.weaken1 hsc)
    exact foEmpty_elim' (ND.weaken1 ND.hyp4)
      (ND.eqMemRE (ND.eqTrans' hst (ND.eqSymm het)) (foSingM_mem_self ND.hyp4))
  exact ND.exI_via_eq (x := U) (y := c) (.impI (ND.andCongr (foSubM_congr (.eqRefl A) ND.hyp0)
    (ND.allCongr_free (by hfl) (ND.notCongr (foSingM_congr ND.hyp0 (.eqRefl t)))))) (by hfs) hbody

end SOps

end ConjectureMachines.Zf173.Logic
