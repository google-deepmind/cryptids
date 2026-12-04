/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFKits

/-!
# The `WF`-relativized `G_B2` hull template is `ZF`-provable (`Cryptids.Semantics.Zf173.CGB2ToZFG`)

Calculus-independent `WF`-relativized hull template; `CGB2ToZF` reuses it for the
`C_NEQ + G_B2` gated axiom `G` with the roles of `d` and `h` swapped.

`gT_template_provable`: for the relativized translation `gTemplate K a d h φ` of the `G_B2` axiom
(hull variable `a`, arbitrary formula `φ = ψ(d, h)` with free variables `< a`),
`ND ZFAx [] (WF h → gTemplate K a d h φ)`, assuming the `Stages` kit and `HullWFStmt`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. The template (verbatim from `CGB2ToZF`) -/

def gTmplB (K a d : Nat) (φ : FOFormula) : FOFormula :=
  .all d (.imp (fWF K d) (.imp φ (.not (.all d (.imp (fWF K d) (.imp φ (.not (.mem d a))))))))
def gTmplSub (K a d h : Nat) : FOFormula := .all a (.imp (fWF K a) (.imp (.mem a h) (.mem a d)))
def gTmplS (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .all h (.imp (fWF K h) (.imp (gTmplSub K a d h) (gTmplB K a d φ)))
def gTmplP (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .all d (.imp (fWF K d) (.imp (.all h (.imp (fWF K h) (.imp (gTmplS K a d h φ) (.not φ))))
    (.not (.mem d a))))
def gTmplCore (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .all a (.imp (fWF K a) (.imp (gTmplP K a d h φ) (.not (gTmplB K a d φ))))
def gTmplMdh (d h : Nat) : FOFormula := if d = h then .bot else .mem d h
def gTemplate (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .not (.imp (.imp (.ne h d) (.all a (.imp (fWF K a) (.ne h d))))
    (.imp (.imp (gTmplMdh d h) (.all a (.imp (fWF K a) (gTmplMdh d h)))) (gTmplCore K a d h φ)))

/-- Second conjunct of the hull closure body (`x` is the closed-under element). -/
def gTClos2 (K : Nat) (ψ : FOFormula) (d h C x p w : Nat) : FOFormula :=
  .all p (.imp (fWF K p) (.imp (fSub K p x)
    (.imp (.ex w (.and (fWF K w) (psi2 ψ d h w p)))
      (.ex w (.and (fWF K w) (.and (.mem w C) (psi2 ψ d h w p)))))))

/-! ## 2. Hygiene -/

theorem gT_hyp4 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b c e φ : FOFormula} :
    ND Ax (a :: b :: c :: e :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

theorem gT_fWF_usesVar {K v x : Nat} (hxv : x ≠ v) (hx : x < K) :
    (fWF K v).usesVar x = false := by
  have h0 : x ≠ K := by omega
  have h1 : x ≠ K + 1 := by omega
  have h2 : x ≠ K + 1 + 1 := by omega
  have h3 : x ≠ K + 1 + 2 := by omega
  have h4 : x ≠ K + 1 + 3 := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.usesVar, natEq_false_of_ne hxv,
    natEq_false_of_ne h0, natEq_false_of_ne h1, natEq_false_of_ne h2, natEq_false_of_ne h3,
    natEq_false_of_ne h4]

theorem gT_fWF_hasFree {K v x : Nat} (hxv : x ≠ v) (hx : x < K) :
    (fWF K v).hasFree x = false :=
  FOFormula.hasFree_eq_false_of_usesVar (gT_fWF_usesVar hxv hx)

theorem gT_fWF_hasBound {K v x : Nat} (hx : x < K) : (fWF K v).hasBound x = false := by
  have h0 : x ≠ K := by omega
  have h1 : x ≠ K + 1 := by omega
  have h2 : x ≠ K + 1 + 1 := by omega
  have h3 : x ≠ K + 1 + 2 := by omega
  have h4 : x ≠ K + 1 + 3 := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.hasBound,
    natEq_false_of_ne h0, natEq_false_of_ne h1, natEq_false_of_ne h2, natEq_false_of_ne h3,
    natEq_false_of_ne h4]

theorem gT_fWF_subst_ne {K v x : Nat} (y : Nat) (hxv : x ≠ v) (hx : x < K) :
    (fWF K v).subst x y = fWF K v :=
  FOFormula.subst_noop _ (gT_fWF_usesVar hxv hx)

theorem gT_fWF_subst_self {K x y : Nat} (hx : x < K) (_hy : y < K) :
    (fWF K x).subst x y = fWF K y := by
  have h0 : K ≠ x := by omega
  have h1 : K + 1 ≠ x := by omega
  have h2 : K + 1 + 1 ≠ x := by omega
  have h3 : K + 1 + 2 ≠ x := by omega
  have h4 : K + 1 + 3 ≠ x := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.subst, h0, h1, h2, h3, h4]

theorem gT_fSub_hasFree {K x y v : Nat} (hvx : v ≠ x) (hvy : v ≠ y) (hv : v < K) :
    (fSub K x y).hasFree v = false := by
  have h0 : v ≠ K := by omega
  simp [fSub, FOFormula.hasFree, natEq_false_of_ne hvx, natEq_false_of_ne hvy,
    natEq_false_of_ne h0]

theorem gT_fSub_hasBound {K x y v : Nat} (hv : v < K) : (fSub K x y).hasBound v = false := by
  have h0 : v ≠ K := by omega
  simp [fSub, FOFormula.hasBound, natEq_false_of_ne h0]

theorem gT_fSub_subst_right {K x y : Nat} (t : Nat) (hxy : x ≠ y) (hy : y < K) :
    (fSub K x y).subst y t = fSub K x t := by
  have hKy : K ≠ y := by omega
  simp [fSub, FOFormula.subst, hKy, hxy]

theorem gT_fSub_subst_left {K x y : Nat} (t : Nat) (hyx : y ≠ x) (hx : x < K) :
    (fSub K x y).subst x t = fSub K t y := by
  have hKx : K ≠ x := by omega
  simp [fSub, FOFormula.subst, hKx, hyx]

theorem gT_psi2_hasBound (ψ : FOFormula) (d h x y v : Nat) :
    (psi2 ψ d h x y).hasBound v = ψ.hasBound v := by
  unfold psi2; rw [FOFormula.hasBound_subst, FOFormula.hasBound_subst]

theorem gT_psi2_hasFree_d {ψ : FOFormula} {d h x y : Nat} (hdh : d ≠ h) (hdy : d ≠ y)
    (hdx : d ≠ x) : (psi2 ψ d h x y).hasFree d = false := by
  unfold psi2; rw [FOFormula.hasFree_subst_ne hdh hdy]
  exact FOFormula.hasFree_subst_self_false hdx ψ

theorem gT_psi2_hasFree_h {ψ : FOFormula} {d h x y : Nat} (hhy : h ≠ y) :
    (psi2 ψ d h x y).hasFree h = false := by
  unfold psi2; exact FOFormula.hasFree_subst_self_false hhy _

theorem gT_psi2_usesVar {ψ : FOFormula} {d h x y v : Nat} (hvx : v ≠ x) (hvy : v ≠ y)
    (hv : ψ.usesVar v = false) : (psi2 ψ d h x y).usesVar v = false := by
  unfold psi2; exact FOFormula.usesVar_subst_ne hvy _ (FOFormula.usesVar_subst_ne hvx _ hv)

theorem gT_var3 {d h u p v : Nat} (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huv : u ≠ v) :
    (if (if (if v = d then u else v) = h then p else (if v = d then u else v)) = u then d
      else (if (if v = d then u else v) = h then p else (if v = d then u else v)))
      = (if v = h then p else v) := by
  if hvd : v = d then
    rw [ite_eq_left hvd, ite_eq_right huh, ite_eq_left rfl, ite_eq_right (hvd ▸ hdh), hvd]
  else
    rw [ite_eq_right hvd]
    if hvh : v = h then
      rw [ite_eq_left hvh, ite_eq_right (Ne.symm hup)]
    else
      rw [ite_eq_right hvh, ite_eq_right (Ne.symm huv)]

theorem gT_subst3 {d h u p : Nat} (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) :
    ∀ (ψ : FOFormula), ψ.usesVar u = false → ψ.hasBound d = false → ψ.hasBound h = false →
      ((ψ.subst d u).subst h p).subst u d = ψ.subst h p
  | .bot, _, _, _ => rfl
  | .eq x y, hu, _, _ => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hu
    simp only [FOFormula.subst]
    rw [gT_var3 hdh huh hup hu.1, gT_var3 hdh huh hup hu.2]
  | .mem x y, hu, _, _ => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hu
    simp only [FOFormula.subst]
    rw [gT_var3 hdh huh hup hu.1, gT_var3 hdh huh hup hu.2]
  | .imp φ χ, hu, hbd, hbh => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at hu
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hbd hbh
    simp only [FOFormula.subst]
    rw [gT_subst3 hdh huh hup φ hu.1 hbd.1 hbh.1, gT_subst3 hdh huh hup χ hu.2 hbd.2 hbh.2]
  | .all z φ, hu, hbd, hbh => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hu
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hbd hbh
    simp only [FOFormula.subst, ite_eq_right (Ne.symm hbd.1), ite_eq_right (Ne.symm hbh.1),
      ite_eq_right (Ne.symm hu.1)]
    rw [gT_subst3 hdh huh hup φ hu.2 hbd.2 hbh.2]

theorem gT_psi2_subst_u {ψ : FOFormula} {d h u p : Nat} (hdh : d ≠ h) (huh : u ≠ h)
    (hup : u ≠ p) (hψu : ψ.usesVar u = false) (hψbd : ψ.hasBound d = false)
    (hψbh : ψ.hasBound h = false) : (psi2 ψ d h u p).subst u d = ψ.subst h p := by
  unfold psi2; exact gT_subst3 hdh huh hup ψ hψu hψbd hψbh

theorem gT_psi2_subst_p {ψ : FOFormula} {d h w p : Nat} (hpw : p ≠ w)
    (hψp : ψ.usesVar p = false) : (psi2 ψ d h w p).subst p h = ψ.subst d w := by
  unfold psi2; exact FOFormula.subst_subst_cancel _ (FOFormula.usesVar_subst_ne hpw ψ hψp)

theorem gT_seed_hasFree_d {K : Nat} {ψ : FOFormula} {d C w : Nat} (hd : d < K) (hdw : d ≠ w)
    (hdC : d ≠ C) : (hullSeed K ψ d C w).hasFree d = false := by
  simp [hullSeed, FOFormula.hasFree, gT_fWF_hasFree (v := w) hdw hd,
    FOFormula.hasFree_subst_self_false hdw ψ, natEq_false_of_ne hdw, natEq_false_of_ne hdC]

theorem gT_clos_hasFree_d {K : Nat} {ψ : FOFormula} {d h C u p w : Nat} (hd : d < K)
    (hdh : d ≠ h) (hdC : d ≠ C) (hdu : d ≠ u) (hdp : d ≠ p) (hdw : d ≠ w) :
    (hullClos K ψ d h C u p w).hasFree d = false := by
  simp [hullClos, FOFormula.hasFree, gT_fWF_hasFree (v := u) hdu hd,
    gT_fWF_hasFree (v := p) hdp hd, gT_fWF_hasFree (v := w) hdw hd,
    gT_psi2_hasFree_d (ψ := ψ) hdh hdp hdu, gT_psi2_hasFree_d (ψ := ψ) hdh hdp hdw,
    gT_fSub_hasFree hdp hdu hd, natEq_false_of_ne hdu, natEq_false_of_ne hdC,
    natEq_false_of_ne hdp, natEq_false_of_ne hdw]

/-! ## 3. Pieces of `¬ Core` -/

/-- `Seed(C) → B(C)`. -/
theorem gT_seed_to_B {K d C w : Nat} {ψ : FOFormula} (hd : d < K) (hw : w < K)
    (hCd : C ≠ d) (hwd : w ≠ d) (hwC : w ≠ C) (hψw : ψ.usesVar w = false)
    (hψbd : ψ.hasBound d = false) :
    ND ZFAx [] (.imp (hullSeed K ψ d C w) (gTmplB K C d ψ)) := by
  have hdw : d ≠ w := Ne.symm hwd
  have hψbw : ψ.hasBound w = false := FOFormula.hasBound_eq_false_of_usesVar hψw
  have hψfw : ψ.hasFree w = false := FOFormula.hasFree_eq_false_of_usesVar hψw
  refine ND.impI (ND.allI_free ?_ (ND.impI (ND.impI ?_)))
  · intro χ hχ
    cases hχ with
    | head => exact gT_seed_hasFree_d hd hdw (Ne.symm hCd)
    | tail _ ht => cases ht
  · have e1 : (FOFormula.and (fWF K w) (ψ.subst d w)).subst w d = FOFormula.and (fWF K d) ψ := by
      simp [FOFormula.subst, gT_fWF_subst_self hw hd, FOFormula.subst_subst_cancel ψ hψw]
    have hex : ND ZFAx [ψ, fWF K d, hullSeed K ψ d C w]
        (.ex w (.and (fWF K w) (ψ.subst d w))) :=
      ND.exI (x := w) (y := d)
        (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := w) hw, FOFormula.hasBound_subst, hψbw])
        (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := w) hd, FOFormula.hasBound_subst, hψbd])
        (by rw [e1]; exact ND.andI ND.hyp1 ND.hyp0)
    have hex2 : ND ZFAx [ψ, fWF K d, hullSeed K ψ d C w]
        (.ex w (.and (fWF K w) (.and (.mem w C) (ψ.subst d w)))) :=
      ND.impE ND.hyp2 hex
    refine ND.exE_free (x := w) ?_ ?_ hex2 ?_
    · intro χ hχ
      cases hχ with
      | head => exact hψfw
      | tail _ ht =>
        cases ht with
        | head => exact gT_fWF_hasFree hwd hw
        | tail _ ht =>
          cases ht with
          | head => simp [hullSeed, FOFormula.hasFree]
          | tail _ ht => cases ht
    · simp [FOFormula.hasFree, gT_fWF_hasFree (v := d) hwd hw, hψfw, natEq_false_of_ne hwd,
        natEq_false_of_ne hwC]
    · refine ND.notI ?_
      have e2 : (FOFormula.imp (fWF K d) (.imp ψ (.not (.mem d C)))).subst d w
          = .imp (fWF K w) (.imp (ψ.subst d w) (.not (.mem w C))) := by
        simp [FOFormula.subst, gT_fWF_subst_self hd hw, hCd]
      have hi :=
        ND.allE (Ax := ZFAx) (x := d) (y := w) (φ := .imp (fWF K d) (.imp ψ (.not (.mem d C))))
        (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := d) hd, hψbd])
        (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := d) hw, hψbw])
        (ND.hyp0 (Γ := [FOFormula.and (fWF K w) (.and (.mem w C) (ψ.subst d w)), ψ, fWF K d,
          hullSeed K ψ d C w]))
      rw [e2] at hi
      exact ND.notE (ND.impE (ND.impE hi (ND.andEL ND.hyp1)) (ND.andER (ND.andER ND.hyp1)))
        (ND.andEL (ND.andER ND.hyp1))

/-- `∀h(W h → S → ¬ψ) → S → ∀h(W h → ¬ψ)` (`S` binds `h`). -/
theorem gT_pull {Ax : FOFormula → Prop} {K a d h : Nat} {ψ : FOFormula} :
    ND Ax [] (.imp (.all h (.imp (fWF K h) (.imp (gTmplS K a d h ψ) (.not ψ))))
      (.imp (gTmplS K a d h ψ) (.all h (.imp (fWF K h) (.not ψ))))) := by
  refine ND.impI (ND.impI (ND.allI_free ?_ (ND.impI ?_)))
  · intro χ hχ
    cases hχ with
    | head => simp [gTmplS, FOFormula.hasFree]
    | tail _ ht =>
      cases ht with
      | head => simp [FOFormula.hasFree]
      | tail _ ht => cases ht
  · exact ND.impE (ND.impE (ND.allE_same_any ND.hyp2) ND.hyp0) ND.hyp1

/-- `∀h(W h → ¬ψ) → ¬∃p(W p ∧ ψ[h:=p])`. -/
theorem gT_noWit {Ax : FOFormula → Prop} {K h p : Nat} {ψ : FOFormula} (hp : p < K) (hh : h < K)
    (hph : p ≠ h) (hψp : ψ.usesVar p = false) (hψbh : ψ.hasBound h = false) :
    ND Ax [] (.imp (.all h (.imp (fWF K h) (.not ψ)))
      (.not (.ex p (.and (fWF K p) (ψ.subst h p))))) := by
  have hψbp : ψ.hasBound p = false := FOFormula.hasBound_eq_false_of_usesVar hψp
  have hψfp : ψ.hasFree p = false := FOFormula.hasFree_eq_false_of_usesVar hψp
  refine ND.impI (ND.impI (ND.notE ND.hyp0 (ND.allI_free ?_ (ND.notI ?_))))
  · intro χ hχ
    cases hχ with
    | head => simp [FOFormula.hasFree]
    | tail _ ht =>
      cases ht with
      | head => simp [FOFormula.hasFree, gT_fWF_hasFree (v := h) hph hp, hψfp,
          natEq_false_of_ne hph]
      | tail _ ht => cases ht
  · have e : (FOFormula.imp (fWF K h) (.not ψ)).subst h p = .imp (fWF K p) (.not (ψ.subst h p)) :=
      by
      simp [FOFormula.subst, gT_fWF_subst_self hh hp]
    have hi := ND.allE (Ax := Ax) (x := h) (y := p) (φ := .imp (fWF K h) (.not ψ))
      (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := h) hh, hψbh])
      (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := h) hp, hψbp])
      (ND.hyp2 (Γ := []) (a := FOFormula.and (fWF K p) (ψ.subst h p))
        (b := FOFormula.ex p (.and (fWF K p) (ψ.subst h p))))
    rw [e] at hi
    exact ND.notE (ND.impE hi (ND.andEL ND.hyp0)) (ND.andER ND.hyp0)

/-- Degenerate (`d = h`) variant: `W d → ∀d(W d → ¬ψ) → ¬∃p(W p ∧ ψ)`. -/
theorem gT_noWit_eq {Ax : FOFormula → Prop} {K d p : Nat} {ψ : FOFormula} (hp : p < K)
    (hpd : p ≠ d) (hψp : ψ.usesVar p = false) :
    ND Ax [] (.imp (fWF K d) (.imp (.all d (.imp (fWF K d) (.not ψ)))
      (.not (.ex p (.and (fWF K p) ψ))))) := by
  have hψfp : ψ.hasFree p = false := FOFormula.hasFree_eq_false_of_usesVar hψp
  refine ND.impI (ND.impI (ND.impI (ND.notE ND.hyp0 (ND.allI_free ?_ (ND.notI ?_)))))
  · intro χ hχ
    cases hχ with
    | head => simp [FOFormula.hasFree]
    | tail _ ht =>
      cases ht with
      | head => simp [FOFormula.hasFree, gT_fWF_hasFree (v := d) hpd hp, hψfp,
          natEq_false_of_ne hpd]
      | tail _ ht =>
        cases ht with
        | head => exact gT_fWF_hasFree hpd hp
        | tail _ ht => cases ht
  · exact ND.notE (ND.impE (ND.allE_same_any ND.hyp2) ND.hyp3) (ND.andER ND.hyp0)

/-- Relativized `h ⊆ d` (binder `a`) gives plain `fSub K h d`, via `WFElem`. -/
theorem gT_sub_to_fSub (kS : StagesKit) {K a d h : Nat} (ha : a < K) (hd : d < K) (hh : h < K)
    (had : a ≠ d) (hah : a ≠ h) :
    ND ZFAx [] (.imp (fWF K h) (.imp (gTmplSub K a d h) (fSub K h d))) := by
  have hall : ND ZFAx [gTmplSub K a d h, fWF K h] (.all a (.imp (.mem a h) (.mem a d))) := by
    refine ND.allI_free ?_ (ND.impI ?_)
    · intro χ hχ
      cases hχ with
      | head => simp [gTmplSub, FOFormula.hasFree]
      | tail _ ht =>
        cases ht with
        | head => exact gT_fWF_hasFree hah ha
        | tail _ ht => cases ht
    · have hWa : ND ZFAx [.mem a h, gTmplSub K a d h, fWF K h] (fWF K a) :=
        ND.impE (ND.impE (kS.elem _ K h a hh ha (Ne.symm hah)) ND.hyp2) ND.hyp0
      exact ND.impE (ND.impE (ND.allE_same_any ND.hyp1) hWa) ND.hyp0
  have haK : a ≠ K := by omega
  have hhK : h ≠ K := by omega
  have hdK : d ≠ K := by omega
  have hren : ND ZFAx [] (.iff (.all K (.imp (.mem K h) (.mem K d)))
      (.all a ((FOFormula.imp (.mem K h) (.mem K d)).subst K a))) :=
    ND.alphaRename_nil (by simp [FOFormula.hasBound])
      (by simp [FOFormula.usesVar, natEq_false_of_ne haK, natEq_false_of_ne hah,
        natEq_false_of_ne had])
  have e : (FOFormula.imp (.mem K h) (.mem K d)).subst K a = .imp (.mem a h) (.mem a d) := by
    simp [FOFormula.subst, hhK, hdK]
  rw [e] at hren
  exact ND.impI (ND.impI (ND.impE (ND.weakenNil (ND.iffER hren)) hall))

theorem gT_C2_body_subst {K : Nat} {ψ : FOFormula} {d h C p w : Nat} (hh : h < K)
    (hp : p < K) (hdp : d ≠ p) (hwp : w ≠ p) (hCp : C ≠ p) (hψp : ψ.usesVar p = false) :
    (FOFormula.imp (fWF K p) (.imp (fSub K p d)
      (.imp (.ex w (.and (fWF K w) (psi2 ψ d h w p)))
        (.ex w (.and (fWF K w) (.and (.mem w C) (psi2 ψ d h w p))))))).subst p h
    = .imp (fWF K h) (.imp (fSub K h d) (hullSeed K ψ d C w)) := by
  simp [FOFormula.subst, hullSeed, gT_fWF_subst_self hp hh, gT_fWF_subst_ne h (Ne.symm hwp) hp,
    gT_fSub_subst_left h hdp hp, gT_psi2_subst_p (h := h) (d := d) (Ne.symm hwp) hψp, hwp, hCp]

/-- `Clos`-part-2 at `d` gives `S(C, d)`. -/
theorem gT_C2_to_S (kS : StagesKit) {K : Nat} {ψ : FOFormula} {d h C p w : Nat}
    (hd : d < K) (hh : h < K) (hC : C < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCh : C ≠ h) (hCp : C ≠ p) (hCw : C ≠ w) (hpw : p ≠ w)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψp : ψ.usesVar p = false) (hψw : ψ.usesVar w = false)
    (hψbd : ψ.hasBound d = false) (hψbh : ψ.hasBound h = false) :
    ND ZFAx [] (.imp (gTClos2 K ψ d h C d p w) (gTmplS K C d h ψ)) := by
  have hψbp : ψ.hasBound p = false := FOFormula.hasBound_eq_false_of_usesVar hψp
  refine ND.impI (ND.allI_free ?_ (ND.impI (ND.impI ?_)))
  · intro χ hχ
    cases hχ with
    | head =>
      simp [gTClos2, FOFormula.hasFree, gT_fWF_hasFree (v := p) (Ne.symm hph) hh,
        gT_fWF_hasFree (v := w) (Ne.symm hwh) hh, gT_fSub_hasFree (Ne.symm hph) (Ne.symm hdh) hh,
        gT_psi2_hasFree_h (ψ := ψ) (d := d) (x := w) (Ne.symm hph),
        natEq_false_of_ne (Ne.symm hph), natEq_false_of_ne (Ne.symm hwh),
        natEq_false_of_ne (Ne.symm hCh)]
    | tail _ ht => cases ht
  · have hfs : ND ZFAx [gTmplSub K C d h, fWF K h, gTClos2 K ψ d h C d p w] (fSub K h d) :=
      ND.impE (ND.impE (ND.weakenNil (gT_sub_to_fSub kS hC hd hh hCd hCh)) ND.hyp1) ND.hyp0
    have hi := ND.allE (Ax := ZFAx) (x := p) (y := h)
      (φ := FOFormula.imp (fWF K p) (.imp (fSub K p d)
        (.imp (.ex w (.and (fWF K w) (psi2 ψ d h w p)))
          (.ex w (.and (fWF K w) (.and (.mem w C) (psi2 ψ d h w p)))))))
      (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := p) hp, gT_fWF_hasBound (v := w) hp,
        gT_fSub_hasBound hp, gT_psi2_hasBound, hψbp, natEq_false_of_ne hpw])
      (by simp [FOFormula.hasBound, gT_fWF_hasBound (v := p) hh, gT_fWF_hasBound (v := w) hh,
        gT_fSub_hasBound hh, gT_psi2_hasBound, hψbh, natEq_false_of_ne (Ne.symm hwh)])
      (ND.hyp2 (Γ := []) (a := gTmplSub K C d h) (b := fWF K h))
    rw [gT_C2_body_subst hh hp (Ne.symm hpd) (Ne.symm hpw) hCp hψp] at hi
    have hseed := ND.impE (ND.impE hi ND.hyp1) hfs
    exact ND.impE (ND.weakenNil (gT_seed_to_B hd hw hCd hwd (Ne.symm hCw) hψw hψbd)) hseed

theorem gT_clos_body_subst {K : Nat} {ψ : FOFormula} {d h C u p w : Nat} (hd : d < K)
    (hu : u < K) (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huw : u ≠ w) (hCu : C ≠ u)
    (hψu : ψ.usesVar u = false) (hψbd : ψ.hasBound d = false) (hψbh : ψ.hasBound h = false) :
    (FOFormula.imp (fWF K u) (.imp (.mem u C)
      (.and (.ex p (.and (fWF K p) (psi2 ψ d h u p))) (gTClos2 K ψ d h C u p w)))).subst u d
    = .imp (fWF K d) (.imp (.mem d C)
      (.and (.ex p (.and (fWF K p) (ψ.subst h p))) (gTClos2 K ψ d h C d p w))) := by
  simp [FOFormula.subst, gTClos2, gT_fWF_subst_self hu hd, gT_fWF_subst_ne d hup hu,
    gT_fWF_subst_ne d huw hu, gT_psi2_subst_u hdh huh hup hψu hψbd hψbh,
    FOFormula.subst_noop (y := d) _ (gT_psi2_usesVar (ψ := ψ) (d := d) (h := h) huw hup hψu),
    gT_fSub_subst_right d (Ne.symm hup) hu, Ne.symm hup, Ne.symm huw, hCu]

/-- Instantiate `Clos(C)` at a well-founded `d ∈ C`. -/
theorem gT_clos_inst {Γ : List FOFormula} {K : Nat} {ψ : FOFormula} {d h C u p w : Nat}
    (hd : d < K) (hu : u < K) (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huw : u ≠ w)
    (hpd : p ≠ d) (hwd : w ≠ d) (hCu : C ≠ u)
    (hψu : ψ.usesVar u = false) (hψbd : ψ.hasBound d = false) (hψbh : ψ.hasBound h = false)
    (hcl : ND ZFAx Γ (hullClos K ψ d h C u p w)) (hWd : ND ZFAx Γ (fWF K d))
    (hm : ND ZFAx Γ (.mem d C)) :
    ND ZFAx Γ (.and (.ex p (.and (fWF K p) (ψ.subst h p))) (gTClos2 K ψ d h C d p w)) := by
  have hψbu : ψ.hasBound u = false := FOFormula.hasBound_eq_false_of_usesVar hψu
  have hi := ND.allE (x := u) (y := d)
    (φ := FOFormula.imp (fWF K u) (.imp (.mem u C)
      (.and (.ex p (.and (fWF K p) (psi2 ψ d h u p))) (gTClos2 K ψ d h C u p w))))
    (by simp [FOFormula.hasBound, gTClos2, gT_fWF_hasBound (v := u) hu,
      gT_fWF_hasBound (v := p) hu, gT_fWF_hasBound (v := w) hu, gT_fSub_hasBound hu,
      gT_psi2_hasBound, hψbu, natEq_false_of_ne hup, natEq_false_of_ne huw])
    (by simp [FOFormula.hasBound, gTClos2, gT_fWF_hasBound (v := u) hd,
      gT_fWF_hasBound (v := p) hd, gT_fWF_hasBound (v := w) hd, gT_fSub_hasBound hd,
      gT_psi2_hasBound, hψbd, natEq_false_of_ne (Ne.symm hpd), natEq_false_of_ne (Ne.symm hwd)])
    hcl
  rw [gT_clos_body_subst hd hu hdh huh hup huw hCu hψu hψbd hψbh] at hi
  exact ND.impE (ND.impE hi hWd) hm

/-- `Clos(C) → P(C)` (case `d ≠ h`). -/
theorem gT_clos_to_P (kS : StagesKit) {K : Nat} {ψ : FOFormula} {d h C u p w : Nat}
    (hd : d < K) (hh : h < K) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCh : C ≠ h) (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w)
    (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d)
    (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false) (hψw : ψ.usesVar w = false)
    (hψbd : ψ.hasBound d = false) (hψbh : ψ.hasBound h = false) :
    ND ZFAx [] (.imp (hullClos K ψ d h C u p w) (gTmplP K C d h ψ)) := by
  refine ND.impI (ND.allI_free ?_ (ND.impI (ND.impI (ND.notI ?_))))
  · intro χ hχ
    cases hχ with
    | head => exact gT_clos_hasFree_d hd hdh (Ne.symm hCd) (Ne.symm hud) (Ne.symm hpd) (Ne.symm hwd)
    | tail _ ht => cases ht
  · have hc := gT_clos_inst (Γ := [.mem d C,
        .all h (.imp (fWF K h) (.imp (gTmplS K C d h ψ) (.not ψ))), fWF K d,
        hullClos K ψ d h C u p w]) hd hu hdh huh hup huw hpd hwd hCu hψu hψbd hψbh
      ND.hyp3 ND.hyp2 ND.hyp0
    exact ND.impE (ND.impE (ND.weakenNil (gT_noWit hp hh hph hψp hψbh))
      (ND.impE (ND.impE (ND.weakenNil gT_pull) ND.hyp1)
        (ND.impE (ND.weakenNil (gT_C2_to_S kS hd hh hC hp hw hdh hCd hCh hCp hCw hpw hpd
          hph hwd hwh hψp hψw hψbd hψbh)) (ND.andER hc)))) (ND.andEL hc)

/-- `B(C) → S(C, d)` when `h = d`. -/
theorem gT_B_to_S_eq {Ax : FOFormula → Prop} {K C d : Nat} {ψ : FOFormula} :
    ND Ax [] (.imp (gTmplB K C d ψ) (gTmplS K C d d ψ)) := by
  refine ND.impI (ND.allI_free ?_ (ND.impI (ND.impI ND.hyp2)))
  intro χ hχ
  cases hχ with
  | head => simp [gTmplB, FOFormula.hasFree]
  | tail _ ht => cases ht

/-- `Seed(C) → Clos(C) → P(C)` (degenerate case `d = h`; `h` is a fresh unused variable). -/
theorem gT_clos_to_P_eq {K : Nat} {ψ : FOFormula} {d h C u p w : Nat}
    (hd : d < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCu : C ≠ u) (hCw : C ≠ w)
    (hup : u ≠ p) (huw : u ≠ w) (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hwd : w ≠ d)
    (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false) (hψw : ψ.usesVar w = false)
    (hψh : ψ.usesVar h = false) (hψbd : ψ.hasBound d = false) :
    ND ZFAx [] (.imp (hullSeed K ψ d C w) (.imp (hullClos K ψ d h C u p w) (gTmplP K C d d ψ))) :=
      by
  have hψbh : ψ.hasBound h = false := FOFormula.hasBound_eq_false_of_usesVar hψh
  refine ND.impI (ND.impI (ND.allI_free ?_ (ND.impI (ND.impI (ND.notI ?_)))))
  · intro χ hχ
    cases hχ with
    | head => exact gT_clos_hasFree_d hd hdh (Ne.symm hCd) (Ne.symm hud) (Ne.symm hpd) (Ne.symm hwd)
    | tail _ ht =>
      cases ht with
      | head => exact gT_seed_hasFree_d hd (Ne.symm hwd) (Ne.symm hCd)
      | tail _ ht => cases ht
  · have hc := gT_clos_inst (Γ := [.mem d C,
        .all d (.imp (fWF K d) (.imp (gTmplS K C d d ψ) (.not ψ))), fWF K d,
        hullClos K ψ d h C u p w, hullSeed K ψ d C w]) hd hu hdh huh hup huw hpd hwd hCu hψu
      hψbd hψbh ND.hyp3 ND.hyp2 ND.hyp0
    rw [FOFormula.subst_noop ψ hψh] at hc
    exact ND.impE (ND.impE (ND.impE (ND.weakenNil (gT_noWit_eq hp hpd hψp)) ND.hyp2)
      (ND.impE (ND.impE (ND.weakenNil gT_pull) ND.hyp1)
        (ND.impE (ND.weakenNil gT_B_to_S_eq)
          (ND.impE (ND.weakenNil (gT_seed_to_B hd hw hCd hwd (Ne.symm hCw) hψw hψbd)) gT_hyp4))))
      (ND.andEL hc)

/-! ## 4. `¬ Core` -/

theorem gT_core_neg (kS : StagesKit) (hH : HullWFStmt) {K a d h u p w : Nat} {ψ : FOFormula}
    (hψK : ψ.freshVar ≤ K) (ha : a < K) (hd : d < K) (hh : h < K) (hu : u < K) (hp : p < K)
    (hw : w < K) (hdh : d ≠ h) (had : a ≠ d) (hah : a ≠ h) (hau : a ≠ u) (hap : a ≠ p)
    (haw : a ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψa : ψ.usesVar a = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) (hψbd : ψ.hasBound d = false) (hψbh : ψ.hasBound h = false) :
    ND ZFAx [fWF K h] (.not (gTmplCore K a d h ψ)) := by
  refine ND.notI ?_
  have hull := hH [gTmplCore K a d h ψ, fWF K h] K ψ d h a u p w hψK hd hh ha hu hp hw hdh had
    hah hau hap haw hup huw hpw hud huh hpd hph hwd hwh hψa hψu hψp hψw hψbd hψbh ND.hyp1
  refine ND.exE_free (x := a) ?_ rfl hull ?_
  · intro χ hχ
    cases hχ with
    | head => simp [gTmplCore, FOFormula.hasFree]
    | tail _ ht =>
      cases ht with
      | head => exact gT_fWF_hasFree hah ha
      | tail _ ht => cases ht
  · exact ND.notE (ND.impE (ND.impE (ND.allE_same_any ND.hyp1) (ND.andEL ND.hyp0))
      (ND.impE (ND.weakenNil (gT_clos_to_P kS hd hh ha hu hp hw hdh had hah hau hap haw
        hup huw hpw hud huh hpd hph hwd hwh hψu hψp hψw hψbd hψbh)) (ND.andEL (ND.andER ND.hyp0))))
      (ND.impE (ND.weakenNil (gT_seed_to_B hd hw had hwd (Ne.symm haw) hψw hψbd))
        (ND.andER (ND.andER ND.hyp0)))

theorem gT_core_eq_hasFree {K a d h : Nat} {ψ : FOFormula} (hh : h < K) (hha : h ≠ a)
    (hhd : h ≠ d) (hψh : ψ.hasFree h = false) : (gTmplCore K a d d ψ).hasFree h = false := by
  simp [gTmplCore, gTmplP, gTmplS, gTmplSub, gTmplB, FOFormula.hasFree,
    gT_fWF_hasFree (v := a) hha hh, gT_fWF_hasFree (v := d) hhd hh, hψh,
    natEq_false_of_ne hha, natEq_false_of_ne hhd]

theorem gT_core_neg_eq (kS : StagesKit) (hH : HullWFStmt) {K a d h u p w : Nat} {ψ : FOFormula}
    (hψK : ψ.freshVar ≤ K) (ha : a < K) (hd : d < K) (hh : h < K) (hu : u < K) (hp : p < K)
    (hw : w < K) (hdh : d ≠ h) (had : a ≠ d) (hah : a ≠ h) (hau : a ≠ u) (hap : a ≠ p)
    (haw : a ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψa : ψ.usesVar a = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) (hψh : ψ.usesVar h = false) (hψbd : ψ.hasBound d = false) :
    ND ZFAx [] (.not (gTmplCore K a d d ψ)) := by
  have hψbh : ψ.hasBound h = false := FOFormula.hasBound_eq_false_of_usesVar hψh
  refine ND.notI ?_
  refine ND.exE_free (x := h) ?_ rfl (kS.nonempty [gTmplCore K a d d ψ] K h hh) ?_
  · intro χ hχ
    cases hχ with
    | head =>
      exact gT_core_eq_hasFree hh (Ne.symm hah) (Ne.symm hdh)
        (FOFormula.hasFree_eq_false_of_usesVar hψh)
    | tail _ ht => cases ht
  · have hull := hH [fWF K h, gTmplCore K a d d ψ] K ψ d h a u p w hψK hd hh ha hu hp hw hdh had
      hah hau hap haw hup huw hpw hud huh hpd hph hwd hwh hψa hψu hψp hψw hψbd hψbh ND.hyp0
    refine ND.exE_free (x := a) ?_ rfl hull ?_
    · intro χ hχ
      cases hχ with
      | head => exact gT_fWF_hasFree hah ha
      | tail _ ht =>
        cases ht with
        | head => simp [gTmplCore, FOFormula.hasFree]
        | tail _ ht => cases ht
    · exact ND.notE (ND.impE (ND.impE (ND.allE_same_any ND.hyp2) (ND.andEL ND.hyp0))
        (ND.impE (ND.impE (ND.weakenNil (gT_clos_to_P_eq hd hu hp hw hdh had hau haw hup
          huw hud huh hpd hwd hψu hψp hψw hψh hψbd)) (ND.andER (ND.andER ND.hyp0)))
          (ND.andEL (ND.andER ND.hyp0))))
        (ND.impE (ND.weakenNil (gT_seed_to_B hd hw had hwd (Ne.symm haw) hψw hψbd))
          (ND.andER (ND.andER ND.hyp0)))

/-! ## 5. The template -/

theorem gT_VN {Ax : FOFormula → Prop} {K a d h : Nat} (had : a ≠ d) (hah : a ≠ h) :
    ND Ax [] (.imp (.ne h d) (.all a (.imp (fWF K a) (.ne h d)))) := by
  refine ND.impI (ND.allI_free ?_ (ND.impI ND.hyp1))
  intro χ hχ
  cases hχ with
  | head => simp [FOFormula.hasFree, natEq_false_of_ne hah, natEq_false_of_ne had]
  | tail _ ht => cases ht

theorem gT_VM {Ax : FOFormula → Prop} {K a d h : Nat} (had : a ≠ d) (hah : a ≠ h) :
    ND Ax [] (.imp (gTmplMdh d h) (.all a (.imp (fWF K a) (gTmplMdh d h)))) := by
  refine ND.impI (ND.allI_free ?_ (ND.impI ND.hyp1))
  intro χ hχ
  cases hχ with
  | head =>
    unfold gTmplMdh
    if hdh : d = h then
      rw [ite_eq_left hdh]; rfl
    else
      rw [ite_eq_right hdh]; simp [FOFormula.hasFree, natEq_false_of_ne had, natEq_false_of_ne hah]
  | tail _ ht => cases ht

theorem gT_template_of_notCore {Ax : FOFormula → Prop} {K a d h : Nat} {ψ : FOFormula}
    (had : a ≠ d) (hah : a ≠ h) (hnc : ND Ax [fWF K h] (.not (gTmplCore K a d h ψ))) :
    ND Ax [] (.imp (fWF K h) (gTemplate K a d h ψ)) :=
  ND.impI (ND.notI (ND.notE (ND.weaken1 hnc)
    (ND.impE (ND.impE ND.hyp0 (ND.weakenNil (gT_VN had hah))) (ND.weakenNil (gT_VM had hah)))))

theorem gT_template_congr {Ax : FOFormula → Prop} {K K' a d h : Nat} {φ ψ : FOFormula}
    (hWa : ND Ax [] (.iff (fWF K a) (fWF K' a))) (hWd : ND Ax [] (.iff (fWF K d) (fWF K' d)))
    (hWh : ND Ax [] (.iff (fWF K h) (fWF K' h))) (hφ : ND Ax [] (.iff φ ψ)) :
    ND Ax [] (.iff (gTemplate K a d h φ) (gTemplate K' a d h ψ)) := by
  have hB : ND Ax [] (.iff (gTmplB K a d φ) (gTmplB K' a d ψ)) :=
    ND.allCongr_nil (ND.impCongr hWd (ND.impCongr hφ (ND.notCongr
      (ND.allCongr_nil (ND.impCongr hWd (ND.impCongr hφ (ND.iffRefl _)))))))
  have hSub : ND Ax [] (.iff (gTmplSub K a d h) (gTmplSub K' a d h)) :=
    ND.allCongr_nil (ND.impCongr hWa (ND.iffRefl _))
  have hS : ND Ax [] (.iff (gTmplS K a d h φ) (gTmplS K' a d h ψ)) :=
    ND.allCongr_nil (ND.impCongr hWh (ND.impCongr hSub hB))
  have hP : ND Ax [] (.iff (gTmplP K a d h φ) (gTmplP K' a d h ψ)) :=
    ND.allCongr_nil (ND.impCongr hWd (ND.impCongr
      (ND.allCongr_nil (ND.impCongr hWh (ND.impCongr hS (ND.notCongr hφ)))) (ND.iffRefl _)))
  have hC : ND Ax [] (.iff (gTmplCore K a d h φ) (gTmplCore K' a d h ψ)) :=
    ND.allCongr_nil (ND.impCongr hWa (ND.impCongr hP (ND.notCongr hB)))
  exact ND.notCongr (ND.impCongr
    (ND.impCongr (ND.iffRefl _) (ND.allCongr_nil (ND.impCongr hWa (ND.iffRefl _))))
    (ND.impCongr (ND.impCongr (ND.iffRefl _) (ND.allCongr_nil (ND.impCongr hWa (ND.iffRefl _))))
      hC))

/-- **The `WF`-relativized `G_B2` axiom is provable** (given `WF h`). -/
theorem gT_template_provable (kS : StagesKit) (hH : HullWFStmt) (K a d h : Nat) (φ : FOFormula)
    (had : a ≠ d) (hah : a ≠ h) (hK : max a (max d h) + 8 ≤ K)
    (hφ : ∀ v, a ≤ v → v < K → φ.hasFree v = false) :
    ND ZFAx [] (.imp (fWF K h) (gTemplate K a d h φ)) := by
  have hmA : a ≤ max a (max d h) := Nat.le_max_left _ _
  have hmD : d ≤ max a (max d h) := Nat.le_trans (Nat.le_max_left d h) (Nat.le_max_right _ _)
  have hmH : h ≤ max a (max d h) := Nat.le_trans (Nat.le_max_right d h) (Nat.le_max_right _ _)
  generalize max a (max d h) = m at hmA hmD hmH hK
  have huse : ∀ v, a ≤ v → v < K → (FOFormula.freshAlpha K φ).usesVar v = false :=
    fun v h1 h2 => FOFormula.freshAlpha_usesVar_false K v φ h2 (hφ v h1 h2)
  have hbnd : ∀ v, v < K → (FOFormula.freshAlpha K φ).hasBound v = false :=
    fun v hv => FOFormula.freshAlpha_hasBound_false K v φ hv
  have hφψ : ND ZFAx [] (.iff φ (FOFormula.freshAlpha K φ)) := ND.freshAlpha_iff K φ
  generalize FOFormula.freshAlpha K φ = ψ at huse hbnd hφψ
  obtain ⟨K', hKK', hψK'⟩ : ∃ K', K ≤ K' ∧ ψ.freshVar ≤ K' :=
    ⟨max ψ.freshVar K, Nat.le_max_right _ _, Nat.le_max_left _ _⟩
  have hcongr : ND ZFAx [] (.iff (gTemplate K a d h φ) (gTemplate K' a d h ψ)) :=
    gT_template_congr (kS.shift [] K K' a (by omega) (by omega))
      (kS.shift [] K K' d (by omega) (by omega)) (kS.shift [] K K' h (by omega) (by omega)) hφψ
  have hmain : ND ZFAx [] (.imp (fWF K' h) (gTemplate K' a d h ψ)) := by
    if hdh : d = h then
      cases hdh
      exact gT_template_of_notCore had hah (ND.weakenNil
        (gT_core_neg_eq kS hH (K := K') (a := a) (d := d) (h := m + 4) (u := m + 1) (p := m + 2)
          (w := m + 3) hψK' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
          (huse a (Nat.le_refl a) (by omega)) (huse (m + 1) (by omega) (by omega))
          (huse (m + 2) (by omega) (by omega)) (huse (m + 3) (by omega) (by omega))
          (huse (m + 4) (by omega) (by omega)) (hbnd d (by omega))))
    else
      exact gT_template_of_notCore had hah
        (gT_core_neg kS hH (K := K') (a := a) (d := d) (h := h) (u := m + 1) (p := m + 2)
          (w := m + 3) hψK' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hdh had hah (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (huse a (Nat.le_refl a) (by omega)) (huse (m + 1) (by omega) (by omega))
          (huse (m + 2) (by omega) (by omega)) (huse (m + 3) (by omega) (by omega))
          (hbnd d (by omega)) (hbnd h (by omega)))
  exact ND.impE (ND.iffER (ND.impCongr (kS.shift [] K K' h (by omega) (by omega)) hcongr)) hmain

end ConjectureMachines.Semantics.Zf173
