/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullNat

/-!
# Hull G-module I: ψ-specific macros, substitution algebra, schematic instances
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullG`)

Base `K` (user), `W := K + 60` (`fWFP` base), Rec base `K + 70`, zone `[K + 70, K + 110)`,
safe variables `e := K + 7`, `c := K + 8`.

NOTE: `fMinW` uses `fIsHierP (K + 61)` (not `K + 60`) so that its hierarchy clause matches both
`MinWitStmt` applied at base `K + 61` and the hierarchy obtained by unfolding `fWFP (K + 60) x`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- `w` is a *minimal* well-founded `ψ(·, p)`-witness: it lies in every stage containing one. -/
def fMinW (K : Nat) (ψ : FOFormulaP) (d h w p : Nat) : FOFormulaP :=
  .and (fWFP (K+60) w) (.and (psi2P ψ d h w p)
    (.all (K+1) (.imp (fIsHierP (K+61) (K+1)) (.all (K+2) (.imp (.mem (K+2) (K+1))
      (.imp (.ex (K+3) (.and (.mem (K+3) (K+2)) (psi2P ψ d h (K+3) p))) (.mem w (K+2))))))))

/-- `Y' = Y ∪ {w : ∃ u ∈ Y, ∃ p ⊆ u, MinW(w, p)}`. -/
def fPhiG (K : Nat) (ψ : FOFormulaP) (d h Y Y' : Nat) : FOFormulaP :=
  .all (K+4) (.iff (.mem (K+4) Y') (.or (.mem (K+4) Y)
    (.ex (K+5) (.and (.mem (K+5) Y) (.ex (K+6) (.and (fSubP (K+60) (K+6) (K+5)) (fMinW K ψ d h (K+4)
      (K+6))))))))

/-- Invariant: `Y` is well-founded and all its elements are `ψ`-witnesses of well-founded sets. -/
def fPinvG (K : Nat) (ψ : FOFormulaP) (d h Y : Nat) : FOFormulaP :=
  .and (fWFP (K+60) Y) (.all (K+4) (.imp (.mem (K+4) Y)
    (.ex (K+6) (.and (fWFP (K+60) (K+6)) (psi2P ψ d h (K+4) (K+6))))))

/-- Seed set: the minimal witnesses for `h`. -/
def fSeedG (K : Nat) (ψ : FOFormulaP) (d h c : Nat) : FOFormulaP :=
  .all (K+4) (.iff (.mem (K+4) c) (fMinW K ψ d h (K+4) h))

/-- The ψ-hygiene bundle. -/
structure PsiOK (K : Nat) (ψ : FOFormulaP) (d h : Nat) : Prop where
  fresh : ψ.freshVar ≤ K
  hd : d < K
  hh : h < K
  dh : d ≠ h
  bd : ψ.hasBound d = false
  bh : ψ.hasBound h = false

namespace GH

open H

/-! ## Substitution algebra -/

theorem ite_chain (u x a y : Nat) (hu : u ≠ a) :
    (if (if u = x then a else u) = a then y else (if u = x then a else u)) =
      (if u = x then y else u) := by
  if h : u = x then simp only [ite_eq_left h, ↓reduceIte] else simp only [ite_eq_right h,
    ite_eq_right hu]

theorem subst_chain {x a y : Nat} :
    ∀ (φ : FOFormulaP), φ.usesVar a = false → (φ.subst x a).subst a y = φ.subst x y
  | .bot, _ => rfl
  | .eq u v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst, ite_chain u x a y (Ne.symm h.1), ite_chain v x a y (Ne.symm h.2)]
  | .mem u v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst, ite_chain u x a y (Ne.symm h.1), ite_chain v x a y (Ne.symm h.2)]
  | .pred p xs hok, h => by
    simp only [FOFormulaP.usesVar] at h
    simp only [FOFormulaP.subst]
    congr 1
    clear hok
    induction xs with
    | nil => rfl
    | cons u us ih =>
      simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff,
        FOFormulaP.natEq_eq_false_iff] at h
      simp only [FOFormulaP.listSubst_cons, ite_chain u x a y (Ne.symm h.1), ih h.2]
  | .imp φ ψ, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at h
    simp only [FOFormulaP.subst, subst_chain φ h.1, subst_chain ψ h.2]
  | .all z φ, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hz : z = x then
      simp only [FOFormulaP.subst, ite_eq_left hz, ite_eq_right (Ne.symm h.1),
        FOFormulaP.subst_noop φ h.2]
    else
      simp only [FOFormulaP.subst, ite_eq_right hz, ite_eq_right (Ne.symm h.1), subst_chain φ h.2]

theorem ite_comm (u x1 y1 x2 y2 : Nat) (h12 : x1 ≠ x2) (hy1 : y1 ≠ x2) (hy2 : y2 ≠ x1) :
    (if (if u = x1 then y1 else u) = x2 then y2 else (if u = x1 then y1 else u)) =
      (if (if u = x2 then y2 else u) = x1 then y1 else (if u = x2 then y2 else u)) := by
  if h1 : u = x1 then
    have h2 : u ≠ x2 := fun h => h12 (h1.symm.trans h)
    simp only [ite_eq_left h1, ite_eq_right hy1, ite_eq_right h2]
  else if h2 : u = x2 then
    simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right hy2]
  else
    simp only [ite_eq_right h1, ite_eq_right h2]

theorem subst_comm {x1 y1 x2 y2 : Nat} (h12 : x1 ≠ x2) (hy1 : y1 ≠ x2) (hy2 : y2 ≠ x1) :
    ∀ φ : FOFormulaP, (φ.subst x1 y1).subst x2 y2 = (φ.subst x2 y2).subst x1 y1
  | .bot => rfl
  | .eq u v => by
    simp only [FOFormulaP.subst, ite_comm u x1 y1 x2 y2 h12 hy1 hy2,
      ite_comm v x1 y1 x2 y2 h12 hy1 hy2]
  | .mem u v => by
    simp only [FOFormulaP.subst, ite_comm u x1 y1 x2 y2 h12 hy1 hy2,
      ite_comm v x1 y1 x2 y2 h12 hy1 hy2]
  | .pred p xs hok => by
    simp only [FOFormulaP.subst]
    congr 1
    clear hok
    induction xs with
    | nil => rfl
    | cons u us ih =>
      simp only [FOFormulaP.listSubst_cons, ite_comm u x1 y1 x2 y2 h12 hy1 hy2, ih]
  | .imp φ ψ => by
    simp only [FOFormulaP.subst, subst_comm h12 hy1 hy2 φ, subst_comm h12 hy1 hy2 ψ]
  | .all z φ => by
    if hz1 : z = x1 then
      have hz2 : z ≠ x2 := fun h => h12 (hz1.symm.trans h)
      simp only [FOFormulaP.subst, ite_eq_left hz1, ite_eq_right hz2]
    else if hz2 : z = x2 then
      simp only [FOFormulaP.subst, ite_eq_right hz1, ite_eq_left hz2]
    else
      simp only [FOFormulaP.subst, ite_eq_right hz1, ite_eq_right hz2, subst_comm h12 hy1 hy2 φ]

theorem freshVar_subst_le {x y : Nat} :
    ∀ φ : FOFormulaP, (φ.subst x y).freshVar ≤ max φ.freshVar (y + 1)
  | .bot => Nat.zero_le _
  | .eq u v => by
    simp only [FOFormulaP.subst, FOFormulaP.freshVar]
    split <;> split <;> omega
  | .mem u v => by
    simp only [FOFormulaP.subst, FOFormulaP.freshVar]
    split <;> split <;> omega
  | .pred p xs hok => by
    simp only [FOFormulaP.subst, FOFormulaP.freshVar]
    clear hok
    induction xs with
    | nil => exact Nat.zero_le _
    | cons u us ih =>
      simp only [FOFormulaP.listSubst_cons, FOFormulaP.listFreshVar]
      split <;> omega
  | .imp φ ψ => by
    have h1 := freshVar_subst_le (x := x) (y := y) φ
    have h2 := freshVar_subst_le (x := x) (y := y) ψ
    simp only [FOFormulaP.subst, FOFormulaP.freshVar]
    omega
  | .all z φ => by
    have h1 := freshVar_subst_le (x := x) (y := y) φ
    simp only [FOFormulaP.subst]
    split
    · simp only [FOFormulaP.freshVar]; omega
    · simp only [FOFormulaP.freshVar]; omega

/-! ## `psi2P` lemmas -/

variable {K : Nat} {ψ : FOFormulaP} {d h : Nat}

theorem psi_usesVar (hψ : PsiOK K ψ d h) {v : Nat} (hv : K ≤ v) : ψ.usesVar v = false :=
  FOFormulaP.usesVar_of_ge_freshVar ψ (Nat.le_trans hψ.fresh hv)

theorem psi_hasBound (hψ : PsiOK K ψ d h) {v : Nat} (hv : K ≤ v) : ψ.hasBound v = false :=
  FOFormulaP.hasBound_eq_false_of_usesVar (psi_usesVar hψ hv)

theorem psi2_usesVar (hψ : PsiOK K ψ d h) {a b v : Nat} (hv : K ≤ v) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2P ψ d h a b).usesVar v = false :=
  FOFormulaP.usesVar_subst_ne hb _ (FOFormulaP.usesVar_subst_ne ha _ (psi_usesVar hψ hv))

theorem psi2_hasBound (a b v : Nat) : (psi2P ψ d h a b).hasBound v = ψ.hasBound v := by
  unfold psi2P; rw [FOFormulaP.hasBound_subst, FOFormulaP.hasBound_subst]

theorem psi2_hasBound_ge (hψ : PsiOK K ψ d h) {a b v : Nat} (hv : K ≤ v) :
    (psi2P ψ d h a b).hasBound v = false := by
  rw [psi2_hasBound]; exact psi_hasBound hψ hv

theorem psi2_hasFree (hψ : PsiOK K ψ d h) {a b v : Nat} (hv : K ≤ v) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2P ψ d h a b).hasFree v = false :=
  FOFormulaP.hasFree_eq_false_of_usesVar (psi2_usesVar hψ hv ha hb)

theorem psi2_noop (hψ : PsiOK K ψ d h) {a b x y : Nat} (hx : K ≤ x) (ha : x ≠ a) (hb : x ≠ b) :
    (psi2P ψ d h a b).subst x y = psi2P ψ d h a b :=
  FOFormulaP.subst_noop _ (psi2_usesVar hψ hx ha hb)

theorem psi2_sub1 (hψ : PsiOK K ψ d h) {a b y : Nat} (ha : K ≤ a) (hab : a ≠ b) (hy : y ≠ h) :
    (psi2P ψ d h a b).subst a y = psi2P ψ d h y b := by
  have hh := hψ.hh
  unfold psi2P
  rw [subst_comm (x1 := h) (y1 := b) (x2 := a) (y2 := y) (by omega) (Ne.symm hab) hy]
  rw [subst_chain ψ (psi_usesVar hψ ha)]

theorem psi2_sub2 (hψ : PsiOK K ψ d h) {a b y : Nat} (hb : K ≤ b) (hab : a ≠ b) :
    (psi2P ψ d h a b).subst b y = psi2P ψ d h a y := by
  unfold psi2P
  rw [subst_chain _ (FOFormulaP.usesVar_subst_ne (Ne.symm hab) ψ (psi_usesVar hψ hb))]

theorem psi2_fresh (hψ : PsiOK K ψ d h) {a b K' : Nat} (ha : a < K') (hb : b < K') (hK : K ≤ K') :
    (psi2P ψ d h a b).freshVar ≤ K' := by
  unfold psi2P
  have h1 := freshVar_subst_le (x := h) (y := b) (ψ.subst d a)
  have h2 := freshVar_subst_le (x := d) (y := a) ψ
  have := hψ.fresh
  omega

/-! ## `WF` kit facts at arbitrary variables (outside the `fWFP` binder block) -/

def wfElemAny (kS : StagesKitP) (Γ : List FOFormulaP) (K x y : Nat)
    (hx : x < K + 60 ∨ K + 65 ≤ x) (hy : y < K + 60 ∨ K + 65 ≤ y)
    (hx50 : x ≠ K + 50) (hx51 : x ≠ K + 51) :
    NDP ZFAxP Γ (.imp (fWFP (K + 60) x) (.imp (.mem y x) (fWFP (K + 60) y))) := by
  have base := kS.elem [] (K + 60) (K + 50) (K + 51) (by omega) (by omega) (by omega)
  have g : NDP ZFAxP [] (.all (K + 50) (.all (K + 51) (.imp (fWFP (K + 60) (K + 50))
      (.imp (.mem (K + 51) (K + 50)) (fWFP (K + 60) (K + 51)))))) :=
    allI (by hyg) (allI (by hyg) base)
  refine ofNil ?_
  have g1 : NDP ZFAxP [] (.all (K + 51) (.imp (fWFP (K + 60) x)
      (.imp (.mem (K + 51) x) (fWFP (K + 60) (K + 51))))) :=
    allE' (x := K + 50) (y := x) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP])
      (by hyg [fWFP, fIsHierP, fRegOnP, fSubP]) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP]) g
  exact allE' (x := K + 51) (y := y) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP])
    (by hyg [fWFP, fIsHierP, fRegOnP, fSubP]) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP]) g1

def wfSetAny (kS : StagesKitP) (Γ : List FOFormulaP) (K c u : Nat)
    (hc : c < K + 60 ∨ K + 65 ≤ c) (hc50 : c ≠ K + 50) (hcu : c ≠ u) (hu : u < K + 60)
    (hu50 : u ≠ K + 50) :
    NDP ZFAxP Γ (.imp (.all u (.imp (.mem u c) (fWFP (K + 60) u))) (fWFP (K + 60) c)) := by
  have base := kS.set [] (K + 60) (K + 50) u (by omega) hu (Ne.symm hu50)
  have g : NDP ZFAxP [] (.all (K + 50) (.imp (.all u (.imp (.mem u (K + 50)) (fWFP (K + 60) u)))
      (fWFP (K + 60) (K + 50)))) := allI (by hyg) base
  refine ofNil ?_
  exact allE' (x := K + 50) (y := c) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP])
    (by hyg [fWFP, fIsHierP, fRegOnP, fSubP]) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP]) g

/-! ## Schematic instances (G1, G2) -/

/-- G1. -/
def phiSch (hψ : PsiOK K ψ d h) : Sch2 (K+70) (K+110) (K+7) (K+8) where
  f := fPhiG K ψ d h
  subst := by
    intro a b x y ha hb hx1 hx2 hy
    have hK := hψ.fresh
    hyg [fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_noop hψ]
  bound := by
    intro a b v ha hb hv
    hyg [fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ]
  free := by
    intro a b v ha hb hv1 hv2 hva hvb
    hyg [fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]

/-- G2. -/
def pinvSch (hψ : PsiOK K ψ d h) : Sch1 (K+70) (K+110) (K+7) (K+8) where
  f := fPinvG K ψ d h
  subst := by
    intro a x y ha hx1 hx2 hy
    hyg [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, psi2_noop hψ]
  bound := by
    intro a v ha hv
    hyg [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ]
  free := by
    intro a v ha hv1 hv2 hva
    hyg [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]

end GH

end ConjectureMachines.Semantics.PA.Zf173.HullP
