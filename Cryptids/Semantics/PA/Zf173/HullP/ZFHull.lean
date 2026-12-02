/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullRec3
public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullG2
public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullTransport

/-!
# The `WF`-relativized `G_B2` hull (`Cryptids.Semantics.PA.Zf173.HullP.ZFHull`)

`theorem hullWF (kB : BasicSetsKitP) (kS : StagesKitP) : HullWFStmtP`.

Construction (base `K`, `W = K+60`, recursion base `B = K+70`): Zermelo naturals `N = K+9`,
`e = K+7 = ∅`, seed `c = K+8 = {minimal ψ(·,h)-witnesses}`, canonical step
`Φ(Y, Y') :⇔ Y' = Y ∪ {minimal ψ(·,p)-witnesses : p ⊆ u ∈ Y}`, orbit `Q = K+104` (by recursion on
`N`), hull `C = ⋃ Q`; finally transport `fWFP (K+60) ↦ fWFP K`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- `hyg` with an extra `assumption` discharger. -/
local syntax "hygA" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

local macro_rules
  | `(tactic| hygA) => `(tactic| hygA [])
  | `(tactic| hygA [$xs,*]) => `(tactic| (simp (disch := first | odisch | assumption) only
      [FOFormulaP.not, FOFormulaP.or, FOFormulaP.and, FOFormulaP.iff, FOFormulaP.ex,
      FOFormulaP.subst, FOFormulaP.hasBound, FOFormulaP.hasFree, FOFormulaP.usesVar, natEq,
        ite_eq_left,
      ite_eq_right, ↓reduceIte, Bool.or_false, Bool.false_or, Bool.or_self, Bool.and_true,
        Bool.true_and,
      Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_self,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, true_and,
      and_self, implies_true, Bool.true_or, Bool.or_true, Bool.not_eq_true', Bool.false_eq_true,
      $xs,*]))

namespace HF

open H GH

variable {K : Nat} {ψ : FOFormulaP} {d h : Nat}

theorem psi2_usesVar_small {a b v : Nat} (hψv : ψ.usesVar v = false) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2P ψ d h a b).usesVar v = false :=
  FOFormulaP.usesVar_subst_ne hb _ (FOFormulaP.usesVar_subst_ne ha _ hψv)

theorem psi2_hasFree_small {a b v : Nat} (hψv : ψ.usesVar v = false) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2P ψ d h a b).hasFree v = false :=
  FOFormulaP.hasFree_eq_false_of_usesVar (psi2_usesVar_small hψv ha hb)

theorem psi2_sub1_small {a b y : Nat} (ha : ψ.usesVar a = false) (hah : h ≠ a) (hba : b ≠ a)
    (hyh : y ≠ h) : (psi2P ψ d h a b).subst a y = psi2P ψ d h y b := by
  unfold psi2P
  rw [GH.subst_comm hah hba hyh, GH.subst_chain ψ ha]

theorem psi_hasFree_ge (hψ : PsiOK K ψ d h) {v : Nat} (hv : K ≤ v) : ψ.hasFree v = false :=
  FOFormulaP.hasFree_eq_false_of_usesVar (psi_usesVar hψ hv)

theorem psi_subst_hasFree_ge (hψ : PsiOK K ψ d h) {u v : Nat} (hu : u < K) (hv : K ≤ v) :
    (ψ.subst d u).hasFree v = false :=
  FOFormulaP.hasFree_subst_ne (by omega) ψ (psi_hasFree_ge hψ hv)

/-- `C = ⋃ Q` gives `WF(C)` from the invariant. -/
def hullWFPart (kS : StagesKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) (C : Nat)
    (hC : C < K) :
    NDP ZFAxP Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
      (.imp (.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))
        (fWFP (K+60) C))) := by
  refine ofNil (.impI (.impI ?_))
  have ws := wfSetAny kS [.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
    .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] K C (K+10)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
  refine mp ws (allI (by hygA [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ])
    (.impI ?_))
  have u1 : NDP ZFAxP [.mem (K+10) C,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.iff (.mem (K+10) C) (.ex (K+106) (.and (.mem (K+10) (K+106)) (.mem (K+106) (K+104))))) :=
    allE' (x := K+105) (y := K+10) (by hygs) (by hygs) (by hygs) NDP.hyp2
  refine exE (by hygA [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ])
    (by hygs [fWFP, fIsHierP, fRegOnP, fSubP]) (mp (NDP.iffEL u1) NDP.hyp0) ?_
  have i1 : NDP ZFAxP [.and (.mem (K+10) (K+106)) (.mem (K+106) (K+104)), .mem (K+10) C,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (fPinvG K ψ d h (K+106)) :=
    mp (allE' (x := K+107) (y := K+106)
      (by hygA [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound, GH.psi_hasBound hψ])
      (by hygA [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound, GH.psi_hasBound hψ])
      (by hygA [fPinvG, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ]) NDP.hyp2)
        (NDP.andER NDP.hyp0)
  exact mp2 (wfElemAny kS _ K (K+106) (K+10) (by odisch) (by odisch) (by odisch) (by odisch))
    (NDP.andEL i1) (NDP.andEL NDP.hyp0)

/-- Seed clause. -/
def hullSeedPart (kS : StagesKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) (C w : Nat)
    (hC : C < K) (hw : w < K) (hCw : C ≠ w) (_hwd : w ≠ d) (_hwh : w ≠ h)
    (hψw : ψ.usesVar w = false) (_hψC : ψ.usesVar C = false) :
    NDP ZFAxP Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
      (.imp (.mem (K+8) (K+104)) (.imp (fSeedG K ψ d h (K+8)) (hullSeedP (K+60) ψ d C w)))) := by
  have hbw : ψ.hasBound w = false := FOFormulaP.hasBound_eq_false_of_usesVar hψw
  have hd := hψ.hd
  have hh := hψ.hh
  have hu4 : (ψ.subst d w).usesVar (K+4) = false :=
    FOFormulaP.usesVar_subst_ne (by odisch) ψ (GH.psi_usesVar hψ (by odisch))
  have e4 : psi2P ψ d h (K+4) h = ψ.subst d (K+4) := by unfold psi2P; rw [FOFormulaP.subst_self]
  refine ofNil (.impI (.impI (.impI ?_)))
  unfold hullSeedP
  refine .impI ?_
  have E' : NDP ZFAxP [.ex w (.and (fWFP (K+60) w) (ψ.subst d w)), fSeedG K ψ d h (K+8),
      .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.ex (K+4) (.and (fWFP (K+60) (K+4)) (psi2P ψ d h (K+4) h))) := by
    rw [e4]
    exact exRen (x := w) (y := K+4)
      (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, FOFormulaP.hasBound_subst, hbw])
      (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, hu4])
        (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, GH.subst_chain ψ hψw])
      NDP.hyp0
  refine exE (by hygA [fSeedG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi_subst_hasFree_ge hψ,
      psi_hasFree_ge hψ, GH.psi2_hasFree hψ])
    (by hygA [fWFP, fIsHierP, fRegOnP, fSubP, psi_subst_hasFree_ge hψ, psi_hasFree_ge hψ])
    (mp (minWEx kS hψ _ h hh) E') ?_
  -- ctx [MW, E, SeedC, cQ, Uc]
  have inc : NDP ZFAxP [fMinW K ψ d h (K+4) h, .ex w (.and (fWFP (K+60) w) (ψ.subst d w)),
      fSeedG K ψ d h (K+8), .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (.mem (K+4) (K+8)) :=
    mp (NDP.iffER (NDP.allE_same_any (φ := .iff (.mem (K+4) (K+8)) (fMinW K ψ d h (K+4) h))
      NDP.hyp2))
      NDP.hyp0
  have u1 : NDP ZFAxP [fMinW K ψ d h (K+4) h, .ex w (.and (fWFP (K+60) w) (ψ.subst d w)),
      fSeedG K ψ d h (K+8), .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.iff (.mem (K+4) C) (.ex (K+106) (.and (.mem (K+4) (K+106)) (.mem (K+106) (K+104))))) :=
    allE' (x := K+105) (y := K+4) (by hygs) (by hygs) (by hygs) hyp4
  have inC := mp (NDP.iffER u1) (exI' (x := K+106) (y := K+8) (by hygs) (by hygs) (by hygs)
    (NDP.andI inc NDP.hyp3))
  have ps : NDP ZFAxP [fMinW K ψ d h (K+4) h, .ex w (.and (fWFP (K+60) w) (ψ.subst d w)),
      fSeedG K ψ d h (K+8), .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (ψ.subst d (K+4)) :=
    e4 ▸ NDP.andEL (NDP.andER NDP.hyp0)
  exact exI' (x := w) (y := K+4)
    (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, FOFormulaP.hasBound_subst, hbw])
    (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, FOFormulaP.hasBound_subst, GH.psi_hasBound hψ])
    (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, GH.subst_chain ψ hψw])
    (NDP.andI (NDP.andEL NDP.hyp0) (NDP.andI inC ps))


set_option maxHeartbeats 16000000 in
-- large proof term elaboration
/-- Closure clause. -/
def hullClosPart (kB : BasicSetsKitP) (kS : StagesKitP) (hψ : PsiOK K ψ d h)
    (Γ : List FOFormulaP) (C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w)
    (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (_hψC : ψ.usesVar C = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) :
    NDP ZFAxP Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
          (.imp (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))))
          (.imp (.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))
      (hullClosP (K+60) ψ d h C u p w)))) := by
  have hbu : ψ.hasBound u = false := FOFormulaP.hasBound_eq_false_of_usesVar hψu
  have hbp : ψ.hasBound p = false := FOFormulaP.hasBound_eq_false_of_usesVar hψp
  have hbw : ψ.hasBound w = false := FOFormulaP.hasBound_eq_false_of_usesVar hψw
  have hd := hψ.hd
  have hh := hψ.hh
  refine ofNil (.impI (.impI (.impI ?_)))
  unfold hullClosP
  refine allI
    (by
      hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
        psi2_hasFree_small])
    (.impI (.impI ?_))
  have u1 : NDP ZFAxP [FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.iff (.mem u C) (.ex (K+106) (.and (.mem u (K+106)) (.mem (K+106) (K+104))))) :=
    allE' (x := K+105) (y := u) (by hygs) (by hygs) (by hygs) hyp4
  refine exE
    (by
      hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
        psi2_hasFree_small])
    (by
      hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
        psi2_hasFree_small])
    (mp (NDP.iffEL u1) NDP.hyp0) ?_
  have i1 : NDP ZFAxP [.and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (fPinvG K ψ d h
          (K+106)) :=
    mp (allE' (x := K+107) (y := K+106)
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
          GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
      NDP.hyp3)
      (NDP.andER NDP.hyp0)
  refine NDP.andI ?_ ?_
  · have a1 : NDP ZFAxP [.and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (.imp (.mem u (K+106))
        (.ex (K+6) (.and (fWFP (K+60) (K+6)) (psi2P ψ d h u (K+6))))) :=
      allE' (x := K+4) (y := u)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
            GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
        (NDP.andER i1)
    exact exRen (x := K+6) (y := p)
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by hygA [fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar_small])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
            GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
      (mp a1 (NDP.andEL NDP.hyp0))
  · refine allI
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (.impI (.impI (.impI ?_)))
    have E' : NDP ZFAxP [.ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.ex (K+4) (.and (fWFP (K+60) (K+4)) (psi2P ψ d h (K+4) p))) :=
      exRen (x := w) (y := K+4)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by hygA [fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_usesVar hψ])
          (by
            hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
              GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
          NDP.hyp0
    refine exE
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (mp (minWEx kS hψ _ p hp) E') ?_
    refine exE
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (phiTotal kB hψ _ (K+106) (K+107) (by odisch) (by odisch) (by odisch)) ?_
    have ph4 : NDP ZFAxP [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.iff (.mem (K+4) (K+107)) (.or (.mem (K+4) (K+106))
          (.ex (K+5) (.and (.mem (K+5) (K+106))
            (.ex (K+6) (.and (fSubP (K+60) (K+6) (K+5)) (fMinW K ψ d h (K+4) (K+6)))))))) :=
      NDP.allE_same_any NDP.hyp0
    have w1 : NDP ZFAxP [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.ex (K+6) (.and (fSubP (K+60) (K+6) u) (fMinW K ψ d h (K+4) (K+6)))) :=
      exI' (x := K+6) (y := p)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
            GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
        (NDP.andI NDP.hyp3 NDP.hyp1)
    have w2 : NDP ZFAxP [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.ex (K+5) (.and (.mem (K+5) (K+106))
          (.ex (K+6) (.and (fSubP (K+60) (K+6) (K+5)) (fMinW K ψ d h (K+4) (K+6)))))) :=
      exI' (x := K+5) (y := u)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
            GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
        (NDP.andI (NDP.andEL hyp5) w1)
    have in1 := mp (NDP.iffER ph4) (NDP.orIR w2)
    have q1 : NDP ZFAxP [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
          (.imp (.mem (K+106) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+106) (K+108)) (.mem (K+108) (K+104))))) :=
      allE' (x := K+107) (y := K+106)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
            GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
        hyp9
    have q2 : NDP ZFAxP [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
          (.imp (fPhiG K ψ d h (K+106) (K+107)) (.mem (K+107) (K+104))) :=
      allE' (x := K+108) (y := K+107)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
            GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
        (mp q1 (NDP.andER hyp5))
    have Q107 := mp q2 NDP.hyp0
    have u4 : NDP ZFAxP [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWFP (K+60) w) (psi2P ψ d h w p)),
      fSubP (K+60) p u,
      fWFP (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormulaP.mem u C,
      fWFP (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.iff (.mem (K+4) C) (.ex (K+106) (.and (.mem (K+4) (K+106)) (.mem (K+106) (K+104))))) :=
      allE' (x := K+105) (y := K+4) (by hygs) (by hygs) (by hygs) hyp10
    have inC := mp (NDP.iffER u4) (exI' (x := K+106) (y := K+107) (by hygs) (by hygs) (by hygs)
      (NDP.andI in1 Q107))
    exact exI' (x := w) (y := K+4)
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_noop hψ,
          GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
      (NDP.andI (NDP.andEL NDP.hyp1) (NDP.andI inC (NDP.andEL (NDP.andER NDP.hyp1))))

/-- The hull at base `K + 60`. -/
def hullCore (kB : BasicSetsKitP) (kS : StagesKitP) (hψ : PsiOK K ψ d h)
    (Γ : List FOFormulaP) (C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (_hCd : C ≠ d) (hCh : C ≠ h)
    (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w)
    (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψC : ψ.usesVar C = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) :
    NDP ZFAxP Γ (.imp (fWFP (K+60) h) (.ex C (.and (fWFP (K+60) C)
      (.and (hullClosP (K+60) ψ d h C u p w) (hullSeedP (K+60) ψ d C w))))) := by
  have hd := hψ.hd
  have hh := hψ.hh
  refine ofNil (.impI ?_)
  refine exE (by hygs [fWFP, fIsHierP, fRegOnP, fSubP])
    (by hygA [hullClosP, hullSeedP, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
      psi_subst_hasFree_ge hψ, psi_hasFree_ge hψ])
    (kB.empty [fWFP (K+60) h] (K+7) (K+109) (by odisch)) ?_
  refine exE (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, fEmpty])
    (by hygA [hullClosP, hullSeedP, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
      psi_subst_hasFree_ge hψ, psi_hasFree_ge hψ])
    (natEx kB [fEmpty (K+7) (K+109), fWFP (K+60) h] (K+70) (K+9) (K+7) (by odisch) (by odisch)
      (by odisch)) ?_
  refine exE (by hygs [fWFP, fIsHierP, fRegOnP, fSubP, fEmpty, fNatB, fIndB, fSing])
    (by hygA [hullClosP, hullSeedP, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
      psi_subst_hasFree_ge hψ, psi_hasFree_ge hψ])
    (mp (seedEx kB hψ _) NDP.hyp2) ?_
  -- ctx [SeedC, Nat, E, WFh]
  have Pc := mp2 (seedInv kS hψ [fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70),
    fEmpty (K+7) (K+109), fWFP (K+60) h]) NDP.hyp3 NDP.hyp0
  have hrec := mp5 (recMain kB [fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70),
    fEmpty (K+7) (K+109), fWFP (K+60) h] (K+70) (K+9) (K+7) (K+8) (by odisch) (by odisch)
    (by odisch) (by odisch) (by odisch) (by odisch) (phiSch hψ) (pinvSch hψ)) NDP.hyp1 NDP.hyp2
    (phiFunc kB hψ _) Pc (presInv kS hψ _)
  have hrec' : NDP ZFAxP [fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70),
      fEmpty (K+7) (K+109), fWFP (K+60) h]
      (.ex (K+104) (.and (.mem (K+8) (K+104)) (.and (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104)))))) (.all (K+107)
          (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))))) := hrec
  refine exE (by hygA [fSeedG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, fEmpty, fNatB, fIndB, fSing,
      GH.psi2_hasFree hψ])
    (by hygA [hullClosP, hullSeedP, fWFP, fIsHierP, fRegOnP, fSubP, GH.psi2_hasFree hψ,
      psi_subst_hasFree_ge hψ, psi_hasFree_ge hψ]) hrec' ?_
  have un := kB.union [.and (.mem (K+8) (K+104)) (.and (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104)))))) (.all (K+107)
          (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))),
    fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70), fEmpty (K+7) (K+109), fWFP (K+60) h]
    (K+104) C (K+105) (K+106) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
      (by odisch)
  refine exE (by hygA [fPinvG, fPhiG, fSeedG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, fEmpty, fNatB,
      fIndB, fSing, GH.psi2_hasFree hψ, psi2_hasFree_small]) (by hygs) un ?_
  refine NDP.exI_same (NDP.andI ?_ (NDP.andI ?_ ?_))
  · exact mp2 (hullWFPart kS hψ _ C hC) NDP.hyp0 (NDP.andER (NDP.andER NDP.hyp1))
  · exact mp3 (hullClosPart kB kS hψ _ C u p w hC hu hp hw hCu hCp hCw hup huw hpw hud huh hpd
      hph hwd hwh hψC hψu hψp hψw) NDP.hyp0 (NDP.andEL (NDP.andER NDP.hyp1))
      (NDP.andER (NDP.andER NDP.hyp1))
  · exact mp3 (hullSeedPart kS hψ _ C w hC hw hCw hwd hwh hψw hψC) NDP.hyp0 (NDP.andEL NDP.hyp1)
      NDP.hyp2

end HF

abbrev HullWFStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K : Nat) (ψ : FOFormulaP) (d h C u p w : Nat),
    ψ.freshVar ≤ K → d < K → h < K → C < K → u < K → p < K → w < K →
    d ≠ h → C ≠ d → C ≠ h → C ≠ u → C ≠ p → C ≠ w → u ≠ p → u ≠ w → p ≠ w →
    u ≠ d → u ≠ h → p ≠ d → p ≠ h → w ≠ d → w ≠ h →
    ψ.usesVar C = false → ψ.usesVar u = false → ψ.usesVar p = false → ψ.usesVar w = false →
    ψ.hasBound d = false → ψ.hasBound h = false →
    NDP ZFAxP Γ (fWFP K h) →
    NDP ZFAxP Γ (.ex C (.and (fWFP K C) (.and (hullClosP K ψ d h C u p w) (hullSeedP K ψ d C w))))

/-- **The `WF`-relativized `G_B2` hull exists** (Foundation-free ZF, constructive meta-theory). -/
def hullWF (kB : BasicSetsKitP) (kS : StagesKitP) : HullWFStmtP := by
  intro Γ K ψ d h C u p w hfr hd hh hC hu hp hw hdh hCd hCh hCu hCp hCw hup huw hpw hud huh hpd
    hph hwd hwh hψC hψu hψp hψw hbd hbh hWF
  have hψ : PsiOK K ψ d h := ⟨hfr, hd, hh, hdh, hbd, hbh⟩
  have hW : NDP ZFAxP Γ (fWFP (K+60) h) :=
    H.mp (NDP.iffEL (kS.shift Γ K (K+60) h hh (by odisch))) hWF
  have core := H.mp (HF.hullCore kB kS hψ Γ C u p w hC hu hp hw hCd hCh hCu hCp hCw hup huw hpw
    hud huh hpd hph hwd hwh hψC hψu hψp hψw) hW
  exact H.mp (H.hullTransport kS Γ K (K+60) (by odisch) ψ d h C u p w hC hu hp hw) core


/-! ## Closed Schematic Hull Witness `d_hull0` (`K₀ = 200, ψ₀ = .pred 0 [190, 191]`) -/

def k0 : Nat := 200
def d0 : Nat := 190
def h0 : Nat := 191
def C0 : Nat := 192
def u0 : Nat := 193
def p0 : Nat := 194
def w0 : Nat := 195
def psi0 : FOFormulaP := .pred 0 [d0, h0]

def d_hull0 : NDP ZFAxP [fWFP k0 h0]
    (.ex C0 (.and (fWFP k0 C0) (.and (hullClosP k0 psi0 d0 h0 C0 u0 p0 w0)
      (hullSeedP k0 psi0 d0 C0 w0)))) :=
  hullWF basicSetsKitP (stagesKitP basicSetsKitP) [fWFP k0 h0] k0 psi0 d0 h0 C0 u0 p0 w0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    NDP.hyp0

theorem d_hull0_predLenOK : d_hull0.predLenOK = true := NDP.predLenOK_always d_hull0

end ConjectureMachines.Semantics.PA.Zf173.HullP
