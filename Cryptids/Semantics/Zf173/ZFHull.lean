/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullRec3
public import Cryptids.Semantics.Zf173.ZFHullG2
public import Cryptids.Semantics.Zf173.ZFHullTransport

/-!
# The `WF`-relativized `G_B2` hull (`Cryptids.Semantics.Zf173.ZFHull`)

`theorem hullWF (kB : BasicSetsKit) (kS : StagesKit) : HullWFStmt`.

Construction (base `K`, `W = K+60`, recursion base `B = K+70`): Zermelo naturals `N = K+9`,
`e = K+7 = ∅`, seed `c = K+8 = {minimal ψ(·,h)-witnesses}`, canonical step
`Φ(Y, Y') :⇔ Y' = Y ∪ {minimal ψ(·,p)-witnesses : p ⊆ u ∈ Y}`, orbit `Q = K+104` (by recursion on
`N`), hull `C = ⋃ Q`; finally transport `fWF (K+60) ↦ fWF K`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- `hyg` with an extra `assumption` discharger. -/
local syntax "hygA" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

local macro_rules
  | `(tactic| hygA) => `(tactic| hygA [])
  | `(tactic| hygA [$xs,*]) => `(tactic| (simp (disch := first | odisch | assumption) only
      [FOFormula.subst, FOFormula.hasBound, FOFormula.hasFree, FOFormula.usesVar, natEq,
        ite_eq_left,
      ite_eq_right, ↓reduceIte, Bool.or_false, Bool.false_or, Bool.or_self, Bool.and_true,
        Bool.true_and,
      Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_self,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, true_and,
      and_self, implies_true, Bool.true_or, Bool.or_true, Bool.not_eq_true', Bool.false_eq_true,
      $xs,*]))

namespace HF

open H GH

variable {K : Nat} {ψ : FOFormula} {d h : Nat}

theorem psi2_usesVar_small {a b v : Nat} (hψv : ψ.usesVar v = false) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2 ψ d h a b).usesVar v = false :=
  FOFormula.usesVar_subst_ne hb _ (FOFormula.usesVar_subst_ne ha _ hψv)

theorem psi2_hasFree_small {a b v : Nat} (hψv : ψ.usesVar v = false) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2 ψ d h a b).hasFree v = false :=
  FOFormula.hasFree_eq_false_of_usesVar (psi2_usesVar_small hψv ha hb)

theorem psi2_sub1_small {a b y : Nat} (ha : ψ.usesVar a = false) (hah : h ≠ a) (hba : b ≠ a)
    (hyh : y ≠ h) : (psi2 ψ d h a b).subst a y = psi2 ψ d h y b := by
  unfold psi2
  rw [GH.subst_comm hah hba hyh, GH.subst_chain ψ ha]

theorem psi_hasFree_ge (hψ : PsiOK K ψ d h) {v : Nat} (hv : K ≤ v) : ψ.hasFree v = false :=
  FOFormula.hasFree_eq_false_of_usesVar (psi_usesVar hψ hv)

/-- `C = ⋃ Q` gives `WF(C)` from the invariant. -/
theorem hullWFPart (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (C : Nat)
    (hC : C < K) :
    ND ZFAx Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
      (.imp (.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))
        (fWF (K+60) C))) := by
  refine ofNil (.impI (.impI ?_))
  have ws := wfSetAny kS [.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
    .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] K C (K+10)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
  refine mp ws (allI (by hygA [fPinvG, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ]) (.impI ?_))
  have u1 : ND ZFAx [.mem (K+10) C,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.iff (.mem (K+10) C) (.ex (K+106) (.and (.mem (K+10) (K+106)) (.mem (K+106) (K+104))))) :=
    allE' (x := K+105) (y := K+10) (by hygs) (by hygs) (by hygs) ND.hyp2
  refine exE (by hygA [fPinvG, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ])
    (by hygs [fWF, fIsHier, fRegOn, fSub]) (mp (ND.iffEL u1) ND.hyp0) ?_
  have i1 : ND ZFAx [.and (.mem (K+10) (K+106)) (.mem (K+106) (K+104)), .mem (K+10) C,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (fPinvG K ψ d h (K+106)) :=
    mp (allE' (x := K+107) (y := K+106)
      (by hygA [fPinvG, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound, GH.psi_hasBound hψ])
      (by hygA [fPinvG, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound, GH.psi_hasBound hψ])
      (by hygA [fPinvG, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ]) ND.hyp2) (ND.andER ND.hyp0)
  exact mp2 (wfElemAny kS _ K (K+106) (K+10) (by odisch) (by odisch) (by odisch) (by odisch))
    (ND.andEL i1) (ND.andEL ND.hyp0)

/-- Seed clause. -/
theorem hullSeedPart (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (C w : Nat)
    (hC : C < K) (hw : w < K) (hCw : C ≠ w) (_hwd : w ≠ d) (_hwh : w ≠ h)
    (hψw : ψ.usesVar w = false) (_hψC : ψ.usesVar C = false) :
    ND ZFAx Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
      (.imp (.mem (K+8) (K+104)) (.imp (fSeedG K ψ d h (K+8)) (hullSeed (K+60) ψ d C w)))) := by
  have hbw : ψ.hasBound w = false := FOFormula.hasBound_eq_false_of_usesVar hψw
  have hd := hψ.hd
  have hh := hψ.hh
  have hu4 : (ψ.subst d w).usesVar (K+4) = false :=
    FOFormula.usesVar_subst_ne (by odisch) ψ (GH.psi_usesVar hψ (by odisch))
  have e4 : psi2 ψ d h (K+4) h = ψ.subst d (K+4) := by unfold psi2; rw [FOFormula.subst_self]
  refine ofNil (.impI (.impI (.impI ?_)))
  unfold hullSeed
  refine .impI ?_
  have E' : ND ZFAx [.ex w (.and (fWF (K+60) w) (ψ.subst d w)), fSeedG K ψ d h (K+8),
      .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.ex (K+4) (.and (fWF (K+60) (K+4)) (psi2 ψ d h (K+4) h))) := by
    rw [e4]
    exact exRen (x := w) (y := K+4)
      (by hygs [fWF, fIsHier, fRegOn, fSub, FOFormula.hasBound_subst, hbw])
      (by hygs [fWF, fIsHier, fRegOn, fSub, hu4])
        (by hygs [fWF, fIsHier, fRegOn, fSub, GH.subst_chain ψ hψw])
      ND.hyp0
  refine exE (by hygA [fSeedG, fMinW, fWF, fIsHier, fRegOn, fSub, FOFormula.hasFree_subst_ne,
      psi_hasFree_ge hψ, GH.psi2_hasFree hψ])
    (by hygA [fWF, fIsHier, fRegOn, fSub, FOFormula.hasFree_subst_ne, psi_hasFree_ge hψ])
    (mp (minWEx kS hψ _ h hh) E') ?_
  -- ctx [MW, E, SeedC, cQ, Uc]
  have inc : ND ZFAx [fMinW K ψ d h (K+4) h, .ex w (.and (fWF (K+60) w) (ψ.subst d w)),
      fSeedG K ψ d h (K+8), .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (.mem (K+4) (K+8)) :=
    mp (ND.iffER (ND.allE_same_any (φ := .iff (.mem (K+4) (K+8)) (fMinW K ψ d h (K+4) h)) ND.hyp2))
      ND.hyp0
  have u1 : ND ZFAx [fMinW K ψ d h (K+4) h, .ex w (.and (fWF (K+60) w) (ψ.subst d w)),
      fSeedG K ψ d h (K+8), .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.iff (.mem (K+4) C) (.ex (K+106) (.and (.mem (K+4) (K+106)) (.mem (K+106) (K+104))))) :=
    allE' (x := K+105) (y := K+4) (by hygs) (by hygs) (by hygs) hyp4
  have inC := mp (ND.iffER u1) (exI' (x := K+106) (y := K+8) (by hygs) (by hygs) (by hygs)
    (ND.andI inc ND.hyp3))
  have ps : ND ZFAx [fMinW K ψ d h (K+4) h, .ex w (.and (fWF (K+60) w) (ψ.subst d w)),
      fSeedG K ψ d h (K+8), .mem (K+8) (K+104), .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (ψ.subst d (K+4)) :=
    e4 ▸ ND.andEL (ND.andER ND.hyp0)
  exact exI' (x := w) (y := K+4)
    (by hygs [fWF, fIsHier, fRegOn, fSub, FOFormula.hasBound_subst, hbw])
    (by hygs [fWF, fIsHier, fRegOn, fSub, FOFormula.hasBound_subst, GH.psi_hasBound hψ])
    (by hygs [fWF, fIsHier, fRegOn, fSub, GH.subst_chain ψ hψw])
    (ND.andI (ND.andEL ND.hyp0) (ND.andI inC ps))


set_option maxHeartbeats 16000000 in
-- large proof term elaboration
/-- Closure clause. -/
theorem hullClosPart (kB : BasicSetsKit) (kS : StagesKit) (hψ : PsiOK K ψ d h)
    (Γ : List FOFormula) (C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w)
    (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (_hψC : ψ.usesVar C = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) :
    ND ZFAx Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
          (.imp (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))))
          (.imp (.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))
      (hullClos (K+60) ψ d h C u p w)))) := by
  have hbu : ψ.hasBound u = false := FOFormula.hasBound_eq_false_of_usesVar hψu
  have hbp : ψ.hasBound p = false := FOFormula.hasBound_eq_false_of_usesVar hψp
  have hbw : ψ.hasBound w = false := FOFormula.hasBound_eq_false_of_usesVar hψw
  have hd := hψ.hd
  have hh := hψ.hh
  refine ofNil (.impI (.impI (.impI ?_)))
  unfold hullClos
  refine allI
    (by
      hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
        psi2_hasFree_small])
    (.impI (.impI ?_))
  have u1 : ND ZFAx [FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
      (.iff (.mem u C) (.ex (K+106) (.and (.mem u (K+106)) (.mem (K+106) (K+104))))) :=
    allE' (x := K+105) (y := u) (by hygs) (by hygs) (by hygs) hyp4
  refine exE
    (by
      hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
        psi2_hasFree_small])
    (by
      hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
        psi2_hasFree_small])
    (mp (ND.iffEL u1) ND.hyp0) ?_
  have i1 : ND ZFAx [.and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (fPinvG K ψ d h
          (K+106)) :=
    mp (allE' (x := K+107) (y := K+106)
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
          GH.psi2_sub2 hψ, psi2_sub1_small])
      ND.hyp3)
      (ND.andER ND.hyp0)
  refine ND.andI ?_ ?_
  · have a1 : ND ZFAx [.and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))] (.imp (.mem u (K+106))
        (.ex (K+6) (.and (fWF (K+60) (K+6)) (psi2 ψ d h u (K+6))))) :=
      allE' (x := K+4) (y := u)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
            GH.psi2_sub2 hψ, psi2_sub1_small])
        (ND.andER i1)
    exact exRen (x := K+6) (y := p)
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by hygA [fWF, fIsHier, fRegOn, fSub, psi2_usesVar_small])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
            GH.psi2_sub2 hψ, psi2_sub1_small])
      (mp a1 (ND.andEL ND.hyp0))
  · refine allI
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (.impI (.impI (.impI ?_)))
    have E' : ND ZFAx [.ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.ex (K+4) (.and (fWF (K+60) (K+4)) (psi2 ψ d h (K+4) p))) :=
      exRen (x := w) (y := K+4)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by hygA [fWF, fIsHier, fRegOn, fSub, GH.psi2_usesVar hψ])
          (by
            hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ,
              GH.psi2_sub1 hψ, GH.psi2_sub2 hψ, psi2_sub1_small])
          ND.hyp0
    refine exE
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (mp (minWEx kS hψ _ p hp) E') ?_
    refine exE
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
          psi2_hasFree_small])
      (phiTotal kB hψ _ (K+106) (K+107) (by odisch) (by odisch) (by odisch)) ?_
    have ph4 : ND ZFAx [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.iff (.mem (K+4) (K+107)) (.or (.mem (K+4) (K+106))
          (.ex (K+5) (.and (.mem (K+5) (K+106))
            (.ex (K+6) (.and (fSub (K+60) (K+6) (K+5)) (fMinW K ψ d h (K+4) (K+6)))))))) :=
      ND.allE_same_any ND.hyp0
    have w1 : ND ZFAx [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.ex (K+6) (.and (fSub (K+60) (K+6) u) (fMinW K ψ d h (K+4) (K+6)))) :=
      exI' (x := K+6) (y := p)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
            GH.psi2_sub2 hψ, psi2_sub1_small])
        (ND.andI ND.hyp3 ND.hyp1)
    have w2 : ND ZFAx [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.ex (K+5) (.and (.mem (K+5) (K+106))
          (.ex (K+6) (.and (fSub (K+60) (K+6) (K+5)) (fMinW K ψ d h (K+4) (K+6)))))) :=
      exI' (x := K+5) (y := u)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
            GH.psi2_sub2 hψ, psi2_sub1_small])
        (ND.andI (ND.andEL hyp5) w1)
    have in1 := mp (ND.iffER ph4) (ND.orIR w2)
    have q1 : ND ZFAx [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
          (.imp (.mem (K+106) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+106) (K+108)) (.mem (K+108) (K+104))))) :=
      allE' (x := K+107) (y := K+106)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
            GH.psi2_sub2 hψ, psi2_sub1_small])
        hyp9
    have q2 : ND ZFAx [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
          (.imp (fPhiG K ψ d h (K+106) (K+107)) (.mem (K+107) (K+104))) :=
      allE' (x := K+108) (y := K+107)
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
            GH.psi_hasBound hψ, hbu, hbp, hbw])
        (by
          hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
            GH.psi2_sub2 hψ, psi2_sub1_small])
        (mp q1 (ND.andER hyp5))
    have Q107 := mp q2 ND.hyp0
    have u4 : ND ZFAx [fPhiG K ψ d h (K+106) (K+107),
      fMinW K ψ d h (K+4) p,
      .ex w (.and (fWF (K+60) w) (psi2 ψ d h w p)),
      fSub (K+60) p u,
      fWF (K+60) p,
      .and (.mem u (K+106)) (.mem (K+106) (K+104)),
      FOFormula.mem u C,
      fWF (K+60) u,
      .all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))),
      .all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))),
      .all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104)))))]
        (.iff (.mem (K+4) C) (.ex (K+106) (.and (.mem (K+4) (K+106)) (.mem (K+106) (K+104))))) :=
      allE' (x := K+105) (y := K+4) (by hygs) (by hygs) (by hygs) hyp10
    have inC := mp (ND.iffER u4) (exI' (x := K+106) (y := K+107) (by hygs) (by hygs) (by hygs)
      (ND.andI in1 Q107))
    exact exI' (x := w) (y := K+4)
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasBound,
          GH.psi_hasBound hψ, hbu, hbp, hbw])
      (by
        hygA [fPinvG, fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, GH.psi2_noop hψ, GH.psi2_sub1 hψ,
          GH.psi2_sub2 hψ, psi2_sub1_small])
      (ND.andI (ND.andEL ND.hyp1) (ND.andI inC (ND.andEL (ND.andER ND.hyp1))))

/-- The hull at base `K + 60`. -/
theorem hullCore (kB : BasicSetsKit) (kS : StagesKit) (hψ : PsiOK K ψ d h)
    (Γ : List FOFormula) (C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (_hCd : C ≠ d) (hCh : C ≠ h)
    (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w)
    (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψC : ψ.usesVar C = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) :
    ND ZFAx Γ (.imp (fWF (K+60) h) (.ex C (.and (fWF (K+60) C)
      (.and (hullClos (K+60) ψ d h C u p w) (hullSeed (K+60) ψ d C w))))) := by
  have hd := hψ.hd
  have hh := hψ.hh
  refine ofNil (.impI ?_)
  refine exE (by hygs [fWF, fIsHier, fRegOn, fSub])
    (by hygA [hullClos, hullSeed, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
      FOFormula.hasFree_subst_ne, psi_hasFree_ge hψ])
    (kB.empty [fWF (K+60) h] (K+7) (K+109) (by odisch)) ?_
  refine exE (by hygs [fWF, fIsHier, fRegOn, fSub, fEmpty])
    (by hygA [hullClos, hullSeed, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
      FOFormula.hasFree_subst_ne, psi_hasFree_ge hψ])
    (natEx kB [fEmpty (K+7) (K+109), fWF (K+60) h] (K+70) (K+9) (K+7) (by odisch) (by odisch)
      (by odisch)) ?_
  refine exE (by hygs [fWF, fIsHier, fRegOn, fSub, fEmpty, fNatB, fIndB, fSing])
    (by hygA [hullClos, hullSeed, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
      FOFormula.hasFree_subst_ne, psi_hasFree_ge hψ])
    (mp (seedEx kB hψ _) ND.hyp2) ?_
  -- ctx [SeedC, Nat, E, WFh]
  have Pc := mp2 (seedInv kS hψ [fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70),
    fEmpty (K+7) (K+109), fWF (K+60) h]) ND.hyp3 ND.hyp0
  have hrec := mp5 (recMain kB [fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70),
    fEmpty (K+7) (K+109), fWF (K+60) h] (K+70) (K+9) (K+7) (K+8) (by odisch) (by odisch)
    (by odisch) (by odisch) (by odisch) (by odisch) (phiSch hψ) (pinvSch hψ)) ND.hyp1 ND.hyp2
    (phiFunc kB hψ _) Pc (presInv kS hψ _)
  have hrec' : ND ZFAx [fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70),
      fEmpty (K+7) (K+109), fWF (K+60) h]
      (.ex (K+104) (.and (.mem (K+8) (K+104)) (.and (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104)))))) (.all (K+107)
          (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))))) := hrec
  refine exE (by hygA [fSeedG, fMinW, fWF, fIsHier, fRegOn, fSub, fEmpty, fNatB, fIndB, fSing,
      GH.psi2_hasFree hψ])
    (by hygA [hullClos, hullSeed, fWF, fIsHier, fRegOn, fSub, GH.psi2_hasFree hψ,
      FOFormula.hasFree_subst_ne, psi_hasFree_ge hψ]) hrec' ?_
  have un := kB.union [.and (.mem (K+8) (K+104)) (.and (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104)))))) (.all (K+107)
          (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))),
    fSeedG K ψ d h (K+8), fNatB (K+9) (K+7) (K+70), fEmpty (K+7) (K+109), fWF (K+60) h]
    (K+104) C (K+105) (K+106) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
      (by odisch)
  refine exE (by hygA [fPinvG, fPhiG, fSeedG, fMinW, fWF, fIsHier, fRegOn, fSub, fEmpty, fNatB,
      fIndB, fSing, GH.psi2_hasFree hψ, psi2_hasFree_small]) (by hygs) un ?_
  refine ND.exI_same (ND.andI ?_ (ND.andI ?_ ?_))
  · exact mp2 (hullWFPart kS hψ _ C hC) ND.hyp0 (ND.andER (ND.andER ND.hyp1))
  · exact mp3 (hullClosPart kB kS hψ _ C u p w hC hu hp hw hCu hCp hCw hup huw hpw hud huh hpd
      hph hwd hwh hψC hψu hψp hψw) ND.hyp0 (ND.andEL (ND.andER ND.hyp1))
      (ND.andER (ND.andER ND.hyp1))
  · exact mp3 (hullSeedPart kS hψ _ C w hC hw hCw hwd hwh hψw hψC) ND.hyp0 (ND.andEL ND.hyp1)
      ND.hyp2

end HF

/-- **The `WF`-relativized `G_B2` hull exists** (Foundation-free ZF, constructive meta-theory). -/
theorem hullWF (kB : BasicSetsKit) (kS : StagesKit) : HullWFStmt := by
  intro Γ K ψ d h C u p w hfr hd hh hC hu hp hw hdh hCd hCh hCu hCp hCw hup huw hpw hud huh hpd
    hph hwd hwh hψC hψu hψp hψw hbd hbh hWF
  have hψ : PsiOK K ψ d h := ⟨hfr, hd, hh, hdh, hbd, hbh⟩
  have hW : ND ZFAx Γ (fWF (K+60) h) := H.mp (ND.iffEL (kS.shift Γ K (K+60) h hh (by odisch))) hWF
  have core := H.mp (HF.hullCore kB kS hψ Γ C u p w hC hu hp hw hCd hCh hCu hCp hCw hup huw hpw
    hud huh hpd hph hwd hwh hψC hψu hψp hψw) hW
  exact H.mp (H.hullTransport kS Γ K (K+60) (by odisch) ψ d h C u p w hC hu hp hw) core

end ConjectureMachines.Semantics.Zf173
