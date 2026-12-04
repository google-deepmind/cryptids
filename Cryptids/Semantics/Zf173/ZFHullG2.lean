/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullG

/-!
# Hull G-module II: minimal-witness sets, totality, functionality, invariant
(`Cryptids.Semantics.Zf173.ZFHullG2`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace GH

open H

variable {K : Nat} {ψ : FOFormula} {d h : Nat}

/-- G3: the step relation is functional (extensionality). -/
theorem phiFunc (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.all (K + 90) (.all (K + 91) (.all (K + 92) (.imp (fPhiG K ψ d h (K + 90) (K + 91))
      (.imp (fPhiG K ψ d h (K + 90) (K + 92)) (.eq (K + 91) (K + 92))))))) := by
  have hK := hψ.fresh
  refine ofNil (allI (by hyg) (allI (by hyg) (allI (by hyg) ?_)))
  exact charExt kB [] (K + 91) (K + 92) (K + 4) (.or (.mem (K + 4) (K + 90))
    (.ex (K + 5) (.and (.mem (K + 5) (K + 90)) (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5))
      (fMinW K ψ d h (K + 4) (K + 6))))))) (by omega) (by omega)
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])

/-- The set of all minimal witnesses for `p` exists. -/
theorem Mset (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (p m : Nat)
    (hp : p < K + 1 ∨ (K + 6 ≤ p ∧ p < K + 60)) (hm : K + 6 ≤ m)
    (hm60 : m < K + 60 ∨ K + 65 ≤ m) (hmp : m ≠ p) :
    ND ZFAx Γ (.ex m (.all (K + 4) (.iff (.mem (K + 4) m) (fMinW K ψ d h (K + 4) p)))) := by
  refine ofNil ?_
  have hK := hψ.fresh
  have hhK := hψ.hh
  let E : FOFormula := .ex (K + 5) (.and (fWF (K + 60) (K + 5)) (psi2 ψ d h (K + 5) p))
  refine ND.byCases (φ := E) ?_ ?_
  · refine exE (by hyg [E, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) ND.hyp0 ?_
    let A : FOFormula := .and (fWF (K + 60) (K + 5)) (psi2 ψ d h (K + 5) p)
    have w5 : ND ZFAx [A, E] (fWF (K + 60) (K + 5)) := ND.andEL ND.hyp0
    let IH0 : FOFormula := .and (fIsHier (K + 61) (K + 60))
      (.ex (K + 61) (.and (.mem (K + 61) (K + 60)) (.mem (K + 5) (K + 61))))
    refine exE (x := K+60) (φ := IH0)
      (by hyg [A, E, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) w5 ?_
    refine exE (x := K+61) (φ := .and (.mem (K + 61) (K + 60)) (.mem (K + 5) (K + 61)))
      (by hyg [IH0, A, E, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) (ND.andER ND.hyp0) ?_
    let D : FOFormula := .and (.mem (K + 61) (K + 60)) (.mem (K + 5) (K + 61))
    have sep : ND ZFAx [D, IH0, A, E] (.ex m (.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) (K + 61)) (fMinW K ψ d h (K + 4) p))))) :=
      kB.sep _ (K + 61) m (K + 4) (fMinW K ψ d h (K + 4) p) (by omega) (by omega) (by omega)
        (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
        (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
    refine exE (by hyg [D, IH0, A, E, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (by hyg) sep ?_
    let Sc : FOFormula := .all (K + 4) (.iff (.mem (K + 4) m)
      (.and (.mem (K + 4) (K + 61)) (fMinW K ψ d h (K + 4) p)))
    refine ND.exI_same
      (allI (by hyg [Sc, D, IH0, A, E, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) ?_)
    have s4 : ND ZFAx [Sc, D, IH0, A, E] (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) (K + 61)) (fMinW K ψ d h (K + 4) p))) :=
      ND.allE_same_any ND.hyp0
    have bnd : ND ZFAx [Sc, D, IH0, A, E]
        (.imp (fMinW K ψ d h (K + 4) p) (.mem (K + 4) (K + 61))) := by
      refine .impI ?_
      have c3 : ND ZFAx [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.all (K + 1) (.imp (fIsHier (K + 61) (K + 1)) (.all (K + 2) (.imp (.mem (K + 2) (K + 1))
            (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 2)) (psi2 ψ d h (K + 3) p)))
              (.mem (K + 4) (K + 2))))))) :=
        ND.andER (ND.andER ND.hyp0)
      have c4 : ND ZFAx [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.imp (fIsHier (K + 61) (K + 60)) (.all (K + 2) (.imp (.mem (K + 2) (K + 60))
            (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 2)) (psi2 ψ d h (K + 3) p)))
              (.mem (K + 4) (K + 2)))))) :=
        allE' (x := K+1) (y := K+60) (by hyg [fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
          (by hyg [fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
          (by hyg [fIsHier, fRegOn, fSub, psi2_noop hψ]) c3
      have c5 := mp c4 (ND.andEL ND.hyp3)
      have c6 : ND ZFAx [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.imp (.mem (K + 61) (K + 60)) (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 61))
            (psi2 ψ d h (K + 3) p))) (.mem (K + 4) (K + 61)))) :=
        allE' (x := K+2) (y := K+61) (by hyg [psi2_hasBound_ge hψ])
          (by hyg [psi2_hasBound_ge hψ]) (by hyg [psi2_noop hψ]) c5
      have ex3 : ND ZFAx [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.ex (K + 3) (.and (.mem (K + 3) (K + 61)) (psi2 ψ d h (K + 3) p))) :=
        exI' (x := K+3) (y := K+5) (by hyg [psi2_hasBound_ge hψ])
          (by hyg [psi2_hasBound_ge hψ]) (by hyg [psi2_sub1 hψ])
          (ND.andI (ND.andER ND.hyp2) (ND.andER hyp4))
      exact mp2 c6 (ND.andEL ND.hyp2) ex3
    exact mp2 (by taut) s4 bnd
  · have sep : ND ZFAx [.not E] (.ex m (.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))))) :=
      kB.sep _ p m (K + 4) (fMinW K ψ d h (K + 4) p) (Ne.symm hmp) (by omega) (by omega)
        (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
        (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
    refine exE (by hyg [E, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) (by hyg) sep ?_
    refine ND.exI_same (allI (by hyg [E, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) ?_)
    have s4 : ND ZFAx [.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))), .not E]
        (.iff (.mem (K + 4) m) (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))) :=
      ND.allE_same_any ND.hyp0
    have nmw : ND ZFAx [.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))), .not E]
        (.not (fMinW K ψ d h (K + 4) p)) := by
      refine ND.notI ?_
      have e : ND ZFAx [fMinW K ψ d h (K + 4) p, .all (K + 4) (.iff (.mem (K + 4) m)
          (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))), .not E] E :=
        exI' (x := K+5) (y := K+4) (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
          (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
          (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_sub1 hψ])
          (ND.andI (ND.andEL ND.hyp0) (ND.andEL (ND.andER ND.hyp0)))
      exact ND.notE ND.hyp2 e
    exact mp2 (by taut) s4 nmw

/-- G5a: the seed set exists. -/
theorem seedEx (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.imp (fWF (K + 60) h) (.ex (K + 8) (fSeedG K ψ d h (K + 8)))) :=
  .impI (Mset kB hψ _ h (K + 8) (by have := hψ.hh; omega) (by omega) (by omega)
    (by have := hψ.hh; omega))

/-- G5b: the seed set satisfies the invariant. -/
theorem seedInv (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.imp (fWF (K + 60) h) (.imp (fSeedG K ψ d h (K + 8)) (fPinvG K ψ d h (K + 8)))) := by
  refine ofNil (.impI (.impI ?_))
  have hK := hψ.fresh
  have hhK := hψ.hh
  have mw : ND ZFAx [.mem (K + 4) (K + 8), fSeedG K ψ d h (K + 8), fWF (K + 60) h]
      (fMinW K ψ d h (K + 4) h) :=
    mp (ND.iffEL (ND.allE_same_any (φ := .iff (.mem (K + 4) (K + 8)) (fMinW K ψ d h (K + 4) h))
      ND.hyp1)) ND.hyp0
  have p1 : ND ZFAx [fSeedG K ψ d h (K + 8), fWF (K + 60) h] (fWF (K + 60) (K + 8)) :=
    mp (kS.set _ (K + 60) (K + 8) (K + 4) (by omega) (by omega) (by omega))
      (allI (by hyg [fSeedG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
        (.impI (ND.andEL mw)))
  have p2 : ND ZFAx [fSeedG K ψ d h (K + 8),
    fWF (K + 60) h] (.all (K + 4) (.imp (.mem (K + 4) (K + 8))
      (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K + 6)))))) :=
    allI (by hyg [fSeedG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (.impI (exI' (x := K+6) (y := h)
        (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
        (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_hasBound, hψ.bh])
        (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_sub2 hψ])
        (ND.andI ND.hyp2 (ND.andEL (ND.andER mw)))))
  exact ND.andI p1 p2

/-- G6: the step relation preserves the invariant. -/
theorem presInv (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.all (K + 90) (.all (K + 91) (.imp (fPinvG K ψ d h (K + 90))
      (.imp (fPhiG K ψ d h (K + 90) (K + 91)) (fPinvG K ψ d h (K + 91)))))) := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  refine ofNil (allI (by hyg) (allI (by hyg) (.impI (.impI ?_))))
  have key : ND ZFAx [fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
      (.all (K + 4) (.imp (.mem (K + 4) (K + 91)) (.and (fWF (K + 60) (K + 4))
        (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K + 6))))))) := by
    refine allI (by hyg [fPhiG, fPinvG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (.impI ?_)
    have phi4 : ND ZFAx [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (.iff (.mem (K + 4) (K + 91)) (.or (.mem (K + 4) (K + 90)) (.ex (K + 5) (.and (.mem (K +
          5) (K + 90))
          (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K +
            6)))))))) :=
      ND.allE_same_any ND.hyp1
    have wf90 : ND ZFAx [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (fWF (K + 60) (K + 90)) := ND.andEL ND.hyp2
    have cA : ND ZFAx [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (.imp (.mem (K + 4) (K + 90)) (.and (fWF (K + 60) (K + 4))
          (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K + 6)))))) := by
      refine .impI (ND.andI ?_ ?_)
      · exact mp2 (wfElemAny kS _ K (K + 90) (K + 4) (by omega) (by omega) (by omega) (by omega))
          (ND.weaken1 wf90) ND.hyp0
      · exact mp (ND.allE_same_any (φ := .imp (.mem (K + 4) (K + 90))
          (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K +
            6))))) (ND.andER ND.hyp3))
          ND.hyp0
    have cB : ND ZFAx [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (.imp (.ex (K + 5) (.and (.mem (K + 5) (K + 90))
          (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))))
          (.and (fWF (K + 60) (K + 4))
            (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K + 6)))))) := by
      refine .impI (exE (by hyg [fPhiG, fPinvG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
        (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) ND.hyp0 ?_)
      refine exE (by hyg [fPhiG, fPinvG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
        (by hyg [fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) (ND.andER ND.hyp0) ?_
      have wf5 : ND ZFAx [.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
          .and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
          .ex (K + 5) (.and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
          .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
          (fWF (K + 60) (K + 5)) :=
        mp2 (wfElemAny kS _ K (K + 90) (K + 5) (by omega) (by omega) (by omega) (by omega))
          (ND.andEL hyp5) (ND.andEL ND.hyp1)
      have wf6 : ND ZFAx [.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
          .and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
          .ex (K + 5) (.and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
          .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
          (fWF (K + 60) (K + 6)) := by
        refine mp (wfSetAny kS _ K (K + 6) (K + 3) (by omega) (by omega) (by omega) (by omega)
          (by omega))
            (allI (by hyg [fPhiG, fPinvG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
            (.impI ?_))
        have sub := allE' (Γ := [.mem (K + 3) (K + 6),
            .and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
            .and (.mem (K + 5) (K + 90))
              (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
            .ex (K + 5) (.and (.mem (K + 5) (K + 90))
              (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
            .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)])
          (x := K+60) (y := K+3) (φ := .imp (.mem (K + 60) (K + 6)) (.mem (K + 60) (K + 5)))
          (ψ := .imp (.mem (K + 3) (K + 6)) (.mem (K + 3) (K + 5)))
          (by hyg) (by hyg) (by hyg) (ND.andEL ND.hyp1)
        exact mp2 (wfElemAny kS _ K (K + 5) (K + 3) (by omega) (by omega) (by omega) (by omega))
          (ND.weaken1 wf5) (mp sub ND.hyp0)
      have mw : ND ZFAx [.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
          .and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
          .ex (K + 5) (.and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
          .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
          (fMinW K ψ d h (K + 4) (K + 6)) := ND.andER ND.hyp0
      exact ND.andI (ND.andEL mw) (ND.exI_same (ND.andI wf6 (ND.andEL (ND.andER mw))))
    exact mp3 (by taut) phi4 cA cB |>.impE ND.hyp0
  have p1 : ND ZFAx [fPhiG K ψ d h (K + 90) (K + 91),
    fPinvG K ψ d h (K + 90)] (fWF (K + 60) (K + 91)) :=
    mp (wfSetAny kS _ K (K + 91) (K + 4) (by omega) (by omega) (by omega) (by omega) (by omega))
      (allI (by hyg [fPhiG, fPinvG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
        (.impI (ND.andEL (mp (ND.allE_same_any (φ := .imp (.mem (K + 4) (K + 91))
          (.and (fWF (K + 60) (K + 4))
            (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K +
              6)))))) (ND.weaken1 key))
          ND.hyp0))))
  have p2 : ND ZFAx [fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
      (.all (K + 4) (.imp (.mem (K + 4) (K + 91))
        (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K + 6)))))) :=
    allI (by hyg [fPhiG, fPinvG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (.impI (ND.andER (mp (ND.allE_same_any (φ := .imp (.mem (K + 4) (K + 91))
          (.and (fWF (K + 60) (K + 4))
            (.ex (K + 6) (.and (fWF (K + 60) (K + 6)) (psi2 ψ d h (K + 4) (K +
              6)))))) (ND.weaken1 key))
          ND.hyp0)))
  exact ND.andI p1 p2

/-- G7: minimal witnesses exist (via `MinWitStmt` at base `K + 61`). -/
theorem minWEx (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (p : Nat) (hp : p < K) :
    ND ZFAx Γ (.imp (.ex (K + 4) (.and (fWF (K + 60) (K + 4)) (psi2 ψ d h (K + 4) p)))
      (.ex (K + 4) (fMinW K ψ d h (K + 4) p))) := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  have mw := kS.minWit [] (K + 61) (K + 4) (K + 3) (K + 1) (K + 2) (psi2 ψ d h (K + 4) p)
    (by omega) (by omega) (by omega) (by omega)
    (psi2_fresh hψ (a := K+4) (b := p) (K' := K+61) (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (psi2_usesVar hψ (a := K+4) (b := p) (v := K+3) (by omega) (by omega) (by omega))
    (psi2_usesVar hψ (a := K+4) (b := p) (v := K+1) (by omega) (by omega) (by omega))
    (psi2_usesVar hψ (a := K+4) (b := p) (v := K+2) (by omega) (by omega) (by omega))
    (psi2_hasBound_ge hψ (a := K+4) (b := p) (v := K+4) (by omega))
  rw [psi2_sub1 hψ (a := K+4) (b := p) (y := K+3) (by omega) (by omega) (by omega)] at mw
  have sh := kS.shift [] (K + 60) (K + 61) (K + 4) (by omega) (by omega)
  have c1 : ND ZFAx [] (.imp (.and (fWF (K + 60) (K + 4)) (psi2 ψ d h (K + 4) p))
      (.and (fWF (K + 61) (K + 4)) (psi2 ψ d h (K + 4) p))) := mp (by taut) sh
  have c2 : ND ZFAx [] (.imp (.and (fWF (K + 61) (K + 4)) (.and (psi2 ψ d h (K + 4) p)
      (.all (K + 1) (.imp (fIsHier (K + 61) (K + 1)) (.all (K + 2) (.imp (.mem (K + 2) (K + 1))
        (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 2)) (psi2 ψ d h (K + 3) p))) (.mem (K + 4) (K +
          2)))))))))
      (fMinW K ψ d h (K + 4) p)) := by
    unfold fMinW; exact mp (by taut) sh
  refine ofNil (.impI ?_)
  exact exMono (K + 4) c2 (mp (ND.weakenNil mw) (exMono (K + 4) c1 ND.hyp0))

/-- G4 auxiliary: for a fixed `u = K+5`, `⋃_{p ⊆ u} MinW(·, p)` exists. -/
theorem tuLemma (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) :
    ND ZFAx [] (.ex (K + 12) (.all (K + 4) (.iff (.mem (K + 4) (K + 12))
      (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))  := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  have pw := kB.pow [] (K + 5) (K + 10) (K + 6) (K + 60) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine exE (by hyg) (by hyg [fSub, fMinW, fWF, fIsHier, fRegOn, psi2_hasFree hψ]) pw ?_
  let Pc : FOFormula := .all (K + 6) (.iff (.mem (K + 6) (K + 10))
    (.all (K + 60) (.imp (.mem (K + 60) (K + 6)) (.mem (K + 60) (K + 5)))))
  have ms : ND ZFAx [Pc] (.all (K + 6) (.imp (.mem (K + 6) (K + 10)) (.ex (K + 11) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 11)) (fMinW K ψ d h (K + 4) (K + 6))))))) :=
    allI (by hyg [Pc]) (.impI (Mset kB hψ _ (K + 6) (K +
      11) (Or.inr ⟨Nat.le_refl _, by omega⟩) (by omega) (by omega)
      (by omega)))
  have iu :=
    iunion kB [Pc] (K + 10) (K + 12) (K + 6) (K + 4) (K + 11) (fMinW K ψ d h (K + 4) (K + 6))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
  refine exE (by hyg [Pc]) (by hyg [fSub, fMinW, fWF, fIsHier, fRegOn, psi2_hasFree hψ])
    (mp iu ms) ?_
  let Tc : FOFormula := .all (K + 4) (.iff (.mem (K + 4) (K + 12))
    (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6)))))
  refine ND.exI_same (allI (by hyg [Tc, Pc, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) ?_)
  have t4 : ND ZFAx [Tc, Pc] (.iff (.mem (K + 4) (K + 12))
      (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))))) :=
    ND.allE_same_any ND.hyp0
  have fw : ND ZFAx [Tc, Pc]
      (.imp (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))))
        (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))) := by
    refine .impI (exE (by hyg [Tc, Pc, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (by hyg) ND.hyp0 ?_)
    have p6 : ND ZFAx [.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6)),
        .ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))), Tc, Pc]
        (.iff (.mem (K + 6) (K + 10)) (fSub (K + 60) (K + 6) (K + 5))) := ND.allE_same_any ND.hyp3
    exact ND.exI_same (ND.andI (mp (ND.iffEL p6) (ND.andEL ND.hyp0)) (ND.andER ND.hyp0))
  have bw : ND ZFAx [Tc, Pc]
      (.imp (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))
        (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))))) := by
    refine .impI (exE (by hyg [Tc, Pc, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
      (by hyg) ND.hyp0 ?_)
    have p6 : ND ZFAx [.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
        .ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))), Tc, Pc]
        (.iff (.mem (K + 6) (K + 10)) (fSub (K + 60) (K + 6) (K + 5))) := ND.allE_same_any ND.hyp3
    exact ND.exI_same (ND.andI (mp (ND.iffER p6) (ND.andEL ND.hyp0)) (ND.andER ND.hyp0))
  exact mp3 (by taut) t4 fw bw

theorem tuAllLemma (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Y : Nat) (_hY : K + 70 ≤ Y) :
    ND ZFAx [] (.all (K + 5) (.imp (.mem (K + 5) Y) (.ex (K + 12) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 12))
        (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))))))) :=
  allI (by hyg) (.impI (ND.weaken1 (tuLemma kB hψ)))

theorem phiTotalAux (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (Y Y' : Nat)
    (hY : K + 70 ≤ Y) (hY' : K + 70 ≤ Y') (hne : Y ≠ Y')
    (tuAll : ND ZFAx [] (.all (K + 5) (.imp (.mem (K + 5) Y) (.ex (K + 12) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 12))
        (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))))) :
    ND ZFAx Γ (.ex Y' (fPhiG K ψ d h Y Y')) := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  have iu2 := iunion kB [] Y (K + 13) (K + 5) (K + 4) (K + 12)
    (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_usesVar hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
    (by hyg [fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasBound_ge hψ])
  refine ofNil (exE (by hyg) (by hyg [fPhiG, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ])
    (mp iu2 tuAll) ?_)
  let Mc : FOFormula :=
    .all (K + 4) (.iff (.mem (K + 4) (K + 13)) (.ex (K + 5) (.and (.mem (K + 5) Y)
    (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))
  have bu := binUnionEx kB [Mc] Y' Y (K + 13) (K + 4) (Ne.symm hne) (by omega) (by omega)
    (by omega) (by omega)
  refine exE (by hyg [Mc, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) (by hyg) bu ?_
  let Uc : FOFormula :=
    .all (K + 4) (.iff (.mem (K + 4) Y') (.or (.mem (K + 4) Y) (.mem (K + 4) (K + 13))))
  refine ND.exI_same (allI (by hyg [Uc, Mc, fMinW, fWF, fIsHier, fRegOn, fSub, psi2_hasFree hψ]) ?_)
  have u4 : ND ZFAx [Uc,
    Mc] (.iff (.mem (K + 4) Y') (.or (.mem (K + 4) Y) (.mem (K + 4) (K + 13)))) :=
    ND.allE_same_any ND.hyp0
  have m4 : ND ZFAx [Uc, Mc] (.iff (.mem (K + 4) (K + 13)) (.ex (K + 5) (.and (.mem (K + 5) Y)
      (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))))) :=
    ND.allE_same_any ND.hyp1
  exact mp2 (by taut) u4 m4


/-- G4: the step relation is total. -/
theorem phiTotal (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (Y Y' : Nat)
    (hY : K + 70 ≤ Y) (hY' : K + 70 ≤ Y') (hne : Y ≠ Y') :
    ND ZFAx Γ (.ex Y' (fPhiG K ψ d h Y Y')) :=
  phiTotalAux kB hψ Γ Y Y' hY hY' hne (tuAllLemma kB hψ Y hY)

end GH

end ConjectureMachines.Semantics.Zf173
