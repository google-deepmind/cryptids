/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullG

/-!
# Hull G-module II: minimal-witness sets, totality, functionality, invariant
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullG2`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace GH

open H

variable {K : Nat} {ψ : FOFormulaP} {d h : Nat}

/-- G3: the step relation is functional (extensionality). -/
def phiFunc (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) :
    NDP ZFAxP Γ (.all (K + 90) (.all (K + 91) (.all (K + 92) (.imp (fPhiG K ψ d h (K + 90) (K + 91))
      (.imp (fPhiG K ψ d h (K + 90) (K + 92)) (.eq (K + 91) (K + 92))))))) := by
  have hK := hψ.fresh
  refine ofNil (allI (by hyg) (allI (by hyg) (allI (by hyg) ?_)))
  exact charExt kB [] (K + 91) (K + 92) (K + 4) (.or (.mem (K + 4) (K + 90))
    (.ex (K + 5) (.and (.mem (K + 5) (K + 90)) (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5))
      (fMinW K ψ d h (K + 4) (K + 6))))))) (by omega) (by omega)
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])

/-- The set of all minimal witnesses for `p` exists. -/
def Mset (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) (p m : Nat)
    (hp : p < K + 1 ∨ (K + 6 ≤ p ∧ p < K + 60)) (hm : K + 6 ≤ m)
    (hm60 : m < K + 60 ∨ K + 65 ≤ m) (hmp : m ≠ p) :
    NDP ZFAxP Γ (.ex m (.all (K + 4) (.iff (.mem (K + 4) m) (fMinW K ψ d h (K + 4) p)))) := by
  refine ofNil ?_
  have hK := hψ.fresh
  have hhK := hψ.hh
  let E : FOFormulaP := .ex (K + 5) (.and (fWFP (K + 60) (K + 5)) (psi2P ψ d h (K + 5) p))
  refine NDP.byCases (φ := E) ?_ ?_
  · refine exE (by hyg [E, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) NDP.hyp0 ?_
    let A : FOFormulaP := .and (fWFP (K + 60) (K + 5)) (psi2P ψ d h (K + 5) p)
    have w5 : NDP ZFAxP [A, E] (fWFP (K + 60) (K + 5)) := NDP.andEL NDP.hyp0
    let IH0 : FOFormulaP := .and (fIsHierP (K + 61) (K + 60))
      (.ex (K + 61) (.and (.mem (K + 61) (K + 60)) (.mem (K + 5) (K + 61))))
    refine exE (x := K+60) (φ := IH0)
      (by hyg [A, E, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) w5 ?_
    refine exE (x := K+61) (φ := .and (.mem (K + 61) (K + 60)) (.mem (K + 5) (K + 61)))
      (by hyg [IH0, A, E, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) (NDP.andER NDP.hyp0) ?_
    let D : FOFormulaP := .and (.mem (K + 61) (K + 60)) (.mem (K + 5) (K + 61))
    have sep : NDP ZFAxP [D, IH0, A, E] (.ex m (.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) (K + 61)) (fMinW K ψ d h (K + 4) p))))) :=
      kB.sep _ (K + 61) m (K + 4) (fMinW K ψ d h (K + 4) p) (by omega) (by omega) (by omega)
        (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
        (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
    refine exE (by hyg [D, IH0, A, E, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (by hyg) sep ?_
    let Sc : FOFormulaP := .all (K + 4) (.iff (.mem (K + 4) m)
      (.and (.mem (K + 4) (K + 61)) (fMinW K ψ d h (K + 4) p)))
    refine NDP.exI_same
      (allI (by hyg [Sc, D, IH0, A, E, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) ?_)
    have s4 : NDP ZFAxP [Sc, D, IH0, A, E] (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) (K + 61)) (fMinW K ψ d h (K + 4) p))) :=
      NDP.allE_same_any NDP.hyp0
    have bnd : NDP ZFAxP [Sc, D, IH0, A, E]
        (.imp (fMinW K ψ d h (K + 4) p) (.mem (K + 4) (K + 61))) := by
      refine .impI ?_
      have c3 : NDP ZFAxP [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.all (K + 1) (.imp (fIsHierP (K + 61) (K + 1)) (.all (K + 2) (.imp (.mem (K + 2) (K + 1))
            (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 2)) (psi2P ψ d h (K + 3) p)))
              (.mem (K + 4) (K + 2))))))) :=
        NDP.andER (NDP.andER NDP.hyp0)
      have c4 : NDP ZFAxP [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.imp (fIsHierP (K + 61) (K + 60)) (.all (K + 2) (.imp (.mem (K + 2) (K + 60))
            (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 2)) (psi2P ψ d h (K + 3) p)))
              (.mem (K + 4) (K + 2)))))) :=
        allE' (x := K+1) (y := K+60) (by hyg [fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
          (by hyg [fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
          (by hyg [fIsHierP, fRegOnP, fSubP, psi2_noop hψ]) c3
      have c5 := mp c4 (NDP.andEL NDP.hyp3)
      have c6 : NDP ZFAxP [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.imp (.mem (K + 61) (K + 60)) (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 61))
            (psi2P ψ d h (K + 3) p))) (.mem (K + 4) (K + 61)))) :=
        allE' (x := K+2) (y := K+61) (by hyg [psi2_hasBound_ge hψ])
          (by hyg [psi2_hasBound_ge hψ]) (by hyg [psi2_noop hψ]) c5
      have ex3 : NDP ZFAxP [fMinW K ψ d h (K + 4) p, Sc, D, IH0, A, E]
          (.ex (K + 3) (.and (.mem (K + 3) (K + 61)) (psi2P ψ d h (K + 3) p))) :=
        exI' (x := K+3) (y := K+5) (by hyg [psi2_hasBound_ge hψ])
          (by hyg [psi2_hasBound_ge hψ]) (by hyg [psi2_sub1 hψ])
          (NDP.andI (NDP.andER NDP.hyp2) (NDP.andER hyp4))
      exact mp2 c6 (NDP.andEL NDP.hyp2) ex3
    exact mp2 (by taut) s4 bnd
  · have sep : NDP ZFAxP [.not E] (.ex m (.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))))) :=
      kB.sep _ p m (K + 4) (fMinW K ψ d h (K + 4) p) (Ne.symm hmp) (by omega) (by omega)
        (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
        (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
    refine exE (by hyg [E, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) (by hyg) sep ?_
    refine NDP.exI_same (allI (by hyg [E, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      ?_)
    have s4 : NDP ZFAxP [.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))), .not E]
        (.iff (.mem (K + 4) m) (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))) :=
      NDP.allE_same_any NDP.hyp0
    have nmw : NDP ZFAxP [.all (K + 4) (.iff (.mem (K + 4) m)
        (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))), .not E]
        (.not (fMinW K ψ d h (K + 4) p)) := by
      refine NDP.notI ?_
      have e : NDP ZFAxP [fMinW K ψ d h (K + 4) p, .all (K + 4) (.iff (.mem (K + 4) m)
          (.and (.mem (K + 4) p) (fMinW K ψ d h (K + 4) p))), .not E] E :=
        exI' (x := K+5) (y := K+4) (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
          (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
          (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_sub1 hψ])
          (NDP.andI (NDP.andEL NDP.hyp0) (NDP.andEL (NDP.andER NDP.hyp0)))
      exact NDP.notE NDP.hyp2 e
    exact mp2 (by taut) s4 nmw

/-- G5a: the seed set exists. -/
def seedEx (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) :
    NDP ZFAxP Γ (.imp (fWFP (K + 60) h) (.ex (K + 8) (fSeedG K ψ d h (K + 8)))) :=
  .impI (Mset kB hψ _ h (K + 8) (by have := hψ.hh; omega) (by omega) (by omega)
    (by have := hψ.hh; omega))

/-- G5b: the seed set satisfies the invariant. -/
def seedInv (kS : StagesKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) :
    NDP ZFAxP Γ (.imp (fWFP (K + 60) h) (.imp (fSeedG K ψ d h (K + 8)) (fPinvG K ψ d h (K + 8)))) :=
      by
  refine ofNil (.impI (.impI ?_))
  have hK := hψ.fresh
  have hhK := hψ.hh
  have mw : NDP ZFAxP [.mem (K + 4) (K + 8), fSeedG K ψ d h (K + 8), fWFP (K + 60) h]
      (fMinW K ψ d h (K + 4) h) :=
    mp (NDP.iffEL (NDP.allE_same_any (φ := .iff (.mem (K + 4) (K + 8)) (fMinW K ψ d h (K + 4) h))
      NDP.hyp1)) NDP.hyp0
  have p1 : NDP ZFAxP [fSeedG K ψ d h (K + 8), fWFP (K + 60) h] (fWFP (K + 60) (K + 8)) :=
    mp (kS.set _ (K + 60) (K + 8) (K + 4) (by omega) (by omega) (by omega))
      (allI (by hyg [fSeedG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
        (.impI (NDP.andEL mw)))
  have p2 : NDP ZFAxP [fSeedG K ψ d h (K + 8),
    fWFP (K + 60) h] (.all (K + 4) (.imp (.mem (K + 4) (K + 8))
      (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K + 6)))))) :=
    allI (by hyg [fSeedG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (.impI (exI' (x := K+6) (y := h)
        (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
        (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound, hψ.bh])
        (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_sub2 hψ])
        (NDP.andI NDP.hyp2 (NDP.andEL (NDP.andER mw)))))
  exact NDP.andI p1 p2

/-- G6: the step relation preserves the invariant. -/
def presInv (kS : StagesKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) :
    NDP ZFAxP Γ (.all (K + 90) (.all (K + 91) (.imp (fPinvG K ψ d h (K + 90))
      (.imp (fPhiG K ψ d h (K + 90) (K + 91)) (fPinvG K ψ d h (K + 91)))))) := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  refine ofNil (allI (by hyg) (allI (by hyg) (.impI (.impI ?_))))
  have key : NDP ZFAxP [fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
      (.all (K + 4) (.imp (.mem (K + 4) (K + 91)) (.and (fWFP (K + 60) (K + 4))
        (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K + 6))))))) := by
    refine allI (by hyg [fPhiG, fPinvG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (.impI ?_)
    have phi4 : NDP ZFAxP [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (.iff (.mem (K + 4) (K + 91)) (.or (.mem (K + 4) (K + 90)) (.ex (K + 5) (.and (.mem (K +
          5) (K + 90))
          (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K +
            6)))))))) :=
      NDP.allE_same_any NDP.hyp1
    have wf90 : NDP ZFAxP [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (fWFP (K + 60) (K + 90)) := NDP.andEL NDP.hyp2
    have cA : NDP ZFAxP [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (.imp (.mem (K + 4) (K + 90)) (.and (fWFP (K + 60) (K + 4))
          (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K + 6)))))) := by
      refine .impI (NDP.andI ?_ ?_)
      · exact mp2 (wfElemAny kS _ K (K + 90) (K + 4) (by omega) (by omega) (by omega) (by omega))
          (NDP.weaken1 wf90) NDP.hyp0
      · exact mp (NDP.allE_same_any (φ := .imp (.mem (K + 4) (K + 90))
          (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K +
            6))))) (NDP.andER NDP.hyp3))
          NDP.hyp0
    have cB : NDP ZFAxP [.mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91),
      fPinvG K ψ d h (K + 90)]
        (.imp (.ex (K + 5) (.and (.mem (K + 5) (K + 90))
          (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))))
          (.and (fWFP (K + 60) (K + 4))
            (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K + 6)))))) := by
      refine .impI
        (exE (by hyg [fPhiG, fPinvG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
        (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) NDP.hyp0 ?_)
      refine exE (by hyg [fPhiG, fPinvG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
        (by hyg [fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) (NDP.andER NDP.hyp0) ?_
      have wf5 : NDP ZFAxP [.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
          .and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
          .ex (K + 5) (.and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
          .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
          (fWFP (K + 60) (K + 5)) :=
        mp2 (wfElemAny kS _ K (K + 90) (K + 5) (by omega) (by omega) (by omega) (by omega))
          (NDP.andEL hyp5) (NDP.andEL NDP.hyp1)
      have wf6 : NDP ZFAxP [.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
          .and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
          .ex (K + 5) (.and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
          .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
          (fWFP (K + 60) (K + 6)) := by
        refine mp (wfSetAny kS _ K (K + 6) (K + 3) (by omega) (by omega) (by omega) (by omega)
          (by omega))
            (allI (by hyg [fPhiG, fPinvG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
            (.impI ?_))
        have sub := allE' (Γ := [.mem (K + 3) (K + 6),
            .and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
            .and (.mem (K + 5) (K + 90))
              (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
            .ex (K + 5) (.and (.mem (K + 5) (K + 90))
              (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K +
                6))))),
            .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)])
          (x := K+60) (y := K+3) (φ := .imp (.mem (K + 60) (K + 6)) (.mem (K + 60) (K + 5)))
          (ψ := .imp (.mem (K + 3) (K + 6)) (.mem (K + 3) (K + 5)))
          (by hyg) (by hyg) (by hyg) (NDP.andEL NDP.hyp1)
        exact mp2 (wfElemAny kS _ K (K + 5) (K + 3) (by omega) (by omega) (by omega) (by omega))
          (NDP.weaken1 wf5) (mp sub NDP.hyp0)
      have mw : NDP ZFAxP [.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
          .and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))),
          .ex (K + 5) (.and (.mem (K + 5) (K + 90))
            (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))),
          .mem (K + 4) (K + 91), fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
          (fMinW K ψ d h (K + 4) (K + 6)) := NDP.andER NDP.hyp0
      exact NDP.andI (NDP.andEL mw) (NDP.exI_same (NDP.andI wf6 (NDP.andEL (NDP.andER mw))))
    exact mp3 (by taut) phi4 cA cB |>.impE NDP.hyp0
  have p1 : NDP ZFAxP [fPhiG K ψ d h (K + 90) (K + 91),
    fPinvG K ψ d h (K + 90)] (fWFP (K + 60) (K + 91)) :=
    mp (wfSetAny kS _ K (K + 91) (K + 4) (by omega) (by omega) (by omega) (by omega) (by omega))
      (allI (by hyg [fPhiG, fPinvG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
        (.impI (NDP.andEL (mp (NDP.allE_same_any (φ := .imp (.mem (K + 4) (K + 91))
          (.and (fWFP (K + 60) (K + 4))
            (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K +
              6)))))) (NDP.weaken1 key))
          NDP.hyp0))))
  have p2 : NDP ZFAxP [fPhiG K ψ d h (K + 90) (K + 91), fPinvG K ψ d h (K + 90)]
      (.all (K + 4) (.imp (.mem (K + 4) (K + 91))
        (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K + 6)))))) :=
    allI (by hyg [fPhiG, fPinvG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (.impI (NDP.andER (mp (NDP.allE_same_any (φ := .imp (.mem (K + 4) (K + 91))
          (.and (fWFP (K + 60) (K + 4))
            (.ex (K + 6) (.and (fWFP (K + 60) (K + 6)) (psi2P ψ d h (K + 4) (K +
              6)))))) (NDP.weaken1 key))
          NDP.hyp0)))
  exact NDP.andI p1 p2

/-- G7: minimal witnesses exist (via `MinWitStmt` at base `K + 61`). -/
def minWEx (kS : StagesKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) (p : Nat) (hp : p < K) :
    NDP ZFAxP Γ (.imp (.ex (K + 4) (.and (fWFP (K + 60) (K + 4)) (psi2P ψ d h (K + 4) p)))
      (.ex (K + 4) (fMinW K ψ d h (K + 4) p))) := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  have mw := kS.minWit [] (K + 61) (K + 4) (K + 3) (K + 1) (K + 2) (psi2P ψ d h (K + 4) p)
    (by omega) (by omega) (by omega) (by omega)
    (psi2_fresh hψ (a := K+4) (b := p) (K' := K+61) (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (psi2_usesVar hψ (a := K+4) (b := p) (v := K+3) (by omega) (by omega) (by omega))
    (psi2_usesVar hψ (a := K+4) (b := p) (v := K+1) (by omega) (by omega) (by omega))
    (psi2_usesVar hψ (a := K+4) (b := p) (v := K+2) (by omega) (by omega) (by omega))
    (psi2_hasBound_ge hψ (a := K+4) (b := p) (v := K+4) (by omega))
  rw [psi2_sub1 hψ (a := K+4) (b := p) (y := K+3) (by omega) (by omega) (by omega)] at mw
  have sh := kS.shift [] (K + 60) (K + 61) (K + 4) (by omega) (by omega)
  have c1 : NDP ZFAxP [] (.imp (.and (fWFP (K + 60) (K + 4)) (psi2P ψ d h (K + 4) p))
      (.and (fWFP (K + 61) (K + 4)) (psi2P ψ d h (K + 4) p))) := mp (by taut) sh
  have c2 : NDP ZFAxP [] (.imp (.and (fWFP (K + 61) (K + 4)) (.and (psi2P ψ d h (K + 4) p)
      (.all (K + 1) (.imp (fIsHierP (K + 61) (K + 1)) (.all (K + 2) (.imp (.mem (K + 2) (K + 1))
        (.imp (.ex (K + 3) (.and (.mem (K + 3) (K + 2)) (psi2P ψ d h (K + 3) p))) (.mem (K + 4) (K +
          2)))))))))
      (fMinW K ψ d h (K + 4) p)) := by
    unfold fMinW; exact mp (by taut) sh
  refine ofNil (.impI ?_)
  exact exMono (K + 4) c2 (mp (NDP.weakenNil mw) (exMono (K + 4) c1 NDP.hyp0))

/-- G4 auxiliary: for a fixed `u = K+5`, `⋃_{p ⊆ u} MinW(·, p)` exists. -/
def tuLemma (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) :
    NDP ZFAxP [] (.ex (K + 12) (.all (K + 4) (.iff (.mem (K + 4) (K + 12))
      (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))  :=
        by
  have hK := hψ.fresh
  have hhK := hψ.hh
  have pw := kB.pow [] (K + 5) (K + 10) (K + 6) (K + 60) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine exE (by hyg) (by hyg [fSubP, fMinW, fWFP, fIsHierP, fRegOnP, psi2_hasFree hψ]) pw ?_
  let Pc : FOFormulaP := .all (K + 6) (.iff (.mem (K + 6) (K + 10))
    (.all (K + 60) (.imp (.mem (K + 60) (K + 6)) (.mem (K + 60) (K + 5)))))
  have ms : NDP ZFAxP [Pc] (.all (K + 6) (.imp (.mem (K + 6) (K + 10)) (.ex (K + 11) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 11)) (fMinW K ψ d h (K + 4) (K + 6))))))) :=
    allI (by hyg [Pc]) (.impI (Mset kB hψ _ (K + 6) (K +
      11) (Or.inr ⟨Nat.le_refl _, by omega⟩) (by omega) (by omega)
      (by omega)))
  have iu :=
    iunion kB [Pc] (K + 10) (K + 12) (K + 6) (K + 4) (K + 11) (fMinW K ψ d h (K + 4) (K + 6))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
  refine exE (by hyg [Pc]) (by hyg [fSubP, fMinW, fWFP, fIsHierP, fRegOnP, psi2_hasFree hψ])
    (mp iu ms) ?_
  let Tc : FOFormulaP := .all (K + 4) (.iff (.mem (K + 4) (K + 12))
    (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6)))))
  refine NDP.exI_same
    (allI (by hyg [Tc, Pc, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) ?_)
  have t4 : NDP ZFAxP [Tc, Pc] (.iff (.mem (K + 4) (K + 12))
      (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))))) :=
    NDP.allE_same_any NDP.hyp0
  have fw : NDP ZFAxP [Tc, Pc]
      (.imp (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))))
        (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))) := by
    refine .impI (exE (by hyg [Tc, Pc, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (by hyg) NDP.hyp0 ?_)
    have p6 : NDP ZFAxP [.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6)),
        .ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))), Tc, Pc]
        (.iff (.mem (K + 6) (K + 10)) (fSubP (K + 60) (K + 6) (K + 5))) :=
          NDP.allE_same_any NDP.hyp3
    exact NDP.exI_same (NDP.andI (mp (NDP.iffEL p6) (NDP.andEL NDP.hyp0)) (NDP.andER NDP.hyp0))
  have bw : NDP ZFAxP [Tc, Pc]
      (.imp (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))
        (.ex (K + 6) (.and (.mem (K + 6) (K + 10)) (fMinW K ψ d h (K + 4) (K + 6))))) := by
    refine .impI (exE (by hyg [Tc, Pc, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ])
      (by hyg) NDP.hyp0 ?_)
    have p6 : NDP ZFAxP [.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)),
        .ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))), Tc, Pc]
        (.iff (.mem (K + 6) (K + 10)) (fSubP (K + 60) (K + 6) (K + 5))) :=
          NDP.allE_same_any NDP.hyp3
    exact NDP.exI_same (NDP.andI (mp (NDP.iffER p6) (NDP.andEL NDP.hyp0)) (NDP.andER NDP.hyp0))
  exact mp3 (by taut) t4 fw bw

def tuAllLemma (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) (Y : Nat) (_hY : K + 70 ≤ Y) :
    NDP ZFAxP [] (.all (K + 5) (.imp (.mem (K + 5) Y) (.ex (K + 12) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 12))
        (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K +
          6))))))))) :=
  allI (by hyg) (.impI (NDP.weaken1 (tuLemma kB hψ)))

def phiTotalAux (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) (Y Y' : Nat)
    (hY : K + 70 ≤ Y) (hY' : K + 70 ≤ Y') (hne : Y ≠ Y')
    (tuAll : NDP ZFAxP [] (.all (K + 5) (.imp (.mem (K + 5) Y) (.ex (K + 12) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 12))
        (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K +
          6)))))))))) :
    NDP ZFAxP Γ (.ex Y' (fPhiG K ψ d h Y Y')) := by
  have hK := hψ.fresh
  have hhK := hψ.hh
  have iu2 := iunion kB [] Y (K + 13) (K + 5) (K + 4) (K + 12)
    (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_usesVar hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
    (by hyg [fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasBound_ge hψ])
  refine ofNil (exE (by hyg)
    (by hyg [fPhiG, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) (mp iu2 tuAll) ?_)
  let Mc : FOFormulaP :=
    .all (K + 4) (.iff (.mem (K + 4) (K + 13)) (.ex (K + 5) (.and (.mem (K + 5) Y)
    (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))
  have bu := binUnionEx kB [Mc] Y' Y (K + 13) (K + 4) (Ne.symm hne) (by omega) (by omega)
    (by omega) (by omega)
  refine exE (by hyg [Mc, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) (by hyg) bu ?_
  let Uc : FOFormulaP :=
    .all (K + 4) (.iff (.mem (K + 4) Y') (.or (.mem (K + 4) Y) (.mem (K + 4) (K + 13))))
  refine NDP.exI_same
    (allI (by hyg [Uc, Mc, fMinW, fWFP, fIsHierP, fRegOnP, fSubP, psi2_hasFree hψ]) ?_)
  have u4 : NDP ZFAxP [Uc,
    Mc] (.iff (.mem (K + 4) Y') (.or (.mem (K + 4) Y) (.mem (K + 4) (K + 13)))) :=
    NDP.allE_same_any NDP.hyp0
  have m4 : NDP ZFAxP [Uc, Mc] (.iff (.mem (K + 4) (K + 13)) (.ex (K + 5) (.and (.mem (K + 5) Y)
      (.ex (K + 6) (.and (fSubP (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))))) :=
    NDP.allE_same_any NDP.hyp1
  exact mp2 (by taut) u4 m4


/-- G4: the step relation is total. -/
def phiTotal (kB : BasicSetsKitP) (hψ : PsiOK K ψ d h) (Γ : List FOFormulaP) (Y Y' : Nat)
    (hY : K + 70 ≤ Y) (hY' : K + 70 ≤ Y') (hne : Y ≠ Y') :
    NDP ZFAxP Γ (.ex Y' (fPhiG K ψ d h Y Y')) :=
  phiTotalAux kB hψ Γ Y Y' hY hY' hne (tuAllLemma kB hψ Y hY)

end GH

end ConjectureMachines.Semantics.PA.Zf173.HullP
