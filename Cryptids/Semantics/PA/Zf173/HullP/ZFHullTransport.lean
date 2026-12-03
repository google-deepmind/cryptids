/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullBase

/-!
# Hull transport between `fWFP` bases (`Cryptids.Semantics.PA.Zf173.HullP.ZFHullTransport`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

def fSub_alpha (Γ : List FOFormulaP) (K W p u : Nat) (hp : p < K) (hu : u < K) (hKW : K < W) :
    NDP ZFAxP Γ (.iff (fSubP W p u) (fSubP K p u)) := by
  have h := NDP.alphaRename_nil (Ax := ZFAxP) (x := W) (y := K)
    (φ := .imp (.mem W p) (.mem W u)) (by hyg) (by hyg)
  have e : (FOFormulaP.imp (.mem W p) (.mem W u)).subst W K = .imp (.mem K p) (.mem K u) := by hyg
  rw [e] at h
  exact ofNil h

def hullTransport (kS : StagesKitP) (Γ : List FOFormulaP) (K W : Nat) (hKW : K < W)
    (ψ : FOFormulaP) (d h C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K) :
    NDP ZFAxP Γ (.imp (.ex C (.and (fWFP W C) (.and (hullClosP W ψ d h C u p w)
      (hullSeedP W ψ d C w))))
      (.ex C (.and (fWFP K C) (.and (hullClosP K ψ d h C u p w) (hullSeedP K ψ d C w))))) := by
  have sh : ∀ x, x < K → NDP ZFAxP [] (.iff (fWFP W x) (fWFP K x)) := fun x hx =>
    kS.shift [] W K x (by omega) hx
  -- E (backwards) and F (forwards) for a fixed `p`-like variable
  have Ebw : ∀ (χ : FOFormulaP),
    NDP ZFAxP [] (.imp (.ex w (.and (fWFP K w) χ)) (.ex w (.and (fWFP W w) χ))) :=
    fun χ => .impI (exMono w (mp (by taut) (sh w hw)) NDP.hyp0)
  have Efw : ∀ (χ : FOFormulaP),
    NDP ZFAxP [] (.imp (.ex w (.and (fWFP W w) χ)) (.ex w (.and (fWFP K w) χ))) :=
    fun χ => .impI (exMono w (mp (by taut) (sh w hw)) NDP.hyp0)
  have Ffw : ∀ (χ : FOFormulaP), NDP ZFAxP []
      (.imp (.ex w (.and (fWFP W w) (.and (.mem w C) χ))) (.ex w (.and (fWFP K w)
        (.and (.mem w C) χ)))) :=
    fun χ => .impI (exMono w (mp (by taut) (sh w hw)) NDP.hyp0)
  have Apf : NDP ZFAxP [] (.imp (.ex p (.and (fWFP W p) (psi2P ψ d h u p)))
      (.ex p (.and (fWFP K p) (psi2P ψ d h u p)))) :=
    .impI (exMono p (mp (by taut) (sh p hp)) NDP.hyp0)
  have Bpf : NDP ZFAxP []
      (.imp (.all p (.imp (fWFP W p) (.imp (fSubP W p u)
          (.imp (.ex w (.and (fWFP W w) (psi2P ψ d h w p)))
            (.ex w (.and (fWFP W w) (.and (.mem w C) (psi2P ψ d h w p))))))))
        (.all p (.imp (fWFP K p) (.imp (fSubP K p u)
          (.imp (.ex w (.and (fWFP K w) (psi2P ψ d h w p)))
            (.ex w (.and (fWFP K w) (.and (.mem w C) (psi2P ψ d h w p))))))))) := by
    refine .impI (allMono p ?_ NDP.hyp0)
    exact mp4 (by taut) (sh p hp) (fSub_alpha [] K W p u hp hu hKW) (Ebw (psi2P ψ d h w p))
      (Ffw (psi2P ψ d h w p))
  have Cl : NDP ZFAxP [] (.imp (hullClosP W ψ d h C u p w) (hullClosP K ψ d h C u p w)) := by
    refine .impI (allMono u ?_ NDP.hyp0)
    exact mp3 (by taut) (sh u hu) Apf Bpf
  have Sd : NDP ZFAxP [] (.imp (hullSeedP W ψ d C w) (hullSeedP K ψ d C w)) := by
    unfold hullSeedP
    exact mp2 (by taut) (Ebw (ψ.subst d w)) (Ffw (ψ.subst d w))
  refine ofNil (.impI (exMono C ?_ NDP.hyp0))
  exact mp3 (by taut) (sh C hC) Cl Sd

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
