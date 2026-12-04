/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullBase

/-!
# Hull transport between `fWF` bases (`Cryptids.Semantics.Zf173.ZFHullTransport`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

theorem fSub_alpha (Γ : List FOFormula) (K W p u : Nat) (hp : p < K) (hu : u < K) (hKW : K < W) :
    ND ZFAx Γ (.iff (fSub W p u) (fSub K p u)) := by
  have h := ND.alphaRename_nil (Ax := ZFAx) (x := W) (y := K)
    (φ := .imp (.mem W p) (.mem W u)) (by hyg) (by hyg)
  have e : (FOFormula.imp (.mem W p) (.mem W u)).subst W K = .imp (.mem K p) (.mem K u) := by hyg
  rw [e] at h
  exact ofNil h

theorem hullTransport (kS : StagesKit) (Γ : List FOFormula) (K W : Nat) (hKW : K < W)
    (ψ : FOFormula) (d h C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K) :
    ND ZFAx Γ (.imp (.ex C (.and (fWF W C) (.and (hullClos W ψ d h C u p w) (hullSeed W ψ d C w))))
      (.ex C (.and (fWF K C) (.and (hullClos K ψ d h C u p w) (hullSeed K ψ d C w))))) := by
  have sh : ∀ x, x < K → ND ZFAx [] (.iff (fWF W x) (fWF K x)) := fun x hx =>
    kS.shift [] W K x (by omega) hx
  -- E (backwards) and F (forwards) for a fixed `p`-like variable
  have Ebw : ∀ (χ : FOFormula),
    ND ZFAx [] (.imp (.ex w (.and (fWF K w) χ)) (.ex w (.and (fWF W w) χ))) :=
    fun χ => .impI (exMono w (mp (by taut) (sh w hw)) ND.hyp0)
  have Efw : ∀ (χ : FOFormula),
    ND ZFAx [] (.imp (.ex w (.and (fWF W w) χ)) (.ex w (.and (fWF K w) χ))) :=
    fun χ => .impI (exMono w (mp (by taut) (sh w hw)) ND.hyp0)
  have Ffw : ∀ (χ : FOFormula), ND ZFAx []
      (.imp (.ex w (.and (fWF W w) (.and (.mem w C) χ)))
        (.ex w (.and (fWF K w) (.and (.mem w C) χ)))) :=
    fun χ => .impI (exMono w (mp (by taut) (sh w hw)) ND.hyp0)
  have Apf : ND ZFAx [] (.imp (.ex p (.and (fWF W p) (psi2 ψ d h u p)))
      (.ex p (.and (fWF K p) (psi2 ψ d h u p)))) :=
    .impI (exMono p (mp (by taut) (sh p hp)) ND.hyp0)
  have Bpf : ND ZFAx []
      (.imp (.all p (.imp (fWF W p) (.imp (fSub W p u)
          (.imp (.ex w (.and (fWF W w) (psi2 ψ d h w p)))
            (.ex w (.and (fWF W w) (.and (.mem w C) (psi2 ψ d h w p))))))))
        (.all p (.imp (fWF K p) (.imp (fSub K p u)
          (.imp (.ex w (.and (fWF K w) (psi2 ψ d h w p)))
            (.ex w (.and (fWF K w) (.and (.mem w C) (psi2 ψ d h w p))))))))) := by
    refine .impI (allMono p ?_ ND.hyp0)
    exact mp4 (by taut) (sh p hp) (fSub_alpha [] K W p u hp hu hKW) (Ebw (psi2 ψ d h w p))
      (Ffw (psi2 ψ d h w p))
  have Cl : ND ZFAx [] (.imp (hullClos W ψ d h C u p w) (hullClos K ψ d h C u p w)) := by
    refine .impI (allMono u ?_ ND.hyp0)
    exact mp3 (by taut) (sh u hu) Apf Bpf
  have Sd : ND ZFAx [] (.imp (hullSeed W ψ d C w) (hullSeed K ψ d C w)) := by
    unfold hullSeed
    exact mp2 (by taut) (Ebw (ψ.subst d w)) (Ffw (ψ.subst d w))
  refine ofNil (.impI (exMono C ?_ ND.hyp0))
  exact mp3 (by taut) (sh C hC) Cl Sd

end H

end ConjectureMachines.Semantics.Zf173
