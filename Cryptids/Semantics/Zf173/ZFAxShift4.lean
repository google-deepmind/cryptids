/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFBasicSets3

/-!
# Shifted Concrete ZF Axioms (`Cryptids.Semantics.Zf173.ZFAxShift4`)

Derives the `(· + 4)`-renamed versions of the four closed/0-1-free axioms of `ZFAx`
(`foAxExt`, `foAxPow`, `foAxUni`, `foAxInf`) in `ND ZFAx []`.

Constructive: `#print axioms` ⊆ `[propext, Quot.sound]`.
-/

@[expose] public section

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- `foAxExt` with variables shifted by `+ 4` (`0,1,2 ↦ 4,5,6`). -/
theorem foAxExt_shift4 : ND ZFAx [] (extShape 4 5 6) :=
  extStmt [] 4 5 6 (by omega) (by omega)

/-- `foAxPow` with variables shifted by `+ 4` (`0,1,2,3 ↦ 4,5,6,7`). -/
theorem foAxPow_shift4 : ND ZFAx [] (powShape 4 5 6 7) :=
  powWeak 4 5 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `foAxUni` with variables shifted by `+ 4` (`0,1,2,3 ↦ 4,5,6,7`). -/
theorem foAxUni_shift4 : ND ZFAx [] (uniShape 4 5 6 7) :=
  uniWeak 4 5 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `foAxInf` with variables shifted by `+ 4` (`0,1,2 ↦ 4,5,6`). -/
theorem foAxInf_shift4 : ND ZFAx [] (infShape 4 5 4 6 5) := by
  have h0 : ND ZFAx [] (infShape 4 10 11 12 13) :=
    infStmt [] 4 10 11 12 13 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Step 1: rename `12 ↦ 6` inside `∃ 12, ...`
  have h1 : ND ZFAx [] (.iff
      (.ex 12 (.and (.mem 12 10) (.all 13 (.iff (.mem 13 12) (.eq 13 11)))))
      (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 11)))))) := by
    have ha := exAlphaNil (Ax := ZFAx) (x := 12) (y := 6)
      (φ := .and (.mem 12 10) (.all 13 (.iff (.mem 13 12) (.eq 13 11))))
      (by simp [FOFormula.hasBound, natEq])
      (by simp [FOFormula.usesVar, natEq])
    have hs : (FOFormula.and (.mem 12 10) (.all 13 (.iff (.mem 13 12) (.eq 13 11)))).subst 12 6 =
        .and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 11))) := by
      simp [FOFormula.subst]
    rwa [hs] at ha
  -- Step 2: rename `11 ↦ 4` inside `∀ 11, ...`
  have h2 : ND ZFAx [] (.iff
      (.all 11 (.imp (.mem 11 10) (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6)
        (.eq 13 11)))))))
      (.all 4 (.imp (.mem 4 10) (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6)
        (.eq 13 4)))))))) := by
    have ha := ND.alphaRename_nil (Ax := ZFAx) (x := 11) (y := 4)
      (φ := .imp (.mem 11 10) (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 11))))))
      (by simp [FOFormula.hasBound, natEq])
      (by simp [FOFormula.usesVar, natEq])
    have hs : (FOFormula.imp (.mem 11 10) (.ex 6 (.and (.mem 6 10)
        (.all 13 (.iff (.mem 13 6) (.eq 13 11)))))).subst 11 4 =
        .imp (.mem 4 10) (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 4))))) := by
      simp [FOFormula.subst]
    rwa [hs] at ha
  -- Step 3: rename `10 ↦ 5` inside `∃ 10, ...` (note `5` does not occur yet!)
  have h3 : ND ZFAx [] (.iff
      (.ex 10 (.and (.mem 4 10) (.all 4 (.imp (.mem 4 10)
        (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 4)))))))))
      (.ex 5 (.and (.mem 4 5) (.all 4 (.imp (.mem 4 5)
        (.ex 6 (.and (.mem 6 5) (.all 13 (.iff (.mem 13 6) (.eq 13 4)))))))))) := by
    have ha := exAlphaNil (Ax := ZFAx) (x := 10) (y := 5)
      (φ := .and (.mem 4 10) (.all 4 (.imp (.mem 4 10)
        (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 4))))))))
      (by simp [FOFormula.hasBound, natEq])
      (by simp [FOFormula.usesVar, natEq])
    have hs : (FOFormula.and (.mem 4 10) (.all 4 (.imp (.mem 4 10)
        (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 4)))))))).subst 10 5 =
        .and (.mem 4 5) (.all 4 (.imp (.mem 4 5)
          (.ex 6 (.and (.mem 6 5) (.all 13 (.iff (.mem 13 6) (.eq 13 4))))))) := by
      simp [FOFormula.subst]
    rwa [hs] at ha
  -- Step 4: rename `13 ↦ 5` inside `∀ 13, ...`
  have h4 : ND ZFAx [] (.iff
      (.all 13 (.iff (.mem 13 6) (.eq 13 4)))
      (.all 5 (.iff (.mem 5 6) (.eq 5 4)))) := by
    have ha := ND.alphaRename_nil (Ax := ZFAx) (x := 13) (y := 5)
      (φ := .iff (.mem 13 6) (.eq 13 4))
      (by simp [FOFormula.hasBound])
      (by simp [FOFormula.usesVar, natEq])
    have hs : (FOFormula.iff (.mem 13 6) (.eq 13 4)).subst 13 5 =
        .iff (.mem 5 6) (.eq 5 4) := by
      simp [FOFormula.subst]
    rwa [hs] at ha
  have hiff12 : ND ZFAx [] (.iff (infShape 4 10 11 12 13)
      (.ex 10 (.and (.mem 4 10) (.all 4 (.imp (.mem 4 10)
        (.ex 6 (.and (.mem 6 10) (.all 13 (.iff (.mem 13 6) (.eq 13 4)))))))))) :=
    exCongrNil (andCongrG (ND.iffRefl _)
      (ND.iffTrans (ND.allCongr_nil (ND.impCongr (ND.iffRefl _) h1)) h2))
  have hiff4 : ND ZFAx [] (.iff
      (.ex 5 (.and (.mem 4 5) (.all 4 (.imp (.mem 4 5)
        (.ex 6 (.and (.mem 6 5) (.all 13 (.iff (.mem 13 6) (.eq 13 4)))))))))
      (infShape 4 5 4 6 5)) :=
    exCongrNil (andCongrG (ND.iffRefl _)
      (ND.allCongr_nil (ND.impCongr (ND.iffRefl _) (exCongrNil (andCongrG (ND.iffRefl _) h4)))))
  exact ndIffMP (ND.iffTrans hiff12 (ND.iffTrans h3 hiff4)) h0

end ConjectureMachines.Semantics.Zf173
