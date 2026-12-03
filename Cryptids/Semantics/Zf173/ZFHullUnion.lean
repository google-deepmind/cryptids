/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullPairs

/-!
# Hull infrastructure IV: indexed unions, renaming helpers (`Cryptids.Semantics.Zf173.ZFHullUnion`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

theorem hyp4 {Γ : List FOFormula} {a b c d φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

theorem hyp5 {Γ : List FOFormula} {a b c d e φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))))

theorem hyp6 {Γ : List FOFormula} {a b c d e f φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: f :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _)))))))

/-- Rename the bound variable of an existential to a variable unused in the body. -/
theorem exRen {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hy : φ.usesVar y = false) (heq : φ.subst x y = ψ) (d : ND ZFAx Γ (.ex x φ)) :
    ND ZFAx Γ (.ex y ψ) := by
  have h := ND.alphaRename_nil (Ax := ZFAx) (x := x) (y := y) (φ := .not φ)
    (by simp [FOFormula.hasBound, hbx]) (by simp [FOFormula.usesVar, hy])
  have h2 : ND ZFAx Γ (.iff (.ex x φ) (.ex y (φ.subst x y))) :=
    ND.notCongr (ND.weakenNil h)
  rw [heq] at h2
  exact .impE (ND.iffEL h2) d

set_option maxHeartbeats 4000000 in
-- large proof term elaboration
/-- Indexed union: if every `x ∈ A` has a set `{w : R}`, then `⋃_{x∈A} {w : R}` exists. -/
theorem iunion (kB : BasicSetsKit) (Γ : List FOFormula) (A M x w m : Nat) (R : FOFormula)
    (h1 : A ≠ M) (h2 : A ≠ x) (h3 : A ≠ w) (h4 : A ≠ m) (h5 : M ≠ x) (h6 : M ≠ w) (h7 : M ≠ m)
    (h8 : x ≠ w) (h9 : x ≠ m) (h10 : w ≠ m)
    (hRM : R.usesVar M = false) (hRm : R.usesVar m = false)
    (hRx : R.hasBound x = false) (_hRw : R.hasBound w = false) :
    ND ZFAx Γ (.imp (.all x (.imp (.mem x A) (.ex m (.all w (.iff (.mem w m) R)))))
      (.ex M (.all w (.iff (.mem w M) (.ex x (.and (.mem x A) R)))))) := by
  refine ofNil (.impI ?_)
  obtain ⟨b, hb⟩ : ∃ b, b = A + M + x + w + m + R.freshVar + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b + 1 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = b + 2 := ⟨_, rfl⟩
  have hRb : R.usesVar b = false := FOFormula.usesVar_of_ge_freshVar R (by omega)
  have hRy : R.usesVar y = false := FOFormula.usesVar_of_ge_freshVar R (by omega)
  have hRm2 : R.usesVar m2 = false := FOFormula.usesVar_of_ge_freshVar R (by omega)
  have hRbm : R.hasBound m = false := FOFormula.hasBound_eq_false_of_usesVar hRm
  have hRbm2 : R.hasBound m2 = false := FOFormula.hasBound_eq_false_of_usesVar hRm2
  have hRby : R.hasBound y = false := FOFormula.hasBound_eq_false_of_usesVar hRy
  have hRfm : R.hasFree m = false := FOFormula.hasFree_eq_false_of_usesVar hRm
  have hRfm2 : R.hasFree m2 = false := FOFormula.hasFree_eq_false_of_usesVar hRm2
  have hRfy : R.hasFree y = false := FOFormula.hasFree_eq_false_of_usesVar hRy
  have hRfb : R.hasFree b = false := FOFormula.hasFree_eq_false_of_usesVar hRb
  have hRfM : R.hasFree M = false := FOFormula.hasFree_eq_false_of_usesVar hRM
  have sRm : R.subst m m2 = R := FOFormula.subst_noop R hRm
  have sRm2 : R.subst m2 m = R := FOFormula.subst_noop R hRm2
  have sRy : R.subst y m2 = R := FOFormula.subst_noop R hRy
  have sRy' : R.subst y A = R := FOFormula.subst_noop R hRy
  have sRy'' : R.subst y m = R := FOFormula.subst_noop R hRy
  have sRm' : R.subst m y = R := FOFormula.subst_noop R hRm
  -- abbreviations
  let R' : FOFormula := .all w (.iff (.mem w m) R)
  let R2 : FOFormula := .all w (.iff (.mem w m2) R)
  let Hy : FOFormula := .all x (.imp (.mem x A) (.ex m R'))
  -- Step 1: functionality premise of Replacement
  have func : ND ZFAx [Hy] (.all x (.ex y (.all m (.imp R' (.eq m y))))) := by
    refine allI (by hyg [Hy, R']) ?_
    refine ND.byCases (φ := .ex m2 R2) ?_ ?_
    · refine exE (by hyg [Hy, R', R2, hRfm2]) (by hyg [R', hRfm2])
        ND.hyp0 ?_
      refine exI' (x := y) (y := m2) (ψ := .all m (.imp R' (.eq m m2))) (by hyg [R', hRby])
        (by hyg [R', hRbm2])
        (by hyg [R', sRy]) ?_
      refine allI (by hyg [Hy, R', R2, hRfm]) (.impI ?_)
      exact mp2 (charExt kB _ m m2 w R h10 (by omega) hRm hRm2) ND.hyp0 ND.hyp1
    · refine exI' (x := y) (y := m2) (ψ := .all m (.imp R' (.eq m m2))) (by hyg [R', hRby])
        (by hyg [R', hRbm2]) (by hyg [R', sRy]) ?_
      refine allI (by hyg [Hy, R', R2, hRfm]) (.impI ?_)
      have e2 : ND ZFAx [R', FOFormula.not (.ex m2 R2), Hy] (.ex m2 R2) :=
        exI' (x := m2) (y := m) (by hyg [R2, hRbm2]) (by hyg [R2, hRbm])
          (by hyg [R2, R', sRm2]) ND.hyp0
      exact ND.absurd e2 ND.hyp1
  have rep := kB.rep [Hy] A b x y m R' (by omega) h2 (by omega) h4 (by omega) (by omega) (by omega)
    (by omega) h9 (by omega) (by hyg [R', hRb]) (by hyg [R', hRy])
    (by hyg [R', hRx]) (by hyg [R', hRbm])
  refine exE (by hyg [Hy, R', hRfb]) (by hyg [hRfb]) (mp rep func) ?_
  let Bc : FOFormula := .all m (.iff (.mem m b) (.ex x (.and (.mem x A) R')))
  have un : ND ZFAx [Bc,
    Hy] (.ex M (.all w (.iff (.mem w M) (.ex y (.and (.mem w y) (.mem y b)))))) :=
    kB.union _ b M w y (by omega) (by omega) (by omega) h6 (by omega) (by omega)
  refine exE (by hyg [Bc, Hy, R', hRfM]) (by hyg) un ?_
  let Uc : FOFormula := .all w (.iff (.mem w M) (.ex y (.and (.mem w y) (.mem y b))))
  refine ND.exI_same (allI (by hyg [Uc, Bc, Hy, R']) ?_)
  have u0 : ND ZFAx [Uc, Bc, Hy] (.iff (.mem w M) (.ex y (.and (.mem w y) (.mem y b)))) :=
    ND.allE_same_any ND.hyp0
  have fwd : ND ZFAx [Uc, Bc, Hy]
      (.imp (.ex y (.and (.mem w y) (.mem y b))) (.ex x (.and (.mem x A) R))) := by
    refine .impI (exE (by hyg [Uc, Bc, Hy, R', hRfy]) (by hyg [hRfy]) ND.hyp0 ?_)
    have b1 : ND ZFAx [.and (.mem w y) (.mem y b), .ex y (.and (.mem w y) (.mem y b)), Uc, Bc, Hy]
        (.iff (.mem y b) (.ex x (.and (.mem x A) (.all w (.iff (.mem w y) R))))) :=
      allE' (x := m) (y := y) (by hyg [R', hRbm]) (by hyg [R', hRby])
        (by hyg [R', sRm']) ND.hyp3
    have ex1 := mp (ND.iffEL b1) (ND.andER ND.hyp0)
    refine exE (by hyg [Uc, Bc, Hy, R']) (by hyg) ex1 ?_
    have r1 : ND ZFAx [.and (.mem x A) (.all w (.iff (.mem w y) R)),
        .and (.mem w y) (.mem y b), .ex y (.and (.mem w y) (.mem y b)), Uc, Bc, Hy]
        (.iff (.mem w y) R) := ND.allE_same_any (ND.andER ND.hyp0)
    exact ND.exI_same (ND.andI (ND.andEL ND.hyp0) (mp (ND.iffEL r1) (ND.andEL ND.hyp1)))
  have bwd : ND ZFAx [Uc, Bc, Hy]
      (.imp (.ex x (.and (.mem x A) R)) (.ex y (.and (.mem w y) (.mem y b)))) := by
    refine .impI (exE (by hyg [Uc, Bc, Hy, R']) (by hyg) ND.hyp0 ?_)
    have hx : ND ZFAx [.and (.mem x A) R, .ex x (.and (.mem x A) R), Uc, Bc, Hy] (.ex m R') :=
      mp (ND.allE_same_any hyp4) (ND.andEL ND.hyp0)
    refine exE (by hyg [Uc, Bc, Hy, R', hRfm]) (by hyg [hRfm]) hx ?_
    have mb : ND ZFAx [R', .and (.mem x A) R, .ex x (.and (.mem x A) R), Uc, Bc, Hy] (.mem m b) :=
      mp (ND.iffER (ND.allE_same_any (φ := .iff (.mem m b) (.ex x (.and (.mem x A) R'))) hyp4))
        (ND.exI_same (ND.andI (ND.andEL ND.hyp1) ND.hyp0))
    have wm : ND ZFAx [R', .and (.mem x A) R, .ex x (.and (.mem x A) R), Uc, Bc, Hy] (.mem w m) :=
      mp (ND.iffER (ND.allE_same_any (φ := .iff (.mem w m) R) ND.hyp0)) (ND.andER ND.hyp1)
    exact exI' (x := y) (y := m) (by hyg) (by hyg) (by hyg) (ND.andI wm mb)
  exact mp3 (by taut) u0 fwd bwd

end H

end ConjectureMachines.Semantics.Zf173
