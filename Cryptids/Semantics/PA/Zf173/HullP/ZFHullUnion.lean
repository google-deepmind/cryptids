/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullPairs

/-!
# Hull infrastructure IV: indexed unions, renaming helpers
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullUnion`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

def hyp4 {Γ : List FOFormulaP} {a b c d φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

def hyp5 {Γ : List FOFormulaP} {a b c d e φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: e :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))))

def hyp6 {Γ : List FOFormulaP} {a b c d e f φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: e :: f :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _)))))))

/-- Rename the bound variable of an existential to a variable unused in the body. -/
def exRen {Γ : List FOFormulaP} {x y : Nat} {φ ψ : FOFormulaP} (hbx : φ.hasBound x = false)
    (hy : φ.usesVar y = false) (heq : φ.subst x y = ψ) (d : NDP ZFAxP Γ (.ex x φ)) :
    NDP ZFAxP Γ (.ex y ψ) := by
  have h := NDP.alphaRename_nil (Ax := ZFAxP) (x := x) (y := y) (φ := .not φ)
    (by simp [FOFormulaP.not, FOFormulaP.hasBound, hbx])
    (by simp [FOFormulaP.not, FOFormulaP.usesVar, hy])
  have h2 : NDP ZFAxP Γ (.iff (.ex x φ) (.ex y (φ.subst x y))) := by
    have hn := NDP.notCongr (Γ := Γ) (NDP.weakenNil h)
    simp only [FOFormulaP.ex, FOFormulaP.not, FOFormulaP.subst] at hn ⊢
    exact hn
  rw [heq] at h2
  exact .impE (NDP.iffEL h2) d

/-- Indexed union: if every `x ∈ A` has a set `{w : R}`, then `⋃_{x∈A} {w : R}` exists. -/
def iunion (kB : BasicSetsKitP) (Γ : List FOFormulaP) (A M x w m : Nat) (R : FOFormulaP)
    (h1 : A ≠ M) (h2 : A ≠ x) (h3 : A ≠ w) (h4 : A ≠ m) (h5 : M ≠ x) (h6 : M ≠ w) (h7 : M ≠ m)
    (h8 : x ≠ w) (h9 : x ≠ m) (h10 : w ≠ m)
    (hRM : R.usesVar M = false) (hRm : R.usesVar m = false)
    (hRx : R.hasBound x = false) (_hRw : R.hasBound w = false) :
    NDP ZFAxP Γ (.imp (.all x (.imp (.mem x A) (.ex m (.all w (.iff (.mem w m) R)))))
      (.ex M (.all w (.iff (.mem w M) (.ex x (.and (.mem x A) R)))))) := by
  refine ofNil (.impI ?_)
  let b := A + M + x + w + m + R.freshVar + 1
  have hb : b = A + M + x + w + m + R.freshVar + 1 := rfl
  let y := b + 1
  have hy : y = b + 1 := rfl
  let m2 := b + 2
  have hm2 : m2 = b + 2 := rfl
  have hRb : R.usesVar b = false := FOFormulaP.usesVar_of_ge_freshVar R (by omega)
  have hRy : R.usesVar y = false := FOFormulaP.usesVar_of_ge_freshVar R (by omega)
  have hRm2 : R.usesVar m2 = false := FOFormulaP.usesVar_of_ge_freshVar R (by omega)
  have hRbm : R.hasBound m = false := FOFormulaP.hasBound_eq_false_of_usesVar hRm
  have hRbm2 : R.hasBound m2 = false := FOFormulaP.hasBound_eq_false_of_usesVar hRm2
  have hRby : R.hasBound y = false := FOFormulaP.hasBound_eq_false_of_usesVar hRy
  have hRfm : R.hasFree m = false := FOFormulaP.hasFree_eq_false_of_usesVar hRm
  have hRfm2 : R.hasFree m2 = false := FOFormulaP.hasFree_eq_false_of_usesVar hRm2
  have hRfy : R.hasFree y = false := FOFormulaP.hasFree_eq_false_of_usesVar hRy
  have hRfb : R.hasFree b = false := FOFormulaP.hasFree_eq_false_of_usesVar hRb
  have hRfM : R.hasFree M = false := FOFormulaP.hasFree_eq_false_of_usesVar hRM
  have sRm : R.subst m m2 = R := FOFormulaP.subst_noop R hRm
  have sRm2 : R.subst m2 m = R := FOFormulaP.subst_noop R hRm2
  have sRy : R.subst y m2 = R := FOFormulaP.subst_noop R hRy
  have sRy' : R.subst y A = R := FOFormulaP.subst_noop R hRy
  have sRy'' : R.subst y m = R := FOFormulaP.subst_noop R hRy
  have sRm' : R.subst m y = R := FOFormulaP.subst_noop R hRm
  -- abbreviations
  let R' : FOFormulaP := .all w (.iff (.mem w m) R)
  let R2 : FOFormulaP := .all w (.iff (.mem w m2) R)
  let Hy : FOFormulaP := .all x (.imp (.mem x A) (.ex m R'))
  -- Step 1: functionality premise of Replacement
  have func : NDP ZFAxP [Hy] (.all x (.ex y (.all m (.imp R' (.eq m y))))) := by
    refine allI (by hyg [Hy, R']) ?_
    refine NDP.byCases (φ := .ex m2 R2) ?_ ?_
    · refine exE (by hyg [Hy, R', R2, hRfm2]) (by hyg [R', hRfm2])
        NDP.hyp0 ?_
      refine exI' (x := y) (y := m2) (ψ := .all m (.imp R' (.eq m m2))) (by hyg [R', hRby])
        (by hyg [R', hRbm2])
        (by hyg [R', sRy]) ?_
      refine allI (by hyg [Hy, R', R2, hRfm]) (.impI ?_)
      exact mp2 (charExt kB _ m m2 w R h10 (by omega) hRm hRm2) NDP.hyp0 NDP.hyp1
    · refine exI' (x := y) (y := m2) (ψ := .all m (.imp R' (.eq m m2))) (by hyg [R', hRby])
        (by hyg [R', hRbm2]) (by hyg [R', sRy]) ?_
      refine allI (by hyg [Hy, R', R2, hRfm]) (.impI ?_)
      have e2 : NDP ZFAxP [R', FOFormulaP.not (.ex m2 R2), Hy] (.ex m2 R2) :=
        exI' (x := m2) (y := m) (by hyg [R2, hRbm2]) (by hyg [R2, hRbm])
          (by hyg [R2, R', sRm2]) NDP.hyp0
      exact NDP.absurd e2 NDP.hyp1
  have rep := kB.rep [Hy] A b x y m R' (by omega) h2 (by omega) h4 (by omega) (by omega) (by omega)
    (by omega) h9 (by omega) (by hyg [R', hRb]) (by hyg [R', hRy])
    (by hyg [R', hRx]) (by hyg [R', hRbm])
  refine exE (by hyg [Hy, R', hRfb]) (by hyg [hRfb]) (mp rep func) ?_
  let Bc : FOFormulaP := .all m (.iff (.mem m b) (.ex x (.and (.mem x A) R')))
  have un : NDP ZFAxP [Bc,
    Hy] (.ex M (.all w (.iff (.mem w M) (.ex y (.and (.mem w y) (.mem y b)))))) :=
    kB.union _ b M w y (by omega) (by omega) (by omega) h6 (by omega) (by omega)
  refine exE (by hyg [Bc, Hy, R', hRfM]) (by hyg) un ?_
  let Uc : FOFormulaP := .all w (.iff (.mem w M) (.ex y (.and (.mem w y) (.mem y b))))
  refine NDP.exI_same (allI (by hyg [Uc, Bc, Hy, R']) ?_)
  have u0 : NDP ZFAxP [Uc, Bc, Hy] (.iff (.mem w M) (.ex y (.and (.mem w y) (.mem y b)))) :=
    NDP.allE_same_any NDP.hyp0
  have fwd : NDP ZFAxP [Uc, Bc, Hy]
      (.imp (.ex y (.and (.mem w y) (.mem y b))) (.ex x (.and (.mem x A) R))) := by
    refine .impI (exE (by hyg [Uc, Bc, Hy, R', hRfy]) (by hyg [hRfy]) NDP.hyp0 ?_)
    have b1 : NDP ZFAxP [.and (.mem w y) (.mem y b), .ex y (.and (.mem w y) (.mem y b)), Uc, Bc, Hy]
        (.iff (.mem y b) (.ex x (.and (.mem x A) (.all w (.iff (.mem w y) R))))) :=
      allE' (x := m) (y := y) (by hyg [R', hRbm]) (by hyg [R', hRby])
        (by hyg [R', sRm']) NDP.hyp3
    have ex1 := mp (NDP.iffEL b1) (NDP.andER NDP.hyp0)
    refine exE (by hyg [Uc, Bc, Hy, R']) (by hyg) ex1 ?_
    have r1 : NDP ZFAxP [.and (.mem x A) (.all w (.iff (.mem w y) R)),
        .and (.mem w y) (.mem y b), .ex y (.and (.mem w y) (.mem y b)), Uc, Bc, Hy]
        (.iff (.mem w y) R) := NDP.allE_same_any (NDP.andER NDP.hyp0)
    exact NDP.exI_same (NDP.andI (NDP.andEL NDP.hyp0) (mp (NDP.iffEL r1) (NDP.andEL NDP.hyp1)))
  have bwd : NDP ZFAxP [Uc, Bc, Hy]
      (.imp (.ex x (.and (.mem x A) R)) (.ex y (.and (.mem w y) (.mem y b)))) := by
    refine .impI (exE (by hyg [Uc, Bc, Hy, R']) (by hyg) NDP.hyp0 ?_)
    have hx : NDP ZFAxP [.and (.mem x A) R, .ex x (.and (.mem x A) R), Uc, Bc, Hy] (.ex m R') :=
      mp (NDP.allE_same_any hyp4) (NDP.andEL NDP.hyp0)
    refine exE (by hyg [Uc, Bc, Hy, R', hRfm]) (by hyg [hRfm]) hx ?_
    have mb : NDP ZFAxP [R', .and (.mem x A) R, .ex x (.and (.mem x A) R), Uc, Bc, Hy] (.mem m b) :=
      mp (NDP.iffER (NDP.allE_same_any (φ := .iff (.mem m b) (.ex x (.and (.mem x A) R'))) hyp4))
        (NDP.exI_same (NDP.andI (NDP.andEL NDP.hyp1) NDP.hyp0))
    have wm : NDP ZFAxP [R', .and (.mem x A) R, .ex x (.and (.mem x A) R), Uc, Bc, Hy] (.mem w m) :=
      mp (NDP.iffER (NDP.allE_same_any (φ := .iff (.mem w m) R) NDP.hyp0)) (NDP.andER NDP.hyp1)
    exact exI' (x := y) (y := m) (by hyg) (by hyg) (by hyg) (NDP.andI wm mb)
  exact mp3 (by taut) u0 fwd bwd

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
