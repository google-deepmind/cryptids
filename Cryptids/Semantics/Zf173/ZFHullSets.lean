/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullBase

/-!
# Hull infrastructure II: extensional uniqueness, singletons, Kuratowski pairs, unions
(`Cryptids.Semantics.Zf173.ZFHullSets`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

/-- Two sets with the same membership characterisation are equal. -/
theorem charExt (kB : BasicSetsKit) (Γ : List FOFormula) (s s' z : Nat) (φ : FOFormula)
    (h1 : z ≠ s) (h2 : z ≠ s') (_hs : φ.usesVar s = false) (_hs' : φ.usesVar s' = false) :
    ND ZFAx Γ (.imp (.all z (.iff (.mem z s) φ)) (.imp (.all z (.iff (.mem z s') φ)) (.eq s s'))) :=
      by
  refine ofNil (.impI (.impI ?_))
  have hall : ND ZFAx [.all z (.iff (.mem z s') φ), .all z (.iff (.mem z s) φ)]
      (.all z (.iff (.mem z s) (.mem z s'))) := by
    refine allI (by hyg) ?_
    have a1 : ND ZFAx [.all z (.iff (.mem z s') φ), .all z (.iff (.mem z s) φ)]
        (.iff (.mem z s) φ) := ND.allE_same_any ND.hyp1
    have a2 : ND ZFAx [.all z (.iff (.mem z s') φ), .all z (.iff (.mem z s) φ)]
        (.iff (.mem z s') φ) := ND.allE_same_any ND.hyp0
    exact mp2 (by taut) a1 a2
  exact mp (kB.ext _ s s' z h1 h2) hall

theorem sing_self (Γ : List FOFormula) (s x z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) :
    ND ZFAx Γ (.imp (fSing s x z) (.mem x s)) := by
  refine ofNil (.impI ?_)
  have h : ND ZFAx [fSing s x z] (.iff (.mem x s) (.eq x x)) :=
    allE' (x := z) (y := x) (by hyg [fSing]) (by hyg [fSing])
      (by hyg) ND.hyp0
  exact mp2 (by taut) h (.eqRefl x)

theorem sing_mem (Γ : List FOFormula) (s x z y : Nat) (_h1 : y ≠ z) (h2 : s ≠ z) (h3 : x ≠ z) :
    ND ZFAx Γ (.imp (fSing s x z) (.imp (.mem y s) (.eq y x))) := by
  refine ofNil (.impI ?_)
  have h : ND ZFAx [fSing s x z] (.iff (.mem y s) (.eq y x)) :=
    allE' (x := z) (y := y) (by hyg) (by hyg) (by hyg) ND.hyp0
  exact mp (by taut) h

theorem sing_inj (Γ : List FOFormula) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    ND ZFAx Γ (.imp (fSing s x z) (.imp (fSing s y z) (.eq x y))) := by
  refine ofNil (.impI (.impI ?_))
  exact mp2 (sing_mem _ s y z x h2 h1 h3) ND.hyp0 (mp (sing_self _ s x z h1 h2) ND.hyp1)

theorem sing_ext (kB : BasicSetsKit) (Γ : List FOFormula) (s s' x z : Nat) (h1 : z ≠ s) (h2 : z ≠
    s')
    (h3 : z ≠ x) (h4 : s ≠ x) (h5 : s' ≠ x) :
    ND ZFAx Γ (.imp (fSing s x z) (.imp (fSing s' x z) (.eq s s'))) :=
  charExt kB Γ s s' z (.eq z x) h1 h2 (by hyg) (by hyg)

theorem upair_ext (kB : BasicSetsKit) (Γ : List FOFormula) (s s' x y z : Nat) (h1 : z ≠ s) (h2 : z ≠
    s')
    (h3 : z ≠ x) (h4 : z ≠ y) (h5 : s ≠ x) (h6 : s ≠ y) (h7 : s' ≠ x) (h8 : s' ≠ y) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.imp (fUPair s' x y z) (.eq s s'))) :=
  charExt kB Γ s s' z (.or (.eq z x) (.eq z y)) h1 h2 (by hyg) (by hyg)

theorem upair_memL (Γ : List FOFormula) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.mem x s)) := by
  refine ofNil (.impI ?_)
  have h : ND ZFAx [fUPair s x y z] (.iff (.mem x s) (.or (.eq x x) (.eq x y))) :=
    allE' (x := z) (y := x) (by hyg) (by hyg) (by hyg) ND.hyp0
  exact mp2 (by taut) h (.eqRefl x)

theorem upair_memR (Γ : List FOFormula) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.mem y s)) := by
  refine ofNil (.impI ?_)
  have h : ND ZFAx [fUPair s x y z] (.iff (.mem y s) (.or (.eq y x) (.eq y y))) :=
    allE' (x := z) (y := y) (by hyg) (by hyg) (by hyg) ND.hyp0
  exact mp2 (by taut) h (.eqRefl y)

theorem upair_mem (Γ : List FOFormula) (s x y z v : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z)
    (_h4 : v ≠ z) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.imp (.mem v s) (.or (.eq v x) (.eq v y)))) := by
  refine ofNil (.impI ?_)
  have h : ND ZFAx [fUPair s x y z] (.iff (.mem v s) (.or (.eq v x) (.eq v y))) :=
    allE' (x := z) (y := v) (by hyg) (by hyg) (by hyg) ND.hyp0
  exact mp (by taut) h

theorem empty_mem (Γ : List FOFormula) (e z v : Nat) (h1 : e ≠ z) (_h2 : v ≠ z) :
    ND ZFAx Γ (.imp (fEmpty e z) (.not (.mem v e))) := by
  refine ofNil (.impI ?_)
  exact allE' (x := z) (y := v) (by hyg) (by hyg) (by hyg) ND.hyp0

theorem empty_ne_sing (Γ : List FOFormula) (e s x z : Nat) (h1 : e ≠ z) (h2 : s ≠ z)
    (h3 : x ≠ z) :
    ND ZFAx Γ (.imp (fEmpty e z) (.imp (fSing s x z) (.not (.eq e s)))) := by
  refine ofNil (.impI (.impI (.impI ?_)))
  have hx : ND ZFAx [.eq e s, fSing s x z, fEmpty e z] (.mem x s) :=
    mp (sing_self _ s x z h2 h3) ND.hyp1
  have hx' : ND ZFAx [.eq e s, fSing s x z, fEmpty e z] (.mem x e) :=
    ND.eqMemRE (ND.eqSymm ND.hyp0) hx
  exact ND.notE (mp (empty_mem _ e z x h1 h3) ND.hyp2) hx'

end H

end ConjectureMachines.Semantics.Zf173
