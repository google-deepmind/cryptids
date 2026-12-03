/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullBase

/-!
# Hull infrastructure II: extensional uniqueness, singletons, Kuratowski pairs, unions
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullSets`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

/-- Two sets with the same membership characterisation are equal. -/
def charExt (kB : BasicSetsKitP) (Γ : List FOFormulaP) (s s' z : Nat) (φ : FOFormulaP)
    (h1 : z ≠ s) (h2 : z ≠ s') (_hs : φ.usesVar s = false) (_hs' : φ.usesVar s' = false) :
    NDP ZFAxP Γ (.imp (.all z (.iff (.mem z s) φ)) (.imp (.all z (.iff (.mem z s') φ))
      (.eq s s'))) := by
  refine ofNil (.impI (.impI ?_))
  have hall : NDP ZFAxP [.all z (.iff (.mem z s') φ), .all z (.iff (.mem z s) φ)]
      (.all z (.iff (.mem z s) (.mem z s'))) := by
    refine allI (by hyg) ?_
    have a1 : NDP ZFAxP [.all z (.iff (.mem z s') φ), .all z (.iff (.mem z s) φ)]
        (.iff (.mem z s) φ) := NDP.allE_same_any NDP.hyp1
    have a2 : NDP ZFAxP [.all z (.iff (.mem z s') φ), .all z (.iff (.mem z s) φ)]
        (.iff (.mem z s') φ) := NDP.allE_same_any NDP.hyp0
    exact mp2 (by taut) a1 a2
  exact mp (kB.ext _ s s' z h1 h2) hall

def sing_self (Γ : List FOFormulaP) (s x z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) :
    NDP ZFAxP Γ (.imp (fSing s x z) (.mem x s)) := by
  refine ofNil (.impI ?_)
  have h : NDP ZFAxP [fSing s x z] (.iff (.mem x s) (.eq x x)) :=
    allE' (x := z) (y := x) (by hyg [fSing]) (by hyg [fSing])
      (by hyg) NDP.hyp0
  exact mp2 (by taut) h (.eqRefl x)

def sing_mem (Γ : List FOFormulaP) (s x z y : Nat) (_h1 : y ≠ z) (h2 : s ≠ z) (h3 : x ≠ z) :
    NDP ZFAxP Γ (.imp (fSing s x z) (.imp (.mem y s) (.eq y x))) := by
  refine ofNil (.impI ?_)
  have h : NDP ZFAxP [fSing s x z] (.iff (.mem y s) (.eq y x)) :=
    allE' (x := z) (y := y) (by hyg) (by hyg) (by hyg) NDP.hyp0
  exact mp (by taut) h

def sing_inj (Γ : List FOFormulaP) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    NDP ZFAxP Γ (.imp (fSing s x z) (.imp (fSing s y z) (.eq x y))) := by
  refine ofNil (.impI (.impI ?_))
  exact mp2 (sing_mem _ s y z x h2 h1 h3) NDP.hyp0 (mp (sing_self _ s x z h1 h2) NDP.hyp1)

def sing_ext (kB : BasicSetsKitP) (Γ : List FOFormulaP) (s s' x z : Nat) (h1 : z ≠ s) (h2 : z ≠ s')
    (h3 : z ≠ x) (h4 : s ≠ x) (h5 : s' ≠ x) :
    NDP ZFAxP Γ (.imp (fSing s x z) (.imp (fSing s' x z) (.eq s s'))) :=
  charExt kB Γ s s' z (.eq z x) h1 h2 (by hyg) (by hyg)

def upair_ext (kB : BasicSetsKitP) (Γ : List FOFormulaP) (s s' x y z : Nat) (h1 : z ≠ s) (h2 : z ≠
    s')
    (h3 : z ≠ x) (h4 : z ≠ y) (h5 : s ≠ x) (h6 : s ≠ y) (h7 : s' ≠ x) (h8 : s' ≠ y) :
    NDP ZFAxP Γ (.imp (fUPair s x y z) (.imp (fUPair s' x y z) (.eq s s'))) :=
  charExt kB Γ s s' z (.or (.eq z x) (.eq z y)) h1 h2 (by hyg) (by hyg)

def upair_memL (Γ : List FOFormulaP) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    NDP ZFAxP Γ (.imp (fUPair s x y z) (.mem x s)) := by
  refine ofNil (.impI ?_)
  have h : NDP ZFAxP [fUPair s x y z] (.iff (.mem x s) (.or (.eq x x) (.eq x y))) :=
    allE' (x := z) (y := x) (by hyg) (by hyg) (by hyg) NDP.hyp0
  exact mp2 (by taut) h (.eqRefl x)

def upair_memR (Γ : List FOFormulaP) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    NDP ZFAxP Γ (.imp (fUPair s x y z) (.mem y s)) := by
  refine ofNil (.impI ?_)
  have h : NDP ZFAxP [fUPair s x y z] (.iff (.mem y s) (.or (.eq y x) (.eq y y))) :=
    allE' (x := z) (y := y) (by hyg) (by hyg) (by hyg) NDP.hyp0
  exact mp2 (by taut) h (.eqRefl y)

def upair_mem (Γ : List FOFormulaP) (s x y z v : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z)
    (_h4 : v ≠ z) :
    NDP ZFAxP Γ (.imp (fUPair s x y z) (.imp (.mem v s) (.or (.eq v x) (.eq v y)))) := by
  refine ofNil (.impI ?_)
  have h : NDP ZFAxP [fUPair s x y z] (.iff (.mem v s) (.or (.eq v x) (.eq v y))) :=
    allE' (x := z) (y := v) (by hyg) (by hyg) (by hyg) NDP.hyp0
  exact mp (by taut) h

def empty_mem (Γ : List FOFormulaP) (e z v : Nat) (h1 : e ≠ z) (_h2 : v ≠ z) :
    NDP ZFAxP Γ (.imp (fEmpty e z) (.not (.mem v e))) := by
  refine ofNil (.impI ?_)
  exact allE' (x := z) (y := v) (by hyg) (by hyg) (by hyg) NDP.hyp0

def empty_ne_sing (Γ : List FOFormulaP) (e s x z : Nat) (h1 : e ≠ z) (h2 : s ≠ z)
    (h3 : x ≠ z) :
    NDP ZFAxP Γ (.imp (fEmpty e z) (.imp (fSing s x z) (.not (.eq e s)))) := by
  refine ofNil (.impI (.impI (.impI ?_)))
  have hx : NDP ZFAxP [.eq e s, fSing s x z, fEmpty e z] (.mem x s) :=
    mp (sing_self _ s x z h2 h3) NDP.hyp1
  have hx' : NDP ZFAxP [.eq e s, fSing s x z, fEmpty e z] (.mem x e) :=
    NDP.eqMemRE (NDP.eqSymm NDP.hyp0) hx
  exact NDP.notE (mp (empty_mem _ e z x h1 h3) NDP.hyp2) hx'

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
