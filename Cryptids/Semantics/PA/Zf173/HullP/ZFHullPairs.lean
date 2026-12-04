/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullSets

/-!
# Hull infrastructure III: Kuratowski pairs, unions, indexed unions
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullPairs`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

def eqSub' {Γ : List FOFormulaP} {x y : Nat} {φ ψ : FOFormulaP} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (he : NDP ZFAxP Γ (.eq x y))
    (hφ : NDP ZFAxP Γ φ) : NDP ZFAxP Γ ψ :=
  heq ▸ NDP.eqSubst hbx hby he hφ

def mp5 {Γ : List FOFormulaP} {φ₁ φ₂ φ₃ φ₄ φ₅ ψ : FOFormulaP}
    (h : NDP ZFAxP Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ (.imp φ₅ ψ))))))
    (a : NDP ZFAxP Γ φ₁) (b : NDP ZFAxP Γ φ₂) (c : NDP ZFAxP Γ φ₃) (d : NDP ZFAxP Γ φ₄)
    (e : NDP ZFAxP Γ φ₅) : NDP ZFAxP Γ ψ :=
  .impE (.impE (.impE (.impE (.impE h a) b) c) d) e

def mp6 {Γ : List FOFormulaP} {φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ ψ : FOFormulaP}
    (h : NDP ZFAxP Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ (.imp φ₅ (.imp φ₆ ψ)))))))
    (a : NDP ZFAxP Γ φ₁) (b : NDP ZFAxP Γ φ₂) (c : NDP ZFAxP Γ φ₃) (d : NDP ZFAxP Γ φ₄)
    (e : NDP ZFAxP Γ φ₅) (f : NDP ZFAxP Γ φ₆) : NDP ZFAxP Γ ψ :=
  .impE (.impE (.impE (.impE (.impE (.impE h a) b) c) d) e) f

def kpEx (kB : BasicSetsKitP) (Γ : List FOFormulaP) (q a b t z : Nat)
    (h1 : q ≠ a) (h2 : q ≠ b) (h3 : q ≠ t) (h4 : q ≠ z) (h5 : t ≠ a) (h6 : t ≠ b) (h7 : t ≠ z)
    (h8 : z ≠ a) (h9 : z ≠ b) :
    NDP ZFAxP Γ (.ex q (fKP q a b t z)) := by
  refine ofNil ?_
  let s1 := q + a + b + t + z + 1
  have hs1 : s1 = q + a + b + t + z + 1 := rfl
  let s2 := s1 + 1
  have hs2 : s2 = s1 + 1 := rfl
  have e1 : NDP ZFAxP [] (.ex s1 (fSing s1 a z)) :=
    singEx kB [] s1 a z (by omega) (by omega) (by omega)
  refine exE (by hyg) (by hyg [fKP, fSing, fUPair]) e1 ?_
  have e2 : NDP ZFAxP [fSing s1 a z] (.ex s2 (fUPair s2 a b z)) :=
    kB.pair _ s2 a b z (by omega) (by omega) (by omega) (by omega) (by omega)
  refine exE (by hyg [fSing]) (by hyg [fKP, fSing, fUPair]) e2 ?_
  have e3 : NDP ZFAxP [fUPair s2 a b z, fSing s1 a z] (.ex q (fUPair q s1 s2 t)) :=
    kB.pair _ q s1 s2 t (by omega) (by omega) h3 (by omega) (by omega)
  refine exE (by hyg [fSing, fUPair]) (by hyg [fKP, fSing, fUPair]) e3 ?_
  refine NDP.exI_same ?_
  refine allI (x := t) (by hyg [fSing, fUPair]) ?_
  have u0 : NDP ZFAxP [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.iff (.mem t q) (.or (.eq t s1) (.eq t s2))) := NDP.allE_same_any NDP.hyp0
  have a1 : NDP ZFAxP [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (.eq t s1) (fSing t a z)) :=
    .impI (eqSub' (x := s1) (y := t) (by hyg [fSing]) (by hyg [fSing]) (by hyg [fSing])
      (NDP.eqSymm NDP.hyp0) NDP.hyp3)
  have a2 : NDP ZFAxP [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (fSing t a z) (.eq t s1)) :=
    .impI (mp2 (sing_ext kB _ t s1 a z (by omega) (by omega) (by omega) h5
      (by omega)) NDP.hyp0 NDP.hyp3)
  have b1 : NDP ZFAxP [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (.eq t s2) (fUPair t a b z)) :=
    .impI (eqSub' (x := s2) (y := t) (by hyg [fUPair]) (by hyg [fUPair]) (by hyg [fUPair])
      (NDP.eqSymm NDP.hyp0) NDP.hyp2)
  have b2 : NDP ZFAxP [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (fUPair t a b z) (.eq t s2)) :=
    .impI (mp2 (upair_ext kB _ t s2 a b z (by omega) (by omega) (by omega) (by omega) h5 h6
      (by omega) (by omega)) NDP.hyp0 NDP.hyp2)
  exact mp5 (by taut) u0 a1 a2 b1 b2

def kp_inj1 (kB : BasicSetsKitP) (Γ : List FOFormulaP) (q a a' b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h3 : t ≠ a') (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h9 : z ≠ a') (h10 : z ≠ b) (h11 : z ≠ b') :
    NDP ZFAxP Γ (.imp (fKP q a b t z) (.imp (fKP q a' b' t z) (.eq a a'))) := by
  refine ofNil (.impI (.impI ?_))
  let s := q + a + a' + b + b' + t + z + 1
  have hs : s = q + a + a' + b + b' + t + z + 1 := rfl
  have e1 : NDP ZFAxP [fKP q a' b' t z, fKP q a b t z] (.ex s (fSing s a z)) :=
    singEx kB _ s a z (by omega) (by omega) (by omega)
  refine exE (by hyg [fKP, fSing, fUPair]) (by hyg) e1 ?_
  have m1 : NDP ZFAxP [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a z) (fUPair s a b z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) NDP.hyp2
  have m2 : NDP ZFAxP [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a' z) (fUPair s a' b' z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) NDP.hyp1
  have c1 : NDP ZFAxP [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.imp (fSing s a' z) (.eq a a')) :=
    .impI (mp2 (sing_mem _ s a' z a (by omega) (by omega) (by omega)) NDP.hyp0
      (mp (sing_self _ s a z (by omega) (by omega)) NDP.hyp1))
  have c2 : NDP ZFAxP [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.imp (fUPair s a' b' z) (.eq a a')) :=
    .impI (NDP.eqSymm (mp2 (sing_mem _ s a z a' (by omega) (by omega) (by omega)) NDP.hyp1
      (mp (upair_memL _ s a' b' z (by omega) (by omega) (by omega)) NDP.hyp0)))
  exact mp5 (by taut) NDP.hyp0 m1 m2 c1 c2

def kp_inj2aux (kB : BasicSetsKitP) (Γ : List FOFormulaP) (q a b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h10 : z ≠ b) (h11 : z ≠ b') :
    NDP ZFAxP Γ (.imp (fKP q a b t z) (.imp (fKP q a b' t z) (.or (.eq b a) (.eq b b')))) := by
  refine ofNil (.impI (.impI ?_))
  let s := q + a + b + b' + t + z + 1
  have hs : s = q + a + b + b' + t + z + 1 := rfl
  have e1 : NDP ZFAxP [fKP q a b' t z, fKP q a b t z] (.ex s (fUPair s a b z)) :=
    kB.pair _ s a b z (by omega) (by omega) (by omega) (by omega) (by omega)
  refine exE (by hyg [fKP, fSing, fUPair]) (by hyg) e1 ?_
  have m1 : NDP ZFAxP [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a z) (fUPair s a b z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) NDP.hyp2
  have m2 : NDP ZFAxP [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a z) (fUPair s a b' z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) NDP.hyp1
  have bm : NDP ZFAxP [fUPair s a b z, fKP q a b' t z, fKP q a b t z] (.mem b s) :=
    mp (upair_memR _ s a b z (by omega) (by omega) (by omega)) NDP.hyp0
  have c1 : NDP ZFAxP [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.imp (fSing s a z) (.eq b a)) :=
    .impI (mp2 (sing_mem _ s a z b (by omega) (by omega) (by omega)) NDP.hyp0 (NDP.weaken1 bm))
  have c2 : NDP ZFAxP [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.imp (fUPair s a b' z) (.or (.eq b a) (.eq b b'))) :=
    .impI (mp2 (upair_mem _ s a b' z b (by omega) (by omega) (by omega) (by omega)) NDP.hyp0
      (NDP.weaken1 bm))
  exact mp5 (by taut) NDP.hyp0 m1 m2 c1 c2

def kp_inj2 (kB : BasicSetsKitP) (Γ : List FOFormulaP) (q a b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h10 : z ≠ b) (h11 : z ≠ b') :
    NDP ZFAxP Γ (.imp (fKP q a b t z) (.imp (fKP q a b' t z) (.eq b b'))) := by
  refine ofNil (.impI (.impI ?_))
  have y1 := mp2 (kp_inj2aux kB [fKP q a b' t z, fKP q a b t z] q a b b' t z h1 h2 h4 h5 h6 h7 h8
    h10 h11) NDP.hyp1 NDP.hyp0
  have y2 := mp2 (kp_inj2aux kB [fKP q a b' t z, fKP q a b t z] q a b' b t z h1 h2 h5 h4 h6 h7 h8
    h11 h10) NDP.hyp0 NDP.hyp1
  have e1 : NDP ZFAxP [fKP q a b' t z, fKP q a b t z]
      (.imp (.eq b a) (.imp (.eq b' a) (.eq b b'))) :=
    .impI (.impI (NDP.eqTrans' NDP.hyp1 (NDP.eqSymm NDP.hyp0)))
  have e2 : NDP ZFAxP [fKP q a b' t z, fKP q a b t z] (.imp (.eq b' b) (.eq b b')) :=
    .impI (NDP.eqSymm NDP.hyp0)
  exact mp4 (by taut) y1 y2 e1 e2

/-- Binary union: `∃ r, ∀ t, t ∈ r ↔ t ∈ a ∨ t ∈ b`. -/
def binUnionEx (kB : BasicSetsKitP) (Γ : List FOFormulaP) (r a b t : Nat)
    (h1 : r ≠ a) (h2 : r ≠ b) (h3 : r ≠ t) (h4 : t ≠ a) (h5 : t ≠ b) :
    NDP ZFAxP Γ (.ex r (.all t (.iff (.mem t r) (.or (.mem t a) (.mem t b))))) := by
  refine ofNil ?_
  let p := r + a + b + t + 1
  have hp : p = r + a + b + t + 1 := rfl
  let y := p + 1
  have hy : y = p + 1 := rfl
  have e1 : NDP ZFAxP [] (.ex p (fUPair p a b y)) :=
    kB.pair _ p a b y (by omega) (by omega) (by omega) (by omega) (by omega)
  refine exE (by hyg) (by hyg) e1 ?_
  have e2 : NDP ZFAxP [fUPair p a b y] (.ex r (.all t (.iff (.mem t r)
      (.ex y (.and (.mem t y) (.mem y p)))))) :=
    kB.union _ p r t y (by omega) (by omega) (by omega) h3 (by omega) (by omega)
  refine exE (by hyg [fUPair]) (by hyg) e2 ?_
  refine NDP.exI_same (allI (by hyg [fUPair]) ?_)
  have u0 : NDP ZFAxP [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))) :=
    NDP.allE_same_any NDP.hyp0
  have fwd : NDP ZFAxP [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.imp (.ex y (.and (.mem t y) (.mem y p))) (.or (.mem t a) (.mem t b))) := by
    refine .impI (exE (by hyg [fUPair]) (by hyg) NDP.hyp0 ?_)
    have py : NDP ZFAxP [.and (.mem t y) (.mem y p),
        .ex y (.and (.mem t y) (.mem y p)),
        .all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
        fUPair p a b y] (.iff (.mem y p) (.or (.eq y a) (.eq y b))) :=
      NDP.allE_same_any NDP.hyp3
    exact mp4 (by taut) NDP.hyp0 py (.eqMemR y a t) (.eqMemR y b t)
  have pa : NDP ZFAxP [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.mem a p) :=
        mp (upair_memL _ p a b y (by omega) (by omega) (by omega)) NDP.hyp1
  have pb : NDP ZFAxP [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.mem b p) :=
        mp (upair_memR _ p a b y (by omega) (by omega) (by omega)) NDP.hyp1
  have bwa : NDP ZFAxP [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.imp (.mem t a) (.ex y (.and (.mem t y) (.mem y p)))) :=
    .impI (exI' (x := y) (y := a) (by hyg) (by hyg) (by hyg) (NDP.andI NDP.hyp0 (NDP.weaken1 pa)))
  have bwb : NDP ZFAxP [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.imp (.mem t b) (.ex y (.and (.mem t y) (.mem y p)))) :=
    .impI (exI' (x := y) (y := b) (by hyg) (by hyg) (by hyg) (NDP.andI NDP.hyp0 (NDP.weaken1 pb)))
  exact mp4 (by taut) u0 fwd bwa bwb

/-- Adjunction: `∃ g', ∀ t, t ∈ g' ↔ t ∈ g ∨ t = q`. -/
def adjoinEx (kB : BasicSetsKitP) (Γ : List FOFormulaP) (g' g q t : Nat)
    (h1 : g' ≠ g) (h2 : g' ≠ q) (h3 : g' ≠ t) (h4 : t ≠ g) (h5 : t ≠ q) :
    NDP ZFAxP Γ (.ex g' (.all t (.iff (.mem t g') (.or (.mem t g) (.eq t q))))) := by
  refine ofNil ?_
  let s := g' + g + q + t + 1
  have hs : s = g' + g + q + t + 1 := rfl
  have e1 : NDP ZFAxP [] (.ex s (fSing s q t)) :=
    singEx kB [] s q t (by omega) (by omega) (by omega)
  refine exE (by hyg) (by hyg) e1 ?_
  have e2 :
    NDP ZFAxP [fSing s q t] (.ex g' (.all t (.iff (.mem t g') (.or (.mem t g) (.mem t s))))) :=
    binUnionEx kB _ g' g s t h1 (by omega) h3 h4 (by omega)
  refine exE (by hyg [fSing]) (by hyg) e2 ?_
  refine NDP.exI_same (allI (by hyg [fSing]) ?_)
  have u0 : NDP ZFAxP [.all t (.iff (.mem t g') (.or (.mem t g) (.mem t s))), fSing s q t]
      (.iff (.mem t g') (.or (.mem t g) (.mem t s))) := NDP.allE_same_any NDP.hyp0
  have u1 : NDP ZFAxP [.all t (.iff (.mem t g') (.or (.mem t g) (.mem t s))), fSing s q t]
      (.iff (.mem t s) (.eq t q)) := NDP.allE_same_any NDP.hyp1
  exact mp2 (by taut) u0 u1

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
