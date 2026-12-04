/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullSets

/-!
# Hull infrastructure III: Kuratowski pairs, unions, indexed unions
(`Cryptids.Semantics.Zf173.ZFHullPairs`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace H

theorem eqSub' {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (he : ND ZFAx Γ (.eq x y))
    (hφ : ND ZFAx Γ φ) : ND ZFAx Γ ψ :=
  heq ▸ ND.eqSubst hbx hby he hφ

theorem mp5 {Γ : List FOFormula} {φ₁ φ₂ φ₃ φ₄ φ₅ ψ : FOFormula}
    (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ (.imp φ₅ ψ))))))
    (a : ND ZFAx Γ φ₁) (b : ND ZFAx Γ φ₂) (c : ND ZFAx Γ φ₃) (d : ND ZFAx Γ φ₄)
    (e : ND ZFAx Γ φ₅) : ND ZFAx Γ ψ :=
  .impE (.impE (.impE (.impE (.impE h a) b) c) d) e

theorem mp6 {Γ : List FOFormula} {φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ ψ : FOFormula}
    (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ (.imp φ₅ (.imp φ₆ ψ)))))))
    (a : ND ZFAx Γ φ₁) (b : ND ZFAx Γ φ₂) (c : ND ZFAx Γ φ₃) (d : ND ZFAx Γ φ₄)
    (e : ND ZFAx Γ φ₅) (f : ND ZFAx Γ φ₆) : ND ZFAx Γ ψ :=
  .impE (.impE (.impE (.impE (.impE (.impE h a) b) c) d) e) f

theorem kpEx (kB : BasicSetsKit) (Γ : List FOFormula) (q a b t z : Nat)
    (h1 : q ≠ a) (h2 : q ≠ b) (h3 : q ≠ t) (h4 : q ≠ z) (h5 : t ≠ a) (h6 : t ≠ b) (h7 : t ≠ z)
    (h8 : z ≠ a) (h9 : z ≠ b) :
    ND ZFAx Γ (.ex q (fKP q a b t z)) := by
  refine ofNil ?_
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = q + a + b + t + z + 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = s1 + 1 := ⟨_, rfl⟩
  have e1 : ND ZFAx [] (.ex s1 (fSing s1 a z)) :=
    singEx kB [] s1 a z (by omega) (by omega) (by omega)
  refine exE (by hyg) (by hyg [fKP, fSing, fUPair]) e1 ?_
  have e2 : ND ZFAx [fSing s1 a z] (.ex s2 (fUPair s2 a b z)) :=
    kB.pair _ s2 a b z (by omega) (by omega) (by omega) (by omega) (by omega)
  refine exE (by hyg [fSing]) (by hyg [fKP, fSing, fUPair]) e2 ?_
  have e3 : ND ZFAx [fUPair s2 a b z, fSing s1 a z] (.ex q (fUPair q s1 s2 t)) :=
    kB.pair _ q s1 s2 t (by omega) (by omega) h3 (by omega) (by omega)
  refine exE (by hyg [fSing, fUPair]) (by hyg [fKP, fSing, fUPair]) e3 ?_
  refine ND.exI_same ?_
  refine allI (x := t) (by hyg [fSing, fUPair]) ?_
  have u0 : ND ZFAx [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.iff (.mem t q) (.or (.eq t s1) (.eq t s2))) := ND.allE_same_any ND.hyp0
  have a1 : ND ZFAx [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (.eq t s1) (fSing t a z)) :=
    .impI (eqSub' (x := s1) (y := t) (by hyg [fSing]) (by hyg [fSing]) (by hyg [fSing])
      (ND.eqSymm ND.hyp0) ND.hyp3)
  have a2 : ND ZFAx [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (fSing t a z) (.eq t s1)) :=
    .impI (mp2 (sing_ext kB _ t s1 a z (by omega) (by omega) (by omega) h5
      (by omega)) ND.hyp0 ND.hyp3)
  have b1 : ND ZFAx [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (.eq t s2) (fUPair t a b z)) :=
    .impI (eqSub' (x := s2) (y := t) (by hyg [fUPair]) (by hyg [fUPair]) (by hyg [fUPair])
      (ND.eqSymm ND.hyp0) ND.hyp2)
  have b2 : ND ZFAx [fUPair q s1 s2 t, fUPair s2 a b z, fSing s1 a z]
      (.imp (fUPair t a b z) (.eq t s2)) :=
    .impI (mp2 (upair_ext kB _ t s2 a b z (by omega) (by omega) (by omega) (by omega) h5 h6
      (by omega) (by omega)) ND.hyp0 ND.hyp2)
  exact mp5 (by taut) u0 a1 a2 b1 b2

theorem kp_inj1 (kB : BasicSetsKit) (Γ : List FOFormula) (q a a' b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h3 : t ≠ a') (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h9 : z ≠ a') (h10 : z ≠ b) (h11 : z ≠ b') :
    ND ZFAx Γ (.imp (fKP q a b t z) (.imp (fKP q a' b' t z) (.eq a a'))) := by
  refine ofNil (.impI (.impI ?_))
  obtain ⟨s, hs⟩ : ∃ s, s = q + a + a' + b + b' + t + z + 1 := ⟨_, rfl⟩
  have e1 : ND ZFAx [fKP q a' b' t z, fKP q a b t z] (.ex s (fSing s a z)) :=
    singEx kB _ s a z (by omega) (by omega) (by omega)
  refine exE (by hyg [fKP, fSing, fUPair]) (by hyg) e1 ?_
  have m1 : ND ZFAx [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a z) (fUPair s a b z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) ND.hyp2
  have m2 : ND ZFAx [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a' z) (fUPair s a' b' z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) ND.hyp1
  have c1 : ND ZFAx [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.imp (fSing s a' z) (.eq a a')) :=
    .impI (mp2 (sing_mem _ s a' z a (by omega) (by omega) (by omega)) ND.hyp0
      (mp (sing_self _ s a z (by omega) (by omega)) ND.hyp1))
  have c2 : ND ZFAx [fSing s a z, fKP q a' b' t z, fKP q a b t z]
      (.imp (fUPair s a' b' z) (.eq a a')) :=
    .impI (ND.eqSymm (mp2 (sing_mem _ s a z a' (by omega) (by omega) (by omega)) ND.hyp1
      (mp (upair_memL _ s a' b' z (by omega) (by omega) (by omega)) ND.hyp0)))
  exact mp5 (by taut) ND.hyp0 m1 m2 c1 c2

theorem kp_inj2aux (kB : BasicSetsKit) (Γ : List FOFormula) (q a b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h10 : z ≠ b) (h11 : z ≠ b') :
    ND ZFAx Γ (.imp (fKP q a b t z) (.imp (fKP q a b' t z) (.or (.eq b a) (.eq b b')))) := by
  refine ofNil (.impI (.impI ?_))
  obtain ⟨s, hs⟩ : ∃ s, s = q + a + b + b' + t + z + 1 := ⟨_, rfl⟩
  have e1 : ND ZFAx [fKP q a b' t z, fKP q a b t z] (.ex s (fUPair s a b z)) :=
    kB.pair _ s a b z (by omega) (by omega) (by omega) (by omega) (by omega)
  refine exE (by hyg [fKP, fSing, fUPair]) (by hyg) e1 ?_
  have m1 : ND ZFAx [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a z) (fUPair s a b z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) ND.hyp2
  have m2 : ND ZFAx [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.iff (.mem s q) (.or (fSing s a z) (fUPair s a b' z))) :=
    allE' (x := t) (y := s) (by hyg [fSing, fUPair]) (by hyg [fSing, fUPair])
      (by hyg [fSing, fUPair]) ND.hyp1
  have bm : ND ZFAx [fUPair s a b z, fKP q a b' t z, fKP q a b t z] (.mem b s) :=
    mp (upair_memR _ s a b z (by omega) (by omega) (by omega)) ND.hyp0
  have c1 : ND ZFAx [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.imp (fSing s a z) (.eq b a)) :=
    .impI (mp2 (sing_mem _ s a z b (by omega) (by omega) (by omega)) ND.hyp0 (ND.weaken1 bm))
  have c2 : ND ZFAx [fUPair s a b z, fKP q a b' t z, fKP q a b t z]
      (.imp (fUPair s a b' z) (.or (.eq b a) (.eq b b'))) :=
    .impI (mp2 (upair_mem _ s a b' z b (by omega) (by omega) (by omega) (by omega)) ND.hyp0
      (ND.weaken1 bm))
  exact mp5 (by taut) ND.hyp0 m1 m2 c1 c2

theorem kp_inj2 (kB : BasicSetsKit) (Γ : List FOFormula) (q a b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h10 : z ≠ b) (h11 : z ≠ b') :
    ND ZFAx Γ (.imp (fKP q a b t z) (.imp (fKP q a b' t z) (.eq b b'))) := by
  refine ofNil (.impI (.impI ?_))
  have y1 := mp2 (kp_inj2aux kB [fKP q a b' t z, fKP q a b t z] q a b b' t z h1 h2 h4 h5 h6 h7 h8
    h10 h11) ND.hyp1 ND.hyp0
  have y2 := mp2 (kp_inj2aux kB [fKP q a b' t z, fKP q a b t z] q a b' b t z h1 h2 h5 h4 h6 h7 h8
    h11 h10) ND.hyp0 ND.hyp1
  have e1 : ND ZFAx [fKP q a b' t z, fKP q a b t z]
      (.imp (.eq b a) (.imp (.eq b' a) (.eq b b'))) :=
    .impI (.impI (ND.eqTrans' ND.hyp1 (ND.eqSymm ND.hyp0)))
  have e2 : ND ZFAx [fKP q a b' t z, fKP q a b t z] (.imp (.eq b' b) (.eq b b')) :=
    .impI (ND.eqSymm ND.hyp0)
  exact mp4 (by taut) y1 y2 e1 e2

/-- Binary union: `∃ r, ∀ t, t ∈ r ↔ t ∈ a ∨ t ∈ b`. -/
theorem binUnionEx (kB : BasicSetsKit) (Γ : List FOFormula) (r a b t : Nat)
    (h1 : r ≠ a) (h2 : r ≠ b) (h3 : r ≠ t) (h4 : t ≠ a) (h5 : t ≠ b) :
    ND ZFAx Γ (.ex r (.all t (.iff (.mem t r) (.or (.mem t a) (.mem t b))))) := by
  refine ofNil ?_
  obtain ⟨p, hp⟩ : ∃ p, p = r + a + b + t + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p + 1 := ⟨_, rfl⟩
  have e1 : ND ZFAx [] (.ex p (fUPair p a b y)) :=
    kB.pair _ p a b y (by omega) (by omega) (by omega) (by omega) (by omega)
  refine exE (by hyg) (by hyg) e1 ?_
  have e2 : ND ZFAx [fUPair p a b y] (.ex r (.all t (.iff (.mem t r)
      (.ex y (.and (.mem t y) (.mem y p)))))) :=
    kB.union _ p r t y (by omega) (by omega) (by omega) h3 (by omega) (by omega)
  refine exE (by hyg [fUPair]) (by hyg) e2 ?_
  refine ND.exI_same (allI (by hyg [fUPair]) ?_)
  have u0 : ND ZFAx [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))) :=
    ND.allE_same_any ND.hyp0
  have fwd : ND ZFAx [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.imp (.ex y (.and (.mem t y) (.mem y p))) (.or (.mem t a) (.mem t b))) := by
    refine .impI (exE (by hyg [fUPair]) (by hyg) ND.hyp0 ?_)
    have py : ND ZFAx [.and (.mem t y) (.mem y p),
        .ex y (.and (.mem t y) (.mem y p)),
        .all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
        fUPair p a b y] (.iff (.mem y p) (.or (.eq y a) (.eq y b))) :=
      ND.allE_same_any ND.hyp3
    exact mp4 (by taut) ND.hyp0 py (.eqMemR y a t) (.eqMemR y b t)
  have pa : ND ZFAx [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.mem a p) :=
        mp (upair_memL _ p a b y (by omega) (by omega) (by omega)) ND.hyp1
  have pb : ND ZFAx [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.mem b p) :=
        mp (upair_memR _ p a b y (by omega) (by omega) (by omega)) ND.hyp1
  have bwa : ND ZFAx [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.imp (.mem t a) (.ex y (.and (.mem t y) (.mem y p)))) :=
    .impI (exI' (x := y) (y := a) (by hyg) (by hyg) (by hyg) (ND.andI ND.hyp0 (ND.weaken1 pa)))
  have bwb : ND ZFAx [.all t (.iff (.mem t r) (.ex y (.and (.mem t y) (.mem y p)))),
      fUPair p a b y] (.imp (.mem t b) (.ex y (.and (.mem t y) (.mem y p)))) :=
    .impI (exI' (x := y) (y := b) (by hyg) (by hyg) (by hyg) (ND.andI ND.hyp0 (ND.weaken1 pb)))
  exact mp4 (by taut) u0 fwd bwa bwb

/-- Adjunction: `∃ g', ∀ t, t ∈ g' ↔ t ∈ g ∨ t = q`. -/
theorem adjoinEx (kB : BasicSetsKit) (Γ : List FOFormula) (g' g q t : Nat)
    (h1 : g' ≠ g) (h2 : g' ≠ q) (h3 : g' ≠ t) (h4 : t ≠ g) (h5 : t ≠ q) :
    ND ZFAx Γ (.ex g' (.all t (.iff (.mem t g') (.or (.mem t g) (.eq t q))))) := by
  refine ofNil ?_
  obtain ⟨s, hs⟩ : ∃ s, s = g' + g + q + t + 1 := ⟨_, rfl⟩
  have e1 : ND ZFAx [] (.ex s (fSing s q t)) := singEx kB [] s q t (by omega) (by omega) (by omega)
  refine exE (by hyg) (by hyg) e1 ?_
  have e2 :
    ND ZFAx [fSing s q t] (.ex g' (.all t (.iff (.mem t g') (.or (.mem t g) (.mem t s))))) :=
    binUnionEx kB _ g' g s t h1 (by omega) h3 h4 (by omega)
  refine exE (by hyg [fSing]) (by hyg) e2 ?_
  refine ND.exI_same (allI (by hyg [fSing]) ?_)
  have u0 : ND ZFAx [.all t (.iff (.mem t g') (.or (.mem t g) (.mem t s))), fSing s q t]
      (.iff (.mem t g') (.or (.mem t g) (.mem t s))) := ND.allE_same_any ND.hyp0
  have u1 : ND ZFAx [.all t (.iff (.mem t g') (.or (.mem t g) (.mem t s))), fSing s q t]
      (.iff (.mem t s) (.eq t q)) := ND.allE_same_any ND.hyp1
  exact mp2 (by taut) u0 u1

end H

end ConjectureMachines.Semantics.Zf173
