/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullUnion

/-!
# Hull infrastructure V: Zermelo naturals and induction
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullNat`)

Base-offset convention: all binders of the macros below are `B + i`; free arguments are `< B`.
Schematic formulas are passed as Lean functions (`Sch1`/`Sch2`) that commute with substitution of
variables `≥ B`, so hygiene computations stay decidable by `omega`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- Choice-free arithmetic side-condition discharger: splits `∧`/`∨` goals structurally before
calling `omega` (`omega` on goals with `∧` under `∨` may use `Classical.choice`). -/
scoped syntax "odisch" : tactic

scoped macro_rules
  | `(tactic| odisch) => `(tactic| first
      | (apply And.intro <;> odisch)
      | (apply Or.inl; odisch)
      | (apply Or.inr; odisch)
      | omega)

/-- `hyg` with the choice-free discharger `odisch`. -/
scoped syntax "hygs" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

scoped macro_rules
  | `(tactic| hygs) => `(tactic| hygs [])
  | `(tactic| hygs [$xs,*]) =>
    `(tactic| (simp (disch := odisch) only [FOFormulaP.not, FOFormulaP.or,
      FOFormulaP.and, FOFormulaP.iff, FOFormulaP.ex, FOFormulaP.subst,
      FOFormulaP.hasBound, FOFormulaP.hasFree, FOFormulaP.usesVar, natEq, ite_eq_left, ite_eq_right,
        ↓reduceIte,
      Bool.or_false, Bool.false_or, Bool.or_self, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_self, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, true_and, and_self,
      implies_true, Bool.true_or, Bool.or_true, Bool.not_eq_true', Bool.false_eq_true, $xs,*]))

/-- A unary schematic formula, used only at arguments in the zone `[L, H)` or the safe variables
`s1, s2`; substituting a zone variable `x` by a zone/safe variable `y` only acts on the argument. -/
structure Sch1 (L H s1 s2 : Nat) where
  f : Nat → FOFormulaP
  subst : ∀ a x y, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → L ≤ x → x < H →
    (L ≤ y ∧ y < H ∨ y = s1 ∨ y = s2) → (f a).subst x y = f (if a = x then y else a)
  bound : ∀ a v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ v ∧ v < H ∨ v = s1 ∨ v = s2) →
    (f a).hasBound v = false
  free : ∀ a v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → L ≤ v → v < H → v ≠ a →
    (f a).hasFree v = false

/-- Binary version of `Sch1`. -/
structure Sch2 (L H s1 s2 : Nat) where
  f : Nat → Nat → FOFormulaP
  subst : ∀ a b x y, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2) →
    L ≤ x → x < H → (L ≤ y ∧ y < H ∨ y = s1 ∨ y = s2) →
    (f a b).subst x y = f (if a = x then y else a) (if b = x then y else b)
  bound : ∀ a b v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2) →
    (L ≤ v ∧ v < H ∨ v = s1 ∨ v = s2) → (f a b).hasBound v = false
  free : ∀ a b v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2) →
    L ≤ v → v < H → v ≠ a → v ≠ b → (f a b).hasFree v = false

/-- `W` is inductive: `e ∈ W ∧ ∀ x' ∈ W, ∀ s', s' = {x'} → s' ∈ W`. -/
def fIndB (W e B : Nat) : FOFormulaP :=
  .and (.mem e W) (.all (B + 5) (.imp (.mem (B + 5) W)
    (.all (B + 6) (.imp (fSing (B + 6) (B + 5) (B + 8)) (.mem (B + 6) W)))))

/-- Zermelo naturals: `e ∈ N`, `N` closed under singletons, `N ⊆` every inductive set. -/
def fNatB (N e B : Nat) : FOFormulaP :=
  .and (.mem e N) (.and
    (.all (B + 2) (.imp (.mem (B + 2) N)
      (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (.mem (B + 3) N)))))
    (.all B (.imp (.mem B N) (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem B (B + 1)))))))

namespace H

def wk2 {Γ : List FOFormulaP} {a b φ : FOFormulaP} (d : NDP ZFAxP Γ φ) :
    NDP ZFAxP (a :: b :: Γ) φ :=
  NDP.weaken1 (NDP.weaken1 d)

def natEx (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B N e : Nat) (hN : N < B) (he : e < B)
    (hNe : N ≠ e) : NDP ZFAxP Γ (.ex N (fNatB N e B)) := by
  refine ofNil ?_
  have inf := kB.inf [] e (B + 7) (B + 2) (B + 3) (B + 8) (by odisch) (by odisch) (by odisch)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
  refine exE (by hygs) (by hygs [fNatB, fIndB, fSing]) inf ?_
  let Iw : FOFormulaP := .and (.mem e (B + 7)) (.all (B + 2) (.imp (.mem (B + 2) (B + 7))
    (.ex (B + 3) (.and (.mem (B + 3) (B + 7)) (fSing (B + 3) (B + 2) (B + 8))))))
  let φ : FOFormulaP := .all (B + 1) (.imp (fIndB (B + 1) e B) (.mem B (B + 1)))
  have sep : NDP ZFAxP [Iw] (.ex N (.all B (.iff (.mem B N) (.and (.mem B (B + 7)) φ)))) :=
    kB.sep _ (B + 7) N B φ (by odisch) (by odisch) (by odisch) (by hygs [φ, fIndB, fSing])
      (by hygs [φ, fIndB, fSing])
  refine exE (by hygs [Iw, fSing]) (by hygs [fNatB, fIndB, fSing]) sep ?_
  let Sc : FOFormulaP := .all B (.iff (.mem B N) (.and (.mem B (B + 7)) φ))
  refine NDP.exI_same ?_
  have c1 : NDP ZFAxP [Sc, Iw] (.mem e N) := by
    have se : NDP ZFAxP [Sc, Iw] (.iff (.mem e N) (.and (.mem e (B + 7))
        (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem e (B + 1)))))) :=
      allE' (x := B) (y := e) (by hygs [φ, fIndB, fSing]) (by hygs [φ, fIndB, fSing])
        (by hygs [φ, fIndB, fSing]) NDP.hyp0
    have φe : NDP ZFAxP [Sc, Iw] (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem e (B + 1)))) :=
      allI (by hygs [Sc, Iw, φ, fIndB, fSing]) (.impI (NDP.andEL NDP.hyp0))
    exact mp (NDP.iffER se) (NDP.andI (NDP.andEL NDP.hyp1) φe)
  have c2 : NDP ZFAxP [Sc, Iw] (.all (B + 2) (.imp (.mem (B + 2) N)
      (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (.mem (B + 3) N))))) := by
    refine allI (by hygs [Sc, Iw, φ, fIndB, fSing])
      (.impI (allI (by hygs [Sc, Iw, φ, fIndB, fSing]) (.impI ?_)))
    have sx : NDP ZFAxP [fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
        (.iff (.mem (B + 2) N) (.and (.mem (B + 2) (B + 7))
          (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem (B + 2) (B + 1)))))) :=
      allE' (x := B) (y := B + 2) (by hygs [φ, fIndB, fSing]) (by hygs [φ, fIndB, fSing])
        (by hygs [φ, fIndB, fSing]) NDP.hyp2
    have xw := mp (NDP.iffEL sx) NDP.hyp1
    have iwx : NDP ZFAxP [fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
        (.imp (.mem (B + 2) (B + 7))
          (.ex (B + 3) (.and (.mem (B + 3) (B + 7)) (fSing (B + 3) (B + 2) (B + 8))))) :=
      NDP.allE_same_any (NDP.andER NDP.hyp3)
    have ex9 : NDP ZFAxP [fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
        (.ex (B + 9) (.and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)))) :=
      exRen (x := B + 3) (y := B + 9) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing])
        (mp iwx (NDP.andEL xw))
    refine exE (by hygs [Sc, Iw, φ, fIndB, fSing]) (by hygs) ex9 ?_
    have eqs : NDP ZFAxP [.and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
        fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw] (.eq (B + 3) (B + 9)) :=
      mp2 (sing_ext kB _ (B + 3) (B + 9) (B + 2) (B + 8) (by odisch) (by odisch) (by odisch)
        (by odisch) (by odisch)) NDP.hyp1 (NDP.andER NDP.hyp0)
    have sw : NDP ZFAxP [.and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
        fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw] (.mem (B + 3) (B + 7)) :=
      NDP.eqMemLE (NDP.eqSymm eqs) (NDP.andEL NDP.hyp0)
    have φs : NDP ZFAxP [.and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
        fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
        (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem (B + 3) (B + 1)))) := by
      refine allI (by hygs [Sc, Iw, φ, fIndB, fSing]) (.impI ?_)
      have xW : NDP ZFAxP [fIndB (B + 1) e B,
          .and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
          fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw] (.mem (B + 2) (B + 1)) :=
        mp (NDP.allE_same_any (NDP.andER (wk2 xw))) NDP.hyp0
      have cl : NDP ZFAxP [fIndB (B + 1) e B,
          .and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
          fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
          (.imp (.mem (B + 2) (B + 1))
            (.all (B + 6) (.imp (fSing (B + 6) (B + 2) (B + 8)) (.mem (B + 6) (B + 1))))) :=
        allE' (x := B + 5) (y := B + 2) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing])
          (NDP.andER NDP.hyp0)
      have cl2 : NDP ZFAxP [fIndB (B + 1) e B,
          .and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
          fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
          (.imp (fSing (B + 3) (B + 2) (B + 8)) (.mem (B + 3) (B + 1))) :=
        allE' (x := B + 6) (y := B + 3) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing])
          (mp cl xW)
      exact mp cl2 NDP.hyp2
    have ss : NDP ZFAxP [.and (.mem (B + 9) (B + 7)) (fSing (B + 9) (B + 2) (B + 8)),
        fSing (B + 3) (B + 2) (B + 8), .mem (B + 2) N, Sc, Iw]
        (.iff (.mem (B + 3) N) (.and (.mem (B + 3) (B + 7))
          (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem (B + 3) (B + 1)))))) :=
      allE' (x := B) (y := B + 3) (by hygs [φ, fIndB, fSing]) (by hygs [φ, fIndB, fSing])
        (by hygs [φ, fIndB, fSing]) NDP.hyp3
    exact mp (NDP.iffER ss) (NDP.andI sw φs)
  have c3 : NDP ZFAxP [Sc, Iw] (.all B (.imp (.mem B N) φ)) :=
    allI (by hygs [Sc, Iw, φ, fIndB, fSing])
      (.impI (NDP.andER (mp (NDP.iffEL (NDP.allE_same_any NDP.hyp1)) NDP.hyp0)))
  unfold fNatB
  exact NDP.andI c1 (NDP.andI c2 c3)

/-- Induction over Zermelo naturals for a schematic unary formula `φ`. -/
def natInd (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B N e : Nat) (hN : N < B) (he : e < B)
    (_hNe : N ≠ e) (φ : Sch1 B (B + 8) e e) :
    NDP ZFAxP Γ (.imp (fNatB N e B) (.imp (φ.f e)
      (.imp (.all (B + 2) (.imp (.mem (B + 2) N) (.imp (φ.f (B + 2))
          (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (φ.f (B + 3)))))))
        (.all B (.imp (.mem B N) (φ.f B)))))) := by
  refine ofNil (.impI (.impI (.impI ?_)))
  have hs := φ.subst
  have hb := φ.bound
  have hf := φ.free
  let Step : FOFormulaP := .all (B + 2) (.imp (.mem (B + 2) N) (.imp (φ.f (B + 2))
    (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (φ.f (B + 3))))))
  have sep : NDP ZFAxP [Step, φ.f e, fNatB N e B]
      (.ex (B + 7) (.all B (.iff (.mem B (B + 7)) (.and (.mem B N) (φ.f B))))) :=
    kB.sep _ N (B + 7) B (φ.f B) (by odisch) (by odisch) (by odisch)
      (by rw [FOFormulaP.usesVar_eq_hasFree_or_hasBound, hf _ _ (by odisch) (by odisch) (by odisch)
        (by odisch), hb _ _ (by odisch) (by odisch)]; rfl) (hb _ _ (by odisch) (by odisch))
  refine exE (by hygs [Step, fNatB, fIndB, fSing, hf, hb]) (by hygs [hf, hb]) sep ?_
  let Sc : FOFormulaP := .all B (.iff (.mem B (B + 7)) (.and (.mem B N) (φ.f B)))
  -- the context is [Sc, Step, φ e, Nat]
  have ind : NDP ZFAxP [Sc, Step, φ.f e, fNatB N e B] (fIndB (B + 7) e B) := by
    have se : NDP ZFAxP [Sc, Step, φ.f e,
      fNatB N e B] (.iff (.mem e (B + 7)) (.and (.mem e N) (φ.f e))) :=
      allE' (x := B) (y := e) (by hygs [hb]) (by hygs [hb]) (by hygs [hs]) NDP.hyp0
    have c1 : NDP ZFAxP [Sc, Step, φ.f e, fNatB N e B] (.mem e (B + 7)) :=
      mp (NDP.iffER se) (NDP.andI (NDP.andEL NDP.hyp3) NDP.hyp2)
    have c2 : NDP ZFAxP [Sc, Step, φ.f e, fNatB N e B]
        (.all (B + 5) (.imp (.mem (B + 5) (B + 7))
          (.all (B + 6) (.imp (fSing (B + 6) (B + 5) (B + 8)) (.mem (B + 6) (B + 7)))))) := by
      refine allI (by hygs [Sc, Step, fNatB, fIndB, fSing, hf, hb])
        (.impI (allI (by hygs [Sc, Step, fNatB, fIndB, fSing, hf, hb]) (.impI ?_)))
      have x5 : NDP ZFAxP [fSing (B + 6) (B + 5) (B + 8), .mem (B + 5) (B + 7), Sc, Step, φ.f e,
          fNatB N e B] (.iff (.mem (B + 5) (B + 7)) (.and (.mem (B + 5) N) (φ.f (B + 5)))) :=
        allE' (x := B) (y := B + 5) (by hygs [hb]) (by hygs [hb]) (by hygs [hs]) NDP.hyp2
      have x5' := mp (NDP.iffEL x5) NDP.hyp1
      have st : NDP ZFAxP [fSing (B + 6) (B + 5) (B + 8), .mem (B + 5) (B + 7), Sc, Step, φ.f e,
          fNatB N e B] (.imp (.mem (B + 5) N) (.imp (φ.f (B + 5))
            (.all (B + 3) (.imp (fSing (B + 3) (B + 5) (B + 8)) (φ.f (B + 3)))))) :=
        allE' (x := B + 2) (y := B + 5) (by hygs [fSing, hb]) (by hygs [fSing, hb])
          (by hygs [fSing, hs]) NDP.hyp3
      have st2 := mp2 st (NDP.andEL x5') (NDP.andER x5')
      have st3 : NDP ZFAxP [fSing (B + 6) (B + 5) (B + 8), .mem (B + 5) (B + 7), Sc, Step, φ.f e,
          fNatB N e B] (.imp (fSing (B + 6) (B + 5) (B + 8)) (φ.f (B + 6))) :=
        allE' (x := B + 3) (y := B + 6) (by hygs [fSing, hb]) (by hygs [fSing, hb])
          (by hygs [fSing, hs]) st2
      have n1 : NDP ZFAxP [fSing (B + 6) (B + 5) (B + 8), .mem (B + 5) (B + 7), Sc, Step, φ.f e,
          fNatB N e B] (.imp (.mem (B + 5) N)
            (.all (B + 3) (.imp (fSing (B + 3) (B + 5) (B + 8)) (.mem (B + 3) N)))) :=
        allE' (x := B + 2) (y := B + 5) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing])
          (NDP.andEL (NDP.andER hyp5))
      have n2 : NDP ZFAxP [fSing (B + 6) (B + 5) (B + 8), .mem (B + 5) (B + 7), Sc, Step, φ.f e,
          fNatB N e B] (.imp (fSing (B + 6) (B + 5) (B + 8)) (.mem (B + 6) N)) :=
        allE' (x := B + 3) (y := B + 6) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing])
          (mp n1 (NDP.andEL x5'))
      have s6 : NDP ZFAxP [fSing (B + 6) (B + 5) (B + 8), .mem (B + 5) (B + 7), Sc, Step, φ.f e,
          fNatB N e B] (.iff (.mem (B + 6) (B + 7)) (.and (.mem (B + 6) N) (φ.f (B + 6)))) :=
        allE' (x := B) (y := B + 6) (by hygs [hb]) (by hygs [hb]) (by hygs [hs]) NDP.hyp2
      exact mp (NDP.iffER s6) (NDP.andI (mp n2 NDP.hyp0) (mp st3 NDP.hyp0))
    unfold fIndB
    exact NDP.andI c1 c2
  refine allI (by hygs [Sc, Step, fNatB, fIndB, fSing, hf, hb]) (.impI ?_)
  have n3 : NDP ZFAxP [.mem B N, Sc, Step, φ.f e, fNatB N e B]
      (.imp (.mem B N) (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem B (B + 1))))) :=
    NDP.allE_same_any (NDP.andER (NDP.andER hyp4))
  have n4 : NDP ZFAxP [.mem B N, Sc, Step, φ.f e, fNatB N e B]
      (.imp (fIndB (B + 7) e B) (.mem B (B + 7))) :=
    allE' (x := B + 1) (y := B + 7) (by hygs [fIndB, fSing]) (by hygs [fIndB, fSing])
      (by hygs [fIndB, fSing]) (mp n3 NDP.hyp0)
  have sB : NDP ZFAxP [.mem B N, Sc, Step, φ.f e, fNatB N e B]
      (.iff (.mem B (B + 7)) (.and (.mem B N) (φ.f B))) := NDP.allE_same_any NDP.hyp1
  exact NDP.andER (mp (NDP.iffEL sB) (mp n4 (NDP.weaken1 ind)))

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
