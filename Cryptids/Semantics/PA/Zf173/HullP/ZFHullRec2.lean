/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullRec1

/-!
# Hull recursion II: uniqueness, invariants, and the orbit set
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullRec2`)
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

theorem Sch2.usesVar_false {L H s1 s2 : Nat} (Φ : Sch2 L H s1 s2) (a b v : Nat)
    (ha : L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) (hb : L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2)
    (hv1 : L ≤ v) (hv2 : v < H) (hva : v ≠ a) (hvb : v ≠ b) : (Φ.f a b).usesVar v = false := by
  rw [FOFormulaP.usesVar_eq_hasFree_or_hasBound, Φ.free a b v ha hb hv1 hv2 hva hvb,
    Φ.bound a b v ha hb (Or.inl ⟨hv1, hv2⟩)]
  rfl

theorem Sch1.usesVar_false {L H s1 s2 : Nat} (P : Sch1 L H s1 s2) (a v : Nat)
    (ha : L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2)
    (hv1 : L ≤ v) (hv2 : v < H) (hva : v ≠ a) : (P.f a).usesVar v = false := by
  rw [FOFormulaP.usesVar_eq_hasFree_or_hasBound, P.free a v ha hv1 hv2 hva,
    P.bound a v ha (Or.inl ⟨hv1, hv2⟩)]
  rfl

/-- Uniqueness of attempt values at index `n`. -/
def fUB (n e c B : Nat) (Φ : Nat → Nat → FOFormulaP) : FOFormulaP :=
  .all (B + 17) (.all (B + 18) (.all (B + 25) (.all (B + 26)
    (.imp (fAttB (B + 17) e c B Φ) (.imp (fAttB (B + 18) e c B Φ)
      (.imp (fKPmB (B + 17) n (B + 25) B) (.imp (fKPmB (B + 18) n (B + 26) B)
        (.eq (B + 25) (B + 26)))))))))

/-- Invariant of attempt values at index `n`. -/
def fInvB (n e c B : Nat) (Φ : Nat → Nat → FOFormulaP) (P : Nat → FOFormulaP) : FOFormulaP :=
  .all (B + 17) (.imp (fAttB (B + 17) e c B Φ)
    (.all (B + 13) (.imp (fKPmB (B + 17) n (B + 13) B) (P (B + 13)))))

/-- `Φ` is functional. -/
def fFuncB (B : Nat) (Φ : Nat → Nat → FOFormulaP) : FOFormulaP :=
  .all (B + 20) (.all (B + 21) (.all (B + 22)
    (.imp (Φ (B + 20) (B + 21)) (.imp (Φ (B + 20) (B + 22)) (.eq (B + 21) (B + 22))))))

/-- `P` is preserved by `Φ`. -/
def fPresB (B : Nat) (Φ : Nat → Nat → FOFormulaP) (P : Nat → FOFormulaP) : FOFormulaP :=
  .all (B + 20) (.all (B + 21) (.imp (P (B + 20)) (.imp (Φ (B + 20) (B + 21)) (P (B + 21)))))

/-- Conclusion of the recursion theorem: a set `Q ∋ c`, closed under `Φ`, all of whose
members satisfy `P`. -/
def fRecConclB (c B : Nat) (Φ : Nat → Nat → FOFormulaP) (P : Nat → FOFormulaP) : FOFormulaP :=
  .ex (B + 34) (.and (.mem c (B + 34)) (.and
    (.all (B + 37) (.imp (.mem (B + 37) (B + 34))
      (.all (B + 38) (.imp (Φ (B + 37) (B + 38)) (.mem (B + 38) (B + 34))))))
    (.all (B + 37) (.imp (.mem (B + 37) (B + 34)) (P (B + 37))))))

private theorem zone8_to_40 {B e c v : Nat} (h : B ≤ v ∧ v < B + 8 ∨ v = e ∨ v = e) :
    B ≤ v ∧ v < B + 40 ∨ v = e ∨ v = c := by
  rcases h with ⟨h1, _⟩ | rfl | rfl
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)

def uSch (B e c : Nat) (he : e < B) (hc : c < B) (Φ : Sch2 B (B + 40) e c) :
    Sch1 B (B + 8) e e where
  f n := fUB n e c B Φ.f
  subst a x y ha hx hx' hy := by
    have hy40 : B ≤ y ∧ y < B + 40 ∨ y = e ∨ y = c := zone8_to_40 hy
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    have hy8 : y < B + 8 := by rcases hy with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hy
    simp only [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair]
    hygs [Φ.subst, hy40]
  bound a v ha hv := by
    have hv40 : B ≤ v ∧ v < B + 40 ∨ v = e ∨ v = c := zone8_to_40 hv
    have hv8 : v < B + 8 := by rcases hv with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hv
    hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, hv40]
  free a v ha hv hv' hva := by
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha
    hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.free, Φ.bound]

def invSch (B e c : Nat) (he : e < B) (hc : c < B) (Φ : Sch2 B (B + 40) e c)
    (P : Sch1 B (B + 40) e c) : Sch1 B (B + 8) e e where
  f n := fInvB n e c B Φ.f P.f
  subst a x y ha hx hx' hy := by
    have hy40 : B ≤ y ∧ y < B + 40 ∨ y = e ∨ y = c := zone8_to_40 hy
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    have hy8 : y < B + 8 := by rcases hy with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hy
    simp only [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair]
    hygs [Φ.subst, P.subst, hy40]
  bound a v ha hv := by
    have hv40 : B ≤ v ∧ v < B + 40 ∨ v = e ∨ v = c := zone8_to_40 hv
    have hv8 : v < B + 8 := by rcases hv with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hv
    hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, P.bound, hv40]
  free a v ha hv hv' hva := by
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha
    hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.free, Φ.bound, P.free, P.bound]

namespace H

def hyp10 {Γ : List FOFormulaP} {a b c d e f g i j k φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: e :: f :: g :: i :: j :: k :: φ :: Γ) φ :=
  NDP.weaken1 hyp9

def eqSubRev' {Γ : List FOFormulaP} {x y : Nat} {φ ψ : FOFormulaP} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (he : NDP ZFAxP Γ (.eq x y))
    (hψ : NDP ZFAxP Γ ψ) : NDP ZFAxP Γ φ :=
  NDP.eqSubstRev hbx hby he (heq ▸ hψ)

def allE2' {Γ : List FOFormulaP} {x1 y1 x2 y2 : Nat} {φ ψ : FOFormulaP}
    (h1 : (FOFormulaP.all x2 φ).hasBound x1 = false) (h2 : (FOFormulaP.all x2 φ).hasBound y1 =
      false)
    (h3 : (φ.subst x1 y1).hasBound x2 = false) (h4 : (φ.subst x1 y1).hasBound y2 = false)
    (hx : x2 ≠ x1) (heq : (φ.subst x1 y1).subst x2 y2 = ψ)
    (d : NDP ZFAxP Γ (.all x1 (.all x2 φ))) : NDP ZFAxP Γ ψ := by
  have d1 := NDP.allE h1 h2 d
  have e : (FOFormulaP.all x2 φ).subst x1 y1 = .all x2 (φ.subst x1 y1) := by
    simp only [FOFormulaP.subst, ite_eq_right hx]
  rw [e] at d1
  exact heq ▸ NDP.allE h3 h4 d1

def allE3' {Γ : List FOFormulaP} {x1 y1 x2 y2 x3 y3 : Nat} {φ ψ : FOFormulaP}
    (h1 : (FOFormulaP.all x2 (.all x3 φ)).hasBound x1 = false)
    (h2 : (FOFormulaP.all x2 (.all x3 φ)).hasBound y1 = false)
    (h3 : (FOFormulaP.all x3 (φ.subst x1 y1)).hasBound x2 = false)
    (h4 : (FOFormulaP.all x3 (φ.subst x1 y1)).hasBound y2 = false)
    (h5 : ((φ.subst x1 y1).subst x2 y2).hasBound x3 = false)
    (h6 : ((φ.subst x1 y1).subst x2 y2).hasBound y3 = false)
    (hx21 : x2 ≠ x1) (hx31 : x3 ≠ x1) (hx32 : x3 ≠ x2)
    (heq : ((φ.subst x1 y1).subst x2 y2).subst x3 y3 = ψ)
    (d : NDP ZFAxP Γ (.all x1 (.all x2 (.all x3 φ)))) : NDP ZFAxP Γ ψ := by
  have d1 := NDP.allE h1 h2 d
  have e1 : (FOFormulaP.all x2 (.all x3 φ)).subst x1 y1 = .all x2 (.all x3 (φ.subst x1 y1)) := by
    simp only [FOFormulaP.subst, ite_eq_right hx21, ite_eq_right hx31]
  rw [e1] at d1
  have d2 := NDP.allE h3 h4 d1
  have e2 : (FOFormulaP.all x3 (φ.subst x1 y1)).subst x2 y2 =
    .all x3 ((φ.subst x1 y1).subst x2 y2) := by
    simp only [FOFormulaP.subst, ite_eq_right hx32]
  rw [e2] at d2
  exact heq ▸ NDP.allE h5 h6 d2

set_option maxHeartbeats 8000000 in
-- large proof term elaboration
def uniq (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B N e c : Nat) (hN : N < B) (he : e < B)
    (hc : c < B) (hNe : N ≠ e) (_hNc : N ≠ c) (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    NDP ZFAxP Γ (.imp (fNatB N e B) (.imp (fFuncB B Φ.f)
      (.all B (.imp (.mem B N) (fUB B e c B Φ.f))))) := by
  refine ofNil (.impI (.impI ?_))
  have ni := natInd kB [fFuncB B Φ.f, fNatB N e B] B N e hN he hNe (uSch B e c he hc Φ)
  -- base
  have base : NDP ZFAxP [fFuncB B Φ.f, fNatB N e B] (fUB e e c B Φ.f) := by
    refine allI (by hygs [fFuncB, fNatB, fIndB, fSing, Φ.free, Φ.bound])
      (allI (by hygs [fFuncB, fNatB, fIndB, fSing, Φ.free, Φ.bound])
      (allI (by hygs [fFuncB, fNatB, fIndB, fSing, Φ.free, Φ.bound])
      (allI (by hygs [fFuncB, fNatB, fIndB, fSing, Φ.free, Φ.bound])
      (.impI (.impI (.impI (.impI ?_)))))))
    have y1 : NDP ZFAxP [fKPmB (B + 18) e (B + 26) B, fKPmB (B + 17) e (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fFuncB B Φ.f, fNatB N e B]
        (.imp (fKPmB (B + 17) e (B + 25) B) (.eq (B + 25) c)) :=
      allE' (x := B + 12) (y := B + 25) (by hygs [fKPmB, fKP, fSing, fUPair])
        (by hygs [fKPmB, fKP, fSing, fUPair]) (by hygs [fKPmB, fKP, fSing, fUPair])
        (NDP.andEL NDP.hyp3)
    have y2 : NDP ZFAxP [fKPmB (B + 18) e (B + 26) B, fKPmB (B + 17) e (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fFuncB B Φ.f, fNatB N e B]
        (.imp (fKPmB (B + 18) e (B + 26) B) (.eq (B + 26) c)) :=
      allE' (x := B + 12) (y := B + 26) (by hygs [fKPmB, fKP, fSing, fUPair])
        (by hygs [fKPmB, fKP, fSing, fUPair]) (by hygs [fKPmB, fKP, fSing, fUPair])
        (NDP.andEL NDP.hyp2)
    exact NDP.eqTrans' (mp y1 NDP.hyp1) (NDP.eqSymm (mp y2 NDP.hyp0))
  -- step
  have step : NDP ZFAxP [fFuncB B Φ.f, fNatB N e B]
      (.all (B + 2) (.imp (.mem (B + 2) N) (.imp (fUB (B + 2) e c B Φ.f)
        (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (fUB (B + 3) e c B Φ.f)))))) := by
    refine allI (by hygs [fFuncB, fNatB, fIndB, fSing, Φ.free, Φ.bound]) (.impI (.impI ?_))
    refine allI (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
      Φ.free, Φ.bound]) (.impI ?_)
    refine allI (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
        Φ.free, Φ.bound])
      (allI (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
        Φ.free, Φ.bound])
      (allI (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
        Φ.free, Φ.bound])
      (allI (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
        Φ.free, Φ.bound])
      (.impI (.impI (.impI (.impI ?_)))))))
    -- ctx: [k2, k1, att18, att17, SG, IH, inN, Func, Nat]
    have a10 : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.all (B + 16) (.imp (fSing (B + 16) (B + 2) (B + 8)) (.all (B + 13)
          (.imp (fKPmB (B + 17) (B + 16) (B + 13) B)
            (.ex (B + 12) (.and (fKPmB (B + 17) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 13)))))))) :=
      allE' (x := B + 15) (y := B +
        2) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) (NDP.andER NDP.hyp3)
    have a1 : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.imp (fSing (B + 3) (B + 2) (B + 8)) (.all (B + 13) (.imp (fKPmB (B + 17) (B + 3) (B +
          13) B)
          (.ex (B + 12) (.and (fKPmB (B + 17) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 13))))))) :=
      allE' (x := B + 16) (y := B +
        3) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) a10
    have a3 : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.imp (fKPmB (B + 17) (B + 3) (B + 25) B)
          (.ex (B + 12) (.and (fKPmB (B + 17) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 25))))) :=
      allE' (x := B + 13) (y := B +
        25) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) (mp a1 hyp4)
    have E1 := mp a3 NDP.hyp1
    have b10 : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.all (B + 16) (.imp (fSing (B + 16) (B + 2) (B + 8)) (.all (B + 13)
          (.imp (fKPmB (B + 18) (B + 16) (B + 13) B)
            (.ex (B + 12) (.and (fKPmB (B + 18) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 13)))))))) :=
      allE' (x := B + 15) (y := B +
        2) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) (NDP.andER NDP.hyp2)
    have b1 : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.imp (fSing (B + 3) (B + 2) (B + 8)) (.all (B + 13) (.imp (fKPmB (B + 18) (B + 3) (B +
          13) B)
          (.ex (B + 12) (.and (fKPmB (B + 18) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 13))))))) :=
      allE' (x := B + 16) (y := B +
        3) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) b10
    have b3 : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.imp (fKPmB (B + 18) (B + 3) (B + 26) B)
          (.ex (B + 12) (.and (fKPmB (B + 18) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 26))))) :=
      allE' (x := B + 13) (y := B +
        26) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) (mp b1 hyp4)
    have E2 := mp b3 NDP.hyp0
    have E1' : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.ex (B + 23) (.and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 25)))) :=
      exRen (x := B + 12) (y := B + 23) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Sch2.usesVar_false Φ])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) E1
    have E2' : NDP ZFAxP [fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.ex (B + 24) (.and (fKPmB (B + 18) (B + 2) (B + 24) B) (Φ.f (B + 24) (B + 26)))) :=
      exRen (x := B + 12) (y := B + 24) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Sch2.usesVar_false Φ])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) E2
    refine exE (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
      Φ.free, Φ.bound]) (by hygs) E1' ?_
    refine exE (by hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fFuncB, fNatB, fIndB, fSing,
      Φ.free, Φ.bound]) (by hygs) (NDP.weaken1 E2') ?_
    -- ctx: [p2, p1, k2, k1, att18, att17, SG, IH, inN, Func, Nat]
    have ih : NDP ZFAxP [.and (fKPmB (B + 18) (B + 2) (B + 24) B) (Φ.f (B + 24) (B + 26)),
        .and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 25)),
        fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.imp (fAttB (B + 17) e c B Φ.f) (.imp (fAttB (B + 18) e c B Φ.f)
          (.imp (fKPmB (B + 17) (B + 2) (B + 23) B) (.imp (fKPmB (B + 18) (B + 2) (B + 24) B)
            (.eq (B + 23) (B + 24)))))) :=
      allE2' (x1 := B + 25) (y1 := B + 23) (x2 := B + 26) (y2 := B + 24)
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
        (by odisch) (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.subst])
        (NDP.allE_same_any (NDP.allE_same_any hyp7))
    have e34 := mp4 ih hyp5 hyp4 (NDP.andEL NDP.hyp1) (NDP.andEL NDP.hyp0)
    have ph : NDP ZFAxP [.and (fKPmB (B + 18) (B + 2) (B + 24) B) (Φ.f (B + 24) (B + 26)),
        .and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 25)),
        fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (Φ.f (B + 23) (B + 26)) :=
      eqSub' (x := B + 24) (y := B + 23) (by hygs [Φ.bound]) (by hygs [Φ.bound]) (by hygs [Φ.subst])
        (NDP.eqSymm e34) (NDP.andER NDP.hyp0)
    have fu : NDP ZFAxP [.and (fKPmB (B + 18) (B + 2) (B + 24) B) (Φ.f (B + 24) (B + 26)),
        .and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 25)),
        fKPmB (B + 18) (B + 3) (B + 26) B, fKPmB (B + 17) (B + 3) (B + 25) B,
        fAttB (B + 18) e c B Φ.f, fAttB (B + 17) e c B Φ.f, fSing (B + 3) (B + 2) (B + 8),
        fUB (B + 2) e c B Φ.f, .mem (B + 2) N, fFuncB B Φ.f, fNatB N e B]
        (.imp (Φ.f (B + 23) (B + 25)) (.imp (Φ.f (B + 23) (B + 26)) (.eq (B + 25) (B + 26)))) :=
      allE3' (x1 := B + 20) (y1 := B + 23) (x2 := B + 21) (y2 := B + 25) (x3 := B + 22) (y3 := B +
        26)
        (by hygs [Φ.bound]) (by hygs [Φ.bound]) (by hygs [Φ.bound, Φ.subst])
          (by hygs [Φ.bound, Φ.subst])
        (by hygs [Φ.bound, Φ.subst]) (by hygs [Φ.bound, Φ.subst]) (by odisch) (by odisch)
          (by odisch)
        (by hygs [Φ.subst]) hyp9
    exact mp2 fu (NDP.andER NDP.hyp1) ph
  exact mp3 ni NDP.hyp1 base step

def inv (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B N e c : Nat) (hN : N < B) (he : e < B)
    (hc : c < B) (hNe : N ≠ e) (_hNc : N ≠ c) (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c)
    (P : Sch1 B (B + 40) e c) :
    NDP ZFAxP Γ (.imp (fNatB N e B) (.imp (P.f c) (.imp (fPresB B Φ.f P.f)
      (.all B (.imp (.mem B N) (fInvB B e c B Φ.f P.f)))))) := by
  refine ofNil (.impI (.impI (.impI ?_)))
  have ni := natInd kB [fPresB B Φ.f P.f, P.f c, fNatB N e B] B N e hN he hNe
    (invSch B e c he hc Φ P)
  have base : NDP ZFAxP [fPresB B Φ.f P.f, P.f c, fNatB N e B] (fInvB e e c B Φ.f P.f) := by
    refine allI (by hygs [fPresB, fNatB, fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound])
      (.impI (allI (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fNatB, fIndB, fSing,
        Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)))
    have y : NDP ZFAxP [fKPmB (B + 17) e (B + 13) B, fAttB (B + 17) e c B Φ.f,
        fPresB B Φ.f P.f, P.f c,
          fNatB N e B] (.imp (fKPmB (B + 17) e (B + 13) B) (.eq (B + 13) c)) :=
      allE' (x := B + 12) (y := B + 13) (by hygs [fKPmB, fKP, fSing, fUPair])
        (by hygs [fKPmB, fKP, fSing, fUPair]) (by hygs [fKPmB, fKP, fSing, fUPair])
        (NDP.andEL NDP.hyp1)
    exact eqSubRev' (x := B + 13) (y := c) (by hygs [P.bound]) (by hygs [P.bound])
      (by hygs [P.subst]) (mp y NDP.hyp0) NDP.hyp3
  have step : NDP ZFAxP [fPresB B Φ.f P.f, P.f c, fNatB N e B]
      (.all (B + 2) (.imp (.mem (B + 2) N) (.imp (fInvB (B + 2) e c B Φ.f P.f)
        (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (fInvB (B + 3) e c B Φ.f P.f)))))) := by
    refine allI (by hygs [fPresB, fNatB, fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound])
      (.impI (.impI ?_))
    refine allI (by hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fNatB, fIndB, fSing,
      Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)
    refine allI (by hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fNatB, fIndB, fSing,
        Φ.free, Φ.bound, P.free, P.bound])
      (.impI (allI (by hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fNatB, fIndB,
        fSing, Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)))
    -- ctx: [k, att17, SG, IH, inN, Pres, Pc, Nat]
    have a10 : NDP ZFAxP [fKPmB (B + 17) (B + 3) (B + 13) B, fAttB (B + 17) e c B Φ.f,
        fSing (B + 3) (B + 2) (B + 8), fInvB (B + 2) e c B Φ.f P.f, .mem (B + 2) N,
        fPresB B Φ.f P.f, P.f c, fNatB N e B]
        (.all (B + 16) (.imp (fSing (B + 16) (B + 2) (B + 8)) (.all (B + 13)
          (.imp (fKPmB (B + 17) (B + 16) (B + 13) B)
            (.ex (B + 12) (.and (fKPmB (B + 17) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 13)))))))) :=
      allE' (x := B + 15) (y := B +
        2) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) (NDP.andER NDP.hyp1)
    have a1 : NDP ZFAxP [fKPmB (B + 17) (B + 3) (B + 13) B, fAttB (B + 17) e c B Φ.f,
        fSing (B + 3) (B + 2) (B + 8), fInvB (B + 2) e c B Φ.f P.f, .mem (B + 2) N,
        fPresB B Φ.f P.f, P.f c, fNatB N e B]
        (.imp (fSing (B + 3) (B + 2) (B + 8)) (.all (B + 13) (.imp (fKPmB (B + 17) (B + 3) (B +
          13) B)
          (.ex (B + 12) (.and (fKPmB (B + 17) (B + 2) (B + 12) B) (Φ.f (B + 12) (B + 13))))))) :=
      allE' (x := B + 16) (y := B +
        3) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) a10
    have E1 := mp (NDP.allE_same_any (mp a1 NDP.hyp2)) NDP.hyp0
    have E1' : NDP ZFAxP [fKPmB (B + 17) (B + 3) (B + 13) B, fAttB (B + 17) e c B Φ.f,
        fSing (B + 3) (B + 2) (B + 8), fInvB (B + 2) e c B Φ.f P.f, .mem (B + 2) N,
        fPresB B Φ.f P.f, P.f c, fNatB N e B]
        (.ex (B + 23) (.and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 13)))) :=
      exRen (x := B + 12) (y := B + 23) (by hygs [fKPmB, fKP, fSing, fUPair, Φ.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, Sch2.usesVar_false Φ])
        (by hygs [fKPmB, fKP, fSing, fUPair, Φ.subst]) E1
    refine exE (by hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fNatB, fIndB, fSing,
      Φ.free, Φ.bound, P.free, P.bound]) (by hygs [P.free]) E1' ?_
    -- ctx: [p, k, att17, SG, IH, inN, Pres, Pc, Nat]
    have ih : NDP ZFAxP [.and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 13)),
        fKPmB (B + 17) (B + 3) (B + 13) B, fAttB (B + 17) e c B Φ.f,
        fSing (B + 3) (B + 2) (B + 8), fInvB (B + 2) e c B Φ.f P.f, .mem (B + 2) N,
        fPresB B Φ.f P.f, P.f c, fNatB N e B]
        (.imp (fKPmB (B + 17) (B + 2) (B + 23) B) (P.f (B + 23))) :=
      allE' (x := B + 13) (y := B + 23) (by hygs [fKPmB, fKP, fSing, fUPair, P.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, P.bound])
          (by hygs [fKPmB, fKP, fSing, fUPair, P.subst])
        (mp (NDP.allE_same_any hyp4) NDP.hyp2)
    have pr : NDP ZFAxP [.and (fKPmB (B + 17) (B + 2) (B + 23) B) (Φ.f (B + 23) (B + 13)),
        fKPmB (B + 17) (B + 3) (B + 13) B, fAttB (B + 17) e c B Φ.f,
        fSing (B + 3) (B + 2) (B + 8), fInvB (B + 2) e c B Φ.f P.f, .mem (B + 2) N,
        fPresB B Φ.f P.f, P.f c, fNatB N e B]
        (.imp (P.f (B + 23)) (.imp (Φ.f (B + 23) (B + 13)) (P.f (B + 13)))) :=
      allE2' (x1 := B + 20) (y1 := B + 23) (x2 := B + 21) (y2 := B + 13)
        (by hygs [Φ.bound, P.bound]) (by hygs [Φ.bound, P.bound])
          (by hygs [Φ.bound, P.bound, Φ.subst, P.subst])
        (by hygs [Φ.bound, P.bound, Φ.subst, P.subst]) (by odisch) (by hygs [Φ.subst, P.subst]) hyp6
    exact mp2 pr (mp ih (NDP.andEL NDP.hyp0)) (NDP.andER NDP.hyp0)
  exact mp3 ni NDP.hyp2 base step

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
