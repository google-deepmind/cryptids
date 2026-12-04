/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullNat

/-!
# Hull recursion I: attempts and their extension (`Cryptids.Semantics.PA.Zf173.HullP.ZFHullRec1`)

Base-offset layout (base `B`): Nat binders `B..B+9` (sing binder `B+8`), pair-membership binders
`B+10, B+11`, attempt binders `B+12..B+16`, attempt variables `B+17, B+18`, `B+30, B+31` for the
adjoined pair, empty-set binder `B+39`. The schematic step relation `Φ` lives in zone `[B, B+40)`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- `⟨a, b⟩ ∈ g` (binders `B+10, B+11, B+8`). -/
def fKPmB (g a b B : Nat) : FOFormulaP :=
  .ex (B + 10) (.and (.mem (B + 10) g) (fKP (B + 10) a b (B + 11) (B + 8)))

/-- Attempt clause 1: `⟨e, Y⟩ ∈ g → Y = c`. -/
def fA2B (g e c B : Nat) : FOFormulaP :=
  .all (B + 12) (.imp (fKPmB g e (B + 12) B) (.eq (B + 12) c))

/-- Attempt clause 2: `s = {m} → ⟨s, Y'⟩ ∈ g → ∃ Y, ⟨m, Y⟩ ∈ g ∧ Φ(Y, Y')`. -/
def fA3B (g B : Nat) (Φ : Nat → Nat → FOFormulaP) : FOFormulaP :=
  .all (B + 15) (.all (B + 16) (.imp (fSing (B + 16) (B + 15) (B + 8))
    (.all (B + 13) (.imp (fKPmB g (B + 16) (B + 13) B)
      (.ex (B + 12) (.and (fKPmB g (B + 15) (B + 12) B) (Φ (B + 12) (B + 13))))))))

/-- `g` is an attempt. -/
def fAttB (g e c B : Nat) (Φ : Nat → Nat → FOFormulaP) : FOFormulaP :=
  .and (fA2B g e c B) (fA3B g B Φ)

/-- `g' = g ∪ {q0}` (binder `B+31`). -/
def fAdjB (g' g q0 B : Nat) : FOFormulaP :=
  .all (B + 31) (.iff (.mem (B + 31) g') (.or (.mem (B + 31) g) (.eq (B + 31) q0)))

namespace H

def hyp7 {Γ : List FOFormulaP} {a b c d e f g φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: e :: f :: g :: φ :: Γ) φ :=
  NDP.weaken1 hyp6

def hyp8 {Γ : List FOFormulaP} {a b c d e f g i φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: e :: f :: g :: i :: φ :: Γ) φ :=
  NDP.weaken1 hyp7

def hyp9 {Γ : List FOFormulaP} {a b c d e f g i j φ : FOFormulaP} :
    NDP ZFAxP (a :: b :: c :: d :: e :: f :: g :: i :: j :: φ :: Γ) φ :=
  NDP.weaken1 hyp8

def emptyNeSing (Γ : List FOFormulaP) (e s x z1 z2 : Nat) (h1 : e ≠ z1) (h2 : x ≠ z1)
    (h3 : s ≠ z2) (h4 : x ≠ z2) :
    NDP ZFAxP Γ (.imp (fEmpty e z1) (.imp (fSing s x z2) (.not (.eq e s)))) := by
  refine ofNil (.impI (.impI (.impI ?_)))
  have hx : NDP ZFAxP [.eq e s, fSing s x z2, fEmpty e z1] (.mem x s) :=
    mp (sing_self _ s x z2 h3 h4) NDP.hyp1
  have hx' : NDP ZFAxP [.eq e s, fSing s x z2, fEmpty e z1] (.mem x e) :=
    NDP.eqMemRE (NDP.eqSymm NDP.hyp0) hx
  exact NDP.notE (mp (empty_mem _ e z1 x h1 h2) NDP.hyp2) hx'

def kpm_mono (Γ : List FOFormulaP) (B g' g q0 a b : Nat)
    (h1 : g' ≠ B + 8 ∧ g' ≠ B + 10 ∧ g' ≠ B + 11 ∧ g' ≠ B + 31)
    (h2 : g ≠ B + 8 ∧ g ≠ B + 10 ∧ g ≠ B + 11 ∧ g ≠ B + 31)
    (h3 : q0 ≠ B + 8 ∧ q0 ≠ B + 10 ∧ q0 ≠ B + 11 ∧ q0 ≠ B + 31)
    (h4 : a ≠ B + 8 ∧ a ≠ B + 10 ∧ a ≠ B + 11 ∧ a ≠ B + 31)
    (h5 : b ≠ B + 8 ∧ b ≠ B + 10 ∧ b ≠ B + 11 ∧ b ≠ B + 31) :
    NDP ZFAxP Γ (.imp (fAdjB g' g q0 B) (.imp (fKPmB g a b B) (fKPmB g' a b B))) := by
  refine ofNil (.impI (.impI ?_))
  refine exE (by hygs [fAdjB, fKPmB, fKP, fSing, fUPair]) (by hygs [fKPmB, fKP, fSing, fUPair])
    NDP.hyp0 ?_
  have ad : NDP ZFAxP [.and (.mem (B + 10) g) (fKP (B + 10) a b (B + 11) (B + 8)), fKPmB g a b B,
      fAdjB g' g q0 B] (.iff (.mem (B + 10) g') (.or (.mem (B + 10) g) (.eq (B + 10) q0))) :=
    allE' (x := B + 31) (y := B + 10) (by hygs) (by hygs) (by hygs) NDP.hyp2
  exact NDP.exI_same (NDP.andI (mp (NDP.iffER ad) (NDP.orIL (NDP.andEL NDP.hyp0)))
    (NDP.andER NDP.hyp0))

def kpm_cases (Γ : List FOFormulaP) (B g' g q0 a b : Nat)
    (h1 : g' ≠ B + 8 ∧ g' ≠ B + 10 ∧ g' ≠ B + 11 ∧ g' ≠ B + 31)
    (h2 : g ≠ B + 8 ∧ g ≠ B + 10 ∧ g ≠ B + 11 ∧ g ≠ B + 31)
    (h3 : q0 ≠ B + 8 ∧ q0 ≠ B + 10 ∧ q0 ≠ B + 11 ∧ q0 ≠ B + 31)
    (h4 : a ≠ B + 8 ∧ a ≠ B + 10 ∧ a ≠ B + 11 ∧ a ≠ B + 31)
    (h5 : b ≠ B + 8 ∧ b ≠ B + 10 ∧ b ≠ B + 11 ∧ b ≠ B + 31) :
    NDP ZFAxP Γ (.imp (fAdjB g' g q0 B) (.imp (fKPmB g' a b B)
      (.or (fKPmB g a b B) (fKP q0 a b (B + 11) (B + 8))))) := by
  refine ofNil (.impI (.impI ?_))
  refine exE (by hygs [fAdjB, fKPmB, fKP, fSing, fUPair]) (by hygs [fKPmB, fKP, fSing, fUPair])
    NDP.hyp0 ?_
  have ad : NDP ZFAxP [.and (.mem (B + 10) g') (fKP (B + 10) a b (B + 11) (B + 8)), fKPmB g' a b B,
      fAdjB g' g q0 B] (.iff (.mem (B + 10) g') (.or (.mem (B + 10) g) (.eq (B + 10) q0))) :=
    allE' (x := B + 31) (y := B + 10) (by hygs) (by hygs) (by hygs) NDP.hyp2
  have c1 : NDP ZFAxP [.and (.mem (B + 10) g') (fKP (B + 10) a b (B + 11) (B + 8)), fKPmB g' a b B,
      fAdjB g' g q0 B] (.imp (.mem (B + 10) g) (.or (fKPmB g a b B) (fKP q0 a b (B + 11) (B +
        8)))) :=
    .impI (NDP.orIL (NDP.exI_same (NDP.andI NDP.hyp0 (NDP.andER NDP.hyp1))))
  have c2 : NDP ZFAxP [.and (.mem (B + 10) g') (fKP (B + 10) a b (B + 11) (B + 8)), fKPmB g' a b B,
      fAdjB g' g q0 B] (.imp (.eq (B + 10) q0) (.or (fKPmB g a b B) (fKP q0 a b (B + 11) (B +
        8)))) :=
    .impI (NDP.orIR (eqSub' (x := B + 10) (y := q0) (by hygs [fKP, fSing, fUPair])
      (by hygs [fKP, fSing, fUPair]) (by hygs [fKP, fSing, fUPair]) NDP.hyp0 (NDP.andER NDP.hyp1)))
  exact mp3 (by taut) (mp (NDP.iffEL ad) (NDP.andEL NDP.hyp0)) c1 c2

def kpm_empty (Γ : List FOFormulaP) (B e a b : Nat)
    (h4 : e ≠ B + 8 ∧ e ≠ B + 10 ∧ e ≠ B + 11 ∧ e ≠ B + 39)
    (h5 : a ≠ B + 10 ∧ a ≠ B + 11 ∧ a ≠ B + 8 ∧ a ≠ B + 39)
    (h6 : b ≠ B + 10 ∧ b ≠ B + 11 ∧ b ≠ B + 8 ∧ b ≠ B + 39) :
    NDP ZFAxP Γ (.imp (fEmpty e (B + 39)) (.not (fKPmB e a b B))) := by
  refine ofNil (.impI (.impI ?_))
  refine exE (by hygs [fEmpty, fKPmB, fKP, fSing, fUPair]) (by hygs) NDP.hyp0 ?_
  have ne : NDP ZFAxP [.and (.mem (B + 10) e) (fKP (B + 10) a b (B + 11) (B + 8)), fKPmB e a b B,
      fEmpty e (B + 39)] (.not (.mem (B + 10) e)) :=
    allE' (x := B + 39) (y := B + 10) (by hygs) (by hygs) (by hygs) NDP.hyp2
  exact NDP.notE ne (NDP.andEL NDP.hyp0)

/-- Extension of attempts, clause 1. Variables: `g = B+17`, `g' = B+18`, `q0 = B+30`, `s = B+3`. -/
def extA2 (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B e c n Y' : Nat) (he : e < B) (hc : c < B)
    (hn : n < B + 8) (hY : Y' = B + 38) :
    NDP ZFAxP Γ (.imp (fEmpty e (B + 39)) (.imp (fSing (B + 3) n (B + 8))
      (.imp (fKP (B + 30) (B + 3) Y' (B + 11) (B + 8)) (.imp (fAdjB (B + 18) (B + 17) (B + 30) B)
        (.imp (fA2B (B + 17) e c B) (fA2B (B + 18) e c B)))))) := by
  refine ofNil (.impI (.impI (.impI (.impI (.impI ?_)))))
  refine allI (by hygs [fEmpty, fSing, fKP, fUPair, fAdjB, fA2B, fKPmB]) (.impI ?_)
  have cs := mp2 (kpm_cases [fKPmB (B + 18) e (B + 12) B, fA2B (B + 17) e c B,
      fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) Y' (B + 11) (B + 8),
      fSing (B + 3) n (B + 8), fEmpty e (B + 39)] B (B + 18) (B + 17) (B + 30) e (B + 12)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)) NDP.hyp2 NDP.hyp0
  have c1 : NDP ZFAxP [fKPmB (B + 18) e (B + 12) B, fA2B (B + 17) e c B,
      fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) Y' (B + 11) (B + 8),
      fSing (B + 3) n (B + 8), fEmpty e (B + 39)]
      (.imp (fKPmB (B + 17) e (B + 12) B) (.eq (B + 12) c)) := NDP.allE_same_any NDP.hyp1
  have c2 : NDP ZFAxP [fKPmB (B + 18) e (B + 12) B, fA2B (B + 17) e c B,
      fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) Y' (B + 11) (B + 8),
      fSing (B + 3) n (B + 8), fEmpty e (B + 39)]
      (.imp (fKP (B + 30) e (B + 12) (B + 11) (B + 8)) (.eq (B + 12) c)) := by
    refine .impI (NDP.efqE ?_)
    have ee := mp2 (kp_inj1 kB [fKP (B + 30) e (B + 12) (B + 11) (B + 8),
      fKPmB (B + 18) e (B + 12) B, fA2B (B + 17) e c B, fAdjB (B + 18) (B + 17) (B + 30) B,
      fKP (B + 30) (B + 3) Y' (B + 11) (B + 8), fSing (B + 3) n (B + 8),
      fEmpty e (B + 39)] (B + 30) e (B + 3) (B + 12) Y' (B + 11) (B + 8) (by odisch)
      (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
        (by odisch)
      (by odisch) (by odisch)) NDP.hyp0 hyp4
    exact NDP.notE (mp2 (emptyNeSing _ e (B + 3) n (B + 39) (B +
      8) (by odisch) (by odisch) (by odisch)
      (by odisch)) hyp6 hyp5) ee
  exact mp3 (by taut) cs c1 c2

/-- Extension of attempts, clause 2. -/
def extA3 (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B e c : Nat) (_he : e < B) (_hc : c < B)
    (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    NDP ZFAxP Γ (.imp (fSing (B + 3) B (B + 8))
      (.imp (fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8)) (.imp (fAdjB (B + 18) (B + 17) (B +
        30) B)
        (.imp (fKPmB (B + 17) B (B + 37) B) (.imp (Φ.f (B + 37) (B + 38))
          (.imp (fA3B (B + 17) B Φ.f) (fA3B (B + 18) B Φ.f))))))) := by
  have hs := Φ.subst
  have hb := Φ.bound
  have hf := Φ.free
  refine ofNil (.impI (.impI (.impI (.impI (.impI (.impI ?_))))))
  refine allI (by hygs [fSing, fKP, fUPair, fAdjB, fKPmB, fA3B, hb, hf])
    (allI (by hygs [fSing, fKP, fUPair, fAdjB, fKPmB, fA3B, hb, hf])
      (.impI (allI (by hygs [fSing, fKP, fUPair, fAdjB, fKPmB, fA3B, hb, hf]) (.impI ?_))))
  -- context: [K', SG', A3g, PH, KN, AD, KP, SG]
  have cs := mp2 (kpm_cases [fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
      fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)] B (B + 18) (B + 17) (B + 30) (B + 16) (B + 13)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)) hyp5 NDP.hyp0
  have c1 : NDP ZFAxP [fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
      fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)]
      (.imp (fKPmB (B + 17) (B + 16) (B + 13) B)
        (.ex (B + 12) (.and (fKPmB (B + 18) (B + 15) (B + 12) B) (Φ.f (B + 12) (B + 13))))) := by
    refine .impI ?_
    have a1 : NDP ZFAxP [fKPmB (B + 17) (B + 16) (B + 13) B, fKPmB (B + 18) (B + 16) (B + 13) B,
        fSing (B + 16) (B + 15) (B + 8), fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38),
        fKPmB (B + 17) B (B + 37) B, fAdjB (B + 18) (B + 17) (B + 30) B,
        fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8), fSing (B + 3) B (B + 8)]
        (.imp (fSing (B + 16) (B + 15) (B + 8)) (.all (B + 13) (.imp (fKPmB (B + 17) (B + 16) (B +
          13) B)
          (.ex (B + 12) (.and (fKPmB (B + 17) (B + 15) (B + 12) B) (Φ.f (B + 12) (B + 13))))))) :=
      NDP.allE_same_any (NDP.allE_same_any NDP.hyp3)
    have a2 := NDP.allE_same_any (mp a1 NDP.hyp2)
    have e1 := mp a2 NDP.hyp0
    refine exE (by hygs [fSing, fKP, fUPair, fAdjB, fKPmB, fA3B, hb, hf])
      (by hygs [fSing, fKP, fUPair, fAdjB, fKPmB, hb, hf]) e1 ?_
    exact NDP.exI_same (NDP.andI (mp2 (kpm_mono _ B (B + 18) (B + 17) (B + 30) (B + 15) (B + 12)
      (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)) hyp7 (NDP.andEL NDP.hyp0))
      (NDP.andER NDP.hyp0))
  have c2 : NDP ZFAxP [fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
      fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)]
      (.imp (fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8))
        (.ex (B + 12) (.and (fKPmB (B + 18) (B + 15) (B + 12) B) (Φ.f (B + 12) (B + 13))))) := by
    refine .impI ?_
    have e16 := mp2 (kp_inj1 kB [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
      fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8), fA3B (B + 17) B Φ.f,
      Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B, fAdjB (B + 18) (B + 17) (B + 30) B,
      fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)] (B + 30) (B + 16) (B + 3) (B + 13) (B + 38) (B + 11) (B + 8)
      (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
        (by odisch)
      (by odisch) (by odisch) (by odisch)) NDP.hyp0 hyp7
    have F' : NDP ZFAxP [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
        fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
        fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
        fSing (B + 3) B (B + 8)] (fKP (B + 30) (B + 3) (B + 13) (B + 11) (B + 8)) :=
      eqSub' (x := B + 16) (y := B +
        3) (by hygs [fKP, fSing, fUPair]) (by hygs [fKP, fSing, fUPair])
        (by hygs [fKP, fSing, fUPair]) e16 NDP.hyp0
    have e13 := mp2 (kp_inj2 kB [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
      fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8), fA3B (B + 17) B Φ.f,
      Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B, fAdjB (B + 18) (B + 17) (B + 30) B,
      fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)] (B + 30) (B + 3) (B + 13) (B + 38) (B + 11) (B + 8)
      (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
        (by odisch)
      (by odisch)) F' hyp7
    have SG'' : NDP ZFAxP [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
        fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
        fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
        fSing (B + 3) B (B + 8)] (fSing (B + 3) (B + 15) (B + 8)) :=
      eqSub' (x := B + 16) (y := B + 3) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing]) e16
        NDP.hyp2
    have e15 := mp2 (sing_inj [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
      fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8), fA3B (B + 17) B Φ.f,
      Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B, fAdjB (B + 18) (B + 17) (B + 30) B,
      fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)] (B + 3) (B + 15) B (B + 8) (by odisch) (by odisch) (by odisch)) SG''
      hyp8
    have km := mp2 (kpm_mono [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
      fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8), fA3B (B + 17) B Φ.f,
      Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B, fAdjB (B + 18) (B + 17) (B + 30) B,
      fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8)] B (B + 18) (B + 17) (B + 30) B (B + 37) (by odisch) (by odisch)
      (by odisch) (by odisch) (by odisch)) hyp6 hyp5
    have km' : NDP ZFAxP [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
        fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
        fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
        fSing (B + 3) B (B + 8)] (fKPmB (B + 18) (B + 15) (B + 37) B) :=
      eqSub' (x := B) (y := B + 15) (by hygs [fKPmB, fKP, fSing, fUPair])
        (by hygs [fKPmB, fKP, fSing, fUPair]) (by hygs [fKPmB, fKP, fSing, fUPair])
        (NDP.eqSymm e15) km
    have ph : NDP ZFAxP [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
        fKPmB (B + 18) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fA3B (B + 17) B Φ.f, Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
        fAdjB (B + 18) (B + 17) (B + 30) B, fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
        fSing (B + 3) B (B + 8)] (Φ.f (B + 37) (B + 13)) :=
      eqSub' (x := B + 38) (y := B + 13) (by hygs [hb]) (by hygs [hb]) (by hygs [hs])
        (NDP.eqSymm e13) hyp4
    exact exI' (x := B + 12) (y := B + 37) (by hygs [fKPmB, fKP, fSing, fUPair, hb])
      (by hygs [fKPmB, fKP, fSing, fUPair, hb]) (by hygs [fKPmB, fKP, fSing, fUPair, hs])
      (NDP.andI km' ph)
  exact mp3 (by taut) cs c1 c2

/-- Extending an attempt by one step: `⟨n,Y⟩ ∈ g, Φ(Y,Y'), s = {n}` gives an attempt containing
`⟨s, Y'⟩`. Here `n = B`, `Y = B+37`, `Y' = B+38`, `s = B+3`, `g = B+17`, `g' = B+18`. -/
def attExt (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B e c : Nat) (he : e < B) (hc : c < B)
    (hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    NDP ZFAxP Γ (.imp (fEmpty e (B + 39)) (.imp (fAttB (B + 17) e c B Φ.f)
      (.imp (fKPmB (B + 17) B (B + 37) B) (.imp (Φ.f (B + 37) (B + 38))
        (.imp (fSing (B + 3) B (B + 8))
          (.ex (B + 18) (.and (fAttB (B + 18) e c B Φ.f) (fKPmB (B + 18) (B + 3) (B +
            38) B)))))))) := by
  have hb := Φ.bound
  have hf := Φ.free
  refine ofNil (.impI (.impI (.impI (.impI (.impI ?_)))))
  have kp := kpEx kB [fSing (B + 3) B (B + 8), Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
    fAttB (B + 17) e c B Φ.f, fEmpty e (B + 39)] (B + 30) (B + 3) (B + 38) (B + 11) (B + 8)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
    (by odisch)
  refine exE (by hygs [fEmpty, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, hf, hb])
    (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, hf, hb]) kp ?_
  have adj := adjoinEx kB [fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8), fSing (B + 3) B (B + 8),
    Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B, fAttB (B + 17) e c B Φ.f,
    fEmpty e (B + 39)] (B + 18) (B + 17) (B + 30) (B + 31) (by odisch) (by odisch) (by odisch)
    (by odisch) (by odisch)
  refine exE (by hygs [fEmpty, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, hf, hb])
    (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, hf, hb]) adj ?_
  -- context: [AD, KP, SG, PH, KN, A, E]
  have q0in : NDP ZFAxP [fAdjB (B + 18) (B + 17) (B + 30) B,
    fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8), Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAttB (B + 17) e c B Φ.f, fEmpty e (B + 39)] (.mem (B + 30) (B + 18)) := by
    have a : NDP ZFAxP [fAdjB (B + 18) (B + 17) (B + 30) B,
        fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
        fSing (B + 3) B (B + 8), Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
        fAttB (B + 17) e c B Φ.f, fEmpty e (B + 39)]
        (.iff (.mem (B + 30) (B + 18)) (.or (.mem (B + 30) (B + 17)) (.eq (B + 30) (B + 30)))) :=
      allE' (x := B + 31) (y := B + 30) (by hygs) (by hygs) (by hygs) NDP.hyp0
    exact mp (NDP.iffER a) (NDP.orIR (.eqRefl _))
  have kpm' : NDP ZFAxP [fAdjB (B + 18) (B + 17) (B + 30) B,
      fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8), Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAttB (B + 17) e c B Φ.f, fEmpty e (B + 39)] (fKPmB (B + 18) (B + 3) (B + 38) B) :=
    exI' (x := B + 10) (y := B + 30) (by hygs [fKP, fSing, fUPair]) (by hygs [fKP, fSing, fUPair])
      (by hygs [fKP, fSing, fUPair]) (NDP.andI q0in NDP.hyp1)
  have a2 : NDP ZFAxP [fAdjB (B + 18) (B + 17) (B + 30) B,
    fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8), Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAttB (B + 17) e c B Φ.f, fEmpty e (B + 39)] (fA2B (B + 18) e c B) :=
    mp5 (extA2 kB _ B e c B (B + 38) he hc (by odisch) rfl) hyp6 NDP.hyp2 NDP.hyp1
      NDP.hyp0 (NDP.andEL hyp5)
  have a3 : NDP ZFAxP [fAdjB (B + 18) (B + 17) (B + 30) B,
    fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8),
      fSing (B + 3) B (B + 8), Φ.f (B + 37) (B + 38), fKPmB (B + 17) B (B + 37) B,
      fAttB (B + 17) e c B Φ.f, fEmpty e (B + 39)] (fA3B (B + 18) B Φ.f) :=
    mp6 (extA3 kB _ B e c he hc hec Φ) NDP.hyp2 NDP.hyp1 NDP.hyp0 hyp4 NDP.hyp3
      (NDP.andER hyp5)
  exact NDP.exI_same (NDP.andI (NDP.andI a2 a3) kpm')

/-- The base attempt `{⟨e, c⟩}`. -/
def attBase (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B e c : Nat) (he : e < B) (hc : c < B)
    (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    NDP ZFAxP Γ (.imp (fEmpty e (B + 39))
      (.ex (B + 17) (.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) e c B)))) := by
  have hb := Φ.bound
  have hf := Φ.free
  refine ofNil (.impI ?_)
  have kp := kpEx kB [fEmpty e (B + 39)] (B + 30) e c (B + 11) (B + 8)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
    (by odisch)
  refine exE (by hygs [fEmpty]) (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, hf, hb])
    kp ?_
  have adj := adjoinEx kB [fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)]
    (B + 17) e (B + 30) (B + 31) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
  refine exE (by hygs [fEmpty, fKP, fSing, fUPair])
    (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, hf, hb]) adj ?_
  -- context: [AD0, KP0, E]
  have q0in : NDP ZFAxP [fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8),
      fEmpty e (B + 39)] (.mem (B + 30) (B + 17)) := by
    have a : NDP ZFAxP [fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8),
        fEmpty e (B + 39)]
        (.iff (.mem (B + 30) (B + 17)) (.or (.mem (B + 30) e) (.eq (B + 30) (B + 30)))) :=
      allE' (x := B + 31) (y := B + 30) (by hygs) (by hygs) (by hygs) NDP.hyp0
    exact mp (NDP.iffER a) (NDP.orIR (.eqRefl _))
  have kpm0 : NDP ZFAxP [fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8),
      fEmpty e (B + 39)] (fKPmB (B + 17) e c B) :=
    exI' (x := B + 10) (y := B + 30) (by hygs [fKP, fSing, fUPair]) (by hygs [fKP, fSing, fUPair])
      (by hygs [fKP, fSing, fUPair]) (NDP.andI q0in NDP.hyp1)
  have a2 : NDP ZFAxP [fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8),
      fEmpty e (B + 39)] (fA2B (B + 17) e c B) := by
    refine allI (by hygs [fAdjB, fKP, fSing, fUPair, fEmpty]) (.impI ?_)
    have cs := mp2 (kpm_cases [fKPmB (B + 17) e (B + 12) B, fAdjB (B + 17) e (B + 30) B,
      fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)] B (B + 17) e (B + 30) e (B + 12)
      (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)) NDP.hyp1 NDP.hyp0
    have c1 : NDP ZFAxP [fKPmB (B + 17) e (B + 12) B, fAdjB (B + 17) e (B + 30) B,
        fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)]
        (.imp (fKPmB e e (B + 12) B) (.eq (B + 12) c)) :=
      .impI (NDP.efqE (NDP.notE (mp (kpm_empty _ B e e (B + 12) (by odisch) (by odisch) (by odisch))
        hyp4) NDP.hyp0))
    have c2 : NDP ZFAxP [fKPmB (B + 17) e (B + 12) B, fAdjB (B + 17) e (B + 30) B,
        fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)]
        (.imp (fKP (B + 30) e (B + 12) (B + 11) (B + 8)) (.eq (B + 12) c)) :=
      .impI (mp2 (kp_inj2 kB _ (B + 30) e (B + 12) c (B + 11) (B + 8) (by odisch) (by odisch)
        (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
          (by odisch)) NDP.hyp0 NDP.hyp3)
    exact mp3 (by taut) cs c1 c2
  have a3 : NDP ZFAxP [fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8),
      fEmpty e (B + 39)] (fA3B (B + 17) B Φ.f) := by
    refine allI (by hygs [fAdjB, fKP, fSing, fUPair, fEmpty])
      (allI (by hygs [fAdjB, fKP, fSing, fUPair, fEmpty])
        (.impI (allI (by hygs [fAdjB, fKP, fSing, fUPair, fEmpty]) (.impI ?_))))
    have cs := mp2 (kpm_cases [fKPmB (B + 17) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
      fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)]
      B (B + 17) e (B + 30) (B + 16) (B + 13)
      (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)) NDP.hyp2 NDP.hyp0
    have c1 : NDP ZFAxP [fKPmB (B + 17) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)]
        (.imp (fKPmB e (B + 16) (B + 13) B)
          (.ex (B + 12) (.and (fKPmB (B + 17) (B + 15) (B + 12) B) (Φ.f (B + 12) (B + 13))))) :=
      .impI (NDP.efqE (NDP.notE (mp (kpm_empty _ B e (B + 16) (B + 13) (by odisch) (by odisch)
        (by odisch)) hyp5) NDP.hyp0))
    have c2 : NDP ZFAxP [fKPmB (B + 17) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8), fEmpty e (B + 39)]
        (.imp (fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8))
          (.ex (B + 12) (.and (fKPmB (B + 17) (B + 15) (B + 12) B) (Φ.f (B + 12) (B + 13))))) := by
      refine .impI (NDP.efqE ?_)
      have e16 := mp2 (kp_inj1 kB [fKP (B + 30) (B + 16) (B + 13) (B + 11) (B + 8),
        fKPmB (B + 17) (B + 16) (B + 13) B, fSing (B + 16) (B + 15) (B + 8),
        fAdjB (B + 17) e (B + 30) B, fKP (B + 30) e c (B + 11) (B + 8),
        fEmpty e (B + 39)] (B + 30) (B + 16) e (B + 13) c (B + 11) (B + 8) (by odisch)
        (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
          (by odisch)
        (by odisch) (by odisch)) NDP.hyp0 hyp4
      exact NDP.notE (mp2 (emptyNeSing _ e (B + 16) (B + 15) (B + 39) (B +
        8) (by odisch) (by odisch)
        (by odisch) (by odisch)) hyp5 NDP.hyp2) (NDP.eqSymm e16)
    exact mp3 (by taut) cs c1 c2
  exact NDP.exI_same (NDP.andI (NDP.andI a2 a3) kpm0)

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
