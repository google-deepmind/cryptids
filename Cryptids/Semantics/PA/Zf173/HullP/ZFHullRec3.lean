/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullRec2

/-!
# Hull recursion III: the orbit set (`Cryptids.Semantics.PA.Zf173.HullP.ZFHullRec3`)

From Zermelo naturals `N ∋ e = ∅`, a functional `Φ` and an invariant `P` with `P(c)` preserved
by `Φ`, there is a set `Q ∋ c` closed under `Φ` all of whose members satisfy `P`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- Replacement relation: `n ∈ N ∧ ∃ g, Att(g) ∧ ⟨n, z⟩ ∈ g`. -/
def fRB (N n z e c B : Nat) (Φ : Nat → Nat → FOFormulaP) : FOFormulaP :=
  .and (.mem n N) (.ex (B + 17) (.and (fAttB (B + 17) e c B Φ) (fKPmB (B + 17) n z B)))

namespace H

set_option maxHeartbeats 8000000 in
-- large proof term elaboration
def recMain (kB : BasicSetsKitP) (Γ : List FOFormulaP) (B N e c : Nat) (hN : N < B)
    (he : e < B) (hc : c < B) (hNe : N ≠ e) (hNc : N ≠ c) (hec : e ≠ c)
    (Φ : Sch2 B (B + 40) e c) (P : Sch1 B (B + 40) e c) :
    NDP ZFAxP Γ (.imp (fNatB N e B) (.imp (fEmpty e (B + 39)) (.imp (fFuncB B Φ.f)
      (.imp (P.f c) (.imp (fPresB B Φ.f P.f) (fRecConclB c B Φ.f P.f)))))) := by
  refine ofNil (.impI (.impI (.impI (.impI (.impI ?_)))))
  -- Γm = [Pres, Pc, Func, E, Nat]
  have F : NDP ZFAxP [fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
      (.all B (.ex (B + 32) (.all (B + 35) (.imp (fRB N B (B + 35) e c B Φ.f)
        (.eq (B + 35) (B + 32)))))) := by
    refine allI (by hygs [fPresB, fFuncB, fEmpty, fNatB, fIndB, fSing, Φ.free, Φ.bound, P.free,
      P.bound]) ?_
    refine NDP.byCases (φ := .ex (B + 36) (fRB N B (B + 36) e c B Φ.f)) ?_ ?_
    · refine exE
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.free, Φ.bound]) NDP.hyp0 ?_
      refine exI' (x := B + 32) (y := B + 36)
        (ψ := .all (B + 35) (.imp (fRB N B (B + 35) e c B Φ.f) (.eq (B + 35) (B + 36))))
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) ?_
      refine allI
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)
      -- ctx [R, R36, ∃R36, Γm]
      refine exE
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs) (NDP.andER NDP.hyp0) ?_
      have r36 : NDP ZFAxP [.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 35) B),
          fRB N B (B + 35) e c B Φ.f, fRB N B (B + 36) e c B Φ.f,
          .ex (B + 36) (fRB N B (B + 36) e c B Φ.f),
          fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
          (.ex (B + 18) (.and (fAttB (B + 18) e c B Φ.f) (fKPmB (B + 18) B (B + 36) B))) :=
        exRen (x := B + 17) (y := B + 18)
          (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
          (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Sch2.usesVar_false Φ])
          (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) (NDP.andER NDP.hyp2)
      refine exE
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs) r36 ?_
      -- ctx [p18, p17, R, R36, ∃R36, Pres, Pc, Func, E, Nat]
      have uB :=
        mp (NDP.allE_same_any (mp2 (uniq kB [.and (fAttB (B + 18) e c B Φ.f) (fKPmB (B + 18) B (B +
        36) B), .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 35) B),
        fRB N B (B + 35) e c B Φ.f, fRB N B (B + 36) e c B Φ.f,
        .ex (B + 36) (fRB N B (B + 36) e c B Φ.f), fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f,
        fEmpty e (B + 39), fNatB N e B] B N e c hN he hc hNe hNc hec Φ) hyp9 hyp7))
        (NDP.andEL NDP.hyp2)
      have u2 : NDP ZFAxP [.and (fAttB (B + 18) e c B Φ.f) (fKPmB (B + 18) B (B + 36) B),
          .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 35) B),
          fRB N B (B + 35) e c B Φ.f, fRB N B (B + 36) e c B Φ.f,
          .ex (B + 36) (fRB N B (B + 36) e c B Φ.f),
          fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
          (.imp (fAttB (B + 17) e c B Φ.f) (.imp (fAttB (B + 18) e c B Φ.f)
            (.imp (fKPmB (B + 17) B (B + 35) B) (.imp (fKPmB (B + 18) B (B + 36) B)
              (.eq (B + 35) (B + 36)))))) :=
        allE2' (x1 := B + 25) (y1 := B + 35) (x2 := B + 26) (y2 := B + 36)
          (by
            hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
          (by
            hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
          (by
            hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
          (by
            hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, FOFormulaP.hasBound_subst])
          (by odisch) (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.subst])
          (NDP.allE_same_any (NDP.allE_same_any uB))
      exact mp4 u2 (NDP.andEL NDP.hyp1) (NDP.andEL NDP.hyp0) (NDP.andER NDP.hyp1)
        (NDP.andER NDP.hyp0)
    · refine exI' (x := B + 32) (y := B + 36)
        (ψ := .all (B + 35) (.imp (fRB N B (B + 35) e c B Φ.f) (.eq (B + 35) (B + 36))))
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) ?_
      refine allI
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)
      have e36 : NDP ZFAxP [fRB N B (B + 35) e c B Φ.f,
        FOFormulaP.not (.ex (B + 36) (fRB N B (B + 36) e c B Φ.f)),
          fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
          (.ex (B + 36) (fRB N B (B + 36) e c B Φ.f)) :=
        exI' (x := B + 36) (y := B + 35)
          (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
          (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
          (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) NDP.hyp0
      exact NDP.absurd e36 NDP.hyp1
  have rep := kB.rep [fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
    N (B + 34) B (B + 32) (B + 35) (fRB N B (B + 35) e c B Φ.f) (by odisch) (by odisch) (by odisch)
    (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch) (by odisch)
    (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Sch2.usesVar_false Φ])
    (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Sch2.usesVar_false Φ])
    (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
    (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
  refine exE (by hygs [fPresB, fFuncB, fEmpty, fNatB, fIndB, fSing, Φ.free, Φ.bound, P.free,
      P.bound])
    (by hygs [fRecConclB, Φ.free, Φ.bound, P.free, P.bound]) (mp rep F) ?_
  -- ctx [Qc, Pres, Pc, Func, E, Nat]
  refine NDP.exI_same ?_
  have cQ : NDP ZFAxP [.all (B + 35) (.iff (.mem (B + 35) (B + 34))
        (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
      fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B] (.mem c (B + 34)) := by
    have qc : NDP ZFAxP [.all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.iff (.mem c (B + 34)) (.ex B (.and (.mem B N) (fRB N B c e c B Φ.f)))) :=
      allE' (x := B + 35) (y := c)
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) NDP.hyp0
    have base :=
      mp (attBase kB [.all (B + 35) (.iff (.mem (B + 35) (B +
      34)) (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))), fPresB B Φ.f P.f, P.f c,
      fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B] B e c he hc hec Φ) hyp4
    have eN : NDP ZFAxP [.all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B] (.mem e N) :=
      NDP.andEL hyp5
    have w : NDP ZFAxP [.all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.ex B (.and (.mem B N) (fRB N B c e c B Φ.f))) :=
      exI' (x := B) (y := e) (ψ := .and (.mem e N) (fRB N e c e c B Φ.f))
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst])
        (NDP.andI eN (NDP.andI eN base))
    exact mp (NDP.iffER qc) w
  have clos : NDP ZFAxP [.all (B + 35) (.iff (.mem (B + 35) (B + 34))
        (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
      fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
      (.all (B + 37) (.imp (.mem (B + 37) (B + 34))
        (.all (B + 38) (.imp (Φ.f (B + 37) (B + 38)) (.mem (B + 38) (B + 34)))))) := by
    refine allI (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound])
      (.impI (allI (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty,
        fNatB, fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)))
    -- ctx [ph, inQ, Qc, Pres, Pc, Func, E, Nat]
    have q37 : NDP ZFAxP [Φ.f (B + 37) (B + 38), .mem (B + 37) (B + 34),
        .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.iff (.mem (B + 37) (B + 34)) (.ex B (.and (.mem B N) (fRB N B (B + 37) e c B Φ.f)))) :=
      allE' (x := B + 35) (y := B + 37)
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) NDP.hyp2
    refine exE (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
      fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs) (mp (NDP.iffEL q37) NDP.hyp1) ?_
    refine exE (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
      fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs) (NDP.andER (NDP.andER NDP.hyp0)) ?_
    -- ctx [p17, nR, ph, inQ, Qc, Pres, Pc, Func, E, Nat]
    have sg := singEx kB [.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
      .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), Φ.f (B + 37) (B + 38), .mem (B + 37) (B + 34),
      .all (B + 35) (.iff (.mem (B + 35) (B + 34))
        (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
      fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B] (B + 3) B (B + 8)
      (by odisch) (by odisch) (by odisch)
    refine exE (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
      fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs) sg ?_
    -- ctx [SG, p17, nR, ph, inQ, Qc, Pres, Pc, Func, E, Nat]
    have sN1 : NDP ZFAxP [fSing (B + 3) B (B + 8),
        .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
        .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), Φ.f (B + 37) (B + 38),
        .mem (B + 37) (B + 34), .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.imp (.mem B N) (.all (B + 3) (.imp (fSing (B + 3) B (B + 8)) (.mem (B + 3) N)))) :=
      allE' (x := B + 2) (y := B) (by hygs [fSing]) (by hygs [fSing]) (by hygs [fSing])
        (NDP.andEL (NDP.andER hyp10))
    have sN := mp (NDP.allE_same_any (mp sN1 (NDP.andEL NDP.hyp2))) NDP.hyp0
    have ext := mp5 (attExt kB [fSing (B + 3) B (B + 8),
      .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
      .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), Φ.f (B + 37) (B + 38), .mem (B + 37) (B + 34),
      .all (B + 35) (.iff (.mem (B + 35) (B + 34)) (.ex B (.and (.mem B N) (fRB N B (B +
      35) e c B Φ.f)))), fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39),
      fNatB N e B] B e c he hc hec Φ) hyp9 (NDP.andEL NDP.hyp1) (NDP.andER NDP.hyp1)
      NDP.hyp3 NDP.hyp0
    have ext' : NDP ZFAxP [fSing (B + 3) B (B + 8),
        .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
        .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), Φ.f (B + 37) (B + 38),
        .mem (B + 37) (B + 34), .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.ex (B + 17) (.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) (B + 3) (B + 38) B))) :=
      exRen (x := B + 18) (y := B + 17)
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Sch2.usesVar_false Φ])
        (by hygs [fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) ext
    have q38 : NDP ZFAxP [fSing (B + 3) B (B + 8),
        .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
        .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), Φ.f (B + 37) (B + 38),
        .mem (B + 37) (B + 34), .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.iff (.mem (B + 38) (B + 34)) (.ex B (.and (.mem B N) (fRB N B (B + 38) e c B Φ.f)))) :=
      allE' (x := B + 35) (y := B + 38)
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) hyp5
    have w : NDP ZFAxP [fSing (B + 3) B (B + 8),
        .and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
        .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), Φ.f (B + 37) (B + 38),
        .mem (B + 37) (B + 34), .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.ex B (.and (.mem B N) (fRB N B (B + 38) e c B Φ.f))) :=
      exI' (x := B) (y := B + 3) (ψ := .and (.mem (B + 3) N) (fRB N (B + 3) (B + 38) e c B Φ.f))
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst])
        (NDP.andI sN (NDP.andI sN ext'))
    exact mp (NDP.iffER q38) w
  have invQ : NDP ZFAxP [.all (B + 35) (.iff (.mem (B + 35) (B + 34))
        (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
      fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
      (.all (B + 37) (.imp (.mem (B + 37) (B + 34)) (P.f (B + 37)))) := by
    refine allI (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
        fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (.impI ?_)
    have q37 : NDP ZFAxP [.mem (B + 37) (B + 34),
        .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.iff (.mem (B + 37) (B + 34)) (.ex B (.and (.mem B N) (fRB N B (B + 37) e c B Φ.f)))) :=
      allE' (x := B + 35) (y := B + 37)
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.bound])
        (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fSing, Φ.subst]) NDP.hyp1
    refine exE (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
      fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs [P.free])
      (mp (NDP.iffEL q37) NDP.hyp0) ?_
    refine exE (by hygs [fRB, fAttB, fA2B, fA3B, fKPmB, fKP, fUPair, fPresB, fFuncB, fEmpty, fNatB,
      fIndB, fSing, Φ.free, Φ.bound, P.free, P.bound]) (by hygs [P.free])
      (NDP.andER (NDP.andER NDP.hyp0)) ?_
    -- ctx [p17, nR, inQ, Qc, Pres, Pc, Func, E, Nat]
    have iB :=
      mp (NDP.allE_same_any (mp3 (inv kB [.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B +
      37) B), .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), .mem (B + 37) (B + 34),
      .all (B + 35) (.iff (.mem (B + 35) (B + 34)) (.ex B (.and (.mem B N) (fRB N B (B +
      35) e c B Φ.f)))), fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39),
      fNatB N e B] B N e c hN he hc hNe hNc hec Φ P) hyp8 hyp5
      hyp4)) (NDP.andEL NDP.hyp1)
    have i2 : NDP ZFAxP [.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) B (B + 37) B),
        .and (.mem B N) (fRB N B (B + 37) e c B Φ.f), .mem (B + 37) (B + 34),
        .all (B + 35) (.iff (.mem (B + 35) (B + 34))
          (.ex B (.and (.mem B N) (fRB N B (B + 35) e c B Φ.f)))),
        fPresB B Φ.f P.f, P.f c, fFuncB B Φ.f, fEmpty e (B + 39), fNatB N e B]
        (.imp (fKPmB (B + 17) B (B + 37) B) (P.f (B + 37))) :=
      allE' (x := B + 13) (y := B + 37) (by hygs [fKPmB, fKP, fSing, fUPair, P.bound])
        (by hygs [fKPmB, fKP, fSing, fUPair, P.bound])
          (by hygs [fKPmB, fKP, fSing, fUPair, P.subst])
        (mp (NDP.allE_same_any iB) (NDP.andEL NDP.hyp0))
    exact mp i2 (NDP.andER NDP.hyp0)
  exact NDP.andI cQ (NDP.andI clos invQ)

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
