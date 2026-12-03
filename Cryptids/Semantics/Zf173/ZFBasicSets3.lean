/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFBasicSets2

/-!
# Foundation-Free Basic Set Theory in `ND ZFAx`, Part 3 (`ZFBasicSets3`)

Unordered pairs (via Replacement on `𝒫(𝒫(∅))`), general-position Zermelo Infinity, and the
assembled `basicSetsKit : BasicSetsKit`.
Constructive: `#print axioms basicSetsKit` ⊆ `[propext, Quot.sound]`.
-/

@[expose] public section

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. Infinity -/

/-- `∃ w (a ∈ w ∧ ∀ x (x ∈ w → ∃ s (s ∈ w ∧ ∀ z (z ∈ s ↔ z = x))))`. -/
def infShape (a w x s z : Nat) : FOFormula :=
  .ex w (.and (.mem a w)
    (.all x (.imp (.mem x w) (.ex s (.and (.mem s w) (.all z (.iff (.mem z s) (.eq z x))))))))

theorem infShape_raw : infShape 0 1 0 2 1 = foAxInf := rfl

theorem infShape_alphaFresh {Ax : FOFormula → Prop} (a w x s z F : Nat)
    (haw : a ≠ w) (_hax : a ≠ x) (_has : a ≠ s) (_haz : a ≠ z) (hwx : w ≠ x) (hws : w ≠ s)
    (hwz : w ≠ z) (hxs : x ≠ s) (hxz : x ≠ z) (hsz : s ≠ z)
    (ha : a < F) (hw : w < F) (hx : x < F) (hs : s < F) (hz : z < F) :
    ND Ax [] (.iff (infShape a w x s z) (infShape a F (F + 1) (F + 2) (F + 3))) := by
  -- w ↦ F
  have h1 := exAlphaNil (Ax := Ax) (x := w) (y := F)
    (φ := .and (.mem a w) (.all x (.imp (.mem x w) (.ex s (.and (.mem s w) (.all z (.iff (.mem z s)
      (.eq z x))))))))
    (by simp [FOFormula.hasBound, natEq,
          hwx, hws, hwz])
    (by
      have e1 : F ≠ a := by omega
      have e2 : F ≠ w := by omega
      have e3 : F ≠ x := by omega
      have e4 : F ≠ s := by omega
      have e5 : F ≠ z := by omega
      simp [FOFormula.usesVar, natEq,
        e1, e2, e3, e4, e5])
  have hs1 : (FOFormula.and (.mem a w) (.all x (.imp (.mem x w) (.ex s (.and (.mem s w)
      (.all z (.iff (.mem z s) (.eq z x)))))))).subst w F =
      .and (.mem a F) (.all x (.imp (.mem x F) (.ex s (.and (.mem s F)
        (.all z (.iff (.mem z s) (.eq z x))))))) := by
    simp [FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff, haw,
      Ne.symm hwx, Ne.symm hws, Ne.symm hwz]
  rw [hs1] at h1
  -- x ↦ F+1
  have h2 := ND.alphaRename_nil (Ax := Ax) (x := x) (y := F + 1)
    (φ := .imp (.mem x F) (.ex s (.and (.mem s F) (.all z (.iff (.mem z s) (.eq z x))))))
    (by simp [FOFormula.hasBound, natEq,
          hxs, hxz])
    (by
      have e1 : F + 1 ≠ x := by omega
      have e2 : F + 1 ≠ F := by omega
      have e3 : F + 1 ≠ s := by omega
      have e4 : F + 1 ≠ z := by omega
      simp [FOFormula.usesVar, natEq,
        e1, e3, e4])
  have hs2 : (FOFormula.imp (.mem x F) (.ex s (.and (.mem s F) (.all z (.iff (.mem z s)
      (.eq z x)))))).subst x (F + 1) =
      .imp (.mem (F + 1) F) (.ex s (.and (.mem s F) (.all z (.iff (.mem z s) (.eq z (F + 1)))))) :=
        by
    have e1 : F ≠ x := by omega
    simp [FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff, e1,
      Ne.symm hxs, Ne.symm hxz]
  rw [hs2] at h2
  -- s ↦ F+2
  have h3 := exAlphaNil (Ax := Ax) (x := s) (y := F + 2)
    (φ := .and (.mem s F) (.all z (.iff (.mem z s) (.eq z (F + 1)))))
    (by simp [FOFormula.hasBound, natEq, hsz])
    (by
      have e1 : F + 2 ≠ s := by omega
      have e2 : F + 2 ≠ F := by omega
      have e3 : F + 2 ≠ z := by omega
      have e4 : F + 2 ≠ F + 1 := by omega
      simp [FOFormula.usesVar, natEq, e1, e3])
  have hs3 : (FOFormula.and (.mem s F) (.all z (.iff (.mem z s) (.eq z (F + 1))))).subst s (F + 2) =
      .and (.mem (F + 2) F) (.all z (.iff (.mem z (F + 2)) (.eq z (F + 1)))) := by
    have e1 : F ≠ s := by omega
    have e2 : F + 1 ≠ s := by omega
    simp [FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.iff, e1, e2,
      Ne.symm hsz]
  rw [hs3] at h3
  -- z ↦ F+3
  have h4 := ND.alphaRename_nil (Ax := Ax) (x := z) (y := F + 3)
    (φ := .iff (.mem z (F + 2)) (.eq z (F + 1)))
    (by simp [FOFormula.hasBound])
    (by
      have e1 : F + 3 ≠ z := by omega
      have e2 : F + 3 ≠ F + 2 := by omega
      have e3 : F + 3 ≠ F + 1 := by omega
      simp [FOFormula.usesVar, natEq, e1])
  have hs4 : (FOFormula.iff (.mem z (F + 2)) (.eq z (F + 1))).subst z (F + 3) =
      .iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F + 1)) := by
    have e1 : F + 2 ≠ z := by omega
    have e2 : F + 1 ≠ z := by omega
    simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, e1, e2]
  rw [hs4] at h4
  exact ND.iffTrans h1 (exCongrNil (andCongrG (ND.iffRefl _) (ND.iffTrans h2 (ND.allCongr_nil
    (ND.impCongr (ND.iffRefl _) (ND.iffTrans h3 (exCongrNil (andCongrG (ND.iffRefl _) h4))))))))

theorem infStmt : InfStmt := by
  intro Γ a w x s z haw hax has haz hwx hws hwz hxs hxz hsz
  obtain ⟨F, hF⟩ : ∃ F, F = a + w + x + s + z + 5 := ⟨_, rfl⟩
  have hF0 : F ≠ 0 := by omega
  have hF1 : F ≠ 1 := by omega
  have h0 : ND ZFAx [] foAxInf := ND.ax ZFAx.inf
  -- (i) innermost `∀1` ↦ `F+3`
  have hi : ND ZFAx [] (.iff (.all 1 (.iff (.mem 1 2) (.eq 1 0)))
      (.all (F + 3) (.iff (.mem (F + 3) 2) (.eq (F + 3) 0)))) := by
    have h := ND.alphaRename_nil (Ax := ZFAx) (x := 1) (y := F + 3)
      (φ := .iff (.mem 1 2) (.eq 1 0))
      (by simp [FOFormula.hasBound])
      (by
        have e1 : F + 3 ≠ 1 := by omega
        have e2 : F + 3 ≠ 2 := by omega
        have e3 : F + 3 ≠ 0 := by omega
        simp [hF0, FOFormula.usesVar, natEq, e1, e2])
    have hs : (FOFormula.iff (.mem 1 2) (.eq 1 0)).subst 1 (F + 3) =
        .iff (.mem (F + 3) 2) (.eq (F + 3) 0) := by
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not]
    rwa [hs] at h
  -- (ii) `∃2` ↦ `F+2`
  have hii :
    ND ZFAx [] (.iff (.ex 2 (.and (.mem 2 1) (.all (F + 3) (.iff (.mem (F + 3) 2) (.eq (F +
    3) 0)))))
      (.ex (F + 2) (.and (.mem (F + 2) 1) (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F +
        3) 0)))))) := by
    have h := exAlphaNil (Ax := ZFAx) (x := 2) (y := F + 2)
      (φ := .and (.mem 2 1) (.all (F + 3) (.iff (.mem (F + 3) 2) (.eq (F + 3) 0))))
      (by
        have e1 : (2 : Nat) ≠ F + 3 := by omega
        simp [FOFormula.hasBound, natEq, e1])
      (by
        have e1 : F + 2 ≠ 2 := by omega
        have e2 : F + 2 ≠ 1 := by omega
        have e3 : F + 2 ≠ F + 3 := by omega
        have e4 : F + 2 ≠ 0 := by omega
        simp [hF0, FOFormula.usesVar, natEq, e2])
    have hs :
      (FOFormula.and (.mem 2 1) (.all (F + 3) (.iff (.mem (F + 3) 2) (.eq (F + 3) 0)))).subst 2 (F +
      2) =
        .and (.mem (F + 2) 1) (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) 0))) := by
      have e1 : F + 3 ≠ 2 := by omega
      simp [FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.iff, e1]
    rwa [hs] at h
  -- (iii) `∀0` ↦ `F+1`
  have hiii : ND ZFAx [] (.iff
      (.all 0 (.imp (.mem 0 1) (.ex (F + 2) (.and (.mem (F + 2) 1)
        (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) 0)))))))
      (.all (F + 1) (.imp (.mem (F + 1) 1) (.ex (F + 2) (.and (.mem (F + 2) 1)
        (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F + 1))))))))) := by
    have h := ND.alphaRename_nil (Ax := ZFAx) (x := 0) (y := F + 1)
      (φ := .imp (.mem 0 1) (.ex (F + 2) (.and (.mem (F + 2) 1)
        (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) 0))))))
      (by
        have e1 : (0 : Nat) ≠ F + 2 := by omega
        have e2 : (0 : Nat) ≠ F + 3 := by omega
        simp [FOFormula.hasBound, natEq, e1, e2])
      (by
        have e1 : F + 1 ≠ 0 := by omega
        have e2 : F + 1 ≠ 1 := by omega
        have e3 : F + 1 ≠ F + 2 := by omega
        have e4 : F + 1 ≠ F + 3 := by omega
        simp [hF0, FOFormula.usesVar, natEq])
    have hs : (FOFormula.imp (.mem 0 1) (.ex (F + 2) (.and (.mem (F + 2) 1)
        (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) 0)))))).subst 0 (F + 1) =
        .imp (.mem (F + 1) 1) (.ex (F + 2) (.and (.mem (F + 2) 1)
          (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F + 1)))))) := by
      have e1 : F + 2 ≠ 0 := by omega
      have e2 : F + 3 ≠ 0 := by omega
      simp [hF0, FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff]
    rwa [hs] at h
  -- (iv) `∃1` ↦ `F`
  have hiv : ND ZFAx [] (.iff
      (.ex 1 (.and (.mem 0 1) (.all (F + 1) (.imp (.mem (F + 1) 1) (.ex (F + 2) (.and (.mem (F +
        2) 1)
        (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F + 1))))))))))
      (infShape 0 F (F + 1) (F + 2) (F + 3))) := by
    have h := exAlphaNil (Ax := ZFAx) (x := 1) (y := F)
      (φ := .and (.mem 0 1) (.all (F + 1) (.imp (.mem (F + 1) 1) (.ex (F + 2) (.and (.mem (F + 2) 1)
        (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F + 1)))))))))
      (by
        have e1 : (1 : Nat) ≠ F + 1 := by omega
        have e2 : (1 : Nat) ≠ F + 2 := by omega
        have e3 : (1 : Nat) ≠ F + 3 := by omega
        simp [FOFormula.hasBound, natEq,
          e1, e2, e3])
      (by
        have e1 : F ≠ 0 := by omega
        have e2 : F ≠ 1 := by omega
        have e3 : F ≠ F + 1 := by omega
        have e4 : F ≠ F + 2 := by omega
        have e5 : F ≠ F + 3 := by omega
        simp [hF0, hF1, FOFormula.usesVar, natEq,
          e3, e4, e5])
    have hs : (FOFormula.and (.mem 0 1) (.all (F + 1) (.imp (.mem (F + 1) 1) (.ex (F + 2)
        (.and (.mem (F + 2) 1) (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F +
          1))))))))).subst 1 F =
        .and (.mem 0 F) (.all (F + 1) (.imp (.mem (F + 1) F) (.ex (F + 2) (.and (.mem (F + 2) F)
          (.all (F + 3) (.iff (.mem (F + 3) (F + 2)) (.eq (F + 3) (F + 1)))))))) := by
      have e1 : F + 1 ≠ 1 := by omega
      have e2 : F + 2 ≠ 1 := by omega
      have e3 : F + 3 ≠ 1 := by omega
      simp [hF0, FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff, e2, e3]
    rw [hs] at h
    exact h
  have hraw_iff : ND ZFAx [] (.iff foAxInf (infShape 0 F (F + 1) (F + 2) (F + 3))) :=
    ND.iffTrans
      (exCongrNil (andCongrG (ND.iffRefl _) (ND.iffTrans
        (ND.allCongr_nil (ND.impCongr (ND.iffRefl _)
          (ND.iffTrans (exCongrNil (andCongrG (ND.iffRefl _) hi)) hii))) hiii))) hiv
  have h1 := ndIffMP hraw_iff h0
  have h2 := ndInst (Γ := []) (x := 0) (y := a)
    (by
      have e1 : (0 : Nat) ≠ F := by omega
      have e2 : (0 : Nat) ≠ F + 1 := by omega
      have e3 : (0 : Nat) ≠ F + 2 := by omega
      have e4 : (0 : Nat) ≠ F + 3 := by omega
      simp [infShape, FOFormula.hasBound, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff,
        natEq, e1, e2, e3, e4])
    (by
      have e1 : a ≠ F := by omega
      have e2 : a ≠ F + 1 := by omega
      have e3 : a ≠ F + 2 := by omega
      have e4 : a ≠ F + 3 := by omega
      simp [infShape, FOFormula.hasBound, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff,
        natEq, e1, e2, e3, e4]) h1
  have hs : (infShape 0 F (F + 1) (F + 2) (F + 3)).subst 0 a = infShape a F (F + 1) (F + 2) (F +
    3) := by
    have e1 : F ≠ 0 := by omega
    have e2 : F + 1 ≠ 0 := by omega
    have e3 : F + 2 ≠ 0 := by omega
    have e4 : F + 3 ≠ 0 := by omega
    simp [hF0, infShape, FOFormula.subst, FOFormula.and, FOFormula.not, FOFormula.ex, FOFormula.iff]
  rw [hs] at h2
  exact ND.weakenNil
    (ndIffMPR (infShape_alphaFresh a w x s z F haw hax has haz hwx hws hwz hxs hxz hsz
    (by omega) (by omega) (by omega) (by omega) (by omega)) h2)

/-! ## 2. Unordered Pairs -/

theorem pairStmt : PairStmt := by
  intro Γ p x y z hpx hpy hpz hzx hzy
  obtain ⟨N, hN⟩ : ∃ N, N = p + x + y + z + 1 := ⟨_, rfl⟩
  -- names: e := N, s := N+1, t := N+2, u := N+3, w := N+4, q := N+5, r := N+6
  have hNx : N ≠ x := by omega
  have hNy : N ≠ y := by omega
  have hNz : N ≠ z := by omega
  have hNp : N ≠ p := by omega
  let θ : FOFormula := .ex p (.all z (.iff (.mem z p) (.or (.eq z x) (.eq z y))))
  have hθf : ∀ v, N ≤ v → θ.hasFree v = false := fun v hv => by
    have e1 : v ≠ p := by omega
    have e2 : v ≠ z := by omega
    have e3 : v ≠ x := by omega
    have e4 : v ≠ y := by omega
    simp [θ, FOFormula.hasFree,
      natEq, e1, e2, e3, e4]
  let E : FOFormula := .all (N + 5) (.not (.mem (N + 5) N))
  let Sd : FOFormula := .all (N + 5) (.iff (.mem (N + 5) (N + 1))
    (.all (N + 6) (.imp (.mem (N + 6) (N + 5)) (.mem (N + 6) N))))
  let Td : FOFormula := .all (N + 5) (.iff (.mem (N + 5) (N + 2))
    (.all (N + 6) (.imp (.mem (N + 6) (N + 5)) (.mem (N + 6) (N + 1)))))
  let R : FOFormula := .and (.imp (.eq (N + 3) N) (.eq z x)) (.imp (.not (.eq (N + 3) N)) (.eq z y))
  have hE : ND ZFAx [] (.ex N E) := emptyStmt [] N (N + 5) (by omega)
  refine ND.weakenNil (ND.exE_free (Γ := []) (θ := θ) (fun _ hm => nomatch hm)
    (hθf N (le_refl _)) hE ?_)
  have hS : ND ZFAx [E] (.ex (N + 1) Sd) :=
    powStmt [E] N (N + 1) (N + 5) (N +
      6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free (Γ := [E]) (fun ψ hψ => ?_) (hθf (N + 1) (by omega)) hS ?_
  · cases hψ with
    | head =>
      have e1 : N + 1 ≠ N + 5 := by omega
      have e2 : N + 1 ≠ N := by omega
      simp [E, FOFormula.hasFree, natEq]
    | tail _ ht => cases ht
  have hT : ND ZFAx [Sd, E] (.ex (N + 2) Td) :=
    powStmt [Sd, E] (N + 1) (N + 2) (N + 5) (N + 6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  refine ND.exE_free (Γ := [Sd, E]) (fun ψ hψ => ?_) (hθf (N + 2) (by omega)) hT ?_
  · have e1 : N + 2 ≠ N + 5 := by omega
    have e2 : N + 2 ≠ N := by omega
    have e3 : N + 2 ≠ N + 1 := by omega
    have e4 : N + 2 ≠ N + 6 := by omega
    cases hψ with
    | head => simp [Sd, FOFormula.hasFree, natEq]
    | tail _ ht =>
      cases ht with
      | head => simp [E, FOFormula.hasFree, natEq]
      | tail _ ht2 => cases ht2
  -- context `[Td, Sd, E]`
  have hΓ3 : ∀ v, (v = N + 3 ∨ v = N + 4 ∨ v = z ∨ v = p) → ∀ ψ ∈ [Td, Sd, E],
    ψ.hasFree v = false := by
    intro v hv ψ hψ
    have e1 : v ≠ N := by omega
    have e2 : v ≠ N + 1 := by omega
    have e3 : v ≠ N + 2 := by omega
    have e4 : v ≠ N + 5 := by omega
    have e5 : v ≠ N + 6 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · simp [Td, FOFormula.hasFree, natEq, e2, e3, e4, e5]
    · simp [Sd, FOFormula.hasFree, natEq, e1, e2, e4, e5]
    · simp [E, FOFormula.hasFree, natEq, e1, e4]
  have hRp : R.usesVar p = false := by
    simp [R, FOFormula.usesVar, natEq, show p ≠ N + 3 by omega,
      Ne.symm hNp, hpz, hpx, hpy]
  have hRw : R.usesVar (N + 4) = false := by
    simp [R, FOFormula.usesVar, natEq,
      show N + 4 ≠ z by omega, show N + 4 ≠ x by omega, show N + 4 ≠ y by omega]
  have hrep := repStmt [Td, Sd, E] (N + 2) p (N + 3) (N + 4) z R (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hpz (by omega) (by omega) (by omega) hRp hRw
    (by simp [R, FOFormula.hasBound])
    (by simp [R, FOFormula.hasBound])
  -- antecedent
  have hant : ND ZFAx [Td, Sd, E] (.all (N + 3) (.ex (N + 4) (.all z (.imp R (.eq z (N + 4)))))) :=
    by
    refine ND.allI_free (hΓ3 (N + 3) (Or.inl rfl)) (ND.byCases (φ := .eq (N + 3) N) ?_ ?_)
    · have hb1 : (FOFormula.all z (.imp R (.eq z (N + 4)))).hasBound (N + 4) = false := by
        simp [R, FOFormula.hasBound, natEq, show N + 4 ≠ z by omega]
      have hb2 : (FOFormula.all z (.imp R (.eq z (N + 4)))).hasBound x = false := by
        simp [R, FOFormula.hasBound, natEq, Ne.symm hzx]
      refine ND.exI hb1 hb2 ?_
      have hs : (FOFormula.all z (.imp R (.eq z (N + 4)))).subst (N + 4) x =
        .all z (.imp R (.eq z x)) := by
        simp [R, FOFormula.subst, FOFormula.and, FOFormula.not, show z ≠ N + 4 by omega,
          show N ≠ N + 4 by omega, show x ≠ N + 4 by omega,
          show y ≠ N + 4 by omega]
      rw [hs]
      refine ND.allI_free (fun ψ hψ => ?_) (.impI (.impE (ND.andEL ND.hyp0) ND.hyp1))
      cases hψ with
      | head => simp [FOFormula.hasFree, natEq, show z ≠ N + 3 by omega, Ne.symm hNz]
      | tail _ ht => exact hΓ3 z (Or.inr (Or.inr (Or.inl rfl))) ψ ht
    · have hb1 : (FOFormula.all z (.imp R (.eq z (N + 4)))).hasBound (N + 4) = false := by
        simp [R, FOFormula.hasBound, natEq, show N + 4 ≠ z by omega]
      have hb2 : (FOFormula.all z (.imp R (.eq z (N + 4)))).hasBound y = false := by
        simp [R, FOFormula.hasBound, natEq, Ne.symm hzy]
      refine ND.exI hb1 hb2 ?_
      have hs : (FOFormula.all z (.imp R (.eq z (N + 4)))).subst (N + 4) y =
        .all z (.imp R (.eq z y)) := by
        simp [R, FOFormula.subst, FOFormula.and, FOFormula.not, show z ≠ N + 4 by omega,
          show N ≠ N + 4 by omega, show x ≠ N + 4 by omega,
          show y ≠ N + 4 by omega]
      rw [hs]
      refine ND.allI_free (fun ψ hψ => ?_) (.impI (.impE (ND.andER ND.hyp0) ND.hyp1))
      cases hψ with
      | head => simp [FOFormula.hasFree, natEq, show z ≠ N + 3 by omega, Ne.symm hNz]
      | tail _ ht => exact hΓ3 z (Or.inr (Or.inr (Or.inl rfl))) ψ ht
  have hcon := ND.impE hrep hant
  -- instances of `Td`, `Sd`, `E`
  have hTd : ∀ (Γ' : List FOFormula) (v : Nat), v < N + 5 → Td ∈ Γ' →
      ND ZFAx Γ' (.iff (.mem v (N + 2)) (.all (N + 6) (.imp (.mem (N + 6) v) (.mem (N + 6) (N +
        1))))) := by
    intro Γ' v hv hmem
    have h := ND.allE (Ax := ZFAx) (x := N + 5) (y := v)
      (φ := .iff (.mem (N + 5) (N + 2)) (.all (N + 6) (.imp (.mem (N + 6) (N + 5)) (.mem (N +
        6) (N + 1)))))
      (by simp [FOFormula.hasBound, natEq])
      (by simp [FOFormula.hasBound, natEq, show v ≠ N + 6 by omega])
      (ND.hyp hmem)
    have hs : (FOFormula.iff (.mem (N + 5) (N + 2)) (.all (N + 6) (.imp (.mem (N + 6) (N + 5))
        (.mem (N + 6) (N + 1))))).subst (N + 5) v =
        .iff (.mem v (N + 2)) (.all (N + 6) (.imp (.mem (N + 6) v) (.mem (N + 6) (N + 1)))) := by
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not]
    rwa [hs] at h
  have hSd : ∀ (Γ' : List FOFormula) (v : Nat), v < N + 5 → Sd ∈ Γ' →
      ND ZFAx Γ' (.iff (.mem v (N + 1)) (.all (N + 6) (.imp (.mem (N + 6) v) (.mem (N + 6) N)))) :=
        by
    intro Γ' v hv hmem
    have h := ND.allE (Ax := ZFAx) (x := N + 5) (y := v)
      (φ := .iff (.mem (N + 5) (N + 1)) (.all (N + 6) (.imp (.mem (N + 6) (N + 5)) (.mem (N +
        6) N))))
      (by simp [FOFormula.hasBound, natEq])
      (by simp [FOFormula.hasBound, natEq, show v ≠ N + 6 by omega])
      (ND.hyp hmem)
    have hs : (FOFormula.iff (.mem (N + 5) (N + 1)) (.all (N + 6) (.imp (.mem (N + 6) (N + 5))
        (.mem (N + 6) N)))).subst (N + 5) v =
        .iff (.mem v (N + 1)) (.all (N + 6) (.imp (.mem (N + 6) v) (.mem (N + 6) N))) := by
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not,
        show N ≠ N + 5 by omega]
    rwa [hs] at h
  have hEi : ∀ (Γ' : List FOFormula) (v : Nat), E ∈ Γ' → ND ZFAx Γ' (.not (.mem v N)) := by
    intro Γ' v hmem
    have h := ND.allE (Ax := ZFAx) (x := N + 5) (y := v) (φ := .not (.mem (N + 5) N))
      (by simp [FOFormula.hasBound]) (by simp [FOFormula.hasBound])
      (ND.hyp hmem)
    have hs : (FOFormula.not (.mem (N + 5) N)).subst (N + 5) v = .not (.mem v N) := by
      simp [FOFormula.subst, FOFormula.not, show N ≠ N + 5 by omega]
    rwa [hs] at h
  -- key equivalence
  let H0 : FOFormula := .all z (.iff (.mem z p) (.ex (N + 3) (.and (.mem (N + 3) (N + 2)) R)))
  have hkey : ND ZFAx [H0, Td, Sd, E] (.iff (.ex (N + 3) (.and (.mem (N + 3) (N + 2)) R))
      (.or (.eq z x) (.eq z y))) := by
    refine ND.iffI (.impI ?_) (.impI ?_)
    · refine ND.exE_free (fun ψ hψ => ?_) ?_ ND.hyp0 ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | hψ
        · simp [FOFormula.hasFree, natEq_self]
        · simp [H0, R, FOFormula.hasFree,
            natEq, show N + 3 ≠ z by omega, show N + 3 ≠ p by omega]
        · exact hΓ3 (N + 3) (Or.inl rfl) ψ (by simpa using hψ)
      · simp [FOFormula.hasFree, natEq, show N + 3 ≠ z by omega,
          show N + 3 ≠ x by omega, show N + 3 ≠ y by omega]
      · refine ND.byCases (φ := .eq (N + 3) N) ?_ ?_
        · exact ND.orIL (.impE (ND.andEL (ND.andER ND.hyp1)) ND.hyp0)
        · exact ND.orIR (.impE (ND.andER (ND.andER ND.hyp1)) ND.hyp0)
    · have hb1 : (FOFormula.and (.mem (N + 3) (N + 2)) R).hasBound (N + 3) = false := by
        simp [R, FOFormula.hasBound]
      refine ND.orE ND.hyp0 ?_ ?_
      · -- z = x : witness `N`
        have hb2 : (FOFormula.and (.mem (N + 3) (N + 2)) R).hasBound N = false := by
          simp [R, FOFormula.hasBound]
        refine ND.exI hb1 hb2 ?_
        have hs : (FOFormula.and (.mem (N + 3) (N + 2)) R).subst (N + 3) N =
            .and (.mem N (N +
              2)) (.and (.imp (.eq N N) (.eq z x)) (.imp (.not (.eq N N)) (.eq z y))) := by
          simp [R, FOFormula.subst, FOFormula.and, FOFormula.not,
            show N ≠ N + 3 by omega, show z ≠ N + 3 by omega, show x ≠ N + 3 by omega,
            show y ≠ N + 3 by omega]
        rw [hs]
        refine ND.andI ?_ (ND.andI (.impI ND.hyp1) (.impI (ND.absurd (.eqRefl N) ND.hyp0)))
        refine .impE (ND.iffER (hTd _ N (by omega) (by simp))) ?_
        refine ND.allI_free (fun ψ hψ => ?_) (.impI (ND.absurd ND.hyp0 (hEi _ (N + 6) (by simp))))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [FOFormula.hasFree, natEq, show N + 6 ≠ z by omega, show N + 6 ≠ x by omega]
        · simp [FOFormula.hasFree, natEq, show N + 6 ≠ z by omega,
            show N + 6 ≠ x by omega, show N + 6 ≠ y by omega]
        · simp [H0, R, FOFormula.hasFree,
            natEq, show N + 6 ≠ z by omega, show N + 6 ≠ x by omega, show N + 6 ≠ y by omega,
            show N + 6 ≠ p by omega]
        · simp [Td, FOFormula.hasFree, natEq]
        · simp [Sd, FOFormula.hasFree, natEq]
        · simp [E, FOFormula.hasFree, natEq]
      · -- z = y : witness `N+1`
        have hb2 : (FOFormula.and (.mem (N + 3) (N + 2)) R).hasBound (N + 1) = false := by
          simp [R, FOFormula.hasBound]
        refine ND.exI hb1 hb2 ?_
        have hs : (FOFormula.and (.mem (N + 3) (N + 2)) R).subst (N + 3) (N + 1) =
            .and (.mem (N + 1) (N + 2)) (.and (.imp (.eq (N + 1) N) (.eq z x))
              (.imp (.not (.eq (N + 1) N)) (.eq z y))) := by
          simp [R, FOFormula.subst, FOFormula.and, FOFormula.not,
            show N ≠ N + 3 by omega, show z ≠ N + 3 by omega, show x ≠ N + 3 by omega,
            show y ≠ N + 3 by omega]
        rw [hs]
        have hNs : ND ZFAx [FOFormula.eq (N + 1) N, .eq z y, .or (.eq z x) (.eq z y), H0, Td, Sd, E]
            (.mem N (N + 1)) := by
          refine .impE (ND.iffER (hSd _ N (by omega) (by simp))) ?_
          refine ND.allI_free (fun ψ hψ => ?_) (.impI ND.hyp0)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [FOFormula.hasFree, natEq]
          · simp [FOFormula.hasFree, natEq, show N + 6 ≠ z by omega, show N + 6 ≠ y by omega]
          · simp [FOFormula.hasFree, natEq, show N + 6 ≠ z by omega,
              show N + 6 ≠ x by omega, show N + 6 ≠ y by omega]
          · simp [H0, R, FOFormula.hasFree,
              natEq, show N + 6 ≠ z by omega, show N + 6 ≠ x by omega, show N + 6 ≠ y by omega,
              show N + 6 ≠ p by omega]
          · simp [Td, FOFormula.hasFree, natEq]
          · simp [Sd, FOFormula.hasFree, natEq]
          · simp [E, FOFormula.hasFree, natEq]
        refine ND.andI ?_ (ND.andI (.impI (ND.absurd (ND.eqMemRE ND.hyp0 hNs) (hEi _ N (by simp))))
          (.impI ND.hyp1))
        refine .impE (ND.iffER (hTd _ (N + 1) (by omega) (by simp))) ?_
        refine ND.allI_free (fun ψ hψ => ?_) (.impI ND.hyp0)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [FOFormula.hasFree, natEq, show N + 6 ≠ z by omega, show N + 6 ≠ y by omega]
        · simp [FOFormula.hasFree, natEq, show N + 6 ≠ z by omega,
            show N + 6 ≠ x by omega, show N + 6 ≠ y by omega]
        · simp [H0, R, FOFormula.hasFree,
            natEq, show N + 6 ≠ z by omega, show N + 6 ≠ x by omega, show N + 6 ≠ y by omega,
            show N + 6 ≠ p by omega]
        · simp [Td, FOFormula.hasFree, natEq]
        · simp [Sd, FOFormula.hasFree, natEq]
        · simp [E, FOFormula.hasFree, natEq]
  -- conclude with existential monotonicity on `p`
  refine exMonoG (hΓ3 p (Or.inr (Or.inr (Or.inr rfl)))) ?_ hcon
  refine ND.allI_free (hΓ3 p (Or.inr (Or.inr (Or.inr rfl)))) (.impI ?_)
  refine ND.allI_free (fun ψ hψ => ?_) (ND.iffTrans (ND.allE_same_any ND.hyp0) hkey)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | hψ
  · simp [FOFormula.hasFree, natEq_self]
  · exact hΓ3 z (Or.inr (Or.inr (Or.inl rfl))) ψ (by simpa using hψ)

/-! ## 3. The assembled kit -/

theorem basicSetsKit : BasicSetsKit :=
  ⟨extStmt, sepStmt, repStmt, powStmt, unionStmt, emptyStmt, pairStmt, infStmt⟩

end ConjectureMachines.Semantics.Zf173
