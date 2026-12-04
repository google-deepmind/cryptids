/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2BisimTrans

/-!
# Aczel bisimulation: unfolding (`Cryptids.Semantics.Zf173.CGB2BisimUnfold`)

If every `S`-member of `x` is bisimilar to some `S`-member of `y` and vice versa, then `x ≈ y`
(collect witness bisimulations with `S`-collection and take their union with `{(x, y)}`).
Constructive (no `Classical.choice` or `sorry`).
-/


@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-- Left witness relation: `∃ v₀ ∈_S y, IsBisim r ∧ (u, v₀) ∈ r`. -/
def uwL (y v₀ u r : Nat) : FOFormula :=
  .ex v₀ (.and (foMemS v₀ y) (.and (foIsBisim r) (foPairIn r u v₀)))

/-- Right witness relation: `∃ u₀ ∈_S x, IsBisim r ∧ (u₀, v) ∈ r`. -/
def uwR (x u₀ v r : Nat) : FOFormula :=
  .ex u₀ (.and (foMemS u₀ x) (.and (foIsBisim r) (foPairIn r u₀ v)))

/-- `∀ z, z ∈_S S ↔ z = a`. -/
def singF (S a z : Nat) : FOFormula := .all z (.iff (foMemS z S) (.eq z a))

/-- `∀ z, z ∈_S P ↔ z = a ∨ z = b`. -/
def pairF (P a b z : Nat) : FOFormula := .all z (.iff (foMemS z P) (.or (.eq z a) (.eq z b)))

/-- Hypotheses of the unfolding principle. -/
def unfH1 (x y u v : Nat) : FOFormula :=
  .all u (.imp (foMemS u x) (.ex v (.and (foMemS v y) (foBisim u v))))

def unfH2 (x y u v : Nat) : FOFormula :=
  .all v (.imp (foMemS v y) (.ex u (.and (foMemS u x) (foBisim u v))))

local macro "hfu" : tactic => `(tactic| simp (disch := omega) [FOFormula.hasFree, natEq_false_of_ne,
  hasFree_foMemS, hasFree_foKPairM, hasFree_foPairIn, hasFree_foBisim, hasFree_foMemQ,
  hasFree_foIsBisim, hasFree_foSingM, hasFree_foEmpty, fwdF, bwdF, foIsBisimV_eq, tcF, wrapF,
  collL, collR, kpDiag, swapF, compF, outF, unionF, uwL, uwR, singF, pairF, unfH1, unfH2])

local macro "hful" : tactic => `(tactic| repeat (first | exact hfNil | refine hfCons (by hfu) ?_))

section Gen

variable {Ax : FOFormula → Prop}

theorem singAt {Γ : List FOFormula} {S a z t : Nat} (hzt : z ≠ t) (hzS : z ≠ S) (hza : z ≠ a)
    (h : ND Ax Γ (singF S a z)) : ND Ax Γ (.iff (foMemS t S) (.eq t a)) :=
  ND.allE_via_eq (x := z) (y := t)
    (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl S)) (ND.eq_congr_iff ND.hyp0 (.eqRefl a))))
    (by hfu) h

theorem pairAt {Γ : List FOFormula} {P a b z t : Nat} (hzt : z ≠ t) (hzP : z ≠ P) (hza : z ≠ a)
    (hzb : z ≠ b) (h : ND Ax Γ (pairF P a b z)) :
    ND Ax Γ (.iff (foMemS t P) (.or (.eq t a) (.eq t b))) :=
  ND.allE_via_eq (x := z) (y := t)
    (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl P))
      (ND.orCongr (ND.eq_congr_iff ND.hyp0 (.eqRefl a)) (ND.eq_congr_iff ND.hyp0 (.eqRefl b)))))
    (by hfu) h

theorem uwL_congr {Γ : List FOFormula} {y v₀ u₁ u₂ r₁ r₂ : Nat}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree v₀ = false)
    (hu : ND CGB2Ax Γ (.eq u₁ u₂)) (hr : ND CGB2Ax Γ (.eq r₁ r₂)) :
    ND CGB2Ax Γ (.iff (uwL y v₀ u₁ r₁) (uwL y v₀ u₂ r₂)) :=
  ND.exCongr_free hΓ (ND.andCongr (ND.iffRefl _) (ND.andCongr
    (.impE (ND.weakenNil (foIsBisim_congr_nil r₁ r₂)) hr) (foPairIn_congr hr hu (.eqRefl v₀))))

theorem uwR_congr {Γ : List FOFormula} {x u₀ v₁ v₂ r₁ r₂ : Nat}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree u₀ = false)
    (hv : ND CGB2Ax Γ (.eq v₁ v₂)) (hr : ND CGB2Ax Γ (.eq r₁ r₂)) :
    ND CGB2Ax Γ (.iff (uwR x u₀ v₁ r₁) (uwR x u₀ v₂ r₂)) :=
  ND.exCongr_free hΓ (ND.andCongr (ND.iffRefl _) (ND.andCongr
    (.impE (ND.weakenNil (foIsBisim_congr_nil r₁ r₂)) hr) (foPairIn_congr hr (.eqRefl u₀) hv)))

theorem uwL_fam (y v₀ K : Nat) (h1 : y < K) (h2 : v₀ < K) : Fam2 (uwL y v₀) K :=
  ⟨fun _ _ _ _ _ _ => by hfu, fun _ _ _ _ _ _ _ _ =>
    .impI (.impI (uwL_congr (by hful) ND.hyp1 ND.hyp0))⟩

theorem uwR_fam (x u₀ K : Nat) (h1 : x < K) (h2 : u₀ < K) : Fam2 (uwR x u₀) K :=
  ⟨fun _ _ _ _ _ _ => by hfu, fun _ _ _ _ _ _ _ _ =>
    .impI (.impI (uwR_congr (by hful) ND.hyp1 ND.hyp0))⟩

end Gen

/-! ## Unfolding

Layout (base `N`): binder names `v₀ = N+1`, `u₀ = N+2`, `K = N+3`, `cu cr = N+4, N+5`, `cv cr2 =
N+6, N+7`,
`sz = N+8`, `pz = N+9`, union binders `R₁: N+10,11`, `R: N+12,13`, `U₁: N+14,15`; set names `C₁ =
N+20`,
`C₂ = N+21`, `p₀ = N+22`, `S = N+23`, `P₁ = N+24`, `U₁ = N+25`, `R₁ = N+26`, `P₂ = N+27`, `R =
N+28`;
internal fresh `N+50`. -/

namespace ND

variable {Ax : FOFormula → Prop}

theorem hyp8 {Γ : List FOFormula} {a b c d e f g h φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: φ :: Γ) φ :=
  weaken1 hyp7

theorem hyp9 {Γ : List FOFormula} {a b c d e f g h i φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: φ :: Γ) φ :=
  weaken1 hyp8

theorem hyp10 {Γ : List FOFormula} {a b c d e f g h i j φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: φ :: Γ) φ :=
  weaken1 hyp9

theorem hyp11 {Γ : List FOFormula} {a b c d e f g h i j l φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: l :: φ :: Γ) φ :=
  weaken1 hyp10

theorem hyp12 {Γ : List FOFormula} {a b c d e f g h i j l m φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: l :: m :: φ :: Γ) φ :=
  weaken1 hyp11

theorem hyp13 {Γ : List FOFormula} {a b c d e f g h i j l m n φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: l :: m :: n :: φ :: Γ) φ :=
  weaken1 hyp12

end ND

/-- Pairs of a member relation of `U₁` are pairs of `R`. -/
theorem unfA {Γ : List FOFormula} {N r a b : Nat}
    (hΓ : ∀ χ ∈ Γ,
      χ.hasFree (N + 50) = false) (hr' : r < N + 50) (ha : a < N + 50) (hb : b < N + 50)
    (hR1 : ND CGB2Ax Γ (unionF (N + 26) (N + 25) (N + 10) (N + 11)))
    (hP2 : ND CGB2Ax Γ (pairF (N + 27) (N + 26) (N + 23) (N + 9)))
    (hR : ND CGB2Ax Γ (unionF (N + 28) (N + 27) (N + 12) (N + 13)))
    (hr : ND CGB2Ax Γ (foMemS r (N + 25)))
    (hp : ND CGB2Ax Γ (foPairIn r a b)) : ND CGB2Ax Γ (foPairIn (N + 28) a b) := by
  refine foPairIn_elim (q := N + 50) hΓ (by hfu) (by omega) (by omega) (by omega) hp ?_
  have hqR1 : ND CGB2Ax ((.and (foKPairM (N + 50) a b) (foMemS (N + 50) r)) :: Γ) (foMemS (N +
    50) (N + 26)) :=
    .impE (ND.iffER (unionAt (t := N + 50) (by omega) (by omega) (by omega) (by omega) (by omega)
      (ND.weaken1 hR1)))
      (ND.exI_any (x := N + 10) (y := r)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foMemS_congr (.eqRefl _) ND.hyp0)))
        (fun h => by subst h; rfl) (fun h => by hfu) (ND.andI (ND.weaken1 hr) (ND.andER ND.hyp0)))
  have hR1P2 : ND CGB2Ax ((.and (foKPairM (N + 50) a b) (foMemS (N + 50) r)) :: Γ) (foMemS (N +
    26) (N + 27)) :=
    .impE (ND.iffER (pairAt (t := N +
      26) (by omega) (by omega) (by omega) (by omega) (ND.weaken1 hP2)))
      (ND.orIL (.eqRefl _))
  exact foPairIn_intro (q := N + 50) (ND.andEL ND.hyp0)
    (.impE (ND.iffER (unionAt (t := N + 50) (by omega) (by omega) (by omega) (by omega) (by omega)
      (ND.weaken1 hR)))
      (ND.exI_via_eq (x := N + 12) (y := N + 26)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foMemS_congr (.eqRefl _) ND.hyp0)))
        (by hfu) (ND.andI hR1P2 hqR1)))

/-- `r ∈_S C_i` ⟹ `r ∈_S U₁`. -/
theorem unfC {Γ : List FOFormula} {N r C : Nat} (hC : C = N + 20 ∨ C = N + 21)
    (hr14 : r < N + 14)
    (hP1 : ND CGB2Ax Γ (pairF (N + 24) (N + 20) (N + 21) (N + 9)))
    (hU1 : ND CGB2Ax Γ (unionF (N + 25) (N + 24) (N + 14) (N + 15)))
    (hm : ND CGB2Ax Γ (foMemS r C)) : ND CGB2Ax Γ (foMemS r (N + 25)) := by
  have hCP : ND CGB2Ax Γ (foMemS C (N + 24)) := by
    refine .impE (ND.iffER (pairAt (t := C) (by omega) (by omega) (by omega) (by omega) hP1)) ?_
    rcases hC with h | h
    · subst h; exact ND.orIL (.eqRefl _)
    · subst h; exact ND.orIR (.eqRefl _)
  exact .impE (ND.iffER (unionAt (t := r) (by omega) (by omega) (by omega) (by omega)
    (by omega) hU1))
    (ND.exI_via_eq (x := N + 14) (y := C)
      (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foMemS_congr (.eqRefl _) ND.hyp0)))
      (by rcases hC with h | h <;> subst h <;> hfu) (ND.andI hCP hm))

/-- Members of `U₁` are bisimulations. -/
theorem unfIB {Γ : List FOFormula} {N x y : Nat}
    (hΓ14 : ∀ χ ∈ Γ, χ.hasFree (N + 14) = false) (hΓ4 : ∀ χ ∈ Γ, χ.hasFree (N + 4) = false)
    (hΓ1 : ∀ χ ∈ Γ, χ.hasFree (N + 1) = false) (hΓ6 : ∀ χ ∈ Γ, χ.hasFree (N + 6) = false)
    (hΓ2 : ∀ χ ∈ Γ, χ.hasFree (N + 2) = false)
    (hx : x < N) (hy : y < N)
    (hC1 : ND CGB2Ax Γ (collR x (N + 20) (N + 4) (N + 5) (uwL y (N + 1))))
    (hC2 : ND CGB2Ax Γ (collR y (N + 21) (N + 6) (N + 7) (uwR x (N + 2))))
    (hP1 : ND CGB2Ax Γ (pairF (N + 24) (N + 20) (N + 21) (N + 9)))
    (hU1 : ND CGB2Ax Γ (unionF (N + 25) (N + 24) (N + 14) (N + 15)))
    (hm : ND CGB2Ax Γ (foMemS (N + 10) (N + 25))) : ND CGB2Ax Γ (foIsBisim (N + 10)) := by
  refine ND.exE_free hΓ14 (by hfu)
    (ND.impE (ND.iffEL (unionAt (t := N +
      10) (by omega) (by omega) (by omega) (by omega) (by omega) hU1)) hm) ?_
  refine ND.orE (.impE (ND.iffEL (pairAt (t := N + 14) (by omega) (by omega) (by omega) (by omega)
    (ND.weaken1 hP1))) (ND.andEL ND.hyp0)) ?_ ?_
  · refine ND.exE_free (hfCons (by hfu) (hfCons (by hfu) hΓ4)) (by hfu)
      (ND.impE (collRAt (t := N +
        10) (.impI (uwL_congr (by hful) (.eqRefl _) ND.hyp0)) (by omega) (by omega)
        (by hfu) (ND.weaken1 (ND.weaken1 hC1)))
        (ND.impE (ND.iffEL (foMemS_congr (.eqRefl (N + 10)) ND.hyp0)) (ND.andER ND.hyp1))) ?_
    refine ND.exE_free (hfCons (by hfu) (hfCons (by hfu) (hfCons (by hfu) hΓ1))) (by hfu)
      (ND.andER ND.hyp0) ?_
    exact ND.andEL (ND.andER ND.hyp0)
  · refine ND.exE_free (hfCons (by hfu) (hfCons (by hfu) hΓ6)) (by hfu)
      (ND.impE (collRAt (t := N +
        10) (.impI (uwR_congr (by hful) (.eqRefl _) ND.hyp0)) (by omega) (by omega)
        (by hfu) (ND.weaken1 (ND.weaken1 hC2)))
        (ND.impE (ND.iffEL (foMemS_congr (.eqRefl (N + 10)) ND.hyp0)) (ND.andER ND.hyp1))) ?_
    refine ND.exE_free (hfCons (by hfu) (hfCons (by hfu) (hfCons (by hfu) hΓ2))) (by hfu)
      (ND.andER ND.hyp0) ?_
    exact ND.andEL (ND.andER ND.hyp0)

/-- Pairs of `R`: either the seed pair `(x, y)` or a pair of some member relation of `U₁`. -/
theorem unfB {Γ : List FOFormula} {N x y a b : Nat}
    (hΓ50 : ∀ χ ∈ Γ, χ.hasFree (N + 50) = false) (hΓ12 : ∀ χ ∈ Γ, χ.hasFree (N + 12) = false)
    (hΓ10 : ∀ χ ∈ Γ, χ.hasFree (N + 10) = false)
    (hx : x < N) (hy : y < N) (ha : a < N + 50) (hb : b < N + 50)
    (ha12 : N + 12 < a) (hb12 : N + 12 < b)
    (hk : ND CGB2Ax Γ (foKPairM (N + 22) x y))
    (hS : ND CGB2Ax Γ (singF (N + 23) (N + 22) (N + 8)))
    (hR1 : ND CGB2Ax Γ (unionF (N + 26) (N + 25) (N + 10) (N + 11)))
    (hP2 : ND CGB2Ax Γ (pairF (N + 27) (N + 26) (N + 23) (N + 9)))
    (hR : ND CGB2Ax Γ (unionF (N + 28) (N + 27) (N + 12) (N + 13)))
    (hp : ND CGB2Ax Γ (foPairIn (N + 28) a b)) :
    ND CGB2Ax Γ (.or (.and (.eq a x) (.eq b y))
      (.ex (N + 10) (.and (foMemS (N + 10) (N + 25)) (foPairIn (N + 10) a b)))) := by
  refine foPairIn_elim (q := N + 50) hΓ50 (by hfu) (by omega) (by omega) (by omega) hp ?_
  refine ND.exE_free (hfCons (by hfu) hΓ12) (by hfu)
    (ND.impE (ND.iffEL (unionAt (t := N + 50) (by omega) (by omega) (by omega) (by omega) (by omega)
      (ND.weaken1 hR))) (ND.andER ND.hyp0)) ?_
  refine ND.orE (.impE (ND.iffEL (pairAt (t := N + 12) (by omega) (by omega) (by omega) (by omega)
    (ND.weaken1 (ND.weaken1 hP2)))) (ND.andEL ND.hyp0)) ?_ ?_
  · have hqR1 :
      ND CGB2Ax ((.eq (N + 12) (N + 26)) :: (.and (foMemS (N + 12) (N + 27)) (foMemS (N + 50) (N +
      12))) ::
        (.and (foKPairM (N + 50) a b) (foMemS (N + 50) (N + 28))) ::
          Γ) (foMemS (N + 50) (N + 26)) :=
      ND.impE (ND.iffEL (foMemS_congr (.eqRefl (N + 50)) ND.hyp0)) (ND.andER ND.hyp1)
    refine ND.exE_free (hfCons (by hfu) (hfCons (by hfu) (hfCons (by hfu) hΓ10))) (by hfu)
      (ND.impE (ND.iffEL (unionAt (t := N +
        50) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.weaken1 (ND.weaken1 (ND.weaken1 hR1))))) hqR1) ?_
    exact ND.orIR (ND.exI_same (ND.andI (ND.andEL ND.hyp0)
      (foPairIn_intro (q := N + 50) (ND.andEL ND.hyp3) (ND.andER ND.hyp0))))
  · have hqS :
      ND CGB2Ax ((.eq (N + 12) (N + 23)) :: (.and (foMemS (N + 12) (N + 27)) (foMemS (N + 50) (N +
      12))) ::
        (.and (foKPairM (N + 50) a b) (foMemS (N + 50) (N + 28))) :: Γ) (.eq (N + 50) (N + 22)) :=
      .impE (ND.iffEL (singAt (t := N + 50) (by omega) (by omega) (by omega)
        (ND.weaken1 (ND.weaken1 (ND.weaken1 hS)))))
        (ND.impE (ND.iffEL (foMemS_congr (.eqRefl (N + 50)) ND.hyp0)) (ND.andER ND.hyp1))
    exact ND.orIL (foKPairM_inj
      (.impE (ND.iffEL (foKPairM_congr hqS (.eqRefl a) (.eqRefl b))) (ND.andEL ND.hyp2))
      (ND.weaken1 (ND.weaken1 (ND.weaken1 hk))))

/-- The seed pair `(x, y)` lies in `R`. -/
theorem unfSeed {Γ : List FOFormula} {N x y : Nat}
    (hk : ND CGB2Ax Γ (foKPairM (N + 22) x y))
    (hS : ND CGB2Ax Γ (singF (N + 23) (N + 22) (N + 8)))
    (hP2 : ND CGB2Ax Γ (pairF (N + 27) (N + 26) (N + 23) (N + 9)))
    (hR : ND CGB2Ax Γ (unionF (N + 28) (N + 27) (N + 12) (N + 13))) :
    ND CGB2Ax Γ (foPairIn (N + 28) x y) :=
  foPairIn_intro (q := N + 22) hk
    (.impE (ND.iffER (unionAt (t := N +
      22) (by omega) (by omega) (by omega) (by omega) (by omega) hR))
      (ND.exI_via_eq (x := N + 12) (y := N + 23)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foMemS_congr (.eqRefl _) ND.hyp0)))
        (by hfu)
        (ND.andI (.impE (ND.iffER (pairAt (t := N +
          23) (by omega) (by omega) (by omega) (by omega) hP2))
            (ND.orIR (.eqRefl _)))
          (.impE (ND.iffER (singAt (t := N +
            22) (by omega) (by omega) (by omega) hS)) (.eqRefl _)))))

theorem bisim_unfold_nil (k : SOpsKit) (x y u v : Nat) (_hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    ND CGB2Ax [] (.imp (unfH1 x y u v) (.imp (unfH2 x y u v) (foBisim x y))) := by
  let N := max (max x y) (max u v) + 1
  refine .impI (.impI ?_)
  -- ctx [H2, H1]
  have hp1 : ND CGB2Ax [unfH2 x y u v, unfH1 x y u v]
      (.all (N + 4) (.imp (foMemS (N + 4) x) (.ex (N + 5) (uwL y (N + 1) (N + 4) (N + 5))))) := by
    refine ND.allI_free (by hful) (.impI ?_)
    have hi : ND CGB2Ax [foMemS (N + 4) x, unfH2 x y u v, unfH1 x y u v]
        (.imp (foMemS (N + 4) x) (.ex v (.and (foMemS v y) (foBisim (N + 4) v)))) :=
      ND.allE_via_eq (x := u) (y := N + 4)
        (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl x))
          (ND.exCongr_free (by hful) (ND.andCongr (ND.iffRefl _) (foBisim_congr ND.hyp0
            (.eqRefl v))))))
        (by hfu) ND.hyp2
    refine ND.exE_free (by hful) (by hfu) (.impE hi ND.hyp0) ?_
    refine foBisim_elim (r := N + 50) (by hful) (by hfu) (by omega) (by omega)
      (ND.andER ND.hyp0) ?_
    exact ND.exI_via_eq (x := N + 5) (y := N + 50) (.impI (uwL_congr (by hful) (.eqRefl _) ND.hyp0))
      (by hfu)
      (ND.exI_via_eq (x := N + 1) (y := v)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _))
          (ND.andCongr (ND.iffRefl _) (foPairIn_congr (.eqRefl _) (.eqRefl _) ND.hyp0)))) (by hfu)
        (ND.andI (ND.andEL ND.hyp1) (ND.andI (ND.andEL ND.hyp0) (ND.andER ND.hyp0))))
  refine ND.exE_free (by hful) (by hfu)
    (ND.impE (k.coll _ (uwL y (N + 1)) (N + 3) (N + 20) x (N + 4) (N + 5)
      (uwL_fam y (N + 1) (N + 3) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) hp1) ?_
  -- ctx [CL1, H2, H1]
  have hp2 : ND CGB2Ax [.and (collL x (N + 20) (N + 4) (N + 5) (uwL y (N + 1)))
        (collR x (N + 20) (N + 4) (N + 5) (uwL y (N + 1))), unfH2 x y u v, unfH1 x y u v]
      (.all (N + 6) (.imp (foMemS (N + 6) y) (.ex (N + 7) (uwR x (N + 2) (N + 6) (N + 7))))) := by
    refine ND.allI_free (by hful) (.impI ?_)
    have hi : ND CGB2Ax [foMemS (N + 6) y, .and (collL x (N + 20) (N + 4) (N + 5) (uwL y (N + 1)))
          (collR x (N + 20) (N + 4) (N + 5) (uwL y (N + 1))), unfH2 x y u v, unfH1 x y u v]
        (.imp (foMemS (N + 6) y) (.ex u (.and (foMemS u x) (foBisim u (N + 6))))) :=
      ND.allE_via_eq (x := v) (y := N + 6)
        (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl y))
          (ND.exCongr_free (by hful) (ND.andCongr (ND.iffRefl _) (foBisim_congr
            (.eqRefl u) ND.hyp0)))))
        (by hfu) ND.hyp2
    refine ND.exE_free (by hful) (by hfu) (.impE hi ND.hyp0) ?_
    refine foBisim_elim (r := N + 50) (by hful) (by hfu) (by omega) (by omega)
      (ND.andER ND.hyp0) ?_
    exact ND.exI_via_eq (x := N + 7) (y := N + 50) (.impI (uwR_congr (by hful) (.eqRefl _) ND.hyp0))
      (by hfu)
      (ND.exI_via_eq (x := N + 2) (y := u)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _))
          (ND.andCongr (ND.iffRefl _) (foPairIn_congr (.eqRefl _) ND.hyp0 (.eqRefl _))))) (by hfu)
        (ND.andI (ND.andEL ND.hyp1) (ND.andI (ND.andEL ND.hyp0) (ND.andER ND.hyp0))))
  refine ND.exE_free (by hful) (by hfu)
    (ND.impE (k.coll _ (uwR x (N + 2)) (N + 3) (N + 21) y (N + 6) (N + 7)
      (uwR_fam x (N + 2) (N + 3) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) hp2) ?_
  clear hp1 hp2 _hxy hux huy hvx hvy huv
  -- ctx [CL2, CL1, H2, H1]
  refine ND.exE_free (by hful) (by hfu)
    (nd_kpair_ex (p := N + 22) (x := x) (y := y) (by omega) (by omega)) ?_
  refine ND.exE_free (by hful) (by hfu)
    (k.sing _ (N + 23) (N + 22) (N + 8) (by omega) (by omega) (by omega)) ?_
  refine ND.exE_free (by hful) (by hfu)
    (k.pair _ (N + 24) (N + 20) (N + 21) (N +
      9) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine ND.exE_free (by hful) (by hfu)
    (k.union _ (N + 25) (N + 24) (N + 14) (N + 15) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) ?_
  refine ND.exE_free (by hful) (by hfu)
    (k.union _ (N + 26) (N + 25) (N + 10) (N + 11) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) ?_
  refine ND.exE_free (by hful) (by hfu)
    (k.pair _ (N + 27) (N + 26) (N + 23) (N +
      9) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine ND.exE_free (by hful) (by hfu)
    (k.union _ (N + 28) (N + 27) (N + 12) (N + 13) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) ?_
  -- F = [UR, P2, UR1, UU1, P1, Sg, kp, CL2, CL1, H2, H1]
  refine foBisim_intro (r := N + 28) ?_ (unfSeed ND.hyp6 ND.hyp5 ND.hyp1 ND.hyp0)
  rw [foIsBisim_eq, foIsBisimV_eq]
  refine ND.allI_free (by hful) (ND.allI_free (by hful) (.impI ?_))
  -- G = [pairIn R a b, F...]
  refine ND.orE (unfB (by hful) (by hful)
    (by hful) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ND.hyp7 ND.hyp6 ND.hyp3 ND.hyp2 ND.hyp1 ND.hyp0) ?_ ?_
  · -- (a, b) = (x, y); ctx [E, G...]
    refine ND.andI ?_ ?_
    · unfold fwdF
      refine ND.allI_free (by hful) (.impI ?_)
      refine ND.exE_free (by hful) (by hfu)
        (ND.impE (collLAt (t := N + 31) (.impI (uwL_congr (by hful) ND.hyp0 (.eqRefl _))) (by omega)
          (by omega) (by hfu) (ND.andEL ND.hyp11))
          (.impE (ND.iffEL (foMemS_congr (.eqRefl _) (ND.andEL ND.hyp1))) ND.hyp0)) ?_
      refine ND.exE_free (by hful) (by hfu) (ND.andER ND.hyp0) ?_
      -- [V0, CR, memS u' a, E, pairIn, UR(5), P2(6), UR1(7), UU1(8), P1(9), ...]
      exact ND.exI_via_eq (x := N + 32) (y := N + 1)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foPairIn_congr (.eqRefl _)
          (.eqRefl _) ND.hyp0)))
        (by hfu)
        (ND.andI (.impE (ND.iffER (foMemS_congr (.eqRefl _) (ND.andER ND.hyp3))) (ND.andEL ND.hyp0))
          (unfA (by hful) (by omega) (by omega) (by omega) ND.hyp7 ND.hyp6 ND.hyp5
            (unfC (Or.inl rfl) (by omega) ND.hyp9 ND.hyp8 (ND.andEL ND.hyp1))
            (ND.andER (ND.andER ND.hyp0))))
    · unfold bwdF
      refine ND.allI_free (by hful) (.impI ?_)
      refine ND.exE_free (by hful) (by hfu)
        (ND.impE (collLAt (t := N + 32) (.impI (uwR_congr (by hful) ND.hyp0 (.eqRefl _))) (by omega)
          (by omega) (by hfu) (ND.andEL ND.hyp10))
          (.impE (ND.iffEL (foMemS_congr (.eqRefl _) (ND.andER ND.hyp1))) ND.hyp0)) ?_
      refine ND.exE_free (by hful) (by hfu) (ND.andER ND.hyp0) ?_
      exact ND.exI_via_eq (x := N + 31) (y := N + 2)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foPairIn_congr (.eqRefl _) ND.hyp0
          (.eqRefl _))))
        (by hfu)
        (ND.andI (.impE (ND.iffER (foMemS_congr (.eqRefl _) (ND.andEL ND.hyp3))) (ND.andEL ND.hyp0))
          (unfA (by hful) (by omega) (by omega) (by omega) ND.hyp7 ND.hyp6 ND.hyp5
            (unfC (Or.inr rfl) (by omega) ND.hyp9 ND.hyp8 (ND.andEL ND.hyp1))
            (ND.andER (ND.andER ND.hyp0))))
  · -- a member relation `w = N+10` of `U₁`; ctx [EXW, G...]
    refine ND.exE_free (by hful) (by hfu) ND.hyp0 ?_
    -- [W, EXW, pairIn, UR(3), P2(4), UR1(5), UU1(6), P1(7), Sg(8), kp(9), CL2(10), CL1(11)]
    refine ND.cut (φ := foIsBisim (N + 10)) (unfIB (N := N) (x := x) (y := y) (by hful)
      (by hful) (by hful) (by hful) (by hful) (by omega) (by omega) (ND.andER ND.hyp11)
        (ND.andER ND.hyp10) ND.hyp7 ND.hyp6
      (ND.andEL ND.hyp0)) ?_
    refine ND.cut (φ := .and (fwdF (N + 10) (N + 29) (N + 30) (N + 13) (N + 14))
        (bwdF (N + 10) (N + 29) (N + 30) (N + 13) (N + 14)))
      (isBisimV_at (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)
        (by omega) (by omega) (by omega) (by omega) ND.hyp0 (ND.andER ND.hyp1)) ?_
    -- [BB, IB, W, EXW, pairIn, UR(5), P2(6), UR1(7), UU1(8), ...]
    refine ND.andI ?_ ?_
    · unfold fwdF
      refine ND.allI_free (by hful) (.impI ?_)
      refine ND.exE_free (by hful) (by hfu)
        (fwdF_at (w := N + 31) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.andEL ND.hyp1) ND.hyp0) ?_
      exact ND.exI_via_eq (x := N + 32) (y := N + 14)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foPairIn_congr (.eqRefl _)
          (.eqRefl _) ND.hyp0)))
        (by hfu)
        (ND.andI (ND.andEL ND.hyp0)
          (unfA (by hful) (by omega) (by omega) (by omega) ND.hyp9 ND.hyp8 ND.hyp7
            (ND.andEL ND.hyp4) (ND.andER ND.hyp0)))
    · unfold bwdF
      refine ND.allI_free (by hful) (.impI ?_)
      refine ND.exE_free (by hful) (by hfu)
        (bwdF_at (w := N + 32) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.andER ND.hyp1) ND.hyp0) ?_
      exact ND.exI_via_eq (x := N + 31) (y := N + 13)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foPairIn_congr (.eqRefl _) ND.hyp0
          (.eqRefl _))))
        (by hfu)
        (ND.andI (ND.andEL ND.hyp0)
          (unfA (by hful) (by omega) (by omega) (by omega) ND.hyp9 ND.hyp8 ND.hyp7
            (ND.andEL ND.hyp4) (ND.andER ND.hyp0)))

end ConjectureMachines.Zf173.Logic
