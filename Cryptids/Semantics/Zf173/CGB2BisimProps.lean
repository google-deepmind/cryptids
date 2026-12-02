/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2Bisim

/-!
# Aczel bisimulation: reflexivity, symmetry, forth/back (`Cryptids.Semantics.Zf173.CGB2BisimProps`)

All proofs in `ND CGB2Ax` from the `SOpsKit` black boxes. Constructive (no `Classical.choice` or
`sorry`).
-/


@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 0. Formula abbreviations -/

/-- `x ∈ T ∧ ∀ y z, y ∈ T → z ∈_S y → z ∈ T`. -/
def tcF (x T y z : Nat) : FOFormula :=
  .and (.mem x T) (.all y (.all z (.imp (.mem y T) (.imp (foMemS z y) (.mem z T)))))

/-- `∀ z, z ∈_S W ↔ z ∈ T`. -/
def wrapF (W T z : Nat) : FOFormula := .all z (.iff (foMemS z W) (.mem z T))

/-- Left clause of a collection output. -/
def collL (A B u y : Nat) (θ : Nat → Nat → FOFormula) : FOFormula :=
  .all u (.imp (foMemS u A) (.ex y (.and (foMemS y B) (θ u y))))

/-- Right clause of a collection output. -/
def collR (A B u y : Nat) (θ : Nat → Nat → FOFormula) : FOFormula :=
  .all y (.imp (foMemS y B) (.ex u (.and (foMemS u A) (θ u y))))

/-- Diagonal Kuratowski pair `b = (a, a)`. -/
def kpDiag (a b : Nat) : FOFormula := foKPairM b a a

/-- Pair-swap relation used for symmetry. -/
def swapF (a₀ b₀ p q : Nat) : FOFormula :=
  .or (.ex a₀ (.ex b₀ (.and (foKPairM p a₀ b₀) (foKPairM q b₀ a₀))))
    (.and (.not (.ex a₀ (.ex b₀ (foKPairM p a₀ b₀)))) (.eq q p))

/-- simp-based `hasFree` evaluator (side conditions discharged by `omega`). -/
local macro "hfs" : tactic => `(tactic| simp (disch := omega) [FOFormula.hasFree, natEq_false_of_ne,
  hasFree_foMemS, hasFree_foKPairM, hasFree_foPairIn, hasFree_foBisim, hasFree_foMemQ,
  hasFree_foIsBisim, hasFree_foSingM, hasFree_foEmpty, fwdF, bwdF, foIsBisimV_eq, tcF, wrapF,
  collL, collR, kpDiag, swapF])

/-- Context freshness: peel `hfCons` / `hfNil` with `hfs`. -/
local macro "hfl" : tactic => `(tactic| repeat (first | exact hfNil | refine hfCons (by hfs) ?_))

section Inst

variable {Ax : FOFormula → Prop}

theorem wrapAt {Γ : List FOFormula} {W T z t : Nat} (hzt : z ≠ t) (hzW : z ≠ W) (hzT : z ≠ T)
    (h : ND Ax Γ (wrapF W T z)) : ND Ax Γ (.iff (foMemS t W) (.mem t T)) :=
  ND.allE_via_eq (x := z) (y := t)
    (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl W)) (ND.mem_congr_iff ND.hyp0 (.eqRefl T))))
    (by hfs) h

theorem tcAt {Γ : List FOFormula} {x T y z s t : Nat}
    (hyz : y ≠ z) (hys : y ≠ s) (hyT : y ≠ T) (hzs : z ≠ s) (hzT : z ≠ T) (hzt : z ≠ t)
    (h : ND Ax Γ (tcF x T y z)) : ND Ax Γ (.imp (.mem s T) (.imp (foMemS t s) (.mem t T))) := by
  have h0 : ND Ax Γ (.all y (.all z (.imp (.mem y T) (.imp (foMemS z y) (.mem z T))))) := ND.andER h
  have h1 : ND Ax Γ (.all z (.imp (.mem s T) (.imp (foMemS z s) (.mem z T)))) :=
    ND.allE_via_eq (x := y) (y := s)
      (.impI (ND.allCongr_free (hfCons (by hfs) hfNil)
        (ND.impCongr (ND.mem_congr_iff ND.hyp0 (.eqRefl T))
          (ND.impCongr (foMemS_congr (.eqRefl z) ND.hyp0) (ND.iffRefl _)))))
      (by hfs) h0
  exact ND.allE_via_eq (x := z) (y := t)
    (.impI (ND.impCongr (ND.iffRefl _)
      (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl s)) (ND.mem_congr_iff ND.hyp0 (.eqRefl T)))))
    (by hfs) h1

theorem collLAt {Γ : List FOFormula} {A B u y t : Nat} {θ : Nat → Nat → FOFormula}
    (hθ : ND Ax [] (.imp (.eq u t) (.iff (θ u y) (θ t y))))
    (hyu : y ≠ u) (hyt : y ≠ t)
    (hψ : (FOFormula.imp (foMemS t A) (.ex y (.and (foMemS y B) (θ t y)))).hasFree u = false)
    (h : ND Ax Γ (collL A B u y θ)) :
    ND Ax Γ (.imp (foMemS t A) (.ex y (.and (foMemS y B) (θ t y)))) :=
  ND.allE_via_eq (x := u) (y := t)
    (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl A))
      (ND.exCongr_free (hfCons (by hfs) hfNil)
        (ND.andCongr (ND.iffRefl _) (.impE (ND.weakenNil hθ) ND.hyp0)))))
    hψ h

theorem collRAt {Γ : List FOFormula} {A B u y t : Nat} {θ : Nat → Nat → FOFormula}
    (hθ : ND Ax [] (.imp (.eq y t) (.iff (θ u y) (θ u t))))
    (huy : u ≠ y) (hut : u ≠ t)
    (hψ : (FOFormula.imp (foMemS t B) (.ex u (.and (foMemS u A) (θ u t)))).hasFree y = false)
    (h : ND Ax Γ (collR A B u y θ)) :
    ND Ax Γ (.imp (foMemS t B) (.ex u (.and (foMemS u A) (θ u t)))) :=
  ND.allE_via_eq (x := y) (y := t)
    (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl B))
      (ND.exCongr_free (hfCons (by hfs) hfNil)
        (ND.andCongr (ND.iffRefl _) (.impE (ND.weakenNil hθ) ND.hyp0)))))
    hψ h

end Inst

/-! ## 1. Reflexivity -/

theorem kpDiag_fam (K : Nat) : Fam2 kpDiag K :=
  ⟨fun _ _ _ _ _ _ => by hfs, fun _ _ _ _ _ _ _ _ =>
    .impI (.impI (foKPairM_congr ND.hyp0 ND.hyp1 ND.hyp1))⟩

theorem bisim_refl_nil (k : SOpsKit) (x : Nat) : ND CGB2Ax [] (foBisim x x) := by
  let N := x + 1
  let T := N
  let ty := N + 1
  let tz := N + 2
  let W := N + 3
  let wz := N + 4
  let K := N + 5
  let R := N + 6
  let cu := N + 11
  let cy := N + 12
  let q := N + 13
  have htc : ND CGB2Ax [] (.ex T (tcF x T ty tz)) :=
    k.tc [] T x ty tz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ND.exE_free hfNil (by hfs) htc ?_
  have hwr : ND CGB2Ax [tcF x T ty tz] (.ex W (wrapF W T wz)) :=
    k.wrap _ W T wz (by omega) (by omega) (by omega)
  refine ND.exE_free (by hfl) (by hfs) hwr ?_
  have hprem : ND CGB2Ax [wrapF W T wz, tcF x T ty tz]
      (.all cu (.imp (foMemS cu W) (.ex cy (kpDiag cu cy)))) :=
    ND.allI_free (by hfl) (.impI (nd_kpair_ex (p := cy) (x := cu) (y := cu) (by omega) (by omega)))
  have hcoll : ND CGB2Ax [wrapF W T wz, tcF x T ty tz]
      (.ex R (.and (collL W R cu cy kpDiag) (collR W R cu cy kpDiag))) :=
    .impE (k.coll _ kpDiag K R W cu cy (kpDiag_fam K) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) hprem
  refine ND.exE_free (by hfl) (by hfs) hcoll ?_
  -- C3 = [CL, wrap, tc]
  have hθL : ∀ t, ND CGB2Ax [] (.imp (.eq cu t) (.iff (kpDiag cu cy) (kpDiag t cy))) := fun _ =>
    .impI (foKPairM_congr (.eqRefl cy) ND.hyp0 ND.hyp0)
  have hθR : ∀ t, ND CGB2Ax [] (.imp (.eq cy t) (.iff (kpDiag cu cy) (kpDiag cu t))) := fun _ =>
    .impI (foKPairM_congr ND.hyp0 (.eqRefl cu) (.eqRefl cu))
  -- pair (x, x)
  have hpxx : ND CGB2Ax [.and (collL W R cu cy kpDiag) (collR W R cu cy kpDiag), wrapF W T wz,
      tcF x T ty tz] (foPairIn R x x) := by
    have hxW : ND CGB2Ax [.and (collL W R cu cy kpDiag) (collR W R cu cy kpDiag), wrapF W T wz,
        tcF x T ty tz] (foMemS x W) :=
      .impE (ND.iffER (wrapAt (by omega) (by omega) (by omega) ND.hyp1)) (ND.andEL ND.hyp2)
    have hex :=
      ND.impE (collLAt (t := x) (hθL x) (by omega) (by omega) (by hfs) (ND.andEL ND.hyp0)) hxW
    exact ND.exE_free (by hfl) (by hfs) hex (foPairIn_intro (q := cy) (ND.andER ND.hyp0)
      (ND.andEL ND.hyp0))
  -- `R` is a bisimulation
  have hIB : ND CGB2Ax [.and (collL W R cu cy kpDiag) (collR W R cu cy kpDiag), wrapF W T wz,
      tcF x T ty tz] (foIsBisim R) := by
    rw [foIsBisim_eq, foIsBisimV_eq]
    refine ND.allI_free (by hfl) (ND.allI_free (by hfl) (.impI ?_))
    refine foPairIn_elim (q := q) (by hfl) (by hfs) (by omega) (by omega) (by omega) ND.hyp0 ?_
    refine ND.exE_free (by hfl) (by hfs)
      (ND.impE (collRAt (t := q) (hθR q) (by omega) (by omega) (by hfs) (ND.andER ND.hyp2))
        (ND.andER ND.hyp0)) ?_
    -- C6 = [cu-hyp, q-hyp, pairIn, CL, wrap, tc]
    have hinj : ND CGB2Ax [.and (foMemS cu W) (kpDiag cu q),
      .and (foKPairM q (R + 1) (R + 2)) (foMemS q R),
        foPairIn R (R + 1) (R + 2), .and (collL W R cu cy kpDiag) (collR W R cu cy kpDiag),
          wrapF W T wz,
        tcF x T ty tz] (.and (.eq (R + 1) cu) (.eq (R + 2) cu)) :=
      foKPairM_inj (ND.andEL ND.hyp1) (ND.andER ND.hyp0)
    have hcuT : ND CGB2Ax [.and (foMemS cu W) (kpDiag cu q),
      .and (foKPairM q (R + 1) (R + 2)) (foMemS q R),
        foPairIn R (R + 1) (R + 2), .and (collL W R cu cy kpDiag) (collR W R cu cy kpDiag),
          wrapF W T wz,
        tcF x T ty tz] (.mem cu T) :=
      .impE (ND.iffEL (wrapAt (by omega) (by omega) (by omega) ND.hyp4)) (ND.andEL ND.hyp0)
    refine ND.andI ?_ ?_
    · unfold fwdF
      refine ND.allI_free (by hfl) (.impI ?_)
      have hu_cu :=
        ND.impE (ND.iffEL (foMemS_congr (.eqRefl (R + 3)) (ND.andEL (ND.weaken1 hinj)))) ND.hyp0
      have huT :=
        ND.impE (ND.impE (tcAt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.hyp6)) (ND.weaken1 hcuT)) hu_cu
      have huW :=
        ND.impE (ND.iffER (wrapAt (t := R + 3) (by omega) (by omega) (by omega) ND.hyp5)) huT
      have hexu := ND.impE (collLAt (t := R + 3) (hθL (R + 3)) (by omega) (by omega) (by hfs)
        (ND.andEL ND.hyp4)) huW
      have hpuu := ND.exE_free (by hfl) (by hfs) hexu
        (foPairIn_intro (q := cy) (ND.andER ND.hyp0) (ND.andEL ND.hyp0))
      exact ND.exI_via_eq (x := R + 4) (y := R + 3)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl (R + 2)))
          (foPairIn_congr (.eqRefl R) (.eqRefl (R + 3)) ND.hyp0))) (by hfs)
        (ND.andI (.impE (ND.iffER (foMemS_congr (.eqRefl (R +
          3)) (ND.andER (ND.weaken1 hinj)))) hu_cu) hpuu)
    · unfold bwdF
      refine ND.allI_free (by hfl) (.impI ?_)
      have hv_cu :=
        ND.impE (ND.iffEL (foMemS_congr (.eqRefl (R + 4)) (ND.andER (ND.weaken1 hinj)))) ND.hyp0
      have hvT :=
        ND.impE (ND.impE (tcAt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.hyp6)) (ND.weaken1 hcuT)) hv_cu
      have hvW :=
        ND.impE (ND.iffER (wrapAt (t := R + 4) (by omega) (by omega) (by omega) ND.hyp5)) hvT
      have hexv := ND.impE (collLAt (t := R + 4) (hθL (R + 4)) (by omega) (by omega) (by hfs)
        (ND.andEL ND.hyp4)) hvW
      have hpvv := ND.exE_free (by hfl) (by hfs) hexv
        (foPairIn_intro (q := cy) (ND.andER ND.hyp0) (ND.andEL ND.hyp0))
      exact ND.exI_via_eq (x := R + 3) (y := R + 4)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl (R + 1)))
          (foPairIn_congr (.eqRefl R) ND.hyp0 (.eqRefl (R + 4))))) (by hfs)
        (ND.andI (.impE (ND.iffER (foMemS_congr (.eqRefl (R +
          4)) (ND.andEL (ND.weaken1 hinj)))) hv_cu) hpvv)
  exact foBisim_intro hIB hpxx

/-! ## 2. Forth / back -/

theorem bisim_fwd_nil (x y u v : Nat) (_hvx : v ≠ x) (hvy : v ≠ y) (hvu : v ≠ u) :
    ND CGB2Ax [] (.imp (foBisim x y) (.imp (foMemS u x)
      (.ex v (.and (foMemS v y) (foBisim u v))))) := by
  let r := max (max x y) (max u v) + 1
  refine .impI (.impI ?_)
  refine foBisim_elim (r := r) (by hfl) (by hfs) (by omega) (by omega) ND.hyp1 ?_
  have hB : ND CGB2Ax [.and (foIsBisim r) (foPairIn r x y), foMemS u x, foBisim x y]
      (.and (fwdF r x y (r + 3) (r + 4)) (bwdF r x y (r + 3) (r + 4))) :=
    isBisimV_at (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (ND.andEL ND.hyp0) (ND.andER ND.hyp0)
  refine ND.exE_free (by hfl) (by hfs)
    (fwdF_at (w := u) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (ND.andEL hB) ND.hyp1) ?_
  exact ND.exI_via_eq (x := v) (y := r + 4)
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl y)) (foBisim_congr (.eqRefl u) ND.hyp0)))
    (by hfs)
    (ND.andI (ND.andEL ND.hyp0) (foBisim_intro (ND.andEL ND.hyp1) (ND.andER ND.hyp0)))

theorem bisim_bwd_nil (x y u v : Nat) (hux : u ≠ x) (_huy : u ≠ y) (huv : u ≠ v) :
    ND CGB2Ax [] (.imp (foBisim x y) (.imp (foMemS v y)
      (.ex u (.and (foMemS u x) (foBisim u v))))) := by
  let r := max (max x y) (max u v) + 1
  refine .impI (.impI ?_)
  refine foBisim_elim (r := r) (by hfl) (by hfs) (by omega) (by omega) ND.hyp1 ?_
  have hB : ND CGB2Ax [.and (foIsBisim r) (foPairIn r x y), foMemS v y, foBisim x y]
      (.and (fwdF r x y (r + 3) (r + 4)) (bwdF r x y (r + 3) (r + 4))) :=
    isBisimV_at (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (ND.andEL ND.hyp0) (ND.andER ND.hyp0)
  refine ND.exE_free (by hfl) (by hfs)
    (bwdF_at (w := v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (ND.andER hB) ND.hyp1) ?_
  exact ND.exI_via_eq (x := u) (y := r + 3)
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl x)) (foBisim_congr ND.hyp0 (.eqRefl v))))
    (by hfs)
    (ND.andI (ND.andEL ND.hyp0) (foBisim_intro (ND.andEL ND.hyp1) (ND.andER ND.hyp0)))

/-! ## 3. Symmetry -/

theorem swapF_congr {Ax : FOFormula → Prop} {Γ : List FOFormula} {a₀ b₀ p₁ p₂ q₁ q₂ : Nat}
    (hΓa : ∀ χ ∈ Γ, χ.hasFree a₀ = false) (hΓb : ∀ χ ∈ Γ, χ.hasFree b₀ = false)
    (hp : ND Ax Γ (.eq p₁ p₂)) (hq : ND Ax Γ (.eq q₁ q₂)) :
    ND Ax Γ (.iff (swapF a₀ b₀ p₁ q₁) (swapF a₀ b₀ p₂ q₂)) :=
  ND.orCongr
    (ND.exCongr_free hΓa (ND.exCongr_free hΓb (ND.andCongr
      (foKPairM_congr hp (.eqRefl a₀) (.eqRefl b₀)) (foKPairM_congr hq (.eqRefl b₀) (.eqRefl a₀)))))
    (ND.andCongr (ND.notCongr (ND.exCongr_free hΓa (ND.exCongr_free hΓb
      (foKPairM_congr hp (.eqRefl a₀) (.eqRefl b₀))))) (ND.eq_congr_iff hq hp))

theorem swapF_fam (a₀ b₀ K : Nat) (ha : a₀ < K) (hb : b₀ < K) : Fam2 (swapF a₀ b₀) K :=
  ⟨fun _ _ _ _ _ _ => by hfs, fun _ _ _ _ _ _ _ _ =>
    .impI (.impI (swapF_congr (by hfl) (by hfl) ND.hyp1 ND.hyp0))⟩

/-- Layout for symmetry: `r = N`, `a₀ b₀ = N+5, N+6`, `r' = N+8`, `cp cq = N+20, N+21`. -/
def sGen (N v : Nat) : Prop := v < N + 5 ∨ (N + 8 < v ∧ v < N + 20)

/-- `(a, b) ∈ r'` ⟹ `(b, a) ∈ r` for the swapped relation `r'`. -/
theorem symmKey1 {Γ : List FOFormula} {N a b : Nat}
    (hΓa0 : ∀ χ ∈ Γ, χ.hasFree (N + 5) = false) (hΓb0 : ∀ χ ∈ Γ, χ.hasFree (N + 6) = false)
    (hΓcp : ∀ χ ∈ Γ, χ.hasFree (N + 20) = false)
    (ha : sGen N a) (hb : sGen N b)
    (hCR : ND CGB2Ax Γ (collR N (N + 8) (N + 20) (N + 21) (swapF (N + 5) (N + 6))))
    (hp : ND CGB2Ax Γ (foPairIn (N + 8) a b)) : ND CGB2Ax Γ (foPairIn N b a) := by
  unfold sGen at ha hb
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ : ∃ q, N + 21 < q ∧ a < q ∧ b < q ∧ FOFormula.freshVarList Γ ≤ q :=
    ⟨max (max (N + 21) (max a b)) (FOFormula.freshVarList Γ) + 1, by omega, by omega, by omega, by
      omega⟩
  have hqΓ : ∀ χ ∈ Γ, χ.hasFree q = false := hfΓ hq4
  clear hq4
  refine foPairIn_elim (q := q) hqΓ (by hfs) (by omega) (by omega) (by omega) hp ?_
  refine ND.exE_free (hfCons (by hfs) hΓcp) (by hfs)
    (ND.impE (collRAt (t := q)
      (.impI (swapF_congr (hfCons (by hfs) hfNil) (hfCons (by hfs) hfNil) (.eqRefl (N +
        20)) ND.hyp0))
      (by omega) (by omega) (by hfs) (ND.weaken1 hCR)) (ND.andER ND.hyp0)) ?_
  refine ND.orE (ND.andER ND.hyp0) ?_ ?_
  · refine ND.exE_free (hfCons (by hfs) (hfCons (by hfs) (hfCons (by hfs) hΓa0)))
      (by hfs) ND.hyp0 ?_
    refine ND.exE_free (hfCons (by hfs) (hfCons (by hfs) (hfCons (by hfs) (hfCons (by hfs) hΓb0))))
      (by hfs) ND.hyp0 ?_
    exact foPairIn_intro (q := N + 20)
      (.impE (ND.iffEL (foKPairM_congr (.eqRefl (N + 20))
        (ND.eqSymm (ND.andER (foKPairM_inj (ND.andEL ND.hyp4) (ND.andER ND.hyp0))))
        (ND.eqSymm (ND.andEL (foKPairM_inj (ND.andEL ND.hyp4) (ND.andER ND.hyp0))))))
        (ND.andEL ND.hyp0))
      (ND.andEL ND.hyp3)
  · refine ND.efqE (ND.notE (ND.andEL ND.hyp0) ?_)
    exact ND.exI_via_eq (x := N + 5) (y := a)
      (.impI (ND.exCongr_free (hfCons (by hfs) hfNil) (foKPairM_congr (.eqRefl (N +
        20)) ND.hyp0 (.eqRefl (N + 6)))))
      (by hfs)
      (ND.exI_via_eq (x := N + 6) (y := b) (.impI (foKPairM_congr (.eqRefl (N +
        20)) (.eqRefl a) ND.hyp0))
        (by hfs) (.impE (ND.iffEL (foKPairM_congr (ND.andER ND.hyp0) (.eqRefl a) (.eqRefl b)))
          (ND.andEL ND.hyp2)))

/-- `(a, b) ∈ r` ⟹ `(b, a) ∈ r'` for the swapped relation `r'`. -/
theorem symmKey2 {Γ : List FOFormula} {N a b : Nat}
    (hΓa0 : ∀ χ ∈ Γ, χ.hasFree (N + 5) = false) (hΓb0 : ∀ χ ∈ Γ, χ.hasFree (N + 6) = false)
    (hΓcq : ∀ χ ∈ Γ, χ.hasFree (N + 21) = false)
    (ha : sGen N a) (hb : sGen N b)
    (hCL : ND CGB2Ax Γ (collL N (N + 8) (N + 20) (N + 21) (swapF (N + 5) (N + 6))))
    (hp : ND CGB2Ax Γ (foPairIn N a b)) : ND CGB2Ax Γ (foPairIn (N + 8) b a) := by
  unfold sGen at ha hb
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ : ∃ q, N + 21 < q ∧ a < q ∧ b < q ∧ FOFormula.freshVarList Γ ≤ q :=
    ⟨max (max (N + 21) (max a b)) (FOFormula.freshVarList Γ) + 1, by omega, by omega, by omega, by
      omega⟩
  have hqΓ : ∀ χ ∈ Γ, χ.hasFree q = false := hfΓ hq4
  clear hq4
  refine foPairIn_elim (q := q) hqΓ (by hfs) (by omega) (by omega) (by omega) hp ?_
  refine ND.exE_free (hfCons (by hfs) hΓcq) (by hfs)
    (ND.impE (collLAt (t := q)
      (.impI (swapF_congr (hfCons (by hfs) hfNil) (hfCons (by hfs) hfNil) ND.hyp0 (.eqRefl (N +
        21))))
      (by omega) (by omega) (by hfs) (ND.weaken1 hCL)) (ND.andER ND.hyp0)) ?_
  refine ND.orE (ND.andER ND.hyp0) ?_ ?_
  · refine ND.exE_free (hfCons (by hfs) (hfCons (by hfs) (hfCons (by hfs) hΓa0)))
      (by hfs) ND.hyp0 ?_
    refine ND.exE_free (hfCons (by hfs) (hfCons (by hfs) (hfCons (by hfs) (hfCons (by hfs) hΓb0))))
      (by hfs) ND.hyp0 ?_
    exact foPairIn_intro (q := N + 21)
      (.impE (ND.iffEL (foKPairM_congr (.eqRefl (N + 21))
        (ND.eqSymm (ND.andER (foKPairM_inj (ND.andEL ND.hyp4) (ND.andEL ND.hyp0))))
        (ND.eqSymm (ND.andEL (foKPairM_inj (ND.andEL ND.hyp4) (ND.andEL ND.hyp0))))))
        (ND.andER ND.hyp0))
      (ND.andEL ND.hyp3)
  · refine ND.efqE (ND.notE (ND.andEL ND.hyp0) ?_)
    exact ND.exI_via_eq (x := N + 5) (y := a)
      (.impI (ND.exCongr_free (hfCons (by hfs) hfNil) (foKPairM_congr (.eqRefl q) ND.hyp0
        (.eqRefl (N + 6)))))
      (by hfs)
      (ND.exI_via_eq (x := N + 6) (y := b) (.impI (foKPairM_congr (.eqRefl q) (.eqRefl a) ND.hyp0))
        (by hfs) (ND.andEL ND.hyp2))

theorem bisim_symm_nil (k : SOpsKit) (x y : Nat) :
    ND CGB2Ax [] (.imp (foBisim x y) (foBisim y x)) := by
  let N := max x y + 1
  let r := N
  let a₀ := N + 5
  let b₀ := N + 6
  let K := N + 7
  let r' := N + 8
  let cp := N + 20
  let cq := N + 21
  refine .impI (foBisim_elim (r := r) (by hfl) (by hfs) (by omega) (by omega) ND.hyp0 ?_)
  have hprem : ND CGB2Ax [.and (foIsBisim r) (foPairIn r x y), foBisim x y]
      (.all cp (.imp (foMemS cp r) (.ex cq (swapF a₀ b₀ cp cq)))) := by
    refine ND.allI_free (by hfl) (.impI ?_)
    refine ND.byCases (φ := .ex a₀ (.ex b₀ (foKPairM cp a₀ b₀))) ?_ ?_
    · refine ND.exE_free (by hfl) (by hfs) ND.hyp0 ?_
      refine ND.exE_free (by hfl) (by hfs) ND.hyp0 ?_
      refine ND.exE_free (by hfl) (by hfs)
        (nd_kpair_ex (p := cq) (x := b₀) (y := a₀) (by omega) (by omega)) ?_
      exact ND.exI_same (ND.orIL (ND.exI_same (ND.exI_same (ND.andI ND.hyp1 ND.hyp0))))
    · exact ND.exI_via_eq (x := cq) (y := cp)
        (.impI (swapF_congr (by hfl) (by hfl) (.eqRefl cp) ND.hyp0))
        (by hfs) (ND.orIR (ND.andI ND.hyp0 (.eqRefl cp)))
  have hcoll : ND CGB2Ax [.and (foIsBisim r) (foPairIn r x y), foBisim x y]
      (.ex r' (.and (collL r r' cp cq (swapF a₀ b₀)) (collR r r' cp cq (swapF a₀ b₀)))) :=
    .impE (k.coll _ (swapF a₀ b₀) K r' r cp cq (swapF_fam a₀ b₀ K (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) hprem
  refine ND.exE_free (by hfl) (by hfs) hcoll ?_
  refine foBisim_intro (r := r') ?_ ?_
  · rw [foIsBisim_eq, foIsBisimV_eq]
    refine ND.allI_free (by hfl) (ND.allI_free (by hfl) (.impI ?_))
    have hp' : ND CGB2Ax [foPairIn r' (r' + 1) (r' + 2),
        .and (collL r r' cp cq (swapF a₀ b₀)) (collR r r' cp cq (swapF a₀ b₀)),
        .and (foIsBisim r) (foPairIn r x y), foBisim x y] (foPairIn r (r' + 2) (r' + 1)) :=
      symmKey1 (by hfl) (by hfl) (by hfl)
        (by
          unfold sGen
          first
          | exact Or.inl (by omega)
          | exact Or.inr ⟨by omega, by omega⟩)
        (by
          unfold sGen
          first
          | exact Or.inl (by omega)
          | exact Or.inr ⟨by omega, by omega⟩)
        (ND.andER ND.hyp1) ND.hyp0
    have hB : ND CGB2Ax [foPairIn r' (r' + 1) (r' + 2),
        .and (collL r r' cp cq (swapF a₀ b₀)) (collR r r' cp cq (swapF a₀ b₀)),
        .and (foIsBisim r) (foPairIn r x y), foBisim x y]
        (.and (fwdF r (r' + 2) (r' + 1) (r + 3) (r + 4)) (bwdF r (r' + 2) (r' + 1) (r + 3) (r +
          4))) :=
      isBisimV_at (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ND.andEL ND.hyp2) hp'
    refine ND.andI ?_ ?_
    · unfold fwdF
      refine ND.allI_free (by hfl) (.impI ?_)
      refine ND.exE_free (by hfl) (by hfs)
        (bwdF_at (w := r' + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.andER (ND.weaken1 hB)) ND.hyp0) ?_
      exact ND.exI_via_eq (x := r' + 4) (y := r + 3)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl (r' + 2)))
          (foPairIn_congr (.eqRefl r') (.eqRefl (r' + 3)) ND.hyp0))) (by hfs)
        (ND.andI (ND.andEL ND.hyp0)
          (symmKey2 (by hfl) (by hfl) (by hfl)
            (by
              unfold sGen
              first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
            (by
              unfold sGen
              first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
            (ND.andEL ND.hyp3) (ND.andER ND.hyp0)))
    · unfold bwdF
      refine ND.allI_free (by hfl) (.impI ?_)
      refine ND.exE_free (by hfl) (by hfs)
        (fwdF_at (w := r' + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.andEL (ND.weaken1 hB)) ND.hyp0) ?_
      exact ND.exI_via_eq (x := r' + 3) (y := r + 4)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl (r' + 1)))
          (foPairIn_congr (.eqRefl r') ND.hyp0 (.eqRefl (r' + 4))))) (by hfs)
        (ND.andI (ND.andEL ND.hyp0)
          (symmKey2 (by hfl) (by hfl) (by hfl)
            (by
              unfold sGen
              first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
            (by
              unfold sGen
              first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
            (ND.andEL ND.hyp3) (ND.andER ND.hyp0)))
  · exact symmKey2 (by hfl) (by hfl) (by hfl)
      (by
        unfold sGen
        first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
      (by
        unfold sGen
        first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
      (ND.andEL ND.hyp0) (ND.andER ND.hyp1)

end ConjectureMachines.Zf173.Logic
