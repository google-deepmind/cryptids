/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2BisimProps

/-!
# Aczel bisimulation: transitivity (`Cryptids.Semantics.Zf173.CGB2BisimTrans`)

Relational composition of two bisimulations via nested `S`-collection + `S`-union.
Constructive (no `Classical.choice` or `sorry`).
-/


@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-- Composition step: `t = (a, c)` when `p = (a, b)`, `q = (b, c)`; otherwise `t = e₀`. -/
def compF (e₀ a₀ b₀ c₀ p q t : Nat) : FOFormula :=
  .or (.ex a₀ (.ex b₀ (.ex c₀ (.and (foKPairM p a₀ b₀) (.and (foKPairM q b₀ c₀)
    (foKPairM t a₀ c₀))))))
    (.and (.not (.ex a₀ (.ex b₀ (.ex c₀ (.and (foKPairM p a₀ b₀) (foKPairM q b₀ c₀)))))) (.eq t e₀))

/-- `s` is exactly the set of compositions of `p` with members of `r₂`. -/
def outF (r₂ e₀ a₀ b₀ c₀ iq it p s : Nat) : FOFormula :=
  .and (collL r₂ s iq it (compF e₀ a₀ b₀ c₀ p)) (collR r₂ s iq it (compF e₀ a₀ b₀ c₀ p))

/-- `∀ z, z ∈_S U ↔ ∃ y, y ∈_S X ∧ z ∈_S y`. -/
def unionF (U X y z : Nat) : FOFormula :=
  .all z (.iff (foMemS z U) (.ex y (.and (foMemS y X) (foMemS z y))))

local macro "hft" : tactic => `(tactic| simp (disch := omega) [FOFormula.hasFree, natEq_false_of_ne,
  hasFree_foMemS, hasFree_foKPairM, hasFree_foPairIn, hasFree_foBisim, hasFree_foMemQ,
  hasFree_foIsBisim, hasFree_foSingM, hasFree_foEmpty, fwdF, bwdF, foIsBisimV_eq, tcF, wrapF,
  collL, collR, kpDiag, swapF, compF, outF, unionF])

local macro "hftl" : tactic => `(tactic| repeat (first | exact hfNil | refine hfCons (by hft) ?_))

section Gen

variable {Ax : FOFormula → Prop}

theorem compF_congr {Γ : List FOFormula} {e₀ a₀ b₀ c₀ p₁ p₂ q₁ q₂ t₁ t₂ : Nat}
    (hΓa : ∀ χ ∈ Γ, χ.hasFree a₀ = false) (hΓb : ∀ χ ∈ Γ, χ.hasFree b₀ = false)
    (hΓc : ∀ χ ∈ Γ, χ.hasFree c₀ = false)
    (hp : ND Ax Γ (.eq p₁ p₂)) (hq : ND Ax Γ (.eq q₁ q₂)) (ht : ND Ax Γ (.eq t₁ t₂)) :
    ND Ax Γ (.iff (compF e₀ a₀ b₀ c₀ p₁ q₁ t₁) (compF e₀ a₀ b₀ c₀ p₂ q₂ t₂)) :=
  ND.orCongr
    (ND.exCongr_free hΓa (ND.exCongr_free hΓb (ND.exCongr_free hΓc (ND.andCongr
      (foKPairM_congr hp (.eqRefl a₀) (.eqRefl b₀))
      (ND.andCongr (foKPairM_congr hq (.eqRefl b₀) (.eqRefl c₀))
        (foKPairM_congr ht (.eqRefl a₀) (.eqRefl c₀)))))))
    (ND.andCongr (ND.notCongr (ND.exCongr_free hΓa (ND.exCongr_free hΓb (ND.exCongr_free hΓc
      (ND.andCongr (foKPairM_congr hp (.eqRefl a₀) (.eqRefl b₀))
        (foKPairM_congr hq (.eqRefl b₀) (.eqRefl c₀)))))))
      (ND.eq_congr_iff ht (.eqRefl e₀)))

theorem collL_congr {Γ : List FOFormula} {A B₁ B₂ u y : Nat} {θ₁ θ₂ : Nat → Nat → FOFormula}
    (hΓu : ∀ χ ∈ Γ, χ.hasFree u = false) (hΓy : ∀ χ ∈ Γ, χ.hasFree y = false)
    (hB : ND Ax Γ (.eq B₁ B₂)) (hθ : ND Ax Γ (.iff (θ₁ u y) (θ₂ u y))) :
    ND Ax Γ (.iff (collL A B₁ u y θ₁) (collL A B₂ u y θ₂)) :=
  ND.allCongr_free hΓu (ND.impCongr (ND.iffRefl _)
    (ND.exCongr_free hΓy (ND.andCongr (foMemS_congr (.eqRefl y) hB) hθ)))

theorem collR_congr {Γ : List FOFormula} {A B₁ B₂ u y : Nat} {θ₁ θ₂ : Nat → Nat → FOFormula}
    (hΓu : ∀ χ ∈ Γ, χ.hasFree u = false) (hΓy : ∀ χ ∈ Γ, χ.hasFree y = false)
    (hB : ND Ax Γ (.eq B₁ B₂)) (hθ : ND Ax Γ (.iff (θ₁ u y) (θ₂ u y))) :
    ND Ax Γ (.iff (collR A B₁ u y θ₁) (collR A B₂ u y θ₂)) :=
  ND.allCongr_free hΓy (ND.impCongr (foMemS_congr (.eqRefl y) hB)
    (ND.exCongr_free hΓu (ND.andCongr (ND.iffRefl _) hθ)))

theorem collL_alpha {A B u y u' y' : Nat} {θ : Nat → Nat → FOFormula}
    (hθ1 : ND Ax [] (.imp (.eq u u') (.iff (θ u y) (θ u' y))))
    (hθ2 : ND Ax [] (.imp (.eq y' y) (.iff (θ u' y') (θ u' y))))
    (hyu : y ≠ u) (hyu' : y ≠ u') (hyA : y ≠ A)
    (h0 : (collL A B u y θ).hasFree u' = false)
    (hψ1 : (FOFormula.imp (foMemS u' A) (.ex y (.and (foMemS y B) (θ u' y)))).hasFree u = false)
    (h1 : (collL A B u y θ).hasFree y = false)
    (hfr : (FOFormula.ex y' (.and (foMemS y' B) (θ u' y'))).hasFree y = false)
    (hφ : (FOFormula.and (foMemS y B) (θ u' y)).hasFree y' = false) :
    ND Ax [] (.imp (collL A B u y θ) (collL A B u' y' θ)) := by
  refine .impI ?_
  show ND Ax [collL A B u y θ] (.all u' (.imp (foMemS u' A) (.ex y' (.and (foMemS y' B)
    (θ u' y')))))
  refine ND.allI_free (hfCons h0 hfNil) (.impI ?_)
  exact ND.exRename (v := y) (v' := y')
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl B)) (.impE (ND.weakenNil hθ2) ND.hyp0)))
    (hfCons (by simp [hasFree_foMemS, natEq_false_of_ne hyu', natEq_false_of_ne hyA])
      (hfCons h1 hfNil))
    hfr hφ (.impE (collLAt hθ1 hyu hyu' hψ1 ND.hyp1) ND.hyp0)

theorem collR_alpha {A B u y u' y' : Nat} {θ : Nat → Nat → FOFormula}
    (hθ1 : ND Ax [] (.imp (.eq y y') (.iff (θ u y) (θ u y'))))
    (hθ2 : ND Ax [] (.imp (.eq u' u) (.iff (θ u' y') (θ u y'))))
    (huy : u ≠ y) (huy' : u ≠ y') (huB : u ≠ B)
    (h0 : (collR A B u y θ).hasFree y' = false)
    (hψ1 : (FOFormula.imp (foMemS y' B) (.ex u (.and (foMemS u A) (θ u y')))).hasFree y = false)
    (h1 : (collR A B u y θ).hasFree u = false)
    (hfr : (FOFormula.ex u' (.and (foMemS u' A) (θ u' y'))).hasFree u = false)
    (hφ : (FOFormula.and (foMemS u A) (θ u y')).hasFree u' = false) :
    ND Ax [] (.imp (collR A B u y θ) (collR A B u' y' θ)) := by
  refine .impI ?_
  show ND Ax [collR A B u y θ] (.all y' (.imp (foMemS y' B) (.ex u' (.and (foMemS u' A)
    (θ u' y')))))
  refine ND.allI_free (hfCons h0 hfNil) (.impI ?_)
  exact ND.exRename (v := u) (v' := u')
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl A)) (.impE (ND.weakenNil hθ2) ND.hyp0)))
    (hfCons (by simp [hasFree_foMemS, natEq_false_of_ne huy', natEq_false_of_ne huB])
      (hfCons h1 hfNil))
    hfr hφ (.impE (collRAt hθ1 huy huy' hψ1 ND.hyp1) ND.hyp0)

/-- A Kuratowski pair is never `M`-empty. -/
theorem kpair_ne_empty {Γ : List FOFormula} {t a c e : Nat}
    (hk : ND Ax Γ (foKPairM t a c)) (he : ND Ax Γ (foEmpty e)) (heq : ND Ax Γ (.eq t e)) :
    ND Ax Γ .bot := by
  let a' := max (max t (max a c)) (max e (FOFormula.freshVarList Γ)) + 1
  let b' := a' + 1
  exact foKPairM_elim (a := a') (b := b') (hfΓ (by omega)) (hfΓ (by omega)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk
    (foEmpty_elim (ND.weaken1 he) (ND.eqMemRE (ND.weaken1 heq)
      (foPairM_mem_left (ND.andER (ND.andER ND.hyp0)))))

theorem unionAt {Γ : List FOFormula} {U X y z t : Nat} (hzt : z ≠ t) (hzU : z ≠ U) (hzX : z ≠ X)
    (hyz : y ≠ z) (hyt : y ≠ t)
    (h : ND Ax Γ (unionF U X y z)) :
    ND Ax Γ (.iff (foMemS t U) (.ex y (.and (foMemS y X) (foMemS t y)))) :=
  ND.allE_via_eq (x := z) (y := t)
    (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl U))
      (ND.exCongr_free (hfCons (by hft) hfNil)
        (ND.andCongr (ND.iffRefl _) (foMemS_congr ND.hyp0 (.eqRefl y))))))
    (by hft) h

end Gen

/-! ## Transitivity

Layout (base `N`): `r₁ = N`, `r₂ = N+5`; binder-only zone `[N+10, N+30)`:
`a₀ b₀ c₀ = N+11..13`, `iq it = N+14, N+15`, `K_o = N+16`, `op os = N+18, N+19`, `K_i = N+20`,
`B_i u_i y_i = N+21..23`, `uy uz = N+24, N+25`; free names `e₀ = N+10`, `O = N+31`, `U = N+32`;
internal fresh `N+50..`. -/

/-- Generic names avoid the zone. -/
def tGen (N v : Nat) : Prop := (v < N + 11 ∨ N + 30 ≤ v) ∧ v < N + 50

/-- `(a, b) ∈ r₁`, `(b, c) ∈ r₂` ⟹ `(a, c) ∈ U`. -/
theorem transK1 {Γ : List FOFormula} {N a b c : Nat}
    (hΓ : ∀ v, N + 50 ≤ v → ∀ χ ∈ Γ, χ.hasFree v = false)
    (h11 : ∀ χ ∈ Γ, χ.hasFree (N + 11) = false) (h12 : ∀ χ ∈ Γ, χ.hasFree (N + 12) = false)
    (h13 : ∀ χ ∈ Γ, χ.hasFree (N + 13) = false) (h15 : ∀ χ ∈ Γ, χ.hasFree (N + 15) = false)
    (h19 : ∀ χ ∈ Γ, χ.hasFree (N + 19) = false)
    (hO : ND CGB2Ax Γ (collL N (N + 31) (N + 18) (N + 19)
      (outF (N + 5) (N + 10) (N + 11) (N + 12) (N + 13) (N + 14) (N + 15))))
    (hU : ND CGB2Ax Γ (unionF (N + 32) (N + 31) (N + 24) (N + 25)))
    (h1 : ND CGB2Ax Γ (foPairIn N a b)) (h2 : ND CGB2Ax Γ (foPairIn (N + 5) b c))
    (ha : tGen N a) (hb : tGen N b) (hc : tGen N c) :
    ND CGB2Ax Γ (foPairIn (N + 32) a c) := by
  unfold tGen at ha hb hc
  refine foPairIn_elim (q := N +
    50) (hΓ _ (by omega)) (by hft) (by omega) (by omega) (by omega) h1 ?_
  refine foPairIn_elim (q := N +
    51) (hfCons (by hft) (hΓ _ (by omega))) (by hft) (by omega) (by omega)
    (by omega) (ND.weaken1 h2) ?_
  -- ctx: [Q, P, Γ]  (Q = q-hyp for r₂, P = p-hyp for r₁)
  refine ND.exE_free (hfCons (by hft) (hfCons (by hft) (h19))) (by hft)
    (ND.impE (collLAt (t := N + 50)
      (.impI (ND.andCongr (collL_congr (by hftl) (by hftl) (.eqRefl (N + 19))
          (compF_congr (by hftl) (by hftl) (by hftl) ND.hyp0 (.eqRefl _) (.eqRefl _)))
        (collR_congr (by hftl) (by hftl) (.eqRefl (N + 19))
          (compF_congr (by hftl) (by hftl) (by hftl) ND.hyp0 (.eqRefl _) (.eqRefl _)))))
      (by omega) (by omega) (by hft) (ND.weaken1 (ND.weaken1 hO))) (ND.andER ND.hyp1)) ?_
  -- ctx: [OS, Q, P, Γ] with OS = memS os O ∧ outF p os
  refine ND.exE_free (hfCons (by hft) (hfCons (by hft) (hfCons (by hft) (h15)))) (by hft)
    (ND.impE (collLAt (t := N + 51)
      (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) ND.hyp0 (.eqRefl _)))
      (by omega) (by omega) (by hft) (ND.andEL (ND.andER ND.hyp0))) (ND.andER ND.hyp1)) ?_
  -- ctx: [IT, OS, Q, P, Γ] with IT = memS it os ∧ compF p q it
  refine ND.orE (ND.andER ND.hyp0) ?_ ?_
  · refine ND.exE_free (by hftl; exact h11) (by hft) ND.hyp0 ?_
    refine ND.exE_free (by hftl; exact h12) (by hft) ND.hyp0 ?_
    refine ND.exE_free (by hftl; exact h13) (by hft) ND.hyp0 ?_
    -- ctx: [ABC, ∃c₀, ∃b₀, ∃a₀.., IT, OS, Q, P, Γ]
    exact foPairIn_intro (q := N + 15)
      (.impE (ND.iffEL (foKPairM_congr (.eqRefl (N + 15))
        (ND.eqSymm (ND.andEL (foKPairM_inj (ND.andEL ND.hyp7) (ND.andEL ND.hyp0))))
        (ND.eqSymm (ND.andER (foKPairM_inj (ND.andEL ND.hyp6) (ND.andEL (ND.andER ND.hyp0)))))))
        (ND.andER (ND.andER ND.hyp0)))
      (.impE (ND.iffER (unionAt (t := N + 15) (by omega) (by omega) (by omega) (by omega) (by omega)
          (ND.weaken1 (ND.weaken1 (ND.weaken1 (ND.weaken1 (ND.weaken1 (ND.weaken1 (ND.weaken1
            (ND.weaken1 hU))))))))))
        (ND.exI_via_eq (x := N + 24) (y := N + 19)
          (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foMemS_congr
            (.eqRefl _) ND.hyp0)))
          (by hft) (ND.andI (ND.andEL ND.hyp5) (ND.andEL ND.hyp4))))
  · refine ND.efqE (ND.notE (ND.andEL ND.hyp0) ?_)
    exact ND.exI_via_eq (x := N + 11) (y := a)
      (.impI (ND.exCongr_free (by hftl) (ND.exCongr_free (by hftl)
        (ND.andCongr (foKPairM_congr (.eqRefl _) ND.hyp0 (.eqRefl _)) (ND.iffRefl _))))) (by hft)
      (ND.exI_via_eq (x := N + 12) (y := b)
        (.impI (ND.exCongr_free (by hftl)
          (ND.andCongr (foKPairM_congr (.eqRefl _) (.eqRefl _) ND.hyp0)
            (foKPairM_congr (.eqRefl _) ND.hyp0 (.eqRefl _))))) (by hft)
        (ND.exI_via_eq (x := N + 13) (y := c)
          (.impI (ND.andCongr (ND.iffRefl _) (foKPairM_congr (.eqRefl _) (.eqRefl _) ND.hyp0)))
            (by hft)
          (ND.andI (ND.andEL ND.hyp4) (ND.andEL ND.hyp3))))

/-- `(a, c) ∈ U` ⟹ `∃ bb, (a, bb) ∈ r₁ ∧ (bb, c) ∈ r₂`. -/
theorem transK2 {Γ : List FOFormula} {N a c bb : Nat}
    (hΓ : ∀ v, N + 50 ≤ v → ∀ χ ∈ Γ, χ.hasFree v = false)
    (h11 : ∀ χ ∈ Γ, χ.hasFree (N + 11) = false) (h12 : ∀ χ ∈ Γ, χ.hasFree (N + 12) = false)
    (h13 : ∀ χ ∈ Γ, χ.hasFree (N + 13) = false) (h14 : ∀ χ ∈ Γ, χ.hasFree (N + 14) = false)
    (h18 : ∀ χ ∈ Γ, χ.hasFree (N + 18) = false) (h24 : ∀ χ ∈ Γ, χ.hasFree (N + 24) = false)
    (hbb1 : N + 30 ≤ bb) (hbb2 : bb < N + 50)
    (_hΓbb : ∀ χ ∈ Γ, χ.hasFree bb = false) (hbba : a < bb) (hbbc : c < bb)
    (hR : ND CGB2Ax Γ (collR N (N + 31) (N + 18) (N + 19)
      (outF (N + 5) (N + 10) (N + 11) (N + 12) (N + 13) (N + 14) (N + 15))))
    (hU : ND CGB2Ax Γ (unionF (N + 32) (N + 31) (N + 24) (N + 25)))
    (he : ND CGB2Ax Γ (foEmpty (N + 10)))
    (hp : ND CGB2Ax Γ (foPairIn (N + 32) a c))
    (ha : tGen N a) (hc : tGen N c) :
    ND CGB2Ax Γ (.ex bb (.and (foPairIn N a bb) (foPairIn (N + 5) bb c))) := by
  unfold tGen at ha hc
  refine foPairIn_elim (q := N +
    50) (hΓ _ (by omega)) (by hft) (by omega) (by omega) (by omega) hp ?_
  refine ND.exE_free (hfCons (by hft) (h24)) (by hft)
    (ND.impE (ND.iffEL (unionAt (t := N + 50) (by omega) (by omega) (by omega) (by omega) (by omega)
      (ND.weaken1 hU))) (ND.andER ND.hyp0)) ?_
  -- ctx: [UY, T, Γ]
  refine ND.exE_free (hfCons (by hft) (hfCons (by hft) (h18))) (by hft)
    (ND.impE (collRAt (t := N + 24)
      (.impI (ND.andCongr (collL_congr (by hftl) (by hftl) ND.hyp0 (ND.iffRefl _))
        (collR_congr (by hftl) (by hftl) ND.hyp0 (ND.iffRefl _))))
      (by omega) (by omega) (by hft) (ND.weaken1 (ND.weaken1 hR))) (ND.andEL ND.hyp0)) ?_
  -- ctx: [OP, UY, T, Γ]
  refine ND.exE_free (hfCons (by hft) (hfCons (by hft) (hfCons (by hft) (h14)))) (by hft)
    (ND.impE (collRAt (t := N + 50)
      (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) (.eqRefl _) ND.hyp0))
      (by omega) (by omega) (by hft) (ND.andER (ND.andER ND.hyp0))) (ND.andER ND.hyp1)) ?_
  -- ctx: [IQ, OP, UY, T, Γ]
  refine ND.orE (ND.andER ND.hyp0) ?_ ?_
  · refine ND.exE_free (by hftl; exact h11) (by hft) ND.hyp0 ?_
    refine ND.exE_free (by hftl; exact h12) (by hft) ND.hyp0 ?_
    refine ND.exE_free (by hftl; exact h13) (by hft) ND.hyp0 ?_
    -- ctx: [ABC, EXc, EXb, EX3, IQ, OP, UY, T, Γ]
    exact ND.exI_via_eq (x := bb) (y := N + 12)
      (.impI (ND.andCongr (foPairIn_congr (.eqRefl _) (.eqRefl _) ND.hyp0)
        (foPairIn_congr (.eqRefl _) ND.hyp0 (.eqRefl _)))) (by hft)
      (ND.andI
        (foPairIn_intro (q := N + 18)
          (.impE (ND.iffEL (foKPairM_congr (.eqRefl _)
            (ND.eqSymm (ND.andEL (foKPairM_inj (ND.andEL ND.hyp7) (ND.andER (ND.andER ND.hyp0)))))
            (.eqRefl _))) (ND.andEL ND.hyp0))
          (ND.andEL ND.hyp5))
        (foPairIn_intro (q := N + 14)
          (.impE (ND.iffEL (foKPairM_congr (.eqRefl _) (.eqRefl _)
            (ND.eqSymm (ND.andER (foKPairM_inj (ND.andEL ND.hyp7) (ND.andER (ND.andER ND.hyp0)))))))
            (ND.andEL (ND.andER ND.hyp0)))
          (ND.andEL ND.hyp4)))
  · exact ND.efqE (kpair_ne_empty (ND.andEL ND.hyp4)
      (ND.weaken1 (ND.weaken1 (ND.weaken1 (ND.weaken1 (ND.weaken1 he))))) (ND.andER ND.hyp0))

theorem compF_fam (e₀ a₀ b₀ c₀ p K : Nat) (h1 : e₀ < K) (h2 : a₀ < K) (h3 : b₀ < K) (h4 : c₀ < K)
    (h5 : p < K) : Fam2 (compF e₀ a₀ b₀ c₀ p) K :=
  ⟨fun _ _ _ _ _ _ => by hft, fun _ _ _ _ _ _ _ _ =>
    .impI (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) ND.hyp1 ND.hyp0))⟩

theorem outF_fam (r₂ e₀ a₀ b₀ c₀ iq it K : Nat) (h0 : r₂ < K) (h1 : e₀ < K) (h2 : a₀ < K)
    (h3 : b₀ < K) (h4 : c₀ < K) (h5 : iq < K) (h6 : it < K) (_h7 : iq ≠ it) :
    Fam2 (outF r₂ e₀ a₀ b₀ c₀ iq it) K :=
  ⟨fun _ _ _ _ _ _ => by hft, fun _ _ _ _ _ _ _ _ =>
    .impI (.impI (ND.andCongr
      (collL_congr (by hftl) (by hftl) ND.hyp0
        (compF_congr (by hftl) (by hftl) (by hftl) ND.hyp1 (.eqRefl _) (.eqRefl _)))
      (collR_congr (by hftl) (by hftl) ND.hyp0
        (compF_congr (by hftl) (by hftl) (by hftl) ND.hyp1 (.eqRefl _) (.eqRefl _)))))⟩

theorem bisim_trans_nil (k : SOpsKit) (x y z : Nat) :
    ND CGB2Ax [] (.imp (foBisim x y) (.imp (foBisim y z) (foBisim x z))) := by
  let N := max (max x y) z + 1
  refine .impI (.impI ?_)
  refine foBisim_elim (r := N) (by hftl) (by hft) (by omega) (by omega) ND.hyp1 ?_
  refine foBisim_elim (r := N + 5) (by hftl) (by hft) (by omega) (by omega) ND.hyp1 ?_
  refine ND.exE_free (by hftl) (by hft) (nd_empty_ex (N + 10)) ?_
  have hprem : ND CGB2Ax [foEmpty (N + 10), .and (foIsBisim (N + 5)) (foPairIn (N + 5) y z),
      .and (foIsBisim N) (foPairIn N x y), foBisim y z, foBisim x y]
      (.all (N + 18) (.imp (foMemS (N + 18) N)
        (.ex (N + 19) (outF (N + 5) (N + 10) (N + 11) (N + 12) (N + 13) (N + 14) (N + 15) (N +
          18) (N + 19))))) := by
    refine ND.allI_free (by hftl) (.impI ?_)
    have hip : ND CGB2Ax [foMemS (N + 18) N, foEmpty (N + 10),
      .and (foIsBisim (N + 5)) (foPairIn (N + 5) y z),
        .and (foIsBisim N) (foPairIn N x y), foBisim y z, foBisim x y]
        (.all (N + 22) (.imp (foMemS (N + 22) (N + 5))
          (.ex (N + 23) (compF (N + 10) (N + 11) (N + 12) (N + 13) (N + 18) (N + 22) (N + 23))))) :=
            by
      refine ND.allI_free (by hftl) (.impI ?_)
      refine ND.byCases (φ := .ex (N + 11) (.ex (N + 12) (.ex (N + 13)
        (.and (foKPairM (N + 18) (N + 11) (N + 12)) (foKPairM (N + 22) (N + 12) (N + 13)))))) ?_ ?_
      · refine ND.exE_free (by hftl) (by hft) ND.hyp0 ?_
        refine ND.exE_free (by hftl) (by hft) ND.hyp0 ?_
        refine ND.exE_free (by hftl) (by hft) ND.hyp0 ?_
        refine ND.exE_free (by hftl) (by hft)
          (nd_kpair_ex (p := N + 23) (x := N + 11) (y := N + 13) (by omega) (by omega)) ?_
        exact ND.exI_same (ND.orIL (ND.exI_same (ND.exI_same (ND.exI_same
          (ND.andI (ND.andEL ND.hyp1) (ND.andI (ND.andER ND.hyp1) ND.hyp0))))))
      · exact ND.exI_via_eq (x := N + 23) (y := N + 10)
          (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) (.eqRefl _) ND.hyp0))
          (by hft) (ND.orIR (ND.andI ND.hyp0 (.eqRefl _)))
    refine ND.exE_free (by hftl) (by hft)
      (ND.impE (k.coll _ (compF (N + 10) (N + 11) (N + 12) (N + 13) (N + 18)) (N + 20) (N + 21) (N +
        5)
        (N + 22) (N +
          23) (compF_fam _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) hip) ?_
    exact ND.exI_via_eq (x := N + 19) (y := N + 21)
      (.impI (ND.andCongr (collL_congr (by hftl) (by hftl) ND.hyp0 (ND.iffRefl _))
        (collR_congr (by hftl) (by hftl) ND.hyp0 (ND.iffRefl _)))) (by hft)
      (ND.andI
        (.impE (ND.weakenNil (collL_alpha (u' := N + 14) (y' := N + 15)
          (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) ND.hyp0 (.eqRefl _)))
          (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) (.eqRefl _) ND.hyp0))
          (by omega) (by omega) (by omega) (by hft) (by hft) (by hft) (by hft) (by hft)))
          (ND.andEL ND.hyp0))
        (.impE (ND.weakenNil (collR_alpha (u' := N + 14) (y' := N + 15)
          (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) (.eqRefl _) ND.hyp0))
          (.impI (compF_congr (by hftl) (by hftl) (by hftl) (.eqRefl _) ND.hyp0 (.eqRefl _)))
          (by omega) (by omega) (by omega) (by hft) (by hft) (by hft) (by hft) (by hft)))
          (ND.andER ND.hyp0)))
  refine ND.exE_free (by hftl) (by hft)
    (ND.impE (k.coll _ (outF (N + 5) (N + 10) (N + 11) (N + 12) (N + 13) (N + 14) (N + 15)) (N + 16)
      (N + 31) N (N + 18) (N + 19)
      (outF_fam _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) hprem) ?_
  refine ND.exE_free (by hftl) (by hft)
    (k.union _ (N + 32) (N + 31) (N + 24) (N + 25) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) ?_
  -- Ctx6 = [unionF, coll, empty, D2, D1, Bisim y z, Bisim x y]
  refine foBisim_intro (r := N + 32) ?_
    (transK1 (fun v hv => by hftl) (by hftl) (by hftl) (by hftl) (by hftl) (by hftl)
      (ND.andEL ND.hyp1) ND.hyp0 (ND.andER ND.hyp4) (ND.andER ND.hyp3)
      (by
        unfold tGen
        first
        | exact ⟨Or.inl (by omega), by omega⟩
        | exact ⟨Or.inr (by omega), by omega⟩)
      (by
        unfold tGen
        first
        | exact ⟨Or.inl (by omega), by omega⟩
        | exact ⟨Or.inr (by omega), by omega⟩)
      (by
        unfold tGen
        first
        | exact ⟨Or.inl (by omega), by omega⟩
        | exact ⟨Or.inr (by omega), by omega⟩))
  rw [foIsBisim_eq, foIsBisimV_eq]
  refine ND.allI_free (by hftl) (ND.allI_free (by hftl) (.impI ?_))
  refine ND.exE_free (by hftl) (by hft)
    (transK2 (bb := N +
      37) (fun v hv => by hftl) (by hftl) (by hftl) (by hftl) (by hftl) (by hftl) (by hftl)
      (by omega) (by omega) (by hftl) (by omega) (by omega)
      (ND.andER ND.hyp2) ND.hyp1 ND.hyp3 ND.hyp0
      (by
        unfold tGen
        first
        | exact ⟨Or.inl (by omega), by omega⟩
        | exact ⟨Or.inr (by omega), by omega⟩)
      (by
        unfold tGen
        first
        | exact ⟨Or.inl (by omega), by omega⟩
        | exact ⟨Or.inr (by omega), by omega⟩)) ?_
  -- Ctx8 = [BB, pairIn U a b, unionF, coll, empty, D2, D1, Bisim y z, Bisim x y]
  have hB1 : ND CGB2Ax [.and (foPairIn N (N + 33) (N + 37)) (foPairIn (N + 5) (N + 37) (N + 34)),
      foPairIn (N + 32) (N + 33) (N + 34), unionF (N + 32) (N + 31) (N + 24) (N + 25),
      .and (collL N (N + 31) (N + 18) (N + 19) (outF (N + 5) (N + 10) (N + 11) (N + 12) (N +
        13) (N + 14) (N + 15)))
        (collR N (N + 31) (N + 18) (N + 19) (outF (N + 5) (N + 10) (N + 11) (N + 12) (N + 13) (N +
          14) (N + 15))),
      foEmpty (N + 10), .and (foIsBisim (N + 5)) (foPairIn (N + 5) y z),
      .and (foIsBisim N) (foPairIn N x y), foBisim y z, foBisim x y]
      (.and (fwdF N (N + 33) (N + 37) (N + 3) (N + 4)) (bwdF N (N + 33) (N + 37) (N + 3) (N +
        4))) :=
    isBisimV_at (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (ND.andEL ND.hyp6) (ND.andEL ND.hyp0)
  have hB2 : ND CGB2Ax [.and (foPairIn N (N + 33) (N + 37)) (foPairIn (N + 5) (N + 37) (N + 34)),
      foPairIn (N + 32) (N + 33) (N + 34), unionF (N + 32) (N + 31) (N + 24) (N + 25),
      .and (collL N (N + 31) (N + 18) (N + 19) (outF (N + 5) (N + 10) (N + 11) (N + 12) (N +
        13) (N + 14) (N + 15)))
        (collR N (N + 31) (N + 18) (N + 19) (outF (N + 5) (N + 10) (N + 11) (N + 12) (N + 13) (N +
          14) (N + 15))),
      foEmpty (N + 10), .and (foIsBisim (N + 5)) (foPairIn (N + 5) y z),
      .and (foIsBisim N) (foPairIn N x y), foBisim y z, foBisim x y]
      (.and (fwdF (N + 5) (N + 37) (N + 34) (N + 8) (N + 9)) (bwdF (N + 5) (N + 37) (N + 34) (N +
        8) (N + 9))) :=
    isBisimV_at (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (ND.andEL ND.hyp5) (ND.andER ND.hyp0)
  refine ND.andI ?_ ?_
  · unfold fwdF
    refine ND.allI_free (by hftl) (.impI ?_)
    refine ND.exE_free (by hftl) (by hft)
      (fwdF_at (w := N + 35) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andEL (ND.weaken1 hB1)) ND.hyp0) ?_
    refine ND.exE_free (by hftl) (by hft)
      (fwdF_at (w := N + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andEL (ND.weaken1 (ND.weaken1 hB2))) (ND.andEL ND.hyp0)) ?_
    exact ND.exI_via_eq (x := N + 36) (y := N + 9)
      (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foPairIn_congr (.eqRefl _)
        (.eqRefl _) ND.hyp0)))
      (by hft)
      (ND.andI (ND.andEL ND.hyp0)
        (transK1 (fun v hv => by hftl) (by hftl) (by hftl) (by hftl) (by hftl) (by hftl)
          (ND.andEL ND.hyp6) ND.hyp5 (ND.andER ND.hyp1) (ND.andER ND.hyp0)
          (by
            unfold tGen
            first
            | exact ⟨Or.inl (by omega), by omega⟩
            | exact ⟨Or.inr (by omega), by omega⟩)
          (by
            unfold tGen
            first
            | exact ⟨Or.inl (by omega), by omega⟩
            | exact ⟨Or.inr (by omega), by omega⟩)
          (by
            unfold tGen
            first
            | exact ⟨Or.inl (by omega), by omega⟩
            | exact ⟨Or.inr (by omega), by omega⟩)))
  · unfold bwdF
    refine ND.allI_free (by hftl) (.impI ?_)
    refine ND.exE_free (by hftl) (by hft)
      (bwdF_at (w := N + 36) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andER (ND.weaken1 hB2)) ND.hyp0) ?_
    refine ND.exE_free (by hftl) (by hft)
      (bwdF_at (w := N + 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ND.andER (ND.weaken1 (ND.weaken1 hB1))) (ND.andEL ND.hyp0)) ?_
    exact ND.exI_via_eq (x := N + 35) (y := N + 3)
      (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _)) (foPairIn_congr (.eqRefl _) ND.hyp0
        (.eqRefl _))))
      (by hft)
      (ND.andI (ND.andEL ND.hyp0)
        (transK1 (fun v hv => by hftl) (by hftl) (by hftl) (by hftl) (by hftl) (by hftl)
          (ND.andEL ND.hyp6) ND.hyp5 (ND.andER ND.hyp0) (ND.andER ND.hyp1)
          (by
            unfold tGen
            first
            | exact ⟨Or.inl (by omega), by omega⟩
            | exact ⟨Or.inr (by omega), by omega⟩)
          (by
            unfold tGen
            first
            | exact ⟨Or.inl (by omega), by omega⟩
            | exact ⟨Or.inr (by omega), by omega⟩)
          (by
            unfold tGen
            first
            | exact ⟨Or.inl (by omega), by omega⟩
            | exact ⟨Or.inr (by omega), by omega⟩)))

end ConjectureMachines.Zf173.Logic
