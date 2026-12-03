/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2ToZFDecode

/-!
# CGB2 → ZF: Relativized Logical Axioms (`Cryptids.Semantics.Zf173.CGB2ToZFAxioms`)

`WF`-relativized translations of the `C_NEQ + G_B2` logical axioms `A5'`, `A7`, `A16`,
`A2` are provable in `ND ZFAx` (with `WF` hypotheses on a few variables, discharged later).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. Small Helpers -/

theorem faNil {P : FOFormula → Prop} : ∀ ψ ∈ ([] : List FOFormula), P ψ := fun _ h => nomatch h

theorem faCons {P : FOFormula → Prop} {a : FOFormula} {L : List FOFormula}
    (ha : P a) (hL : ∀ ψ ∈ L, P ψ) : ∀ ψ ∈ a :: L, P ψ := fun ψ h => by
  cases h with
  | head => exact ha
  | tail _ ht => exact hL ψ ht

theorem hyp4 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b c e φ : FOFormula} :
    ND Ax (a :: b :: c :: e :: φ :: Γ) φ :=
  .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem hyp5 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b c e f φ : FOFormula} :
    ND Ax (a :: b :: c :: e :: f :: φ :: Γ) φ :=
  .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem weakenSkip1 {Ax : FOFormula → Prop} {Γ : List FOFormula} {a b φ : FOFormula}
    (d : ND Ax (a :: Γ) φ) : ND Ax (a :: b :: Γ) φ :=
  .weaken (fun ψ hψ => by
    cases hψ with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d

/-- Wrap an axiom proved under `WF` hypotheses on `vs` into any admissible context. -/
theorem axWrap (kS : StagesKit) {K c : Nat} (vs S : List Nat) (hc : c ≤ K)
    (hvs : ∀ v ∈ vs, v < K) (hS : ∀ v, (cgbDec c).hasFree v = true → v ∈ S)
    (d : ND ZFAx (vs.map (fWF K)) (cgbRel K c)) : ND ZFAx (S.map (fWF K)) (cgbRel K c) :=
  ndDischarge kS S _ vs hvs
    (fun v hv hf => hS v (by rw [cgbRel_hasFree hc (hvs v hv)] at hf; exact hf))
    (.weaken (fun ψ hψ => by rw [List.map_append]; exact List.mem_append_left _ hψ) d)

/-! ## 2. `A5'`: Quantifier Swap -/

theorem ax_A5 (K a d h : Nat) (hK : cAxA5' a d h ≤ K) : ND ZFAx [] (cgbRel K (cAxA5' a d h)) := by
  have ha : a < K := by
    have := right_lt_cQ a (cQ d h); have := right_le_cI (cQ d (cQ a h)) (cQ a (cQ d h))
    unfold cAxA5' at hK; omega
  have hd : d < K := by
    have := right_lt_cQ d (cQ a h); have := left_le_cI (cQ d (cQ a h)) (cQ a (cQ d h))
    unfold cAxA5' at hK; omega
  simp only [cAxA5', cgbRel_cI, cgbRel_cQ]
  if had : a = d then
    subst had; exact ND.id _
  else
    refine .impI (ND.allI_free (faCons ?_ faNil) (.impI (ND.allI_free (faCons ?_ (faCons ?_ faNil))
      (.impI ?_))))
    · simp [FOFormula.hasFree, natEq_false_of_ne had, fWF_hasFree had ha]
    · exact fWF_hasFree (Ne.symm had) hd
    · simp [FOFormula.hasFree]
    · exact .impE (ND.allE_same_any (.impE (ND.allE_same_any ND.hyp2) ND.hyp0)) ND.hyp1

/-! ## 3. `A7`: Łukasiewicz Tautology -/

theorem ax_A7 (K a d h u : Nat) : ND ZFAx [] (cgbRel K (cAxA7 a d h u)) := by
  unfold cAxA7
  refine .impE (ND.iffER (cgbRel_cI_iff K _ _)) (.impI ?_)
  refine .impE (ND.iffER (cgbRel_cI_iff K _ _)) (.impI ?_)
  refine .impE (ND.iffER (cgbRel_cI_iff K _ _)) (.impI ?_)
  refine ND.byContra ?_
  have hY1 := ND.impE (ND.iffEL (cgbRel_cI_iff K d a)) (ND.hyp2 (Ax := ZFAx)
    (a := .not (cgbRel K a)) (b := cgbRel K h) (Γ := [cgbRel K (cI (cI a u) d)]))
  have hX2 := ND.impE (ND.iffEL (cgbRel_cI_iff K (cI a u) d)) (ND.hyp3 (Ax := ZFAx)
    (a := .not (cgbRel K a)) (b := cgbRel K h) (c := cgbRel K (cI d a)) (Γ := []))
  have hX1 := ND.impE (ND.iffER (cgbRel_cI_iff K a u)) (ND.impI (ND.absurd (ψ := cgbRel K u)
    (ND.hyp0 (Ax := ZFAx) (φ := cgbRel K a)
      (Γ := [.not (cgbRel K a), cgbRel K h, cgbRel K (cI d a), cgbRel K (cI (cI a u) d)]))
    ND.hyp1))
  exact ND.notE ND.hyp0 (.impE hY1 (.impE hX2 hX1))

/-! ## 4. `A16`: Relativized Quantified Excluded Middle -/

theorem ax_A16 (kS : StagesKit) (K a d h : Nat) (hK0 : cAxA16 a d h ≤ K) (S : List Nat)
    (hS : ∀ v, (cgbDec (cAxA16 a d h)).hasFree v = true → v ∈ S) :
    ND ZFAx (S.map (fWF K)) (cgbRel K (cAxA16 a d h)) := by
  have hK := hK0
  unfold cAxA16 at hK
  have hh : h < K := by
    have := right_lt_cQ h (cI (cI (cQ h a) cF) d)
    have := left_le_cI (cQ h (cI (cI (cQ h a) cF) d)) (cI (cI (cQ h d) cF) a)
    omega
  refine axWrap kS [h] S hK0 (fun v hv => by
    cases hv with
    | head => exact hh
    | tail _ ht => nomatch ht) hS ?_
  simp only [cAxA16, cgbRel_cI, cgbRel_cQ, cgbRel_cF, List.map]
  generalize cgbRel K a = Ta
  generalize cgbRel K d = Td
  -- `L : X → ¬∀h(WF h → a) → ∀h(WF h → d)`.
  have L : ND ZFAx []
      (.imp (.all h (.imp (fWF K h) (.imp (.not (.all h (.imp (fWF K h) Ta))) Td)))
        (.imp (.not (.all h (.imp (fWF K h) Ta))) (.all h (.imp (fWF K h) Td)))) := by
    refine .impI (.impI (ND.allI_free (faCons ?_ (faCons ?_ faNil)) (.impI ?_)))
    · simp [FOFormula.hasFree]
    · simp [FOFormula.hasFree]
    · exact .impE (.impE (ND.allE_same_any ND.hyp2) ND.hyp0) ND.hyp1
  refine .impI (.impI (ND.byContra ?_))
  have hnZ : ND ZFAx [.not Ta, .not (.all h (.imp (fWF K h) Td)),
      .all h (.imp (fWF K h) (.imp (.not (.all h (.imp (fWF K h) Ta))) Td)), fWF K h]
      (.not (.all h (.imp (fWF K h) Ta))) :=
    ND.notI (ND.notE ND.hyp1 (.impE (ND.allE_same_any ND.hyp0) hyp4))
  exact ND.notE ND.hyp1 (.impE (.impE (ND.weakenNil L) ND.hyp2) hnZ)

/-! ## 5. `A2`: Relativized `∃h, d = h` -/

theorem ax_A2 (kS : StagesKit) (K d h : Nat) (hK0 : cAxA2 d h ≤ K) (S : List Nat)
    (hS : ∀ v, (cgbDec (cAxA2 d h)).hasFree v = true → v ∈ S) :
    ND ZFAx (S.map (fWF K)) (cgbRel K (cAxA2 d h)) := by
  have hK := hK0
  unfold cAxA2 at hK
  have hd : d < K := by
    have := left_lt_cE d h
    have := body_lt_cQ h (cE d h)
    have := left_le_cI (cQ h (cE d h)) cF
    omega
  have hh : h < K := by
    have := right_lt_cQ h (cE d h)
    have := left_le_cI (cQ h (cE d h)) cF
    omega
  refine axWrap kS [d] S hK0 (fun v hv => by
    cases hv with
    | head => exact hd
    | tail _ ht => nomatch ht) hS ?_
  simp only [cAxA2, cgbRel_cI, cgbRel_cQ, cgbRel_cE, cgbRel_cF, List.map]
  refine .impI ?_
  have he := ND.allE (Ax := ZFAx)
    (Γ := [.all h (.imp (fWF K h) (.imp (.eq d h) .bot)), fWF K d])
    (x := h) (y := d) (φ := .imp (fWF K h) (.imp (.eq d h) .bot))
    (by simp [FOFormula.hasBound, fWF_hasBound hh])
    (by simp [FOFormula.hasBound, fWF_hasBound hd]) ND.hyp0
  simp only [FOFormula.subst, fWF_subst_self d hh, ite_self] at he
  exact .impE (.impE he ND.hyp1) (.eqRefl d)

end ConjectureMachines.Semantics.Zf173
