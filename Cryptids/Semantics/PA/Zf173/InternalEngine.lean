/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalND

/-!
# Internal Proof-Transformation Engine (`(R)` Renaming, Leibniz, `(S)` Substitution, Alpha-Cleaning)

This module provides the five core proof-transformation operations inside arbitrary models
`PAM M` over `NDProvA`:

1. `ndProvA_mapAx` — axiom-predicate translation.
2. `ndProvA_freshAlpha` — every formula is `NDProvA`-equivalent to `freshAlphaA B φ`
   (pushing all bound variables above `B`).
3. **(R) `ndProvA_rename`** — renaming invariance under any injective internal renaming
   `rArg`, including `eqPred` via `fListLenA/GetA/SetA_fListRenameA`.
4. `ndProvA_leibniz` — first-order Leibniz equality congruence over `substA`, handling
   multi-variable `fPredA p xs` via single-position `eqPred` + `fListAppendA`.
5. **(S) `ndProvA_substAtom`** — fresh-context variable substitution derived cleanly from
   `ndProvA_exI`, `ndProvA_exE`, and `ndProvA_leibniz`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-! ## 1. Internal List Append (`fListAppendA`) for Multi-Slot `fPredA` Leibniz -/

section ListAppend

variable {M : Type} [PAStructure M] [PAModel M]

def listAppendStep (L : PAM M → PAM M → PAM M → Prop) (p q res : PAM M) : Prop :=
  (p = 0 ∧ res = q) ∨
  (p ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA p) q rt ∧ res = fConsA (fListHeadA p) rt)

theorem listAppendStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {p q res : PAM M}
    (hm : ∀ c' a' r', c' < p → L₁ c' a' r' → L₂ c' a' r')
    (h : listAppendStep L₁ p q res) : listAppendStep L₂ p q res := by
  rcases h with h0 | ⟨hp, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hp, rt, hm _ _ _ (fListTailA_lt hp) hrt, hr⟩

theorem listAppendStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {p q r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < p → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listAppendStep L₁ p q r₁) (h2 : listAppendStep L₂ p q r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hp, rfl⟩ | ⟨hp, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hp2, _⟩ <;> [rfl; exact absurd hp hp2]
  · rcases h2 with ⟨hp2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hp2 hp
    · rw [hd _ _ _ _ (fListTailA_lt hp) hrt1 hrt2]

noncomputable def listAppendSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listAppendStep
  mono := listAppendStep_mono
  det := listAppendStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfq := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr hfq))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
            (paFun_weaken (paFun_fListTailA hfc)) (paFun_weaken hfq) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_fConsA (paFun_weaken (paFun_fListHeadA hfc)) (paFun_proj (Fin.last 3)))))))
  step_ex p q ih := by
    by_cases hp : p = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listAppendStep) listAppendStep_mono p q q (Or.inl ⟨hp, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA p) (fListTailA_lt hp) q
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listAppendStep) listAppendStep_mono ht1 hl1 p q
          (fConsA (fListHeadA p) rt) (fListTailA_lt hp) (fun _ hl ↦ Or.inr ⟨hp, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Internal concatenation of two encoded variable lists. -/
noncomputable def fListAppendA (p q : PAM M) : PAM M :=
  (listAppendSpec M).eval p q

theorem paFun_fListAppendA {k : ℕ} {fp fq : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hq : PAFunN k fq) :
    PAFunN k (fun xs ↦ fListAppendA (fp xs) (fq xs)) :=
  (listAppendSpec M).paFun_app hp hq

@[simp] theorem fListAppendA_zero (q : PAM M) : fListAppendA (0 : PAM M) q = q := by
  have h := (listAppendSpec M).spec 0 q
  unfold fListAppendA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem fListAppendA_cons (x xs q : PAM M) :
    fListAppendA (fConsA x xs) q = fConsA x (fListAppendA xs q) := by
  have h := (listAppendSpec M).spec (fConsA x xs) q
  unfold fListAppendA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListTailA_cons] at hrt; rw [fListHeadA_cons] at hr; rw [hr, hrt]

theorem fListAppendA_assoc (p q r : PAM M) :
    fListAppendA (fListAppendA p q) r = fListAppendA p (fListAppendA q r) := by
  have hdef : PADef1 (fun p₀ : PAM M ↦ ∀ q₀ r₀ : PAM M,
      fListAppendA (fListAppendA p₀ q₀) r₀ = fListAppendA p₀ (fListAppendA q₀ r₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListAppendA (fListAppendA (xs 0) (xs 1)) (xs 2) =
          fListAppendA (xs 0) (fListAppendA (xs 1) (xs 2))) :=
      paDef_eq
        (paFun_fListAppendA (paFun_fListAppendA (paFun_proj 0) (paFun_proj 1)) (paFun_proj 2))
        (paFun_fListAppendA (paFun_proj 0) (paFun_fListAppendA (paFun_proj 1) (paFun_proj 2)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun q₀ ↦ forall_congr' fun r₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p₀ ih q₀ r₀ ↦ ?_) p q r
  by_cases hp : p₀ = 0
  · subst hp; simp
  · have hp' := fConsA_eta hp
    conv_lhs => rw [hp', fListAppendA_cons, fListAppendA_cons]
    conv_rhs => rw [hp', fListAppendA_cons]
    rw [ih (fListTailA p₀) (fListTailA_lt hp) q₀ r₀]

theorem fListLenA_fListAppendA (p q : PAM M) :
    fListLenA (fListAppendA p q) = fListLenA p + fListLenA q := by
  have hdef : PADef1 (fun p₀ : PAM M ↦ ∀ q₀ : PAM M,
      fListLenA (fListAppendA p₀ q₀) = fListLenA p₀ + fListLenA q₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListLenA (fListAppendA (xs 0) (xs 1)) = fListLenA (xs 0) + fListLenA (xs 1)) :=
      paDef_eq
        (paFun_fListLenA (paFun_fListAppendA (paFun_proj 0) (paFun_proj 1)))
        (paFun_add (paFun_fListLenA (paFun_proj 0)) (paFun_fListLenA (paFun_proj 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun q₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p₀ ih q₀ ↦ ?_) p q
  by_cases hp : p₀ = 0
  · subst hp; simp
  · have hp' := fConsA_eta hp
    conv_lhs => rw [hp', fListAppendA_cons, fListLenA_cons]
    conv_rhs => rw [hp', fListLenA_cons]
    rw [ih (fListTailA p₀) (fListTailA_lt hp) q₀]; ring

theorem fListGetA_fListAppendA_mid (p x q : PAM M) :
    fListGetA (fListAppendA p (fConsA x q)) (fListLenA p) = x := by
  have hdef : PADef1 (fun p₀ : PAM M ↦ ∀ x₀ q₀ : PAM M,
      fListGetA (fListAppendA p₀ (fConsA x₀ q₀)) (fListLenA p₀) = x₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListGetA (fListAppendA (xs 0) (fConsA (xs 1) (xs 2))) (fListLenA (xs 0)) = xs 1) :=
      paDef_eq
        (paFun_fListGetA
          (paFun_fListAppendA (paFun_proj 0) (paFun_fConsA (paFun_proj 1) (paFun_proj 2)))
          (paFun_fListLenA (paFun_proj 0)))
        (paFun_proj 1)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun q₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p₀ ih x₀ q₀ ↦ ?_) p x q
  by_cases hp : p₀ = 0
  · subst hp; simp
  · have hp' := fConsA_eta hp
    conv_lhs => rw [hp', fListAppendA_cons, fListLenA_cons, fListGetA_cons]
    have hne : fListLenA (fListTailA p₀) + 1 ≠ 0 := by
      intro heq; rw [add_eq_zero_iff_pam] at heq; exact one_ne_zero_pam heq.2
    rw [ite_eq_right hne, add_sub_cancel_right_pam]
    exact ih (fListTailA p₀) (fListTailA_lt hp) x₀ q₀

theorem fListSetA_fListAppendA_mid (p x y q : PAM M) :
    fListSetA (fListAppendA p (fConsA x q)) (fListLenA p) y = fListAppendA p (fConsA y q) := by
  have hdef : PADef1 (fun p₀ : PAM M ↦ ∀ x₀ y₀ q₀ : PAM M,
      fListSetA (fListAppendA p₀ (fConsA x₀ q₀)) (fListLenA p₀) y₀ =
        fListAppendA p₀ (fConsA y₀ q₀)) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        fListSetA (fListAppendA (xs 0) (fConsA (xs 1) (xs 3))) (fListLenA (xs 0)) (xs 2) =
          fListAppendA (xs 0) (fConsA (xs 2) (xs 3))) :=
      paDef_eq
        (paFun_fListSetA
          (paFun_fListAppendA (paFun_proj 0) (paFun_fConsA (paFun_proj 1) (paFun_proj 3)))
          (paFun_fListLenA (paFun_proj 0)) (paFun_proj 2))
        (paFun_fListAppendA (paFun_proj 0) (paFun_fConsA (paFun_proj 2) (paFun_proj 3)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun q₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p₀ ih x₀ y₀ q₀ ↦ ?_) p x y q
  by_cases hp : p₀ = 0
  · subst hp; simp
  · have hp' := fConsA_eta hp
    conv_lhs => rw [hp', fListAppendA_cons, fListLenA_cons, fListSetA_cons]
    conv_rhs => rw [hp', fListAppendA_cons]
    have hne : fListLenA (fListTailA p₀) + 1 ≠ 0 := by
      intro heq; rw [add_eq_zero_iff_pam] at heq; exact one_ne_zero_pam heq.2
    rw [ite_eq_right hne, add_sub_cancel_right_pam, ih (fListTailA p₀) (fListTailA_lt hp) x₀ y₀ q₀]

end ListAppend

/-! ## 2. Axiom Mapping, Congruence Combinators, and `ndProvA_freshAlpha` -/

section CongruenceAndAlpha

variable {M : Type} [PAStructure M] [PAModel M]

/-- Translate an `NDProvA Ax₁` derivation into `NDProvA Ax₂` given proofs of `Ax₁`-axioms. -/
theorem ndProvA_mapAx {Ax₁ Ax₂ : PAM M → Prop}
    (hAx₁ : PADef1 Ax₁) (hAx₂ : PADef1 Ax₂)
    (hmap : ∀ φ : PAM M, Ax₁ φ → NDProvA Ax₂ 0 φ)
    {Γ φ : PAM M} (hd : NDProvA Ax₁ Γ φ) : NDProvA Ax₂ Γ φ := by
  refine ndProvA_strong_ind hAx₁ (P := fun Γ₀ φ₀ ↦ NDProvA Ax₂ Γ₀ φ₀)
    (paDef_ndProvA hAx₂ (paFun_proj 0) (paFun_proj 1)) (fun Γ₀ φ₀ hs ↦ ?_) hd
  rcases hs with h1 | h2 | ⟨Γ', hsub, hl⟩ | ⟨ψ, χ, rfl, hl⟩ | ⟨ψ, h1, h2⟩ | ⟨ψ, rfl⟩ |
      ⟨ψ, rfl⟩ | ⟨x, ψ, rfl, hfr, hl⟩ | ⟨x, y, ψ, rfl, hbx, hby, hl⟩ | ⟨x, ψ, χ, rfl⟩ |
      ⟨x, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ |
      ⟨x, y, p, xs, idx, hidx, hget, rfl⟩
  · exact ndProvA_weaken_nil Γ₀ (hmap φ₀ h1)
  · exact ndProvA_hyp h2
  · exact ndProvA_weaken hsub hl
  · exact ndProvA_impI hl
  · exact ndProvA_impE h1 h2
  · exact ndProvA_efq Ax₂ Γ₀ ψ
  · exact ndProvA_dne Ax₂ Γ₀ ψ
  · exact ndProvA_allI hfr hl
  · exact ndProvA_allE hbx hby hl
  · exact ndProvA_allDist Ax₂ Γ₀ x ψ χ
  · exact ndProvA_eqRefl Ax₂ Γ₀ x
  · exact ndProvA_eqTrans Ax₂ Γ₀ x y z
  · exact ndProvA_eqMemL Ax₂ Γ₀ x y z
  · exact ndProvA_eqMemR Ax₂ Γ₀ x y z
  · exact ndProvA_eqPred Ax₂ Γ₀ x y p xs idx hidx hget

theorem ndProvA_eqSym {Ax : PAM M → Prop} (Γ x y : PAM M) :
    NDProvA Ax Γ (fImpA (fEqA x y) (fEqA y x)) :=
  ndProvA_impI (ndProvA_impE
    (ndProvA_impE (ndProvA_eqTrans Ax _ x y x) (ndProvA_hyp (ctxMemA_head _ Γ)))
    (ndProvA_eqRefl Ax _ x))

theorem ndProvA_iffRefl (Ax : PAM M → Prop) (Γ φ : PAM M) :
    NDProvA Ax Γ (fIffA φ φ) :=
  ndProvA_iffI (ndProvA_id Ax Γ φ) (ndProvA_id Ax Γ φ)

theorem ndProvA_iffSym {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fIffA ψ φ) :=
  ndProvA_iffI (ndProvA_iffE2 h) (ndProvA_iffE1 h)

theorem ndProvA_iffTrans {Ax : PAM M → Prop} {Γ φ ψ χ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ ψ)) (h2 : NDProvA Ax Γ (fIffA ψ χ)) :
    NDProvA Ax Γ (fIffA φ χ) := by
  refine ndProvA_iffI (ndProvA_impI ?_) (ndProvA_impI ?_)
  · exact ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) (ndProvA_iffE1 h2))
      (ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) (ndProvA_iffE1 h1))
        (ndProvA_hyp (ctxMemA_head _ Γ)))
  · exact ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) (ndProvA_iffE2 h1))
      (ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) (ndProvA_iffE2 h2))
        (ndProvA_hyp (ctxMemA_head _ Γ)))

theorem ndProvA_impCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (hφ : NDProvA Ax Γ (fIffA φ₁ φ₂)) (hψ : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fImpA φ₁ ψ₁) (fImpA φ₂ ψ₂)) := by
  refine ndProvA_iffI (ndProvA_impI (ndProvA_impI ?_)) (ndProvA_impI (ndProvA_impI ?_))
  · have hw := ctxSubsetA_trans (ctxSubsetA_cons_tail (fImpA φ₁ ψ₁) Γ) (ctxSubsetA_cons_tail φ₂ _)
    have hφ₂₁ := ndProvA_weaken hw (ndProvA_iffE2 hφ)
    have hψ₁₂ := ndProvA_weaken hw (ndProvA_iffE1 hψ)
    exact ndProvA_impE hψ₁₂ (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ)))
      (ndProvA_impE hφ₂₁ (ndProvA_hyp (ctxMemA_head _ _))))
  · have hw := ctxSubsetA_trans (ctxSubsetA_cons_tail (fImpA φ₂ ψ₂) Γ) (ctxSubsetA_cons_tail φ₁ _)
    have hφ₁₂ := ndProvA_weaken hw (ndProvA_iffE1 hφ)
    have hψ₂₁ := ndProvA_weaken hw (ndProvA_iffE2 hψ)
    exact ndProvA_impE hψ₂₁ (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ)))
      (ndProvA_impE hφ₁₂ (ndProvA_hyp (ctxMemA_head _ _))))

theorem ndProvA_allCongr {Ax : PAM M → Prop} {Γ x φ₁ φ₂ : PAM M}
    (hfr : CtxFreshA x Γ) (hφ : NDProvA Ax Γ (fIffA φ₁ φ₂)) :
    NDProvA Ax Γ (fIffA (fAllA x φ₁) (fAllA x φ₂)) := by
  have h1 : NDProvA Ax Γ (fImpA (fAllA x φ₁) (fAllA x φ₂)) :=
    ndProvA_impE (ndProvA_allDist Ax Γ x φ₁ φ₂) (ndProvA_allI hfr (ndProvA_iffE1 hφ))
  have h2 : NDProvA Ax Γ (fImpA (fAllA x φ₂) (fAllA x φ₁)) :=
    ndProvA_impE (ndProvA_allDist Ax Γ x φ₂ φ₁) (ndProvA_allI hfr (ndProvA_iffE2 hφ))
  exact ndProvA_iffI h1 h2

/-- Every formula `φ` is `NDProvA Ax`-equivalent to `freshAlphaA B φ` whenever `freshVarA φ ≤ B`. -/
theorem ndProvA_freshAlpha {Ax : PAM M → Prop} (hAx : PADef1 Ax) (Γ B φ : PAM M)
    (hB : freshVarA φ ≤ B) : NDProvA Ax Γ (fIffA φ (freshAlphaA B φ)) := by
  refine ndProvA_weaken_nil Γ ?_
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M,
      freshVarA φ₀ ≤ B₀ → NDProvA Ax 0 (fIffA φ₀ (freshAlphaA B₀ φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        freshVarA (xs 0) ≤ xs 1 →
          NDProvA Ax 0 (fIffA (xs 0) (freshAlphaA (xs 1) (xs 0)))) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
        (paDef_ndProvA hAx (paFun_const 0)
          (paFun_fIffA (paFun_proj 0) (paFun_freshAlphaA (paFun_proj 1) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ hle ↦ ?_) φ B hB
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]; exact ndProvA_iffRefl Ax 0 c
  · rw [h, freshAlphaA_eq]; exact ndProvA_iffRefl Ax 0 _
  · rw [h, freshAlphaA_mem]; exact ndProvA_iffRefl Ax 0 _
  · rw [h, freshAlphaA_pred]; exact ndProvA_iffRefl Ax 0 _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    have hstep : NDProvA Ax 0 (fIffA (fImpA (fArg1A c) (fArg2A c))
        (freshAlphaA B₀ (fImpA (fArg1A c) (fArg2A c)))) := by
      rw [freshAlphaA_imp]
      exact ndProvA_impCongr (ih _ hlt₁ B₀ hle.1)
        (ih _ hlt₂ _ (le_trans hle.2 (le_freshAlphaNextA B₀ _)))
    rwa [← h] at hstep
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    let x := fArg1A c
    let body := fArg2A c
    let y := freshAlphaNextA B₀ body
    let body' := freshAlphaA B₀ body
    have hbody_iff : NDProvA Ax 0 (fIffA body body') := ih body hlt₂ B₀ hle.2
    have hcongr : NDProvA Ax 0 (fIffA (fAllA x body) (fAllA x body')) :=
      ndProvA_allCongr (ctxFreshA_zero x) hbody_iff
    have hxB : x < B₀ := lt_of_lt_of_le (lt_succ_self_pam x) hle.1
    have halp : NDProvA Ax 0 (fIffA (fAllA x body') (fAllA y (substA x y body'))) :=
      ndProvA_alphaRename 0 x y body'
        (hasBoundA_freshAlphaA_lt hxB)
        (hasBoundA_freshAlphaA_ge le_rfl)
        (usesVarA_freshAlphaA_ge hle.2 le_rfl)
    have hstep : NDProvA Ax 0 (fIffA (fAllA x body) (freshAlphaA B₀ (fAllA x body))) := by
      rw [freshAlphaA_all]
      exact ndProvA_iffTrans hcongr halp
    rwa [← h] at hstep

end CongruenceAndAlpha

/-! ## 3. `(R)` Renaming Invariance (`ndProvA_rename`) -/

section Renaming

variable {M : Type} [PAStructure M] [PAModel M]

/-- **(R) Renaming invariance** inside `PAM M`: any `NDProvA Ax₁ Γ φ` maps via `renameA rArg`
to `NDProvA Ax₂ (ctxMapRenameA rArg Γ) (renameA rArg φ)` provided every `Ax₁`-axiom renames
into `NDProvA Ax₂ 0`. -/
theorem ndProvA_rename {Ax₁ Ax₂ : PAM M → Prop}
    (hAx₁ : PADef1 Ax₁) (hAx₂ : PADef1 Ax₂)
    (hax : ∀ rArg φ : PAM M, Ax₁ φ → NDProvA Ax₂ 0 (renameA rArg φ))
    (rArg Γ φ : PAM M) (hd : NDProvA Ax₁ Γ φ) :
    NDProvA Ax₂ (ctxMapRenameA rArg Γ) (renameA rArg φ) := by
  refine ndProvA_strong_ind hAx₁
    (P := fun Γ₀ φ₀ ↦ ∀ r₀ : PAM M, NDProvA Ax₂ (ctxMapRenameA r₀ Γ₀) (renameA r₀ φ₀))
    ?_ (fun Γ₀ φ₀ hs r₀ ↦ ?_) hd rArg
  · have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        NDProvA Ax₂ (ctxMapRenameA (xs 2) (xs 0)) (renameA (xs 2) (xs 1))) :=
      paDef_ndProvA hAx₂
        (paFun_ctxMapRenameA (paFun_proj 2) (paFun_proj 0))
        (paFun_renameA (paFun_proj 2) (paFun_proj 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun r₀ ↦ ?_
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  rcases hs with h1 | h2 | ⟨Γ', hsub, hl⟩ | ⟨ψ, χ, rfl, hl⟩ | ⟨ψ, h1, h2⟩ | ⟨ψ, rfl⟩ |
      ⟨ψ, rfl⟩ | ⟨x, ψ, rfl, hfr, hl⟩ | ⟨x, y, ψ, rfl, hbx, hby, hl⟩ | ⟨x, ψ, χ, rfl⟩ |
      ⟨x, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ |
      ⟨x, y, p, xs, idx, hidx, hget, rfl⟩
  · exact ndProvA_weaken_nil _ (hax r₀ φ₀ h1)
  · exact ndProvA_hyp ((ctxMemA_ctxMapRenameA_iff r₀ (renameA r₀ φ₀) Γ₀).mpr ⟨φ₀, h2, rfl⟩)
  · exact ndProvA_weaken (ctxSubsetA_ctxMapRenameA hsub) (hl r₀)
  · rw [renameA_imp]
    refine ndProvA_impI ?_
    rw [← ctxMapRenameA_cons]
    exact hl r₀
  · have h1' := h1 r₀
    rw [renameA_imp] at h1'
    exact ndProvA_impE h1' (h2 r₀)
  · rw [renameA_imp, renameA_bot]
    exact ndProvA_efq Ax₂ _ _
  · simp only [fNegA, renameA_imp, renameA_bot]
    exact ndProvA_dne Ax₂ _ _
  · rw [renameA_all]
    exact ndProvA_allI (ctxFreshA_ctxMapRenameA hfr) (hl r₀)
  · rw [renameA_substA]
    have hbx' : hasBoundA (rEval r₀ x) (renameA r₀ ψ) = 0 := by rw [hasBoundA_renameA]; exact hbx
    have hby' : hasBoundA (rEval r₀ y) (renameA r₀ ψ) = 0 := by rw [hasBoundA_renameA]; exact hby
    have hl' := hl r₀
    rw [renameA_all] at hl'
    exact ndProvA_allE hbx' hby' hl'
  · simp only [renameA_imp, renameA_all]
    exact ndProvA_allDist Ax₂ _ _ _ _
  · rw [renameA_eq]; exact ndProvA_eqRefl Ax₂ _ _
  · simp only [renameA_imp, renameA_eq]; exact ndProvA_eqTrans Ax₂ _ _ _ _
  · simp only [renameA_imp, renameA_eq, renameA_mem]; exact ndProvA_eqMemL Ax₂ _ _ _ _
  · simp only [renameA_imp, renameA_eq, renameA_mem]; exact ndProvA_eqMemR Ax₂ _ _ _ _
  · simp only [renameA_imp, renameA_eq, renameA_pred]
    rw [← fListSetA_fListRenameA r₀ xs idx y]
    exact ndProvA_eqPred Ax₂ _ (rEval r₀ x) (rEval r₀ y) p (fListRenameA r₀ xs) idx
      (by rw [fListLenA_fListRenameA]; exact hidx)
      (by rw [fListGetA_fListRenameA hidx, hget])

end Renaming

/-! ## 4. Leibniz Equality Congruence (`ndProvA_leibniz`) and `(S)` Variable Substitution -/

section LeibnizAndSubst

variable {M : Type} [PAStructure M] [PAModel M]

private theorem ndProvA_leibniz_pred_aux {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (p x y z prefix₀ ys : PAM M) :
    NDProvA Ax 0 (fImpA (fEqA y z)
      (fImpA (fPredA p (fListAppendA prefix₀ (fListSubstA x y ys)))
             (fPredA p (fListAppendA prefix₀ (fListSubstA x z ys))))) := by
  have hdef : PADef1 (fun ys₀ : PAM M ↦ ∀ p₀ x₀ y₀ z₀ pref₀ : PAM M,
      NDProvA Ax 0 (fImpA (fEqA y₀ z₀)
        (fImpA (fPredA p₀ (fListAppendA pref₀ (fListSubstA x₀ y₀ ys₀)))
               (fPredA p₀ (fListAppendA pref₀ (fListSubstA x₀ z₀ ys₀)))))) := by
    have hbody : PADefN 6 (fun xs : Fin 6 → PAM M ↦
        NDProvA Ax 0 (fImpA (fEqA (xs 3) (xs 4))
          (fImpA (fPredA (xs 1) (fListAppendA (xs 5) (fListSubstA (xs 2) (xs 3) (xs 0))))
                 (fPredA (xs 1) (fListAppendA (xs 5) (fListSubstA (xs 2) (xs 4) (xs 0))))))) :=
      paDef_ndProvA hAx (paFun_const 0)
        (paFun_fImpA (paFun_fEqA (paFun_proj 3) (paFun_proj 4))
          (paFun_fImpA
            (paFun_fPredA (paFun_proj 1)
              (paFun_fListAppendA (paFun_proj 5) (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
                (paFun_proj 0))))
            (paFun_fPredA (paFun_proj 1)
              (paFun_fListAppendA (paFun_proj 5) (paFun_fListSubstA (paFun_proj 2) (paFun_proj 4)
                (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦
      ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))
    refine forall_congr' fun p₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦
      forall_congr' fun z₀ ↦ forall_congr' fun pref₀ ↦ ?_
    rw [show (0 : Fin 6) =
      (((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 6) = ((((Fin.last 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 6) = (((Fin.last 2).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 6) = ((Fin.last 3).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 6) = (Fin.last 4).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 6) = Fin.last 5 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun ys₀ ih p₀ x₀ y₀ z₀ pref₀ ↦ ?_) ys p x y z prefix₀
  by_cases h0 : ys₀ = 0
  · subst h0
    simp only [fListSubstA_zero]
    exact ndProvA_impI (ndProvA_id Ax _ _)
  · have heta := fConsA_eta h0
    let u := fListHeadA ys₀
    let us := fListTailA ys₀
    have hlt := fListTailA_lt h0
    by_cases hux : u = x₀
    · refine ndProvA_impI (ndProvA_impI ?_)
      let Γ := fConsA (fPredA p₀ (fListAppendA pref₀ (fListSubstA x₀ y₀ ys₀)))
        (fConsA (fEqA y₀ z₀) 0)
      have heq : NDProvA Ax Γ (fEqA y₀ z₀) :=
        ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0))
      have hp1 : NDProvA Ax Γ (fPredA p₀ (fListAppendA pref₀ (fListSubstA x₀ y₀ ys₀))) :=
        ndProvA_hyp (ctxMemA_head _ _)
      have hmid_eq : fListAppendA pref₀ (fListSubstA x₀ y₀ ys₀) =
          fListAppendA pref₀ (fConsA y₀ (fListSubstA x₀ y₀ us)) := by
        conv_lhs => rw [heta, fListSubstA_cons, ite_eq_left hux]
      rw [hmid_eq] at hp1
      have hidx_lt :
        fListLenA pref₀ < fListLenA (fListAppendA pref₀ (fConsA y₀ (fListSubstA x₀ y₀ us))) := by
        rw [fListLenA_fListAppendA, fListLenA_cons]
        exact ⟨fListLenA (fListSubstA x₀ y₀ us), by ring⟩
      have hstep1 := ndProvA_eqPred Ax Γ y₀ z₀ p₀
        (fListAppendA pref₀ (fConsA y₀ (fListSubstA x₀ y₀ us))) (fListLenA pref₀)
        hidx_lt (fListGetA_fListAppendA_mid pref₀ y₀ _)
      rw [fListSetA_fListAppendA_mid] at hstep1
      have hp2 : NDProvA Ax Γ (fPredA p₀ (fListAppendA pref₀ (fConsA z₀ (fListSubstA x₀ y₀ us)))) :=
        ndProvA_impE (ndProvA_impE hstep1 heq) hp1
      have hassoc₁ : fListAppendA pref₀ (fConsA z₀ (fListSubstA x₀ y₀ us)) =
          fListAppendA (fListAppendA pref₀ (fConsA z₀ 0)) (fListSubstA x₀ y₀ us) := by
        rw [fListAppendA_assoc, fListAppendA_cons, fListAppendA_zero]
      have hassoc₂ : fListAppendA pref₀ (fListSubstA x₀ z₀ ys₀) =
          fListAppendA (fListAppendA pref₀ (fConsA z₀ 0)) (fListSubstA x₀ z₀ us) := by
        conv_lhs => rw [heta, fListSubstA_cons, ite_eq_left hux]
        rw [fListAppendA_assoc, fListAppendA_cons, fListAppendA_zero]
      rw [hassoc₁] at hp2
      rw [hassoc₂]
      have htail := ndProvA_weaken_nil Γ
        (ih us hlt p₀ x₀ y₀ z₀ (fListAppendA pref₀ (fConsA z₀ 0)))
      exact ndProvA_impE (ndProvA_impE htail heq) hp2
    · have h1 : fListAppendA pref₀ (fListSubstA x₀ y₀ ys₀) =
          fListAppendA (fListAppendA pref₀ (fConsA u 0)) (fListSubstA x₀ y₀ us) := by
        conv_lhs => rw [heta, fListSubstA_cons, ite_eq_right hux]
        rw [fListAppendA_assoc, fListAppendA_cons, fListAppendA_zero]
      have h2 : fListAppendA pref₀ (fListSubstA x₀ z₀ ys₀) =
          fListAppendA (fListAppendA pref₀ (fConsA u 0)) (fListSubstA x₀ z₀ us) := by
        conv_lhs => rw [heta, fListSubstA_cons, ite_eq_right hux]
        rw [fListAppendA_assoc, fListAppendA_cons, fListAppendA_zero]
      rw [h1, h2]
      exact ih us hlt p₀ x₀ y₀ z₀ (fListAppendA pref₀ (fConsA u 0))

/-- Leibniz equality congruence over `substA x · φ`:
`Γ ⊢ (y = z) → (φ[x := y] → φ[x := z])` whenever `x, y, z` are not bound in `φ`. -/
theorem ndProvA_leibniz {Ax : PAM M → Prop} (hAx : PADef1 Ax) (Γ x y z φ : PAM M)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) (hbz : hasBoundA z φ = 0) :
    NDProvA Ax Γ (fImpA (fEqA y z) (fImpA (substA x y φ) (substA x z φ))) := by
  refine ndProvA_weaken_nil Γ ?_
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M,
      hasBoundA x₀ φ₀ = 0 → hasBoundA y₀ φ₀ = 0 → hasBoundA z₀ φ₀ = 0 →
      NDProvA Ax 0 (fImpA (fEqA y₀ z₀) (fImpA (substA x₀ y₀ φ₀) (substA x₀ z₀ φ₀)))) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        hasBoundA (xs 1) (xs 0) = 0 → hasBoundA (xs 2) (xs 0) = 0 →
        hasBoundA (xs 3) (xs 0) = 0 →
        NDProvA Ax 0 (fImpA (fEqA (xs 2) (xs 3))
          (fImpA (substA (xs 1) (xs 2) (xs 0)) (substA (xs 1) (xs 3) (xs 0))))) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
          (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
            (paDef_ndProvA hAx (paFun_const 0)
              (paFun_fImpA (paFun_fEqA (paFun_proj 2) (paFun_proj 3))
                (paFun_fImpA
                  (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))
                  (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0)))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ z₀ hx hy hz ↦ ?_) φ x y z hbx hby hbz
  rcases fCasesA c with htag0 | h | h | h | h | h
  · rw [substA_of_fTag_zero htag0, substA_of_fTag_zero htag0]
    exact ndProvA_impI (ndProvA_id Ax (fConsA (fEqA y₀ z₀) 0) c)
  · rw [h, substA_eq, substA_eq]
    refine ndProvA_impI (ndProvA_impI ?_)
    let Δ := fConsA (fEqA (if fArg1A c = x₀ then y₀ else fArg1A c)
        (if fArg2A c = x₀ then y₀ else fArg2A c))
      (fConsA (fEqA y₀ z₀) 0)
    have heq : NDProvA Ax Δ (fEqA y₀ z₀) :=
      ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0))
    have hhyp : NDProvA Ax Δ (fEqA (if fArg1A c = x₀ then y₀ else fArg1A c)
        (if fArg2A c = x₀ then y₀ else fArg2A c)) :=
      ndProvA_hyp (ctxMemA_head _ _)
    have hleft : NDProvA Ax Δ (fEqA (if fArg1A c = x₀ then y₀ else fArg1A c)
        (if fArg1A c = x₀ then z₀ else fArg1A c)) := by
      by_cases ha : fArg1A c = x₀
      · rw [ite_eq_left ha, ite_eq_left ha]; exact heq
      · rw [ite_eq_right ha, ite_eq_right ha]; exact ndProvA_eqRefl Ax Δ _
    have hmid : NDProvA Ax Δ (fEqA (if fArg1A c = x₀ then z₀ else fArg1A c)
        (if fArg2A c = x₀ then y₀ else fArg2A c)) :=
      ndProvA_impE (ndProvA_impE (ndProvA_eqTrans Ax Δ _ _ _) hleft) hhyp
    have hright : NDProvA Ax Δ (fEqA (if fArg2A c = x₀ then y₀ else fArg2A c)
        (if fArg2A c = x₀ then z₀ else fArg2A c)) := by
      by_cases hb : fArg2A c = x₀
      · rw [ite_eq_left hb, ite_eq_left hb]; exact heq
      · rw [ite_eq_right hb, ite_eq_right hb]; exact ndProvA_eqRefl Ax Δ _
    have hmid_sym : NDProvA Ax Δ (fEqA (if fArg2A c = x₀ then y₀ else fArg2A c)
        (if fArg1A c = x₀ then z₀ else fArg1A c)) :=
      ndProvA_impE (ndProvA_eqSym Δ _ _) hmid
    have hres_sym := ndProvA_impE (ndProvA_impE (ndProvA_eqTrans Ax Δ _ _ _) hright) hmid_sym
    exact ndProvA_impE (ndProvA_eqSym Δ _ _) hres_sym
  · rw [h, substA_mem, substA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
      refine ndProvA_impI (ndProvA_impI ?_)
      let Δ := fConsA (fMemA y₀ y₀) (fConsA (fEqA y₀ z₀) 0)
      have heq : NDProvA Ax Δ (fEqA y₀ z₀) := ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0))
      have hhyp : NDProvA Ax Δ (fMemA y₀ y₀) := ndProvA_hyp (ctxMemA_head _ _)
      have h1 := ndProvA_impE (ndProvA_impE (ndProvA_eqMemL Ax Δ y₀ z₀ y₀) heq) hhyp
      exact ndProvA_impE (ndProvA_impE (ndProvA_eqMemR Ax Δ y₀ z₀ z₀) heq) h1
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
      refine ndProvA_impI (ndProvA_impI ?_)
      exact ndProvA_impE (ndProvA_impE (ndProvA_eqMemL Ax _ y₀ z₀ (fArg2A c))
        (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0)))) (ndProvA_hyp (ctxMemA_head _ _))
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
      refine ndProvA_impI (ndProvA_impI ?_)
      exact ndProvA_impE (ndProvA_impE (ndProvA_eqMemR Ax _ y₀ z₀ (fArg1A c))
        (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0)))) (ndProvA_hyp (ctxMemA_head _ _))
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
      exact ndProvA_impI (ndProvA_id Ax _ _)
  · rw [h, substA_pred, substA_pred]
    have hpred := ndProvA_leibniz_pred_aux hAx (fArg1A c) x₀ y₀ z₀ 0 (fArg2A c)
    simpa only [fListAppendA_zero] using hpred
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hx hy hz
    rw [h, substA_imp, substA_imp]
    have h1 := ih _ hlt₁ x₀ z₀ y₀ hx.1 hz.1 hy.1
    have h2 := ih _ hlt₂ x₀ y₀ z₀ hx.2 hy.2 hz.2
    refine ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))
    let Δ := fConsA (substA x₀ z₀ (fArg1A c))
      (fConsA (fImpA (substA x₀ y₀ (fArg1A c)) (substA x₀ y₀ (fArg2A c)))
        (fConsA (fEqA y₀ z₀) 0))
    have heq : NDProvA Ax Δ (fEqA y₀ z₀) :=
      ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_head _ 0)))
    have hzy : NDProvA Ax Δ (fEqA z₀ y₀) :=
      ndProvA_impE (ndProvA_eqSym Δ y₀ z₀) heq
    have ha : NDProvA Ax Δ (substA x₀ y₀ (fArg1A c)) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Δ h1) hzy)
        (ndProvA_hyp (ctxMemA_head _ _))
    have hb : NDProvA Ax Δ (substA x₀ y₀ (fArg2A c)) :=
      ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _))) ha
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Δ h2) heq) hb
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hx hy hz
    have hsub : NDProvA Ax 0 (fImpA (fEqA y₀ z₀)
        (fImpA (substA x₀ y₀ (fArg2A c)) (substA x₀ z₀ (fArg2A c)))) :=
      ih _ hlt₂ x₀ y₀ z₀ hx.2 hy.2 hz.2
    rw [h, substA_all, substA_all, ite_eq_right hx.1.symm, ite_eq_right hx.1.symm]
    refine ndProvA_impI ?_
    have hfr : CtxFreshA (fArg1A c) (fConsA (fEqA y₀ z₀) 0) := by
      rw [ctxFreshA_cons_iff]
      refine ⟨?_, ctxFreshA_zero _⟩
      simp [hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, hy.1.symm, hz.1.symm]
    have hall := ndProvA_allI hfr (ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ 0) hsub)
      (ndProvA_hyp (ctxMemA_head _ 0)))
    exact ndProvA_impE (ndProvA_allDist Ax _ (fArg1A c) _ _) hall

theorem ndProvA_leibniz_iff {Ax : PAM M → Prop} (hAx : PADef1 Ax) (Γ x y z φ : PAM M)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) (hbz : hasBoundA z φ = 0) :
    NDProvA Ax Γ (fImpA (fEqA y z) (fIffA (substA x y φ) (substA x z φ))) := by
  refine ndProvA_impI ?_
  have heq : NDProvA Ax (fConsA (fEqA y z) Γ) (fEqA y z) := ndProvA_hyp (ctxMemA_head _ Γ)
  have heq' : NDProvA Ax (fConsA (fEqA y z) Γ) (fEqA z y) :=
    ndProvA_impE (ndProvA_eqSym _ y z) heq
  exact ndProvA_iffI
    (ndProvA_impE (ndProvA_leibniz hAx _ x y z φ hbx hby hbz) heq)
    (ndProvA_impE (ndProvA_leibniz hAx _ x z y φ hbx hbz hby) heq')

/-- **(S) Variable substitution**: if `x` is not free in `Γ` and `x, y` are not bound in `φ`,
then `NDProvA Ax Γ φ` implies `NDProvA Ax Γ (substA x y φ)`. -/
theorem ndProvA_substAtom {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {Γ x y φ : PAM M} (hfrΓ : CtxFreshA x Γ)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (hd : NDProvA Ax Γ φ) : NDProvA Ax Γ (substA x y φ) := by
  by_cases hxy : x = y
  · subst hxy; rwa [substA_self]
  · have hex : NDProvA Ax Γ (fExA x (fEqA x y)) := by
      have hrefl : NDProvA Ax Γ (substA x y (fEqA x y)) := by
        rw [substA_eq, ite_eq_left rfl, ite_eq_right (Ne.symm hxy)]
        exact ndProvA_eqRefl Ax Γ y
      exact ndProvA_exI (by simp) (by simp) hrefl
    have hbody : NDProvA Ax (fConsA (fEqA x y) Γ) (substA x y φ) := by
      have hleib := ndProvA_leibniz hAx (fConsA (fEqA x y) Γ) x x y φ hbx hbx hby
      rw [substA_self] at hleib
      exact ndProvA_impE (ndProvA_impE hleib (ndProvA_hyp (ctxMemA_head _ Γ)))
        (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) hd)
    exact ndProvA_exE hfrΓ (hasFreeA_substA_self hxy hby) hex hbody

end LeibnizAndSubst

end ConjectureMachines.Semantics.PA.Zf173
