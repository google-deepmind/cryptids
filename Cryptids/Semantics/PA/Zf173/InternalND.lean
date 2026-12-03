/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalFOLTransform

/-!
# Internal 15-Rule Natural Deduction Inside Arbitrary `PAModel`s (`InternalND`)

Defines Gödel `β`-coded sequent natural deduction derivations `NDProvA Ax Γ φ` inside `PAM M`
for any `[PAStructure M] [PAModel M]` and any `PA`-definable axiom predicate `Ax : PAM M → Prop`:

- Contexts `Γ` as `fNilA / fConsA` formula-code lists (`ctxMemA`, `CtxSubsetA`, `CtxFreshA`,
  `ctxMapRenameA`).
- Derived connectives (`fNegA`, `fOrA`, `fAndA`, `fIffA`, `fExA`) and internal `ZFAxA`.
- 15-rule `NDStepA` (`ax`, `hyp`, `weaken`, `impI`, `impE`, `efq`, `dne`, `allI`, `allE`,
  `allDist`, `eqRefl`, `eqTrans`, `eqMemL`, `eqMemR`, `eqPred`), `IsNDTraceA`, `NDProvA`.
- Closure lemmas for all 15 rules plus derived helpers (`ndProvA_cut`, `ndProvA_alphaRename`, ...).
- Generic first-order structural induction principle `ndProvA_strong_ind`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-! ## 1. Definability Substitution Helpers (`paDef_subst1`, `paDef_subst2`) -/

section DefHelpers

variable {M : Type} [PAStructure M] [PAModel M]

-- Private `PAFormula` variable-renaming helpers mirroring
-- `Cryptids/Semantics/PA/Arithmetic.lean`.
private def renameAllTerm'' (σ : ℕ → ℕ) : PATerm → PATerm
  | .var x => .var (σ x)
  | .zero => .zero
  | .succ t => .succ (renameAllTerm'' σ t)
  | .add t₁ t₂ => .add (renameAllTerm'' σ t₁) (renameAllTerm'' σ t₂)
  | .mul t₁ t₂ => .mul (renameAllTerm'' σ t₁) (renameAllTerm'' σ t₂)

private def renameAllFormula'' (σ : ℕ → ℕ) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (renameAllTerm'' σ t₁) (renameAllTerm'' σ t₂)
  | .and φ ψ => .and (renameAllFormula'' σ φ) (renameAllFormula'' σ ψ)
  | .or φ ψ => .or (renameAllFormula'' σ φ) (renameAllFormula'' σ ψ)
  | .imp φ ψ => .imp (renameAllFormula'' σ φ) (renameAllFormula'' σ ψ)
  | .all x φ => .all (σ x) (renameAllFormula'' σ φ)
  | .ex x φ => .ex (σ x) (renameAllFormula'' σ φ)

omit [PAModel M] in
private theorem evalIn_renameAllTerm'' (σ : ℕ → ℕ) (u : ℕ → PAM M) (t : PATerm) :
    PATerm.evalIn u (renameAllTerm'' σ t) = PATerm.evalIn (u ∘ σ) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

omit [PAModel M] in
private theorem holdsIn_renameAllFormula'' {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (u : ℕ → PAM M) (φ : PAFormula) :
    PAFormula.HoldsIn u (renameAllFormula'' σ φ) ↔ PAFormula.HoldsIn (u ∘ σ) φ := by
  induction φ generalizing u with
  | bot => exact Iff.rfl
  | eq _ _ => simp only [renameAllFormula'', PAFormula.HoldsIn, evalIn_renameAllTerm'']
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ u) (ih₂ u)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ u) (ih₂ u)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ u) (ih₂ u)
  | all x φ ih =>
    simp only [renameAllFormula'', PAFormula.HoldsIn]
    refine forall_congr' fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]
  | ex x φ ih =>
    simp only [renameAllFormula'', PAFormula.HoldsIn]
    refine exists_congr fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]

omit [PAStructure M] [PAModel M] in
private theorem paEnv_lt'' {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : x < k) :
    paEnv v args x = args ⟨x, h⟩ :=
  dite_eq_left h

omit [PAStructure M] [PAModel M] in
private theorem paEnv_ge'' {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : ¬ x < k) :
    paEnv v args x = v x :=
  dite_eq_right h

omit [PAModel M] in
theorem paDef_subst1 {P : PAM M → Prop} (hP : PADef1 P) {k : ℕ}
    {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs ↦ P (f xs)) := by
  rcases hP with ⟨φ, v, hφ⟩
  let σ : ℕ → ℕ := fun | 0 => k | j + 1 => j + (k + 1)
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    match x, y with
    | 0, 0 => rfl
    | 0, m + 1 => simp [σ] at hxy; omega
    | m + 1, 0 => simp [σ] at hxy; omega
    | m + 1, n + 1 => simp [σ] at hxy; omega
  let v' : ℕ → PAM M := fun z ↦ v (z - k)
  have hlast : PADefN (k + 1) (fun ys : Fin (k + 1) → PAM M ↦ P (ys (Fin.last k))) := by
    refine ⟨renameAllFormula'' σ φ, v', fun ys ↦ ?_⟩
    rw [holdsIn_renameAllFormula'' hσ_inj]
    let args1 : Fin 1 → PAM M := fun _ ↦ ys (Fin.last k)
    have hcon : PAFormula.HoldsIn (paEnv v' ys ∘ σ) φ ↔ PAFormula.HoldsIn (paEnv v args1) φ := by
      refine holdsIn_congr fun z _ ↦ ?_
      match z with
      | 0 =>
        simp only [Function.comp_apply, σ]
        rw [paEnv_lt'' _ _ (Nat.lt_succ_self k), paEnv_lt'' _ _ (by decide : 0 < 1)]
        rfl
      | m + 1 =>
        simp only [Function.comp_apply, σ]
        have h1 : ¬ (m + (k + 1) < k + 1) := by omega
        have h2 : ¬ (m + 1 < 1) := by omega
        rw [paEnv_ge'' _ _ h1, paEnv_ge'' _ _ h2]
        dsimp only [v']; congr 1; omega
    exact hcon.trans (hφ args1)
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_and hf hlast))
  constructor
  · rintro ⟨a, ha, hPa⟩
    rw [Fin.snoc_last, Fin.init_snoc] at ha
    rw [Fin.snoc_last] at hPa
    rwa [← ha]
  · intro hPf
    refine ⟨f xs, ?_, ?_⟩
    · rw [Fin.snoc_last, Fin.init_snoc]
    · rw [Fin.snoc_last]; exact hPf

omit [PAModel M] in
theorem paDef_subst2 {P : PAM M → PAM M → Prop}
    (hP : PADefN 2 (fun xs : Fin 2 → PAM M ↦ P (xs 0) (xs 1)))
    {k : ℕ} {f₁ f₂ : (Fin k → PAM M) → PAM M}
    (hf₁ : PAFunN k f₁) (hf₂ : PAFunN k f₂) :
    PADefN k (fun xs ↦ P (f₁ xs) (f₂ xs)) := by
  rcases hP with ⟨φ, v, hφ⟩
  let σ : ℕ → ℕ := fun | 0 => k | 1 => k + 1 | j + 2 => j + (k + 2)
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    match x, y with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => simp [σ] at hxy
    | 1, 0 => simp [σ] at hxy
    | 0, m + 2 | 1, m + 2 | m + 2, 0 | m + 2, 1 | m + 2, _ + 2 => simp [σ] at hxy; omega
  let v' : ℕ → PAM M := fun z ↦ v (z - k)
  have htail : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
      P (zs (Fin.last k).castSucc) (zs (Fin.last (k + 1)))) := by
    refine ⟨renameAllFormula'' σ φ, v', fun zs ↦ ?_⟩
    rw [holdsIn_renameAllFormula'' hσ_inj]
    let args2 : Fin 2 → PAM M :=
      fun j ↦ match j with | ⟨0, _⟩ => zs (Fin.last k).castSucc | ⟨1, _⟩ => zs (Fin.last (k + 1))
    have hcon : PAFormula.HoldsIn (paEnv v' zs ∘ σ) φ ↔ PAFormula.HoldsIn (paEnv v args2) φ := by
      refine holdsIn_congr fun z _ ↦ ?_
      match z with
      | 0 =>
        simp only [Function.comp_apply, σ]
        rw [paEnv_lt'' _ _ (by omega : k < k + 2), paEnv_lt'' _ _ (by decide : 0 < 2)]
        rfl
      | 1 =>
        simp only [Function.comp_apply, σ]
        rw [paEnv_lt'' _ _ (Nat.lt_succ_self (k + 1)), paEnv_lt'' _ _ (by decide : 1 < 2)]
        rfl
      | m + 2 =>
        simp only [Function.comp_apply, σ]
        have h1 : ¬ (m + (k + 2) < k + 2) := by omega
        have h2 : ¬ (m + 2 < 2) := by omega
        rw [paEnv_ge'' _ _ h1, paEnv_ge'' _ _ h2]
        dsimp only [v']; congr 1; omega
    exact hcon.trans (hφ args2)
  have h1 : PADefN (k + 1) (fun ys : Fin (k + 1) → PAM M ↦
    P (ys (Fin.last k)) (f₂ (Fin.init ys))) := by
    refine paDefN_congr (fun ys ↦ ?_) (paDef_ex (paDef_and (paFun_weaken hf₂) htail))
    constructor
    · rintro ⟨a₂, ha₂, hPa⟩
      rw [Fin.snoc_last, Fin.init_snoc] at ha₂
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hPa
      dsimp only at ha₂
      rw [← ha₂]
      exact hPa
    · intro hPy
      refine ⟨f₂ (Fin.init ys), ?_, ?_⟩
      · rw [Fin.snoc_last, Fin.init_snoc]
      · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hPy
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_and hf₁ h1))
  constructor
  · rintro ⟨a₁, ha₁, hPa⟩
    rw [Fin.snoc_last, Fin.init_snoc] at ha₁ hPa
    rwa [← ha₁]
  · intro hPx
    refine ⟨f₁ xs, ?_, ?_⟩
    · rw [Fin.snoc_last, Fin.init_snoc]
    · rw [Fin.snoc_last, Fin.init_snoc]; exact hPx

end DefHelpers

/-! ## 2. Contexts and Renaming Map on Contexts -/

section Contexts

variable {M : Type} [PAStructure M] [PAModel M]

/-- Context membership (`φ ∈ Γ`), encoded via `fListHasA φ Γ = 1`. -/
def ctxMemA (φ Γ : PAM M) : Prop := fListHasA φ Γ = 1

/-- Context inclusion `Γ ⊆ Δ`. -/
def CtxSubsetA (Γ Δ : PAM M) : Prop := ∀ φ : PAM M, ctxMemA φ Γ → ctxMemA φ Δ

/-- Variable freshness across a context: `x` is not free in any `φ ∈ Γ`. -/
def CtxFreshA (x Γ : PAM M) : Prop := ∀ φ : PAM M, ctxMemA φ Γ → hasFreeA x φ = 0

theorem paDef_ctxMemA {k : ℕ} {fφ fΓ : (Fin k → PAM M) → PAM M}
    (hφ : PAFunN k fφ) (hΓ : PAFunN k fΓ) :
    PADefN k (fun xs ↦ ctxMemA (fφ xs) (fΓ xs)) :=
  paDef_eq (paFun_fListHasA hφ hΓ) (paFun_const 1)

theorem paDef_ctxSubsetA {k : ℕ} {fΓ fΔ : (Fin k → PAM M) → PAM M}
    (hΓ : PAFunN k fΓ) (hΔ : PAFunN k fΔ) :
    PADefN k (fun xs ↦ CtxSubsetA (fΓ xs) (fΔ xs)) := by
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_ctxMemA (paFun_proj (Fin.last k)) (paFun_weaken hΓ))
    (paDef_ctxMemA (paFun_proj (Fin.last k)) (paFun_weaken hΔ))))
  simp only [Fin.snoc_last, Fin.init_snoc]; exact Iff.rfl

theorem paDef_ctxFreshA {k : ℕ} {fx fΓ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hΓ : PAFunN k fΓ) :
    PADefN k (fun xs ↦ CtxFreshA (fx xs) (fΓ xs)) := by
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_ctxMemA (paFun_proj (Fin.last k)) (paFun_weaken hΓ))
    (paDef_eq (paFun_hasFreeA (paFun_weaken hx) (paFun_proj (Fin.last k))) (paFun_const 0))))
  simp only [Fin.snoc_last, Fin.init_snoc]; exact Iff.rfl

@[simp] theorem ctxMemA_zero_iff (φ : PAM M) : ctxMemA φ 0 ↔ False := by
  simp [ctxMemA, one_ne_zero_pam.symm]

@[simp] theorem ctxMemA_cons_iff (φ ψ Γ : PAM M) :
    ctxMemA φ (fConsA ψ Γ) ↔ φ = ψ ∨ ctxMemA φ Γ := by
  unfold ctxMemA
  rw [fListHasA_cons, bOrA_eq_one_iff]
  constructor
  · rintro (hne | hΓ)
    · exact Or.inl (not_not.mp ((not_congr (bEqA_zero_iff φ ψ)).mp hne))
    · rcases fListHasA_bit φ Γ with h0 | h1
      · exact absurd h0 hΓ
      · exact Or.inr h1
  · rintro (rfl | h1)
    · exact Or.inl ((not_congr (bEqA_zero_iff φ φ)).mpr (not_not.mpr rfl))
    · exact Or.inr (by rw [h1]; exact one_ne_zero_pam)

theorem ctxMemA_head (ψ Γ : PAM M) : ctxMemA ψ (fConsA ψ Γ) :=
  (ctxMemA_cons_iff ψ ψ Γ).mpr (Or.inl rfl)

theorem ctxMemA_tail {φ ψ Γ : PAM M} (h : ctxMemA φ Γ) : ctxMemA φ (fConsA ψ Γ) :=
  (ctxMemA_cons_iff φ ψ Γ).mpr (Or.inr h)

theorem ctxSubsetA_refl (Γ : PAM M) : CtxSubsetA Γ Γ :=
  fun _ h ↦ h

theorem ctxSubsetA_trans {Γ Δ Ξ : PAM M} (h1 : CtxSubsetA Γ Δ) (h2 : CtxSubsetA Δ Ξ) :
    CtxSubsetA Γ Ξ :=
  fun φ h ↦ h2 φ (h1 φ h)

theorem ctxSubsetA_nil (Γ : PAM M) : CtxSubsetA 0 Γ :=
  fun φ h ↦ False.elim ((ctxMemA_zero_iff φ).mp h)

theorem ctxSubsetA_cons_tail (ψ Γ : PAM M) : CtxSubsetA Γ (fConsA ψ Γ) :=
  fun _ h ↦ ctxMemA_tail h

theorem ctxSubsetA_cons_cons {ψ Γ Δ : PAM M} (h : CtxSubsetA Γ Δ) :
    CtxSubsetA (fConsA ψ Γ) (fConsA ψ Δ) := by
  intro φ hmem
  rcases (ctxMemA_cons_iff φ ψ Γ).mp hmem with rfl | hΓ
  · exact ctxMemA_head φ Δ
  · exact ctxMemA_tail (h φ hΓ)

theorem ctxFreshA_zero (x : PAM M) : CtxFreshA x 0 :=
  fun φ h ↦ False.elim ((ctxMemA_zero_iff φ).mp h)

theorem ctxFreshA_cons_iff (x ψ Γ : PAM M) :
    CtxFreshA x (fConsA ψ Γ) ↔ hasFreeA x ψ = 0 ∧ CtxFreshA x Γ := by
  constructor
  · intro h
    refine ⟨h ψ (ctxMemA_head ψ Γ), fun φ hφ ↦ h φ (ctxMemA_tail hφ)⟩
  · rintro ⟨hψ, hΓ⟩ φ hφ
    rcases (ctxMemA_cons_iff φ ψ Γ).mp hφ with rfl | hmem
    · exact hψ
    · exact hΓ φ hmem

theorem ctxFreshA_mono {x Γ Δ : PAM M} (hsub : CtxSubsetA Γ Δ) (hf : CtxFreshA x Δ) :
    CtxFreshA x Γ :=
  fun φ hφ ↦ hf φ (hsub φ hφ)

def ctxMapRenameStep (L : PAM M → PAM M → PAM M → Prop) (c rArg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) rArg rt ∧ res = fConsA (renameA rArg (fListHeadA c)) rt)

theorem ctxMapRenameStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : ctxMapRenameStep L₁ c rArg res) : ctxMapRenameStep L₂ c rArg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem ctxMapRenameStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : ctxMapRenameStep L₁ c rArg r₁) (h2 : ctxMapRenameStep L₂ c rArg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def ctxMapRenameSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := ctxMapRenameStep
  mono := ctxMapRenameStep_mono
  det := ctxMapRenameStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfrArg := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfrArg) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_fConsA (paFun_renameA (paFun_weaken hfrArg) (paFun_weaken hhead))
              (paFun_proj (Fin.last 3)))))))
  step_ex c rArg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := ctxMapRenameStep) ctxMapRenameStep_mono c rArg 0
          (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) rArg
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := ctxMapRenameStep) ctxMapRenameStep_mono ht1 hl1 c rArg
          (fConsA (renameA rArg (fListHeadA c)) rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Map `renameA rArg` across every formula in context `Γ`. -/
noncomputable def ctxMapRenameA (rArg Γ : PAM M) : PAM M :=
  (ctxMapRenameSpec M).eval Γ rArg

theorem paFun_ctxMapRenameA {k : ℕ} {fr fΓ : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hΓ : PAFunN k fΓ) :
    PAFunN k (fun xs ↦ ctxMapRenameA (fr xs) (fΓ xs)) :=
  (ctxMapRenameSpec M).paFun_app hΓ hr

@[simp] theorem ctxMapRenameA_zero (rArg : PAM M) : ctxMapRenameA rArg 0 = 0 := by
  have h := (ctxMapRenameSpec M).spec 0 rArg
  unfold ctxMapRenameA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem ctxMapRenameA_cons (rArg φ Γ : PAM M) :
    ctxMapRenameA rArg (fConsA φ Γ) = fConsA (renameA rArg φ) (ctxMapRenameA rArg Γ) := by
  have h := (ctxMapRenameSpec M).spec (fConsA φ Γ) rArg
  unfold ctxMapRenameA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero φ Γ)
  · rw [fListHeadA_cons] at hr; rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem ctxMemA_ctxMapRenameA_iff (rArg ψ Γ : PAM M) :
    ctxMemA ψ (ctxMapRenameA rArg Γ) ↔ ∃ φ : PAM M, ctxMemA φ Γ ∧ ψ = renameA rArg φ := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ r₀ ψ₀ : PAM M,
      ctxMemA ψ₀ (ctxMapRenameA r₀ Γ₀) ↔ ∃ φ₀ : PAM M, ctxMemA φ₀ Γ₀ ∧ ψ₀ = renameA r₀ φ₀) := by
    have hex : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        ∃ φ₀ : PAM M, ctxMemA φ₀ (xs 0) ∧ xs 2 = renameA (xs 1) φ₀) :=
      paDef_ex (paDef_and
        (paDef_ctxMemA (paFun_proj (Fin.last 3)) (paFun_proj 0))
        (paDef_eq (paFun_proj 2) (paFun_renameA (paFun_proj 1) (paFun_proj (Fin.last 3)))))
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        ctxMemA (xs 2) (ctxMapRenameA (xs 1) (xs 0)) ↔
          ∃ φ₀ : PAM M, ctxMemA φ₀ (xs 0) ∧ xs 2 = renameA (xs 1) φ₀) :=
      paDef_iff (paDef_ctxMemA (paFun_proj 2) (paFun_ctxMapRenameA (paFun_proj 1) (paFun_proj 0)))
        hex
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun ψ₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ ψ₀ ↦ ?_) Γ rArg ψ
  by_cases hc : c = 0
  · subst hc; simp
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', ctxMapRenameA_cons, ctxMemA_cons_iff]
    conv_rhs => rw [hc']
    rw [ih (fListTailA c) (fListTailA_lt hc) r₀ ψ₀]
    constructor
    · rintro (rfl | ⟨φ₀, hφ₀, rfl⟩)
      · exact ⟨fListHeadA c, ctxMemA_head _ _, rfl⟩
      · exact ⟨φ₀, ctxMemA_tail hφ₀, rfl⟩
    · rintro ⟨φ₀, hφ₀, rfl⟩
      rcases (ctxMemA_cons_iff φ₀ (fListHeadA c) (fListTailA c)).mp hφ₀ with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr ⟨φ₀, htail, rfl⟩

theorem ctxSubsetA_ctxMapRenameA {rArg Γ Δ : PAM M} (hsub : CtxSubsetA Γ Δ) :
    CtxSubsetA (ctxMapRenameA rArg Γ) (ctxMapRenameA rArg Δ) := by
  intro ψ hψ
  rcases (ctxMemA_ctxMapRenameA_iff rArg ψ Γ).mp hψ with ⟨φ, hφ, rfl⟩
  exact (ctxMemA_ctxMapRenameA_iff rArg (renameA rArg φ) Δ).mpr ⟨φ, hsub φ hφ, rfl⟩

theorem ctxFreshA_ctxMapRenameA {rArg x Γ : PAM M} (hf : CtxFreshA x Γ) :
    CtxFreshA (rEval rArg x) (ctxMapRenameA rArg Γ) := by
  intro ψ hψ
  rcases (ctxMemA_ctxMapRenameA_iff rArg ψ Γ).mp hψ with ⟨φ, hφ, rfl⟩
  rw [hasFreeA_renameA]
  exact hf φ hφ

def listLenStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) 0 rt ∧ res = rt + 1)

theorem listLenStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listLenStep L₁ c arg res) : listLenStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listLenStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listLenStep L₁ c arg r₁) (h2 : listLenStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listLenSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listLenStep
  mono := listLenStep_mono
  det := listLenStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken (paFun_fListTailA hfc))
            (paFun_const 0) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr) (paFun_add (paFun_proj (Fin.last 3)) (paFun_const 1))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listLenStep) listLenStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) 0
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listLenStep) listLenStep_mono ht1 hl1 c arg (rt + 1)
          (fListTailA_lt hc) (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Length of an internal variable list code. -/
noncomputable def fListLenA (c : PAM M) : PAM M :=
  (listLenSpec M).eval c 0

theorem paFun_fListLenA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListLenA (fc xs)) :=
  (listLenSpec M).paFun_app hc (paFun_const 0)

@[simp] theorem fListLenA_zero : fListLenA (0 : PAM M) = 0 := by
  have h := (listLenSpec M).spec 0 0
  unfold fListLenA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem fListLenA_cons (x xs : PAM M) : fListLenA (fConsA x xs) = fListLenA xs + 1 := by
  have h := (listLenSpec M).spec (fConsA x xs) 0
  unfold fListLenA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListTailA_cons] at hrt; rw [hr, hrt]

def listGetStep (L : PAM M → PAM M → PAM M → Prop) (c idx res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ((idx = 0 ∧ res = fListHeadA c) ∨
    (idx ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) (idx - 1) rt ∧ res = rt)))

theorem listGetStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c idx res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listGetStep L₁ c idx res) : listGetStep L₂ c idx res := by
  rcases h with h0 | ⟨hc, hbase | ⟨hne, rt, hrt, hr⟩⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, Or.inl hbase⟩
  · exact Or.inr ⟨hc, Or.inr ⟨hne, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩⟩

theorem listGetStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c idx r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listGetStep L₁ c idx r₁) (h2 : listGetStep L₂ c idx r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, ⟨hi, rfl⟩ | ⟨hne, rt1, hrt1, rfl⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩ <;> [rfl; exact absurd hc hc2]
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hne2, _⟩⟩
    · exact absurd hc2 hc
    · rfl
    · exact absurd hi hne2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨hi2, _⟩ | ⟨_, rt2, hrt2, rfl⟩⟩
    · exact absurd hc2 hc
    · exact absurd hi2 hne
    · exact hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2

noncomputable def listGetSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listGetStep
  mono := listGetStep_mono
  det := listGetStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfi := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_or
          (paDef_and (paDef_eq hfi (paFun_const 0)) (paDef_eq hfr (paFun_fListHeadA hfc)))
          (paDef_and (paDef_not (paDef_eq hfi (paFun_const 0)))
            (paDef_ex (paDef_and
              (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
                (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
                (paFun_weaken (paFun_fListTailA hfc))
                (paFun_sub (paFun_weaken hfi) (paFun_const 1)) (paFun_proj (Fin.last 3)))
              (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3))))))))
  step_ex c idx ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listGetStep) listGetStep_mono c idx 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · by_cases hi : idx = 0
      · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_singleton (Step := listGetStep) listGetStep_mono c idx (fListHeadA c)
            (Or.inr ⟨hc, Or.inl ⟨hi, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩
      · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) (idx - 1)
        obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_extend1 (Step := listGetStep) listGetStep_mono ht1 hl1 c idx rt
            (fListTailA_lt hc) (fun _ hl ↦ Or.inr ⟨hc, Or.inr ⟨hi, rt, hl, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩

/-- Element at 0-based index `idx` of internal variable list `c` (`0` if out of bounds). -/
noncomputable def fListGetA (c idx : PAM M) : PAM M :=
  (listGetSpec M).eval c idx

theorem paFun_fListGetA {k : ℕ} {fc fidx : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hidx : PAFunN k fidx) :
    PAFunN k (fun xs ↦ fListGetA (fc xs) (fidx xs)) :=
  (listGetSpec M).paFun_app hc hidx

@[simp] theorem fListGetA_zero (idx : PAM M) : fListGetA 0 idx = 0 := by
  have h := (listGetSpec M).spec 0 idx
  unfold fListGetA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem fListGetA_cons (x xs idx : PAM M) :
    fListGetA (fConsA x xs) idx = if idx = 0 then x else fListGetA xs (idx - 1) := by
  have h := (listGetSpec M).spec (fConsA x xs) idx
  unfold fListGetA
  rcases h with ⟨h0, _⟩ | ⟨_, ⟨hi, hr⟩ | ⟨hne, rt, ⟨_, hrt⟩, hr⟩⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListHeadA_cons] at hr; rw [ite_eq_left hi, hr]
  · rw [fListTailA_cons] at hrt; rw [ite_eq_right hne, hr, hrt]

def listSetStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ (((mUnpair arg).1 = 0 ∧ res = fConsA (mUnpair arg).2 (fListTailA c)) ∨
    ((mUnpair arg).1 ≠ 0 ∧ ∃ rt : PAM M,
      L (fListTailA c) (mPair ((mUnpair arg).1 - 1) (mUnpair arg).2) rt ∧
      res = fConsA (fListHeadA c) rt)))

theorem listSetStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listSetStep L₁ c arg res) : listSetStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hb | ⟨hne, rt, hrt, hr⟩⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, Or.inl hb⟩
  · exact Or.inr ⟨hc, Or.inr ⟨hne, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩⟩

theorem listSetStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listSetStep L₁ c arg r₁) (h2 : listSetStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, ⟨hi, rfl⟩ | ⟨hne, rt1, hrt1, rfl⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩ <;> [rfl; exact absurd hc hc2]
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hne2, _⟩⟩
    · exact absurd hc2 hc
    · rfl
    · exact absurd hi hne2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨hi2, _⟩ | ⟨_, rt2, hrt2, rfl⟩⟩
    · exact absurd hc2 hc
    · exact absurd hi2 hne
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listSetSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listSetStep
  mono := listSetStep_mono
  det := listSetStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have hi := paFun_mUnpair_fst hfa
    have hy := paFun_mUnpair_snd hfa
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_or
          (paDef_and (paDef_eq hi (paFun_const 0))
            (paDef_eq hfr (paFun_fConsA hy (paFun_fListTailA hfc))))
          (paDef_and (paDef_not (paDef_eq hi (paFun_const 0)))
            (paDef_ex (paDef_and
              (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
                (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
                (paFun_weaken (paFun_fListTailA hfc))
                (paFun_mPair (paFun_sub (paFun_weaken hi) (paFun_const 1)) (paFun_weaken hy))
                (paFun_proj (Fin.last 3)))
              (paDef_eq (paFun_weaken hfr)
                (paFun_fConsA (paFun_weaken (paFun_fListHeadA hfc)) (paFun_proj (Fin.last 3)))))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listSetStep) listSetStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · by_cases hi : (mUnpair arg).1 = 0
      · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_singleton (Step := listSetStep) listSetStep_mono c arg
            (fConsA (mUnpair arg).2 (fListTailA c)) (Or.inr ⟨hc, Or.inl ⟨hi, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩
      · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ :=
          ih (fListTailA c) (fListTailA_lt hc) (mPair ((mUnpair arg).1 - 1) (mUnpair arg).2)
        obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_extend1 (Step := listSetStep) listSetStep_mono ht1 hl1 c arg
            (fConsA (fListHeadA c) rt) (fListTailA_lt hc)
            (fun _ hl ↦ Or.inr ⟨hc, Or.inr ⟨hi, rt, hl, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩

/-- Set element at 0-based index `idx` of internal variable list `c` to `y` (no-op if `c = 0`). -/
noncomputable def fListSetA (c idx y : PAM M) : PAM M :=
  (listSetSpec M).eval c (mPair idx y)

theorem paFun_fListSetA {k : ℕ} {fc fidx fy : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hidx : PAFunN k fidx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ fListSetA (fc xs) (fidx xs) (fy xs)) :=
  (listSetSpec M).paFun_app hc (paFun_mPair hidx hy)

@[simp] theorem fListSetA_zero (idx y : PAM M) : fListSetA 0 idx y = 0 := by
  have h := (listSetSpec M).spec 0 (mPair idx y)
  unfold fListSetA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem fListSetA_cons (x xs idx y : PAM M) :
    fListSetA (fConsA x xs) idx y =
      if idx = 0 then fConsA y xs else fConsA x (fListSetA xs (idx - 1) y) := by
  have h := (listSetSpec M).spec (fConsA x xs) (mPair idx y)
  unfold fListSetA
  rcases h with ⟨h0, _⟩ | ⟨_, ⟨hi, hr⟩ | ⟨hne, rt, ⟨_, hrt⟩, hr⟩⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [mUnpair_mPair] at hi hr; dsimp only at hi hr
    rw [fListTailA_cons] at hr; rw [ite_eq_left hi, hr]
  · rw [mUnpair_mPair] at hne hrt; dsimp only at hne hrt
    rw [fListTailA_cons] at hrt; rw [fListHeadA_cons] at hr
    rw [ite_eq_right hne, hr, hrt]

theorem fListLenA_fListRenameA (rArg c : PAM M) :
    fListLenA (fListRenameA rArg c) = fListLenA c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ : PAM M,
    fListLenA (fListRenameA r₀ c₀) = fListLenA c₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListLenA (fListRenameA (xs 1) (xs 0)) = fListLenA (xs 0)) :=
      paDef_eq (paFun_fListLenA (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_fListLenA (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun r₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ ↦ ?_) c rArg
  by_cases hc : c₀ = 0
  · subst hc; simp
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListRenameA_cons, fListLenA_cons]
    conv_rhs => rw [hc', fListLenA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) r₀]

theorem fListGetA_fListRenameA {rArg c idx : PAM M} (hidx : idx < fListLenA c) :
    fListGetA (fListRenameA rArg c) idx = rEval rArg (fListGetA c idx) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ i₀ : PAM M, i₀ < fListLenA c₀ →
      fListGetA (fListRenameA r₀ c₀) i₀ = rEval r₀ (fListGetA c₀ i₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 2 < fListLenA (xs 0) →
        fListGetA (fListRenameA (xs 1) (xs 0)) (xs 2) = rEval (xs 1) (fListGetA (xs 0) (xs 2))) :=
      paDef_imp (paDef_lt (paFun_proj 2) (paFun_fListLenA (paFun_proj 0)))
        (paDef_eq
          (paFun_fListGetA (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0)) (paFun_proj 2))
          (paFun_rEval (paFun_proj 1) (paFun_fListGetA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun i₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ i₀ hlt ↦ ?_) c rArg idx hidx
  by_cases hc : c₀ = 0
  · subst hc; rw [fListLenA_zero] at hlt; exact absurd hlt (not_lt_zero_pam _)
  · have hc' := fConsA_eta hc
    rw [hc', fListLenA_cons] at hlt
    conv_lhs => rw [hc', fListRenameA_cons, fListGetA_cons]
    conv_rhs => rw [hc', fListGetA_cons]
    by_cases hi : i₀ = 0
    · simp [hi]
    · have hlt' : i₀ - 1 < fListLenA (fListTailA c₀) := by
        rcases lt_trichotomy 0 i₀ with ⟨r, hr⟩ | heq | hneg
        · have h1 : 1 ≤ i₀ := ⟨r, by rw [← hr]; ring⟩
          have hsub : i₀ = (i₀ - 1) + 1 := ((sub_eq_iff_eq_add_pam h1).mp rfl).trans (add_comm 1 _)
          rw [hsub] at hlt
          rcases hlt with ⟨r', hr'⟩
          exact ⟨r', (add_left_inj_pam 1).mp (by rw [add_comm 1 (fListLenA _), ← hr']; ring)⟩
        · exact absurd heq.symm hi
        · exact absurd hneg (not_lt_zero_pam _)
      simp [hi, ih (fListTailA c₀) (fListTailA_lt hc) r₀ (i₀ - 1) hlt']

theorem fListSetA_fListRenameA (rArg c idx y : PAM M) :
    fListSetA (fListRenameA rArg c) idx (rEval rArg y) = fListRenameA rArg (fListSetA c idx y) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ i₀ y₀ : PAM M,
      fListSetA (fListRenameA r₀ c₀) i₀ (rEval r₀ y₀) = fListRenameA r₀ (fListSetA c₀ i₀ y₀)) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        fListSetA (fListRenameA (xs 1) (xs 0)) (xs 2) (rEval (xs 1) (xs 3)) =
          fListRenameA (xs 1) (fListSetA (xs 0) (xs 2) (xs 3))) :=
      paDef_eq
        (paFun_fListSetA (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0))
          (paFun_proj 2) (paFun_rEval (paFun_proj 1) (paFun_proj 3)))
        (paFun_fListRenameA (paFun_proj 1)
          (paFun_fListSetA (paFun_proj 0) (paFun_proj 2) (paFun_proj 3)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₀ ↦ forall_congr' fun i₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ i₀ y₀ ↦ ?_) c rArg idx y
  by_cases hc : c₀ = 0
  · subst hc; simp
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListRenameA_cons, fListSetA_cons]
    conv_rhs => rw [hc', fListSetA_cons]
    by_cases hi : i₀ = 0
    · simp [hi]
    · simp [hi, ih (fListTailA c₀) (fListTailA_lt hc) r₀ (i₀ - 1) y₀]

end Contexts

/-! ## 3. Derived Connectives and Internal `ZFAxA` -/

section ZFAxioms

variable {M : Type} [PAStructure M] [PAModel M]

/-- Internal `¬ φ`. -/
noncomputable def fNegA (φ : PAM M) : PAM M := fImpA φ (fBotA M)

/-- Internal `φ ∨ ψ`. -/
noncomputable def fOrA (φ ψ : PAM M) : PAM M := fImpA (fNegA φ) ψ

/-- Internal `φ ∧ ψ`. -/
noncomputable def fAndA (φ ψ : PAM M) : PAM M := fNegA (fImpA φ (fNegA ψ))

/-- Internal `φ ↔ ψ`. -/
noncomputable def fIffA (φ ψ : PAM M) : PAM M := fAndA (fImpA φ ψ) (fImpA ψ φ)

/-- Internal `∃ x, φ`. -/
noncomputable def fExA (x φ : PAM M) : PAM M := fNegA (fAllA x (fNegA φ))

theorem paFun_fNegA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fNegA (f xs)) :=
  paFun_fImpA hf (paFun_const 0)

theorem paFun_fOrA {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun xs ↦ fOrA (f xs) (g xs)) :=
  paFun_fImpA (paFun_fNegA hf) hg

theorem paFun_fAndA {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun xs ↦ fAndA (f xs) (g xs)) :=
  paFun_fNegA (paFun_fImpA hf (paFun_fNegA hg))

theorem paFun_fIffA {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun xs ↦ fIffA (f xs) (g xs)) :=
  paFun_fAndA (paFun_fImpA hf hg) (paFun_fImpA hg hf)

theorem paFun_fExA {k : ℕ} {fx fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hφ : PAFunN k fφ) : PAFunN k (fun xs ↦ fExA (fx xs) (fφ xs)) :=
  paFun_fNegA (paFun_fAllA hx (paFun_fNegA hφ))

/-- Internal `foAxExt` (Extensionality). -/
noncomputable def foAxExtA (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  fImpA (fAllA 2 (fAndA (fImpA (fMemA 2 0) (fMemA 2 1)) (fImpA (fMemA 2 1) (fMemA 2 0))))
    (fEqA 0 1)

/-- Internal `foAxRepRhs φ`. -/
noncomputable def foAxRepRhsA (φ : PAM M) : PAM M :=
  fExA 3 (fAndA (fMemA 3 0) (fAllA 1 φ))

/-- Internal `foAxRep φ` (Replacement schema instance). -/
noncomputable def foAxRepA (φ : PAM M) : PAM M :=
  fImpA
    (fAllA 3 (fExA 1 (fAllA 2 (fImpA (fAllA 1 φ) (fEqA 2 1)))))
    (fExA 1 (fAllA 2 (fAndA (fImpA (fMemA 2 1) (foAxRepRhsA φ))
      (fImpA (foAxRepRhsA φ) (fMemA 2 1)))))

theorem paFun_foAxRepRhsA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ foAxRepRhsA (fφ xs)) :=
  paFun_fExA (paFun_const 3)
    (paFun_fAndA (paFun_fMemA (paFun_const 3) (paFun_const 0)) (paFun_fAllA (paFun_const 1) hφ))

theorem paFun_foAxRepA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ foAxRepA (fφ xs)) :=
  paFun_fImpA
    (paFun_fAllA (paFun_const 3) (paFun_fExA (paFun_const 1) (paFun_fAllA (paFun_const 2)
      (paFun_fImpA (paFun_fAllA (paFun_const 1) hφ) (paFun_fEqA (paFun_const 2) (paFun_const 1))))))
    (paFun_fExA (paFun_const 1) (paFun_fAllA (paFun_const 2)
      (paFun_fAndA (paFun_fImpA (paFun_fMemA (paFun_const 2) (paFun_const 1))
        (paFun_foAxRepRhsA hφ))
        (paFun_fImpA (paFun_foAxRepRhsA hφ) (paFun_fMemA (paFun_const 2) (paFun_const 1))))))

/-- Internal `foAxPow` (Power Set). -/
noncomputable def foAxPowA (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  fExA 1 (fAllA 2 (fImpA (fAllA 3 (fImpA (fMemA 3 2) (fMemA 3 0))) (fMemA 2 1)))

/-- Internal `foAxUni` (Union). -/
noncomputable def foAxUniA (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  fExA 1 (fAllA 2 (fImpA (fExA 3 (fAndA (fMemA 2 3) (fMemA 3 0))) (fMemA 2 1)))

/-- Internal singleton helper for `foAxInf`. -/
noncomputable def foAxInfSingletonA (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  fAllA 1 (fAndA (fImpA (fMemA 1 2) (fEqA 1 0)) (fImpA (fEqA 1 0) (fMemA 1 2)))

/-- Internal `foAxInf` (Infinity). -/
noncomputable def foAxInfA (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  fExA 1 (fAndA (fMemA 0 1)
    (fAllA 0 (fImpA (fMemA 0 1) (fExA 2 (fAndA (fMemA 2 1) (foAxInfSingletonA M))))))

/-- Internal ZF axioms (`Ext, Rep, Pow, Uni, Inf`, matching `Cryptids.Semantics.Zf173.ZFAx`). -/
def ZFAxA (A : PAM M) : Prop :=
  A = foAxExtA M ∨
  (∃ φ : PAM M, A = foAxRepA φ) ∨
  A = foAxPowA M ∨
  A = foAxUniA M ∨
  A = foAxInfA M

theorem paDef_zfAxA : PADef1 (fun A : PAM M ↦ ZFAxA A) :=
  paDef_or (paDef_eq (paFun_proj 0) (paFun_const (foAxExtA M)))
    (paDef_or (paDef_ex (paDef_eq (paFun_proj 0) (paFun_foAxRepA (paFun_proj (Fin.last 1)))))
      (paDef_or (paDef_eq (paFun_proj 0) (paFun_const (foAxPowA M)))
        (paDef_or (paDef_eq (paFun_proj 0) (paFun_const (foAxUniA M)))
          (paDef_eq (paFun_proj 0) (paFun_const (foAxInfA M))))))

end ZFAxioms

/-! ## 4. Internal 15-Rule Natural Deduction (`NDStepA`, `NDProvA`, `ndProvA_strong_ind`) -/

section ND

variable {M : Type} [PAStructure M] [PAModel M]

/-- Single inference step for the 15-rule extended natural deduction system inside `PAM M`. -/
def NDStepA (Ax : PAM M → Prop) (L : PAM M → PAM M → Prop) (Γ φ : PAM M) : Prop :=
  Ax φ ∨
  ctxMemA φ Γ ∨
  (∃ Γ' : PAM M, CtxSubsetA Γ' Γ ∧ L Γ' φ) ∨
  (∃ ψ χ : PAM M, φ = fImpA ψ χ ∧ L (fConsA ψ Γ) χ) ∨
  (∃ ψ : PAM M, L Γ (fImpA ψ φ) ∧ L Γ ψ) ∨
  (∃ ψ : PAM M, φ = fImpA (fBotA M) ψ) ∨
  (∃ ψ : PAM M, φ = fImpA (fNegA (fNegA ψ)) ψ) ∨
  (∃ x ψ : PAM M, φ = fAllA x ψ ∧ CtxFreshA x Γ ∧ L Γ ψ) ∨
  (∃ x y ψ : PAM M, φ = substA x y ψ ∧ hasBoundA x ψ = 0 ∧ hasBoundA y ψ = 0 ∧
    L Γ (fAllA x ψ)) ∨
  (∃ x ψ χ : PAM M, φ = fImpA (fAllA x (fImpA ψ χ)) (fImpA (fAllA x ψ) (fAllA x χ))) ∨
  (∃ x : PAM M, φ = fEqA x x) ∨
  (∃ x y z : PAM M, φ = fImpA (fEqA x y) (fImpA (fEqA x z) (fEqA y z))) ∨
  (∃ x y z : PAM M, φ = fImpA (fEqA x y) (fImpA (fMemA x z) (fMemA y z))) ∨
  (∃ x y z : PAM M, φ = fImpA (fEqA x y) (fImpA (fMemA z x) (fMemA z y))) ∨
  (∃ x y p xs idx : PAM M, idx < fListLenA xs ∧ fListGetA xs idx = x ∧
    φ = fImpA (fEqA x y) (fImpA (fPredA p xs) (fPredA p (fListSetA xs idx y))))

theorem ndStepA_mono {Ax : PAM M → Prop} {L₁ L₂ : PAM M → PAM M → Prop} {Γ φ : PAM M}
    (hm : ∀ Γ' φ', L₁ Γ' φ' → L₂ Γ' φ')
    (h : NDStepA Ax L₁ Γ φ) : NDStepA Ax L₂ Γ φ := by
  rcases h with h1 | h2 | ⟨Γ', hs, hl⟩ | ⟨ψ, χ, hφ, hl⟩ | ⟨ψ, hl1, hl2⟩ | h6 | h7 |
      ⟨x, ψ, hφ, hfr, hl⟩ | ⟨x, y, ψ, hφ, hbx, hby, hl⟩ | h10 | h11 | h12 | h13 | h14 | h15
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨Γ', hs, hm _ _ hl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, χ, hφ, hm _ _ hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, hm _ _ hl1, hm _ _ hl2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ψ, hφ, hfr,
      hm _ _ hl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x, y, ψ, hφ, hbx, hby, hm _ _ hl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h10)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h11))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h12)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h13))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl h14)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr h15)))))))))))))

/-- Valid `β`-coded natural deduction trace `(n, a, d)` under axiom predicate `Ax`. -/
def IsNDTraceA (Ax : PAM M → Prop) (n a d : PAM M) : Prop :=
  ∀ i : PAM M, i < n →
    let e := mBeta a d i
    NDStepA Ax (fun Γ' φ' ↦ ∃ j : PAM M, j < i ∧ mBeta a d j = mPair Γ' φ')
      (mUnpair e).1 (mUnpair e).2

/-- Internal natural-deduction provability `Γ ⊢ φ` from axiom predicate `Ax` inside `PAM M`. -/
def NDProvA (Ax : PAM M → Prop) (Γ φ : PAM M) : Prop :=
  ∃ n a d : PAM M, IsNDTraceA Ax (n + 1) a d ∧ mBeta a d n = mPair Γ φ

theorem ndTrace_singleton {Ax : PAM M → Prop} (Γ φ : PAM M)
    (hstep : NDStepA Ax (fun _ _ ↦ False) Γ φ) : NDProvA Ax Γ φ := by
  obtain ⟨a, d, _, h0⟩ := mBeta_snoc (0 : PAM M) 0 0 (mPair Γ φ)
  refine ⟨0, a, d, fun i hi ↦ ?_, h0⟩
  have hi0 : i = 0 := le_zero_iff_pam.mp (lt_add_one_iff_le.mp hi)
  subst hi0
  simp only [h0, mUnpair_mPair]
  exact ndStepA_mono (fun _ _ h ↦ h.elim) hstep

theorem ndTrace_extend1 {Ax : PAM M → Prop} {Γ₁ φ₁ : PAM M}
    (hd₁ : NDProvA Ax Γ₁ φ₁) (Γ φ : PAM M)
    (hstep : ∀ L : PAM M → PAM M → Prop, L Γ₁ φ₁ → NDStepA Ax L Γ φ) :
    NDProvA Ax Γ φ := by
  obtain ⟨n₁, a₁, d₁, ht₁, hl₁⟩ := hd₁
  obtain ⟨a, d, hprev, hlast⟩ := mBeta_snoc (n₁ + 1) a₁ d₁ (mPair Γ φ)
  refine ⟨n₁ + 1, a, d, fun i hi ↦ ?_, hlast⟩
  rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hi) with hilt | rfl
  · have hi_eq : mBeta a d i = mBeta a₁ d₁ i := hprev i hilt
    simp only [hi_eq]
    refine ndStepA_mono (fun Γ' φ' ⟨j, hj, hbj⟩ ↦ ?_) (ht₁ i hilt)
    exact ⟨j, hj, by rw [hprev j (lt_trans hj hilt), hbj]⟩
  · simp only [hlast, mUnpair_mPair]
    refine hstep _ ⟨n₁, lt_succ_self_pam n₁, ?_⟩
    rw [hprev n₁ (lt_succ_self_pam n₁), hl₁]

theorem ndTrace_extend2 {Ax : PAM M → Prop} {Γ₁ φ₁ Γ₂ φ₂ : PAM M}
    (hd₁ : NDProvA Ax Γ₁ φ₁) (hd₂ : NDProvA Ax Γ₂ φ₂) (Γ φ : PAM M)
    (hstep : ∀ L : PAM M → PAM M → Prop, L Γ₁ φ₁ → L Γ₂ φ₂ → NDStepA Ax L Γ φ) :
    NDProvA Ax Γ φ := by
  obtain ⟨n₁, a₁, d₁, ht₁, hl₁⟩ := hd₁
  obtain ⟨n₂, a₂, d₂, ht₂, hl₂⟩ := hd₂
  let N := (n₁ + 1) + (n₂ + 1)
  obtain ⟨ac, dc, hL, hR⟩ := mBeta_concat (n₁ + 1) a₁ d₁ (n₂ + 1) a₂ d₂
  obtain ⟨a, d, hprev, hlast⟩ := mBeta_snoc N ac dc (mPair Γ φ)
  refine ⟨N, a, d, fun i hi ↦ ?_, hlast⟩
  rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hi) with hilt | rfl
  · by_cases hi1 : i < n₁ + 1
    · have hi_eq : mBeta a d i = mBeta a₁ d₁ i := (hprev i hilt).trans (hL i hi1)
      simp only [hi_eq]
      refine ndStepA_mono (fun Γ' φ' ⟨j, hj, hbj⟩ ↦ ?_) (ht₁ i hi1)
      have hjN : j < N := lt_trans hj (lt_of_lt_of_le hi1 (le_add_right_pam _ _))
      exact ⟨j, hj, by rw [hprev j hjN, hL j (lt_trans hj hi1), hbj]⟩
    · have hge : n₁ + 1 ≤ i := le_of_not_gt hi1
      rcases hge with ⟨k, hk⟩
      have hk_lt : k < n₂ + 1 := by
        have hlt : (n₁ + 1) + k < (n₁ + 1) + (n₂ + 1) := by rw [hk]; exact hilt
        rcases hlt with ⟨r, hr⟩
        exact ⟨r, (add_left_inj_pam (n₁ + 1)).mp (by rw [← hr]; ring)⟩
      have hi_eq : mBeta a d i = mBeta a₂ d₂ k := by rw [hprev i hilt, ← hk, hR k hk_lt]
      simp only [hi_eq]
      refine ndStepA_mono (fun Γ' φ' ⟨j, hj, hbj⟩ ↦ ?_) (ht₂ k hk_lt)
      have hj_lt₂ : j < n₂ + 1 := lt_trans hj hk_lt
      rcases hk_lt with ⟨s, hs⟩
      have hj_lt : (n₁ + 1) + j < N := by
        rcases hj with ⟨r, hr⟩
        exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
      have hj_i : (n₁ + 1) + j < i := by
        rcases hj with ⟨r, hr⟩
        exact ⟨r, by rw [← hk, ← hr]; ring⟩
      exact ⟨(n₁ + 1) + j, hj_i, by
        rw [hprev _ hj_lt, hR j hj_lt₂, hbj]⟩
  · simp only [hlast, mUnpair_mPair]
    have hl1' : ∃ j : PAM M, j < N ∧ mBeta a d j = mPair Γ₁ φ₁ := by
      have hn1N : n₁ < N := lt_of_lt_of_le (lt_succ_self_pam n₁) (le_add_right_pam _ _)
      exact ⟨n₁, hn1N, by rw [hprev n₁ hn1N, hL n₁ (lt_succ_self_pam n₁), hl₁]⟩
    have hl2' : ∃ j : PAM M, j < N ∧ mBeta a d j = mPair Γ₂ φ₂ := by
      have hn2N : (n₁ + 1) + n₂ < N :=
        ⟨0, by dsimp only [N]; ring⟩
      exact ⟨(n₁ + 1) + n₂, hn2N, by rw [hprev _ hn2N, hR n₂ (lt_succ_self_pam n₂), hl₂]⟩
    exact hstep _ hl1' hl2'

/-! ### Closure Rules for All 15 `NDProvA` Constructors -/

theorem ndProvA_ax {Ax : PAM M → Prop} (Γ : PAM M) {φ : PAM M} (h : Ax φ) :
    NDProvA Ax Γ φ :=
  ndTrace_singleton Γ φ (Or.inl h)

theorem ndProvA_hyp {Ax : PAM M → Prop} {Γ φ : PAM M} (h : ctxMemA φ Γ) :
    NDProvA Ax Γ φ :=
  ndTrace_singleton Γ φ (Or.inr (Or.inl h))

theorem ndProvA_weaken {Ax : PAM M → Prop} {Γ Δ φ : PAM M}
    (hsub : CtxSubsetA Γ Δ) (hd : NDProvA Ax Γ φ) : NDProvA Ax Δ φ :=
  ndTrace_extend1 hd Δ φ fun _ hl ↦ Or.inr (Or.inr (Or.inl ⟨Γ, hsub, hl⟩))

theorem ndProvA_impI {Ax : PAM M → Prop} {Γ ψ χ : PAM M}
    (hd : NDProvA Ax (fConsA ψ Γ) χ) : NDProvA Ax Γ (fImpA ψ χ) :=
  ndTrace_extend1 hd Γ (fImpA ψ χ) fun _ hl ↦
    Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, χ, rfl, hl⟩)))

theorem ndProvA_impE {Ax : PAM M → Prop} {Γ ψ φ : PAM M}
    (hd1 : NDProvA Ax Γ (fImpA ψ φ)) (hd2 : NDProvA Ax Γ ψ) : NDProvA Ax Γ φ :=
  ndTrace_extend2 hd1 hd2 Γ φ fun _ l1 l2 ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, l1, l2⟩))))

theorem ndProvA_efq (Ax : PAM M → Prop) (Γ ψ : PAM M) :
    NDProvA Ax Γ (fImpA (fBotA M) ψ) :=
  ndTrace_singleton Γ (fImpA (fBotA M) ψ)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, rfl⟩))))))

theorem ndProvA_dne (Ax : PAM M → Prop) (Γ ψ : PAM M) :
    NDProvA Ax Γ (fImpA (fNegA (fNegA ψ)) ψ) :=
  ndTrace_singleton Γ (fImpA (fNegA (fNegA ψ)) ψ)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, rfl⟩)))))))

theorem ndProvA_allI {Ax : PAM M → Prop} {Γ x ψ : PAM M}
    (hfr : CtxFreshA x Γ) (hd : NDProvA Ax Γ ψ) : NDProvA Ax Γ (fAllA x ψ) :=
  ndTrace_extend1 hd Γ (fAllA x ψ) fun _ hl ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ψ, rfl, hfr, hl⟩)))))))

theorem ndProvA_allE {Ax : PAM M → Prop} {Γ x y ψ : PAM M}
    (hbx : hasBoundA x ψ = 0) (hby : hasBoundA y ψ = 0)
    (hd : NDProvA Ax Γ (fAllA x ψ)) : NDProvA Ax Γ (substA x y ψ) :=
  ndTrace_extend1 hd Γ (substA x y ψ) fun _ hl ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x, y, ψ, rfl, hbx, hby, hl⟩))))))))

theorem ndProvA_allDist (Ax : PAM M → Prop) (Γ x ψ χ : PAM M) :
    NDProvA Ax Γ (fImpA (fAllA x (fImpA ψ χ)) (fImpA (fAllA x ψ) (fAllA x χ))) :=
  ndTrace_singleton Γ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x, ψ, χ, rfl⟩))))))))))

theorem ndProvA_eqRefl (Ax : PAM M → Prop) (Γ x : PAM M) :
    NDProvA Ax Γ (fEqA x x) :=
  ndTrace_singleton Γ (fEqA x x)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x, rfl⟩)))))))))))

theorem ndProvA_eqTrans (Ax : PAM M → Prop) (Γ x y z : PAM M) :
    NDProvA Ax Γ (fImpA (fEqA x y) (fImpA (fEqA x z) (fEqA y z))) :=
  ndTrace_singleton Γ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x, y, z, rfl⟩))))))))))))

theorem ndProvA_eqMemL (Ax : PAM M → Prop) (Γ x y z : PAM M) :
    NDProvA Ax Γ (fImpA (fEqA x y) (fImpA (fMemA x z) (fMemA y z))) :=
  ndTrace_singleton Γ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl
      ⟨x, y, z, rfl⟩)))))))))))))

theorem ndProvA_eqMemR (Ax : PAM M → Prop) (Γ x y z : PAM M) :
    NDProvA Ax Γ (fImpA (fEqA x y) (fImpA (fMemA z x) (fMemA z y))) :=
  ndTrace_singleton Γ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl
      ⟨x, y, z, rfl⟩))))))))))))))

theorem ndProvA_eqPred (Ax : PAM M → Prop) (Γ x y p xs idx : PAM M)
    (hidx : idx < fListLenA xs) (hget : fListGetA xs idx = x) :
    NDProvA Ax Γ (fImpA (fEqA x y) (fImpA (fPredA p xs) (fPredA p (fListSetA xs idx y)))) :=
  ndTrace_singleton Γ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr
      ⟨x, y, p, xs, idx, hidx, hget, rfl⟩))))))))))))))

/-! ### Derived Natural Deduction Helpers -/

theorem ndProvA_weaken_nil {Ax : PAM M → Prop} (Γ : PAM M) {φ : PAM M}
    (hd : NDProvA Ax 0 φ) : NDProvA Ax Γ φ :=
  ndProvA_weaken (ctxSubsetA_nil Γ) hd

theorem ndProvA_id (Ax : PAM M → Prop) (Γ φ : PAM M) : NDProvA Ax Γ (fImpA φ φ) :=
  ndProvA_impI (ndProvA_hyp (ctxMemA_head φ Γ))

theorem ndProvA_cut {Ax : PAM M → Prop} {Γ ψ φ : PAM M}
    (hd1 : NDProvA Ax Γ ψ) (hd2 : NDProvA Ax (fConsA ψ Γ) φ) : NDProvA Ax Γ φ :=
  ndProvA_impE (ndProvA_impI hd2) hd1

theorem ndProvA_andI {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h1 : NDProvA Ax Γ φ) (h2 : NDProvA Ax Γ ψ) : NDProvA Ax Γ (fAndA φ ψ) := by
  refine ndProvA_impI ?_
  have h1' : NDProvA Ax (fConsA (fImpA φ (fNegA ψ)) Γ) φ :=
    ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h1
  have h2' : NDProvA Ax (fConsA (fImpA φ (fNegA ψ)) Γ) ψ :=
    ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h2
  have hneg : NDProvA Ax (fConsA (fImpA φ (fNegA ψ)) Γ) (fNegA ψ) :=
    ndProvA_impE (ndProvA_hyp (ctxMemA_head _ Γ)) h1'
  exact ndProvA_impE hneg h2'

theorem ndProvA_andE1 {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fAndA φ ψ)) : NDProvA Ax Γ φ := by
  have hdne : NDProvA Ax Γ (fImpA (fNegA (fNegA φ)) φ) := ndProvA_dne Ax Γ φ
  refine ndProvA_impE hdne (ndProvA_impI ?_)
  have himp : NDProvA Ax (fConsA (fNegA φ) Γ) (fImpA φ (fNegA ψ)) := by
    refine ndProvA_impI (ndProvA_impI ?_)
    exact ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_head _ Γ))))
      (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _)))
  exact ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h) himp

theorem ndProvA_andE2 {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fAndA φ ψ)) : NDProvA Ax Γ ψ := by
  refine ndProvA_impE (ndProvA_dne Ax Γ ψ) (ndProvA_impI ?_)
  have himp : NDProvA Ax (fConsA (fNegA ψ) Γ) (fImpA φ (fNegA ψ)) :=
    ndProvA_impI (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ)))
  exact ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h) himp

theorem ndProvA_iffI {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h1 : NDProvA Ax Γ (fImpA φ ψ)) (h2 : NDProvA Ax Γ (fImpA ψ φ)) :
    NDProvA Ax Γ (fIffA φ ψ) :=
  ndProvA_andI h1 h2

theorem ndProvA_iffE1 {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fImpA φ ψ) :=
  ndProvA_andE1 h

theorem ndProvA_iffE2 {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fImpA ψ φ) :=
  ndProvA_andE2 h

theorem ndProvA_exI {Ax : PAM M → Prop} {Γ x y φ : PAM M}
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (h : NDProvA Ax Γ (substA x y φ)) : NDProvA Ax Γ (fExA x φ) := by
  refine ndProvA_impI ?_
  have hall := ndProvA_hyp (Ax := Ax) (ctxMemA_head (fAllA x (fNegA φ)) Γ)
  have hsub : NDProvA Ax (fConsA (fAllA x (fNegA φ)) Γ) (fNegA (substA x y φ)) := by
    have hb1 : hasBoundA x (fNegA φ) = 0 := by simp [fNegA, hbx, bOrA]
    have hb2 : hasBoundA y (fNegA φ) = 0 := by simp [fNegA, hby, bOrA]
    simpa [fNegA, substA_imp] using ndProvA_allE hb1 hb2 hall
  exact ndProvA_impE hsub (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h)

theorem ndProvA_exE {Ax : PAM M → Prop} {Γ x φ ψ : PAM M}
    (hfrΓ : CtxFreshA x Γ) (hfrψ : hasFreeA x ψ = 0)
    (h1 : NDProvA Ax Γ (fExA x φ))
    (h2 : NDProvA Ax (fConsA φ Γ) ψ) : NDProvA Ax Γ ψ := by
  refine ndProvA_impE (ndProvA_dne Ax Γ ψ) (ndProvA_impI ?_)
  have hsub : NDProvA Ax (fConsA (fNegA ψ) Γ) (fAllA x (fNegA φ)) := by
    refine ndProvA_allI ?_ ?_
    · rw [ctxFreshA_cons_iff]
      exact ⟨by simp [fNegA, hfrψ, bOrA], hfrΓ⟩
    · refine ndProvA_impI ?_
      have hψ' : NDProvA Ax (fConsA φ (fConsA (fNegA ψ) Γ)) ψ :=
        ndProvA_weaken (ctxSubsetA_cons_cons (ctxSubsetA_cons_tail _ Γ)) h2
      exact ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ))) hψ'
  exact ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h1) hsub

/-- Alpha-renaming inside `∀`: `Γ ⊢ (∀ x, φ) ↔ (∀ y, φ[x := y])` under freshness. -/
theorem ndProvA_alphaRename {Ax : PAM M → Prop} (Γ x y φ : PAM M)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) (huy : usesVarA y φ = 0) :
    NDProvA Ax Γ (fIffA (fAllA x φ) (fAllA y (substA x y φ))) := by
  refine ndProvA_weaken_nil Γ ?_
  by_cases hxy : x = y
  · subst hxy
    rw [substA_self]
    exact ndProvA_iffI (ndProvA_id Ax 0 _) (ndProvA_id Ax 0 _)
  · refine ndProvA_iffI (ndProvA_impI ?_) (ndProvA_impI ?_)
    · refine ndProvA_allI ?_ ?_
      · rw [ctxFreshA_cons_iff]
        refine ⟨?_, ctxFreshA_zero y⟩
        simp only [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff]
        exact Or.inr (hasFreeA_eq_zero_of_usesVarA huy)
      · exact ndProvA_allE hbx hby (ndProvA_hyp (ctxMemA_head _ 0))
    · refine ndProvA_allI ?_ ?_
      · rw [ctxFreshA_cons_iff]
        refine ⟨?_, ctxFreshA_zero x⟩
        simp only [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff]
        exact Or.inr (hasFreeA_substA_self hxy hby)
      · have hbx' : hasBoundA y (substA x y φ) = 0 := by rw [hasBoundA_substA]; exact hby
        have hby' : hasBoundA x (substA x y φ) = 0 := by rw [hasBoundA_substA]; exact hbx
        have heq : substA y x (substA x y φ) = φ := by rw [substA_cancel huy, substA_self]
        have hinst := ndProvA_allE (Ax := Ax) hbx' hby'
          (ndProvA_hyp (Ax := Ax) (ctxMemA_head (fAllA y (substA x y φ)) 0))
        rwa [heq] at hinst

/-- Alpha-renaming inside `∃`: `Γ ⊢ (∃ x, φ) ↔ (∃ y, φ[x := y])` under freshness. -/
theorem ndProvA_exAlpha {Ax : PAM M → Prop} (Γ x y φ : PAM M)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) (huy : usesVarA y φ = 0) :
    NDProvA Ax Γ (fIffA (fExA x φ) (fExA y (substA x y φ))) := by
  have hb1 : hasBoundA x (fNegA φ) = 0 := by simp [fNegA, hbx, bOrA]
  have hb2 : hasBoundA y (fNegA φ) = 0 := by simp [fNegA, hby, bOrA]
  have hu : usesVarA y (fNegA φ) = 0 := by simp [fNegA, huy, bOrA]
  have hall := ndProvA_alphaRename (Ax := Ax) Γ x y (fNegA φ) hb1 hb2 hu
  have h1 : NDProvA Ax Γ (fImpA (fExA x φ) (fExA y (substA x y φ))) := by
    refine ndProvA_impI (ndProvA_impI ?_)
    have hna : NDProvA Ax (fConsA (fAllA y (fNegA (substA x y φ))) (fConsA (fExA x φ) Γ))
        (fAllA x (fNegA φ)) := by
      have himp : NDProvA Ax Γ (fImpA (fAllA y (substA x y (fNegA φ))) (fAllA x (fNegA φ))) :=
        ndProvA_iffE2 hall
      simp only [fNegA, substA_imp, substA_bot] at himp
      exact ndProvA_impE
        (ndProvA_weaken (ctxSubsetA_trans (ctxSubsetA_cons_tail _ _) (ctxSubsetA_cons_tail _ _))
          himp)
        (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ))) hna
  have h2 : NDProvA Ax Γ (fImpA (fExA y (substA x y φ)) (fExA x φ)) := by
    refine ndProvA_impI (ndProvA_impI ?_)
    have hna : NDProvA Ax (fConsA (fAllA x (fNegA φ)) (fConsA (fExA y (substA x y φ)) Γ))
        (fAllA y (fNegA (substA x y φ))) := by
      have himp : NDProvA Ax Γ (fImpA (fAllA x (fNegA φ)) (fAllA y (substA x y (fNegA φ)))) :=
        ndProvA_iffE1 hall
      simp only [fNegA, substA_imp, substA_bot] at himp
      exact ndProvA_impE
        (ndProvA_weaken (ctxSubsetA_trans (ctxSubsetA_cons_tail _ _) (ctxSubsetA_cons_tail _ _))
          himp)
        (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ Γ))) hna
  exact ndProvA_iffI h1 h2

/-! ### First-Order Definability of `IsNDTraceA` and `ndProvA_strong_ind` -/

theorem paDef_ndStepA {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {k : ℕ} {fa fd fi fΓ fφ : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hi : PAFunN k fi)
    (hΓ : PAFunN k fΓ) (hφ : PAFunN k fφ) :
    PADefN k (fun xs ↦
      NDStepA Ax (fun Γ' φ' ↦ ∃ j : PAM M, j < fi xs ∧ mBeta (fa xs) (fd xs) j = mPair Γ' φ')
        (fΓ xs) (fφ xs)) := by
  let lookupDef {m : ℕ} (ga gd gi gΓ gφ : (Fin m → PAM M) → PAM M)
      (hga : PAFunN m ga) (hgd : PAFunN m gd) (hgi : PAFunN m gi)
      (hgΓ : PAFunN m gΓ) (hgφ : PAFunN m gφ) :
      PADefN m (fun ys ↦ ∃ j : PAM M,
        j < gi ys ∧ mBeta (ga ys) (gd ys) j = mPair (gΓ ys) (gφ ys)) := by
    refine paDefN_congr (fun ys ↦ ?_) (paDef_ex (paDef_and
      (paDef_lt (paFun_proj (Fin.last m)) (paFun_weaken hgi))
      (paDef_eq
        (paFun_mBeta (paFun_weaken hga) (paFun_weaken hgd) (paFun_proj (Fin.last m)))
        (paFun_mPair (paFun_weaken hgΓ) (paFun_weaken hgφ)))))
    simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl
  have d1 : PADefN k (fun xs ↦ Ax (fφ xs)) := paDef_subst1 hAx hφ
  have d2 : PADefN k (fun xs ↦ ctxMemA (fφ xs) (fΓ xs)) := paDef_ctxMemA hφ hΓ
  have d3 : PADefN k (fun xs ↦ ∃ Γ' : PAM M, CtxSubsetA Γ' (fΓ xs) ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair Γ' (fφ xs)) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_and
        (paDef_ctxSubsetA (paFun_proj (Fin.last k)) (paFun_weaken hΓ))
        (lookupDef _ _ _ _ _ (paFun_weaken ha) (paFun_weaken hd) (paFun_weaken hi)
          (paFun_proj (Fin.last k)) (paFun_weaken hφ))))
  have d4 : PADefN k (fun xs ↦ ∃ ψ χ : PAM M, fφ xs = fImpA ψ χ ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fConsA ψ (fΓ xs)) χ) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_and
        (paDef_eq (paFun_weaken (paFun_weaken hφ))
          (paFun_fImpA (paFun_proj (Fin.last k).castSucc) (paFun_proj (Fin.last (k + 1)))))
        (lookupDef _ _ _ _ _ (paFun_weaken (paFun_weaken ha)) (paFun_weaken (paFun_weaken hd))
          (paFun_weaken (paFun_weaken hi))
          (paFun_fConsA (paFun_proj (Fin.last k).castSucc) (paFun_weaken (paFun_weaken hΓ)))
          (paFun_proj (Fin.last (k + 1)))))))
  have d5 : PADefN k (fun xs ↦ ∃ ψ : PAM M,
      (∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) (fImpA ψ (fφ xs))) ∧
      (∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) ψ)) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_and
        (lookupDef _ _ _ _ _ (paFun_weaken ha) (paFun_weaken hd) (paFun_weaken hi)
          (paFun_weaken hΓ) (paFun_fImpA (paFun_proj (Fin.last k)) (paFun_weaken hφ)))
        (lookupDef _ _ _ _ _ (paFun_weaken ha) (paFun_weaken hd) (paFun_weaken hi)
          (paFun_weaken hΓ) (paFun_proj (Fin.last k)))))
  have d6 : PADefN k (fun xs ↦ ∃ ψ : PAM M, fφ xs = fImpA (fBotA M) ψ) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_eq (paFun_weaken hφ) (paFun_fImpA (paFun_const (fBotA M))
        (paFun_proj (Fin.last k)))))
  have d7 : PADefN k (fun xs ↦ ∃ ψ : PAM M, fφ xs = fImpA (fNegA (fNegA ψ)) ψ) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_eq (paFun_weaken hφ)
        (paFun_fImpA (paFun_fNegA (paFun_fNegA (paFun_proj (Fin.last k))))
          (paFun_proj (Fin.last k)))))
  have d8 : PADefN k (fun xs ↦ ∃ x ψ : PAM M, fφ xs = fAllA x ψ ∧ CtxFreshA x (fΓ xs) ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) ψ) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_and
        (paDef_eq (paFun_weaken (paFun_weaken hφ))
          (paFun_fAllA (paFun_proj (Fin.last k).castSucc) (paFun_proj (Fin.last (k + 1)))))
        (paDef_and
          (paDef_ctxFreshA (paFun_proj (Fin.last k).castSucc) (paFun_weaken (paFun_weaken hΓ)))
          (lookupDef _ _ _ _ _ (paFun_weaken (paFun_weaken ha)) (paFun_weaken (paFun_weaken hd))
            (paFun_weaken (paFun_weaken hi)) (paFun_weaken (paFun_weaken hΓ))
            (paFun_proj (Fin.last (k + 1))))))))
  have d9 : PADefN k (fun xs ↦ ∃ x y ψ : PAM M, fφ xs = substA x y ψ ∧
      hasBoundA x ψ = 0 ∧ hasBoundA y ψ = 0 ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) (fAllA x ψ)) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_and
        (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
          (paFun_substA (paFun_proj (Fin.last k).castSucc.castSucc)
            (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))))
        (paDef_and
          (paDef_eq (paFun_hasBoundA (paFun_proj (Fin.last k).castSucc.castSucc)
            (paFun_proj (Fin.last (k + 2)))) (paFun_const 0))
          (paDef_and
            (paDef_eq (paFun_hasBoundA (paFun_proj (Fin.last (k + 1)).castSucc)
              (paFun_proj (Fin.last (k + 2)))) (paFun_const 0))
            (lookupDef _ _ _ _ _ (paFun_weaken (paFun_weaken (paFun_weaken ha)))
              (paFun_weaken (paFun_weaken (paFun_weaken hd)))
              (paFun_weaken (paFun_weaken (paFun_weaken hi)))
              (paFun_weaken (paFun_weaken (paFun_weaken hΓ)))
              (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc)
                (paFun_proj (Fin.last (k + 2)))))))))))
  have d10 : PADefN k (fun xs ↦ ∃ x ψ χ : PAM M,
      fφ xs = fImpA (fAllA x (fImpA ψ χ)) (fImpA (fAllA x ψ) (fAllA x χ))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc)
            (paFun_fImpA (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))))
          (paFun_fImpA
            (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
              1)).castSucc))
            (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
              2))))))))))
  have d11 : PADefN k (fun xs ↦ ∃ x : PAM M, fφ xs = fEqA x x) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_eq (paFun_weaken hφ)
        (paFun_fEqA (paFun_proj (Fin.last k)) (paFun_proj (Fin.last k)))))
  have d12 : PADefN k (fun xs ↦ ∃ x y z : PAM M,
      fφ xs = fImpA (fEqA x y) (fImpA (fEqA x z) (fEqA y z))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
            1)).castSucc))
          (paFun_fImpA
            (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k + 2))))
            (paFun_fEqA (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k +
              2))))))))))
  have d13 : PADefN k (fun xs ↦ ∃ x y z : PAM M,
      fφ xs = fImpA (fEqA x y) (fImpA (fMemA x z) (fMemA y z))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
            1)).castSucc))
          (paFun_fImpA
            (paFun_fMemA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
              2))))
            (paFun_fMemA (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k +
              2))))))))))
  have d14 : PADefN k (fun xs ↦ ∃ x y z : PAM M,
      fφ xs = fImpA (fEqA x y) (fImpA (fMemA z x) (fMemA z y))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
            1)).castSucc))
          (paFun_fImpA
            (paFun_fMemA (paFun_proj (Fin.last (k +
              2))) (paFun_proj (Fin.last k).castSucc.castSucc))
            (paFun_fMemA (paFun_proj (Fin.last (k + 2))) (paFun_proj (Fin.last (k +
              1)).castSucc))))))))
  have d15 : PADefN k (fun xs ↦ ∃ x y p xs₀ idx : PAM M,
      idx < fListLenA xs₀ ∧ fListGetA xs₀ idx = x ∧
      fφ xs = fImpA (fEqA x y) (fImpA (fPredA p xs₀) (fPredA p (fListSetA xs₀ idx y)))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_ex (paDef_ex (paDef_and
        (paDef_lt (paFun_proj (Fin.last (k + 4)))
          (paFun_fListLenA (paFun_proj (Fin.last (k + 3)).castSucc)))
        (paDef_and
          (paDef_eq
            (paFun_fListGetA (paFun_proj (Fin.last (k + 3)).castSucc) (paFun_proj (Fin.last (k +
              4))))
            (paFun_proj (Fin.last k).castSucc.castSucc.castSucc.castSucc))
          (paDef_eq
            (paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken hφ)))))
            (paFun_fImpA
              (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc.castSucc.castSucc)
                (paFun_proj (Fin.last (k + 1)).castSucc.castSucc.castSucc))
              (paFun_fImpA
                (paFun_fPredA (paFun_proj (Fin.last (k + 2)).castSucc.castSucc)
                  (paFun_proj (Fin.last (k + 3)).castSucc))
                (paFun_fPredA (paFun_proj (Fin.last (k + 2)).castSucc.castSucc)
                  (paFun_fListSetA (paFun_proj (Fin.last (k + 3)).castSucc)
                    (paFun_proj (Fin.last (k + 4)))
                    (paFun_proj (Fin.last (k + 1)).castSucc.castSucc.castSucc)))))))))))))
  exact paDef_or d1 (paDef_or d2 (paDef_or d3 (paDef_or d4 (paDef_or d5 (paDef_or d6
    (paDef_or d7 (paDef_or d8 (paDef_or d9 (paDef_or d10 (paDef_or d11 (paDef_or d12
      (paDef_or d13 (paDef_or d14 d15)))))))))))))

theorem paDef_isNDTraceA {Ax : PAM M → Prop} (hAx : PADef1 Ax) {k : ℕ}
    {fn fa fd : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (ha : PAFunN k fa) (hd : PAFunN k fd) :
    PADefN k (fun xs ↦ IsNDTraceA Ax (fn xs) (fa xs) (fd xs)) := by
  let fe := fun ys : Fin (k + 1) → PAM M ↦
    mBeta (fa (Fin.init ys)) (fd (Fin.init ys)) (ys (Fin.last k))
  have hfe : PAFunN (k + 1) fe :=
    paFun_mBeta (paFun_weaken ha) (paFun_weaken hd) (paFun_proj (Fin.last k))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_lt (paFun_proj (Fin.last k)) (paFun_weaken hn))
    (paDef_ndStepA hAx (paFun_weaken ha) (paFun_weaken hd) (paFun_proj (Fin.last k))
      (paFun_mUnpair_fst hfe) (paFun_mUnpair_snd hfe))))
  dsimp only [fe]
  simp only [Fin.snoc_last, Fin.init_snoc]
  try exact Iff.rfl

/-- Generic first-order structural induction over internal `NDProvA` derivations. -/
theorem ndProvA_strong_ind {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {P : PAM M → PAM M → Prop}
    (hP : PADefN 2 (fun xs : Fin 2 → PAM M ↦ P (xs 0) (xs 1)))
    (hstep : ∀ Γ φ : PAM M, NDStepA Ax P Γ φ → P Γ φ)
    {Γ φ : PAM M} (hd : NDProvA Ax Γ φ) : P Γ φ := by
  obtain ⟨n, a, d, ht, hb⟩ := hd
  have hdef : PADef1 (fun i : PAM M ↦ ∀ n₀ a₀ d₀ : PAM M,
      IsNDTraceA Ax n₀ a₀ d₀ → i < n₀ →
      P (mUnpair (mBeta a₀ d₀ i)).1 (mUnpair (mBeta a₀ d₀ i)).2) := by
    let fe := fun xs : Fin 4 → PAM M ↦ mBeta (xs 2) (xs 3) (xs 0)
    have hfe : PAFunN 4 fe := paFun_mBeta (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        IsNDTraceA Ax (xs 1) (xs 2) (xs 3) → xs 0 < xs 1 →
        P (mUnpair (fe xs)).1 (mUnpair (fe xs)).2) :=
      paDef_imp (paDef_isNDTraceA hAx (paFun_proj 1) (paFun_proj 2) (paFun_proj 3))
        (paDef_imp (paDef_lt (paFun_proj 0) (paFun_proj 1))
          (paDef_subst2 hP (paFun_mUnpair_fst hfe) (paFun_mUnpair_snd hfe)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun n₀ ↦ forall_congr' fun a₀ ↦ forall_congr' fun d₀ ↦ ?_
    dsimp only [fe]
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  have hall := strong_ind1 hdef (fun i ih n₀ a₀ d₀ htr hi ↦ by
    refine hstep _ _ (ndStepA_mono (fun Γ' φ' ⟨j, hj, hbj⟩ ↦ ?_) (htr i hi))
    have hPj := ih j hj n₀ a₀ d₀ htr (lt_trans hj hi)
    simpa [hbj, mUnpair_mPair] using hPj) n (n + 1) a d ht (lt_succ_self_pam n)
  simpa [hb, mUnpair_mPair] using hall

/-- First-order definability of `NDProvA Ax`. -/
theorem paDef_ndProvA {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {k : ℕ} {fΓ fφ : (Fin k → PAM M) → PAM M}
    (hΓ : PAFunN k fΓ) (hφ : PAFunN k fφ) :
    PADefN k (fun xs ↦ NDProvA Ax (fΓ xs) (fφ xs)) := by
  have hbody : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      IsNDTraceA Ax (zs (Fin.last k).castSucc.castSucc + 1)
        (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) ∧
      mBeta (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2)))
        (zs (Fin.last k).castSucc.castSucc) =
        mPair (fΓ (Fin.init (Fin.init (Fin.init zs)))) (fφ (Fin.init (Fin.init (Fin.init zs))))) :=
    paDef_and
      (paDef_isNDTraceA hAx
        (paFun_add (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_const 1))
        (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2))))
      (paDef_eq
        (paFun_mBeta (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))
          (paFun_proj (Fin.last k).castSucc.castSucc))
        (paFun_mPair
          (paFun_weaken (paFun_weaken (paFun_weaken hΓ)))
          (paFun_weaken (paFun_weaken (paFun_weaken hφ)))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbody)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  try exact Iff.rfl

end ND

end ConjectureMachines.Semantics.PA.Zf173
