/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalTreeRec

/-!
# Internal Extended `FOFormula` Syntax Inside Arbitrary `PAModel`s (`InternalFOLSyntax`)

Encodes the extended first-order language `{⊥, =, ∈, pred, →, ∀}` inside `PAM M` for any
`[PAStructure M] [PAModel M]` using mod-6 Gödel numbering (`0..5`):

- `0` (`fBotA`), `6 * mPair x y + 1` (`fEqA`), `6 * mPair x y + 2` (`fMemA`),
- `6 * mPair i xs + 3` (`fPredA`, with `xs` a `0 / mPair x l + 1` var list),
- `6 * mPair φ ψ + 4` (`fImpA`), `6 * mPair x φ + 5` (`fAllA`).

Every recursive constructor strictly dominates its subformula/sublist codes (`c' < c`), so
`InternalTreeRec` defines first-order computable (`PAFunN`) functions:
- `fListHasA`, `fListFreshA` (with list-renaming helpers in `InternalFOLTransform`)
- `usesVarA`, `hasFreeA`, `hasBoundA`, `freshVarA`
along with their structural unfolding equations and basic variable-hygiene lemmas.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

omit [PAModel M] in
theorem paDef_const {k : ℕ} (P : Prop) : PADefN k (fun _ : Fin k → PAM M ↦ P) := by
  by_cases hP : P
  · exact paDefN_congr (fun _ ↦ (true_iff P).mpr hP) (paDef_true k)
  · exact paDefN_congr (fun _ ↦ (false_iff P).mpr hP) (paDef_false k)

-- `paFun_ite` follows the definability-by-cases convention used in
-- `Cryptids/Semantics/PA/Zf393/Program.lean`.
omit [PAModel M] in
theorem paFun_ite {k : ℕ} {P : (Fin k → PAM M) → Prop} [DecidablePred P]
    {f g : (Fin k → PAM M) → PAM M}
    (hP : PADefN k P) (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs ↦ if P xs then f xs else g xs) := by
  refine paDefN_congr (fun args ↦ ?_)
    (paDef_or
      (paDef_and (paDef_weaken hP) (paDef_eq (paFun_proj (Fin.last k)) (paFun_weaken hf)))
      (paDef_and (paDef_not (paDef_weaken hP)) (paDef_eq (paFun_proj (Fin.last k))
        (paFun_weaken hg))))
  dsimp only
  by_cases hp : P (Fin.init args)
  · simp [hp]
  · simp [hp]

theorem paFun_max {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs ↦ max (f xs) (g xs)) := by
  refine paFunN_congr (fun xs ↦ ?_) (paFun_ite (paDef_le hf hg) hg hf)
  by_cases hle : f xs ≤ g xs
  · simp [hle]
  · have hlt : g xs < f xs := lt_of_not_ge hle
    simp [hle, max_eq_left (le_of_lt hlt)]

/-- Boolean OR encoded in `{0, 1}` (`0 = false`, `≠ 0 = true`). -/
noncomputable def bOrA (a b : PAM M) : PAM M :=
  if a = 0 then (if b = 0 then 0 else 1) else 1

/-- Boolean negation encoded in `{0, 1}`. -/
noncomputable def bNotA (a : PAM M) : PAM M :=
  if a = 0 then 1 else 0

/-- Boolean AND encoded in `{0, 1}`. -/
noncomputable def bAndA (a b : PAM M) : PAM M :=
  if a = 0 then 0 else if b = 0 then 0 else 1

/-- Boolean equality on `PAM M` returning `0` or `1`. -/
noncomputable def bEqA (a b : PAM M) : PAM M :=
  if a = b then 1 else 0

theorem paFun_bOrA {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun xs ↦ bOrA (f xs) (g xs)) :=
  paFun_ite (paDef_eq hf (paFun_const 0))
    (paFun_ite (paDef_eq hg (paFun_const 0)) (paFun_const 0) (paFun_const 1))
    (paFun_const 1)

theorem paFun_bNotA {k : ℕ} {f : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) : PAFunN k (fun xs ↦ bNotA (f xs)) :=
  paFun_ite (paDef_eq hf (paFun_const 0)) (paFun_const 1) (paFun_const 0)

theorem paFun_bAndA {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun xs ↦ bAndA (f xs) (g xs)) :=
  paFun_ite (paDef_eq hf (paFun_const 0)) (paFun_const 0)
    (paFun_ite (paDef_eq hg (paFun_const 0)) (paFun_const 0) (paFun_const 1))

theorem paFun_bEqA {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun xs ↦ bEqA (f xs) (g xs)) :=
  paFun_ite (paDef_eq hf hg) (paFun_const 1) (paFun_const 0)

@[simp] theorem bOrA_zero_iff (a b : PAM M) : bOrA a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold bOrA
  split_ifs with ha hb <;> simp [*, one_ne_zero_pam]

@[simp] theorem bAndA_zero_iff (a b : PAM M) : bAndA a b = 0 ↔ a = 0 ∨ b = 0 := by
  unfold bAndA
  split_ifs with ha hb <;> simp [*, one_ne_zero_pam]

@[simp] theorem bNotA_zero_iff (a : PAM M) : bNotA a = 0 ↔ a ≠ 0 := by
  unfold bNotA
  split_ifs with ha <;> simp [*, one_ne_zero_pam]

@[simp] theorem bEqA_zero_iff (a b : PAM M) : bEqA a b = 0 ↔ a ≠ b := by
  unfold bEqA
  split_ifs with hab <;> simp [*, one_ne_zero_pam]

theorem bOrA_eq_one_iff (a b : PAM M) : bOrA a b = 1 ↔ a ≠ 0 ∨ b ≠ 0 := by
  unfold bOrA
  split_ifs with ha hb <;> simp [*, one_ne_zero_pam.symm]

theorem bEqA_eq_one_iff (a b : PAM M) : bEqA a b = 1 ↔ a = b := by
  unfold bEqA
  split_ifs with hab <;> simp [*, one_ne_zero_pam.symm]

theorem bNotA_eq_one_iff (a : PAM M) : bNotA a = 1 ↔ a = 0 := by
  unfold bNotA
  split_ifs with ha <;> simp [*, one_ne_zero_pam.symm]

theorem bAndA_eq_one_iff (a b : PAM M) : bAndA a b = 1 ↔ a ≠ 0 ∧ b ≠ 0 := by
  unfold bAndA
  split_ifs with ha hb <;> simp [*, one_ne_zero_pam.symm]

end Helpers

/-! ## 1. Internal Variable Lists (`fNilA`, `fConsA`, `fListHasA`, `fListFreshA`) -/

section VarLists

variable {M : Type} [PAStructure M] [PAModel M]

/-- Empty variable list code `0`. -/
abbrev fNilA (M : Type) [PAStructure M] : PAM M := 0

/-- Nonempty variable list code `mPair x xs + 1`. -/
noncomputable def fConsA (x xs : PAM M) : PAM M := mPair x xs + 1

/-- Head variable of a nonempty variable list code `c ≠ 0`. -/
noncomputable def fListHeadA (c : PAM M) : PAM M := (mUnpair (c - 1)).1

/-- Tail of a nonempty variable list code `c ≠ 0`. -/
noncomputable def fListTailA (c : PAM M) : PAM M := (mUnpair (c - 1)).2

theorem fConsA_ne_zero (x xs : PAM M) : fConsA x xs ≠ 0 :=
  add_one_ne_zero _

theorem fConsA_inj {x₁ xs₁ x₂ xs₂ : PAM M} (h : fConsA x₁ xs₁ = fConsA x₂ xs₂) :
    x₁ = x₂ ∧ xs₁ = xs₂ :=
  mPair_injective ((add_right_inj_pam 1).mp h)

@[simp] theorem fListHeadA_cons (x xs : PAM M) : fListHeadA (fConsA x xs) = x := by
  simp [fListHeadA, fConsA, add_sub_cancel_right_pam, mUnpair_mPair]

@[simp] theorem fListTailA_cons (x xs : PAM M) : fListTailA (fConsA x xs) = xs := by
  simp [fListTailA, fConsA, add_sub_cancel_right_pam, mUnpair_mPair]

theorem fConsA_eta {c : PAM M} (hc : c ≠ 0) :
    c = fConsA (fListHeadA c) (fListTailA c) := by
  rcases lt_trichotomy 0 c with ⟨r, hr⟩ | heq | hneg
  · have h1 : 1 ≤ c := ⟨r, by rw [← hr]; ring⟩
    have hsub : c = (c - 1) + 1 := ((sub_eq_iff_eq_add_pam h1).mp rfl).trans (add_comm 1 (c - 1))
    conv_lhs => rw [hsub]
    unfold fConsA fListHeadA fListTailA
    rw [mPair_mUnpair]
  · exact absurd heq.symm hc
  · exact absurd hneg (not_lt_zero_pam _)

theorem lt_fConsA_left (x xs : PAM M) : x < fConsA x xs :=
  lt_of_le_of_lt (le_mPair_left x xs) (lt_succ_self_pam _)

theorem lt_fConsA_right (x xs : PAM M) : xs < fConsA x xs :=
  lt_of_le_of_lt (le_mPair_right x xs) (lt_succ_self_pam _)

theorem fListTailA_lt {c : PAM M} (hc : c ≠ 0) : fListTailA c < c := by
  conv_rhs => rw [fConsA_eta hc]
  exact lt_fConsA_right _ _

theorem paFun_fConsA {k : ℕ} {fx fxs : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hxs : PAFunN k fxs) : PAFunN k (fun a ↦ fConsA (fx a) (fxs a)) :=
  paFun_add (paFun_mPair hx hxs) (paFun_const 1)

theorem paFun_fListHeadA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun a ↦ fListHeadA (fc a)) :=
  paFun_mUnpair_fst (paFun_sub hc (paFun_const 1))

theorem paFun_fListTailA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun a ↦ fListTailA (fc a)) :=
  paFun_mUnpair_snd (paFun_sub hc (paFun_const 1))

def listHasStep (L : PAM M → PAM M → PAM M → Prop) (c v res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) v rt ∧ res = bOrA (bEqA v (fListHeadA c)) rt)

theorem listHasStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v res : PAM M}
    (hm : ∀ c' v' r', c' < c → L₁ c' v' r' → L₂ c' v' r')
    (h : listHasStep L₁ c v res) : listHasStep L₂ c v res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listHasStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v r₁ r₂ : PAM M}
    (hd : ∀ c' v' s₁ s₂, c' < c → L₁ c' v' s₁ → L₂ c' v' s₂ → s₁ = s₂)
    (h1 : listHasStep L₁ c v r₁) (h2 : listHasStep L₂ c v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listHasSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listHasStep
  mono := listHasStep_mono
  det := listHasStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfv := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfv) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_bOrA (paFun_bEqA (paFun_weaken hfv) (paFun_weaken hhead))
              (paFun_proj (Fin.last 3)))))))
  step_ex c v ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listHasStep) listHasStep_mono c v 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) v
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listHasStep) listHasStep_mono ht1 hl1 c v
          (bOrA (bEqA v (fListHeadA c)) rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Internal membership test `v ∈ c` for an internal variable list `c`, returning `1` or `0`. -/
noncomputable def fListHasA (v c : PAM M) : PAM M :=
  (listHasSpec M).eval c v

theorem paFun_fListHasA {k : ℕ} {fv fc : (Fin k → PAM M) → PAM M}
    (hv : PAFunN k fv) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListHasA (fv xs) (fc xs)) :=
  (listHasSpec M).paFun_app hc hv

@[simp] theorem fListHasA_zero (v : PAM M) : fListHasA v 0 = 0 := by
  have h := (listHasSpec M).spec 0 v
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem fListHasA_cons (v x xs : PAM M) :
    fListHasA v (fConsA x xs) = bOrA (bEqA v x) (fListHasA v xs) := by
  have h := (listHasSpec M).spec (fConsA x xs) v
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListHeadA_cons] at hr; rw [fListTailA_cons] at hrt
    unfold fListHasA
    rw [hr, hrt]

theorem fListHasA_bit (v c : PAM M) : fListHasA v c = 0 ∨ fListHasA v c = 1 := by
  have h := (listHasSpec M).spec c v
  unfold fListHasA
  rcases h with ⟨_, hr⟩ | ⟨_, _, _, hr⟩
  · exact Or.inl hr
  · rw [hr]
    unfold bOrA
    split_ifs <;> simp

def listFreshStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) 0 rt ∧ res = max (fListHeadA c + 1) rt)

theorem listFreshStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listFreshStep L₁ c arg res) : listFreshStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listFreshStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listFreshStep L₁ c arg r₁) (h2 : listFreshStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listFreshSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listFreshStep
  mono := listFreshStep_mono
  det := listFreshStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_const 0) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_max (paFun_add (paFun_weaken hhead) (paFun_const 1))
              (paFun_proj (Fin.last 3)))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listFreshStep) listFreshStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) 0
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listFreshStep) listFreshStep_mono ht1 hl1 c arg
          (max (fListHeadA c + 1) rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Strict upper bound `fListFreshA c` strictly above all variables in list `c`. -/
noncomputable def fListFreshA (c : PAM M) : PAM M :=
  (listFreshSpec M).eval c 0

theorem paFun_fListFreshA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListFreshA (fc xs)) :=
  (listFreshSpec M).paFun_app hc (paFun_const 0)

@[simp] theorem fListFreshA_zero : fListFreshA (0 : PAM M) = 0 := by
  have h := (listFreshSpec M).spec 0 0
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem fListFreshA_cons (x xs : PAM M) :
    fListFreshA (fConsA x xs) = max (x + 1) (fListFreshA xs) := by
  have h := (listFreshSpec M).spec (fConsA x xs) 0
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListHeadA_cons] at hr; rw [fListTailA_cons] at hrt
    unfold fListFreshA
    rw [hr, hrt]

theorem fListHasA_eq_zero_of_ge {v c : PAM M} (hv : fListFreshA c ≤ v) :
    fListHasA v c = 0 := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ v₀ : PAM M, fListFreshA c₀ ≤ v₀ → fListHasA v₀ c₀ = 0) :=
    by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListFreshA (xs 0) ≤ xs 1 → fListHasA (xs 1) (xs 0) = 0) :=
      paDef_imp
        (paDef_le (paFun_fListFreshA (paFun_proj 0)) (paFun_proj 1))
        (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih v₀ hv₀ ↦ ?_) c v hv
  by_cases hc : c₀ = 0
  · subst hc; exact fListHasA_zero v₀
  · have hc' : c₀ = fConsA (fListHeadA c₀) (fListTailA c₀) := fConsA_eta hc
    conv_lhs => rw [hc', fListHasA_cons]
    have hfr : max (fListHeadA c₀ + 1) (fListFreshA (fListTailA c₀)) ≤ v₀ := by
      rw [← fListFreshA_cons, ← hc']
      exact hv₀
    rw [max_le_iff] at hfr
    have hne : v₀ ≠ fListHeadA c₀ := by
      intro heq
      rw [heq] at hfr
      exact not_lt_of_ge hfr.1 (lt_succ_self_pam _)
    have htail := ih (fListTailA c₀) (fListTailA_lt hc) v₀ hfr.2
    exact (bOrA_zero_iff _ _).mpr ⟨(bEqA_zero_iff _ _).mpr hne, htail⟩

end VarLists

/-! ## 2. Mod-6 Internal `FOFormula` Constructors and Unpackers -/

section FormulaAST

variable {M : Type} [PAStructure M] [PAModel M]

/-- Internal `⊥` code. -/
abbrev fBotA (M : Type) [PAStructure M] : PAM M := 0

/-- Internal `x = y` code. -/
noncomputable def fEqA (x y : PAM M) : PAM M := 6 * mPair x y + 1

/-- Internal `x ∈ y` code. -/
noncomputable def fMemA (x y : PAM M) : PAM M := 6 * mPair x y + 2

/-- Internal `pred i xs` code (`xs` a variable list code). -/
noncomputable def fPredA (i xs : PAM M) : PAM M := 6 * mPair i xs + 3

/-- Internal `φ → ψ` code. -/
noncomputable def fImpA (φ ψ : PAM M) : PAM M := 6 * mPair φ ψ + 4

/-- Internal `∀ x, φ` code. -/
noncomputable def fAllA (x φ : PAM M) : PAM M := 6 * mPair x φ + 5

/-- Mod-6 tag of a formula code. -/
noncomputable def fTagA (φ : PAM M) : PAM M := φ % 6

/-- Payload `φ / 6` of a formula code. -/
noncomputable def fPayA (φ : PAM M) : PAM M := φ / 6

/-- First pair component of a formula payload. -/
noncomputable def fArg1A (φ : PAM M) : PAM M := (mUnpair (fPayA φ)).1

/-- Second pair component of a formula payload. -/
noncomputable def fArg2A (φ : PAM M) : PAM M := (mUnpair (fPayA φ)).2

theorem paFun_fEqA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) : PAFunN k (fun xs ↦ fEqA (fx xs) (fy xs)) :=
  paFun_add (paFun_mul (paFun_const 6) (paFun_mPair hx hy)) (paFun_const 1)

theorem paFun_fMemA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) : PAFunN k (fun xs ↦ fMemA (fx xs) (fy xs)) :=
  paFun_add (paFun_mul (paFun_const 6) (paFun_mPair hx hy)) (paFun_const 2)

theorem paFun_fPredA {k : ℕ} {fi fxs : (Fin k → PAM M) → PAM M}
    (hi : PAFunN k fi) (hxs : PAFunN k fxs) : PAFunN k (fun xs ↦ fPredA (fi xs) (fxs xs)) :=
  paFun_add (paFun_mul (paFun_const 6) (paFun_mPair hi hxs)) (paFun_const 3)

theorem paFun_fImpA {k : ℕ} {fφ fψ : (Fin k → PAM M) → PAM M}
    (hφ : PAFunN k fφ) (hψ : PAFunN k fψ) : PAFunN k (fun xs ↦ fImpA (fφ xs) (fψ xs)) :=
  paFun_add (paFun_mul (paFun_const 6) (paFun_mPair hφ hψ)) (paFun_const 4)

theorem paFun_fAllA {k : ℕ} {fx fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hφ : PAFunN k fφ) : PAFunN k (fun xs ↦ fAllA (fx xs) (fφ xs)) :=
  paFun_add (paFun_mul (paFun_const 6) (paFun_mPair hx hφ)) (paFun_const 5)

theorem paFun_fTagA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fTagA (f xs)) :=
  paFun_mod hf (paFun_const 6)

theorem paFun_fPayA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fPayA (f xs)) :=
  paFun_div hf (paFun_const 6)

theorem paFun_fArg1A {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fArg1A (f xs)) :=
  paFun_mUnpair_fst (paFun_fPayA hf)

theorem paFun_fArg2A {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fArg2A (f xs)) :=
  paFun_mUnpair_snd (paFun_fPayA hf)

private theorem fPay_tag_pack (a b : PAM M) {t : ℕ} (ht : t < 6) :
    fPayA (6 * mPair a b + (t : PAM M)) = mPair a b ∧
      fTagA (6 * mPair a b + (t : PAM M)) = (t : PAM M) :=
  (div_mod_eq_iff (natCast_lt_iff.mpr ht)).mpr rfl

@[simp] theorem fTagA_zero : fTagA (0 : PAM M) = 0 :=
  ((div_mod_eq_iff (q := 0) (natCast_lt_iff.mpr (by decide : 0 < 6))).mpr (by ring)).2

@[simp] theorem fTagA_eq (x y : PAM M) : fTagA (fEqA x y) = 1 := by
  simpa [fEqA] using (fPay_tag_pack x y (t := 1) (by decide)).2

@[simp] theorem fTagA_mem (x y : PAM M) : fTagA (fMemA x y) = 2 := by
  simpa [fMemA] using (fPay_tag_pack x y (t := 2) (by decide)).2

@[simp] theorem fTagA_pred (i xs : PAM M) : fTagA (fPredA i xs) = 3 := by
  simpa [fPredA] using (fPay_tag_pack i xs (t := 3) (by decide)).2

@[simp] theorem fTagA_imp (φ ψ : PAM M) : fTagA (fImpA φ ψ) = 4 := by
  simpa [fImpA] using (fPay_tag_pack φ ψ (t := 4) (by decide)).2

@[simp] theorem fTagA_all (x φ : PAM M) : fTagA (fAllA x φ) = 5 := by
  simpa [fAllA] using (fPay_tag_pack x φ (t := 5) (by decide)).2

@[simp] theorem fArg1A_eq (x y : PAM M) : fArg1A (fEqA x y) = x := by
  unfold fArg1A
  have hp : fPayA (fEqA x y) = mPair x y := by
    simpa [fEqA] using (fPay_tag_pack x y (t := 1) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg2A_eq (x y : PAM M) : fArg2A (fEqA x y) = y := by
  unfold fArg2A
  have hp : fPayA (fEqA x y) = mPair x y := by
    simpa [fEqA] using (fPay_tag_pack x y (t := 1) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg1A_mem (x y : PAM M) : fArg1A (fMemA x y) = x := by
  unfold fArg1A
  have hp : fPayA (fMemA x y) = mPair x y := by
    simpa [fMemA] using (fPay_tag_pack x y (t := 2) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg2A_mem (x y : PAM M) : fArg2A (fMemA x y) = y := by
  unfold fArg2A
  have hp : fPayA (fMemA x y) = mPair x y := by
    simpa [fMemA] using (fPay_tag_pack x y (t := 2) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg1A_pred (i xs : PAM M) : fArg1A (fPredA i xs) = i := by
  unfold fArg1A
  have hp : fPayA (fPredA i xs) = mPair i xs := by
    simpa [fPredA] using (fPay_tag_pack i xs (t := 3) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg2A_pred (i xs : PAM M) : fArg2A (fPredA i xs) = xs := by
  unfold fArg2A
  have hp : fPayA (fPredA i xs) = mPair i xs := by
    simpa [fPredA] using (fPay_tag_pack i xs (t := 3) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg1A_imp (φ ψ : PAM M) : fArg1A (fImpA φ ψ) = φ := by
  unfold fArg1A
  have hp : fPayA (fImpA φ ψ) = mPair φ ψ := by
    simpa [fImpA] using (fPay_tag_pack φ ψ (t := 4) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg2A_imp (φ ψ : PAM M) : fArg2A (fImpA φ ψ) = ψ := by
  unfold fArg2A
  have hp : fPayA (fImpA φ ψ) = mPair φ ψ := by
    simpa [fImpA] using (fPay_tag_pack φ ψ (t := 4) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg1A_all (x φ : PAM M) : fArg1A (fAllA x φ) = x := by
  unfold fArg1A
  have hp : fPayA (fAllA x φ) = mPair x φ := by
    simpa [fAllA] using (fPay_tag_pack x φ (t := 5) (by decide)).1
  rw [hp, mUnpair_mPair]

@[simp] theorem fArg2A_all (x φ : PAM M) : fArg2A (fAllA x φ) = φ := by
  unfold fArg2A
  have hp : fPayA (fAllA x φ) = mPair x φ := by
    simpa [fAllA] using (fPay_tag_pack x φ (t := 5) (by decide)).1
  rw [hp, mUnpair_mPair]

theorem fEqA_inj {x₁ y₁ x₂ y₂ : PAM M} (h : fEqA x₁ y₁ = fEqA x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by rw [← fArg1A_eq x₁ y₁, h, fArg1A_eq], by rw [← fArg2A_eq x₁ y₁, h, fArg2A_eq]⟩

theorem fMemA_inj {x₁ y₁ x₂ y₂ : PAM M} (h : fMemA x₁ y₁ = fMemA x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by rw [← fArg1A_mem x₁ y₁, h, fArg1A_mem], by rw [← fArg2A_mem x₁ y₁, h, fArg2A_mem]⟩

theorem fPredA_inj {i₁ xs₁ i₂ xs₂ : PAM M} (h : fPredA i₁ xs₁ = fPredA i₂ xs₂) :
    i₁ = i₂ ∧ xs₁ = xs₂ :=
  ⟨by rw [← fArg1A_pred i₁ xs₁, h, fArg1A_pred], by rw [← fArg2A_pred i₁ xs₁, h, fArg2A_pred]⟩

theorem fImpA_inj {φ₁ ψ₁ φ₂ ψ₂ : PAM M} (h : fImpA φ₁ ψ₁ = fImpA φ₂ ψ₂) :
    φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨by rw [← fArg1A_imp φ₁ ψ₁, h, fArg1A_imp], by rw [← fArg2A_imp φ₁ ψ₁, h, fArg2A_imp]⟩

theorem fAllA_inj {x₁ φ₁ x₂ φ₂ : PAM M} (h : fAllA x₁ φ₁ = fAllA x₂ φ₂) :
    x₁ = x₂ ∧ φ₁ = φ₂ :=
  ⟨by rw [← fArg1A_all x₁ φ₁, h, fArg1A_all], by rw [← fArg2A_all x₁ φ₁, h, fArg2A_all]⟩

theorem fTagA_lt_six (φ : PAM M) : fTagA φ < 6 :=
  mod_lt_pam φ (by simpa using (natCast_lt_iff (M := M) (m := 0) (n := 6)).mpr (by decide))

private theorem tag_cases_six {t : PAM M} (ht : t < 6) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
  have h5 : t ≤ 5 := lt_add_one_iff_le.mp (by simpa [show (6 : PAM M) = 5 + 1 by ring] using ht)
  rcases le_iff_lt_or_eq.mp h5 with hlt5 | rfl
  · have h4 : t ≤ 4 := lt_add_one_iff_le.mp (by simpa [show (5 : PAM M) = 4 + 1 by ring] using hlt5)
    rcases le_iff_lt_or_eq.mp h4 with hlt4 | rfl
    · have h3 : t ≤ 3 :=
        lt_add_one_iff_le.mp (by simpa [show (4 : PAM M) = 3 + 1 by ring] using hlt4)
      rcases le_iff_lt_or_eq.mp h3 with hlt3 | rfl
      · have h2 : t ≤ 2 :=
          lt_add_one_iff_le.mp (by simpa [show (3 : PAM M) = 2 + 1 by ring] using hlt3)
        rcases le_iff_lt_or_eq.mp h2 with hlt2 | rfl
        · have h1 : t ≤ 1 :=
            lt_add_one_iff_le.mp (by simpa [show (2 : PAM M) = 1 + 1 by ring] using hlt2)
          rcases le_iff_lt_or_eq.mp h1 with hlt1 | rfl
          · exact Or.inl (le_zero_iff_pam.mp (lt_add_one_iff_le.mp (by simpa using hlt1)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem tag_ne {a b : ℕ} (hab : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  fun h ↦ hab (natCast_inj_pam.mp h)

theorem fArg_lt_of_fTag_ne_zero {φ : PAM M} (ht : fTagA φ ≠ 0) :
    fArg1A φ < φ ∧ fArg2A φ < φ := by
  have hpos : 0 < fTagA φ := by
    rcases lt_trichotomy 0 (fTagA φ) with h | h | h
    · exact h
    · exact absurd h.symm ht
    · exact absurd h (not_lt_zero_pam _)
  rcases hpos with ⟨r, hr⟩
  have hdiv : 6 * fPayA φ + fTagA φ = φ := div_add_mod_pam φ 6
  have hlt6 : fPayA φ < φ := by
    refine ⟨5 * fPayA φ + r, ?_⟩
    calc fPayA φ + 1 + (5 * fPayA φ + r)
      _ = 6 * fPayA φ + (0 + 1 + r) := by ring
      _ = 6 * fPayA φ + fTagA φ := by rw [hr]
      _ = φ := hdiv
  have h1 : fArg1A φ ≤ fPayA φ := by
    unfold fArg1A
    conv_rhs => rw [← mPair_mUnpair (fPayA φ)]
    exact le_mPair_left _ _
  have h2 : fArg2A φ ≤ fPayA φ := by
    unfold fArg2A
    conv_rhs => rw [← mPair_mUnpair (fPayA φ)]
    exact le_mPair_right _ _
  exact ⟨lt_of_le_of_lt h1 hlt6, lt_of_le_of_lt h2 hlt6⟩

theorem lt_fImpA_left (φ ψ : PAM M) : φ < fImpA φ ψ := by
  have h := (fArg_lt_of_fTag_ne_zero (φ := fImpA φ ψ) (by
    rw [fTagA_imp]
    simpa using tag_ne (M := M) (by decide : 4 ≠ 0))).1
  simpa [fArg1A_imp] using h

theorem lt_fImpA_right (φ ψ : PAM M) : ψ < fImpA φ ψ := by
  have h := (fArg_lt_of_fTag_ne_zero (φ := fImpA φ ψ) (by
    rw [fTagA_imp]
    simpa using tag_ne (M := M) (by decide : 4 ≠ 0))).2
  simpa [fArg2A_imp] using h

theorem lt_fAllA_left (x φ : PAM M) : x < fAllA x φ := by
  have h := (fArg_lt_of_fTag_ne_zero (φ := fAllA x φ) (by
    rw [fTagA_all]
    simpa using tag_ne (M := M) (by decide : 5 ≠ 0))).1
  simpa [fArg1A_all] using h

theorem lt_fAllA_right (x φ : PAM M) : φ < fAllA x φ := by
  have h := (fArg_lt_of_fTag_ne_zero (φ := fAllA x φ) (by
    rw [fTagA_all]
    simpa using tag_ne (M := M) (by decide : 5 ≠ 0))).2
  simpa [fArg2A_all] using h

theorem fCasesA (φ : PAM M) :
    fTagA φ = 0 ∨
    φ = fEqA (fArg1A φ) (fArg2A φ) ∨
    φ = fMemA (fArg1A φ) (fArg2A φ) ∨
    φ = fPredA (fArg1A φ) (fArg2A φ) ∨
    φ = fImpA (fArg1A φ) (fArg2A φ) ∨
    φ = fAllA (fArg1A φ) (fArg2A φ) := by
  have hrecon : 6 * mPair (fArg1A φ) (fArg2A φ) + fTagA φ = φ := by
    unfold fArg1A fArg2A
    rw [mPair_mUnpair]
    exact div_add_mod_pam φ 6
  rcases tag_cases_six (fTagA_lt_six φ) with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by unfold fEqA; rw [← h1, hrecon]))
  · exact Or.inr (Or.inr (Or.inl (by unfold fMemA; rw [← h2, hrecon])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold fPredA; rw [← h3, hrecon]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold fImpA; rw [← h4, hrecon])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold fAllA; rw [← h5, hrecon])))))

end FormulaAST

/-! ## 3. Internal `usesVarA`, `hasFreeA`, `hasBoundA`, and `freshVarA` -/

section Vars

variable {M : Type} [PAStructure M] [PAModel M]

private theorem fTag_absurd {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem tag12_disj {c : PAM M} (ht1 : fTagA c = 1 ∨ fTagA c = 2)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M)) (hb1 : 1 ≠ b := by decide) (hb2 : 2 ≠
      b := by decide) :
    False := by
  rcases ht1 with h | h
  · exact fTag_absurd 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2

private theorem tag03_disj {c : PAM M}
    (ht : fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb0 : 0 ≠ b := by decide) (hb1 : 1 ≠ b := by decide)
    (hb2 : 2 ≠ b := by decide) (hb3 : 3 ≠ b := by decide) : False := by
  rcases ht with h | h | h | h
  · exact fTag_absurd 0 b (by simpa only [Nat.cast_zero] using h) hb hb0
  · exact fTag_absurd 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2
  · exact fTag_absurd 3 b (by simpa only [Nat.cast_ofNat] using h) hb hb3

def usesVarStep (L : PAM M → PAM M → PAM M → Prop) (c v res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = 0) ∨
  ((fTagA c = 1 ∨ fTagA c = 2) ∧ res = bOrA (bEqA v (fArg1A c)) (bEqA v (fArg2A c))) ∨
  (fTagA c = 3 ∧ res = fListHasA v (fArg2A c)) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) v r₁ ∧ L (fArg2A c) v r₂ ∧ res = bOrA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) v r₁ ∧ res = bOrA (bEqA v (fArg1A c)) r₁)

theorem usesVarStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v res : PAM M}
    (hm : ∀ c' v' r', c' < c → L₁ c' v' r' → L₂ c' v' r')
    (h : usesVarStep L₁ c v res) : usesVarStep L₂ c v res := by
  rcases h with h0 | h12 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h12)
  · exact Or.inr (Or.inr (Or.inl h3))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂,
      rfl⟩)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)))

theorem usesVarStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v r₁ r₂ : PAM M}
    (hd : ∀ c' v' s₁ s₂, c' < c → L₁ c' v' s₁ → L₂ c' v' s₂ → s₁ = s₂)
    (h1 : usesVarStep L₁ c v r₁) (h2 : usesVarStep L₂ c v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1,
    ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag12_disj ht2 0 (by simpa only [Nat.cast_zero] using ht1))
    · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (tag12_disj ht1 0 (by simpa only [Nat.cast_zero] using ht2))
    · rfl
    · exact False.elim (tag12_disj ht1 3 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag12_disj ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag12_disj ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd 3 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 3 (by simpa only [Nat.cast_ofNat] using ht1))
    · rfl
    · exact False.elim (fTag_absurd 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd 4 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (fTag_absurd 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def usesVarSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := usesVarStep
  mono := usesVarStep_mono
  det := usesVarStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfv := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd12 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 1)) (paDef_eq htag (paFun_const 2)))
      (paDef_eq hfr (paFun_bOrA (paFun_bEqA hfv ha1) (paFun_bEqA hfv ha2)))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_eq hfr (paFun_fListHasA hfv ha2))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfv)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfv)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_bOrA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfv) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_bOrA (paFun_bEqA (paFun_weaken hfv) (paFun_weaken ha1))
            (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd12 (paDef_or hd3 (paDef_or hd4 hd5)))
  step_ex c v ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := usesVarStep) usesVarStep_mono c v 0 (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := usesVarStep) usesVarStep_mono c v
          (bOrA (bEqA v (fArg1A c)) (bEqA v (fArg2A c)))
          (Or.inr (Or.inl ⟨Or.inl ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := usesVarStep) usesVarStep_mono c v
          (bOrA (bEqA v (fArg1A c)) (bEqA v (fArg2A c)))
          (Or.inr (Or.inl ⟨Or.inr ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := usesVarStep) usesVarStep_mono c v (fListHasA v (fArg2A c))
          (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 v
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 v
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := usesVarStep) usesVarStep_mono ht1 hl1 ht2 hl2 c v
          (bOrA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 v
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := usesVarStep) usesVarStep_mono ht1 hl1 c v
          (bOrA (bEqA v (fArg1A c)) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal `usesVar` predicate (`1` iff variable `v` occurs in formula code `φ`, else `0`). -/
noncomputable def usesVarA (v φ : PAM M) : PAM M :=
  (usesVarSpec M).eval φ v

theorem paFun_usesVarA {k : ℕ} {fv fφ : (Fin k → PAM M) → PAM M}
    (hv : PAFunN k fv) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ usesVarA (fv xs) (fφ xs)) :=
  (usesVarSpec M).paFun_app hφ hv

@[simp] theorem usesVarA_of_fTag_zero {v φ : PAM M} (hz : fTagA φ = 0) : usesVarA v φ = 0 := by
  have h := (usesVarSpec M).spec φ v
  unfold usesVarA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (tag12_disj ht 0 (by simpa only [Nat.cast_zero] using hz))
  · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem usesVarA_bot (v : PAM M) : usesVarA v (fBotA M) = 0 :=
  usesVarA_of_fTag_zero fTagA_zero

@[simp] theorem usesVarA_eq (v x y : PAM M) :
    usesVarA v (fEqA x y) = bOrA (bEqA v x) (bEqA v y) := by
  have h := (usesVarSpec M).spec (fEqA x y) v
  unfold usesVarA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · simp only [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem usesVarA_mem (v x y : PAM M) :
    usesVarA v (fMemA x y) = bOrA (bEqA v x) (bEqA v y) := by
  have h := (usesVarSpec M).spec (fMemA x y) v
  unfold usesVarA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · simp only [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem usesVarA_pred (v i xs : PAM M) :
    usesVarA v (fPredA i xs) = fListHasA v xs := by
  have h := (usesVarSpec M).spec (fPredA i xs) v
  unfold usesVarA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (tag12_disj ht 3 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · simp only [fArg2A_pred] at hr; exact hr
  · exact False.elim (fTag_absurd 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem usesVarA_imp (v φ ψ : PAM M) :
    usesVarA v (fImpA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  have h := (usesVarSpec M).spec (fImpA φ ψ) v
  unfold usesVarA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (tag12_disj ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem usesVarA_all (v x φ : PAM M) :
    usesVarA v (fAllA x φ) = bOrA (bEqA v x) (usesVarA v φ) := by
  have h := (usesVarSpec M).spec (fAllA x φ) v
  unfold usesVarA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (tag12_disj ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

theorem usesVarA_bit (v φ : PAM M) : usesVarA v φ = 0 ∨ usesVarA v φ = 1 := by
  rcases fCasesA φ with hz | h | h | h | h | h
  · rw [usesVarA_of_fTag_zero hz]; exact Or.inl rfl
  · rw [h, usesVarA_eq]; unfold bOrA; split_ifs <;> simp
  · rw [h, usesVarA_mem]; unfold bOrA; split_ifs <;> simp
  · rw [h, usesVarA_pred]; exact fListHasA_bit v _
  · rw [h, usesVarA_imp]; unfold bOrA; split_ifs <;> simp
  · rw [h, usesVarA_all]; unfold bOrA; split_ifs <;> simp

def hasFreeStep (L : PAM M → PAM M → PAM M → Prop) (c v res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = 0) ∨
  ((fTagA c = 1 ∨ fTagA c = 2) ∧ res = bOrA (bEqA v (fArg1A c)) (bEqA v (fArg2A c))) ∨
  (fTagA c = 3 ∧ res = fListHasA v (fArg2A c)) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) v r₁ ∧ L (fArg2A c) v r₂ ∧ res = bOrA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) v r₁ ∧ res = bAndA (bNotA (bEqA v (fArg1A c))) r₁)

theorem hasFreeStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v res : PAM M}
    (hm : ∀ c' v' r', c' < c → L₁ c' v' r' → L₂ c' v' r')
    (h : hasFreeStep L₁ c v res) : hasFreeStep L₂ c v res := by
  rcases h with h0 | h12 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h12)
  · exact Or.inr (Or.inr (Or.inl h3))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂,
      rfl⟩)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)))

theorem hasFreeStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v r₁ r₂ : PAM M}
    (hd : ∀ c' v' s₁ s₂, c' < c → L₁ c' v' s₁ → L₂ c' v' s₂ → s₁ = s₂)
    (h1 : hasFreeStep L₁ c v r₁) (h2 : hasFreeStep L₂ c v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1,
    ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag12_disj ht2 0 (by simpa only [Nat.cast_zero] using ht1))
    · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (tag12_disj ht1 0 (by simpa only [Nat.cast_zero] using ht2))
    · rfl
    · exact False.elim (tag12_disj ht1 3 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag12_disj ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag12_disj ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd 3 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 3 (by simpa only [Nat.cast_ofNat] using ht1))
    · rfl
    · exact False.elim (fTag_absurd 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd 4 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (fTag_absurd 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def hasFreeSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := hasFreeStep
  mono := hasFreeStep_mono
  det := hasFreeStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfv := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd12 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 1)) (paDef_eq htag (paFun_const 2)))
      (paDef_eq hfr (paFun_bOrA (paFun_bEqA hfv ha1) (paFun_bEqA hfv ha2)))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_eq hfr (paFun_fListHasA hfv ha2))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfv)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfv)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_bOrA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfv) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_bAndA (paFun_bNotA (paFun_bEqA (paFun_weaken hfv) (paFun_weaken ha1)))
            (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd12 (paDef_or hd3 (paDef_or hd4 hd5)))
  step_ex c v ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasFreeStep) hasFreeStep_mono c v 0 (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasFreeStep) hasFreeStep_mono c v
          (bOrA (bEqA v (fArg1A c)) (bEqA v (fArg2A c)))
          (Or.inr (Or.inl ⟨Or.inl ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasFreeStep) hasFreeStep_mono c v
          (bOrA (bEqA v (fArg1A c)) (bEqA v (fArg2A c)))
          (Or.inr (Or.inl ⟨Or.inr ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasFreeStep) hasFreeStep_mono c v (fListHasA v (fArg2A c))
          (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 v
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 v
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := hasFreeStep) hasFreeStep_mono ht1 hl1 ht2 hl2 c v
          (bOrA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 v
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := hasFreeStep) hasFreeStep_mono ht1 hl1 c v
          (bAndA (bNotA (bEqA v (fArg1A c))) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal `hasFree` predicate (`1` iff variable `v` occurs free in formula code `φ`, else `0`).
-/
noncomputable def hasFreeA (v φ : PAM M) : PAM M :=
  (hasFreeSpec M).eval φ v

theorem paFun_hasFreeA {k : ℕ} {fv fφ : (Fin k → PAM M) → PAM M}
    (hv : PAFunN k fv) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ hasFreeA (fv xs) (fφ xs)) :=
  (hasFreeSpec M).paFun_app hφ hv

@[simp] theorem hasFreeA_of_fTag_zero {v φ : PAM M} (hz : fTagA φ = 0) : hasFreeA v φ = 0 := by
  have h := (hasFreeSpec M).spec φ v
  unfold hasFreeA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (tag12_disj ht 0 (by simpa only [Nat.cast_zero] using hz))
  · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem hasFreeA_bot (v : PAM M) : hasFreeA v (fBotA M) = 0 :=
  hasFreeA_of_fTag_zero fTagA_zero

@[simp] theorem hasFreeA_eq (v x y : PAM M) :
    hasFreeA v (fEqA x y) = bOrA (bEqA v x) (bEqA v y) := by
  have h := (hasFreeSpec M).spec (fEqA x y) v
  unfold hasFreeA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · simp only [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem hasFreeA_mem (v x y : PAM M) :
    hasFreeA v (fMemA x y) = bOrA (bEqA v x) (bEqA v y) := by
  have h := (hasFreeSpec M).spec (fMemA x y) v
  unfold hasFreeA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · simp only [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem hasFreeA_pred (v i xs : PAM M) :
    hasFreeA v (fPredA i xs) = fListHasA v xs := by
  have h := (hasFreeSpec M).spec (fPredA i xs) v
  unfold hasFreeA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (tag12_disj ht 3 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · simp only [fArg2A_pred] at hr; exact hr
  · exact False.elim (fTag_absurd 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem hasFreeA_imp (v φ ψ : PAM M) :
    hasFreeA v (fImpA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  have h := (hasFreeSpec M).spec (fImpA φ ψ) v
  unfold hasFreeA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (tag12_disj ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem hasFreeA_all (v x φ : PAM M) :
    hasFreeA v (fAllA x φ) = bAndA (bNotA (bEqA v x)) (hasFreeA v φ) := by
  have h := (hasFreeSpec M).spec (fAllA x φ) v
  unfold hasFreeA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (tag12_disj ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

theorem hasFreeA_bit (v φ : PAM M) : hasFreeA v φ = 0 ∨ hasFreeA v φ = 1 := by
  rcases fCasesA φ with hz | h | h | h | h | h
  · rw [hasFreeA_of_fTag_zero hz]; exact Or.inl rfl
  · rw [h, hasFreeA_eq]; unfold bOrA; split_ifs <;> simp
  · rw [h, hasFreeA_mem]; unfold bOrA; split_ifs <;> simp
  · rw [h, hasFreeA_pred]; exact fListHasA_bit v _
  · rw [h, hasFreeA_imp]; unfold bOrA; split_ifs <;> simp
  · rw [h, hasFreeA_all]; unfold bAndA; split_ifs <;> simp

def hasBoundStep (L : PAM M → PAM M → PAM M → Prop) (c v res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) v r₁ ∧ L (fArg2A c) v r₂ ∧ res = bOrA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) v r₁ ∧ res = bOrA (bEqA v (fArg1A c)) r₁)

theorem hasBoundStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v res : PAM M}
    (hm : ∀ c' v' r', c' < c → L₁ c' v' r' → L₂ c' v' r')
    (h : hasBoundStep L₁ c v res) : hasBoundStep L₂ c v res := by
  rcases h with h03 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h03
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)

theorem hasBoundStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c v r₁ r₂ : PAM M}
    (hd : ∀ c' v' s₁ s₂, c' < c → L₁ c' v' s₁ → L₂ c' v' s₂ → s₁ = s₂)
    (h1 : hasBoundStep L₁ c v r₁) (h2 : hasBoundStep L₂ c v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag03_disj ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag03_disj ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (tag03_disj ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (tag03_disj ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def hasBoundSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := hasBoundStep
  mono := hasBoundStep_mono
  det := hasBoundStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfv := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd03 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1))
          (paDef_or (paDef_eq htag (paFun_const 2)) (paDef_eq htag (paFun_const 3)))))
      (paDef_eq hfr (paFun_const 0))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfv)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfv)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_bOrA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfv) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_bOrA (paFun_bEqA (paFun_weaken hfv) (paFun_weaken ha1))
            (paFun_proj (Fin.last 3))))))
    exact paDef_or hd03 (paDef_or hd4 hd5)
  step_ex c v ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasBoundStep) hasBoundStep_mono c v 0 (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasBoundStep) hasBoundStep_mono c v 0
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasBoundStep) hasBoundStep_mono c v 0
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := hasBoundStep) hasBoundStep_mono c v 0
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 v
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 v
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := hasBoundStep) hasBoundStep_mono ht1 hl1 ht2 hl2 c v
          (bOrA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 v
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := hasBoundStep) hasBoundStep_mono ht1 hl1 c v
          (bOrA (bEqA v (fArg1A c)) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal `hasBound` predicate (`1` iff variable `v` is bound in `φ`, else `0`). -/
noncomputable def hasBoundA (v φ : PAM M) : PAM M :=
  (hasBoundSpec M).eval φ v

theorem paFun_hasBoundA {k : ℕ} {fv fφ : (Fin k → PAM M) → PAM M}
    (hv : PAFunN k fv) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ hasBoundA (fv xs) (fφ xs)) :=
  (hasBoundSpec M).paFun_app hφ hv

@[simp] theorem hasBoundA_of_fTag_le_three {v φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) : hasBoundA v φ = 0 := by
  have h := (hasBoundSpec M).spec φ v
  unfold hasBoundA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem hasBoundA_bot (v : PAM M) : hasBoundA v (fBotA M) = 0 :=
  hasBoundA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem hasBoundA_eq (v x y : PAM M) : hasBoundA v (fEqA x y) = 0 :=
  hasBoundA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem hasBoundA_mem (v x y : PAM M) : hasBoundA v (fMemA x y) = 0 :=
  hasBoundA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y))))

@[simp] theorem hasBoundA_pred (v i xs : PAM M) : hasBoundA v (fPredA i xs) = 0 :=
  hasBoundA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs))))

@[simp] theorem hasBoundA_imp (v φ ψ : PAM M) :
    hasBoundA v (fImpA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  have h := (hasBoundSpec M).spec (fImpA φ ψ) v
  unfold hasBoundA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem hasBoundA_all (v x φ : PAM M) :
    hasBoundA v (fAllA x φ) = bOrA (bEqA v x) (hasBoundA v φ) := by
  have h := (hasBoundSpec M).spec (fAllA x φ) v
  unfold hasBoundA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag03_disj ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

theorem hasBoundA_bit (v φ : PAM M) : hasBoundA v φ = 0 ∨ hasBoundA v φ = 1 := by
  rcases fCasesA φ with hz | h | h | h | h | h
  · rw [hasBoundA_of_fTag_le_three (Or.inl hz)]; exact Or.inl rfl
  · rw [h, hasBoundA_eq]; exact Or.inl rfl
  · rw [h, hasBoundA_mem]; exact Or.inl rfl
  · rw [h, hasBoundA_pred]; exact Or.inl rfl
  · rw [h, hasBoundA_imp]; unfold bOrA; split_ifs <;> simp
  · rw [h, hasBoundA_all]; unfold bOrA; split_ifs <;> simp

def freshVarStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = 0) ∨
  ((fTagA c = 1 ∨ fTagA c = 2) ∧ res = max (fArg1A c + 1) (fArg2A c + 1)) ∨
  (fTagA c = 3 ∧ res = fListFreshA (fArg2A c)) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = max r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = max (fArg1A c + 1) r₁)

theorem freshVarStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : freshVarStep L₁ c arg res) : freshVarStep L₂ c arg res := by
  rcases h with h0 | h12 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h12)
  · exact Or.inr (Or.inr (Or.inl h3))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂,
      rfl⟩)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)))

theorem freshVarStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : freshVarStep L₁ c arg r₁) (h2 : freshVarStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1,
    ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag12_disj ht2 0 (by simpa only [Nat.cast_zero] using ht1))
    · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (tag12_disj ht1 0 (by simpa only [Nat.cast_zero] using ht2))
    · rfl
    · exact False.elim (tag12_disj ht1 3 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag12_disj ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag12_disj ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd 3 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 3 (by simpa only [Nat.cast_ofNat] using ht1))
    · rfl
    · exact False.elim (fTag_absurd 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd 4 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (fTag_absurd 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (tag12_disj ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def freshVarSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := freshVarStep
  mono := freshVarStep_mono
  det := freshVarStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd12 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 1)) (paDef_eq htag (paFun_const 2)))
      (paDef_eq hfr (paFun_max (paFun_add ha1 (paFun_const 1)) (paFun_add ha2 (paFun_const 1))))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_eq hfr (paFun_fListFreshA ha2))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_max (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_max (paFun_add (paFun_weaken ha1) (paFun_const 1)) (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd12 (paDef_or hd3 (paDef_or hd4 hd5)))
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freshVarStep) freshVarStep_mono c arg 0 (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freshVarStep) freshVarStep_mono c arg
          (max (fArg1A c + 1) (fArg2A c + 1)) (Or.inr (Or.inl ⟨Or.inl ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freshVarStep) freshVarStep_mono c arg
          (max (fArg1A c + 1) (fArg2A c + 1)) (Or.inr (Or.inl ⟨Or.inr ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freshVarStep) freshVarStep_mono c arg
          (fListFreshA (fArg2A c)) (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := freshVarStep) freshVarStep_mono ht1 hl1 ht2 hl2 c arg
          (max r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := freshVarStep) freshVarStep_mono ht1 hl1 c arg
          (max (fArg1A c + 1) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Fresh variable strictly above all variables occurring (free or bound) in formula code `φ`. -/
noncomputable def freshVarA (φ : PAM M) : PAM M :=
  (freshVarSpec M).eval φ 0

theorem paFun_freshVarA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freshVarA (fφ xs)) :=
  (freshVarSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem freshVarA_of_fTag_zero {φ : PAM M} (hz : fTagA φ = 0) : freshVarA φ = 0 := by
  have h := (freshVarSpec M).spec φ 0
  unfold freshVarA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (tag12_disj ht 0 (by simpa only [Nat.cast_zero] using hz))
  · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem freshVarA_bot : freshVarA (fBotA M) = 0 :=
  freshVarA_of_fTag_zero fTagA_zero

@[simp] theorem freshVarA_eq (x y : PAM M) : freshVarA (fEqA x y) = max (x + 1) (y + 1) := by
  have h := (freshVarSpec M).spec (fEqA x y) 0
  unfold freshVarA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · simp only [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem freshVarA_mem (x y : PAM M) : freshVarA (fMemA x y) = max (x + 1) (y + 1) := by
  have h := (freshVarSpec M).spec (fMemA x y) 0
  unfold freshVarA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · simp only [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem freshVarA_pred (i xs : PAM M) : freshVarA (fPredA i xs) = fListFreshA xs := by
  have h := (freshVarSpec M).spec (fPredA i xs) 0
  unfold freshVarA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (tag12_disj ht 3 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · simp only [fArg2A_pred] at hr; exact hr
  · exact False.elim (fTag_absurd 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem freshVarA_imp (φ ψ : PAM M) :
    freshVarA (fImpA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  have h := (freshVarSpec M).spec (fImpA φ ψ) 0
  unfold freshVarA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (tag12_disj ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem freshVarA_all (x φ : PAM M) :
    freshVarA (fAllA x φ) = max (x + 1) (freshVarA φ) := by
  have h := (freshVarSpec M).spec (fAllA x φ) 0
  unfold freshVarA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (fTag_absurd 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (tag12_disj ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

/-- `usesVarA` splits into `hasFreeA ∨ hasBoundA` inside every `PAModel`. -/
theorem usesVarA_eq_bOrA_hasFreeA_hasBoundA (v φ : PAM M) :
    usesVarA v φ = bOrA (hasFreeA v φ) (hasBoundA v φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M,
      usesVarA v₀ φ₀ = bOrA (hasFreeA v₀ φ₀) (hasBoundA v₀ φ₀)) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        usesVarA (xs 1) (xs 0) = bOrA (hasFreeA (xs 1) (xs 0)) (hasBoundA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_usesVarA (paFun_proj 1) (paFun_proj 0))
        (paFun_bOrA (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0))
          (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ ↦ ?_) φ v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [usesVarA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz,
      hasBoundA_of_fTag_le_three (Or.inl hz)]
    simp [bOrA]
  · rw [h, usesVarA_eq, hasFreeA_eq, hasBoundA_eq]
    rcases hasFreeA_bit v₀ (fEqA (fArg1A c) (fArg2A c)) with hbit | hbit <;>
    · rw [hasFreeA_eq] at hbit; rw [hbit]; simp [bOrA]
  · rw [h, usesVarA_mem, hasFreeA_mem, hasBoundA_mem]
    rcases hasFreeA_bit v₀ (fMemA (fArg1A c) (fArg2A c)) with hbit | hbit <;>
    · rw [hasFreeA_mem] at hbit; rw [hbit]; simp [bOrA]
  · rw [h, usesVarA_pred, hasFreeA_pred, hasBoundA_pred]
    rcases fListHasA_bit v₀ (fArg2A c) with hbit | hbit <;> simp [bOrA, hbit]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, usesVarA_imp]
    conv_rhs => rw [h, hasFreeA_imp, hasBoundA_imp]
    rw [ih _ hlt₁ v₀, ih _ hlt₂ v₀]
    rcases hasFreeA_bit v₀ (fArg1A c) with hf1 | hf1 <;>
    · rcases hasFreeA_bit v₀ (fArg2A c) with hf2 | hf2 <;>
      · rcases hasBoundA_bit v₀ (fArg1A c) with hb1 | hb1 <;>
        · rcases hasBoundA_bit v₀ (fArg2A c) with hb2 | hb2 <;>
            simp [bOrA, hf1, hf2, hb1, hb2, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, usesVarA_all]
    conv_rhs => rw [h, hasFreeA_all, hasBoundA_all]
    rw [ih _ hlt₂ v₀]
    by_cases hv : v₀ = fArg1A c <;>
    · rcases hasFreeA_bit v₀ (fArg2A c) with hf | hf <;>
      · rcases hasBoundA_bit v₀ (fArg2A c) with hb | hb <;>
          simp [bEqA, bNotA, bAndA, bOrA, hv, hf, hb, one_ne_zero_pam]

theorem hasFreeA_eq_zero_of_usesVarA {v φ : PAM M} (h : usesVarA v φ = 0) :
    hasFreeA v φ = 0 := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff] at h
  exact h.1

theorem hasBoundA_eq_zero_of_usesVarA {v φ : PAM M} (h : usesVarA v φ = 0) :
    hasBoundA v φ = 0 := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff] at h
  exact h.2

theorem usesVarA_eq_zero_of_ge {v φ : PAM M} (hv : freshVarA φ ≤ v) :
    usesVarA v φ = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, freshVarA φ₀ ≤ v₀ → usesVarA v₀ φ₀ = 0) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        freshVarA (xs 0) ≤ xs 1 → usesVarA (xs 1) (xs 0) = 0) :=
      paDef_imp
        (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
        (paDef_eq (paFun_usesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ hv₀ ↦ ?_) φ v hv
  rcases fCasesA c with hz | h | h | h | h | h
  · exact usesVarA_of_fTag_zero hz
  · rw [h, freshVarA_eq, max_le_iff] at hv₀
    rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    exact ⟨fun heq ↦ by rw [heq] at hv₀; exact not_lt_of_ge hv₀.1 (lt_succ_self_pam _),
      fun heq ↦ by rw [heq] at hv₀; exact not_lt_of_ge hv₀.2 (lt_succ_self_pam _)⟩
  · rw [h, freshVarA_mem, max_le_iff] at hv₀
    rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    exact ⟨fun heq ↦ by rw [heq] at hv₀; exact not_lt_of_ge hv₀.1 (lt_succ_self_pam _),
      fun heq ↦ by rw [heq] at hv₀; exact not_lt_of_ge hv₀.2 (lt_succ_self_pam _)⟩
  · rw [h, freshVarA_pred] at hv₀
    rw [h, usesVarA_pred]
    exact fListHasA_eq_zero_of_ge hv₀
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hv₀
    rw [h, usesVarA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ v₀ hv₀.1, ih _ hlt₂ v₀ hv₀.2⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hv₀
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff]
    exact ⟨fun heq ↦ by rw [heq] at hv₀; exact not_lt_of_ge hv₀.1 (lt_succ_self_pam _),
      ih _ hlt₂ v₀ hv₀.2⟩

theorem hasFreeA_eq_zero_of_ge {v φ : PAM M} (hv : freshVarA φ ≤ v) :
    hasFreeA v φ = 0 :=
  hasFreeA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge hv)

theorem hasBoundA_eq_zero_of_ge {v φ : PAM M} (hv : freshVarA φ ≤ v) :
    hasBoundA v φ = 0 :=
  hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge hv)

end Vars

end ConjectureMachines.Semantics.PA.Zf173
