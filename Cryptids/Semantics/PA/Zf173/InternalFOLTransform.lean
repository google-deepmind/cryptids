/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalFOLSyntax

/-!
# Internal `FOFormula` Transformations Inside Arbitrary `PAModel`s (`InternalFOLTransform`)

Defines first-order computable (`PAFunN`) formula transformations on mod-6 `FOFormula` codes
inside `PAM M`:
- `fListSubstA`: replace `x` by `y` in variable list code `c`.
- `rEval`, `rSwapsA`, `rBlockSwapA`, `fListRenameA`: unconditionally injective variable renamings
  (both finite transposition lists and `O(1)` disjoint block swaps).
- `substA`: capture-avoiding syntactic substitution `φ[x := y]`.
- `renameA`: injective variable renaming across binders and atoms.
- `relativizeWFA`: well-founded/bounded relativization to a set variable `K`.
- `renameBindersA`, `freshAlphaA`: alpha-renaming all binders into `[B, B')` fresh above `B`.

Alongside the standard variable-hygiene theorems needed by `(R)` and `(S)` in `C4`/`C6`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

private theorem fTag_absurd' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem tag12_disj' {c : PAM M} (ht1 : fTagA c = 1 ∨ fTagA c = 2)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb1 : 1 ≠ b := by decide) (hb2 : 2 ≠ b := by decide) : False := by
  rcases ht1 with h | h
  · exact fTag_absurd' 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd' 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2

private theorem tag03_disj' {c : PAM M}
    (ht : fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb0 : 0 ≠ b := by decide) (hb1 : 1 ≠ b := by decide)
    (hb2 : 2 ≠ b := by decide) (hb3 : 3 ≠ b := by decide) : False := by
  rcases ht with h | h | h | h
  · exact fTag_absurd' 0 b (by simpa only [Nat.cast_zero] using h) hb hb0
  · exact fTag_absurd' 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd' 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2
  · exact fTag_absurd' 3 b (by simpa only [Nat.cast_ofNat] using h) hb hb3

private theorem tag_cases_six' {t : PAM M} (ht : t < 6) :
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

end Helpers

/-! ## 1. Variable-List Substitution and Unconditionally Injective Renamings -/

section VarTransform

variable {M : Type} [PAStructure M] [PAModel M]

def listSubstStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) arg rt ∧
    res = fConsA (if fListHeadA c = (mUnpair arg).1 then (mUnpair arg).2 else fListHeadA c) rt)

theorem listSubstStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listSubstStep L₁ c arg res) : listSubstStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listSubstStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listSubstStep L₁ c arg r₁) (h2 : listSubstStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listSubstSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listSubstStep
  mono := listSubstStep_mono
  det := listSubstStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    have hrep := paFun_ite
      (paDef_eq (paFun_weaken hhead) (paFun_mUnpair_fst (paFun_weaken hfa)))
      (paFun_mUnpair_snd (paFun_weaken hfa))
      (paFun_weaken hhead)
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_fConsA hrep (paFun_proj (Fin.last 3)))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listSubstStep) listSubstStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) arg
      let head' := if fListHeadA c = (mUnpair arg).1 then (mUnpair arg).2 else fListHeadA c
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listSubstStep) listSubstStep_mono ht1 hl1 c arg
          (fConsA head' rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Substitute variable `x ↦ y` inside an internal variable list code `c`. -/
noncomputable def fListSubstA (x y c : PAM M) : PAM M :=
  (listSubstSpec M).eval c (mPair x y)

theorem paFun_fListSubstA {k : ℕ} {fx fy fc : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListSubstA (fx xs) (fy xs) (fc xs)) :=
  (listSubstSpec M).paFun_app hc (paFun_mPair hx hy)

@[simp] theorem fListSubstA_zero (x y : PAM M) : fListSubstA x y 0 = 0 := by
  have h := (listSubstSpec M).spec 0 (mPair x y)
  unfold fListSubstA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem fListSubstA_cons (x y v vs : PAM M) :
    fListSubstA x y (fConsA v vs) = fConsA (if v = x then y else v) (fListSubstA x y vs) := by
  have h := (listSubstSpec M).spec (fConsA v vs) (mPair x y)
  unfold fListSubstA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero v vs)
  · rw [fListHeadA_cons, mUnpair_mPair] at hr
    rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem fListSubstA_self (x c : PAM M) : fListSubstA x x c = c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ : PAM M, fListSubstA x₀ x₀ c₀ = c₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListSubstA (xs 1) (xs 1) (xs 0) = xs 0) :=
      paDef_eq (paFun_fListSubstA (paFun_proj 1) (paFun_proj 1) (paFun_proj 0)) (paFun_proj 0)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ ↦ ?_) c x
  by_cases hc : c₀ = 0
  · subst hc; exact fListSubstA_zero x₀ x₀
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) x₀]
    split_ifs with h
    · rw [← h, ← hc']
    · exact hc'.symm

theorem fListHasA_fListSubstA_self {x y c : PAM M} (hxy : x ≠ y) :
    fListHasA x (fListSubstA x y c) = 0 := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, x₀ ≠ y₀ →
      fListHasA x₀ (fListSubstA x₀ y₀ c₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → fListHasA (xs 1) (fListSubstA (xs 1) (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_eq (paFun_fListHasA (paFun_proj 1)
          (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ hne ↦ ?_) c x y hxy
  by_cases hc : c₀ = 0
  · subst hc; rw [fListSubstA_zero, fListHasA_zero]
  · conv_lhs => rw [fConsA_eta hc, fListSubstA_cons, fListHasA_cons]
    have htail := ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ hne
    rw [htail, bOrA_zero_iff, bEqA_zero_iff]
    refine ⟨?_, rfl⟩
    split_ifs with heq
    · exact hne
    · exact Ne.symm heq

theorem fListHasA_fListSubstA_ne {v x y c : PAM M} (hvx : v ≠ x) (hvy : v ≠ y) :
    fListHasA v (fListSubstA x y c) = fListHasA v c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ v₀ x₀ y₀ : PAM M, v₀ ≠ x₀ → v₀ ≠ y₀ →
      fListHasA v₀ (fListSubstA x₀ y₀ c₀) = fListHasA v₀ c₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        xs 1 ≠ xs 2 → xs 1 ≠ xs 3 →
        fListHasA (xs 1) (fListSubstA (xs 2) (xs 3) (xs 0)) = fListHasA (xs 1) (xs 0)) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
          (paDef_eq
            (paFun_fListHasA (paFun_proj 1)
              (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
            (paFun_fListHasA (paFun_proj 1) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun v₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih v₀ x₀ y₀ h1 h2 ↦ ?_) c v x y hvx hvy
  by_cases hc : c₀ = 0
  · subst hc; rw [fListSubstA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons, fListHasA_cons]
    conv_rhs => rw [hc', fListHasA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) v₀ x₀ y₀ h1 h2]
    split_ifs with heq
    · rw [(bEqA_zero_iff _ _).mpr h2, (bEqA_zero_iff _ _).mpr (heq ▸ h1)]
    · rfl

theorem fListSubstA_noop {x y c : PAM M} (h : fListHasA x c = 0) :
    fListSubstA x y c = c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, fListHasA x₀ c₀ = 0 →
      fListSubstA x₀ y₀ c₀ = c₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (xs 1) (xs 0) = 0 → fListSubstA (xs 1) (xs 2) (xs 0) = xs 0) :=
      paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ hz ↦ ?_) c x y h
  by_cases hc : c₀ = 0
  · subst hc; exact fListSubstA_zero x₀ y₀
  · have hc' := fConsA_eta hc
    rw [hc', fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hz
    conv_lhs => rw [hc', fListSubstA_cons]
    rw [ite_eq_right hz.1.symm, ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ hz.2, ← hc']

theorem fListSubstA_cancel {x y z c : PAM M} (h : fListHasA y c = 0) :
    fListSubstA y z (fListSubstA x y c) = fListSubstA x z c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M, fListHasA y₀ c₀ = 0 →
      fListSubstA y₀ z₀ (fListSubstA x₀ y₀ c₀) = fListSubstA x₀ z₀ c₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        fListHasA (xs 2) (xs 0) = 0 →
        fListSubstA (xs 2) (xs 3) (fListSubstA (xs 1) (xs 2) (xs 0)) =
          fListSubstA (xs 1) (xs 3) (xs 0)) :=
      paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq
          (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
            (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
          (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ z₀ hz ↦ ?_) c x y z h
  by_cases hc : c₀ = 0
  · subst hc; simp [fListSubstA_zero]
  · have hc' := fConsA_eta hc
    rw [hc', fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hz
    conv_lhs => rw [hc', fListSubstA_cons, fListSubstA_cons]
    conv_rhs => rw [hc', fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ z₀ hz.2]
    by_cases h1 : fListHeadA c₀ = x₀
    · rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right hz.1.symm, ite_eq_right h1]

/-! ### Swap-list and block-swap variable renamings (`rEval`) -/

/-- Single transposition `(x y)` applied to `w`. -/
noncomputable def swap1A (x y w : PAM M) : PAM M :=
  if w = x then y else if w = y then x else w

theorem paFun_swap1A {k : ℕ} {fx fy fw : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hw : PAFunN k fw) :
    PAFunN k (fun xs ↦ swap1A (fx xs) (fy xs) (fw xs)) :=
  paFun_ite (paDef_eq hw hx) hy (paFun_ite (paDef_eq hw hy) hx hw)

theorem swap1A_invol (x y w : PAM M) : swap1A x y (swap1A x y w) = w := by
  unfold swap1A
  split_ifs with h1 h2 h3 h4 <;> simp_all

theorem swap1A_inj (x y : PAM M) : Function.Injective (swap1A x y) :=
  fun _ _ h ↦ by simpa [swap1A_invol] using congrArg (swap1A x y) h

def swapListStep (L : PAM M → PAM M → PAM M → Prop) (l v res : PAM M) : Prop :=
  (l = 0 ∧ res = v) ∨
  (l ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA l) v rt ∧
    res = swap1A (mUnpair (fListHeadA l)).1 (mUnpair (fListHeadA l)).2 rt)

theorem swapListStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {l v res : PAM M}
    (hm : ∀ c' v' r', c' < l → L₁ c' v' r' → L₂ c' v' r')
    (h : swapListStep L₁ l v res) : swapListStep L₂ l v res := by
  rcases h with h0 | ⟨hl, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hl, rt, hm _ _ _ (fListTailA_lt hl) hrt, hr⟩

theorem swapListStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {l v r₁ r₂ : PAM M}
    (hd : ∀ c' v' s₁ s₂, c' < l → L₁ c' v' s₁ → L₂ c' v' s₂ → s₁ = s₂)
    (h1 : swapListStep L₁ l v r₁) (h2 : swapListStep L₂ l v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hl, rfl⟩ | ⟨hl, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hl2, _⟩
    · rfl
    · exact absurd hl hl2
  · rcases h2 with ⟨hl2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hl2 hl
    · rw [hd _ _ _ _ (fListTailA_lt hl) hrt1 hrt2]

noncomputable def swapListSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := swapListStep
  mono := swapListStep_mono
  det := swapListStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfv := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr hfv))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfv) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_swap1A (paFun_mUnpair_fst (paFun_weaken hhead))
              (paFun_mUnpair_snd (paFun_weaken hhead)) (paFun_proj (Fin.last 3)))))))
  step_ex l v ih := by
    by_cases hl : l = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := swapListStep) swapListStep_mono l v v (Or.inl ⟨hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA l) (fListTailA_lt hl) v
      let p := fListHeadA l
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := swapListStep) swapListStep_mono ht1 hl1 l v
          (swap1A (mUnpair p).1 (mUnpair p).2 rt) (fListTailA_lt hl)
          (fun _ hlk ↦ Or.inr ⟨hl, rt, hlk, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Evaluate a `fConsA`-list of transpositions `mPair x y` on variable `v`. -/
noncomputable def swapListEval (l v : PAM M) : PAM M :=
  (swapListSpec M).eval l v

theorem paFun_swapListEval {k : ℕ} {fl fv : (Fin k → PAM M) → PAM M}
    (hl : PAFunN k fl) (hv : PAFunN k fv) :
    PAFunN k (fun xs ↦ swapListEval (fl xs) (fv xs)) :=
  (swapListSpec M).paFun_app hl hv

@[simp] theorem swapListEval_zero (v : PAM M) : swapListEval 0 v = v := by
  have h := (swapListSpec M).spec 0 v
  unfold swapListEval
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem swapListEval_cons (p rest v : PAM M) :
    swapListEval (fConsA p rest) v = swap1A (mUnpair p).1 (mUnpair p).2 (swapListEval rest v) := by
  have h := (swapListSpec M).spec (fConsA p rest) v
  unfold swapListEval
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero p rest)
  · rw [fListHeadA_cons] at hr
    rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem swapListEval_inj (l : PAM M) : Function.Injective (swapListEval l) := by
  have hdef : PADef1 (fun l₀ : PAM M ↦ ∀ v₁ v₂ : PAM M,
      swapListEval l₀ v₁ = swapListEval l₀ v₂ → v₁ = v₂) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        swapListEval (xs 0) (xs 1) = swapListEval (xs 0) (xs 2) → xs 1 = xs 2) :=
      paDef_imp
        (paDef_eq (paFun_swapListEval (paFun_proj 0) (paFun_proj 1))
          (paFun_swapListEval (paFun_proj 0) (paFun_proj 2)))
        (paDef_eq (paFun_proj 1) (paFun_proj 2))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₁ ↦ forall_congr' fun v₂ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine fun v₁ v₂ h ↦ strong_ind1 hdef (fun l₀ ih a₁ a₂ ha ↦ ?_) l v₁ v₂ h
  by_cases hl : l₀ = 0
  · subst hl; simpa using ha
  · have hl' := fConsA_eta hl
    rw [hl', swapListEval_cons, swapListEval_cons] at ha
    exact ih (fListTailA l₀) (fListTailA_lt hl) a₁ a₂ (swap1A_inj _ _ ha)

/-- Disjoint block swap between `[a, a + len)` and `[b, b + len)` (defaults to `id` if `¬ (a + len ≤
b)`). -/
noncomputable def blockSwapA (len a b v : PAM M) : PAM M :=
  if a + len ≤ b then
    if a ≤ v ∧ v < a + len then b + (v - a)
    else if b ≤ v ∧ v < b + len then a + (v - b)
    else v
  else v

theorem paFun_blockSwapA {k : ℕ} {flen fa fb fv : (Fin k → PAM M) → PAM M}
    (hlen : PAFunN k flen) (ha : PAFunN k fa) (hb : PAFunN k fb) (hv : PAFunN k fv) :
    PAFunN k (fun xs ↦ blockSwapA (flen xs) (fa xs) (fb xs) (fv xs)) :=
  paFun_ite (paDef_le (paFun_add ha hlen) hb)
    (paFun_ite (paDef_and (paDef_le ha hv) (paDef_lt hv (paFun_add ha hlen)))
      (paFun_add hb (paFun_sub hv ha))
      (paFun_ite (paDef_and (paDef_le hb hv) (paDef_lt hv (paFun_add hb hlen)))
        (paFun_add ha (paFun_sub hv hb))
        hv))
    hv

theorem blockSwapA_invol (len a b v : PAM M) :
    blockSwapA len a b (blockSwapA len a b v) = v := by
  unfold blockSwapA
  by_cases hdisj : a + len ≤ b
  · simp only [hdisj, ↓reduceIte]
    by_cases h1 : a ≤ v ∧ v < a + len
    · simp only [h1, and_self, ↓reduceIte]
      have hvd : v - a < len := by
        have hlt : a + (v - a) < a + len := by
          rw [← (sub_eq_iff_eq_add_pam h1.1).mp rfl]
          exact h1.2
        rcases hlt with ⟨r, hr⟩
        exact ⟨r, (add_left_inj_pam a).mp (by rw [← hr]; ring)⟩
      have hge_b : b ≤ b + (v - a) := le_add_right_pam b _
      have hlt_b : b + (v - a) < b + len := by
        rcases hvd with ⟨r, hr⟩
        exact ⟨r, by rw [← hr]; ring⟩
      have hnot1 : ¬ (a ≤ b + (v - a) ∧ b + (v - a) < a + len) := by
        intro hbad
        exact not_lt_of_ge (le_trans hdisj hge_b) hbad.2
      simp only [hnot1, ↓reduceIte, hge_b, hlt_b, and_self]
      rw [add_comm b (v - a), add_sub_cancel_right_pam, ← (sub_eq_iff_eq_add_pam h1.1).mp rfl]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b ≤ v ∧ v < b + len
      · simp only [h2, and_self, ↓reduceIte]
        have hvd : v - b < len := by
          have hlt : b + (v - b) < b + len := by
            rw [← (sub_eq_iff_eq_add_pam h2.1).mp rfl]
            exact h2.2
          rcases hlt with ⟨r, hr⟩
          exact ⟨r, (add_left_inj_pam b).mp (by rw [← hr]; ring)⟩
        have hge_a : a ≤ a + (v - b) := le_add_right_pam a _
        have hlt_a : a + (v - b) < a + len := by
          rcases hvd with ⟨r, hr⟩
          exact ⟨r, by rw [← hr]; ring⟩
        simp only [hge_a, hlt_a, and_self, ↓reduceIte]
        rw [add_comm a (v - b), add_sub_cancel_right_pam, ← (sub_eq_iff_eq_add_pam h2.1).mp rfl]
      · simp only [h2, ↓reduceIte, h1]
  · simp [hdisj]

theorem blockSwapA_inj (len a b : PAM M) : Function.Injective (blockSwapA len a b) :=
  fun _ _ h ↦ by simpa [blockSwapA_invol] using congrArg (blockSwapA len a b) h

/-- Constructor for swap-list renaming argument (`0` gives identity). -/
noncomputable def rSwapsA (l : PAM M) : PAM M := 2 * l

/-- Constructor for block-swap renaming argument `[a, a + len) ↔ [b, b + len)`. -/
noncomputable def rBlockSwapA (len a b : PAM M) : PAM M := 2 * mPair len (mPair a b) + 1

/-- Evaluate a variable-renaming code `rArg` on variable `v`. Unconditionally injective in `v`. -/
noncomputable def rEval (rArg v : PAM M) : PAM M :=
  if rArg % 2 = 0 then swapListEval (rArg / 2) v
  else
    let p := rArg / 2
    blockSwapA (mUnpair p).1 (mUnpair (mUnpair p).2).1 (mUnpair (mUnpair p).2).2 v

theorem paFun_rEval {k : ℕ} {fr fv : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hv : PAFunN k fv) : PAFunN k (fun xs ↦ rEval (fr xs) (fv xs)) :=
  paFun_ite (paDef_eq (paFun_mod hr (paFun_const 2)) (paFun_const 0))
    (paFun_swapListEval (paFun_div hr (paFun_const 2)) hv)
    (paFun_blockSwapA
      (paFun_mUnpair_fst (paFun_div hr (paFun_const 2)))
      (paFun_mUnpair_fst (paFun_mUnpair_snd (paFun_div hr (paFun_const 2))))
      (paFun_mUnpair_snd (paFun_mUnpair_snd (paFun_div hr (paFun_const 2))))
      hv)

@[simp] theorem rEval_zero (v : PAM M) : rEval 0 v = v := by
  have hd : (0 : PAM M) / 2 = 0 ∧ (0 : PAM M) % 2 = 0 :=
    (div_mod_eq_iff (natCast_lt_iff.mpr (by decide : 0 < 2))).mpr (by ring)
  simp [rEval, hd.1, hd.2]

@[simp] theorem rEval_rSwapsA (l v : PAM M) : rEval (rSwapsA l) v = swapListEval l v := by
  have hd : (2 * l) / 2 = l ∧ (2 * l) % 2 = 0 :=
    (div_mod_eq_iff (natCast_lt_iff.mpr (by decide : 0 < 2))).mpr (by ring)
  simp [rEval, rSwapsA, hd.1, hd.2]

theorem rEval_rBlockSwapA (len a b v : PAM M) :
    rEval (rBlockSwapA len a b) v = blockSwapA len a b v := by
  have hd : (2 * mPair len (mPair a b) + 1) / 2 = mPair len (mPair a b) ∧
      (2 * mPair len (mPair a b) + 1) % 2 = 1 :=
    (div_mod_eq_iff (a := (2 : PAM M) * mPair len (mPair a b) + 1) (b := 2)
      (q := mPair len (mPair a b)) (r := 1)
      (by simpa using (natCast_lt_iff (M := M) (m := 1) (n := 2)).mpr (by decide : 1 < 2))).mpr rfl
  simp [rEval, rBlockSwapA, hd.1, hd.2, one_ne_zero_pam, mUnpair_mPair]

theorem rEval_inj (rArg : PAM M) : Function.Injective (rEval rArg) := by
  unfold rEval
  split_ifs
  · exact swapListEval_inj _
  · exact blockSwapA_inj _ _ _

def listRenameStep (L : PAM M → PAM M → PAM M → Prop) (c rArg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) rArg rt ∧ res = fConsA (rEval rArg (fListHeadA c)) rt)

theorem listRenameStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listRenameStep L₁ c rArg res) : listRenameStep L₂ c rArg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listRenameStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listRenameStep L₁ c rArg r₁) (h2 : listRenameStep L₂ c rArg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listRenameSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listRenameStep
  mono := listRenameStep_mono
  det := listRenameStep_det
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
            (paFun_fConsA (paFun_rEval (paFun_weaken hfrArg) (paFun_weaken hhead))
              (paFun_proj (Fin.last 3)))))))
  step_ex c rArg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listRenameStep) listRenameStep_mono c rArg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) rArg
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listRenameStep) listRenameStep_mono ht1 hl1 c rArg
          (fConsA (rEval rArg (fListHeadA c)) rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Apply variable renaming `rArg` to every variable in list code `c`. -/
noncomputable def fListRenameA (rArg c : PAM M) : PAM M :=
  (listRenameSpec M).eval c rArg

theorem paFun_fListRenameA {k : ℕ} {fr fc : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListRenameA (fr xs) (fc xs)) :=
  (listRenameSpec M).paFun_app hc hr

@[simp] theorem fListRenameA_zero (rArg : PAM M) : fListRenameA rArg 0 = 0 := by
  have h := (listRenameSpec M).spec 0 rArg
  unfold fListRenameA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem fListRenameA_cons (rArg x xs : PAM M) :
    fListRenameA rArg (fConsA x xs) = fConsA (rEval rArg x) (fListRenameA rArg xs) := by
  have h := (listRenameSpec M).spec (fConsA x xs) rArg
  unfold fListRenameA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListHeadA_cons] at hr; rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem fListRenameA_zero_map (c : PAM M) : fListRenameA 0 c = c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ fListRenameA 0 c₀ = c₀) :=
    paDef_eq (paFun_fListRenameA (paFun_const 0) (paFun_proj 0)) (paFun_proj 0)
  refine strong_ind1 hdef (fun c₀ ih ↦ ?_) c
  by_cases hc : c₀ = 0
  · subst hc; exact fListRenameA_zero 0
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListRenameA_cons, rEval_zero, ih (fListTailA c₀) (fListTailA_lt hc)]
    exact hc'.symm

theorem fListHasA_fListRenameA (rArg v c : PAM M) :
    fListHasA (rEval rArg v) (fListRenameA rArg c) = fListHasA v c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ v₀ : PAM M,
      fListHasA (rEval r₀ v₀) (fListRenameA r₀ c₀) = fListHasA v₀ c₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (rEval (xs 1) (xs 2)) (fListRenameA (xs 1) (xs 0)) =
          fListHasA (xs 2) (xs 0)) :=
      paDef_eq
        (paFun_fListHasA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_fListHasA (paFun_proj 2) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ v₀ ↦ ?_) c rArg v
  by_cases hc : c₀ = 0
  · subst hc; rw [fListRenameA_zero, fListHasA_zero, fListHasA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListRenameA_cons, fListHasA_cons]
    conv_rhs => rw [hc', fListHasA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) r₀ v₀]
    by_cases hv : v₀ = fListHeadA c₀
    · rw [hv]; simp [bEqA]
    · have hne : rEval r₀ v₀ ≠ rEval r₀ (fListHeadA c₀) := fun heq ↦ hv ((rEval_inj r₀) heq)
      rw [(bEqA_zero_iff _ _).mpr hne, (bEqA_zero_iff _ _).mpr hv]

theorem fListRenameA_fListSubstA (rArg x y c : PAM M) :
    fListRenameA rArg (fListSubstA x y c) =
      fListSubstA (rEval rArg x) (rEval rArg y) (fListRenameA rArg c) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ x₀ y₀ : PAM M,
      fListRenameA r₀ (fListSubstA x₀ y₀ c₀) =
        fListSubstA (rEval r₀ x₀) (rEval r₀ y₀) (fListRenameA r₀ c₀)) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        fListRenameA (xs 1) (fListSubstA (xs 2) (xs 3) (xs 0)) =
          fListSubstA (rEval (xs 1) (xs 2)) (rEval (xs 1) (xs 3)) (fListRenameA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_fListRenameA (paFun_proj 1)
          (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
        (paFun_fListSubstA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_rEval (paFun_proj 1) (paFun_proj 3))
          (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ x₀ y₀ ↦ ?_) c rArg x y
  by_cases hc : c₀ = 0
  · subst hc; simp [fListRenameA_zero, fListSubstA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons, fListRenameA_cons]
    conv_rhs => rw [hc', fListRenameA_cons, fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) r₀ x₀ y₀]
    by_cases hh : fListHeadA c₀ = x₀
    · have hh' : rEval r₀ (fListHeadA c₀) = rEval r₀ x₀ := congrArg _ hh
      rw [ite_eq_left hh, ite_eq_left hh']
    · have hh' : rEval r₀ (fListHeadA c₀) ≠ rEval r₀ x₀ := fun e ↦ hh ((rEval_inj r₀) e)
      rw [ite_eq_right hh, ite_eq_right hh']

end VarTransform

/-! ## 2. Internal Substitution (`substA`) and Variable Renaming (`renameA`) -/

section SubstAndRename

variable {M : Type} [PAStructure M] [PAModel M]

def substStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = c) ∨
  (fTagA c = 1 ∧ res = fEqA
    (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
    (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)) ∨
  (fTagA c = 2 ∧ res = fMemA
    (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
    (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)) ∨
  (fTagA c = 3 ∧ res = fPredA (fArg1A c) (fListSubstA (mUnpair arg).1 (mUnpair arg).2 (fArg2A c))) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧
    res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ (
    (fArg1A c = (mUnpair arg).1 ∧ res = c) ∨
    (fArg1A c ≠ (mUnpair arg).1 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧
      res = fAllA (fArg1A c) r₁)))

theorem substStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : substStep L₁ c arg res) : substStep L₂ c arg res := by
  rcases h with h0 | h1 | h2 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, hb | ⟨hne, r₁, hr₁, rfl⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁,
      hm _ _ _ hlt.2 hr₂, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, Or.inl hb⟩))))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, Or.inr ⟨hne, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩⟩))))

theorem substStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : substStep L₁ c arg r₁) (h2 : substStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, ⟨he1, rfl⟩ | ⟨hne1, a1, ha1, rfl⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 1 0 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 2 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 3 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 4 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, ⟨he2, rfl⟩ | ⟨hne2,
      _⟩⟩
    · exact False.elim (fTag_absurd' 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · rfl
    · exact absurd he1 hne2
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, ⟨he2, _⟩ | ⟨_, a2,
      ha2, rfl⟩⟩
    · exact False.elim (fTag_absurd' 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact absurd he2 hne1
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def substSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := substStep
  mono := substStep_mono
  det := substStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hx := paFun_mUnpair_fst hfa
    have hy := paFun_mUnpair_snd hfa
    have hr1 := paFun_ite (paDef_eq ha1 hx) hy ha1
    have hr2 := paFun_ite (paDef_eq ha2 hx) hy ha2
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr hfc)
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1)) (paDef_eq hfr (paFun_fEqA hr1 hr2))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2)) (paDef_eq hfr (paFun_fMemA hr1 hr2))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_eq hfr (paFun_fPredA ha1 (paFun_fListSubstA hx hy ha2)))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfa)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfa)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_or
        (paDef_and (paDef_eq ha1 hx) (paDef_eq hfr hfc))
        (paDef_and (paDef_not (paDef_eq ha1 hx))
          (paDef_ex (paDef_and
            (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
              (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
              (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
            (paDef_eq (paFun_weaken hfr)
              (paFun_fAllA (paFun_weaken ha1) (paFun_proj (Fin.last 3))))))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg c (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · let r := fEqA
        (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
        (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg r (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · let r := fMemA
        (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
        (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg r
          (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · let r := fPredA (fArg1A c) (fListSubstA (mUnpair arg).1 (mUnpair arg).2 (fArg2A c))
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg r
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := substStep) substStep_mono ht1 hl1 ht2 hl2 c arg (fImpA r1 r2)
          hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · by_cases heq : fArg1A c = (mUnpair arg).1
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := substStep) substStep_mono c arg c
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, Or.inl ⟨heq, rfl⟩⟩)))))
        exact ⟨n, a, d, res, htr, hb⟩
      · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
          (fun hz ↦
            fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
            (by simpa only [Nat.cast_ofNat] using ht))
        obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := substStep) substStep_mono ht1 hl1 c arg (fAllA (fArg1A c) r1)
            hlt.2 (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, Or.inr ⟨heq, r1, l1,
              rfl⟩⟩)))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- Internal capture-avoiding variable substitution `φ[x := y]`. -/
noncomputable def substA (x y φ : PAM M) : PAM M :=
  (substSpec M).eval φ (mPair x y)

theorem paFun_substA {k : ℕ} {fx fy fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ substA (fx xs) (fy xs) (fφ xs)) :=
  (substSpec M).paFun_app hφ (paFun_mPair hx hy)

@[simp] theorem substA_of_fTag_zero {x y φ : PAM M} (hz : fTagA φ = 0) : substA x y φ = φ := by
  have h := (substSpec M).spec φ (mPair x y)
  unfold substA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_bot (x y : PAM M) : substA x y (fBotA M) = fBotA M :=
  substA_of_fTag_zero fTagA_zero

@[simp] theorem substA_eq (x y a b : PAM M) :
    substA x y (fEqA a b) = fEqA (if a = x then y else a) (if b = x then y else b) := by
  have h := (substSpec M).spec (fEqA a b) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq a b))
  · simp only [fArg1A_eq, fArg2A_eq, mUnpair_mPair] at hr; exact hr
  · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_mem (x y a b : PAM M) :
    substA x y (fMemA a b) = fMemA (if a = x then y else a) (if b = x then y else b) := by
  have h := (substSpec M).spec (fMemA a b) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem a b))
  · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_one] using ht))
  · simp only [fArg1A_mem, fArg2A_mem, mUnpair_mPair] at hr; exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_pred (x y i xs : PAM M) :
    substA x y (fPredA i xs) = fPredA i (fListSubstA x y xs) := by
  have h := (substSpec M).spec (fPredA i xs) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · simp only [fArg1A_pred, fArg2A_pred, mUnpair_mPair] at hr; exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_imp (x y φ ψ : PAM M) :
    substA x y (fImpA φ ψ) = fImpA (substA x y φ) (substA x y ψ) := by
  have h := (substSpec M).spec (fImpA φ ψ) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht,
    _⟩
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_all (x y z φ : PAM M) :
    substA x y (fAllA z φ) = if z = x then fAllA z φ else fAllA z (substA x y φ) := by
  have h := (substSpec M).spec (fAllA z φ) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, ⟨heq, hr⟩ | ⟨hne, r1,
    ⟨_, hr1⟩, hr⟩⟩
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all z φ))
  · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_all, mUnpair_mPair] at heq
    dsimp only at heq
    rw [ite_eq_left heq, hr]
  · rw [fArg1A_all, mUnpair_mPair] at hne; rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr
    simp [hne, hr, hr1]

theorem substA_self (x φ : PAM M) : substA x x φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ : PAM M, substA x₀ x₀ φ₀ = φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ substA (xs 1) (xs 1) (xs 0) = xs 0) :=
      paDef_eq (paFun_substA (paFun_proj 1) (paFun_proj 1) (paFun_proj 0)) (paFun_proj 0)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ ↦ ?_) φ x
  rcases fCasesA c with hz | h | h | h | h | h
  · exact substA_of_fTag_zero hz
  · conv_lhs => rw [h, substA_eq]
    have h1 : (if fArg1A c = x₀ then x₀ else fArg1A c) = fArg1A c := by
      split_ifs with ha <;> [exact ha.symm; rfl]
    have h2 : (if fArg2A c = x₀ then x₀ else fArg2A c) = fArg2A c := by
      split_ifs with hb <;> [exact hb.symm; rfl]
    rw [h1, h2, ← h]
  · conv_lhs => rw [h, substA_mem]
    have h1 : (if fArg1A c = x₀ then x₀ else fArg1A c) = fArg1A c := by
      split_ifs with ha <;> [exact ha.symm; rfl]
    have h2 : (if fArg2A c = x₀ then x₀ else fArg2A c) = fArg2A c := by
      split_ifs with hb <;> [exact hb.symm; rfl]
    rw [h1, h2, ← h]
  · rw [h, substA_pred, fListSubstA_self]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp]
    rw [ih _ hlt₁ x₀, ih _ hlt₂ x₀, ← h]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    split_ifs <;> [exact h.symm; rw [ih _ hlt₂ x₀, ← h]]

theorem substA_noop {x y φ : PAM M} (hf : hasFreeA x φ = 0) : substA x y φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, hasFreeA x₀ φ₀ = 0 →
      substA x₀ y₀ φ₀ = φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (xs 1) (xs 0) = 0 → substA (xs 1) (xs 2) (xs 0) = xs 0) :=
      paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hfr ↦ ?_) φ x y hf
  rcases fCasesA c with hz | h | h | h | h | h
  · exact substA_of_fTag_zero hz
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, substA_eq, ite_eq_right hfr.1.symm, ite_eq_right hfr.2.symm]
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, substA_mem, ite_eq_right hfr.1.symm, ite_eq_right hfr.2.symm]
  · rw [h, hasFreeA_pred] at hfr
    rw [h, substA_pred, fListSubstA_noop hfr]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfr
    conv_lhs => rw [h, substA_imp]
    rw [ih _ hlt₁ x₀ y₀ hfr.1, ih _ hlt₂ x₀ y₀ hfr.2, ← h]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff] at hfr
    conv_lhs => rw [h, substA_all]
    by_cases heq : fArg1A c = x₀
    · rw [ite_eq_left heq, ← h]
    · have hf2 : hasFreeA x₀ (fArg2A c) = 0 := by
        rcases hfr with hbad | hok
        · exact absurd ((bEqA_zero_iff _ _).mpr (Ne.symm heq)) hbad
        · exact hok
      rw [ite_eq_right heq, ih _ hlt₂ x₀ y₀ hf2, ← h]

theorem hasBoundA_substA (v x y φ : PAM M) :
    hasBoundA v (substA x y φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ x₀ y₀ : PAM M,
      hasBoundA v₀ (substA x₀ y₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        hasBoundA (xs 1) (substA (xs 2) (xs 3) (xs 0)) = hasBoundA (xs 1) (xs 0)) :=
      paDef_eq
        (paFun_hasBoundA (paFun_proj 1) (paFun_substA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
        (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun v₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ x₀ y₀ ↦ ?_) φ v x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, hasBoundA_eq, hasBoundA_eq]
  · rw [h, substA_mem, hasBoundA_mem, hasBoundA_mem]
  · rw [h, substA_pred, hasBoundA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ v₀ x₀ y₀, ih _ hlt₂ v₀ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, hasBoundA_all]
    split_ifs with heq
    · rw [hasBoundA_all]
    · rw [hasBoundA_all, ih _ hlt₂ v₀ x₀ y₀]

theorem hasFreeA_substA_self {x y φ : PAM M} (hxy : x ≠ y) (hby : hasBoundA y φ = 0) :
    hasFreeA x (substA x y φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, x₀ ≠ y₀ → hasBoundA y₀ φ₀ = 0 →
      hasFreeA x₀ (substA x₀ y₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → hasBoundA (xs 2) (xs 0) = 0 →
        hasFreeA (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_hasFreeA (paFun_proj 1)
            (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hne hb ↦ ?_) φ x y hxy hby
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz]
  · rw [h, substA_eq, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_mem, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_pred, hasFreeA_pred]; exact fListHasA_fListSubstA_self hne
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hb
    rw [h, substA_imp, hasFreeA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ x₀ y₀ hne hb.1, ih _ hlt₂ x₀ y₀ hne hb.2⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hb
    rw [h, substA_all]
    split_ifs with heq
    · rw [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff]
      exact Or.inl (by rw [heq, (bEqA_eq_one_iff x₀ x₀).mpr rfl]; exact one_ne_zero_pam)
    · rw [hasFreeA_all, bAndA_zero_iff]
      exact Or.inr (ih _ hlt₂ x₀ y₀ hne hb.2)

theorem hasFreeA_substA_ne {v x y φ : PAM M} (hvx : v ≠ x) (hvy : v ≠ y) :
    hasFreeA v (substA x y φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ x₀ y₀ : PAM M, v₀ ≠ x₀ → v₀ ≠ y₀ →
      hasFreeA v₀ (substA x₀ y₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        xs 1 ≠ xs 2 → xs 1 ≠ xs 3 →
        hasFreeA (xs 1) (substA (xs 2) (xs 3) (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
          (paDef_eq (paFun_hasFreeA (paFun_proj 1)
            (paFun_substA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
            (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun v₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ x₀ y₀ h1 h2 ↦ ?_) φ v x y hvx hvy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, hasFreeA_eq, hasFreeA_eq]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [bEqA, h1, h2, ha, hb]
  · rw [h, substA_mem, hasFreeA_mem, hasFreeA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [bEqA, h1, h2, ha, hb]
  · rw [h, substA_pred, hasFreeA_pred, hasFreeA_pred]
    exact fListHasA_fListSubstA_ne h1 h2
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀ x₀ y₀ h1 h2, ih _ hlt₂ v₀ x₀ y₀ h1 h2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, hasFreeA_all]
    split_ifs with heq
    · rw [hasFreeA_all]
    · rw [hasFreeA_all, ih _ hlt₂ v₀ x₀ y₀ h1 h2]

theorem usesVarA_substA_self {x y φ : PAM M} (hxy : x ≠ y) (hbx : hasBoundA x φ = 0) :
    usesVarA x (substA x y φ) = 0 := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
  refine ⟨?_, by rw [hasBoundA_substA]; exact hbx⟩
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, x₀ ≠ y₀ →
      hasFreeA x₀ (substA x₀ y₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → hasFreeA (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_eq (paFun_hasFreeA (paFun_proj 1)
          (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hne ↦ ?_) φ x y hxy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz]
  · rw [h, substA_eq, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_mem, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_pred, hasFreeA_pred]; exact fListHasA_fListSubstA_self hne
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, substA_imp, hasFreeA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ x₀ y₀ hne, ih _ hlt₂ x₀ y₀ hne⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, substA_all]
    split_ifs with heq
    · rw [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff]
      exact Or.inl (by rw [heq, (bEqA_eq_one_iff x₀ x₀).mpr rfl]; exact one_ne_zero_pam)
    · rw [hasFreeA_all, bAndA_zero_iff]
      exact Or.inr (ih _ hlt₂ x₀ y₀ hne)

theorem usesVarA_substA_ne {v x y φ : PAM M} (hvx : v ≠ x) (hvy : v ≠ y) :
    usesVarA v (substA x y φ) = usesVarA v φ := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, usesVarA_eq_bOrA_hasFreeA_hasBoundA,
    hasFreeA_substA_ne hvx hvy, hasBoundA_substA]

theorem substA_cancel {x y z φ : PAM M} (huy : usesVarA y φ = 0) :
    substA y z (substA x y φ) = substA x z φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M, usesVarA y₀ φ₀ = 0 →
      substA y₀ z₀ (substA x₀ y₀ φ₀) = substA x₀ z₀ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        usesVarA (xs 2) (xs 0) = 0 →
        substA (xs 2) (xs 3) (substA (xs 1) (xs 2) (xs 0)) = substA (xs 1) (xs 3) (xs 0)) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq
          (paFun_substA (paFun_proj 2) (paFun_proj 3)
            (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
          (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ z₀ hy ↦ ?_) φ x y z huy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hy
    rw [h, substA_eq, substA_eq, substA_eq]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [ha, hb, hy.1.symm, hy.2.symm]
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hy
    rw [h, substA_mem, substA_mem, substA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [ha, hb, hy.1.symm, hy.2.symm]
  · rw [h, usesVarA_pred] at hy
    rw [h, substA_pred, substA_pred, substA_pred, fListSubstA_cancel hy]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at hy
    conv_lhs => rw [h, substA_imp, substA_imp]
    conv_rhs => rw [h, substA_imp]
    rw [ih _ hlt₁ x₀ y₀ z₀ hy.1, ih _ hlt₂ x₀ y₀ z₀ hy.2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hy
    have hyne : fArg1A c ≠ y₀ := hy.1.symm
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, substA_all]
    by_cases hx : fArg1A c = x₀
    · rw [ite_eq_left hx, substA_all, ite_eq_right hyne,
        substA_noop (hasFreeA_eq_zero_of_usesVarA hy.2),
        ite_eq_left hx]
    · rw [ite_eq_right hx, substA_all, ite_eq_right hyne, ih _ hlt₂ x₀ y₀ z₀ hy.2, ite_eq_right hx]

/-! ### Injective formula renaming (`renameA`) -/

def renameStep (L : PAM M → PAM M → PAM M → Prop) (c rArg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = c) ∨
  (fTagA c = 1 ∧ res = fEqA (rEval rArg (fArg1A c)) (rEval rArg (fArg2A c))) ∨
  (fTagA c = 2 ∧ res = fMemA (rEval rArg (fArg1A c)) (rEval rArg (fArg2A c))) ∨
  (fTagA c = 3 ∧ res = fPredA (fArg1A c) (fListRenameA rArg (fArg2A c))) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) rArg r₁ ∧ L (fArg2A c) rArg r₂ ∧
    res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) rArg r₁ ∧ res = fAllA (rEval rArg (fArg1A c)) r₁)

theorem renameStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : renameStep L₁ c rArg res) : renameStep L₂ c rArg res := by
  rcases h with h0 | h1 | h2 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁,
      hm _ _ _ hlt.2 hr₂, rfl⟩))))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩))))

theorem renameStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : renameStep L₁ c rArg r₁) (h2 : renameStep L₂ c rArg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 1 0 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 2 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 3 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 4 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (fTag_absurd' 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def renameSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := renameStep
  mono := renameStep_mono
  det := renameStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr hfc)
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1))
      (paDef_eq hfr (paFun_fEqA (paFun_rEval hfa ha1) (paFun_rEval hfa ha2)))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2))
      (paDef_eq hfr (paFun_fMemA (paFun_rEval hfa ha1) (paFun_rEval hfa ha2)))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_eq hfr (paFun_fPredA ha1 (paFun_fListRenameA hfa ha2)))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfa)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfa)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fAllA (paFun_rEval (paFun_weaken hfa) (paFun_weaken ha1))
            (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c rArg ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameStep) renameStep_mono c rArg c (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameStep) renameStep_mono c rArg
          (fEqA (rEval rArg (fArg1A c)) (rEval rArg (fArg2A c))) (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameStep) renameStep_mono c rArg
          (fMemA (rEval rArg (fArg1A c)) (rEval rArg (fArg2A c)))
          (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameStep) renameStep_mono c rArg
          (fPredA (fArg1A c) (fListRenameA rArg (fArg2A c)))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 rArg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 rArg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := renameStep) renameStep_mono ht1 hl1 ht2 hl2 c rArg (fImpA r1 r2)
          hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 rArg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := renameStep) renameStep_mono ht1 hl1 c rArg
          (fAllA (rEval rArg (fArg1A c)) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Apply injective variable renaming `rEval rArg` across formula code `φ` (binders and atoms). -/
noncomputable def renameA (rArg φ : PAM M) : PAM M :=
  (renameSpec M).eval φ rArg

theorem paFun_renameA {k : ℕ} {fr fφ : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ renameA (fr xs) (fφ xs)) :=
  (renameSpec M).paFun_app hφ hr

@[simp] theorem renameA_of_fTag_zero {rArg φ : PAM M} (hz : fTagA φ = 0) :
    renameA rArg φ = φ := by
  have h := (renameSpec M).spec φ rArg
  unfold renameA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem renameA_bot (rArg : PAM M) : renameA rArg (fBotA M) = fBotA M :=
  renameA_of_fTag_zero fTagA_zero

@[simp] theorem renameA_eq (rArg x y : PAM M) :
    renameA rArg (fEqA x y) = fEqA (rEval rArg x) (rEval rArg y) := by
  have h := (renameSpec M).spec (fEqA x y) rArg
  unfold renameA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · simp only [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem renameA_mem (rArg x y : PAM M) :
    renameA rArg (fMemA x y) = fMemA (rEval rArg x) (rEval rArg y) := by
  have h := (renameSpec M).spec (fMemA x y) rArg
  unfold renameA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_one] using ht))
  · simp only [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem renameA_pred (rArg i xs : PAM M) :
    renameA rArg (fPredA i xs) = fPredA i (fListRenameA rArg xs) := by
  have h := (renameSpec M).spec (fPredA i xs) rArg
  unfold renameA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · simp only [fArg1A_pred, fArg2A_pred] at hr; exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem renameA_imp (rArg φ ψ : PAM M) :
    renameA rArg (fImpA φ ψ) = fImpA (renameA rArg φ) (renameA rArg ψ) := by
  have h := (renameSpec M).spec (fImpA φ ψ) rArg
  unfold renameA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht,
    _⟩
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem renameA_all (rArg x φ : PAM M) :
    renameA rArg (fAllA x φ) = fAllA (rEval rArg x) (renameA rArg φ) := by
  have h := (renameSpec M).spec (fAllA x φ) rArg
  unfold renameA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

theorem renameA_zero (φ : PAM M) : renameA 0 φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ renameA 0 φ₀ = φ₀) :=
    paDef_eq (paFun_renameA (paFun_const 0) (paFun_proj 0)) (paFun_proj 0)
  refine strong_ind1 hdef (fun c ih ↦ ?_) φ
  rcases fCasesA c with hz | h | h | h | h | h
  · exact renameA_of_fTag_zero hz
  · rw [h, renameA_eq, rEval_zero, rEval_zero]
  · rw [h, renameA_mem, rEval_zero, rEval_zero]
  · rw [h, renameA_pred, fListRenameA_zero_map]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_imp]
    rw [ih _ hlt₁, ih _ hlt₂, ← h]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_all, rEval_zero]
    rw [ih _ hlt₂, ← h]

theorem hasFreeA_renameA (rArg v φ : PAM M) :
    hasFreeA (rEval rArg v) (renameA rArg φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ v₀ : PAM M,
      hasFreeA (rEval r₀ v₀) (renameA r₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (rEval (xs 1) (xs 2)) (renameA (xs 1) (xs 0)) = hasFreeA (xs 2) (xs 0)) :=
      paDef_eq
        (paFun_hasFreeA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_hasFreeA (paFun_proj 2) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ v₀ ↦ ?_) φ rArg v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz]
  · conv_lhs => rw [h, renameA_eq, hasFreeA_eq]
    conv_rhs => rw [h, hasFreeA_eq]
    simp [bEqA, (rEval_inj r₀).eq_iff]
  · conv_lhs => rw [h, renameA_mem, hasFreeA_mem]
    conv_rhs => rw [h, hasFreeA_mem]
    simp [bEqA, (rEval_inj r₀).eq_iff]
  · conv_lhs => rw [h, renameA_pred, hasFreeA_pred]
    conv_rhs => rw [h, hasFreeA_pred]
    exact fListHasA_fListRenameA r₀ v₀ _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ r₀ v₀, ih _ hlt₂ r₀ v₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_all, hasFreeA_all]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ r₀ v₀]
    simp [bEqA, (rEval_inj r₀).eq_iff]

theorem hasBoundA_renameA (rArg v φ : PAM M) :
    hasBoundA (rEval rArg v) (renameA rArg φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ v₀ : PAM M,
      hasBoundA (rEval r₀ v₀) (renameA r₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (rEval (xs 1) (xs 2)) (renameA (xs 1) (xs 0)) = hasBoundA (xs 2) (xs 0)) :=
      paDef_eq
        (paFun_hasBoundA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ v₀ ↦ ?_) φ rArg v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, hasBoundA_of_fTag_le_three (Or.inl hz),
      hasBoundA_of_fTag_le_three (Or.inl hz)]
  · rw [h, renameA_eq, hasBoundA_eq, hasBoundA_eq]
  · rw [h, renameA_mem, hasBoundA_mem, hasBoundA_mem]
  · rw [h, renameA_pred, hasBoundA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ r₀ v₀, ih _ hlt₂ r₀ v₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_all, hasBoundA_all]
    conv_rhs => rw [h, hasBoundA_all]
    rw [ih _ hlt₂ r₀ v₀]
    simp [bEqA, (rEval_inj r₀).eq_iff]

theorem usesVarA_renameA (rArg v φ : PAM M) :
    usesVarA (rEval rArg v) (renameA rArg φ) = usesVarA v φ := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, usesVarA_eq_bOrA_hasFreeA_hasBoundA,
    hasFreeA_renameA, hasBoundA_renameA]

theorem renameA_substA (rArg x y φ : PAM M) :
    renameA rArg (substA x y φ) = substA (rEval rArg x) (rEval rArg y) (renameA rArg φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ x₀ y₀ : PAM M,
      renameA r₀ (substA x₀ y₀ φ₀) =
        substA (rEval r₀ x₀) (rEval r₀ y₀) (renameA r₀ φ₀)) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        renameA (xs 1) (substA (xs 2) (xs 3) (xs 0)) =
          substA (rEval (xs 1) (xs 2)) (rEval (xs 1) (xs 3)) (renameA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_renameA (paFun_proj 1) (paFun_substA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
        (paFun_substA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_rEval (paFun_proj 1) (paFun_proj 3))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ x₀ y₀ ↦ ?_) φ rArg x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, renameA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, substA_eq, renameA_eq, renameA_eq, substA_eq]
    simp [(rEval_inj r₀).eq_iff]
    split_ifs <;> rfl
  · rw [h, substA_mem, renameA_mem, renameA_mem, substA_mem]
    simp [(rEval_inj r₀).eq_iff]
    split_ifs <;> rfl
  · rw [h, substA_pred, renameA_pred, renameA_pred, substA_pred, fListRenameA_fListSubstA]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, renameA_imp]
    conv_rhs => rw [h, renameA_imp, substA_imp]
    rw [ih _ hlt₁ r₀ x₀ y₀, ih _ hlt₂ r₀ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, renameA_all, substA_all]
    by_cases heq : fArg1A c = x₀
    · have heq' : rEval r₀ (fArg1A c) = rEval r₀ x₀ := congrArg _ heq
      rw [ite_eq_left heq, renameA_all, ite_eq_left heq']
    · have hne' : rEval r₀ (fArg1A c) ≠ rEval r₀ x₀ := fun e ↦ heq ((rEval_inj r₀) e)
      rw [ite_eq_right heq, renameA_all, ite_eq_right hne', ih _ hlt₂ r₀ x₀ y₀]

end SubstAndRename

/-! ## 3. WF Relativization (`relativizeWFA`) and Binder Renaming (`renameBindersA`, `freshAlphaA`)
-/

section RelativizeAndAlpha

variable {M : Type} [PAStructure M] [PAModel M]

def relativizeWFStep (L : PAM M → PAM M → PAM M → Prop) (c K res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) K r₁ ∧ L (fArg2A c) K r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) K r₁ ∧
    res = fAllA (fArg1A c) (fImpA (fMemA (fArg1A c) K) r₁))

theorem relativizeWFStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c K res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : relativizeWFStep L₁ c K res) : relativizeWFStep L₂ c K res := by
  rcases h with h03 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h03
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)

theorem relativizeWFStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c K r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : relativizeWFStep L₁ c K r₁) (h2 : relativizeWFStep L₂ c K r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag03_disj' ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag03_disj' ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (tag03_disj' ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (tag03_disj' ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def relativizeWFSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := relativizeWFStep
  mono := relativizeWFStep_mono
  det := relativizeWFStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfk := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd03 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1))
          (paDef_or (paDef_eq htag (paFun_const 2)) (paDef_eq htag (paFun_const 3)))))
      (paDef_eq hfr hfc)
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfk) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fAllA (paFun_weaken ha1)
            (paFun_fImpA (paFun_fMemA (paFun_weaken ha1) (paFun_weaken hfk))
              (paFun_proj (Fin.last 3)))))))
    exact paDef_or hd03 (paDef_or hd4 hd5)
  step_ex c K ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 K
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := relativizeWFStep) relativizeWFStep_mono ht1 hl1 ht2 hl2 c K
          (fImpA r1 r2) hlt.1 hlt.2 (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := relativizeWFStep) relativizeWFStep_mono ht1 hl1 c K
          (fAllA (fArg1A c) (fImpA (fMemA (fArg1A c) K) r1)) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Relativize all quantifiers in `φ` to `· ∈ K`. -/
noncomputable def relativizeWFA (K φ : PAM M) : PAM M :=
  (relativizeWFSpec M).eval φ K

theorem paFun_relativizeWFA {k : ℕ} {fK fφ : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ relativizeWFA (fK xs) (fφ xs)) :=
  (relativizeWFSpec M).paFun_app hφ hK

@[simp] theorem relativizeWFA_of_fTag_le_three {K φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) :
    relativizeWFA K φ = φ := by
  have h := (relativizeWFSpec M).spec φ K
  unfold relativizeWFA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem relativizeWFA_bot (K : PAM M) : relativizeWFA K (fBotA M) = fBotA M :=
  relativizeWFA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem relativizeWFA_eq (K x y : PAM M) : relativizeWFA K (fEqA x y) = fEqA x y :=
  relativizeWFA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem relativizeWFA_mem (K x y : PAM M) : relativizeWFA K (fMemA x y) = fMemA x y :=
  relativizeWFA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y))))

@[simp] theorem relativizeWFA_pred (K i xs : PAM M) : relativizeWFA K (fPredA i xs) = fPredA i xs :=
  relativizeWFA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs))))

@[simp] theorem relativizeWFA_imp (K φ ψ : PAM M) :
    relativizeWFA K (fImpA φ ψ) = fImpA (relativizeWFA K φ) (relativizeWFA K ψ) := by
  have h := (relativizeWFSpec M).spec (fImpA φ ψ) K
  unfold relativizeWFA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem relativizeWFA_all (K x φ : PAM M) :
    relativizeWFA K (fAllA x φ) = fAllA x (fImpA (fMemA x K) (relativizeWFA K φ)) := by
  have h := (relativizeWFSpec M).spec (fAllA x φ) K
  unfold relativizeWFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

theorem hasBoundA_relativizeWFA (v K φ : PAM M) :
    hasBoundA v (relativizeWFA K φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ K₀ : PAM M,
      hasBoundA v₀ (relativizeWFA K₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (xs 1) (relativizeWFA (xs 2) (xs 0)) = hasBoundA (xs 1) (xs 0)) :=
      paDef_eq
        (paFun_hasBoundA (paFun_proj 1) (paFun_relativizeWFA (paFun_proj 2) (paFun_proj 0)))
        (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun K₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ K₀ ↦ ?_) φ v K
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relativizeWFA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relativizeWFA_eq]
  · rw [h, relativizeWFA_mem]
  · rw [h, relativizeWFA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ v₀ K₀, ih _ hlt₂ v₀ K₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_all, hasBoundA_all, hasBoundA_imp, hasBoundA_mem]
    conv_rhs => rw [h, hasBoundA_all]
    rw [ih _ hlt₂ v₀ K₀]
    by_cases hv : v₀ = fArg1A c <;>
    · rcases hasBoundA_bit v₀ (fArg2A c) with hb | hb <;>
        simp [bEqA, bOrA, hv, hb, one_ne_zero_pam]

theorem hasFreeA_relativizeWFA_ne {v K φ : PAM M} (hv : v ≠ K) :
    hasFreeA v (relativizeWFA K φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ K₀ : PAM M, v₀ ≠ K₀ →
      hasFreeA v₀ (relativizeWFA K₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → hasFreeA (xs 1) (relativizeWFA (xs 2) (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_eq
          (paFun_hasFreeA (paFun_proj 1) (paFun_relativizeWFA (paFun_proj 2) (paFun_proj 0)))
          (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun K₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ K₀ hne ↦ ?_) φ v K hv
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relativizeWFA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relativizeWFA_eq]
  · rw [h, relativizeWFA_mem]
  · rw [h, relativizeWFA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀ K₀ hne, ih _ hlt₂ v₀ K₀ hne]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_all, hasFreeA_all, hasFreeA_imp, hasFreeA_mem]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ v₀ K₀ hne]
    by_cases heq : v₀ = fArg1A c <;>
    · rcases hasFreeA_bit v₀ (fArg2A c) with hf | hf <;>
        simp [bEqA, bNotA, bAndA, bOrA, heq, hne, hf, one_ne_zero_pam]

theorem renameA_relativizeWFA (rArg K φ : PAM M) :
    renameA rArg (relativizeWFA K φ) = relativizeWFA (rEval rArg K) (renameA rArg φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ K₀ : PAM M,
      renameA r₀ (relativizeWFA K₀ φ₀) = relativizeWFA (rEval r₀ K₀) (renameA r₀ φ₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        renameA (xs 1) (relativizeWFA (xs 2) (xs 0)) =
          relativizeWFA (rEval (xs 1) (xs 2)) (renameA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_renameA (paFun_proj 1) (paFun_relativizeWFA (paFun_proj 2) (paFun_proj 0)))
        (paFun_relativizeWFA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun K₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ K₀ ↦ ?_) φ rArg K
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relativizeWFA_of_fTag_le_three (Or.inl hz), renameA_of_fTag_zero hz,
      relativizeWFA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relativizeWFA_eq, renameA_eq, relativizeWFA_eq]
  · rw [h, relativizeWFA_mem, renameA_mem, relativizeWFA_mem]
  · rw [h, relativizeWFA_pred, renameA_pred, relativizeWFA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_imp, renameA_imp]
    conv_rhs => rw [h, renameA_imp, relativizeWFA_imp]
    rw [ih _ hlt₁ r₀ K₀, ih _ hlt₂ r₀ K₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_all, renameA_all, renameA_imp, renameA_mem]
    conv_rhs => rw [h, renameA_all, relativizeWFA_all]
    rw [ih _ hlt₂ r₀ K₀]

/-! ### Alpha-renaming all binders above `B` (`renameBindersA`, `freshAlphaA`) -/

def renameBindersStep (L : PAM M → PAM M → PAM M → Prop) (c B res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = mPair B c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) B r₁ ∧ L (fArg2A c) (mUnpair r₁).1 r₂ ∧
    res = mPair (mUnpair r₂).1 (fImpA (mUnpair r₁).2 (mUnpair r₂).2)) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) B r₁ ∧
    res = mPair ((mUnpair r₁).1 + 1)
      (fAllA (mUnpair r₁).1 (substA (fArg1A c) (mUnpair r₁).1 (mUnpair r₁).2)))

theorem renameBindersStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c B res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : renameBindersStep L₁ c B res) : renameBindersStep L₂ c B res := by
  rcases h with h03 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h03
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)

theorem renameBindersStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c B r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : renameBindersStep L₁ c B r₁) (h2 : renameBindersStep L₂ c B r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag03_disj' ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag03_disj' ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (tag03_disj' ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      have ha : a1 = a2 := hd _ _ _ _ hlt.1 ha1 ha2
      subst ha
      rw [hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (tag03_disj' ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def renameBindersSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := renameBindersStep
  mono := renameBindersStep_mono
  det := renameBindersStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfb := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd03 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1))
          (paDef_or (paDef_eq htag (paFun_const 2)) (paDef_eq htag (paFun_const 3)))))
      (paDef_eq hfr (paFun_mPair hfb hfc))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfb)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_mUnpair_fst (paFun_proj (Fin.last 3).castSucc)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_mPair (paFun_mUnpair_fst (paFun_proj (Fin.last 4)))
              (paFun_fImpA (paFun_mUnpair_snd (paFun_proj (Fin.last 3).castSucc))
                (paFun_mUnpair_snd (paFun_proj (Fin.last 4))))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfb) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_mPair (paFun_add (paFun_mUnpair_fst (paFun_proj (Fin.last 3))) (paFun_const 1))
            (paFun_fAllA (paFun_mUnpair_fst (paFun_proj (Fin.last 3)))
              (paFun_substA (paFun_weaken ha1) (paFun_mUnpair_fst (paFun_proj (Fin.last 3)))
                (paFun_mUnpair_snd (paFun_proj (Fin.last 3)))))))))
    exact paDef_or hd03 (paDef_or hd4 hd5)
  step_ex c B ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 B
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 (mUnpair r1).1
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := renameBindersStep) renameBindersStep_mono ht1 hl1 ht2 hl2 c B
          (mPair (mUnpair r2).1 (fImpA (mUnpair r1).2 (mUnpair r2).2)) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 B
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := renameBindersStep) renameBindersStep_mono ht1 hl1 c B
          (mPair ((mUnpair r1).1 + 1)
            (fAllA (mUnpair r1).1 (substA (fArg1A c) (mUnpair r1).1 (mUnpair r1).2))) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Pair `(B', φ')` produced by alpha-renaming all binders in `φ` using indices `[B, B')`. -/
noncomputable def renameBindersA (B φ : PAM M) : PAM M :=
  (renameBindersSpec M).eval φ B

/-- Next available fresh binder index after alpha-renaming `φ` from `B`. -/
noncomputable def freshAlphaNextA (B φ : PAM M) : PAM M :=
  (mUnpair (renameBindersA B φ)).1

/-- Alpha-equivalent copy of `φ` with all binders in `[B, freshAlphaNextA B φ)`. -/
noncomputable def freshAlphaA (B φ : PAM M) : PAM M :=
  (mUnpair (renameBindersA B φ)).2

theorem paFun_renameBindersA {k : ℕ} {fB fφ : (Fin k → PAM M) → PAM M}
    (hB : PAFunN k fB) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ renameBindersA (fB xs) (fφ xs)) :=
  (renameBindersSpec M).paFun_app hφ hB

theorem paFun_freshAlphaNextA {k : ℕ} {fB fφ : (Fin k → PAM M) → PAM M}
    (hB : PAFunN k fB) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freshAlphaNextA (fB xs) (fφ xs)) :=
  paFun_mUnpair_fst (paFun_renameBindersA hB hφ)

theorem paFun_freshAlphaA {k : ℕ} {fB fφ : (Fin k → PAM M) → PAM M}
    (hB : PAFunN k fB) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freshAlphaA (fB xs) (fφ xs)) :=
  paFun_mUnpair_snd (paFun_renameBindersA hB hφ)

theorem renameBindersA_of_fTag_le_three {B φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) :
    renameBindersA B φ = mPair B φ := by
  have h := (renameBindersSpec M).spec φ B
  unfold renameBindersA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

theorem renameBindersA_imp (B φ ψ : PAM M) :
    renameBindersA B (fImpA φ ψ) =
      mPair (freshAlphaNextA (freshAlphaNextA B φ) ψ)
        (fImpA (freshAlphaA B φ) (freshAlphaA (freshAlphaNextA B φ) ψ)) := by
  have h := (renameBindersSpec M).spec (fImpA φ ψ) B
  unfold renameBindersA freshAlphaNextA freshAlphaA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2
    unfold renameBindersA
    rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

theorem renameBindersA_all (B x φ : PAM M) :
    renameBindersA B (fAllA x φ) =
      mPair (freshAlphaNextA B φ + 1)
        (fAllA (freshAlphaNextA B φ) (substA x (freshAlphaNextA B φ) (freshAlphaA B φ))) := by
  have h := (renameBindersSpec M).spec (fAllA x φ) B
  unfold renameBindersA freshAlphaNextA freshAlphaA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr
    unfold renameBindersA
    rw [hr, hr1]

@[simp] theorem freshAlphaNextA_bot (B : PAM M) : freshAlphaNextA B (fBotA M) = B := by
  simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inl fTagA_zero), mUnpair_mPair]

@[simp] theorem freshAlphaA_bot (B : PAM M) : freshAlphaA B (fBotA M) = fBotA M := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl fTagA_zero), mUnpair_mPair]

@[simp] theorem freshAlphaNextA_eq (B x y : PAM M) : freshAlphaNextA B (fEqA x y) = B := by
  simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y))),
    mUnpair_mPair]

@[simp] theorem freshAlphaA_eq (B x y : PAM M) : freshAlphaA B (fEqA x y) = fEqA x y := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y))),
    mUnpair_mPair]

@[simp] theorem freshAlphaNextA_mem (B x y : PAM M) : freshAlphaNextA B (fMemA x y) = B := by
  simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y)))),
    mUnpair_mPair]

@[simp] theorem freshAlphaA_mem (B x y : PAM M) : freshAlphaA B (fMemA x y) = fMemA x y := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y)))),
    mUnpair_mPair]

@[simp] theorem freshAlphaNextA_pred (B i xs : PAM M) : freshAlphaNextA B (fPredA i xs) = B := by
  simp [freshAlphaNextA,
    renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs)))), mUnpair_mPair]

@[simp] theorem freshAlphaA_pred (B i xs : PAM M) : freshAlphaA B (fPredA i xs) = fPredA i xs := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs)))),
    mUnpair_mPair]

@[simp] theorem freshAlphaNextA_imp (B φ ψ : PAM M) :
    freshAlphaNextA B (fImpA φ ψ) = freshAlphaNextA (freshAlphaNextA B φ) ψ := by
  simp [freshAlphaNextA, renameBindersA_imp, mUnpair_mPair]

@[simp] theorem freshAlphaA_imp (B φ ψ : PAM M) :
    freshAlphaA B (fImpA φ ψ) = fImpA (freshAlphaA B φ) (freshAlphaA (freshAlphaNextA B φ) ψ) := by
  simp [freshAlphaA, renameBindersA_imp, mUnpair_mPair]

@[simp] theorem freshAlphaNextA_all (B x φ : PAM M) :
    freshAlphaNextA B (fAllA x φ) = freshAlphaNextA B φ + 1 := by
  simp [freshAlphaNextA, renameBindersA_all, mUnpair_mPair]

@[simp] theorem freshAlphaA_all (B x φ : PAM M) :
    freshAlphaA B (fAllA x φ) =
      fAllA (freshAlphaNextA B φ) (substA x (freshAlphaNextA B φ) (freshAlphaA B φ)) := by
  simp [freshAlphaA, renameBindersA_all, mUnpair_mPair]

theorem le_freshAlphaNextA (B φ : PAM M) : B ≤ freshAlphaNextA B φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M, B₀ ≤ freshAlphaNextA B₀ φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ xs 1 ≤ freshAlphaNextA (xs 1) (xs 0)) :=
      paDef_le (paFun_proj 1) (paFun_freshAlphaNextA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ ↦ ?_) φ B
  rcases fCasesA c with hz | h | h | h | h | h
  · simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
  · rw [h, freshAlphaNextA_eq]
  · rw [h, freshAlphaNextA_mem]
  · rw [h, freshAlphaNextA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_imp]
    exact le_trans (ih _ hlt₁ B₀) (ih _ hlt₂ _)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_all]
    exact le_trans (ih _ hlt₂ B₀) (le_of_lt (lt_succ_self_pam _))

theorem hasBoundA_freshAlphaA_lt {v B φ : PAM M} (hv : v < B) :
    hasBoundA v (freshAlphaA B φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ B₀ : PAM M, v₀ < B₀ →
      hasBoundA v₀ (freshAlphaA B₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 < xs 2 → hasBoundA (xs 1) (freshAlphaA (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_lt (paFun_proj 1) (paFun_proj 2))
        (paDef_eq (paFun_hasBoundA (paFun_proj 1)
          (paFun_freshAlphaA (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ B₀ hlt ↦ ?_) φ v B hv
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa, hasBoundA_of_fTag_le_three (Or.inl hz)]
  · rw [h, freshAlphaA_eq, hasBoundA_eq]
  · rw [h, freshAlphaA_mem, hasBoundA_mem]
  · rw [h, freshAlphaA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaA_imp, hasBoundA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ v₀ B₀ hlt, ih _ hlt₂ v₀ _ (lt_of_lt_of_le hlt (le_freshAlphaNextA B₀ _))⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaA_all, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
    exact ⟨ne_of_lt (lt_of_lt_of_le hlt (le_freshAlphaNextA B₀ _)), ih _ hlt₂ v₀ B₀ hlt⟩

theorem hasBoundA_freshAlphaA_ge {v B φ : PAM M} (hv : freshAlphaNextA B φ ≤ v) :
    hasBoundA v (freshAlphaA B φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ B₀ : PAM M, freshAlphaNextA B₀ φ₀ ≤ v₀ →
      hasBoundA v₀ (freshAlphaA B₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        freshAlphaNextA (xs 2) (xs 0) ≤ xs 1 →
        hasBoundA (xs 1) (freshAlphaA (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_le (paFun_freshAlphaNextA (paFun_proj 2) (paFun_proj 0)) (paFun_proj 1))
        (paDef_eq (paFun_hasBoundA (paFun_proj 1)
          (paFun_freshAlphaA (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ B₀ hge ↦ ?_) φ v B hv
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa, hasBoundA_of_fTag_le_three (Or.inl hz)]
  · rw [h, freshAlphaA_eq, hasBoundA_eq]
  · rw [h, freshAlphaA_mem, hasBoundA_mem]
  · rw [h, freshAlphaA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_imp] at hge
    rw [h, freshAlphaA_imp, hasBoundA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ v₀ B₀ (le_trans (le_freshAlphaNextA _ _) hge), ih _ hlt₂ v₀ _ hge⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_all] at hge
    rw [h, freshAlphaA_all, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
    have hlt_v : freshAlphaNextA B₀ (fArg2A c) < v₀ := lt_of_lt_of_le (lt_succ_self_pam _) hge
    exact ⟨ne_of_gt hlt_v, ih _ hlt₂ v₀ B₀ (le_of_lt hlt_v)⟩

theorem hasFreeA_freshAlphaA {v B φ : PAM M} (hB : freshVarA φ ≤ B) :
    hasFreeA v (freshAlphaA B φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ B₀ : PAM M, freshVarA φ₀ ≤ B₀ →
      hasFreeA v₀ (freshAlphaA B₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        freshVarA (xs 0) ≤ xs 2 →
        hasFreeA (xs 1) (freshAlphaA (xs 2) (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 2))
        (paDef_eq
          (paFun_hasFreeA (paFun_proj 1) (paFun_freshAlphaA (paFun_proj 2) (paFun_proj 0)))
          (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ B₀ hle ↦ ?_) φ v B hB
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]
  · rw [h, freshAlphaA_eq]
  · rw [h, freshAlphaA_mem]
  · rw [h, freshAlphaA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    conv_lhs => rw [h, freshAlphaA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀ B₀ hle.1, ih _ hlt₂ v₀ _ (le_trans hle.2 (le_freshAlphaNextA B₀ _))]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    have hxb : fArg1A c < freshAlphaNextA B₀ (fArg2A c) :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_succ_self_pam _) hle.1) (le_freshAlphaNextA B₀ _)
    have hx_ne : fArg1A c ≠ freshAlphaNextA B₀ (fArg2A c) := ne_of_lt hxb
    have hfr_sub : hasFreeA (freshAlphaNextA B₀ (fArg2A c)) (freshAlphaA B₀ (fArg2A c)) = 0 := by
      rw [ih _ hlt₂ _ B₀ hle.2]
      exact hasFreeA_eq_zero_of_ge (le_trans hle.2 (le_freshAlphaNextA B₀ _))
    conv_lhs => rw [h, freshAlphaA_all, hasFreeA_all]
    conv_rhs => rw [h, hasFreeA_all]
    by_cases hvB : v₀ = freshAlphaNextA B₀ (fArg2A c)
    · have hvx : v₀ ≠ fArg1A c := by rw [hvB]; exact hx_ne.symm
      have hv_orig : hasFreeA v₀ (fArg2A c) = 0 := by
        rw [hvB]; exact hasFreeA_eq_zero_of_ge (le_trans hle.2 (le_freshAlphaNextA B₀ _))
      rw [hvB] at hv_orig
      simp [bEqA, bNotA, bAndA, hvB, hv_orig, one_ne_zero_pam]
    · by_cases hvx : v₀ = fArg1A c
      · have hzero : hasFreeA (fArg1A c)
            (substA (fArg1A c) (freshAlphaNextA B₀ (fArg2A c)) (freshAlphaA B₀ (fArg2A c))) = 0 :=
          hasFreeA_substA_self hx_ne (hasBoundA_freshAlphaA_ge le_rfl)
        rw [hvx, hzero]
        simp [bEqA, bNotA, bAndA, hvx ▸ hvB, one_ne_zero_pam]
      · have hkeep : hasFreeA v₀
            (substA (fArg1A c) (freshAlphaNextA B₀ (fArg2A c)) (freshAlphaA B₀ (fArg2A c))) =
            hasFreeA v₀ (freshAlphaA B₀ (fArg2A c)) :=
          hasFreeA_substA_ne hvx hvB
        rw [hkeep, ih _ hlt₂ v₀ B₀ hle.2]
        simp [bEqA, bNotA, bAndA, hvB, hvx, one_ne_zero_pam]

theorem usesVarA_freshAlphaA_ge {v B φ : PAM M} (hB : freshVarA φ ≤ B)
    (hv : freshAlphaNextA B φ ≤ v) : usesVarA v (freshAlphaA B φ) = 0 := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
  refine ⟨?_, hasBoundA_freshAlphaA_ge hv⟩
  rw [hasFreeA_freshAlphaA hB]
  exact hasFreeA_eq_zero_of_ge (le_trans hB (le_trans (le_freshAlphaNextA B φ) hv))

end RelativizeAndAlpha

end ConjectureMachines.Semantics.PA.Zf173
