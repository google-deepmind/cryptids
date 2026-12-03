/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalEngine

/-!
# Internal ZF Decoding, Congruence, and Bisimulation Formulas (`InternalZFInterp`)

Provides the `PAM M`-internal machinery for `ZF → C_NEQ + G_B2` inside arbitrary `[PAModel M]`:
- `decodeZFA`: `PAFunN 1` `TreeRecSpec` decoding O'Rear's `mPair`-tagged ZF codes into internal
  mod-6 `FOFormula` codes (`fEqA`, `fMemA`, `fImpA`, `fNegA`, `fAllA`), matching `foAxExtA`,
  `foAxRepA`, `foAxPowA`, `foAxUniA`, `foAxInfA` on the nose.
- `noPredA`, `freeForA`: `PAFunN` predicate-free / capture-free checks + `substA_comm` + hygiene.
- `FOInterpCode`, `interpA`, `ndProvA_interpCongr`: generic equality/bisimulation congruence for
  syntactic interpretations inside `NDProvA Ax`.
- `mzfProvable_interp_to_ndProvA`: translates any `MZFProvable w` (including nonstandard
  `MIsZFStep` derivations) into `NDProvA Ax 0 (I.interpA (decodeZFA w))` given `(EqF, MemF)`
  conditions and interpreted `Ext/Rep/Pow/Uni/Inf`.
- Internal `CGB2SetOps`/`CGB2SKit` bisimulation codes (`foEmptyA`, `foSubMA`, `foSingMA`,
  `foPairMA`, `foKPairMA`, `foMemSA`, `foPairInA`, `foIsBisimVA`, `foIsBisimA`, `foBisimA`,
  `foMemQA`, `foBisimInterp`) with `PAFunN` and `hasFreeA` lemmas.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-! ## 1. `mPair` Ordering & Internal O'Rear ZF Decoding (`decodeZFA`) -/

section DecodeZFA

variable {M : Type} [PAStructure M] [PAModel M]

private theorem zero_ne_one_pam : (0 : PAM M) ≠ 1 :=
  one_ne_zero_pam.symm

private theorem natCast_ne_zero_of_ne' {n : ℕ} (h : n ≠ 0) : ((n : ℕ) : PAM M) ≠ 0 :=
  fun heq ↦ h (natCast_inj_pam.mp (by simpa using heq))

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

theorem lt_mPair_left_of_snd_ne_zero {x y : PAM M} (hy : y ≠ 0) : x < mPair x y := by
  rcases eq_zero_or_exists_succ y with rfl | ⟨y', rfl⟩
  · exact absurd rfl hy
  · by_contra hnot
    rcases le_of_not_gt hnot with ⟨r, hr⟩
    have hle : 2 * mPair x (y' + 1) ≤ 2 * x := by
      refine ⟨2 * r, ?_⟩
      conv_rhs => rw [← hr]
      ring
    have hlb : 2 * x + 1 ≤ 2 * mPair x (y' + 1) := by
      refine ⟨(x + y') * (x + y') + 3 * x + 3 * y' + 1, ?_⟩
      rw [two_mul_mPair]
      ring
    exact lt_irrefl (2 * x) (lt_of_lt_of_le (lt_succ_self_pam (2 * x)) (le_trans hlb hle))

theorem mUnpair_fst_le (n : PAM M) : (mUnpair n).1 ≤ n := by
  conv_rhs => rw [← mPair_mUnpair n]
  exact le_mPair_left _ _

theorem mUnpair_snd_le (n : PAM M) : (mUnpair n).2 ≤ n := by
  conv_rhs => rw [← mPair_mUnpair n]
  exact le_mPair_right _ _

theorem mUnpair_fst_lt_of_snd_ne_zero {n : PAM M} (h : (mUnpair n).2 ≠ 0) :
    (mUnpair n).1 < n := by
  conv_rhs => rw [← mPair_mUnpair n]
  exact lt_mPair_left_of_snd_ne_zero h

private theorem mTag_absurd {t : PAM M} (a b : ℕ)
    (ha : t = ((a : ℕ) : PAM M)) (hb : t = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem mTag_le_five_absurd {t : PAM M} (a : ℕ)
    (ha : t = ((a : ℕ) : PAM M)) (h5 : (5 : PAM M) ≤ t)
    (hlt : a < 5 := by decide) : False := by
  have hlt' : t < (5 : PAM M) := by
    rw [ha]
    exact natCast_lt_iff.mpr hlt
  exact not_lt_of_ge h5 hlt'

private theorem mTag_cases_five (t : PAM M) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ (5 : PAM M) ≤ t := by
  rcases lt_or_ge t (5 : PAM M) with hlt | hge
  · have h6 : t < (6 : PAM M) := lt_trans hlt (natCast_lt_iff.mpr (by decide : 5 < 6))
    rcases tag_cases_six' h6 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact False.elim (not_lt_of_ge (by simpa using h.ge) hlt)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hge))))

def decodeZFStep (L : PAM M → PAM M → PAM M → Prop) (n _arg res : PAM M) : Prop :=
  ((mUnpair n).2 = 0 ∧ res = fEqA (mUnpair (mUnpair n).1).1 (mUnpair (mUnpair n).1).2) ∨
  ((mUnpair n).2 = 1 ∧ res = fMemA (mUnpair (mUnpair n).1).1 (mUnpair (mUnpair n).1).2) ∨
  ((mUnpair n).2 = 2 ∧ ∃ r₁ r₂ : PAM M,
    L (mUnpair (mUnpair n).1).1 0 r₁ ∧ L (mUnpair (mUnpair n).1).2 0 r₂ ∧ res = fImpA r₁ r₂) ∨
  ((mUnpair n).2 = 3 ∧ ∃ r₁ : PAM M,
    L (mUnpair n).1 0 r₁ ∧ res = fNegA r₁) ∨
  ((mUnpair n).2 = 4 ∧ ∃ r₂ : PAM M,
    L (mUnpair (mUnpair n).1).2 0 r₂ ∧ res = fAllA (mUnpair (mUnpair n).1).1 r₂) ∨
  ((5 : PAM M) ≤ (mUnpair n).2 ∧ res = fImpA (fBotA M) (fBotA M))

private theorem decodeZF_lt_fst_fst {n : PAM M} (h : (mUnpair n).2 ≠ 0) :
    (mUnpair (mUnpair n).1).1 < n :=
  lt_of_le_of_lt (mUnpair_fst_le _) (mUnpair_fst_lt_of_snd_ne_zero h)

private theorem decodeZF_lt_fst_snd {n : PAM M} (h : (mUnpair n).2 ≠ 0) :
    (mUnpair (mUnpair n).1).2 < n :=
  lt_of_le_of_lt (mUnpair_snd_le _) (mUnpair_fst_lt_of_snd_ne_zero h)

theorem decodeZFStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {n arg res : PAM M}
    (hm : ∀ c' a' r', c' < n → L₁ c' a' r' → L₂ c' a' r')
    (h : decodeZFStep L₁ n arg res) : decodeZFStep L₂ n arg res := by
  rcases h with h0 | h1 | ⟨h2, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h3, r₁, hr₁, rfl⟩ |
      ⟨h4, r₂, hr₂, rfl⟩ | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · have hne : (mUnpair n).2 ≠ 0 := by
      rw [h2]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
    exact Or.inr (Or.inr (Or.inl ⟨h2, r₁, r₂,
      hm _ _ _ (decodeZF_lt_fst_fst hne) hr₁, hm _ _ _ (decodeZF_lt_fst_snd hne) hr₂, rfl⟩))
  · have hne : (mUnpair n).2 ≠ 0 := by
      rw [h3]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, r₁, hm _ _ _ (mUnpair_fst_lt_of_snd_ne_zero hne) hr₁,
      rfl⟩)))
  · have hne : (mUnpair n).2 ≠ 0 := by
      rw [h4]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₂,
      hm _ _ _ (decodeZF_lt_fst_snd hne) hr₂, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

theorem decodeZFStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {n arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < n → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : decodeZFStep L₁ n arg r₁) (h2 : decodeZFStep L₂ n arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ |
      ⟨ht1, a1, ha1, rfl⟩ | ⟨ht1, b1, hb1, rfl⟩ | ⟨ht1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (mTag_absurd 0 1 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 0 2 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 0 3 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 0 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 0 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 1 0 (by simpa using ht1) (by simpa using ht2))
    · rfl
    · exact False.elim (mTag_absurd 1 2 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 1 3 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 1 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 1 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 2 0 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 2 1 (by simpa using ht1) (by simpa using ht2))
    · have hne : (mUnpair n).2 ≠ 0 := by rw [ht1]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
      rw [hd _ _ _ _ (decodeZF_lt_fst_fst hne) ha1 ha2,
        hd _ _ _ _ (decodeZF_lt_fst_snd hne) hb1 hb2]
    · exact False.elim (mTag_absurd 2 3 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 2 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 2 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 3 0 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 3 1 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 3 2 (by simpa using ht1) (by simpa using ht2))
    · have hne : (mUnpair n).2 ≠ 0 := by rw [ht1]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
      rw [hd _ _ _ _ (mUnpair_fst_lt_of_snd_ne_zero hne) ha1 ha2]
    · exact False.elim (mTag_absurd 3 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 3 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, b2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 4 0 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 4 1 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 4 2 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 4 3 (by simpa using ht1) (by simpa using ht2))
    · have hne : (mUnpair n).2 ≠ 0 := by rw [ht1]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
      rw [hd _ _ _ _ (decodeZF_lt_fst_snd hne) hb1 hb2]
    · exact False.elim (mTag_le_five_absurd 4 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩
    · exact False.elim (mTag_le_five_absurd 0 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 1 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 2 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 3 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 4 (by simpa using ht2) ht1)
    · rfl

noncomputable def decodeZFSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := decodeZFStep
  mono := decodeZFStep_mono
  det := decodeZFStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfn := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have hfst := paFun_mUnpair_fst hfn
    have hsnd := paFun_mUnpair_snd hfn
    have hff := paFun_mUnpair_fst hfst
    have hfs := paFun_mUnpair_snd hfst
    have hd0 := paDef_and (paDef_eq hsnd (paFun_const 0)) (paDef_eq hfr (paFun_fEqA hff hfs))
    have hd1 := paDef_and (paDef_eq hsnd (paFun_const 1)) (paDef_eq hfr (paFun_fMemA hff hfs))
    have hd2 := paDef_and (paDef_eq hsnd (paFun_const 2))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfn)) (paFun_weaken (paFun_weaken hff))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfn)) (paFun_weaken (paFun_weaken hfs))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd3 := paDef_and (paDef_eq hsnd (paFun_const 3))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfn) (paFun_weaken hfst)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_fNegA (paFun_proj (Fin.last 3))))))
    have hd4 := paDef_and (paDef_eq hsnd (paFun_const 4))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfn) (paFun_weaken hfs)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_fAllA (paFun_weaken hff) (paFun_proj (Fin.last 3))))))
    have hd5 := paDef_and (paDef_le (paFun_const 5) hsnd)
      (paDef_eq hfr (paFun_const (fImpA (fBotA M) (fBotA M))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases mTag_cases_five (mUnpair c).2 with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := decodeZFStep)
        decodeZFStep_mono c arg _ (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := decodeZFStep)
        decodeZFStep_mono c arg _ (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
      have hlt1 := decodeZF_lt_fst_fst hne
      have hlt2 := decodeZF_lt_fst_snd hne
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih _ hlt1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih _ hlt2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend2 (Step := decodeZFStep)
        decodeZFStep_mono ht1 hl1 ht2 hl2 c arg (fImpA r1 r2) hlt1 hlt2
        (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
      have hlt := mUnpair_fst_lt_of_snd_ne_zero hne
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih _ hlt 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend1 (Step := decodeZFStep)
        decodeZFStep_mono ht1 hl1 c arg (fNegA r1) hlt
        (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, l1, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
      have hlt := decodeZF_lt_fst_snd hne
      obtain ⟨n1, a1, d1, r2, ht1, hl1⟩ := ih _ hlt 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend1 (Step := decodeZFStep)
        decodeZFStep_mono ht1 hl1 c arg (fAllA (mUnpair (mUnpair c).1).1 r2) hlt
        (fun _ l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r2, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := decodeZFStep)
        decodeZFStep_mono c arg _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal decoder from O'Rear's `mPair`-tagged ZF codes into mod-6 `FOFormula` codes. -/
noncomputable def decodeZFA (n : PAM M) : PAM M :=
  (decodeZFSpec M).eval n 0

theorem paFun_decodeZFA {k : ℕ} {fn : (Fin k → PAM M) → PAM M} (hn : PAFunN k fn) :
    PAFunN k (fun xs ↦ decodeZFA (fn xs)) :=
  (decodeZFSpec M).paFun_app hn (paFun_const 0)

@[simp] theorem decodeZFA_mZfEq (x y : PAM M) :
    decodeZFA (mZfEq x y) = fEqA x y := by
  have h := (decodeZFSpec M).spec (mZfEq x y) 0
  unfold decodeZFA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · simpa [mZfEq] using hr
  · exact False.elim (mTag_absurd 1 0 (by simpa using ht) (by simp [mZfEq]))
  · exact False.elim (mTag_absurd 2 0 (by simpa using ht) (by simp [mZfEq]))
  · exact False.elim (mTag_absurd 3 0 (by simpa using ht) (by simp [mZfEq]))
  · exact False.elim (mTag_absurd 4 0 (by simpa using ht) (by simp [mZfEq]))
  · simp only [mZfEq, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 0 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfMem (x y : PAM M) :
    decodeZFA (mZfMem x y) = fMemA x y := by
  have h := (decodeZFSpec M).spec (mZfMem x y) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 1 (by simpa using ht) (by simp [mZfMem]))
  · simpa [mZfMem] using hr
  · exact False.elim (mTag_absurd 2 1 (by simpa using ht) (by simp [mZfMem]))
  · exact False.elim (mTag_absurd 3 1 (by simpa using ht) (by simp [mZfMem]))
  · exact False.elim (mTag_absurd 4 1 (by simpa using ht) (by simp [mZfMem]))
  · simp only [mZfMem, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 1 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfImp (φ ψ : PAM M) :
    decodeZFA (mZfImp φ ψ) = fImpA (decodeZFA φ) (decodeZFA ψ) := by
  have h := (decodeZFSpec M).spec (mZfImp φ ψ) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, r₂, ⟨_, hr₁⟩, ⟨_, hr₂⟩, hr⟩ |
      ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 2 (by simpa using ht) (by simp [mZfImp]))
  · exact False.elim (mTag_absurd 1 2 (by simpa using ht) (by simp [mZfImp]))
  · simp only [mZfImp, mUnpair_mPair] at hr₁ hr₂ hr; unfold mZfImp; rw [hr, hr₁, hr₂]
  · exact False.elim (mTag_absurd 3 2 (by simpa using ht) (by simp [mZfImp]))
  · exact False.elim (mTag_absurd 4 2 (by simpa using ht) (by simp [mZfImp]))
  · simp only [mZfImp, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 2 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfNot (φ : PAM M) :
    decodeZFA (mZfNot φ) = fNegA (decodeZFA φ) := by
  have h := (decodeZFSpec M).spec (mZfNot φ) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, ⟨_, hr₁⟩, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 3 (by simpa using ht) (by simp [mZfNot]))
  · exact False.elim (mTag_absurd 1 3 (by simpa using ht) (by simp [mZfNot]))
  · exact False.elim (mTag_absurd 2 3 (by simpa using ht) (by simp [mZfNot]))
  · simp only [mZfNot, mUnpair_mPair] at hr₁ hr; unfold mZfNot; rw [hr, hr₁]
  · exact False.elim (mTag_absurd 4 3 (by simpa using ht) (by simp [mZfNot]))
  · simp only [mZfNot, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 3 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfAll (x φ : PAM M) :
    decodeZFA (mZfAll x φ) = fAllA x (decodeZFA φ) := by
  have h := (decodeZFSpec M).spec (mZfAll x φ) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₂, ⟨_, hr₂⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 4 (by simpa using ht) (by simp [mZfAll]))
  · exact False.elim (mTag_absurd 1 4 (by simpa using ht) (by simp [mZfAll]))
  · exact False.elim (mTag_absurd 2 4 (by simpa using ht) (by simp [mZfAll]))
  · exact False.elim (mTag_absurd 3 4 (by simpa using ht) (by simp [mZfAll]))
  · simp only [mZfAll, mUnpair_mPair] at hr₂ hr; unfold mZfAll; rw [hr, hr₂]
  · simp only [mZfAll, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 4 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfEx (x φ : PAM M) :
    decodeZFA (mZfEx x φ) = fExA x (decodeZFA φ) := by
  simp [mZfEx, fExA]

@[simp] theorem decodeZFA_mZfAnd (φ ψ : PAM M) :
    decodeZFA (mZfAnd φ ψ) = fAndA (decodeZFA φ) (decodeZFA ψ) := by
  simp [mZfAnd, fAndA]

@[simp] theorem decodeZFA_mAxExt :
    decodeZFA (mAxExt : PAM M) = foAxExtA M := by
  simp [mAxExt, foAxExtA, fAndA]

@[simp] theorem decodeZFA_mAxRep (φ : PAM M) :
    decodeZFA (mAxRep φ) = foAxRepA (decodeZFA φ) := by
  simp [mAxRep, mAxRepRhs, foAxRepA, foAxRepRhsA, fAndA]

@[simp] theorem decodeZFA_mAxPow :
    decodeZFA (mAxPow : PAM M) = foAxPowA M := by
  simp [mAxPow, foAxPowA]

@[simp] theorem decodeZFA_mAxUni :
    decodeZFA (mAxUni : PAM M) = foAxUniA M := by
  simp [mAxUni, foAxUniA]

@[simp] theorem decodeZFA_mAxInf :
    decodeZFA (mAxInf : PAM M) = foAxInfA M := by
  simp [mAxInf, mAxInfSingleton, foAxInfA, foAxInfSingletonA, fAndA]

end DecodeZFA

/-! ## 2. Predicate-Free Check (`noPredA`), Capture-Free Check (`freeForA`), and `substA_comm` -/

section FreeForA

variable {M : Type} [PAStructure M] [PAModel M]

private theorem fTag_absurd' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem tag02_disj' {c : PAM M}
    (ht : fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb0 : 0 ≠ b := by decide) (hb1 : 1 ≠ b := by decide)
    (hb2 : 2 ≠ b := by decide) : False := by
  rcases ht with h | h | h
  · exact fTag_absurd' 0 b (by simpa only [Nat.cast_zero] using h) hb hb0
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

def noPredStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2) ∧ res = 1) ∨
  (fTagA c = 3 ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = bAndA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = r₁)

theorem noPredStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : noPredStep L₁ c arg res) : noPredStep L₂ c arg res := by
  rcases h with h02 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, hr⟩ | ⟨h5, r₁, hr₁, hr⟩
  · exact Or.inl h02
  · exact Or.inr (Or.inl h3)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, hr⟩))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, hr⟩))

theorem noPredStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : noPredStep L₁ c arg r₁) (h2 : noPredStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag02_disj' ht1 3 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag02_disj' ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag02_disj' ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (tag02_disj' ht2 3 (by simpa only [Nat.cast_ofNat] using ht1))
    · rfl
    · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (tag02_disj' ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (tag02_disj' ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      exact hd _ _ _ _ hlt.2 ha1 ha2

noncomputable def noPredSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := noPredStep
  mono := noPredStep_mono
  det := noPredStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd02 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1)) (paDef_eq htag (paFun_const 2))))
      (paDef_eq hfr (paFun_const 1))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3)) (paDef_eq hfr (paFun_const 0))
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
            (paFun_bAndA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3)))))
    exact paDef_or hd02 (paDef_or hd3 (paDef_or hd4 hd5))
  step_ex c arg ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noPredStep) noPredStep_mono c arg 1 (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noPredStep) noPredStep_mono c arg 1 (Or.inl
          ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noPredStep) noPredStep_mono c arg 1 (Or.inl
          ⟨Or.inr (Or.inr ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noPredStep) noPredStep_mono c arg 0 (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := noPredStep) noPredStep_mono ht1 hl1 ht2 hl2 c arg (bAndA r1 r2)
          hlt.1 hlt.2 (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := noPredStep) noPredStep_mono ht1 hl1 c arg r1 hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Predicate-free check (`1` iff `φ` contains no `fPredA` subformulas). -/
noncomputable def noPredA (φ : PAM M) : PAM M :=
  (noPredSpec M).eval φ 0

theorem paFun_noPredA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ noPredA (fφ xs)) :=
  (noPredSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem noPredA_of_fTag_le_two {φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2) : noPredA φ = 1 := by
  have h := (noPredSpec M).spec φ 0
  unfold noPredA
  rcases h with ⟨_, hr⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag02_disj' ht 3 (by simpa only [Nat.cast_ofNat] using h3))
  · exact False.elim (tag02_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag02_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem noPredA_bot : noPredA (fBotA M) = 1 :=
  noPredA_of_fTag_le_two (Or.inl fTagA_zero)

@[simp] theorem noPredA_eq (x y : PAM M) : noPredA (fEqA x y) = 1 :=
  noPredA_of_fTag_le_two (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem noPredA_mem (x y : PAM M) : noPredA (fMemA x y) = 1 :=
  noPredA_of_fTag_le_two (Or.inr (Or.inr (fTagA_mem x y)))

@[simp] theorem noPredA_pred (i xs : PAM M) : noPredA (fPredA i xs) = 0 := by
  have h := (noPredSpec M).spec (fPredA i xs) 0
  unfold noPredA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact False.elim (tag02_disj' ht 3 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem noPredA_imp (φ ψ : PAM M) :
    noPredA (fImpA φ ψ) = bAndA (noPredA φ) (noPredA ψ) := by
  have h := (noPredSpec M).spec (fImpA φ ψ) 0
  unfold noPredA
  rcases h with ⟨ht, _⟩ | ⟨h3, _⟩ | ⟨_, r₁, r₂, ⟨_, hr₁⟩, ⟨_, hr₂⟩, hr⟩ | ⟨h5, _⟩
  · exact False.elim (tag02_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using h3))
  · rw [fArg1A_imp] at hr₁; rw [fArg2A_imp] at hr₂; rw [hr, hr₁, hr₂]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem noPredA_all (x φ : PAM M) : noPredA (fAllA x φ) = noPredA φ := by
  have h := (noPredSpec M).spec (fAllA x φ) 0
  unfold noPredA
  rcases h with ⟨ht, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, r₁, ⟨_, hr₁⟩, hr⟩
  · exact False.elim (tag02_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using h3))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using h4))
  · rw [fArg2A_all] at hr₁; rw [hr, hr₁]

@[simp] theorem noPredA_neg (φ : PAM M) : noPredA (fNegA φ) = if noPredA φ ≠ 0 then 1 else 0 := by
  simp [fNegA, bAndA, one_ne_zero_pam]

theorem noPredA_neg_eq_one {φ : PAM M} (h : noPredA φ = 1) : noPredA (fNegA φ) = 1 := by
  simp [fNegA, h, bAndA, one_ne_zero_pam]

theorem noPredA_and_eq_one {φ ψ : PAM M} (h1 : noPredA φ = 1) (h2 : noPredA ψ = 1) :
    noPredA (fAndA φ ψ) = 1 := by
  simp [fAndA, fNegA, h1, h2, bAndA, one_ne_zero_pam]

theorem noPredA_iff_eq_one {φ ψ : PAM M} (h1 : noPredA φ = 1) (h2 : noPredA ψ = 1) :
    noPredA (fIffA φ ψ) = 1 := by
  simp only [fIffA]
  exact noPredA_and_eq_one (by simp [h1, h2, bAndA, one_ne_zero_pam])
    (by simp [h1, h2, bAndA, one_ne_zero_pam])

theorem noPredA_ex_eq_one {x φ : PAM M} (h : noPredA φ = 1) : noPredA (fExA x φ) = 1 := by
  simp [fExA, fNegA, h, bAndA, one_ne_zero_pam]

theorem noPredA_decodeZFA (w : PAM M) : noPredA (decodeZFA w) = 1 := by
  have hdef : PADef1 (fun w₀ : PAM M ↦ noPredA (decodeZFA w₀) = 1) :=
    paDef_eq (paFun_noPredA (paFun_decodeZFA (paFun_proj 0))) (paFun_const 1)
  refine strong_ind1 hdef (fun c ih ↦ ?_) w
  rcases mTag_cases_five (mUnpair c).2 with ht | ht | ht | ht | ht | ht
  · have hc : decodeZFA c = fEqA (mUnpair (mUnpair c).1).1 (mUnpair (mUnpair c).1).2 := by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfEq _ _
    rw [hc, noPredA_eq]
  · have hc : decodeZFA c = fMemA (mUnpair (mUnpair c).1).1 (mUnpair (mUnpair c).1).2 := by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfMem _ _
    rw [hc, noPredA_mem]
  · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
    have hc : decodeZFA c =
        fImpA (decodeZFA (mUnpair (mUnpair c).1).1) (decodeZFA (mUnpair (mUnpair c).1).2) := by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfImp _ _
    rw [hc, noPredA_imp, ih _ (decodeZF_lt_fst_fst hne), ih _ (decodeZF_lt_fst_snd hne),
      bAndA_eq_one_iff]
    exact ⟨one_ne_zero_pam, one_ne_zero_pam⟩
  · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
    have hc : decodeZFA c = fNegA (decodeZFA (mUnpair c).1) := by
      conv_lhs => rw [← mPair_mUnpair c, ht]
      exact decodeZFA_mZfNot _
    rw [hc]
    exact noPredA_neg_eq_one (ih _ (mUnpair_fst_lt_of_snd_ne_zero hne))
  · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
    have hc : decodeZFA c = fAllA (mUnpair (mUnpair c).1).1 (decodeZFA (mUnpair (mUnpair c).1).2) :=
      by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfAll _ _
    rw [hc, noPredA_all]
    exact ih _ (decodeZF_lt_fst_snd hne)
  · have hs := (decodeZFSpec M).spec c 0
    have hc : decodeZFA c = fImpA (fBotA M) (fBotA M) := by
      unfold decodeZFA
      rcases hs with ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨_, hr⟩
      · exact False.elim (mTag_le_five_absurd 0 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 1 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 2 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 3 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 4 (by simpa using ht') ht)
      · exact hr
    rw [hc, noPredA_imp, noPredA_bot]
    simp [bAndA, one_ne_zero_pam]

theorem noPredA_substA {x y φ : PAM M} (hp : noPredA φ = 1) : noPredA (substA x y φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, noPredA φ₀ = 1 →
      noPredA (substA x₀ y₀ φ₀) = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        noPredA (xs 0) = 1 → noPredA (substA (xs 1) (xs 2) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_eq (paFun_noPredA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
          (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hpc ↦ ?_) φ x y hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rwa [substA_of_fTag_zero hz]
  · rw [h, substA_eq, noPredA_eq]
  · rw [h, substA_mem, noPredA_mem]
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    have hbit : ∀ φ₀ : PAM M, noPredA φ₀ = 0 ∨ noPredA φ₀ = 1 := by
      intro φ₀
      have hsp := (noPredSpec M).spec φ₀ 0
      unfold noPredA
      rcases hsp with ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, hr⟩
      · exact Or.inr hr
      · exact Or.inl hr
      · rw [hr]; unfold bAndA; split_ifs <;> simp
      · have hdef' : PADef1 (fun z : PAM M ↦ noPredA z = 0 ∨ noPredA z = 1) :=
          paDef_or (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 0))
            (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        exact strong_ind1 hdef' (fun c' ih' ↦ by
          rcases fCasesA c' with hz' | h' | h' | h' | h' | h'
          · rw [noPredA_of_fTag_le_two (Or.inl hz')]; exact Or.inr rfl
          · rw [h', noPredA_eq]; exact Or.inr rfl
          · rw [h', noPredA_mem]; exact Or.inr rfl
          · rw [h', noPredA_pred]; exact Or.inl rfl
          · rw [h', noPredA_imp]; unfold bAndA; split_ifs <;> simp
          · have hlt' : fArg2A c' < c' := by
              simpa [← h'] using lt_fAllA_right (fArg1A c') (fArg2A c')
            rw [h', noPredA_all]; exact ih' _ hlt') φ₀
    have h1 : noPredA (fArg1A c) = 1 := (hbit _).resolve_left hpc.1
    have h2 : noPredA (fArg2A c) = 1 := (hbit _).resolve_left hpc.2
    rw [h, substA_imp, noPredA_imp, ih _ hlt₁ x₀ y₀ h1, ih _ hlt₂ x₀ y₀ h2, bAndA_eq_one_iff]
    exact ⟨one_ne_zero_pam, one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, substA_all]
    by_cases hzx : fArg1A c = x₀
    · rw [ite_eq_left hzx, noPredA_all]; exact hpc
    · rw [ite_eq_right hzx, noPredA_all]; exact ih _ hlt₂ x₀ y₀ hpc

theorem noPredA_bit (φ : PAM M) : noPredA φ = 0 ∨ noPredA φ = 1 := by
  have hdef : PADef1 (fun z : PAM M ↦ noPredA z = 0 ∨ noPredA z = 1) :=
    paDef_or (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 0))
      (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
  refine strong_ind1 hdef (fun c ih ↦ ?_) φ
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [noPredA_of_fTag_le_two (Or.inl hz)]; exact Or.inr rfl
  · rw [h, noPredA_eq]; exact Or.inr rfl
  · rw [h, noPredA_mem]; exact Or.inr rfl
  · rw [h, noPredA_pred]; exact Or.inl rfl
  · rw [h, noPredA_imp]; unfold bAndA; split_ifs <;> simp
  · have hlt : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all]; exact ih _ hlt

def freeForStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = 1) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧
    res = bAndA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧
    res = bOrA (bEqA (fArg1A c) (mUnpair arg).1)
      (bAndA (bOrA (bNotA (bEqA (fArg1A c) (mUnpair arg).2))
        (bNotA (hasFreeA (mUnpair arg).1 (fArg2A c)))) r₁))

theorem freeForStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : freeForStep L₁ c arg res) : freeForStep L₂ c arg res := by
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

theorem freeForStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : freeForStep L₁ c arg r₁) (h2 : freeForStep L₂ c arg r₂) : r₁ = r₂ := by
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

noncomputable def freeForSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := freeForStep
  mono := freeForStep_mono
  det := freeForStep_det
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
    have hd03 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1))
          (paDef_or (paDef_eq htag (paFun_const 2)) (paDef_eq htag (paFun_const 3)))))
      (paDef_eq hfr (paFun_const 1))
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
            (paFun_bAndA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_bOrA (paFun_bEqA (paFun_weaken ha1) (paFun_weaken hx))
            (paFun_bAndA
              (paFun_bOrA (paFun_bNotA (paFun_bEqA (paFun_weaken ha1) (paFun_weaken hy)))
                (paFun_bNotA (paFun_hasFreeA (paFun_weaken hx) (paFun_weaken ha2))))
              (paFun_proj (Fin.last 3)))))))
    exact paDef_or hd03 (paDef_or hd4 hd5)
  step_ex c arg ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freeForStep) freeForStep_mono c arg 1 (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freeForStep) freeForStep_mono c arg 1
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freeForStep) freeForStep_mono c arg 1
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freeForStep) freeForStep_mono c arg 1
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := freeForStep) freeForStep_mono ht1 hl1 ht2 hl2 c arg (bAndA r1 r2)
          hlt.1 hlt.2 (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := freeForStep) freeForStep_mono ht1 hl1 c arg _ hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal capture-free check: `freeForA x y φ = 1` iff `y` is free for `x` in `φ`. -/
noncomputable def freeForA (x y φ : PAM M) : PAM M :=
  (freeForSpec M).eval φ (mPair x y)

theorem paFun_freeForA {k : ℕ} {fx fy fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freeForA (fx xs) (fy xs) (fφ xs)) :=
  (freeForSpec M).paFun_app hφ (paFun_mPair hx hy)

@[simp] theorem freeForA_of_fTag_le_three {x y φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) : freeForA x y φ = 1 := by
  have h := (freeForSpec M).spec φ (mPair x y)
  unfold freeForA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem freeForA_bot (x y : PAM M) : freeForA x y (fBotA M) = 1 :=
  freeForA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem freeForA_eq (x y a b : PAM M) : freeForA x y (fEqA a b) = 1 :=
  freeForA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq a b)))

@[simp] theorem freeForA_mem (x y a b : PAM M) : freeForA x y (fMemA a b) = 1 :=
  freeForA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem a b))))

@[simp] theorem freeForA_pred (x y i xs : PAM M) : freeForA x y (fPredA i xs) = 1 :=
  freeForA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs))))

@[simp] theorem freeForA_imp (x y φ ψ : PAM M) :
    freeForA x y (fImpA φ ψ) = bAndA (freeForA x y φ) (freeForA x y ψ) := by
  have h := (freeForSpec M).spec (fImpA φ ψ) (mPair x y)
  unfold freeForA
  rcases h with ⟨ht, _⟩ | ⟨_, r₁, r₂, ⟨_, hr₁⟩, ⟨_, hr₂⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr₁; rw [fArg2A_imp] at hr₂; rw [hr, hr₁, hr₂]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem freeForA_all (x y z φ : PAM M) :
    freeForA x y (fAllA z φ) =
      bOrA (bEqA z x)
        (bAndA (bOrA (bNotA (bEqA z y)) (bNotA (hasFreeA x φ))) (freeForA x y φ)) := by
  have h := (freeForSpec M).spec (fAllA z φ) (mPair x y)
  unfold freeForA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, ⟨_, hr₁⟩, hr⟩
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr₁
    rw [fArg1A_all, fArg2A_all, mUnpair_mPair] at hr
    rw [hr, hr₁]

private theorem bOrA_ne_zero_iff_pam (a b : PAM M) : bOrA a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  unfold Ne; rw [bOrA_zero_iff]; tauto

private theorem bAndA_ne_zero_iff_pam (a b : PAM M) : bAndA a b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  unfold Ne; rw [bAndA_zero_iff]; tauto

private theorem bNotA_ne_zero_iff_pam (a : PAM M) : bNotA a ≠ 0 ↔ a = 0 := by
  unfold Ne; rw [bNotA_zero_iff]; tauto

private theorem bEqA_ne_zero_iff_pam (a b : PAM M) : bEqA a b ≠ 0 ↔ a = b := by
  unfold Ne; rw [bEqA_zero_iff]; tauto

theorem freeForA_bit (x y φ : PAM M) : freeForA x y φ = 0 ∨ freeForA x y φ = 1 := by
  rcases fCasesA φ with hz | h | h | h | h | h
  · rw [freeForA_of_fTag_le_three (Or.inl hz)]; exact Or.inr rfl
  · rw [h, freeForA_eq]; exact Or.inr rfl
  · rw [h, freeForA_mem]; exact Or.inr rfl
  · rw [h, freeForA_pred]; exact Or.inr rfl
  · rw [h, freeForA_imp]; unfold bAndA; split_ifs <;> simp
  · rw [h, freeForA_all]; unfold bOrA; split_ifs <;> simp

theorem freeForA_of_hasFreeA_zero {x y φ : PAM M} (hf : hasFreeA x φ = 0) :
    freeForA x y φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    hasFreeA x₀ φ₀ = 0 → freeForA x₀ y₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (xs 1) (xs 0) = 0 → freeForA (xs 1) (xs 2) (xs 0) = 1) :=
      paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_freeForA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hfc ↦ ?_) φ x y hf
  rcases fCasesA c with hz | h | h | h | h | h
  · exact freeForA_of_fTag_le_three (Or.inl hz)
  · rw [h, freeForA_eq]
  · rw [h, freeForA_mem]
  · rw [h, freeForA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfc
    rw [h, freeForA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [ih _ hlt₁ x₀ y₀ hfc.1]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ x₀ y₀ hfc.2]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff, bEqA_ne_zero_iff_pam] at hfc
    rw [h, freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
      bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
      bNotA_ne_zero_iff_pam, bEqA_zero_iff]
    by_cases hzx : fArg1A c = x₀
    · exact Or.inl hzx
    · have hf2 : hasFreeA x₀ (fArg2A c) = 0 := hfc.resolve_left (Ne.symm hzx)
      refine Or.inr ⟨Or.inr hf2, ?_⟩
      rw [ih _ hlt₂ x₀ y₀ hf2]
      exact one_ne_zero_pam

theorem freeForA_of_hasBoundA_zero {x y φ : PAM M} (hb : hasBoundA y φ = 0) :
    freeForA x y φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    hasBoundA y₀ φ₀ = 0 → freeForA x₀ y₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (xs 2) (xs 0) = 0 → freeForA (xs 1) (xs 2) (xs 0) = 1) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_freeForA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hbc ↦ ?_) φ x y hb
  rcases fCasesA c with hz | h | h | h | h | h
  · exact freeForA_of_fTag_le_three (Or.inl hz)
  · rw [h, freeForA_eq]
  · rw [h, freeForA_mem]
  · rw [h, freeForA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hbc
    rw [h, freeForA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [ih _ hlt₁ x₀ y₀ hbc.1]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ x₀ y₀ hbc.2]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbc
    rw [h, freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
      bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
      bNotA_ne_zero_iff_pam, bEqA_zero_iff]
    refine Or.inr ⟨Or.inl hbc.1.symm, ?_⟩
    rw [ih _ hlt₂ x₀ y₀ hbc.2]
    exact one_ne_zero_pam

theorem freeForA_of_usesVarA_left {x y φ : PAM M} (hu : usesVarA x φ = 0) :
    freeForA x y φ = 1 :=
  freeForA_of_hasFreeA_zero (hasFreeA_eq_zero_of_usesVarA hu)

theorem freeForA_of_usesVarA_right {x y φ : PAM M} (hu : usesVarA y φ = 0) :
    freeForA x y φ = 1 :=
  freeForA_of_hasBoundA_zero (hasBoundA_eq_zero_of_usesVarA hu)

theorem freeForA_substA_back {x z φ : PAM M} (hu : usesVarA z φ = 0) :
    freeForA z x (substA x z φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ z₀ : PAM M,
      usesVarA z₀ φ₀ = 0 → freeForA z₀ x₀ (substA x₀ z₀ φ₀) = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        usesVarA (xs 2) (xs 0) = 0 → freeForA (xs 2) (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_freeForA (paFun_proj 2) (paFun_proj 1)
          (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ z₀ huc ↦ ?_) φ x z hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]; exact freeForA_of_fTag_le_three (Or.inl hz)
  · rw [h, substA_eq, freeForA_eq]
  · rw [h, substA_mem, freeForA_mem]
  · rw [h, substA_pred, freeForA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at huc
    rw [h, substA_imp, freeForA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [ih _ hlt₁ x₀ z₀ huc.1]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ x₀ z₀ huc.2]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huc
    have hwz : fArg1A c ≠ z₀ := huc.1.symm
    by_cases hwx : fArg1A c = x₀
    · rw [h, substA_all, ite_eq_left hwx]
      rw [freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
        bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
        bNotA_ne_zero_iff_pam, bEqA_zero_iff]
      refine Or.inr ⟨Or.inr (hasFreeA_eq_zero_of_usesVarA huc.2), ?_⟩
      rw [freeForA_of_usesVarA_left huc.2]
      exact one_ne_zero_pam
    · rw [h, substA_all, ite_eq_right hwx]
      rw [freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
        bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
        bNotA_ne_zero_iff_pam, bEqA_zero_iff]
      refine Or.inr ⟨Or.inl hwx, ?_⟩
      rw [ih _ hlt₂ x₀ z₀ huc.2]
      exact one_ne_zero_pam

private theorem ren_comm_pam (a b c d v : PAM M)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) :
    (if (if v = a then b else v) = c then d else (if v = a then b else v)) =
      (if (if v = c then d else v) = a then b else (if v = c then d else v)) := by
  by_cases h1 : v = a
  · subst h1; simp [hbc, hac]
  · by_cases h2 : v = c
    · subst h2; simp [h1, had.symm]
    · simp [h1, h2]

private theorem substA_comm {a b c d : PAM M} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠
    c) (φ : PAM M) :
    substA c d (substA a b φ) = substA a b (substA c d φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ a₀ b₀ c₀ d₀ : PAM M,
      a₀ ≠ c₀ → a₀ ≠ d₀ → b₀ ≠ c₀ →
      substA c₀ d₀ (substA a₀ b₀ φ₀) = substA a₀ b₀ (substA c₀ d₀ φ₀)) := by
    have hbody : PADefN 5 (fun xs : Fin 5 → PAM M ↦
        xs 1 ≠ xs 3 → xs 1 ≠ xs 4 → xs 2 ≠ xs 3 →
        substA (xs 3) (xs 4) (substA (xs 1) (xs 2) (xs 0)) =
          substA (xs 1) (xs 2) (substA (xs 3) (xs 4) (xs 0))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 4)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj 2) (paFun_proj 3)))
            (paDef_eq
              (paFun_substA (paFun_proj 3) (paFun_proj 4)
                (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
              (paFun_substA (paFun_proj 1) (paFun_proj 2)
                (paFun_substA (paFun_proj 3) (paFun_proj 4) (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all (paDef_all hbody))))
    refine forall_congr' fun a₀ ↦ forall_congr' fun b₀ ↦ forall_congr' fun c₀ ↦
      forall_congr' fun d₀ ↦ ?_
    rw [show (0 : Fin 5) = ((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 5) = (((Fin.last 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 5) = ((Fin.last 2).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 5) = (Fin.last 3).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p ih a₀ b₀ c₀ d₀ h1 h2 h3 ↦ ?_) φ a b c d hac had hbc
  rcases fCasesA p with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, substA_eq, substA_eq, substA_eq, substA_eq,
      ren_comm_pam a₀ b₀ c₀ d₀ _ h1 h2 h3, ren_comm_pam a₀ b₀ c₀ d₀ _ h1 h2 h3]
  · rw [h, substA_mem, substA_mem, substA_mem, substA_mem,
      ren_comm_pam a₀ b₀ c₀ d₀ _ h1 h2 h3, ren_comm_pam a₀ b₀ c₀ d₀ _ h1 h2 h3]
  · rw [h, substA_pred, substA_pred, substA_pred, substA_pred]
    congr 1
    have hldef : PADef1 (fun xs₀ : PAM M ↦ ∀ a₁ b₁ c₁ d₁ : PAM M,
        a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ →
        fListSubstA c₁ d₁ (fListSubstA a₁ b₁ xs₀) =
          fListSubstA a₁ b₁ (fListSubstA c₁ d₁ xs₀)) := by
      have hb : PADefN 5 (fun ys : Fin 5 → PAM M ↦
          ys 1 ≠ ys 3 → ys 1 ≠ ys 4 → ys 2 ≠ ys 3 →
          fListSubstA (ys 3) (ys 4) (fListSubstA (ys 1) (ys 2) (ys 0)) =
            fListSubstA (ys 1) (ys 2) (fListSubstA (ys 3) (ys 4) (ys 0))) :=
        paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 4)))
            (paDef_imp (paDef_not (paDef_eq (paFun_proj 2) (paFun_proj 3)))
              (paDef_eq
                (paFun_fListSubstA (paFun_proj 3) (paFun_proj 4)
                  (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
                (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2)
                  (paFun_fListSubstA (paFun_proj 3) (paFun_proj 4) (paFun_proj 0))))))
      refine paDefN_congr (fun ys ↦ ?_) (paDef_all (paDef_all (paDef_all (paDef_all hb))))
      refine forall_congr' fun a₁ ↦ forall_congr' fun b₁ ↦ forall_congr' fun c₁ ↦
        forall_congr' fun d₁ ↦ ?_
      rw [show (0 : Fin 5) = ((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        show (1 : Fin 5) = (((Fin.last 1).castSucc).castSucc).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        show (2 : Fin 5) = ((Fin.last 2).castSucc).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        show (3 : Fin 5) = (Fin.last 3).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_last,
        show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
    refine strong_ind1 hldef (fun l ihl a₁ b₁ c₁ d₁ l1 l2 l3 ↦ ?_) (fArg2A p) a₀ b₀ c₀ d₀ h1 h2 h3
    by_cases hl : l = 0
    · subst hl; simp
    · conv_lhs => rw [fConsA_eta hl, fListSubstA_cons, fListSubstA_cons]
      conv_rhs => rw [fConsA_eta hl, fListSubstA_cons, fListSubstA_cons]
      rw [ren_comm_pam a₁ b₁ c₁ d₁ _ l1 l2 l3,
        ihl (fListTailA l) (fListTailA_lt hl) a₁ b₁ c₁ d₁ l1 l2 l3]
  · have hlt₁ : fArg1A p < p := by simpa [← h] using lt_fImpA_left (fArg1A p) (fArg2A p)
    have hlt₂ : fArg2A p < p := by simpa [← h] using lt_fImpA_right (fArg1A p) (fArg2A p)
    conv_lhs => rw [h, substA_imp, substA_imp]
    conv_rhs => rw [h, substA_imp, substA_imp]
    rw [ih _ hlt₁ a₀ b₀ c₀ d₀ h1 h2 h3, ih _ hlt₂ a₀ b₀ c₀ d₀ h1 h2 h3]
  · have hlt₂ : fArg2A p < p := by simpa [← h] using lt_fAllA_right (fArg1A p) (fArg2A p)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, substA_all]
    by_cases hza : fArg1A p = a₀
    · subst hza; simp [substA_all, h1]
    · by_cases hzc : fArg1A p = c₀
      · subst hzc; simp [substA_all, hza]
      · simp [substA_all, hza, hzc, ih _ hlt₂ a₀ b₀ c₀ d₀ h1 h2 h3]

end FreeForA

/-! ## 3. Generic Syntactic Interpretation (`FOInterpCode`, `interpA`, `ndProvA_interpCongr`) -/

section InterpA

variable {M : Type} [PAStructure M] [PAModel M]

/-- An internal first-order interpretation of `=` and `∈` as `PAFunN 2` formula builders. -/
structure FOInterpCode (M : Type) [PAStructure M] [PAModel M] where
  EqF : PAM M → PAM M → PAM M
  MemF : PAM M → PAM M → PAM M
  paFun_eq : PAFunN 2 (fun xs : Fin 2 → PAM M ↦ EqF (xs 0) (xs 1))
  paFun_mem : PAFunN 2 (fun xs : Fin 2 → PAM M ↦ MemF (xs 0) (xs 1))

def interpStep (EqF MemF : PAM M → PAM M → PAM M)
    (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = fBotA M) ∨
  (fTagA c = 1 ∧ res = EqF (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 2 ∧ res = MemF (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 3 ∧ res = c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = fAllA (fArg1A c) r₁)

theorem interpStep_mono {EqF MemF : PAM M → PAM M → PAM M}
    {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : interpStep EqF MemF L₁ c arg res) : interpStep EqF MemF L₂ c arg res := by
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

theorem interpStep_det {EqF MemF : PAM M → PAM M → PAM M}
    {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : interpStep EqF MemF L₁ c arg r₁) (h2 : interpStep EqF MemF L₂ c arg r₂) : r₁ = r₂ := by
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

noncomputable def FOInterpCode.spec (I : FOInterpCode M) : TreeRecSpec M where
  Step := interpStep I.EqF I.MemF
  mono := interpStep_mono
  det := interpStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (paFun_const (fBotA M)))
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1))
      (paDef_eq hfr (paFun_comp2 I.paFun_eq ha1 ha2))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2))
      (paDef_eq hfr (paFun_comp2 I.paFun_mem ha1 ha2))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3)) (paDef_eq hfr hfc)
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
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fAllA (paFun_weaken ha1) (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := interpStep I.EqF I.MemF)
        interpStep_mono c arg (fBotA M) (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := interpStep I.EqF I.MemF)
        interpStep_mono c arg _ (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := interpStep I.EqF I.MemF)
        interpStep_mono c arg _ (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := interpStep I.EqF I.MemF)
        interpStep_mono c arg c (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend2 (Step := interpStep I.EqF I.MemF)
        interpStep_mono ht1 hl1 ht2 hl2 c arg (fImpA r1 r2) hlt.1 hlt.2
        (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend1 (Step := interpStep I.EqF I.MemF)
        interpStep_mono ht1 hl1 c arg (fAllA (fArg1A c) r1) hlt.2
        (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal syntactic interpretation of an `fCode` formula under `I : FOInterpCode M`. -/
noncomputable def FOInterpCode.interpA (I : FOInterpCode M) (φ : PAM M) : PAM M :=
  I.spec.eval φ 0

theorem FOInterpCode.paFun_interpA (I : FOInterpCode M) {k : ℕ}
    {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ I.interpA (fφ xs)) :=
  I.spec.paFun_app hφ (paFun_const 0)

@[simp] theorem FOInterpCode.interpA_of_fTag_zero (I : FOInterpCode M) {φ : PAM M}
    (hz : fTagA φ = 0) : I.interpA φ = fBotA M := by
  have h := I.spec.spec φ 0
  unfold FOInterpCode.interpA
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

@[simp] theorem FOInterpCode.interpA_bot (I : FOInterpCode M) :
    I.interpA (fBotA M) = fBotA M :=
  I.interpA_of_fTag_zero fTagA_zero

@[simp] theorem FOInterpCode.interpA_eq (I : FOInterpCode M) (x y : PAM M) :
    I.interpA (fEqA x y) = I.EqF x y := by
  have h := I.spec.spec (fEqA x y) 0
  unfold FOInterpCode.interpA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 1 0 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_zero] using ht))
  · simp only [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem FOInterpCode.interpA_mem (I : FOInterpCode M) (x y : PAM M) :
    I.interpA (fMemA x y) = I.MemF x y := by
  have h := I.spec.spec (fMemA x y) 0
  unfold FOInterpCode.interpA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 2 0 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_zero] using ht))
  · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_one] using ht))
  · simp only [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem FOInterpCode.interpA_pred (I : FOInterpCode M) (p xs : PAM M) :
    I.interpA (fPredA p xs) = fPredA p xs := by
  have h := I.spec.spec (fPredA p xs) 0
  unfold FOInterpCode.interpA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 3 0 (by simpa only [Nat.cast_ofNat] using fTagA_pred p xs)
      (by simpa only [Nat.cast_zero] using ht))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred p xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred p xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred p xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred p xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem FOInterpCode.interpA_imp (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fImpA φ ψ) = fImpA (I.interpA φ) (I.interpA ψ) := by
  have h := I.spec.spec (fImpA φ ψ) 0
  unfold FOInterpCode.interpA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, r₂, ⟨_, hr₁⟩, ⟨_, hr₂⟩, hr⟩ | ⟨ht,
    _⟩
  · exact False.elim (fTag_absurd' 4 0 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_zero] using ht))
  · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr₁; rw [fArg2A_imp] at hr₂; rw [hr, hr₁, hr₂]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem FOInterpCode.interpA_all (I : FOInterpCode M) (x φ : PAM M) :
    I.interpA (fAllA x φ) = fAllA x (I.interpA φ) := by
  have h := I.spec.spec (fAllA x φ) 0
  unfold FOInterpCode.interpA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, ⟨_, hr₁⟩, hr⟩
  · exact False.elim (fTag_absurd' 5 0 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_zero] using ht))
  · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr₁; rw [fArg1A_all] at hr; rw [hr, hr₁]

@[simp] theorem FOInterpCode.interpA_neg (I : FOInterpCode M) (φ : PAM M) :
    I.interpA (fNegA φ) = fNegA (I.interpA φ) := by
  simp [fNegA]

@[simp] theorem FOInterpCode.interpA_or (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fOrA φ ψ) = fOrA (I.interpA φ) (I.interpA ψ) := by
  simp [fOrA]

@[simp] theorem FOInterpCode.interpA_and (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fAndA φ ψ) = fAndA (I.interpA φ) (I.interpA ψ) := by
  simp [fAndA]

@[simp] theorem FOInterpCode.interpA_iff (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fIffA φ ψ) = fIffA (I.interpA φ) (I.interpA ψ) := by
  simp [fIffA]

@[simp] theorem FOInterpCode.interpA_ex (I : FOInterpCode M) (x φ : PAM M) :
    I.interpA (fExA x φ) = fExA x (I.interpA φ) := by
  simp [fExA]

theorem FOInterpCode.hasFreeA_interpA (I : FOInterpCode M)
    (hE : ∀ v a b : PAM M, hasFreeA v (I.EqF a b) = bOrA (bEqA v a) (bEqA v b))
    (hM : ∀ v a b : PAM M, hasFreeA v (I.MemF a b) = bOrA (bEqA v a) (bEqA v b))
    (v φ : PAM M) : hasFreeA v (I.interpA φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, hasFreeA v₀ (I.interpA φ₀) = hasFreeA v₀ φ₀) :=
    by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        hasFreeA (xs 1) (I.interpA (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_eq
        (paFun_hasFreeA (paFun_proj 1) (I.paFun_interpA (paFun_proj 0)))
        (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ ↦ ?_) φ v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [I.interpA_of_fTag_zero hz, hasFreeA_bot, hasFreeA_of_fTag_zero hz]
  · rw [h, I.interpA_eq, hasFreeA_eq, hE]
  · rw [h, I.interpA_mem, hasFreeA_mem, hM]
  · rw [h, I.interpA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, I.interpA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀, ih _ hlt₂ v₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, I.interpA_all, hasFreeA_all]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ v₀]

theorem ndProvA_interpCongr {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (I : FOInterpCode M) (RA : PAM M → PAM M → PAM M)
    (hRA : PAFunN 2 (fun xs : Fin 2 → PAM M ↦ RA (xs 0) (xs 1)))
    (hRA_free : ∀ v a b : PAM M, v ≠ a → v ≠ b → hasFreeA v (RA a b) = 0)
    (hRA_refl : ∀ a : PAM M, NDProvA Ax 0 (RA a a))
    (hEq : ∀ a a' b b' : PAM M,
      NDProvA Ax 0 (fImpA (RA a a') (fImpA (RA b b') (fIffA (I.EqF a b) (I.EqF a' b')))))
    (hMem : ∀ a a' b b' : PAM M,
      NDProvA Ax 0 (fImpA (RA a a') (fImpA (RA b b') (fIffA (I.MemF a b) (I.MemF a' b')))))
    (x y φ : PAM M) (hp : noPredA φ = 1) (hff : freeForA x y φ = 1) :
    NDProvA Ax (fConsA (RA x y) 0) (fIffA (I.interpA φ) (I.interpA (substA x y φ))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
      noPredA φ₀ = 1 → freeForA x₀ y₀ φ₀ = 1 →
      NDProvA Ax (fConsA (RA x₀ y₀) 0) (fIffA (I.interpA φ₀) (I.interpA (substA x₀ y₀ φ₀)))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        noPredA (xs 0) = 1 → freeForA (xs 1) (xs 2) (xs 0) = 1 →
        NDProvA Ax (fConsA (RA (xs 1) (xs 2)) 0)
          (fIffA (I.interpA (xs 0)) (I.interpA (substA (xs 1) (xs 2) (xs 0))))) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_freeForA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))
          (paFun_const 1))
          (paDef_ndProvA hAx
            (paFun_fConsA (paFun_comp2 hRA (paFun_proj 1) (paFun_proj 2)) (paFun_const 0))
            (paFun_fIffA (I.paFun_interpA (paFun_proj 0))
              (I.paFun_interpA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hpc hfc ↦ ?_) φ x y hp hff
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, I.interpA_of_fTag_zero hz]
    exact ndProvA_iffRefl Ax _ _
  · rw [h, substA_eq, I.interpA_eq, I.interpA_eq]
    have ha : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg1A c) (if fArg1A c = x₀ then y₀ else fArg1A c)) := by
      by_cases h1 : fArg1A c = x₀
      · rw [ite_eq_left h1, h1]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h1]; exact ndProvA_weaken_nil _ (hRA_refl _)
    have hb : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg2A c) (if fArg2A c = x₀ then y₀ else fArg2A c)) := by
      by_cases h2 : fArg2A c = x₀
      · rw [ite_eq_left h2, h2]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h2]; exact ndProvA_weaken_nil _ (hRA_refl _)
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (hEq _ _ _ _)) ha) hb
  · rw [h, substA_mem, I.interpA_mem, I.interpA_mem]
    have ha : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg1A c) (if fArg1A c = x₀ then y₀ else fArg1A c)) := by
      by_cases h1 : fArg1A c = x₀
      · rw [ite_eq_left h1, h1]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h1]; exact ndProvA_weaken_nil _ (hRA_refl _)
    have hb : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg2A c) (if fArg2A c = x₀ then y₀ else fArg2A c)) := by
      by_cases h2 : fArg2A c = x₀
      · rw [ite_eq_left h2, h2]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h2]; exact ndProvA_weaken_nil _ (hRA_refl _)
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (hMem _ _ _ _)) ha) hb
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, freeForA_imp, bAndA_eq_one_iff] at hfc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    have hf1 := (freeForA_bit x₀ y₀ (fArg1A c)).resolve_left hfc.1
    have hf2 := (freeForA_bit x₀ y₀ (fArg2A c)).resolve_left hfc.2
    rw [h, substA_imp, I.interpA_imp, I.interpA_imp]
    exact ndProvA_impCongr (ih _ hlt₁ x₀ y₀ hp1 hf1) (ih _ hlt₂ x₀ y₀ hp2 hf2)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    by_cases hzx : fArg1A c = x₀
    · rw [h, substA_all, ite_eq_left hzx]
      exact ndProvA_iffRefl Ax _ _
    · rw [h, freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
        bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
        bNotA_ne_zero_iff_pam, bEqA_zero_iff] at hfc
      rcases hfc with hzx' | ⟨hzyf, hff2⟩
      · exact absurd hzx' hzx
      · have hff2' := (freeForA_bit x₀ y₀ (fArg2A c)).resolve_left hff2
        by_cases hzy : fArg1A c = y₀
        · have hf0 : hasFreeA x₀ (fArg2A c) = 0 := by
            rcases hzyf with hne | h0
            · exact absurd hzy hne
            · exact h0
          rw [h, substA_all, ite_eq_right hzx, substA_noop hf0]
          exact ndProvA_iffRefl Ax _ _
        · rw [h, substA_all, ite_eq_right hzx, I.interpA_all, I.interpA_all]
          refine ndProvA_allCongr ?_ (ih _ hlt₂ x₀ y₀ hpc hff2')
          rw [ctxFreshA_cons_iff]
          exact ⟨hRA_free _ _ _ hzx hzy, ctxFreshA_zero _⟩

end InterpA

/-! ## 4. Generic Interpretation of `MZFProvable` into `NDProvA` -/

section MZFToNDProvA

variable {M : Type} [PAStructure M] [PAModel M]

theorem ndProvA_b1 (Ax : PAM M → Prop) (Γ φ ψ χ : PAM M) :
    NDProvA Ax Γ (fImpA (fImpA φ ψ) (fImpA (fImpA ψ χ) (fImpA φ χ))) :=
  ndProvA_impI (ndProvA_impI (ndProvA_impI
    (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _)))
      (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_head _ _))))
        (ndProvA_hyp (ctxMemA_head _ _))))))

theorem ndProvA_b2 (Ax : PAM M → Prop) (Γ φ : PAM M) :
    NDProvA Ax Γ (fImpA (fImpA (fNegA φ) φ) φ) := by
  refine ndProvA_impI (ndProvA_impE (ndProvA_dne Ax _ φ) (ndProvA_impI ?_))
  have h1 : NDProvA Ax (fConsA (fNegA φ) (fConsA (fImpA (fNegA φ) φ) Γ)) φ :=
    ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _))) (ndProvA_hyp (ctxMemA_head _ _))
  exact ndProvA_impE (ndProvA_hyp (ctxMemA_head _ _)) h1

theorem ndProvA_b3 (Ax : PAM M → Prop) (Γ φ ψ : PAM M) :
    NDProvA Ax Γ (fImpA φ (fImpA (fNegA φ) ψ)) :=
  ndProvA_impI (ndProvA_impI
    (ndProvA_impE (ndProvA_efq Ax _ ψ)
      (ndProvA_impE (ndProvA_hyp (ctxMemA_head _ _)) (ndProvA_hyp (ctxMemA_tail
        (ctxMemA_head _ _))))))

theorem ndProvA_vacQuant_free' (Ax : PAM M → Prop) (Γ : PAM M) {x φ : PAM M}
    (hf : hasFreeA x φ = 0) : NDProvA Ax Γ (fImpA φ (fAllA x φ)) :=
  ndProvA_weaken_nil Γ (ndProvA_impI (ndProvA_allI
    ((ctxFreshA_cons_iff x φ 0).mpr ⟨hf, ctxFreshA_zero x⟩)
    (ndProvA_hyp (ctxMemA_head φ 0))))

theorem ndProvA_allE_same_any' (Ax : PAM M → Prop) (hAx : PADef1 Ax) {Γ : PAM M}
    (x : PAM M) {φ : PAM M} (hd : NDProvA Ax Γ (fAllA x φ)) : NDProvA Ax Γ φ := by
  let B := freshVarA φ + x + 1
  have hB : freshVarA φ ≤ B := le_trans (le_add_right_pam _ x) (le_of_lt (lt_succ_self_pam _))
  have hxB : x < B := lt_of_le_of_lt (by simpa [add_comm] using le_add_right_pam x (freshVarA φ))
    (lt_succ_self_pam _)
  have hiff := ndProvA_freshAlpha hAx Γ B φ hB
  have hallCongr : NDProvA Ax Γ (fIffA (fAllA x φ) (fAllA x (freshAlphaA B φ))) :=
    ndProvA_weaken_nil Γ (ndProvA_allCongr (ctxFreshA_zero x) (ndProvA_freshAlpha hAx 0 B φ hB))
  have h1 : NDProvA Ax Γ (fAllA x (freshAlphaA B φ)) :=
    ndProvA_impE (ndProvA_iffE1 hallCongr) hd
  have hbx : hasBoundA x (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hxB
  have h2 := ndProvA_allE hbx hbx h1
  rw [substA_self] at h2
  exact ndProvA_impE (ndProvA_iffE2 hiff) h2

theorem ndProvA_allSwap (Ax : PAM M → Prop) (hAx : PADef1 Ax) (Γ x y φ : PAM M) :
    NDProvA Ax Γ (fImpA (fAllA x (fAllA y φ)) (fAllA y (fAllA x φ))) := by
  refine ndProvA_weaken_nil Γ (ndProvA_impI ?_)
  have h1 : NDProvA Ax (fConsA (fAllA x (fAllA y φ)) 0) φ :=
    ndProvA_allE_same_any' Ax hAx y
      (ndProvA_allE_same_any' Ax hAx x (ndProvA_hyp (ctxMemA_head _ 0)))
  have hfx : hasFreeA x (fAllA x (fAllA y φ)) = 0 := by
    simp [hasFreeA_all, (bEqA_eq_one_iff x x).mpr rfl, bNotA, bAndA]
  have hfy : hasFreeA y (fAllA x (fAllA y φ)) = 0 := by
    simp [hasFreeA_all, (bEqA_eq_one_iff y y).mpr rfl, bNotA, bAndA]
  refine ndProvA_allI ((ctxFreshA_cons_iff y _ 0).mpr ⟨hfy, ctxFreshA_zero y⟩) ?_
  exact ndProvA_allI ((ctxFreshA_cons_iff x _ 0).mpr ⟨hfx, ctxFreshA_zero x⟩) h1

theorem ndProvA_b6c (Ax : PAM M → Prop) (hAx : PADef1 Ax) (Γ x φ : PAM M) :
    NDProvA Ax Γ (fImpA (fExA x (fAllA x φ)) φ) := by
  refine ndProvA_impI ?_
  have hfx : hasFreeA x (fNegA (fAllA x φ)) = 0 := by
    simp [fNegA, hasFreeA_all, (bEqA_eq_one_iff x x).mpr rfl, bNotA, bAndA, bOrA]
  have hnall : NDProvA Ax (fConsA (fExA x (fAllA x φ)) Γ) (fNegA (fNegA (fAllA x φ))) := by
    refine ndProvA_impI ?_
    have hall : NDProvA Ax (fConsA (fNegA (fAllA x φ)) (fConsA (fExA x (fAllA x φ)) Γ))
        (fAllA x (fNegA (fAllA x φ))) :=
      ndProvA_impE (ndProvA_vacQuant_free' Ax _ hfx) (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _))) hall
  exact ndProvA_allE_same_any' Ax hAx x (ndProvA_impE (ndProvA_dne Ax _ _) hnall)

theorem ndProvA_b7 (Ax : PAM M → Prop) (Γ x y : PAM M) :
    NDProvA Ax Γ (fExA x (fEqA x y)) := by
  have h := ndProvA_exI (Ax := Ax) (Γ := Γ) (x := x) (y := y) (φ := fEqA x y)
    (hasBoundA_eq x x y) (hasBoundA_eq y x y)
  have hs : substA x y (fEqA x y) = fEqA y y := by
    by_cases hyx : y = x <;> simp [substA_eq, hyx]
  rw [hs] at h
  exact h (ndProvA_eqRefl Ax Γ y)

/-- Internal syntactic interpretation of any `MZFProvable` trace into `NDProvA Ax`. -/
theorem mzfProvable_interp_to_ndProvA {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (I : FOInterpCode M)
    (hEq_free : ∀ v a b : PAM M, v ≠ a → v ≠ b → hasFreeA v (I.EqF a b) = 0)
    (hMem_free : ∀ v a b : PAM M, v ≠ a → v ≠ b → hasFreeA v (I.MemF a b) = 0)
    (hEq_refl : ∀ x : PAM M, NDProvA Ax 0 (I.EqF x x))
    (hEq_b7 : ∀ x y : PAM M, NDProvA Ax 0 (fExA x (I.EqF x y)))
    (hEq_trans : ∀ x y z : PAM M,
      NDProvA Ax 0 (fImpA (I.EqF x y) (fImpA (I.EqF x z) (I.EqF y z))))
    (hMem_congrL : ∀ x y z : PAM M,
      NDProvA Ax 0 (fImpA (I.EqF x y) (fImpA (I.MemF x z) (I.MemF y z))))
    (hMem_congrR : ∀ x y z : PAM M,
      NDProvA Ax 0 (fImpA (I.EqF x y) (fImpA (I.MemF z x) (I.MemF z y))))
    (hExt : NDProvA Ax 0 (I.interpA (foAxExtA M)))
    (hRep : ∀ φ : PAM M, noPredA φ = 1 → NDProvA Ax 0 (I.interpA (foAxRepA φ)))
    (hPow : NDProvA Ax 0 (I.interpA (foAxPowA M)))
    (hUni : NDProvA Ax 0 (I.interpA (foAxUniA M)))
    (hInf : NDProvA Ax 0 (I.interpA (foAxInfA M)))
    {n c d : PAM M} (ht : ∀ i ≤ n, MIsZFStep c d i (mBeta c d i)) :
    ∀ i ≤ n, NDProvA Ax 0 (I.interpA (decodeZFA (mBeta c d i))) := by
  have hdef : PADef1 (fun i₀ : PAM M ↦
      i₀ ≤ n → NDProvA Ax 0 (I.interpA (decodeZFA (mBeta c d i₀)))) :=
    paDef_imp (paDef_le (paFun_proj 0) (paFun_const n))
      (paDef_ndProvA hAx (paFun_const 0)
        (I.paFun_interpA (paFun_decodeZFA (paFun_mBeta (paFun_const c) (paFun_const d)
          (paFun_proj 0)))))
  refine strong_ind1 hdef (fun i ih hi ↦ ?_)
  rcases ht i hi with hax | ⟨φ, χ, j₁, j₂, hj₁, hj₂, hb₁, hb₂, heq⟩ | ⟨x, φ, j, hj, hb, heq⟩
  · rcases hax with hw | ⟨φ, ψ, χ, hw⟩ | ⟨φ, hw⟩ | ⟨φ, ψ, hw⟩ | ⟨x, φ, ψ, hw⟩ |
        ⟨x, y, z, hxz, hzy, hw⟩ | ⟨x, y, φ, hw⟩ | ⟨x, φ, hw⟩ | ⟨x, y, hw⟩ |
        ⟨x, y, z, hw⟩ | ⟨x, y, z, hw⟩ | ⟨x, y, z, hw⟩ |
        hw | ⟨φ, hw⟩ | hw | hw | hw
    · rw [hw]; simpa using hEq_refl 0
    · rw [hw]; simp only [mAxB1, decodeZFA_mZfImp, I.interpA_imp]; exact ndProvA_b1 Ax 0 _ _ _
    · rw [hw]; simp only [mAxB2, decodeZFA_mZfImp, decodeZFA_mZfNot, I.interpA_imp, I.interpA_neg]
      exact ndProvA_b2 Ax 0 _
    · rw [hw]; simp only [mAxB3, decodeZFA_mZfImp, decodeZFA_mZfNot, I.interpA_imp, I.interpA_neg]
      exact ndProvA_b3 Ax 0 _ _
    · rw [hw]; simp only [mAxB4, decodeZFA_mZfImp, decodeZFA_mZfAll, I.interpA_imp, I.interpA_all]
      exact ndProvA_allDist Ax 0 _ _ _
    · rw [hw]; simp only [mAxB6a, decodeZFA_mZfAnd, decodeZFA_mZfImp, decodeZFA_mZfAll,
        decodeZFA_mZfEq, decodeZFA_mZfMem, I.interpA_and, I.interpA_imp, I.interpA_all,
        I.interpA_eq, I.interpA_mem]
      exact ndProvA_andI
        (ndProvA_vacQuant_free' Ax 0 (hEq_free z x y hxz.symm hzy))
        (ndProvA_vacQuant_free' Ax 0 (hMem_free z x y hxz.symm hzy))
    · rw [hw]; simp only [mAxB6b, decodeZFA_mZfImp, decodeZFA_mZfAll, I.interpA_imp, I.interpA_all]
      exact ndProvA_allSwap Ax hAx 0 x y _
    · rw [hw]; simp only [mAxB6c, decodeZFA_mZfImp, decodeZFA_mZfEx, decodeZFA_mZfAll,
        I.interpA_imp, I.interpA_ex, I.interpA_all]
      exact ndProvA_b6c Ax hAx 0 x _
    · rw [hw]; simp only [mAxB7, decodeZFA_mZfEx, decodeZFA_mZfEq, I.interpA_ex, I.interpA_eq]
      exact hEq_b7 x y
    · rw [hw]; simp only [mAxB8a, decodeZFA_mZfImp, decodeZFA_mZfEq, I.interpA_imp, I.interpA_eq]
      exact hEq_trans x y z
    · rw [hw]; simp only [mAxB8b, decodeZFA_mZfImp, decodeZFA_mZfEq, decodeZFA_mZfMem,
        I.interpA_imp, I.interpA_eq, I.interpA_mem]
      exact hMem_congrL x y z
    · rw [hw]; simp only [mAxB8c, decodeZFA_mZfImp, decodeZFA_mZfEq, decodeZFA_mZfMem,
        I.interpA_imp, I.interpA_eq, I.interpA_mem]
      exact hMem_congrR x y z
    · rw [hw]; simpa only [decodeZFA_mAxExt] using hExt
    · rw [hw]; simpa only [decodeZFA_mAxRep] using hRep (decodeZFA φ) (noPredA_decodeZFA φ)
    · rw [hw]; simpa only [decodeZFA_mAxPow] using hPow
    · rw [hw]; simpa only [decodeZFA_mAxUni] using hUni
    · rw [hw]; simpa only [decodeZFA_mAxInf] using hInf
  · have d1 := ih j₁ hj₁ (le_trans (le_of_lt hj₁) hi)
    have d2 := ih j₂ hj₂ (le_trans (le_of_lt hj₂) hi)
    rw [hb₁] at d1
    rw [hb₂, heq, decodeZFA_mZfImp, I.interpA_imp] at d2
    exact ndProvA_impE d2 d1
  · have d1 := ih j hj (le_trans (le_of_lt hj) hi)
    rw [hb] at d1
    rw [heq, decodeZFA_mZfAll, I.interpA_all]
    exact ndProvA_allI (ctxFreshA_zero x) d1

end MZFToNDProvA

/-! ## 5. Internal Bisimulation Formulas & `foBisimInterp` -/

section BisimFormulas

variable {M : Type} [PAStructure M] [PAModel M]

noncomputable def foEmptyA (e : PAM M) : PAM M :=
  fAllA (e + 1) (fNegA (fMemA (e + 1) e))

noncomputable def foSubMA (a b : PAM M) : PAM M :=
  let z := max a b + 1
  fAllA z (fImpA (fMemA z a) (fMemA z b))

noncomputable def foSingMA (w x : PAM M) : PAM M :=
  let z := max w x + 1
  fAllA z (fIffA (fMemA z w) (fEqA z x))

noncomputable def foPairMA (p x y : PAM M) : PAM M :=
  let z := max p (max x y) + 1
  fAllA z (fIffA (fMemA z p) (fOrA (fEqA z x) (fEqA z y)))

noncomputable def foKPairMA (p x y : PAM M) : PAM M :=
  let a := max p (max x y) + 1
  let b := a + 1
  fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b))))

noncomputable def foMemSA (x y : PAM M) : PAM M :=
  let w := max x y + 1
  fExA w (fAndA (foSingMA w x) (fMemA w y))

noncomputable def foPairInA (r a b : PAM M) : PAM M :=
  let q := max r (max a b) + 1
  fExA q (fAndA (foKPairMA q a b) (foMemSA q r))

noncomputable def foIsBisimVA (r a b u v : PAM M) : PAM M :=
  fAllA a (fAllA b (fImpA (foPairInA r a b)
    (fAndA
      (fAllA u (fImpA (foMemSA u a) (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))))
      (fAllA v (fImpA (foMemSA v b) (fExA u (fAndA (foMemSA u a) (foPairInA r u v))))))))

noncomputable def foIsBisimA (r : PAM M) : PAM M :=
  foIsBisimVA r (r + 1) (r + 2) (r + 3) (r + 4)

noncomputable def foBisimA (x y : PAM M) : PAM M :=
  let r := max x y + 1
  fExA r (fAndA (foIsBisimA r) (foPairInA r x y))

noncomputable def foMemQA (x y : PAM M) : PAM M :=
  let u := max x y + 1
  fExA u (fAndA (foMemSA u y) (foBisimA x u))

theorem paFun_foEmptyA {k : ℕ} {fe : (Fin k → PAM M) → PAM M} (he : PAFunN k fe) :
    PAFunN k (fun xs ↦ foEmptyA (fe xs)) :=
  paFun_fAllA (paFun_add he (paFun_const 1))
    (paFun_fNegA (paFun_fMemA (paFun_add he (paFun_const 1)) he))

theorem paFun_foSubMA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ foSubMA (fa xs) (fb xs)) := by
  let fz := fun xs : Fin k → PAM M ↦ max (fa xs) (fb xs) + 1
  have hz : PAFunN k fz := paFun_add (paFun_max ha hb) (paFun_const 1)
  exact paFun_fAllA hz (paFun_fImpA (paFun_fMemA hz ha) (paFun_fMemA hz hb))

theorem paFun_foSingMA {k : ℕ} {fw fx : (Fin k → PAM M) → PAM M}
    (hw : PAFunN k fw) (hx : PAFunN k fx) :
    PAFunN k (fun xs ↦ foSingMA (fw xs) (fx xs)) := by
  let fz := fun xs : Fin k → PAM M ↦ max (fw xs) (fx xs) + 1
  have hz : PAFunN k fz := paFun_add (paFun_max hw hx) (paFun_const 1)
  exact paFun_fAllA hz (paFun_fIffA (paFun_fMemA hz hw) (paFun_fEqA hz hx))

theorem paFun_foPairMA {k : ℕ} {fp fx fy : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foPairMA (fp xs) (fx xs) (fy xs)) := by
  let fz := fun xs : Fin k → PAM M ↦ max (fp xs) (max (fx xs) (fy xs)) + 1
  have hz : PAFunN k fz := paFun_add (paFun_max hp (paFun_max hx hy)) (paFun_const 1)
  exact paFun_fAllA hz (paFun_fIffA (paFun_fMemA hz hp)
    (paFun_fOrA (paFun_fEqA hz hx) (paFun_fEqA hz hy)))

theorem paFun_foKPairMA {k : ℕ} {fp fx fy : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foKPairMA (fp xs) (fx xs) (fy xs)) := by
  let fa := fun xs : Fin k → PAM M ↦ max (fp xs) (max (fx xs) (fy xs)) + 1
  let fb := fun xs : Fin k → PAM M ↦ fa xs + 1
  have ha : PAFunN k fa := paFun_add (paFun_max hp (paFun_max hx hy)) (paFun_const 1)
  have hb : PAFunN k fb := paFun_add ha (paFun_const 1)
  exact paFun_fExA ha (paFun_fExA hb
    (paFun_fAndA (paFun_foSingMA ha hx)
      (paFun_fAndA (paFun_foPairMA hb hx hy) (paFun_foPairMA hp ha hb))))

theorem paFun_foMemSA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foMemSA (fx xs) (fy xs)) := by
  let fw := fun xs : Fin k → PAM M ↦ max (fx xs) (fy xs) + 1
  have hw : PAFunN k fw := paFun_add (paFun_max hx hy) (paFun_const 1)
  exact paFun_fExA hw (paFun_fAndA (paFun_foSingMA hw hx) (paFun_fMemA hw hy))

theorem paFun_foPairInA {k : ℕ} {fr fa fb : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ foPairInA (fr xs) (fa xs) (fb xs)) := by
  let fq := fun xs : Fin k → PAM M ↦ max (fr xs) (max (fa xs) (fb xs)) + 1
  have hq : PAFunN k fq := paFun_add (paFun_max hr (paFun_max ha hb)) (paFun_const 1)
  exact paFun_fExA hq (paFun_fAndA (paFun_foKPairMA hq ha hb) (paFun_foMemSA hq hr))

theorem paFun_foIsBisimVA {k : ℕ} {fr fa fb fu fv : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (ha : PAFunN k fa) (hb : PAFunN k fb)
    (hu : PAFunN k fu) (hv : PAFunN k fv) :
    PAFunN k (fun xs ↦ foIsBisimVA (fr xs) (fa xs) (fb xs) (fu xs) (fv xs)) :=
  paFun_fAllA ha (paFun_fAllA hb (paFun_fImpA (paFun_foPairInA hr ha hb)
    (paFun_fAndA
      (paFun_fAllA hu (paFun_fImpA (paFun_foMemSA hu ha)
        (paFun_fExA hv (paFun_fAndA (paFun_foMemSA hv hb) (paFun_foPairInA hr hu hv)))))
      (paFun_fAllA hv (paFun_fImpA (paFun_foMemSA hv hb)
        (paFun_fExA hu (paFun_fAndA (paFun_foMemSA hu ha) (paFun_foPairInA hr hu hv))))))))

theorem paFun_foIsBisimA {k : ℕ} {fr : (Fin k → PAM M) → PAM M} (hr : PAFunN k fr) :
    PAFunN k (fun xs ↦ foIsBisimA (fr xs)) :=
  paFun_foIsBisimVA hr (paFun_add hr (paFun_const 1)) (paFun_add hr (paFun_const 2))
    (paFun_add hr (paFun_const 3)) (paFun_add hr (paFun_const 4))

theorem paFun_foBisimA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foBisimA (fx xs) (fy xs)) := by
  let fr := fun xs : Fin k → PAM M ↦ max (fx xs) (fy xs) + 1
  have hr : PAFunN k fr := paFun_add (paFun_max hx hy) (paFun_const 1)
  exact paFun_fExA hr (paFun_fAndA (paFun_foIsBisimA hr) (paFun_foPairInA hr hx hy))

theorem paFun_foMemQA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foMemQA (fx xs) (fy xs)) := by
  let fu := fun xs : Fin k → PAM M ↦ max (fx xs) (fy xs) + 1
  have hu : PAFunN k fu := paFun_add (paFun_max hx hy) (paFun_const 1)
  exact paFun_fExA hu (paFun_fAndA (paFun_foMemSA hu hy) (paFun_foBisimA hx hu))

/-- `FOInterpCode` for `(foBisimA, foMemQA)`. -/
noncomputable def foBisimInterp (M : Type) [PAStructure M] [PAModel M] : FOInterpCode M where
  EqF := foBisimA
  MemF := foMemQA
  paFun_eq := paFun_foBisimA (paFun_proj 0) (paFun_proj 1)
  paFun_mem := paFun_foMemQA (paFun_proj 0) (paFun_proj 1)

private theorem bOrA_bit_zero_right_pam {a : PAM M} (ha : a = 0 ∨ a = 1) : bOrA a 0 = a := by
  rcases ha with rfl | rfl <;> simp [bOrA, one_ne_zero_pam]

private theorem bEqA_bit_pam (a b : PAM M) : bEqA a b = 0 ∨ bEqA a b = 1 := by
  unfold bEqA; split_ifs <;> simp

private theorem bOrA_bit_pam {a b : PAM M} : bOrA a b = 0 ∨ bOrA a b = 1 := by
  unfold bOrA; split_ifs <;> simp

private theorem hasFreeA_eq_of_ne_zero_iff {v φ rhs : PAM M}
    (hr : rhs = 0 ∨ rhs = 1) (h : hasFreeA v φ ≠ 0 ↔ rhs ≠ 0) :
    hasFreeA v φ = rhs := by
  rcases hasFreeA_bit v φ with h0 | h1 <;> rcases hr with r0 | r1
  · rw [h0, r0]
  · exfalso; have := h.mpr (by rw [r1]; exact one_ne_zero_pam); exact this h0
  · exfalso; have := h.mp (by rw [h1]; exact one_ne_zero_pam); exact this r0
  · rw [h1, r1]

@[local simp] private theorem hasFreeA_neg (v φ : PAM M) : hasFreeA v (fNegA φ) = hasFreeA v φ := by
  simp only [fNegA, hasFreeA_imp, hasFreeA_bot]
  exact bOrA_bit_zero_right_pam (hasFreeA_bit v φ)

@[simp] theorem hasFreeA_or (v φ ψ : PAM M) :
    hasFreeA v (fOrA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  simp [fOrA]

@[simp] theorem hasFreeA_and (v φ ψ : PAM M) :
    hasFreeA v (fAndA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  simp [fAndA]

@[simp] theorem hasFreeA_iff (v φ ψ : PAM M) :
    hasFreeA v (fIffA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp [fIffA]
  tauto

@[simp] theorem hasFreeA_ex (v x φ : PAM M) :
    hasFreeA v (fExA x φ) = bAndA (bNotA (bEqA v x)) (hasFreeA v φ) := by
  simp [fExA]

@[simp] theorem hasFreeA_foEmptyA (v e : PAM M) : hasFreeA v (foEmptyA e) = bEqA v e := by
  have hne : e + 1 ≠ e := ne_of_gt (lt_succ_self_pam e)
  refine hasFreeA_eq_of_ne_zero_iff (bEqA_bit_pam v e) ?_
  simp only [foEmptyA, hasFreeA_all, hasFreeA_neg, hasFreeA_mem,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun he ↦ ⟨fun hc ↦ hne (hc.symm.trans he), Or.inr he⟩⟩

@[simp] theorem hasFreeA_foSubMA (v a b : PAM M) :
    hasFreeA v (foSubMA a b) = bOrA (bEqA v a) (bEqA v b) := by
  dsimp only [foSubMA]
  set z := max a b + 1
  have hza : z ≠ a := ne_of_gt (lt_of_le_of_lt (le_max_left a b) (lt_succ_self_pam _))
  have hzb : z ≠ b := ne_of_gt (lt_of_le_of_lt (le_max_right a b) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_all, hasFreeA_imp, hasFreeA_mem,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hz,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hz; exact Or.inl h; exact absurd h hz; exact Or.inr h]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hza hv.symm; exact hzb hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl)]

@[simp] theorem hasFreeA_foSingMA (v w x : PAM M) :
    hasFreeA v (foSingMA w x) = bOrA (bEqA v w) (bEqA v x) := by
  dsimp only [foSingMA]
  set z := max w x + 1
  have hzw : z ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left w x) (lt_succ_self_pam _))
  have hzx : z ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right w x) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_all, hasFreeA_iff, hasFreeA_mem, hasFreeA_eq,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hz,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hz; exact Or.inl h; exact absurd h hz; exact Or.inr h]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hzw hv.symm; exact hzx hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl)]

@[simp] theorem hasFreeA_foPairMA (v p x y : PAM M) :
    hasFreeA v (foPairMA p x y) = bOrA (bEqA v p) (bOrA (bEqA v x) (bEqA v y)) := by
  dsimp only [foPairMA]
  set z := max p (max x y) + 1
  have hzp : z ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hzy : z ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_all, hasFreeA_iff, hasFreeA_mem, hasFreeA_or, hasFreeA_eq,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hz, h⟩
    rcases h with (h | h) | ((h | h) | (h | h)) <;>
      first | exact absurd h hz | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hzp hv.symm; exact hzx hv.symm; exact hzy hv.symm]
    · rcases h with rfl | rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

@[simp] theorem hasFreeA_foKPairMA (v p x y : PAM M) :
    hasFreeA v (foKPairMA p x y) = bOrA (bEqA v p) (bOrA (bEqA v x) (bEqA v y)) := by
  dsimp only [foKPairMA]
  set a := max p (max x y) + 1
  set b := a + 1
  have hap : a ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hax : a ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hay : a ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hbp : b ≠ p :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hbx : b ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hby : b ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foSingMA, hasFreeA_foPairMA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨ha, hb, h⟩
    rcases h with (h | h) | ((h | (h | h)) | (h | (h | h))) <;>
      first
      | exact absurd h ha
      | exact absurd h hb
      | exact Or.inl h
      | exact Or.inr (Or.inl h)
      | exact Or.inr (Or.inr h)
  · intro h; refine ⟨?_, ?_, ?_⟩
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hap hv.symm; exact hax hv.symm; exact hay hv.symm]
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hbp hv.symm; exact hbx hv.symm; exact hby hv.symm]
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))

@[simp] theorem hasFreeA_foMemSA (v x y : PAM M) :
    hasFreeA v (foMemSA x y) = bOrA (bEqA v x) (bEqA v y) := by
  dsimp only [foMemSA]
  set w := max x y + 1
  have hwx : w ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
  have hwy : w ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foSingMA, hasFreeA_mem,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hw,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hw; exact Or.inl h; exact absurd h hw; exact Or.inr h]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hwx hv.symm; exact hwy hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl)]

@[simp] theorem hasFreeA_foPairInA (v r a b : PAM M) :
    hasFreeA v (foPairInA r a b) = bOrA (bEqA v r) (bOrA (bEqA v a) (bEqA v b)) := by
  dsimp only [foPairInA]
  set q := max r (max a b) + 1
  have hqr : q ≠ r := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hqa : q ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hqb : q ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foKPairMA, hasFreeA_foMemSA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hq, h⟩
    rcases h with (h | (h | h)) | (h | h) <;>
      first | exact absurd h hq | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hqr hv.symm; exact hqa hv.symm; exact hqb hv.symm]
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))

theorem hasFreeA_foIsBisimVA (v r a b c d : PAM M)
    (hra : r ≠ a) (hrb : r ≠ b) (hrc : r ≠ c) (hrd : r ≠ d) :
    hasFreeA v (foIsBisimVA r a b c d) = bEqA v r := by
  refine hasFreeA_eq_of_ne_zero_iff (bEqA_bit_pam v r) ?_
  simp only [foIsBisimVA, hasFreeA_all, hasFreeA_imp, hasFreeA_and, hasFreeA_ex,
    hasFreeA_foPairInA, hasFreeA_foMemSA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨ha, hb, h⟩
    rcases h with (h | (h | h)) | (⟨hc, h⟩ | ⟨hd, h⟩)
    · exact h
    · exact absurd h ha
    · exact absurd h hb
    · rcases h with (h | h) | ⟨hd, (h | h) | (h | (h | h))⟩ <;>
        first
        | exact absurd h hc
        | exact absurd h ha
        | exact absurd h hd
        | exact absurd h hb
        | exact h
    · rcases h with (h | h) | ⟨hc, (h | h) | (h | (h | h))⟩ <;>
        first
        | exact absurd h hd
        | exact absurd h hb
        | exact absurd h hc
        | exact absurd h ha
        | exact h
  · rintro rfl
    exact ⟨hra, hrb, Or.inl (Or.inl rfl)⟩

@[simp] theorem hasFreeA_foIsBisimA (v r : PAM M) :
    hasFreeA v (foIsBisimA r) = bEqA v r :=
  hasFreeA_foIsBisimVA v r (r + 1) (r + 2) (r + 3) (r + 4)
    (ne_of_lt (lt_succ_self_pam r))
    (ne_of_lt (lt_of_lt_of_le (lt_succ_self_pam r) ⟨1, by ring⟩))
    (ne_of_lt (lt_of_lt_of_le (lt_succ_self_pam r) ⟨2, by ring⟩))
    (ne_of_lt (lt_of_lt_of_le (lt_succ_self_pam r) ⟨3, by ring⟩))

@[simp] theorem hasFreeA_foBisimA (v x y : PAM M) :
    hasFreeA v (foBisimA x y) = bOrA (bEqA v x) (bEqA v y) := by
  dsimp only [foBisimA]
  set r := max x y + 1
  have hrx : r ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
  have hry : r ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foIsBisimA, hasFreeA_foPairInA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hr, h⟩; rcases h with h | (h | (h | h)) <;>
      first | exact absurd h hr | exact Or.inl h | exact Or.inr h
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hrx hv.symm; exact hry hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr
        (Or.inr (Or.inr rfl))]

@[simp] theorem hasFreeA_foMemQA (v x y : PAM M) :
    hasFreeA v (foMemQA x y) = bOrA (bEqA v x) (bEqA v y) := by
  dsimp only [foMemQA]
  set u := max x y + 1
  have hux : u ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
  have huy : u ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foMemSA, hasFreeA_foBisimA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hu,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hu; exact Or.inr h; exact Or.inl h; exact absurd h hu]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hux hv.symm; exact huy hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inl (Or.inr rfl)]

end BisimFormulas

end ConjectureMachines.Semantics.PA.Zf173
