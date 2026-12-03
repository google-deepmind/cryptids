/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertTmpl

/-!
# Internal Compiler `NDProvA CGB2AxA → CInconsistentA` (`InternalCGB2Hilbert`)

Mirrors `Cryptids.Semantics.Zf173.CGB2Core` §5 inside an arbitrary `PAM M` (on top of
`InternalCGB2HilbertBase` and `InternalCGB2HilbertTmpl`): the translation `toCGB2A` of internal
`FOFormula` codes into pure-`{M'}` `C_NEQ + G_B2` codes (`eq ↦ cEqMA`, `mem ↦ cMemA`), vacuous
quantification, bidirectional Leibniz substitution, universal instantiation, alpha-renaming, the
equality rules, the hull axiom schema `CGB2AxA` and its soundness, and the context compiler
`ndProvA_cgb2_to_cInconsistentA : NDProvA CGB2AxA 0 (fBotA M) → CInconsistentA (PAM M)`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ZfcIndependentTm.Sigma1

/-! ## 1. `toCGB2A`, `cFormDepthA`, and `CGB2AxA` -/

section CodeAndAxioms

variable {M : Type} [PAStructure M] [PAModel M]

private theorem pam_cast_0' : (0 : PAM M) = ((0 : ℕ) : PAM M) := by simp
private theorem pam_cast_1' : (1 : PAM M) = ((1 : ℕ) : PAM M) := by simp
private theorem pam_cast_2' : (2 : PAM M) = ((2 : ℕ) : PAM M) := by simp
private theorem pam_cast_3' : (3 : PAM M) = ((3 : ℕ) : PAM M) := by simp
private theorem pam_cast_4' : (4 : PAM M) = ((4 : ℕ) : PAM M) := by simp
private theorem pam_cast_5' : (5 : PAM M) = ((5 : ℕ) : PAM M) := by simp

private theorem pne_nat' {a b : ℕ} (h : a ≠ b) : ((a : ℕ) : PAM M) ≠ ((b : ℕ) : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem pne01' : (0 : PAM M) ≠ 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using pne_nat' (M := M) (by decide : 0 ≠ 1)
private theorem pne02' : (0 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 2)
private theorem pne03' : (0 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 3)
private theorem pne04' : (0 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 4)
private theorem pne05' : (0 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 5)
private theorem pne12' : (1 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 2)
private theorem pne13' : (1 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 3)
private theorem pne14' : (1 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 4)
private theorem pne15' : (1 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 5)
private theorem pne23' : (2 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 3)
private theorem pne24' : (2 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 4)
private theorem pne25' : (2 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 5)
private theorem pne34' : (3 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 3 ≠ 4)
private theorem pne35' : (3 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 3 ≠ 5)
private theorem pne45' : (4 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 4 ≠ 5)

private theorem fTag_absurd'' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem pam_1_le_3' : (1 : PAM M) ≤ 3 := by
  rw [pam_cast_1', pam_cast_3', natCast_le_iff]; decide

private theorem pam_2_le_3' : (2 : PAM M) ≤ 3 := by
  rw [pam_cast_2', pam_cast_3', natCast_le_iff]; decide

private theorem pam_le3_ne4' {t : PAM M} (h : t ≤ 3) (h4 : t = 4) : False := by
  rw [h4, pam_cast_4', pam_cast_3', natCast_le_iff] at h; omega

private theorem pam_le3_ne5' {t : PAM M} (h : t ≤ 3) (h5 : t = 5) : False := by
  rw [h5, pam_cast_5', pam_cast_3', natCast_le_iff] at h; omega

private theorem tag_cases_six'' {t : PAM M} (ht : t < 6) :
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
          · exact Or.inl (le_zero_iff_pam.mp (lt_add_one_iff_le.mp
              (by simpa only [zero_add] using hlt1)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ### Canonical pure-membership equality and diagonal-safe membership (`CGB2Core` §5) -/

/-- `cEqMA x y := cEqMuA (max x y + 1) x y` (matches `CGB2Core.cEqM`). -/
noncomputable def cEqMA (x y : PAM M) : PAM M := cEqMuA (max x y + 1) x y

/-- `cMemA a b := cMemWA (max a b + 1) (max a b + 2) a b` (matches `CGB2Core.cMem`). -/
noncomputable def cMemA (a b : PAM M) : PAM M := cMemWA (max a b + 1) (max a b + 2) a b

theorem paFun_cEqMA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ cEqMA (fx xs) (fy xs)) :=
  paFun_cEqMuA (paFun_add (paFun_max hx hy) (paFun_const 1)) hx hy

theorem paFun_cMemA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cMemA (fa xs) (fb xs)) :=
  paFun_cMemWA (paFun_add (paFun_max ha hb) (paFun_const 1))
    (paFun_add (paFun_max ha hb) (paFun_const 2)) ha hb

/-! ### `toCGB2A` via `TreeRecSpec` -/

def toCGB2Step (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = cFA (PAM M)) ∨
  (fTagA c = 1 ∧ res = cEqMA (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 2 ∧ res = cMemA (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 3 ∧ res = cFA (PAM M)) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧
    res = cIA (PAM M) r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = cQA (PAM M) (fArg1A c) r₁)

theorem toCGB2Step_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : toCGB2Step L₁ c arg res) : toCGB2Step L₂ c arg res := by
  rcases h with h0 | h1 | h2 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁,
      hm _ _ _ hlt.2 hr₂, rfl⟩))))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩))))

theorem toCGB2Step_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : toCGB2Step L₁ c arg r₁) (h2 : toCGB2Step L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ |
      ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | (exfalso; have heq := ht1.symm.trans ht2;
     first
     | exact pne01' heq | exact pne01' heq.symm | exact pne02' heq | exact pne02' heq.symm
     | exact pne03' heq | exact pne03' heq.symm | exact pne04' heq | exact pne04' heq.symm
     | exact pne05' heq | exact pne05' heq.symm | exact pne12' heq | exact pne12' heq.symm
     | exact pne13' heq | exact pne13' heq.symm | exact pne14' heq | exact pne14' heq.symm
     | exact pne15' heq | exact pne15' heq.symm | exact pne23' heq | exact pne23' heq.symm
     | exact pne24' heq | exact pne24' heq.symm | exact pne25' heq | exact pne25' heq.symm
     | exact pne34' heq | exact pne34' heq.symm | exact pne35' heq | exact pne35' heq.symm
     | exact pne45' heq | exact pne45' heq.symm)
  | rfl
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂])
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.2 ha₁ hb₁])

noncomputable def toCGB2Spec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := toCGB2Step
  mono := toCGB2Step_mono
  det := toCGB2Step_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hcF := paFun_cFA (M := M) 3
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr hcF)
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1)) (paDef_eq hfr (paFun_cEqMA ha1 ha2))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2)) (paDef_eq hfr (paFun_cMemA ha1 ha2))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3)) (paDef_eq hfr hcF)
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
            (paFun_cIA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_cQA (paFun_weaken ha1) (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases tag_cases_six'' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toCGB2Step) toCGB2Step_mono c arg (cFA (PAM M)) (Or.inl ⟨ht,
          rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toCGB2Step) toCGB2Step_mono c arg
          (cEqMA (fArg1A c) (fArg2A c)) (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toCGB2Step) toCGB2Step_mono c arg
          (cMemA (fArg1A c) (fArg2A c)) (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toCGB2Step) toCGB2Step_mono c arg (cFA (PAM M))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := toCGB2Step) toCGB2Step_mono ht1 hl1 ht2 hl2 c arg
          (cIA (PAM M) r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := toCGB2Step) toCGB2Step_mono ht1 hl1 c arg (cQA (PAM M)
          (fArg1A c) r1)
          hlt.2 (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Translate an internal `FOFormula` code into a pure-`{M'}` code
(`cIA`/`cQA`/`cEqMA`/`cMemA`/`cFA`). -/
noncomputable def toCGB2A (φ : PAM M) : PAM M :=
  (toCGB2Spec M).eval φ 0

theorem paFun_toCGB2A {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ toCGB2A (fφ xs)) :=
  (toCGB2Spec M).paFun_app hφ (paFun_const 0)

@[simp] theorem toCGB2A_of_fTag_zero {φ : PAM M} (hz : fTagA φ = 0) :
    toCGB2A φ = cFA (PAM M) := by
  have h := (toCGB2Spec M).spec φ 0
  unfold toCGB2A
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd'' 0 1 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd'' 0 2 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem toCGB2A_bot : toCGB2A (fBotA M) = cFA (PAM M) :=
  toCGB2A_of_fTag_zero fTagA_zero

@[simp] theorem toCGB2A_eq (x y : PAM M) : toCGB2A (fEqA x y) = cEqMA x y := by
  have h := (toCGB2Spec M).spec (fEqA x y) 0
  unfold toCGB2A
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd'' 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · rw [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd'' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem toCGB2A_mem (x y : PAM M) : toCGB2A (fMemA x y) = cMemA x y := by
  have h := (toCGB2Spec M).spec (fMemA x y) 0
  unfold toCGB2A
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd'' 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · exact False.elim (fTag_absurd'' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_one] using ht))
  · rw [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd'' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem toCGB2A_pred (i xs : PAM M) : toCGB2A (fPredA i xs) = cFA (PAM M) := by
  have h := (toCGB2Spec M).spec (fPredA i xs) 0
  unfold toCGB2A
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd'' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd'' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd'' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact hr
  · exact False.elim (fTag_absurd'' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem toCGB2A_imp (φ ψ : PAM M) :
    toCGB2A (fImpA φ ψ) = cIA (PAM M) (toCGB2A φ) (toCGB2A ψ) := by
  have h := (toCGB2Spec M).spec (fImpA φ ψ) 0
  unfold toCGB2A
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht,
    _⟩
  · exact False.elim (fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd'' 4 1 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd'' 4 2 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd'' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem toCGB2A_all (x φ : PAM M) :
    toCGB2A (fAllA x φ) = cQA (PAM M) x (toCGB2A φ) := by
  have h := (toCGB2Spec M).spec (fAllA x φ) 0
  unfold toCGB2A
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd'' 5 1 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd'' 5 2 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd'' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

@[simp] theorem toCGB2A_neg (φ : PAM M) :
    toCGB2A (fNegA φ) = cIA (PAM M) (toCGB2A φ) (cFA (PAM M)) := by
  simp [fNegA]

@[simp] theorem toCGB2A_and (φ ψ : PAM M) :
    toCGB2A (fAndA φ ψ) = cAndA (toCGB2A φ) (toCGB2A ψ) := by
  simp [fAndA, cAndA]

@[simp] theorem toCGB2A_ex (x φ : PAM M) :
    toCGB2A (fExA x φ) =
      cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) (toCGB2A φ) (cFA (PAM M)))) (cFA (PAM M)) := by
  simp [fExA]

/-! ### Internal Formula Depth (`cFormDepthA`) -/

def cFormDepthStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c ≤ 3 ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = max r₁ r₂ + 1) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = r₁ + 1)

theorem cFormDepthStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : cFormDepthStep L₁ c arg res) : cFormDepthStep L₂ c arg res := by
  rcases h with h0 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)

theorem cFormDepthStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : cFormDepthStep L₁ c arg r₁) (h2 : cFormDepthStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | exact False.elim (pam_le3_ne4' ht1 ht2)
  | exact False.elim (pam_le3_ne5' ht1 ht2)
  | exact False.elim (pam_le3_ne4' ht2 ht1)
  | exact False.elim (pam_le3_ne5' ht2 ht1)
  | (exfalso; have heq := ht1.symm.trans ht2;
     try rw [pam_cast_4'] at heq; try rw [pam_cast_5'] at heq;
     exact absurd (natCast_inj_pam.mp heq) (by decide))
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂])
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.2 ha₁ hb₁])

noncomputable def cFormDepthSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := cFormDepthStep
  mono := cFormDepthStep_mono
  det := cFormDepthStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_le htag (paFun_const 3)) (paDef_eq hfr (paFun_const 0))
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
            (paFun_add (paFun_max (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4)))
              (paFun_const 1)))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_add (paFun_proj (Fin.last 3)) (paFun_const 1)))))
    exact paDef_or hd0 (paDef_or hd4 hd5)
  step_ex c arg ih := by
    rcases tag_cases_six'' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cFormDepthStep) cFormDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact zero_le_pam 3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cFormDepthStep) cFormDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact pam_1_le_3', rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cFormDepthStep) cFormDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact pam_2_le_3', rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cFormDepthStep) cFormDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht], rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd'' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := cFormDepthStep) cFormDepthStep_mono ht1 hl1 ht2 hl2 c arg
          (max r1 r2 + 1) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd'' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := cFormDepthStep) cFormDepthStep_mono ht1 hl1 c arg (r1 + 1)
          hlt.2 (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

noncomputable def cFormDepthA (φ : PAM M) : PAM M :=
  (cFormDepthSpec M).eval φ 0

theorem paFun_cFormDepthA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ cFormDepthA (fφ xs)) :=
  (cFormDepthSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem cFormDepthA_of_fTag_le_three {φ : PAM M} (hle : fTagA φ ≤ 3) :
    cFormDepthA φ = 0 := by
  have h := (cFormDepthSpec M).spec φ 0
  unfold cFormDepthA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (pam_le3_ne4' hle ht)
  · exact False.elim (pam_le3_ne5' hle ht)

@[simp] theorem cFormDepthA_imp (φ ψ : PAM M) :
    cFormDepthA (fImpA φ ψ) = max (cFormDepthA φ) (cFormDepthA ψ) + 1 := by
  have h := (cFormDepthSpec M).spec (fImpA φ ψ) 0
  unfold cFormDepthA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (pam_le3_ne4' ht (fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd'' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem cFormDepthA_all (x φ : PAM M) :
    cFormDepthA (fAllA x φ) = cFormDepthA φ + 1 := by
  have h := (cFormDepthSpec M).spec (fAllA x φ) 0
  unfold cFormDepthA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (pam_le3_ne5' ht (fTagA_all x φ))
  · exact False.elim (fTag_absurd'' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [hr, hr1]

theorem cFormDepthA_substA (x y φ : PAM M) : cFormDepthA (substA x y φ) = cFormDepthA φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    cFormDepthA (substA x₀ y₀ φ₀) = cFormDepthA φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        cFormDepthA (substA (xs 1) (xs 2) (xs 0)) = cFormDepthA (xs 0)) :=
      paDef_eq (paFun_cFormDepthA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
        (paFun_cFormDepthA (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ ↦ ?_) φ x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, cFormDepthA_of_fTag_le_three (by simp [pam_1_le_3']),
      cFormDepthA_of_fTag_le_three (by simp [pam_1_le_3'])]
  · rw [h, substA_mem, cFormDepthA_of_fTag_le_three (by simp [pam_2_le_3']),
      cFormDepthA_of_fTag_le_three (by simp [pam_2_le_3'])]
  · rw [h, substA_pred, cFormDepthA_of_fTag_le_three (by simp),
      cFormDepthA_of_fTag_le_three (by simp)]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, cFormDepthA_imp]
    conv_rhs => rw [h, cFormDepthA_imp]
    rw [ih _ hlt₁ x₀ y₀, ih _ hlt₂ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, cFormDepthA_all]
    split_ifs
    · rw [cFormDepthA_all]
    · rw [cFormDepthA_all, ih _ hlt₂ x₀ y₀]

/-! ### Internal `CGB2AxA` and `paDef_cgb2AxA` -/

noncomputable def foHullBA (φ c d : PAM M) : PAM M :=
  fAllA d (fImpA φ (fNegA (fAllA d (fImpA φ (fNegA (fMemA d c))))))

noncomputable def foSubA (c d h : PAM M) : PAM M :=
  fAllA c (fImpA (fMemA c h) (fMemA c d))

noncomputable def foHullSA (φ c d h : PAM M) : PAM M :=
  fAllA h (fImpA (foSubA c d h) (foHullBA φ c d))

noncomputable def foHullPA (φ c d h : PAM M) : PAM M :=
  fAllA d (fImpA (fAllA h (fImpA (foHullSA φ c d h) (fNegA φ))) (fNegA (fMemA d c)))

theorem paFun_foHullBA {k : ℕ} {fφ fc fd : (Fin k → PAM M) → PAM M}
    (hφ : PAFunN k fφ) (hc : PAFunN k fc) (hd : PAFunN k fd) :
    PAFunN k (fun xs ↦ foHullBA (fφ xs) (fc xs) (fd xs)) :=
  paFun_fAllA hd (paFun_fImpA hφ (paFun_fNegA
    (paFun_fAllA hd (paFun_fImpA hφ (paFun_fNegA (paFun_fMemA hd hc))))))

theorem paFun_foSubA {k : ℕ} {fc fd fh : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ foSubA (fc xs) (fd xs) (fh xs)) :=
  paFun_fAllA hc (paFun_fImpA (paFun_fMemA hc hh) (paFun_fMemA hc hd))

theorem paFun_foHullSA {k : ℕ} {fφ fc fd fh : (Fin k → PAM M) → PAM M}
    (hφ : PAFunN k fφ) (hc : PAFunN k fc) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ foHullSA (fφ xs) (fc xs) (fd xs) (fh xs)) :=
  paFun_fAllA hh (paFun_fImpA (paFun_foSubA hc hd hh) (paFun_foHullBA hφ hc hd))

theorem paFun_foHullPA {k : ℕ} {fφ fc fd fh : (Fin k → PAM M) → PAM M}
    (hφ : PAFunN k fφ) (hc : PAFunN k fc) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ foHullPA (fφ xs) (fc xs) (fd xs) (fh xs)) :=
  paFun_fAllA hd (paFun_fImpA (paFun_fAllA hh (paFun_fImpA (paFun_foHullSA hφ hc hd hh)
    (paFun_fNegA hφ)))
    (paFun_fNegA (paFun_fMemA hd hc)))

/-- Internal `FOFormula`-level hull axiom predicate (matching `CGB2Core.CGB2Ax`: `hullRaw` only). -/
def CGB2AxA (ψ : PAM M) : Prop :=
  ∃ φ d h : PAM M, toCGB2A φ ≠ d ∧ toCGB2A φ ≠ h ∧
    ψ = fExA (toCGB2A φ) (fAndA (foHullPA φ (toCGB2A φ) d h) (foHullBA φ (toCGB2A φ) d))

theorem paDef_cgb2AxA : PADef1 (fun ψ : PAM M ↦ CGB2AxA ψ) := by
  have pψ := paFun_proj (M := M) (0 : Fin 4)
  have pφ := paFun_proj (M := M) (Fin.last 1).castSucc.castSucc
  have pd := paFun_proj (M := M) (Fin.last 2).castSucc
  have ph := paFun_proj (M := M) (Fin.last 3)
  have ha := paFun_toCGB2A pφ
  have hbdy : PADefN 4 (fun zs : Fin 4 → PAM M ↦
      toCGB2A (zs (Fin.last 1).castSucc.castSucc) ≠ zs (Fin.last 2).castSucc ∧
      toCGB2A (zs (Fin.last 1).castSucc.castSucc) ≠ zs (Fin.last 3) ∧
      zs 0 = fExA (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
        (fAndA (foHullPA (zs (Fin.last 1).castSucc.castSucc)
          (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
                  (zs (Fin.last 2).castSucc) (zs (Fin.last 3)))
               (foHullBA (zs (Fin.last 1).castSucc.castSucc)
                 (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
                  (zs (Fin.last 2).castSucc)))) :=
    paDef_and (paDef_not (paDef_eq ha pd)) (paDef_and (paDef_not (paDef_eq ha ph))
      (paDef_eq pψ (paFun_fExA ha (paFun_fAndA (paFun_foHullPA pφ ha pd ph)
        (paFun_foHullBA pφ ha pd)))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl

private theorem h3_lt_add_nat (m : PAM M) {j k : ℕ} (h : j < k) :
    m + (j : PAM M) < m + (k : PAM M) :=
  add_lt_add_left_pam (natCast_lt_iff.mpr h) m

private theorem h3_ne_add1 {t m : PAM M} (h : t ≤ m) : m + 1 ≠ t :=
  (ne_of_lt (lt_of_le_of_lt h (lt_succ_self_pam m))).symm

private theorem h3_ne_add2 {t m : PAM M} (h : t ≤ m) : m + 2 ≠ t := by
  have h2 : m < m + 2 := by simpa using h3_lt_add_nat m (j := 0) (k := 2) (by decide)
  exact (ne_of_lt (lt_of_le_of_lt h h2)).symm

private theorem h3_add1_ne_add2 (m : PAM M) : m + 1 ≠ m + 2 :=
  ne_of_lt (by simpa using h3_lt_add_nat m (j := 1) (k := 2) (by decide))

private theorem h3_add1_ne_self (m : PAM M) : m + 1 ≠ m := (ne_of_lt (lt_succ_self_pam m)).symm

/-- `p ∈ q` as `cMtA p q` versus the canonical `cMemA p q`. -/
private theorem h3_mt_mem (p q : PAM M) (hpq : p ≠ q) :
    CProofA (PAM M) (cIA (PAM M) (cMtA p q) (cMemA p q)) ∧
    CProofA (PAM M) (cIA (PAM M) (cMemA p q) (cMtA p q)) := by
  let m := max p q
  have hp : p ≤ m := le_max_left _ _
  have hq : q ≤ m := le_max_right _ _
  have hS : m + 1 ≠ m + 1 + 1 := (h3_add1_ne_self (m + 1)).symm
  have hSp : m + 1 ≠ p := h3_ne_add1 hp
  have hSq : m + 1 ≠ q := h3_ne_add1 hq
  have hUp : m + 1 + 1 ≠ p := h3_ne_add1 (le_trans hp (le_of_lt (lt_succ_self_pam m)))
  have hUq : m + 1 + 1 ≠ q := h3_ne_add1 (le_trans hq (le_of_lt (lt_succ_self_pam m)))
  have hmw : CProofA (PAM M) (cIA (PAM M) (cMemWA (m + 1) (m + 1 + 1) p q) (cMemA p q)) :=
    tA_memW_rename (m + 1) (m + 1 + 1) (m + 1) (m + 2) p q hS (h3_add1_ne_add2 m) hSp hSq hUp hUq
      hSp hSq (h3_ne_add2 hp) (h3_ne_add2 hq)
  have hwm : CProofA (PAM M) (cIA (PAM M) (cMemA p q) (cMemWA (m + 1) (m + 1 + 1) p q)) :=
    tA_memW_rename (m + 1) (m + 2) (m + 1) (m + 1 + 1) p q (h3_add1_ne_add2 m) hS hSp hSq
      (h3_ne_add2 hp) (h3_ne_add2 hq) hSp hSq hUp hUq
  exact ⟨cProof_cComp (tA_mt_to_memW (m + 1) (m + 1 + 1) p q hpq hS hSp hSq hUp hUq) hmw,
    cProof_cComp hwm (tA_memW_to_mt (m + 1) (m + 1 + 1) p q hpq hS hSp hSq hUp hUq)⟩

theorem cgb2AxA_sound {ψ : PAM M} (hψ : CGB2AxA ψ) : CProofA (PAM M) (toCGB2A ψ) := by
  rcases hψ with ⟨φ, d, h, had, hah, rfl⟩
  simp only [toCGB2A_ex, toCGB2A_and, foHullPA, foHullSA, foSubA, foHullBA, toCGB2A_all,
    toCGB2A_imp, toCGB2A_neg, toCGB2A_mem]
  generalize toCGB2A φ = a at had hah ⊢
  have hda : d ≠ a := Ne.symm had
  let F := cFA (PAM M)
  let Bc := cQA (PAM M) d (cIA (PAM M) a (cIA (PAM M)
    (cQA (PAM M) d (cIA (PAM M) a (cIA (PAM M) (cMemA d a) F))) F))
  let Subc := cQA (PAM M) a (cIA (PAM M) (cMemA a h) (cMemA a d))
  let Sc := cQA (PAM M) h (cIA (PAM M) Subc Bc)
  let Pc := cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) h (cIA (PAM M) Sc (cIA (PAM M) a F)))
    (cIA (PAM M) (cMemA d a) F))
  have hB : CProofA (PAM M) (cIA (PAM M) (tBA a a d) Bc) := by
    refine cProof_cRM d _ _ (cProof_cImpCongr (cProof_cId a) (cProof_cNegCongr ?_))
    exact cProof_cRM d _ _ (cProof_cImpCongr (cProof_cId a) (cProof_cNegCongr
      (h3_mt_mem d a hda).1))
  have hSub : CProofA (PAM M) (cIA (PAM M) Subc (tSubA a d h)) :=
    cProof_cRM a _ _ (cProof_cImpCongr (h3_mt_mem a h hah).1 (h3_mt_mem a d had).2)
  have hS : CProofA (PAM M) (cIA (PAM M) (tSA a a d h) Sc) :=
    cProof_cRM h _ _ (cProof_cImpCongr hSub hB)
  have hP : CProofA (PAM M) (cIA (PAM M) (tPA a a d h) Pc) :=
    cProof_cRM d _ _ (cProof_cImpCongr (cProof_cRM h _ _ (cProof_cImpCongr hS (cProof_cId _)))
      (cProof_cNegCongr (h3_mt_mem d a hda).2))
  have hcore : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) a (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) Pc (cIA (PAM M) Bc F)) F) F)) (tCoreA a a d h)) := by
    refine cProof_cRM a _ _ (cProof_cComp (cProof_cDne _) ?_)
    exact cProof_cImpCongr hP (cProof_cNegCongr hB)
  exact cProof_mp (cProof_cNegCongr hcore) (tA_GB2 a d h had hah)

end CodeAndAxioms

/-! ## 3. Vacuous Quantification, Leibniz, `allE`, and Alpha-Renaming for `toCGB2A` -/

section Quantifiers

variable {M : Type} [PAStructure M] [PAModel M]

private theorem q_ne_add1 {t m : PAM M} (h : t ≤ m) : m + 1 ≠ t :=
  (ne_of_lt (lt_of_le_of_lt h (lt_succ_self_pam m))).symm

private theorem q_ne_add2 {t m : PAM M} (h : t ≤ m) : m + 2 ≠ t := by
  have h2 : m < m + 2 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff (M := M).mpr (by decide : 0 < 2)) m
  exact (ne_of_lt (lt_of_le_of_lt h h2)).symm

private theorem q_add1_ne_add2 (m : PAM M) : m + 1 ≠ m + 2 :=
  ne_of_lt (by simpa using add_lt_add_left_pam (natCast_lt_iff (M := M).mpr (by decide : 1 < 2)) m)

private theorem q_le_succ (m : PAM M) : m ≤ m + 1 := le_of_lt (lt_succ_self_pam m)

/-! ### Renaming the canonical bound variables -/

theorem tA_eqM_to_u (x y U : PAM M) (hUx : U ≠ x) (hUy : U ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMA x y) (cEqMuA U x y)) :=
  tA_eqm_rename (max x y +
    1) U x y (q_ne_add1 (le_max_left _ _)) (q_ne_add1 (le_max_right _ _)) hUx hUy

theorem tA_u_to_eqM (x y U : PAM M) (hUx : U ≠ x) (hUy : U ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA U x y) (cEqMA x y)) :=
  tA_eqm_rename U (max x y +
    1) x y hUx hUy (q_ne_add1 (le_max_left _ _)) (q_ne_add1 (le_max_right _ _))

theorem tA_mem_to_W (a b W U : PAM M) (hWU : W ≠ U) (hWa : W ≠ a) (hWb : W ≠ b) (hUa : U ≠ a)
    (hUb : U ≠ b) : CProofA (PAM M) (cIA (PAM M) (cMemA a b) (cMemWA W U a b)) :=
  tA_memW_rename _ _ W U a b (q_add1_ne_add2 _) hWU (q_ne_add1 (le_max_left _ _))
    (q_ne_add1 (le_max_right _ _)) (q_ne_add2 (le_max_left _ _)) (q_ne_add2 (le_max_right _ _))
    hWa hWb hUa hUb

theorem tA_W_to_mem (a b W U : PAM M) (hWU : W ≠ U) (hWa : W ≠ a) (hWb : W ≠ b) (hUa : U ≠ a)
    (hUb : U ≠ b) : CProofA (PAM M) (cIA (PAM M) (cMemWA W U a b) (cMemA a b)) :=
  tA_memW_rename W U _ _ a b hWU (q_add1_ne_add2 _) hWa hWb hUa hUb (q_ne_add1 (le_max_left _ _))
    (q_ne_add1 (le_max_right _ _)) (q_ne_add2 (le_max_left _ _)) (q_ne_add2 (le_max_right _ _))

/-! ### Pure-`{M'}` translation -/

theorem cPureMemA_toCGB2A (φ : PAM M) : cPureMemA (toCGB2A φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ cPureMemA (toCGB2A φ₀) = 1) :=
    paDef_eq (paFun_cPureMemA (paFun_toCGB2A (paFun_proj 0))) (paFun_const 1)
  refine strong_ind1 hdef (fun c ih ↦ ?_) φ
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [toCGB2A_of_fTag_zero hz]; exact cPureMemA_cFA
  · rw [h, toCGB2A_eq]; exact cPureMemA_cEqMuA _ _ _
  · rw [h, toCGB2A_mem]; exact cPureMemA_cMemWA _ _ _ _
  · rw [h, toCGB2A_pred]; exact cPureMemA_cFA
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, toCGB2A_imp]
    exact (cPureMemA_cIA _ _).mpr ⟨ih _ hlt₁, ih _ hlt₂⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, toCGB2A_all, cPureMemA_cQA]
    exact ih _ hlt₂

/-! ### Layer A: Vacuous Quantification for `usesVarA v φ = 0` -/

theorem cProof_vacQuant_usesVar (v φ : PAM M) (hv : usesVarA v φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (toCGB2A φ) (cQA (PAM M) v (toCGB2A φ))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, usesVarA v₀ φ₀ = 0 →
      CProofA (PAM M) (cIA (PAM M) (toCGB2A φ₀) (cQA (PAM M) v₀ (toCGB2A φ₀)))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        usesVarA (xs 1) (xs 0) = 0 →
        CProofA (PAM M) (cIA (PAM M) (toCGB2A (xs 0)) (cQA (PAM M) (xs 1) (toCGB2A (xs 0))))) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_cProofA (paFun_cIA (paFun_toCGB2A (paFun_proj 0))
          (paFun_cQA (paFun_proj 1) (paFun_toCGB2A (paFun_proj 0)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ hvu ↦ ?_) φ v hv
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [toCGB2A_of_fTag_zero hz]; exact cProof_cExFalso _
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hvu
    rw [h, toCGB2A_eq]
    let a := fArg1A c
    let b := fArg2A c
    let m := max (max a b) v₀
    have ham : a ≤ m := le_trans (le_max_left a b) (le_max_left _ _)
    have hbm : b ≤ m := le_trans (le_max_right a b) (le_max_left _ _)
    have hvm : v₀ ≤ m := le_max_right _ _
    have h1 := tA_eqM_to_u a b (m + 1) (q_ne_add1 ham) (q_ne_add1 hbm)
    have h2 := cProof_cVacQuant v₀ (cEqMuA (m + 1) a b) (cPureMemA_cEqMuA _ a b)
      (cUsesVarA_cEqMuA_false (q_ne_add1 hvm).symm hvu.1 hvu.2)
    exact cProof_cComp h1 (cProof_cComp h2 (cProof_cRM v₀ _ _
      (tA_u_to_eqM a b (m + 1) (q_ne_add1 ham) (q_ne_add1 hbm))))
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hvu
    rw [h, toCGB2A_mem]
    let a := fArg1A c
    let b := fArg2A c
    let m := max (max a b) v₀
    have ham : a ≤ m := le_trans (le_max_left a b) (le_max_left _ _)
    have hbm : b ≤ m := le_trans (le_max_right a b) (le_max_left _ _)
    have hvm : v₀ ≤ m := le_max_right _ _
    have hSU : m + 1 ≠ m + 1 + 1 := (q_ne_add1 le_rfl).symm
    have hUa : m + 1 + 1 ≠ a := q_ne_add1 (le_trans ham (q_le_succ m))
    have hUb : m + 1 + 1 ≠ b := q_ne_add1 (le_trans hbm (q_le_succ m))
    have h1 := tA_mem_to_W a b (m + 1) (m + 1 + 1) hSU (q_ne_add1 ham) (q_ne_add1 hbm) hUa hUb
    have h2 := cProof_cVacQuant v₀ (cMemWA (m + 1) (m + 1 + 1) a b) (cPureMemA_cMemWA _ _ a b)
      (cUsesVarA_cMemWA_false (q_ne_add1 hvm).symm (q_ne_add1 (le_trans hvm (q_le_succ m))).symm
        hvu.1 hvu.2)
    exact cProof_cComp h1 (cProof_cComp h2 (cProof_cRM v₀ _ _
      (tA_W_to_mem a b (m + 1) (m + 1 + 1) hSU (q_ne_add1 ham) (q_ne_add1 hbm) hUa hUb)))
  · rw [h, toCGB2A_pred]; exact cProof_cExFalso _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at hvu
    rw [h, toCGB2A_imp]
    exact cProof_cImp_vacQuant v₀ _ _ (ih _ hlt₁ v₀ hvu.1) (ih _ hlt₂ v₀ hvu.2)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hvu
    rw [h, toCGB2A_all]
    exact cProof_cComp (cProof_cRM (fArg1A c) _ _ (ih _ hlt₂ v₀ hvu.2))
      (cProof_axA5' v₀ (fArg1A c) (toCGB2A (fArg2A c)))

theorem cProof_vacQuant_neg_form (v φ : PAM M) (hv : usesVarA v φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (toCGB2A φ) (cFA (PAM M)))
      (cQA (PAM M) v (cIA (PAM M) (toCGB2A φ) (cFA (PAM M))))) :=
  cProof_cImp_vacQuant v (toCGB2A φ) (cFA (PAM M)) (cProof_vacQuant_usesVar v φ hv)
    (cProof_cExFalso (cQA (PAM M) v (cFA (PAM M))))

/-! ### Layer B: Bidirectional Leibniz substitution through `cEqMuA u y x` -/

theorem cProof_cImp_leibniz {e a₁ a₂ b₁ b₂ : PAM M}
    (ha1 : CProofA (PAM M) (cIA (PAM M) e (cIA (PAM M) a₁ a₂)))
    (ha2 : CProofA (PAM M) (cIA (PAM M) e (cIA (PAM M) a₂ a₁)))
    (hb1 : CProofA (PAM M) (cIA (PAM M) e (cIA (PAM M) b₁ b₂)))
    (hb2 : CProofA (PAM M) (cIA (PAM M) e (cIA (PAM M) b₂ b₁))) :
    CProofA (PAM M) (cIA (PAM M) e (cIA (PAM M) (cIA (PAM M) a₁ b₁) (cIA (PAM M) a₂ b₂))) ∧
    CProofA (PAM M) (cIA (PAM M) e (cIA (PAM M) (cIA (PAM M) a₂ b₂) (cIA (PAM M) a₁ b₁))) := by
  constructor
  · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    have ha : CProofLP [a₂, cIA (PAM M) a₁ b₁, e] a₁ :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof ha2)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (cProofLP_head _ _)
    have hb : CProofLP [a₂, cIA (PAM M) a₁ b₁, e] b₁ :=
      cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) ha
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hb1)
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hb
  · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    have ha : CProofLP [a₁, cIA (PAM M) a₂ b₂, e] a₂ :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof ha1)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (cProofLP_head _ _)
    have hb : CProofLP [a₁, cIA (PAM M) a₂ b₂, e] b₂ :=
      cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) ha
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hb2)
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hb

private theorem q_eq_hyp (x y u U a : PAM M) (hux : u ≠ x) (huy : u ≠ y) (hUx : U ≠ x) (hUy : U ≠ y)
    (_hUa : U ≠ a) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cEqMuA U a (if a = x then y else a))) ∧
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cEqMuA U (if a = x then y else a) a)) := by
  by_cases hax : a = x
  · subst hax
    rw [ite_eq_left rfl]
    exact ⟨cProof_cComp (tA_eqm_symm u y a) (tA_eqm_rename u U a y hux huy hUx hUy),
      tA_eqm_rename u U y a huy hux hUy hUx⟩
  · rw [ite_eq_right hax]
    exact ⟨cProof_mp (cProof_cK _ _) (tA_eqm_refl U a), cProof_mp (cProof_cK _ _) (tA_eqm_refl U a)⟩

private theorem q_ite_ne_of {a x y U : PAM M} (hUa : U ≠ a) (hUy : U ≠ y) :
    U ≠ (if a = x then y else a) := by
  split_ifs
  · exact hUy
  · exact hUa

theorem cProof_mem_leibniz (x y u a b : PAM M) (hux : u ≠ x) (huy : u ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cIA (PAM M) (cMemA a b)
      (cMemA (if a = x then y else a) (if b = x then y else b)))) ∧
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cIA (PAM M)
      (cMemA (if a = x then y else a) (if b = x then y else b)) (cMemA a b))) := by
  let a' := if a = x then y else a
  let b' := if b = x then y else b
  let m := max (max (max a b) (max x y)) u
  have ham : a ≤ m := le_trans (le_trans (le_max_left a b) (le_max_left _ _)) (le_max_left _ _)
  have hbm : b ≤ m := le_trans (le_trans (le_max_right a b) (le_max_left _ _)) (le_max_left _ _)
  have hxm : x ≤ m := le_trans (le_trans (le_max_left x y) (le_max_right _ _)) (le_max_left _ _)
  have hym : y ≤ m := le_trans (le_trans (le_max_right x y) (le_max_right _ _)) (le_max_left _ _)
  have hum : u ≤ m := le_max_right _ _
  let W := m + 1
  let U := m + 1 + 1
  have hWU : W ≠ U := (q_ne_add1 le_rfl).symm
  have hWa : W ≠ a := q_ne_add1 ham
  have hWb : W ≠ b := q_ne_add1 hbm
  have hWx : W ≠ x := q_ne_add1 hxm
  have hWy : W ≠ y := q_ne_add1 hym
  have hUa : U ≠ a := q_ne_add1 (le_trans ham (q_le_succ m))
  have hUb : U ≠ b := q_ne_add1 (le_trans hbm (q_le_succ m))
  have hUx : U ≠ x := q_ne_add1 (le_trans hxm (q_le_succ m))
  have hUy : U ≠ y := q_ne_add1 (le_trans hym (q_le_succ m))
  have hWa' : W ≠ a' := q_ite_ne_of hWa hWy
  have hWb' : W ≠ b' := q_ite_ne_of hWb hWy
  have hUa' : U ≠ a' := q_ite_ne_of hUa hUy
  have hUb' : U ≠ b' := q_ite_ne_of hUb hUy
  rcases q_eq_hyp x y u U a hux huy hUx hUy hUa with ⟨ea1, ea2⟩
  rcases q_eq_hyp x y u U b hux huy hUx hUy hUb with ⟨eb1, eb2⟩
  have r1 := tA_mem_to_W a b W U hWU hWa hWb hUa hUb
  have r2 := tA_W_to_mem a' b' W U hWU hWa' hWb' hUa' hUb'
  have r3 := tA_mem_to_W a' b' W U hWU hWa' hWb' hUa' hUb'
  have r4 := tA_W_to_mem a b W U hWU hWa hWb hUa hUb
  have cs1 := tA_memW_cong_s W U a a' b hWU hWa hWa'
  have ct1 := tA_memW_cong_t W U b b' a' hWU hWb hWb' hUb hUb'
  have cs2 := tA_memW_cong_s W U a' a b' hWU hWa' hWa
  have ct2 := tA_memW_cong_t W U b' b a hWU hWb' hWb hUb' hUb
  constructor
  · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    have he := cProofLP_mem (L := [cMemA a b, cEqMuA u y x]) (List.Mem.tail _ (List.Mem.head _))
    have m1 := cProofLP_mp (cProofLP_of_proof r1) (cProofLP_head (cMemA a b) [cEqMuA u y x])
    have m2 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof cs1)
      (cProofLP_mp (cProofLP_of_proof ea1) he)) m1
    have m3 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof ct1)
      (cProofLP_mp (cProofLP_of_proof eb1) he)) m2
    exact cProofLP_mp (cProofLP_of_proof r2) m3
  · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    have he := cProofLP_mem (L := [cMemA a' b', cEqMuA u y x]) (List.Mem.tail _ (List.Mem.head _))
    have m1 := cProofLP_mp (cProofLP_of_proof r3) (cProofLP_head (cMemA a' b') [cEqMuA u y x])
    have m2 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof cs2)
      (cProofLP_mp (cProofLP_of_proof ea2) he)) m1
    have m3 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof ct2)
      (cProofLP_mp (cProofLP_of_proof eb2) he)) m2
    exact cProofLP_mp (cProofLP_of_proof r4) m3

theorem cProof_eq_leibniz (x y u a b : PAM M) (hux : u ≠ x) (huy : u ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cIA (PAM M) (cEqMA a b)
      (cEqMA (if a = x then y else a) (if b = x then y else b)))) ∧
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cIA (PAM M)
      (cEqMA (if a = x then y else a) (if b = x then y else b)) (cEqMA a b))) := by
  let a' := if a = x then y else a
  let b' := if b = x then y else b
  let m := max (max (max a b) (max x y)) u
  have ham : a ≤ m := le_trans (le_trans (le_max_left a b) (le_max_left _ _)) (le_max_left _ _)
  have hbm : b ≤ m := le_trans (le_trans (le_max_right a b) (le_max_left _ _)) (le_max_left _ _)
  have hxm : x ≤ m := le_trans (le_trans (le_max_left x y) (le_max_right _ _)) (le_max_left _ _)
  have hym : y ≤ m := le_trans (le_trans (le_max_right x y) (le_max_right _ _)) (le_max_left _ _)
  let U := m + 1
  have hUa : U ≠ a := q_ne_add1 ham
  have hUb : U ≠ b := q_ne_add1 hbm
  have hUx : U ≠ x := q_ne_add1 hxm
  have hUy : U ≠ y := q_ne_add1 hym
  have hUa' : U ≠ a' := q_ite_ne_of hUa hUy
  have hUb' : U ≠ b' := q_ite_ne_of hUb hUy
  rcases q_eq_hyp x y u U a hux huy hUx hUy hUa with ⟨ea1, ea2⟩
  rcases q_eq_hyp x y u U b hux huy hUx hUy hUb with ⟨eb1, eb2⟩
  constructor
  · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    have he := cProofLP_mem (L := [cEqMA a b, cEqMuA u y x]) (List.Mem.tail _ (List.Mem.head _))
    have hab := cProofLP_mp (cProofLP_of_proof (tA_eqM_to_u a b U hUa hUb))
      (cProofLP_head (cEqMA a b) [cEqMuA u y x])
    have h1 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans U a' a b))
      (cProofLP_mp (cProofLP_of_proof ea2) he)) hab
    have h2 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans U a' b b')) h1)
      (cProofLP_mp (cProofLP_of_proof eb1) he)
    exact cProofLP_mp (cProofLP_of_proof (tA_u_to_eqM a' b' U hUa' hUb')) h2
  · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    have he := cProofLP_mem (L := [cEqMA a' b', cEqMuA u y x]) (List.Mem.tail _ (List.Mem.head _))
    have hab := cProofLP_mp (cProofLP_of_proof (tA_eqM_to_u a' b' U hUa' hUb'))
      (cProofLP_head (cEqMA a' b') [cEqMuA u y x])
    have h1 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans U a a' b'))
      (cProofLP_mp (cProofLP_of_proof ea1) he)) hab
    have h2 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans U a b' b)) h1)
      (cProofLP_mp (cProofLP_of_proof eb2) he)
    exact cProofLP_mp (cProofLP_of_proof (tA_u_to_eqM a b U hUa hUb)) h2

/-- Bidirectional Leibniz substitution `y ≡_u x → (φ ↔ φ[x:=y])` for every `FOFormula` code. -/
theorem cProof_leibniz_form (x y u φ : PAM M) (hux : u ≠ x) (huy : u ≠ y)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) (hu : usesVarA u φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x)
      (cIA (PAM M) (toCGB2A φ) (toCGB2A (substA x y φ)))) ∧
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x)
      (cIA (PAM M) (toCGB2A (substA x y φ)) (toCGB2A φ))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ u₀ : PAM M, u₀ ≠ x₀ → u₀ ≠ y₀ →
      hasBoundA x₀ φ₀ = 0 → hasBoundA y₀ φ₀ = 0 → usesVarA u₀ φ₀ = 0 →
      CProofA (PAM M) (cIA (PAM M) (cEqMuA u₀ y₀ x₀)
        (cIA (PAM M) (toCGB2A φ₀) (toCGB2A (substA x₀ y₀ φ₀)))) ∧
      CProofA (PAM M) (cIA (PAM M) (cEqMuA u₀ y₀ x₀)
        (cIA (PAM M) (toCGB2A (substA x₀ y₀ φ₀)) (toCGB2A φ₀)))) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦ xs 3 ≠ xs 1 → xs 3 ≠ xs 2 →
        hasBoundA (xs 1) (xs 0) = 0 → hasBoundA (xs 2) (xs 0) = 0 → usesVarA (xs 3) (xs 0) = 0 →
        CProofA (PAM M) (cIA (PAM M) (cEqMuA (xs 3) (xs 2) (xs 1))
          (cIA (PAM M) (toCGB2A (xs 0)) (toCGB2A (substA (xs 1) (xs 2) (xs 0))))) ∧
        CProofA (PAM M) (cIA (PAM M) (cEqMuA (xs 3) (xs 2) (xs 1))
          (cIA (PAM M) (toCGB2A (substA (xs 1) (xs 2) (xs 0))) (toCGB2A (xs 0))))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 2)))
          (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
            (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
              (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
                (paDef_and
                  (paDef_cProofA (paFun_cIA (paFun_cEqMuA (paFun_proj 3) (paFun_proj 2)
                    (paFun_proj 1))
                    (paFun_cIA (paFun_toCGB2A (paFun_proj 0))
                      (paFun_toCGB2A (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))))))
                  (paDef_cProofA (paFun_cIA (paFun_cEqMuA (paFun_proj 3) (paFun_proj 2)
                    (paFun_proj 1))
                    (paFun_cIA (paFun_toCGB2A (paFun_substA (paFun_proj 1) (paFun_proj 2)
                      (paFun_proj 0)))
                      (paFun_toCGB2A (paFun_proj 0))))))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ u₀ hux₀ huy₀ hx hy hu₀ ↦ ?_) φ x y u hux huy hbx hby hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, toCGB2A_of_fTag_zero hz]
    exact ⟨cProof_mp (cProof_cK _ _) (cProof_cId _), cProof_mp (cProof_cK _ _) (cProof_cId _)⟩
  · rw [h, substA_eq, toCGB2A_eq, toCGB2A_eq]
    exact cProof_eq_leibniz x₀ y₀ u₀ (fArg1A c) (fArg2A c) hux₀ huy₀
  · rw [h, substA_mem, toCGB2A_mem, toCGB2A_mem]
    exact cProof_mem_leibniz x₀ y₀ u₀ (fArg1A c) (fArg2A c) hux₀ huy₀
  · rw [h, substA_pred, toCGB2A_pred, toCGB2A_pred]
    exact ⟨cProof_mp (cProof_cK _ _) (cProof_cId _), cProof_mp (cProof_cK _ _) (cProof_cId _)⟩
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hx hy
    rw [h, usesVarA_imp, bOrA_zero_iff] at hu₀
    rw [h, substA_imp, toCGB2A_imp, toCGB2A_imp]
    rcases ih _ hlt₁ x₀ y₀ u₀ hux₀ huy₀ hx.1 hy.1 hu₀.1 with ⟨ha1, ha2⟩
    rcases ih _ hlt₂ x₀ y₀ u₀ hux₀ huy₀ hx.2 hy.2 hu₀.2 with ⟨hb1, hb2⟩
    exact cProof_cImp_leibniz ha1 ha2 hb1 hb2
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hx hy
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hu₀
    rw [h, substA_all, ite_eq_right hx.1.symm, toCGB2A_all, toCGB2A_all]
    rcases ih _ hlt₂ x₀ y₀ u₀ hux₀ huy₀ hx.2 hy.2 hu₀.2 with ⟨ha1, ha2⟩
    have hve :
      CProofA (PAM M) (cIA (PAM M) (cEqMuA u₀ y₀ x₀) (cQA (PAM M) (fArg1A c) (cEqMuA u₀ y₀ x₀))) :=
      cProof_cVacQuant (fArg1A c) _ (cPureMemA_cEqMuA u₀ y₀ x₀)
        (cUsesVarA_cEqMuA_false hu₀.1.symm hy.1.symm hx.1.symm)
    constructor
    · have h1 :=
        cProofLP_gen_list (fArg1A c) (cProofLP_imp_elim (@cProofLP_imp_elim M _ _ [] _ _ ha1))
      refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
      exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof h1) (cProofLP_head _ _))
        (cProofLP_mp (cProofLP_of_proof hve) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))
    · have h1 :=
        cProofLP_gen_list (fArg1A c) (cProofLP_imp_elim (@cProofLP_imp_elim M _ _ [] _ _ ha2))
      refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
      exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof h1) (cProofLP_head _ _))
        (cProofLP_mp (cProofLP_of_proof hve) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))

/-! ### Layer C & D: Universal Instantiation and Alpha-Renaming -/

theorem cProof_allElim_form (x y φ : PAM M)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (toCGB2A φ)) (toCGB2A (substA x y φ))) := by
  by_cases hxy : x = y
  · subst hxy
    rw [substA_self]
    exact cProof_cT x _ (cPureMemA_toCGB2A φ)
  · let m := max (max x y) (freshVarA φ)
    have hxm : x ≤ m := le_trans (le_max_left x y) (le_max_left _ _)
    have hym : y ≤ m := le_trans (le_max_right x y) (le_max_left _ _)
    let u := m + 1
    have hu : usesVarA u φ = 0 := usesVarA_eq_zero_of_ge (le_trans (le_max_right _ _) (q_le_succ m))
    have hux : u ≠ x := q_ne_add1 hxm
    have huy : u ≠ y := q_ne_add1 hym
    have hleib := (cProof_leibniz_form x y u φ hux huy hbx hby hu).1
    exact tA_ui_eq x y u (u + 1) _ _ hxy hux huy (q_ne_add1 (le_trans hxm (q_le_succ m)))
      (q_ne_add1 (le_trans hym (q_le_succ m))) (q_ne_add1 le_rfl)
      (cProof_vacQuant_neg_form x (substA x y φ) (usesVarA_substA_self hxy hbx)) hleib

theorem cProof_alphaRename_usesVar (x y φ : PAM M)
    (hbx : hasBoundA x φ = 0) (hy : usesVarA y φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (toCGB2A φ)) (cQA (PAM M) y
      (toCGB2A (substA x y φ)))) ∧
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) y (toCGB2A (substA x y φ))) (cQA (PAM M) x
      (toCGB2A φ))) := by
  by_cases hxy : x = y
  · subst hxy; rw [substA_self]; exact ⟨cProof_cId _, cProof_cId _⟩
  · have hby : hasBoundA y φ = 0 := hasBoundA_eq_zero_of_usesVarA hy
    constructor
    · have h1 := cProof_allElim_form x y φ hbx hby
      have h2 := cProof_cRM y (cQA (PAM M) x (toCGB2A φ)) (toCGB2A (substA x y φ)) h1
      have hyq : usesVarA y (fAllA x φ) = 0 := by
        rw [usesVarA_all, bOrA_zero_iff, bEqA_zero_iff]; exact ⟨Ne.symm hxy, hy⟩
      have hvac := cProof_vacQuant_usesVar y (fAllA x φ) hyq
      rw [toCGB2A_all] at hvac
      exact cProof_cComp hvac h2
    · have h1 := cProof_allElim_form y x (substA x y φ)
        (by rw [hasBoundA_substA]; exact hby) (by rw [hasBoundA_substA]; exact hbx)
      rw [substA_cancel hy, substA_self] at h1
      have h2 := cProof_cRM x (cQA (PAM M) y (toCGB2A (substA x y φ))) (toCGB2A φ) h1
      have hxq : usesVarA x (fAllA y (substA x y φ)) = 0 := by
        rw [usesVarA_all, bOrA_zero_iff, bEqA_zero_iff]
        exact ⟨hxy, usesVarA_substA_self hxy hbx⟩
      have hvac := cProof_vacQuant_usesVar x (fAllA y (substA x y φ)) hxq
      rw [toCGB2A_all] at hvac
      exact cProof_cComp hvac h2

/-! ### Layer E: `cProof_freshAlpha` and `cProof_vacQuant_hasFree` -/

theorem cFormDepthA_freshAlphaA (B φ : PAM M) :
    cFormDepthA (freshAlphaA B φ) = cFormDepthA φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M,
    cFormDepthA (freshAlphaA B₀ φ₀) = cFormDepthA φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        cFormDepthA (freshAlphaA (xs 1) (xs 0)) = cFormDepthA (xs 0)) :=
      paDef_eq (paFun_cFormDepthA (paFun_freshAlphaA (paFun_proj 1) (paFun_proj 0)))
        (paFun_cFormDepthA (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ ↦ ?_) φ B
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]
  · rw [h, freshAlphaA_eq]
  · rw [h, freshAlphaA_mem]
  · rw [h, freshAlphaA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, freshAlphaA_imp, cFormDepthA_imp]
    conv_rhs => rw [h, cFormDepthA_imp]
    rw [ih _ hlt₁ B₀, ih _ hlt₂ _]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, freshAlphaA_all, cFormDepthA_all, cFormDepthA_substA]
    conv_rhs => rw [h, cFormDepthA_all]
    rw [ih _ hlt₂ B₀]

theorem cProof_freshAlpha (B φ : PAM M) (hB : freshVarA φ ≤ B) :
    CProofA (PAM M) (cIA (PAM M) (toCGB2A φ) (toCGB2A (freshAlphaA B φ))) ∧
    CProofA (PAM M) (cIA (PAM M) (toCGB2A (freshAlphaA B φ)) (toCGB2A φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M, freshVarA φ₀ ≤ B₀ →
      CProofA (PAM M) (cIA (PAM M) (toCGB2A φ₀) (toCGB2A (freshAlphaA B₀ φ₀))) ∧
      CProofA (PAM M) (cIA (PAM M) (toCGB2A (freshAlphaA B₀ φ₀)) (toCGB2A φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ freshVarA (xs 0) ≤ xs 1 →
        CProofA (PAM M) (cIA (PAM M) (toCGB2A (xs 0)) (toCGB2A (freshAlphaA (xs 1) (xs 0)))) ∧
        CProofA (PAM M) (cIA (PAM M) (toCGB2A (freshAlphaA (xs 1) (xs 0))) (toCGB2A (xs 0)))) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
        (paDef_and
          (paDef_cProofA (paFun_cIA (paFun_toCGB2A (paFun_proj 0))
            (paFun_toCGB2A (paFun_freshAlphaA (paFun_proj 1) (paFun_proj 0)))))
          (paDef_cProofA (paFun_cIA (paFun_toCGB2A (paFun_freshAlphaA (paFun_proj 1)
            (paFun_proj 0)))
            (paFun_toCGB2A (paFun_proj 0)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ hle ↦ ?_) φ B hB
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]; exact ⟨cProof_cId _, cProof_cId _⟩
  · rw [h, freshAlphaA_eq]; exact ⟨cProof_cId _, cProof_cId _⟩
  · rw [h, freshAlphaA_mem]; exact ⟨cProof_cId _, cProof_cId _⟩
  · rw [h, freshAlphaA_pred]; exact ⟨cProof_cId _, cProof_cId _⟩
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    rcases ih _ hlt₁ B₀ hle.1 with ⟨ha1, ha2⟩
    rcases ih _ hlt₂ (freshAlphaNextA B₀ (fArg1A c)) (le_trans hle.2
      (le_freshAlphaNextA B₀ _)) with ⟨hb1, hb2⟩
    rw [h, freshAlphaA_imp, toCGB2A_imp, toCGB2A_imp]
    constructor
    · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
      have ha' := cProofLP_mp (cProofLP_of_proof ha2)
        (cProofLP_head (toCGB2A (freshAlphaA B₀ (fArg1A c))) [cIA (PAM M) (toCGB2A (fArg1A c))
          (toCGB2A (fArg2A c))])
      have hb' := cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) ha'
      exact cProofLP_mp (cProofLP_of_proof hb1) hb'
    · refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
      have ha' := cProofLP_mp (cProofLP_of_proof ha1)
        (cProofLP_head (toCGB2A (fArg1A c))
          [cIA (PAM M) (toCGB2A (freshAlphaA B₀ (fArg1A c)))
            (toCGB2A (freshAlphaA (freshAlphaNextA B₀ (fArg1A c)) (fArg2A c)))])
      have hb' := cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) ha'
      exact cProofLP_mp (cProofLP_of_proof hb2) hb'
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    let x := fArg1A c
    let body := fArg2A c
    let y := freshAlphaNextA B₀ body
    let body' := freshAlphaA B₀ body
    rcases ih body hlt₂ B₀ hle.2 with ⟨hb1, hb2⟩
    have hxB : x < B₀ := lt_of_lt_of_le (lt_succ_self_pam x) hle.1
    rcases cProof_alphaRename_usesVar x y body'
      (hasBoundA_freshAlphaA_lt hxB) (usesVarA_freshAlphaA_ge hle.2 le_rfl) with ⟨ha1, ha2⟩
    rw [h, freshAlphaA_all, toCGB2A_all, toCGB2A_all]
    exact ⟨cProof_cComp (cProof_cRM x _ _ hb1) ha1, cProof_cComp ha2 (cProof_cRM x _ _ hb2)⟩

theorem cProof_vacQuant_hasFree (v φ : PAM M) (hv : hasFreeA v φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (toCGB2A φ) (cQA (PAM M) v (toCGB2A φ))) := by
  have hdef : PADef1 (fun d₀ : PAM M ↦ ∀ φ₀ v₀ : PAM M, cFormDepthA φ₀ = d₀ →
      hasFreeA v₀ φ₀ = 0 →
        CProofA (PAM M) (cIA (PAM M) (toCGB2A φ₀) (cQA (PAM M) v₀ (toCGB2A φ₀)))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        cFormDepthA (xs 1) = xs 0 → hasFreeA (xs 2) (xs 1) = 0 →
        CProofA (PAM M) (cIA (PAM M) (toCGB2A (xs 1)) (cQA (PAM M) (xs 2) (toCGB2A (xs 1))))) :=
      paDef_imp (paDef_eq (paFun_cFormDepthA (paFun_proj 1)) (paFun_proj 0))
        (paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 2) (paFun_proj 1)) (paFun_const 0))
          (paDef_cProofA (paFun_cIA (paFun_toCGB2A (paFun_proj 1))
            (paFun_cQA (paFun_proj 2) (paFun_toCGB2A (paFun_proj 1))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun φ₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun d₀ ih φ₀ v₀ hd₀ hfr ↦ ?_) (cFormDepthA φ) φ v rfl hv
  rcases fCasesA φ₀ with hz | h | h | h | h | h
  · rw [toCGB2A_of_fTag_zero hz]; exact cProof_cExFalso _
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h]
    exact cProof_vacQuant_usesVar v₀ (fEqA (fArg1A φ₀) (fArg2A φ₀))
      (by rw [usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]; exact hfr)
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h]
    exact cProof_vacQuant_usesVar v₀ (fMemA (fArg1A φ₀) (fArg2A φ₀))
      (by rw [usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]; exact hfr)
  · rw [h, toCGB2A_pred]; exact cProof_cExFalso _
  · have hd1 : cFormDepthA (fArg1A φ₀) < d₀ := by
      calc cFormDepthA (fArg1A φ₀)
        _ ≤ max (cFormDepthA (fArg1A φ₀)) (cFormDepthA (fArg2A φ₀)) := le_max_left _ _
        _ < max (cFormDepthA (fArg1A φ₀)) (cFormDepthA (fArg2A φ₀)) + 1 := lt_succ_self_pam _
        _ = cFormDepthA (fImpA (fArg1A φ₀) (fArg2A φ₀)) := (cFormDepthA_imp _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    have hd2 : cFormDepthA (fArg2A φ₀) < d₀ := by
      calc cFormDepthA (fArg2A φ₀)
        _ ≤ max (cFormDepthA (fArg1A φ₀)) (cFormDepthA (fArg2A φ₀)) := le_max_right _ _
        _ < max (cFormDepthA (fArg1A φ₀)) (cFormDepthA (fArg2A φ₀)) + 1 := lt_succ_self_pam _
        _ = cFormDepthA (fImpA (fArg1A φ₀) (fArg2A φ₀)) := (cFormDepthA_imp _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfr
    rw [h, toCGB2A_imp]
    exact cProof_cImp_vacQuant v₀ _ _ (ih _ hd1 _ v₀ rfl hfr.1) (ih _ hd2 _ v₀ rfl hfr.2)
  · have hd2 : cFormDepthA (fArg2A φ₀) < d₀ := by
      calc cFormDepthA (fArg2A φ₀)
        _ < cFormDepthA (fArg2A φ₀) + 1 := lt_succ_self_pam _
        _ = cFormDepthA (fAllA (fArg1A φ₀) (fArg2A φ₀)) := (cFormDepthA_all _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    let z₀ := fArg1A φ₀
    let body₀ := fArg2A φ₀
    by_cases hzv : z₀ = v₀
    · let B := max (freshVarA body₀) (v₀ + 1)
      let body' := freshAlphaA B body₀
      let y := freshAlphaNextA B body₀
      let body₁ := substA v₀ y body'
      have hB_fr : freshVarA body₀ ≤ B := le_max_left _ _
      have hv_lt_B : v₀ < B := lt_of_lt_of_le (lt_succ_self_pam v₀) (le_max_right _ _)
      have hy_ge_B : B ≤ y := le_freshAlphaNextA B body₀
      have hvy : v₀ ≠ y := ne_of_lt (lt_of_lt_of_le hv_lt_B hy_ge_B)
      have hbv' : hasBoundA v₀ body' = 0 := hasBoundA_freshAlphaA_lt hv_lt_B
      have huy' : usesVarA y body' = 0 := usesVarA_freshAlphaA_ge hB_fr le_rfl
      have hby' : hasBoundA y body' = 0 := hasBoundA_eq_zero_of_usesVarA huy'
      rcases cProof_freshAlpha B body₀ hB_fr with ⟨hf1, hf2⟩
      rcases cProof_alphaRename_usesVar v₀ y body' hbv' huy' with ⟨ha1, ha2⟩
      have hd_b1 : cFormDepthA body₁ < d₀ := by
        dsimp only [body₁, body']
        rw [cFormDepthA_substA, cFormDepthA_freshAlphaA]
        exact hd2
      have hfr1 : hasFreeA v₀ body₁ = 0 := hasFreeA_substA_self hvy hby'
      have ih_b1 := ih _ hd_b1 body₁ v₀ rfl hfr1
      have hfwd :
        CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) v₀ (toCGB2A body₀)) (cQA (PAM M) y
        (toCGB2A body₁))) :=
        cProof_cComp (cProof_cRM v₀ _ _ hf1) ha1
      have hbwd :
        CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) y (toCGB2A body₁)) (cQA (PAM M) v₀
        (toCGB2A body₀))) :=
        cProof_cComp ha2 (cProof_cRM v₀ _ _ hf2)
      have hmid : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) y (toCGB2A body₁))
          (cQA (PAM M) v₀ (cQA (PAM M) y (toCGB2A body₁)))) :=
        cProof_cComp (cProof_cRM y _ _ ih_b1) (cProof_axA5' v₀ y (toCGB2A body₁))
      have hres := cProof_cComp hfwd (cProof_cComp hmid (cProof_cRM v₀ _ _ hbwd))
      rw [h, toCGB2A_all]
      dsimp only [z₀, body₀] at hzv hres
      rwa [hzv]
    · rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff] at hfr
      have hfr2 : hasFreeA v₀ body₀ = 0 := by
        rcases hfr with hbad | hok
        · exact absurd ((bEqA_zero_iff _ _).mpr (Ne.symm hzv)) hbad
        · exact hok
      rw [h, toCGB2A_all]
      exact cProof_cComp (cProof_cRM z₀ _ _ (ih _ hd2 body₀ v₀ rfl hfr2))
        (cProof_axA5' v₀ z₀ (toCGB2A body₀))

/-! ### Variable bounds for `cEqMuA` / `cMemWA` / `cEqMA` / `cMemA` -/

theorem left_lt_cEqMuA (u x y : PAM M) : x < cEqMuA u x y := by
  refine lt_of_cUsesVarA (fun h0 ↦ ?_)
  simp [cEqMuA, cAndA, cIffA, cMtA, cUsesVarA_cQA, cUsesVarA_cIA, cUsesVarA_cMA,
    cUsesVarA_cFA] at h0

theorem right_lt_cEqMuA (u x y : PAM M) : y < cEqMuA u x y := by
  refine lt_of_cUsesVarA (fun h0 ↦ ?_)
  simp [cEqMuA, cAndA, cIffA, cMtA, cUsesVarA_cQA, cUsesVarA_cIA, cUsesVarA_cMA,
    cUsesVarA_cFA] at h0

theorem left_lt_cMemWA (w u a b : PAM M) : a < cMemWA w u a b := by
  refine lt_of_cUsesVarA (fun h0 ↦ ?_)
  simp [cMemWA, cEqMuA, cAndA, cIffA, cMtA, cUsesVarA_cQA, cUsesVarA_cIA, cUsesVarA_cMA,
    cUsesVarA_cFA] at h0

theorem right_lt_cMemWA (w u a b : PAM M) : b < cMemWA w u a b := by
  refine lt_of_cUsesVarA (fun h0 ↦ ?_)
  simp [cMemWA, cEqMuA, cAndA, cIffA, cMtA, cUsesVarA_cQA, cUsesVarA_cIA, cUsesVarA_cMA,
    cUsesVarA_cFA] at h0

theorem lt_cEqMA_left (x y : PAM M) : x < cEqMA x y := left_lt_cEqMuA _ _ _

theorem lt_cEqMA_right (x y : PAM M) : y < cEqMA x y := right_lt_cEqMuA _ _ _

theorem lt_cMemA_left (a b : PAM M) : a < cMemA a b := left_lt_cMemWA _ _ _ _

theorem lt_cMemA_right (a b : PAM M) : b < cMemA a b := right_lt_cMemWA _ _ _ _

/-! ### Equality rules for `cEqMA` / `cMemA` -/

theorem cProof_cEqM_refl (x : PAM M) : CProofA (PAM M) (cEqMA x x) := tA_eqm_refl _ x

theorem cProof_cEqM_trans (x y z : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqMA x y) (cIA (PAM M) (cEqMA x z) (cEqMA y z))) := by
  let m := max x (max y z)
  have hxm : x ≤ m := le_max_left _ _
  have hym : y ≤ m := le_trans (le_max_left y z) (le_max_right _ _)
  have hzm : z ≤ m := le_trans (le_max_right y z) (le_max_right _ _)
  let U := m + 1
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  have hxy := cProofLP_mp (cProofLP_of_proof (tA_eqM_to_u x y U (q_ne_add1 hxm) (q_ne_add1 hym)))
    (cProofLP_mem (L := [cEqMA x z, cEqMA x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hxz := cProofLP_mp (cProofLP_of_proof (tA_eqM_to_u x z U (q_ne_add1 hxm) (q_ne_add1 hzm)))
    (cProofLP_head (cEqMA x z) [cEqMA x y])
  have hyx := cProofLP_mp (cProofLP_of_proof (tA_eqm_symm U x y)) hxy
  have hyz := cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans U y x z)) hyx) hxz
  exact cProofLP_mp (cProofLP_of_proof (tA_u_to_eqM y z U (q_ne_add1 hym) (q_ne_add1 hzm))) hyz

theorem cProof_cEqM_memL (x y z : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqMA x y) (cIA (PAM M) (cMemA x z) (cMemA y z))) := by
  let m := max x (max y z)
  have hxm : x ≤ m := le_max_left _ _
  have hym : y ≤ m := le_trans (le_max_left y z) (le_max_right _ _)
  have hzm : z ≤ m := le_trans (le_max_right y z) (le_max_right _ _)
  let S := m + 1
  have hS1 : S ≠ S + 1 := (q_ne_add1 le_rfl).symm
  have hU : ∀ {t : PAM M}, t ≤ m → S + 1 ≠ t := fun ht ↦ q_ne_add1 (le_trans ht (q_le_succ m))
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  have he := cProofLP_mp (cProofLP_of_proof (tA_eqM_to_u x y (S + 1) (hU hxm) (hU hym)))
    (cProofLP_mem (L := [cMemA x z, cEqMA x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hm := cProofLP_mp (cProofLP_of_proof (tA_mem_to_W x z S (S + 1) hS1 (q_ne_add1 hxm)
    (q_ne_add1 hzm) (hU hxm) (hU hzm))) (cProofLP_head (cMemA x z) [cEqMA x y])
  have hm2 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof
    (tA_memW_cong_s S (S + 1) x y z hS1 (q_ne_add1 hxm) (q_ne_add1 hym))) he) hm
  exact cProofLP_mp (cProofLP_of_proof (tA_W_to_mem y z S (S + 1) hS1 (q_ne_add1 hym)
    (q_ne_add1 hzm) (hU hym) (hU hzm))) hm2

theorem cProof_cEqM_memR (x y z : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqMA x y) (cIA (PAM M) (cMemA z x) (cMemA z y))) := by
  let m := max x (max y z)
  have hxm : x ≤ m := le_max_left _ _
  have hym : y ≤ m := le_trans (le_max_left y z) (le_max_right _ _)
  have hzm : z ≤ m := le_trans (le_max_right y z) (le_max_right _ _)
  let S := m + 1
  have hS1 : S ≠ S + 1 := (q_ne_add1 le_rfl).symm
  have hU : ∀ {t : PAM M}, t ≤ m → S + 1 ≠ t := fun ht ↦ q_ne_add1 (le_trans ht (q_le_succ m))
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  have he := cProofLP_mp (cProofLP_of_proof (tA_eqM_to_u x y (S + 1) (hU hxm) (hU hym)))
    (cProofLP_mem (L := [cMemA z x, cEqMA x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hm := cProofLP_mp (cProofLP_of_proof (tA_mem_to_W z x S (S + 1) hS1 (q_ne_add1 hzm)
    (q_ne_add1 hxm) (hU hzm) (hU hxm))) (cProofLP_head (cMemA z x) [cEqMA x y])
  have hm2 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof
    (tA_memW_cong_t S (S + 1) x y z hS1 (q_ne_add1 hxm) (q_ne_add1 hym) (hU hxm) (hU hym))) he) hm
  exact cProofLP_mp (cProofLP_of_proof (tA_W_to_mem z y S (S + 1) hS1 (q_ne_add1 hzm)
    (q_ne_add1 hym) (hU hzm) (hU hym))) hm2

end Quantifiers

/-! ## 4. Nonstandard Context Compiler `ctxCGB2ImpA` and `ndProvA_cgb2_to_cInconsistentA` -/

section Compiler

variable {M : Type} [PAStructure M] [PAModel M]

def ctxCGB2Step (L : PAM M → PAM M → PAM M → Prop) (Γ w res : PAM M) : Prop :=
  (Γ = 0 ∧ res = w) ∨
  (Γ ≠ 0 ∧ L (fListTailA Γ) (cIA (PAM M) (toCGB2A (fListHeadA Γ)) w) res)

theorem ctxCGB2Step_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {Γ w res : PAM M}
    (hm : ∀ c' a' r', c' < Γ → L₁ c' a' r' → L₂ c' a' r')
    (h : ctxCGB2Step L₁ Γ w res) : ctxCGB2Step L₂ Γ w res := by
  rcases h with h0 | ⟨hΓ, hl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hΓ, hm _ _ _ (fListTailA_lt hΓ) hl⟩

theorem ctxCGB2Step_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {Γ w r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < Γ → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : ctxCGB2Step L₁ Γ w r₁) (h2 : ctxCGB2Step L₂ Γ w r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hΓ, rfl⟩ | ⟨hΓ, hl1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hΓ2, _⟩ <;> [rfl; exact absurd hΓ hΓ2]
  · rcases h2 with ⟨hΓ2, _⟩ | ⟨_, hl2⟩
    · exact absurd hΓ2 hΓ
    · exact hd _ _ _ _ (fListTailA_lt hΓ) hl1 hl2

noncomputable def ctxCGB2Spec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := ctxCGB2Step
  mono := ctxCGB2Step_mono
  det := ctxCGB2Step_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr hfa))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_treeLookup (paFun_proj 0) (paFun_proj 1) (paFun_proj 2) hfc
          (paFun_fListTailA hfc)
          (paFun_cIA (paFun_toCGB2A (paFun_fListHeadA hfc)) hfa)
          hfr))
  step_ex Γ w ih := by
    by_cases hΓ : Γ = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := ctxCGB2Step) ctxCGB2Step_mono Γ w w (Or.inl ⟨hΓ, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ :=
        ih (fListTailA Γ) (fListTailA_lt hΓ) (cIA (PAM M) (toCGB2A (fListHeadA Γ)) w)
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := ctxCGB2Step) ctxCGB2Step_mono ht1 hl1 Γ w r1
          (fListTailA_lt hΓ) (fun _ hl ↦ Or.inr ⟨hΓ, hl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Nested implication `ψ₁ → … → ψₖ → w` for a `fConsA`-list `Γ` of `FOFormula` codes under
`toCGB2A`. -/
noncomputable def ctxCGB2ImpA (Γ w : PAM M) : PAM M :=
  (ctxCGB2Spec M).eval Γ w

theorem paFun_ctxCGB2ImpA {k : ℕ} {fΓ fw : (Fin k → PAM M) → PAM M}
    (hΓ : PAFunN k fΓ) (hw : PAFunN k fw) :
    PAFunN k (fun xs ↦ ctxCGB2ImpA (fΓ xs) (fw xs)) :=
  (ctxCGB2Spec M).paFun_app hΓ hw

@[simp] theorem ctxCGB2ImpA_zero (w : PAM M) : ctxCGB2ImpA (0 : PAM M) w = w := by
  have h := (ctxCGB2Spec M).spec 0 w
  unfold ctxCGB2ImpA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem ctxCGB2ImpA_cons (ψ Γ w : PAM M) :
    ctxCGB2ImpA (fConsA ψ Γ) w = ctxCGB2ImpA Γ (cIA (PAM M) (toCGB2A ψ) w) := by
  have h := (ctxCGB2Spec M).spec (fConsA ψ Γ) w
  unfold ctxCGB2ImpA
  rcases h with ⟨h0, _⟩ | ⟨_, _, hr⟩
  · exact absurd h0 (fConsA_ne_zero ψ Γ)
  · rw [fListHeadA_cons, fListTailA_cons] at hr; exact hr.symm

theorem cctx_ax {Γ w : PAM M} (hw : CProofA (PAM M) w) : CProofA (PAM M) (ctxCGB2ImpA Γ w) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ w₀ : PAM M,
    CProofA (PAM M) w₀ → CProofA (PAM M) (ctxCGB2ImpA Γ₀ w₀)) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        CProofA (PAM M) (xs 1) → CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 1))) :=
      paDef_imp (paDef_cProofA (paFun_proj 1))
        (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih w₀ h ↦ ?_) Γ w hw
  by_cases h0 : Γ₀ = 0
  · subst h0; simpa
  · rw [fConsA_eta h0, ctxCGB2ImpA_cons]
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ (cProof_mp (cProof_cK _ _) h)

theorem cctx_map {Γ A B : PAM M} (hAB : CProofA (PAM M) (cIA (PAM M) A B))
    (hA : CProofA (PAM M) (ctxCGB2ImpA Γ A)) : CProofA (PAM M) (ctxCGB2ImpA Γ B) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ A₀ B₀ : PAM M,
      CProofA (PAM M) (cIA (PAM M) A₀ B₀) → CProofA (PAM M) (ctxCGB2ImpA Γ₀ A₀) →
      CProofA (PAM M) (ctxCGB2ImpA Γ₀ B₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CProofA (PAM M) (cIA (PAM M) (xs 1) (xs 2)) →
        CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 1)) →
          CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 2))) :=
      paDef_imp (paDef_cProofA (paFun_cIA (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 1)))
          (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun A₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih A₀ B₀ h₁ h₂ ↦ ?_) Γ A B hAB hA
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxCGB2ImpA_zero] at h₂ ⊢; exact cProof_mp h₁ h₂
  · have hc := fConsA_eta h0
    rw [hc, ctxCGB2ImpA_cons] at h₂ ⊢
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ _ (cProof_mp (cProof_cB' _ _ _) h₁) h₂

theorem cctx_mp {Γ A B : PAM M} (h1 : CProofA (PAM M) (ctxCGB2ImpA Γ (cIA (PAM M) A B)))
    (h2 : CProofA (PAM M) (ctxCGB2ImpA Γ A)) : CProofA (PAM M) (ctxCGB2ImpA Γ B) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ A₀ B₀ : PAM M,
      CProofA (PAM M) (ctxCGB2ImpA Γ₀ (cIA (PAM M) A₀ B₀)) →
      CProofA (PAM M) (ctxCGB2ImpA Γ₀ A₀) → CProofA (PAM M) (ctxCGB2ImpA Γ₀ B₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CProofA (PAM M) (ctxCGB2ImpA (xs 0) (cIA (PAM M) (xs 1) (xs 2))) →
        CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 1)) →
          CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 2))) :=
      paDef_imp
        (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_cIA (paFun_proj 1) (paFun_proj 2))))
        (paDef_imp (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 1)))
          (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun A₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih A₀ B₀ ha hb ↦ ?_) Γ A B h1 h2
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxCGB2ImpA_zero] at ha hb ⊢; exact cProof_mp ha hb
  · have hc := fConsA_eta h0
    rw [hc, ctxCGB2ImpA_cons] at ha hb ⊢
    have hs := cctx_map (cProof_cS (toCGB2A (fListHeadA Γ₀)) A₀ B₀) ha
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ _ hs hb

theorem cctx_hyp {φ Γ : PAM M} (h : ctxMemA φ Γ) :
    CProofA (PAM M) (ctxCGB2ImpA Γ (toCGB2A φ)) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ φ₀ : PAM M, ctxMemA φ₀ Γ₀ →
      CProofA (PAM M) (ctxCGB2ImpA Γ₀ (toCGB2A φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        ctxMemA (xs 1) (xs 0) → CProofA (PAM M) (ctxCGB2ImpA (xs 0) (toCGB2A (xs 1)))) :=
      paDef_imp (paDef_ctxMemA (paFun_proj 1) (paFun_proj 0))
        (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_toCGB2A (paFun_proj 1))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun φ₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih φ₀ hm ↦ ?_) Γ φ h
  by_cases h0 : Γ₀ = 0
  · subst h0; exact False.elim ((ctxMemA_zero_iff φ₀).mp hm)
  · have hc := fConsA_eta h0
    rw [hc, ctxMemA_cons_iff] at hm
    rw [hc, ctxCGB2ImpA_cons]
    rcases hm with rfl | htail
    · exact cctx_ax (cProof_cId _)
    · exact cctx_map (cProof_cK _ _) (ih (fListTailA Γ₀) (fListTailA_lt h0) φ₀ htail)

theorem cctx_weaken {Γ Δ w : PAM M} (hsub : CtxSubsetA Γ Δ)
    (h : CProofA (PAM M) (ctxCGB2ImpA Γ w)) : CProofA (PAM M) (ctxCGB2ImpA Δ w) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ Δ₀ w₀ : PAM M,
      CtxSubsetA Γ₀ Δ₀ → CProofA (PAM M) (ctxCGB2ImpA Γ₀ w₀) →
        CProofA (PAM M) (ctxCGB2ImpA Δ₀ w₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CtxSubsetA (xs 0) (xs 1) →
        CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 2)) →
          CProofA (PAM M) (ctxCGB2ImpA (xs 1) (xs 2))) :=
      paDef_imp (paDef_ctxSubsetA (paFun_proj 0) (paFun_proj 1))
        (paDef_imp (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 2)))
          (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 1) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun Δ₀ ↦ forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih Δ₀ w₀ hss hd ↦ ?_) Γ Δ w hsub h
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxCGB2ImpA_zero] at hd; exact cctx_ax hd
  · have hc := fConsA_eta h0
    rw [hc, ctxCGB2ImpA_cons] at hd
    have hhd0 : ctxMemA (fListHeadA Γ₀) (fConsA (fListHeadA Γ₀) (fListTailA Γ₀)) :=
      ctxMemA_head (fListHeadA Γ₀) (fListTailA Γ₀)
    have hhd : ctxMemA (fListHeadA Γ₀) Δ₀ := hss _ (by rw [← hc] at hhd0; exact hhd0)
    have htl : CtxSubsetA (fListTailA Γ₀) Δ₀ :=
      fun ψ hψ ↦ hss ψ (by rw [hc]; exact ctxMemA_tail hψ)
    exact cctx_mp (ih (fListTailA Γ₀) (fListTailA_lt h0) Δ₀ _ htl hd) (cctx_hyp hhd)

theorem cctx_allI {x Γ w : PAM M} (hfr : CtxFreshA x Γ)
    (h : CProofA (PAM M) (ctxCGB2ImpA Γ w)) : CProofA (PAM M) (ctxCGB2ImpA Γ (cQA (PAM M) x w)) :=
      by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ x₀ w₀ : PAM M,
      CtxFreshA x₀ Γ₀ → CProofA (PAM M) (ctxCGB2ImpA Γ₀ w₀) →
      CProofA (PAM M) (ctxCGB2ImpA Γ₀ (cQA (PAM M) x₀ w₀))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CtxFreshA (xs 1) (xs 0) → CProofA (PAM M) (ctxCGB2ImpA (xs 0) (xs 2)) →
        CProofA (PAM M) (ctxCGB2ImpA (xs 0) (cQA (PAM M) (xs 1) (xs 2)))) :=
      paDef_imp (paDef_ctxFreshA (paFun_proj 1) (paFun_proj 0))
        (paDef_imp (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_proj 2)))
          (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_cQA (paFun_proj 1)
            (paFun_proj 2)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih x₀ w₀ hfr₀ hd ↦ ?_) Γ x w hfr h
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxCGB2ImpA_zero] at hd ⊢; exact cProof_gen x₀ hd
  · have hc := fConsA_eta h0
    rw [hc, ctxFreshA_cons_iff] at hfr₀
    rw [hc, ctxCGB2ImpA_cons] at hd ⊢
    have hall := ih (fListTailA Γ₀) (fListTailA_lt h0) x₀ _ hfr₀.2 hd
    have ha1 := cctx_mp (cctx_ax (cProof_mp (cProof_cSwap (cQA (PAM M) x₀ (toCGB2A (fListHeadA Γ₀)))
      (cQA (PAM M) x₀ (cIA (PAM M) (toCGB2A (fListHeadA Γ₀)) w₀)) (cQA (PAM M) x₀ w₀))
      (cProof_cAxA1 (toCGB2A (fListHeadA Γ₀)) x₀ w₀))) hall
    have hvac := cProof_vacQuant_hasFree x₀ (fListHeadA Γ₀) hfr₀.1
    exact cctx_map (cProof_mp (cProof_cB (toCGB2A (fListHeadA Γ₀))
      (cQA (PAM M) x₀ (toCGB2A (fListHeadA Γ₀))) (cQA (PAM M) x₀ w₀)) hvac) ha1

/-- **Internal `nd_to_cgb2` compiler**: every `NDProvA CGB2AxA Γ φ` compiles to `CProofA (PAM M)
(ctxCGB2ImpA Γ (toCGB2A φ))`. -/
theorem ndProvA_cgb2_to_cProofA {Γ φ : PAM M} (hd : NDProvA CGB2AxA Γ φ) :
    CProofA (PAM M) (ctxCGB2ImpA Γ (toCGB2A φ)) := by
  refine ndProvA_strong_ind paDef_cgb2AxA
    (P := fun Γ₀ φ₀ ↦ CProofA (PAM M) (ctxCGB2ImpA Γ₀ (toCGB2A φ₀)))
    (paDef_cProofA (paFun_ctxCGB2ImpA (paFun_proj 0) (paFun_toCGB2A (paFun_proj 1))))
    (fun Γ₀ φ₀ hs ↦ ?_) hd
  rcases hs with h1 | h2 | ⟨Γ', hsub, hl⟩ | ⟨ψ, χ, rfl, hl⟩ | ⟨ψ, h1, h2⟩ | ⟨ψ, rfl⟩ |
      ⟨ψ, rfl⟩ | ⟨x, ψ, rfl, hfr, hl⟩ | ⟨x, y, ψ, rfl, hbx, hby, hl⟩ | ⟨x, ψ, χ, rfl⟩ |
      ⟨x, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ |
      ⟨x, y, p, xs, idx, _, _, rfl⟩
  · exact cctx_ax (cgb2AxA_sound h1)
  · exact cctx_hyp h2
  · exact cctx_weaken hsub hl
  · rw [toCGB2A_imp, ← ctxCGB2ImpA_cons]; exact hl
  · rw [toCGB2A_imp] at h1; exact cctx_mp h1 h2
  · rw [toCGB2A_imp, toCGB2A_bot]; exact cctx_ax (cProof_cExFalso _)
  · simp only [fNegA, toCGB2A_imp, toCGB2A_bot]; exact cctx_ax (cProof_cDne _)
  · rw [toCGB2A_all]; exact cctx_allI hfr hl
  · exact cctx_map (cProof_allElim_form x y ψ hbx hby) (by rw [toCGB2A_all] at hl; exact hl)
  · simp only [toCGB2A_imp, toCGB2A_all]
    exact cctx_ax (cProof_mp (cProof_cSwap (cQA (PAM M) x (toCGB2A ψ))
      (cQA (PAM M) x (cIA (PAM M) (toCGB2A ψ) (toCGB2A χ))) (cQA (PAM M) x (toCGB2A χ)))
      (cProof_cAxA1 (toCGB2A ψ) x (toCGB2A χ)))
  · rw [toCGB2A_eq]; exact cctx_ax (cProof_cEqM_refl x)
  · simp only [toCGB2A_imp, toCGB2A_eq]; exact cctx_ax (cProof_cEqM_trans x y z)
  · simp only [toCGB2A_imp, toCGB2A_eq, toCGB2A_mem]; exact cctx_ax (cProof_cEqM_memL x y z)
  · simp only [toCGB2A_imp, toCGB2A_eq, toCGB2A_mem]; exact cctx_ax (cProof_cEqM_memR x y z)
  · simp only [toCGB2A_imp, toCGB2A_eq, toCGB2A_pred]
    exact cctx_ax (cProof_mp (cProof_cK _ _) (cProof_cId _))

/-- Internal refutation `NDProvA CGB2AxA 0 (fBotA M)` implies
`ZfcIndependentTm.Sigma1.CInconsistentA (PAM M)`. -/
theorem ndProvA_cgb2_to_cInconsistentA (h : NDProvA CGB2AxA (0 : PAM M) (fBotA M)) :
    ZfcIndependentTm.Sigma1.CInconsistentA (PAM M) := by
  have h1 := ndProvA_cgb2_to_cProofA h
  rw [ctxCGB2ImpA_zero, toCGB2A_bot] at h1
  exact cProof_mp (cProof_cExFalso (ofNatA (PAM M) 1)) h1

end Compiler

end ConjectureMachines.Semantics.PA.Zf173
