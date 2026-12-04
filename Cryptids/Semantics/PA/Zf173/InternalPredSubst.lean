/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalEngine

/-!
# Internal Predicate-Atom Substitution `(P)` (`InternalPredSubst`)

Defines simultaneous 2-slot variable substitution `subst2A` and predicate-atom instantiation
`instPredA pIdx d h tmpl φ` inside any `[PAModel M]` (replacing `fPredA pIdx xs` with
`subst2A d h (fListGetA xs 0) (fListGetA xs 1) tmpl`), together with:
- Exact algebraic/hygiene lemmas (`subst2A_self`, `subst2A_noop`, `hasBoundA_subst2A`,
  `hasFreeA_subst2A_ne`, `substA_subst2A`, `instPredA_zfAxA`, `substA_instPredA`,
  `hasBoundA_instPredA`, `hasFreeA_instPredA_eq_zero`).
- `ndProvA_subst2A_leibniz` and `ndProvA_instPred_eqPred` (discharging `NDProvA.eqPred`
  at arbitrary formulas via `ndProvA_leibniz`).
-/

@[expose] public section


namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-! ## 1. List Get/Set Helpers at Indices `0` and `1` and `PAM` Numeral Helpers -/

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

private theorem fTag_absurd' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem pne_nat {a b : ℕ} (h : a ≠ b) : ((a : ℕ) : PAM M) ≠ ((b : ℕ) : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem pne01 : (0 : PAM M) ≠ 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using pne_nat (M := M) (by decide : 0 ≠ 1)
private theorem pne02 : (0 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 0 ≠ 2)
private theorem pne03 : (0 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 0 ≠ 3)
private theorem pne04 : (0 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 0 ≠ 4)
private theorem pne05 : (0 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 0 ≠ 5)
private theorem pne12 : (1 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 1 ≠ 2)
private theorem pne13 : (1 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 1 ≠ 3)
private theorem pne14 : (1 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 1 ≠ 4)
private theorem pne15 : (1 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat (M := M) (by decide : 1 ≠ 5)
private theorem pne23 : (2 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_ofNat] using pne_nat (M := M) (by decide : 2 ≠ 3)
private theorem pne24 : (2 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using pne_nat (M := M) (by decide : 2 ≠ 4)
private theorem pne25 : (2 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat (M := M) (by decide : 2 ≠ 5)
private theorem pne34 : (3 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using pne_nat (M := M) (by decide : 3 ≠ 4)
private theorem pne35 : (3 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat (M := M) (by decide : 3 ≠ 5)
private theorem pne45 : (4 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat (M := M) (by decide : 4 ≠ 5)

private theorem tag_cases_six {t : PAM M} (ht : t < 6) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
  have h5 : t ≤ 5 :=
    lt_add_one_iff_le.mp (by simpa only [show (6 : PAM M) = 5 + 1 by ring] using ht)
  rcases le_iff_lt_or_eq.mp h5 with hlt5 | rfl
  · have h4 : t ≤ 4 :=
      lt_add_one_iff_le.mp (by simpa only [show (5 : PAM M) = 4 + 1 by ring] using hlt5)
    rcases le_iff_lt_or_eq.mp h4 with hlt4 | rfl
    · have h3 : t ≤ 3 :=
        lt_add_one_iff_le.mp (by simpa only [show (4 : PAM M) = 3 + 1 by ring] using hlt4)
      rcases le_iff_lt_or_eq.mp h3 with hlt3 | rfl
      · have h2 : t ≤ 2 :=
          lt_add_one_iff_le.mp (by simpa only [show (3 : PAM M) = 2 + 1 by ring] using hlt3)
        rcases le_iff_lt_or_eq.mp h2 with hlt2 | rfl
        · have h1 : t ≤ 1 :=
            lt_add_one_iff_le.mp (by simpa only [show (2 : PAM M) = 1 + 1 by ring] using hlt2)
          rcases le_iff_lt_or_eq.mp h1 with hlt1 | rfl
          · exact Or.inl (le_zero_iff_pam.mp (lt_add_one_iff_le.mp
              (by simpa only [zero_add] using hlt1)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem one_sub_one_pam : (1 : PAM M) - 1 = 0 := by
  simpa only [zero_add] using add_sub_cancel_right_pam (0 : PAM M) 1

private theorem sub_one_eq_zero_iff {x : PAM M} (hx : x ≠ 0) : x - 1 = 0 ↔ x = 1 := by
  rcases eq_zero_or_exists_succ x with rfl | ⟨r, rfl⟩
  · exact absurd rfl hx
  · rw [add_sub_cancel_right_pam]
    constructor
    · intro hr; rw [hr, zero_add]
    · intro hr; exact (add_left_inj_pam 1).mp (by rw [add_comm 1 r, hr, add_comm 1 0, zero_add])

@[simp] theorem fListGetA_cons_zero (a tl : PAM M) :
    fListGetA (fConsA a tl) 0 = a := by
  simp only [fListGetA_cons, ite_true]

@[simp] theorem fListGetA_cons_one (a tl : PAM M) :
    fListGetA (fConsA a tl) 1 = fListGetA tl 0 := by
  simp only [fListGetA_cons, ite_eq_right one_ne_zero_pam, one_sub_one_pam]

theorem fListGetA_fListSetA_zero_of_ne {xs y : PAM M} (hxs : xs ≠ 0) :
    fListGetA (fListSetA xs 0 y) 0 = y ∧ fListGetA (fListSetA xs 0 y) 1 = fListGetA xs 1 := by
  rw [fConsA_eta hxs, fListSetA_cons, ite_eq_left rfl]
  exact ⟨fListGetA_cons_zero _ _, by rw [fListGetA_cons_one, fListGetA_cons_one]⟩

theorem fListGetA_fListSetA_one_of_ne {xs y : PAM M} (h1 : 1 < fListLenA xs) :
    fListGetA (fListSetA xs 1 y) 0 = fListGetA xs 0 ∧ fListGetA (fListSetA xs 1 y) 1 = y := by
  have hxs : xs ≠ 0 := by
    intro hz; subst hz; rw [fListLenA_zero] at h1; exact not_lt_zero_pam 1 h1
  rw [fConsA_eta hxs] at h1 ⊢
  rw [fListLenA_cons] at h1
  have htl : fListTailA xs ≠ 0 := by
    intro hz
    rw [hz, fListLenA_zero, zero_add] at h1
    exact lt_irrefl (1 : PAM M) h1
  rw [fConsA_eta htl, fListSetA_cons, ite_eq_right one_ne_zero_pam, one_sub_one_pam,
    fListSetA_cons, ite_eq_left rfl]
  exact ⟨by rw [fListGetA_cons_zero, fListGetA_cons_zero],
    by rw [fListGetA_cons_one, fListGetA_cons_zero]⟩

theorem fListGetA_fListSetA_ge_two {xs idx y : PAM M} (h0 : idx ≠ 0) (h1 : idx ≠ 1) :
    fListGetA (fListSetA xs idx y) 0 = fListGetA xs 0 ∧
    fListGetA (fListSetA xs idx y) 1 = fListGetA xs 1 := by
  by_cases hxs : xs = 0
  · subst hxs; simp only [fListSetA_zero, true_and]
  · rw [fConsA_eta hxs, fListSetA_cons, ite_eq_right h0]
    refine ⟨by rw [fListGetA_cons_zero, fListGetA_cons_zero], ?_⟩
    rw [fListGetA_cons_one, fListGetA_cons_one]
    by_cases htl : fListTailA xs = 0
    · rw [htl, fListSetA_zero]
    · have him1 : idx - 1 ≠ 0 := fun hz ↦ h1 ((sub_one_eq_zero_iff h0).mp hz)
      rw [fConsA_eta htl, fListSetA_cons, ite_eq_right him1, fListGetA_cons_zero,
        fListGetA_cons_zero]

theorem fListHasA_eq_zero_of_ne_pair {v xs : PAM M} (hlen : fListLenA xs ≤ 2)
    (hv0 : v ≠ fListGetA xs 0) (hv1 : v ≠ fListGetA xs 1) : fListHasA v xs = 0 := by
  by_cases h0 : xs = 0
  · subst h0; exact fListHasA_zero v
  · rw [fConsA_eta h0] at hlen hv0 hv1 ⊢
    rw [fListGetA_cons_zero] at hv0
    rw [fListGetA_cons_one] at hv1
    rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff]
    refine ⟨hv0, ?_⟩
    by_cases htl : fListTailA xs = 0
    · rw [htl]; exact fListHasA_zero v
    · rw [fConsA_eta htl] at hlen hv1 ⊢
      rw [fListGetA_cons_zero] at hv1
      rw [fListLenA_cons, fListLenA_cons] at hlen
      have h2 : fListLenA (fListTailA (fListTailA xs)) + 2 ≤ 2 := by
        simpa only [add_assoc, show (1 : PAM M) + 1 = 2 by ring] using hlen
      have hnil : fListTailA (fListTailA xs) = 0 := by
        by_contra hne
        rw [fConsA_eta hne, fListLenA_cons, add_assoc] at h2
        have h3 : (2 : PAM M) < fListLenA (fListTailA (fListTailA (fListTailA xs))) + (1 + 2) := by
          refine lt_of_lt_of_le (lt_succ_self_pam 2) ?_
          have : (2 : PAM M) + 1 = 0 + (1 + 2) := by ring
          rw [this]
          exact add_le_add_pam (zero_le_pam _) le_rfl
        exact not_lt_of_ge h2 h3
      rw [hnil, fListHasA_cons, fListHasA_zero, bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hv1, rfl⟩

theorem fListGetA_fListSubstA {xs idx u v : PAM M} (hidx : idx < fListLenA xs) :
    fListGetA (fListSubstA u v xs) idx = if fListGetA xs idx = u then v else fListGetA xs idx := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦ ∀ idx₀ u₀ v₀ : PAM M,
      idx₀ < fListLenA xs₀ →
      fListGetA (fListSubstA u₀ v₀ xs₀) idx₀ =
        if fListGetA xs₀ idx₀ = u₀ then v₀ else fListGetA xs₀ idx₀) := by
    have hbody : PADefN 4 (fun zs : Fin 4 → PAM M ↦
        zs 1 < fListLenA (zs 0) →
        (fListGetA (zs 0) (zs 1) = zs 2 ∧
          fListGetA (fListSubstA (zs 2) (zs 3) (zs 0)) (zs 1) = zs 3) ∨
        (fListGetA (zs 0) (zs 1) ≠ zs 2 ∧
          fListGetA (fListSubstA (zs 2) (zs 3) (zs 0)) (zs 1) = fListGetA (zs 0) (zs 1))) :=
      paDef_imp (paDef_lt (paFun_proj 1) (paFun_fListLenA (paFun_proj 0)))
        (paDef_or
          (paDef_and (paDef_eq (paFun_fListGetA (paFun_proj 0) (paFun_proj 1)) (paFun_proj 2))
            (paDef_eq (paFun_fListGetA (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
              (paFun_proj 0))
              (paFun_proj 1)) (paFun_proj 3)))
          (paDef_and (paDef_not (paDef_eq (paFun_fListGetA (paFun_proj 0) (paFun_proj 1))
            (paFun_proj 2)))
            (paDef_eq (paFun_fListGetA (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
              (paFun_proj 0))
              (paFun_proj 1)) (paFun_fListGetA (paFun_proj 0) (paFun_proj 1)))))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun idx₀ ↦ forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
    refine imp_congr_right fun _ ↦ ?_
    split_ifs with he
    · constructor
      · rintro (⟨_, h⟩ | ⟨hne, _⟩) <;> [exact h; exact absurd he hne]
      · intro h; exact Or.inl ⟨he, h⟩
    · constructor
      · rintro (⟨heq, _⟩ | ⟨_, h⟩) <;> [exact absurd heq he; exact h]
      · intro h; exact Or.inr ⟨he, h⟩
  refine strong_ind1 hdef (fun c ih idx₀ u₀ v₀ hlt ↦ ?_) xs idx u v hidx
  by_cases hc : c = 0
  · subst hc; rw [fListLenA_zero] at hlt; exact absurd hlt (not_lt_zero_pam _)
  · rw [fConsA_eta hc, fListLenA_cons] at hlt
    rw [fConsA_eta hc, fListSubstA_cons, fListGetA_cons, fListGetA_cons]
    by_cases hi : idx₀ = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      rcases eq_zero_or_exists_succ idx₀ with rfl | ⟨r, rfl⟩
      · exact absurd rfl hi
      · rw [add_sub_cancel_right_pam]
        have hlt' : r < fListLenA (fListTailA c) :=
          lt_of_not_ge fun hge ↦ not_lt_of_ge (add_le_add_pam hge le_rfl) hlt
        exact ih (fListTailA c) (fListTailA_lt hc) r u₀ v₀ hlt'

end Helpers

/-! ## 2. Simultaneous 2-Slot Variable Substitution `subst2A` -/

section Subst2A

variable {M : Type} [PAStructure M] [PAModel M]

/-- Simultaneous 2-variable capture-avoiding substitution `(d, h) ↦ (x, y)` in `φ`
via a strictly fresh pivot `z`. -/
noncomputable def subst2A (d h x y φ : PAM M) : PAM M :=
  let z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  substA z y (substA d x (substA h z φ))

theorem paFun_subst2A {k : ℕ} {fd fh fx fy fφ : (Fin k → PAM M) → PAM M}
    (hd : PAFunN k fd) (hh : PAFunN k fh) (hx : PAFunN k fx) (hy : PAFunN k fy)
    (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ subst2A (fd xs) (fh xs) (fx xs) (fy xs) (fφ xs)) := by
  let fz := fun xs : Fin k → PAM M ↦
    max (freshVarA (fφ xs)) (max (max (fd xs) (fh xs)) (max (fx xs) (fy xs)) + 1)
  have hz : PAFunN k fz :=
    paFun_max (paFun_freshVarA hφ)
      (paFun_add (paFun_max (paFun_max hd hh) (paFun_max hx hy)) (paFun_const 1))
  exact paFun_substA hz hy (paFun_substA hd hx (paFun_substA hh hz hφ))

theorem subst2A_self (d h φ : PAM M) : subst2A d h d h φ = φ := by
  let z := max (freshVarA φ) (max (max d h) (max d h) + 1)
  have huz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  unfold subst2A; dsimp only
  rw [substA_self, substA_cancel huz, substA_self]

theorem subst2A_noop {d h x y φ : PAM M} (hfd : hasFreeA d φ = 0) (hfh : hasFreeA h φ = 0) :
    subst2A d h x y φ = φ := by
  unfold subst2A; dsimp only
  rw [substA_noop hfh, substA_noop hfd, substA_noop (hasFreeA_eq_zero_of_ge (le_max_left _ _))]

@[simp] theorem hasBoundA_subst2A (v d h x y φ : PAM M) :
    hasBoundA v (subst2A d h x y φ) = hasBoundA v φ := by
  simp only [subst2A, hasBoundA_substA]

theorem hasFreeA_subst2A_ne {v d h x y φ : PAM M} (hvx : v ≠ x) (hvy : v ≠ y)
    (hfr : hasFreeA v φ = 0 ∨ v = d ∨ v = h) (hbx : hasBoundA x φ = 0)
    (hby : hasBoundA y φ = 0) :
    hasFreeA v (subst2A d h x y φ) = 0 := by
  unfold subst2A
  set z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have hzy : z ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  by_cases hvz : v = z
  · subst hvz
    exact hasFreeA_substA_self hzy (by rw [hasBoundA_substA, hasBoundA_substA]; exact hby)
  · rw [hasFreeA_substA_ne hvz hvy]
    by_cases hvd : v = d
    · subst hvd
      exact hasFreeA_substA_self hvx (by rw [hasBoundA_substA]; exact hbx)
    · rw [hasFreeA_substA_ne hvd hvx]
      by_cases hvh : v = h
      · subst hvh
        exact hasFreeA_substA_self hvz (hasBoundA_eq_zero_of_ge (le_max_left _ _))
      · rw [hasFreeA_substA_ne hvh hvz]
        rcases hfr with hf | rfl | rfl
        · exact hf
        · exact absurd rfl hvd
        · exact absurd rfl hvh

private theorem ite_pivot2_eq {d h x y a₁ a₂ u : PAM M}
    (hdh : d ≠ h) (ha1d : a₁ ≠ d) (ha1x : a₁ ≠ x) (ha2d : a₂ ≠ d) (ha2x : a₂ ≠ x)
    (hu1 : u ≠ a₁) (hu2 : u ≠ a₂) :
    (if (if (if u = h then a₁ else u) = d then x else if u = h then a₁ else u) = a₁
      then y else if (if u = h then a₁ else u) = d then x else if u = h then a₁ else u) =
    (if (if (if u = h then a₂ else u) = d then x else if u = h then a₂ else u) = a₂
      then y else if (if u = h then a₂ else u) = d then x else if u = h then a₂ else u) := by
  by_cases huh : u = h
  · simp only [huh, ↓reduceIte, ite_eq_right ha1d, ite_eq_right ha2d]
  · by_cases hud : u = d
    · simp only [hud, ↓reduceIte, ite_eq_right hdh, ite_eq_right ha1x.symm, ite_eq_right ha2x.symm]
    · simp only [huh, hud, ↓reduceIte, ite_eq_right hu1, ite_eq_right hu2]

private theorem fListSubstA_eq_pivot2 {d h x y w₁ w₂ xs : PAM M}
    (hdh : d ≠ h) (hw1d : w₁ ≠ d) (hw1h : w₁ ≠ h) (hw1x : w₁ ≠ x) (hw1y : w₁ ≠ y)
    (hw2d : w₂ ≠ d) (hw2h : w₂ ≠ h) (hw2x : w₂ ≠ x) (hw2y : w₂ ≠ y)
    (hu1 : fListHasA w₁ xs = 0) (hu2 : fListHasA w₂ xs = 0) :
    fListSubstA w₁ y (fListSubstA d x (fListSubstA h w₁ xs)) =
      fListSubstA w₂ y (fListSubstA d x (fListSubstA h w₂ xs)) := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ a₁ a₂ : PAM M,
      d₀ ≠ h₀ → a₁ ≠ d₀ → a₁ ≠ h₀ → a₁ ≠ x₀ → a₁ ≠ y₀ →
      a₂ ≠ d₀ → a₂ ≠ h₀ → a₂ ≠ x₀ → a₂ ≠ y₀ →
      fListHasA a₁ xs₀ = 0 → fListHasA a₂ xs₀ = 0 →
      fListSubstA a₁ y₀ (fListSubstA d₀ x₀ (fListSubstA h₀ a₁ xs₀)) =
        fListSubstA a₂ y₀ (fListSubstA d₀ x₀ (fListSubstA h₀ a₂ xs₀))) := by
    have hbody : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        zs 1 ≠ zs 2 → zs 5 ≠ zs 1 → zs 5 ≠ zs 2 → zs 5 ≠ zs 3 → zs 5 ≠ zs 4 →
        zs 6 ≠ zs 1 → zs 6 ≠ zs 2 → zs 6 ≠ zs 3 → zs 6 ≠ zs 4 →
        fListHasA (zs 5) (zs 0) = 0 → fListHasA (zs 6) (zs 0) = 0 →
        fListSubstA (zs 5) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 5) (zs 0))) =
          fListSubstA (zs 6) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 6)
            (zs 0)))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 4)))
        (paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 6) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_fListSubstA (paFun_proj 5) (paFun_proj 4)
              (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3)
                (paFun_fListSubstA (paFun_proj 2) (paFun_proj 5) (paFun_proj 0))))
            (paFun_fListSubstA (paFun_proj 6) (paFun_proj 4)
              (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3)
                (paFun_fListSubstA (paFun_proj 2) (paFun_proj 6) (paFun_proj 0)))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_
    rw [show (0 : Fin 7) =
      ((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc,
      show (1 : Fin 7) = (((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (2 : Fin 7) = ((((Fin.last 2).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 7) = (((Fin.last 3).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1' hu2' ↦ ?_)
    xs d h x y w₁ w₂ hdh hw1d hw1h hw1x hw1y hw2d hw2h hw2x hw2y hu1 hu2
  by_cases hc : c = 0
  · subst hc; simp only [fListSubstA_zero]
  · rw [fConsA_eta hc] at hu1' hu2' ⊢
    rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    simp only [fListSubstA_cons]
    congr 1
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.1.symm hu2'.1.symm
    · exact ih (fListTailA c) (fListTailA_lt hc) d₀ h₀ x₀ y₀ a₁ a₂ hd₀
        ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1'.2 hu2'.2

private theorem substA_eq_pivot2 {d h x y w₁ w₂ φ : PAM M}
    (hdh : d ≠ h) (hw1d : w₁ ≠ d) (hw1h : w₁ ≠ h) (hw1x : w₁ ≠ x) (hw1y : w₁ ≠ y)
    (hw2d : w₂ ≠ d) (hw2h : w₂ ≠ h) (hw2x : w₂ ≠ x) (hw2y : w₂ ≠ y)
    (hu1 : usesVarA w₁ φ = 0) (hu2 : usesVarA w₂ φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    substA w₁ y (substA d x (substA h w₁ φ)) =
      substA w₂ y (substA d x (substA h w₂ φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ a₁ a₂ : PAM M,
      d₀ ≠ h₀ → a₁ ≠ d₀ → a₁ ≠ h₀ → a₁ ≠ x₀ → a₁ ≠ y₀ →
      a₂ ≠ d₀ → a₂ ≠ h₀ → a₂ ≠ x₀ → a₂ ≠ y₀ →
      usesVarA a₁ φ₀ = 0 → usesVarA a₂ φ₀ = 0 →
      hasBoundA d₀ φ₀ = 0 → hasBoundA h₀ φ₀ = 0 →
      hasBoundA x₀ φ₀ = 0 → hasBoundA y₀ φ₀ = 0 →
      substA a₁ y₀ (substA d₀ x₀ (substA h₀ a₁ φ₀)) =
        substA a₂ y₀ (substA d₀ x₀ (substA h₀ a₂ φ₀))) := by
    have hbody : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        zs 1 ≠ zs 2 → zs 5 ≠ zs 1 → zs 5 ≠ zs 2 → zs 5 ≠ zs 3 → zs 5 ≠ zs 4 →
        zs 6 ≠ zs 1 → zs 6 ≠ zs 2 → zs 6 ≠ zs 3 → zs 6 ≠ zs 4 →
        usesVarA (zs 5) (zs 0) = 0 → usesVarA (zs 6) (zs 0) = 0 →
        hasBoundA (zs 1) (zs 0) = 0 → hasBoundA (zs 2) (zs 0) = 0 →
        hasBoundA (zs 3) (zs 0) = 0 → hasBoundA (zs 4) (zs 0) = 0 →
        substA (zs 5) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 5) (zs 0))) =
          substA (zs 6) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 6) (zs 0)))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 4)))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 6) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_substA (paFun_proj 5) (paFun_proj 4)
              (paFun_substA (paFun_proj 1) (paFun_proj 3)
                (paFun_substA (paFun_proj 2) (paFun_proj 5) (paFun_proj 0))))
            (paFun_substA (paFun_proj 6) (paFun_proj 4)
              (paFun_substA (paFun_proj 1) (paFun_proj 3)
                (paFun_substA (paFun_proj 2) (paFun_proj 6) (paFun_proj 0)))))))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_
    rw [show (0 : Fin 7) =
      ((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc,
      show (1 : Fin 7) = (((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (2 : Fin 7) = ((((Fin.last 2).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 7) = (((Fin.last 3).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1' hu2' hbd' hbh' hbx'
      hby' ↦ ?_)
    φ d h x y w₁ w₂ hdh hw1d hw1h hw1x hw1y hw2d hw2h hw2x hw2y hu1 hu2 hbd hbh hbx hby
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz,
      substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    rw [heq]; simp only [substA_eq]
    congr 1
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.1.symm hu2'.1.symm
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.2.symm hu2'.2.symm
  · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    rw [hmem]; simp only [substA_mem]
    congr 1
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.1.symm hu2'.1.symm
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.2.symm hu2'.2.symm
  · rw [hpred, usesVarA_pred] at hu1' hu2'
    rw [hpred]; simp only [substA_pred]
    congr 1
    exact fListSubstA_eq_pivot2 hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1' hu2'
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, usesVarA_imp, bOrA_zero_iff] at hu1' hu2'
    rw [himp, hasBoundA_imp, bOrA_zero_iff] at hbd' hbh' hbx' hby'
    rw [himp]; simp only [substA_imp]
    rw [ih _ hlt1 d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y
          hu1'.1 hu2'.1 hbd'.1 hbh'.1 hbx'.1 hby'.1,
        ih _ hlt2 d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y
          hu1'.2 hu2'.2 hbd'.2 hbh'.2 hbx'.2 hby'.2]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    rw [hall, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbd' hbh' hbx' hby'
    rw [hall]; simp only [substA_all, ite_eq_right hbh'.1.symm, ite_eq_right hbd'.1.symm,
      ite_eq_right hu1'.1.symm, ite_eq_right hu2'.1.symm]
    congr 1
    exact ih _ hlt2 d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y
      hu1'.2 hu2'.2 hbd'.2 hbh'.2 hbx'.2 hby'.2

theorem subst2A_eq_pivot {d h x y w φ : PAM M}
    (hdh : d ≠ h) (hwd : w ≠ d) (hwh : w ≠ h) (hwx : w ≠ x) (hwy : w ≠ y)
    (huw : usesVarA w φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    subst2A d h x y φ = substA w y (substA d x (substA h w φ)) := by
  unfold subst2A
  set z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have huz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hzd : z ≠ d := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hzh : z ≠ h := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hzx : z ≠ x := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hzy : z ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  exact substA_eq_pivot2 hdh hzd hzh hzx hzy hwd hwh hwx hwy huz huw hbd hbh hbx hby

private theorem ite_seq2_eq {d h x y u v w a : PAM M}
    (hwd : w ≠ d) (hwx : w ≠ x) (hwv : w ≠ v)
    (haw : a ≠ w) (hau : u = d ∨ u = h ∨ a ≠ u) :
    (if (if (if (if a = h then w else a) = d then x else if a = h then w else a) = w
        then y else if (if a = h then w else a) = d then x else if a = h then w else a) = u
      then v else
      if (if (if a = h then w else a) = d then x else if a = h then w else a) = w
        then y else if (if a = h then w else a) = d then x else if a = h then w else a) =
    if (if (if a = h then w else a) = d then if x = u then v else x
        else if a = h then w else a) = w
      then (if y = u then v else y)
      else if (if a = h then w else a) = d then if x = u then v else x
        else if a = h then w else a := by
  by_cases hah : a = h
  · simp only [hah, ↓reduceIte, ite_eq_right hwd]
  · by_cases had : a = d
    · have hdh : d ≠ h := fun hh => hah (had.trans hh)
      simp only [had, ↓reduceIte, ite_eq_right hdh, ite_eq_right hwx.symm]
      by_cases hxu : x = u
      · simp only [hxu, ↓reduceIte, ite_eq_right hwv.symm]
      · simp only [hxu, ↓reduceIte, ite_eq_right hwx.symm]
    · have hne_u : a ≠ u := by
        rcases hau with rfl | rfl | ha
        · exact had
        · exact hah
        · exact ha
      simp only [hah, had, ↓reduceIte, ite_eq_right haw, ite_eq_right hne_u]

private theorem fListSubstA_seq2 {d h x y u v w xs : PAM M}
    (hdh : d ≠ h) (hwd : w ≠ d) (hwh : w ≠ h) (hwx : w ≠ x) (hwy : w ≠ y)
    (hwu : w ≠ u) (hwv : w ≠ v) (huw : fListHasA w xs = 0)
    (hudh : u = d ∨ u = h ∨ fListHasA u xs = 0) :
    fListSubstA u v (fListSubstA w y (fListSubstA d x (fListSubstA h w xs))) =
      fListSubstA w (if y = u then v else y)
        (fListSubstA d (if x = u then v else x) (fListSubstA h w xs)) := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ u₀ v₀ w₀ : PAM M,
      d₀ ≠ h₀ → w₀ ≠ d₀ → w₀ ≠ h₀ → w₀ ≠ x₀ → w₀ ≠ y₀ → w₀ ≠ u₀ → w₀ ≠ v₀ →
      fListHasA w₀ xs₀ = 0 → (u₀ = d₀ ∨ u₀ = h₀ ∨ fListHasA u₀ xs₀ = 0) →
      fListSubstA u₀ v₀ (fListSubstA w₀ y₀ (fListSubstA d₀ x₀ (fListSubstA h₀ w₀ xs₀))) =
        fListSubstA w₀ (if y₀ = u₀ then v₀ else y₀)
          (fListSubstA d₀ (if x₀ = u₀ then v₀ else x₀) (fListSubstA h₀ w₀ xs₀))) := by
    have hbody : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        zs 1 ≠ zs 2 → zs 7 ≠ zs 1 → zs 7 ≠ zs 2 → zs 7 ≠ zs 3 → zs 7 ≠ zs 4 →
        zs 7 ≠ zs 5 → zs 7 ≠ zs 6 → fListHasA (zs 7) (zs 0) = 0 →
        (zs 5 = zs 1 ∨ zs 5 = zs 2 ∨ fListHasA (zs 5) (zs 0) = 0) →
        (zs 3 = zs 5 ∧ zs 4 = zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 6) (fListSubstA (zs 1) (zs 6) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) ∨
        (zs 3 = zs 5 ∧ zs 4 ≠ zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 6) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 = zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 6) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 ≠ zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0))))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 5)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 6)))
        (paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 7) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 1))
            (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 2))
              (paDef_eq (paFun_fListHasA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 6) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 6) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))))
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0))))))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦
      forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 8) =
      (((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
      from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 8) =
        ((((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 8) = (((((Fin.last 2).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (3 : Fin 8) = ((((Fin.last 3).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 8) = (((Fin.last 4).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 8) = ((Fin.last 5).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 8) = (Fin.last 6).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    by_cases hxu : x₀ = u₀ <;> by_cases hyu : y₀ = u₀
    · simp only [ite_eq_left hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact h
        · exact absurd hyu hne
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inl ⟨hxu, hyu, h⟩
    · simp only [ite_eq_left hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨_, hy, _⟩ | ⟨_, _, h⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact absurd hy hyu
        · exact h
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inr (Or.inl ⟨hxu, hyu, h⟩)
    · simp only [ite_eq_right hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, h⟩ | ⟨_, hne, _⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact h
        · exact absurd hyu hne
      · intro h; exact Or.inr (Or.inr (Or.inl ⟨hxu, hyu, h⟩))
    · simp only [ite_eq_right hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy, _⟩ | ⟨_, _, h⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact absurd hy hyu
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨hxu, hyu, h⟩))
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw' hudh' ↦ ?_)
    xs d h x y u v w hdh hwd hwh hwx hwy hwu hwv huw hudh
  by_cases hc : c = 0
  · subst hc; simp only [fListSubstA_zero]
  · rw [fConsA_eta hc] at huw' hudh' ⊢
    rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at huw'
    have hudh_tail : u₀ = d₀ ∨ u₀ = h₀ ∨ fListHasA u₀ (fListTailA c) = 0 := by
      rcases hudh' with rfl | rfl | hlu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [fListHasA_cons, bOrA_zero_iff] at hlu
        exact Or.inr (Or.inr hlu.2)
    simp only [fListSubstA_cons]
    congr 1
    · have hau : u₀ = d₀ ∨ u₀ = h₀ ∨ fListHeadA c ≠ u₀ := by
        rcases hudh' with rfl | rfl | hlu
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hlu
          exact Or.inr (Or.inr hlu.1.symm)
      exact ite_seq2_eq hwd' hwx' hwv' huw'.1.symm hau
    · exact ih (fListTailA c) (fListTailA_lt hc) d₀ h₀ x₀ y₀ u₀ v₀ w₀
        hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.2 hudh_tail

private theorem substA_seq2 {d h x y u v w φ : PAM M}
    (hdh : d ≠ h) (hwd : w ≠ d) (hwh : w ≠ h) (hwx : w ≠ x) (hwy : w ≠ y)
    (hwu : w ≠ u) (hwv : w ≠ v) (huw : usesVarA w φ = 0)
    (hudh : u = d ∨ u = h ∨ usesVarA u φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (hbu : hasBoundA u φ = 0) (hbv : hasBoundA v φ = 0) :
    substA u v (substA w y (substA d x (substA h w φ))) =
      substA w (if y = u then v else y)
        (substA d (if x = u then v else x) (substA h w φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ u₀ v₀ w₀ : PAM M,
      d₀ ≠ h₀ → w₀ ≠ d₀ → w₀ ≠ h₀ → w₀ ≠ x₀ → w₀ ≠ y₀ → w₀ ≠ u₀ → w₀ ≠ v₀ →
      usesVarA w₀ φ₀ = 0 → (u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ φ₀ = 0) →
      hasBoundA d₀ φ₀ = 0 → hasBoundA h₀ φ₀ = 0 →
      hasBoundA x₀ φ₀ = 0 → hasBoundA y₀ φ₀ = 0 →
      hasBoundA u₀ φ₀ = 0 → hasBoundA v₀ φ₀ = 0 →
      substA u₀ v₀ (substA w₀ y₀ (substA d₀ x₀ (substA h₀ w₀ φ₀))) =
        substA w₀ (if y₀ = u₀ then v₀ else y₀)
          (substA d₀ (if x₀ = u₀ then v₀ else x₀) (substA h₀ w₀ φ₀))) := by
    have hbody : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        zs 1 ≠ zs 2 → zs 7 ≠ zs 1 → zs 7 ≠ zs 2 → zs 7 ≠ zs 3 → zs 7 ≠ zs 4 →
        zs 7 ≠ zs 5 → zs 7 ≠ zs 6 → usesVarA (zs 7) (zs 0) = 0 →
        (zs 5 = zs 1 ∨ zs 5 = zs 2 ∨ usesVarA (zs 5) (zs 0) = 0) →
        hasBoundA (zs 1) (zs 0) = 0 → hasBoundA (zs 2) (zs 0) = 0 →
        hasBoundA (zs 3) (zs 0) = 0 → hasBoundA (zs 4) (zs 0) = 0 →
        hasBoundA (zs 5) (zs 0) = 0 → hasBoundA (zs 6) (zs 0) = 0 →
        (zs 3 = zs 5 ∧ zs 4 = zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 6) (substA (zs 1) (zs 6) (substA (zs 2) (zs 7) (zs 0)))) ∨
        (zs 3 = zs 5 ∧ zs 4 ≠ zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 4) (substA (zs 1) (zs 6) (substA (zs 2) (zs 7) (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 = zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 6) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7) (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 ≠ zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7) (zs 0))))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 5)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 6)))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 7) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 1))
            (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 2))
              (paDef_eq (paFun_usesVarA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 6) (paFun_proj 0)) (paFun_const 0))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 6)
                    (paFun_substA (paFun_proj 1) (paFun_proj 6) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 4)
                    (paFun_substA (paFun_proj 1) (paFun_proj 6) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 6)
                    (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0)))))))
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 4)
                    (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0))))))))))))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦
      forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 8) =
      (((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
      from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 8) =
        ((((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 8) = (((((Fin.last 2).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (3 : Fin 8) = ((((Fin.last 3).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 8) = (((Fin.last 4).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 8) = ((Fin.last 5).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 8) = (Fin.last 6).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    by_cases hxu : x₀ = u₀ <;> by_cases hyu : y₀ = u₀
    · simp only [ite_eq_left hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact h
        · exact absurd hyu hne
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inl ⟨hxu, hyu, h⟩
    · simp only [ite_eq_left hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨_, hy, _⟩ | ⟨_, _, h⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact absurd hy hyu
        · exact h
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inr (Or.inl ⟨hxu, hyu, h⟩)
    · simp only [ite_eq_right hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, h⟩ | ⟨_, hne, _⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact h
        · exact absurd hyu hne
      · intro h; exact Or.inr (Or.inr (Or.inl ⟨hxu, hyu, h⟩))
    · simp only [ite_eq_right hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy, _⟩ | ⟨_, _, h⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact absurd hy hyu
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨hxu, hyu, h⟩))
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw' hudh'
      hbd' hbh' hbx' hby' hbu' hbv' ↦ ?_)
    φ d h x y u v w hdh hwd hwh hwx hwy hwu hwv huw hudh hbd hbh hbx hby hbu hbv
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · simp only [substA_of_fTag_zero hz]
  · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huw'
    have ha1 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg1A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.1.symm)
    have ha2 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg2A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.2.symm)
    rw [heq]; simp only [substA_eq]
    exact congrArg₂ fEqA (ite_seq2_eq hwd' hwx' hwv' huw'.1.symm ha1)
      (ite_seq2_eq hwd' hwx' hwv' huw'.2.symm ha2)
  · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huw'
    have ha1 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg1A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.1.symm)
    have ha2 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg2A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.2.symm)
    rw [hmem]; simp only [substA_mem]
    exact congrArg₂ fMemA (ite_seq2_eq hwd' hwx' hwv' huw'.1.symm ha1)
      (ite_seq2_eq hwd' hwx' hwv' huw'.2.symm ha2)
  · rw [hpred, usesVarA_pred] at huw'
    have hudh_p : u₀ = d₀ ∨ u₀ = h₀ ∨ fListHasA u₀ (fArg2A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hpred, usesVarA_pred] at hu; exact Or.inr (Or.inr hu)
    rw [hpred]; simp only [substA_pred]
    congr 1
    exact fListSubstA_seq2 hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw' hudh_p
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, usesVarA_imp, bOrA_zero_iff] at huw'
    rw [himp, hasBoundA_imp, bOrA_zero_iff] at hbd' hbh' hbx' hby' hbu' hbv'
    have hudh1 : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ (fArg1A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact Or.inr (Or.inr hu.1)
    have hudh2 : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ (fArg2A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact Or.inr (Or.inr hu.2)
    rw [himp]; simp only [substA_imp]
    rw [ih _ hlt1 d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.1 hudh1
          hbd'.1 hbh'.1 hbx'.1 hby'.1 hbu'.1 hbv'.1,
        ih _ hlt2 d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.2 hudh2
          hbd'.2 hbh'.2 hbx'.2 hby'.2 hbu'.2 hbv'.2]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huw'
    rw [hall, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbd' hbh' hbx' hby' hbu' hbv'
    have hudh2 : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ (fArg2A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hall, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hu; exact Or.inr (Or.inr hu.2)
    rw [hall]; simp only [substA_all, ite_eq_right hbh'.1.symm, ite_eq_right hbd'.1.symm,
      ite_eq_right huw'.1.symm, ite_eq_right hbu'.1.symm]
    congr 1
    exact ih _ hlt2 d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.2 hudh2
      hbd'.2 hbh'.2 hbx'.2 hby'.2 hbu'.2 hbv'.2

theorem substA_subst2A {d h x y u v φ : PAM M}
    (hdh : d ≠ h) (hudh : u = d ∨ u = h ∨ usesVarA u φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (hbu : hasBoundA u φ = 0) (hbv : hasBoundA v φ = 0) :
    substA u v (subst2A d h x y φ) =
      subst2A d h (if x = u then v else x) (if y = u then v else y) φ := by
  let W := max (freshVarA φ) (max (max d h) (max (max x y) (max u v)) + 1)
  have huW : usesVarA W φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hWm : max (max d h) (max (max x y) (max u v)) < W :=
    lt_of_lt_of_le (lt_succ_self_pam _) (le_max_right _ _)
  have hWd : W ≠ d :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hWm)).symm
  have hWh : W ≠ h :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hWm)).symm
  have hWx : W ≠ x := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWy : W ≠ y := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWu : W ≠ u := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  have hWv : W ≠ v := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  have hWx' : W ≠ if x = u then v else x := by split_ifs <;> [exact hWv; exact hWx]
  have hWy' : W ≠ if y = u then v else y := by split_ifs <;> [exact hWv; exact hWy]
  have hbx' : hasBoundA (if x = u then v else x) φ = 0 := by split_ifs <;> [exact hbv; exact hbx]
  have hby' : hasBoundA (if y = u then v else y) φ = 0 := by split_ifs <;> [exact hbv; exact hby]
  rw [subst2A_eq_pivot hdh hWd hWh hWx hWy huW hbd hbh hbx hby,
      subst2A_eq_pivot hdh hWd hWh hWx' hWy' huW hbd hbh hbx' hby']
  exact substA_seq2 hdh hWd hWh hWx hWy hWu hWv huW hudh hbd hbh hbx hby hbu hbv

theorem ndProvA_subst2A_leibniz {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (Γ d h x₁ y₁ x₂ y₂ φ : PAM M)
    (hdh : d ≠ h)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx1 : hasBoundA x₁ φ = 0) (hby1 : hasBoundA y₁ φ = 0)
    (hbx2 : hasBoundA x₂ φ = 0) (hby2 : hasBoundA y₂ φ = 0) :
    NDProvA Ax Γ (fImpA (fEqA x₁ x₂) (fImpA (fEqA y₁ y₂)
      (fImpA (subst2A d h x₁ y₁ φ) (subst2A d h x₂ y₂ φ)))) := by
  let W := max (freshVarA φ) (max (max d h) (max (max x₁ y₁) (max x₂ y₂)) + 1)
  have huW : usesVarA W φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hbW : hasBoundA W φ = 0 := hasBoundA_eq_zero_of_usesVarA huW
  have hWm : max (max d h) (max (max x₁ y₁) (max x₂ y₂)) < W :=
    lt_of_lt_of_le (lt_succ_self_pam _) (le_max_right _ _)
  have hWd : W ≠ d :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hWm)).symm
  have hWh : W ≠ h :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hWm)).symm
  have hWx1 : W ≠ x₁ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWy1 : W ≠ y₁ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWx2 : W ≠ x₂ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  have hWy2 : W ≠ y₂ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  rw [subst2A_eq_pivot hdh hWd hWh hWx1 hWy1 huW hbd hbh hbx1 hby1,
      subst2A_eq_pivot hdh hWd hWh hWx2 hWy2 huW hbd hbh hbx2 hby2]
  let φ₁ := substA h W φ
  have hleib1 : NDProvA Ax (fConsA (fEqA x₁ x₂) 0)
      (fImpA (substA d x₁ φ₁) (substA d x₂ φ₁)) := by
    have hl := ndProvA_leibniz hAx (fConsA (fEqA x₁ x₂) 0) d x₁ x₂ φ₁
      (by simp only [φ₁, hasBoundA_substA, hbd])
      (by simp only [φ₁, hasBoundA_substA, hbx1])
      (by simp only [φ₁, hasBoundA_substA, hbx2])
    exact ndProvA_impE hl (ndProvA_hyp (ctxMemA_head _ 0))
  have hfrW : CtxFreshA W (fConsA (fEqA x₁ x₂) 0) := by
    rw [ctxFreshA_cons_iff]
    refine ⟨?_, ctxFreshA_zero _⟩
    simp [hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, hWx1, hWx2]
  have hstep1 : NDProvA Ax (fConsA (fEqA x₁ x₂) 0)
      (fImpA (substA W y₁ (substA d x₁ φ₁)) (substA W y₁ (substA d x₂ φ₁))) := by
    have hs := ndProvA_substAtom hAx hfrW (x := W) (y := y₁)
      (by simp only [φ₁, hasBoundA_imp, hasBoundA_substA, bOrA_zero_iff]; exact ⟨hbW, hbW⟩)
      (by simp only [φ₁, hasBoundA_imp, hasBoundA_substA, bOrA_zero_iff]; exact ⟨hby1, hby1⟩)
      hleib1
    simpa only [substA_imp] using hs
  have hstep2 : NDProvA Ax (fConsA (fEqA y₁ y₂) 0)
      (fImpA (substA W y₁ (substA d x₂ φ₁)) (substA W y₂ (substA d x₂ φ₁))) := by
    have hl := ndProvA_leibniz hAx (fConsA (fEqA y₁ y₂) 0) W y₁ y₂ (substA d x₂ φ₁)
      (by simp only [φ₁, hasBoundA_substA, hbW])
      (by simp only [φ₁, hasBoundA_substA, hby1])
      (by simp only [φ₁, hasBoundA_substA, hby2])
    exact ndProvA_impE hl (ndProvA_hyp (ctxMemA_head _ 0))
  refine ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))
  let Δ := fConsA (substA W y₁ (substA d x₁ φ₁))
    (fConsA (fEqA y₁ y₂) (fConsA (fEqA x₁ x₂) Γ))
  have hdx : CtxSubsetA (fConsA (fEqA x₁ x₂) 0) Δ := by
    intro χ hχ
    rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact ctxMemA_tail (ctxMemA_tail (ctxMemA_head _ Γ))
    · exact False.elim ((ctxMemA_zero_iff χ).mp h0)
  have hdy : CtxSubsetA (fConsA (fEqA y₁ y₂) 0) Δ := by
    intro χ hχ
    rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact ctxMemA_tail (ctxMemA_head _ _)
    · exact False.elim ((ctxMemA_zero_iff χ).mp h0)
  have hm1 := ndProvA_impE (ndProvA_weaken hdx hstep1) (ndProvA_hyp (ctxMemA_head _ _))
  exact ndProvA_impE (ndProvA_weaken hdy hstep2) hm1

end Subst2A

/-! ## 3. Predicate-Atom Instantiation `instPredA` and `NDProvA.eqPred` Discharge -/

section InstPredA

variable {M : Type} [PAStructure M] [PAModel M]

def instPredStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  let pIdx := (mUnpair (mUnpair arg).1).1
  let d := (mUnpair (mUnpair (mUnpair arg).1).2).1
  let h := (mUnpair (mUnpair (mUnpair arg).1).2).2
  let tmpl := (mUnpair arg).2
  (fTagA c = 0 ∧ res = fBotA M) ∨
  (fTagA c = 1 ∧ res = fEqA (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 2 ∧ res = fMemA (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 3 ∧ res = if fArg1A c = pIdx then
    subst2A d h (fListGetA (fArg2A c) 0) (fListGetA (fArg2A c) 1) tmpl else c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧ res = fAllA (fArg1A c) r₁)

theorem instPredStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : instPredStep L₁ c arg res) : instPredStep L₂ c arg res := by
  dsimp only [instPredStep] at h ⊢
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

theorem instPredStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : instPredStep L₁ c arg r₁) (h2 : instPredStep L₂ c arg r₂) : r₁ = r₂ := by
  dsimp only [instPredStep] at h1 h2
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ |
      ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | (exfalso; have heq := ht1.symm.trans ht2;
     first
     | exact pne01 heq | exact pne01 heq.symm | exact pne02 heq | exact pne02 heq.symm
     | exact pne03 heq | exact pne03 heq.symm | exact pne04 heq | exact pne04 heq.symm
     | exact pne05 heq | exact pne05 heq.symm | exact pne12 heq | exact pne12 heq.symm
     | exact pne13 heq | exact pne13 heq.symm | exact pne14 heq | exact pne14 heq.symm
     | exact pne15 heq | exact pne15 heq.symm | exact pne23 heq | exact pne23 heq.symm
     | exact pne24 heq | exact pne24 heq.symm | exact pne25 heq | exact pne25 heq.symm
     | exact pne34 heq | exact pne34 heq.symm | exact pne35 heq | exact pne35 heq.symm
     | exact pne45 heq | exact pne45 heq.symm)
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂])
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.2 ha₁ hb₁])

noncomputable def instPredSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := instPredStep
  mono := instPredStep_mono
  det := instPredStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hpIdx := paFun_mUnpair_fst (paFun_mUnpair_fst hfa)
    have hd := paFun_mUnpair_fst (paFun_mUnpair_snd (paFun_mUnpair_fst hfa))
    have hh := paFun_mUnpair_snd (paFun_mUnpair_snd (paFun_mUnpair_fst hfa))
    have htmpl := paFun_mUnpair_snd hfa
    have hsub2 := paFun_subst2A hd hh
      (paFun_fListGetA ha2 (paFun_const 0)) (paFun_fListGetA ha2 (paFun_const 1)) htmpl
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1))
      (paDef_eq hfr (paFun_fEqA ha1 ha2))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2))
      (paDef_eq hfr (paFun_fMemA ha1 ha2))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_or
        (paDef_and (paDef_eq ha1 hpIdx) (paDef_eq hfr hsub2))
        (paDef_and (paDef_not (paDef_eq ha1 hpIdx)) (paDef_eq hfr hfc)))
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
          (paFun_fAllA (paFun_weaken ha1) (paFun_proj (Fin.last 3))))))
    refine paDefN_congr (fun xs ↦ ?_)
      (paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5)))))
    dsimp only [instPredStep]
    refine or_congr_right (or_congr_right (or_congr_right (or_congr_left ?_)))
    refine and_congr_right fun _ ↦ ?_
    split_ifs with he
    · constructor
      · rintro (⟨_, hr⟩ | ⟨hne, _⟩) <;> [exact hr; exact absurd he hne]
      · intro hr; exact Or.inl ⟨he, hr⟩
    · constructor
      · rintro (⟨heq, _⟩ | ⟨_, hr⟩) <;> [exact absurd heq he; exact hr]
      · intro hr; exact Or.inr ⟨he, hr⟩
  step_ex c arg ih := by
    let pIdx := (mUnpair (mUnpair arg).1).1
    let d := (mUnpair (mUnpair (mUnpair arg).1).2).1
    let h := (mUnpair (mUnpair (mUnpair arg).1).2).2
    let tmpl := (mUnpair arg).2
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg (fBotA M) (Or.inl ⟨ht,
          rfl⟩)
      exact ⟨n, a, d', res, htr, hb⟩
    · obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg
          (fEqA (fArg1A c) (fArg2A c)) (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d', res, htr, hb⟩
    · obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg
          (fMemA (fArg1A c) (fArg2A c)) (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d', res, htr, hb⟩
    · let val := if fArg1A c = pIdx then
        subst2A d h (fListGetA (fArg2A c) 0) (fListGetA (fArg2A c) 1) tmpl else c
      obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg val
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d', res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := instPredStep) instPredStep_mono ht1 hl1 ht2 hl2 c arg
          (fImpA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d', res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := instPredStep) instPredStep_mono ht1 hl1 c arg
          (fAllA (fArg1A c) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d', res, htr, hb⟩

/-- Instantiate predicate atom `fPredA pIdx xs` with `subst2A d h (fListGetA xs 0) (fListGetA xs 1)
tmpl`. -/
noncomputable def instPredA (pIdx d h tmpl φ : PAM M) : PAM M :=
  (instPredSpec M).eval φ (mPair (mPair pIdx (mPair d h)) tmpl)

theorem paFun_instPredA {k : ℕ} {fp fd fh ftmpl fφ : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hd : PAFunN k fd) (hh : PAFunN k fh) (htmpl : PAFunN k ftmpl)
    (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ instPredA (fp xs) (fd xs) (fh xs) (ftmpl xs) (fφ xs)) :=
  (instPredSpec M).paFun_app hφ (paFun_mPair (paFun_mPair hp (paFun_mPair hd hh)) htmpl)

@[simp] theorem instPredA_of_fTag_zero {pIdx d h tmpl φ : PAM M} (hz : fTagA φ = 0) :
    instPredA pIdx d h tmpl φ = fBotA M := by
  have hs := (instPredSpec M).spec φ (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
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

@[simp] theorem instPredA_bot (pIdx d h tmpl : PAM M) :
    instPredA pIdx d h tmpl (fBotA M) = fBotA M :=
  instPredA_of_fTag_zero fTagA_zero

@[simp] theorem instPredA_eq (pIdx d h tmpl x y : PAM M) :
    instPredA pIdx d h tmpl (fEqA x y) = fEqA x y := by
  have hs := (instPredSpec M).spec (fEqA x y) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · rw [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem instPredA_mem (pIdx d h tmpl x y : PAM M) :
    instPredA pIdx d h tmpl (fMemA x y) = fMemA x y := by
  have hs := (instPredSpec M).spec (fMemA x y) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_one] using ht))
  · rw [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem instPredA_pred (pIdx d h tmpl i xs : PAM M) :
    instPredA pIdx d h tmpl (fPredA i xs) =
      if i = pIdx then subst2A d h (fListGetA xs 0) (fListGetA xs 1) tmpl else fPredA i xs := by
  have hs := (instPredSpec M).spec (fPredA i xs) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · simp only [mUnpair_mPair, fArg1A_pred, fArg2A_pred] at hr
    exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem instPredA_imp (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fImpA φ ψ) =
      fImpA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  have hs := (instPredSpec M).spec (fImpA φ ψ) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht,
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

@[simp] theorem instPredA_all (pIdx d h tmpl x φ : PAM M) :
    instPredA pIdx d h tmpl (fAllA x φ) = fAllA x (instPredA pIdx d h tmpl φ) := by
  have hs := (instPredSpec M).spec (fAllA x φ) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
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

@[simp] theorem instPredA_neg (pIdx d h tmpl φ : PAM M) :
    instPredA pIdx d h tmpl (fNegA φ) = fNegA (instPredA pIdx d h tmpl φ) := by
  simp only [fNegA, instPredA_imp, instPredA_bot]

@[simp] theorem instPredA_and (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fAndA φ ψ) =
      fAndA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  simp only [fAndA, instPredA_neg, instPredA_imp]

@[simp] theorem instPredA_or (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fOrA φ ψ) =
      fOrA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  simp only [fOrA, instPredA_neg, instPredA_imp]

@[simp] theorem instPredA_iff (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fIffA φ ψ) =
      fIffA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  simp only [fIffA, instPredA_and, instPredA_imp]

@[simp] theorem instPredA_ex (pIdx d h tmpl x φ : PAM M) :
    instPredA pIdx d h tmpl (fExA x φ) = fExA x (instPredA pIdx d h tmpl φ) := by
  simp only [fExA, instPredA_neg, instPredA_all]

theorem instPredA_zfAxA {pIdx d h tmpl A : PAM M} (hA : ZFAxA A) :
    ZFAxA (instPredA pIdx d h tmpl A) := by
  rcases hA with rfl | ⟨φ, rfl⟩ | rfl | rfl | rfl
  · simp only [foAxExtA, instPredA_imp, instPredA_all, instPredA_and, instPredA_mem, instPredA_eq]
    exact Or.inl rfl
  · simp only [foAxRepA, foAxRepRhsA, instPredA_imp, instPredA_all, instPredA_ex,
      instPredA_and, instPredA_mem, instPredA_eq]
    exact Or.inr (Or.inl ⟨instPredA pIdx d h tmpl φ, rfl⟩)
  · simp only [foAxPowA, instPredA_ex, instPredA_all, instPredA_imp, instPredA_mem]
    exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [foAxUniA, instPredA_ex, instPredA_all, instPredA_imp, instPredA_and, instPredA_mem]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · simp only [foAxInfA, foAxInfSingletonA, instPredA_ex, instPredA_and, instPredA_mem,
      instPredA_all, instPredA_imp, instPredA_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem hasBoundA_instPredA {v pIdx d h tmpl φ : PAM M} (hbt : hasBoundA v tmpl = 0) :
    hasBoundA v (instPredA pIdx d h tmpl φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ p₀ d₀ h₀ t₀ : PAM M,
      hasBoundA v₀ t₀ = 0 → hasBoundA v₀ (instPredA p₀ d₀ h₀ t₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 6 (fun zs : Fin 6 → PAM M ↦
        hasBoundA (zs 1) (zs 5) = 0 →
        hasBoundA (zs 1) (instPredA (zs 2) (zs 3) (zs 4) (zs 5) (zs 0)) =
          hasBoundA (zs 1) (zs 0)) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 5)) (paFun_const 0))
        (paDef_eq
          (paFun_hasBoundA (paFun_proj 1)
            (paFun_instPredA (paFun_proj 2) (paFun_proj 3) (paFun_proj 4) (paFun_proj 5)
              (paFun_proj 0)))
          (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦
      ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))
    refine forall_congr' fun v₀ ↦ forall_congr' fun p₀ ↦ forall_congr' fun d₀ ↦
      forall_congr' fun h₀ ↦ forall_congr' fun t₀ ↦ ?_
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
  refine strong_ind1 hdef (fun c ih v₀ p₀ d₀ h₀ t₀ hbt' ↦ ?_) φ v pIdx d h tmpl hbt
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [instPredA_of_fTag_zero hz, hasBoundA_of_fTag_le_three (Or.inl hz), hasBoundA_bot]
  · rw [heq, instPredA_eq]
  · rw [hmem, instPredA_mem]
  · rw [hpred, instPredA_pred]
    split_ifs
    · rw [hasBoundA_subst2A, hbt', hasBoundA_pred]
    · rfl
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, instPredA_imp, hasBoundA_imp, hasBoundA_imp,
      ih _ hlt1 v₀ p₀ d₀ h₀ t₀ hbt', ih _ hlt2 v₀ p₀ d₀ h₀ t₀ hbt']
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, instPredA_all, hasBoundA_all, hasBoundA_all, ih _ hlt2 v₀ p₀ d₀ h₀ t₀ hbt']

theorem fListLenA_lt_two_of_ne {xs : PAM M} (hxs : xs ≠ 0) (htl : fListTailA xs ≠ 0) :
    (0 : PAM M) < fListLenA xs ∧ (1 : PAM M) < fListLenA xs := by
  rw [fConsA_eta hxs, fListLenA_cons]
  have h0 : (0 : PAM M) < fListLenA (fListTailA xs) + 1 := by
    rw [lt_add_one_iff_le]; exact zero_le_pam _
  have hlen : (fListLenA (fListTailA xs) + 1) = (fListLenA (fListTailA (fListTailA xs)) + 1) + 1 :=
    by
    conv_lhs => rw [fConsA_eta htl, fListLenA_cons]
  have h1 : (1 : PAM M) < fListLenA (fListTailA xs) + 1 := by
    rw [hlen]
    refine lt_of_lt_of_le (lt_succ_self_pam (1 : PAM M)) ?_
    have : (1 : PAM M) + 1 = (0 + 1) + 1 := by ring
    rw [this]
    exact add_le_add_pam (add_le_add_pam (zero_le_pam _) le_rfl) le_rfl
  exact ⟨h0, h1⟩

theorem fListGetA_ne_of_fListHasA_zero {v xs : PAM M}
    (hxs : xs ≠ 0) (htl : fListTailA xs ≠ 0) (hv : fListHasA v xs = 0) :
    v ≠ fListGetA xs 0 ∧ v ≠ fListGetA xs 1 := by
  rw [fConsA_eta hxs] at hv ⊢
  rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hv
  rw [fListGetA_cons_zero, fListGetA_cons_one]
  refine ⟨hv.1, ?_⟩
  have hv2 := hv.2
  rw [fConsA_eta htl] at hv2 ⊢
  rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hv2
  rw [fListGetA_cons_zero]
  exact hv2.1

def predLenBadStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2) ∧ res = 0) ∨
  (fTagA c = 3 ∧ res = if fArg1A c = arg then
    (if fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0 then 1 else 0) else 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧ res = bOrA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧ res = r₁)

theorem predLenBadStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : predLenBadStep L₁ c arg res) : predLenBadStep L₂ c arg res := by
  rcases h with h02 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h02
  · exact Or.inr (Or.inl h3)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr ⟨h5, res, hm _ _ _ hlt.2 hr₁, rfl⟩))

private theorem tag02_disj {t : PAM M} (h : t = 0 ∨ t = 1 ∨ t = 2) {k : ℕ}
    (hk : t = ((k : ℕ) : PAM M)) (h3 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2) : False := by
  rcases h with rfl | rfl | rfl
  · exact h3.1 (natCast_inj_pam.mp (by simpa only [Nat.cast_zero] using hk.symm))
  · exact h3.2.1 (natCast_inj_pam.mp (by simpa only [Nat.cast_one] using hk.symm))
  · exact h3.2.2 (natCast_inj_pam.mp (by simpa only [Nat.cast_ofNat] using hk.symm))

theorem predLenBadStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : predLenBadStep L₁ c arg r₁) (h2 : predLenBadStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩
  · rfl
  · exact False.elim (tag02_disj ht1 (k := 3) (by simpa only [Nat.cast_ofNat] using ht2)
      (by decide))
  · exact False.elim (tag02_disj ht1 (k := 4) (by simpa only [Nat.cast_ofNat] using ht2)
      (by decide))
  · exact False.elim (tag02_disj ht1 (k := 5) (by simpa only [Nat.cast_ofNat] using ht2)
      (by decide))
  · exact False.elim (tag02_disj ht2 (k := 3) (by simpa only [Nat.cast_ofNat] using ht1)
      (by decide))
  · rfl
  · exact False.elim (pne34 (ht1.symm.trans ht2))
  · exact False.elim (pne35 (ht1.symm.trans ht2))
  · exact False.elim (tag02_disj ht2 (k := 4) (by simpa only [Nat.cast_ofNat] using ht1)
      (by decide))
  · exact False.elim (pne34 (ht2.symm.trans ht1))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1))
    rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂]
  · exact False.elim (pne45 (ht1.symm.trans ht2))
  · exact False.elim (tag02_disj ht2 (k := 5) (by simpa only [Nat.cast_ofNat] using ht1)
      (by decide))
  · exact False.elim (pne35 (ht2.symm.trans ht1))
  · exact False.elim (pne45 (ht2.symm.trans ht1))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1))
    exact hd _ _ _ _ hlt.2 ha₁ hb₁

noncomputable def predLenBadSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := predLenBadStep
  mono := predLenBadStep_mono
  det := predLenBadStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd02 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1)) (paDef_eq htag (paFun_const 2))))
      (paDef_eq hfr (paFun_const 0))
    have hshort :=
      paDef_or (paDef_eq ha2 (paFun_const 0)) (paDef_eq (paFun_fListTailA ha2) (paFun_const 0))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_or
        (paDef_and (paDef_eq ha1 hfa)
          (paDef_or
            (paDef_and hshort (paDef_eq hfr (paFun_const 1)))
            (paDef_and (paDef_not hshort) (paDef_eq hfr (paFun_const 0)))))
        (paDef_and (paDef_not (paDef_eq ha1 hfa)) (paDef_eq hfr (paFun_const 0))))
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
            (paFun_bOrA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_or hd02 (paDef_or hd3 (paDef_or hd4 hd5)))
    dsimp only [predLenBadStep]
    refine or_congr_right (or_congr_left (and_congr_right fun _ ↦ ?_))
    split_ifs with he hs
    · constructor
      · rintro (⟨_, (⟨_, h⟩ | ⟨hns, _⟩)⟩ | ⟨hne, _⟩)
        · exact h
        · exact absurd hs hns
        · exact absurd he hne
      · intro h; exact Or.inl ⟨he, Or.inl ⟨hs, h⟩⟩
    · constructor
      · rintro (⟨_, (⟨hs', _⟩ | ⟨_, h⟩)⟩ | ⟨hne, _⟩)
        · exact absurd hs' hs
        · exact h
        · exact absurd he hne
      · intro h; exact Or.inl ⟨he, Or.inr ⟨hs, h⟩⟩
    · constructor
      · rintro (⟨heq, _⟩ | ⟨_, h⟩)
        · exact absurd heq he
        · exact h
      · intro h; exact Or.inr ⟨he, h⟩
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg 0 (Or.inl ⟨Or.inl ht,
          rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg 0
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg 0
          (Or.inl ⟨Or.inr (Or.inr ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · let val : PAM M := if fArg1A c = arg then
        (if fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0 then 1 else 0) else 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg val
          (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := predLenBadStep) predLenBadStep_mono ht1 hl1 ht2 hl2 c arg
          (bOrA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := predLenBadStep) predLenBadStep_mono ht1 hl1 c arg
          r1 hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Returns `0` iff every `fPredA pIdx xs` subformula of `φ` has length `≥ 2` (`xs ≠ 0 ∧ fListTailA
xs ≠ 0`). -/
noncomputable def predLenBadA (pIdx φ : PAM M) : PAM M :=
  (predLenBadSpec M).eval φ pIdx

theorem paFun_predLenBadA {k : ℕ} {fp fφ : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ predLenBadA (fp xs) (fφ xs)) :=
  (predLenBadSpec M).paFun_app hφ hp

@[simp] theorem predLenBadA_of_fTag_zero {pIdx φ : PAM M} (hz : fTagA φ = 0) :
    predLenBadA pIdx φ = 0 := by
  have hs := (predLenBadSpec M).spec φ pIdx
  unfold predLenBadA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_bot (pIdx : PAM M) : predLenBadA pIdx (fBotA M) = 0 :=
  predLenBadA_of_fTag_zero fTagA_zero

@[simp] theorem predLenBadA_eq (pIdx x y : PAM M) : predLenBadA pIdx (fEqA x y) = 0 := by
  have hs := (predLenBadSpec M).spec (fEqA x y) pIdx
  unfold predLenBadA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_mem (pIdx x y : PAM M) : predLenBadA pIdx (fMemA x y) = 0 := by
  have hs := (predLenBadSpec M).spec (fMemA x y) pIdx
  unfold predLenBadA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_pred (pIdx i xs : PAM M) :
    predLenBadA pIdx (fPredA i xs) =
      if i = pIdx then (if xs = 0 ∨ fListTailA xs = 0 then 1 else 0) else 0 := by
  have hs := (predLenBadSpec M).spec (fPredA i xs) pIdx
  unfold predLenBadA
  rcases hs with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (tag02_disj ht (k := 3) (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by decide))
  · simp only [fArg1A_pred, fArg2A_pred] at hr; exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_imp (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fImpA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  have hs := (predLenBadSpec M).spec (fImpA φ ψ) pIdx
  unfold predLenBadA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag02_disj ht (k := 4) (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by decide))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_all (pIdx x φ : PAM M) :
    predLenBadA pIdx (fAllA x φ) = predLenBadA pIdx φ := by
  have hs := (predLenBadSpec M).spec (fAllA x φ) pIdx
  unfold predLenBadA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag02_disj ht (k := 5) (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by decide))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [hr, hr1]

theorem predLenBadA_bit (pIdx φ : PAM M) :
    predLenBadA pIdx φ = 0 ∨ predLenBadA pIdx φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ p₀ : PAM M,
      predLenBadA p₀ φ₀ = 0 ∨ predLenBadA p₀ φ₀ = 1) := by
    have hbody : PADefN 2 (fun zs : Fin 2 → PAM M ↦
        predLenBadA (zs 1) (zs 0) = 0 ∨ predLenBadA (zs 1) (zs 0) = 1) :=
      paDef_or
        (paDef_eq (paFun_predLenBadA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_predLenBadA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun p₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih p₀ ↦ ?_) φ pIdx
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [predLenBadA_of_fTag_zero hz]; exact Or.inl rfl
  · rw [heq, predLenBadA_eq]; exact Or.inl rfl
  · rw [hmem, predLenBadA_mem]; exact Or.inl rfl
  · rw [hpred, predLenBadA_pred]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, predLenBadA_imp]
    rcases ih _ hlt1 p₀ with h1 | h1 <;> rcases ih _ hlt2 p₀ with h2 | h2 <;>
      simp [bOrA, h1, h2, one_ne_zero_pam]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, predLenBadA_all]
    exact ih _ hlt2 p₀

@[simp] theorem predLenBadA_neg (pIdx φ : PAM M) :
    predLenBadA pIdx (fNegA φ) = predLenBadA pIdx φ := by
  simp only [fNegA, predLenBadA_imp, predLenBadA_bot]
  rcases predLenBadA_bit pIdx φ with h | h <;> simp [bOrA, h, one_ne_zero_pam]

@[simp] theorem predLenBadA_and (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fAndA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  simp only [fAndA, predLenBadA_neg, predLenBadA_imp]

@[simp] theorem predLenBadA_or (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fOrA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  simp only [fOrA, predLenBadA_neg, predLenBadA_imp]

@[simp] theorem predLenBadA_iff (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fIffA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  simp only [fIffA, predLenBadA_and, predLenBadA_imp]
  rcases predLenBadA_bit pIdx φ with h1 | h1 <;> rcases predLenBadA_bit pIdx ψ with h2 | h2 <;>
    simp [bOrA, h1, h2, one_ne_zero_pam]

@[simp] theorem predLenBadA_ex (pIdx x φ : PAM M) :
    predLenBadA pIdx (fExA x φ) = predLenBadA pIdx φ := by
  simp only [fExA, predLenBadA_neg, predLenBadA_all]

private theorem hasBoundA_of_hygiene {w d h tmpl B : PAM M}
    (hw : w < B) (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (hTmpl : ∀ z : PAM M, z < B → z ≠ d → z ≠ h → usesVarA z tmpl = 0) :
    hasBoundA w tmpl = 0 := by
  by_cases hwd : w = d
  · rwa [hwd]
  · by_cases hwh : w = h
    · rwa [hwh]
    · exact hasBoundA_eq_zero_of_usesVarA (hTmpl w hw hwd hwh)

theorem hasFreeA_instPredA_eq_zero {v pIdx d h tmpl B φ : PAM M}
    (hdh : d ≠ h) (hvB : v < B)
    (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < B → w ≠ d → w ≠ h → usesVarA w tmpl = 0)
    (hBad : predLenBadA pIdx φ = 0)
    (hPhi : ∀ w : PAM M, B ≤ w → usesVarA w φ = 0)
    (hfr : hasFreeA v φ = 0) :
    hasFreeA v (instPredA pIdx d h tmpl φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ p₀ d₀ h₀ t₀ B₀ : PAM M,
      d₀ ≠ h₀ → v₀ < B₀ → hasBoundA d₀ t₀ = 0 → hasBoundA h₀ t₀ = 0 →
      (∀ w : PAM M, w < B₀ → w ≠ d₀ → w ≠ h₀ → usesVarA w t₀ = 0) →
      predLenBadA p₀ φ₀ = 0 →
      (∀ w : PAM M, B₀ ≤ w → usesVarA w φ₀ = 0) →
      hasFreeA v₀ φ₀ = 0 →
      hasFreeA v₀ (instPredA p₀ d₀ h₀ t₀ φ₀) = 0) := by
    have hTmplDef : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        ∀ w : PAM M, w < zs 6 → w ≠ zs 3 → w ≠ zs 4 → usesVarA w (zs 5) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_lt (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 6)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 3))))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 4))))
            (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 5)))
              (paFun_const 0))))))
      simp only [Fin.snoc_last]; rfl
    have hPhiDef : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        ∀ w : PAM M, zs 6 ≤ w → usesVarA w (zs 0) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_le (paFun_weaken (paFun_proj 6)) (paFun_proj (Fin.last 7)))
          (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 0)))
            (paFun_const 0))))
      simp only [Fin.snoc_last]; rfl
    have hbody : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        zs 3 ≠ zs 4 → zs 1 < zs 6 →
        hasBoundA (zs 3) (zs 5) = 0 → hasBoundA (zs 4) (zs 5) = 0 →
        (∀ w : PAM M, w < zs 6 → w ≠ zs 3 → w ≠ zs 4 → usesVarA w (zs 5) = 0) →
        predLenBadA (zs 2) (zs 0) = 0 →
        (∀ w : PAM M, zs 6 ≤ w → usesVarA w (zs 0) = 0) →
        hasFreeA (zs 1) (zs 0) = 0 →
        hasFreeA (zs 1) (instPredA (zs 2) (zs 3) (zs 4) (zs 5) (zs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 4)))
        (paDef_imp (paDef_lt (paFun_proj 1) (paFun_proj 6))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 5)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 5)) (paFun_const 0))
        (paDef_imp hTmplDef
        (paDef_imp (paDef_eq (paFun_predLenBadA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp hPhiDef
        (paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_hasFreeA (paFun_proj 1)
              (paFun_instPredA (paFun_proj 2) (paFun_proj 3) (paFun_proj 4) (paFun_proj 5)
                (paFun_proj 0)))
            (paFun_const 0)))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody))))))
    refine forall_congr' fun v₀ ↦ forall_congr' fun p₀ ↦ forall_congr' fun d₀ ↦
      forall_congr' fun h₀ ↦ forall_congr' fun t₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 7) =
      ((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc,
      show (1 : Fin 7) = (((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (2 : Fin 7) = ((((Fin.last 2).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 7) = (((Fin.last 3).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi₀ hfr₀ ↦
    ?_)
    φ v pIdx d h tmpl B hdh hvB hbd hbh hTmpl hBad hPhi hfr
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [instPredA_of_fTag_zero hz, hasFreeA_bot]
  · rw [heq, instPredA_eq]; rwa [heq] at hfr₀
  · rw [hmem, instPredA_mem]; rwa [hmem] at hfr₀
  · rw [hpred, instPredA_pred]
    by_cases hp : fArg1A c = p₀
    · rw [ite_eq_left hp]
      rw [hpred, predLenBadA_pred, ite_eq_left hp] at hBad₀
      have hnot : ¬ (fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0) := by
        intro hbad
        rw [ite_eq_left hbad] at hBad₀
        exact one_ne_zero_pam hBad₀
      have hxs : fArg2A c ≠ 0 := fun hz ↦ hnot (Or.inl hz)
      have htl : fListTailA (fArg2A c) ≠ 0 := fun hz ↦ hnot (Or.inr hz)
      rw [hpred, hasFreeA_pred] at hfr₀
      obtain ⟨hne0, hne1⟩ := fListGetA_ne_of_fListHasA_zero hxs htl hfr₀
      have hlt0 : fListGetA (fArg2A c) 0 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).1 rfl
      have hlt1 : fListGetA (fArg2A c) 1 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).2 rfl
      have hb0 := hasBoundA_of_hygiene hlt0 hbd₀ hbh₀ hTmpl₀
      have hb1 := hasBoundA_of_hygiene hlt1 hbd₀ hbh₀ hTmpl₀
      have hft : hasFreeA v₀ t₀ = 0 ∨ v₀ = d₀ ∨ v₀ = h₀ := by
        by_cases hvd : v₀ = d₀
        · exact Or.inr (Or.inl hvd)
        · by_cases hvh : v₀ = h₀
          · exact Or.inr (Or.inr hvh)
          · exact Or.inl (hasFreeA_eq_zero_of_usesVarA (hTmpl₀ v₀ hv₀ hvd hvh))
      exact hasFreeA_subst2A_ne hne0 hne1 hft hb0 hb1
    · rw [ite_eq_right hp]; rwa [hpred] at hfr₀
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, predLenBadA_imp, bOrA_zero_iff] at hBad₀
    rw [himp, hasFreeA_imp, bOrA_zero_iff] at hfr₀
    have hPhi1 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg1A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.1
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.2
    rw [himp, instPredA_imp, hasFreeA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt1 v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.1 hPhi1 hfr₀.1,
           ih _ hlt2 v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.2 hPhi2 hfr₀.2⟩
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, predLenBadA_all] at hBad₀
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw
      rw [hall, usesVarA_all, bOrA_zero_iff] at hu
      exact hu.2
    rw [hall, instPredA_all, hasFreeA_all, bAndA_zero_iff]
    rw [hall, hasFreeA_all, bAndA_zero_iff] at hfr₀
    rcases hfr₀ with hne | hf2
    · exact Or.inl hne
    · exact Or.inr (ih _ hlt2 v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi2 hf2)

theorem substA_instPredA {u v pIdx d h tmpl B φ : PAM M}
    (hdh : d ≠ h) (huB : u < B) (hvB : v < B)
    (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < B → w ≠ d → w ≠ h → usesVarA w tmpl = 0)
    (hBad : predLenBadA pIdx φ = 0)
    (hPhi : ∀ w : PAM M, B ≤ w → usesVarA w φ = 0) :
    substA u v (instPredA pIdx d h tmpl φ) =
      instPredA pIdx d h tmpl (substA u v φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ u₀ v₀ p₀ d₀ h₀ t₀ B₀ : PAM M,
      d₀ ≠ h₀ → u₀ < B₀ → v₀ < B₀ → hasBoundA d₀ t₀ = 0 → hasBoundA h₀ t₀ = 0 →
      (∀ w : PAM M, w < B₀ → w ≠ d₀ → w ≠ h₀ → usesVarA w t₀ = 0) →
      predLenBadA p₀ φ₀ = 0 →
      (∀ w : PAM M, B₀ ≤ w → usesVarA w φ₀ = 0) →
      substA u₀ v₀ (instPredA p₀ d₀ h₀ t₀ φ₀) =
        instPredA p₀ d₀ h₀ t₀ (substA u₀ v₀ φ₀)) := by
    have hTmplDef : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        ∀ w : PAM M, w < zs 7 → w ≠ zs 4 → w ≠ zs 5 → usesVarA w (zs 6) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_lt (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 7)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 4))))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 5))))
            (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 6)))
              (paFun_const 0))))))
      simp only [Fin.snoc_last]; rfl
    have hPhiDef : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        ∀ w : PAM M, zs 7 ≤ w → usesVarA w (zs 0) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_le (paFun_weaken (paFun_proj 7)) (paFun_proj (Fin.last 8)))
          (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 0)))
            (paFun_const 0))))
      simp only [Fin.snoc_last]; rfl
    have hbody : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        zs 4 ≠ zs 5 → zs 1 < zs 7 → zs 2 < zs 7 →
        hasBoundA (zs 4) (zs 6) = 0 → hasBoundA (zs 5) (zs 6) = 0 →
        (∀ w : PAM M, w < zs 7 → w ≠ zs 4 → w ≠ zs 5 → usesVarA w (zs 6) = 0) →
        predLenBadA (zs 3) (zs 0) = 0 →
        (∀ w : PAM M, zs 7 ≤ w → usesVarA w (zs 0) = 0) →
        substA (zs 1) (zs 2) (instPredA (zs 3) (zs 4) (zs 5) (zs 6) (zs 0)) =
          instPredA (zs 3) (zs 4) (zs 5) (zs 6) (substA (zs 1) (zs 2) (zs 0))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
        (paDef_imp (paDef_lt (paFun_proj 1) (paFun_proj 7))
        (paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 7))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 6)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 5) (paFun_proj 6)) (paFun_const 0))
        (paDef_imp hTmplDef
        (paDef_imp (paDef_eq (paFun_predLenBadA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp hPhiDef
          (paDef_eq
            (paFun_substA (paFun_proj 1) (paFun_proj 2)
              (paFun_instPredA (paFun_proj 3) (paFun_proj 4) (paFun_proj 5) (paFun_proj 6)
                (paFun_proj 0)))
            (paFun_instPredA (paFun_proj 3) (paFun_proj 4) (paFun_proj 5) (paFun_proj 6)
              (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))))
    refine forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦ forall_congr' fun p₀ ↦
      forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun t₀ ↦
      forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 8) =
      (((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
      from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 8) =
        ((((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 8) = (((((Fin.last 2).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (3 : Fin 8) = ((((Fin.last 3).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 8) = (((Fin.last 4).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 8) = ((Fin.last 5).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 8) = (Fin.last 6).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi₀ ↦
    ?_)
    φ u v pIdx d h tmpl B hdh huB hvB hbd hbh hTmpl hBad hPhi
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [instPredA_of_fTag_zero hz, substA_bot, substA_of_fTag_zero hz, instPredA_of_fTag_zero hz]
  · rw [heq, instPredA_eq, substA_eq, instPredA_eq]
  · rw [hmem, instPredA_mem, substA_mem, instPredA_mem]
  · rw [hpred, instPredA_pred, substA_pred]
    by_cases hp : fArg1A c = p₀
    · rw [ite_eq_left hp, instPredA_pred, ite_eq_left hp]
      rw [hpred, predLenBadA_pred, ite_eq_left hp] at hBad₀
      have hnot : ¬ (fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0) := by
        intro hbad
        rw [ite_eq_left hbad] at hBad₀
        exact one_ne_zero_pam hBad₀
      have hxs : fArg2A c ≠ 0 := fun hz ↦ hnot (Or.inl hz)
      have htl : fListTailA (fArg2A c) ≠ 0 := fun hz ↦ hnot (Or.inr hz)
      obtain ⟨hlt0, hlt1⟩ := fListLenA_lt_two_of_ne hxs htl
      rw [fListGetA_fListSubstA hlt0, fListGetA_fListSubstA hlt1]
      have hl0 : fListGetA (fArg2A c) 0 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).1 rfl
      have hl1 : fListGetA (fArg2A c) 1 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).2 rfl
      have hudh : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ t₀ = 0 := by
        by_cases hud : u₀ = d₀
        · exact Or.inl hud
        · by_cases huh : u₀ = h₀
          · exact Or.inr (Or.inl huh)
          · exact Or.inr (Or.inr (hTmpl₀ u₀ hu₀ hud huh))
      exact substA_subst2A hd₀ hudh hbd₀ hbh₀
        (hasBoundA_of_hygiene hl0 hbd₀ hbh₀ hTmpl₀)
        (hasBoundA_of_hygiene hl1 hbd₀ hbh₀ hTmpl₀)
        (hasBoundA_of_hygiene hu₀ hbd₀ hbh₀ hTmpl₀)
        (hasBoundA_of_hygiene hv₀ hbd₀ hbh₀ hTmpl₀)
    · rw [ite_eq_right hp, substA_pred, instPredA_pred, ite_eq_right hp]
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, predLenBadA_imp, bOrA_zero_iff] at hBad₀
    have hPhi1 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg1A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.1
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.2
    rw [himp, instPredA_imp, substA_imp, substA_imp, instPredA_imp,
      ih _ hlt1 u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.1 hPhi1,
      ih _ hlt2 u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.2 hPhi2]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, predLenBadA_all] at hBad₀
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [hall, usesVarA_all, bOrA_zero_iff] at hu; exact hu.2
    rw [hall, instPredA_all, substA_all, substA_all]
    split_ifs with heq
    · rw [instPredA_all]
    · rw [instPredA_all, ih _ hlt2 u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi2]

theorem ndProvA_instPred_eqPred {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (Γ pIdx d h tmpl x y p xs idx : PAM M)
    (hdh : d ≠ h) (hidx : idx < fListLenA xs) (hget : fListGetA xs idx = x)
    (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (_hbx : hasBoundA x tmpl = 0) (hby : hasBoundA y tmpl = 0)
    (hb0 : hasBoundA (fListGetA xs 0) tmpl = 0)
    (hb1 : hasBoundA (fListGetA xs 1) tmpl = 0) :
    NDProvA Ax Γ (fImpA (fEqA x y)
      (fImpA (instPredA pIdx d h tmpl (fPredA p xs))
             (instPredA pIdx d h tmpl (fPredA p (fListSetA xs idx y))))) := by
  by_cases hp : p = pIdx
  · subst hp
    rw [instPredA_pred, instPredA_pred, ite_eq_left rfl, ite_eq_left rfl]
    by_cases h0 : idx = 0
    · subst h0
      have hxs : xs ≠ 0 := by
        intro hz; subst hz; rw [fListLenA_zero] at hidx; exact not_lt_zero_pam 0 hidx
      obtain ⟨hg0, hg1⟩ := fListGetA_fListSetA_zero_of_ne (y := y) hxs
      rw [hg0, hg1]
      rw [hget] at hb0 ⊢
      refine ndProvA_impI ?_
      have heq0 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA x y) :=
        ndProvA_hyp (ctxMemA_head _ Γ)
      have heq1 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA (fListGetA xs 1) (fListGetA xs 1)) :=
        ndProvA_eqRefl Ax _ (fListGetA xs 1)
      have hl := ndProvA_subst2A_leibniz hAx (fConsA (fEqA x y) Γ) d h
        x (fListGetA xs 1) y (fListGetA xs 1) tmpl hdh hbd hbh hb0 hb1 hby hb1
      exact ndProvA_impE (ndProvA_impE hl heq0) heq1
    · by_cases h1 : idx = 1
      · subst h1
        obtain ⟨hg0, hg1⟩ := fListGetA_fListSetA_one_of_ne (y := y) hidx
        rw [hg0, hg1]
        rw [hget] at hb1 ⊢
        refine ndProvA_impI ?_
        have heq0 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA (fListGetA xs 0) (fListGetA xs 0)) :=
          ndProvA_eqRefl Ax _ (fListGetA xs 0)
        have heq1 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA x y) :=
          ndProvA_hyp (ctxMemA_head _ Γ)
        have hl := ndProvA_subst2A_leibniz hAx (fConsA (fEqA x y) Γ) d h
          (fListGetA xs 0) x (fListGetA xs 0) y tmpl hdh hbd hbh hb0 hb1 hb0 hby
        exact ndProvA_impE (ndProvA_impE hl heq0) heq1
      · obtain ⟨hg0, hg1⟩ := fListGetA_fListSetA_ge_two (y := y) h0 h1
        rw [hg0, hg1]
        exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · rw [instPredA_pred, instPredA_pred, ite_eq_right hp, ite_eq_right hp]
    exact ndProvA_eqPred Ax Γ x y p xs idx hidx hget

end InstPredA

end ConjectureMachines.Semantics.PA.Zf173
