/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalEngine

/-!
# Internalized `C_NEQ + G_B2 → ZF` Compiler Inside `PAModel` (`InternalCGB2Compile`)

Internalizes the complete `CGB2 → ZF` compiler (`ZFKits`, `CGB2ToZFDecode`, `CGB2ToZFAxioms`,
`CGB2ToZFG`, `CGB2ToZFCompile`, and `CGB2ToZF`) inside `NDProvA ZFAxA` over any `[PAStructure M]`
`[PAModel M]`:

1. `fSubA`, `fRegOnA`, `fIsHierA`, `fWFA K x`: exact internal `WF_K(x)` hierarchy formulas
   matching `Cryptids.Semantics.Zf173.ZFKits`.
2. `cgbDecA` (atoms `1, 2 ↦ ⊥`, `0, 3 ↦ ⊤`; tags `I, Q, M, E` at `+4..+7`; `cM a b ↦ ¬(b ∈ a)`)
   and `relKA` / `cgbRelA`: bounded tree-recursive decoder and `fWFA K`-relativizer
   inside `PAM M`, with free/bound variable hygiene and `K`-shift theorems.
3. `ax_A5A`, `ax_A7A`, `ax_A16A`, `ax_A2A`: relativized `C_NEQ + G_B2` logical axioms.
4. `StagesKitA`, `HullWFStmtA`, `gTemplateA`, `gT_template_provableA` (hull template, verbatim),
   and `gAx_of_hullA`: the gated axiom `G` reduced to the template with `d ↔ h` swapped.
5. `cgb2_compileA` and `cgb2_inconsistentA`: compilation from `CertC (PAM M) n (ofNatA (PAM M) 1)`
   (i.e. `ZfcIndependentTm.Sigma1.CInconsistentA (PAM M)`) to `NDProvA ZFAxA 0 (fBotA M)`.
-/

@[expose] public section


namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ZfcIndependentTm.Sigma1

/-! ## 1. Arithmetic, `pairC`/`fstC`/`sndC`, Connectives, and `fWFA` Macros -/

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

private theorem pam_nat_lt {j k : ℕ} (h : j < k) : (j : PAM M) < (k : PAM M) :=
  natCast_lt_iff.mpr h

private theorem pam_nat_ne {j k : ℕ} (h : j ≠ k) : (j : PAM M) ≠ (k : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem pam_add_nat_lt_add (a : PAM M) {j k : ℕ} (h : j < k) :
    a + (j : PAM M) < a + (k : PAM M) :=
  add_lt_add_left_pam (pam_nat_lt h) a

private theorem pam_lt_of_lt_of_add {x a : PAM M} (hx : x < a) (k : PAM M) : x < a + k :=
  lt_of_lt_of_le hx (le_add_right_pam a k)

private theorem pam_lt_add_nat {x a : PAM M} (hx : x < a) (k : ℕ) : x < a + (k : PAM M) :=
  pam_lt_of_lt_of_add hx (k : PAM M)

private theorem pam_add_comm_lt {x a : PAM M} (hx : x < a) (k : ℕ) : x ≠ a + (k : PAM M) :=
  ne_of_lt (pam_lt_add_nat hx k)

omit [PAModel M] in
private theorem add_one_le_of_lt {a b : PAM M} (h : a < b) : a + 1 ≤ b := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk⟩

private theorem sub_one_lt_of_pos {a : PAM M} (h : 0 < a) : a - 1 < a := by
  rcases h with ⟨k, hk⟩
  have h1 : (1 : PAM M) ≤ a := by refine ⟨k, ?_⟩; rw [← hk]; ring
  have heq : a - 1 + 1 = a := by
    have hadd := add_sub_of_le_pam h1
    rwa [add_comm] at hadd
  exact ⟨0, by rw [add_zero, heq]⟩

private theorem add_sub_one_pam (n : PAM M) : n + 1 - 1 = n :=
  add_sub_cancel_right_pam n 1

private theorem exists_add_one_of_ne_zero {n : PAM M} (hn : n ≠ 0) :
    ∃ m : PAM M, n = m + 1 := by
  have hpos : 0 < n := lt_of_le_of_ne (zero_le_pam n) (Ne.symm hn)
  rcases hpos with ⟨k, hk⟩
  exact ⟨k, by rw [← hk]; ring⟩

private theorem fTag_absurd' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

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

private theorem fListHasA_append_eq_one (v p q : PAM M) :
    fListHasA v (fListAppendA p q) = 1 ↔ fListHasA v p = 1 ∨ fListHasA v q = 1 := by
  have hdef : PADef1 (fun p₀ : PAM M ↦ ∀ v₀ q₀ : PAM M,
      fListHasA v₀ (fListAppendA p₀ q₀) = 1 ↔ fListHasA v₀ p₀ = 1 ∨ fListHasA v₀ q₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (xs 1) (fListAppendA (xs 0) (xs 2)) = 1 ↔
          fListHasA (xs 1) (xs 0) = 1 ∨ fListHasA (xs 1) (xs 2) = 1) :=
      paDef_iff
        (paDef_eq (paFun_fListHasA (paFun_proj 1)
          (paFun_fListAppendA (paFun_proj 0) (paFun_proj 2))) (paFun_const 1))
        (paDef_or
          (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
          (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 2)) (paFun_const 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun q₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p₀ ih v₀ q₀ ↦ ?_) p v q
  by_cases hp : p₀ = 0
  · subst hp; simp [fListAppendA_zero, one_ne_zero_pam.symm]
  · have hη := fConsA_eta hp
    conv_lhs => rw [hη, fListAppendA_cons, fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff,
      not_not]
    conv_rhs => rw [hη, fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not]
    have iht := ih (fListTailA p₀) (fListTailA_lt hp) v₀ q₀
    have hbit : ∀ x : PAM M, (x = 1) ↔ (x ≠ 0 ∧ (x = 0 ∨ x = 1)) := fun x ↦ by
      constructor
      · intro h; rw [h]; exact ⟨one_ne_zero_pam, Or.inr rfl⟩
      · rintro ⟨hne, h0 | h1⟩
        · exact absurd h0 hne
        · exact h1
    constructor
    · rintro (heq | htail)
      · exact Or.inl (Or.inl heq)
      · have h1 : fListHasA v₀ (fListAppendA (fListTailA p₀) q₀) = 1 :=
          (hbit _).mpr ⟨htail, fListHasA_bit _ _⟩
        rcases iht.mp h1 with ht1 | hq1
        · exact Or.inl (Or.inr (by rw [ht1]; exact one_ne_zero_pam))
        · exact Or.inr hq1
    · rintro ((heq | hpt) | hq1)
      · exact Or.inl heq
      · have hp1 : fListHasA v₀ (fListTailA p₀) = 1 :=
          (hbit _).mpr ⟨hpt, fListHasA_bit _ _⟩
        have ha1 := iht.mpr (Or.inl hp1)
        exact Or.inr (by rw [ha1]; exact one_ne_zero_pam)
      · have ha1 := iht.mpr (Or.inr hq1)
        exact Or.inr (by rw [ha1]; exact one_ne_zero_pam)

private theorem fListHasA_append_left (v p q : PAM M) (h : fListHasA v p = 1) :
    fListHasA v (fListAppendA p q) = 1 :=
  (fListHasA_append_eq_one v p q).mpr (Or.inl h)

private theorem fListHasA_head_eq_one (x xs : PAM M) : fListHasA x (fConsA x xs) = 1 := by
  rw [fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not]
  exact Or.inl rfl

private theorem fListHasA_tail_eq_one {x y xs : PAM M} (h : fListHasA x xs = 1) :
    fListHasA x (fConsA y xs) = 1 := by
  rw [fListHasA_cons, bOrA_eq_one_iff]
  exact Or.inr (by rw [h]; exact one_ne_zero_pam)

theorem fstC_pam_eq (z : PAM M) : fstC (PAM M) z = (mUnpair z).2 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).2

theorem sndC_pam_eq (z : PAM M) : sndC (PAM M) z = (mUnpair z).1 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).1

theorem paFun_pairC {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs ↦ pairC (PAM M) (f xs) (g xs)) :=
  paFunN_congr (fun xs ↦ (pairC_pam_eq (f xs) (g xs)).symm) (paFun_mPair hg hf)

theorem paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (fstC_pam_eq (f xs)).symm) (paFun_mUnpair_snd hf)

theorem paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (sndC_pam_eq (f xs)).symm) (paFun_mUnpair_fst hf)

theorem fstC_pairC_pam (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

theorem sndC_pairC_pam (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

theorem fstC_le_pam (z : PAM M) : fstC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_fstC_le pam_models_PA z)

theorem sndC_le_pam (z : PAM M) : sndC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_sndC_le pam_models_PA z)

theorem left_le_pairC_pam (x y : PAM M) : x ≤ pairC (PAM M) x y :=
  (leA_pam_iff _ _).mp (pa_left_le_pairC pam_models_PA x y)

theorem right_le_pairC_pam (x y : PAM M) : y ≤ pairC (PAM M) x y :=
  (leA_pam_iff _ _).mp (pa_right_le_pairC pam_models_PA x y)

theorem pairC_eq_zero_iff_pam (x y : PAM M) : pairC (PAM M) x y = 0 ↔ x = 0 ∧ y = 0 :=
  pa_pairC_eq_zero_iff (pam_models_PA (M := M)) x y

private theorem mul_four_le_of_div4 (c : PAM M) : 4 * (c / 4) ≤ c := by
  have hdm := div_add_mod_pam c (4 : PAM M)
  have hle : 4 * (c / 4) ≤ 4 * (c / 4) + c % 4 := le_add_right_pam (4 * (c / 4)) (c % 4)
  rwa [hdm] at hle

private theorem div4_lt_of_pos {c : PAM M} (hc : 0 < c) : c / 4 < c := by
  by_cases hq : c / 4 = 0
  · rw [hq]; exact hc
  · have hq_pos : 0 < c / 4 := lt_of_le_of_ne (zero_le_pam _) (Ne.symm hq)
    have hmul : c / 4 < 4 * (c / 4) := by
      have h1 : (c / 4) * 1 < (c / 4) * 4 := by
        rcases hq_pos with ⟨r, hr⟩
        have h3 : (1 : PAM M) < (4 : PAM M) := by
          simpa using pam_nat_lt (M := M) (by decide : 1 < 4)
        rcases h3 with ⟨d, hd⟩
        refine ⟨r * d + r + d, ?_⟩
        rw [← hr, ← hd]
        ring
      simpa [mul_one, mul_comm] using h1
    exact lt_of_lt_of_le hmul (mul_four_le_of_div4 c)

theorem fstC_div4_lt {c : PAM M} (hc : 0 < c) : fstC (PAM M) (c / 4) < c :=
  lt_of_le_of_lt (fstC_le_pam _) (div4_lt_of_pos hc)

theorem sndC_div4_lt {c : PAM M} (hc : 0 < c) : sndC (PAM M) (c / 4) < c :=
  lt_of_le_of_lt (sndC_le_pam _) (div4_lt_of_pos hc)

theorem cFA_pam_eq : cFA (PAM M) = (2 : PAM M) := by
  simp [cFA, ofNatA_pam]

theorem cIA_pam_eq (a b : PAM M) : cIA (PAM M) a b = 4 * pairC (PAM M) a b + 4 := by
  simp [cIA, ofNatA_pam]

theorem cMA_pam_eq (x y : PAM M) : cMA (PAM M) x y = 4 * pairC (PAM M) x y + 6 := by
  simp [cMA, ofNatA_pam]

theorem cQA_pam_eq (x a : PAM M) : cQA (PAM M) x a = 4 * pairC (PAM M) a x + 5 := by
  simp [cQA, ofNatA_pam]

theorem cEA_pam_eq (x y : PAM M) : cEA (PAM M) x y = 4 * pairC (PAM M) x y + 7 := by
  simp [cEA, ofNatA_pam]

private theorem four_mul_add_nat_ne_zero (p : PAM M) {k : ℕ} (hk : 0 < k) :
    4 * p + (k : PAM M) ≠ 0 := by
  have hlt : 4 * p < 4 * p + (k : PAM M) := by
    simpa using pam_add_nat_lt_add (4 * p) hk
  exact ne_of_gt (lt_of_le_of_lt (zero_le_pam _) hlt)

theorem cIA_ne_zero (a b : PAM M) : cIA (PAM M) a b ≠ 0 := by
  rw [cIA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) a b) (k := 4) (by decide)

theorem cMA_ne_zero (x y : PAM M) : cMA (PAM M) x y ≠ 0 := by
  rw [cMA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) x y) (k := 6) (by decide)

theorem cQA_ne_zero (x a : PAM M) : cQA (PAM M) x a ≠ 0 := by
  rw [cQA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) a x) (k := 5) (by decide)

theorem cEA_ne_zero (x y : PAM M) : cEA (PAM M) x y ≠ 0 := by
  rw [cEA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) x y) (k := 7) (by decide)

theorem cFA_ne_zero : cFA (PAM M) ≠ 0 := by
  rw [cFA_pam_eq]; simpa using pam_nat_ne (M := M) (by decide : (2 : ℕ) ≠ 0)

theorem left_le_cIA (a b : PAM M) : a ≤ cIA (PAM M) a b :=
  (leA_pam_iff _ _).mp (pa_left_le_cI pam_models_PA a b)

theorem right_le_cIA (a b : PAM M) : b ≤ cIA (PAM M) a b :=
  (leA_pam_iff _ _).mp (pa_right_le_cI pam_models_PA a b)

theorem left_le_cQA (d a : PAM M) : d ≤ cQA (PAM M) d a :=
  (leA_pam_iff _ _).mp (pa_left_le_cQ pam_models_PA d a)

theorem right_le_cQA (d a : PAM M) : a ≤ cQA (PAM M) d a :=
  (leA_pam_iff _ _).mp (pa_right_le_cQ pam_models_PA d a)

private theorem le_four_mul_self (x : PAM M) : x ≤ 4 * x := by
  have h : x * 1 ≤ x * 4 := by
    have h14 : (1 : PAM M) ≤ (4 : PAM M) := by
      simpa using natCast_le_iff.mpr (by decide : 1 ≤ 4)
    rcases h14 with ⟨d, hd⟩
    refine ⟨x * d, ?_⟩
    rw [← hd]; ring
  simpa [mul_one, mul_comm] using h

private theorem lt_four_mul_add_nat {x p : PAM M} (hx : x ≤ p) {k : ℕ} (hk : 0 < k) :
    x < 4 * p + (k : PAM M) := by
  have hlt : 4 * p < 4 * p + (k : PAM M) := by
    simpa using pam_add_nat_lt_add (4 * p) hk
  exact lt_of_le_of_lt (le_trans hx (le_four_mul_self _)) hlt

theorem left_lt_cMA (x y : PAM M) : x < cMA (PAM M) x y := by
  rw [cMA_pam_eq]; simpa using lt_four_mul_add_nat (left_le_pairC_pam x y) (k := 6) (by decide)

theorem right_lt_cMA (x y : PAM M) : y < cMA (PAM M) x y := by
  rw [cMA_pam_eq]; simpa using lt_four_mul_add_nat (right_le_pairC_pam x y) (k := 6) (by decide)

theorem left_lt_cQA (d a : PAM M) : d < cQA (PAM M) d a := by
  rw [cQA_pam_eq]; simpa using lt_four_mul_add_nat (right_le_pairC_pam a d) (k := 5) (by decide)

theorem right_lt_cQA (d a : PAM M) : a < cQA (PAM M) d a := by
  rw [cQA_pam_eq]; simpa using lt_four_mul_add_nat (left_le_pairC_pam a d) (k := 5) (by decide)

theorem left_lt_cEA (x y : PAM M) : x < cEA (PAM M) x y := by
  rw [cEA_pam_eq]; simpa using lt_four_mul_add_nat (left_le_pairC_pam x y) (k := 7) (by decide)

theorem right_lt_cEA (x y : PAM M) : y < cEA (PAM M) x y := by
  rw [cEA_pam_eq]; simpa using lt_four_mul_add_nat (right_le_pairC_pam x y) (k := 7) (by decide)

private theorem sub4_lt_self {c : PAM M} (hc : 4 ≤ c) : c - 4 < c := by
  have hadd : 4 + (c - 4) = c := add_sub_of_le_pam hc
  have hlt : c - 4 < c - 4 + 4 := by
    simpa using pam_add_nat_lt_add (c - 4) (j := 0) (k := 4) (by decide)
  calc c - 4 < c - 4 + 4 := hlt
    _ = 4 + (c - 4) := add_comm _ _
    _ = c := hadd

private theorem sub4_div4_lt {c : PAM M} (hc : 4 ≤ c) : (c - 4) / 4 < c :=
  lt_of_le_of_lt (le_trans (le_four_mul_self _) (mul_four_le_of_div4 _)) (sub4_lt_self hc)

theorem fstC_sub4_lt {c : PAM M} (hc : 4 ≤ c) : fstC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (fstC_le_pam _) (sub4_div4_lt hc)

theorem sndC_sub4_lt {c : PAM M} (hc : 4 ≤ c) : sndC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (sndC_le_pam _) (sub4_div4_lt hc)

/-! ### Connective & Substitution Helpers -/

@[simp] theorem hasBoundA_neg (v φ : PAM M) : hasBoundA v (fNegA φ) = hasBoundA v φ := by
  rcases hasBoundA_bit v φ with h | h <;> simp [fNegA, bOrA, h, one_ne_zero_pam]

@[simp] theorem usesVarA_neg (v φ : PAM M) : usesVarA v (fNegA φ) = usesVarA v φ := by
  rcases usesVarA_bit v φ with h | h <;> simp [fNegA, bOrA, h, one_ne_zero_pam]

@[simp] theorem hasFreeA_neg (v φ : PAM M) : hasFreeA v (fNegA φ) = hasFreeA v φ := by
  rcases hasFreeA_bit v φ with h | h <;> simp [fNegA, bOrA, h, one_ne_zero_pam]

@[simp] theorem substA_neg (x y φ : PAM M) : substA x y (fNegA φ) = fNegA (substA x y φ) := by
  simp [fNegA]

theorem hasBoundA_and_zero {v φ ψ : PAM M} :
    hasBoundA v (fAndA φ ψ) = 0 ↔ hasBoundA v φ = 0 ∧ hasBoundA v ψ = 0 := by
  simp [fAndA]

theorem usesVarA_and_zero {v φ ψ : PAM M} :
    usesVarA v (fAndA φ ψ) = 0 ↔ usesVarA v φ = 0 ∧ usesVarA v ψ = 0 := by
  simp [fAndA]

theorem hasFreeA_and_zero {v φ ψ : PAM M} :
    hasFreeA v (fAndA φ ψ) = 0 ↔ hasFreeA v φ = 0 ∧ hasFreeA v ψ = 0 := by
  simp [fAndA]

@[simp] theorem substA_and (x y φ ψ : PAM M) :
    substA x y (fAndA φ ψ) = fAndA (substA x y φ) (substA x y ψ) := by
  simp [fAndA]

theorem hasBoundA_iff_zero {v φ ψ : PAM M} :
    hasBoundA v (fIffA φ ψ) = 0 ↔ hasBoundA v φ = 0 ∧ hasBoundA v ψ = 0 := by
  simp [fIffA, hasBoundA_and_zero]; tauto

theorem usesVarA_iff_zero {v φ ψ : PAM M} :
    usesVarA v (fIffA φ ψ) = 0 ↔ usesVarA v φ = 0 ∧ usesVarA v ψ = 0 := by
  simp [fIffA, usesVarA_and_zero]; tauto

theorem hasFreeA_iff_zero {v φ ψ : PAM M} :
    hasFreeA v (fIffA φ ψ) = 0 ↔ hasFreeA v φ = 0 ∧ hasFreeA v ψ = 0 := by
  simp [fIffA, hasFreeA_and_zero]; tauto

@[simp] theorem substA_iff (x y φ ψ : PAM M) :
    substA x y (fIffA φ ψ) = fIffA (substA x y φ) (substA x y ψ) := by
  simp [fIffA]

theorem hasBoundA_ex_zero {v x φ : PAM M} :
    hasBoundA v (fExA x φ) = 0 ↔ v ≠ x ∧ hasBoundA v φ = 0 := by
  simp [fExA]

theorem usesVarA_ex_zero {v x φ : PAM M} :
    usesVarA v (fExA x φ) = 0 ↔ v ≠ x ∧ usesVarA v φ = 0 := by
  simp [fExA]

theorem hasFreeA_ex_zero {v x φ : PAM M} :
    hasFreeA v (fExA x φ) = 0 ↔ v = x ∨ hasFreeA v φ = 0 := by
  simp [fExA]

@[simp] theorem substA_ex (x y z φ : PAM M) :
    substA x y (fExA z φ) = if z = x then fExA z φ else fExA z (substA x y φ) := by
  simp only [fExA, substA_neg, substA_all]
  split_ifs <;> rfl

private theorem hasFreeA_all_zero {v x φ : PAM M} :
    hasFreeA v (fAllA x φ) = 0 ↔ v = x ∨ hasFreeA v φ = 0 := by
  simp only [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff, ne_eq, bEqA_zero_iff, not_not]

private theorem hasFreeA_imp_zero {v φ ψ : PAM M} :
    hasFreeA v (fImpA φ ψ) = 0 ↔ hasFreeA v φ = 0 ∧ hasFreeA v ψ = 0 := by
  simp only [hasFreeA_imp, bOrA_zero_iff]

private theorem hasFreeA_mem_zero {v x y : PAM M} :
    hasFreeA v (fMemA x y) = 0 ↔ v ≠ x ∧ v ≠ y := by
  simp only [hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff]

private theorem hasFreeA_eq_zero {v x y : PAM M} :
    hasFreeA v (fEqA x y) = 0 ↔ v ≠ x ∧ v ≠ y := by
  simp only [hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff]

private theorem hasBoundA_all_zero {v x φ : PAM M} :
    hasBoundA v (fAllA x φ) = 0 ↔ v ≠ x ∧ hasBoundA v φ = 0 := by
  simp only [hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff]

private theorem hasBoundA_imp_zero {v φ ψ : PAM M} :
    hasBoundA v (fImpA φ ψ) = 0 ↔ hasBoundA v φ = 0 ∧ hasBoundA v ψ = 0 := by
  simp only [hasBoundA_imp, bOrA_zero_iff]

theorem fListSubstA_comm {x y u v c : PAM M} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    fListSubstA u v (fListSubstA x y c) = fListSubstA x y (fListSubstA u v c) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ u₀ v₀ : PAM M,
      x₀ ≠ u₀ → x₀ ≠ v₀ → y₀ ≠ u₀ →
      fListSubstA u₀ v₀ (fListSubstA x₀ y₀ c₀) =
        fListSubstA x₀ y₀ (fListSubstA u₀ v₀ c₀)) := by
    have hbody : PADefN 5 (fun xs : Fin 5 → PAM M ↦
        xs 1 ≠ xs 3 → xs 1 ≠ xs 4 → xs 2 ≠ xs 3 →
        fListSubstA (xs 3) (xs 4) (fListSubstA (xs 1) (xs 2) (xs 0)) =
          fListSubstA (xs 1) (xs 2) (fListSubstA (xs 3) (xs 4) (xs 0))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 4)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj 2) (paFun_proj 3)))
            (paDef_eq
              (paFun_fListSubstA (paFun_proj 3) (paFun_proj 4)
                (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
              (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2)
                (paFun_fListSubstA (paFun_proj 3) (paFun_proj 4) (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all (paDef_all hbody))))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦
      forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 5) = ((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 5) = (((Fin.last 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 5) = ((Fin.last 2).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 5) = (Fin.last 3).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ u₀ v₀ h1 h2 h3 ↦ ?_) c x y u v hxu hxv hyu
  by_cases hc : c₀ = 0
  · subst hc; simp [fListSubstA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons, fListSubstA_cons]
    conv_rhs => rw [hc', fListSubstA_cons, fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ u₀ v₀ h1 h2 h3]
    congr 1
    by_cases ha : fListHeadA c₀ = x₀
    · simp [ha, h1, h3]
    · by_cases hb : fListHeadA c₀ = u₀
      · simp [hb, h1.symm, h2.symm]
      · simp [ha, hb]

theorem substA_comm {x y u v φ : PAM M} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    substA u v (substA x y φ) = substA x y (substA u v φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ u₀ v₀ : PAM M,
      x₀ ≠ u₀ → x₀ ≠ v₀ → y₀ ≠ u₀ →
      substA u₀ v₀ (substA x₀ y₀ φ₀) = substA x₀ y₀ (substA u₀ v₀ φ₀)) := by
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
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦
      forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 5) = ((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 5) = (((Fin.last 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 5) = ((Fin.last 2).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 5) = (Fin.last 3).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ u₀ v₀ h1 h2 h3 ↦ ?_) φ x y u v hxu hxv hyu
  have key : ∀ w : PAM M,
      (if (if w = x₀ then y₀ else w) = u₀ then v₀ else (if w = x₀ then y₀ else w)) =
      (if (if w = u₀ then v₀ else w) = x₀ then y₀ else (if w = u₀ then v₀ else w)) := by
    intro w
    by_cases hwx : w = x₀
    · simp [hwx, h1, h3]
    · by_cases hwu : w = u₀
      · simp [hwu, h1.symm, h2.symm]
      · simp [hwx, hwu]
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, substA_eq, substA_eq, substA_eq, substA_eq, key (fArg1A c), key (fArg2A c)]
  · rw [h, substA_mem, substA_mem, substA_mem, substA_mem, key (fArg1A c), key (fArg2A c)]
  · rw [h, substA_pred, substA_pred, substA_pred, substA_pred, fListSubstA_comm h1 h2 h3]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, substA_imp]
    conv_rhs => rw [h, substA_imp, substA_imp]
    rw [ih _ hlt₁ x₀ y₀ u₀ v₀ h1 h2 h3, ih _ hlt₂ x₀ y₀ u₀ v₀ h1 h2 h3]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    by_cases hwx : fArg1A c = x₀
    · conv_lhs => rw [h, substA_all, ite_eq_left hwx, substA_all, ite_eq_right (hwx ▸ h1)]
      conv_rhs => rw [h, substA_all, ite_eq_right (hwx ▸ h1), substA_all, ite_eq_left hwx]
    · by_cases hwu : fArg1A c = u₀
      · conv_lhs => rw [h, substA_all, ite_eq_right hwx, substA_all, ite_eq_left hwu]
        conv_rhs => rw [h, substA_all, ite_eq_left hwu, substA_all, ite_eq_right hwx]
      · conv_lhs => rw [h, substA_all, ite_eq_right hwx, substA_all, ite_eq_right hwu]
        conv_rhs => rw [h, substA_all, ite_eq_right hwu, substA_all, ite_eq_right hwx]
        rw [ih _ hlt₂ x₀ y₀ u₀ v₀ h1 h2 h3]

/-! ### Derived `NDProvA` Helpers -/

private theorem ndProvA_notI {Ax : PAM M → Prop} {Γ φ : PAM M}
    (h : NDProvA Ax (fConsA φ Γ) (fBotA M)) : NDProvA Ax Γ (fNegA φ) :=
  ndProvA_impI h

private theorem ndProvA_notE {Ax : PAM M → Prop} {Γ φ : PAM M}
    (h1 : NDProvA Ax Γ (fNegA φ)) (h2 : NDProvA Ax Γ φ) : NDProvA Ax Γ (fBotA M) :=
  ndProvA_impE h1 h2

private theorem ndProvA_byContra {Ax : PAM M → Prop} {Γ φ : PAM M}
    (h : NDProvA Ax (fConsA (fNegA φ) Γ) (fBotA M)) : NDProvA Ax Γ φ :=
  ndProvA_impE (ndProvA_dne Ax Γ φ) (ndProvA_impI h)

private theorem ndProvA_absurd {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h1 : NDProvA Ax Γ φ) (h2 : NDProvA Ax Γ (fNegA φ)) : NDProvA Ax Γ ψ :=
  ndProvA_impE (ndProvA_efq Ax Γ ψ) (ndProvA_impE h2 h1)

private theorem ndProvA_topI (Ax : PAM M → Prop) (Γ : PAM M) :
    NDProvA Ax Γ (fImpA (fBotA M) (fBotA M)) :=
  ndProvA_id Ax Γ (fBotA M)

private theorem ndProvA_impTrans {Ax : PAM M → Prop} {Γ φ ψ χ : PAM M}
    (h1 : NDProvA Ax Γ (fImpA φ ψ)) (h2 : NDProvA Ax Γ (fImpA ψ χ)) :
    NDProvA Ax Γ (fImpA φ χ) :=
  ndProvA_impI (ndProvA_impE
    (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h2)
    (ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h1)
      (ndProvA_hyp (ctxMemA_head φ Γ))))

private theorem ndProvA_notCongr {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fIffA (fNegA φ) (fNegA ψ)) :=
  ndProvA_impCongr h (ndProvA_iffRefl Ax Γ (fBotA M))

private theorem ndProvA_allE_same_any {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {Γ x ψ : PAM M} (hd : NDProvA Ax Γ (fAllA x ψ)) : NDProvA Ax Γ ψ := by
  let B := max (freshVarA ψ) (x + 1)
  let ψ' := freshAlphaA B ψ
  have hB : freshVarA ψ ≤ B := le_max_left _ _
  have hxB : x < B := lt_of_lt_of_le (lt_succ_self_pam x) (le_max_right _ _)
  have hiff : NDProvA Ax 0 (fIffA ψ ψ') := ndProvA_freshAlpha hAx 0 B ψ hB
  have hall : NDProvA Ax Γ (fIffA (fAllA x ψ) (fAllA x ψ')) :=
    ndProvA_weaken_nil Γ (ndProvA_allCongr (ctxFreshA_zero x) hiff)
  have hd' : NDProvA Ax Γ (fAllA x ψ') := ndProvA_impE (ndProvA_iffE1 hall) hd
  have hbx : hasBoundA x ψ' = 0 := hasBoundA_freshAlphaA_lt hxB
  have hsub : NDProvA Ax Γ (substA x x ψ') := ndProvA_allE hbx hbx hd'
  rw [substA_self] at hsub
  exact ndProvA_impE (ndProvA_iffE2 (ndProvA_weaken_nil Γ hiff)) hsub

private theorem hyp0A {Ax : PAM M → Prop} {Γ a : PAM M} :
    NDProvA Ax (fConsA a Γ) a :=
  ndProvA_hyp (ctxMemA_head a Γ)

private theorem hyp1A {Ax : PAM M → Prop} {Γ a b : PAM M} :
    NDProvA Ax (fConsA a (fConsA b Γ)) b :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_head b Γ))

private theorem hyp2A {Ax : PAM M → Prop} {Γ a b c : PAM M} :
    NDProvA Ax (fConsA a (fConsA b (fConsA c Γ))) c :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_head c Γ)))

private theorem hyp3A {Ax : PAM M → Prop} {Γ a b c d : PAM M} :
    NDProvA Ax (fConsA a (fConsA b (fConsA c (fConsA d Γ)))) d :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_tail (ctxMemA_head d Γ))))

private theorem hyp4A {Ax : PAM M → Prop} {Γ a b c d e : PAM M} :
    NDProvA Ax (fConsA a (fConsA b (fConsA c (fConsA d (fConsA e Γ))))) e :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_tail (ctxMemA_tail (ctxMemA_head e Γ)))))

private theorem weaken1A {Ax : PAM M → Prop} {Γ a φ : PAM M}
    (d : NDProvA Ax Γ φ) : NDProvA Ax (fConsA a Γ) φ :=
  ndProvA_weaken (ctxSubsetA_cons_tail a Γ) d

private theorem weakenSkip1A {Ax : PAM M → Prop} {Γ a b φ : PAM M}
    (d : NDProvA Ax (fConsA a Γ) φ) : NDProvA Ax (fConsA a (fConsA b Γ)) φ :=
  ndProvA_weaken (fun ψ hψ ↦ by
    rw [ctxMemA_cons_iff] at hψ
    rw [ctxMemA_cons_iff, ctxMemA_cons_iff]
    rcases hψ with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ht)) d

/-! ### Exact `ZFKits` Internal Macros (`fSubA`, `fRegOnA`, `fIsHierA`, `fWFA`) -/

/-- `a ⊆ b` with binder `K` (matching `ZFKits.fSub`). -/
noncomputable def fSubA (K a b : PAM M) : PAM M :=
  fAllA K (fImpA (fMemA K a) (fMemA K b))

/-- `RegOn(h)` with binders `K..K+2` (matching `ZFKits.fRegOn`). -/
noncomputable def fRegOnA (K h : PAM M) : PAM M :=
  fAllA K (fImpA (fAndA (fSubA (K + 1) K h) (fExA (K + 1) (fMemA (K + 1) K)))
    (fExA (K + 1) (fAndA (fMemA (K + 1) K)
      (fAllA (K + 2) (fImpA (fMemA (K + 2) K) (fNegA (fMemA (K + 2) (K + 1))))))))

/-- `IsHier(h)` with binders `K..K+3` (matching `ZFKits.fIsHier`). -/
noncomputable def fIsHierA (K h : PAM M) : PAM M :=
  fAndA (fRegOnA K h)
    (fAllA K (fImpA (fMemA K h) (fAllA (K + 1) (fIffA (fMemA (K + 1) K)
      (fExA (K + 2) (fAndA (fMemA (K + 2) h)
        (fAndA (fMemA (K + 2) K) (fSubA (K + 3) (K + 1) (K + 2)))))))))

/-- `WF(x)` with binders `K..K+4` (matching `ZFKits.fWF`). -/
noncomputable def fWFA (K x : PAM M) : PAM M :=
  fExA K (fAndA (fIsHierA (K + 1) K) (fExA (K + 1) (fAndA (fMemA (K + 1) K) (fMemA x (K + 1)))))

theorem paFun_fSubA {k : ℕ} {fK fa fb : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ fSubA (fK xs) (fa xs) (fb xs)) :=
  paFun_fAllA hK (paFun_fImpA (paFun_fMemA hK ha) (paFun_fMemA hK hb))

theorem paFun_fRegOnA {k : ℕ} {fK fh : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ fRegOnA (fK xs) (fh xs)) := by
  have hK1 := paFun_add hK (paFun_const 1)
  have hK2 := paFun_add hK (paFun_const 2)
  exact paFun_fAllA hK (paFun_fImpA
    (paFun_fAndA (paFun_fSubA hK1 hK hh) (paFun_fExA hK1 (paFun_fMemA hK1 hK)))
    (paFun_fExA hK1 (paFun_fAndA (paFun_fMemA hK1 hK)
      (paFun_fAllA hK2 (paFun_fImpA (paFun_fMemA hK2 hK) (paFun_fNegA (paFun_fMemA hK2 hK1)))))))

theorem paFun_fIsHierA {k : ℕ} {fK fh : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ fIsHierA (fK xs) (fh xs)) := by
  have hK1 := paFun_add hK (paFun_const 1)
  have hK2 := paFun_add hK (paFun_const 2)
  have hK3 := paFun_add hK (paFun_const 3)
  exact paFun_fAndA (paFun_fRegOnA hK hh)
    (paFun_fAllA hK (paFun_fImpA (paFun_fMemA hK hh)
      (paFun_fAllA hK1 (paFun_fIffA (paFun_fMemA hK1 hK)
        (paFun_fExA hK2 (paFun_fAndA (paFun_fMemA hK2 hh)
          (paFun_fAndA (paFun_fMemA hK2 hK) (paFun_fSubA hK3 hK1 hK2))))))))

theorem paFun_fWFA {k : ℕ} {fK fx : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hx : PAFunN k fx) :
    PAFunN k (fun xs ↦ fWFA (fK xs) (fx xs)) := by
  have hK1 := paFun_add hK (paFun_const 1)
  exact paFun_fExA hK (paFun_fAndA (paFun_fIsHierA hK1 hK)
    (paFun_fExA hK1 (paFun_fAndA (paFun_fMemA hK1 hK) (paFun_fMemA hx hK1))))

theorem fWFA_usesVar {K v x : PAM M} (hxv : x ≠ v) (hx : x < K) :
    usesVarA x (fWFA K v) = 0 := by
  have h0 : x ≠ K := ne_of_lt hx
  have h1 : x ≠ K + 1 := by simpa using pam_add_comm_lt hx 1
  have h2 : x ≠ K + 2 := by simpa using pam_add_comm_lt hx 2
  have h3 : x ≠ K + 3 := by simpa using pam_add_comm_lt hx 3
  have h4 : x ≠ K + 4 := by simpa using pam_add_comm_lt hx 4
  have h11 : K + 1 + 1 = K + 2 := by ring
  have h12 : K + 1 + 2 = K + 3 := by ring
  have h13 : K + 1 + 3 = K + 4 := by ring
  simp only [ne_eq, fWFA, fIsHierA, fRegOnA, fSubA, fExA, fAndA, fIffA, fNegA, h11, h12, h13,
    usesVarA_imp, usesVarA_all, usesVarA_mem, usesVarA_bot,
    bOrA_zero_iff, bEqA_zero_iff, hxv, h0, h1, h2, h3, h4, not_false_eq_true, and_self]

theorem fWFA_hasFree {K v x : PAM M} (hxv : x ≠ v) (hx : x < K) :
    hasFreeA x (fWFA K v) = 0 :=
  hasFreeA_eq_zero_of_usesVarA (fWFA_usesVar hxv hx)

theorem fWFA_hasBound {K v x : PAM M} (hx : x < K) :
    hasBoundA x (fWFA K v) = 0 := by
  have h0 : x ≠ K := ne_of_lt hx
  have h1 : x ≠ K + 1 := by simpa using pam_add_comm_lt hx 1
  have h2 : x ≠ K + 2 := by simpa using pam_add_comm_lt hx 2
  have h3 : x ≠ K + 3 := by simpa using pam_add_comm_lt hx 3
  have h4 : x ≠ K + 4 := by simpa using pam_add_comm_lt hx 4
  have h11 : K + 1 + 1 = K + 2 := by ring
  have h12 : K + 1 + 2 = K + 3 := by ring
  have h13 : K + 1 + 3 = K + 4 := by ring
  simp only [ne_eq, fWFA, fIsHierA, fRegOnA, fSubA, fExA, fAndA, fIffA, fNegA, h11, h12, h13,
    hasBoundA_imp, hasBoundA_all, hasBoundA_mem, hasBoundA_bot,
    bOrA_zero_iff, bEqA_zero_iff, h0, h1, h2, h3, h4, not_false_eq_true, and_self]

theorem fWFA_subst_ne {K v x : PAM M} (y : PAM M) (hxv : x ≠ v) (hx : x < K) :
    substA x y (fWFA K v) = fWFA K v :=
  substA_noop (fWFA_hasFree hxv hx)

theorem fWFA_subst_self {K x : PAM M} (y : PAM M) (hx : x < K) :
    substA x y (fWFA K x) = fWFA K y := by
  have h0 : K ≠ x := ne_of_gt hx
  have h1 : K + 1 ≠ x := (by simpa using pam_add_comm_lt hx 1 : x ≠ K + 1).symm
  have h2 : K + 2 ≠ x := (by simpa using pam_add_comm_lt hx 2 : x ≠ K + 2).symm
  have h3 : K + 3 ≠ x := (by simpa using pam_add_comm_lt hx 3 : x ≠ K + 3).symm
  have h4 : K + 4 ≠ x := (by simpa using pam_add_comm_lt hx 4 : x ≠ K + 4).symm
  have h11 : K + 1 + 1 = K + 2 := by ring
  have h12 : K + 1 + 2 = K + 3 := by ring
  have h13 : K + 1 + 3 = K + 4 := by ring
  simp only [fWFA, fIsHierA, fRegOnA, fSubA, fExA, fAndA, fIffA, fNegA, h11, h12, h13,
    substA_imp, substA_all, substA_mem, substA_bot,
    ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_true]

end Helpers

/-! ## 2. Internal Kit Interfaces (`StagesKitA`, `HullWFStmtA`) -/

section Kits

variable (M : Type) [PAStructure M] [PAModel M]

/-- Binder-base independence of `fWFA`. -/
def WFShiftStmtA : Prop :=
  ∀ (Γ K K' x : PAM M), x < K → x < K' →
    NDProvA (ZFAxA (M := M)) Γ (fIffA (fWFA K x) (fWFA K' x))

/-- Some well-founded set exists. -/
def WFNonemptyStmtA : Prop :=
  ∀ (Γ K x : PAM M), x < K → NDProvA (ZFAxA (M := M)) Γ (fExA x (fWFA K x))

/-- Well-founded sets are not self-members. -/
def WFNotSelfStmtA : Prop :=
  ∀ (Γ K x : PAM M), x < K → NDProvA (ZFAxA (M := M)) Γ (fImpA (fWFA K x) (fNegA (fMemA x x)))

/-- Elements of well-founded sets are well-founded. -/
def WFElemStmtA : Prop :=
  ∀ (Γ K x y : PAM M), x < K → y < K → x ≠ y →
    NDProvA (ZFAxA (M := M)) Γ (fImpA (fWFA K x) (fImpA (fMemA y x) (fWFA K y)))

/-- Bundle of the `Stages` statements used by the internal CGB2 → ZF compiler. -/
structure StagesKitA : Prop where
  shift : WFShiftStmtA M
  nonempty : WFNonemptyStmtA M
  notSelf : WFNotSelfStmtA M
  elem : WFElemStmtA M

/-- `ψ(u, p) := ψ[d := u][h := p]`. -/
noncomputable def psi2A {M : Type} [PAStructure M] [PAModel M]
    (ψ : PAM M) (d h u p : PAM M) : PAM M :=
  substA h p (substA d u ψ)

/-- Internal `hullClos` matching `ZFKits.hullClos`. -/
noncomputable def hullClosA {M : Type} [PAStructure M] [PAModel M]
    (K ψ d h C u p w : PAM M) : PAM M :=
  fAllA u (fImpA (fWFA K u) (fImpA (fMemA u C)
    (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p)))
      (fAllA p (fImpA (fWFA K p) (fImpA (fSubA K p u)
        (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
          (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p)))))))))))

/-- Internal `hullSeed` matching `ZFKits.hullSeed`. -/
noncomputable def hullSeedA {M : Type} [PAStructure M] [PAModel M]
    (K ψ d C w : PAM M) : PAM M :=
  fImpA (fExA w (fAndA (fWFA K w) (substA d w ψ)))
    (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (substA d w ψ))))

/-- Internal `HullWFStmt` matching `ZFKits.HullWFStmt`. -/
def HullWFStmtA : Prop :=
  ∀ (Γ K ψ d h C u p w : PAM M),
    freshVarA ψ ≤ K → d < K → h < K → C < K → u < K → p < K → w < K →
    d ≠ h → C ≠ d → C ≠ h → C ≠ u → C ≠ p → C ≠ w → u ≠ p → u ≠ w → p ≠ w →
    u ≠ d → u ≠ h → p ≠ d → p ≠ h → w ≠ d → w ≠ h →
    usesVarA C ψ = 0 → usesVarA u ψ = 0 → usesVarA p ψ = 0 → usesVarA w ψ = 0 →
    hasBoundA d ψ = 0 → hasBoundA h ψ = 0 →
    NDProvA (ZFAxA (M := M)) Γ (fWFA K h) →
    NDProvA (ZFAxA (M := M)) Γ
      (fExA C (fAndA (fWFA K C) (fAndA (hullClosA K ψ d h C u p w) (hullSeedA K ψ d C w))))

end Kits

/-! ## 3. Bounded Tree-Recursive Decoder `cgbDecA` & `fWFA`-Relativizer `relKA` -/

section DecodeAndRel

variable {M : Type} [PAStructure M] [PAModel M]

def cgbDecStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (c < 4 ∧ res = if c = 1 then fBotA M else if c = 2 then fBotA M else fImpA (fBotA M) (fBotA M)) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 0 ∧ ∃ r₁ r₂ : PAM M,
    L (fstC (PAM M) ((c - 4) / 4)) 0 r₁ ∧ L (sndC (PAM M) ((c - 4) / 4)) 0 r₂ ∧ res = fImpA r₁ r₂) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 1 ∧ ∃ r₁ : PAM M,
    L (fstC (PAM M) ((c - 4) / 4)) 0 r₁ ∧ res = fAllA (sndC (PAM M) ((c - 4) / 4)) r₁) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 2 ∧
    res = fNegA (fMemA (sndC (PAM M) ((c - 4) / 4)) (fstC (PAM M) ((c - 4) / 4)))) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 3 ∧
    res = fNegA (fEqA (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))))

theorem cgbDecStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : cgbDecStep L₁ c arg res) : cgbDecStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hm0, r₁, r₂, hl1, hl2, hr⟩ | ⟨hc, hm1, r₁, hl1, hr⟩ | h2 | h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hc, hm0, r₁, r₂,
      hm _ _ _ (fstC_sub4_lt hc) hl1, hm _ _ _ (sndC_sub4_lt hc) hl2, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hm1, r₁, hm _ _ _ (fstC_sub4_lt hc) hl1, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

private theorem mod4_cases (c : PAM M) :
    c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by
  have h4pos : (0 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 0 < 4)
  have hlt : c % 4 < (4 : PAM M) := mod_lt_pam c h4pos
  by_cases h0 : c % 4 = 0
  · exact Or.inl h0
  · have h1le : (1 : PAM M) ≤ c % 4 := by
      have hpos : 0 < c % 4 := lt_of_le_of_ne (zero_le_pam _) (Ne.symm h0)
      rcases hpos with ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; ring⟩
    by_cases h1 : c % 4 = 1
    · exact Or.inr (Or.inl h1)
    · have h2le : (2 : PAM M) ≤ c % 4 := by
        have hlt1 : (1 : PAM M) < c % 4 := lt_of_le_of_ne h1le (Ne.symm h1)
        rcases hlt1 with ⟨k, hk⟩
        exact ⟨k, by rw [← hk]; ring⟩
      by_cases h2 : c % 4 = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · have h3le : (3 : PAM M) ≤ c % 4 := by
          have hlt2 : (2 : PAM M) < c % 4 := lt_of_le_of_ne h2le (Ne.symm h2)
          rcases hlt2 with ⟨k, hk⟩
          exact ⟨k, by rw [← hk]; ring⟩
        have hlt3 : c % 4 < (3 : PAM M) + 1 := by
          simpa [show (3 : PAM M) + 1 = 4 by ring] using hlt
        exact Or.inr (Or.inr (Or.inr (le_antisymm (lt_add_one_iff_le.mp hlt3) h3le)))

private theorem mod4_ne {a b : ℕ} (hab : a ≠ b) {x : PAM M}
    (ha : x = (a : PAM M)) (hb : x = (b : PAM M)) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

noncomputable def cgbDecSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := cgbDecStep
  mono := cgbDecStep_mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨hc0, hr1⟩ | ⟨hc, hm0, a₁, b₁, hl11, hl12, hr1⟩ | ⟨hc, hm1, a₁, hl11, hr1⟩ |
        ⟨hc, hm2, hr1⟩ | ⟨hc, hm3, hr1⟩ <;>
    rcases hs2 with ⟨hc0', hr2⟩ | ⟨hc', hm0', a₂, b₂, hl21, hl22, hr2⟩ | ⟨hc', hm1', a₂, hl21,
      hr2⟩ |
        ⟨hc', hm2', hr2⟩ | ⟨hc', hm3', hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0' (not_lt_of_ge hc)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_lt hc) hl11 hl21
      have hb : b₁ = b₂ := hdet _ _ _ _ (sndC_sub4_lt hc) hl12 hl22
      rw [hr1, hr2, ha, hb]
    · exact False.elim (mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using hm1'))
    · exact False.elim (mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using hm2'))
    · exact False.elim (mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using hm0'))
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_lt hc) hl11 hl21
      rw [hr1, hr2, ha]
    · exact False.elim (mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using hm2'))
    · exact False.elim (mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using hm0'))
    · exact False.elim (mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using hm1'))
    · exact hr1.trans hr2.symm
    · exact False.elim (mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using hm0'))
    · exact False.elim (mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using hm1'))
    · exact False.elim (mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using hm2'))
    · exact hr1.trans hr2.symm
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := paFun_fstC hdiv
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := paFun_sndC hdiv
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)
    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4))
      (paDef_eq hfr (paFun_ite (paDef_eq hfc (paFun_const 1)) (paFun_const (fBotA M))
        (paFun_ite (paDef_eq hfc (paFun_const 2)) (paFun_const (fBotA M))
          (paFun_const (fImpA (fBotA M) (fBotA M))))))
    have hdI := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 0))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4)))))))))
    have hdQ := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 1))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken hp1)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fAllA (paFun_weaken hp2) (paFun_proj (Fin.last 3)))))))
    have hdM := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 2))
      (paDef_eq hfr (paFun_fNegA (paFun_fMemA hp2 hp1))))
    have hdE := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 3))
      (paDef_eq hfr (paFun_fNegA (paFun_fEqA hp1 hp2))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [cgbDecStep, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 (paDef_or hdI (paDef_or hdQ (paDef_or hdM hdE))))
  step_ex c arg ih := by
    by_cases hc0 : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cgbDecStep) cgbDecStep_mono c arg
          (if c = 1 then fBotA M else if c = 2 then fBotA M else fImpA (fBotA M) (fBotA M))
          (Or.inl ⟨hc0, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hcpos : 4 ≤ c := le_of_not_gt hc0
      rcases mod4_cases (c - 4) with hm0 | hm1 | hm2 | hm3
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_lt hcpos) 0
        obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (sndC (PAM M) ((c - 4) / 4)) (sndC_sub4_lt hcpos) 0
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend2 (Step := cgbDecStep) cgbDecStep_mono ht1 hl1 ht2 hl2 c arg
            (fImpA r1 r2) (fstC_sub4_lt hcpos) (sndC_sub4_lt hcpos)
            (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨hcpos, hm0, r1, r2, l1, l2, rfl⟩))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_lt hcpos) 0
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := cgbDecStep) cgbDecStep_mono ht1 hl1 c arg
            (fAllA (sndC (PAM M) ((c - 4) / 4)) r1) (fstC_sub4_lt hcpos)
            (fun _ l1 ↦ Or.inr (Or.inr (Or.inl ⟨hcpos, hm1, r1, l1, rfl⟩)))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cgbDecStep) cgbDecStep_mono c arg
            (fNegA (fMemA (sndC (PAM M) ((c - 4) / 4)) (fstC (PAM M) ((c - 4) / 4))))
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcpos, hm2, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cgbDecStep) cgbDecStep_mono c arg
            (fNegA (fEqA (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))))
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcpos, hm3, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- Internal decoder `cgbDecA` mirroring `CGB2ToZFDecode.cgbDec` (`C_NEQ + G_B2`). -/
noncomputable def cgbDecA (c : PAM M) : PAM M :=
  (cgbDecSpec M).eval c 0

theorem paFun_cgbDecA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cgbDecA (fc xs)) :=
  (cgbDecSpec M).paFun_app hc (paFun_const 0)

theorem cgbDecA_lt4 {c : PAM M} (hc : c < 4) :
    cgbDecA c =
      if c = 1 then fBotA M else if c = 2 then fBotA M else fImpA (fBotA M) (fBotA M) := by
  have h := (cgbDecSpec M).spec c 0
  unfold cgbDecA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)

theorem cgbDecA_zero : cgbDecA (0 : PAM M) = fImpA (fBotA M) (fBotA M) := by
  have h4pos : (0 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 0 < 4)
  have h02 : (0 : PAM M) ≠ 2 := by simpa using pam_nat_ne (M := M) (by decide : (0 : ℕ) ≠ 2)
  rw [cgbDecA_lt4 h4pos, ite_eq_right (Ne.symm one_ne_zero_pam), ite_eq_right h02]

theorem cgbDecA_one : cgbDecA (1 : PAM M) = fBotA M := by
  have h1lt4 : (1 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 1 < 4)
  rw [cgbDecA_lt4 h1lt4, ite_eq_left rfl]

private theorem cgbDecA_pos_eq {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 → cgbDecA c = fImpA (cgbDecA (fstC (PAM M) ((c - 4) / 4)))
      (cgbDecA (sndC (PAM M) ((c - 4) / 4)))) ∧
    ((c - 4) % 4 = 1 → cgbDecA c =
      fAllA (sndC (PAM M) ((c - 4) / 4)) (cgbDecA (fstC (PAM M) ((c - 4) / 4)))) ∧
    ((c - 4) % 4 = 2 → cgbDecA c =
      fNegA (fMemA (sndC (PAM M) ((c - 4) / 4)) (fstC (PAM M) ((c - 4) / 4)))) ∧
    ((c - 4) % 4 = 3 → cgbDecA c =
      fNegA (fEqA (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4)))) := by
  have h := (cgbDecSpec M).spec c 0
  unfold cgbDecA at h ⊢
  rcases h with ⟨hc0, _⟩ | ⟨_, hm0, r₁, r₂, ⟨_, hr1⟩, ⟨_, hr2⟩, hres⟩ |
      ⟨_, hm1, r₁, ⟨_, hr1⟩, hres⟩ | ⟨_, hm2, hres⟩ | ⟨_, hm3, hres⟩
  · exact absurd hc0 (not_lt_of_ge hc)
  · refine ⟨fun _ ↦ by rw [hres, hr1, hr2], ?_, ?_, ?_⟩
    · intro h1
      exact False.elim (mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using h1))
    · intro h2
      exact False.elim (mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using h2))
    · intro h3
      exact False.elim (mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using h3))
  · refine ⟨?_, fun _ ↦ by rw [hres, hr1], ?_, ?_⟩
    · intro h0
      exact False.elim (mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using h0))
    · intro h2
      exact False.elim (mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using h2))
    · intro h3
      exact False.elim (mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using h3))
  · refine ⟨?_, ?_, fun _ ↦ hres, ?_⟩
    · intro h0
      exact False.elim (mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using h0))
    · intro h1
      exact False.elim (mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using h1))
    · intro h3
      exact False.elim (mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using h3))
  · refine ⟨?_, ?_, ?_, fun _ ↦ hres⟩
    · intro h0
      exact False.elim (mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using h0))
    · intro h1
      exact False.elim (mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using h1))
    · intro h2
      exact False.elim (mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using h2))

private theorem div_mod_four_mul_add (q r : PAM M) (hr : r < 4) :
    (4 * q + r) / 4 = q ∧ (4 * q + r) % 4 = r :=
  (div_mod_eq_iff (a := 4 * q + r) (b := 4) (q := q) (r := r) hr).mpr rfl

private theorem code_div_mod {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact div_mod_four_mul_add p r hr

theorem cgbDecA_cI {a b : PAM M} (_h0 : cIA (PAM M) a b ≠ 0) :
    cgbDecA (cIA (PAM M) a b) = fImpA (cgbDecA a) (cgbDecA b) := by
  have h4pos : (0 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 0 < 4)
  obtain ⟨hc, hq, hr⟩ := code_div_mod (c := cIA (PAM M) a b) (p := pairC (PAM M) a b) (r := 0)
    (by rw [cIA_pam_eq]; ring) h4pos
  have heq := (cgbDecA_pos_eq hc).1 hr
  rw [hq, fstC_pairC_pam, sndC_pairC_pam] at heq
  exact heq

theorem cgbDecA_cQ (x a : PAM M) :
    cgbDecA (cQA (PAM M) x a) = fAllA x (cgbDecA a) := by
  have h1lt4 : (1 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 1 < 4)
  obtain ⟨hc, hq, hr⟩ := code_div_mod (c := cQA (PAM M) x a) (p := pairC (PAM M) a x) (r := 1)
    (by rw [cQA_pam_eq]; ring) h1lt4
  have heq := (cgbDecA_pos_eq hc).2.1 hr
  rw [hq, fstC_pairC_pam, sndC_pairC_pam] at heq
  exact heq

theorem cgbDecA_cM (a b : PAM M) :
    cgbDecA (cMA (PAM M) a b) = fNegA (fMemA b a) := by
  have h2lt4 : (2 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 2 < 4)
  obtain ⟨hc, hq, hr⟩ := code_div_mod (c := cMA (PAM M) a b) (p := pairC (PAM M) a b) (r := 2)
    (by rw [cMA_pam_eq]; ring) h2lt4
  have heq := (cgbDecA_pos_eq hc).2.2.1 hr
  rw [hq, fstC_pairC_pam, sndC_pairC_pam] at heq
  exact heq

theorem cgbDecA_cE (a b : PAM M) :
    cgbDecA (cEA (PAM M) a b) = fNegA (fEqA a b) := by
  have h3lt4 : (3 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 3 < 4)
  obtain ⟨hc, hq, hr⟩ := code_div_mod (c := cEA (PAM M) a b) (p := pairC (PAM M) a b) (r := 3)
    (by rw [cEA_pam_eq]; ring) h3lt4
  have heq := (cgbDecA_pos_eq hc).2.2.2 hr
  rw [hq, fstC_pairC_pam, sndC_pairC_pam] at heq
  exact heq

theorem cgbDecA_cF : cgbDecA (cFA (PAM M)) = fBotA M := by
  have h2lt4 : (2 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 2 < 4)
  have h21 : (2 : PAM M) ≠ 1 := by simpa using pam_nat_ne (M := M) (by decide : (2 : ℕ) ≠ 1)
  rw [cFA_pam_eq, cgbDecA_lt4 h2lt4, ite_eq_right h21, ite_eq_left rfl]

theorem freshVarA_cgbDecA_le (c : PAM M) : freshVarA (cgbDecA c) ≤ c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ freshVarA (cgbDecA c₀) ≤ c₀) :=
    paDef_le (paFun_freshVarA (paFun_cgbDecA (paFun_proj 0))) (paFun_proj 0)
  refine strong_ind1 hdef (fun c₀ ih ↦ ?_) c
  by_cases hc0 : c₀ < 4
  · rw [cgbDecA_lt4 hc0]
    split_ifs <;> simp [fBotA, zero_le_pam]
  · have hcpos : 4 ≤ c₀ := le_of_not_gt hc0
    have hlt1 := fstC_sub4_lt hcpos
    have hlt2 := sndC_sub4_lt hcpos
    have i1 := le_trans (ih _ hlt1) (le_of_lt hlt1)
    have i2 := le_trans (ih _ hlt2) (le_of_lt hlt2)
    have hp1 : fstC (PAM M) ((c₀ - 4) / 4) + 1 ≤ c₀ := add_one_le_of_lt hlt1
    have hp2 : sndC (PAM M) ((c₀ - 4) / 4) + 1 ≤ c₀ := add_one_le_of_lt hlt2
    rcases mod4_cases (c₀ - 4) with hm0 | hm1 | hm2 | hm3
    · rw [(cgbDecA_pos_eq hcpos).1 hm0, freshVarA_imp, max_le_iff]
      exact ⟨i1, i2⟩
    · rw [(cgbDecA_pos_eq hcpos).2.1 hm1, freshVarA_all, max_le_iff]
      exact ⟨hp2, i1⟩
    · rw [(cgbDecA_pos_eq hcpos).2.2.1 hm2]
      simp [fNegA, fBotA, freshVarA_imp, freshVarA_mem, hp1, hp2, zero_le_pam]
    · rw [(cgbDecA_pos_eq hcpos).2.2.2 hm3]
      simp [fNegA, fBotA, freshVarA_imp, freshVarA_eq, hp1, hp2, zero_le_pam]

/-! ### `fWFA`-Relativizer `relKA` and `cgbRelA` -/

def relKStep (L : PAM M → PAM M → PAM M → Prop) (φ K res : PAM M) : Prop :=
  ((fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) ∧ res = φ) ∨
  (fTagA φ = 4 ∧ ∃ r₁ r₂ : PAM M,
    L (fArg1A φ) K r₁ ∧ L (fArg2A φ) K r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA φ = 5 ∧ ∃ r₁ : PAM M,
    L (fArg2A φ) K r₁ ∧ res = fAllA (fArg1A φ) (fImpA (fWFA K (fArg1A φ)) r₁))

theorem relKStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {φ K res : PAM M}
    (hm : ∀ φ' K' res', φ' < φ → L₁ φ' K' res' → L₂ φ' K' res')
    (h : relKStep L₁ φ K res) : relKStep L₂ φ K res := by
  rcases h with h0 | ⟨h4, r₁, r₂, hl1, hl2, hr⟩ | ⟨h5, r₁, hl1, hr⟩
  · exact Or.inl h0
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := φ)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hl1, hm _ _ _ hlt.2 hl2, hr⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := φ)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hl1, hr⟩)

noncomputable def relKSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := relKStep
  mono := relKStep_mono
  det {L₁ L₂ φ K r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨ht1, hr1⟩ | ⟨h41, a₁, b₁, hl11, hl12, hr1⟩ | ⟨h51, a₁, hl11, hr1⟩ <;>
    rcases hs2 with ⟨ht2, hr2⟩ | ⟨h42, a₂, b₂, hl21, hl22, hr2⟩ | ⟨h52, a₂, hl21, hr2⟩
    · exact hr1.trans hr2.symm
    · exact False.elim (tag03_disj' ht1 4 (by simpa only [Nat.cast_ofNat] using h42))
    · exact False.elim (tag03_disj' ht1 5 (by simpa only [Nat.cast_ofNat] using h52))
    · exact False.elim (tag03_disj' ht2 4 (by simpa only [Nat.cast_ofNat] using h41))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := φ)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using h41))
      have ha : a₁ = a₂ := hdet _ _ _ _ hlt.1 hl11 hl21
      have hb : b₁ = b₂ := hdet _ _ _ _ hlt.2 hl12 hl22
      rw [hr1, hr2, ha, hb]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using h41)
        (by simpa only [Nat.cast_ofNat] using h52))
    · exact False.elim (tag03_disj' ht2 5 (by simpa only [Nat.cast_ofNat] using h51))
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using h42)
        (by simpa only [Nat.cast_ofNat] using h51))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := φ)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using h51))
      have ha : a₁ = a₂ := hdet _ _ _ _ hlt.2 hl11 hl21
      rw [hr1, hr2, ha]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfk : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have htag : PAFunN 3 (fun xs ↦ fTagA (entryC (fe xs))) := paFun_fTagA hfc
    have ha1 : PAFunN 3 (fun xs ↦ fArg1A (entryC (fe xs))) := paFun_fArg1A hfc
    have ha2 : PAFunN 3 (fun xs ↦ fArg2A (entryC (fe xs))) := paFun_fArg2A hfc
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
            (paFun_fImpA (paFun_fWFA (paFun_weaken hfk) (paFun_weaken ha1))
              (paFun_proj (Fin.last 3)))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [relKStep, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd03 (paDef_or hd4 hd5))
  step_ex c K ih := by
    rcases tag_cases_six' (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relKStep) relKStep_mono c K c
          (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relKStep) relKStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relKStep) relKStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relKStep) relKStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 K
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := relKStep) relKStep_mono ht1 hl1 ht2 hl2 c K
          (fImpA r1 r2) hlt.1 hlt.2 (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := relKStep) relKStep_mono ht1 hl1 c K
          (fAllA (fArg1A c) (fImpA (fWFA K (fArg1A c)) r1)) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Relativize all universal quantifiers in `φ` to `fWFA K` (matching `CGB2ToZFDecode.relK`). -/
noncomputable def relKA (K φ : PAM M) : PAM M :=
  (relKSpec M).eval φ K

/-- The relativized decoding of a `C_NEQ + G_B2` code (matching `CGB2ToZFDecode.cgbRel`). -/
noncomputable def cgbRelA (K c : PAM M) : PAM M :=
  relKA K (cgbDecA c)

theorem paFun_relKA {k : ℕ} {fK fφ : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ relKA (fK xs) (fφ xs)) :=
  (relKSpec M).paFun_app hφ hK

theorem paFun_cgbRelA {k : ℕ} {fK fc : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cgbRelA (fK xs) (fc xs)) :=
  paFun_relKA hK (paFun_cgbDecA hc)

@[simp] theorem relKA_of_fTag_le_three {K φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) :
    relKA K φ = φ := by
  have h := (relKSpec M).spec φ K
  unfold relKA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem relKA_bot (K : PAM M) : relKA K (fBotA M) = fBotA M :=
  relKA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem relKA_eq (K x y : PAM M) : relKA K (fEqA x y) = fEqA x y :=
  relKA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem relKA_mem (K x y : PAM M) : relKA K (fMemA x y) = fMemA x y :=
  relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y))))

@[simp] theorem relKA_imp (K φ ψ : PAM M) :
    relKA K (fImpA φ ψ) = fImpA (relKA K φ) (relKA K ψ) := by
  have h := (relKSpec M).spec (fImpA φ ψ) K
  unfold relKA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem relKA_neg (K φ : PAM M) : relKA K (fNegA φ) = fNegA (relKA K φ) := by
  simp [fNegA]

@[simp] theorem relKA_all (K x φ : PAM M) :
    relKA K (fAllA x φ) = fAllA x (fImpA (fWFA K x) (relKA K φ)) := by
  have h := (relKSpec M).spec (fAllA x φ) K
  unfold relKA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_all] at hr; rw [fArg2A_all] at hr1; rw [hr, hr1]

theorem relKA_hasBound {K x : PAM M} (hx : x < K) (φ : PAM M) :
    hasBoundA x (relKA K φ) = hasBoundA x φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ K₀ x₀ : PAM M, x₀ < K₀ →
      hasBoundA x₀ (relKA K₀ φ₀) = hasBoundA x₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 2 < xs 1 → hasBoundA (xs 2) (relKA (xs 1) (xs 0)) = hasBoundA (xs 2) (xs 0)) :=
      paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 1))
        (paDef_eq
          (paFun_hasBoundA (paFun_proj 2) (paFun_relKA (paFun_proj 1) (paFun_proj 0)))
          (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih K₀ x₀ hx₀ ↦ ?_) φ K x hx
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relKA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relKA_eq]
  · rw [h, relKA_mem]
  · rw [h, relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _))))]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relKA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ K₀ x₀ hx₀, ih _ hlt₂ K₀ x₀ hx₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relKA_all, hasBoundA_all, hasBoundA_imp, fWFA_hasBound hx₀]
    conv_rhs => rw [h, hasBoundA_all]
    rw [ih _ hlt₂ K₀ x₀ hx₀]
    rcases hasBoundA_bit x₀ (fArg2A c) with hb | hb <;>
      simp [hb, bOrA, one_ne_zero_pam]

theorem relKA_hasFree {K v : PAM M} (hv : v < K) (φ : PAM M) (hφ : freshVarA φ ≤ K) :
    hasFreeA v (relKA K φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ K₀ v₀ : PAM M, v₀ < K₀ → freshVarA φ₀ ≤ K₀ →
      hasFreeA v₀ (relKA K₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 2 < xs 1 → freshVarA (xs 0) ≤ xs 1 →
        hasFreeA (xs 2) (relKA (xs 1) (xs 0)) = hasFreeA (xs 2) (xs 0)) :=
      paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 1))
        (paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
          (paDef_eq
            (paFun_hasFreeA (paFun_proj 2) (paFun_relKA (paFun_proj 1) (paFun_proj 0)))
            (paFun_hasFreeA (paFun_proj 2) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih K₀ v₀ hv₀ hle ↦ ?_) φ K v hv hφ
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relKA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relKA_eq]
  · rw [h, relKA_mem]
  · rw [h, relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _))))]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    conv_lhs => rw [h, relKA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ K₀ v₀ hv₀ hle.1, ih _ hlt₂ K₀ v₀ hv₀ hle.2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    conv_lhs => rw [h, relKA_all, hasFreeA_all, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ K₀ v₀ hv₀ hle.2]
    by_cases hvz : v₀ = fArg1A c
    · subst hvz; simp [bEqA, bNotA, bAndA]
    · rw [fWFA_hasFree hvz hv₀]
      rcases hasFreeA_bit v₀ (fArg2A c) with hf | hf <;>
        simp [bEqA, bNotA, bAndA, bOrA, hvz, hf, one_ne_zero_pam]

theorem cgbRelA_hasFree {K c v : PAM M} (hc : c ≤ K) (hv : v < K) :
    hasFreeA v (cgbRelA K c) = hasFreeA v (cgbDecA c) :=
  relKA_hasFree hv (cgbDecA c) (le_trans (freshVarA_cgbDecA_le c) hc)

theorem cgbRelA_cI_iff (K a b Γ : PAM M) :
    NDProvA (ZFAxA (M := M)) Γ
      (fIffA (cgbRelA K (cIA (PAM M) a b)) (fImpA (cgbRelA K a) (cgbRelA K b))) := by
  simp only [cgbRelA, cgbDecA_cI (cIA_ne_zero a b), relKA_imp]
  exact ndProvA_iffRefl _ Γ _

theorem cgbRelA_cI {K a b : PAM M} (h0 : cIA (PAM M) a b ≠ 0) :
    cgbRelA K (cIA (PAM M) a b) = fImpA (cgbRelA K a) (cgbRelA K b) := by
  simp only [cgbRelA, cgbDecA_cI h0, relKA_imp]

theorem cgbRelA_cI_eq (K a b : PAM M) :
    cgbRelA K (cIA (PAM M) a b) = fImpA (cgbRelA K a) (cgbRelA K b) :=
  cgbRelA_cI (cIA_ne_zero a b)

theorem cgbRelA_cI' {K a b : PAM M} (_h0 : ¬ (a = 0 ∧ b = 0)) :
    cgbRelA K (cIA (PAM M) a b) = fImpA (cgbRelA K a) (cgbRelA K b) :=
  cgbRelA_cI (cIA_ne_zero a b)

theorem cgbRelA_cQ (K x a : PAM M) :
    cgbRelA K (cQA (PAM M) x a) = fAllA x (fImpA (fWFA K x) (cgbRelA K a)) := by
  simp only [cgbRelA, cgbDecA_cQ, relKA_all]

theorem cgbRelA_cM (K a b : PAM M) :
    cgbRelA K (cMA (PAM M) a b) = fNegA (fMemA b a) := by
  simp only [cgbRelA, cgbDecA_cM, relKA_neg, relKA_mem]

theorem cgbRelA_cE (K a b : PAM M) :
    cgbRelA K (cEA (PAM M) a b) = fNegA (fEqA a b) := by
  simp only [cgbRelA, cgbDecA_cE, relKA_neg, relKA_eq]

theorem cgbRelA_cF (K : PAM M) :
    cgbRelA K (cFA (PAM M)) = fBotA M := by
  simp only [cgbRelA, cgbDecA_cF, relKA_bot]

theorem cgbRelA_one (K : PAM M) : cgbRelA K (1 : PAM M) = fBotA M := by
  simp only [cgbRelA, cgbDecA_one, relKA_bot]

/-! ### Variable Lists, `wfMapA`, `freeVarsUpToA`, and `ndDischargeListA` -/

def wfMapStep (L : PAM M → PAM M → PAM M → Prop) (S K res : PAM M) : Prop :=
  (S = 0 ∧ res = 0) ∨
  (S ≠ 0 ∧ ∃ r : PAM M, L (fListTailA S) K r ∧ res = fConsA (fWFA K (fListHeadA S)) r)

theorem wfMapStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {S K res : PAM M}
    (hm : ∀ S' K' res', S' < S → L₁ S' K' res' → L₂ S' K' res')
    (h : wfMapStep L₁ S K res) : wfMapStep L₂ S K res := by
  rcases h with h0 | ⟨hS, r, hl, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hS, r, hm _ _ _ (fListTailA_lt hS) hl, hr⟩

noncomputable def wfMapSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := wfMapStep
  mono := wfMapStep_mono
  det {L₁ L₂ S K r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨h01, hr1⟩ | ⟨hS1, a₁, hl1, hr1⟩ <;>
    rcases hs2 with ⟨h02, hr2⟩ | ⟨hS2, a₂, hl2, hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd h01 hS2
    · exact absurd h02 hS1
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fListTailA_lt hS1) hl1 hl2
      rw [hr1, hr2, ha]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfk : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hd0 := paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd1 := paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
          (paFun_fListTailA (paFun_weaken hfc)) (paFun_weaken hfk) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fConsA (paFun_fWFA (paFun_weaken hfk) (paFun_fListHeadA (paFun_weaken hfc)))
            (paFun_proj (Fin.last 3))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [wfMapStep, fe]
      try simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 hd1)
  step_ex S K ih := by
    by_cases hS : S = 0
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := wfMapStep) wfMapStep_mono S K 0 (Or.inl ⟨hS, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fListTailA S) (fListTailA_lt hS) K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := wfMapStep) wfMapStep_mono ht1 hl1 S K
          (fConsA (fWFA K (fListHeadA S)) r1) (fListTailA_lt hS)
          (fun _ l1 ↦ Or.inr ⟨hS, r1, l1, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩

/-- Map `v ↦ fWFA K v` over an encoded variable list `S`. -/
noncomputable def wfMapA (K S : PAM M) : PAM M :=
  (wfMapSpec M).eval S K

theorem paFun_wfMapA {k : ℕ} {fK fS : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hS : PAFunN k fS) :
    PAFunN k (fun xs ↦ wfMapA (fK xs) (fS xs)) :=
  (wfMapSpec M).paFun_app hS hK

@[simp] theorem wfMapA_zero (K : PAM M) : wfMapA K 0 = 0 := by
  have h := (wfMapSpec M).spec (0 : PAM M) K
  unfold wfMapA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

theorem wfMapA_cons (K v S : PAM M) :
    wfMapA K (fConsA v S) = fConsA (fWFA K v) (wfMapA K S) := by
  have h := (wfMapSpec M).spec (fConsA v S) K
  unfold wfMapA at h ⊢
  rcases h with ⟨h0, _⟩ | ⟨_, r, ⟨_, hr⟩, hres⟩
  · exact absurd h0 (fConsA_ne_zero v S)
  · rw [fListTailA_cons] at hr
    rw [hres, fListHeadA_cons, ← hr]

theorem wfMapA_append (K L S : PAM M) :
    wfMapA K (fListAppendA L S) = fListAppendA (wfMapA K L) (wfMapA K S) := by
  have hdef : PADef1 (fun L₀ : PAM M ↦ ∀ K₀ S₀ : PAM M,
      wfMapA K₀ (fListAppendA L₀ S₀) = fListAppendA (wfMapA K₀ L₀) (wfMapA K₀ S₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        wfMapA (xs 1) (fListAppendA (xs 0) (xs 2)) =
          fListAppendA (wfMapA (xs 1) (xs 0)) (wfMapA (xs 1) (xs 2))) :=
      paDef_eq
        (paFun_wfMapA (paFun_proj 1) (paFun_fListAppendA (paFun_proj 0) (paFun_proj 2)))
        (paFun_fListAppendA (paFun_wfMapA (paFun_proj 1) (paFun_proj 0))
          (paFun_wfMapA (paFun_proj 1) (paFun_proj 2)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun S₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun L₀ ih K₀ S₀ ↦ ?_) L K S
  by_cases hL : L₀ = 0
  · subst hL; simp [fListAppendA_zero]
  · have hη := fConsA_eta hL
    conv_lhs => rw [hη, fListAppendA_cons, wfMapA_cons]
    conv_rhs => rw [hη, wfMapA_cons, fListAppendA_cons]
    rw [ih _ (fListTailA_lt hL) K₀ S₀]

theorem ctxMemA_wfMapA_iff (K ψ S : PAM M) :
    ctxMemA ψ (wfMapA K S) ↔ ∃ v : PAM M, fListHasA v S = 1 ∧ ψ = fWFA K v := by
  have hdef : PADef1 (fun S₀ : PAM M ↦ ∀ K₀ ψ₀ : PAM M,
      ctxMemA ψ₀ (wfMapA K₀ S₀) ↔ ∃ v : PAM M, fListHasA v S₀ = 1 ∧ ψ₀ = fWFA K₀ v) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        ctxMemA (xs 2) (wfMapA (xs 1) (xs 0)) ↔
          ∃ v : PAM M, fListHasA v (xs 0) = 1 ∧ xs 2 = fWFA (xs 1) v) :=
      paDef_iff
        (paDef_ctxMemA (paFun_proj 2) (paFun_wfMapA (paFun_proj 1) (paFun_proj 0)))
        (paDef_ex (paDef_and
          (paDef_eq (paFun_fListHasA (paFun_proj (Fin.last 3)) (paFun_proj 0)) (paFun_const 1))
          (paDef_eq (paFun_proj 2) (paFun_fWFA (paFun_proj 1) (paFun_proj (Fin.last 3))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun ψ₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun S₀ ih K₀ ψ₀ ↦ ?_) S K ψ
  by_cases hS : S₀ = 0
  · subst hS
    simp only [wfMapA_zero, ctxMemA_zero_iff, fListHasA_zero, false_iff, not_exists, not_and]
    intro _ h1 _
    exact one_ne_zero_pam h1.symm
  · have hη := fConsA_eta hS
    conv_lhs => rw [hη, wfMapA_cons, ctxMemA_cons_iff]
    rw [ih _ (fListTailA_lt hS) K₀ ψ₀]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · refine ⟨fListHeadA S₀, ?_, rfl⟩
        conv_lhs => rhs; rw [hη]
        exact fListHasA_head_eq_one (fListHeadA S₀) (fListTailA S₀)
      · exact ⟨v, by rw [hη]; exact fListHasA_tail_eq_one hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      conv at hv => rw [hη, fListHasA_cons]
      rw [bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not] at hv
      rcases hv with rfl | htail
      · exact Or.inl rfl
      · refine Or.inr ⟨v, ?_, rfl⟩
        rcases fListHasA_bit v (fListTailA S₀) with h0 | h1
        · exact absurd h0 htail
        · exact h1

theorem ctxMemA_wfMapA_of {K v S : PAM M} (h : fListHasA v S = 1) :
    ctxMemA (fWFA K v) (wfMapA K S) :=
  (ctxMemA_wfMapA_iff K (fWFA K v) S).mpr ⟨v, h, rfl⟩

theorem ctxFreshA_wfMapA {K x S : PAM M} (hx : x < K) (hxS : fListHasA x S = 0) :
    CtxFreshA x (wfMapA K S) := by
  intro ψ hψ
  rcases (ctxMemA_wfMapA_iff K ψ S).mp hψ with ⟨v, hv, rfl⟩
  have hxv : x ≠ v := by rintro rfl; rw [hv] at hxS; exact one_ne_zero_pam hxS
  exact fWFA_hasFree hxv hx

/-- Discharge superfluous `fWFA K` hypotheses on variables in `L` not free in `θ`. -/
theorem ndDischargeListA (kS : StagesKitA M) {K : PAM M} (S θ L : PAM M)
    (hK : ∀ v : PAM M, fListHasA v L = 1 → v < K)
    (hS : ∀ v : PAM M, fListHasA v L = 1 → hasFreeA v θ = 1 → fListHasA v S = 1)
    (hd : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S)) θ) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) θ := by
  have hdef : PADef1 (fun L₀ : PAM M ↦
      (∀ v : PAM M, fListHasA v L₀ = 1 → v < K) →
      (∀ v : PAM M, fListHasA v L₀ = 1 → hasFreeA v θ = 1 → fListHasA v S = 1) →
      NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L₀ S)) θ →
      NDProvA (ZFAxA (M := M)) (wfMapA K S) θ) := by
    have p1b : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListHasA (xs 1) (xs 0) = 1 → xs 1 < K) :=
      paDef_imp
        (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
        (paDef_lt (paFun_proj 1) (paFun_const K))
    have p1 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
        ∀ v : PAM M, fListHasA v (xs 0) = 1 → v < K) := by
      refine paDefN_congr (fun xs ↦ forall_congr' fun v ↦ ?_) (paDef_all p1b)
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    have p2b : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListHasA (xs 1) (xs 0) = 1 → hasFreeA (xs 1) θ = 1 → fListHasA (xs 1) S = 1) :=
      paDef_imp
        (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
        (paDef_imp
          (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_const θ)) (paFun_const 1))
          (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_const S)) (paFun_const 1)))
    have p2 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
        ∀ v : PAM M, fListHasA v (xs 0) = 1 → hasFreeA v θ = 1 → fListHasA v S = 1) := by
      refine paDefN_congr (fun xs ↦ forall_congr' fun v ↦ ?_) (paDef_all p2b)
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    have p3 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
        NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA (xs 0) S)) θ) :=
      paDef_ndProvA paDef_zfAxA
        (paFun_wfMapA (paFun_const K) (paFun_fListAppendA (paFun_proj (0 : Fin 1)) (paFun_const S)))
        (paFun_const θ)
    have p4 : PADefN 1 (fun _ : Fin 1 → PAM M ↦
        NDProvA (ZFAxA (M := M)) (wfMapA K S) θ) :=
      paDef_ndProvA paDef_zfAxA (k := 1)
        (paFun_wfMapA (paFun_const (k := 1) K) (paFun_const (k := 1) S)) (paFun_const (k := 1) θ)
    exact paDef_imp p1 (paDef_imp p2 (paDef_imp p3 p4))
  refine strong_ind1 hdef (fun L₀ ih hK₀ hS₀ hd₀ ↦ ?_) L hK hS hd
  by_cases hL : L₀ = 0
  · subst hL; simpa [fListAppendA_zero] using hd₀
  · have hη := fConsA_eta hL
    let l := fListHeadA L₀
    let L' := fListTailA L₀
    have hl_in : fListHasA l L₀ = 1 := by
      rw [hη]; exact fListHasA_head_eq_one _ _
    have hlK : l < K := hK₀ l hl_in
    have hK' : ∀ v : PAM M, fListHasA v L' = 1 → v < K := fun v hv ↦
      hK₀ v (by rw [hη]; exact fListHasA_tail_eq_one hv)
    have hS' : ∀ v : PAM M, fListHasA v L' = 1 → hasFreeA v θ = 1 → fListHasA v S = 1 :=
      fun v hv ↦ hS₀ v (by rw [hη]; exact fListHasA_tail_eq_one hv)
    have hd1 : NDProvA (ZFAxA (M := M)) (fConsA (fWFA K l) (wfMapA K (fListAppendA L' S))) θ := by
      have heq : wfMapA K (fListAppendA L₀ S) =
          fConsA (fWFA K l) (wfMapA K (fListAppendA L' S)) := by
        conv_lhs => rw [hη, fListAppendA_cons, wfMapA_cons]
      rwa [← heq]
    refine ih L' (fListTailA_lt hL) hK' hS' ?_
    rcases fListHasA_bit l (fListAppendA L' S) with h0 | h1
    · have hlS0 : fListHasA l S = 0 := by
        rcases fListHasA_bit l S with hs0 | hs1
        · exact hs0
        · exfalso
          have hmem : fListHasA l (fListAppendA L' S) = 1 :=
            (fListHasA_append_eq_one l L' S).mpr (Or.inr hs1)
          rw [hmem] at h0
          exact one_ne_zero_pam h0
      have hθl : hasFreeA l θ = 0 := by
        rcases hasFreeA_bit l θ with hf0 | hf1
        · exact hf0
        · have hs1 := hS₀ l hl_in hf1
          rw [hs1] at hlS0
          exact absurd hlS0 one_ne_zero_pam
      exact ndProvA_exE (ctxFreshA_wfMapA hlK h0) hθl (kS.nonempty _ K l hlK) hd1
    · exact ndProvA_weaken (fun ψ hψ ↦ by
        rw [ctxMemA_cons_iff] at hψ
        rcases hψ with rfl | hψ'
        · exact ctxMemA_wfMapA_of h1
        · exact hψ') hd1

/-- `freeVarsUpToA n φ`: encoded list of variables `v < n` with `hasFreeA v φ = 1`. -/
def freeVarsUpToStep (L : PAM M → PAM M → PAM M → Prop) (n φ res : PAM M) : Prop :=
  (n = 0 ∧ res = 0) ∨
  (0 < n ∧ ∃ r : PAM M, L (n - 1) φ r ∧
    res = if hasFreeA (n - 1) φ = 1 then fConsA (n - 1) r else r)

theorem freeVarsUpToStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop}
    {n φ res : PAM M}
    (hm : ∀ n' φ' res', n' < n → L₁ n' φ' res' → L₂ n' φ' res')
    (h : freeVarsUpToStep L₁ n φ res) : freeVarsUpToStep L₂ n φ res := by
  rcases h with h0 | ⟨hn, r, hl, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hn, r, hm _ _ _ (sub_one_lt_of_pos hn) hl, hr⟩

noncomputable def freeVarsUpToSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := freeVarsUpToStep
  mono := freeVarsUpToStep_mono
  det {L₁ L₂ n φ r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨h01, hr1⟩ | ⟨hn1, a₁, hl1, hr1⟩ <;>
    rcases hs2 with ⟨h02, hr2⟩ | ⟨hn2, a₂, hl2, hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd h01 (ne_of_gt hn2)
    · exact absurd h02 (ne_of_gt hn1)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (sub_one_lt_of_pos hn1) hl1 hl2
      rw [hr1, hr2, ha]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfn : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfφ : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hnm1 : PAFunN 3 (fun xs ↦ entryC (fe xs) - 1) := paFun_sub hfn (paFun_const 1)
    have hd0 := paDef_and (paDef_eq hfn (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd1 := paDef_and (paDef_lt (paFun_const 0) hfn)
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfn)
          (paFun_weaken hnm1) (paFun_weaken hfφ) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_ite (paDef_eq (paFun_hasFreeA (paFun_weaken hnm1) (paFun_weaken hfφ))
            (paFun_const 1))
            (paFun_fConsA (paFun_weaken hnm1) (paFun_proj (Fin.last 3)))
            (paFun_proj (Fin.last 3))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [freeVarsUpToStep, fe]
      try simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 hd1)
  step_ex n φ ih := by
    by_cases hn : n = 0
    · obtain ⟨m, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freeVarsUpToStep) freeVarsUpToStep_mono n φ 0 (Or.inl ⟨hn,
          rfl⟩)
      exact ⟨m, a, d, res, htr, hb⟩
    · have hpos : 0 < n := lt_of_le_of_ne (zero_le_pam n) (Ne.symm hn)
      obtain ⟨m1, a1, d1, r1, ht1, hl1⟩ := ih (n - 1) (sub_one_lt_of_pos hpos) φ
      let res := if hasFreeA (n - 1) φ = 1 then fConsA (n - 1) r1 else r1
      obtain ⟨m, a, d, r, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := freeVarsUpToStep) freeVarsUpToStep_mono ht1 hl1 n φ
          res (sub_one_lt_of_pos hpos) (fun _ l1 ↦ Or.inr ⟨hpos, r1, l1, rfl⟩)
      exact ⟨m, a, d, r, htr, hb⟩

/-- List of all variables `v < n` with `hasFreeA v φ = 1`. -/
noncomputable def freeVarsUpToA (n φ : PAM M) : PAM M :=
  (freeVarsUpToSpec M).eval n φ

theorem paFun_freeVarsUpToA {k : ℕ} {fn fφ : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freeVarsUpToA (fn xs) (fφ xs)) :=
  (freeVarsUpToSpec M).paFun_app hn hφ

@[simp] theorem freeVarsUpToA_zero (φ : PAM M) : freeVarsUpToA 0 φ = 0 := by
  have h := (freeVarsUpToSpec M).spec (0 : PAM M) φ
  unfold freeVarsUpToA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hpos (lt_irrefl 0)

theorem freeVarsUpToA_succ (n φ : PAM M) :
    freeVarsUpToA (n + 1) φ =
      if hasFreeA n φ = 1 then fConsA n (freeVarsUpToA n φ) else freeVarsUpToA n φ := by
  have h := (freeVarsUpToSpec M).spec (n + 1) φ
  unfold freeVarsUpToA at h ⊢
  rcases h with ⟨h0, _⟩ | ⟨_, r, ⟨_, hr⟩, hres⟩
  · exact absurd h0 (add_one_ne_zero n)
  · rw [add_sub_one_pam n] at hr hres
    rw [hres, hr]

theorem fListHasA_freeVarsUpToA_iff (v n φ : PAM M) :
    fListHasA v (freeVarsUpToA n φ) = 1 ↔ v < n ∧ hasFreeA v φ = 1 := by
  have hdef : PADef1 (fun n₀ : PAM M ↦ ∀ v₀ φ₀ : PAM M,
      fListHasA v₀ (freeVarsUpToA n₀ φ₀) = 1 ↔ v₀ < n₀ ∧ hasFreeA v₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (xs 1) (freeVarsUpToA (xs 0) (xs 2)) = 1 ↔
          xs 1 < xs 0 ∧ hasFreeA (xs 1) (xs 2) = 1) :=
      paDef_iff
        (paDef_eq (paFun_fListHasA (paFun_proj 1)
          (paFun_freeVarsUpToA (paFun_proj 0) (paFun_proj 2))) (paFun_const 1))
        (paDef_and (paDef_lt (paFun_proj 1) (paFun_proj 0))
          (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 2)) (paFun_const 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun φ₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun n₀ ih v₀ φ₀ ↦ ?_) n v φ
  by_cases hn : n₀ = 0
  · subst hn; simp [not_lt_zero_pam, one_ne_zero_pam.symm]
  · obtain ⟨m, rfl⟩ := exists_add_one_of_ne_zero hn
    rw [freeVarsUpToA_succ]
    split_ifs with hfm
    · rw [fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not]
      have ihm := ih m (lt_succ_self_pam m) v₀ φ₀
      constructor
      · rintro (rfl | hm)
        · exact ⟨lt_succ_self_pam _, hfm⟩
        · have hm1 : fListHasA v₀ (freeVarsUpToA m φ₀) = 1 := by
            rcases fListHasA_bit v₀ (freeVarsUpToA m φ₀) with h0 | h1
            · exact absurd h0 hm
            · exact h1
          rcases ihm.mp hm1 with ⟨hlt, hf⟩
          exact ⟨lt_trans hlt (lt_succ_self_pam m), hf⟩
      · rintro ⟨hlt, hf⟩
        rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hlt) with hltm | rfl
        · right
          have hm1 := ihm.mpr ⟨hltm, hf⟩
          rw [hm1]; exact one_ne_zero_pam
        · left; rfl
    · rw [ih m (lt_succ_self_pam m) v₀ φ₀]
      constructor
      · rintro ⟨hlt, hf⟩; exact ⟨lt_trans hlt (lt_succ_self_pam m), hf⟩
      · rintro ⟨hlt, hf⟩
        rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hlt) with hltm | rfl
        · exact ⟨hltm, hf⟩
        · exact absurd hf hfm

theorem freeVarsUpToA_bot (n : PAM M) : freeVarsUpToA n (fBotA M) = 0 := by
  have hdef : PADef1 (fun n₀ : PAM M ↦ freeVarsUpToA n₀ (fBotA M) = 0) :=
    paDef_eq (paFun_freeVarsUpToA (paFun_proj 0) (paFun_const (fBotA M))) (paFun_const 0)
  refine strong_ind1 hdef (fun n₀ ih ↦ ?_) n
  by_cases hn : n₀ = 0
  · subst hn; simp
  · obtain ⟨m, rfl⟩ := exists_add_one_of_ne_zero hn
    rw [freeVarsUpToA_succ, hasFreeA_bot, ite_eq_right one_ne_zero_pam.symm]
    exact ih m (lt_succ_self_pam m)

theorem fListHasA_freeVarsUpToA_zero (v n φ : PAM M) (h : v < n → hasFreeA v φ = 0) :
    fListHasA v (freeVarsUpToA n φ) = 0 := by
  rcases fListHasA_bit v (freeVarsUpToA n φ) with h0 | h1
  · exact h0
  · rcases (fListHasA_freeVarsUpToA_iff v n φ).mp h1 with ⟨hlt, hf⟩
    rw [h hlt] at hf
    exact absurd hf.symm one_ne_zero_pam

end DecodeAndRel

/-! ## 4. Relativized Logical Axioms (`A5'`, `A7`, `A16`, `A2`) -/

section Axioms

variable {M : Type} [PAStructure M] [PAModel M]

private theorem axWrapA (kS : StagesKitA M) {K c vs S : PAM M} (hc : c ≤ K)
    (hvs : ∀ v : PAM M, fListHasA v vs = 1 → v < K)
    (hS : ∀ v : PAM M, hasFreeA v (cgbDecA c) = 1 → fListHasA v S = 1)
    (hd : NDProvA (ZFAxA (M := M)) (wfMapA K vs) (cgbRelA K c)) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K c) := by
  refine ndDischargeListA kS S (cgbRelA K c) vs hvs (fun v hv hf ↦ ?_) ?_
  · rw [cgbRelA_hasFree hc (hvs v hv)] at hf
    exact hS v hf
  · refine ndProvA_weaken (fun ψ hψ ↦ ?_) hd
    rw [wfMapA_append]
    exact fListHasA_append_left ψ _ _ hψ

/-- `A5'`: Quantifier swap `∀d∀a φ → ∀a∀d φ` relativized to `fWFA K`. -/
theorem ax_A5A (K a d h : PAM M) (hK : cAxA5'A (PAM M) a d h ≤ K) :
    NDProvA (ZFAxA (M := M)) 0 (cgbRelA K (cAxA5'A (PAM M) a d h)) := by
  have ha : a < K := by
    have h1 : a < cQA (PAM M) a h := left_lt_cQA a h
    have h2 : cQA (PAM M) a h < cQA (PAM M) d (cQA (PAM M) a h) := right_lt_cQA d (cQA (PAM M) a h)
    have h3 : cQA (PAM M) d (cQA (PAM M) a h) ≤ cAxA5'A (PAM M) a d h := by
      unfold cAxA5'A; exact left_le_cIA _ _
    exact lt_of_lt_of_le (lt_trans h1 h2) (le_trans h3 hK)
  have hd : d < K := by
    have h1 : d < cQA (PAM M) d h := left_lt_cQA d h
    have h2 : cQA (PAM M) d h < cQA (PAM M) a (cQA (PAM M) d h) := right_lt_cQA a (cQA (PAM M) d h)
    have h3 : cQA (PAM M) a (cQA (PAM M) d h) ≤ cAxA5'A (PAM M) a d h := by
      unfold cAxA5'A; exact right_le_cIA _ _
    exact lt_of_lt_of_le (lt_trans h1 h2) (le_trans h3 hK)
  have hne : ¬ (cQA (PAM M) d (cQA (PAM M) a h) = 0 ∧ cQA (PAM M) a (cQA (PAM M) d h) = 0) :=
    fun ⟨h1, _⟩ ↦ cQA_ne_zero d (cQA (PAM M) a h) h1
  unfold cAxA5'A
  rw [cgbRelA_cI' hne, cgbRelA_cQ, cgbRelA_cQ, cgbRelA_cQ, cgbRelA_cQ]
  by_cases had : a = d
  · subst had; exact ndProvA_id _ 0 _
  · refine ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_) (ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_)
        (ndProvA_impI ?_))))
    · rw [ctxMemA_cons_iff] at hψ
      rcases hψ with rfl | h0
      · simp only [hasFreeA_all_zero, hasFreeA_imp_zero]
        exact Or.inr ⟨fWFA_hasFree had ha, Or.inl trivial⟩
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · rw [ctxMemA_cons_iff] at hψ
      rcases hψ with rfl | hψ'
      · exact fWFA_hasFree (Ne.symm had) hd
      · rw [ctxMemA_cons_iff] at hψ'
        rcases hψ' with rfl | h0
        · simp only [hasFreeA_all_zero]; exact Or.inl trivial
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · exact ndProvA_impE
        (ndProvA_allE_same_any paDef_zfAxA
          (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp2A) hyp0A))
        hyp1A

/-- `A7`: Łukasiewicz tautology relativized to `fWFA K`. -/
theorem ax_A7A (K a d h u : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (cgbRelA K (cAxA7A (PAM M) a d h u)) := by
  unfold cAxA7A
  refine ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K _ _ 0)) (ndProvA_impI ?_)
  refine ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K _ _ _)) (ndProvA_impI ?_)
  refine ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K _ _ _)) (ndProvA_impI ?_)
  refine ndProvA_byContra ?_
  let Γb := fConsA (fNegA (cgbRelA K a)) (fConsA (cgbRelA K h)
    (fConsA (cgbRelA K (cIA (PAM M) d a)) (fConsA (cgbRelA K (cIA (PAM M) (cIA (PAM M) a u) d)) 0)))
  have hY1 : NDProvA (ZFAxA (M := M)) Γb (fImpA (cgbRelA K d) (cgbRelA K a)) :=
    ndProvA_impE (ndProvA_iffE1 (cgbRelA_cI_iff K d a Γb)) hyp2A
  have hX2 : NDProvA (ZFAxA (M := M)) Γb (fImpA (cgbRelA K (cIA (PAM M) a u)) (cgbRelA K d)) :=
    ndProvA_impE (ndProvA_iffE1 (cgbRelA_cI_iff K (cIA (PAM M) a u) d Γb)) hyp3A
  have hX1 : NDProvA (ZFAxA (M := M)) Γb (cgbRelA K (cIA (PAM M) a u)) :=
    ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K a u Γb))
      (ndProvA_impI (ndProvA_absurd hyp0A hyp1A))
  exact ndProvA_notE hyp0A (ndProvA_impE hY1 (ndProvA_impE hX2 hX1))

/-- `A16`: Relativized quantified excluded middle (under `fWFA K h`). -/
theorem ax_A16A (kS : StagesKitA M) (K a d h : PAM M) (hK0 : cAxA16A (PAM M) a d h ≤ K)
    (S : PAM M) (hS : ∀ v : PAM M, hasFreeA v (cgbDecA (cAxA16A (PAM M) a d h)) = 1 →
      fListHasA v S = 1) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K (cAxA16A (PAM M) a d h)) := by
  have hh : h < K := by
    have h1 := left_lt_cQA h (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) h a) (cFA (PAM M))) d)
    have h2 : cQA (PAM M) h (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) h a) (cFA (PAM M))) d) ≤
        cAxA16A (PAM M) a d h := by
      unfold cAxA16A; exact left_le_cIA _ _
    exact lt_of_lt_of_le h1 (le_trans h2 hK0)
  refine axWrapA kS (vs := fConsA h 0) hK0 (fun v hv ↦ ?_) hS ?_
  · simp only [fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    rcases hv with rfl
    exact hh
  · rw [wfMapA_cons, wfMapA_zero]
    unfold cAxA16A
    simp only [cgbRelA_cI_eq, cgbRelA_cQ, cgbRelA_cF]
    generalize cgbRelA K a = Ta
    generalize cgbRelA K d = Td
    have L : NDProvA (ZFAxA (M := M)) 0
        (fImpA (fAllA h (fImpA (fWFA K h) (fImpA (fNegA (fAllA h (fImpA (fWFA K h) Ta))) Td)))
          (fImpA (fNegA (fAllA h (fImpA (fWFA K h) Ta))) (fAllA h (fImpA (fWFA K h) Td)))) := by
      refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_) (ndProvA_impI ?_)))
      · rw [ctxMemA_cons_iff] at hψ
        rcases hψ with rfl | hψ'
        · simp only [hasFreeA_neg, hasFreeA_all_zero]; exact Or.inl trivial
        · rw [ctxMemA_cons_iff] at hψ'
          rcases hψ' with rfl | h0
          · simp only [hasFreeA_all_zero]; exact Or.inl trivial
          · exact False.elim ((ctxMemA_zero_iff _).mp h0)
      · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp2A) hyp0A) hyp1A
    refine ndProvA_impI (ndProvA_impI (ndProvA_byContra ?_))
    have hnZ : NDProvA (ZFAxA (M := M))
        (fConsA (fNegA Ta) (fConsA (fNegA (fAllA h (fImpA (fWFA K h) Td)))
          (fConsA (fAllA h (fImpA (fWFA K h) (fImpA (fNegA (fAllA h (fImpA (fWFA K h) Ta))) Td)))
            (fConsA (fWFA K h) 0))))
        (fNegA (fAllA h (fImpA (fWFA K h) Ta))) :=
      ndProvA_notI (ndProvA_notE hyp1A
        (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp0A) hyp4A))
    exact ndProvA_notE hyp1A (ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ L) hyp2A) hnZ)

/-- `A2`: Relativized `∃h, d = h` (under `fWFA K d`). -/
theorem ax_A2A (kS : StagesKitA M) (K d h : PAM M) (hK0 : cAxA2A (PAM M) d h ≤ K)
    (S : PAM M) (hS : ∀ v : PAM M, hasFreeA v (cgbDecA (cAxA2A (PAM M) d h)) = 1 →
      fListHasA v S = 1) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K (cAxA2A (PAM M) d h)) := by
  have hQ : cQA (PAM M) h (cEA (PAM M) d h) ≤ cAxA2A (PAM M) d h := by
    unfold cAxA2A; exact left_le_cIA _ _
  have hd : d < K :=
    lt_of_lt_of_le (lt_trans (left_lt_cEA d h) (right_lt_cQA h (cEA (PAM M) d h)))
      (le_trans hQ hK0)
  have hh : h < K := lt_of_lt_of_le (left_lt_cQA h (cEA (PAM M) d h)) (le_trans hQ hK0)
  refine axWrapA kS (vs := fConsA d 0) hK0 (fun v hv ↦ ?_) hS ?_
  · simp only [fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    rcases hv with rfl
    exact hd
  · rw [wfMapA_cons, wfMapA_zero]
    unfold cAxA2A
    simp only [cgbRelA_cI_eq, cgbRelA_cQ, cgbRelA_cE, cgbRelA_cF]
    refine ndProvA_impI ?_
    have hb1 : hasBoundA h (fImpA (fWFA K h) (fNegA (fEqA d h))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_eq, fWFA_hasBound hh, and_self]
    have hb2 : hasBoundA d (fImpA (fWFA K h) (fNegA (fEqA d h))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_eq, fWFA_hasBound hd, and_self]
    have he := ndProvA_allE (x := h) (y := d) hb1 hb2
      (hyp0A (Ax := ZFAxA (M := M)) (Γ := fConsA (fWFA K d) 0))
    rw [substA_imp, fWFA_subst_self d hh, substA_neg, substA_eq, ite_eq_left (rfl : h = h),
      ite_self] at he
    exact ndProvA_notE (ndProvA_impE he hyp1A) (ndProvA_eqRefl _ _ d)
end Axioms

/-! ## 5. Internalized Hull Template & the Gated Axiom `G` (`CGB2ToZFG` + `CGB2ToZF`) -/

section GTemplate

variable {M : Type} [PAStructure M] [PAModel M]

noncomputable def gTmplMdhA (d h : PAM M) : PAM M :=
  if d = h then fBotA M else fMemA d h

noncomputable def gTmplBA (K a d ψ : PAM M) : PAM M :=
  fAllA d (fImpA (fWFA K d) (fImpA ψ (fNegA (fAllA d (fImpA (fWFA K d) (fImpA ψ (fNegA
    (fMemA d a))))))))

noncomputable def gTmplSubA (K a d h : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (fMemA a h) (fMemA a d)))

noncomputable def gTmplSA (K a d h ψ : PAM M) : PAM M :=
  fAllA h (fImpA (fWFA K h) (fImpA (gTmplSubA K a d h) (gTmplBA K a d ψ)))

noncomputable def gTmplPA (K a d h ψ : PAM M) : PAM M :=
  fAllA d (fImpA (fWFA K d) (fImpA (fAllA h (fImpA (fWFA K h) (fImpA (gTmplSA K a d h ψ)
    (fNegA ψ))))
    (fNegA (fMemA d a))))

noncomputable def gTmplCoreA (K a d h ψ : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (gTmplPA K a d h ψ) (fNegA (gTmplBA K a d ψ))))

noncomputable def gTemplateA (K a d h ψ : PAM M) : PAM M :=
  fNegA (fImpA (fImpA (fNegA (fEqA h d)) (fAllA a (fImpA (fWFA K a) (fNegA (fEqA h d)))))
    (fImpA (fImpA (gTmplMdhA d h) (fAllA a (fImpA (fWFA K a) (gTmplMdhA d h))))
      (gTmplCoreA K a d h ψ)))

private noncomputable def gTClos2A (K ψ d h C u p w : PAM M) : PAM M :=
  fAllA p (fImpA (fWFA K p) (fImpA (fSubA K p u)
    (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
      (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p)))))))

private theorem gT_fSub_hasFree {x a b K : PAM M} (hxa : x ≠ a) (hxb : x ≠ b) (hxK : x < K) :
    hasFreeA x (fSubA K a b) = 0 := by
  simp [fSubA, bAndA_zero_iff, bNotA_zero_iff, bOrA_zero_iff,
    bEqA_zero_iff, ne_of_lt hxK, hxa, hxb]

private theorem gT_fSub_hasBound {x a b K : PAM M} (hxK : x < K) :
    hasBoundA x (fSubA K a b) = 0 := by
  simp [fSubA, bOrA_zero_iff, bEqA_zero_iff, ne_of_lt hxK]

private theorem gT_fSub_subst_left {K a b x y : PAM M} (hbx : b ≠ x) (hxK : x < K) :
    substA x y (fSubA K a b) = fSubA K (if a = x then y else a) b := by
  have hKx : K ≠ x := ne_of_gt hxK
  simp [fSubA, hKx, hbx]

private theorem gT_fSub_subst_right {K a b x y : PAM M} (hax : a ≠ x) (hxK : x < K) :
    substA x y (fSubA K a b) = fSubA K a (if b = x then y else b) := by
  have hKx : K ≠ x := ne_of_gt hxK
  simp [fSubA, hKx, hax]

private theorem gT_psi2_hasBound {v ψ d h u p : PAM M} :
    hasBoundA v (psi2A ψ d h u p) = hasBoundA v ψ := by
  simp [psi2A, hasBoundA_substA]

private theorem gT_psi2_usesVar {v ψ d h u p : PAM M} (hvu : v ≠ u) (hvp : v ≠ p)
    (hψv : usesVarA v ψ = 0) : usesVarA v (psi2A ψ d h u p) = 0 := by
  unfold psi2A
  by_cases hvh : v = h
  · subst hvh
    exact usesVarA_substA_self hvp
      (by rw [hasBoundA_substA]; exact hasBoundA_eq_zero_of_usesVarA hψv)
  · rw [usesVarA_substA_ne hvh hvp]
    by_cases hvd : v = d
    · subst hvd; exact usesVarA_substA_self hvu (hasBoundA_eq_zero_of_usesVarA hψv)
    · rw [usesVarA_substA_ne hvd hvu]; exact hψv

private theorem gT_psi2_hasFree_d {ψ d h u p : PAM M} (hdh : d ≠ h) (hdp : d ≠ p) (hdu : d ≠ u)
    (hψbu : hasBoundA u ψ = 0) :
    hasFreeA d (psi2A ψ d h u p) = 0 := by
  unfold psi2A
  rw [hasFreeA_substA_ne hdh hdp]
  exact hasFreeA_substA_self hdu hψbu

private theorem gT_psi2_subst_u {ψ : PAM M} {d h u p : PAM M} (hdh : d ≠ h) (huh : u ≠ h)
    (hup : u ≠ p) (hψu : usesVarA u ψ = 0) :
    substA u d (psi2A ψ d h u p) = substA h p ψ := by
  unfold psi2A
  rw [substA_comm huh.symm hdh.symm hup.symm, substA_cancel hψu, substA_self]

private theorem gT_psi2_subst_p {ψ : PAM M} {d h w p : PAM M} (hpw : p ≠ w)
    (hψp : usesVarA p ψ = 0) :
    substA p h (psi2A ψ d h w p) = substA d w ψ := by
  unfold psi2A
  have hup : usesVarA p (substA d w ψ) = 0 := by
    by_cases hpd : p = d
    · subst hpd; exact usesVarA_substA_self hpw (hasBoundA_eq_zero_of_usesVarA hψp)
    · rw [usesVarA_substA_ne hpd hpw]; exact hψp
  rw [substA_cancel hup, substA_self]

private theorem gT_seed_hasFree_d {K ψ d C w : PAM M} (hd : d < K) (hdw : d ≠ w)
    (hdC : d ≠ C) (hψbw : hasBoundA w ψ = 0) :
    hasFreeA d (hullSeedA K ψ d C w) = 0 := by
  have h1 : hasFreeA d (substA d w ψ) = 0 := hasFreeA_substA_self hdw hψbw
  simp only [hullSeedA, hasFreeA_imp_zero, hasFreeA_ex_zero, hasFreeA_and_zero,
    hasFreeA_mem_zero, fWFA_hasFree hdw hd, h1, ne_eq, hdw, hdC, not_false_eq_true, and_self,
    or_true]

private theorem gT_clos_hasFree_d {K ψ d h C u p w : PAM M} (hd : d < K)
    (hdh : d ≠ h) (hdC : d ≠ C) (hdu : d ≠ u) (hdp : d ≠ p) (hdw : d ≠ w)
    (hψbu : hasBoundA u ψ = 0) (hψbw : hasBoundA w ψ = 0) :
    hasFreeA d (hullClosA K ψ d h C u p w) = 0 := by
  have hf1 : hasFreeA d (psi2A ψ d h u p) = 0 := gT_psi2_hasFree_d hdh hdp hdu hψbu
  have hf2 : hasFreeA d (psi2A ψ d h w p) = 0 := gT_psi2_hasFree_d hdh hdp hdw hψbw
  simp only [hullClosA, hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_and_zero, hasFreeA_ex_zero,
    hasFreeA_mem_zero, fWFA_hasFree hdu hd, fWFA_hasFree hdp hd, fWFA_hasFree hdw hd,
    hf1, hf2, gT_fSub_hasFree hdp hdu hd, ne_eq, hdu, hdC, hdp, hdw, not_false_eq_true, and_self,
    or_true]

private theorem gT_seed_to_B {K d C w : PAM M} {ψ : PAM M} (hd : d < K) (hw : w < K)
    (hCd : C ≠ d) (hwd : w ≠ d) (hwC : w ≠ C) (hψw : usesVarA w ψ = 0)
    (hψbd : hasBoundA d ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (hullSeedA K ψ d C w) (gTmplBA K C d ψ)) := by
  have hdw : d ≠ w := hwd.symm
  have hψbw : hasBoundA w ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψw
  have hψfw : hasFreeA w ψ = 0 := hasFreeA_eq_zero_of_usesVarA hψw
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact gT_seed_hasFree_d hd hdw hCd.symm hψbw
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have e1 : substA w d (fAndA (fWFA K w) (substA d w ψ)) = fAndA (fWFA K d) ψ := by
      rw [substA_and, fWFA_subst_self d hw, substA_cancel hψw, substA_self]
    have hb1 : hasBoundA w (fAndA (fWFA K w) (substA d w ψ)) = 0 := by
      rw [hasBoundA_and_zero]
      exact ⟨fWFA_hasBound hw, by rw [hasBoundA_substA]; exact hψbw⟩
    have hb2 : hasBoundA d (fAndA (fWFA K w) (substA d w ψ)) = 0 := by
      rw [hasBoundA_and_zero]
      exact ⟨fWFA_hasBound hd, by rw [hasBoundA_substA]; exact hψbd⟩
    have hex : NDProvA (ZFAxA (M := M))
        (fConsA ψ (fConsA (fWFA K d) (fConsA (hullSeedA K ψ d C w) 0)))
        (fExA w (fAndA (fWFA K w) (substA d w ψ))) :=
      ndProvA_exI hb1 hb2 (by rw [e1]; exact ndProvA_andI hyp1A hyp0A)
    have hex2 : NDProvA (ZFAxA (M := M))
        (fConsA ψ (fConsA (fWFA K d) (fConsA (hullSeedA K ψ d C w) 0)))
        (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (substA d w ψ)))) :=
      ndProvA_impE hyp2A hex
    refine ndProvA_exE (x := w) (fun χ hχ ↦ ?_) ?_ hex2 ?_
    · rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | hχ'
      · exact hψfw
      · rw [ctxMemA_cons_iff] at hχ'
        rcases hχ' with rfl | hχ''
        · exact fWFA_hasFree hwd hw
        · rw [ctxMemA_cons_iff] at hχ''
          rcases hχ'' with rfl | h0
          · simp only [hullSeedA, hasFreeA_imp_zero, hasFreeA_ex_zero]
            exact ⟨Or.inl trivial, Or.inl trivial⟩
          · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · simp only [hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_neg, hasFreeA_mem_zero,
        fWFA_hasFree hwd hw, hψfw, ne_eq, hwd, hwC, not_false_eq_true, and_self, or_true]
    · refine ndProvA_notI ?_
      have e2 : substA d w (fImpA (fWFA K d) (fImpA ψ (fNegA (fMemA d C)))) =
          fImpA (fWFA K w) (fImpA (substA d w ψ) (fNegA (fMemA w C))) := by
        simp only [substA_imp, substA_neg, substA_mem, fWFA_subst_self w hd, ite_true,
          ite_eq_right hCd]
      have hb_all1 : hasBoundA d (fImpA (fWFA K d) (fImpA ψ (fNegA (fMemA d C)))) = 0 := by
        simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_mem, fWFA_hasBound hd, hψbd,
          and_self]
      have hb_all2 : hasBoundA w (fImpA (fWFA K d) (fImpA ψ (fNegA (fMemA d C)))) = 0 := by
        simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_mem, fWFA_hasBound hw, hψbw,
          and_self]
      have hi := ndProvA_allE (x := d) (y := w) hb_all1 hb_all2
        (hyp0A (Ax := ZFAxA (M := M))
          (Γ := fConsA (fAndA (fWFA K w) (fAndA (fMemA w C) (substA d w ψ)))
            (fConsA ψ (fConsA (fWFA K d) (fConsA (hullSeedA K ψ d C w) 0)))))
      rw [e2] at hi
      exact ndProvA_notE
        (ndProvA_impE (ndProvA_impE hi (ndProvA_andE1 hyp1A)) (ndProvA_andE2 (ndProvA_andE2 hyp1A)))
        (ndProvA_andE1 (ndProvA_andE2 hyp1A))

private theorem gT_pull {Ax : PAM M → Prop} (hAx : PADef1 Ax) {K a d h : PAM M} {ψ : PAM M} :
    NDProvA Ax 0 (fImpA (fAllA h (fImpA (fWFA K h) (fImpA (gTmplSA K a d h ψ) (fNegA ψ))))
      (fImpA (gTmplSA K a d h ψ) (fAllA h (fImpA (fWFA K h) (fNegA ψ))))) := by
  refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [gTmplSA, hasFreeA_all_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · simp only [hasFreeA_all_zero]; exact Or.inl trivial
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any hAx hyp2A) hyp0A) hyp1A

private theorem gT_noWit {Ax : PAM M → Prop} {K h p : PAM M} {ψ : PAM M}
    (hp : p < K) (hh : h < K) (hph : p ≠ h) (hψp : usesVarA p ψ = 0)
    (hψbh : hasBoundA h ψ = 0) :
    NDProvA Ax 0 (fImpA (fAllA h (fImpA (fWFA K h) (fNegA ψ)))
      (fNegA (fExA p (fAndA (fWFA K p) (substA h p ψ))))) := by
  have hψbp : hasBoundA p ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψp
  have hψfp : hasFreeA p ψ = 0 := hasFreeA_eq_zero_of_usesVarA hψp
  refine ndProvA_impI (ndProvA_impI (ndProvA_notE hyp0A (ndProvA_allI (fun χ hχ ↦
    ?_) (ndProvA_notI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [hasFreeA_ex_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · simp only [hasFreeA_neg, hasFreeA_all_zero, hasFreeA_imp_zero, fWFA_hasFree hph hp, hψfp]
        exact Or.inr ⟨trivial, trivial⟩
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have e : substA h p (fImpA (fWFA K h) (fNegA ψ)) = fImpA (fWFA K p) (fNegA (substA h p ψ)) := by
      simp [substA_imp, substA_neg, fWFA_subst_self p hh]
    have hb1 : hasBoundA h (fImpA (fWFA K h) (fNegA ψ)) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, fWFA_hasBound hh, hψbh, and_self]
    have hb2 : hasBoundA p (fImpA (fWFA K h) (fNegA ψ)) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, fWFA_hasBound hp, hψbp, and_self]
    have hi := ndProvA_allE (x := h) (y := p) hb1 hb2
      (hyp2A (Ax := Ax) (Γ := 0) (a := fAndA (fWFA K p) (substA h p ψ))
        (b := fExA p (fAndA (fWFA K p) (substA h p ψ))))
    rw [e] at hi
    exact ndProvA_notE (ndProvA_impE hi (ndProvA_andE1 hyp0A)) (ndProvA_andE2 hyp0A)

private theorem gT_noWit_eq {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {K d p : PAM M} {ψ : PAM M} (hp : p < K) (hpd : p ≠ d) (hψp : usesVarA p ψ = 0) :
    NDProvA Ax 0 (fImpA (fWFA K d) (fImpA (fAllA d (fImpA (fWFA K d) (fNegA ψ)))
      (fNegA (fExA p (fAndA (fWFA K p) ψ))))) := by
  have hψfp : hasFreeA p ψ = 0 := hasFreeA_eq_zero_of_usesVarA hψp
  refine ndProvA_impI (ndProvA_impI (ndProvA_impI (ndProvA_notE hyp0A (ndProvA_allI (fun χ hχ ↦
    ?_) (ndProvA_notI ?_)))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [hasFreeA_ex_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | hχ''
      · simp only [hasFreeA_neg, hasFreeA_all_zero, hasFreeA_imp_zero, fWFA_hasFree hpd hp, hψfp]
        exact Or.inr ⟨trivial, trivial⟩
      · rw [ctxMemA_cons_iff] at hχ''
        rcases hχ'' with rfl | h0
        · exact fWFA_hasFree hpd hp
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_allE_same_any hAx hyp2A) hyp3A) (ndProvA_andE2 hyp0A)

private theorem gT_sub_to_fSub (kS : StagesKitA M) {K a d h : PAM M}
    (ha : a < K) (hd : d < K) (hh : h < K) (had : a ≠ d) (hah : a ≠ h) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA K h) (fImpA (gTmplSubA K a d h) (fSubA K h d))) := by
  have hall : NDProvA (ZFAxA (M := M)) (fConsA (gTmplSubA K a d h) (fConsA (fWFA K h) 0))
      (fAllA a (fImpA (fMemA a h) (fMemA a d))) := by
    refine ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI ?_)
    · rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | hχ'
      · simp only [gTmplSubA, hasFreeA_all_zero]; exact Or.inl trivial
      · rw [ctxMemA_cons_iff] at hχ'
        rcases hχ' with rfl | h0
        · exact fWFA_hasFree hah ha
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · have hWa : NDProvA (ZFAxA (M := M))
          (fConsA (fMemA a h) (fConsA (gTmplSubA K a d h) (fConsA (fWFA K h) 0))) (fWFA K a) :=
        ndProvA_impE (ndProvA_impE (kS.elem _ K h a hh ha hah.symm) hyp2A) hyp0A
      exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp1A) hWa) hyp0A
  have haK : a ≠ K := ne_of_lt ha
  have hhK : h ≠ K := ne_of_lt hh
  have hdK : d ≠ K := ne_of_lt hd
  have hren : NDProvA (ZFAxA (M := M)) 0
      (fIffA (fSubA K h d) (fAllA a (substA K a (fImpA (fMemA K h) (fMemA K d))))) :=
    ndProvA_alphaRename 0 K a (fImpA (fMemA K h) (fMemA K d))
      (by simp only [hasBoundA_imp_zero, hasBoundA_mem, and_self])
      (by simp only [hasBoundA_imp_zero, hasBoundA_mem, and_self])
      (by
        simp only [usesVarA_imp, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff]
        exact ⟨⟨haK, hah⟩, haK, had⟩)
  have e : substA K a (fImpA (fMemA K h) (fMemA K d)) = fImpA (fMemA a h) (fMemA a d) := by
    simp only [substA_imp, substA_mem, ite_true, ite_eq_right hhK, ite_eq_right hdK]
  rw [e] at hren
  exact ndProvA_impI (ndProvA_impI (ndProvA_impE (ndProvA_weaken_nil _ (ndProvA_iffE2 hren)) hall))

private theorem gT_C2_body_subst {K ψ d h C p w : PAM M} (_hh : h < K) (hp : p < K)
    (hdp : d ≠ p) (hwp : w ≠ p) (hCp : C ≠ p) (hψp : usesVarA p ψ = 0) :
    substA p h (fImpA (fWFA K p) (fImpA (fSubA K p d)
      (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
        (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p))))))) =
      fImpA (fWFA K h) (fImpA (fSubA K h d) (hullSeedA K ψ d C w)) := by
  simp only [substA_imp, substA_ex, substA_and, substA_mem]
  rw [ite_eq_right hwp, fWFA_subst_self h hp, fWFA_subst_ne h hwp.symm hp,
    gT_fSub_subst_left hdp hp, ite_eq_left rfl, gT_psi2_subst_p hwp.symm hψp,
    ite_eq_right hwp, ite_eq_right hwp, ite_eq_right hCp]
  rfl

private theorem gT_C2_to_S (kS : StagesKitA M) {K ψ d h C p w : PAM M}
    (hd : d < K) (hh : h < K) (hC : C < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCh : C ≠ h) (hCp : C ≠ p) (hCw : C ≠ w) (hpw : p ≠ w)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψp : usesVarA p ψ = 0) (hψw : usesVarA w ψ = 0)
    (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (gTClos2A K ψ d h C d p w) (gTmplSA K C d h ψ)) := by
  have hψbp : hasBoundA p ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψp
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · have hpf : hasFreeA h (psi2A ψ d h w p) = 0 := by
        unfold psi2A; exact hasFreeA_substA_self hph.symm (by rw [hasBoundA_substA]; exact hψbp)
      simp only [gTClos2A, hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_ex_zero,
        hasFreeA_and_zero, hasFreeA_mem_zero, fWFA_hasFree hph.symm hh, fWFA_hasFree hwh.symm hh,
        gT_fSub_hasFree hph.symm hdh.symm hh, hpf, ne_eq, hph.symm, hwh.symm, hCh.symm,
        not_false_eq_true, and_self, or_true]
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have hfs : NDProvA (ZFAxA (M := M))
        (fConsA (gTmplSubA K C d h) (fConsA (fWFA K h) (fConsA (gTClos2A K ψ d h C d p w) 0)))
        (fSubA K h d) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (gT_sub_to_fSub kS hC hd hh hCd hCh)) hyp1A)
        hyp0A
    have hb1 : hasBoundA p (fImpA (fWFA K p) (fImpA (fSubA K p d)
        (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
          (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p))))))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_mem,
        fWFA_hasBound hp, gT_fSub_hasBound hp, gT_psi2_hasBound,
        ne_eq, hpw, hψbp, not_false_eq_true, and_self]
    have hb2 : hasBoundA h (fImpA (fWFA K p) (fImpA (fSubA K p d)
        (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
          (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p))))))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_mem,
        fWFA_hasBound hh, gT_fSub_hasBound hh, gT_psi2_hasBound,
        ne_eq, hwh.symm, hψbh, not_false_eq_true, and_self]
    have hi := ndProvA_allE (x := p) (y := h) hb1 hb2
      (hyp2A (Ax := ZFAxA (M := M)) (Γ := 0) (a := gTmplSubA K C d h) (b := fWFA K h)
        (c := gTClos2A K ψ d h C d p w))
    rw [gT_C2_body_subst hh hp hpd.symm hpw.symm hCp hψp] at hi
    have hseed := ndProvA_impE (ndProvA_impE hi hyp1A) hfs
    exact ndProvA_impE (ndProvA_weaken_nil _ (gT_seed_to_B hd hw hCd hwd hCw.symm hψw hψbd)) hseed

private theorem gT_clos_body_subst {K ψ d h C u p w : PAM M} (_hd : d < K) (hu : u < K)
    (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huw : u ≠ w) (hCu : C ≠ u)
    (hψu : usesVarA u ψ = 0) (_hψbd : hasBoundA d ψ = 0) (_hψbh : hasBoundA h ψ = 0) :
    substA u d (fImpA (fWFA K u) (fImpA (fMemA u C)
      (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p))) (gTClos2A K ψ d h C u p w)))) =
      fImpA (fWFA K d) (fImpA (fMemA d C)
        (fAndA (fExA p (fAndA (fWFA K p) (substA h p ψ))) (gTClos2A K ψ d h C d p w))) := by
  have hu2 : hasFreeA u (psi2A ψ d h w p) = 0 :=
    hasFreeA_eq_zero_of_usesVarA (gT_psi2_usesVar huw hup hψu)
  simp only [substA_imp, substA_mem, substA_and, substA_ex, substA_all, gTClos2A,
    ite_true, ite_eq_right hCu, ite_eq_right hup.symm, ite_eq_right huw.symm,
    fWFA_subst_self d hu, fWFA_subst_ne d hup hu, fWFA_subst_ne d huw hu,
    gT_psi2_subst_u hdh huh hup hψu, gT_fSub_subst_right hup.symm hu, substA_noop hu2]

private theorem gT_clos_inst {Γ K ψ d h C u p w : PAM M}
    (hd : d < K) (hu : u < K) (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huw : u ≠ w)
    (hpd : p ≠ d) (hwd : w ≠ d) (hCu : C ≠ u)
    (hψu : usesVarA u ψ = 0) (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0)
    (hcl : NDProvA (ZFAxA (M := M)) Γ (hullClosA K ψ d h C u p w))
    (hWd : NDProvA (ZFAxA (M := M)) Γ (fWFA K d))
    (hm : NDProvA (ZFAxA (M := M)) Γ (fMemA d C)) :
    NDProvA (ZFAxA (M := M)) Γ
      (fAndA (fExA p (fAndA (fWFA K p) (substA h p ψ))) (gTClos2A K ψ d h C d p w)) := by
  have hψbu : hasBoundA u ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψu
  have hb1 : hasBoundA u (fImpA (fWFA K u) (fImpA (fMemA u C)
      (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p))) (gTClos2A K ψ d h C u p w)))) = 0 := by
    simp only [gTClos2A, hasBoundA_imp_zero, hasBoundA_mem, hasBoundA_and_zero, hasBoundA_ex_zero,
      hasBoundA_all_zero, fWFA_hasBound hu, gT_fSub_hasBound hu, gT_psi2_hasBound,
      ne_eq, hup, huw, hψbu, not_false_eq_true, and_self]
  have hb2 : hasBoundA d (fImpA (fWFA K u) (fImpA (fMemA u C)
      (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p))) (gTClos2A K ψ d h C u p w)))) = 0 := by
    simp only [gTClos2A, hasBoundA_imp_zero, hasBoundA_mem, hasBoundA_and_zero, hasBoundA_ex_zero,
      hasBoundA_all_zero, fWFA_hasBound hd, gT_fSub_hasBound hd, gT_psi2_hasBound,
      ne_eq, hpd.symm, hwd.symm, hψbd, not_false_eq_true, and_self]
  have hi := ndProvA_allE (x := u) (y := d) hb1 hb2 hcl
  rw [gT_clos_body_subst hd hu hdh huh hup huw hCu hψu hψbd hψbh] at hi
  exact ndProvA_impE (ndProvA_impE hi hWd) hm

private theorem gT_clos_to_P (kS : StagesKitA M) {K ψ d h C u p w : PAM M}
    (hd : d < K) (hh : h < K) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCh : C ≠ h) (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w)
    (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d)
    (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0) (hψw : usesVarA w ψ = 0)
    (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (hullClosA K ψ d h C u p w) (gTmplPA K C d h ψ)) := by
  have hψbu : hasBoundA u ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψu
  have hψbw : hasBoundA w ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψw
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI (ndProvA_notI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact gT_clos_hasFree_d hd hdh hCd.symm hud.symm hpd.symm hwd.symm hψbu hψbw
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · let Γ := fConsA (fMemA d C)
        (fConsA (fAllA h (fImpA (fWFA K h) (fImpA (gTmplSA K C d h ψ) (fNegA ψ))))
          (fConsA (fWFA K d) (fConsA (hullClosA K ψ d h C u p w) 0)))
    have hc := gT_clos_inst (Γ := Γ) hd hu hdh huh hup huw hpd hwd hCu hψu hψbd hψbh
      hyp3A hyp2A hyp0A
    have hS : NDProvA (ZFAxA (M := M)) Γ (gTmplSA K C d h ψ) :=
      ndProvA_impE (ndProvA_weaken_nil Γ (gT_C2_to_S kS hd hh hC hp hw hdh hCd hCh hCp hCw
        hpw hpd hph hwd hwh hψp hψw hψbd hψbh)) (ndProvA_andE2 hc)
    have hAll : NDProvA (ZFAxA (M := M)) Γ (fAllA h (fImpA (fWFA K h) (fNegA ψ))) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Γ (gT_pull paDef_zfAxA)) hyp1A) hS
    have hNW : NDProvA (ZFAxA (M := M)) Γ (fNegA (fExA p (fAndA (fWFA K p) (substA h p ψ)))) :=
      ndProvA_impE (ndProvA_weaken_nil Γ (gT_noWit hp hh hph hψp hψbh)) hAll
    exact ndProvA_notE hNW (ndProvA_andE1 hc)

private theorem gT_B_to_S_eq {Ax : PAM M → Prop} {K C d : PAM M} {ψ : PAM M} :
    NDProvA Ax 0 (fImpA (gTmplBA K C d ψ) (gTmplSA K C d d ψ)) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI hyp2A)))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · simp only [gTmplBA, hasFreeA_all_zero]; exact Or.inl trivial
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem gT_clos_to_P_eq {K ψ d h C u p w : PAM M}
    (hd : d < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCu : C ≠ u) (hCw : C ≠ w)
    (hup : u ≠ p) (huw : u ≠ w) (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hwd : w ≠ d)
    (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0) (hψw : usesVarA w ψ = 0)
    (hψh : usesVarA h ψ = 0) (hψbd : hasBoundA d ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0
      (fImpA (hullSeedA K ψ d C w) (fImpA (hullClosA K ψ d h C u p w) (gTmplPA K C d d ψ))) := by
  have hψbu : hasBoundA u ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψu
  have hψbw : hasBoundA w ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψw
  have hψbh : hasBoundA h ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψh
  refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
      (ndProvA_impI (ndProvA_impI (ndProvA_notI ?_)))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · exact gT_clos_hasFree_d hd hdh hCd.symm hud.symm hpd.symm hwd.symm hψbu hψbw
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · exact gT_seed_hasFree_d hd hwd.symm hCd.symm hψbw
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · let Γ := fConsA (fMemA d C)
        (fConsA (fAllA d (fImpA (fWFA K d) (fImpA (gTmplSA K C d d ψ) (fNegA ψ))))
          (fConsA (fWFA K d) (fConsA (hullClosA K ψ d h C u p w)
            (fConsA (hullSeedA K ψ d C w) 0))))
    have hc := gT_clos_inst (Γ := Γ) hd hu hdh huh hup huw hpd hwd hCu hψu hψbd hψbh
      hyp3A hyp2A hyp0A
    rw [substA_noop (hasFreeA_eq_zero_of_usesVarA hψh)] at hc
    have hB : NDProvA (ZFAxA (M := M)) Γ (gTmplBA K C d ψ) :=
      ndProvA_impE (ndProvA_weaken_nil Γ (gT_seed_to_B hd hw hCd hwd hCw.symm hψw hψbd)) hyp4A
    have hS : NDProvA (ZFAxA (M := M)) Γ (gTmplSA K C d d ψ) :=
      ndProvA_impE (ndProvA_weaken_nil Γ gT_B_to_S_eq) hB
    have hAll : NDProvA (ZFAxA (M := M)) Γ (fAllA d (fImpA (fWFA K d) (fNegA ψ))) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Γ (gT_pull paDef_zfAxA)) hyp1A) hS
    have hNW : NDProvA (ZFAxA (M := M)) Γ (fNegA (fExA p (fAndA (fWFA K p) ψ))) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Γ (gT_noWit_eq paDef_zfAxA hp hpd hψp)) hyp2A)
        hAll
    exact ndProvA_notE hNW (ndProvA_andE1 hc)

private theorem gT_core_neg (kS : StagesKitA M) (hH : HullWFStmtA M)
    {K a d h u p w ψ : PAM M}
    (hψK : freshVarA ψ ≤ K) (ha : a < K) (hd : d < K) (hh : h < K) (hu : u < K) (hp : p < K)
    (hw : w < K) (hdh : d ≠ h) (had : a ≠ d) (hah : a ≠ h) (hau : a ≠ u) (hap : a ≠ p)
    (haw : a ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψa : usesVarA a ψ = 0) (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0)
    (hψw : usesVarA w ψ = 0) (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0) :
    NDProvA (ZFAxA (M := M)) (fConsA (fWFA K h) 0) (fNegA (gTmplCoreA K a d h ψ)) := by
  refine ndProvA_notI ?_
  have hull := hH (fConsA (gTmplCoreA K a d h ψ) (fConsA (fWFA K h) 0))
    K ψ d h a u p w hψK hd hh ha hu hp hw hdh had hah hau hap haw hup huw hpw
    hud huh hpd hph hwd hwh hψa hψu hψp hψw hψbd hψbh hyp1A
  refine ndProvA_exE (x := a) (fun χ hχ ↦ ?_) (hasFreeA_bot a) hull ?_
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [gTmplCoreA, hasFreeA_all_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · exact fWFA_hasFree hah ha
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE
      (ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp1A) (ndProvA_andE1 hyp0A))
        (ndProvA_impE (ndProvA_weaken_nil _
          (gT_clos_to_P kS hd hh ha hu hp hw hdh had hah hau hap haw
          hup huw hpw hud huh hpd hph hwd hwh hψu hψp hψw hψbd hψbh)) (ndProvA_andE1
            (ndProvA_andE2 hyp0A))))
      (ndProvA_impE (ndProvA_weaken_nil _ (gT_seed_to_B hd hw had hwd haw.symm hψw hψbd))
        (ndProvA_andE2 (ndProvA_andE2 hyp0A)))

private theorem gT_core_eq_hasFree {K a d h ψ : PAM M} (hh : h < K) (hha : h ≠ a)
    (hhd : h ≠ d) (hψh : hasFreeA h ψ = 0) : hasFreeA h (gTmplCoreA K a d d ψ) = 0 := by
  simp only [gTmplCoreA, gTmplPA, gTmplSA, gTmplSubA, gTmplBA,
    hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_neg, hasFreeA_mem_zero,
    fWFA_hasFree hha hh, fWFA_hasFree hhd hh, hψh,
    ne_eq, hha, hhd, not_false_eq_true, and_self, or_true]

private theorem gT_core_neg_eq (kS : StagesKitA M) (hH : HullWFStmtA M)
    {K a d h u p w ψ : PAM M}
    (hψK : freshVarA ψ ≤ K) (ha : a < K) (hd : d < K) (hh : h < K) (hu : u < K) (hp : p < K)
    (hw : w < K) (hdh : d ≠ h) (had : a ≠ d) (hah : a ≠ h) (hau : a ≠ u) (hap : a ≠ p)
    (haw : a ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψa : usesVarA a ψ = 0) (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0)
    (hψw : usesVarA w ψ = 0) (hψh : usesVarA h ψ = 0) (hψbd : hasBoundA d ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fNegA (gTmplCoreA K a d d ψ)) := by
  have hψbh : hasBoundA h ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψh
  refine ndProvA_notI ?_
  refine ndProvA_exE (x := h) (fun χ hχ ↦ ?_) (hasFreeA_bot h)
      (kS.nonempty (fConsA (gTmplCoreA K a d d ψ) 0) K h hh) ?_
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact gT_core_eq_hasFree hh hah.symm hdh.symm (hasFreeA_eq_zero_of_usesVarA hψh)
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have hull := hH (fConsA (fWFA K h) (fConsA (gTmplCoreA K a d d ψ) 0))
      K ψ d h a u p w hψK hd hh ha hu hp hw hdh had hah hau hap haw hup huw hpw
      hud huh hpd hph hwd hwh hψa hψu hψp hψw hψbd hψbh hyp0A
    refine ndProvA_exE (x := a) (fun χ hχ ↦ ?_) (hasFreeA_bot a) hull ?_
    · rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | hχ'
      · exact fWFA_hasFree hah ha
      · rw [ctxMemA_cons_iff] at hχ'
        rcases hχ' with rfl | h0
        · simp only [gTmplCoreA, hasFreeA_all_zero]; exact Or.inl trivial
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · exact ndProvA_notE
        (ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp2A) (ndProvA_andE1 hyp0A))
          (ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _
            (gT_clos_to_P_eq hd hu hp hw hdh had hau haw hup
            huw hud huh hpd hwd hψu hψp hψw hψh hψbd)) (ndProvA_andE2 (ndProvA_andE2 hyp0A)))
            (ndProvA_andE1 (ndProvA_andE2 hyp0A))))
        (ndProvA_impE (ndProvA_weaken_nil _ (gT_seed_to_B hd hw had hwd haw.symm hψw hψbd))
          (ndProvA_andE2 (ndProvA_andE2 hyp0A)))

private theorem gT_VN {Ax : PAM M → Prop} {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA Ax 0 (fImpA (fNegA (fEqA h d)) (fAllA a (fImpA (fWFA K a) (fNegA (fEqA h d))))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI hyp1A))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · simp only [hasFreeA_neg, hasFreeA_eq_zero, ne_eq, hah, had, not_false_eq_true, and_self]
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem gT_VM {Ax : PAM M → Prop} {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA Ax 0 (fImpA (gTmplMdhA d h) (fAllA a (fImpA (fWFA K a) (gTmplMdhA d h)))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI hyp1A))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · unfold gTmplMdhA
    split_ifs
    · exact hasFreeA_bot a
    · simp only [hasFreeA_mem_zero, ne_eq, had, hah, not_false_eq_true, and_self]
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem gT_template_of_notCore {Ax : PAM M → Prop} {K a d h ψ : PAM M}
    (had : a ≠ d) (hah : a ≠ h)
    (hnc : NDProvA Ax (fConsA (fWFA K h) 0) (fNegA (gTmplCoreA K a d h ψ))) :
    NDProvA Ax 0 (fImpA (fWFA K h) (gTemplateA K a d h ψ)) :=
  ndProvA_impI (ndProvA_notI (ndProvA_notE (weaken1A hnc)
    (ndProvA_impE (ndProvA_impE hyp0A (ndProvA_weaken_nil _ (gT_VN had hah)))
      (ndProvA_weaken_nil _ (gT_VM had hah)))))

private theorem gT_template_congr {Ax : PAM M → Prop} {K K' a d h φ ψ : PAM M}
    (hWa : NDProvA Ax 0 (fIffA (fWFA K a) (fWFA K' a)))
    (hWd : NDProvA Ax 0 (fIffA (fWFA K d) (fWFA K' d)))
    (hWh : NDProvA Ax 0 (fIffA (fWFA K h) (fWFA K' h)))
    (hφ : NDProvA Ax 0 (fIffA φ ψ)) :
    NDProvA Ax 0 (fIffA (gTemplateA K a d h φ) (gTemplateA K' a d h ψ)) := by
  have hB : NDProvA Ax 0 (fIffA (gTmplBA K a d φ) (gTmplBA K' a d ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hWd (ndProvA_impCongr hφ (ndProvA_notCongr
      (ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hWd (ndProvA_impCongr hφ
        (ndProvA_iffRefl Ax 0 _)))))))
  have hSub : NDProvA Ax 0 (fIffA (gTmplSubA K a d h) (gTmplSubA K' a d h)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_iffRefl Ax 0 _))
  have hS : NDProvA Ax 0 (fIffA (gTmplSA K a d h φ) (gTmplSA K' a d h ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hWh (ndProvA_impCongr hSub hB))
  have hP : NDProvA Ax 0 (fIffA (gTmplPA K a d h φ) (gTmplPA K' a d h ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hWd (ndProvA_impCongr
      (ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hWh (ndProvA_impCongr hS
        (ndProvA_notCongr hφ))))
      (ndProvA_iffRefl Ax 0 _)))
  have hC : NDProvA Ax 0 (fIffA (gTmplCoreA K a d h φ) (gTmplCoreA K' a d h ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_impCongr hP
      (ndProvA_notCongr hB)))
  exact ndProvA_notCongr (ndProvA_impCongr
    (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_iffRefl Ax 0 _))))
    (ndProvA_impCongr
      (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
        (ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_iffRefl Ax 0 _))))
      hC))

theorem relKA_shift (kS : StagesKitA M) {K K' : PAM M} (φ : PAM M)
    (h1 : freshVarA φ ≤ K) (h2 : freshVarA φ ≤ K') :
    NDProvA (ZFAxA (M := M)) 0 (fIffA (relKA K φ) (relKA K' φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ K₀ K'₀ : PAM M, freshVarA φ₀ ≤ K₀ → freshVarA φ₀ ≤ K'₀ →
      NDProvA (ZFAxA (M := M)) 0 (fIffA (relKA K₀ φ₀) (relKA K'₀ φ₀))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        freshVarA (xs 0) ≤ xs 1 → freshVarA (xs 0) ≤ xs 2 →
        NDProvA (ZFAxA (M := M)) 0 (fIffA (relKA (xs 1) (xs 0)) (relKA (xs 2) (xs 0)))) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
        (paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 2))
          (paDef_ndProvA paDef_zfAxA (paFun_const 0)
            (paFun_fIffA (paFun_relKA (paFun_proj 1) (paFun_proj 0))
              (paFun_relKA (paFun_proj 2) (paFun_proj 0)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun K'₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih K₀ K'₀ h1₀ h2₀ ↦ ?_) φ K K' h1 h2
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relKA_of_fTag_le_three (Or.inl hz), relKA_of_fTag_le_three (Or.inl hz)]
    exact ndProvA_iffRefl _ 0 _
  · rw [h, relKA_eq, relKA_eq]; exact ndProvA_iffRefl _ 0 _
  · rw [h, relKA_mem, relKA_mem]; exact ndProvA_iffRefl _ 0 _
  · rw [h, relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _)))),
        relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _))))]
    exact ndProvA_iffRefl _ 0 _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at h1₀ h2₀
    rw [h, relKA_imp, relKA_imp]
    exact ndProvA_impCongr (ih _ hlt₁ K₀ K'₀ h1₀.1 h2₀.1) (ih _ hlt₂ K₀ K'₀ h1₀.2 h2₀.2)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at h1₀ h2₀
    rw [h, relKA_all, relKA_all]
    exact ndProvA_allCongr (ctxFreshA_zero _)
      (ndProvA_impCongr (kS.shift 0 K₀ K'₀ (fArg1A c) h1₀.1 h2₀.1)
        (ih _ hlt₂ K₀ K'₀ h1₀.2 h2₀.2))

/-- **The `fWFA`-relativized `G_B2` axiom is provable inside `PAM M`** (given `fWFA K h`). -/
theorem gT_template_provableA (kS : StagesKitA M) (hH : HullWFStmtA M)
    (K a d h φ : PAM M) (had : a ≠ d) (hah : a ≠ h) (hK : max a (max d h) + 8 ≤ K)
    (hφ : ∀ v : PAM M, a ≤ v → v < K → hasFreeA v φ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA K h) (gTemplateA K a d h φ)) := by
  let m := max a (max d h)
  have hmA : a ≤ m := le_max_left _ _
  have hmD : d ≤ m := le_trans (le_max_left d h) (le_max_right _ _)
  have hmH : h ≤ m := le_trans (le_max_right d h) (le_max_right _ _)
  let B := max (freshVarA φ) K
  have hBφ : freshVarA φ ≤ B := le_max_left _ _
  have hKB : K ≤ B := le_max_right _ _
  let ψ := freshAlphaA B φ
  have hφψ : NDProvA (ZFAxA (M := M)) 0 (fIffA φ ψ) :=
    ndProvA_freshAlpha paDef_zfAxA 0 B φ hBφ
  have huse : ∀ v : PAM M, a ≤ v → v < K → usesVarA v ψ = 0 := fun v h1 h2 ↦ by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
    refine ⟨?_, hasBoundA_freshAlphaA_lt (lt_of_lt_of_le h2 hKB)⟩
    rw [hasFreeA_freshAlphaA hBφ]
    exact hφ v h1 h2
  have hbnd : ∀ v : PAM M, v < K → hasBoundA v ψ = 0 := fun v hv ↦
    hasBoundA_freshAlphaA_lt (lt_of_lt_of_le hv hKB)
  let K' := max (freshVarA ψ) K
  have hKK' : K ≤ K' := le_max_right _ _
  have hψK' : freshVarA ψ ≤ K' := le_max_left _ _
  have haK : a < K :=
    lt_of_le_of_lt hmA (lt_of_lt_of_le (by simpa using pam_add_nat_lt_add m (by decide : 0 < 8)) hK)
  have hdK : d < K :=
    lt_of_le_of_lt hmD (lt_of_lt_of_le (by simpa using pam_add_nat_lt_add m (by decide : 0 < 8)) hK)
  have hhK : h < K :=
    lt_of_le_of_lt hmH (lt_of_lt_of_le (by simpa using pam_add_nat_lt_add m (by decide : 0 < 8)) hK)
  have haK' : a < K' := lt_of_lt_of_le haK hKK'
  have hdK' : d < K' := lt_of_lt_of_le hdK hKK'
  have hhK' : h < K' := lt_of_lt_of_le hhK hKK'
  have hcongr : NDProvA (ZFAxA (M := M)) 0
      (fIffA (gTemplateA K a d h φ) (gTemplateA K' a d h ψ)) :=
    gT_template_congr (kS.shift 0 K K' a haK haK') (kS.shift 0 K K' d hdK hdK')
      (kS.shift 0 K K' h hhK hhK') hφψ
  have hm_add_lt_K : ∀ j : ℕ, j < 8 → m + (j : PAM M) < K := fun j hj ↦
    lt_of_lt_of_le (pam_add_nat_lt_add m hj) (by simpa using hK)
  have hm_add_lt_K' : ∀ j : ℕ, j < 8 → m + (j : PAM M) < K' := fun j hj ↦
    lt_of_lt_of_le (hm_add_lt_K j hj) hKK'
  have hm1K : m + 1 < K := by simpa using hm_add_lt_K 1 (by decide)
  have hm2K : m + 2 < K := by simpa using hm_add_lt_K 2 (by decide)
  have hm3K : m + 3 < K := by simpa using hm_add_lt_K 3 (by decide)
  have hm4K : m + 4 < K := by simpa using hm_add_lt_K 4 (by decide)
  have hm1K' : m + 1 < K' := lt_of_lt_of_le hm1K hKK'
  have hm2K' : m + 2 < K' := lt_of_lt_of_le hm2K hKK'
  have hm3K' : m + 3 < K' := lt_of_lt_of_le hm3K hKK'
  have hm4K' : m + 4 < K' := lt_of_lt_of_le hm4K hKK'
  have ha_lt_m1 : a < m + 1 := lt_of_le_of_lt hmA (lt_succ_self_pam m)
  have ha_lt_m2 : a < m + 2 :=
    lt_of_le_of_lt hmA (by simpa using pam_add_nat_lt_add m (by decide : 0 < 2))
  have ha_lt_m3 : a < m + 3 :=
    lt_of_le_of_lt hmA (by simpa using pam_add_nat_lt_add m (by decide : 0 < 3))
  have ha_lt_m4 : a < m + 4 :=
    lt_of_le_of_lt hmA (by simpa using pam_add_nat_lt_add m (by decide : 0 < 4))
  have hd_lt_m1 : d < m + 1 := lt_of_le_of_lt hmD (lt_succ_self_pam m)
  have hd_lt_m2 : d < m + 2 :=
    lt_of_le_of_lt hmD (by simpa using pam_add_nat_lt_add m (by decide : 0 < 2))
  have hd_lt_m3 : d < m + 3 :=
    lt_of_le_of_lt hmD (by simpa using pam_add_nat_lt_add m (by decide : 0 < 3))
  have hd_lt_m4 : d < m + 4 :=
    lt_of_le_of_lt hmD (by simpa using pam_add_nat_lt_add m (by decide : 0 < 4))
  have hh_lt_m1 : h < m + 1 := lt_of_le_of_lt hmH (lt_succ_self_pam m)
  have hh_lt_m2 : h < m + 2 :=
    lt_of_le_of_lt hmH (by simpa using pam_add_nat_lt_add m (by decide : 0 < 2))
  have hh_lt_m3 : h < m + 3 :=
    lt_of_le_of_lt hmH (by simpa using pam_add_nat_lt_add m (by decide : 0 < 3))
  have hm1_lt_m2 : m + 1 < m + 2 := by simpa using pam_add_nat_lt_add m (by decide : 1 < 2)
  have hm1_lt_m3 : m + 1 < m + 3 := by simpa using pam_add_nat_lt_add m (by decide : 1 < 3)
  have hm1_lt_m4 : m + 1 < m + 4 := by simpa using pam_add_nat_lt_add m (by decide : 1 < 4)
  have hm2_lt_m3 : m + 2 < m + 3 := by simpa using pam_add_nat_lt_add m (by decide : 2 < 3)
  have hm2_lt_m4 : m + 2 < m + 4 := by simpa using pam_add_nat_lt_add m (by decide : 2 < 4)
  have hm3_lt_m4 : m + 3 < m + 4 := by simpa using pam_add_nat_lt_add m (by decide : 3 < 4)
  have hmain : NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA K' h) (gTemplateA K' a d h ψ)) := by
    by_cases hdh : d = h
    · subst hdh
      exact gT_template_of_notCore had hah (ndProvA_weaken_nil _
        (gT_core_neg_eq kS hH (K := K') (a := a) (d := d) (h := m + 4) (u := m + 1) (p := m + 2)
          (w := m + 3) hψK' haK' hdK' hm4K' hm1K' hm2K' hm3K'
          (ne_of_lt hd_lt_m4) had (ne_of_lt ha_lt_m4)
          (ne_of_lt ha_lt_m1) (ne_of_lt ha_lt_m2) (ne_of_lt ha_lt_m3)
          (ne_of_lt hm1_lt_m2) (ne_of_lt hm1_lt_m3) (ne_of_lt hm2_lt_m3)
          (ne_of_gt hd_lt_m1) (ne_of_lt hm1_lt_m4)
          (ne_of_gt hd_lt_m2) (ne_of_lt hm2_lt_m4)
          (ne_of_gt hd_lt_m3) (ne_of_lt hm3_lt_m4)
          (huse a le_rfl haK)
          (huse (m + 1) (le_of_lt ha_lt_m1) hm1K)
          (huse (m + 2) (le_of_lt ha_lt_m2) hm2K)
          (huse (m + 3) (le_of_lt ha_lt_m3) hm3K)
          (huse (m + 4) (le_of_lt ha_lt_m4) hm4K)
          (hbnd d hdK)))
    · exact gT_template_of_notCore had hah
        (gT_core_neg kS hH (K := K') (a := a) (d := d) (h := h) (u := m + 1) (p := m + 2)
          (w := m + 3) hψK' haK' hdK' hhK' hm1K' hm2K' hm3K'
          hdh had hah
          (ne_of_lt ha_lt_m1) (ne_of_lt ha_lt_m2) (ne_of_lt ha_lt_m3)
          (ne_of_lt hm1_lt_m2) (ne_of_lt hm1_lt_m3) (ne_of_lt hm2_lt_m3)
          (ne_of_gt hd_lt_m1) (ne_of_gt hh_lt_m1)
          (ne_of_gt hd_lt_m2) (ne_of_gt hh_lt_m2)
          (ne_of_gt hd_lt_m3) (ne_of_gt hh_lt_m3)
          (huse a le_rfl haK)
          (huse (m + 1) (le_of_lt ha_lt_m1) hm1K)
          (huse (m + 2) (le_of_lt ha_lt_m2) hm2K)
          (huse (m + 3) (le_of_lt ha_lt_m3) hm3K)
          (hbnd d hdK) (hbnd h hhK))
  exact ndProvA_impE (ndProvA_iffE2 (ndProvA_impCongr (kS.shift 0 K K' h hhK hhK') hcongr)) hmain

/-! ### The `C_NEQ + G_B2` gated axiom `G` reduces to the hull template (`d ↔ h`) -/

/-- Relativized `Sub(a, d, h) = ∀a.(M'(h, a) → M'(d, a))`. -/
noncomputable def nSubA (K a d h : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (fNegA (fMemA a h)) (fNegA (fMemA a d))))

/-- Relativized `S(a, d, h) = ∀d.(a → ¬∀d.(Sub → B))`. -/
noncomputable def nSA (K a d h ψ : PAM M) : PAM M :=
  fAllA d (fImpA (fWFA K d) (fImpA ψ (fNegA (fAllA d (fImpA (fWFA K d) (fImpA (nSubA K a d h)
    (gTmplBA K a h ψ)))))))

/-- Relativized `P(a, d, h) = ∀h.(S → M'(a, h))`. -/
noncomputable def nPA (K a d h ψ : PAM M) : PAM M :=
  fAllA h (fImpA (fWFA K h) (fImpA (nSA K a d h ψ) (fNegA (fMemA h a))))

/-- Relativized `Core(a, d, h) = ∀a.(B → ¬P)`. -/
noncomputable def nCoreA (K a d h ψ : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (gTmplBA K a h ψ) (fNegA (nPA K a d h ψ))))

/-- Relativized `VM(a, d, h) = M'(d, h) → ∀a. M'(d, h)`. -/
noncomputable def nVMA (K a d h : PAM M) : PAM M :=
  fImpA (fNegA (fMemA h d)) (fAllA a (fImpA (fWFA K a) (fNegA (fMemA h d))))

/-- Relativized `A34Q(a, d, h)`. -/
noncomputable def nA34A (K a d h : PAM M) : PAM M :=
  fImpA (fImpA (fAllA a (fImpA (fWFA K a) (fImpA (fNegA (fMemA h a)) (fNegA (fMemA d a)))))
    (fNegA (nSubA K a d h))) (fNegA (fEqA d h))

theorem cgbRelA_cAxGA (K a d h : PAM M) :
    cgbRelA K (cAxGA (PAM M) a d h) =
      fNegA (fImpA (nVMA K a d h) (fImpA (nA34A K a d h) (nCoreA K a d h (cgbRelA K a)))) := by
  simp only [cAxGA, cVMQA, cA34QA, cCoreQA, cHPA, cHSA, cSubQA, cHBA, cgbRelA_cI_eq, cgbRelA_cQ,
    cgbRelA_cM, cgbRelA_cE, cgbRelA_cF]
  rfl

private theorem g_VMA {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA (ZFAxA (M := M)) 0 (nVMA K a d h) := by
  unfold nVMA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI hyp1A))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · simp only [hasFreeA_neg, hasFreeA_mem_zero, ne_eq, hah, had, not_false_eq_true, and_self]
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem g_A34A {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA (ZFAxA (M := M)) 0 (nA34A K a d h) := by
  unfold nA34A
  refine ndProvA_impI (ndProvA_impI ?_)
  have hfr : CtxFreshA a (fConsA (fEqA d h) (fConsA (fImpA (fAllA a (fImpA (fWFA K a)
      (fImpA (fNegA (fMemA h a)) (fNegA (fMemA d a))))) (fNegA (nSubA K a d h))) 0)) := by
    intro χ hχ
    rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [hasFreeA_eq_zero, ne_eq, had, hah, not_false_eq_true, and_self]
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · rw [hasFreeA_imp_zero, hasFreeA_neg, nSubA, hasFreeA_all_zero, hasFreeA_all_zero]
        exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  refine ndProvA_notE (ndProvA_impE hyp1A (ndProvA_allI hfr (ndProvA_impI (ndProvA_impI
    (ndProvA_impI ?_))))) (ndProvA_allI hfr (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))))
  · exact ndProvA_notE hyp1A
      (ndProvA_impE (ndProvA_impE (ndProvA_eqMemL _ _ d h a) hyp3A) hyp0A)
  · exact ndProvA_notE hyp1A
      (ndProvA_impE (ndProvA_impE (ndProvA_eqMemR _ _ d h a) hyp3A) hyp0A)

private theorem g_subA {K a d h : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (nSubA K a d h) (gTmplSubA K a h d)) := by
  unfold gTmplSubA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
    (ndProvA_impI (ndProvA_impI (ndProvA_byContra ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [nSubA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_impE
      (ndProvA_allE_same_any paDef_zfAxA hyp3A) hyp2A) hyp0A) hyp1A

private theorem g_sOldA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (gTmplSA K a h d ψ)
      (fAllA d (fImpA (fWFA K d) (fImpA (nSubA K a d h) (gTmplBA K a h ψ))))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [gTmplSA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp2A) hyp1A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_subA) hyp0A)

private theorem g_sNewA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (nSA K a d h ψ)
      (fAllA d (fImpA (fWFA K d) (fImpA (gTmplSA K a h d ψ) (fNegA ψ))))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
    (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [nSA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_impE
      (ndProvA_allE_same_any paDef_zfAxA hyp3A) hyp2A) hyp0A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_sOldA) hyp1A)

private theorem g_PA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (gTmplPA K a h d ψ) (nPA K a d h ψ)) := by
  unfold nPA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [gTmplPA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA hyp2A) hyp1A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_sNewA) hyp0A)

private theorem g_coreA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (nCoreA K a d h ψ) (gTmplCoreA K a h d ψ)) := by
  unfold gTmplCoreA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
    (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [nCoreA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_impE
      (ndProvA_allE_same_any paDef_zfAxA hyp3A) hyp2A) hyp0A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_PA) hyp1A)

private theorem g_notCore_of_templateA {Γ X Y C : PAM M}
    (t : NDProvA (ZFAxA (M := M)) Γ (fNegA (fImpA X (fImpA Y C)))) :
    NDProvA (ZFAxA (M := M)) Γ (fNegA C) :=
  ndProvA_notI (ndProvA_notE (weaken1A t) (ndProvA_impI (ndProvA_impI hyp2A)))

/-- The `fWFA`-relativized gated axiom `G` (under `fWFA K d`, discharged by `axWrapA`). -/
theorem gAx_of_hullA (kS : StagesKitA M) (hH : HullWFStmtA M) (K a d h : PAM M)
    (had : a ≠ d) (hah : a ≠ h) (hK : max a (max d h) + 8 ≤ K)
    (hcG : cAxGA (PAM M) a d h ≤ K) (S : PAM M)
    (hS : ∀ v : PAM M, hasFreeA v (cgbDecA (cAxGA (PAM M) a d h)) = 1 → fListHasA v S = 1) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K (cAxGA (PAM M) a d h)) := by
  have h8 : max a (max d h) < max a (max d h) + 8 := by
    simpa using pam_add_nat_lt_add (max a (max d h)) (by decide : 0 < 8)
  have hd : d < K :=
    lt_of_le_of_lt (le_trans (le_max_left d h) (le_max_right _ _)) (lt_of_lt_of_le h8 hK)
  have haK : a < K := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h8 hK)
  have hK' : max a (max h d) + 8 ≤ K := by rw [max_comm h d]; exact hK
  have hprov := gT_template_provableA kS hH K a h d (cgbRelA K a) hah had hK' (fun v hav hvK ↦ by
    rw [cgbRelA_hasFree (le_of_lt haK) hvK]
    exact hasFreeA_eq_zero_of_ge (le_trans (freshVarA_cgbDecA_le a) hav))
  refine axWrapA kS (vs := fConsA d 0) hcG (fun v hv ↦ ?_) hS ?_
  · simp only [fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    rcases hv with rfl
    exact hd
  · rw [wfMapA_cons, wfMapA_zero, cgbRelA_cAxGA]
    have hc : NDProvA (ZFAxA (M := M))
        (fConsA (fImpA (nVMA K a d h) (fImpA (nA34A K a d h) (nCoreA K a d h (cgbRelA K a))))
          (fConsA (fWFA K d) 0)) (nCoreA K a d h (cgbRelA K a)) :=
      ndProvA_impE (ndProvA_impE hyp0A (ndProvA_weaken_nil _ (g_VMA had hah)))
        (ndProvA_weaken_nil _ (g_A34A had hah))
    have ht : NDProvA (ZFAxA (M := M))
        (fConsA (fImpA (nVMA K a d h) (fImpA (nA34A K a d h) (nCoreA K a d h (cgbRelA K a))))
          (fConsA (fWFA K d) 0)) (gTemplateA K a h d (cgbRelA K a)) :=
      ndProvA_impE (ndProvA_weaken_nil _ hprov) hyp1A
    unfold gTemplateA at ht
    exact ndProvA_notI (ndProvA_notE (g_notCore_of_templateA ht)
      (ndProvA_impE (ndProvA_weaken_nil _ g_coreA) hc))

end GTemplate

/-! ## 6. Outer `C_NEQ + G_B2 → ZF` Compiler (`cgb2_compileA`) -/

section Compiler

variable {M : Type} [PAStructure M] [PAModel M]

private theorem freeVarsUpToA_mono_subset {K φ ψ : PAM M}
    (h : ∀ v : PAM M, v < K → hasFreeA v φ = 1 → hasFreeA v ψ = 1) :
    ∀ v : PAM M, fListHasA v (freeVarsUpToA K φ) = 1 → fListHasA v (freeVarsUpToA K ψ) = 1 := by
  intro v hv
  rcases (fListHasA_freeVarsUpToA_iff v K φ).mp hv with ⟨hvK, hfv⟩
  exact (fListHasA_freeVarsUpToA_iff v K ψ).mpr ⟨hvK, h v hvK hfv⟩

private theorem freeVarsUpToA_cI_subset (K a b t : PAM M) (ht : t = cIA (PAM M) a b)
    (v : PAM M) (hv : fListHasA v (freeVarsUpToA K (cgbDecA t)) = 1) :
    fListHasA v (fListAppendA (freeVarsUpToA K (cgbDecA a)) (freeVarsUpToA K (cgbDecA b))) = 1 := by
  rcases (fListHasA_freeVarsUpToA_iff v K (cgbDecA t)).mp hv with ⟨hvK, hfv⟩
  rw [fListHasA_append_eq_one, fListHasA_freeVarsUpToA_iff, fListHasA_freeVarsUpToA_iff]
  subst ht
  by_cases h0 : cIA (PAM M) a b = 0
  · exact absurd h0 (cIA_ne_zero a b)
  · rw [cgbDecA_cI h0, hasFreeA_imp, bOrA_eq_one_iff] at hfv
    rcases hfv with ha | hb
    · left
      rcases hasFreeA_bit v (cgbDecA a) with h0a | h1a
      · exact absurd h0a ha
      · exact ⟨hvK, h1a⟩
    · right
      rcases hasFreeA_bit v (cgbDecA b) with h0b | h1b
      · exact absurd h0b hb
      · exact ⟨hvK, h1b⟩

private theorem freeVarsUpToA_cQ_subset (K d₀ t : PAM M)
    (ψ : PAM M) (hψ : ctxMemA ψ (wfMapA K (freeVarsUpToA K (cgbDecA t)))) :
    ctxMemA ψ (fConsA (fWFA K d₀) (wfMapA K (freeVarsUpToA K (cgbDecA (cQA (PAM M) d₀ t))))) := by
  rw [ctxMemA_cons_iff]
  rcases (ctxMemA_wfMapA_iff K ψ _).mp hψ with ⟨v, hv, rfl⟩
  rcases (fListHasA_freeVarsUpToA_iff v K (cgbDecA t)).mp hv with ⟨hvK, hft⟩
  by_cases hvd : v = d₀
  · left; rw [hvd]
  · right
    refine ctxMemA_wfMapA_of ((fListHasA_freeVarsUpToA_iff v K _).mpr ⟨hvK, ?_⟩)
    rw [cgbDecA_cQ, hasFreeA_all, bAndA_eq_one_iff, ne_eq, bNotA_zero_iff, not_not, bEqA_zero_iff]
    exact ⟨hvd, by rw [hft]; exact one_ne_zero_pam⟩

private theorem freeVarsUpToA_cQ_fresh (K d₀ t : PAM M) (hd : d₀ < K) :
    CtxFreshA d₀ (wfMapA K (freeVarsUpToA K (cgbDecA (cQA (PAM M) d₀ t)))) := by
  refine ctxFreshA_wfMapA hd (fListHasA_freeVarsUpToA_zero d₀ K _ (fun _ ↦ ?_))
  rw [cgbDecA_cQ, hasFreeA_all_zero]
  exact Or.inl rfl

/-- Internal compiler from any `CertC (PAM M) n (ofNatA (PAM M) 1)` to `NDProvA ZFAxA 0 (fBotA M)`.
-/
theorem cgb2_compileA (kS : StagesKitA M) (hH : HullWFStmtA M)
    {n : PAM M} (hcert : CertC (PAM M) n (ofNatA (PAM M) 1)) :
    NDProvA (ZFAxA (M := M)) 0 (fBotA M) := by
  rcases hcert with ⟨hsteps, hlast⟩
  let len := cFstA (PAM M) n
  let a := cFstA (PAM M) (cSndA (PAM M) n)
  let b := cSndA (PAM M) (cSndA (PAM M) n)
  let K := a + 10
  have hbeta_le : ∀ i : PAM M, betaA (PAM M) a b i ≤ a := fun i ↦ by
    rw [betaA_pam_eq]
    unfold mBeta
    exact ⟨(1 + (i + 1) * b) * (a / (1 + (i + 1) * b)),
      by rw [add_comm]; exact div_add_mod_pam a (1 + (i + 1) * b)⟩
  have h10 : a < K := by simpa using pam_add_nat_lt_add a (by decide : 0 < 10)
  have h8_le : ∀ s : PAM M, s ≤ a → s + 8 ≤ K := fun s hs ↦
    le_trans (add_le_add_pam hs le_rfl) (by
      simpa using le_of_lt (pam_add_nat_lt_add a (by decide : 8 < 10)))
  have hs_lt_K : ∀ s : PAM M, s ≤ a → s < K := fun s hs ↦ lt_of_le_of_lt hs h10
  have hbetaFun : PAFunN 1 (fun xs : Fin 1 → PAM M ↦ betaA (PAM M) a b (xs 0)) :=
    paFunN_congr (fun xs ↦ (betaA_pam_eq a b (xs 0)).symm)
      (paFun_mBeta (paFun_const a) (paFun_const b) (paFun_proj (0 : Fin 1)))
  have hdef : PADef1 (fun i : PAM M ↦ i ≤ len →
      NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K (cgbDecA (betaA (PAM M) a b i))))
        (cgbRelA K (betaA (PAM M) a b i))) :=
    paDef_imp (paDef_le (paFun_proj (0 : Fin 1)) (paFun_const len))
      (paDef_ndProvA paDef_zfAxA
        (paFun_wfMapA (paFun_const K) (paFun_freeVarsUpToA (paFun_const K)
          (paFun_cgbDecA hbetaFun)))
        (paFun_cgbRelA (paFun_const K) hbetaFun))
  have hall : ∀ i : PAM M, i ≤ len →
      NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K (cgbDecA (betaA (PAM M) a b i))))
        (cgbRelA K (betaA (PAM M) a b i)) := by
    refine strong_ind1 hdef (fun i ih hi_le ↦ ?_)
    have hstep : IsCProofStepA (PAM M) a b i := hsteps i ((leA_pam_iff _ _).mpr hi_le)
    let s := betaA (PAM M) a b i
    change NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K (cgbDecA s))) (cgbRelA K s)
    have hsa : s ≤ a := hbeta_le i
    have hsK : s < K := hs_lt_K s hsa
    have hFreeMem : ∀ v : PAM M, hasFreeA v (cgbDecA s) = 1 →
        fListHasA v (freeVarsUpToA K (cgbDecA s)) = 1 := fun v hf ↦ by
      refine (fListHasA_freeVarsUpToA_iff v K (cgbDecA s)).mpr ⟨?_, hf⟩
      by_contra hKv
      have hge := le_of_not_gt hKv
      have hfz :=
        hasFreeA_eq_zero_of_ge (le_trans (freshVarA_cgbDecA_le s) (le_trans (le_of_lt hsK) hge))
      rw [hfz] at hf
      exact one_ne_zero_pam hf.symm
    rcases hstep with hs0 | ⟨a₀, d₀, h₀, _, _, _, hs16⟩ | ⟨d₀, h₀, _, _, hs2⟩ |
        ⟨a₀, d₀, h₀, _, _, _, hs5⟩ | ⟨a₀, d₀, h₀, u₀, _, _, _, _, hs7⟩ |
        ⟨a₀, d₀, h₀, ha₀, hd₀, hh₀, had, hah, hsG⟩ | ⟨j₁, j₂, hj₁, hj₂, hmp⟩ |
        ⟨j, d₀, hj, hd₀, hgen⟩
    · change s = 0 at hs0
      rw [hs0]
      simp only [cgbRelA, cgbDecA_zero, relKA_imp, relKA_bot]
      exact ndProvA_topI _ _
    · change s = cAxA16A (PAM M) a₀ d₀ h₀ at hs16
      rw [hs16]
      exact ax_A16A kS K a₀ d₀ h₀ (le_of_lt (by rw [← hs16]; exact hsK)) _ (by rwa [← hs16])
    · change s = cAxA2A (PAM M) d₀ h₀ at hs2
      rw [hs2]
      exact ax_A2A kS K d₀ h₀ (le_of_lt (by rw [← hs2]; exact hsK)) _ (by rwa [← hs2])
    · change s = cAxA5'A (PAM M) a₀ d₀ h₀ at hs5
      rw [hs5]
      exact ndProvA_weaken_nil _ (ax_A5A K a₀ d₀ h₀ (le_of_lt (by rw [← hs5]; exact hsK)))
    · change s = cAxA7A (PAM M) a₀ d₀ h₀ u₀ at hs7
      rw [hs7]
      exact ndProvA_weaken_nil _ (ax_A7A K a₀ d₀ h₀ u₀)
    · rw [leA_pam_iff] at ha₀ hd₀ hh₀
      have hm_le_s : max a₀ (max d₀ h₀) ≤ s := max_le ha₀ (max_le hd₀ hh₀)
      have hm8 : max a₀ (max d₀ h₀) + 8 ≤ K := h8_le _ (le_trans hm_le_s hsa)
      change s = cAxGA (PAM M) a₀ d₀ h₀ at hsG
      rw [hsG]
      exact gAx_of_hullA kS hH K a₀ d₀ h₀ had hah hm8 (le_of_lt (by rw [← hsG]; exact hsK)) _
        (by rwa [← hsG])
    · rw [ltA_pam_iff] at hj₁ hj₂
      have hj₁_le : j₁ ≤ len := le_trans (le_of_lt hj₁) hi_le
      have hj₂_le : j₂ ≤ len := le_trans (le_of_lt hj₂) hi_le
      have d1 := ih j₁ hj₁ hj₁_le
      have d2 := ih j₂ hj₂ hj₂_le
      let L := freeVarsUpToA K (cgbDecA (betaA (PAM M) a b j₂))
      let S := freeVarsUpToA K (cgbDecA s)
      have d1' : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S))
          (cgbRelA K (betaA (PAM M) a b j₁)) := by
        refine ndProvA_weaken (fun ψ hψ ↦ ?_) d1
        rcases (ctxMemA_wfMapA_iff K ψ _).mp hψ with ⟨v, hv, rfl⟩
        exact ctxMemA_wfMapA_of
          (freeVarsUpToA_cI_subset K (betaA (PAM M) a b j₂) s (betaA (PAM M) a b j₁) hmp v hv)
      have d2' : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S))
          (cgbRelA K (betaA (PAM M) a b j₂)) := by
        refine ndProvA_weaken (fun ψ hψ ↦ ?_) d2
        rcases (ctxMemA_wfMapA_iff K ψ _).mp hψ with ⟨v, hv, rfl⟩
        exact ctxMemA_wfMapA_of ((fListHasA_append_eq_one v L S).mpr (Or.inl hv))
      have d_imp : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S))
          (fImpA (cgbRelA K (betaA (PAM M) a b j₂)) (cgbRelA K s)) := by
        rw [show betaA (PAM M) a b j₁ = cIA (PAM M) (betaA (PAM M) a b j₂) s from hmp] at d1'
        exact ndProvA_impE
          (ndProvA_iffE1 (cgbRelA_cI_iff K (betaA (PAM M) a b j₂) s (wfMapA K (fListAppendA L S))))
            d1'
      exact ndDischargeListA kS S (cgbRelA K s) L
        (fun v hv ↦ ((fListHasA_freeVarsUpToA_iff v K _).mp hv).1)
        (fun v hvL hf ↦ by
          have hvK : v < K := ((fListHasA_freeVarsUpToA_iff v K _).mp hvL).1
          rw [cgbRelA_hasFree (le_of_lt hsK) hvK] at hf
          exact (fListHasA_freeVarsUpToA_iff v K _).mpr ⟨hvK, hf⟩)
        (ndProvA_impE d_imp d2')
    · rw [ltA_pam_iff] at hj
      have hj_le : j ≤ len := le_trans (le_of_lt hj) hi_le
      have dj := ih j hj hj_le
      rw [leA_pam_iff] at hd₀
      have hdK : d₀ < K := lt_of_le_of_lt hd₀ hsK
      have dj' : NDProvA (ZFAxA (M := M))
          (fConsA (fWFA K d₀) (wfMapA K (freeVarsUpToA K (cgbDecA s))))
          (cgbRelA K (betaA (PAM M) a b j)) := by
        refine ndProvA_weaken (fun ψ hψ ↦ ?_) dj
        rw [show s = cQA (PAM M) d₀ (betaA (PAM M) a b j) from hgen]
        exact freeVarsUpToA_cQ_subset K d₀ (betaA (PAM M) a b j) ψ hψ
      have hsf : CtxFreshA d₀ (wfMapA K (freeVarsUpToA K (cgbDecA s))) := by
        rw [show s = cQA (PAM M) d₀ (betaA (PAM M) a b j) from hgen]
        exact freeVarsUpToA_cQ_fresh K d₀ (betaA (PAM M) a b j) hdK
      have hall' := ndProvA_allI hsf (ndProvA_impI dj')
      have hgen' : s = cQA (PAM M) d₀ (betaA (PAM M) a b j) := hgen
      rw [hgen'] at hall'
      rw [hgen', cgbRelA_cQ]
      exact hall'
  have hfin := hall len le_rfl
  have h1 : ofNatA (PAM M) 1 = (1 : PAM M) := by simp [ofNatA_pam]
  change betaA (PAM M) a b len = ofNatA (PAM M) 1 at hlast
  rw [hlast, h1, cgbDecA_one, freeVarsUpToA_bot, wfMapA_zero, cgbRelA_one] at hfin
  exact hfin

/-- Main internal compiler theorem: `CInconsistentA (PAM M) → NDProvA ZFAxA 0 (fBotA M)`. -/
theorem cgb2_inconsistentA (kS : StagesKitA M) (hH : HullWFStmtA M)
    (hc : ZfcIndependentTm.Sigma1.CInconsistentA (PAM M)) :
    NDProvA (ZFAxA (M := M)) 0 (fBotA M) :=
  let ⟨_, hcert⟩ := hc
  cgb2_compileA kS hH hcert

end Compiler

end ConjectureMachines.Semantics.PA.Zf173
