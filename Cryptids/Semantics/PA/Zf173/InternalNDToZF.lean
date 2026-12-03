/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalEngine

/-!
# Internal Compiler `NDProvA ZFAxA → MZFInconsistent M` (`InternalNDToZF`)

Translates any internal natural-deduction proof `NDProvA ZFAxA Γ φ` inside a nonstandard
model `PAM M` into an internal O'Rear-style Hilbert derivation `MZFProvable` (backed by
`MIsZFStep` and `MZFInconsistent M` from `Cryptids.Semantics.PA.Arithmetic`).

Because `toZFCodeA (fBotA M) = mZfNot (mZfEq 0 0)` and `toZFCodeA (fPredA _ _) = mZfNot (mZfEq 0
0)`,
both `ND.absurd` (`⊥ → ψ`) and `ND.eqPred` (`x = y → ⊥ → ⊥`) discharge directly via
`mAxB3 (0 = 0) ψ` and `0 = 0`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-! ## 1. Internal `MZFProvable` and Hilbert Combinators -/

section MZFDeriv

variable {M : Type} [PAStructure M] [PAModel M]

/-- Valid `β`-coded O'Rear ZF trace `(c, d)` of length `n + 1`. -/
def IsZFTraceM (n c d : PAM M) : Prop :=
  ∀ i : PAM M, i ≤ n → MIsZFStep c d i (mBeta c d i)

/-- Provability in O'Rear's Hilbert calculus inside `PAM M`. -/
def MZFProvable (w : PAM M) : Prop :=
  ∃ n c d : PAM M, IsZFTraceM n c d ∧ mBeta c d n = w

theorem mzfInconsistent_iff_mzfProvable :
    MZFInconsistent M ↔ MZFProvable (M := M) (mZfMem 0 0) :=
  Iff.rfl

theorem paDef_isZFTraceM {k : ℕ} {fn fc fd : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (hc : PAFunN k fc) (hd : PAFunN k fd) :
    PADefN k (fun xs ↦ IsZFTraceM (fn xs) (fc xs) (fd xs)) := by
  let fe := fun ys : Fin (k + 1) → PAM M ↦
    mBeta (fc (Fin.init ys)) (fd (Fin.init ys)) (ys (Fin.last k))
  have hfe : PAFunN (k + 1) fe :=
    paFun_mBeta (paFun_weaken hc) (paFun_weaken hd) (paFun_proj (Fin.last k))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_le (paFun_proj (Fin.last k)) (paFun_weaken hn))
    (paDef_mIsZFStep (paFun_weaken hc) (paFun_weaken hd) (paFun_proj (Fin.last k)) hfe)))
  dsimp only [fe]
  simp only [Fin.snoc_last, Fin.init_snoc]
  try exact Iff.rfl

theorem paDef_mzfProvable {k : ℕ} {fw : (Fin k → PAM M) → PAM M} (hw : PAFunN k fw) :
    PADefN k (fun xs ↦ MZFProvable (fw xs)) := by
  have hbody : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      IsZFTraceM (zs (Fin.last k).castSucc.castSucc)
        (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) ∧
      mBeta (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2)))
        (zs (Fin.last k).castSucc.castSucc) =
        fw (Fin.init (Fin.init (Fin.init zs)))) :=
    paDef_and
      (paDef_isZFTraceM
        (paFun_proj (Fin.last k).castSucc.castSucc)
        (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2))))
      (paDef_eq
        (paFun_mBeta (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))
          (paFun_proj (Fin.last k).castSucc.castSucc))
        (paFun_weaken (paFun_weaken (paFun_weaken hw))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbody)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  try exact Iff.rfl

private theorem isZFStep_mono {c₁ d₁ c₂ d₂ i : PAM M}
    (heq : ∀ j ≤ i, mBeta c₂ d₂ j = mBeta c₁ d₁ j)
    (hs : MIsZFStep c₁ d₁ i (mBeta c₁ d₁ i)) :
    MIsZFStep c₂ d₂ i (mBeta c₂ d₂ i) := by
  rw [heq i le_rfl]
  rcases hs with hax | ⟨φ, χ, j₁, j₂, hj1, hj2, hb1, hb2, himp⟩ | ⟨x, φ, j, hj, hb, hall⟩
  · exact Or.inl hax
  · refine Or.inr (Or.inl ⟨φ, χ, j₁, j₂, hj1, hj2, ?_, ?_, himp⟩)
    · rw [heq j₁ (le_of_lt hj1), hb1]
    · rw [heq j₂ (le_of_lt hj2), hb2]
  · refine Or.inr (Or.inr ⟨x, φ, j, hj, ?_, hall⟩)
    rw [heq j (le_of_lt hj), hb]

theorem mzf_ax {w : PAM M} (h : MIsZFAxiom w) : MZFProvable w := by
  obtain ⟨c, d, _, h0⟩ := mBeta_snoc (0 : PAM M) 0 0 w
  refine ⟨0, c, d, fun i hi ↦ ?_, h0⟩
  have hi0 : i = 0 := le_zero_iff_pam.mp hi
  subst hi0
  rw [h0]
  exact Or.inl h

theorem mzf_gen (x : PAM M) {w : PAM M} (h : MZFProvable w) : MZFProvable (mZfAll x w) := by
  obtain ⟨n, c₁, d₁, ht, hl⟩ := h
  obtain ⟨c, d, hprev, hlast⟩ := mBeta_snoc (n + 1) c₁ d₁ (mZfAll x w)
  refine ⟨n + 1, c, d, fun i hi ↦ ?_, hlast⟩
  rcases le_iff_lt_or_eq.mp hi with hilt | rfl
  · refine isZFStep_mono (fun j hj ↦ hprev j (lt_of_le_of_lt hj hilt)) (ht i ?_)
    exact lt_add_one_iff_le.mp hilt
  · rw [hlast]
    refine Or.inr (Or.inr ⟨x, w, n, lt_succ_self_pam n, ?_, rfl⟩)
    rw [hprev n (lt_succ_self_pam n), hl]

theorem mzf_mp {A B : PAM M} (h1 : MZFProvable (mZfImp A B)) (h2 : MZFProvable A) :
    MZFProvable B := by
  obtain ⟨n₁, c₁, d₁, ht₁, hl₁⟩ := h1
  obtain ⟨n₂, c₂, d₂, ht₂, hl₂⟩ := h2
  let N := (n₁ + 1) + (n₂ + 1)
  obtain ⟨ac, dc, hL, hR⟩ := mBeta_concat (n₁ + 1) c₁ d₁ (n₂ + 1) c₂ d₂
  obtain ⟨c, d, hprev, hlast⟩ := mBeta_snoc N ac dc B
  refine ⟨N, c, d, fun i hi ↦ ?_, hlast⟩
  rcases le_iff_lt_or_eq.mp hi with hilt | rfl
  · by_cases hi1 : i < n₁ + 1
    · refine isZFStep_mono (fun j hj ↦ ?_) (ht₁ i (lt_add_one_iff_le.mp hi1))
      have hjN : j < N := lt_of_le_of_lt hj (lt_of_lt_of_le hi1 (le_add_right_pam _ _))
      exact (hprev j hjN).trans (hL j (lt_of_le_of_lt hj hi1))
    · have hge : n₁ + 1 ≤ i := le_of_not_gt hi1
      rcases hge with ⟨k, hk⟩
      have hk_lt : k < n₂ + 1 := by
        have hlt : (n₁ + 1) + k < (n₁ + 1) + (n₂ + 1) := by rw [hk]; exact hilt
        rcases hlt with ⟨r, hr⟩
        exact ⟨r, (add_left_inj_pam (n₁ + 1)).mp (by rw [← hr]; ring)⟩
      have hk_le : k ≤ n₂ := lt_add_one_iff_le.mp hk_lt
      have hi_eq : mBeta c d i = mBeta c₂ d₂ k := by rw [hprev i hilt, ← hk, hR k hk_lt]
      rw [hi_eq]
      rcases ht₂ k hk_le with hax | ⟨φ, χ, j₁, j₂, hj1, hj2, hb1, hb2, himp⟩ | ⟨x, φ, j, hj, hb,
        hall⟩
      · exact Or.inl hax
      · have hj1_lt₂ : j₁ < n₂ + 1 := lt_trans hj1 hk_lt
        have hj2_lt₂ : j₂ < n₂ + 1 := lt_trans hj2 hk_lt
        rcases hk_lt with ⟨s, hs⟩
        have hj1_N : (n₁ + 1) + j₁ < N := by
          rcases hj1 with ⟨r, hr⟩
          exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
        have hj2_N : (n₁ + 1) + j₂ < N := by
          rcases hj2 with ⟨r, hr⟩
          exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
        have hj1_i : (n₁ + 1) + j₁ < i := by
          rcases hj1 with ⟨r, hr⟩; exact ⟨r, by rw [← hk, ← hr]; ring⟩
        have hj2_i : (n₁ + 1) + j₂ < i := by
          rcases hj2 with ⟨r, hr⟩; exact ⟨r, by rw [← hk, ← hr]; ring⟩
        refine Or.inr (Or.inl ⟨φ, χ, (n₁ + 1) + j₁, (n₁ + 1) + j₂, hj1_i, hj2_i, ?_, ?_, himp⟩)
        · rw [hprev _ hj1_N, hR j₁ hj1_lt₂, hb1]
        · rw [hprev _ hj2_N, hR j₂ hj2_lt₂, hb2]
      · have hj_lt₂ : j < n₂ + 1 := lt_trans hj hk_lt
        rcases hk_lt with ⟨s, hs⟩
        have hj_N : (n₁ + 1) + j < N := by
          rcases hj with ⟨r, hr⟩
          exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
        have hj_i : (n₁ + 1) + j < i := by
          rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hk, ← hr]; ring⟩
        refine Or.inr (Or.inr ⟨x, φ, (n₁ + 1) + j, hj_i, ?_, hall⟩)
        rw [hprev _ hj_N, hR j hj_lt₂, hb]
  · rw [hlast]
    have hn1N : n₁ < N := lt_of_lt_of_le (lt_succ_self_pam n₁) (le_add_right_pam _ _)
    have hn2N : (n₁ + 1) + n₂ < N := ⟨0, by dsimp only [N]; ring⟩
    refine Or.inr (Or.inl ⟨A, mZfImp A B, (n₁ + 1) + n₂, n₁, hn2N, hn1N, ?_, ?_, rfl⟩)
    · rw [hprev _ hn2N, hR n₂ (lt_succ_self_pam n₂), hl₂]
    · rw [hprev n₁ hn1N, hL n₁ (lt_succ_self_pam n₁), hl₁]

/-! ### Propositional Combinators (`B1, B2, B3, 0=0` → `K, S, DNE, EFQ`) -/

theorem mzf_b1 (A B C : PAM M) : MZFProvable (mAxB1 A B C) :=
  mzf_ax (Or.inr (Or.inl ⟨A, B, C, rfl⟩))

theorem mzf_b2 (A : PAM M) : MZFProvable (mAxB2 A) :=
  mzf_ax (Or.inr (Or.inr (Or.inl ⟨A, rfl⟩)))

theorem mzf_b3 (A B : PAM M) : MZFProvable (mAxB3 A B) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, rfl⟩))))

theorem mzf_b4 (x A B : PAM M) : MZFProvable (mAxB4 x A B) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, A, B, rfl⟩)))))

theorem mzf_eq00 : MZFProvable (mZfEq (0 : PAM M) 0) :=
  mzf_ax (Or.inl rfl)

theorem mzf_tr {A B C : PAM M} (h1 : MZFProvable (mZfImp A B)) (h2 : MZFProvable (mZfImp B C)) :
    MZFProvable (mZfImp A C) :=
  mzf_mp (mzf_mp (mzf_b1 A B C) h1) h2

theorem mzf_id (A : PAM M) : MZFProvable (mZfImp A A) :=
  mzf_tr (mzf_b3 A A) (mzf_b2 A)

private theorem mzf_l1 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp (mZfImp B C) (mZfImp (mZfNot A) C))) :=
  mzf_tr (mzf_b3 A B) (mzf_b1 (mZfNot A) B C)

private theorem mzf_l2 (A B : PAM M) :
    MZFProvable (mZfImp (mZfImp A B) (mZfImp (mZfImp (mZfNot A) A) B)) :=
  mzf_mp (mzf_b1 (mZfImp (mZfNot A) A) A B) (mzf_b2 A)

private theorem mzf_t36 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfNot A) B) C) (mZfImp A C)) :=
  mzf_mp (mzf_b1 A (mZfImp (mZfNot A) B) C) (mzf_b3 A B)

private theorem mzf_t455 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp B (mZfImp (mZfNot A) C))) :=
  mzf_tr (mzf_l1 A (mZfNot B) C) (mzf_t36 B C (mZfImp (mZfNot A) C))

private theorem mzf_t38 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfImp (mZfNot A) A) B) C) (mZfImp (mZfImp A B) C)) :=
  mzf_mp (mzf_b1 (mZfImp A B) (mZfImp (mZfImp (mZfNot A) A) B) C) (mzf_l2 A B)

private theorem mzf_t891 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp (mZfNot B) B)) (mZfImp (mZfImp B C) (mZfImp A C))) :=
  mzf_tr (mzf_b1 A (mZfImp (mZfNot B) B) C) (mzf_t38 B C (mZfImp A C))

private theorem mzf_t12263 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp (mZfImp A B) (mZfImp C B))) :=
  mzf_tr (mzf_t455 A C A) (mzf_t891 C A B)

private theorem mzf_t494 (A B C D : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfNot A) B) C) (mZfImp (mZfImp C D) (mZfImp A D))) :=
  mzf_tr (mzf_t36 A B C) (mzf_b1 A C D)

private theorem mzf_t18 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A B) (mZfImp (mZfNot (mZfImp C C)) B)) :=
  mzf_mp (mzf_l1 (mZfImp C C) A B) (mzf_id C)

private theorem mzf_t43 (A B : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp B B)) (mZfImp B B)) :=
  mzf_tr (mzf_t18 A (mZfImp B B) B) (mzf_b2 (mZfImp B B))

private theorem mzf_t10790 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp A A) B) (mZfImp C B)) :=
  mzf_mp (mzf_t494 C (mZfImp A A) (mZfImp A A) B) (mzf_t43 (mZfNot C) A)

private theorem mzf_t20936 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp B (mZfImp C A))) :=
  mzf_tr (mzf_t12263 A A C) (mzf_t10790 A (mZfImp C A) B)

theorem mzf_k (A B : PAM M) : MZFProvable (mZfImp A (mZfImp B A)) :=
  mzf_tr (mzf_t20936 A (mZfNot (mZfImp B A)) B) (mzf_b2 (mZfImp B A))

private theorem mzf_u128 (A B C D : PAM M) :
    MZFProvable (mZfImp A (mZfImp (mZfImp (mZfImp B C) D) (mZfImp (mZfImp A C) D))) :=
  mzf_tr (mzf_t12263 A C B) (mzf_b1 (mZfImp A C) (mZfImp B C) D)

private theorem mzf_u70 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfImp (mZfNot A) A) A) B) (mZfImp C B)) :=
  mzf_mp (mzf_t12263 (mZfImp (mZfImp (mZfNot A) A) A) B C) (mzf_b2 A)

private theorem mzf_u5064 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp C (mZfImp (mZfImp A B) B))) :=
  mzf_tr (mzf_u128 A (mZfNot B) B B) (mzf_u70 B (mZfImp (mZfImp A B) B) C)

theorem mzf_ci (A B : PAM M) : MZFProvable (mZfImp A (mZfImp (mZfImp A B) B)) :=
  mzf_tr (mzf_u5064 A B (mZfNot (mZfImp (mZfImp A B) B))) (mzf_b2 (mZfImp (mZfImp A B) B))

theorem mzf_dne (A : PAM M) : MZFProvable (mZfImp (mZfNot (mZfNot A)) A) :=
  mzf_tr (mzf_ci (mZfNot (mZfNot A)) A)
    (mzf_tr (mzf_t36 (mZfNot A) A A) (mzf_b2 A))

theorem mzf_not_imp (A B : PAM M) : MZFProvable (mZfImp (mZfNot A) (mZfImp A B)) :=
  mzf_tr (mzf_ci (mZfNot A) B) (mzf_t36 A B B)

theorem mzf_swap (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp B C)) (mZfImp B (mZfImp A C))) :=
  mzf_tr (mzf_b1 A (mZfImp B C) C)
    (mzf_mp (mzf_b1 B (mZfImp (mZfImp B C) C) (mZfImp A C)) (mzf_ci B C))

theorem mzf_prefix (B C A : PAM M) :
    MZFProvable (mZfImp (mZfImp B C) (mZfImp (mZfImp A B) (mZfImp A C))) :=
  mzf_mp (mzf_swap (mZfImp A B) (mZfImp B C) (mZfImp A C)) (mzf_b1 A B C)

theorem mzf_absurd (A : PAM M) : MZFProvable (mZfImp (mZfImp A (mZfNot A)) (mZfNot A)) :=
  mzf_tr (mzf_mp (mzf_b1 (mZfNot (mZfNot A)) A (mZfNot A)) (mzf_dne A)) (mzf_b2 (mZfNot A))

theorem mzf_dni (A : PAM M) : MZFProvable (mZfImp A (mZfNot (mZfNot A))) :=
  mzf_tr (mzf_b3 A (mZfNot (mZfNot A))) (mzf_absurd (mZfNot A))

theorem mzf_w (A B : PAM M) : MZFProvable (mZfImp (mZfImp A (mZfImp A B)) (mZfImp A B)) :=
  mzf_tr (mzf_mp (mzf_prefix (mZfImp A B) (mZfImp (mZfNot (mZfImp A B)) B) A)
      (mzf_b3 (mZfImp A B) B))
    (mzf_tr (mzf_swap A (mZfNot (mZfImp A B)) B) (mzf_b2 (mZfImp A B)))

theorem mzf_s (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp B C)) (mZfImp (mZfImp A B) (mZfImp A C))) :=
  mzf_tr (mzf_tr (mzf_swap A B C) (mzf_prefix B (mZfImp A C) A))
    (mzf_mp (mzf_prefix (mZfImp A (mZfImp A C)) (mZfImp A C) (mZfImp A B)) (mzf_w A C))

theorem mzf_contrapose {A B : PAM M} (h : MZFProvable (mZfImp A B)) :
    MZFProvable (mZfImp (mZfNot B) (mZfNot A)) :=
  mzf_tr (mzf_mp (mzf_swap A (mZfNot B) (mZfNot A)) (mzf_tr h (mzf_b3 B (mZfNot A))))
    (mzf_absurd A)

theorem mzf_andE1 {A B : PAM M} (h : MZFProvable (mZfAnd A B)) : MZFProvable A :=
  mzf_mp (mzf_tr (mzf_contrapose (mzf_not_imp A (mZfNot B))) (mzf_dne A)) h

theorem mzf_andE2 {A B : PAM M} (h : MZFProvable (mZfAnd A B)) : MZFProvable B :=
  mzf_mp (mzf_tr (mzf_contrapose (mzf_k (mZfNot B) A)) (mzf_dne B)) h

theorem mzf_case_split {A B C : PAM M}
    (h1 : MZFProvable (mZfImp (mZfNot A) C)) (h2 : MZFProvable (mZfImp B C)) :
    MZFProvable (mZfImp (mZfImp A B) C) := by
  have hnc_a : MZFProvable (mZfImp (mZfNot C) A) := mzf_tr (mzf_contrapose h1) (mzf_dne A)
  have h_ab_nc_b : MZFProvable (mZfImp (mZfImp A B) (mZfImp (mZfNot C) B)) :=
    mzf_mp (mzf_b1 (mZfNot C) A B) hnc_a
  have h_nc_b_c : MZFProvable (mZfImp (mZfImp (mZfNot C) B) (mZfImp (mZfNot C) C)) :=
    mzf_mp (mzf_prefix B C (mZfNot C)) h2
  exact mzf_tr (mzf_tr h_ab_nc_b h_nc_b_c) (mzf_b2 C)

theorem mzf_gen_imp (x : PAM M) {A B : PAM M} (h : MZFProvable (mZfImp A B)) :
    MZFProvable (mZfImp (mZfAll x A) (mZfAll x B)) :=
  mzf_mp (mzf_b4 x A B) (mzf_gen x h)

theorem mzf_gen_ex (x : PAM M) {A B : PAM M} (h : MZFProvable (mZfImp A B)) :
    MZFProvable (mZfImp (mZfEx x A) (mZfEx x B)) :=
  mzf_contrapose (mzf_gen_imp x (mzf_contrapose h))

end MZFDeriv

/-! ## 2. Formula Translation `toZFCodeA`, `fDepthA`, `ctxImpA`, and `ZFAxA` Translation -/

section CodeAndAxioms

variable {M : Type} [PAStructure M] [PAModel M]

/-- O'Rear falsum `¬ (0 = 0)`. -/
noncomputable def mzfBot (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  mZfNot (mZfEq 0 0)

theorem mzf_bot_elim (A : PAM M) : MZFProvable (mZfImp (mzfBot M) A) :=
  mzf_mp (mzf_b3 (mZfEq (0 : PAM M) 0) A) mzf_eq00

theorem mzf_imp_bot_of_not (A : PAM M) : MZFProvable (mZfImp (mZfNot A) (mZfImp A (mzfBot M))) :=
  mzf_not_imp A (mzfBot M)

theorem mzf_not_of_imp_bot (A : PAM M) : MZFProvable (mZfImp (mZfImp A (mzfBot M)) (mZfNot A)) :=
  mzf_tr (mzf_mp (mzf_prefix (mzfBot M) (mZfNot A) A) (mzf_bot_elim (mZfNot A))) (mzf_absurd A)

theorem mzf_dne_bot (A : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp A (mzfBot M)) (mzfBot M)) A) :=
  mzf_tr
    (mzf_tr
      (mzf_mp (mzf_b1 (mZfNot A) (mZfImp A (mzfBot M)) (mzfBot M)) (mzf_imp_bot_of_not A))
      (mzf_not_of_imp_bot (mZfNot A)))
    (mzf_dne A)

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

private theorem pam_cast_0 : (0 : PAM M) = ((0 : ℕ) : PAM M) := by simp
private theorem pam_cast_1 : (1 : PAM M) = ((1 : ℕ) : PAM M) := by simp
private theorem pam_cast_2 : (2 : PAM M) = ((2 : ℕ) : PAM M) := by simp
private theorem pam_cast_3 : (3 : PAM M) = ((3 : ℕ) : PAM M) := by simp
private theorem pam_cast_4 : (4 : PAM M) = ((4 : ℕ) : PAM M) := by simp
private theorem pam_cast_5 : (5 : PAM M) = ((5 : ℕ) : PAM M) := by simp

private theorem pam_1_le_3 : (1 : PAM M) ≤ 3 := by
  rw [pam_cast_1, pam_cast_3, natCast_le_iff]; decide

private theorem pam_2_le_3 : (2 : PAM M) ≤ 3 := by
  rw [pam_cast_2, pam_cast_3, natCast_le_iff]; decide

private theorem pam_le3_ne4 {t : PAM M} (h : t ≤ 3) (h4 : t = 4) : False := by
  rw [h4, pam_cast_4, pam_cast_3, natCast_le_iff] at h; omega

private theorem pam_le3_ne5 {t : PAM M} (h : t ≤ 3) (h5 : t = 5) : False := by
  rw [h5, pam_cast_5, pam_cast_3, natCast_le_iff] at h; omega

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
          · exact Or.inl (le_zero_iff_pam.mp (lt_add_one_iff_le.mp
              (by simpa only [zero_add] using hlt1)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

def toZFStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = mzfBot M) ∨
  (fTagA c = 1 ∧ res = mZfEq (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 2 ∧ res = mZfMem (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 3 ∧ res = mzfBot M) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = mZfImp r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = mZfAll (fArg1A c) r₁)

theorem toZFStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : toZFStep L₁ c arg res) : toZFStep L₂ c arg res := by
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

theorem toZFStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : toZFStep L₁ c arg r₁) (h2 : toZFStep L₂ c arg r₂) : r₁ = r₂ := by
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

noncomputable def toZFSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := toZFStep
  mono := toZFStep_mono
  det := toZFStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hbot : PAFunN 3 (fun _ : Fin 3 → PAM M ↦ mzfBot M) := paFun_const (mzfBot M)
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr hbot)
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1))
      (paDef_eq hfr (paFun_mPair (paFun_mPair ha1 ha2) (paFun_const 0)))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2))
      (paDef_eq hfr (paFun_mPair (paFun_mPair ha1 ha2) (paFun_const 1)))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3)) (paDef_eq hfr hbot)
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
            (paFun_mPair (paFun_mPair (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4)))
              (paFun_const 2)))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_mPair (paFun_mPair (paFun_weaken ha1) (paFun_proj (Fin.last 3)))
            (paFun_const 4)))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toZFStep) toZFStep_mono c arg (mzfBot M) (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toZFStep) toZFStep_mono c arg
          (mZfEq (fArg1A c) (fArg2A c)) (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toZFStep) toZFStep_mono c arg
          (mZfMem (fArg1A c) (fArg2A c)) (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := toZFStep) toZFStep_mono c arg (mzfBot M)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := toZFStep) toZFStep_mono ht1 hl1 ht2 hl2 c arg
          (mZfImp r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := toZFStep) toZFStep_mono ht1 hl1 c arg (mZfAll (fArg1A c) r1)
          hlt.2 (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Translate an internal `FOFormula` code into an O'Rear ZF formula code. -/
noncomputable def toZFCodeA (φ : PAM M) : PAM M :=
  (toZFSpec M).eval φ 0

theorem paFun_toZFCodeA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ toZFCodeA (fφ xs)) :=
  (toZFSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem toZFCodeA_of_fTag_zero {φ : PAM M} (hz : fTagA φ = 0) :
    toZFCodeA φ = mzfBot M := by
  have h := (toZFSpec M).spec φ 0
  unfold toZFCodeA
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

@[simp] theorem toZFCodeA_bot : toZFCodeA (fBotA M) = mzfBot M :=
  toZFCodeA_of_fTag_zero fTagA_zero

@[simp] theorem toZFCodeA_eq (x y : PAM M) : toZFCodeA (fEqA x y) = mZfEq x y := by
  have h := (toZFSpec M).spec (fEqA x y) 0
  unfold toZFCodeA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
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

@[simp] theorem toZFCodeA_mem (x y : PAM M) : toZFCodeA (fMemA x y) = mZfMem x y := by
  have h := (toZFSpec M).spec (fMemA x y) 0
  unfold toZFCodeA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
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

@[simp] theorem toZFCodeA_pred (i xs : PAM M) : toZFCodeA (fPredA i xs) = mzfBot M := by
  have h := (toZFSpec M).spec (fPredA i xs) 0
  unfold toZFCodeA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem toZFCodeA_imp (φ ψ : PAM M) :
    toZFCodeA (fImpA φ ψ) = mZfImp (toZFCodeA φ) (toZFCodeA ψ) := by
  have h := (toZFSpec M).spec (fImpA φ ψ) 0
  unfold toZFCodeA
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

@[simp] theorem toZFCodeA_all (x φ : PAM M) :
    toZFCodeA (fAllA x φ) = mZfAll x (toZFCodeA φ) := by
  have h := (toZFSpec M).spec (fAllA x φ) 0
  unfold toZFCodeA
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

/-! ### `MZFIff` Equivalences and `ZFAxA` Translation -/

def MZFIff (P Q : PAM M) : Prop :=
  MZFProvable (mZfImp P Q) ∧ MZFProvable (mZfImp Q P)

theorem mzfIff_refl (P : PAM M) : MZFIff P P :=
  ⟨mzf_id P, mzf_id P⟩

theorem mzfIff_symm {P Q : PAM M} (h : MZFIff P Q) : MZFIff Q P :=
  ⟨h.2, h.1⟩

theorem mzfIff_trans {P Q R : PAM M} (h1 : MZFIff P Q) (h2 : MZFIff Q R) : MZFIff P R :=
  ⟨mzf_tr h1.1 h2.1, mzf_tr h2.2 h1.2⟩

theorem mzfIff_imp {P₁ P₂ Q₁ Q₂ : PAM M} (hP : MZFIff P₁ P₂) (hQ : MZFIff Q₁ Q₂) :
    MZFIff (mZfImp P₁ Q₁) (mZfImp P₂ Q₂) :=
  ⟨mzf_tr (mzf_mp (mzf_b1 P₂ P₁ Q₁) hP.2) (mzf_mp (mzf_prefix Q₁ Q₂ P₂) hQ.1),
   mzf_tr (mzf_mp (mzf_b1 P₁ P₂ Q₂) hP.1) (mzf_mp (mzf_prefix Q₂ Q₁ P₁) hQ.2)⟩

theorem mzfIff_all {x P₁ P₂ : PAM M} (h : MZFIff P₁ P₂) :
    MZFIff (mZfAll x P₁) (mZfAll x P₂) :=
  ⟨mzf_gen_imp x h.1, mzf_gen_imp x h.2⟩

theorem mzfIff_not {P₁ P₂ : PAM M} (h : MZFIff P₁ P₂) :
    MZFIff (mZfNot P₁) (mZfNot P₂) :=
  ⟨mzf_contrapose h.2, mzf_contrapose h.1⟩

theorem mzfIff_impBot_not (A : PAM M) : MZFIff (mZfImp A (mzfBot M)) (mZfNot A) :=
  ⟨mzf_not_of_imp_bot A, mzf_imp_bot_of_not A⟩

theorem mzfIff_toZFCodeA_neg (φ : PAM M) : MZFIff (toZFCodeA (fNegA φ)) (mZfNot (toZFCodeA φ)) := by
  simp only [fNegA, toZFCodeA_imp, toZFCodeA_bot]
  exact mzfIff_impBot_not (toZFCodeA φ)

theorem mzfIff_toZFCodeA_and (φ ψ : PAM M) :
    MZFIff (toZFCodeA (fAndA φ ψ)) (mZfAnd (toZFCodeA φ) (toZFCodeA ψ)) := by
  simp only [fAndA, fNegA, toZFCodeA_imp, toZFCodeA_bot, mZfAnd]
  exact mzfIff_trans (mzfIff_impBot_not _)
    (mzfIff_not (mzfIff_imp (mzfIff_refl _) (mzfIff_impBot_not _)))

theorem mzfIff_toZFCodeA_ex (x φ : PAM M) :
    MZFIff (toZFCodeA (fExA x φ)) (mZfEx x (toZFCodeA φ)) := by
  simp only [fExA, fNegA, toZFCodeA_imp, toZFCodeA_bot, toZFCodeA_all, mZfEx]
  exact mzfIff_trans (mzfIff_impBot_not _)
    (mzfIff_not (mzfIff_all (mzfIff_impBot_not _)))

theorem mzf_toZFCodeA_zfAxA {A : PAM M} (h : ZFAxA A) : MZFProvable (toZFCodeA A) := by
  rcases h with rfl | ⟨φ, rfl⟩ | rfl | rfl | rfl
  · have hiff : MZFIff (toZFCodeA (foAxExtA M)) (mAxExt : PAM M) := by
      simp only [foAxExtA, mAxExt, toZFCodeA_imp, toZFCodeA_all, toZFCodeA_eq]
      refine mzfIff_imp (mzfIff_all ?_) (mzfIff_refl _)
      refine mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_
      simp only [toZFCodeA_imp, toZFCodeA_mem]
      exact mzfIff_refl _
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxRepA φ)) (mAxRep (toZFCodeA φ)) := by
      have hrhs : MZFIff (toZFCodeA (foAxRepRhsA φ)) (mAxRepRhs (toZFCodeA φ)) := by
        simp only [foAxRepRhsA, mAxRepRhs]
        refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
        refine mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_
        simp only [toZFCodeA_all, toZFCodeA_mem]
        exact mzfIff_refl _
      simp only [foAxRepA, mAxRep]
      rw [toZFCodeA_imp]
      refine mzfIff_imp ?_ ?_
      · rw [toZFCodeA_all]
        refine mzfIff_all (mzfIff_trans (mzfIff_toZFCodeA_ex _ _)
          (mzfIff_not (mzfIff_all (mzfIff_not ?_))))
        simp only [toZFCodeA_all, toZFCodeA_imp, toZFCodeA_eq]
        exact mzfIff_refl _
      · refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _)
          (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
        rw [toZFCodeA_all]
        refine mzfIff_all ?_
        refine mzfIff_trans (mzfIff_toZFCodeA_and _ _)
          (mzfIff_not (mzfIff_imp ?_ (mzfIff_not ?_)))
        · rw [toZFCodeA_imp, toZFCodeA_mem]
          exact mzfIff_imp (mzfIff_refl _) hrhs
        · rw [toZFCodeA_imp, toZFCodeA_mem]
          exact mzfIff_imp hrhs (mzfIff_refl _)
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toZFCodeA φ, rfl⟩)))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxPowA M)) (mAxPow : PAM M) := by
      simp only [foAxPowA, mAxPow]
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      simp only [toZFCodeA_all, toZFCodeA_imp, toZFCodeA_mem]
      exact mzfIff_refl _
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxUniA M)) (mAxUni : PAM M) := by
      simp only [foAxUniA, mAxUni]
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      simp only [toZFCodeA_all, toZFCodeA_imp, toZFCodeA_mem]
      refine mzfIff_all (mzfIff_imp ?_ (mzfIff_refl _))
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      refine mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_
      simp only [toZFCodeA_mem]
      exact mzfIff_refl _
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxInfA M)) (mAxInf : PAM M) := by
      have hsing : MZFIff (toZFCodeA (foAxInfSingletonA M)) (mAxInfSingleton : PAM M) := by
        simp only [foAxInfSingletonA, mAxInfSingleton, toZFCodeA_all]
        refine mzfIff_all (mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_)
        simp only [toZFCodeA_imp, toZFCodeA_mem, toZFCodeA_eq]
        exact mzfIff_refl _
      simp only [foAxInfA, mAxInf]
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      refine mzfIff_trans (mzfIff_toZFCodeA_and _ _)
        (mzfIff_not (mzfIff_imp ?_ (mzfIff_not ?_)))
      · simp only [toZFCodeA_mem]; exact mzfIff_refl _
      · rw [toZFCodeA_all]
        refine mzfIff_all ?_
        rw [toZFCodeA_imp]
        refine mzfIff_imp (by rw [toZFCodeA_mem]; exact mzfIff_refl _) ?_
        refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
        refine mzfIff_trans (mzfIff_toZFCodeA_and _ _)
          (mzfIff_not (mzfIff_imp ?_ (mzfIff_not ?_)))
        · simp only [toZFCodeA_mem]; exact mzfIff_refl _
        · exact hsing
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))))))

end CodeAndAxioms

/-! ## 3. Equality, Formula Depth, `noCapA`, Vacuous Quantification, and `allE` -/

section Quantifiers

variable {M : Type} [PAStructure M] [PAModel M]

def fDepthStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c ≤ 3 ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = max r₁ r₂ + 1) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = r₁ + 1)

theorem fDepthStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : fDepthStep L₁ c arg res) : fDepthStep L₂ c arg res := by
  rcases h with h0 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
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

theorem fDepthStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : fDepthStep L₁ c arg r₁) (h2 : fDepthStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | exact False.elim (pam_le3_ne4 ht1 ht2)
  | exact False.elim (pam_le3_ne5 ht1 ht2)
  | exact False.elim (pam_le3_ne4 ht2 ht1)
  | exact False.elim (pam_le3_ne5 ht2 ht1)
  | (exfalso; have heq := ht1.symm.trans ht2;
     try rw [pam_cast_4] at heq; try rw [pam_cast_5] at heq;
     exact absurd (natCast_inj_pam.mp heq) (by decide))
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

noncomputable def fDepthSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := fDepthStep
  mono := fDepthStep_mono
  det := fDepthStep_det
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
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact zero_le_pam 3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact pam_1_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact pam_2_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht], rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := fDepthStep) fDepthStep_mono ht1 hl1 ht2 hl2 c arg
          (max r1 r2 + 1) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := fDepthStep) fDepthStep_mono ht1 hl1 c arg (r1 + 1)
          hlt.2 (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

noncomputable def fDepthA (φ : PAM M) : PAM M :=
  (fDepthSpec M).eval φ 0

theorem paFun_fDepthA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ fDepthA (fφ xs)) :=
  (fDepthSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem fDepthA_of_fTag_le_three {φ : PAM M} (hle : fTagA φ ≤ 3) :
    fDepthA φ = 0 := by
  have h := (fDepthSpec M).spec φ 0
  unfold fDepthA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (pam_le3_ne4 hle ht)
  · exact False.elim (pam_le3_ne5 hle ht)

@[simp] theorem fDepthA_imp (φ ψ : PAM M) :
    fDepthA (fImpA φ ψ) = max (fDepthA φ) (fDepthA ψ) + 1 := by
  have h := (fDepthSpec M).spec (fImpA φ ψ) 0
  unfold fDepthA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (pam_le3_ne4 ht (fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem fDepthA_all (x φ : PAM M) :
    fDepthA (fAllA x φ) = fDepthA φ + 1 := by
  have h := (fDepthSpec M).spec (fAllA x φ) 0
  unfold fDepthA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (pam_le3_ne5 ht (fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [hr, hr1]

theorem fDepthA_substA (x y φ : PAM M) : fDepthA (substA x y φ) = fDepthA φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, fDepthA (substA x₀ y₀ φ₀) = fDepthA φ₀) :=
    by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fDepthA (substA (xs 1) (xs 2) (xs 0)) = fDepthA (xs 0)) :=
      paDef_eq (paFun_fDepthA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
        (paFun_fDepthA (paFun_proj 0))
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
  · rw [h, substA_eq, fDepthA_of_fTag_le_three (by simp [pam_1_le_3]),
      fDepthA_of_fTag_le_three (by simp [pam_1_le_3])]
  · rw [h, substA_mem, fDepthA_of_fTag_le_three (by simp [pam_2_le_3]),
      fDepthA_of_fTag_le_three (by simp [pam_2_le_3])]
  · rw [h, substA_pred, fDepthA_of_fTag_le_three (by simp), fDepthA_of_fTag_le_three (by simp)]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, fDepthA_imp]
    conv_rhs => rw [h, fDepthA_imp]
    rw [ih _ hlt₁ x₀ y₀, ih _ hlt₂ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, fDepthA_all]
    split_ifs
    · rw [fDepthA_all]
    · rw [fDepthA_all, ih _ hlt₂ x₀ y₀]

def noCapStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (fTagA c ≤ 3 ∧ res = 1) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧
    res = bAndA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧
    res = bOrA (bEqA (fArg1A c) (mUnpair arg).1)
      (bOrA (bNotA (hasFreeA (mUnpair arg).1 (fArg2A c)))
        (bAndA (bNotA (bEqA (fArg1A c) (mUnpair arg).2)) r₁)))

theorem noCapStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : noCapStep L₁ c arg res) : noCapStep L₂ c arg res := by
  rcases h with h0 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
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

theorem noCapStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : noCapStep L₁ c arg r₁) (h2 : noCapStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | exact False.elim (pam_le3_ne4 ht1 ht2)
  | exact False.elim (pam_le3_ne5 ht1 ht2)
  | exact False.elim (pam_le3_ne4 ht2 ht1)
  | exact False.elim (pam_le3_ne5 ht2 ht1)
  | (exfalso; have heq := ht1.symm.trans ht2;
     try rw [pam_cast_4] at heq; try rw [pam_cast_5] at heq;
     exact absurd (natCast_inj_pam.mp heq) (by decide))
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

noncomputable def noCapSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := noCapStep
  mono := noCapStep_mono
  det := noCapStep_det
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
    have hd0 := paDef_and (paDef_le htag (paFun_const 3)) (paDef_eq hfr (paFun_const 1))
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
            (paFun_bOrA (paFun_bNotA (paFun_hasFreeA (paFun_weaken hx) (paFun_weaken ha2)))
              (paFun_bAndA (paFun_bNotA (paFun_bEqA (paFun_weaken ha1) (paFun_weaken hy)))
                (paFun_proj (Fin.last 3))))))))
    exact paDef_or hd0 (paDef_or hd4 hd5)
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht]; exact zero_le_pam 3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht]; exact pam_1_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht]; exact pam_2_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht], rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := noCapStep) noCapStep_mono ht1 hl1 ht2 hl2 c arg
          (bAndA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      let res := bOrA (bEqA (fArg1A c) (mUnpair arg).1)
        (bOrA (bNotA (hasFreeA (mUnpair arg).1 (fArg2A c)))
          (bAndA (bNotA (bEqA (fArg1A c) (mUnpair arg).2)) r1))
      obtain ⟨n, a, d, r', htr, hb, _⟩ :=
        treeTrace_extend1 (Step := noCapStep) noCapStep_mono ht1 hl1 c arg res hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, r', htr, hb⟩

noncomputable def noCapA (x y φ : PAM M) : PAM M :=
  (noCapSpec M).eval φ (mPair x y)

theorem paFun_noCapA {k : ℕ} {fx fy fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ noCapA (fx xs) (fy xs) (fφ xs)) :=
  (noCapSpec M).paFun_app hφ (paFun_mPair hx hy)

@[simp] theorem noCapA_of_fTag_le_three {x y φ : PAM M} (hle : fTagA φ ≤ 3) :
    noCapA x y φ = 1 := by
  have h := (noCapSpec M).spec φ (mPair x y)
  unfold noCapA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (pam_le3_ne4 hle ht)
  · exact False.elim (pam_le3_ne5 hle ht)

@[simp] theorem noCapA_imp (x y φ ψ : PAM M) :
    noCapA x y (fImpA φ ψ) = bAndA (noCapA x y φ) (noCapA x y ψ) := by
  have h := (noCapSpec M).spec (fImpA φ ψ) (mPair x y)
  unfold noCapA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (pam_le3_ne4 ht (fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem noCapA_all (x y w φ : PAM M) :
    noCapA x y (fAllA w φ) =
      bOrA (bEqA w x) (bOrA (bNotA (hasFreeA x φ)) (bAndA (bNotA (bEqA w y)) (noCapA x y φ))) := by
  have h := (noCapSpec M).spec (fAllA w φ) (mPair x y)
  unfold noCapA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (pam_le3_ne5 ht (fTagA_all w φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all w φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all, fArg2A_all, mUnpair_mPair] at hr; dsimp only at hr
    rw [hr, hr1]

private theorem noCapA_eq_one_of_ne_zero {x y φ : PAM M} (h : noCapA x y φ ≠ 0) :
    noCapA x y φ = 1 := by
  have hs := (noCapSpec M).spec φ (mPair x y)
  unfold noCapA at h ⊢
  rcases hs with ⟨_, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, hr⟩
  · exact hr
  · rw [hr] at h ⊢; unfold bAndA at h ⊢; split_ifs at h ⊢ <;> first | exact absurd rfl h | rfl
  · rw [hr] at h ⊢; unfold bOrA at h ⊢; split_ifs at h ⊢ <;> first | exact absurd rfl h | rfl

private theorem bOrA_ne_zero_mp {a b : PAM M} (h : bOrA a b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  unfold bOrA at h; split_ifs at h with ha hb
  · exact absurd rfl h
  · exact Or.inr hb
  · exact Or.inl ha

private theorem bAndA_ne_zero_mp {a b : PAM M} (h : bAndA a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  unfold bAndA at h; split_ifs at h with ha hb
  · exact absurd rfl h
  · exact absurd rfl h
  · exact ⟨ha, hb⟩

private theorem bEqA_ne_zero_mp {a b : PAM M} (h : bEqA a b ≠ 0) : a = b := by
  unfold bEqA at h; split_ifs at h with he
  · exact he
  · exact absurd rfl h

private theorem bNotA_ne_zero_mp {a : PAM M} (h : bNotA a ≠ 0) : a = 0 := by
  unfold bNotA at h; split_ifs at h with hz
  · exact hz
  · exact absurd rfl h

theorem noCapA_of_hasBound_zero {x y φ : PAM M} (hb : hasBoundA y φ = 0) : noCapA x y φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    hasBoundA y₀ φ₀ = 0 → noCapA x₀ y₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (xs 2) (xs 0) = 0 → noCapA (xs 1) (xs 2) (xs 0) = 1) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hbd ↦ ?_) φ x y hb
  rcases fCasesA c with hz | h | h | h | h | h
  · exact noCapA_of_fTag_le_three (by rw [hz]; exact zero_le_pam 3)
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_1_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_2_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hbd
    rw [h, noCapA_imp, ih _ hlt₁ x₀ y₀ hbd.1, ih _ hlt₂ x₀ y₀ hbd.2]
    simp [bAndA, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbd
    rw [h, noCapA_all, ih _ hlt₂ x₀ y₀ hbd.2]
    simp [bEqA, bNotA, bAndA, bOrA, hbd.1.symm, one_ne_zero_pam]

theorem noCapA_substA_fresh {x y φ : PAM M} (hu : usesVarA y φ = 0) :
    noCapA y x (substA x y φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
      usesVarA y₀ φ₀ = 0 → noCapA y₀ x₀ (substA x₀ y₀ φ₀) = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        usesVarA (xs 2) (xs 0) = 0 → noCapA (xs 2) (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq
          (paFun_noCapA (paFun_proj 2) (paFun_proj 1) (paFun_substA (paFun_proj 1) (paFun_proj 2)
            (paFun_proj 0)))
          (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ huy ↦ ?_) φ x y hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]; exact noCapA_of_fTag_le_three (by rw [hz]; exact zero_le_pam 3)
  · rw [h, substA_eq]; exact noCapA_of_fTag_le_three (by simp [pam_1_le_3])
  · rw [h, substA_mem]; exact noCapA_of_fTag_le_three (by simp [pam_2_le_3])
  · rw [h, substA_pred]; exact noCapA_of_fTag_le_three (by simp)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at huy
    rw [h, substA_imp, noCapA_imp, ih _ hlt₁ x₀ y₀ huy.1, ih _ hlt₂ x₀ y₀ huy.2]
    simp [bAndA, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huy
    rw [h, substA_all]
    by_cases hx : fArg1A c = x₀
    · rw [ite_eq_left hx, noCapA_all]
      have hfr : hasFreeA y₀ (fArg2A c) = 0 := hasFreeA_eq_zero_of_usesVarA huy.2
      simp [bOrA, bNotA, hfr, one_ne_zero_pam]
    · rw [ite_eq_right hx, noCapA_all, ih _ hlt₂ x₀ y₀ huy.2]
      have hwy : fArg1A c ≠ y₀ := huy.1.symm
      simp [bOrA, bNotA, bAndA, bEqA, hx, one_ne_zero_pam]

theorem mzf_vacuous_neg {x A : PAM M} (h : MZFProvable (mZfImp A (mZfAll x A))) :
    MZFProvable (mZfImp (mZfNot A) (mZfAll x (mZfNot A))) := by
  have h1 : MZFProvable (mZfImp (mZfAll x (mZfNot (mZfAll x A))) (mZfAll x (mZfNot A))) :=
    mzf_gen_imp x (mzf_contrapose h)
  have hb6c : MZFProvable (mZfImp (mZfEx x (mZfAll x A)) A) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, A, rfl⟩))))))))
  have h2 : MZFProvable (mZfImp (mZfNot A) (mZfAll x (mZfNot (mZfAll x A)))) :=
    mzf_tr (mzf_contrapose hb6c) (mzf_dne (mZfAll x (mZfNot (mZfAll x A))))
  exact mzf_tr h2 h1

theorem mzf_ex_all_elim {x A : PAM M} (h : MZFProvable (mZfImp A (mZfAll x A))) :
    MZFProvable (mZfImp (mZfEx x A) A) :=
  mzf_tr (mzf_contrapose (mzf_vacuous_neg h)) (mzf_dne A)

theorem mzf_b6a_eq {x y z : PAM M} (hxz : x ≠ z) (hzy : z ≠ y) :
    MZFProvable (mZfImp (mZfEq x y) (mZfAll z (mZfEq x y))) :=
  mzf_andE1 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, hxz, hzy, rfl⟩)))))))

theorem mzf_b6a_mem {x y z : PAM M} (hxz : x ≠ z) (hzy : z ≠ y) :
    MZFProvable (mZfImp (mZfMem x y) (mZfAll z (mZfMem x y))) :=
  mzf_andE2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, hxz, hzy, rfl⟩)))))))

theorem mzf_eqTrans (x y z : PAM M) :
    MZFProvable (mZfImp (mZfEq x y) (mZfImp (mZfEq x z) (mZfEq y z))) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z,
    rfl⟩))))))))))

theorem mzf_eqMemL (x y z : PAM M) :
    MZFProvable (mZfImp (mZfEq x y) (mZfImp (mZfMem x z) (mZfMem y z))) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,
    y, z, rfl⟩)))))))))))

theorem mzf_eqMemR (x y z : PAM M) :
    MZFProvable (mZfImp (mZfEq x y) (mZfImp (mZfMem z x) (mZfMem z y))) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨x, y, z, rfl⟩))))))))))))

theorem mzf_eqRefl (x : PAM M) : MZFProvable (mZfEq x x) := by
  let z := x + 1
  have hxz : x ≠ z := ne_of_lt (lt_succ_self_pam x)
  have hzx : z ≠ x := hxz.symm
  have hb7 : MZFProvable (mZfEx z (mZfEq z x)) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x,
      rfl⟩)))))))))
  have hw : MZFProvable (mZfImp (mZfEq z x) (mZfEq x x)) :=
    mzf_mp (mzf_w (mZfEq z x) (mZfEq x x)) (mzf_eqTrans z x x)
  have hex : MZFProvable (mZfEx z (mZfEq x x)) := mzf_mp (mzf_gen_ex z hw) hb7
  exact mzf_mp (mzf_ex_all_elim (mzf_b6a_eq hxz hzx)) hex

theorem mzf_eqSym (x y : PAM M) : MZFProvable (mZfImp (mZfEq x y) (mZfEq y x)) :=
  mzf_mp (mzf_swap (mZfEq x y) (mZfEq x x) (mZfEq y x) |> fun h ↦
    mzf_mp h (mzf_eqTrans x y x)) (mzf_eqRefl x)

theorem mzf_leibniz {x y z φ : PAM M} (hy : noCapA x y φ = 1) (hz : noCapA x z φ = 1) :
    MZFProvable (mZfImp (mZfEq y z)
      (mZfImp (toZFCodeA (substA x y φ)) (toZFCodeA (substA x z φ)))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M,
      noCapA x₀ y₀ φ₀ = 1 → noCapA x₀ z₀ φ₀ = 1 →
      MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (toZFCodeA (substA x₀ y₀ φ₀)) (toZFCodeA (substA x₀ z₀ φ₀))))) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        noCapA (xs 1) (xs 2) (xs 0) = 1 → noCapA (xs 1) (xs 3) (xs 0) = 1 →
        MZFProvable (mZfImp (mZfEq (xs 2) (xs 3))
          (mZfImp (toZFCodeA (substA (xs 1) (xs 2) (xs 0)))
                  (toZFCodeA (substA (xs 1) (xs 3) (xs 0)))))) :=
      paDef_imp (paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))
        (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0))
          (paFun_const 1))
          (paDef_mzfProvable (paFun_mPair
            (paFun_mPair (paFun_mPair (paFun_mPair (paFun_proj 2) (paFun_proj 3)) (paFun_const 0))
              (paFun_mPair
                (paFun_mPair
                  (paFun_toZFCodeA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
                  (paFun_toZFCodeA (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0))))
                (paFun_const 2)))
            (paFun_const 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ z₀ hcy hcz ↦ ?_) φ x y z hy hz
  rcases fCasesA c with hz0 | h | h | h | h | h
  · rw [substA_of_fTag_zero hz0, substA_of_fTag_zero hz0]
    exact mzf_mp (mzf_k _ _) (mzf_id _)
  · rw [h, substA_eq, substA_eq, toZFCodeA_eq, toZFCodeA_eq]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
      exact mzf_mp (mzf_k _ _) (mzf_mp (mzf_k _ _) (mzf_eqRefl z₀))
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
      exact mzf_eqTrans y₀ z₀ (fArg2A c)
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
      have hsw := mzf_mp (mzf_swap (mZfEq y₀ (fArg1A c)) (mZfEq y₀ z₀) (mZfEq (fArg1A c) z₀))
        (mzf_eqTrans y₀ (fArg1A c) z₀)
      have hpref := mzf_mp
        (mzf_b1 (mZfEq (fArg1A c) y₀) (mZfEq y₀ (fArg1A c)) (mZfEq (fArg1A c) z₀))
        (mzf_eqSym (fArg1A c) y₀)
      exact mzf_tr hsw hpref
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
      exact mzf_mp (mzf_k _ _) (mzf_id _)
  · rw [h, substA_mem, substA_mem, toZFCodeA_mem, toZFCodeA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
      -- y=z -> y∈y -> z∈y -> z∈z
      have h1 := mzf_eqMemL y₀ z₀ y₀
      have h2 := mzf_eqMemR y₀ z₀ z₀
      have h3 : MZFProvable (mZfImp (mZfEq y₀ z₀) (mZfImp (mZfMem z₀ y₀) (mZfMem z₀ z₀))) := h2
      have h4 : MZFProvable (mZfImp (mZfEq y₀ z₀) (mZfImp (mZfMem y₀ y₀) (mZfMem z₀ z₀))) :=
        mzf_mp (mzf_s (mZfEq y₀ z₀) (mZfImp (mZfMem y₀ y₀) (mZfMem z₀ y₀))
            (mZfImp (mZfMem y₀ y₀) (mZfMem z₀ z₀)))
          (mzf_tr h2 (mzf_prefix (mZfMem z₀ y₀) (mZfMem z₀ z₀) (mZfMem y₀ y₀)))
          |> fun comb ↦ mzf_mp comb h1
      exact h4
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
      exact mzf_eqMemL y₀ z₀ (fArg2A c)
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
      exact mzf_eqMemR y₀ z₀ (fArg1A c)
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
      exact mzf_mp (mzf_k _ _) (mzf_id _)
  · rw [h, substA_pred, substA_pred, toZFCodeA_pred, toZFCodeA_pred]
    exact mzf_mp (mzf_k _ _) (mzf_id _)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_imp, bAndA_eq_one_iff] at hcy hcz
    rw [h, substA_imp, substA_imp, toZFCodeA_imp, toZFCodeA_imp]
    have h1 := mzf_tr (mzf_eqSym y₀ z₀)
      (ih _ hlt₁ x₀ z₀ y₀ (noCapA_eq_one_of_ne_zero hcz.1) (noCapA_eq_one_of_ne_zero hcy.1))
    have h2 := ih _ hlt₂ x₀ y₀ z₀ (noCapA_eq_one_of_ne_zero hcy.2) (noCapA_eq_one_of_ne_zero hcz.2)
    have g1 : MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (mZfImp (toZFCodeA (substA x₀ y₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
                (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c)))
                  (toZFCodeA (substA x₀ y₀ (fArg2A c)))))) :=
      mzf_tr h1 (mzf_b1 (toZFCodeA (substA x₀ z₀ (fArg1A c)))
        (toZFCodeA (substA x₀ y₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
    have g2 : MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
                (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c)))
                  (toZFCodeA (substA x₀ z₀ (fArg2A c)))))) :=
      mzf_tr h2 (mzf_prefix _ _ _)
    have g12 : MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (mZfImp (toZFCodeA (substA x₀ y₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
                (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c)))
                  (toZFCodeA (substA x₀ z₀ (fArg2A c)))))) :=
      mzf_mp (mzf_s (mZfEq y₀ z₀) _ _)
        (mzf_tr g2 (mzf_prefix _ _ _)) |> fun hh ↦ mzf_mp hh g1
    exact g12
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_all, bOrA_eq_one_iff] at hcy hcz
    by_cases hwx : fArg1A c = x₀
    · rw [h, substA_all, substA_all, ite_eq_left hwx, ite_eq_left hwx]
      exact mzf_mp (mzf_k _ _) (mzf_id _)
    · by_cases hfr : hasFreeA x₀ (fArg2A c) = 0
      · rw [h, substA_all, substA_all, ite_eq_right hwx, ite_eq_right hwx, substA_noop hfr,
          substA_noop hfr]
        exact mzf_mp (mzf_k _ _) (mzf_id _)
      · have hy' : fArg1A c ≠ y₀ ∧ noCapA x₀ y₀ (fArg2A c) = 1 := by
          rcases hcy with h1 | h2
          · exact absurd (bEqA_ne_zero_mp h1) hwx
          · rcases bOrA_ne_zero_mp h2 with h0 | h2'
            · exact absurd (bNotA_ne_zero_mp h0) hfr
            · have ⟨hne, hnc⟩ := bAndA_ne_zero_mp h2'
              exact ⟨(bEqA_zero_iff _ _).mp (bNotA_ne_zero_mp hne), noCapA_eq_one_of_ne_zero hnc⟩
        have hz' : fArg1A c ≠ z₀ ∧ noCapA x₀ z₀ (fArg2A c) = 1 := by
          rcases hcz with h1 | h2
          · exact absurd (bEqA_ne_zero_mp h1) hwx
          · rcases bOrA_ne_zero_mp h2 with h0 | h2'
            · exact absurd (bNotA_ne_zero_mp h0) hfr
            · have ⟨hne, hnc⟩ := bAndA_ne_zero_mp h2'
              exact ⟨(bEqA_zero_iff _ _).mp (bNotA_ne_zero_mp hne), noCapA_eq_one_of_ne_zero hnc⟩
        have ihb := ih _ hlt₂ x₀ y₀ z₀ hy'.2 hz'.2
        have hall_imp := mzf_tr (mzf_gen_imp (fArg1A c) ihb) (mzf_b4 (fArg1A c) _ _)
        have hvac := mzf_b6a_eq hy'.1.symm hz'.1
        rw [h, substA_all, substA_all, ite_eq_right hwx, ite_eq_right hwx, toZFCodeA_all,
          toZFCodeA_all]
        exact mzf_tr hvac hall_imp

end Quantifiers


section Quantifiers2


variable {M : Type} [PAStructure M] [PAModel M]

theorem noCapA_self (x φ : PAM M) : noCapA x x φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ : PAM M, noCapA x₀ x₀ φ₀ = 1) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ noCapA (xs 1) (xs 1) (xs 0) = 1) :=
      paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 1) (paFun_proj 0)) (paFun_const 1)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ ↦ ?_) φ x
  rcases fCasesA c with hz | h | h | h | h | h
  · exact noCapA_of_fTag_le_three (by rw [hz]; exact zero_le_pam 3)
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_1_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_2_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_imp, ih _ hlt₁ x₀, ih _ hlt₂ x₀]; simp [bAndA, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_all, ih _ hlt₂ x₀]
    by_cases hwx : fArg1A c = x₀
    · simp [bEqA, bOrA, hwx, one_ne_zero_pam]
    · simp [bEqA, bOrA, bNotA, bAndA, hwx, one_ne_zero_pam]

theorem mzf_contra_thm (P Q : PAM M) :
    MZFProvable (mZfImp (mZfImp P Q) (mZfImp (mZfNot Q) (mZfNot P))) :=
  mzf_tr (mzf_tr (mzf_prefix Q (mZfImp (mZfNot Q) (mZfNot P)) P |> fun h ↦
      mzf_mp h (mzf_b3 Q (mZfNot P)))
    (mzf_swap P (mZfNot Q) (mZfNot P)))
    (mzf_mp (mzf_prefix (mZfImp P (mZfNot P)) (mZfNot P) (mZfNot Q)) (mzf_absurd P))

private theorem mzf_ex_of_leibniz_x {x y A B : PAM M}
    (hleib : MZFProvable (mZfImp (mZfEq x y) (mZfImp A B))) :
    MZFProvable (mZfImp (mZfAll x A) (mZfEx x B)) := by
  have h1 : MZFProvable (mZfImp (mZfAll x A) (mZfAll x (mZfImp (mZfEq x y) B))) :=
    mzf_gen_imp x (mzf_mp (mzf_swap (mZfEq x y) A B) hleib)
  have h2 : MZFProvable (mZfImp (mZfAll x (mZfImp (mZfEq x y) B))
      (mZfAll x (mZfImp (mZfNot B) (mZfNot (mZfEq x y))))) :=
    mzf_gen_imp x (mzf_contra_thm (mZfEq x y) B)
  have h3 : MZFProvable (mZfImp (mZfAll x (mZfImp (mZfNot B) (mZfNot (mZfEq x y))))
      (mZfImp (mZfEx x (mZfEq x y)) (mZfEx x B))) :=
    mzf_tr (mzf_b4 x (mZfNot B) (mZfNot (mZfEq x y)))
      (mzf_contra_thm (mZfAll x (mZfNot B)) (mZfAll x (mZfNot (mZfEq x y))))
  have hb7 : MZFProvable (mZfEx x (mZfEq x y)) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y,
      rfl⟩)))))))))
  exact mzf_mp (mzf_mp (mzf_swap (mZfAll x A) (mZfEx x (mZfEq x y)) (mZfEx x B))
    (mzf_tr h1 (mzf_tr h2 h3))) hb7

theorem mzf_vacuous (x φ : PAM M) (hf : hasFreeA x φ = 0) :
    MZFProvable (mZfImp (toZFCodeA φ) (mZfAll x (toZFCodeA φ))) := by
  have hdef : PADef1 (fun d₀ : PAM M ↦ ∀ φ₀ x₀ : PAM M, fDepthA φ₀ = d₀ → hasFreeA x₀ φ₀ = 0 →
      MZFProvable (mZfImp (toZFCodeA φ₀) (mZfAll x₀ (toZFCodeA φ₀)))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fDepthA (xs 1) = xs 0 → hasFreeA (xs 2) (xs 1) = 0 →
        MZFProvable (mZfImp (toZFCodeA (xs 1)) (mZfAll (xs 2) (toZFCodeA (xs 1))))) :=
      (paDef_imp (paDef_eq (paFun_fDepthA (paFun_proj 1)) (paFun_proj 0))
        (paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 2) (paFun_proj 1)) (paFun_const 0))
          (paDef_mzfProvable (paFun_mPair
            (paFun_mPair (paFun_toZFCodeA (paFun_proj 1))
              (paFun_mPair (paFun_mPair (paFun_proj 2) (paFun_toZFCodeA (paFun_proj 1)))
                (paFun_const 4)))
            (paFun_const 2)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun φ₀ ↦ forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun d₀ ih φ₀ x₀ hd₀ hfr ↦ ?_) (fDepthA φ) φ x rfl hf
  rcases fCasesA φ₀ with hz | h | h | h | h | h
  · rw [toZFCodeA_of_fTag_zero hz]
    exact mzf_bot_elim _
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, toZFCodeA_eq]
    exact mzf_b6a_eq hfr.1.symm hfr.2
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, toZFCodeA_mem]
    exact mzf_b6a_mem hfr.1.symm hfr.2
  · rw [h, toZFCodeA_pred]
    exact mzf_bot_elim _
  · have hd1 : fDepthA (fArg1A φ₀) < d₀ := by
      calc fDepthA (fArg1A φ₀)
        _ ≤ max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) := le_max_left _ _
        _ < max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) + 1 := lt_succ_self_pam _
        _ = fDepthA (fImpA (fArg1A φ₀) (fArg2A φ₀)) := (fDepthA_imp _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    have hd2 : fDepthA (fArg2A φ₀) < d₀ := by
      calc fDepthA (fArg2A φ₀)
        _ ≤ max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) := le_max_right _ _
        _ < max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) + 1 := lt_succ_self_pam _
        _ = fDepthA (fImpA (fArg1A φ₀) (fArg2A φ₀)) := (fDepthA_imp _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfr
    have h1 := ih _ hd1 _ x₀ rfl hfr.1
    have h2 := ih _ hd2 _ x₀ rfl hfr.2
    have hL : MZFProvable (mZfImp (mZfNot (toZFCodeA (fArg1A φ₀)))
        (mZfAll x₀ (mZfImp (toZFCodeA (fArg1A φ₀)) (toZFCodeA (fArg2A φ₀))))) :=
      mzf_tr (mzf_vacuous_neg h1) (mzf_gen_imp x₀ (mzf_not_imp _ _))
    have hR : MZFProvable (mZfImp (toZFCodeA (fArg2A φ₀))
        (mZfAll x₀ (mZfImp (toZFCodeA (fArg1A φ₀)) (toZFCodeA (fArg2A φ₀))))) :=
      mzf_tr h2 (mzf_gen_imp x₀ (mzf_k _ _))
    rw [h, toZFCodeA_imp]
    exact mzf_case_split hL hR
  · have hd2 : fDepthA (fArg2A φ₀) < d₀ := by
      calc fDepthA (fArg2A φ₀)
        _ < fDepthA (fArg2A φ₀) + 1 := lt_succ_self_pam _
        _ = fDepthA (fAllA (fArg1A φ₀) (fArg2A φ₀)) := (fDepthA_all _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    let body₀ := fArg2A φ₀
    let z₀ := fArg1A φ₀
    by_cases hzx : z₀ = x₀
    · let y := max (freshVarA body₀) (x₀ + 1)
      have hy_gt : x₀ < y := lt_of_lt_of_le (lt_succ_self_pam x₀) (le_max_right _ _)
      have hxy : x₀ ≠ y := ne_of_lt hy_gt
      have huy : usesVarA y body₀ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
      have hby : hasBoundA y body₀ = 0 := hasBoundA_eq_zero_of_usesVarA huy
      have hfry : hasFreeA y body₀ = 0 := hasFreeA_eq_zero_of_usesVarA huy
      let body₁ := substA x₀ y body₀
      have hd_b1 : fDepthA body₁ < d₀ := by rw [fDepthA_substA]; exact hd2
      have hfrx1 : hasFreeA x₀ body₁ = 0 := hasFreeA_substA_self hxy hby
      have ih_y := ih _ hd2 body₀ y rfl hfry
      have ih_x1 := ih _ hd_b1 body₁ x₀ rfl hfrx1
      have hb6b₁ : MZFProvable (mZfImp (mZfAll x₀ (toZFCodeA body₀))
          (mZfAll y (mZfAll x₀ (toZFCodeA body₀)))) :=
        mzf_tr (mzf_gen_imp x₀ ih_y)
          (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x₀, y, toZFCodeA body₀,
            rfl⟩))))))))
      have hb6b₂ : MZFProvable (mZfImp (mZfAll y (toZFCodeA body₁))
          (mZfAll x₀ (mZfAll y (toZFCodeA body₁)))) :=
        mzf_tr (mzf_gen_imp y ih_x1)
          (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, x₀, toZFCodeA body₁,
            rfl⟩))))))))
      have hleib_fwd :
        MZFProvable (mZfImp (mZfEq x₀ y) (mZfImp (toZFCodeA body₀) (toZFCodeA body₁))) := by
        have hl := mzf_leibniz (noCapA_self x₀ body₀) (noCapA_of_hasBound_zero hby)
        rwa [substA_self] at hl
      have hinst_fwd : MZFProvable (mZfImp (mZfAll x₀ (toZFCodeA body₀)) (toZFCodeA body₁)) :=
        mzf_tr (mzf_ex_of_leibniz_x hleib_fwd) (mzf_ex_all_elim ih_x1)
      have h_fwd :
        MZFProvable (mZfImp (mZfAll x₀ (toZFCodeA body₀)) (mZfAll y (toZFCodeA body₁))) :=
        mzf_tr hb6b₁ (mzf_gen_imp y hinst_fwd)
      have hleib_bwd :
        MZFProvable (mZfImp (mZfEq y x₀) (mZfImp (toZFCodeA body₁) (toZFCodeA body₀))) := by
        have hl := mzf_leibniz (noCapA_self y body₁) (noCapA_substA_fresh huy)
        have hsub : substA y x₀ body₁ = body₀ := by
          dsimp only [body₁]; rw [substA_cancel huy, substA_self]
        rwa [substA_self, hsub] at hl
      have hinst_bwd : MZFProvable (mZfImp (mZfAll y (toZFCodeA body₁)) (toZFCodeA body₀)) :=
        mzf_tr (mzf_ex_of_leibniz_x hleib_bwd) (mzf_ex_all_elim ih_y)
      have h_bwd :
        MZFProvable (mZfImp (mZfAll y (toZFCodeA body₁)) (mZfAll x₀ (toZFCodeA body₀))) :=
        mzf_tr hb6b₂ (mzf_gen_imp x₀ hinst_bwd)
      have hres := mzf_tr (mzf_tr h_fwd hb6b₂) (mzf_gen_imp x₀ h_bwd)
      rw [h, toZFCodeA_all]
      dsimp only [z₀, body₀] at hzx hres
      rwa [hzx]
    · rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff] at hfr
      have hfr2 : hasFreeA x₀ body₀ = 0 := by
        rcases hfr with hbad | ok
        · exact absurd (bEqA_ne_zero_mp hbad).symm hzx
        · exact ok
      have ih_b := ih _ hd2 body₀ x₀ rfl hfr2
      have hb6b : MZFProvable (mZfImp (mZfAll z₀ (mZfAll x₀ (toZFCodeA body₀)))
          (mZfAll x₀ (mZfAll z₀ (toZFCodeA body₀)))) :=
        mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z₀, x₀, toZFCodeA body₀,
          rfl⟩)))))))
      rw [h, toZFCodeA_all]
      exact mzf_tr (mzf_gen_imp z₀ ih_b) hb6b

theorem mzf_allE {x y φ : PAM M} (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    MZFProvable (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ))) := by
  let w := max (freshVarA φ) (max x y + 1)
  have hwx : x ≠ w :=
    ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
    (le_max_right _ _))
  have hwy : w ≠ y :=
    (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
    (le_max_right _ _))).symm
  have huw : usesVarA w φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hbw : hasBoundA w φ = 0 := hasBoundA_eq_zero_of_usesVarA huw
  have hfrw : hasFreeA w φ = 0 := hasFreeA_eq_zero_of_usesVarA huw
  have hfr_sub_x : hasFreeA x (substA x w φ) = 0 := hasFreeA_substA_self hwx hbw
  have hvac_x :
    MZFProvable (mZfImp (toZFCodeA (substA x w φ)) (mZfAll x (toZFCodeA (substA x w φ)))) :=
    mzf_vacuous x (substA x w φ) hfr_sub_x
  have hleib1 :
    MZFProvable (mZfImp (mZfEq x w) (mZfImp (toZFCodeA φ) (toZFCodeA (substA x w φ)))) := by
    have hl :=
      mzf_leibniz (noCapA_of_hasBound_zero (x := x) hbx) (noCapA_of_hasBound_zero (x := x) hbw)
    rwa [substA_self] at hl
  have h1 : MZFProvable (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x w φ))) :=
    mzf_tr (mzf_ex_of_leibniz_x hleib1) (mzf_ex_all_elim hvac_x)
  have h2 :
    MZFProvable (mZfImp (mZfEq w y) (mZfImp (toZFCodeA (substA x w φ)) (toZFCodeA
    (substA x y φ)))) := by
    have hl := mzf_leibniz (noCapA_self w (substA x w φ))
      (noCapA_of_hasBound_zero (x := w) (by rw [hasBoundA_substA]; exact hby))
    rwa [substA_self, substA_cancel huw] at hl
  have h12 :
    MZFProvable (mZfImp (mZfEq w y) (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ)))) :=
    mzf_tr h2 (mzf_mp (mzf_b1 (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x w φ))
      (toZFCodeA (substA x y φ))) h1)
  have hfr_all : hasFreeA w (fAllA x φ) = 0 := by
    rw [hasFreeA_all, bAndA_zero_iff]; exact Or.inr hfrw
  have hfr_xy : hasFreeA w (substA x y φ) = 0 := by
    rw [hasFreeA_substA_ne hwx.symm hwy]
    exact hfrw
  have hvac_goal : MZFProvable (mZfImp (toZFCodeA (fImpA (fAllA x φ) (substA x y φ)))
      (mZfAll w (toZFCodeA (fImpA (fAllA x φ) (substA x y φ))))) :=
    mzf_vacuous w _ (by rw [hasFreeA_imp, bOrA_zero_iff]; exact ⟨hfr_all, hfr_xy⟩)
  rw [toZFCodeA_imp, toZFCodeA_all] at hvac_goal
  have hswap : MZFProvable (mZfImp (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ)))
      (mZfAll w (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ))))) := hvac_goal
  have hcont : MZFProvable (mZfImp (mZfAll w (mZfImp (mZfEq w y)
        (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ)))))
      (mZfImp (mZfEx w (mZfEq w y)) (mZfEx w (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA
        (substA x y φ)))))) :=
    mzf_tr (mzf_tr (mzf_gen_imp w (mzf_contra_thm (mZfEq w y) _)) (mzf_b4 w _ _))
      (mzf_contra_thm _ _)
  have hb7 : MZFProvable (mZfEx w (mZfEq w y)) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, y,
      rfl⟩)))))))))
  exact mzf_mp (mzf_tr (mzf_mp hcont (mzf_gen w h12)) (mzf_ex_all_elim hswap)) hb7

end Quantifiers2

/-! ## 4. Context Compiler and `ndProvA_to_mzfProvable` -/

section Compiler

variable {M : Type} [PAStructure M] [PAModel M]

def ctxImpStep (L : PAM M → PAM M → PAM M → Prop) (Γ w res : PAM M) : Prop :=
  (Γ = 0 ∧ res = w) ∨
  (Γ ≠ 0 ∧ L (fListTailA Γ) (mZfImp (toZFCodeA (fListHeadA Γ)) w) res)

theorem ctxImpStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {Γ w res : PAM M}
    (hm : ∀ c' a' r', c' < Γ → L₁ c' a' r' → L₂ c' a' r')
    (h : ctxImpStep L₁ Γ w res) : ctxImpStep L₂ Γ w res := by
  rcases h with h0 | ⟨hΓ, hl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hΓ, hm _ _ _ (fListTailA_lt hΓ) hl⟩

theorem ctxImpStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {Γ w r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < Γ → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : ctxImpStep L₁ Γ w r₁) (h2 : ctxImpStep L₂ Γ w r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hΓ, rfl⟩ | ⟨hΓ, hl1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hΓ2, _⟩ <;> [rfl; exact absurd hΓ hΓ2]
  · rcases h2 with ⟨hΓ2, _⟩ | ⟨_, hl2⟩
    · exact absurd hΓ2 hΓ
    · exact hd _ _ _ _ (fListTailA_lt hΓ) hl1 hl2

noncomputable def ctxImpSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := ctxImpStep
  mono := ctxImpStep_mono
  det := ctxImpStep_det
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
          (paFun_mPair (paFun_mPair (paFun_toZFCodeA (paFun_fListHeadA hfc)) hfa) (paFun_const 2))
          hfr))
  step_ex Γ w ih := by
    by_cases hΓ : Γ = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := ctxImpStep) ctxImpStep_mono Γ w w (Or.inl ⟨hΓ, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ :=
        ih (fListTailA Γ) (fListTailA_lt hΓ) (mZfImp (toZFCodeA (fListHeadA Γ)) w)
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := ctxImpStep) ctxImpStep_mono ht1 hl1 Γ w r1
          (fListTailA_lt hΓ) (fun _ hl ↦ Or.inr ⟨hΓ, hl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

noncomputable def ctxImpA (Γ w : PAM M) : PAM M :=
  (ctxImpSpec M).eval Γ w

theorem paFun_ctxImpA {k : ℕ} {fΓ fw : (Fin k → PAM M) → PAM M}
    (hΓ : PAFunN k fΓ) (hw : PAFunN k fw) :
    PAFunN k (fun xs ↦ ctxImpA (fΓ xs) (fw xs)) :=
  (ctxImpSpec M).paFun_app hΓ hw

@[simp] theorem ctxImpA_zero (w : PAM M) : ctxImpA (0 : PAM M) w = w := by
  have h := (ctxImpSpec M).spec 0 w
  unfold ctxImpA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem ctxImpA_cons (ψ Γ w : PAM M) :
    ctxImpA (fConsA ψ Γ) w = ctxImpA Γ (mZfImp (toZFCodeA ψ) w) := by
  have h := (ctxImpSpec M).spec (fConsA ψ Γ) w
  unfold ctxImpA
  rcases h with ⟨h0, _⟩ | ⟨_, _, hr⟩
  · exact absurd h0 (fConsA_ne_zero ψ Γ)
  · rw [fListHeadA_cons, fListTailA_cons] at hr; exact hr.symm

theorem mzf_ctx_ax {Γ w : PAM M} (hw : MZFProvable w) : MZFProvable (ctxImpA Γ w) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ w₀ : PAM M,
    MZFProvable w₀ → MZFProvable (ctxImpA Γ₀ w₀)) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        MZFProvable (xs 1) → MZFProvable (ctxImpA (xs 0) (xs 1))) :=
      paDef_imp (paDef_mzfProvable (paFun_proj 1))
        (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih w₀ h ↦ ?_) Γ w hw
  by_cases h0 : Γ₀ = 0
  · subst h0; simpa
  · rw [fConsA_eta h0, ctxImpA_cons]
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ (mzf_mp (mzf_k _ _) h)

theorem mzf_ctx_map {Γ A B : PAM M} (hAB : MZFProvable (mZfImp A B))
    (hA : MZFProvable (ctxImpA Γ A)) : MZFProvable (ctxImpA Γ B) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ A₀ B₀ : PAM M,
      MZFProvable (mZfImp A₀ B₀) → MZFProvable (ctxImpA Γ₀ A₀) → MZFProvable (ctxImpA Γ₀ B₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        MZFProvable (mZfImp (xs 1) (xs 2)) →
        MZFProvable (ctxImpA (xs 0) (xs 1)) → MZFProvable (ctxImpA (xs 0) (xs 2))) :=
      paDef_imp (paDef_mzfProvable (paFun_mPair (paFun_mPair (paFun_proj 1) (paFun_proj 2))
        (paFun_const 2)))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 1)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun A₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih A₀ B₀ h₁ h₂ ↦ ?_) Γ A B hAB hA
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at h₂ ⊢; exact mzf_mp h₁ h₂
  · have hc := fConsA_eta h0
    rw [hc, ctxImpA_cons] at h₂ ⊢
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ _ (mzf_mp (mzf_prefix _ _ _) h₁) h₂

theorem mzf_ctx_mp {Γ A B : PAM M} (h1 : MZFProvable (ctxImpA Γ (mZfImp A B)))
    (h2 : MZFProvable (ctxImpA Γ A)) : MZFProvable (ctxImpA Γ B) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ A₀ B₀ : PAM M,
      MZFProvable (ctxImpA Γ₀ (mZfImp A₀ B₀)) →
      MZFProvable (ctxImpA Γ₀ A₀) → MZFProvable (ctxImpA Γ₀ B₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        MZFProvable (ctxImpA (xs 0) (mZfImp (xs 1) (xs 2))) →
        MZFProvable (ctxImpA (xs 0) (xs 1)) → MZFProvable (ctxImpA (xs 0) (xs 2))) :=
      paDef_imp
        (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0)
          (paFun_mPair (paFun_mPair (paFun_proj 1) (paFun_proj 2)) (paFun_const 2))))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 1)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun A₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih A₀ B₀ ha hb ↦ ?_) Γ A B h1 h2
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at ha hb ⊢; exact mzf_mp ha hb
  · have hc := fConsA_eta h0
    rw [hc, ctxImpA_cons] at ha hb ⊢
    have hs := mzf_ctx_map (mzf_s (toZFCodeA (fListHeadA Γ₀)) A₀ B₀) ha
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ _ hs hb

theorem mzf_ctx_hyp {φ Γ : PAM M} (h : ctxMemA φ Γ) : MZFProvable (ctxImpA Γ (toZFCodeA φ)) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ φ₀ : PAM M,
    ctxMemA φ₀ Γ₀ → MZFProvable (ctxImpA Γ₀ (toZFCodeA φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        ctxMemA (xs 1) (xs 0) → MZFProvable (ctxImpA (xs 0) (toZFCodeA (xs 1)))) :=
      paDef_imp (paDef_ctxMemA (paFun_proj 1) (paFun_proj 0))
        (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_toZFCodeA (paFun_proj 1))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun φ₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih φ₀ hm ↦ ?_) Γ φ h
  by_cases h0 : Γ₀ = 0
  · subst h0; exact False.elim ((ctxMemA_zero_iff φ₀).mp hm)
  · have hc := fConsA_eta h0
    rw [hc, ctxMemA_cons_iff] at hm
    rw [hc, ctxImpA_cons]
    rcases hm with rfl | htail
    · exact mzf_ctx_ax (mzf_id _)
    · exact mzf_ctx_map (mzf_k _ _) (ih (fListTailA Γ₀) (fListTailA_lt h0) φ₀ htail)

theorem mzf_ctx_weaken {Γ Δ w : PAM M} (hsub : CtxSubsetA Γ Δ)
    (h : MZFProvable (ctxImpA Γ w)) : MZFProvable (ctxImpA Δ w) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ Δ₀ w₀ : PAM M,
      CtxSubsetA Γ₀ Δ₀ → MZFProvable (ctxImpA Γ₀ w₀) → MZFProvable (ctxImpA Δ₀ w₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CtxSubsetA (xs 0) (xs 1) →
        MZFProvable (ctxImpA (xs 0) (xs 2)) → MZFProvable (ctxImpA (xs 1) (xs 2))) :=
      paDef_imp (paDef_ctxSubsetA (paFun_proj 0) (paFun_proj 1))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 1) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun Δ₀ ↦ forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih Δ₀ w₀ hss hd ↦ ?_) Γ Δ w hsub h
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at hd; exact mzf_ctx_ax hd
  · have hc := fConsA_eta h0
    rw [hc, ctxImpA_cons] at hd
    have hhd0 : ctxMemA (fListHeadA Γ₀) (fConsA (fListHeadA Γ₀) (fListTailA Γ₀)) :=
      ctxMemA_head (fListHeadA Γ₀) (fListTailA Γ₀)
    have hhd : ctxMemA (fListHeadA Γ₀) Δ₀ := hss _ (by rw [← hc] at hhd0; exact hhd0)
    have htl : CtxSubsetA (fListTailA Γ₀) Δ₀ :=
      fun ψ hψ ↦ hss ψ (by rw [hc]; exact ctxMemA_tail hψ)
    exact mzf_ctx_mp (ih (fListTailA Γ₀) (fListTailA_lt h0) Δ₀ _ htl hd) (mzf_ctx_hyp hhd)

theorem mzf_ctx_allI {x Γ w : PAM M} (hfr : CtxFreshA x Γ)
    (h : MZFProvable (ctxImpA Γ w)) : MZFProvable (ctxImpA Γ (mZfAll x w)) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ x₀ w₀ : PAM M,
      CtxFreshA x₀ Γ₀ → MZFProvable (ctxImpA Γ₀ w₀) → MZFProvable (ctxImpA Γ₀ (mZfAll x₀ w₀))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CtxFreshA (xs 1) (xs 0) → MZFProvable (ctxImpA (xs 0) (xs 2)) →
        MZFProvable (ctxImpA (xs 0) (mZfAll (xs 1) (xs 2)))) :=
      paDef_imp (paDef_ctxFreshA (paFun_proj 1) (paFun_proj 0))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0)
            (paFun_mPair (paFun_mPair (paFun_proj 1) (paFun_proj 2)) (paFun_const 4)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih x₀ w₀ hfr₀ hd ↦ ?_) Γ x w hfr h
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at hd ⊢; exact mzf_gen x₀ hd
  · have hc := fConsA_eta h0
    rw [hc, ctxFreshA_cons_iff] at hfr₀
    rw [hc, ctxImpA_cons] at hd ⊢
    have hall := ih (fListTailA Γ₀) (fListTailA_lt h0) x₀ _ hfr₀.2 hd
    have hb4 := mzf_ctx_mp (mzf_ctx_ax (mzf_b4 x₀ (toZFCodeA (fListHeadA Γ₀)) w₀)) hall
    have hvac := mzf_vacuous x₀ (fListHeadA Γ₀) hfr₀.1
    exact mzf_ctx_map (mzf_mp (mzf_b1 (toZFCodeA (fListHeadA Γ₀))
      (mZfAll x₀ (toZFCodeA (fListHeadA Γ₀))) (mZfAll x₀ w₀)) hvac) hb4

/-- **Internal `NDToZF` compiler**: every `NDProvA ZFAxA Γ φ` compiles to `MZFProvable (ctxImpA Γ
(toZFCodeA φ))`. -/
theorem ndProvA_to_mzfProvable {Γ φ : PAM M} (hd : NDProvA ZFAxA Γ φ) :
    MZFProvable (ctxImpA Γ (toZFCodeA φ)) := by
  refine ndProvA_strong_ind paDef_zfAxA
    (P := fun Γ₀ φ₀ ↦ MZFProvable (ctxImpA Γ₀ (toZFCodeA φ₀)))
    (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_toZFCodeA (paFun_proj 1))))
    (fun Γ₀ φ₀ hs ↦ ?_) hd
  rcases hs with h1 | h2 | ⟨Γ', hsub, hl⟩ | ⟨ψ, χ, rfl, hl⟩ | ⟨ψ, h1, h2⟩ | ⟨ψ, rfl⟩ |
      ⟨ψ, rfl⟩ | ⟨x, ψ, rfl, hfr, hl⟩ | ⟨x, y, ψ, rfl, hbx, hby, hl⟩ | ⟨x, ψ, χ, rfl⟩ |
      ⟨x, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ |
      ⟨x, y, p, xs, idx, _, _, rfl⟩
  · exact mzf_ctx_ax (mzf_toZFCodeA_zfAxA h1)
  · exact mzf_ctx_hyp h2
  · exact mzf_ctx_weaken hsub hl
  · rw [toZFCodeA_imp, ← ctxImpA_cons]; exact hl
  · rw [toZFCodeA_imp] at h1; exact mzf_ctx_mp h1 h2
  · rw [toZFCodeA_imp, toZFCodeA_bot]; exact mzf_ctx_ax (mzf_bot_elim _)
  · simp only [fNegA, toZFCodeA_imp, toZFCodeA_bot]; exact mzf_ctx_ax (mzf_dne_bot _)
  · rw [toZFCodeA_all]; exact mzf_ctx_allI hfr hl
  · exact mzf_ctx_map (mzf_allE hbx hby) (by rw [toZFCodeA_all] at hl; exact hl)
  · simp only [toZFCodeA_imp, toZFCodeA_all]; exact mzf_ctx_ax (mzf_b4 x _ _)
  · rw [toZFCodeA_eq]; exact mzf_ctx_ax (mzf_eqRefl x)
  · simp only [toZFCodeA_imp, toZFCodeA_eq]; exact mzf_ctx_ax (mzf_eqTrans x y z)
  · simp only [toZFCodeA_imp, toZFCodeA_eq, toZFCodeA_mem]; exact mzf_ctx_ax (mzf_eqMemL x y z)
  · simp only [toZFCodeA_imp, toZFCodeA_eq, toZFCodeA_mem]; exact mzf_ctx_ax (mzf_eqMemR x y z)
  · simp only [toZFCodeA_imp, toZFCodeA_eq, toZFCodeA_pred]
    exact mzf_ctx_ax (mzf_mp (mzf_k _ _) (mzf_bot_elim _))

/-- Internal refutation `NDProvA ZFAxA 0 (fBotA M)` implies `MZFInconsistent M`. -/
theorem ndProvA_bot_to_mzfInconsistent (h : NDProvA ZFAxA (0 : PAM M) (fBotA M)) :
    MZFInconsistent M := by
  have h1 := ndProvA_to_mzfProvable h
  rw [ctxImpA_zero, toZFCodeA_bot] at h1
  exact mzfInconsistent_iff_mzfProvable.mpr (mzf_mp (mzf_bot_elim (mZfMem 0 0)) h1)

end Compiler

end ConjectureMachines.Semantics.PA.Zf173
