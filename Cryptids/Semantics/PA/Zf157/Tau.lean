/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Fold

/-!
# Translation of the codes of the 157-state machine into the calculus `C_NEQ + G_B2`

The machine writes its formulas with the two components of every node exchanged, uses the
constant `2` as falsum, and uses a number both as a bound index and as the formula with that
code.  `tau` reads such a code as a code of `C_NEQ + G_B2`:

* an implication is translated componentwise (and turned back into the order of the library);
* the index `i` becomes the variable `vr i`, the code of `tau i → ⊥`, so that a number used as
  an index and as a formula stays one number;
* a membership atom with different indices stays an atom, one with equal indices becomes a
  closed formula;
* a comparison atom becomes the hypothesis of the old extensionality scheme;
* `1` and `3` become the closed formulas `∀0 ⊥` and `∀0 0`.

All values are pure (no comparison atoms, no `1`, no `3`) and `tau` is injective.
-/

@[expose] public section

noncomputable section

namespace ConjectureMachines.Semantics.PA.Zf157

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M
local notation "cI" => cIA (PAM M)
local notation "cQ" => cQA (PAM M)
local notation "cM" => cMA (PAM M)
local notation "cE" => cEA (PAM M)
local notation "cF" => cFA (PAM M)

/-- The recipe of `tau`. -/
def tauRecipe : Recipe M where
  base _ c := if c = 0 then 0 else if c = 1 then cQ 0 cF else if c = 2 then cF else cQ 0 0
  node _ t u v ru rv :=
    if t = 0 then cI rv ru
    else if t = 1 then cQ (cI ru cF) rv
    else if t = 2 then
      (if u = v then cQ 2 (cM 1 (cI ru cF)) else cM (cI ru cF) (cI rv cF))
    else cI (cQ 1 (cI (cM 1 (cI ru cF)) (cM 1 (cI rv cF))))
      (cI (cQ 1 (cI (cM (cI ru cF) 1) (cM (cI rv cF) 1))) cF)
  dbase _ hg :=
    paFun_ite (paDef_eq hg (paFun_const 0)) (paFun_const 0)
      (paFun_ite (paDef_eq hg (paFun_const 1)) (paFun_cQA (paFun_const 0) (paFun_cFA _))
        (paFun_ite (paDef_eq hg (paFun_const 2)) (paFun_cFA _)
          (paFun_cQA (paFun_const 0) (paFun_const 0))))
  dnode _ ht hu hv hru hrv :=
    paFun_ite (paDef_eq ht (paFun_const 0)) (paFun_cIA hrv hru)
      (paFun_ite (paDef_eq ht (paFun_const 1)) (paFun_cQA (paFun_cIA hru (paFun_cFA _)) hrv)
        (paFun_ite (paDef_eq ht (paFun_const 2))
          (paFun_ite (paDef_eq hu hv)
            (paFun_cQA (paFun_const 2) (paFun_cMA (paFun_const 1) (paFun_cIA hru (paFun_cFA _))))
            (paFun_cMA (paFun_cIA hru (paFun_cFA _)) (paFun_cIA hrv (paFun_cFA _))))
          (paFun_cIA
            (paFun_cQA (paFun_const 1)
              (paFun_cIA (paFun_cMA (paFun_const 1) (paFun_cIA hru (paFun_cFA _)))
                (paFun_cMA (paFun_const 1) (paFun_cIA hrv (paFun_cFA _)))))
            (paFun_cIA
              (paFun_cQA (paFun_const 1)
                (paFun_cIA (paFun_cMA (paFun_cIA hru (paFun_cFA _)) (paFun_const 1))
                  (paFun_cMA (paFun_cIA hrv (paFun_cFA _)) (paFun_const 1))))
              (paFun_cFA _)))))

/-- The translation. -/
def tau (c : PAM M) : PAM M := (tauRecipe (M := M)).eval 0 c

/-- The variable of the index `i`: the code of `tau i → ⊥`. -/
def vr (i : PAM M) : PAM M := cI (tau i) cF

theorem paFun_tau {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => tau (f xs)) :=
  (tauRecipe (M := M)).defEval (paFun_const 0) hf

theorem paFun_vr {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => vr (f xs)) :=
  paFun_cIA (paFun_tau hf) (paFun_cFA _)

/-! ## Equations -/

theorem tau_small {c : PAM M} (h : c < 4) :
    tau c = if c = 0 then 0 else if c = 1 then cQ 0 cF else if c = 2 then cF else cQ 0 0 :=
  (tauRecipe (M := M)).small 0 h

theorem tau_zero : tau (0 : PAM M) = 0 := by
  rw [tau_small lt4_0, ite_eq_left rfl]

theorem tau_one : tau (1 : PAM M) = cQ 0 cF := by
  rw [tau_small lt4_1, ite_eq_right ne01.symm, ite_eq_left rfl]

theorem tau_two : tau (2 : PAM M) = cF := by
  rw [tau_small lt4_2, ite_eq_right ne02.symm, ite_eq_right ne12.symm, ite_eq_left rfl]

theorem tau_three : tau (3 : PAM M) = cQ 0 0 := by
  rw [tau_small lt4_3, ite_eq_right ne03.symm, ite_eq_right ne13.symm, ite_eq_right ne23.symm]

theorem tau_cI (u v : PAM M) : tau (cI u v) = cI (tau v) (tau u) := by
  unfold tau
  rw [(tauRecipe (M := M)).imp]
  exact ite_eq_left rfl

theorem tau_cQ (x a : PAM M) : tau (cQ x a) = cQ (vr a) (tau x) := by
  unfold tau
  rw [(tauRecipe (M := M)).box]
  exact (ite_eq_right ne01.symm).trans (ite_eq_left rfl)

theorem tau_cM {u v : PAM M} (h : u ≠ v) : tau (cM u v) = cM (vr u) (vr v) := by
  unfold tau
  rw [(tauRecipe (M := M)).mem]
  exact (ite_eq_right ne02.symm).trans ((ite_eq_right ne12.symm).trans ((ite_eq_left rfl).trans
      (ite_eq_right h)))

theorem tau_cM_diag (u : PAM M) : tau (cM u u) = cQ 2 (cM 1 (vr u)) := by
  unfold tau
  rw [(tauRecipe (M := M)).mem]
  exact (ite_eq_right ne02.symm).trans ((ite_eq_right ne12.symm).trans ((ite_eq_left rfl).trans
      (ite_eq_left rfl)))

/-- The value at a comparison atom: the hypothesis of the old extensionality scheme. -/
def eqHyp (d h : PAM M) : PAM M :=
  cI (cQ 1 (cI (cM 1 d) (cM 1 h))) (cI (cQ 1 (cI (cM d 1) (cM h 1))) cF)

theorem tau_cE (u v : PAM M) : tau (cE u v) = eqHyp (vr u) (vr v) := by
  unfold tau
  rw [(tauRecipe (M := M)).eqn]
  exact (ite_eq_right ne03.symm).trans ((ite_eq_right ne13.symm).trans (ite_eq_right ne23.symm))

/-! ## Purity -/

theorem pure_eqHyp (d h : PAM M) : cPureMemA (eqHyp d h) = 1 := by
  unfold eqHyp
  simp only [cPureMemA_cIA, cPureMemA_cQA, cPureMemA_cMA, cPureMemA_cFA, and_self]

theorem pure_tau (c : PAM M) : cPureMemA (tau c) = 1 := by
  have hd : PADef1 (fun c : PAM M => cPureMemA (tau c) = 1) :=
    paDef_eq (paFun_cPureMemA (paFun_tau (paFun_proj 0))) (paFun_const 1)
  refine code_ind hd ?_ ?_ ?_ ?_ ?_ c
  · intro c hc
    rcases small_cases hc with rfl | rfl | rfl | rfl
    · rw [tau_zero]; exact cPureMemA_zero
    · rw [tau_one, cPureMemA_cQA]; exact cPureMemA_cFA
    · rw [tau_two]; exact cPureMemA_cFA
    · rw [tau_three, cPureMemA_cQA]; exact cPureMemA_zero
  · intro a b ha hb
    rw [tau_cI]
    exact (cPureMemA_cIA _ _).mpr ⟨hb, ha⟩
  · intro x a hx _
    rw [tau_cQ, cPureMemA_cQA]
    exact hx
  · intro a b _ _
    by_cases h : a = b
    · subst h
      rw [tau_cM_diag, cPureMemA_cQA]
      exact cPureMemA_cMA _ _
    · rw [tau_cM h]
      exact cPureMemA_cMA _ _
  · intro a b _ _
    rw [tau_cE]
    exact pure_eqHyp _ _

/-! ## Variables -/

theorem four_le_vr (i : PAM M) : 4 ≤ vr i := four_le_cI _ _

theorem vr_ne_of_lt4 (i : PAM M) {n : PAM M} (hn : n < 4) : vr i ≠ n :=
  fun e => absurd (e ▸ four_le_vr i) (not_le.mpr hn)

theorem vr_ne_zero (i : PAM M) : vr i ≠ 0 := vr_ne_of_lt4 i lt4_0
theorem vr_ne_one (i : PAM M) : vr i ≠ 1 := vr_ne_of_lt4 i lt4_1
theorem vr_ne_two (i : PAM M) : vr i ≠ 2 := vr_ne_of_lt4 i lt4_2

/-- The variable of `a` does not occur in the translation of `a`. -/
theorem vr_fresh (a : PAM M) : cUsesVarA (vr a) (tau a) = 0 :=
  cUsesVarA_of_le (left_le_cIP (tau a) cF)

theorem tau_of_vr {a b : PAM M} (h : vr a = vr b) : tau a = tau b := by
  have h1 := (dec_cI (tau a) cF).2.2.1
  have h2 := (dec_cI (tau b) cF).2.2.1
  unfold vr at h
  rw [h] at h1
  exact h1.symm.trans h2

/-! ## Injectivity -/

/-- The kind of a value of `tau`, read off its outermost layers. -/
def kind (z : PAM M) : ℕ :=
  if z < 4 then 0
  else if tagOf z = 2 then 1
  else if tagOf z = 1 then (if sndOf z = 0 then 2 else if sndOf z = 2 then 3 else 4)
  else if tagOf (fstOf z) = 1 ∧ sndOf (fstOf z) = 1 then 5 else 6

theorem cF_eq_two : (cF : PAM M) = 2 := cFA_pam_eqR

theorem tau_lt4_iff {c : PAM M} (hc : c < 4) : tau c < 4 ↔ c = 0 ∨ c = 2 := by
  rcases small_cases hc with rfl | rfl | rfl | rfl
  · rw [tau_zero]; exact ⟨fun _ => .inl rfl, fun _ => lt4_0⟩
  · rw [tau_one]
    exact ⟨fun h => absurd (four_le_cQ _ _) (not_le.mpr h),
      fun h => h.elim (fun e => absurd e ne01.symm) (fun e => absurd e ne12)⟩
  · rw [tau_two, cF_eq_two]; exact ⟨fun _ => .inr rfl, fun _ => lt4_2⟩
  · rw [tau_three]
    exact ⟨fun h => absurd (four_le_cQ _ _) (not_le.mpr h),
      fun h => h.elim (fun e => absurd e ne03.symm) (fun e => absurd e ne23.symm)⟩

theorem kind_small {z : PAM M} (h : z < 4) : kind z = 0 := ite_eq_left h

theorem kind_cM (a b : PAM M) : kind (cM a b) = 1 := by
  unfold kind
  rw [ite_eq_right (not_lt.mpr (four_le_cM a b)), ite_eq_left (dec_cM a b).2.1]

theorem kind_cQ (x a : PAM M) :
    kind (cQ x a) = if x = 0 then 2 else if x = 2 then 3 else 4 := by
  unfold kind
  rw [ite_eq_right (not_lt.mpr (four_le_cQ x a)), (dec_cQ x a).2.1, ite_eq_right ne12, ite_eq_left
      rfl,
    (dec_cQ x a).2.2.2]

theorem kind_cI (a b : PAM M) :
    kind (cI a b) = if tagOf a = 1 ∧ sndOf a = 1 then 5 else 6 := by
  unfold kind
  rw [ite_eq_right (not_lt.mpr (four_le_cI a b)), (dec_cI a b).2.1, ite_eq_right ne02, ite_eq_right
      ne01,
    (dec_cI a b).2.2.1]

/-- No value of `tau` is a quantification over the variable `1`. -/
theorem tau_not_q1 (c : PAM M) : ¬ (tagOf (tau c) = 1 ∧ sndOf (tau c) = 1) := by
  rintro ⟨ht, hs⟩
  by_cases hc : c < 4
  · rcases small_cases hc with rfl | rfl | rfl | rfl
    · rw [tau_zero, tagOf_small lt4_0] at ht
      exact ne01 ht
    · rw [tau_one, (dec_cQ _ _).2.2.2] at hs
      exact ne01 hs
    · rw [tau_two, cF_eq_two, tagOf_small lt4_2] at ht
      exact ne01 ht
    · rw [tau_three, (dec_cQ _ _).2.2.2] at hs
      exact ne01 hs
  · rcases code_shape (le_of_not_gt hc) with ⟨a, b, rfl⟩ | ⟨x, a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rw [tau_cI, (dec_cI _ _).2.1] at ht
      exact ne01 ht
    · rw [tau_cQ, (dec_cQ _ _).2.2.2] at hs
      exact vr_ne_one _ hs
    · by_cases hd : a = b
      · subst hd
        rw [tau_cM_diag, (dec_cQ _ _).2.2.2] at hs
        exact ne12 hs.symm
      · rw [tau_cM hd, (dec_cM _ _).2.1] at ht
        exact ne12 ht.symm
    · rw [tau_cE, eqHyp, (dec_cI _ _).2.1] at ht
      exact ne01 ht

/-- The classes of codes and the kinds of their translations. -/
theorem tau_class (c : PAM M) :
    ((c = 0 ∨ c = 2) ∧ tau c = c ∧ kind (tau c) = 0) ∨
    ((c = 1 ∧ tau c = cQ 0 cF ∨ c = 3 ∧ tau c = cQ 0 0) ∧ kind (tau c) = 2) ∨
    (∃ u v, c = cI u v ∧ kind (tau c) = 6) ∨
    (∃ x a, c = cQ x a ∧ kind (tau c) = 4) ∨
    (∃ u v, u ≠ v ∧ c = cM u v ∧ kind (tau c) = 1) ∨
    (∃ u, c = cM u u ∧ kind (tau c) = 3) ∨
    (∃ u v, c = cE u v ∧ kind (tau c) = 5) := by
  by_cases hc : c < 4
  · rcases small_cases hc with rfl | rfl | rfl | rfl
    · exact .inl ⟨.inl rfl, tau_zero, by rw [tau_zero]; exact kind_small lt4_0⟩
    · refine .inr (.inl ⟨.inl ⟨rfl, tau_one⟩, ?_⟩)
      rw [tau_one, kind_cQ, ite_eq_left rfl]
    · exact .inl ⟨.inr rfl, tau_two.trans cF_eq_two,
        by rw [tau_two, cF_eq_two]; exact kind_small lt4_2⟩
    · refine .inr (.inl ⟨.inr ⟨rfl, tau_three⟩, ?_⟩)
      rw [tau_three, kind_cQ, ite_eq_left rfl]
  · rcases code_shape (le_of_not_gt hc) with ⟨a, b, rfl⟩ | ⟨x, a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · refine .inr (.inr (.inl ⟨a, b, rfl, ?_⟩))
      rw [tau_cI, kind_cI, ite_eq_right (tau_not_q1 b)]
    · refine .inr (.inr (.inr (.inl ⟨x, a, rfl, ?_⟩)))
      rw [tau_cQ, kind_cQ, ite_eq_right (vr_ne_zero a), ite_eq_right (vr_ne_two a)]
    · by_cases hd : a = b
      · subst hd
        refine .inr (.inr (.inr (.inr (.inr (.inl ⟨a, rfl, ?_⟩)))))
        rw [tau_cM_diag, kind_cQ, ite_eq_right ne02.symm, ite_eq_left rfl]
      · refine .inr (.inr (.inr (.inr (.inl ⟨a, b, hd, rfl, ?_⟩))))
        rw [tau_cM hd, kind_cM]
    · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨a, b, rfl, ?_⟩)))))
      rw [tau_cE, eqHyp, kind_cI, ite_eq_left ⟨(dec_cQ _ _).2.1, (dec_cQ _ _).2.2.2⟩]

theorem eqHyp_inj {d h d' h' : PAM M} (e : eqHyp d h = eqHyp d' h') : d = d' ∧ h = h' := by
  unfold eqHyp at e
  have e1 := (cQ_inj (cI_inj e).1).2
  have e2 := cI_inj e1
  exact ⟨(cM_inj e2.1).2, (cM_inj e2.2).2⟩

theorem tau_inj : Function.Injective (tau (M := M)) := by
  have hd : PADef1 (fun x : PAM M => ∀ y : PAM M, tau x = tau y → x = y) :=
    ConjectureMachines.Zf157.Arith.paDef1_all (paDef_imp (paDef_eq (paFun_tau (paFun_proj 0))
        (paFun_tau (paFun_proj 1)))
      (paDef_eq (paFun_proj 0) (paFun_proj 1)))
  intro a b
  suffices ∀ x y : PAM M, tau x = tau y → x = y from this a b
  refine strong_ind1 hd ?_
  intro x ih y e
  rcases tau_class x with ⟨hx, tx, kx⟩ | ⟨hx, kx⟩ | ⟨u, v, rfl, kx⟩ | ⟨p, a, rfl, kx⟩ |
      ⟨u, v, huv, rfl, kx⟩ | ⟨u, rfl, kx⟩ | ⟨u, v, rfl, kx⟩ <;>
    rcases tau_class y with ⟨hy, ty, ky⟩ | ⟨hy, ky⟩ | ⟨u', v', rfl, ky⟩ | ⟨p', a', rfl, ky⟩ |
      ⟨u', v', huv', rfl, ky⟩ | ⟨u', rfl, ky⟩ | ⟨u', v', rfl, ky⟩ <;>
    first
      | (exfalso; rw [e] at kx; exact absurd (kx.symm.trans ky) (by decide))
      | skip
  · exact tx.symm.trans (e.trans ty)
  · rcases hx with ⟨rfl, tx⟩ | ⟨rfl, tx⟩ <;> rcases hy with ⟨rfl, ty⟩ | ⟨rfl, ty⟩
    · rfl
    · rw [tx, ty] at e
      exact absurd ((cQ_inj e).2.trans (zero_add (0 : PAM M)).symm |>.trans (zero_add 0))
        (by rw [cF_eq_two]; exact ne02.symm)
    · rw [tx, ty] at e
      exact absurd (cQ_inj e).2.symm (by rw [cF_eq_two]; exact ne02.symm)
    · rfl
  · rw [tau_cI, tau_cI] at e
    obtain ⟨e1, e2⟩ := cI_inj e
    rw [ih v (lt_cI_right u v) v' e1, ih u (lt_cI_left u v) u' e2]
  · rw [tau_cQ, tau_cQ] at e
    obtain ⟨e1, e2⟩ := cQ_inj e
    rw [ih a (lt_cQ_body p a) a' (tau_of_vr e1), ih p (lt_cQ_var p a) p' e2]
  · rw [tau_cM huv, tau_cM huv'] at e
    obtain ⟨e1, e2⟩ := cM_inj e
    rw [ih u (lt_cM_left u v) u' (tau_of_vr e1), ih v (lt_cM_right u v) v' (tau_of_vr e2)]
  · rw [tau_cM_diag, tau_cM_diag] at e
    have e1 := (cM_inj (cQ_inj e).2).2
    rw [ih u (lt_cM_left u u) u' (tau_of_vr e1)]
  · rw [tau_cE, tau_cE] at e
    obtain ⟨e1, e2⟩ := eqHyp_inj e
    rw [ih u (lt_cE_left u v) u' (tau_of_vr e1), ih v (lt_cE_right u v) v' (tau_of_vr e2)]

theorem vr_inj {a b : PAM M} (h : vr a = vr b) : a = b := tau_inj (tau_of_vr h)

theorem vr_ne {a b : PAM M} (h : a ≠ b) : vr a ≠ vr b := fun e => h (vr_inj e)

end ConjectureMachines.Semantics.PA.Zf157
