/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Renew

/-!
# The renewals reached from the first frame, inside a model of PA

With a cursor `u` that forces a stop, let `N` be the top of the tower over `u`.  A renewal with
counter `e`, cursor `l` and register `D = d`, `l + e ≤ N`, halts or leads to the next renewal
with a cursor below `N - (l + e)`; the sum `d + l` stays at most `e - 3`, so the forced command
of a renewal never takes its biased branch.  By induction on `N - e` the run from the first frame
halts.
-/

@[expose] public section

noncomputable section
namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N)

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M


/-! ## Small values of the pairing -/

theorem CA_0_1 : CA (0 : PAM M) 1 = 2 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_CA]
  ring

theorem CA_1_0 : CA (1 : PAM M) 0 = 1 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_CA]
  ring

theorem CA_2_0 : CA (2 : PAM M) 0 = 3 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_CA]
  ring

theorem CA_1_1 : CA (1 : PAM M) 1 = 4 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_CA]
  ring

theorem UA_1 : UA (1 : PAM M) = (1, 0) := by
  have h := UA_CA (1 : PAM M) 0
  rwa [CA_1_0] at h

theorem UA_2 : UA (2 : PAM M) = (0, 1) := by
  have h := UA_CA (0 : PAM M) 1
  rwa [CA_0_1] at h

theorem UA_3 : UA (3 : PAM M) = (2, 0) := by
  have h := UA_CA (2 : PAM M) 0
  rwa [CA_2_0] at h

theorem UA_4 : UA (4 : PAM M) = (1, 1) := by
  have h := UA_CA (1 : PAM M) 1
  rwa [CA_1_1] at h

theorem triA_three : triA (3 : PAM M) = 6 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_triA]
  ring

/-! ## Bounds for the forced command -/

theorem Sf_succ (y : PAM M) : Sf y + 1 ≤ Sf (y + 1) :=
  ⟨y + 1, by rw [Sf_eq, Sf_eq, triA_succ]⟩

theorem snd_le_of_le_S {z e : PAM M} (h : z ≤ Sf e) : (UA z).2 ≤ e := by
  refine not_lt.mp (fun hlt => ?_)
  have h1 : e + 1 ≤ (UA z).2 := succ_le_of_lt_pam hlt
  have h2 : Sf (e + 1) ≤ z := by
    have := CA_mono (zero_le_pam (UA z).1) h1
    rwa [CA_UA] at this
  exact absurd (le_trans (Sf_succ e) (le_trans h2 h)) (not_le.mpr (lt_succ_self_pam _))

theorem three_ne_zero_pam : (3 : PAM M) ≠ 0 := by
  have := add_one_ne_zero (2 : PAM M)
  rwa [show (2 + 1 : PAM M) = 3 by ring] at this

theorem three_not_le_one : ¬ (3 : PAM M) ≤ 1 := by
  rintro ⟨c, hc⟩
  have h1 : (2 + c) + 1 = (0 : PAM M) + 1 := by
    calc (2 + c) + 1 = 3 + c := by ring
      _ = 1 := hc
      _ = 0 + 1 := by ring
  exact two_ne_zero_pam (add_eq_zero_iff_pam.mp ((add_right_inj_pam 1).mp h1)).1

/-- Kept by the renewals reached from the first frame: counter `e`, cursor `l`, register
`D = d`. -/
def RInv (e l d : PAM M) : Prop :=
  (e = 2 ∧ l = 0 ∧ d = 0) ∨ (e = 3 ∧ l = 0 ∧ d ≤ 1) ∨ (e = 4 ∧ l = 0 ∧ d = 0) ∨
    (5 ≤ e ∧ d + l + 3 ≤ e)

theorem paDef_RInv {k : ℕ} {fe fl fd : (Fin k → PAM M) → PAM M} (he : PAFunN k fe)
    (hl : PAFunN k fl) (hd : PAFunN k fd) :
    PADefN k (fun xs => RInv (fe xs) (fl xs) (fd xs)) :=
  paDefN_congr (fun _ => Iff.rfl)
    (paDef_or
      (paDef_and (paDef_eq he (paFun_const 2))
        (paDef_and (paDef_eq hl (paFun_const 0)) (paDef_eq hd (paFun_const 0))))
      (paDef_or
        (paDef_and (paDef_eq he (paFun_const 3))
          (paDef_and (paDef_eq hl (paFun_const 0)) (paDef_le hd (paFun_const 1))))
        (paDef_or
          (paDef_and (paDef_eq he (paFun_const 4))
            (paDef_and (paDef_eq hl (paFun_const 0)) (paDef_eq hd (paFun_const 0))))
          (paDef_and (paDef_le (paFun_const 5) he)
            (paDef_le (paFun_add (paFun_add hd hl) (paFun_const 3)) he)))))

/-- Without the biased branch the forced command leaves a projection of its cursor. -/
theorem axNext_renew_l (t d r a : PAM M) (hnb : a ≠ d ∨ a = 0) :
    (axNext t 0 d 0 r a).l = (UA (UA r).2).2 ∨
      (axNext t 0 d 0 r a).l = (UA (UA (UA r).2).2).2 := by
  unfold axNext
  split_ifs with c1 c2
  · right
    have ha0 : a = 0 := by
      rcases hnb with h | h
      · exact absurd (c1.trans (zero_add _)) h
      · exact h
    change (UA (CA 0 a + (UA (UA r).2).2)).2 = _
    rw [ha0, CA_zero_zero, zero_add]
  · exact .inr rfl
  · exact .inl rfl

/-- Without the biased branch the forced command leaves a potential below its cursor. -/
theorem axNext_pot0 (t d r a : PAM M) (hnb : a ≠ d ∨ a = 0) :
    (axNext t 0 d 0 r a).d + (axNext t 0 d 0 r a).l ≤ r := by
  have hf := fields_le r
  have hr2 : (UA (UA r).2).2 ≤ r := le_trans (snd_le _) (snd_le r)
  unfold axNext
  split_ifs with c1 c2
  · have ha0 : a = 0 := by
      rcases hnb with h | h
      · exact absurd (c1.trans (zero_add _)) h
      · exact h
    change (UA r).1 + (UA (UA r).2).1 + (UA (CA 0 a + (UA (UA r).2).2)).1 +
      (UA (CA 0 a + (UA (UA r).2).2)).2 ≤ r
    rw [ha0, CA_zero_zero, zero_add, add_assoc]
    exact le_trans (add_le_add_pam le_rfl (fst_add_snd_le _)) hf
  · change (UA (UA (UA r).2).2).1 + (UA (UA (UA r).2).2).2 ≤ r
    exact le_trans (fst_add_snd_le _) hr2
  · change (0 : PAM M) + (UA (UA r).2).2 ≤ r
    rw [zero_add]
    exact hr2

/-- The forced command of a renewal with tag `a + 2` and no bias. -/
theorem renew_core (t d e l a : PAM M) (htag : e + (UA (l + e)).1 = a + 2)
    (hnb : a ≠ d ∨ a = 0) :
    ∃ s₁ : SA M, R1 (18, RepA ⟨t, e, d, 0, l⟩) (18, RepA s₁) ∧
      (∃ n₁, Hd e (n₁ + 1 + 1) s₁.w) ∧
      (s₁.l = (UA (UA (UA (l + e)).2).2).2 ∨
        s₁.l = (UA (UA (UA (UA (l + e)).2).2).2).2) ∧
      a < s₁.h ∧ s₁.d + s₁.l ≤ (UA (l + e)).2 := by
  have step := (round_zero ⟨t, e, d, 0, l⟩ rfl).2.2 a htag
  refine ⟨_, step, ?_, axNext_renew_l _ d _ _ hnb, axNext_h_gt _ _ _ _ _ _,
    axNext_pot0 _ d _ _ hnb⟩
  rcases axNext_hd (Hd.base e) 0 d (UA (l + e)).2 a with h2 | h3
  · exact ⟨0, by rwa [show (0 + 2 : PAM M) = 0 + 1 + 1 by ring] at h2⟩
  · exact ⟨1, by rwa [show (0 + 2 + 1 : PAM M) = 1 + 1 + 1 by ring] at h3⟩

/-- The forced command of a renewal, with what it leaves for the next renewal. -/
theorem renew_step (t d e l : PAM M) (hr : RInv e l d) :
    ∃ (s₁ : SA M) (a : PAM M), R1 (18, RepA ⟨t, e, d, 0, l⟩) (18, RepA s₁) ∧
      (∃ n₁, Hd e (n₁ + 1 + 1) s₁.w) ∧
      (s₁.l = (UA (UA (UA (l + e)).2).2).2 ∨
        s₁.l = (UA (UA (UA (UA (l + e)).2).2).2).2) ∧
      a + 2 = e + (UA (l + e)).1 ∧ a < s₁.h ∧
      (∀ l' d', l' ≤ s₁.l → d' + l' ≤ s₁.d + s₁.l → RInv (e + 1) l' d') := by
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h5, hpot⟩
  · -- e = 2
    have htag : (2 : PAM M) + (UA (0 + 2)).1 = 0 + 2 := by
      rw [zero_add, UA_2]
      exact add_zero 2
    obtain ⟨s₁, step, hHd, hl, hah, hpotS⟩ := renew_core t 0 2 0 0 htag (.inr rfl)
    have hl0 : s₁.l = 0 := by
      rcases hl with h | h <;> rw [h] <;> simp only [zero_add, UA_2, UA_1, UA_zero]
    have hd1 : s₁.d ≤ 1 := by
      have h := hpotS
      rw [hl0, add_zero, zero_add, UA_2] at h
      exact h
    refine ⟨s₁, 0, step, hHd, hl, htag.symm, hah, ?_⟩
    intro l' d' hl' hp
    rw [hl0] at hl' hp
    have hl'0 : l' = 0 := le_zero_iff_pam.mp hl'
    subst hl'0
    rw [add_zero, add_zero] at hp
    exact .inr (.inl ⟨by ring, rfl, le_trans hp hd1⟩)
  · -- e = 3
    have htag : (3 : PAM M) + (UA (0 + 3)).1 = 3 + 2 := by
      rw [zero_add, UA_3]
    have h3d : (3 : PAM M) ≠ d := fun e3 => three_not_le_one (e3 ▸ hd1)
    obtain ⟨s₁, step, hHd, hl, hah, hpotS⟩ := renew_core t d 3 0 3 htag (.inl h3d)
    have hz : s₁.d + s₁.l = 0 := by
      have h := hpotS
      rw [zero_add, UA_3] at h
      exact le_zero_iff_pam.mp h
    refine ⟨s₁, 3, step, hHd, hl, htag.symm, hah, ?_⟩
    intro l' d' _ hp
    rw [hz] at hp
    obtain ⟨hd0, hl0⟩ := add_eq_zero_iff_pam.mp (le_zero_iff_pam.mp hp)
    subst hd0 hl0
    exact .inr (.inr (.inl ⟨by ring, rfl, rfl⟩))
  · -- e = 4
    have htag : (4 : PAM M) + (UA (0 + 4)).1 = 3 + 2 := by
      rw [zero_add, UA_4]
      change (4 : PAM M) + 1 = 3 + 2
      ring
    obtain ⟨s₁, step, hHd, hl, hah, hpotS⟩ :=
      renew_core t 0 4 0 3 htag (.inl three_ne_zero_pam)
    have hle1 : s₁.d + s₁.l ≤ 1 := by
      have h := hpotS
      rw [zero_add, UA_4] at h
      exact h
    refine ⟨s₁, 3, step, hHd, hl, htag.symm, hah, ?_⟩
    intro l' d' _ hp
    exact .inr (.inr (.inr ⟨⟨0, by ring⟩,
      le_trans (add_le_add_pam (le_trans hp hle1) le_rfl) ⟨1, by ring⟩⟩))
  · -- 5 ≤ e
    obtain ⟨c, hc⟩ := h5
    obtain ⟨k, hk⟩ := hpot
    subst hc
    have htag : (5 + c) + (UA (l + (5 + c))).1 = (3 + c + (UA (l + (5 + c))).1) + 2 := by ring
    have hd3 : d + 1 + (l + k) = 3 + c :=
      (add_right_inj_pam 2).mp ((show d + 1 + (l + k) + 2 = d + l + 3 + k by ring).trans
        (hk.trans (show (5 : PAM M) + c = 3 + c + 2 by ring)))
    have hdlt : d < 3 + c := lt_of_lt_of_le (lt_succ_self_pam d) ⟨l + k, hd3⟩
    obtain ⟨s₁, step, hHd, hl, hah, hpotS⟩ := renew_core t d (5 + c) l _ htag
      (.inl (ne_of_gt (lt_of_lt_of_le hdlt (le_add_right_pam _ _))))
    have hl2 : l ≤ 2 + c := ⟨d + k, (add_right_inj_pam 3).mp
      ((show l + (d + k) + 3 = d + l + 3 + k by ring).trans
        (hk.trans (show (5 : PAM M) + c = 2 + c + 3 by ring)))⟩
    have hz : l + (5 + c) ≤ Sf (3 + c) :=
      le_trans (add_le_add_pam hl2 le_rfl)
        ⟨2 + 2 * c + triA c, by rw [Sf_eq, triA_add, triA_three]; ring⟩
    have hsnd : (UA (l + (5 + c))).2 ≤ 3 + c := snd_le_of_le_S hz
    refine ⟨s₁, _, step, hHd, hl, htag.symm, hah, ?_⟩
    intro l' d' _ hp
    exact .inr (.inr (.inr ⟨⟨c + 1, by ring⟩,
      le_trans (add_le_add_pam (le_trans hp (le_trans hpotS hsnd)) le_rfl) ⟨0, by ring⟩⟩))

section
variable (u : PAM M)

/-- After the forced command of a renewal with `z + j = N`. -/
theorem after_renew (hu : 2 ≤ u) (hF : FatalA u) {e a : PAM M} {s₁ : SA M} {n₁ z j : PAM M}
    (hW : Hd e (n₁ + 1 + 1) s₁.w) (hz : z + j = Tw u (3 * u + 8 + 1 + 1 + 1 + 1))
    (hl : s₁.l = (UA (UA (UA z).2).2).2 ∨ s₁.l = (UA (UA (UA (UA z).2).2).2).2)
    (ha : a + 2 = e + (UA z).1) (hah : a < s₁.h) :
    Nx e s₁.t s₁.h s₁.d s₁.w s₁.l j := by
  have hlS : s₁.l ≤ (UA (UA (UA z).2).2).2 := by
    rcases hl with h | h
    · exact le_of_eq h
    · rw [h]
      exact snd_le _
  by_cases hp1 : j ≤ Tw u (3 * u + 8 + 1 + 1 + 1)
  · obtain ⟨c₁, hc₁⟩ := hp1
    have hz1 := tw_cursor u hz hc₁
    have hr1 : (UA z).2 = c₁ := by rw [hz1, UA_CA]
    have hgt : 1 + j < s₁.h := by
      have h1 : (UA z).1 = 3 + j := by rw [hz1, UA_CA]
      rw [h1] at ha
      have h2 : a = e + (1 + j) := (add_right_inj_pam 2).mp (ha.trans (by ring))
      exact lt_of_le_of_lt ⟨e, by rw [h2]; ring⟩ hah
    have hc1' : c₁ + j = Tw u (3 * u + 8 + 1 + 1 + 1) := by rw [add_comm]; exact hc₁
    by_cases hp2 : j ≤ Tw u (3 * u + 8 + 1 + 1)
    · obtain ⟨c₂, hc₂⟩ := hp2
      have hz2 := tw_cursor u hc1' hc₂
      have hr2 : (UA (UA z).2).2 = c₂ := by rw [hr1, hz2, UA_CA]
      have hc2' : c₂ + j = Tw u (3 * u + 8 + 1 + 1) := by rw [add_comm]; exact hc₂
      by_cases hp3 : j ≤ Tw u (3 * u + 8 + 1)
      · obtain ⟨c₃, hc₃⟩ := hp3
        have hz3 := tw_cursor u hc2' hc₃
        have hS : (UA (UA (UA z).2).2).2 = c₃ := by rw [hr2, hz3, UA_CA]
        have hc3' : c₃ + j = Tw u (3 * u + 8 + 1) := by rw [add_comm]; exact hc₃
        rcases hl with h | h
        · have key := triple_loop u hu hF e (3 * u + 8 + 1) (n₁ + 1) s₁.w s₁.t s₁.h s₁.d c₃ j
            hW hc3' ⟨n₁ + 1, by ring⟩ ⟨u + 3, .inl (by ring)⟩
            hgt
          have hl3 : s₁.l = c₃ := h.trans hS
          rw [hl3]
          exact key
        · by_cases hp4 : j ≤ Tw u (3 * u + 8)
          · obtain ⟨c₄, hc₄⟩ := hp4
            have hz4 := tw_cursor u hc3' hc₄
            have hc4' : c₄ + j = Tw u (3 * u + 8) := by rw [add_comm]; exact hc₄
            have hl4 : s₁.l = c₄ := by rw [h, hS, hz4, UA_CA]
            have key := triple_loop u hu hF e (3 * u + 8) (n₁ + 1) s₁.w s₁.t s₁.h s₁.d c₄ j
              hW hc4' ⟨n₁, by ring⟩ ⟨u + 2, .inr (by ring)⟩
              hgt
            rw [hl4]
            exact key
          · refine fin_bound u hu hW ?_ (not_le.mp hp4)
            rw [h, hS, ← hc3']
            exact le_trans (snd_le c₃) (le_add_right_pam c₃ j)
      · refine fin_bound u hu hW ?_ (not_le.mp hp3)
        rw [← hc2', ← hr2]
        exact le_trans hlS (le_trans (snd_le _) (le_add_right_pam _ j))
    · refine fin_bound u hu hW ?_ (not_le.mp hp2)
      rw [← hc1', ← hr1]
      exact le_trans hlS (le_trans (snd_le _) (le_trans (snd_le _) (le_add_right_pam _ j)))
  · refine fin_bound u hu hW ?_ (not_le.mp hp1)
    rw [← hz]
    exact le_trans hlS (le_trans (snd_le _) (le_trans (snd_le _)
      (le_trans (snd_le _) (le_add_right_pam z j))))

/-- A renewal within the target, with the invariant, halts. -/
theorem renewals (hu : 2 ≤ u) (hF : FatalA u) :
    ∀ k t d e l : PAM M, RInv e l d → l + e ≤ Tw u (3 * u + 8 + 1 + 1 + 1 + 1) →
      Tw u (3 * u + 8 + 1 + 1 + 1 + 1) ≤ e + k → Hlt (18, mk8 0 0 t l 0 d e 0) := by
  have hdef : PADef1 (fun k : PAM M => ∀ t d e l : PAM M, RInv e l d →
      l + e ≤ Tw u (3 * u + 8 + 1 + 1 + 1 + 1) → Tw u (3 * u + 8 + 1 + 1 + 1 + 1) ≤ e + k →
      Hlt (18, mk8 0 0 t l 0 d e 0)) := by
    refine paDef1_all4 (Q := fun k t d e l => RInv e l d →
      l + e ≤ Tw u (3 * u + 8 + 1 + 1 + 1 + 1) → Tw u (3 * u + 8 + 1 + 1 + 1 + 1) ≤ e + k →
      Hlt (18, mk8 0 0 t l 0 d e 0)) ?_
    have p := fun (i : Fin 5) => paFun_proj (M := M) i
    exact paDef_imp (paDef_RInv (p 3) (p 4) (p 2))
      (paDef_imp (paDef_le (paFun_add (p 4) (p 3)) (paFun_const _))
        (paDef_imp (paDef_le (paFun_const _) (paFun_add (p 3) (p 0)))
          (paDef_Hlt 18
            (f := fun r (xs : Fin 5 → PAM M) => mk8 0 0 (xs 1) (xs 4) 0 (xs 2) (xs 3) 0 r)
            (paFun_mk8 (paFun_const 0) (paFun_const 0) (p 1) (p 4) (paFun_const 0) (p 2) (p 3)
              (paFun_const 0)))))
  refine strong_ind1 hdef ?_
  intro k ih t d e l hr hz hk
  obtain ⟨j, hj⟩ := hz
  obtain ⟨s₁, a, step, ⟨n₁, hW⟩, hl, ha, hah, hpost⟩ := renew_step t d e l hr
  rcases after_renew u hu hF hW hj hl ha hah with hH | ⟨t', d', l', hR, hlt, hle, hP⟩
  · exact Hlt.of_R1 step hH
  · obtain ⟨c, hc⟩ := succ_le_of_lt_pam hlt
    rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
    · exfalso
      have h1 : e + 1 ≤ Tw u (3 * u + 8 + 1 + 1 + 1 + 1) := by
        rw [← hj, ← hc]
        exact ⟨l + l' + c, by ring⟩
      rw [add_zero] at hk
      exact absurd (le_trans h1 hk) (not_le.mpr (lt_succ_self_pam _))
    · have hN' : l' + (e + 1) ≤ Tw u (3 * u + 8 + 1 + 1 + 1 + 1) := by
        rw [← hj, ← hc]
        exact ⟨l + c, by ring⟩
      have hk' : Tw u (3 * u + 8 + 1 + 1 + 1 + 1) ≤ e + 1 + k' := le_trans hk ⟨0, by ring⟩
      have key := ih k' (lt_succ_self_pam k') t' d' (e + 1) l' (hpost l' d' hle hP) hN' hk'
      exact Hlt.of_R1 step (Hlt.of_R hR key)

end

/-- If the predicate of the machine holds of `1`, the run from the first frame halts. -/
theorem machine_complete (h1 : MakesA (1 : PAM M)) : Hlt (18, RepA (bootA (M := M))) := by
  obtain ⟨u, hu, hF⟩ := fatal_of_makes h1
  refine renewals u hu hF (Tw u (3 * u + 8 + 1 + 1 + 1 + 1)) 0 0 2 0 (.inl ⟨rfl, rfl, rfl⟩) ?_
    ⟨2, add_comm _ _⟩
  rw [zero_add]
  exact two_le_Tw u hu _

/-- In a model of PA: if `1` belongs to every definable predicate closed under the rules of the
calculus of the machine, the machine halts. -/
theorem mHalts_of_rules (N : Type) [PAStructure N] [PAModel N]
    (h : ∀ P : PAM N → Prop, RawRules P → P 1) : mHalts N Machines.zf157 :=
  hlt_boot_iff.mpr (machine_complete (h _ makesRules))

end ConjectureMachines.Zf157.Arith
