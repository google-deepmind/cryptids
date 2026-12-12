/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Tower

/-!
# From a hidden marker to its renewal, inside a model of PA

A run from a stack with a hidden marker halts or reaches the renewal of that marker; every round
on the way costs one application of `S` to the cursor and does not increase the sum of the
register `D` and the cursor.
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


/-! ## The cursor and the potential after one round -/

theorem fst_add_snd_le (z : PAM M) : (UA z).1 + (UA z).2 ≤ z := by
  have h := CA_UA z
  rw [CA_eq] at h
  exact le_trans (triA_ge _) ⟨(UA z).2, h⟩

theorem Sf_le_tri (a c : PAM M) : Sf a ≤ triA (a + 2 + c) := by
  rw [Sf_eq, show a + 2 + c = a + (2 + c) by ring, triA_add]
  exact ⟨a * (1 + c) + triA (2 + c), by ring⟩

theorem mpNext_l_le (t h d w r : PAM M) : Sf (mpNext t h d w r).l ≤ CA 1 r := by
  have key : Sf (UA r).2 ≤ CA 1 r :=
    le_trans (Sf_mono (snd_le r)) (CA_mono (zero_le_pam 1) le_rfl)
  unfold mpNext
  split_ifs <;> exact key

theorem mpNext_pot (t h d w r : PAM M) :
    (mpNext t h d w r).d + (mpNext t h d w r).l ≤ d + CA 1 r := by
  unfold mpNext
  split_ifs
  · change (0 : PAM M) + (UA r).2 ≤ d + CA 1 r
    rw [zero_add]
    exact le_trans (snd_le r) (le_trans (le_CA_right 1 r) ⟨d, add_comm _ _⟩)
  · change d + (UA r).1 + (UA r).2 ≤ d + CA 1 r
    rw [add_assoc]
    exact add_le_add_pam le_rfl (le_trans (fst_add_snd_le r) (le_CA_right 1 r))

theorem axNext_l_le (t h d w r a : PAM M) : Sf (axNext t h d w r a).l ≤ CA (a + 2) r := by
  have hs : (UA (UA r).2).2 ≤ r := le_trans (snd_le _) (snd_le r)
  unfold axNext
  split_ifs
  · exact le_trans (Sf_mono (carry_le a _)) (Sf_add_le hs)
  · exact le_trans (Sf_mono (le_trans (snd_le _) hs)) (CA_mono (zero_le_pam _) le_rfl)
  · exact le_trans (Sf_mono hs) (CA_mono (zero_le_pam _) le_rfl)

/-- The two fields and the residual of the axiom command are below its cursor. -/
theorem fields_le (r : PAM M) : (UA r).1 + (UA (UA r).2).1 + (UA (UA r).2).2 ≤ r := by
  have h1 := fst_add_snd_le r
  have h2 := fst_add_snd_le (UA r).2
  rw [add_assoc]
  exact le_trans (add_le_add_pam le_rfl h2) h1

theorem axNext_pot (t h d w r a : PAM M) :
    (axNext t h d w r a).d + (axNext t h d w r a).l ≤ CA (a + 2) r := by
  have hf := fields_le r
  have hr2 : (UA (UA r).2).2 ≤ r := le_trans (snd_le _) (snd_le r)
  have hrC : r ≤ CA (a + 2) r := le_CA_right _ _
  unfold axNext
  split_ifs
  · change (UA r).1 + (UA (UA r).2).1 + (UA (CA 0 a + (UA (UA r).2).2)).1 +
      (UA (CA 0 a + (UA (UA r).2).2)).2 ≤ CA (a + 2) r
    have h3 := fst_add_snd_le (CA 0 a + (UA (UA r).2).2)
    rw [add_assoc]
    refine le_trans (add_le_add_pam le_rfl h3) ?_
    rw [show (UA r).1 + (UA (UA r).2).1 + (CA 0 a + (UA (UA r).2).2) =
      CA 0 a + ((UA r).1 + (UA (UA r).2).1 + (UA (UA r).2).2) by ring, CA_eq (a + 2) r]
    exact add_le_add_pam (Sf_le_tri a r) hf
  · change (UA (UA (UA r).2).2).1 + (UA (UA (UA r).2).2).2 ≤ CA (a + 2) r
    exact le_trans (fst_add_snd_le _) (le_trans hr2 hrC)
  · change (0 : PAM M) + (UA (UA r).2).2 ≤ CA (a + 2) r
    rw [zero_add]
    exact le_trans hr2 hrC

/-- The axiom command pushes two or three entries above `t`. -/
theorem axNext_hd {e n t w : PAM M} (hW : Hd e n (CA t w)) (h d r a : PAM M) :
    Hd e (n + 2) (axNext t h d w r a).w ∨ Hd e (n + 2 + 1) (axNext t h d w r a).w := by
  have h2 : Hd e (n + 1 + 1) (axStack t h d w r a) := (hW.push _).push _
  have e2 : n + 1 + 1 = n + 2 := by ring
  rw [e2] at h2
  unfold axNext
  split_ifs
  · exact .inl h2
  · exact .inl h2
  · exact .inr (h2.push _)

theorem SnLe.drop : ∀ m k x y : PAM M, SnLe (k + m) x y → SnLe k x y := by
  refine ind1 (P := fun m => ∀ k x y : PAM M, SnLe (k + m) x y → SnLe k x y) ?_ ?_ ?_
  · exact paDef1_all3 (Q := fun m k x y => SnLe (k + m) x y → SnLe k x y)
      (paDef_imp
        (paDef_SnLe (paFun_add (paFun_proj 1) (paFun_proj 0)) (paFun_proj 2) (paFun_proj 3))
        (paDef_SnLe (paFun_proj 1) (paFun_proj 2) (paFun_proj 3)))
  · intro k x y h
    rwa [add_zero] at h
  · intro m ih k x y h
    rw [← add_assoc] at h
    exact ih k x y h.pred

/-! ## The statement -/

/-- The run reaches the renewal of the marker `e + 1` with a cursor bounded through a chain and
without increasing the potential. -/
def Expo (e n t h d W l : PAM M) : Prop :=
  ∃ t' d' l', R (18, mk8 W 0 t l 0 d h 0) (18, mk8 0 0 t' l' 0 d' (e + 1) 0) ∧
    SnLe (n + 1) l' l ∧ d' + l' ≤ d + l

def ExpS (e n t h d W l : PAM M) : Prop := Hlt (18, mk8 W 0 t l 0 d h 0) ∨ Expo e n t h d W l

theorem paDef_Expo {k : ℕ} {fe fn ft fh fd fW fl : (Fin k → PAM M) → PAM M}
    (he : PAFunN k fe) (hn : PAFunN k fn) (ht : PAFunN k ft) (hh : PAFunN k fh)
    (hd : PAFunN k fd) (hW : PAFunN k fW) (hl : PAFunN k fl) :
    PADefN k (fun xs => Expo (fe xs) (fn xs) (ft xs) (fh xs) (fd xs) (fW xs) (fl xs)) := by
  have w3 : ∀ {f : (Fin k → PAM M) → PAM M}, PAFunN k f →
      PAFunN (k + 3) (fun us => f (Fin.init (Fin.init (Fin.init us)))) :=
    fun hf => paFun_weaken (paFun_weaken (paFun_weaken hf))
  exact paDef_ex' (Q := fun xs t' => ∃ d' l',
      R (18, mk8 (fW xs) 0 (ft xs) (fl xs) 0 (fd xs) (fh xs) 0)
        (18, mk8 0 0 t' l' 0 d' (fe xs + 1) 0) ∧ SnLe (fn xs + 1) l' (fl xs) ∧
        d' + l' ≤ fd xs + fl xs)
    (paDef_ex' (Q := fun (zs : Fin (k + 1) → PAM M) d' => ∃ l',
        R (18, mk8 (fW (Fin.init zs)) 0 (ft (Fin.init zs)) (fl (Fin.init zs)) 0
            (fd (Fin.init zs)) (fh (Fin.init zs)) 0)
          (18, mk8 0 0 (zs (Fin.last k)) l' 0 d' (fe (Fin.init zs) + 1) 0) ∧
        SnLe (fn (Fin.init zs) + 1) l' (fl (Fin.init zs)) ∧
        d' + l' ≤ fd (Fin.init zs) + fl (Fin.init zs))
      (paDef_ex' (Q := fun (ys : Fin (k + 2) → PAM M) l' =>
          R (18, mk8 (fW (Fin.init (Fin.init ys))) 0 (ft (Fin.init (Fin.init ys)))
              (fl (Fin.init (Fin.init ys))) 0 (fd (Fin.init (Fin.init ys)))
              (fh (Fin.init (Fin.init ys))) 0)
            (18, mk8 0 0 (Fin.init ys (Fin.last k)) l' 0 (ys (Fin.last (k + 1)))
              (fe (Fin.init (Fin.init ys)) + 1) 0) ∧
          SnLe (fn (Fin.init (Fin.init ys)) + 1) l' (fl (Fin.init (Fin.init ys))) ∧
          ys (Fin.last (k + 1)) + l' ≤
            fd (Fin.init (Fin.init ys)) + fl (Fin.init (Fin.init ys)))
        (paDef_and
          (paDef_R 18 18
            (f := fun r (us : Fin (k + 3) → PAM M) =>
              mk8 (fW (Fin.init (Fin.init (Fin.init us)))) 0
                (ft (Fin.init (Fin.init (Fin.init us))))
                (fl (Fin.init (Fin.init (Fin.init us)))) 0
                (fd (Fin.init (Fin.init (Fin.init us))))
                (fh (Fin.init (Fin.init (Fin.init us)))) 0 r)
            (g := fun r (us : Fin (k + 3) → PAM M) =>
              mk8 0 0 (Fin.init (Fin.init us) (Fin.last k)) (us (Fin.last (k + 2))) 0
                (Fin.init us (Fin.last (k + 1)))
                (fe (Fin.init (Fin.init (Fin.init us))) + 1) 0 r)
            (paFun_mk8 (w3 hW) (paFun_const 0) (w3 ht) (w3 hl) (paFun_const 0) (w3 hd) (w3 hh)
              (paFun_const 0))
            (paFun_mk8 (paFun_const 0) (paFun_const 0)
              (paFun_weaken (paFun_weaken (paFun_proj (Fin.last k))))
              (paFun_proj (Fin.last (k + 2))) (paFun_const 0)
              (paFun_weaken (paFun_proj (Fin.last (k + 1))))
              (paFun_add (w3 he) (paFun_const 1)) (paFun_const 0)))
          (paDef_and
            (paDef_SnLe (paFun_add (w3 hn) (paFun_const 1)) (paFun_proj (Fin.last (k + 2)))
              (w3 hl))
            (paDef_le
              (paFun_add (paFun_weaken (paFun_proj (Fin.last (k + 1))))
                (paFun_proj (Fin.last (k + 2))))
              (paFun_add (w3 hd) (w3 hl)))))))

theorem paDef_ExpS {k : ℕ} {fe fn ft fh fd fW fl : (Fin k → PAM M) → PAM M}
    (he : PAFunN k fe) (hn : PAFunN k fn) (ht : PAFunN k ft) (hh : PAFunN k fh)
    (hd : PAFunN k fd) (hW : PAFunN k fW) (hl : PAFunN k fl) :
    PADefN k (fun xs => ExpS (fe xs) (fn xs) (ft xs) (fh xs) (fd xs) (fW xs) (fl xs)) :=
  paDef_or
    (paDef_Hlt 18
      (f := fun r (xs : Fin k → PAM M) => mk8 (fW xs) 0 (ft xs) (fl xs) 0 (fd xs) (fh xs) 0 r)
      (paFun_mk8 hW (paFun_const 0) ht hl (paFun_const 0) hd hh (paFun_const 0)))
    (paDef_Expo he hn ht hh hd hW hl)

/-- One round to a state from which the claim is known, at a smaller cursor. -/
theorem ExpS.step {e l D d : PAM M} {s : ℕ × (Reg → PAM M)} {s₁ : SA M}
    (h1 : R1 s (18, RepA s₁)) (hc : Sf s₁.l ≤ l) (hp : s₁.d + s₁.l ≤ d + l)
    (hx : ExpS e D s₁.t s₁.h s₁.d s₁.w s₁.l) :
    Hlt s ∨ ∃ t' d' l', R s (18, mk8 0 0 t' l' 0 d' (e + 1) 0) ∧ SnLe (D + 1 + 1) l' l ∧
      d' + l' ≤ d + l := by
  rcases hx with hH | ⟨t', d', l', hR, hS, hP⟩
  · exact .inl (Hlt.of_R1 h1 hH)
  · exact .inr ⟨t', d', l', h1.reach.trans hR, hS.succ hc, le_trans hP hp⟩

/-! ## Cursor zero -/

theorem expose0 (e : PAM M) : ∀ n W t h d : PAM M, Hd e n W →
    Hlt (18, mk8 W 0 t 0 0 d h 0) ∨
      ∃ t', R (18, mk8 W 0 t 0 0 d h 0) (18, mk8 0 0 t' 0 0 d (e + 1) 0) := by
  have hdef : PADef1 (fun n : PAM M => ∀ W t h d : PAM M, Hd e n W →
      Hlt (18, mk8 W 0 t 0 0 d h 0) ∨
        ∃ t', R (18, mk8 W 0 t 0 0 d h 0) (18, mk8 0 0 t' 0 0 d (e + 1) 0)) := by
    refine paDef1_all4 (Q := fun n W t h d => Hd e n W →
      Hlt (18, mk8 W 0 t 0 0 d h 0) ∨
        ∃ t', R (18, mk8 W 0 t 0 0 d h 0) (18, mk8 0 0 t' 0 0 d (e + 1) 0)) ?_
    have p := fun (i : Fin 5) => paFun_proj (M := M) i
    refine paDef_imp (paDef_Hd (paFun_const e) (p 0) (p 1)) (paDef_or ?_ ?_)
    · exact paDef_Hlt 18
        (f := fun r (xs : Fin 5 → PAM M) => mk8 (xs 1) 0 (xs 2) 0 0 (xs 4) (xs 3) 0 r)
        (paFun_mk8 (p 1) (paFun_const 0) (p 2) (paFun_const 0) (paFun_const 0) (p 4) (p 3)
          (paFun_const 0))
    · exact paDef_ex' (Q := fun (xs : Fin 5 → PAM M) t' =>
          R (18, mk8 (xs 1) 0 (xs 2) 0 0 (xs 4) (xs 3) 0) (18, mk8 0 0 t' 0 0 (xs 4) (e + 1) 0))
        (paDef_R 18 18
          (f := fun r (us : Fin 6 → PAM M) =>
            mk8 (Fin.init us 1) 0 (Fin.init us 2) 0 0 (Fin.init us 4) (Fin.init us 3) 0 r)
          (g := fun r (us : Fin 6 → PAM M) =>
            mk8 0 0 (us (Fin.last 5)) 0 0 (Fin.init us 4) (e + 1) 0 r)
          (paFun_mk8 (paFun_weaken (p 1)) (paFun_const 0) (paFun_weaken (p 2)) (paFun_const 0)
            (paFun_const 0) (paFun_weaken (p 4)) (paFun_weaken (p 3)) (paFun_const 0))
          (paFun_mk8 (paFun_const 0) (paFun_const 0) (paFun_proj (Fin.last 5)) (paFun_const 0)
            (paFun_const 0) (paFun_weaken (p 4)) (paFun_const (e + 1)) (paFun_const 0)))
  refine ind1 hdef ?_ ?_
  · intro W t h d hW
    have hW0 := hW.ne_zero
    have s := cmd_sh t h d W 0 hW0
    rw [CA_zero_zero] at s
    rcases hW.pop with ⟨_, rfl⟩ | ⟨m, hm, _⟩
    · rw [UA_CA] at s
      rcases s with hH | hR
      · exact .inl hH
      · exact .inr ⟨h, hR⟩
    · exact absurd hm.symm (add_one_ne_zero m)
  · intro n ih W t h d hW
    have hW0 := hW.ne_zero
    have s := cmd_sh t h d W 0 hW0
    rw [CA_zero_zero] at s
    rcases hW.pop with ⟨hn, _⟩ | ⟨m, hm, hW'⟩
    · exact absurd hn (add_one_ne_zero n)
    · have e1 : n = m := (add_right_inj_pam 1).mp hm
      subst e1
      rcases ih (UA W).2 h (UA W).1 d hW' with hH | ⟨t', hR⟩
      · exact .inl (s.hlt hH)
      · rcases s with hH | hR0
        · exact .inl hH
        · exact .inr ⟨t', hR0.trans hR⟩

/-! ## The general case -/

theorem expose (e : PAM M) : ∀ l n W t h d : PAM M, Hd e n W → ExpS e n t h d W l := by
  have hdef : PADef1 (fun l : PAM M => ∀ n W t h d : PAM M, Hd e n W → ExpS e n t h d W l) := by
    refine paDef1_all5 (Q := fun l n W t h d => Hd e n W → ExpS e n t h d W l) ?_
    have p := fun (i : Fin 6) => paFun_proj (M := M) i
    exact paDef_imp (paDef_Hd (paFun_const e) (p 1) (p 2))
      (paDef_ExpS (paFun_const e) (p 1) (p 3) (p 4) (p 5) (p 2) (p 0))
  refine strong_ind1 hdef ?_
  intro l ih n W t h d hW
  have hW0 := hW.ne_zero
  rcases eq_zero_or_exists_succ l with rfl | ⟨l₀, hl₀⟩
  · rcases expose0 e n W t h d hW with hH | ⟨t', hR⟩
    · exact .inl hH
    · exact .inr ⟨t', d, 0, hR, SnLe.zeros _, le_rfl⟩
  · have hl : l ≠ 0 := by rw [hl₀]; exact add_one_ne_zero l₀
    have hpk : CA (UA l).1 (UA l).2 = l := CA_UA l
    have hr := round_pos ⟨t, h, d, W, l⟩ hW0
    -- the state after a pop
    have popcase : ∀ (t₁ d₁ r : PAM M), Sf r ≤ l → d₁ + r ≤ d + l →
        R1 (18, RepA ⟨t, h, d, W, l⟩) (18, RepA ⟨t₁, (UA W).1, d₁, (UA W).2, r⟩) →
        ExpS e n t h d W l := by
      intro t₁ d₁ r hc hp h1
      rcases hW.pop with ⟨hn, hWe⟩ | ⟨m, hm, hW'⟩
      · subst hn
        rw [hWe, UA_CA] at h1
        rw [hWe]
        exact .inr ⟨t₁, d₁, r, h1.reach, (SnLe.zero le_rfl).succ hc, hp⟩
      · subst hm
        exact ExpS.step (s₁ := ⟨t₁, (UA W).1, d₁, (UA W).2, r⟩) h1 hc hp
          (ih r (lt_of_Sf_le hc hl) m (UA W).2 t₁ (UA W).1 d₁ hW')
    -- the state after pushes
    have pushcase : ∀ (s₁ : SA M) (m : PAM M), Sf s₁.l ≤ l → s₁.d + s₁.l ≤ d + l →
        Hd e (n + m) s₁.w → R1 (18, RepA ⟨t, h, d, W, l⟩) (18, RepA s₁) →
        ExpS e n t h d W l := by
      intro s₁ m hc hp hW₁ h1
      rcases ExpS.step h1 hc hp
        (ih s₁.l (lt_of_Sf_le hc hl) (n + m) s₁.w s₁.t s₁.h s₁.d hW₁)
        with hH | ⟨t', d', l', hR, hS, hP⟩
      · exact .inl hH
      · refine .inr ⟨t', d', l', hR, SnLe.drop (m + 1) (n + 1) l' l ?_, hP⟩
        have e1 : n + 1 + (m + 1) = n + m + 1 + 1 := by ring
        rw [e1]
        exact hS
    rcases eq_zero_or_exists_succ (UA l).1 with h0 | ⟨g, hg⟩
    · -- SHIFT
      have hc : Sf (UA l).2 ≤ l := by
        rw [h0] at hpk
        exact le_of_eq hpk
      by_cases h1 : t + h = 1
      · exact .inl ((hr.1 h0).1 h1)
      · exact popcase h d (UA l).2 hc (add_le_add_pam le_rfl (snd_le l)) ((hr.1 h0).2 h1)
    · rcases eq_zero_or_exists_succ g with rfl | ⟨a, rfl⟩
      · -- detachment
        have h1 : (UA l).1 = 1 := by rw [hg, zero_add]
        have hpk1 : CA 1 (UA l).2 = l := by
          rw [h1] at hpk
          exact hpk
        by_cases hit : h = IA t (d + (UA (UA l).2).1) ∧ d + (UA (UA l).2).1 = 1
        · exact .inl ((hr.2.1 h1).1 hit.1 hit.2)
        · have hstep := (hr.2.1 h1).2 hit
          have hc : Sf (mpNext t h d W (UA l).2).l ≤ l := by
            have := mpNext_l_le t h d W (UA l).2
            rwa [hpk1] at this
          have hp : (mpNext t h d W (UA l).2).d + (mpNext t h d W (UA l).2).l ≤ d + l := by
            have := mpNext_pot t h d W (UA l).2
            rwa [hpk1] at this
          by_cases hm : h = IA t (d + (UA (UA l).2).1)
          · have e1 : mpNext t h d W (UA l).2 =
                ⟨d + (UA (UA l).2).1, 0, 0, W, (UA (UA l).2).2⟩ := by
              unfold mpNext
              rw [ite_eq_left hm]
            rw [e1] at hstep hc hp
            exact pushcase _ 0 hc hp (by rw [add_zero]; exact hW) hstep
          · have e1 : mpNext t h d W (UA l).2 =
                ⟨0, (UA W).1, d + (UA (UA l).2).1, (UA W).2, (UA (UA l).2).2⟩ := by
              unfold mpNext
              rw [ite_eq_right hm]
            rw [e1] at hstep hc hp
            exact popcase _ _ _ hc hp hstep
      · -- axiom command
        have h2 : (UA l).1 = a + 2 := by
          rw [hg]
          ring
        have hpk2 : CA (a + 2) (UA l).2 = l := by
          rw [h2] at hpk
          exact hpk
        have hstep := hr.2.2 a h2
        have hc : Sf (axNext t h d W (UA l).2 a).l ≤ l := by
          have := axNext_l_le t h d W (UA l).2 a
          rwa [hpk2] at this
        have hp : (axNext t h d W (UA l).2 a).d + (axNext t h d W (UA l).2 a).l ≤ d + l := by
          have := axNext_pot t h d W (UA l).2 a
          rw [hpk2] at this
          exact le_trans this ⟨d, add_comm _ _⟩
        rcases axNext_hd (hW.push t) h d (UA l).2 a with hd2 | hd3
        · have e3 : n + 1 + 2 = n + 3 := by ring
          rw [e3] at hd2
          exact pushcase _ 3 hc hp hd2 hstep
        · have e4 : n + 1 + 2 + 1 = n + 4 := by ring
          rw [e4] at hd3
          exact pushcase _ 4 hc hp hd3 hstep

end ConjectureMachines.Zf157.Arith
