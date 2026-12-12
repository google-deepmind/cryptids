/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Paths

/-!
# One round of the register program inside a model of PA

The state at site 18 is `(t, h, d, w, l)`; the stack is the single number `w`
(`0` for the empty stack, `CA top rest` otherwise).
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N Letter width checkLetter checkWord wsum)

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M

/-- Memory and cursor at site 18. -/
structure SA (M : Type) [PAStructure M] where
  t : PAM M
  h : PAM M
  d : PAM M
  w : PAM M
  l : PAM M

/-- Registers at site 18. -/
def RepA (s : SA M) : Reg → PAM M := mk8 s.w 0 s.t s.l 0 s.d s.h 0

theorem one_ne_zero_pam : (1 : PAM M) ≠ 0 := by
  have := add_one_ne_zero (0 : PAM M)
  rwa [zero_add] at this

theorem zz_ne_one : (0 : PAM M) + 0 ≠ 1 := by
  rw [add_zero]
  exact fun e => one_ne_zero_pam e.symm

theorem IA_ne_zero (t q : PAM M) : (0 : PAM M) ≠ IA t q := by
  intro e
  apply add_one_ne_zero (4 * CA q t + 3)
  rw [e]
  unfold IA
  ring

/-- State after SHIFT. -/
noncomputable def shNext (h d w r : PAM M) : SA M := ⟨h, (UA w).1, d, (UA w).2, r⟩

/-- State after detachment: on a match the conclusion goes to `T` and the stack is unchanged;
otherwise the stack is popped into `H`. -/
noncomputable def mpNext (t h d w r : PAM M) : SA M :=
  if h = IA t (d + (UA r).1) then ⟨d + (UA r).1, 0, 0, w, (UA r).2⟩
  else ⟨0, (UA w).1, d + (UA r).1, (UA w).2, (UA r).2⟩

/-- The stack after the axiom command, below the top entry. -/
noncomputable def axStack (t h d w r a : PAM M) : PAM M :=
  CA (A7A a ((UA r).1 + (UA (UA r).2).1) (h + d) (UA r).1) (CA (QA d h) (CA t w))

/-- State after the axiom command with tag `a + 2`: the parameters are `j = (UA r).1`,
`d' = j + (UA (UA r).2).1` and `h' = h + d`. -/
noncomputable def axNext (t h d w r a : PAM M) : SA M :=
  if a = h + d then
    ⟨0, A16A a ((UA r).1 + (UA (UA r).2).1) (h + d),
      (UA r).1 + (UA (UA r).2).1 + (UA (CA 0 a + (UA (UA r).2).2)).1, axStack t h d w r a,
      (UA (CA 0 a + (UA (UA r).2).2)).2⟩
  else if a = (UA r).1 + (UA (UA r).2).1 then
    ⟨0, A16A a ((UA r).1 + (UA (UA r).2).1) (h + d), (UA (UA (UA r).2).2).1,
      axStack t h d w r a, (UA (UA (UA r).2).2).2⟩
  else
    ⟨0, GA a ((UA r).1 + (UA (UA r).2).1) (h + d), 0,
      CA (A16A a ((UA r).1 + (UA (UA r).2).1) (h + d)) (axStack t h d w r a), (UA (UA r).2).2⟩

open ConjectureMachines.Zf157.RM in
/-- Detachment, entered at 2325 with `A = Y = 0`. -/
theorem mp_path (t h d w r : PAM M) :
    (h = IA t (d + (UA r).1) → d + (UA r).1 = 1 → Hlt (2325, mk8 w 0 t r 0 d h 0)) ∧
    (¬ (h = IA t (d + (UA r).1) ∧ d + (UA r).1 = 1) →
      R (2325, mk8 w 0 t r 0 d h 0) (18, RepA (mpNext t h d w r))) := by
  have s1 := unpairD ck_unpairD_2325 w 0 t r 0 d h
  rw [CA_zero_zero, zero_add] at s1
  have s2 := core w t (UA r).2 0 (d + (UA r).1) h
  have s3 := (tail w 0 (UA r).2 0 (d + (UA r).1) 0).to
    (show _ = mk8 (CA 0 w) 0 0 (UA r).2 0 0 (d + (UA r).1) 0 by rw [zero_add])
  refine ⟨fun he h1 => ?_, fun hn => ?_⟩
  · rw [ite_eq_left he] at s2
    exact Hlt.of_R (s1.trans (s2.trans s3))
      (shift_halt (CA 0 w) 0 (UA r).2 0 0 (d + (UA r).1) (by rw [zero_add]; exact h1))
  · unfold mpNext
    by_cases he : h = IA t (d + (UA r).1)
    · rw [ite_eq_left he] at s2
      rw [ite_eq_left he]
      have h1 : (0 : PAM M) + (d + (UA r).1) ≠ 1 := by
        rw [zero_add]
        exact fun e => hn ⟨he, e⟩
      have s4 := shift_go (CA 0 w) 0 (UA r).2 0 0 (d + (UA r).1) h1
      rw [UA_CA] at s4
      exact s1.trans (s2.trans (s3.trans s4))
    · rw [ite_eq_right he] at s2
      rw [ite_eq_right he]
      have s4 := shift_go w 0 (UA r).2 0 (d + (UA r).1) 0 zz_ne_one
      exact s1.trans (s2.trans s4)

open ConjectureMachines.Zf157.RM in
/-- The formula word of the axiom command. -/
theorem ax_word (t h d w r a : PAM M) :
    R (37, mk8 w 0 t r a d h 0)
      (2303, mk8 (CA (A16A a ((UA r).1 + (UA (UA r).2).1) (h + d)) (axStack t h d w r a)) 0
        (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) (UA (UA r).2).2 a
        ((UA r).1 + (UA (UA r).2).1) (h + d) 0) := by
  obtain ⟨x', r', hs, hr⟩ := word_reach a w word157 37 d h r t [] _ _ _ _
    word157_ok (word157_evalA a d h r t) (by rw [word157_end]; decide)
  cases hs
  rw [word157_end] at hr
  simp only [zero_add] at hr
  exact hr

open ConjectureMachines.Zf157.RM in
/-- The axiom command, entered at 37 with `A = a`. -/
theorem ax_path (t h d w r a : PAM M) :
    R (37, mk8 w 0 t r a d h 0) (18, RepA (axNext t h d w r a)) := by
  have hr := ax_word t h d w r a
  unfold axNext
  generalize hWc : CA (A16A a ((UA r).1 + (UA (UA r).2).1) (h + d)) (axStack t h d w r a) = Wc
    at hr
  have hWcU : UA Wc = (A16A a ((UA r).1 + (UA (UA r).2).1) (h + d), axStack t h d w r a) := by
    rw [← hWc, UA_CA]
  by_cases hh : a = h + d
  · rw [ite_eq_left hh]
    have s1 := xy_h Wc (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) (UA (UA r).2).2 a
      ((UA r).1 + (UA (UA r).2).1) (h + d) hh.symm
    have s2 := unpairD ck_unpairD_2325 Wc a (GA a ((UA r).1 + (UA (UA r).2).1) (h + d))
      (UA (UA r).2).2 0 ((UA r).1 + (UA (UA r).2).1) 0
    have s3 := core Wc (GA a ((UA r).1 + (UA (UA r).2).1) (h + d))
      (UA (CA 0 a + (UA (UA r).2).2)).2 0
      ((UA r).1 + (UA (UA r).2).1 + (UA (CA 0 a + (UA (UA r).2).2)).1) 0
    rw [ite_eq_right (IA_ne_zero _ _)] at s3
    have s4 := shift_go Wc 0 (UA (CA 0 a + (UA (UA r).2).2)).2 0
      ((UA r).1 + (UA (UA r).2).1 + (UA (CA 0 a + (UA (UA r).2).2)).1) 0 zz_ne_one
    rw [hWcU] at s4
    exact hr.trans (s1.trans (s2.trans (s3.trans s4)))
  · rw [ite_eq_right hh]
    by_cases hd : a = (UA r).1 + (UA (UA r).2).1
    · rw [ite_eq_left hd]
      have s1 := xy_cmp2 Wc (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) (UA (UA r).2).2 a
        ((UA r).1 + (UA (UA r).2).1) (h + d) (fun e => hh e.symm)
      rw [ite_eq_left hd.symm] at s1
      have s2 := unpairD ck_unpairD_2325 Wc 0 (GA a ((UA r).1 + (UA (UA r).2).1) (h + d))
        (UA (UA r).2).2 0 0 0
      rw [CA_zero_zero, zero_add, zero_add] at s2
      have s3 := core Wc (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) (UA (UA (UA r).2).2).2 0
        (UA (UA (UA r).2).2).1 0
      rw [ite_eq_right (IA_ne_zero _ _)] at s3
      have s4 := shift_go Wc 0 (UA (UA (UA r).2).2).2 0 (UA (UA (UA r).2).2).1 0 zz_ne_one
      rw [hWcU] at s4
      exact hr.trans (s1.trans (s2.trans (s3.trans s4)))
    · rw [ite_eq_right hd]
      have s1 := xy_cmp2 Wc (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) (UA (UA r).2).2 a
        ((UA r).1 + (UA (UA r).2).1) (h + d) (fun e => hh e.symm)
      rw [ite_eq_right (fun e => hd e.symm)] at s1
      have s2 := (tail Wc (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) (UA (UA r).2).2 0 0 0).to
        (show _ = mk8 (CA (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) Wc) 0 0 (UA (UA r).2).2 0
          0 0 0 by rw [zero_add])
      have s3 := shift_go (CA (GA a ((UA r).1 + (UA (UA r).2).1) (h + d)) Wc) 0
        (UA (UA r).2).2 0 0 0 zz_ne_one
      rw [UA_CA] at s3
      exact hr.trans (s1.trans (s2.trans s3))

/-- From site 25 on: the command with tag `bias + (UA L₀).1`. -/
theorem from25 (t h d w L₀ bias : PAM M) :
    (bias + (UA L₀).1 = 0 →
      (t + h = 1 → Hlt (25, mk8 w 0 t L₀ bias d h 0)) ∧
      (t + h ≠ 1 → R (25, mk8 w 0 t L₀ bias d h 0) (18, RepA (shNext h d w (UA L₀).2)))) ∧
    (bias + (UA L₀).1 = 1 →
      (h = IA t (d + (UA (UA L₀).2).1) → d + (UA (UA L₀).2).1 = 1 →
        Hlt (25, mk8 w 0 t L₀ bias d h 0)) ∧
      (¬ (h = IA t (d + (UA (UA L₀).2).1) ∧ d + (UA (UA L₀).2).1 = 1) →
        R (25, mk8 w 0 t L₀ bias d h 0) (18, RepA (mpNext t h d w (UA L₀).2)))) ∧
    (∀ a, bias + (UA L₀).1 = a + 2 →
      R (25, mk8 w 0 t L₀ bias d h 0) (18, RepA (axNext t h d w (UA L₀).2 a))) := by
  have s0 := unpair25 w t L₀ bias d h
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun a ha => ?_⟩
  · rw [h0] at s0
    exact ⟨fun ht => Hlt.of_R (s0.trans (disp0 _ _ _ _ _)) (shift_halt _ _ _ _ _ _ ht),
      fun ht => s0.trans ((disp0 _ _ _ _ _).trans (shift_go _ _ _ _ _ _ ht))⟩
  · rw [h1] at s0
    have hm := mp_path t h d w (UA L₀).2
    exact ⟨fun he hd => Hlt.of_R (s0.trans (disp1 _ _ _ _ _)) (hm.1 he hd),
      fun hn => s0.trans ((disp1 _ _ _ _ _).trans (hm.2 hn))⟩
  · rw [ha] at s0
    exact s0.trans ((disp2 _ _ _ _ _ _).trans (ax_path t h d w (UA L₀).2 a))

theorem Hlt.of_R1 {s t : ℕ × (Reg → PAM M)} (h : R1 s t) (ht : Hlt t) : Hlt s :=
  Hlt.of_R h.reach ht

/-- A round with a nonempty stack reads an ordinary command from the cursor. -/
theorem round_pos (s : SA M) (hw : s.w ≠ 0) :
    ((UA s.l).1 = 0 →
      (s.t + s.h = 1 → Hlt (18, RepA s)) ∧
      (s.t + s.h ≠ 1 → R1 (18, RepA s) (18, RepA (shNext s.h s.d s.w (UA s.l).2)))) ∧
    ((UA s.l).1 = 1 →
      (s.h = IA s.t (s.d + (UA (UA s.l).2).1) → s.d + (UA (UA s.l).2).1 = 1 →
        Hlt (18, RepA s)) ∧
      (¬ (s.h = IA s.t (s.d + (UA (UA s.l).2).1) ∧ s.d + (UA (UA s.l).2).1 = 1) →
        R1 (18, RepA s) (18, RepA (mpNext s.t s.h s.d s.w (UA s.l).2)))) ∧
    (∀ a, (UA s.l).1 = a + 2 →
      R1 (18, RepA s) (18, RepA (axNext s.t s.h s.d s.w (UA s.l).2 a))) := by
  obtain ⟨w', hw'⟩ : ∃ w', s.w = w' + 1 := (eq_zero_or_exists_succ s.w).resolve_left hw
  have h25 : R1 (18, RepA s) (25, mk8 s.w 0 s.t s.l 0 s.d s.h 0) := by
    unfold RepA
    rw [hw']
    exact header_pos w' s.t s.l s.d s.h
  have h := from25 s.t s.h s.d s.w s.l 0
  simp only [zero_add] at h
  exact ⟨fun h0 => ⟨fun ht => Hlt.of_R1 h25 ((h.1 h0).1 ht), fun ht => h25.trans ((h.1 h0).2 ht)⟩,
    fun h1 => ⟨fun he hd => Hlt.of_R1 h25 ((h.2.1 h1).1 he hd),
      fun hn => h25.trans ((h.2.1 h1).2 hn)⟩,
    fun a ha => h25.trans (h.2.2 a ha)⟩

/-- A round with the empty stack is a renewal: the counter in `h` becomes the bottom marker
`h + 1`, is added to the cursor and biases the tag. -/
theorem round_zero (s : SA M) (hw : s.w = 0) :
    (s.h + (UA (s.l + s.h)).1 = 0 →
      (s.h + 1 + 0 = 1 → Hlt (18, RepA s)) ∧
      (s.h + 1 + 0 ≠ 1 →
        R1 (18, RepA s) (18, RepA (shNext 0 s.d 0 (UA (s.l + s.h)).2)))) ∧
    (s.h + (UA (s.l + s.h)).1 = 1 →
      ((0 : PAM M) = IA (s.h + 1) (s.d + (UA (UA (s.l + s.h)).2).1) →
        s.d + (UA (UA (s.l + s.h)).2).1 = 1 → Hlt (18, RepA s)) ∧
      (¬ ((0 : PAM M) = IA (s.h + 1) (s.d + (UA (UA (s.l + s.h)).2).1) ∧
          s.d + (UA (UA (s.l + s.h)).2).1 = 1) →
        R1 (18, RepA s) (18, RepA (mpNext (s.h + 1) 0 s.d 0 (UA (s.l + s.h)).2)))) ∧
    (∀ a, s.h + (UA (s.l + s.h)).1 = a + 2 →
      R1 (18, RepA s) (18, RepA (axNext (s.h + 1) 0 s.d 0 (UA (s.l + s.h)).2 a))) := by
  have h25 : R1 (18, RepA s) (25, mk8 0 0 (s.h + 1) (s.l + s.h) s.h s.d 0 0) := by
    unfold RepA
    rw [hw]
    exact header_zero s.t s.l s.d s.h
  have h := from25 (s.h + 1) 0 s.d 0 (s.l + s.h) s.h
  exact ⟨fun h0 => ⟨fun ht => Hlt.of_R1 h25 ((h.1 h0).1 ht), fun ht => h25.trans ((h.1 h0).2 ht)⟩,
    fun h1 => ⟨fun he hd => Hlt.of_R1 h25 ((h.2.1 h1).1 he hd),
      fun hn => h25.trans ((h.2.1 h1).2 hn)⟩,
    fun a ha => h25.trans (h.2.2 a ha)⟩

end ConjectureMachines.Zf157.Arith
