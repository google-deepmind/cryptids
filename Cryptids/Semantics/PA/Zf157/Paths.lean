/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Blocks

/-!
# The formulas of the axiom command and the paths of one round, inside a model of PA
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

/-! ## The formulas of the machine, in the shapes its word builds them -/

noncomputable def QA (i t : PAM M) : PAM M := IA t i + 1
noncomputable def MA (x y : PAM M) : PAM M := IA x y + 1 + 1
noncomputable def EA (x y : PAM M) : PAM M := IA x y + 1 + 1 + 1
/-- The bottom constant `2`. -/
noncomputable def DA : PAM M := 0 + 1 + 1
noncomputable def NA (x : PAM M) : PAM M := IA x DA
noncomputable def A16A (a d h : PAM M) : PAM M :=
  IA (QA d (IA (IA (QA d h) a) a)) (IA (NA (QA d a)) h)
noncomputable def A7A (a d h u : PAM M) : PAM M := IA (IA (IA a u) d) (IA (IA d a) (IA h a))
noncomputable def JA (a d h : PAM M) : PAM M := IA (MA a d) (MA a h)
noncomputable def A34A (a d h : PAM M) : PAM M :=
  IA (IA (JA a d h) (IA (IA (MA d a) (MA h a)) (EA h d))) (EA h d)
noncomputable def VMA (a d h : PAM M) : PAM M := IA (IA a (MA d h)) (QA a (IA a (MA d h)))
noncomputable def BA (a d : PAM M) : PAM M := QA d (IA (QA d (IA (IA (MA d a) a) a)) a)
noncomputable def YA (a d h : PAM M) : PAM M :=
  QA h (IA (QA h (IA (QA a (JA a d h)) (BA a d))) a)
noncomputable def PA' (a d h : PAM M) : PAM M := QA d (IA (YA a d h) (MA d a))
noncomputable def KA (a d h : PAM M) : PAM M :=
  IA (A34A a d h) (IA (VMA a d h) (QA a (QA d (IA (PA' a d h) (IA (BA a d) (EA h d))))))
noncomputable def GA (a d h : PAM M) : PAM M := NA (KA a d h)

set_option maxRecDepth 100000 in
/-- The stack built by the word: the cursor gives `j` and then `d - j`; `h` is the sum of the
two registers `H` and `D`. -/
theorem word157_evalA (a u v l t : PAM M) :
    evalLA a ConjectureMachines.Zf157.RM.word157 u v l [t] =
      some (0 + (UA l).1 + (UA (UA l).2).1, v + u, (UA (UA l).2).2,
        [GA a (0 + (UA l).1 + (UA (UA l).2).1) (v + u),
         A16A a (0 + (UA l).1 + (UA (UA l).2).1) (v + u),
         A7A a (0 + (UA l).1 + (UA (UA l).2).1) (v + u) (0 + (UA l).1), QA u v, t]) := by
  rfl

/-! ## One step, then a run -/

def R1 (s t : ℕ × (Reg → PAM M)) : Prop := ∃ u, Step1 s u ∧ R u t

theorem R1.reach {s t : ℕ × (Reg → PAM M)} (h : R1 s t) : R s t := by
  obtain ⟨u, h1, h2⟩ := h
  exact (R.of_step h1).trans h2

theorem R1.trans {s t u : ℕ × (Reg → PAM M)} (h : R1 s t) (h' : R t u) : R1 s u := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h1, h2.trans h'⟩

omit [PAModel M] in
theorem Step1.to {s : ℕ × (Reg → PAM M)} {n : ℕ} {ρ ρ' : Reg → PAM M} (h : Step1 s (n, ρ))
    (e : ρ = ρ') : Step1 s (n, ρ') := e ▸ h

/-! ## Header and dispatch -/

open ConjectureMachines.Zf157.RM in
theorem header_pos (w t l d h : PAM M) :
    R1 (18, mk8 (w + 1) 0 t l 0 d h 0) (25, mk8 (w + 1) 0 t l 0 d h 0) := by
  have s1 := (step_dec_succ f18 (ρ := mk8 (w + 1) 0 t l 0 d h 0) (v := w) rfl).to
    (show _ = mk8 w 0 t l 0 d h 0 by mk8eq)
  have s2 := (step_inc f21 (mk8 w 0 t l 0 d h 0)).to
    (show _ = mk8 (w + 1) 0 t l 0 d h 0 by mk8eq)
  have s3 := step_dec_zero f22 (ρ := mk8 (w + 1) 0 t l 0 d h 0) rfl
  exact ⟨_, s1, (R.of_step s2).trans (R.of_step s3)⟩

open ConjectureMachines.Zf157.RM in
theorem header_zero (t l d h : PAM M) :
    R1 (18, mk8 0 0 t l 0 d h 0) (25, mk8 0 0 (h + 1) (l + h) h d 0 0) := by
  have s1 := step_dec_zero f18 (ρ := mk8 0 0 t l 0 d h 0) rfl
  have s2 := (clear f19 (mk8 0 0 t l 0 d h 0)).to (show _ = mk8 0 0 0 l 0 d h 0 by mk8eq)
  have s3 := (step_inc f20 (mk8 0 0 0 l 0 d h 0)).to
    (show _ = mk8 0 0 1 l 0 d h 0 by mk8eq)
  have s4 := (xfer3 f23 f24 f2412 f2413 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ρ := mk8 0 0 1 l 0 d h 0) (v := h) (c2 := 1) (c3 := 0) (c4 := l)
    rfl rfl rfl rfl).to (show _ = mk8 0 0 (h + 1) (l + h) h d 0 0 by mk8eq)
  exact ⟨_, s1, s2.trans ((R.of_step s3).trans s4)⟩

open ConjectureMachines.Zf157.RM in
theorem unpair25 (w t l a d h : PAM M) :
    R (25, mk8 w 0 t l a d h 0) (35, mk8 w 0 t (UA l).2 (a + (UA l).1) d h 0) := by
  have := unpairA ck_unpairA_25 w 0 t l a d h
  rw [CA_zero_zero, zero_add] at this
  exact this

open ConjectureMachines.Zf157.RM in
theorem disp0 (w t l d h : PAM M) :
    R (35, mk8 w 0 t l 0 d h 0) (2404, mk8 w 0 t l 0 d h 0) :=
  R.of_step (step_dec_zero f35 (ρ := mk8 w 0 t l 0 d h 0) rfl)

open ConjectureMachines.Zf157.RM in
theorem disp1 (w t l d h : PAM M) :
    R (35, mk8 w 0 t l 1 d h 0) (2325, mk8 w 0 t l 0 d h 0) := by
  have s1 := (step_dec_succ f35 (ρ := mk8 w 0 t l 1 d h 0) (v := 0) (by simp [mk8])).to
    (show _ = mk8 w 0 t l 0 d h 0 by mk8eq)
  have s2 := step_dec_zero f36 (ρ := mk8 w 0 t l 0 d h 0) rfl
  exact (R.of_step s1).trans (R.of_step s2)

open ConjectureMachines.Zf157.RM in
theorem disp2 (w t l a d h : PAM M) :
    R (35, mk8 w 0 t l (a + 2) d h 0) (37, mk8 w 0 t l a d h 0) := by
  have s1 := (step_dec_succ f35 (ρ := mk8 w 0 t l (a + 2) d h 0) (v := a + 1)
    (by simp only [mk8]; ring)).to (show _ = mk8 w 0 t l (a + 1) d h 0 by mk8eq)
  have s2 := (step_dec_succ f36 (ρ := mk8 w 0 t l (a + 1) d h 0) (v := a) rfl).to
    (show _ = mk8 w 0 t l a d h 0 by mk8eq)
  exact (R.of_step s1).trans (R.of_step s2)

/-! ## SHIFT -/

open ConjectureMachines.Zf157.RM in
theorem shift_pre (w t l a d h : PAM M) :
    R (2404, mk8 w 0 t l a d h 0) (3, mk8 w 0 h l a d (t + h) 1) := by
  have s1 := (xfer f2404 f2405 (by decide) (ρ := mk8 w 0 t l a d h 0) (v := t) (c := 0)
    rfl rfl).to (show _ = mk8 w 0 0 l a d h t by mk8eq)
  have s2 := (xfer2 f2406 f2407 f2408 (by decide) (by decide) (by decide)
    (ρ := mk8 w 0 0 l a d h t) (v := h) (c2 := 0) (c3 := t) rfl rfl rfl).to
    (show _ = mk8 w 0 h l a d 0 (t + h) by mk8eq)
  have s3 := (xfer f2409 f2410 (by decide) (ρ := mk8 w 0 h l a d 0 (t + h)) (v := t + h)
    (c := 0) rfl rfl).to (show _ = mk8 w 0 h l a d (t + h) 0 by mk8eq)
  have s4 := (step_inc f2411 (mk8 w 0 h l a d (t + h) 0)).to
    (show _ = mk8 w 0 h l a d (t + h) 1 by mk8eq)
  have s5 := step_jmp f0 (mk8 w 0 h l a d (t + h) 1)
  exact s1.trans (s2.trans (s3.trans ((R.of_step s4).trans (R.of_step s5))))

open ConjectureMachines.Zf157.RM in
theorem shift_cmp (w t l a d h : PAM M) :
    R (2404, mk8 w 0 t l a d h 0)
      (if t + h = 1 then 7 else 8, mk8 w 0 h l a d 0 0) := by
  have s := (cmp f3 f1 f2 f4 f2414 f5 f6 (ρ := mk8 w 0 h l a d (t + h) 1) (h := t + h)
    (x := 1) rfl rfl).to (show _ = mk8 w 0 h l a d 0 0 by mk8eq)
  exact (shift_pre w t l a d h).trans s

open ConjectureMachines.Zf157.RM in
/-- SHIFT stops when `t + h = 1`. -/
theorem shift_halt (w t l a d h : PAM M) (ht : t + h = 1) :
    Hlt (2404, mk8 w 0 t l a d h 0) := by
  have s := shift_cmp w t l a d h
  rw [ite_eq_left ht] at s
  exact Hlt.of_R s (Hlt.of_halt (by decide) f7 _)

open ConjectureMachines.Zf157.RM in
/-- Otherwise SHIFT pops the stack into `H` and returns to site 18. -/
theorem shift_go (w t l a d h : PAM M) (ht : t + h ≠ 1) :
    R (2404, mk8 w 0 t l a d h 0) (18, mk8 (UA w).2 0 h l a d (UA w).1 0) := by
  have s := shift_cmp w t l a d h
  rw [ite_eq_right ht] at s
  have s2 := popW ck_popW_8 w h l a d 0
  have s3 := (xfer f16 f17 (by decide) (ρ := mk8 (UA w).2 0 h l a d 0 (UA w).1)
    (v := (UA w).1) (c := 0) rfl rfl).to
    (show _ = mk8 (UA w).2 0 h l a d (UA w).1 0 by mk8eq)
  exact s.trans (s2.trans s3)

/-! ## Detachment core and the two pushes -/

open ConjectureMachines.Zf157.RM in
/-- From 2335: push `T`, form `I t d` and compare it with `H`. -/
theorem core (w t l a d h : PAM M) :
    R (2335, mk8 w 0 t l a d h 0)
      (if h = IA t d then 2378 else 2404, mk8 w 0 0 l a d 0 0) := by
  have s1 := push ck_push_2335 w 0 t l a d h
  have s2 := loadD ck_loadD_2345 (CA t w) 0 0 l a d h
  have s3 := (popW ck_popW_2350 (CA t w) (0 + d) l a d h).to
    (show _ = mk8 w 0 d l a d h t by rw [UA_CA]; mk8eq)
  have s4 := triMul ck_triMul_2358 w d l a d h t
  have s5 := (xfer f2369 f2370 (by decide) (ρ := mk8 w 0 (IA t d) l a d h 0) (v := IA t d)
    (c := 0) rfl rfl).to (show _ = mk8 w 0 0 l a d h (IA t d) by mk8eq)
  have s6 := step_jmp f2371 (mk8 w 0 0 l a d h (IA t d))
  have s7 := (cmp f2374 f2372 f2373 f2375 f2417 f2376 f2377
    (ρ := mk8 w 0 0 l a d h (IA t d)) (h := h) (x := IA t d) rfl rfl).to
    (show _ = mk8 w 0 0 l a d 0 0 by mk8eq)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans ((R.of_step s6).trans s7)))))

open ConjectureMachines.Zf157.RM in
/-- From 2378: push `T`, load `A`, pour `D` into `H`. -/
theorem tail (w t l a d h : PAM M) :
    R (2378, mk8 w 0 t l a d h 0) (2404, mk8 (CA t w) 0 a l a 0 (h + d) 0) := by
  have s1 := push ck_push_2378 w 0 t l a d h
  have s2 := loadA ck_loadA_2388 (CA t w) 0 0 l a d h
  have s3 := (transfer ck_transfer_2393 (CA t w) 0 (0 + a) l a d h 0).to
    (show _ = mk8 (CA t w) 0 a l a 0 (h + d) 0 by rw [zero_add, zero_add])
  exact s1.trans (s2.trans s3)

/-! ## The comparison of `a` with `h` and `d` -/

open ConjectureMachines.Zf157.RM in
theorem xy_cmp1 (w t l a d h : PAM M) :
    R (2303, mk8 w 0 t l a d h 0)
      (if h = a then 2313 else 2316, mk8 w a t l 0 d 0 0) := by
  have s1 := (xfer2 f2303 f2304 f2305 (by decide) (by decide) (by decide)
    (ρ := mk8 w 0 t l a d h 0) (v := a) (c2 := 0) (c3 := 0) rfl rfl rfl).to
    (show _ = mk8 w a t l 0 d h a by mk8eq)
  have s2 := step_jmp f2306 (mk8 w a t l 0 d h a)
  have s3 := (cmp f2309 f2307 f2308 f2310 f2415 f2311 f2312 (ρ := mk8 w a t l 0 d h a)
    (h := h) (x := a) rfl rfl).to (show _ = mk8 w a t l 0 d 0 0 by mk8eq)
  exact s1.trans ((R.of_step s2).trans s3)

open ConjectureMachines.Zf157.RM in
/-- `a = h`: collision keeping `Y = a` and `D`. -/
theorem xy_h (w t l a d h : PAM M) (hah : h = a) :
    R (2303, mk8 w 0 t l a d h 0) (2325, mk8 w a t l 0 d 0 0) := by
  have s := xy_cmp1 w t l a d h
  rw [ite_eq_left hah] at s
  exact s.trans (R.of_step (step_dec_zero f2313 (ρ := mk8 w a t l 0 d 0 0) rfl))

open ConjectureMachines.Zf157.RM in
theorem xy_cmp2 (w t l a d h : PAM M) (hah : h ≠ a) :
    R (2303, mk8 w 0 t l a d h 0)
      (if d = a then 2325 else 2378, mk8 w 0 t l 0 0 0 0) := by
  have s := xy_cmp1 w t l a d h
  rw [ite_eq_right hah] at s
  have s1 := (xfer f2316 f2317 (by decide) (ρ := mk8 w a t l 0 d 0 0) (v := d) (c := 0)
    rfl rfl).to (show _ = mk8 w a t l 0 0 d 0 by mk8eq)
  have s2 := (xfer f2314 f2315 (by decide) (ρ := mk8 w a t l 0 0 d 0) (v := a) (c := 0)
    rfl rfl).to (show _ = mk8 w 0 t l 0 0 d a by mk8eq)
  have s3 := step_jmp f2318 (mk8 w 0 t l 0 0 d a)
  have s4 := (cmp f2321 f2319 f2320 f2322 f2416 f2323 f2324 (ρ := mk8 w 0 t l 0 0 d a)
    (h := d) (x := a) rfl rfl).to (show _ = mk8 w 0 t l 0 0 0 0 by mk8eq)
  exact s.trans (s1.trans (s2.trans ((R.of_step s3).trans s4)))

end ConjectureMachines.Zf157.Arith
