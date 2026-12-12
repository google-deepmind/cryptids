/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Start
public import Cryptids.Semantics.PA.Zf157.Codes

/-!
# Commands and scripts of the machine inside a model of PA

`MakesA v`: for every residual cursor `r` there is a cursor `l` such that from the start memory on
any
nonempty stack `w` the run with cursor `l` halts or reaches cursor `r` with `v` in `t` and the stack
again `w`.  The predicate is definable and closed under the rules of the calculus; if it holds of
`1` there is a cursor from which every run on a nonempty stack halts.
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


/-! ## Halting or reaching -/

def RH (s t : ℕ × (Reg → PAM M)) : Prop := Hlt s ∨ R s t

theorem RH.trans {s t u : ℕ × (Reg → PAM M)} (h1 : RH s t) (h2 : RH t u) : RH s u := by
  rcases h1 with h | h
  · exact .inl h
  · rcases h2 with h' | h'
    · exact .inl (Hlt.of_R h h')
    · exact .inr (h.trans h')

theorem RH.hlt {s t : ℕ × (Reg → PAM M)} (h1 : RH s t) (h2 : Hlt t) : Hlt s :=
  h1.elim id (fun h => Hlt.of_R h h2)

theorem R1.rh {s t : ℕ × (Reg → PAM M)} (h : R1 s t) : RH s t := .inr h.reach

theorem paDef_RH {k : ℕ} (n m : ℕ) {f g : Reg → (Fin k → PAM M) → PAM M}
    (hf : ∀ r, PAFunN k (f r)) (hg : ∀ r, PAFunN k (g r)) :
    PADefN k (fun xs => RH (n, fun r => f r xs) (m, fun r => g r xs)) :=
  paDef_or (paDef_Hlt n hf) (paDef_R n m hf hg)

/-! ## Arithmetic of codes -/

theorem CA_ne_zero {a b : PAM M} (hb : b ≠ 0) : CA a b ≠ 0 :=
  fun e => hb (CA_eq_zero e).2

theorem CA_ne_zero_left {a b : PAM M} (ha : a ≠ 0) : CA a b ≠ 0 :=
  fun e => ha (CA_eq_zero e).1

theorem QA_ne_IA (d h a b : PAM M) : QA d h ≠ IA a b :=
  fun e => ConjectureMachines.Semantics.PA.Zf157.I_ne_Q a b d h e.symm

theorem triA_ge (n : PAM M) : n ≤ triA n := by
  refine ind1 (P := fun n => n ≤ triA n) (paDef_le (paFun_proj 0) (paFun_triA (paFun_proj 0)))
    ?_ ?_ n
  · exact zero_le_pam _
  · intro a _
    rw [triA_succ]
    exact ⟨triA a, by ring⟩

theorem le_CA_left (a b : PAM M) : a ≤ CA a b := by
  rw [CA_eq]
  exact le_trans (le_add_right_pam a b) (le_trans (triA_ge _) (le_add_right_pam _ _))

/-- The residual after the collision of the axiom command with `h`. -/
def hitS (a r : PAM M) : PAM M := 1 + (a + 1) * r + triA r + r

theorem hitS_eq (a r : PAM M) : CA 0 a + hitS a r = CA (a + 1) r := by
  apply mul_left_cancel_pam two_ne_zero_pam
  unfold hitS
  rw [show 2 * (CA 0 a + (1 + (a + 1) * r + triA r + r)) =
    2 * CA 0 a + 2 + 2 * ((a + 1) * r) + 2 * triA r + 2 * r by ring,
    two_mul_CA, two_mul_CA, two_mul_triA]
  ring

/-! ## Rounds with a packed cursor -/

/-- A successful detachment whose conclusion is `1`. -/
def tripMP (t h d r : PAM M) : Prop := h = IA t (d + (UA r).1) ∧ d + (UA r).1 = 1

theorem round_tag (t h d w tag r : PAM M) (hw : w ≠ 0) :
    (tag = 0 →
      (t + h = 1 → Hlt (18, RepA ⟨t, h, d, w, CA tag r⟩)) ∧
      (t + h ≠ 1 → R1 (18, RepA ⟨t, h, d, w, CA tag r⟩) (18, RepA (shNext h d w r)))) ∧
    (tag = 1 → (tripMP t h d r → Hlt (18, RepA ⟨t, h, d, w, CA tag r⟩)) ∧
      (¬ tripMP t h d r → R1 (18, RepA ⟨t, h, d, w, CA tag r⟩)
        (18, RepA (mpNext t h d w r)))) ∧
    (∀ a, tag = a + 2 →
      R1 (18, RepA ⟨t, h, d, w, CA tag r⟩) (18, RepA (axNext t h d w r a))) := by
  have h := round_pos ⟨t, h, d, w, CA tag r⟩ hw
  simp only [UA_CA] at h
  exact ⟨h.1, fun h1 => ⟨fun ht => (h.2.1 h1).1 ht.1 ht.2, (h.2.1 h1).2⟩, h.2.2⟩

theorem cmd_sh (t h d w r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t, h, d, w, CA 0 r⟩) (18, RepA ⟨h, (UA w).1, d, (UA w).2, r⟩) := by
  have hr := (round_tag t h d w 0 r hw).1 rfl
  by_cases h1 : t + h = 1
  · exact .inl (hr.1 h1)
  · exact (hr.2 h1).rh

theorem cmd_sh_halt (t h d w r : PAM M) (hw : w ≠ 0) (h1 : t + h = 1) :
    Hlt (18, RepA ⟨t, h, d, w, CA 0 r⟩) :=
  ((round_tag t h d w 0 r hw).1 rfl).1 h1

/-- SHIFT on a stack with a known top. -/
theorem cmd_sh' (t h d z w r : PAM M) (hw : CA z w ≠ 0) :
    RH (18, RepA ⟨t, h, d, CA z w, CA 0 r⟩) (18, RepA ⟨h, z, d, w, r⟩) := by
  have := cmd_sh t h d (CA z w) r hw
  rw [UA_CA] at this
  exact this

theorem mpNext_pack (t h d w x r : PAM M) :
    mpNext t h d w (CA x r) =
      if h = IA t (d + x) then ⟨d + x, 0, 0, w, r⟩
      else ⟨0, (UA w).1, d + x, (UA w).2, r⟩ := by
  unfold mpNext
  rw [UA_CA]


theorem cmd_mp (t h d w x r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t, h, d, w, CA 1 (CA x r)⟩)
      (18, RepA (if h = IA t (d + x) then ⟨d + x, 0, 0, w, r⟩
        else ⟨0, (UA w).1, d + x, (UA w).2, r⟩)) := by
  have hr := (round_tag t h d w 1 (CA x r) hw).2.1 rfl
  by_cases hit : tripMP t h d (CA x r)
  · exact .inl (hr.1 hit)
  · have hs := hr.2 hit
    rw [mpNext_pack] at hs
    exact hs.rh

theorem axNext_miss (t h d w y x s a : PAM M) (hh : a ≠ h + d) (hd : a ≠ y + x) :
    axNext t h d w (CA y (CA x s)) a =
      ⟨0, GA a (y+x) (h+d), 0, CA (A16A a (y+x) (h+d))
        (CA (A7A a (y+x) (h+d) y) (CA (QA d h) (CA t w))), s⟩ := by
  unfold axNext axStack
  simp only [UA_CA, ite_eq_right hh, ite_eq_right hd]

theorem cmd_ax_miss (t h d w y x s a : PAM M) (hw : w ≠ 0) (hh : a ≠ h + d)
    (hd : a ≠ y + x) :
    R1 (18, RepA ⟨t, h, d, w, CA (a + 2) (CA y (CA x s))⟩)
      (18, RepA ⟨0, GA a (y+x) (h+d), 0, CA (A16A a (y+x) (h+d))
        (CA (A7A a (y+x) (h+d) y) (CA (QA d h) (CA t w))), s⟩) := by
  have hr := (round_tag t h d w (a + 2) (CA y (CA x s)) hw).2.2 a rfl
  rw [axNext_miss t h d w y x s a hh hd] at hr
  exact hr

/-! ## The axiom with three zero parameters and a zero collision field -/

def packF (r : PAM M) := CA (0+2) (CA 0 (CA 0 (CA 0 r)))

def saveA (t h d w : PAM M) :=
  CA (A7A 0 0 (h+d) 0) (CA (QA d h) (CA t w))

theorem saveA_ne_zero {t h d w : PAM M} (hw : w ≠ 0) : saveA t h d w ≠ 0 :=
  CA_ne_zero (CA_ne_zero (CA_ne_zero hw))

/-- Both possible collisions have zero bias and clear D. -/
theorem cmd_F (t h d w r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t, h, d, w, packF r⟩)
      (18, RepA ⟨0, A16A 0 0 (h+d), 0, saveA t h d w, r⟩) := by
  have hs := (round_tag t h d w (0+2) (CA 0 (CA 0 (CA 0 r))) hw).2.2 0 rfl
  have hr : axNext t h d w (CA 0 (CA 0 (CA 0 r))) 0 =
      ⟨0, A16A 0 0 (h+d), 0, saveA t h d w, r⟩ := by
    simp only [axNext, axStack, saveA, UA_CA, CA_zero_zero, zero_add, ite_true, ite_self]
  rw [hr] at hs
  exact hs.rh

def setC (i r : PAM M) := packF (CA 0 (CA 0 (CA 1 (CA i r))))

/-- Two shifts expose a quantified formula. MP must fail, keeping the prescribed index. -/
theorem cmd_set (t h d w i r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t,h,d,w,setC i r⟩) (18, RepA ⟨0,t,i,w,r⟩) := by
  have s0 := cmd_F t h d w (CA 0 (CA 0 (CA 1 (CA i r)))) hw
  have s1 := cmd_sh' 0 (A16A 0 0 (h+d)) 0 (A7A 0 0 (h+d) 0) (CA (QA d h) (CA t w))
    (CA 0 (CA 1 (CA i r))) (CA_ne_zero (CA_ne_zero (CA_ne_zero hw)))
  have s2 := cmd_sh' (A16A 0 0 (h+d)) (A7A 0 0 (h+d) 0) 0 (QA d h) (CA t w)
    (CA 1 (CA i r)) (CA_ne_zero (CA_ne_zero hw))
  have s3 := cmd_mp (A7A 0 0 (h+d) 0) (QA d h) 0 (CA t w) i r (CA_ne_zero hw)
  rw [ite_eq_right (QA_ne_IA _ _ _ _), UA_CA, zero_add] at s3
  exact s0.trans (s1.trans (s2.trans s3))

def packV (r : PAM M) := packF (setC 0 r)

theorem cmd_V (t h d w r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t,h,d,w,packV r⟩) (18, RepA ⟨0,0,0,saveA t h d w,r⟩) :=
  (cmd_F t h d w (setC 0 r) hw).trans
    (cmd_set 0 (A16A 0 0 (h+d)) 0 _ 0 r (saveA_ne_zero hw))

def useC (r : PAM M) := packF (CA 0 (CA 0 (CA 0 r)))

/-- Three shifts after F put the saved quantification in T and the old T in H. -/
theorem cmd_useQ (t h d w r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t,h,d,w,useC r⟩) (18, RepA ⟨QA d h,t,0,w,r⟩) := by
  have s0 := cmd_F t h d w (CA 0 (CA 0 (CA 0 r))) hw
  have s1 := cmd_sh' 0 (A16A 0 0 (h+d)) 0 (A7A 0 0 (h+d) 0) (CA (QA d h) (CA t w))
    (CA 0 (CA 0 r)) (CA_ne_zero (CA_ne_zero (CA_ne_zero hw)))
  have s2 := cmd_sh' (A16A 0 0 (h+d)) (A7A 0 0 (h+d) 0) 0 (QA d h) (CA t w)
    (CA 0 r) (CA_ne_zero (CA_ne_zero hw))
  have s3 := cmd_sh' (A7A 0 0 (h+d) 0) (QA d h) 0 t w r (CA_ne_zero hw)
  exact s0.trans (s1.trans (s2.trans s3))

def pullC (r : PAM M) := useC (CA 0 r)

theorem cmd_pull' (t h d z w r : PAM M) (hw : CA z w ≠ 0) :
    RH (18, RepA ⟨t,h,d,CA z w,pullC r⟩) (18, RepA ⟨t,z,0,w,r⟩) :=
  (cmd_useQ t h d (CA z w) (CA 0 r) hw).trans (cmd_sh' (QA d h) t 0 z w r hw)

end ConjectureMachines.Zf157.Arith
