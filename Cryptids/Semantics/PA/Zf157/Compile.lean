/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Cmd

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


/-! ## The predicate -/

def Mk0 (w l v r : PAM M) : Prop :=
  RH (18, mk8 w 0 0 l 0 0 0 0) (18, mk8 w 0 v r 0 0 0 0)

def Mk1 (l v r : PAM M) : Prop := ∀ w, w ≠ 0 → Mk0 w l v r

/-- `v` can be produced in `t` from the start memory on any nonempty stack, leaving the stack as
it was. -/
def MakesA (v : PAM M) : Prop := ∀ r, ∃ l, Mk1 l v r

theorem paDef_Mk0 {k : ℕ} {fw fl fv fr : (Fin k → PAM M) → PAM M} (hw : PAFunN k fw)
    (hl : PAFunN k fl) (hv : PAFunN k fv) (hr : PAFunN k fr) :
    PADefN k (fun xs => Mk0 (fw xs) (fl xs) (fv xs) (fr xs)) :=
  paDef_RH 18 18
    (f := fun r (xs : Fin k → PAM M) => mk8 (fw xs) 0 0 (fl xs) 0 0 0 0 r)
    (g := fun r (xs : Fin k → PAM M) => mk8 (fw xs) 0 (fv xs) (fr xs) 0 0 0 0 r)
    (paFun_mk8 hw (paFun_const 0) (paFun_const 0) hl (paFun_const 0) (paFun_const 0)
      (paFun_const 0) (paFun_const 0))
    (paFun_mk8 hw (paFun_const 0) hv hr (paFun_const 0) (paFun_const 0)
      (paFun_const 0) (paFun_const 0))

theorem paDef_Mk1 {k : ℕ} {fl fv fr : (Fin k → PAM M) → PAM M}
    (hl : PAFunN k fl) (hv : PAFunN k fv) (hr : PAFunN k fr) :
    PADefN k (fun xs => Mk1 (fl xs) (fv xs) (fr xs)) :=
  paDef_all' (Q := fun xs w => w ≠ 0 → Mk0 w (fl xs) (fv xs) (fr xs))
    (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last k)) (paFun_const 0)))
      (paDef_Mk0 (paFun_proj (Fin.last k)) (paFun_weaken hl) (paFun_weaken hv)
        (paFun_weaken hr)))

theorem paDef_MakesA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs => MakesA (f xs)) :=
  paDef_all' (Q := fun xs r => ∃ l, Mk1 l (f xs) r)
    (paDef_ex' (Q := fun (zs : Fin (k + 1) → PAM M) l =>
        Mk1 l (f (Fin.init zs)) (zs (Fin.last k)))
      (paDef_Mk1 (paFun_proj (Fin.last (k + 1))) (paFun_weaken (paFun_weaken hf))
        (paFun_weaken (paFun_proj (Fin.last k)))))

omit [PAModel M] in
/-- Introduction in terms of the states at site 18. -/
theorem Mk1.intro {l v r : PAM M}
    (h : ∀ w, w ≠ 0 → RH (18, RepA ⟨0, 0, 0, w, l⟩) (18, RepA ⟨v, 0, 0, w, r⟩)) :
    Mk1 l v r := h

omit [PAModel M] in
theorem Mk1.run {l v r : PAM M} (h : Mk1 l v r) {w : PAM M} (hw : w ≠ 0) :
    RH (18, RepA ⟨0, 0, 0, w, l⟩) (18, RepA ⟨v, 0, 0, w, r⟩) := h w hw

/-! ## Closure under the rules -/


theorem makes_zero : MakesA (0 : PAM M) := by
  intro r
  exact ⟨r, Mk1.intro fun _ _ => .inr (R.refl _ (show 18 < z157Len by decide))⟩

theorem makes_gen (i : PAM M) {a : PAM M} (ha : MakesA a) : MakesA (QA i a) := by
  intro r
  obtain ⟨l, hl⟩ := ha (setC i (useC r))
  refine ⟨l, Mk1.intro fun w hw => ?_⟩
  exact (hl.run hw).trans ((cmd_set a 0 0 w i (useC r) hw).trans (cmd_useQ 0 a i w r hw))

/-- Drop three cells, keeping T, clearing D and placing the third cell in H. -/
def pull3 (r : PAM M) := pullC (pullC (pullC r))

theorem drop3 (t h d u v z w r : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨t,h,d,CA u (CA v (CA z w)),pull3 r⟩) (18, RepA ⟨t,z,0,w,r⟩) :=
  (cmd_pull' t h d u (CA v (CA z w)) (pullC (pullC r))
    (CA_ne_zero (CA_ne_zero (CA_ne_zero hw)))).trans
    ((cmd_pull' t u 0 v (CA z w) (pullC r) (CA_ne_zero (CA_ne_zero hw))).trans
      (cmd_pull' t v 0 z w r (CA_ne_zero hw)))

theorem makes_mp {a b : PAM M} (hab : MakesA (IA a b)) (ha : MakesA a) : MakesA b := by
  intro r
  obtain ⟨l₂, hl₂⟩ := ha (pull3 (CA 1 (CA b r)))
  obtain ⟨l, hl⟩ := hab (packV l₂)
  refine ⟨l, Mk1.intro fun w hw => ?_⟩
  have h1 := (hl.run hw).trans (cmd_V (IA a b) 0 0 w l₂ hw)
  have h2 := hl₂.run (saveA_ne_zero (t := IA a b) (h := 0) (d := 0) hw)
  have h3 := drop3 a 0 0 (A7A 0 0 (0+0) 0) (QA 0 0) (IA a b) w (CA 1 (CA b r)) hw
  have h4 := cmd_mp a (IA a b) 0 w b r hw
  rw [zero_add, ite_eq_left rfl] at h4
  exact h1.trans (h2.trans (h3.trans h4))

/-- Load h, then use the two fields j and x to generate d=j+x. -/
def startAx (a h j x s : PAM M) := setC h (CA (a+2) (CA j (CA x s)))

theorem start_ax (a h j x s w : PAM M) (hw : w ≠ 0) :
    RH (18, RepA ⟨0,0,0,w,startAx a h j x s⟩)
      (18, RepA (axNext 0 0 h w (CA j (CA x s)) a)) :=
  (cmd_set 0 0 0 w h (CA (a+2) (CA j (CA x s))) hw).trans
    (((round_tag 0 0 h w (a+2) (CA j (CA x s)) hw).2.2 a rfl).rh)

def axTail (a d h j w : PAM M) :=
  CA (A7A a d h j) (CA (QA h 0) (CA 0 w))

theorem axTail_nz (a d h j : PAM M) {w : PAM M} (hw : w ≠ 0) :
    axTail a d h j w ≠ 0 := CA_ne_zero (CA_ne_zero (CA_ne_zero hw))

theorem emit_G (a h j x r w : PAM M) (hw : w ≠ 0) (hah : a ≠ h) (had : a ≠ j + x) :
    RH (18, RepA ⟨0,0,0,w,startAx a h j x r⟩)
      (18, RepA ⟨0,GA a (j+x) h,0,CA (A16A a (j+x) h) (axTail a (j+x) h j w),r⟩) := by
  have hs := start_ax a h j x r w hw
  rw [axNext_miss 0 0 h w j x r a (by rwa [zero_add]) had, zero_add] at hs
  exact hs

/-- In the two collision cases precompensate the cursor. Otherwise discard G by a shift. -/
theorem emit_pair (a h j x r : PAM M) :
    ∃ l t' d', ∀ w, w ≠ 0 → RH (18, RepA ⟨0,0,0,w,l⟩)
      (18, RepA ⟨t',A16A a (j+x) h,d',axTail a (j+x) h j w,r⟩) := by
  by_cases ah : a = h
  · refine ⟨startAx a h j x (hitS a r), 0, j+x+(a+1), fun w hw => ?_⟩
    have hs := start_ax a h j x (hitS a r) w hw
    have eq : axNext 0 0 h w (CA j (CA x (hitS a r))) a =
        ⟨0,A16A a (j+x) h,j+x+(a+1),axTail a (j+x) h j w,r⟩ := by
      simp only [axNext, axStack, axTail, UA_CA, zero_add, ite_eq_left ah, hitS_eq]
    rw [eq] at hs
    exact hs
  by_cases ad : a = j+x
  · refine ⟨startAx a h j x (CA (a+1) r), 0, a+1, fun w hw => ?_⟩
    have hs := start_ax a h j x (CA (a+1) r) w hw
    have eq : axNext 0 0 h w (CA j (CA x (CA (a+1) r))) a =
        ⟨0,A16A a (j+x) h,a+1,axTail a (j+x) h j w,r⟩ := by
      simp only [axNext, axStack, axTail, UA_CA, zero_add, ite_eq_right ah, ite_eq_left ad]
    rw [eq] at hs
    exact hs
  · refine ⟨startAx a h j x (CA 0 r), GA a (j+x) h, 0, fun w hw => ?_⟩
    exact (emit_G a h j x (CA 0 r) w hw ah ad).trans
      (cmd_sh' 0 (GA a (j+x) h) 0 (A16A a (j+x) h) _ r
        (CA_ne_zero (axTail_nz a (j+x) h j hw)))

theorem makes_a16 (a d h : PAM M) : MakesA (A16A a d h) := by
  intro r
  obtain ⟨l,t,b,hp⟩ := emit_pair a h 0 d (CA 0 (pullC (pullC r)))
  rw [zero_add] at hp
  refine ⟨l, Mk1.intro fun w hw => ?_⟩
  have s1 := cmd_sh' t (A16A a d h) b (A7A a d h 0) (CA (QA h 0) (CA 0 w))
    (pullC (pullC r)) (axTail_nz a d h 0 hw)
  have s2 := cmd_pull' (A16A a d h) (A7A a d h 0) b (QA h 0) (CA 0 w) (pullC r)
    (CA_ne_zero (CA_ne_zero hw))
  have s3 := cmd_pull' (A16A a d h) (QA h 0) 0 0 w r (CA_ne_zero hw)
  exact (hp w hw).trans (s1.trans (s2.trans s3))

theorem makes_a7 (a d h j : PAM M) (hj : j ≤ d) : MakesA (A7A a d h j) := by
  intro r
  obtain ⟨x, rfl⟩ := hj
  obtain ⟨l,t,b,hp⟩ := emit_pair a h j x (CA 0 (CA 0 (pullC r)))
  refine ⟨l, Mk1.intro fun w hw => ?_⟩
  have s1 := cmd_sh' t (A16A a (j+x) h) b (A7A a (j+x) h j) (CA (QA h 0) (CA 0 w))
    (CA 0 (pullC r)) (axTail_nz a (j+x) h j hw)
  have s2 := cmd_sh' (A16A a (j+x) h) (A7A a (j+x) h j) b (QA h 0) (CA 0 w)
    (pullC r) (CA_ne_zero (CA_ne_zero hw))
  have s3 := cmd_pull' (A7A a (j+x) h j) (QA h 0) b 0 w r (CA_ne_zero hw)
  exact (hp w hw).trans (s1.trans (s2.trans s3))

theorem makes_g (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) : MakesA (GA a d h) := by
  intro r
  refine ⟨startAx a h 0 d (CA 0 (pull3 r)), Mk1.intro fun w hw => ?_⟩
  have s0 := emit_G a h 0 d (CA 0 (pull3 r)) w hw hah (by rwa [zero_add])
  rw [zero_add] at s0
  have s1 := cmd_sh' 0 (GA a d h) 0 (A16A a d h) (axTail a d h 0 w)
    (pull3 r) (CA_ne_zero (axTail_nz a d h 0 hw))
  have s2 := drop3 (GA a d h) (A16A a d h) 0 (A7A a d h 0) (QA h 0) 0 w r hw
  exact s0.trans (s1.trans s2)

theorem makesRules : RawRules (MakesA (M := M)) where
  defP := paDef_MakesA
  zero := makes_zero
  mp := makes_mp
  gen := makes_gen
  a16 := makes_a16
  a7 := makes_a7
  g := makes_g

def FatalA (u : PAM M) : Prop :=
  ∀ t h d w : PAM M, w ≠ 0 → Hlt (18, RepA ⟨t, h, d, w, u⟩)

theorem fatal_of_makes (h1 : MakesA (1 : PAM M)) : ∃ u : PAM M, 2 ≤ u ∧ FatalA u := by
  obtain ⟨l, hl⟩ := h1 (CA 0 4)
  refine ⟨packV l, ?_, ?_⟩
  · unfold packV packF
    rw [zero_add]
    exact le_CA_left _ _
  · intro t h d w hw
    have n0 : saveA t h d w ≠ 0 := saveA_ne_zero hw
    exact ((cmd_V t h d w l hw).trans (hl.run n0)).hlt
      (cmd_sh_halt 1 0 0 _ 4 n0 (add_zero 1))

end ConjectureMachines.Zf157.Arith
