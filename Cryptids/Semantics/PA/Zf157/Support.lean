/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Syntax

/-!
# Renaming an index by a copy

Under a guard `e` that implies an incidence `Inc ma mb` and makes two indices `x` and `y` have
the same incidences, a well-formed code and its renaming from `x` to `y` are equivalent.  The
statement is about theorems of the calculus, so that it can be proved by induction on the code
inside the model.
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

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA RawRules)

local notation "I" => IA
local notation "Q" => QA
local notation "L" => MA
local notation "E" => EA
local notation "F" => (DA : PAM M)
local notation "N" => NA

variable {P : PAM M → Prop}

/-- Under `e` the codes `a` and `b` are equivalent. -/
def Agree (P : PAM M → Prop) (e a b : PAM M) : Prop := P (I e (I a b)) ∧ P (I e (I b a))

/-- Under `e` the incidence `Inc ma mb` holds and `x`, `y` have the same atoms. -/
def Support (P : PAM M → Prop) (ma mb x y e : PAM M) : Prop :=
  P (I e (memF ma mb)) ∧ ∀ u, u ≠ x → u ≠ y →
    Agree P e (L x u) (L y u) ∧ Agree P e (L u x) (L u y)

theorem paDef_agree (r : RawRules P) {k : ℕ} {e a b : (Fin k → PAM M) → PAM M}
    (he : PAFunN k e) (ha : PAFunN k a) (hb : PAFunN k b) :
    PADefN k (fun xs => Agree P (e xs) (a xs) (b xs)) :=
  paDef_and (r.defP (paFun_IA he (paFun_IA ha hb))) (r.defP (paFun_IA he (paFun_IA hb ha)))

theorem paDef_support (r : RawRules P) (ma mb x y : PAM M) {k : ℕ}
    {e : (Fin k → PAM M) → PAM M} (he : PAFunN k e) :
    PADefN k (fun xs => Support P ma mb x y (e xs)) := by
  have u := paFun_proj (M := M) (Fin.last k)
  have eh := paFun_weaken he
  refine paDef_and (r.defP (paFun_IA he (paFun_const (memF ma mb)))) ?_
  refine ConjectureMachines.Zf157.Arith.paDef_all' ?_
  exact paDef_imp (paDef_not (paDef_eq u (paFun_const x)))
    (paDef_imp (paDef_not (paDef_eq u (paFun_const y))) (paDef_and
      (paDef_agree r eh (paFun_MA (paFun_const x) u) (paFun_MA (paFun_const y) u))
      (paDef_agree r eh (paFun_MA u (paFun_const x)) (paFun_MA u (paFun_const y)))))

theorem agree_iff (r : RawRules P) {e a b : PAM M} :
    Agree P e a b ↔ ∀ w : World P, w.has e → (w.has a ↔ w.has b) := by
  constructor
  · exact fun h w he => ⟨w.mp (w.mp (w.thm h.1) he), w.mp (w.mp (w.thm h.2) he)⟩
  · exact fun h =>
      ⟨rawValid r fun w => (tI r w _ _).mpr fun he => (tI r w _ _).mpr (h w he).mp,
        rawValid r fun w => (tI r w _ _).mpr fun he => (tI r w _ _).mpr (h w he).mpr⟩

theorem support_iff (r : RawRules P) {ma mb e x y : PAM M} (mab : ma ≠ mb) :
    Support P ma mb x y e ↔ ∀ w : World P, w.has e → Inc ma mb w ∧ ∀ u, u ≠ x → u ≠ y →
      (Inc x u w ↔ Inc y u w) ∧ (Inc u x w ↔ Inc u y w) := by
  constructor
  · rintro ⟨hm, h⟩ w he
    refine ⟨(tMem r mab w).mp (w.mp (w.thm hm) he), fun u ux uy => ?_⟩
    obtain ⟨f, g⟩ := h u ux uy
    have f' := (agree_iff r).mp f w he
    have g' := (agree_iff r).mp g w he
    exact ⟨and_congr ⟨fun _ => Ne.symm uy, fun _ => Ne.symm ux⟩ (not_congr f'),
      and_congr ⟨fun _ => uy, fun _ => ux⟩ (not_congr g')⟩
  · intro h
    refine ⟨rawValid r fun w => (tI r w _ _).mpr fun he => (tMem r mab w).mpr (h w he).1,
      fun u ux uy => ⟨(agree_iff r).mpr fun w he => ?_, (agree_iff r).mpr fun w he => ?_⟩⟩
    · rw [tL (Ne.symm ux), tL (Ne.symm uy)]
      exact not_congr ((h w he).2 u ux uy).1
    · rw [tL ux, tL uy]
      exact not_congr ((h w he).2 u ux uy).2

/-- `x` is a copy of `y`, `x` holds, and the incidence `Inc ma mb` holds. -/
def bond (ma mb x y : PAM M) : PAM M := And (And (eqF x y) x) (memF ma mb)

theorem bond_iff (r : RawRules P) {ma mb x y : PAM M} (mab : ma ≠ mb) (xy : x ≠ y)
    (w : World P) : w.has (bond ma mb x y) ↔ (Cp x y w ∧ w.has x) ∧ Inc ma mb w := by
  unfold bond
  rw [tAnd r, tAnd r, tEq r xy, tMem r mab]

theorem support_copy (r : RawRules P) {ma mb x y : PAM M} (mab : ma ≠ mb) (xy : x ≠ y)
    (xa : x ≠ ma) (xb : x ≠ mb) : Support P ma mb x y (bond ma mb x y) := by
  refine (support_iff r mab).mpr fun w h => ?_
  obtain ⟨⟨e, g⟩, m⟩ := (bond_iff r mab xy w).mp h
  exact ⟨m, fun u ux uy => bilateral r ux uy e g xa xb m⟩

theorem support_back (r : RawRules P) {ma mb x y : PAM M} (mab : ma ≠ mb) (xy : x ≠ y)
    (ya : y ≠ ma) (yb : y ≠ mb) : Support P ma mb x y (bond ma mb y x) := by
  refine (support_iff r mab).mpr fun w h => ?_
  obtain ⟨⟨e, g⟩, m⟩ := (bond_iff r mab (Ne.symm xy) w).mp h
  refine ⟨m, fun u ux uy => ?_⟩
  have p := bilateral r uy ux e g ya yb m
  exact ⟨p.1.symm, p.2.symm⟩

/-- The support is kept one step along a theorem label. -/
theorem support_dia (r : RawRules P) {ma mb x y i e : PAM M} (mab : ma ≠ mb) (ix : i ≠ x)
    (iy : i ≠ y) (gi : Good i) (ia : i ≠ ma) (ib : i ≠ mb) (h : Support P ma mb x y e) :
    Support P ma mb x y (Dia i e) := by
  have hs := (support_iff r mab).mp h
  refine (support_iff r mab).mpr fun v hv => ?_
  obtain ⟨w, vw, ew⟩ := (tDia r v i e).mp hv
  have mv : Inc ma mb v := (inc_move r ia ib vw gi).mpr (hs w ew).1
  refine ⟨mv, fun u ux uy => ?_⟩
  by_cases ui : u = i
  · subst ui
    obtain ⟨z, hz, ez⟩ := fresh r (Dia u e) [x, y, u, ma, mb]
    have zx : z ≠ x := ne_of_gt (hz x (by simp))
    have zy : z ≠ y := ne_of_gt (hz y (by simp))
    have zu : z ≠ u := ne_of_gt (hz u (by simp))
    have za : z ≠ ma := ne_of_gt (hz ma (by simp))
    have zb : z ≠ mb := ne_of_gt (hz mb (by simp))
    obtain ⟨t, vt, et⟩ := copy r u z mv
    have zv := (ez v).mpr hv
    obtain ⟨zt, mt⟩ := active r za zb vt zv mv
    obtain ⟨s, ts, es⟩ := (tDia r t u e).mp ((ez t).mp zt)
    obtain ⟨xz, yz⟩ := (hs s es).2 z zx zy
    have bx := bilateral r ix.symm zx.symm et (good_has r gi t) ia ib mt
    have b_y := bilateral r iy.symm zy.symm et (good_has r gi t) ia ib mt
    have l := (inc_move r ix zu.symm ts gi).trans (xz.trans (inc_move r iy zu.symm ts gi).symm)
    have dd := (inc_move r zu.symm ix ts gi).trans (yz.trans (inc_move r zu.symm iy ts gi).symm)
    exact ⟨(inc_move_active r zx zu vt zv zt).trans (bx.2.trans
        (l.trans (b_y.2.symm.trans (inc_move_active r zy zu vt zv zt).symm))),
      (inc_move_active r zu zx vt zv zt).trans (bx.1.trans
        (dd.trans (b_y.1.symm.trans (inc_move_active r zu zy vt zv zt).symm)))⟩
  · obtain ⟨l, dd⟩ := (hs w ew).2 u ux uy
    exact ⟨(inc_move r ix (Ne.symm ui) vw gi).trans
        (l.trans (inc_move r iy (Ne.symm ui) vw gi).symm),
      (inc_move r (Ne.symm ui) ix vw gi).trans
        (dd.trans (inc_move r (Ne.symm ui) iy vw gi).symm)⟩

/-! ## Congruence of renaming -/

theorem agree_refl (r : RawRules P) (e a : PAM M) : Agree P e a a :=
  (agree_iff r).mpr fun _ _ => Iff.rfl

theorem agree_imp (r : RawRules P) {e a b c d : PAM M} (h : Agree P e a c)
    (j : Agree P e b d) : Agree P e (I a b) (I c d) := by
  refine (agree_iff r).mpr fun w g => ?_
  rw [tI r, tI r]
  exact imp_congr ((agree_iff r).mp h w g) ((agree_iff r).mp j w g)

theorem agree_box (r : RawRules P) {e a b i : PAM M} (h : Agree P (Dia i e) a b) :
    Agree P e (Q i a) (Q i b) := by
  refine (agree_iff r).mpr fun w g => ?_
  rw [tQ r, tQ r]
  exact forall_congr' fun v => imp_congr_right fun t =>
    (agree_iff r).mp h v ((tDia r v i e).mpr ⟨w, acc_symm r t, g⟩)

/-- Under a guard supporting `x` and `t`, a well-formed code below `t` is equivalent to its
renaming from `x` to `t`. -/
theorem ren_cong (r : RawRules P) {ma mb : PAM M} (mab : ma ≠ mb) (x t a e : PAM M)
    (ha : Wf ma mb a) (ht : a < t) (he : Support P ma mb x t e) :
    Agree P e a (ren x t a) := by
  have hd : PADef1 (fun c : PAM M => Wf ma mb c → c < t →
      ∀ H, Support P ma mb x t H → Agree P H c (ren x t c)) := by
    have h2 : PADef1 (fun c : PAM M => ∀ H, Support P ma mb x t H → Agree P H c (ren x t c)) :=
      ConjectureMachines.Zf157.Arith.paDef1_all (paDef_imp (paDef_support r ma mb x t (paFun_proj
          1))
        (paDef_agree r (paFun_proj 1) (paFun_proj 0) (paFun_ren x t (paFun_proj 0))))
    exact paDef_imp (paDef_wf ma mb (paFun_proj 0))
      (paDef_imp (paDef_lt (paFun_proj 0) (paFun_const t)) h2)
  refine mcode_ind hd ?_ ?_ ?_ ?_ ?_ a ha ht e he
  · intro c hc _ _ H _
    rw [ren_small x t hc]
    exact agree_refl r _ _
  · intro b c ib ic hw hl H hH
    obtain ⟨wb, wc⟩ := (wf_I b c).mp hw
    rw [ren_I]
    exact agree_imp r (ib wb (lt_trans (lt_I_left b c) hl) H hH)
      (ic wc (lt_trans (lt_I_right b c) hl) H hH)
  · intro z c _ ic hw hl H hH
    rw [ren_Q]
    split
    · exact agree_refl r _ _
    · next hz =>
      obtain ⟨⟨gz, za, zb⟩, wc⟩ := (wf_Q z c).mp hw
      have hzt : z ≠ t := ne_of_lt (lt_trans (lt_Q_idx z c) hl)
      exact agree_box r (ic wc (lt_trans (lt_Q_body z c) hl) (Dia z H)
        (support_dia r mab hz hzt gz za zb hH))
  · intro i j hw hl H hH
    have hij : i ≠ j := (wf_M i j).mp hw
    have hit : i ≠ t := ne_of_lt (lt_trans (lt_M_left i j) hl)
    have hjt : j ≠ t := ne_of_lt (lt_trans (lt_M_right i j) hl)
    rw [ren_M]
    by_cases hi : i = x
    · subst hi
      rw [ite_eq_left rfl, ite_eq_right hij.symm]
      exact (hH.2 j hij.symm hjt).1
    · rw [ite_eq_right hi]
      by_cases hj : j = x
      · subst hj
        rw [ite_eq_left rfl]
        exact (hH.2 i hi hit).2
      · rw [ite_eq_right hj]
        exact agree_refl r _ _
  · intro i j hw
    exact absurd hw (wf_E i j)

theorem via_copy (r : RawRules P) {ma mb x t a : PAM M} {w : World P} (mab : ma ≠ mb)
    (ha : Wf ma mb a) (ht : a < t) (xt : x ≠ t) (xa : x ≠ ma) (xb : x ≠ mb) (e : Cp x t w)
    (g : w.has x) (m : Inc ma mb w) : w.has a ↔ w.has (ren x t a) :=
  (agree_iff r).mp (ren_cong r mab x t a _ ha ht (support_copy r mab xt xa xb)) w
    ((bond_iff r mab xt w).mpr ⟨⟨e, g⟩, m⟩)

theorem via_back (r : RawRules P) {ma mb x t a : PAM M} {w : World P} (mab : ma ≠ mb)
    (ha : Wf ma mb a) (ht : a < t) (xt : x ≠ t) (ta : t ≠ ma) (tb : t ≠ mb) (e : Cp t x w)
    (g : w.has t) (m : Inc ma mb w) : w.has a ↔ w.has (ren x t a) :=
  (agree_iff r).mp (ren_cong r mab x t a _ ha ht (support_back r mab xt ta tb)) w
    ((bond_iff r mab (Ne.symm xt) w).mpr ⟨⟨e, g⟩, m⟩)

end ConjectureMachines.Semantics.PA.Zf157
