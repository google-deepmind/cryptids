/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Marked

/-!
# Syntax of the codes of the machine

Four definable notions on codes, each given by a recipe:

* `Wf ma mb p`: `p` is built from `0`, the falsum, implications, quantifications at theorem
  labels different from `ma` and `mb`, and atoms `MA i j` with `i ≠ j`;
* `NF i p`: the index `i` does not occur free in `p`;
* `ren x t p`: the free occurrences of the index `x` in `p` replaced by `t`;
* `depth p`: the number of implications and quantifications of `p`.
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

/-! ## Indicators and selection by tag -/

open Classical in
/-- The indicator of a proposition. -/
def ind (p : Prop) : PAM M := if p then 1 else 0

open Classical in
theorem ind_eq_one {p : Prop} : (ind p : PAM M) = 1 ↔ p := by
  unfold ind
  by_cases h : p
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => absurd e ne01, fun hp => absurd hp h⟩

omit [PAModel M] in
open Classical in
theorem paFun_ind {k : ℕ} {p : (Fin k → PAM M) → Prop} (h : PADefN k p) :
    PAFunN k (fun xs => (ind (p xs) : PAM M)) := by
  unfold ind
  exact paFun_ite h (paFun_const 1) (paFun_const 0)

/-- Selection by the tag of a node. -/
def sel (t a b c d : PAM M) : PAM M :=
  if t = 0 then a else if t = 1 then b else if t = 2 then c else d

theorem sel0 (a b c d : PAM M) : sel 0 a b c d = a := ite_eq_left rfl

theorem sel1 (a b c d : PAM M) : sel 1 a b c d = b :=
  (ite_eq_right ne01.symm).trans (ite_eq_left rfl)

theorem sel2 (a b c d : PAM M) : sel 2 a b c d = c :=
  (ite_eq_right ne02.symm).trans ((ite_eq_right ne12.symm).trans (ite_eq_left rfl))

theorem sel3 (a b c d : PAM M) : sel 3 a b c d = d :=
  (ite_eq_right ne03.symm).trans ((ite_eq_right ne13.symm).trans (ite_eq_right ne23.symm))

theorem paFun_sel {k : ℕ} {t a b c d : (Fin k → PAM M) → PAM M} (ht : PAFunN k t)
    (ha : PAFunN k a) (hb : PAFunN k b) (hc : PAFunN k c) (hd : PAFunN k d) :
    PAFunN k (fun xs => sel (t xs) (a xs) (b xs) (c xs) (d xs)) := by
  unfold sel
  exact paFun_ite (paDef_eq ht (paFun_const 0)) ha
    (paFun_ite (paDef_eq ht (paFun_const 1)) hb
      (paFun_ite (paDef_eq ht (paFun_const 2)) hc hd))

/-! ## Theorem labels -/

theorem good_iff (z : PAM M) : Good z ↔ 4 ≤ z ∧ tagOf z = 0 ∧ fstOf z = sndOf z := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [IA_eq]
    obtain ⟨h4, ht, hf, hs⟩ := dec_cI d d
    exact ⟨h4, ht, hf.trans hs.symm⟩
  · rintro ⟨h4, ht, he⟩
    rcases code_shape h4 with ⟨a, b, rfl⟩ | ⟨x, a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · obtain ⟨_, _, hf, hs⟩ := dec_cI a b
      rw [hf, hs] at he
      subst he
      exact ⟨a, (IA_eq a a).symm⟩
    · exact absurd ((dec_cQ x a).2.1.symm.trans ht) ne01.symm
    · exact absurd ((dec_cM a b).2.1.symm.trans ht) ne02.symm
    · exact absurd ((dec_cE a b).2.1.symm.trans ht) ne03.symm

theorem paDef_good {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs => Good (f xs)) :=
  paDefN_congr (fun xs => (good_iff (f xs)).symm)
    (paDef_and (paDef_le (paFun_const 4) hf)
      (paDef_and (paDef_eq (paFun_tagOf hf) (paFun_const 0))
        (paDef_eq (paFun_fstOf hf) (paFun_sndOf hf))))

theorem good_I (d : PAM M) : Good (I d d) := ⟨d, rfl⟩

/-! ## Well-formed codes -/

/-- The recipe of `Wf`. -/
def wfRecipe (ma mb : PAM M) : Recipe M where
  base _ c := ind (c = 0 ∨ c = 2)
  node _ t u v ru rv := sel t (ind (ru = 1 ∧ rv = 1))
    (ind ((Good u ∧ u ≠ ma ∧ u ≠ mb) ∧ rv = 1)) (ind (u ≠ v)) 0
  dbase _ hg := paFun_ind (paDef_or (paDef_eq hg (paFun_const 0)) (paDef_eq hg (paFun_const 2)))
  dnode _ ht hu hv hru hrv := paFun_sel ht
    (paFun_ind (paDef_and (paDef_eq hru (paFun_const 1)) (paDef_eq hrv (paFun_const 1))))
    (paFun_ind (paDef_and (paDef_and (paDef_good hu)
      (paDef_and (paDef_not (paDef_eq hu (paFun_const ma)))
        (paDef_not (paDef_eq hu (paFun_const mb))))) (paDef_eq hrv (paFun_const 1))))
    (paFun_ind (paDef_not (paDef_eq hu hv))) (paFun_const 0)

/-- `p` is built from `0`, the falsum, implications, quantifications at theorem labels away
from `ma` and `mb`, and atoms `MA i j` with `i ≠ j`. -/
def Wf (ma mb p : PAM M) : Prop := (wfRecipe ma mb).eval 0 p = 1

variable {ma mb : PAM M}

theorem paDef_wf {k : ℕ} (ma mb : PAM M) {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs => Wf ma mb (f xs)) :=
  paDef_eq ((wfRecipe ma mb).defEval (paFun_const 0) hf) (paFun_const 1)

theorem wf_small {c : PAM M} (h : c < 4) : Wf ma mb c ↔ c = 0 ∨ c = F := by
  unfold Wf
  rw [Recipe.small _ _ h, DA_eq]
  exact ind_eq_one

theorem wf_zero : Wf ma mb (0 : PAM M) := (wf_small lt4_0).mpr (.inl rfl)

theorem wf_F : Wf ma mb F := (wf_small DA_lt4).mpr (.inr rfl)

theorem wf_I (a b : PAM M) : Wf ma mb (I a b) ↔ Wf ma mb a ∧ Wf ma mb b := by
  unfold Wf
  rw [Recipe.mI]
  exact (congrArg (· = 1) (sel0 _ _ _ _)).to_iff.trans (ind_eq_one.trans and_comm)

theorem wf_Q (z a : PAM M) :
    Wf ma mb (Q z a) ↔ (Good z ∧ z ≠ ma ∧ z ≠ mb) ∧ Wf ma mb a := by
  unfold Wf
  rw [Recipe.mQ]
  exact (congrArg (· = 1) (sel1 _ _ _ _)).to_iff.trans ind_eq_one

theorem wf_M (x y : PAM M) : Wf ma mb (L x y) ↔ x ≠ y := by
  unfold Wf
  rw [Recipe.mM]
  exact (congrArg (· = 1) (sel2 _ _ _ _)).to_iff.trans (ind_eq_one.trans ne_comm)

theorem wf_E (x y : PAM M) : ¬ Wf ma mb (E x y) := by
  unfold Wf
  rw [Recipe.mE]
  exact fun h => ne01 ((sel3 _ _ _ _).symm.trans h)

theorem Wf.imp {p q : PAM M} (hp : Wf ma mb p) (hq : Wf ma mb q) : Wf ma mb (I p q) :=
  (wf_I p q).mpr ⟨hp, hq⟩

theorem Wf.neg {p : PAM M} (hp : Wf ma mb p) : Wf ma mb (N p) := hp.imp wf_F

/-- A theorem label away from `ma` and `mb`. -/
def Lab (ma mb i : PAM M) : Prop := Good i ∧ i ≠ ma ∧ i ≠ mb

theorem Wf.box {p i : PAM M} (hp : Wf ma mb p) (hi : Lab ma mb i) : Wf ma mb (Q i p) :=
  (wf_Q i p).mpr ⟨hi, hp⟩

theorem Wf.and {p q : PAM M} (hp : Wf ma mb p) (hq : Wf ma mb q) : Wf ma mb (And p q) :=
  (hp.imp hq.neg).neg

theorem Wf.dia {p i : PAM M} (hp : Wf ma mb p) (hi : Lab ma mb i) : Wf ma mb (Dia i p) :=
  (hp.neg.box hi).neg

theorem wf_mem {i j : PAM M} (h : i ≠ j) : Wf ma mb (memF i j) := ((wf_M i j).mpr h).neg

/-! ## Indices that are not free -/

/-- The recipe of `NF`; its parameter is the index. -/
def nfRecipe : Recipe M where
  base _ _ := 1
  node i t u v ru rv := sel t (ind (ru = 1 ∧ rv = 1)) (ind (i = u ∨ rv = 1))
    (ind (i ≠ u ∧ i ≠ v)) 1
  dbase _ _ := paFun_const 1
  dnode hi ht hu hv hru hrv := paFun_sel ht
    (paFun_ind (paDef_and (paDef_eq hru (paFun_const 1)) (paDef_eq hrv (paFun_const 1))))
    (paFun_ind (paDef_or (paDef_eq hi hu) (paDef_eq hrv (paFun_const 1))))
    (paFun_ind (paDef_and (paDef_not (paDef_eq hi hu)) (paDef_not (paDef_eq hi hv))))
    (paFun_const 1)

/-- The index `i` is not free in `p`. -/
def NF (i p : PAM M) : Prop := (nfRecipe (M := M)).eval i p = 1

theorem paDef_nf {k : ℕ} {fi f : (Fin k → PAM M) → PAM M} (hi : PAFunN k fi)
    (hf : PAFunN k f) : PADefN k (fun xs => NF (fi xs) (f xs)) :=
  paDef_eq ((nfRecipe (M := M)).defEval hi hf) (paFun_const 1)

theorem nf_small (i : PAM M) {c : PAM M} (h : c < 4) : NF i c := by
  unfold NF
  rw [Recipe.small _ _ h]
  rfl

theorem nf_I (i a b : PAM M) : NF i (I a b) ↔ NF i a ∧ NF i b := by
  unfold NF
  rw [Recipe.mI]
  exact (congrArg (· = 1) (sel0 _ _ _ _)).to_iff.trans (ind_eq_one.trans and_comm)

theorem nf_Q (i z a : PAM M) : NF i (Q z a) ↔ i = z ∨ NF i a := by
  unfold NF
  rw [Recipe.mQ]
  exact (congrArg (· = 1) (sel1 _ _ _ _)).to_iff.trans ind_eq_one

theorem nf_M (i x y : PAM M) : NF i (L x y) ↔ i ≠ x ∧ i ≠ y := by
  unfold NF
  rw [Recipe.mM]
  exact (congrArg (· = 1) (sel2 _ _ _ _)).to_iff.trans (ind_eq_one.trans and_comm)

theorem nf_E (i x y : PAM M) : NF i (E x y) := by
  unfold NF
  rw [Recipe.mE]
  exact sel3 _ _ _ _

theorem nf_F (i : PAM M) : NF i F := nf_small i DA_lt4

theorem NF.imp {i p q : PAM M} (hp : NF i p) (hq : NF i q) : NF i (I p q) :=
  (nf_I i p q).mpr ⟨hp, hq⟩

theorem NF.neg {i p : PAM M} (hp : NF i p) : NF i (N p) := hp.imp (nf_F i)

theorem NF.box {i p : PAM M} (hp : NF i p) (j : PAM M) : NF i (Q j p) :=
  (nf_Q i j p).mpr (.inr hp)

theorem nf_box (i p : PAM M) : NF i (Q i p) := (nf_Q i i p).mpr (.inl rfl)

theorem NF.and {i p q : PAM M} (hp : NF i p) (hq : NF i q) : NF i (And p q) :=
  (hp.imp hq.neg).neg

theorem NF.dia {i p : PAM M} (hp : NF i p) (j : PAM M) : NF i (Dia j p) := (hp.neg.box j).neg

theorem nf_dia (i p : PAM M) : NF i (Dia i p) := (nf_box i _).neg

theorem nf_mem {i a b : PAM M} (ia : i ≠ a) (ib : i ≠ b) : NF i (memF a b) :=
  ((nf_M i a b).mpr ⟨ia, ib⟩).neg

/-- An index above a code is not free in it. -/
theorem nf_of_le {i p : PAM M} (h : p ≤ i) : NF i p := by
  have hd : PADef1 (fun c : PAM M => ∀ j : PAM M, c ≤ j → NF j c) :=
    ConjectureMachines.Zf157.Arith.paDef1_all (paDef_imp (paDef_le (paFun_proj 0) (paFun_proj 1))
      (paDef_nf (paFun_proj 1) (paFun_proj 0)))
  refine mcode_ind hd ?_ ?_ ?_ ?_ ?_ p i h
  · exact fun c hc j _ => nf_small j hc
  · exact fun a b ha hb j hj => (nf_I j a b).mpr
      ⟨ha j (le_trans (le_I_left a b) hj), hb j (le_trans (le_I_right a b) hj)⟩
  · exact fun d a _ ha j hj => (nf_Q j d a).mpr
      (.inr (ha j (le_trans (le_of_lt (lt_Q_body d a)) hj)))
  · exact fun x y j hj => (nf_M j x y).mpr
      ⟨ne_of_gt (lt_of_lt_of_le (lt_M_left x y) hj),
        ne_of_gt (lt_of_lt_of_le (lt_M_right x y) hj)⟩
  · exact fun x y j _ => nf_E j x y

/-! ## Depth -/

/-- The recipe of `depth`. -/
def depthRecipe : Recipe M where
  base _ _ := 0
  node _ t _ _ ru rv := sel t (rv + ru + 1) (rv + 1) 0 0
  dbase _ _ := paFun_const 0
  dnode _ ht _ _ hru hrv := paFun_sel ht (paFun_add (paFun_add hrv hru) (paFun_const 1))
    (paFun_add hrv (paFun_const 1)) (paFun_const 0) (paFun_const 0)

/-- The number of implications and quantifications. -/
def depth (p : PAM M) : PAM M := (depthRecipe (M := M)).eval 0 p

theorem paFun_depth {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => depth (f xs)) :=
  (depthRecipe (M := M)).defEval (paFun_const 0) hf

theorem depth_small {c : PAM M} (h : c < 4) : depth c = 0 := Recipe.small _ _ h

theorem depth_I (a b : PAM M) : depth (I a b) = depth a + depth b + 1 := by
  unfold depth
  rw [Recipe.mI]
  exact sel0 _ _ _ _

theorem depth_Q (z a : PAM M) : depth (Q z a) = depth a + 1 := by
  unfold depth
  rw [Recipe.mQ]
  exact sel1 _ _ _ _

theorem depth_M (x y : PAM M) : depth (L x y) = 0 := by
  unfold depth
  rw [Recipe.mM]
  exact sel2 _ _ _ _

theorem depth_E (x y : PAM M) : depth (E x y) = 0 := by
  unfold depth
  rw [Recipe.mE]
  exact sel3 _ _ _ _

/-! ## Renaming -/

/-- The recipe of `ren x t`. -/
def renRecipe (x t : PAM M) : Recipe M where
  base _ c := c
  node _ tg u v ru rv := sel tg (I rv ru) (if u = x then Q u v else Q u rv)
    (L (if v = x then t else v) (if u = x then t else u)) (E v u)
  dbase _ hg := hg
  dnode _ ht hu hv hru hrv := paFun_sel ht (paFun_IA hrv hru)
    (paFun_ite (paDef_eq hu (paFun_const x)) (paFun_QA hu hv) (paFun_QA hu hrv))
    (paFun_MA (paFun_ite (paDef_eq hv (paFun_const x)) (paFun_const t) hv)
      (paFun_ite (paDef_eq hu (paFun_const x)) (paFun_const t) hu))
    (paFun_EA hv hu)

/-- The free occurrences of the index `x` replaced by `t`. -/
def ren (x t p : PAM M) : PAM M := (renRecipe x t).eval 0 p

theorem paFun_ren (x t : PAM M) {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => ren x t (f xs)) :=
  (renRecipe x t).defEval (paFun_const 0) hf

theorem ren_small (x t : PAM M) {c : PAM M} (h : c < 4) : ren x t c = c :=
  Recipe.small _ _ h

theorem ren_I (x t a b : PAM M) : ren x t (I a b) = I (ren x t a) (ren x t b) := by
  unfold ren
  rw [Recipe.mI]
  exact sel0 _ _ _ _

theorem ren_Q (x t z a : PAM M) :
    ren x t (Q z a) = if z = x then Q z a else Q z (ren x t a) := by
  unfold ren
  rw [Recipe.mQ]
  exact sel1 _ _ _ _

theorem ren_M (x t a b : PAM M) :
    ren x t (L a b) = L (if a = x then t else a) (if b = x then t else b) := by
  unfold ren
  rw [Recipe.mM]
  exact sel2 _ _ _ _

theorem ren_E (x t a b : PAM M) : ren x t (E a b) = E a b := by
  unfold ren
  rw [Recipe.mE]
  exact sel3 _ _ _ _

/-- Renaming to an index above the code keeps it well-formed. -/
theorem wf_ren (x t : PAM M) {p : PAM M} (h : Wf ma mb p) (hlt : p < t) :
    Wf ma mb (ren x t p) := by
  have hd : PADef1 (fun c : PAM M => Wf ma mb c → c < t → Wf ma mb (ren x t c)) :=
    paDef_imp (paDef_wf ma mb (paFun_proj 0))
      (paDef_imp (paDef_lt (paFun_proj 0) (paFun_const t))
        (paDef_wf ma mb (paFun_ren x t (paFun_proj 0))))
  refine mcode_ind hd ?_ ?_ ?_ ?_ ?_ p h hlt
  · intro c hc hw _
    rw [ren_small x t hc]
    exact hw
  · intro a b ha hb hw hl
    obtain ⟨wa, wb⟩ := (wf_I a b).mp hw
    rw [ren_I]
    exact (wf_I _ _).mpr ⟨ha wa (lt_trans (lt_I_left a b) hl),
      hb wb (lt_trans (lt_I_right a b) hl)⟩
  · intro z a _ ha hw hl
    rw [ren_Q]
    split
    · exact hw
    · obtain ⟨wz, wa⟩ := (wf_Q z a).mp hw
      exact (wf_Q _ _).mpr ⟨wz, ha wa (lt_trans (lt_Q_body z a) hl)⟩
  · intro a b hw hl
    have hab : a ≠ b := (wf_M a b).mp hw
    have hat : a ≠ t := ne_of_lt (lt_trans (lt_M_left a b) hl)
    have hbt : b ≠ t := ne_of_lt (lt_trans (lt_M_right a b) hl)
    rw [ren_M, wf_M]
    by_cases hax : a = x
    · rw [ite_eq_left hax, ite_eq_right (fun hbx => hab (hax.trans hbx.symm))]
      exact Ne.symm hbt
    · rw [ite_eq_right hax]
      by_cases hbx : b = x
      · rw [ite_eq_left hbx]
        exact hat
      · rw [ite_eq_right hbx]
        exact hab
  · intro a b hw
    exact absurd hw (wf_E a b)

theorem depth_ren (x t p : PAM M) : depth (ren x t p) = depth p := by
  have hd : PADef1 (fun c : PAM M => depth (ren x t c) = depth c) :=
    paDef_eq (paFun_depth (paFun_ren x t (paFun_proj 0))) (paFun_depth (paFun_proj 0))
  refine mcode_ind hd ?_ ?_ ?_ ?_ ?_ p
  · intro c hc
    rw [ren_small x t hc]
  · intro a b ha hb
    rw [ren_I, depth_I, depth_I, ha, hb]
  · intro z a _ ha
    rw [ren_Q]
    split
    · rfl
    · rw [depth_Q, depth_Q, ha]
  · intro a b
    rw [ren_M, depth_M, depth_M]
  · intro a b
    rw [ren_E]

/-- An index different from the new name that was the renamed one, or was not free, is not
free after renaming. -/
theorem nf_ren (x t : PAM M) {i : PAM M} (it : i ≠ t) (p : PAM M) (h : i = x ∨ NF i p) :
    NF i (ren x t p) := by
  have hd : PADef1 (fun c : PAM M => (i = x ∨ NF i c) → NF i (ren x t c)) :=
    paDef_imp (paDef_or (paDef_eq (paFun_const i) (paFun_const x))
      (paDef_nf (paFun_const i) (paFun_proj 0)))
      (paDef_nf (paFun_const i) (paFun_ren x t (paFun_proj 0)))
  refine mcode_ind hd ?_ ?_ ?_ ?_ ?_ p h
  · intro c hc _
    rw [ren_small x t hc]
    exact nf_small i hc
  · intro a b ha hb hh
    rw [ren_I]
    exact (nf_I _ _ _).mpr
      ⟨ha (hh.imp_right fun n => ((nf_I i a b).mp n).1),
        hb (hh.imp_right fun n => ((nf_I i a b).mp n).2)⟩
  · intro z a _ ha hh
    rw [ren_Q]
    split
    · next hz =>
      rcases hh with rfl | n
      · exact (nf_Q _ _ _).mpr (.inl hz.symm)
      · exact n
    · rcases hh with rfl | n
      · exact (nf_Q _ _ _).mpr (.inr (ha (.inl rfl)))
      · rcases (nf_Q i z a).mp n with e | n'
        · exact (nf_Q _ _ _).mpr (.inl e)
        · exact (nf_Q _ _ _).mpr (.inr (ha (.inr n')))
  · intro a b hh
    rw [ren_M, nf_M]
    constructor
    · by_cases hax : a = x
      · rw [ite_eq_left hax]
        exact it
      · rw [ite_eq_right hax]
        rcases hh with rfl | n
        · exact Ne.symm hax
        · exact ((nf_M i a b).mp n).1
    · by_cases hbx : b = x
      · rw [ite_eq_left hbx]
        exact it
      · rw [ite_eq_right hbx]
        rcases hh with rfl | n
        · exact Ne.symm hbx
        · exact ((nf_M i a b).mp n).2
  · intro a b _
    rw [ren_E]
    exact nf_E i a b

end ConjectureMachines.Semantics.PA.Zf157
