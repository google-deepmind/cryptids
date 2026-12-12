/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Hull
public import Cryptids.Semantics.PA.Zf173.Link4

/-!
# The calculus `C_NEQ + G_B2` inside the calculus of the 157-state machine

A code of `C_NEQ + G_B2` is translated to a code of the machine: the variable `x` becomes the
theorem label `idx x`, a membership atom becomes the atom of the machine with exchanged
arguments, a comparison atom becomes the failure of a test of indistinguishability.  The
translation of every theorem of `C_NEQ + G_B2` holds at every marked world, hence its
implication from the mark is a theorem of the machine.  The induction runs over the coded
proof inside the model; the worlds are used only to show that a definable set is closed under
the rules.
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
local notation "F" => (DA : PAM M)
local notation "N" => NA

variable {P : PAM M → Prop}

/-! ## Labels -/

/-- The label of the variable `m`. -/
def idx (m : PAM M) : PAM M := I (Q m 0) (Q m 0)

/-- The four fixed labels. -/
def nm (k : PAM M) : PAM M := I (I k k) (I k k)

theorem good_idx (m : PAM M) : Good (idx m) := ⟨_, rfl⟩

theorem good_nm (k : PAM M) : Good (nm k) := ⟨_, rfl⟩

theorem idx_inj {a b : PAM M} (h : idx a = idx b) : a = b := (Q_inj (I_inj h).1).1

theorem idx_ne {a b : PAM M} (h : a ≠ b) : idx a ≠ idx b := fun e => h (idx_inj e)

theorem nm_inj {a b : PAM M} (h : nm a = nm b) : a = b := (I_inj (I_inj h).1).1

theorem nm_ne {a b : PAM M} (h : a ≠ b) : nm a ≠ nm b := fun e => h (nm_inj e)

theorem idx_ne_nm (m k : PAM M) : idx m ≠ nm k := fun h => I_ne_Q _ _ _ _ (I_inj h).1.symm

theorem paFun_idx {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => idx (f xs)) :=
  paFun_IA (paFun_QA hf (paFun_const 0)) (paFun_QA hf (paFun_const 0))

/-- The two labels of the mark, the label of its negative part, and the label of the test. -/
abbrev l0 : PAM M := nm 0
abbrev l1 : PAM M := nm 1
abbrev l2 : PAM M := nm 2
abbrev l3 : PAM M := nm 3

theorem names : Names (l0 : PAM M) l1 l2 :=
  ⟨good_nm 0, good_nm 1, good_nm 2, nm_ne ne01, nm_ne ne02, nm_ne ne12⟩

theorem l01 : (l0 : PAM M) ≠ l1 := nm_ne ne01

theorem lab_idx (m : PAM M) : Lab (l0 : PAM M) l1 (idx m) :=
  ⟨good_idx m, idx_ne_nm m 0, idx_ne_nm m 1⟩

theorem lab_l3 : Lab (l0 : PAM M) l1 l3 := ⟨good_nm 3, nm_ne ne03.symm, nm_ne ne13.symm⟩

theorem idx_ne_l3 (m : PAM M) : idx m ≠ l3 := idx_ne_nm m 3

/-! ## The test of indistinguishability -/

/-- At every `l3`-successor, the incidences of `x` with `l3` are incidences of `y`. -/
def tester (x y : PAM M) : PAM M :=
  Q l3 (And (I (memF x l3) (memF y l3)) (I (memF l3 x) (memF l3 y)))

theorem paFun_NA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => N (f xs)) := paFun_IA hf (paFun_const DA)

theorem paFun_memF {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f)
    (hg : PAFunN k g) : PAFunN k (fun xs => memF (f xs) (g xs)) := paFun_NA (paFun_MA hf hg)

theorem paFun_And {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f)
    (hg : PAFunN k g) : PAFunN k (fun xs => And (f xs) (g xs)) :=
  paFun_NA (paFun_IA hf (paFun_NA hg))

theorem paFun_tester {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f)
    (hg : PAFunN k g) : PAFunN k (fun xs => tester (f xs) (g xs)) :=
  paFun_QA (paFun_const l3)
    (paFun_And (paFun_IA (paFun_memF hf (paFun_const l3)) (paFun_memF hg (paFun_const l3)))
      (paFun_IA (paFun_memF (paFun_const l3) hf) (paFun_memF (paFun_const l3) hg)))

theorem wf_tester {x y : PAM M} (xs : x ≠ l3) (ys : y ≠ l3) : Wf l0 l1 (tester x y) :=
  (((wf_mem xs).imp (wf_mem ys)).and ((wf_mem (Ne.symm xs)).imp (wf_mem (Ne.symm ys)))).box
    lab_l3

theorem nf_tester {i x y : PAM M} (ix : i ≠ x) (iy : i ≠ y) (it : i ≠ l3) :
    NF i (tester x y) :=
  (((nf_mem ix it).imp (nf_mem iy it)).and ((nf_mem it ix).imp (nf_mem it iy))).box l3

theorem tTester (r : RawRules P) {x y : PAM M} (xs : x ≠ l3) (ys : y ≠ l3) (w : World P) :
    w.has (tester x y) ↔ ∀ v, acc l3 w v →
      (Inc x l3 v → Inc y l3 v) ∧ (Inc l3 x v → Inc l3 y v) := by
  simp only [tester, tQ r, tAnd r, tI r, tMem r xs, tMem r ys, tMem r (Ne.symm xs),
    tMem r (Ne.symm ys)]

/-! ## The translation -/

/-- The recipe of `emb`. -/
def embRecipe : Recipe M where
  base _ c := if c = 0 then 0 else DA
  node _ t u v ru rv := sel t (I ru rv) (Q (idx v) ru)
    (if u = v then 0 else L (idx v) (idx u)) (N (tester (idx u) (idx v)))
  dbase _ hg := paFun_ite (paDef_eq hg (paFun_const 0)) (paFun_const 0) (paFun_const DA)
  dnode _ ht hu hv hru hrv := paFun_sel ht (paFun_IA hru hrv) (paFun_QA (paFun_idx hv) hru)
    (paFun_ite (paDef_eq hu hv) (paFun_const 0) (paFun_MA (paFun_idx hv) (paFun_idx hu)))
    (paFun_NA (paFun_tester (paFun_idx hu) (paFun_idx hv)))

/-- The translation of a code of `C_NEQ + G_B2`. -/
def emb (a : PAM M) : PAM M := (embRecipe (M := M)).eval 0 a

theorem paFun_emb {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => emb (f xs)) :=
  (embRecipe (M := M)).defEval (paFun_const 0) hf

theorem emb_zero : emb (0 : PAM M) = 0 :=
  (Recipe.small _ _ lt4_0).trans (ite_eq_left rfl)

theorem emb_small {c : PAM M} (hc : c < 4) (h0 : c ≠ 0) : emb c = F :=
  (Recipe.small _ _ hc).trans (ite_eq_right h0)

theorem emb_one : emb (1 : PAM M) = F := emb_small lt4_1 ne01.symm

theorem emb_cF : emb (cF : PAM M) = F := by
  rw [cFA_pam_eqR]
  exact emb_small lt4_2 ne02.symm

theorem emb_cI (a b : PAM M) : emb (cI a b) = I (emb a) (emb b) := by
  unfold emb
  rw [Recipe.imp]
  exact sel0 _ _ _ _

theorem emb_cQ (x a : PAM M) : emb (cQ x a) = Q (idx x) (emb a) := by
  unfold emb
  rw [Recipe.box]
  exact sel1 _ _ _ _

theorem emb_cM {i j : PAM M} (h : i ≠ j) : emb (cM i j) = L (idx j) (idx i) := by
  unfold emb
  rw [Recipe.mem]
  exact (sel2 _ _ _ _).trans (ite_eq_right h)

theorem emb_cM_diag (i : PAM M) : emb (cM i i) = 0 := by
  unfold emb
  rw [Recipe.mem]
  exact (sel2 _ _ _ _).trans (ite_eq_left rfl)

theorem emb_cE (i j : PAM M) : emb (cE i j) = N (tester (idx i) (idx j)) := by
  unfold emb
  rw [Recipe.eqn]
  exact sel3 _ _ _ _

theorem wf_emb (a : PAM M) : Wf l0 l1 (emb a) := by
  have hd : PADef1 (fun c : PAM M => Wf l0 l1 (emb c)) :=
    paDef_wf l0 l1 (paFun_emb (paFun_proj 0))
  refine code_ind hd ?_ ?_ ?_ ?_ ?_ a
  · intro c hc
    by_cases h0 : c = 0
    · rw [h0, emb_zero]
      exact wf_zero
    · rw [emb_small hc h0]
      exact wf_F
  · intro a b ha hb
    rw [emb_cI]
    exact ha.imp hb
  · intro x a _ ha
    rw [emb_cQ]
    exact ha.box (lab_idx x)
  · intro a b _ _
    by_cases h : a = b
    · rw [h, emb_cM_diag]
      exact wf_zero
    · rw [emb_cM h]
      exact (wf_M _ _).mpr (idx_ne (Ne.symm h))
  · intro a b _ _
    rw [emb_cE]
    exact (wf_tester (idx_ne_l3 a) (idx_ne_l3 b)).neg

/-- The label of a variable above a code is not free in its translation. -/
theorem nf_emb {a m : PAM M} (h : a ≤ m) : NF (idx m) (emb a) := by
  have hd : PADef1 (fun c : PAM M => ∀ j : PAM M, c ≤ j → NF (idx j) (emb c)) :=
    ConjectureMachines.Zf157.Arith.paDef1_all (paDef_imp (paDef_le (paFun_proj 0) (paFun_proj 1))
      (paDef_nf (paFun_idx (paFun_proj 1)) (paFun_emb (paFun_proj 0))))
  refine code_ind hd ?_ ?_ ?_ ?_ ?_ a m h
  · intro c hc j _
    by_cases h0 : c = 0
    · rw [h0, emb_zero]
      exact nf_small _ lt4_0
    · rw [emb_small hc h0]
      exact nf_F _
  · intro a b ha hb j hj
    rw [emb_cI]
    exact (ha j (le_trans (le_of_lt (lt_cI_left a b)) hj)).imp
      (hb j (le_trans (le_of_lt (lt_cI_right a b)) hj))
  · intro x a _ ha j hj
    rw [emb_cQ]
    exact (ha j (le_trans (le_of_lt (lt_cQ_body x a)) hj)).box _
  · intro a b _ _ j hj
    by_cases hab : a = b
    · rw [hab, emb_cM_diag]
      exact nf_small _ lt4_0
    · rw [emb_cM hab]
      exact (nf_M _ _ _).mpr
        ⟨idx_ne (ne_of_gt (lt_of_lt_of_le (lt_cM_right a b) hj)),
          idx_ne (ne_of_gt (lt_of_lt_of_le (lt_cM_left a b) hj))⟩
  · intro a b _ _ j hj
    rw [emb_cE]
    exact (nf_tester (idx_ne (ne_of_gt (lt_of_lt_of_le (lt_cE_left a b) hj)))
      (idx_ne (ne_of_gt (lt_of_lt_of_le (lt_cE_right a b) hj))) (idx_ne_l3 j)).neg

/-! ## Truth of translations -/

/-- The translation of `a` holds at `w`. -/
def V (a : PAM M) (w : World P) : Prop := w.has (emb a)

theorem vI (r : RawRules P) (a b : PAM M) (w : World P) :
    V (cI a b) w ↔ (V a w → V b w) := by
  unfold V
  rw [emb_cI, tI r]

theorem vQ (r : RawRules P) (i a : PAM M) (w : World P) :
    V (cQ i a) w ↔ ∀ v, acc (idx i) w v → V a v := by
  unfold V
  rw [emb_cQ, tQ r]

theorem vF (w : World P) : V (cF : PAM M) w ↔ False := by
  unfold V
  rw [emb_cF]
  exact ⟨w.cons, False.elim⟩

theorem v1 (w : World P) : ¬ V (1 : PAM M) w := by
  unfold V
  rw [emb_one]
  exact w.cons

theorem v0 (r : RawRules P) (w : World P) : V (0 : PAM M) w := by
  unfold V
  rw [emb_zero]
  exact w.thm r.zero

theorem vM {i j : PAM M} (h : i ≠ j) (w : World P) :
    V (cM i j) w ↔ ¬ Inc (idx j) (idx i) w := by
  unfold V
  rw [emb_cM h, tL (idx_ne (Ne.symm h))]

theorem vE (r : RawRules P) (i j : PAM M) (w : World P) :
    V (cE i j) w ↔ ¬ w.has (tester (idx i) (idx j)) := by
  unfold V
  rw [emb_cE, tN r]

/-- The mark as a code. -/
def markF : PAM M := And (memF l0 l1) (N (memF l0 l2))

theorem tMark (r : RawRules P) (w : World P) : w.has markF ↔ Mark l0 l1 l2 w := by
  unfold markF Mark
  rw [tAnd r, tN r, tMem r l01, tMem r (nm_ne ne02)]

/-- The translation of `a` follows from the mark. -/
def Pr (P : PAM M → Prop) (a : PAM M) : Prop := P (I markF (emb a))

theorem paDef_pr (r : RawRules P) {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs => Pr P (f xs)) :=
  r.defP (paFun_IA (paFun_const markF) (paFun_emb hf))

theorem pr_iff (r : RawRules P) (a : PAM M) :
    Pr P a ↔ ∀ w : World P, Mark l0 l1 l2 w → V a w := by
  constructor
  · exact fun h w hm => w.mp (w.thm h) ((tMark r w).mpr hm)
  · exact fun h => rawValid r fun w => (tI r w _ _).mpr fun hm => h w ((tMark r w).mp hm)

theorem keep_mark (r : RawRules P) {w v : World P} (a : PAM M) (t : acc (idx a) w v)
    (m : Mark l0 l1 l2 w) : Mark l0 l1 l2 v :=
  ⟨(inc_move r (idx_ne_nm a 0) (idx_ne_nm a 1) t (good_idx a)).mp m.1,
    fun z => m.2 ((inc_move r (idx_ne_nm a 0) (idx_ne_nm a 2) t (good_idx a)).mpr z)⟩

/-! ## The axioms of `C_NEQ + G_B2` at marked worlds -/

theorem emb16 (r : RawRules P) (a d h : PAM M) (w : World P) : V (cAxA16A (PAM M) a d h) w := by
  simp only [cAxA16A, vI r, vQ r, vF]
  intro e n
  by_contra k
  exact n fun v t => e v t fun z => k (z w (acc_symm r t))

theorem emb7 (r : RawRules P) (a d h u : PAM M) (w : World P) :
    V (cAxA7A (PAM M) a d h u) w := by
  simp only [cAxA7A, vI r]
  intro t s _
  by_contra n
  exact n (s (t fun ha => absurd ha n))

theorem embVM (r : RawRules P) {a d h : PAM M} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cVMQA (PAM M) a d h) w := by
  simp only [cVMQA, vI r, vQ r]
  intro m v t
  by_cases e : d = h
  · subst e
    unfold V
    rw [emb_cM_diag]
    exact v.thm r.zero
  · exact (vM e v).mpr fun n =>
      (vM e w).mp m ((inc_move r (idx_ne ah) (idx_ne ad) t (good_idx a)).mpr n)

/-- Copies pass the test. -/
theorem test_of_copy (r : RawRules P) {i j : PAM M} {w : World P} (mw : Inc l0 l1 w)
    (e : Cp (idx i) (idx j) w) : w.has (tester (idx i) (idx j)) := by
  refine (tTester r (idx_ne_l3 i) (idx_ne_l3 j) w).mpr fun v t => ?_
  by_cases ij : i = j
  · subst ij
    exact ⟨id, id⟩
  have S := support_dia r l01 (idx_ne_l3 i).symm (idx_ne_l3 j).symm lab_l3.1 lab_l3.2.1
    lab_l3.2.2 (support_copy r l01 (idx_ne ij) (lab_idx i).2.1 (lab_idx i).2.2)
  have hv : v.has (Dia l3 (bond l0 l1 (idx i) (idx j))) :=
    (tDia r _ _ _).mpr ⟨w, acc_symm r t, (bond_iff r l01 (idx_ne ij) w).mpr
      ⟨⟨e, good_has r (good_idx i) w⟩, mw⟩⟩
  have k := ((support_iff r l01).mp S v hv).2 l3 (idx_ne_l3 i).symm (idx_ne_l3 j).symm
  exact ⟨k.1.mp, k.2.mp⟩

/-- Indices that pass the test have the same incidences with every other label of a variable. -/
theorem use_test (r : RawRules P) {i j k : PAM M} {w : World P} (mw : Inc l0 l1 w)
    (h : w.has (tester (idx i) (idx j))) (ki : k ≠ i) (kj : k ≠ j) :
    (Inc (idx i) (idx k) w → Inc (idx j) (idx k) w) ∧
      (Inc (idx k) (idx i) w → Inc (idx k) (idx j) w) := by
  obtain ⟨v, t, e⟩ := copy r (idx k) l3 mw
  have mv := lab_move r lab_l3 t mw
  have z := (tTester r (idx_ne_l3 i) (idx_ne_l3 j) w).mp h v t
  have hi := bilateral r (idx_ne (Ne.symm ki)) (idx_ne_l3 i) e (good_has r (good_idx k) v)
    (lab_idx k).2.1 (lab_idx k).2.2 mv
  have hj := bilateral r (idx_ne (Ne.symm kj)) (idx_ne_l3 j) e (good_has r (good_idx k) v)
    (lab_idx k).2.1 (lab_idx k).2.2 mv
  have walk := fun a b : PAM M =>
    inc_move (w := w) (v := v) r (idx_ne_l3 a).symm (idx_ne_l3 b).symm t lab_l3.1
  exact ⟨fun u => (walk j k).mpr (hj.2.mpr (z.1 (hi.2.mp ((walk i k).mp u)))),
    fun u => (walk k j).mpr (hj.1.mpr (z.2 (hi.1.mp ((walk k i).mp u))))⟩

theorem embA2 (r : RawRules P) (d h : PAM M) (w : World P) (m : Inc l0 l1 w) :
    V (cAxA2A (PAM M) d h) w := by
  simp only [cAxA2A, vI r, vQ r, vE r, vF]
  intro z
  obtain ⟨v, t, e⟩ := copy r (idx d) (idx h) m
  exact z v t (test_of_copy r (lab_move r (lab_idx h) t m) e)

theorem embA34 (r : RawRules P) {a d h : PAM M} (ad : a ≠ d) (ah : a ≠ h) (w : World P)
    (mw : Inc l0 l1 w) : V (cA34QA (PAM M) a d h) w := by
  simp only [cA34QA, vI r, vQ r, vE r, vF, vM ah, vM ad, vM (Ne.symm ah), vM (Ne.symm ad)]
  intro z j
  have k : ∀ v, acc (idx a) w v →
      (Inc (idx d) (idx a) v → Inc (idx h) (idx a) v) ∧
        (Inc (idx a) (idx d) v → Inc (idx a) (idx h) v) := fun v t =>
    use_test r (lab_move r (lab_idx a) t mw)
      ((vac_lab r l01 (wf_tester (idx_ne_l3 d) (idx_ne_l3 h))
        (nf_tester (idx_ne ad) (idx_ne ah) (idx_ne_l3 a)) (lab_idx a) t mw).mp j) ad ah
  exact z (fun v t n u => n ((k v t).1 u)) (fun v t n u => n ((k v t).2 u))

theorem embB (r : RawRules P) {a h : PAM M} (ah : a ≠ h) (w : World P) :
    V (cHBA (PAM M) a h) w ↔ HullB (idx h) (idx a) (V a) w := by
  simp only [cHBA, vI r, vQ r, vM ah, vF, HullB]
  constructor
  · intro z t e u
    by_contra k
    exact z t e u fun v l g m => k ⟨v, l, g, m⟩
  · intro z t e u b
    obtain ⟨v, l, g, m⟩ := z t e u
    exact b v l g m

theorem embU (r : RawRules P) {a d h : PAM M} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cSubQA (PAM M) a d h) w ↔ HullU (idx h) (idx d) (idx a) w := by
  simp only [cSubQA, vI r, vQ r, vM (Ne.symm ad), vM (Ne.symm ah), HullU]
  exact ⟨fun z v e g => Classical.byContradiction fun n => z v e n g,
    fun z v e n g => n (z v e g)⟩

theorem embP (r : RawRules P) {a d h : PAM M} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cHPA (PAM M) a d h) w ↔ HullH (idx h) (idx d) (idx a) (V a) w := by
  simp only [cHPA, cHSA, vI r, vQ r, vM ah, vF, embB r ah, embU r ad ah, HullH]
  constructor
  · intro z t e u
    by_contra k
    exact z t e (fun v l g b => k ⟨v, l, g, b⟩) u
  · intro z t e b u
    obtain ⟨v, l, g, m⟩ := z t e u
    exact b v l g m

theorem embG (r : RawRules P) {a d h : PAM M} (ad : a ≠ d) (ah : a ≠ h) {w : World P}
    (mw : Mark l0 l1 l2 w) : V (cAxGA (PAM M) a d h) w := by
  simp only [cAxGA, vI r, vF]
  intro z
  have e := z (embVM r ad ah w) (embA34 r ad ah w mw.1)
  simp only [cCoreQA, vQ r, vI r, vF, embB r ah, embP r ad ah] at e
  obtain ⟨v, t, b, u⟩ := restore r names (wf_emb a) (lab_idx h) (lab_idx d) (lab_idx a)
    (idx_ne (Ne.symm ah)) (idx_ne (Ne.symm ad)) (nf_emb le_rfl) (idx_ne_nm h 2) mw
  exact e v t b u

theorem embSwap (r : RawRules P) (a d h : PAM M) (w : World P) (m : Inc l0 l1 w) :
    V (cAxA5'A (PAM M) a d h) w := by
  simp only [cAxA5'A, vI r]
  unfold V
  simp only [emb_cQ]
  exact commute r l01 w (wf_emb h) (lab_idx d) (lab_idx a) m

/-! ## Induction over a coded proof -/

/-- A definable set closed under the rules of `C_NEQ + G_B2`. -/
structure OldRules (R : PAM M → Prop) : Prop where
  defR : ∀ {k : ℕ} {f : (Fin k → PAM M) → PAM M}, PAFunN k f → PADefN k (fun xs => R (f xs))
  zero : R 0
  a16 : ∀ a d h, R (cAxA16A (PAM M) a d h)
  a2 : ∀ d h, R (cAxA2A (PAM M) d h)
  a5 : ∀ a d h, R (cAxA5'A (PAM M) a d h)
  a7 : ∀ a d h u, R (cAxA7A (PAM M) a d h u)
  g : ∀ a d h, a ≠ d → a ≠ h → R (cAxGA (PAM M) a d h)
  mp : ∀ {a b}, R (cI a b) → R a → R b
  gen : ∀ d {a}, R a → R (cQ d a)

/-- Every theorem of `C_NEQ + G_B2` inside the model belongs to such a set. -/
theorem old_induction {R : PAM M → Prop} (hR : OldRules R) {φ : PAM M}
    (h : CProofA (PAM M) φ) : R φ := by
  obtain ⟨n, hsteps, hlast⟩ := h
  let len := cFstA (PAM M) n
  let a := cFstA (PAM M) (cSndA (PAM M) n)
  let b := cSndA (PAM M) (cSndA (PAM M) n)
  have hbeta : PAFunN 1 (fun xs : Fin 1 → PAM M => betaA (PAM M) a b (xs 0)) :=
    paFunN_congr (fun xs => (betaA_pam_eq a b (xs 0)).symm)
      (paFun_mBeta (paFun_const a) (paFun_const b) (paFun_proj (0 : Fin 1)))
  have hdef : PADef1 (fun i : PAM M => i ≤ len → R (betaA (PAM M) a b i)) :=
    paDef_imp (paDef_le (paFun_proj (0 : Fin 1)) (paFun_const len)) (hR.defR hbeta)
  have hall : ∀ i : PAM M, i ≤ len → R (betaA (PAM M) a b i) := by
    refine strong_ind1 hdef (fun i ih hi => ?_)
    have hstep : IsCProofStepA (PAM M) a b i := hsteps i ((leA_pam_iff _ _).mpr hi)
    rcases hstep with hs | ⟨a₀, d₀, h₀, _, _, _, hs⟩ | ⟨d₀, h₀, _, _, hs⟩ |
        ⟨a₀, d₀, h₀, _, _, _, hs⟩ | ⟨a₀, d₀, h₀, u₀, _, _, _, _, hs⟩ |
        ⟨a₀, d₀, h₀, _, _, _, had, hah, hs⟩ | ⟨j₁, j₂, hj₁, hj₂, hmp⟩ | ⟨j, d₀, hj, _, hgen⟩
    · have e : betaA (PAM M) a b i = 0 := hs
      rw [e]
      exact hR.zero
    · have e : betaA (PAM M) a b i = cAxA16A (PAM M) a₀ d₀ h₀ := hs
      rw [e]
      exact hR.a16 a₀ d₀ h₀
    · have e : betaA (PAM M) a b i = cAxA2A (PAM M) d₀ h₀ := hs
      rw [e]
      exact hR.a2 d₀ h₀
    · have e : betaA (PAM M) a b i = cAxA5'A (PAM M) a₀ d₀ h₀ := hs
      rw [e]
      exact hR.a5 a₀ d₀ h₀
    · have e : betaA (PAM M) a b i = cAxA7A (PAM M) a₀ d₀ h₀ u₀ := hs
      rw [e]
      exact hR.a7 a₀ d₀ h₀ u₀
    · have e : betaA (PAM M) a b i = cAxGA (PAM M) a₀ d₀ h₀ := hs
      rw [e]
      exact hR.g a₀ d₀ h₀ had hah
    · rw [ltA_pam_iff] at hj₁ hj₂
      have d1 := ih j₁ hj₁ (le_trans (le_of_lt hj₁) hi)
      have d2 := ih j₂ hj₂ (le_trans (le_of_lt hj₂) hi)
      have e : betaA (PAM M) a b j₁ =
          cI (betaA (PAM M) a b j₂) (betaA (PAM M) a b i) := hmp
      rw [e] at d1
      exact hR.mp d1 d2
    · rw [ltA_pam_iff] at hj
      have d1 := ih j hj (le_trans (le_of_lt hj) hi)
      have e : betaA (PAM M) a b i = cQ d₀ (betaA (PAM M) a b j) := hgen
      rw [e]
      exact hR.gen d₀ d1
  have hl : betaA (PAM M) a b len = φ := hlast
  rw [← hl]
  exact hall len le_rfl

/-! ## Completeness -/

theorem oldRules_pr (r : RawRules P) : OldRules (Pr P) where
  defR := paDef_pr r
  zero := (pr_iff r _).mpr fun w _ => v0 r w
  a16 := fun a d h => (pr_iff r _).mpr fun w _ => emb16 r a d h w
  a2 := fun d h => (pr_iff r _).mpr fun w m => embA2 r d h w m.1
  a5 := fun a d h => (pr_iff r _).mpr fun w m => embSwap r a d h w m.1
  a7 := fun a d h u => (pr_iff r _).mpr fun w _ => emb7 r a d h u w
  g := fun _ _ _ ad ah => (pr_iff r _).mpr fun _ m => embG r ad ah m
  mp := fun {a b} hab ha => (pr_iff r _).mpr fun w m =>
    (vI r a b w).mp ((pr_iff r _).mp hab w m) ((pr_iff r _).mp ha w m)
  gen := fun i {a} ha => (pr_iff r _).mpr fun w m =>
    (vQ r i a w).mpr fun v t => (pr_iff r _).mp ha v (keep_mark r i t m)

/-- If `C_NEQ + G_B2` is inconsistent inside the model, the falsum of the machine belongs to
every definable set closed under the rules of the machine. -/
theorem rules_of_old (r : RawRules P) (h : CProofA (PAM M) 1) : P 1 := by
  refine rawValid r fun w => ?_
  obtain ⟨v, m⟩ := seeds r names w
  exact absurd ((pr_iff r _).mp (old_induction (oldRules_pr r) h) v m) (v1 v)

theorem rules_of_mzfInconsistent (r : RawRules P) (h : MZFInconsistent M) : P 1 := by
  refine rules_of_old r ?_
  have hc := mzfInconsistent_iff_cInconsistentA.mp h
  unfold CInconsistentA at hc
  simpa [ofNatA_pam] using hc

end ConjectureMachines.Semantics.PA.Zf157
