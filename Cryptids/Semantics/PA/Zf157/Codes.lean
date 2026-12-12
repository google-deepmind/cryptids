/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Fold
public import Cryptids.Semantics.PA.Zf157.Paths

/-!
# The formula codes of the 157-state machine

The machine writes `IA a b` for `a → b`, `QA d a` for the quantification of `a` at the index `d`,
`MA x y` and `EA x y` for its two kinds of atoms and `DA` for its falsum.  As numbers these are
the codes of the library with the two components exchanged.  This file collects the shape,
order, injectivity and recursion facts in the notation of the machine.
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

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA)

/-! ## The codes of the machine as codes of the library -/

theorem IA_eq (x y : PAM M) : IA x y = cI y x := by
  unfold IA ConjectureMachines.Zf157.Arith.CA
  rw [cIA_pam_eqR, pairC_pam_eq]

theorem QA_eq (i t : PAM M) : QA i t = cQ t i := by
  unfold QA IA ConjectureMachines.Zf157.Arith.CA
  rw [cQA_pam_eqR, pairC_pam_eq]
  ring

theorem MA_eq (x y : PAM M) : MA x y = cM y x := by
  unfold MA IA ConjectureMachines.Zf157.Arith.CA
  rw [cMA_pam_eqR, pairC_pam_eq]
  ring

theorem EA_eq (x y : PAM M) : EA x y = cE y x := by
  unfold EA IA ConjectureMachines.Zf157.Arith.CA
  rw [cEA_pam_eqR, pairC_pam_eq]
  ring

theorem DA_eq : (DA : PAM M) = 2 := by
  unfold DA
  norm_num

theorem DA_lt4 : (DA : PAM M) < 4 := by
  rw [DA_eq]
  exact lt4_2

/-! ## Definability -/

theorem paFun_IA {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => IA (f xs) (g xs)) :=
  paFunN_congr (fun xs => (IA_eq (f xs) (g xs)).symm) (paFun_cIA hg hf)

theorem paFun_QA {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => QA (f xs) (g xs)) :=
  paFunN_congr (fun xs => (QA_eq (f xs) (g xs)).symm) (paFun_cQA hg hf)

theorem paFun_MA {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => MA (f xs) (g xs)) :=
  paFunN_congr (fun xs => (MA_eq (f xs) (g xs)).symm) (paFun_cMA hg hf)

theorem paFun_EA {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => EA (f xs) (g xs)) :=
  paFunN_congr (fun xs => (EA_eq (f xs) (g xs)).symm) (paFun_cEA hg hf)

/-! ## Order -/

theorem lt_I_left (a b : PAM M) : a < IA a b := by
  rw [IA_eq]
  exact lt_cI_right b a

theorem lt_I_right (a b : PAM M) : b < IA a b := by
  rw [IA_eq]
  exact lt_cI_left b a

theorem le_I_left (a b : PAM M) : a ≤ IA a b := le_of_lt (lt_I_left a b)

theorem le_I_right (a b : PAM M) : b ≤ IA a b := le_of_lt (lt_I_right a b)

theorem lt_Q_idx (d a : PAM M) : d < QA d a := by
  rw [QA_eq]
  exact lt_cQ_body a d

theorem lt_Q_body (d a : PAM M) : a < QA d a := by
  rw [QA_eq]
  exact lt_cQ_var a d

theorem lt_M_left (x y : PAM M) : x < MA x y := by
  rw [MA_eq]
  exact lt_cM_right y x

theorem lt_M_right (x y : PAM M) : y < MA x y := by
  rw [MA_eq]
  exact lt_cM_left y x

/-! ## Tags, injectivity, shapes -/

theorem tag_I (a b : PAM M) : tagOf (IA a b) = 0 := by
  rw [IA_eq]
  exact (dec_cI b a).2.1

theorem tag_Q (d a : PAM M) : tagOf (QA d a) = 1 := by
  rw [QA_eq]
  exact (dec_cQ a d).2.1

theorem tag_M (x y : PAM M) : tagOf (MA x y) = 2 := by
  rw [MA_eq]
  exact (dec_cM y x).2.1

theorem tag_E (x y : PAM M) : tagOf (EA x y) = 3 := by
  rw [EA_eq]
  exact (dec_cE y x).2.1

theorem four_le_I (a b : PAM M) : 4 ≤ IA a b := by
  rw [IA_eq]
  exact four_le_cI b a

theorem four_le_Q (d a : PAM M) : 4 ≤ QA d a := by
  rw [QA_eq]
  exact four_le_cQ a d

theorem four_le_M (x y : PAM M) : 4 ≤ MA x y := by
  rw [MA_eq]
  exact four_le_cM y x

theorem four_le_E (x y : PAM M) : 4 ≤ EA x y := by
  rw [EA_eq]
  exact four_le_cE y x

theorem I_inj {a b a' b' : PAM M} (h : IA a b = IA a' b') : a = a' ∧ b = b' := by
  rw [IA_eq, IA_eq] at h
  exact ⟨(cI_inj h).2, (cI_inj h).1⟩

theorem Q_inj {d a d' a' : PAM M} (h : QA d a = QA d' a') : d = d' ∧ a = a' := by
  rw [QA_eq, QA_eq] at h
  exact ⟨(cQ_inj h).2, (cQ_inj h).1⟩

theorem M_inj {x y x' y' : PAM M} (h : MA x y = MA x' y') : x = x' ∧ y = y' := by
  rw [MA_eq, MA_eq] at h
  exact ⟨(cM_inj h).2, (cM_inj h).1⟩

theorem I_ne_Q (a b d c : PAM M) : IA a b ≠ QA d c := fun e =>
  ne01 ((tag_I a b).symm.trans ((congrArg tagOf e).trans (tag_Q d c)))

theorem I_ne_M (a b x y : PAM M) : IA a b ≠ MA x y := fun e =>
  ne02 ((tag_I a b).symm.trans ((congrArg tagOf e).trans (tag_M x y)))

theorem Q_ne_M (d c x y : PAM M) : QA d c ≠ MA x y := fun e =>
  ne12 ((tag_Q d c).symm.trans ((congrArg tagOf e).trans (tag_M x y)))

theorem ne_of_lt4_I {c : PAM M} (h : c < 4) (a b : PAM M) : c ≠ IA a b := fun e =>
  absurd (e ▸ four_le_I a b) (not_le.mpr h)

theorem ne_of_lt4_Q {c : PAM M} (h : c < 4) (d a : PAM M) : c ≠ QA d a := fun e =>
  absurd (e ▸ four_le_Q d a) (not_le.mpr h)

/-- Every code is small or one of the four constructors of the machine. -/
theorem mshape {c : PAM M} (hc : 4 ≤ c) :
    (∃ a b, c = IA a b) ∨ (∃ d a, c = QA d a) ∨ (∃ x y, c = MA x y) ∨ (∃ x y, c = EA x y) := by
  rcases code_shape hc with ⟨a, b, rfl⟩ | ⟨x, a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · exact .inl ⟨b, a, (IA_eq b a).symm⟩
  · exact .inr (.inl ⟨a, x, (QA_eq a x).symm⟩)
  · exact .inr (.inr (.inl ⟨b, a, (MA_eq b a).symm⟩))
  · exact .inr (.inr (.inr ⟨b, a, (EA_eq b a).symm⟩))

/-- Induction over codes in the notation of the machine. -/
theorem mcode_ind {T : PAM M → Prop} (hT : PADef1 T) (h0 : ∀ c : PAM M, c < 4 → T c)
    (hI : ∀ a b : PAM M, T a → T b → T (IA a b))
    (hQ : ∀ d a : PAM M, T d → T a → T (QA d a))
    (hM : ∀ x y : PAM M, T (MA x y))
    (hE : ∀ x y : PAM M, T (EA x y)) (c : PAM M) : T c := by
  refine code_ind hT h0 ?_ ?_ ?_ ?_ c
  · intro a b ha hb
    rw [← IA_eq]
    exact hI b a hb ha
  · intro x a hx ha
    rw [← QA_eq]
    exact hQ a x ha hx
  · intro a b _ _
    rw [← MA_eq]
    exact hM b a
  · intro a b _ _
    rw [← EA_eq]
    exact hE b a

/-! ## Recursion in the notation of the machine -/

theorem Recipe.mI (R : Recipe M) (arg a b : PAM M) :
    R.eval arg (IA a b) = R.node arg 0 b a (R.eval arg b) (R.eval arg a) := by
  rw [IA_eq, R.imp]

theorem Recipe.mQ (R : Recipe M) (arg d a : PAM M) :
    R.eval arg (QA d a) = R.node arg 1 d a (R.eval arg d) (R.eval arg a) := by
  rw [QA_eq, R.box]

theorem Recipe.mM (R : Recipe M) (arg x y : PAM M) :
    R.eval arg (MA x y) = R.node arg 2 y x (R.eval arg y) (R.eval arg x) := by
  rw [MA_eq, R.mem]

theorem Recipe.mE (R : Recipe M) (arg x y : PAM M) :
    R.eval arg (EA x y) = R.node arg 3 y x (R.eval arg y) (R.eval arg x) := by
  rw [EA_eq, R.eqn]

end ConjectureMachines.Semantics.PA.Zf157
