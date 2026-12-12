/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.OldCalc
public import Cryptids.Semantics.PA.Zf157.Codes
public import Cryptids.Semantics.PA.Zf157.Sound
public import Cryptids.Semantics.PA.Zf173.Link4

/-!
# The rules of the 157-state machine hold in `C_NEQ + G_B2`

Under the translation `tau`, every rule of the calculus of the machine preserves provability in
`C_NEQ + G_B2`.  Hence if the falsum of the machine belongs to every set closed under its rules,
then `C_NEQ + G_B2` is inconsistent, and so is ZF.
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

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA A16A A7A JA A34A VMA BA YA PA' KA GA
    RawRules)

local notation "O" => CProofA (PAM M)

theorem tau_IA (a b : PAM M) : tau (IA a b) = cI (tau a) (tau b) := by
  rw [IA_eq, tau_cI]

theorem tau_QA (d a : PAM M) : tau (QA d a) = cQ (vr d) (tau a) := by
  rw [QA_eq, tau_cQ]

theorem tau_MA {x y : PAM M} (h : x ≠ y) : tau (MA x y) = cM (vr y) (vr x) := by
  rw [MA_eq, tau_cM (Ne.symm h)]

theorem tau_MA_diag (x : PAM M) : tau (MA x x) = cQ 2 (cM 1 (vr x)) := by
  rw [MA_eq, tau_cM_diag]

theorem tau_EA (x y : PAM M) : tau (EA x y) = eqHyp (vr y) (vr x) := by
  rw [EA_eq, tau_cE]

theorem tau_DA : tau (DA : PAM M) = cF := by
  rw [DA_eq, tau_two]

theorem tau_GA {a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    tau (GA a d h) =
      cI (cI (cI (cI (cI (cM (vr d) (vr a)) (cM (vr h) (vr a)))
                (cI (cI (cM (vr a) (vr d)) (cM (vr a) (vr h))) (eqHyp (vr d) (vr h))))
              (eqHyp (vr d) (vr h)))
          (cI (cI (cI (tau a) (tau (MA d h))) (cQ (vr a) (cI (tau a) (tau (MA d h)))))
            (cQ (vr a) (cQ (vr d) (cI (newP (tau a) (vr d) (vr h))
              (cI (newB (tau a) (vr d)) (eqHyp (vr d) (vr h)))))))) cF := by
  unfold GA NA KA A34A VMA PA' YA BA JA
  simp only [tau_IA, tau_QA, tau_DA, tau_EA, tau_MA had, tau_MA hah, tau_MA (Ne.symm had),
    tau_MA (Ne.symm hah)]
  rfl

theorem vr_unused_MA {a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    cUsesVarA (vr a) (tau (MA d h)) = 0 := by
  by_cases hdh : d = h
  · subst hdh
    rw [tau_MA_diag, cUsesVarA_cQA, cUsesVarA_cMA]
    exact ⟨vr_ne_two a, vr_ne_one a, vr_ne had⟩
  · rw [tau_MA hdh, cUsesVarA_cMA]
    exact ⟨vr_ne hah, vr_ne had⟩

/-! ## The rules -/

theorem rawRules_old : RawRules (fun x : PAM M => O (tau x)) where
  defP := fun ha => paDef_cProofA (paFun_tau ha)
  zero := by
    show O (tau 0)
    rw [tau_zero]
    exact cProof_zero
  mp := fun {a b} h1 h2 => by
    have h1' : O (tau (IA a b)) := h1
    rw [tau_IA] at h1'
    exact cProof_mp h1' h2
  gen := fun d {a} h => by
    show O (tau (QA d a))
    rw [tau_QA]
    exact cProof_gen (vr d) h
  a16 := fun a d h => by
    show O (tau (A16A a d h))
    unfold A16A NA
    simp only [tau_IA, tau_QA, tau_DA]
    exact old16 (vr d) (tau h) (tau a)
  a7 := fun a d h u _ => by
    show O (tau (A7A a d h u))
    unfold A7A
    simp only [tau_IA]
    exact cProofA_axA7_any pam_models_PA (tau a) (tau d) (tau h) (tau u)
  g := fun a d h had hah => by
    show O (tau (GA a d h))
    rw [tau_GA had hah]
    have hx := oldA34 (u := vr a) (p := vr d) (q := vr h) (vr_ne_one d) (vr_ne (Ne.symm had))
      (vr_ne_one h) (vr_ne (Ne.symm hah))
    have hy : O (cI (cI (tau a) (tau (MA d h))) (cQ (vr a) (cI (tau a) (tau (MA d h))))) := by
      refine oldVM ?_ ?_
      · have hp := pure_tau (IA a (MA d h))
        rwa [tau_IA] at hp
      · rw [cUsesVarA_cIA]
        exact ⟨vr_fresh a, vr_unused_MA had hah⟩
    have hz := oldNotCore (tau a) (vr d) (vr h) (vr_ne had) (vr_ne hah) (vr_ne_one d)
      (vr_ne_one h) (vr_ne_one a)
    exact oldG hx hy hz

/-- If the falsum of the machine is in every set closed under its rules, ZF is inconsistent. -/
theorem mzfInconsistent_of_rules
    (h : ∀ P : PAM M → Prop, RawRules P → P 1) : MZFInconsistent M := by
  have h1 : O (tau 1) := h _ rawRules_old
  rw [tau_one] at h1
  have h2 : O cF := cProof_mp (cProof_cDomainD 0) h1
  have h3 : O 1 := cProof_mp (cProof_cExFalso 1) h2
  refine mzfInconsistent_iff_cInconsistentA.mpr ?_
  unfold CInconsistentA
  simpa [ofNatA_pam] using h3

end ConjectureMachines.Semantics.PA.Zf157
