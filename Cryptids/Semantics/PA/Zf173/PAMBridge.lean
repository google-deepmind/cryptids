/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Arithmetic
public import Cryptids.Zf173.Core.ArithInterface
public import Cryptids.Zf173.Core.CProofArith

/-!
# Bridge Between `Cryptids` `PAM M` and `ZfcIndependentTm.Sigma1` (`PAMBridge`)

Equips the nominal carrier `PAM M` of any `[PAStructure M] [PAModel M]` with a
`ZfcIndependentTm.Sigma1.L_arith.Structure (PAM M)` satisfying `PAM M ⊨ PA`, and establishes
the exact dictionary between `PAM M` operations (`mPair`, `mBeta`, `≤`, `<`, `/`, `%`) and
`ZfcIndependentTm.Sigma1` operations (`cPairA`, `pairC`, `betaA`, `leA`, `ltA`, `divA`, `modA`).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open FirstOrder FirstOrder.Language
open ZfcIndependentTm.Sigma1
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-! ## 1. `L_arith.Structure (PAM M)` and `pam_models_PA` -/

instance instLArithPAM (M : Type) [PAStructure M] : L_arith.Structure (PAM M) where
  funMap
    | .zero, _ => 0
    | .succ, v => PAM.succ (v 0)
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := Empty.elim r

/-- Translate an `L_arith.Term (Empty ⊕ Fin n)` into a `PATerm` using variables `0 .. n-1`. -/
def termToPA {n : ℕ} : L_arith.Term (Empty ⊕ Fin n) → PATerm
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i.val
  | .func .zero _ => .zero
  | .func .succ v => .succ (termToPA (v 0))
  | .func .add v => .add (termToPA (v 0)) (termToPA (v 1))
  | .func .mul v => .mul (termToPA (v 0)) (termToPA (v 1))

/-- Translate an `L_arith.BoundedFormula Empty n` into a `PAFormula` using variables `0 .. n-1`. -/
def bfToPA : {n : ℕ} → L_arith.BoundedFormula Empty n → PAFormula
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .eq (termToPA t₁) (termToPA t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => .imp (bfToPA φ) (bfToPA ψ)
  | n, .all φ => .all n (bfToPA φ)

section ModelBridge

variable {M : Type} [PAStructure M] [PAModel M]

omit [PAModel M] in
@[simp] theorem zeroA_pam : zeroA (PAM M) = (0 : PAM M) := rfl
@[simp] theorem succA_pam (x : PAM M) : succA (PAM M) x = x + 1 := PAM.succ_eq_add_one x
omit [PAModel M] in
@[simp] theorem addA_pam (x y : PAM M) : addA (PAM M) x y = x + y := rfl
omit [PAModel M] in
@[simp] theorem mulA_pam (x y : PAM M) : mulA (PAM M) x y = x * y := rfl

@[simp] theorem ofNatA_pam (n : ℕ) : ofNatA (PAM M) n = (n : PAM M) := by
  induction n with
  | zero => simp [ofNatA]
  | succ k ih =>
    simp only [ofNatA, succA_pam, ih, Nat.cast_succ]

omit [PAModel M] in
theorem evalIn_termToPA {n : ℕ} :
    ∀ (t : L_arith.Term (Empty ⊕ Fin n)) (v : ℕ → PAM M) (xs : Fin n → PAM M),
      (∀ i : Fin n, v i.val = xs i) →
      PATerm.evalIn v (termToPA t) = t.realize (Sum.elim default xs)
  | .var (.inl e), _, _, _ => Empty.elim e
  | .var (.inr i), v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize_var, Sum.elim_inr]
    exact h i
  | .func .zero _, _, _, _ => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    rfl
  | .func .succ ts, v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    have ih := evalIn_termToPA (ts 0) v xs h
    change PAM.succ (PATerm.evalIn v (termToPA (ts 0))) =
      PAM.succ ((ts 0).realize (Sum.elim default xs))
    rw [ih]
  | .func .add ts, v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    have ih0 := evalIn_termToPA (ts 0) v xs h
    have ih1 := evalIn_termToPA (ts 1) v xs h
    change PATerm.evalIn v (termToPA (ts 0)) + PATerm.evalIn v (termToPA (ts 1)) =
      (ts 0).realize (Sum.elim default xs) + (ts 1).realize (Sum.elim default xs)
    rw [ih0, ih1]
  | .func .mul ts, v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    have ih0 := evalIn_termToPA (ts 0) v xs h
    have ih1 := evalIn_termToPA (ts 1) v xs h
    change PATerm.evalIn v (termToPA (ts 0)) * PATerm.evalIn v (termToPA (ts 1)) =
      (ts 0).realize (Sum.elim default xs) * (ts 1).realize (Sum.elim default xs)
    rw [ih0, ih1]

omit [PAModel M] in
theorem holdsIn_bfToPA :
    ∀ {n : ℕ} (φ : L_arith.BoundedFormula Empty n) (v : ℕ → PAM M) (xs : Fin n → PAM M),
      (∀ i : Fin n, v i.val = xs i) →
      (PAFormula.HoldsIn v (bfToPA φ) ↔ φ.Realize default xs)
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs, h => by
    simp only [bfToPA, PAFormula.HoldsIn, BoundedFormula.Realize]
    rw [evalIn_termToPA t₁ v xs h, evalIn_termToPA t₂ v xs h]
  | _, .rel r _, _, _, _ => Empty.elim r
  | _, .imp φ ψ, v, xs, h => by
    simp only [bfToPA, PAFormula.HoldsIn, BoundedFormula.realize_imp]
    exact imp_congr (holdsIn_bfToPA φ v xs h) (holdsIn_bfToPA ψ v xs h)
  | n, .all φ, v, xs, h => by
    simp only [bfToPA, PAFormula.HoldsIn, BoundedFormula.realize_all]
    refine forall_congr' fun a => holdsIn_bfToPA φ (Function.update v n a) (Fin.snoc xs a) fun i =>
      ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j.isLt)]
      exact h j

private theorem realize_axInd_pam {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) :
    PAM M ⊨ axInd φ := by
  rw [Sentence.Realize, axInd, BoundedFormula.realize_alls]
  intro ps
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, realize_reindex, eqFA, BoundedFormula.realize_bdEqual, bvarA,
    Term.realize_var, Sum.elim_inr, realize_tZero, realize_tSucc]
  intro h0_ex hstep x
  have h0 : φ.Realize default (Fin.snoc ps (zeroA (PAM M))) := by
    rcases h0_ex with ⟨z, hz, hφ⟩
    simp only [Fin.snoc_last] at hz
    rwa [← hz]
  have hs : ∀ a : PAM M, φ.Realize default (Fin.snoc ps a) →
      φ.Realize default (Fin.snoc ps (succA (PAM M) a)) := by
    intro a ha
    have h' := hstep a ha (succA (PAM M) a) (by simp [Fin.snoc])
    have hcomp : Fin.snoc (Fin.snoc ps a) (succA (PAM M) a) ∘ indStepIdx n =
        Fin.snoc ps (succA (PAM M) a) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
        exact (Fin.snoc_last (α := fun _ => PAM M) _ _).trans
          (Fin.snoc_last (α := fun _ => PAM M) _ _).symm
      · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc, Fin.snoc_castSucc]
        have hj2 : j.val < n := j.isLt
        simp [Fin.snoc, hj2]
    rwa [hcomp] at h'
  let v : ℕ → PAM M := fun k => if hk : k < n then ps ⟨k, hk⟩ else 0
  have hupd : ∀ a : PAM M, ∀ i : Fin (n + 1),
      Function.update v n a i.val = Fin.snoc (α := fun _ => PAM M) ps a i := by
    intro a i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j.isLt),
        v, j.isLt, ↓reduceDIte]
  have hv0 : PAFormula.HoldsIn (Function.update v n PAStructure.zero) (bfToPA φ) :=
    (holdsIn_bfToPA φ (Function.update v n 0) (Fin.snoc ps 0) (hupd 0)).mpr h0
  have hvs : ∀ a : PAM M,
      PAFormula.HoldsIn (Function.update v n a) (bfToPA φ) →
      PAFormula.HoldsIn (Function.update v n (PAStructure.succ a)) (bfToPA φ) := fun a ha =>
    (holdsIn_bfToPA φ (Function.update v n (PAM.succ a)) (Fin.snoc ps (PAM.succ a))
      (hupd (PAM.succ a))).mpr
        (hs a ((holdsIn_bfToPA φ (Function.update v n a) (Fin.snoc ps a) (hupd a)).mp ha))
  exact (holdsIn_bfToPA φ (Function.update v n x) (Fin.snoc ps x) (hupd x)).mp
    (PAModel.ind n (bfToPA φ) v hv0 hvs x)

/-- **Every `Cryptids` `PAModel M` induces a `ZfcIndependentTm.Sigma1.PA` model on `PAM M`**. -/
theorem pam_models_PA : PAM M ⊨ ZfcIndependentTm.Sigma1.PA := by
  rw [Theory.model_iff]
  intro φ hφ
  cases hφ with
  | succNeZero =>
    intro x hx
    exact PAModel.zero_ne_succ x.raw (congrArg PAM.raw hx)
  | succInj =>
    intro x y hxy
    exact PAM.ext (PAModel.succ_inj (congrArg PAM.raw hxy))
  | addZero =>
    intro x
    exact PAM.pam_add_zero x
  | addSucc =>
    intro x y
    exact PAModel.add_succ x y
  | mulZero =>
    intro x
    exact PAM.pam_mul_zero x
  | mulSucc =>
    intro x y
    exact PAModel.mul_succ x y
  | ind ψ =>
    exact realize_axInd_pam ψ

/-! ## 2. Exact Dictionary Between `PAM M` and `ZfcIndependentTm.Sigma1` Arithmetic -/

omit [PAModel M] in
theorem leA_pam_iff (x y : PAM M) : leA (PAM M) x y ↔ x ≤ y := Iff.rfl

theorem ltA_pam_iff (x y : PAM M) : ltA (PAM M) x y ↔ x < y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [addA_pam, succA_pam] at hz
    rw [← hz]
    ring
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [addA_pam, succA_pam]
    rw [← hz]
    ring

private theorem div_zero_pam' (a : PAM M) : a / 0 = 0 := dite_eq_right (lt_irrefl _)

private theorem mod_zero_pam' (a : PAM M) : a % 0 = a := dite_eq_right (lt_irrefl _)

private theorem divModA_pam (a b : PAM M) :
    divA (PAM M) a b = a / b ∧ modA (PAM M) a b = a % b := by
  have hPA := pam_models_PA (M := M)
  by_cases hb : b = 0
  · subst hb
    exact ⟨(pa_div_zero hPA a).trans (div_zero_pam' a).symm,
      (pa_mod_zero hPA a).trans (mod_zero_pam' a).symm⟩
  · have hpos : 0 < b := lt_of_le_of_ne (zero_le_pam b) (Ne.symm hb)
    exact pa_div_eq_of_eq_mul_add hPA hb (div_add_mod_pam a b).symm
      ((ltA_pam_iff _ _).mpr (mod_lt_pam a hpos))

theorem divA_pam_eq (a b : PAM M) : divA (PAM M) a b = a / b := (divModA_pam a b).1

theorem modA_pam_eq (a b : PAM M) : modA (PAM M) a b = a % b := (divModA_pam a b).2

theorem betaA_pam_eq (c d i : PAM M) : betaA (PAM M) c d i = mBeta c d i := by
  unfold betaA mBeta
  rw [modA_pam_eq]
  simp only [succA_pam, mulA_pam]
  congr 1
  ring

/-- `cPairA` in `ZfcIndependentTm.Sigma1` is **IDENTICAL** to `mPair` in `Cryptids`. -/
theorem cPairA_pam_eq (x y : PAM M) : cPairA (PAM M) x y = mPair x y := by
  unfold cPairA triA mPair
  rw [divA_pam_eq]
  simp only [addA_pam, mulA_pam, succA_pam, ofNatA_pam, Nat.cast_ofNat]
  exact add_comm _ _

/-- `pairC x y = cPairA y x = mPair y x`. -/
theorem pairC_pam_eq (x y : PAM M) : pairC (PAM M) x y = mPair y x :=
  cPairA_pam_eq y x

end ModelBridge

end ConjectureMachines.Semantics.PA.Zf173
