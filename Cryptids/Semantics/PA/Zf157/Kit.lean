/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalND

/-!
# Tools for arguments inside a model of PA

* a bridge from definability by `L_arith` formulas (`Definable1`, `Definable2`) to `PADefN`;
* small-arity forms of the quantifier rules for `PADefN`.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173

variable {M : Type} [PAStructure M] [PAModel M]

/-! ## Renaming of variables -/

def renT (σ : ℕ → ℕ) : PATerm → PATerm
  | .var x => .var (σ x)
  | .zero => .zero
  | .succ t => .succ (renT σ t)
  | .add t₁ t₂ => .add (renT σ t₁) (renT σ t₂)
  | .mul t₁ t₂ => .mul (renT σ t₁) (renT σ t₂)

def renF (σ : ℕ → ℕ) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (renT σ t₁) (renT σ t₂)
  | .and φ ψ => .and (renF σ φ) (renF σ ψ)
  | .or φ ψ => .or (renF σ φ) (renF σ ψ)
  | .imp φ ψ => .imp (renF σ φ) (renF σ ψ)
  | .all x φ => .all (σ x) (renF σ φ)
  | .ex x φ => .ex (σ x) (renF σ φ)

omit [PAModel M] in
theorem evalIn_renT (σ : ℕ → ℕ) (u : ℕ → PAM M) (t : PATerm) :
    PATerm.evalIn u (renT σ t) = PATerm.evalIn (u ∘ σ) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

omit [PAModel M] in
theorem holdsIn_renF {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (u : ℕ → PAM M) (φ : PAFormula) :
    PAFormula.HoldsIn u (renF σ φ) ↔ PAFormula.HoldsIn (u ∘ σ) φ := by
  induction φ generalizing u with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    simp only [renF, PAFormula.HoldsIn, evalIn_renT]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ u) (ih₂ u)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ u) (ih₂ u)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ u) (ih₂ u)
  | all x φ ih =>
    simp only [renF, PAFormula.HoldsIn]
    refine forall_congr' fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]
  | ex x φ ih =>
    simp only [renF, PAFormula.HoldsIn]
    refine exists_congr fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]

/-! ## From `L_arith` definability to `PADefN` -/

omit [PAModel M] in
theorem paDef2_of_definable2 {R : PAM M → PAM M → Prop} (h : Definable2 (PAM M) R) :
    PADefN 2 (fun xs : Fin 2 → PAM M => R (xs 0) (xs 1)) := by
  obtain ⟨k, ps, φ, hφ⟩ := h
  let σ : ℕ → ℕ := fun i =>
    if i < k then i + 2 else if i = k then 0 else if i = k + 1 then 1 else i + 2
  have hσ : Function.Injective σ := by
    intro x y hxy
    simp only [σ] at hxy
    split_ifs at hxy <;> omega
  let v : ℕ → PAM M := fun z => if h : z - 2 < k then ps ⟨z - 2, h⟩ else 0
  refine ⟨renF σ (bfToPA φ), v, fun args => ?_⟩
  change _ ↔ R (args 0) (args 1)
  rw [holdsIn_renF hσ, hφ]
  refine holdsIn_bfToPA φ _ _ (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have e : σ (k + 1) = 1 := by simp [σ]
    rw [Fin.snoc_last]
    change paEnv v args (σ (k + 1)) = args 1
    rw [e]
    rfl
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · have e : σ k = 0 := by simp [σ]
      rw [Fin.snoc_last]
      change paEnv v args (σ k) = args 0
      rw [e]
      rfl
    · have e : σ l.val = l.val + 2 := by simp [σ, l.isLt]
      rw [Fin.snoc_castSucc]
      change paEnv v args (σ l.val) = ps l
      rw [e]
      have h2 : ¬ (l.val + 2 < 2) := by omega
      have hv : paEnv v args (l.val + 2) = v (l.val + 2) := dite_eq_right h2
      rw [hv]
      have hk : l.val + 2 - 2 < k := by have := l.isLt; omega
      change (if h : l.val + 2 - 2 < k then ps ⟨l.val + 2 - 2, h⟩ else 0) = ps l
      rw [dite_eq_left hk]
      congr 1

omit [PAModel M] in
theorem paDef1_of_definable1 {P : PAM M → Prop} (h : Definable1 (PAM M) P) : PADef1 P := by
  obtain ⟨k, ps, φ, hφ⟩ := h
  let σ : ℕ → ℕ := fun i => if i < k then i + 1 else if i = k then 0 else i + 1
  have hσ : Function.Injective σ := by
    intro x y hxy
    simp only [σ] at hxy
    split_ifs at hxy <;> omega
  let v : ℕ → PAM M := fun z => if h : z - 1 < k then ps ⟨z - 1, h⟩ else 0
  refine ⟨renF σ (bfToPA φ), v, fun args => ?_⟩
  change _ ↔ P (args 0)
  rw [holdsIn_renF hσ, hφ]
  refine holdsIn_bfToPA φ _ _ (fun i => ?_)
  refine Fin.lastCases ?_ (fun l => ?_) i
  · have e : σ k = 0 := by simp [σ]
    rw [Fin.snoc_last]
    change paEnv v args (σ k) = args 0
    rw [e]
    rfl
  · have e : σ l.val = l.val + 1 := by simp [σ, l.isLt]
    rw [Fin.snoc_castSucc]
    change paEnv v args (σ l.val) = ps l
    rw [e]
    have h2 : ¬ (l.val + 1 < 1) := by omega
    have hv : paEnv v args (l.val + 1) = v (l.val + 1) := dite_eq_right h2
    rw [hv]
    have hk : l.val + 1 - 1 < k := by have := l.isLt; omega
    change (if h : l.val + 1 - 1 < k then ps ⟨l.val + 1 - 1, h⟩ else 0) = ps l
    rw [dite_eq_left hk]
    congr 1

omit [PAModel M] in
/-- A relation definable by an `L_arith` formula, with definable functions substituted. -/
theorem paDef_of_definable2 {R : PAM M → PAM M → Prop} (h : Definable2 (PAM M) R) {k : ℕ}
    {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PADefN k (fun xs => R (f xs) (g xs)) :=
  paDef_subst2 (paDef2_of_definable2 h) hf hg

omit [PAModel M] in
theorem paDef_of_definable1 {P : PAM M → Prop} (h : Definable1 (PAM M) P) {k : ℕ}
    {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs => P (f xs)) :=
  paDef_subst1 (paDef1_of_definable1 h) hf

/-! ## Quantifiers at small arities -/

omit [PAModel M] in
theorem paDef1_all {Q : PAM M → PAM M → Prop}
    (h : PADefN 2 (fun xs : Fin 2 → PAM M => Q (xs 0) (xs 1))) :
    PADef1 (fun v => ∀ c, Q v c) := by
  refine paDefN_congr (fun args => ?_) (paDef_all h)
  refine forall_congr' fun c => ?_
  have e0 : (Fin.snoc args c : Fin 2 → PAM M) 0 = args 0 := Fin.snoc_castSucc (α := fun _ => PAM M)
      c args 0
  have e1 : (Fin.snoc args c : Fin 2 → PAM M) 1 = c := Fin.snoc_last (α := fun _ => PAM M) c args
  rw [e0, e1]

omit [PAModel M] in
theorem paDef1_ex {Q : PAM M → PAM M → Prop}
    (h : PADefN 2 (fun xs : Fin 2 → PAM M => Q (xs 0) (xs 1))) :
    PADef1 (fun v => ∃ c, Q v c) := by
  refine paDefN_congr (fun args => ?_) (paDef_ex h)
  refine exists_congr fun c => ?_
  have e0 : (Fin.snoc args c : Fin 2 → PAM M) 0 = args 0 := Fin.snoc_castSucc (α := fun _ => PAM M)
      c args 0
  have e1 : (Fin.snoc args c : Fin 2 → PAM M) 1 = c := Fin.snoc_last (α := fun _ => PAM M) c args
  rw [e0, e1]

omit [PAModel M] in
theorem paDef1_all2 {Q : PAM M → PAM M → PAM M → Prop}
    (h : PADefN 3 (fun xs : Fin 3 → PAM M => Q (xs 0) (xs 1) (xs 2))) :
    PADef1 (fun v => ∀ c d, Q v c d) := by
  refine paDefN_congr (fun args => ?_) (paDef_all (paDef_all h))
  refine forall_congr' fun c => forall_congr' fun d => ?_
  have e0 : (Fin.snoc (Fin.snoc args c) d : Fin 3 → PAM M) 0 = args 0 := rfl
  have e1 : (Fin.snoc (Fin.snoc args c) d : Fin 3 → PAM M) 1 = c := rfl
  have e2 : (Fin.snoc (Fin.snoc args c) d : Fin 3 → PAM M) 2 = d := rfl
  rw [e0, e1, e2]

omit [PAModel M] in
theorem paDef1_all3 {Q : PAM M → PAM M → PAM M → PAM M → Prop}
    (h : PADefN 4 (fun xs : Fin 4 → PAM M => Q (xs 0) (xs 1) (xs 2) (xs 3))) :
    PADef1 (fun v => ∀ c d e, Q v c d e) := by
  refine paDefN_congr (fun args => ?_) (paDef_all (paDef_all (paDef_all h)))
  refine forall_congr' fun c => forall_congr' fun d => forall_congr' fun e => ?_
  have e0 : (Fin.snoc (Fin.snoc (Fin.snoc args c) d) e : Fin 4 → PAM M) 0 = args 0 := rfl
  have e1 : (Fin.snoc (Fin.snoc (Fin.snoc args c) d) e : Fin 4 → PAM M) 1 = c := rfl
  have e2 : (Fin.snoc (Fin.snoc (Fin.snoc args c) d) e : Fin 4 → PAM M) 2 = d := rfl
  have e3 : (Fin.snoc (Fin.snoc (Fin.snoc args c) d) e : Fin 4 → PAM M) 3 = e := rfl
  rw [e0, e1, e2, e3]

omit [PAModel M] in
theorem paDef_ex' {k : ℕ} {Q : (Fin k → PAM M) → PAM M → Prop}
    (h : PADefN (k + 1) (fun zs : Fin (k + 1) → PAM M => Q (Fin.init zs) (zs (Fin.last k)))) :
    PADefN k (fun xs => ∃ y, Q xs y) := by
  refine paDefN_congr (fun xs => ?_) (paDef_ex h)
  simp only [Fin.init_snoc, Fin.snoc_last]

omit [PAModel M] in
theorem paDef_all' {k : ℕ} {Q : (Fin k → PAM M) → PAM M → Prop}
    (h : PADefN (k + 1) (fun zs : Fin (k + 1) → PAM M => Q (Fin.init zs) (zs (Fin.last k)))) :
    PADefN k (fun xs => ∀ y, Q xs y) := by
  refine paDefN_congr (fun xs => ?_) (paDef_all h)
  simp only [Fin.init_snoc, Fin.snoc_last]

omit [PAModel M] in
theorem paDef1_all6
    {Q : PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → Prop}
    (h : PADefN 7 (fun xs : Fin 7 → PAM M =>
      Q (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6))) :
    PADef1 (fun v => ∀ c1 c2 c3 c4 c5 c6, Q v c1 c2 c3 c4 c5 c6) := by
  refine paDefN_congr (fun args => ?_)
    (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all h))))))
  refine forall_congr' fun c1 => forall_congr' fun c2 => forall_congr' fun c3 =>
    forall_congr' fun c4 => forall_congr' fun c5 => forall_congr' fun c6 => ?_
  have e0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 0 = args 0 := rfl
  have e1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 1 = c1 := rfl
  have e2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 2 = c2 := rfl
  have e3 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 3 = c3 := rfl
  have e4 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 4 = c4 := rfl
  have e5 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 5 = c5 := rfl
  have e6 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4)
    c5) c6 : Fin 7 → PAM M) 6 = c6 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6]

omit [PAModel M] in
theorem paDef1_all4 {Q : PAM M → PAM M → PAM M → PAM M → PAM M → Prop}
    (h : PADefN 5 (fun xs : Fin 5 → PAM M => Q (xs 0) (xs 1) (xs 2) (xs 3) (xs 4))) :
    PADef1 (fun v => ∀ c1 c2 c3 c4, Q v c1 c2 c3 c4) := by
  refine paDefN_congr (fun args => ?_) (paDef_all (paDef_all (paDef_all (paDef_all h))))
  refine forall_congr' fun c1 => forall_congr' fun c2 => forall_congr' fun c3 => forall_congr' fun
      c4 => ?_
  have e0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4 : Fin 5 → PAM M) 0 = args 0
      := rfl
  have e1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4 : Fin 5 → PAM M) 1 = c1 :=
      rfl
  have e2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4 : Fin 5 → PAM M) 2 = c2 :=
      rfl
  have e3 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4 : Fin 5 → PAM M) 3 = c3 :=
      rfl
  have e4 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4 : Fin 5 → PAM M) 4 = c4 :=
      rfl
  rw [e0, e1, e2, e3, e4]

omit [PAModel M] in
theorem paDef1_all5 {Q : PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → Prop}
    (h : PADefN 6 (fun xs : Fin 6 → PAM M => Q (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5))) :
    PADef1 (fun v => ∀ c1 c2 c3 c4 c5, Q v c1 c2 c3 c4 c5) := by
  refine paDefN_congr (fun args => ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all h)))))
  refine forall_congr' fun c1 => forall_congr' fun c2 => forall_congr' fun c3 => forall_congr' fun
      c4 => forall_congr' fun c5 => ?_
  have e0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4) c5 : Fin 6 → PAM
      M) 0 = args 0 := rfl
  have e1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4) c5 : Fin 6 → PAM
      M) 1 = c1 := rfl
  have e2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4) c5 : Fin 6 → PAM
      M) 2 = c2 := rfl
  have e3 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4) c5 : Fin 6 → PAM
      M) 3 = c3 := rfl
  have e4 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4) c5 : Fin 6 → PAM
      M) 4 = c4 := rfl
  have e5 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3) c4) c5 : Fin 6 → PAM
      M) 5 = c5 := rfl
  rw [e0, e1, e2, e3, e4, e5]

omit [PAModel M] in
theorem paDef1_all7 {Q : PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → Prop}
    (h : PADefN 8 (fun xs : Fin 8 → PAM M => Q (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs
        7))) :
    PADef1 (fun v => ∀ c1 c2 c3 c4 c5 c6 c7, Q v c1 c2 c3 c4 c5 c6 c7) := by
  refine paDefN_congr (fun args => ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all
      (paDef_all (paDef_all h)))))))
  refine forall_congr' fun c1 => forall_congr' fun c2 => forall_congr' fun c3 => forall_congr' fun
      c4 => forall_congr' fun c5 => forall_congr' fun c6 => forall_congr' fun c7 => ?_
  have e0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 0 = args 0 := rfl
  have e1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 1 = c1 := rfl
  have e2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 2 = c2 := rfl
  have e3 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 3 = c3 := rfl
  have e4 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 4 = c4 := rfl
  have e5 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 5 = c5 := rfl
  have e6 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 6 = c6 := rfl
  have e7 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1) c2) c3)
      c4) c5) c6) c7 : Fin 8 → PAM M) 7 = c7 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

omit [PAModel M] in
theorem paDef1_all8 {Q : PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M →
    Prop}
    (h : PADefN 9 (fun xs : Fin 9 → PAM M => Q (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs
        7) (xs 8))) :
    PADef1 (fun v => ∀ c1 c2 c3 c4 c5 c6 c7 c8, Q v c1 c2 c3 c4 c5 c6 c7 c8) := by
  refine paDefN_congr (fun args => ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all
      (paDef_all (paDef_all (paDef_all h))))))))
  refine forall_congr' fun c1 => forall_congr' fun c2 => forall_congr' fun c3 => forall_congr' fun
      c4 => forall_congr' fun c5 => forall_congr' fun c6 => forall_congr' fun c7 => forall_congr'
      fun c8 => ?_
  have e0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 0 = args 0 := rfl
  have e1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 1 = c1 := rfl
  have e2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 2 = c2 := rfl
  have e3 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 3 = c3 := rfl
  have e4 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 4 = c4 := rfl
  have e5 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 5 = c5 := rfl
  have e6 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 6 = c6 := rfl
  have e7 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 7 = c7 := rfl
  have e8 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc args c1)
      c2) c3) c4) c5) c6) c7) c8 : Fin 9 → PAM M) 8 = c8 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]

end ConjectureMachines.Zf157.Arith
