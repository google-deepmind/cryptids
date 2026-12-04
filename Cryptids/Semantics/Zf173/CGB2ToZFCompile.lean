/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2ToZFAxioms

/-!
# CGB2 → ZF: Hilbert Compiler (`Cryptids.Semantics.Zf173.CGB2ToZFCompile`)

Every `CGB2Proof c` (`C_NEQ + G_B2`) compiles to an `ND ZFAx` proof of the
`WF`-relativized decoding `cgbRel K c` under `WF` hypotheses on its free variables, given the
relativized gated hull axiom `G` (`GAxStmt`, proved from `HullWFStmt` in `CGB2ToZF`).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- The relativized gated hull axiom scheme `G` (under `WF d`). -/
def GAxStmt : Prop :=
  ∀ (K a d h : Nat), a ≠ d → a ≠ h → cAxG a d h ≤ K →
    ND ZFAx [fWF K d] (cgbRel K (cAxG a d h))

theorem cI_ge_four_mul (X Y : Nat) : 4 * X + 4 ≤ cI X Y := by
  unfold cI; have := left_le_cPair X Y; omega

theorem cAxG_bound (a d h : Nat) : max a (max d h) + 8 ≤ cAxG a d h := by
  have h0 := cI_ge_four_mul (cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))) cF
  have h1 := left_lt_cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))
  have h2 := left_lt_cI (cM d h) (cQ a (cM d h))
  have h3 := right_lt_cI (cM d h) (cQ a (cM d h))
  have h4 := left_lt_cM d h
  have h5 := right_lt_cM d h
  have h6 := right_lt_cQ a (cM d h)
  have he : cAxG a d h = cI (cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))) cF := rfl
  have hv : cVMQ a d h = cI (cM d h) (cQ a (cM d h)) := rfl
  rw [he]
  omega

/-- `[0, n)` as a list. -/
def natUpto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natUpto n

theorem natUpto_lt {v : Nat} : ∀ {n : Nat}, v ∈ natUpto n → v < n
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ ht => exact Nat.lt_succ_of_lt (natUpto_lt ht)

theorem natUpto_mem {v : Nat} : ∀ {n : Nat}, v < n → v ∈ natUpto n
  | 0, h => absurd h (Nat.not_lt_zero v)
  | n + 1, h => by
    if hv : v = n then
      subst hv; exact List.Mem.head _
    else
      exact List.Mem.tail _ (natUpto_mem (by omega))

/-- Remove a variable from a list. -/
def dropVar (d : Nat) : List Nat → List Nat
  | [] => []
  | v :: L => if v = d then dropVar d L else v :: dropVar d L

theorem mem_dropVar {d v : Nat} : ∀ {L : List Nat}, v ∈ dropVar d L → v ∈ L ∧ v ≠ d
  | [], h => nomatch h
  | w :: L, h => by
    simp only [dropVar] at h
    if hw : w = d then
      rw [ite_eq_left hw] at h
      have := mem_dropVar h
      exact ⟨List.Mem.tail _ this.1, this.2⟩
    else
      rw [ite_eq_right hw] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hw⟩
      | tail _ ht =>
        have := mem_dropVar ht
        exact ⟨List.Mem.tail _ this.1, this.2⟩

theorem dropVar_mem {d v : Nat} (hvd : v ≠ d) : ∀ {L : List Nat}, v ∈ L → v ∈ dropVar d L
  | [], h => nomatch h
  | w :: L, h => by
    simp only [dropVar]
    if hw : w = d then
      rw [ite_eq_left hw]
      cases h with
      | head => exact absurd hw hvd
      | tail _ ht => exact dropVar_mem hvd ht
    else
      rw [ite_eq_right hw]
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (dropVar_mem hvd ht)

theorem lt_freshVar_of_hasFree {φ : FOFormula} {v : Nat} (h : φ.hasFree v = true) :
    v < φ.freshVar := by
  if hv : φ.freshVar ≤ v then
    have h2 := FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_of_ge_freshVar φ hv)
    rw [h2] at h; exact absurd h Bool.false_ne_true
  else
    omega

theorem cgbDec_hasFree_lt {c v : Nat} (h : (cgbDec c).hasFree v = true) : v < c :=
  Nat.lt_of_lt_of_le (lt_freshVar_of_hasFree h) (cgbDec_freshVar c)

/-- **Hilbert compiler** `CGB2Proof c ⟹ WF(S) ⊢ rel_K(τ' c)`. -/
theorem cgb2_compile (kS : StagesKit) (hG : GAxStmt) {c : Nat} (hc : CGB2Proof c) :
    ∀ (K : Nat) (S : List Nat), c ≤ K → (∀ v ∈ S, v < K) →
      (∀ v, (cgbDec c).hasFree v = true → v ∈ S) → ND ZFAx (S.map (fWF K)) (cgbRel K c) := by
  induction hc with
  | ax0 =>
    intro K S _ _ _
    simp only [cgbRel, relK, cgbDec_zero, FOFormula.relativize]
    exact ND.topI
  | axA16 a d h =>
    intro K S hK _ hF; exact ax_A16 kS K a d h hK S hF
  | axA5' a d h =>
    intro K S hK _ _; exact ND.weakenNil (ax_A5 K a d h hK)
  | axA2 d h =>
    intro K S hK _ hF; exact ax_A2 kS K d h hK S hF
  | axA7 a d h u _ =>
    intro K S _ _ _; exact ND.weakenNil (ax_A7 K a d h u)
  | axG a d h had hah =>
    intro K S hK _ hF
    have hb := cAxG_bound a d h
    have hd : d < K := by
      have : d ≤ max a (max d h) := Nat.le_trans (Nat.le_max_left d h) (Nat.le_max_right _ _)
      omega
    exact axWrap kS [d] S hK (fun v hv => by
      cases hv with
      | head => exact hd
      | tail _ ht => nomatch ht) hF (hG K a d h had hah hK)
  | @mp a b _ _ ih1 ih2 =>
    intro K S hK hS hF
    have haN : a ≤ cI a b := left_le_cI a b
    have hbN : b ≤ cI a b := right_le_cI a b
    have hL : ∀ v ∈ natUpto (cI a b), v < K + cI a b := fun v hv => by
      have := natUpto_lt hv; omega
    have hLS : ∀ v ∈ natUpto (cI a b) ++ S, v < K + cI a b := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h1
      · exact hL v h1
      · have := hS v h1; omega
    have hFN : ∀ c', c' ≤ cI a b → ∀ v, (cgbDec c').hasFree v = true →
        v ∈ natUpto (cI a b) ++ S := fun c' hc' v hv =>
      List.mem_append_left _ (natUpto_mem (Nat.lt_of_lt_of_le (cgbDec_hasFree_lt hv) hc'))
    have d1 := ih1 (K + cI a b) _ (by omega) hLS (hFN _ (Nat.le_refl _))
    have d2 := ih2 (K + cI a b) _ (by omega) hLS (hFN _ haN)
    have d3 : ND ZFAx ((natUpto (cI a b) ++ S).map (fWF (K + cI a b))) (cgbRel (K + cI a b) b) :=
      .impE (.impE (ND.iffEL (cgbRel_cI_iff (K + cI a b) a b)) d1) d2
    have d4 := ndDischarge kS S _ (natUpto (cI a b)) hL (fun v hv hf => hF v (by
      rw [cgbRel_hasFree (by omega) (hL v hv)] at hf; exact hf)) d3
    have d5 := wfCtx_shift kS (K := K) (K' := K + cI a b) hS
      (fun v hv => by have := hS v hv; omega) d4
    exact .impE (ND.iffER (cgbRel_shift kS hK (by omega))) d5
  | @gen d a _ ih =>
    intro K S hK hS hF
    have hdK : d < K := Nat.lt_of_lt_of_le (right_lt_cQ d a) hK
    have haK : a ≤ K := Nat.le_trans (Nat.le_of_lt (body_lt_cQ d a)) hK
    have d1 := ih K (d :: dropVar d S) haK (fun v hv => by
        cases hv with
        | head => exact hdK
        | tail _ ht => exact hS v (mem_dropVar ht).1)
      (fun v hv => by
        if hvd : v = d then
          subst hvd; exact List.Mem.head _
        else
          refine List.Mem.tail _ (dropVar_mem hvd (hF v ?_))
          rw [cgbDec_cQ]
          simp [FOFormula.hasFree, natEq_false_of_ne hvd, hv])
    have d2 : ND ZFAx ((dropVar d S).map (fWF K)) (cgbRel K (cQ d a)) := by
      rw [cgbRel_cQ]
      exact ND.allI_free (fun ψ hψ => by
        rcases List.mem_map.mp hψ with ⟨v, hv, rfl⟩
        exact fWF_hasFree (Ne.symm (mem_dropVar hv).2) hdK) (.impI d1)
    exact .weaken (fun ψ hψ => by
      rcases List.mem_map.mp hψ with ⟨v, hv, rfl⟩
      exact List.mem_map.mpr ⟨v, (mem_dropVar hv).1, rfl⟩) d2

/-- `CGB2Inconsistent → ZFInconsistent`, given the relativized gated hull axiom. -/
theorem zfInconsistent_of_cgb2Inconsistent_of_G (kS : StagesKit) (hG : GAxStmt)
    (h : CGB2Inconsistent) : ZFInconsistent := by
  have d := cgb2_compile kS hG h 1 [] (Nat.le_refl _) (fun _ hv => nomatch hv)
    (fun v hv => by rw [cgbDec_one] at hv; exact Bool.noConfusion hv)
  rw [cgbRel_one] at d
  exact ZFProvable.mp (ndZFAx_to_zfProvable d) (zfEfqBot (zfMem 0 0))

end ConjectureMachines.Semantics.Zf173
