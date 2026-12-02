/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFToCGB2Ax

/-!
# Replacement under the bisimulation interpretation (`Cryptids.Semantics.Zf173.ZFToCGB2Rep`)

For every parameter code `φ`, `ND CGB2Ax [] ((decodeZF (axRep φ)).interp foBisim foMemQ)`, from
`SOpsKit` (collection + separation) and `BisimKit`.
-/


attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

open FOFormula

/-! ## 1. Substitution lemmas -/

namespace FOFormula

theorem ren_comm {a b c d : Nat} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (v : Nat) :
    (if (if v = a then b else v) = c then d else (if v = a then b else v)) =
      (if (if v = c then d else v) = a then b else (if v = c then d else v)) := by
  if h1 : v = a then
    subst h1; simp [hbc, hac]
  else if h2 : v = c then
    subst h2; simp [h1, Ne.symm had]
  else
    simp [h1, h2]

theorem subst_comm {a b c d : Nat} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) :
    ∀ (φ : FOFormula), (φ.subst a b).subst c d = (φ.subst c d).subst a b
  | .bot => rfl
  | .eq x y => by simp only [subst, ren_comm hac had hbc]
  | .mem x y => by simp only [subst, ren_comm hac had hbc]
  | .imp φ ψ => by simp only [subst, subst_comm hac had hbc φ, subst_comm hac had hbc ψ]
  | .all z φ => by
    if hza : z = a then
      subst hza; simp [subst, hac]
    else if hzc : z = c then
      subst hzc; simp [subst, hza]
    else
      simp [subst, hza, hzc, subst_comm hac had hbc φ]

theorem subst_subst_trans {x z y : Nat} :
    ∀ (φ : FOFormula), φ.usesVar z = false → (φ.subst x z).subst z y = φ.subst x y
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    congr 1
    · if ha : a = x then simp [ha] else simp [ha, Ne.symm h.1]
    · if hb : b = x then simp [hb] else simp [hb, Ne.symm h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    congr 1
    · if ha : a = x then simp [ha] else simp [ha, Ne.symm h.1]
    · if hb : b = x then simp [hb] else simp [hb, Ne.symm h.2]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp only [subst, subst_subst_trans φ h.1, subst_subst_trans ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hw : w = x then
      subst hw; simp [subst, Ne.symm h.1, subst_noop φ h.2]
    else
      simp [subst, hw, Ne.symm h.1, subst_subst_trans φ h.2]

theorem freeFor_of_hasFree_false {x y : Nat} :
    ∀ (φ : FOFormula), φ.hasFree x = false → φ.freeFor x y = true
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .imp φ ψ, h => by
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp [freeFor, freeFor_of_hasFree_false φ h.1, freeFor_of_hasFree_false ψ h.2]
  | .all z φ, h => by
    if hz : z = x then
      simp [freeFor, hz]
    else
      have hφ : φ.hasFree x = false := by
        simp only [hasFree, natEq_false_of_ne (Ne.symm hz), Bool.not_false, Bool.true_and] at h
        exact h
      simp [freeFor, hz, hφ, freeFor_of_hasFree_false φ hφ]

theorem freeFor_of_hasBound_false {x y : Nat} :
    ∀ (φ : FOFormula), φ.hasBound y = false → φ.freeFor x y = true
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .imp φ ψ, h => by
    simp only [hasBound, Bool.or_eq_false_iff] at h
    simp [freeFor, freeFor_of_hasBound_false φ h.1, freeFor_of_hasBound_false ψ h.2]
  | .all z φ, h => by
    simp only [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hz : z = x then
      simp [freeFor, hz]
    else
      simp [freeFor, hz, natEq_false_of_ne (Ne.symm h.1), freeFor_of_hasBound_false φ h.2]

theorem freshVar_subst_le {x y : Nat} :
    ∀ (φ : FOFormula), (φ.subst x y).freshVar ≤ max φ.freshVar (y + 1)
  | .bot => Nat.zero_le _
  | .eq a b => by
    simp only [subst, freshVar]
    if ha : a = x then
      if hb : b = x then simp only [ha, hb, ite_true]; omega
      else simp only [ha, hb, ite_true, ite_false]; omega
    else
      if hb : b = x then simp only [ha, hb, ite_true, ite_false]; omega
      else simp only [ha, hb, ite_false]; omega
  | .mem a b => by
    simp only [subst, freshVar]
    if ha : a = x then
      if hb : b = x then simp only [ha, hb, ite_true]; omega
      else simp only [ha, hb, ite_true, ite_false]; omega
    else
      if hb : b = x then simp only [ha, hb, ite_true, ite_false]; omega
      else simp only [ha, hb, ite_false]; omega
  | .imp φ ψ => by
    have h1 := freshVar_subst_le (x := x) (y := y) φ
    have h2 := freshVar_subst_le (x := x) (y := y) ψ
    simp only [subst, freshVar]; omega
  | .all z φ => by
    have h1 := freshVar_subst_le (x := x) (y := y) φ
    simp only [subst]
    if hz : z = x then simp only [hz, ite_true, freshVar]; omega
    else simp only [hz, ite_false, freshVar]; omega

end FOFormula

/-! ## 2. Interpretation congruences for `(foBisim, foMemQ)` -/

/-- The bisimulation interpretation. -/
abbrev bI (φ : FOFormula) : FOFormula := φ.interp foBisim foMemQ

section Congr

variable (kB : BisimKit)
include kB

theorem hasFree_bI (v : Nat) (φ : FOFormula) : (bI φ).hasFree v = φ.hasFree v :=
  FOFormula.hasFree_interp _ _ kB.hasFree_bisim kB.hasFree_memQ v φ

/-- Leibniz congruence of interpreted formulas. -/
theorem iEq (x y : Nat) (φ : FOFormula) (h : φ.freeFor x y = true) :
    ND CGB2Ax [.eq x y] (.iff (bI φ) (bI (φ.subst x y))) :=
  ND.interp_congr FOFormula.eq foBisim foMemQ
    (fun v a b hva hvb => by simp [FOFormula.hasFree, natEq_false_of_ne hva, natEq_false_of_ne hvb])
    (fun a => .eqRefl a)
    (fun a a' b b' => .impI (.impI (kB.bisim_congr _ a a' b b' ND.hyp1 ND.hyp0)))
    (fun a a' b b' => .impI (.impI (kB.memQ_congr _ a a' b b' ND.hyp1 ND.hyp0)))
    x y φ h

/-- Bisimulation congruence of interpreted formulas. -/
theorem iBis (x y : Nat) (φ : FOFormula) (h : φ.freeFor x y = true) :
    ND CGB2Ax [foBisim x y] (.iff (bI φ) (bI (φ.subst x y))) :=
  ND.interp_congr foBisim foBisim foMemQ
    (fun v a b hva hvb => by rw [kB.hasFree_bisim]; simp [natEq_false_of_ne hva,
      natEq_false_of_ne hvb])
    (fun a => kB.refl _ a)
    (fun a a' b b' => .impI (.impI (ND.iffI
      (.impI (kB.trans _ a' a b' (kB.symm _ a a' ND.hyp2) (kB.trans _ a b b' ND.hyp0 ND.hyp1)))
      (.impI (kB.trans _ a a' b ND.hyp2 (kB.trans _ a' b' b ND.hyp0 (kB.symm _ b b' ND.hyp1)))))))
    (fun a a' b b' => .impI (.impI (ND.iffI
      (.impI (memQ_congrR kB ND.hyp1 (memQ_congrL kB ND.hyp2 ND.hyp0)))
      (.impI (memQ_congrR kB (kB.symm _ b b' ND.hyp1) (memQ_congrL kB
        (kB.symm _ a a' ND.hyp2) ND.hyp0))))))
    x y φ h

/-- Template families are `Fam1`. -/
theorem fam1_templ (T : FOFormula) (X K : Nat) (hX : X < K) (hT : T.freshVar ≤ K) :
    Fam1 (fun c => bI (T.subst X c)) K := by
  have hTf : ∀ v, K ≤ v → T.hasFree v = false := fun v hv =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_of_ge_freshVar T (by omega))
  have hTb : ∀ v, K ≤ v → T.hasBound v = false := fun v hv =>
    FOFormula.hasBound_eq_false_of_usesVar (FOFormula.usesVar_of_ge_freshVar T (by omega))
  refine ⟨fun a v hv hva => ?_, fun a₁ a₂ ha₁ ha₂ => ?_⟩
  · rw [hasFree_bI kB, FOFormula.hasFree_subst_ne (by omega) hva]; exact hTf v hv
  · refine .impI ?_
    -- route through `X`
    have hL : ∀ a, K ≤ a → ND CGB2Ax [.eq X a] (.iff (bI T) (bI (T.subst X a))) := fun a ha =>
      iEq kB X a T (FOFormula.freeFor_of_hasBound_false T (hTb a ha))
    have hfX : ∀ a,
      K ≤ a → (FOFormula.iff (bI (T.subst X a₁)) (bI (T.subst X a₂))).hasFree X = false := by
      intro _ _
      simp only [FOFormula.hasFree, hasFree_bI kB,
        FOFormula.hasFree_subst_self_false (show X ≠ a₁ by omega),
        FOFormula.hasFree_subst_self_false (show X ≠ a₂ by omega)]; rfl
    refine ND.exE_free (x := X) (fun χ hχ => by
        cases hχ with
        | head => simp [FOFormula.hasFree, natEq_false_of_ne (show X ≠ a₁ by omega),
            natEq_false_of_ne (show X ≠ a₂ by omega)]
        | tail _ ht => cases ht)
      (hfX a₁ ha₁) (ND.b7 X a₁) ?_
    have h1 : ND CGB2Ax [.eq X a₁, .eq a₁ a₂] (.iff (bI T) (bI (T.subst X a₁))) :=
      ND.impE (ND.weakenNil (.impI (hL a₁ ha₁))) ND.hyp0
    have h2 : ND CGB2Ax [.eq X a₁, .eq a₁ a₂] (.iff (bI T) (bI (T.subst X a₂))) :=
      ND.impE (ND.weakenNil (.impI (hL a₂ ha₂))) (ND.eqTrans' ND.hyp0 ND.hyp1)
    exact ND.iffTrans (ND.iffSymm h1) h2

/-- Two-hole template families are `Fam2`. -/
theorem fam2_templ (T : FOFormula) (X Y K : Nat) (hXY : X ≠ Y) (hX : X < K) (hY : Y < K)
    (hT : T.freshVar ≤ K) : Fam2 (fun a b => bI ((T.subst X a).subst Y b)) K := by
  have hTf : ∀ v, K ≤ v → T.hasFree v = false := fun v hv =>
    FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_of_ge_freshVar T (by omega))
  have hTb : ∀ v, K ≤ v → T.hasBound v = false := fun v hv =>
    FOFormula.hasBound_eq_false_of_usesVar (FOFormula.usesVar_of_ge_freshVar T (by omega))
  refine ⟨fun a b v hv hva hvb => ?_, fun a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ => ?_⟩
  · rw [hasFree_bI kB, FOFormula.hasFree_subst_ne (by omega) hvb,
      FOFormula.hasFree_subst_ne (by omega) hva]
    exact hTf v hv
  · refine .impI (.impI ?_)
    have hL : ∀ a b, K ≤ a → K ≤ b →
        ND CGB2Ax [.eq Y b, .eq X a] (.iff (bI T) (bI ((T.subst X a).subst Y b))) := by
      intro a b ha hb
      have hA := iEq kB X a T (FOFormula.freeFor_of_hasBound_false T (hTb a ha))
      have hB := iEq kB Y b (T.subst X a) (FOFormula.freeFor_of_hasBound_false _
        (by rw [FOFormula.hasBound_subst]; exact hTb b hb))
      exact ND.iffTrans (ND.weaken1 hA) (ND.weaken (fun χ hχ => by
        cases hχ with
        | head => exact List.Mem.head _
        | tail _ ht => cases ht) hB)
    have hfr : ∀ v a b, v ≠ a → v ≠ b → (v = X ∨ v = Y) →
        (bI ((T.subst X a).subst Y b)).hasFree v = false := by
      intro v a b hva hvb hv
      rw [hasFree_bI kB]
      rcases hv with rfl | rfl
      · rw [FOFormula.hasFree_subst_ne hXY hvb]; exact FOFormula.hasFree_subst_self_false hva T
      · exact FOFormula.hasFree_subst_self_false hvb _
    refine ND.exE_free (x := X) (fun χ hχ => by
        cases hχ with
        | head => simp [FOFormula.hasFree, natEq_false_of_ne (show X ≠ b₁ by omega),
            natEq_false_of_ne (show X ≠ b₂ by omega)]
        | tail _ ht => cases ht with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (show X ≠ a₁ by omega),
              natEq_false_of_ne (show X ≠ a₂ by omega)]
          | tail _ ht2 => cases ht2)
      (by simp only [FOFormula.hasFree, hfr X a₁ b₁ (by omega) (by omega) (Or.inl rfl),
            hfr X a₂ b₂ (by omega) (by omega) (Or.inl rfl)]; rfl)
      (ND.b7 X a₁) ?_
    refine ND.exE_free (x := Y) (fun χ hχ => by
        cases hχ with
        | head => simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hXY),
            natEq_false_of_ne (show Y ≠ a₁ by omega)]
        | tail _ ht => cases ht with
          | head => simp [FOFormula.hasFree, natEq_false_of_ne (show Y ≠ b₁ by omega),
              natEq_false_of_ne (show Y ≠ b₂ by omega)]
          | tail _ ht2 => cases ht2 with
            | head => simp [FOFormula.hasFree, natEq_false_of_ne (show Y ≠ a₁ by omega),
                natEq_false_of_ne (show Y ≠ a₂ by omega)]
            | tail _ ht3 => cases ht3)
      (by simp only [FOFormula.hasFree, hfr Y a₁ b₁ (by omega) (by omega) (Or.inr rfl),
            hfr Y a₂ b₂ (by omega) (by omega) (Or.inr rfl)]; rfl)
      (ND.b7 Y b₁) ?_
    -- ctx [Y = b₁, X = a₁, b₁ = b₂, a₁ = a₂]
    have h1 : ND CGB2Ax [.eq Y b₁, .eq X a₁, .eq b₁ b₂, .eq a₁ a₂]
        (.iff (bI T) (bI ((T.subst X a₁).subst Y b₁))) :=
      ND.impE (ND.impE (ND.weakenNil (.impI (.impI (hL a₁ b₁ ha₁ hb₁)))) ND.hyp1) ND.hyp0
    have h2 : ND CGB2Ax [.eq Y b₁, .eq X a₁, .eq b₁ b₂, .eq a₁ a₂]
        (.iff (bI T) (bI ((T.subst X a₂).subst Y b₂))) :=
      ND.impE (ND.impE (ND.weakenNil (.impI (.impI (hL a₂ b₂ ha₂ hb₂))))
        (ND.eqTrans' ND.hyp1 ND.hyp3)) (ND.eqTrans' ND.hyp0 ND.hyp2)
    exact ND.iffTrans (ND.iffSymm h1) h2

end Congr

/-! ## 3. Replacement -/

/-- Hypothesis of `axRep`: `∀3 ∃1 ∀2 (Ψ → 2 = 1)`. -/
def repHs (Ψ : FOFormula) : FOFormula := .all 3 (.ex 1 (.all 2 (.imp Ψ (.eq 2 1))))
/-- `∃3 (3 ∈ 0 ∧ Ψ)`. -/
def repRs (Ψ : FOFormula) : FOFormula := .ex 3 (.and (.mem 3 0) Ψ)
/-- Conclusion body of `axRep`. -/
def repBody (Ψ : FOFormula) : FOFormula :=
  .all 2 (.and (.imp (.mem 2 1) (repRs Ψ)) (.imp (repRs Ψ) (.mem 2 1)))

theorem decode_axRep (φ : Nat) :
    decodeZF (ConjectureMachines.axRep φ) =
      .imp (repHs (.all 1 (decodeZF φ))) (.ex 1 (repBody (.all 1 (decodeZF φ)))) := by
  simp [ConjectureMachines.axRep, ConjectureMachines.axRepRhs, repHs, repRs, repBody]

/-- Collection template `∀2 (Ψ → 2 = Y)` (holes `3`, `Y`). -/
def repTh (Ψ : FOFormula) (Y : Nat) : FOFormula := .all 2 (.imp Ψ (.eq 2 Y))
/-- Separation template `∃U (U ∈ 0 ∧ ∃V (Ψ[3:=U][2:=V] ∧ V = Y))` (hole `Y`). -/
def repPs (Ψ : FOFormula) (Y U V : Nat) : FOFormula :=
  .ex U (.and (.mem U 0) (.ex V (.and ((Ψ.subst 3 U).subst 2 V) (.eq V Y))))
def repθ (Ψ : FOFormula) (N a b : Nat) : FOFormula := bI (((repTh Ψ N).subst 3 a).subst N b)
def repψ (Ψ : FOFormula) (N c : Nat) : FOFormula := bI ((repPs Ψ N (N + 1) (N + 2)).subst N c)

def repHBv (Ψ : FOFormula) (N : Nat) : FOFormula :=
  .and (.all (N + 3) (.imp (foMemS (N + 3) 0) (.ex (N + 4) (.and (foMemS (N + 4) (N +
    5)) (repθ Ψ N (N + 3) (N + 4))))))
    (.all (N + 4) (.imp (foMemS (N + 4) (N + 5)) (.ex (N + 3) (.and (foMemS (N +
      3) 0) (repθ Ψ N (N + 3) (N + 4))))))

def repHC (Ψ : FOFormula) (N : Nat) : FOFormula :=
  .and (.all (N + 8) (.imp (.mem (N + 8) (N + 6)) (.or (.mem (N + 8) (N + 5)) (.eq (N + 8) (N +
    5)))))
    (.all (N + 7) (.iff (foMemS (N + 7) (N + 6)) (.and (foMemS (N + 7) (N + 5)) (repψ Ψ N (N +
      7)))))

theorem frc {v : Nat} {φ : FOFormula} {Γ : List FOFormula} (h : φ.hasFree v = false)
    (hΓ : ∀ χ ∈ Γ, χ.hasFree v = false) : ∀ χ ∈ φ :: Γ, χ.hasFree v = false := fun χ hχ => by
  cases hχ with
  | head => exact h
  | tail _ ht => exact hΓ χ ht

theorem frn {v : Nat} : ∀ χ ∈ ([] : List FOFormula), χ.hasFree v = false := fun _ h => by cases h

section RepMain

variable (kS : SOpsKit) (kB : BisimKit) (Ψ : FOFormula) (N : Nat)
  (hN4 : 4 ≤ N) (hNΨ : Ψ.freshVar ≤ N) (hΨ1 : Ψ.hasFree 1 = false)

include hNΨ in
theorem rep_Ψu {v : Nat} (hv : N ≤ v) : Ψ.usesVar v = false :=
  FOFormula.usesVar_of_ge_freshVar Ψ (by omega)

include hNΨ in
theorem rep_Ψf {v : Nat} (hv : N ≤ v) : Ψ.hasFree v = false :=
  FOFormula.hasFree_eq_false_of_usesVar (rep_Ψu Ψ N hNΨ hv)

include hNΨ in
theorem rep_Ψb {v : Nat} (hv : N ≤ v) : Ψ.hasBound v = false :=
  FOFormula.hasBound_eq_false_of_usesVar (rep_Ψu Ψ N hNΨ hv)

include hN4 hNΨ in
theorem repθ_eq (a b : Nat) (ha : N < a) (_hb : b ≠ 2) :
    ((repTh Ψ N).subst 3 a).subst N b = .all 2 (.imp (Ψ.subst 3 a) (.eq 2 b)) := by
  have hnoop : (Ψ.subst 3 a).subst N b = Ψ.subst 3 a :=
    FOFormula.subst_noop _ (FOFormula.usesVar_subst_ne (by omega) Ψ (rep_Ψu Ψ N hNΨ
      (Nat.le_refl N)))
  simp [repTh, FOFormula.subst, show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ N by omega,
    show N ≠ 3 by omega, hnoop]

include hN4 hNΨ in
theorem repψ_eq (c : Nat) (_hc1 : c ≠ N + 1) (_hc2 : c ≠ N + 2) :
    (repPs Ψ N (N + 1) (N + 2)).subst N c =
      .ex (N + 1) (.and (.mem (N + 1) 0) (.ex (N + 2) (.and ((Ψ.subst 3 (N + 1)).subst 2 (N +
        2)) (.eq (N + 2) c)))) := by
  have hnoop : ((Ψ.subst 3 (N + 1)).subst 2 (N + 2)).subst N c = (Ψ.subst 3 (N + 1)).subst 2 (N +
    2) :=
    FOFormula.subst_noop _ (FOFormula.usesVar_subst_ne (by omega) _
      (FOFormula.usesVar_subst_ne (by omega) Ψ (rep_Ψu Ψ N hNΨ (Nat.le_refl N))))
  simp [repPs, FOFormula.subst, show (0 : Nat) ≠ N by omega,
    hnoop]

include kB hN4 hNΨ hΨ1 in
theorem repθ_free (a b v : Nat) (hva : v ≠ a) (hvb : v ≠ b) (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ N ≤ v) :
    (repθ Ψ N a b).hasFree v = false := by
  rw [repθ, hasFree_bI kB]
  if h2 : v = 2 then
    subst h2
    simp [repTh, FOFormula.subst, FOFormula.hasFree, show (2 : Nat) ≠ 3 by decide,
      show (2 : Nat) ≠ N by omega]
  else if h3 : v = 3 then
    subst h3; rw [FOFormula.hasFree_subst_ne (by omega) hvb]
    exact FOFormula.hasFree_subst_self_false hva _
  else if hvN : v = N then
    subst hvN; exact FOFormula.hasFree_subst_self_false hvb _
  else
    have hΨv : Ψ.hasFree v = false := by
      rcases hv with rfl | rfl | rfl | hv
      · exact hΨ1
      · exact absurd rfl h2
      · exact absurd rfl h3
      · exact rep_Ψf Ψ N hNΨ hv
    rw [FOFormula.hasFree_subst_ne hvN hvb, FOFormula.hasFree_subst_ne h3 hva]
    simp [repTh, FOFormula.hasFree, hΨv, natEq_false_of_ne h2, natEq_false_of_ne hvN]

include kB hN4 hNΨ hΨ1 in
theorem repψ_free (c v : Nat) (hvc : v ≠ c) (hv0 : v ≠ 0) (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ N ≤ v) :
    (repψ Ψ N c).hasFree v = false := by
  rw [repψ, hasFree_bI kB]
  if hvN : v = N then
    subst hvN; exact FOFormula.hasFree_subst_self_false hvc _
  else
    rw [FOFormula.hasFree_subst_ne hvN hvc]
    if h1 : v = N + 1 then
      subst h1; simp [repPs, FOFormula.hasFree]
    else if h2' : v = N + 2 then
      subst h2'
      simp [repPs, FOFormula.hasFree, natEq_false_of_ne (show N + 2 ≠ N + 1 by omega),
        natEq_false_of_ne (show N + 2 ≠ 0 by omega)]
    else
      have hsub : ((Ψ.subst 3 (N + 1)).subst 2 (N + 2)).hasFree v = false := by
        if h2 : v = 2 then
          subst h2; exact FOFormula.hasFree_subst_self_false (by omega) _
        else
          rw [FOFormula.hasFree_subst_ne h2 h2']
          if h3 : v = 3 then
            subst h3; exact FOFormula.hasFree_subst_self_false (by omega) _
          else
            rw [FOFormula.hasFree_subst_ne h3 h1]
            rcases hv with rfl | rfl | rfl | hv
            · exact hΨ1
            · exact absurd rfl h2
            · exact absurd rfl h3
            · exact rep_Ψf Ψ N hNΨ hv
      simp [repPs, FOFormula.hasFree, hsub, natEq_false_of_ne h1, natEq_false_of_ne h2',
        natEq_false_of_ne hv0, natEq_false_of_ne hvN]

include hN4 hNΨ in
theorem repHs_free (v : Nat) (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ N ≤ v) : (repHs Ψ).hasFree v = false :=
  by
  rcases hv with rfl | rfl | rfl | hv
  · simp [repHs, FOFormula.hasFree, natEq]
  · simp [repHs, FOFormula.hasFree, natEq]
  · simp [repHs, FOFormula.hasFree, natEq]
  · simp [repHs, FOFormula.hasFree, rep_Ψf Ψ N hNΨ hv, natEq_false_of_ne (show v ≠ 1 by omega),
      natEq_false_of_ne (show v ≠ 2 by omega), natEq_false_of_ne (show v ≠ 3 by omega)]

include hN4 hNΨ hΨ1 in
theorem repRs_free (v : Nat) (hv : v = 1 ∨ v = 3 ∨ N ≤ v) : (repRs Ψ).hasFree v = false := by
  rcases hv with rfl | rfl | hv
  · simp [repRs, FOFormula.hasFree, natEq, hΨ1]
  · simp [repRs, FOFormula.hasFree]
  · simp [repRs, FOFormula.hasFree, rep_Ψf Ψ N hNΨ hv, natEq_false_of_ne (show v ≠ 0 by omega),
      natEq_false_of_ne (show v ≠ 3 by omega)]

include hN4 hNΨ hΨ1 in
theorem repBody_free (v : Nat) (hv : v = 2 ∨ N ≤ v) : (repBody Ψ).hasFree v = false := by
  rcases hv with rfl | hv
  · simp [repBody, FOFormula.hasFree]
  · simp [repBody, FOFormula.hasFree, repRs_free Ψ N hN4 hNΨ hΨ1 v (Or.inr (Or.inr hv)),
      natEq_false_of_ne (show v ≠ 1 by omega), natEq_false_of_ne (show v ≠ 2 by omega)]

include kB hN4 hNΨ hΨ1 in
theorem repHBv_free (v : Nat) (hv5 : v ≠ N + 5) (hv0 : v ≠ 0) (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ N ≤ v) :
    (repHBv Ψ N).hasFree v = false := by
  if h3 : v = N + 3 then
    subst h3
    simp (disch := omega) [repHBv, FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne]
  else if h4 : v = N + 4 then
    subst h4
    simp (disch := omega) [repHBv, FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne]
  else
    simp (disch := omega) [repHBv, FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne,
      repθ_free kB Ψ N hN4 hNΨ hΨ1 (N + 3) (N + 4) v h3 h4 hv]

include kB hN4 hNΨ hΨ1 in
theorem repHC_free (v : Nat) (hv5 : v ≠ N + 5) (hv6 : v ≠ N + 6) (hv0 : v ≠ 0)
    (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ N ≤ v) : (repHC Ψ N).hasFree v = false := by
  if h8 : v = N + 8 then
    subst h8
    simp (disch := omega) [repHC, FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne,
      repψ_free kB Ψ N hN4 hNΨ hΨ1 (N + 7) (N +
        8) (by omega) (by omega) (Or.inr (Or.inr (Or.inr (by omega))))]
  else if h7 : v = N + 7 then
    subst h7
    simp (disch := omega) [repHC, FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne]
  else
    simp (disch := omega) [repHC, FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne,
      repψ_free kB Ψ N hN4 hNΨ hΨ1 (N + 7) v h7 hv0 hv]

-- Freshness side conditions for the replacement proof (unhygienic: uses the section variables).
set_option hygiene false in
local macro "frs" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, FOFormula.hasFree,
    hasFree_foMemS,
  hasFree_foSingM, kB.hasFree_memQ, kB.hasFree_bisim, natEq_false_of_ne, hasFree_bI kB,
  FOFormula.hasFree_subst_ne, FOFormula.hasFree_subst_self_false,
  repHC_free kB Ψ N hN4 hNΨ hΨ1, repHBv_free kB Ψ N hN4 hNΨ hΨ1, repHs_free Ψ N hN4 hNΨ,
  repψ_free kB Ψ N hN4 hNΨ hΨ1, repθ_free kB Ψ N hN4 hNΨ hΨ1, repRs_free Ψ N hN4 hNΨ hΨ1,
  repBody_free Ψ N hN4 hNΨ hΨ1, rep_Ψf Ψ N hNΨ, hΨ1])

include kS kB hN4 hNΨ hΨ1 in
theorem nd_rep_core : ND CGB2Ax [] (.imp (bI (repHs Ψ)) (.ex 1 (bI (repBody Ψ)))) := by
  have hθfam : Fam2 (repθ Ψ N) (N + 3) :=
    fam2_templ kB (repTh Ψ N) 3 N (N + 3) (by omega) (by omega) (by omega)
      (by simp only [repTh, FOFormula.freshVar]; omega)
  have hψfam : Fam1 (repψ Ψ N) (N + 3) := by
    refine fam1_templ kB (repPs Ψ N (N + 1) (N + 2)) N (N + 3) (by omega) ?_
    have h1 := FOFormula.freshVar_subst_le (x := 3) (y := N + 1) Ψ
    have h2 := FOFormula.freshVar_subst_le (x := 2) (y := N + 2) (Ψ.subst 3 (N + 1))
    simp only [repPs, FOFormula.ex, FOFormula.and, FOFormula.not, FOFormula.freshVar]; omega
  have hCat : ∀ (Δ : List FOFormula) (c : Nat), repHC Ψ N ∈ Δ → c ≠ N + 7 → N + 3 ≤ c →
      ND CGB2Ax Δ (.iff (foMemS c (N + 6)) (.and (foMemS c (N + 5)) (repψ Ψ N c))) := by
    intro Δ c hmem hc7 hcK
    exact ND.allE_via_eq (x := N + 7) (y := c)
      (φ := .iff (foMemS (N + 7) (N + 6)) (.and (foMemS (N + 7) (N + 5)) (repψ Ψ N (N + 7))))
      (.impI (ND.iffCongr (foMemS_congr ND.hyp0 (.eqRefl _))
        (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl _))
          (ND.impE (ND.weakenNil (hψfam.congr (N + 7) c (by omega) hcK)) ND.hyp0))))
      (by simp (disch := omega) [FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne,
            hψfam.free c (N + 7) (by omega) (by omega)])
      (ND.andER (ND.hyp hmem))
  have hc1at : ∀ (Δ : List FOFormula) (a : Nat), repHBv Ψ N ∈ Δ → a ≠ N + 3 → a ≠ N + 4 →
    N + 3 ≤ a →
      ND CGB2Ax Δ (.imp (foMemS a 0) (.ex (N + 4) (.and (foMemS (N + 4) (N + 5)) (repθ Ψ N a (N +
        4))))) := by
    intro Δ a hmem ha3 ha4 haK
    exact ND.allE_via_eq (x := N + 3) (y := a)
      (φ := .imp (foMemS (N + 3) 0) (.ex (N + 4) (.and (foMemS (N + 4) (N + 5)) (repθ Ψ N (N +
        3) (N + 4)))))
      (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl 0))
        (ND.exCongr_free (frc (by simp (disch := omega) [FOFormula.hasFree, natEq_false_of_ne]) frn)
          (ND.andCongr (ND.iffRefl _)
            (ND.impE (ND.impE (ND.weakenNil (hθfam.congr (N + 3) a (N + 4) (N + 4) (by omega) haK
              (by omega) (by omega))) ND.hyp0) (.eqRefl _))))))
      (by simp (disch := omega) [FOFormula.hasFree, hasFree_foMemS, natEq_false_of_ne,
            hθfam.free a (N + 4) (N + 3) (by omega) (by omega) (by omega)])
      (ND.andEL (ND.hyp hmem))
  refine .impI ?_
  -- totality
  have htot : ND CGB2Ax [bI (repHs Ψ)]
      (.all (N + 3) (.imp (foMemS (N + 3) 0) (.ex (N + 4) (repθ Ψ N (N + 3) (N + 4))))) := by
    refine ND.allI_free (by frs) (.impI ?_)
    have hsubst : (FOFormula.ex 1 (.all 2 (.imp Ψ (.eq 2 1)))).subst 3 (N + 3) =
        .ex 1 (.all 2 (.imp (Ψ.subst 3 (N + 3)) (.eq 2 1))) := by simp [FOFormula.subst]
    have hc := iEq kB 3 (N + 3) (.ex 1 (.all 2 (.imp Ψ (.eq 2 1))))
      (FOFormula.freeFor_of_hasBound_false _
        (by simp (disch := omega) [FOFormula.hasBound, natEq_false_of_ne, rep_Ψb Ψ N hNΨ]))
    rw [hsubst] at hc
    have h1 : ND CGB2Ax [foMemS (N + 3) 0, bI (repHs Ψ)]
        (bI (.ex 1 (.all 2 (.imp (Ψ.subst 3 (N + 3)) (.eq 2 1))))) :=
      ND.allE_via_eq (.impI hc) (by frs) ND.hyp1
    refine ND.exE_free (by frs) (by frs) h1 ?_
    have hθeq : repθ Ψ N (N + 3) (N + 4) = bI (.all 2 (.imp (Ψ.subst 3 (N + 3)) (.eq 2 (N + 4)))) :=
      by
      rw [repθ, repθ_eq Ψ N hN4 hNΨ (N + 3) (N + 4) (by omega) (by omega)]
    have hn : (Ψ.subst 3 (N + 3)).subst (N + 4) 1 = Ψ.subst 3 (N + 3) :=
      FOFormula.subst_noop _ (FOFormula.usesVar_subst_ne (by omega) Ψ (rep_Ψu Ψ N hNΨ (by omega)))
    have hs2 : (FOFormula.all 2 (.imp (Ψ.subst 3 (N + 3)) (.eq 2 (N + 4)))).subst (N + 4) 1 =
        .all 2 (.imp (Ψ.subst 3 (N + 3)) (.eq 2 1)) := by
      simp [FOFormula.subst, show (2 : Nat) ≠ N + 4 by omega, hn]
    have hA : (Ψ.subst 3 (N + 3)).hasFree (N + 4) = false := by
      rw [FOFormula.hasFree_subst_ne (by omega) (by omega)]; exact rep_Ψf Ψ N hNΨ (by omega)
    have hc2 := iEq kB (N + 4) 1 (.all 2 (.imp (Ψ.subst 3 (N + 3)) (.eq 2 (N + 4))))
      (by simp [FOFormula.freeFor, show (2 : Nat) ≠ N + 4 by omega, natEq,
            FOFormula.freeFor_of_hasFree_false _ hA])
    rw [hs2, ← hθeq] at hc2
    exact ND.exI_via_eq (.impI hc2) (by frs) ND.hyp0
  -- collection
  have hcoll := ND.impE (kS.coll [bI (repHs Ψ)] (repθ Ψ N) (N + 3) (N + 5) 0 (N + 3) (N + 4) hθfam
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) htot
  refine ND.exE_free (φ := repHBv Ψ N) (by frs) (by frs) hcoll ?_
  -- separation
  have hsep := kS.sep [repHBv Ψ N,
    bI (repHs Ψ)] (repψ Ψ N) (N + 3) (N + 6) (N + 5) (N + 7) (N + 8) hψfam
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  refine ND.exE_free (φ := repHC Ψ N) (by frs) (by frs) hsep ?_
  -- witness `1 := N + 6`
  have hRs : (repRs Ψ).subst 1 (N + 6) = repRs Ψ := by
    simp [repRs, FOFormula.subst, FOFormula.subst_of_hasFree_false Ψ hΨ1]
  have hbody : (repBody Ψ).subst 1 (N + 6) =
      .all 2 (.and (.imp (.mem 2 (N + 6)) (repRs Ψ)) (.imp (repRs Ψ) (.mem 2 (N + 6)))) := by
    simp [repBody, FOFormula.subst, hRs]
  have hcb := iEq kB 1 (N + 6) (repBody Ψ) (FOFormula.freeFor_of_hasBound_false _
    (FOFormula.hasBound_eq_false_of_usesVar (FOFormula.usesVar_of_ge_freshVar _ (by
      simp only [repBody, repRs, FOFormula.ex, FOFormula.and, FOFormula.not, FOFormula.freshVar]
      omega))))
  rw [hbody] at hcb
  refine ND.exI_via_eq (.impI hcb) (by frs) ?_
  refine ND.allI_free (by frs) (ND.andI (.impI ?_) (.impI ?_))
  · -- forward: `2 ∈Q C → ∃3 (3 ∈Q 0 ∧ Ψ)`
    refine kB.memQ_elim _ 2 (N + 6) (N + 9) _ (by frs) (by frs) (by omega) (by omega) ND.hyp0 ?_
    refine ND.cut (ND.impE (ND.iffEL (hCat _ (N +
      9) (by simp) (by omega) (by omega))) (ND.andEL ND.hyp0)) ?_
    have hpsi : repψ Ψ N (N + 9) = .ex (N + 1) (.and (foMemQ (N + 1) 0) (.ex (N + 2)
        (.and (bI ((Ψ.subst 3 (N + 1)).subst 2 (N + 2))) (foBisim (N + 2) (N + 9))))) := by
      rw [repψ, repψ_eq Ψ N hN4 hNΨ (N + 9) (by omega) (by omega)]
      simp [bI, FOFormula.interp]
    refine ND.exE_free (x := N + 1) (by frs) (by frs) (by rw [← hpsi]; exact ND.andER ND.hyp0) ?_
    refine ND.exE_free (by frs) (by frs) (ND.andER ND.hyp0) ?_
    refine ND.cut (kB.trans
      _ (N + 2) (N + 9) 2 (ND.andER ND.hyp0) (kB.symm _ 2 (N + 9) (ND.andER ND.hyp3))) ?_
    have hU2 : (Ψ.subst 3 (N + 1)).usesVar (N + 2) = false :=
      FOFormula.usesVar_subst_ne (by omega) Ψ (rep_Ψu Ψ N hNΨ (by omega))
    have hcV : ND CGB2Ax [foBisim (N + 2) 2]
        (.iff (bI ((Ψ.subst 3 (N + 1)).subst 2 (N + 2))) (bI (Ψ.subst 3 (N + 1)))) := by
      have hc :=
        iBis kB (N + 2) 2 ((Ψ.subst 3 (N + 1)).subst 2 (N + 2)) (FOFormula.freeFor_subst_back _ hU2)
      rwa [FOFormula.subst_subst_cancel _ hU2] at hc
    refine ND.cut (ND.impE (ND.iffEL (ND.impE (ND.weakenNil (.impI hcV)) ND.hyp0))
      (ND.andEL ND.hyp1)) ?_
    have hc3 := iEq kB 3 (N + 1) (.and (.mem 3 0) Ψ)
      (FOFormula.freeFor_of_hasBound_false _
        (by simp (disch := omega) [FOFormula.hasBound, rep_Ψb Ψ N hNΨ]))
    have hs3 : (FOFormula.and (.mem 3 0) Ψ).subst 3 (N + 1) = .and (.mem (N + 1) 0) (Ψ.subst 3 (N +
      1)) := by
      simp [FOFormula.subst]
    rw [hs3] at hc3
    exact ND.exI_via_eq (.impI hc3) (by frs) (ND.andI (ND.andEL ND.hyp3) ND.hyp0)
  · -- backward: `∃3 (3 ∈Q 0 ∧ Ψ) → 2 ∈Q C`
    refine ND.exE_free (φ := bI (.and (.mem 3 0) Ψ)) (by frs) (by frs) ND.hyp0 ?_
    refine kB.memQ_elim _ 3 0 (N +
      10) _ (by frs) (by frs) (by omega) (by omega) (ND.andEL ND.hyp0) ?_
    have hcU : ND CGB2Ax [foBisim 3 (N + 10)] (.iff (bI Ψ) (bI (Ψ.subst 3 (N + 10)))) :=
      iBis kB 3 (N + 10) Ψ (FOFormula.freeFor_of_hasBound_false _ (rep_Ψb Ψ N hNΨ (by omega)))
    refine ND.cut (ND.impE (ND.iffEL (ND.impE (ND.weakenNil (.impI hcU)) (ND.andER ND.hyp0)))
      (ND.andER ND.hyp1)) ?_
    refine ND.exE_free (by frs) (by frs)
      (ND.impE (hc1at _ (N + 10) (by simp) (by omega) (by omega) (by omega)) (ND.andEL ND.hyp1)) ?_
    have hθeq : repθ Ψ N (N + 10) (N + 4) = .all 2 (.imp (bI (Ψ.subst 3 (N + 10))) (foBisim 2 (N +
      4))) := by
      rw [repθ, repθ_eq Ψ N hN4 hNΨ (N + 10) (N + 4) (by omega) (by omega)]
      simp [bI, FOFormula.interp]
    refine ND.cut (ND.impE (ND.allE_same_any (x := 2)
      (φ := .imp (bI (Ψ.subst 3 (N + 10))) (foBisim 2 (N + 4)))
      (by rw [← hθeq]; exact ND.andER ND.hyp0)) ND.hyp1) ?_
    refine kB.memQ_intro _ 2 (N + 6) (N + 4) ?_ ND.hyp0
    refine ND.impE (ND.iffER (hCat _ (N +
      4) (by simp) (by omega) (by omega))) (ND.andI (ND.andEL ND.hyp1) ?_)
    rw [repψ, repψ_eq Ψ N hN4 hNΨ (N + 4) (by omega) (by omega)]
    have hcU1 := iEq kB (N + 1) (N + 10)
      (.and (.mem (N + 1) 0) (.ex (N + 2) (.and ((Ψ.subst 3 (N + 1)).subst 2 (N + 2)) (.eq (N +
        2) (N + 4)))))
      (FOFormula.freeFor_of_hasBound_false _
        (by simp (disch := omega) [FOFormula.hasBound, FOFormula.hasBound_subst, natEq_false_of_ne,
              rep_Ψb Ψ N hNΨ]))
    have hcs : ((Ψ.subst 3 (N + 1)).subst 2 (N + 2)).subst (N + 1) (N + 10) =
      (Ψ.subst 3 (N + 10)).subst 2 (N + 2) := by
      rw [FOFormula.subst_comm (a := 2) (b := N + 2) (c := N + 1) (d := N +
        10) (by omega) (by omega) (by omega),
        FOFormula.subst_subst_trans _ (rep_Ψu Ψ N hNΨ (by omega))]
    have hsU : (FOFormula.and (.mem (N + 1) 0)
          (.ex (N + 2) (.and ((Ψ.subst 3 (N + 1)).subst 2 (N + 2)) (.eq (N + 2) (N +
            4))))).subst (N + 1) (N + 10) =
        .and (.mem (N + 10) 0) (.ex (N + 2) (.and ((Ψ.subst 3 (N + 10)).subst 2 (N + 2)) (.eq (N +
          2) (N + 4)))) := by
      simp [FOFormula.subst, show (0 : Nat) ≠ N + 1 by omega,
        hcs]
    rw [hsU] at hcU1
    refine ND.exI_via_eq (.impI hcU1) (by frs) (ND.andI (memQ_of_memS kB (ND.andEL ND.hyp3)) ?_)
    have hU2 : (Ψ.subst 3 (N + 10)).usesVar (N + 2) = false :=
      FOFormula.usesVar_subst_ne (by omega) Ψ (rep_Ψu Ψ N hNΨ (by omega))
    have hcV := iEq kB (N + 2) 2 (.and ((Ψ.subst 3 (N + 10)).subst 2 (N + 2)) (.eq (N + 2) (N + 4)))
      (by simp [FOFormula.freeFor, FOFormula.freeFor_subst_back _ hU2])
    have hsV :
      (FOFormula.and ((Ψ.subst 3 (N + 10)).subst 2 (N + 2)) (.eq (N + 2) (N + 4))).subst (N + 2) 2 =
        .and (Ψ.subst 3 (N + 10)) (.eq 2 (N + 4)) := by
      simp [FOFormula.subst, FOFormula.subst_subst_cancel _ hU2]
    rw [hsV] at hcV
    exact ND.exI_via_eq (.impI hcV) (by frs) (ND.andI ND.hyp2 ND.hyp0)

end RepMain

theorem nd_rep (kS : SOpsKit) (kB : BisimKit) (φ : Nat) :
    ND CGB2Ax [] ((decodeZF (ConjectureMachines.axRep φ)).interp foBisim foMemQ) := by
  rw [decode_axRep]
  exact nd_rep_core kS kB (.all 1 (decodeZF φ)) (max (FOFormula.all 1 (decodeZF φ)).freshVar 4)
    (by omega) (by omega) (by simp [FOFormula.hasFree])

end ConjectureMachines.Zf173.Logic
