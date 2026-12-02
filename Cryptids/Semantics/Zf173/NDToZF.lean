/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.FOLCore
public import Cryptids.Semantics.Zf173.ZFHilbert

/-!
# Constructive Natural Deduction Compiler `ND_to_ZFProvable` (`Cryptids.Semantics.Zf173.NDToZF`)

Compiles ANY constructive first-order Natural Deduction proof `ND ZFAx Γ φ` into O'Rear's
`ConjectureMachines.ZFProvable` (`Challenge.lean` / `Cryptids.Propositions`) with **ZERO
`Classical.choice`** (strictly `[]` or `["propext", "Quot.sound"]`, zero `sorry`, zero `ZFSet`).

Provides:
1. `FOFormula.toZFCode : FOFormula → Nat` (mapping `.bot ↦ zfBot := ¬(v₀ = v₀)`).
2. `zfEquiv` congruence toolkit bridging `FOFormula.{not, and, ex}` (`· → zfBot`) to
   `Challenge.lean`'s `zfNot`, `zfAnd`, `zfEx`.
3. `zfVacQuant_fo`, `zfLeibniz_fo`, `zfAllElim_fo`, and the full 14-rule compiler
   `nd_to_zfProvable` / `nd_to_zfProvable_nil`.
4. `ZFAx : FOFormula → Prop` (`foAxExt`, `foAxRep`, `foAxPow`, `foAxUni`, `foAxInf`) and
   `zfAx_sound : ∀ ψ, ZFAx ψ → ZFProvable ψ.toZFCode`.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. Formula Encoding `FOFormula → Nat` & `zfEquiv` Bridge -/

/-- Translate a structured `FOFormula` into an O'Rear `ZFProvable` Gödel number. -/
def toZFCode : FOFormula → Nat
  | .bot => zfBot
  | .eq x y => zfEq x y
  | .mem x y => zfMem x y
  | .imp φ ψ => zfImp (toZFCode φ) (toZFCode ψ)
  | .all x φ => zfAll x (toZFCode φ)

/-- Provable equivalence in `ZFProvable`. -/
def zfEquiv (a b : Nat) : Prop :=
  ZFProvable (zfImp a b) ∧ ZFProvable (zfImp b a)

theorem zfEquiv_refl (a : Nat) : zfEquiv a a :=
  ⟨zfId a, zfId a⟩

theorem zfEquiv_symm {a b : Nat} (h : zfEquiv a b) : zfEquiv b a :=
  ⟨h.2, h.1⟩

theorem zfEquiv_trans {a b c : Nat} (h1 : zfEquiv a b) (h2 : zfEquiv b c) : zfEquiv a c :=
  ⟨zfComp h1.1 h2.1, zfComp h2.2 h1.2⟩

theorem zfEquiv_imp {a₁ a₂ b₁ b₂ : Nat} (ha : zfEquiv a₁ a₂) (hb : zfEquiv b₁ b₂) :
    zfEquiv (zfImp a₁ b₁) (zfImp a₂ b₂) :=
  ⟨zfComp (ZFProvable.mp ha.2 (ZFProvable.b1 a₂ a₁ b₁)) (ZFProvable.mp hb.1 (zfB a₂ b₁ b₂)),
   zfComp (ZFProvable.mp ha.1 (ZFProvable.b1 a₁ a₂ b₂)) (ZFProvable.mp hb.2 (zfB a₁ b₂ b₁))⟩

theorem zfEquiv_not {a b : Nat} (h : zfEquiv a b) : zfEquiv (zfNot a) (zfNot b) :=
  ⟨ZFProvable.mp h.2 (zfContra1 b a), ZFProvable.mp h.1 (zfContra1 a b)⟩

theorem zfEquiv_all (x : Nat) {a b : Nat} (h : zfEquiv a b) : zfEquiv (zfAll x a) (zfAll x b) :=
  ⟨zfRM x h.1, zfRM x h.2⟩

theorem zfEquiv_not_impBot (c : Nat) : zfEquiv (zfImp c zfBot) (zfNot c) :=
  ⟨zfImpBotToNot c, zfNotToImpBot c⟩

theorem zfEquiv_foNot (φ : FOFormula) : zfEquiv (toZFCode (.not φ)) (zfNot (toZFCode φ)) :=
  zfEquiv_not_impBot (toZFCode φ)

theorem zfEquiv_foAnd (φ ψ : FOFormula) :
    zfEquiv (toZFCode (.and φ ψ)) (zfAnd (toZFCode φ) (toZFCode ψ)) := by
  unfold FOFormula.and zfAnd
  exact zfEquiv_trans (zfEquiv_foNot _)
    (zfEquiv_not (zfEquiv_imp (zfEquiv_refl _) (zfEquiv_foNot _)))

theorem zfEquiv_foEx (x : Nat) (φ : FOFormula) :
    zfEquiv (toZFCode (.ex x φ)) (zfEx x (toZFCode φ)) := by
  unfold FOFormula.ex zfEx
  exact zfEquiv_trans (zfEquiv_foNot _)
    (zfEquiv_not (zfEquiv_all x (zfEquiv_foNot _)))

/-! ## 2. Vacuous Quantification, Leibniz Substitution, and Universal Elimination -/

/-- Vacuous quantification for `FOFormula`: `φ.usesVar x = false → ⊢ φ → ∀x φ`. -/
theorem zfVacQuant_fo (x : Nat) :
    ∀ (φ : FOFormula), φ.usesVar x = false →
      ZFProvable (zfImp (toZFCode φ) (zfAll x (toZFCode φ)))
  | .bot, _ => zfEfqBot (zfAll x zfBot)
  | .eq a b, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    exact zfB6a_eq (Ne.symm h.1) h.2
  | .mem a b, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    exact zfB6a_mem (Ne.symm h.1) h.2
  | .imp φ ψ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at h
    have ha := zfVacQuant_fo x φ h.1
    have hb := zfVacQuant_fo x ψ h.2
    let p := toZFCode φ
    let q := toZFCode ψ
    let pq := zfImp p q
    let qpq := zfAll x pq
    have hb_to : ZFProvable (zfImp q qpq) := zfComp hb (zfRM x (zfK q p))
    have hna_to : ZFProvable (zfImp (zfNot p) qpq) :=
      zfComp (zfVacQuant_neg ha) (zfRM x (zfEfqNeg p q))
    -- In context `[¬qpq, p → q]`, derive `qpq`, then apply `b2 qpq`!
    have hstep : zfProvL [zfNot qpq, pq] qpq := by
      have hnb : zfProvL [zfNot qpq, pq] (zfNot q) :=
        zfProvL_mp (zfProvL_of_proof (ZFProvable.mp hb_to (zfContra1 q qpq)))
          (zfProvL_head _ _)
      have ha' : zfProvL [zfNot qpq, pq] p :=
        zfProvL_mp (zfProvL_of_proof (zfDne p))
          (zfProvL_mp (zfProvL_of_proof (ZFProvable.mp hna_to (zfContra1 (zfNot p) qpq)))
            (zfProvL_head _ _))
      have hq : zfProvL [zfNot qpq, pq] q :=
        zfProvL_mp (zfProvL_tail (zfProvL_head pq [])) ha'
      exact zfProvL_mp (zfProvL_mp (zfProvL_of_proof (ZFProvable.b3 q qpq)) hq) hnb
    have h1 : zfProvL [pq] (zfImp (zfNot qpq) qpq) := zfProvL_imp_intro hstep
    exact zfComp h1 (ZFProvable.b2 qpq)
  | .all z φ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    exact zfComp (zfRM z (zfVacQuant_fo x φ h.2)) (ZFProvable.b6b z x (toZFCode φ))

/-- Full Leibniz equivalence in `ZFProvable` when `x, y` are not bound in `φ`. -/
theorem zfLeibniz_fo (x y : Nat) :
    ∀ (φ : FOFormula), φ.hasBound x = false → φ.hasBound y = false →
      ZFProvable (zfImp (zfEq x y) (zfImp (toZFCode φ) (toZFCode (φ.subst x y)))) ∧
      ZFProvable (zfImp (zfEq x y) (zfImp (toZFCode (φ.subst x y)) (toZFCode φ)))
  | .bot, _, _ =>
    ⟨ZFProvable.mp (zfId zfBot) (zfK (zfImp zfBot zfBot) (zfEq x y)),
     ZFProvable.mp (zfId zfBot) (zfK (zfImp zfBot zfBot) (zfEq x y))⟩
  | .eq a b, _, _ => by
    simp only [FOFormula.subst, toZFCode]
    by_cases ha : a = x <;> by_cases hb : b = x
    · rw [ite_eq_left ha, ite_eq_left hb]
      subst a; subst b
      exact ⟨ZFProvable.mp (ZFProvable.mp (zfEqRefl y) (zfK (zfEq y y) (zfEq x x)))
          (zfK (zfImp (zfEq x x) (zfEq y y)) (zfEq x y)),
        ZFProvable.mp (ZFProvable.mp (zfEqRefl x) (zfK (zfEq x x) (zfEq y y)))
          (zfK (zfImp (zfEq y y) (zfEq x x)) (zfEq x y))⟩
    · rw [ite_eq_left ha, ite_eq_right hb]
      subst a
      refine ⟨?_, ?_⟩
      · exact ZFProvable.b8a x y b
      · exact zfComp (zfEqSymm x y) (ZFProvable.b8a y x b)
    · rw [ite_eq_right ha, ite_eq_left hb]
      subst b
      refine ⟨?_, ?_⟩
      · exact ZFProvable.mp (zfEqTrans a x y) (zfSwap (zfEq a x) (zfEq x y) (zfEq a y))
      · exact zfComp (zfEqSymm x y)
          (ZFProvable.mp (zfEqTrans a y x) (zfSwap (zfEq a y) (zfEq y x) (zfEq a x)))
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact ⟨ZFProvable.mp (zfId (zfEq a b)) (zfK (zfImp (zfEq a b) (zfEq a b)) (zfEq x y)),
        ZFProvable.mp (zfId (zfEq a b)) (zfK (zfImp (zfEq a b) (zfEq a b)) (zfEq x y))⟩
  | .mem a b, _, _ => by
    simp only [FOFormula.subst, toZFCode]
    by_cases ha : a = x <;> by_cases hb : b = x
    · rw [ite_eq_left ha, ite_eq_left hb]
      subst a; subst b
      refine ⟨?_, ?_⟩
      · refine @zfProvL_imp_intro [] (zfEq x y) (zfImp (zfMem x x) (zfMem y y))
          (zfProvL_imp_intro ?_)
        have hm1 : zfProvL [zfMem x x, zfEq x y] (zfMem y x) :=
          zfProvL_mp
            (zfProvL_mp (zfProvL_of_proof (ZFProvable.b8b x y x))
              (zfProvL_tail (zfProvL_head (zfEq x y) [])))
            (zfProvL_head (zfMem x x) [zfEq x y])
        exact zfProvL_mp
          (zfProvL_mp (zfProvL_of_proof (ZFProvable.b8c x y y))
            (zfProvL_tail (zfProvL_head (zfEq x y) []))) hm1
      · refine @zfProvL_imp_intro [] (zfEq x y) (zfImp (zfMem y y) (zfMem x x))
          (zfProvL_imp_intro ?_)
        have hsym : zfProvL [zfMem y y, zfEq x y] (zfEq y x) :=
          zfProvL_mp (zfProvL_of_proof (zfEqSymm x y))
            (zfProvL_tail (zfProvL_head (zfEq x y) []))
        have hm1 : zfProvL [zfMem y y, zfEq x y] (zfMem x y) :=
          zfProvL_mp (zfProvL_mp (zfProvL_of_proof (ZFProvable.b8b y x y)) hsym)
            (zfProvL_head (zfMem y y) [zfEq x y])
        exact zfProvL_mp (zfProvL_mp (zfProvL_of_proof (ZFProvable.b8c y x x)) hsym) hm1
    · rw [ite_eq_left ha, ite_eq_right hb]
      subst a
      exact ⟨ZFProvable.b8b x y b, zfComp (zfEqSymm x y) (ZFProvable.b8b y x b)⟩
    · rw [ite_eq_right ha, ite_eq_left hb]
      subst b
      exact ⟨ZFProvable.b8c x y a, zfComp (zfEqSymm x y) (ZFProvable.b8c y x a)⟩
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact ⟨ZFProvable.mp (zfId (zfMem a b)) (zfK (zfImp (zfMem a b) (zfMem a b)) (zfEq x y)),
        ZFProvable.mp (zfId (zfMem a b)) (zfK (zfImp (zfMem a b) (zfMem a b)) (zfEq x y))⟩
  | .imp φ ψ, hbx, hby => by
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hbx hby
    have ihφ := zfLeibniz_fo x y φ hbx.1 hby.1
    have ihψ := zfLeibniz_fo x y ψ hbx.2 hby.2
    simp only [FOFormula.subst, toZFCode]
    refine ⟨?_, ?_⟩
    · refine @zfProvL_imp_intro [] _ _ (zfProvL_imp_intro (zfProvL_imp_intro ?_))
      have hφ : zfProvL [toZFCode (φ.subst x y), zfImp (toZFCode φ) (toZFCode ψ),
        zfEq x y] (toZFCode φ) :=
        zfProvL_mp (zfProvL_mp (zfProvL_of_proof ihφ.2) (zfProvL_tail (zfProvL_tail
          (zfProvL_head _ _))))
          (zfProvL_head _ _)
      have hψ : zfProvL [toZFCode (φ.subst x y), zfImp (toZFCode φ) (toZFCode ψ),
        zfEq x y] (toZFCode ψ) :=
        zfProvL_mp (zfProvL_tail (zfProvL_head _ _)) hφ
      exact zfProvL_mp (zfProvL_mp (zfProvL_of_proof ihψ.1) (zfProvL_tail (zfProvL_tail
        (zfProvL_head _ _)))) hψ
    · refine @zfProvL_imp_intro [] _ _ (zfProvL_imp_intro (zfProvL_imp_intro ?_))
      have hφ' : zfProvL [toZFCode φ, zfImp (toZFCode (φ.subst x y)) (toZFCode (ψ.subst x y)),
        zfEq x y]
          (toZFCode (φ.subst x y)) :=
        zfProvL_mp (zfProvL_mp (zfProvL_of_proof ihφ.1) (zfProvL_tail (zfProvL_tail
          (zfProvL_head _ _))))
          (zfProvL_head _ _)
      have hψ' : zfProvL [toZFCode φ, zfImp (toZFCode (φ.subst x y)) (toZFCode (ψ.subst x y)),
        zfEq x y]
          (toZFCode (ψ.subst x y)) :=
        zfProvL_mp (zfProvL_tail (zfProvL_head _ _)) hφ'
      exact zfProvL_mp (zfProvL_mp (zfProvL_of_proof ihψ.2) (zfProvL_tail (zfProvL_tail
        (zfProvL_head _ _)))) hψ'
  | .all z φ, hbx, hby => by
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hbx hby
    simp only [FOFormula.subst, ite_eq_right (Ne.symm hbx.1), toZFCode]
    have ih := zfLeibniz_fo x y φ hbx.2 hby.2
    have hvac : ZFProvable (zfImp (zfEq x y) (zfAll z (zfEq x y))) := zfB6a_eq hbx.1 (Ne.symm hby.1)
    refine ⟨?_, ?_⟩
    · have h1 :
        ZFProvable (zfImp (zfAll z (zfEq x y)) (zfAll z (zfImp (toZFCode φ)
        (toZFCode (φ.subst x y))))) :=
        zfRM z ih.1
      exact zfComp (zfComp hvac h1) (ZFProvable.b4 z (toZFCode φ) (toZFCode (φ.subst x y)))
    · have h1 :
        ZFProvable (zfImp (zfAll z (zfEq x y)) (zfAll z (zfImp (toZFCode (φ.subst x y))
        (toZFCode φ)))) :=
        zfRM z ih.2
      exact zfComp (zfComp hvac h1) (ZFProvable.b4 z (toZFCode (φ.subst x y)) (toZFCode φ))

private theorem zfAllElim_ne {x y : Nat} (hxy : x ≠ y) (φ : FOFormula)
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) :
    ZFProvable (zfImp (zfAll x (toZFCode φ)) (toZFCode (φ.subst x y))) := by
  let p := toZFCode φ
  let py := toZFCode (φ.subst x y)
  have hleib : ZFProvable (zfImp (zfEq x y) (zfImp p py)) := (zfLeibniz_fo x y φ hbx hby).1
  have h1 : ZFProvable (zfImp p (zfImp (zfNot py) (zfNot (zfEq x y)))) :=
    zfComp (ZFProvable.mp hleib (zfSwap (zfEq x y) p py))
      (zfContra1 (zfEq x y) py)
  have h2 :
    ZFProvable (zfImp (zfAll x p) (zfImp (zfAll x (zfNot py)) (zfAll x (zfNot (zfEq x y))))) :=
    zfComp (zfRM x h1) (ZFProvable.b4 x (zfNot py) (zfNot (zfEq x y)))
  have hvac_py : ZFProvable (zfImp (zfNot py) (zfAll x (zfNot py))) :=
    zfVacQuant_neg (zfVacQuant_fo x (φ.subst x y) (FOFormula.usesVar_subst_self hxy φ hbx))
  refine @zfProvL_imp_intro [] _ _ ?_
  have h3 : zfProvL [zfAll x p] (zfImp (zfNot py) (zfAll x (zfNot (zfEq x y)))) :=
    zfProvL_imp_intro
      (zfProvL_mp
        (zfProvL_mp (zfProvL_of_proof h2) (zfProvL_tail (zfProvL_head _ _)))
        (zfProvL_mp (zfProvL_of_proof hvac_py) (zfProvL_head _ _)))
  have h4 : zfProvL [zfAll x p] (zfImp (zfNot (zfAll x (zfNot (zfEq x y)))) (zfNot (zfNot py))) :=
    zfProvL_mp (zfProvL_of_proof (zfContra1 (zfNot py) (zfAll x (zfNot (zfEq x y))))) h3
  exact zfProvL_mp (zfProvL_of_proof (zfDne py))
    (zfProvL_mp h4 (zfProvL_of_proof (ZFProvable.b7 x y)))

/-- Universal instantiation in `ZFProvable`: `∀x φ → φ[x := y]` when `x, y` are not bound in `φ`. -/
theorem zfAllElim_fo (x y : Nat) (φ : FOFormula)
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) :
    ZFProvable (zfImp (zfAll x (toZFCode φ)) (toZFCode (φ.subst x y))) := by
  by_cases hxy : x = y
  · subst hxy
    rw [FOFormula.subst_self]
    let z := max (x + 1) φ.freshVar
    have hxz : x ≠ z := by omega
    have hφz : φ.usesVar z = false := FOFormula.usesVar_of_ge_freshVar φ (Nat.le_max_right _ _)
    have hbz : φ.hasBound z = false := FOFormula.hasBound_eq_false_of_usesVar hφz
    have h1 : ZFProvable (zfImp (zfAll x (toZFCode φ)) (toZFCode (φ.subst x z))) :=
      zfAllElim_ne hxz φ hbx hbz
    have h2 : ZFProvable (zfImp (zfEq z x) (zfImp (toZFCode (φ.subst x z)) (toZFCode φ))) :=
      zfComp (zfEqSymm z x) (zfLeibniz_fo x z φ hbx hbz).2
    let goal := FOFormula.imp (.all x φ) φ
    have hstep : ZFProvable (zfImp (zfEq z x) (toZFCode goal)) := by
      refine @zfProvL_imp_intro [] _ _ (zfProvL_imp_intro ?_)
      have hpz : zfProvL [zfAll x (toZFCode φ), zfEq z x] (toZFCode (φ.subst x z)) :=
        zfProvL_mp (zfProvL_of_proof h1) (zfProvL_head _ _)
      exact zfProvL_mp (zfProvL_mp (zfProvL_of_proof h2) (zfProvL_tail (zfProvL_head _ _))) hpz
    have hgz : goal.usesVar z = false := by
      simp [goal, FOFormula.usesVar, natEq_false_of_ne (Ne.symm hxz), hφz]
    have hvac_ng : ZFProvable (zfImp (zfNot (toZFCode goal)) (zfAll z (zfNot (toZFCode goal)))) :=
      zfVacQuant_neg (zfVacQuant_fo z goal hgz)
    have hcontra : ZFProvable (zfImp (zfNot (toZFCode goal)) (zfAll z (zfNot (zfEq z x)))) :=
      zfComp hvac_ng (zfRM z (ZFProvable.mp hstep (zfContra1 (zfEq z x) (toZFCode goal))))
    exact ZFProvable.mp (ZFProvable.b7 z x)
      (zfComp (ZFProvable.mp
        hcontra (zfContra1 (zfNot (toZFCode goal)) (zfAll z (zfNot (zfEq z x)))))
        (zfDne (toZFCode goal)))
  · exact zfAllElim_ne hxy φ hbx hby

/-! ## 3. Full 14-Rule Constructive `ND_to_ZFProvable` Compiler -/

private theorem zfProvL_map_imp {L₁ L₂ : List Nat} {φ : Nat}
    (hmap : ∀ x, x ∈ L₁ → ∃ y, y ∈ L₂ ∧ ZFProvable (zfImp y x)) (h : zfProvL L₁ φ) :
    zfProvL L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact zfProvL_of_proof h
  | cons a L₁ ih =>
    rcases hmap a (List.Mem.head _) with ⟨y, hy, hyx⟩
    have h1 : zfProvL L₂ (zfImp a φ) :=
      ih (fun x hx => hmap x (List.Mem.tail _ hx)) (zfProvL_imp_intro h)
    exact zfProvL_mp h1 (zfProvL_mp (zfProvL_of_proof hyx) (zfProvL_mem hy))

/-- **Main Compiler**: any constructive `ND Ax Γ φ` compiles to `ZFProvable` whenever every
axiom in `Ax` is `ZFProvable`. -/
theorem nd_to_zfProvable {Ax : FOFormula → Prop}
    (hAx : ∀ ψ, Ax ψ → ZFProvable (toZFCode ψ))
    {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ φ) :
    zfProvL (Γ.map toZFCode) (toZFCode φ) := by
  induction d with
  | ax ha => exact zfProvL_of_proof (hAx _ ha)
  | hyp hm => exact zfProvL_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | weaken hsub _ ih =>
    refine zfProvL_mono (fun c hc => ?_) ih
    rcases List.mem_map.mp hc with ⟨ψ, hψ, rfl⟩
    exact List.mem_map.mpr ⟨ψ, hsub ψ hψ, rfl⟩
  | impI _ ih => exact zfProvL_imp_intro ih
  | impE _ _ ih1 ih2 => exact zfProvL_mp ih1 ih2
  | efq => exact zfProvL_of_proof (zfEfqBot _)
  | dne => exact zfProvL_of_proof (zfDneBot _)
  | @allI Γ x φ hfr _ ih =>
    have hgen : zfProvL ((Γ.map toZFCode).map (zfAll x)) (zfAll x (toZFCode φ)) :=
      zfProvL_gen_list x ih
    refine zfProvL_map_imp (fun c hc => ?_) hgen
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    rcases List.mem_map.mp hc0 with ⟨ψ, hψ, rfl⟩
    exact ⟨toZFCode ψ, List.mem_map.mpr ⟨ψ, hψ, rfl⟩, zfVacQuant_fo x ψ (hfr ψ hψ)⟩
  | @allE Γ x y φ hbx hby _ ih =>
    exact zfProvL_mp (zfProvL_of_proof (zfAllElim_fo x y φ hbx hby)) ih
  | allDist => exact zfProvL_of_proof (ZFProvable.b4 _ _ _)
  | eqRefl x => exact zfProvL_of_proof (zfEqRefl x)
  | eqTrans x y z => exact zfProvL_of_proof (ZFProvable.b8a x y z)
  | eqMemL x y z => exact zfProvL_of_proof (ZFProvable.b8b x y z)
  | eqMemR x y z => exact zfProvL_of_proof (ZFProvable.b8c x y z)

theorem nd_to_zfProvable_nil {Ax : FOFormula → Prop}
    (hAx : ∀ ψ, Ax ψ → ZFProvable (toZFCode ψ)) {φ : FOFormula} (d : ND Ax [] φ) :
    ZFProvable (toZFCode φ) :=
  nd_to_zfProvable hAx d

/-! ## 4. Structured `ZFAx` (Foundation-Free O'Rear `ZF`: `ext, rep, pow, uni, inf`) -/

/-- `EXT` as a structured `FOFormula`. -/
def foAxExt : FOFormula :=
  .imp (.all 2 (.and (.imp (.mem 2 0) (.mem 2 1)) (.imp (.mem 2 1) (.mem 2 0)))) (.eq 0 1)

/-- Helper RHS of `foAxRep`. -/
def foAxRepRhs (φ : FOFormula) : FOFormula :=
  .ex 3 (.and (.mem 3 0) (.all 1 φ))

/-- `REP` schema as a structured `FOFormula`. -/
def foAxRep (φ : FOFormula) : FOFormula :=
  .imp
    (.all 3 (.ex 1 (.all 2 (.imp (.all 1 φ) (.eq 2 1)))))
    (.ex 1 (.all 2 (.and (.imp (.mem 2 1) (foAxRepRhs φ)) (.imp (foAxRepRhs φ) (.mem 2 1)))))

/-- `POW` as a structured `FOFormula`. -/
def foAxPow : FOFormula :=
  .ex 1 (.all 2 (.imp (.all 3 (.imp (.mem 3 2) (.mem 3 0))) (.mem 2 1)))

/-- `UNI` as a structured `FOFormula`. -/
def foAxUni : FOFormula :=
  .ex 1 (.all 2 (.imp (.ex 3 (.and (.mem 2 3) (.mem 3 0))) (.mem 2 1)))

/-- Helper singleton formula in `foAxInf`. -/
def foAxInfSingleton : FOFormula :=
  .all 1 (.and (.imp (.mem 1 2) (.eq 1 0)) (.imp (.eq 1 0) (.mem 1 2)))

/-- `INF` (Zermelo singleton-successor infinity) as a structured `FOFormula`. -/
def foAxInf : FOFormula :=
  .ex 1 (.and (.mem 0 1) (.all 0 (.imp (.mem 0 1) (.ex 2 (.and (.mem 2 1) foAxInfSingleton)))))

/-- The 5 Foundation-free axioms of O'Rear's `ZFProvable` as `FOFormula`s. -/
inductive ZFAx : FOFormula → Prop where
  | ext : ZFAx foAxExt
  | rep (φ : FOFormula) : ZFAx (foAxRep φ)
  | pow : ZFAx foAxPow
  | uni : ZFAx foAxUni
  | inf : ZFAx foAxInf

theorem zfAx_sound : ∀ ψ, ZFAx ψ → ZFProvable (toZFCode ψ) := by
  intro ψ h
  cases h with
  | ext =>
    have heq : zfEquiv (toZFCode foAxExt) axExt :=
      zfEquiv_imp (zfEquiv_all 2 (zfEquiv_foAnd _ _)) (zfEquiv_refl _)
    exact ZFProvable.mp ZFProvable.ext heq.2
  | rep φ =>
    have hrhs : zfEquiv (toZFCode (foAxRepRhs φ)) (axRepRhs (toZFCode φ)) :=
      zfEquiv_trans (zfEquiv_foEx 3 _) (zfEquiv_not (zfEquiv_all 3 (zfEquiv_not
        (zfEquiv_foAnd _ _))))
    have hlhs : zfEquiv
        (toZFCode (.all 3 (.ex 1 (.all 2 (.imp (.all 1 φ) (.eq 2 1))))))
        (zfAll 3 (zfEx 1 (zfAll 2 (zfImp (zfAll 1 (toZFCode φ)) (zfEq 2 1))))) :=
      zfEquiv_all 3 (zfEquiv_foEx 1 _)
    have hcon : zfEquiv
        (toZFCode (.ex 1 (.all 2 (.and (.imp (.mem 2 1) (foAxRepRhs φ)) (.imp (foAxRepRhs φ)
          (.mem 2 1))))))
        (zfEx 1 (zfAll 2 (zfAnd (zfImp (zfMem 2 1) (axRepRhs (toZFCode φ)))
          (zfImp (axRepRhs (toZFCode φ)) (zfMem 2 1))))) :=
      zfEquiv_trans (zfEquiv_foEx 1 _)
        (zfEquiv_not (zfEquiv_all 1 (zfEquiv_not (zfEquiv_all 2
          (zfEquiv_trans (zfEquiv_foAnd _ _)
            (zfEquiv_not (zfEquiv_imp
              (zfEquiv_imp (zfEquiv_refl _) hrhs)
              (zfEquiv_not (zfEquiv_imp hrhs (zfEquiv_refl _))))))))))
    have heq : zfEquiv (toZFCode (foAxRep φ)) (axRep (toZFCode φ)) :=
      zfEquiv_imp hlhs hcon
    exact ZFProvable.mp (ZFProvable.rep (toZFCode φ)) heq.2
  | pow =>
    have heq : zfEquiv (toZFCode foAxPow) axPow := zfEquiv_foEx 1 _
    exact ZFProvable.mp ZFProvable.pow heq.2
  | uni =>
    have hinner : zfEquiv
        (toZFCode (.ex 3 (.and (.mem 2 3) (.mem 3 0))))
        (zfEx 3 (zfAnd (zfMem 2 3) (zfMem 3 0))) :=
      zfEquiv_trans (zfEquiv_foEx 3 _)
        (zfEquiv_not (zfEquiv_all 3 (zfEquiv_not (zfEquiv_foAnd _ _))))
    have heq : zfEquiv (toZFCode foAxUni) axUni :=
      zfEquiv_trans (zfEquiv_foEx 1 _)
        (zfEquiv_not (zfEquiv_all 1 (zfEquiv_not (zfEquiv_all 2 (zfEquiv_imp hinner
          (zfEquiv_refl _))))))
    exact ZFProvable.mp ZFProvable.uni heq.2
  | inf =>
    have hsing : zfEquiv (toZFCode foAxInfSingleton) axInfSingleton :=
      zfEquiv_all 1 (zfEquiv_foAnd _ _)
    have hex2 : zfEquiv
        (toZFCode (.ex 2 (.and (.mem 2 1) foAxInfSingleton)))
        (zfEx 2 (zfAnd (zfMem 2 1) axInfSingleton)) :=
      zfEquiv_trans (zfEquiv_foEx 2 _)
        (zfEquiv_not (zfEquiv_all 2 (zfEquiv_not
          (zfEquiv_trans (zfEquiv_foAnd _ _)
            (zfEquiv_not (zfEquiv_imp (zfEquiv_refl _) (zfEquiv_not hsing)))))))
    have heq : zfEquiv (toZFCode foAxInf) axInf :=
      zfEquiv_trans (zfEquiv_foEx 1 _)
        (zfEquiv_not (zfEquiv_all 1 (zfEquiv_not
          (zfEquiv_trans (zfEquiv_foAnd _ _)
            (zfEquiv_not (zfEquiv_imp (zfEquiv_refl _)
              (zfEquiv_not (zfEquiv_all 0 (zfEquiv_imp (zfEquiv_refl _) hex2)))))))))
    exact ZFProvable.mp ZFProvable.inf heq.2

/-- **Direct `ND ZFAx` → `ZFProvable` Bridge**: any proof from `ZFAx` compiles to `ZFProvable`! -/
theorem ndZFAx_to_zfProvable {φ : FOFormula} (d : ND ZFAx [] φ) :
    ZFProvable (toZFCode φ) :=
  nd_to_zfProvable_nil zfAx_sound d

end ConjectureMachines.Semantics.Zf173
