/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2ToZFCompile
public import Cryptids.Semantics.Zf173.CGB2ToZFG

/-!
# CGB2 → ZF (`Cryptids.Semantics.Zf173.CGB2ToZF`)

`zfInconsistent_of_cgb2Inconsistent_of_kits : BasicSetsKit → StagesKit → HullWFStmt →
CGB2Inconsistent → ZFInconsistent`: decode (`cgbDec`), relativize to `WF` (`cgbRel`), compile the
Hilbert proof (`cgb2_compile`), with the relativized gated axiom
`G(a, d, h) = ¬(VM → (A34Q → Core))` obtained as follows:

* `VM` is a vacuous-quantifier tautology (`a` is not free in `M'(d, h)`);
* `A34Q` is equality substitution (`d = h` makes both inclusions trivial);
* `¬Core`: the new `Core(a, d, h)` implies the `CGB2ToZFG` hull template core
  `gTmplCore K a h d φ` (roles of `d`, `h` swapped, `M'(x, y) = ¬(y ∈ x)`, inclusion
  contraposed), which is refuted under `WF d` by `gT_template_provable` (the `WF`-hull).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. The relativized decoding of `G` -/

/-- Relativized `Sub(a, d, h) = ∀a.(M'(h, a) → M'(d, a))`. -/
def nSub (K a d h : Nat) : FOFormula :=
  .all a (.imp (fWF K a) (.imp (.not (.mem a h)) (.not (.mem a d))))

/-- Relativized `S(a, d, h) = ∀d.(a → ¬∀d.(Sub → B))`. -/
def nS (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .all d (.imp (fWF K d) (.imp φ (.not (.all d (.imp (fWF K d) (.imp (nSub K a d h)
    (gTmplB K a h φ)))))))

/-- Relativized `P(a, d, h) = ∀h.(S → M'(a, h))`. -/
def nP (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .all h (.imp (fWF K h) (.imp (nS K a d h φ) (.not (.mem h a))))

/-- Relativized `Core(a, d, h) = ∀a.(B → ¬P)`. -/
def nCore (K a d h : Nat) (φ : FOFormula) : FOFormula :=
  .all a (.imp (fWF K a) (.imp (gTmplB K a h φ) (.not (nP K a d h φ))))

/-- Relativized `VM(a, d, h) = M'(d, h) → ∀a. M'(d, h)`. -/
def nVM (K a d h : Nat) : FOFormula :=
  .imp (.not (.mem h d)) (.all a (.imp (fWF K a) (.not (.mem h d))))

/-- Relativized `A34Q(a, d, h)`. -/
def nA34 (K a d h : Nat) : FOFormula :=
  .imp (.imp (.all a (.imp (fWF K a) (.imp (.not (.mem h a)) (.not (.mem d a)))))
    (.not (nSub K a d h))) (.not (.eq d h))

theorem cgbRel_cAxG (K a d h : Nat) :
    cgbRel K (cAxG a d h) =
      .not (.imp (nVM K a d h) (.imp (nA34 K a d h) (nCore K a d h (cgbRel K a)))) := by
  simp only [cAxG, cVMQ, cA34Q, cCoreQ, cHP, cHS, cSubQ, cHB, cgbRel_cI, cgbRel_cQ, cgbRel_cM,
    cgbRel_cE, cgbRel_cF]
  rfl

/-! ## 2. `VM` and `A34Q` -/

theorem g_VM {Ax : FOFormula → Prop} {K a d h : Nat} (had : a ≠ d) (hah : a ≠ h) :
    ND Ax [] (nVM K a d h) := by
  refine ND.impI (ND.allI_free (faCons ?_ faNil) (ND.impI ND.hyp1))
  simp [FOFormula.hasFree, natEq_false_of_ne had, natEq_false_of_ne hah]

theorem g_A34 {K a d h : Nat} (had : a ≠ d) (hah : a ≠ h) : ND ZFAx [] (nA34 K a d h) := by
  refine ND.impI (ND.impI ?_)
  have hfr : ∀ ψ ∈ [FOFormula.eq d h, .imp (.all a (.imp (fWF K a) (.imp (.not (.mem h a))
      (.not (.mem d a))))) (.not (nSub K a d h))], ψ.hasFree a = false :=
    faCons (by simp [FOFormula.hasFree, natEq_false_of_ne had, natEq_false_of_ne hah])
      (faCons (by simp [nSub, FOFormula.hasFree]) faNil)
  have hA :=
    ND.allI_free (Ax := ZFAx) (x := a) (φ := .imp (fWF K a) (.imp (.not (.mem h a))
    (.not (.mem d a))))
    hfr (ND.impI (ND.impI (ND.impI (ND.notE ND.hyp1 (ND.eqMemLE ND.hyp3 ND.hyp0)))))
  have hB :=
    ND.allI_free (Ax := ZFAx) (x := a) (φ := .imp (fWF K a) (.imp (.not (.mem a h))
    (.not (.mem a d))))
    hfr (ND.impI (ND.impI (ND.impI (ND.notE ND.hyp1 (ND.eqMemRE ND.hyp3 ND.hyp0)))))
  exact ND.notE (ND.impE ND.hyp1 hA) hB

/-! ## 3. `Core` implies the `CGB2ToZFG` hull template core (with `d ↔ h`) -/

theorem g_sub {Ax : FOFormula → Prop} {K a d h : Nat} :
    ND Ax [] (.imp (nSub K a d h) (gTmplSub K a h d)) := by
  refine ND.impI (ND.allI_free (faCons ?_ faNil) (ND.impI (ND.impI (ND.byContra ?_))))
  · simp [nSub, FOFormula.hasFree]
  · exact ND.notE (ND.impE (ND.impE (ND.allE_same_any ND.hyp3) ND.hyp2) ND.hyp0) ND.hyp1

theorem g_sOld {Ax : FOFormula → Prop} {K a d h : Nat} {φ : FOFormula} :
    ND Ax [] (.imp (gTmplS K a h d φ)
      (.all d (.imp (fWF K d) (.imp (nSub K a d h) (gTmplB K a h φ))))) := by
  refine ND.impI (ND.allI_free (faCons ?_ faNil) (ND.impI (ND.impI ?_)))
  · simp [gTmplS, FOFormula.hasFree]
  · exact ND.impE (ND.impE (ND.allE_same_any ND.hyp2) ND.hyp1)
      (ND.impE (ND.weakenNil g_sub) ND.hyp0)

theorem g_sNew {Ax : FOFormula → Prop} {K a d h : Nat} {φ : FOFormula} :
    ND Ax [] (.imp (nS K a d h φ)
      (.all d (.imp (fWF K d) (.imp (gTmplS K a h d φ) (.not φ))))) := by
  refine ND.impI (ND.allI_free (faCons ?_ faNil) (ND.impI (ND.impI (ND.impI ?_))))
  · simp [nS, FOFormula.hasFree]
  · exact ND.notE (ND.impE (ND.impE (ND.allE_same_any ND.hyp3) ND.hyp2) ND.hyp0)
      (ND.impE (ND.weakenNil g_sOld) ND.hyp1)

theorem g_P {Ax : FOFormula → Prop} {K a d h : Nat} {φ : FOFormula} :
    ND Ax [] (.imp (gTmplP K a h d φ) (nP K a d h φ)) := by
  refine ND.impI (ND.allI_free (faCons ?_ faNil) (ND.impI (ND.impI ?_)))
  · simp [gTmplP, FOFormula.hasFree]
  · exact ND.impE (ND.impE (ND.allE_same_any ND.hyp2) ND.hyp1)
      (ND.impE (ND.weakenNil g_sNew) ND.hyp0)

theorem g_core {Ax : FOFormula → Prop} {K a d h : Nat} {φ : FOFormula} :
    ND Ax [] (.imp (nCore K a d h φ) (gTmplCore K a h d φ)) := by
  refine ND.impI (ND.allI_free (faCons ?_ faNil) (ND.impI (ND.impI (ND.impI ?_))))
  · simp [nCore, FOFormula.hasFree]
  · exact ND.notE (ND.impE (ND.impE (ND.allE_same_any ND.hyp3) ND.hyp2) ND.hyp0)
      (ND.impE (ND.weakenNil g_P) ND.hyp1)

theorem g_notCore_of_template {Ax : FOFormula → Prop} {Γ : List FOFormula} {X Y C : FOFormula}
    (t : ND Ax Γ (.not (.imp X (.imp Y C)))) : ND Ax Γ (.not C) :=
  ND.notI (ND.notE (ND.weaken1 t) (ND.impI (ND.impI ND.hyp2)))

/-! ## 4. The relativized `G` axiom -/

theorem gAx_of_hull (kS : StagesKit) (hH : HullWFStmt) : GAxStmt := by
  intro K a d h had hah hK
  have hb := Nat.le_trans (cAxG_bound a d h) hK
  have haK : a ≤ K := by
    have : a ≤ max a (max d h) := Nat.le_max_left _ _
    omega
  have hb' : max a (max h d) + 8 ≤ K := by
    have e : max h d = max d h := Nat.max_comm h d
    rw [e]; exact hb
  have tmpl := gT_template_provable kS hH K a h d (cgbRel K a) hah had hb'
    (fun v hav hvK => by
      rw [cgbRel_hasFree haK hvK]
      exact FOFormula.hasFree_eq_false_of_usesVar
        (FOFormula.usesVar_of_ge_freshVar _ (Nat.le_trans (cgbDec_freshVar a) hav)))
  rw [cgbRel_cAxG]
  refine ND.notI ?_
  have hc : ND ZFAx [.imp (nVM K a d h) (.imp (nA34 K a d h) (nCore K a d h (cgbRel K a))),
      fWF K d] (nCore K a d h (cgbRel K a)) :=
    ND.impE (ND.impE ND.hyp0 (ND.weakenNil (g_VM had hah))) (ND.weakenNil (g_A34 had hah))
  have hnc := g_notCore_of_template (ND.impE (ND.weakenNil tmpl) (ND.hyp1 (Γ := [])
    (a := .imp (nVM K a d h) (.imp (nA34 K a d h) (nCore K a d h (cgbRel K a))))))
  exact ND.notE hnc (ND.impE (ND.weakenNil g_core) hc)

/-- **Direction 2**: `CGB2Inconsistent → ZFInconsistent`, from the three ZF kits. -/
theorem zfInconsistent_of_cgb2Inconsistent_of_kits (_kB : BasicSetsKit) (kS : StagesKit)
    (hH : HullWFStmt) : CGB2Inconsistent → ZFInconsistent :=
  zfInconsistent_of_cgb2Inconsistent_of_G kS (gAx_of_hull kS hH)

end ConjectureMachines.Semantics.Zf173
