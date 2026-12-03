/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFToCGB2Rep

/-!
# Direction 1: `ZFInconsistent → CGB2Inconsistent` (`Cryptids.Semantics.Zf173.ZFToCGB2`)

O'Rear's `ZFProvable` is interpreted in `ND CGB2Ax` via Aczel bisimulation
`(foBisim, foMemQ)` (`zfProvable_interp_to_nd`); `v₀ ∈ v₀` then contradicts the `M`-empty set.
Constructive: `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/


attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

open FOFormula

/-- Direction 1 from the `∈_S` and bisimulation kits. -/
theorem cgb2Inconsistent_of_zfInconsistent_of_kits (kS : SOpsKit) (kB : BisimKit) :
    ConjectureMachines.ZFInconsistent → CGB2Inconsistent := by
  intro h
  have hM : ND CGB2Ax [] ((decodeZF (ConjectureMachines.zfMem 0 0)).interp foBisim foMemQ) :=
    zfProvable_interp_to_nd foBisim foMemQ
      (fun v x y hvx hvy => by rw [kB.hasFree_bisim]; simp [natEq_false_of_ne hvx,
        natEq_false_of_ne hvy])
      (fun v x y hvx hvy => by rw [kB.hasFree_memQ]; simp [natEq_false_of_ne hvx,
        natEq_false_of_ne hvy])
      (fun x => kB.refl [] x)
      (fun x y => by
        if hxy : x = y then
          subst hxy; exact ND.exI_same (kB.refl _ x)
        else
          exact ND.exI_via_eq (x := x) (y := y) (.impI (kB.bisim_congr _ x y y y ND.hyp0
            (.eqRefl y)))
            (by rw [kB.hasFree_bisim]; simp [natEq_false_of_ne hxy]) (kB.refl _ y))
      (fun x y z => .impI (.impI (kB.trans _ y x z (kB.symm _ x y ND.hyp1) ND.hyp0)))
      (fun x y z => .impI (.impI (memQ_congrL kB ND.hyp1 ND.hyp0)))
      (fun x y z => .impI (.impI (memQ_congrR kB ND.hyp1 ND.hyp0)))
      (nd_ext kB) (nd_rep kS kB) (nd_pow kS kB) (nd_uni kS kB) (nd_inf kS kB) h
  rw [decodeZF_zfMem] at hM
  have hall : ND CGB2Ax [] (.all 0 (foMemQ 0 0)) := ND.allI (fun _ h => by cases h) hM
  have hbot : ND CGB2Ax [] .bot := by
    refine ND.exE_free (fun _ h => by cases h) rfl (nd_empty_ex (Γ := []) 1) ?_
    have h11 : ND CGB2Ax [foEmpty 1] (foMemQ 1 1) :=
      ND.allE_via_eq (x := 0) (y := 1) (.impI (kB.memQ_congr _ 0 1 0 1 ND.hyp0 ND.hyp0))
        (by rw [kB.hasFree_memQ]; simp [natEq]) (ND.weakenNil hall)
    refine kB.memQ_elim _ 1 1 2 _ (by simp [hasFree_foEmpty, natEq]) rfl
      (by decide) (by decide) h11 ?_
    refine foMemS_elim (w := 3)
      (by simp [FOFormula.hasFree, hasFree_foMemS, hasFree_foEmpty, kB.hasFree_bisim, natEq])
      rfl (by decide) (by decide) (ND.andEL ND.hyp0) ?_
    exact foEmpty_elim ND.hyp2 (ND.andER ND.hyp0)
  exact cgb2Inconsistent_of_nd_bot hbot

end ConjectureMachines.Zf173.Logic
