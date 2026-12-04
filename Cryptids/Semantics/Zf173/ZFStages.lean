/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFStagesColl

/-!
# `Stages` kit (`Cryptids.Semantics.Zf173.ZFStages`)

`stagesKit (kB : BasicSetsKit) : StagesKit`: all seven `Stages` statements of `ZFKits.lean`,
proved syntactically in constructive `ND ZFAx` (Foundation-free O'Rear `ZF`) from the
`BasicSets` statements (used as black boxes).
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

namespace ZFStages

/-- Instantiate a free variable of a closed derivation. -/
theorem inst_free (x y : Nat) {φ φy : FOFormula} (d : ND ZFAx [] φ)
    (hbx : φ.hasBound x = false := by fo_simp) (hby : φ.hasBound y = false := by fo_simp)
    (heq : φ.subst x y = φy := by fo_simp) : ND ZFAx [] φy :=
  allE_at y φy (allI_self d) hbx hby heq

theorem wfshift_core (K K' M x : Nat) (hx : K + 5 ≤ x) (hx' : K' + 5 ≤ x) (hM : K + 5 ≤ M)
    (hM' : K' + 5 ≤ M) (hxM : x < M) :
    ND ZFAx [] (.imp (fWF K x) (fWF K' x)) := by
  refine .impI ?_
  refine wf_elim K x M (M + 1) ND.hyp0 ?_
  exact wf_intro K' M (M + 1) x (hier_shift (K + 1) (K' + 1) M (ND.andEL (by nhyp)))
    (ND.andEL (by nhyp)) (ND.andER (by nhyp))

theorem wfshift_low (K K' x : Nat) (hx : x < K) (hx' : x < K') :
    ND ZFAx [] (.imp (fWF K x) (fWF K' x)) :=
  inst_free (K + K' + 5) x (wfshift_core K K' (K + K' + 6) (K + K' + 5) (by omega) (by omega)
    (by omega) (by omega) (by omega))

theorem wfNotSelf_core (kB : BasicSetsKit) (K M x : Nat) (hx : K + 5 ≤ x) (hM : K + 5 ≤ M)
    (hxM : x < M) :
    ND ZFAx [] (.imp (fWF K x) (.not (.mem x x))) := by
  refine .impI ?_
  refine wf_elim K x M (M + 1) ND.hyp0 (.impI ?_)
  exact wns kB (K + 1) M (M + 1) x (ND.andEL (by nhyp)) (ND.andEL (by nhyp))
    (ND.andER (by nhyp)) ND.hyp0

theorem wfElem_core (kB : BasicSetsKit) (K M x y : Nat) (hx : K + 5 ≤ x) (hy : K + 5 ≤ y)
    (hM : K + 5 ≤ M) (hxM : x < M) (hyM : y < M) :
    ND ZFAx [] (.imp (fWF K x) (.imp (.mem y x) (fWF K y))) := by
  refine .impI (.impI ?_)
  refine wf_elim K x M (M + 1) ND.hyp1 ?_
  exact wf_intro K M (M + 1) y (ND.andEL (by nhyp)) (ND.andEL (by nhyp))
    (hier_t3 kB (K + 1) M (M + 1) x y (ND.andEL (by nhyp)) (ND.andEL (by nhyp))
      (ND.andER (by nhyp)) (by nhyp))

theorem wfNonempty_core (kB : BasicSetsKit) (K x : Nat) (hx : x < K) :
    ND ZFAx [] (.ex x (fWF K x)) := by
  refine exE_self (kB.empty [] (K + 5) (K + 6) (by omega)) ?_
  refine exI_at (K + 5) (fWF K (K + 5)) (wfset kB K (K + 5) (K + 7) (allI_self (.impI ?_)))
  exact ND.efqE (ND.notE (allE_at (K + 7) (.not (.mem (K + 7) (K + 5)))
    (x := K + 6) (φ := .not (.mem (K + 6) (K + 5))) (by nhyp)) ND.hyp0)

/-! ## The seven `Stages` statements -/

theorem wfShiftStmt : WFShiftStmt := by
  intro Γ K K' x hx hx'
  exact ND.weakenNil (ND.iffI (wfshift_low K K' x hx hx') (wfshift_low K' K x hx' hx))

theorem wfNonemptyStmt (kB : BasicSetsKit) : WFNonemptyStmt := by
  intro Γ K x hx
  exact ND.weakenNil (wfNonempty_core kB K x hx)

theorem wfNotSelfStmt (kB : BasicSetsKit) : WFNotSelfStmt := by
  intro Γ K x hx
  exact ND.weakenNil (inst_free (K + 5) x (wfNotSelf_core kB K (K + 6) (K + 5) (by omega)
    (by omega) (by omega)))

theorem wfElemStmt (kB : BasicSetsKit) : WFElemStmt := by
  intro Γ K x y hx hy hxy
  exact ND.weakenNil (inst_free (K + 6) y (inst_free (K + 5) x
    (φy := .imp (fWF K x) (.imp (.mem (K + 6) x) (fWF K (K + 6))))
    (wfElem_core kB K (K + 7) (K + 5) (K + 6) (by omega) (by omega) (by omega) (by omega)
      (by omega))))

theorem wfSetStmt (kB : BasicSetsKit) : WFSetStmt := by
  intro Γ K c u hc hu hcu
  exact ND.weakenNil (inst_free (K + 5) c (wfset_core kB K (K + 6 + u) (K + 5) u (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)))

theorem collWFStmt (kB : BasicSetsKit) : CollWFStmt := by
  intro Γ K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw
  exact ND.weakenNil (coll_core kB K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX
    hψp hψw)

theorem minWitStmt (kB : BasicSetsKit) : MinWitStmt := by
  intro Γ K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw
  exact ND.weakenNil (minwit_core kB K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH
    hψS hψw)

end ZFStages

/-- **The `Stages` kit**: all `Stages` statements follow from the `BasicSets` statements. -/
theorem stagesKit (kB : BasicSetsKit) : StagesKit where
  shift := ZFStages.wfShiftStmt
  nonempty := ZFStages.wfNonemptyStmt kB
  notSelf := ZFStages.wfNotSelfStmt kB
  elem := ZFStages.wfElemStmt kB
  set := ZFStages.wfSetStmt kB
  coll := ZFStages.collWFStmt kB
  minWit := ZFStages.minWitStmt kB

end ConjectureMachines.Semantics.Zf173
