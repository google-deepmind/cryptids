/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Tau
public import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertTmpl

/-!
# The axioms of the 157-state machine, derived in `C_NEQ + G_B2`

The statements are about codes of the library; `Soundness` applies them to the translations of
the codes of the machine.

* `old16`: the quantifier axiom of the machine follows from the old one by monotonicity.
* `oldA34`: with the comparison atom read as the hypothesis of the old extensionality scheme,
  the two transports are instances of the two quantified transports.
* `oldVM`: a vacuous quantification.
* `oldNotCore`: the quantifier over the element is moved in front (`A5'`), the comparison atom
  does not mention the outer variable, the two hull formulas of the machine follow from the old
  ones, and the old hull axiom and `A2` close the argument.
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

local notation "O" => CProofA (PAM M)
local macro "mem0" : term => `(List.Mem.head _)
local macro "mem1" : term => `(List.Mem.tail _ (List.Mem.head _))
local macro "mem2" : term => `(List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
local macro "mem3" : term =>
  `(List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

/-! ## The quantifier axiom -/

theorem old16 (d H Aa : PAM M) :
    O (cI (cQ d (cI (cI (cQ d H) Aa) Aa)) (cI (cI (cQ d Aa) cF) H)) := by
  have h1 : O (cI (cI (cQ d H) cF) (cI (cQ d H) Aa)) :=
    cProof_mp (cProof_cB' (cQ d H) cF Aa) (cProof_cExFalso Aa)
  have h2 : O (cI (cI (cI (cQ d H) Aa) Aa) (cI (cI (cQ d H) cF) Aa)) :=
    cProof_cImpCongr h1 (cProof_cId Aa)
  exact cProof_cComp (cProof_cRM d _ _ h2) (cProof_cAxA16 H d Aa)

/-! ## Instances of the two quantified transports -/

theorem instA {u p q : PAM M} (hp1 : p ≠ 1) (hpu : p ≠ u) (hq1 : q ≠ 1) (hqu : q ≠ u) :
    O (cI (cQ 1 (cI (cM 1 p) (cM 1 q))) (cI (cM u p) (cM u q))) := by
  have h1 : O (cI (cQ 1 (cI (cM 1 p) (cM 1 q))) (cQ 1 (cI (cMtA q 1) (cMtA p 1)))) :=
    cProof_cRM 1 _ _ (cProof_cContra (cM 1 p) (cM 1 q))
  have h2 := tA_qinst2 1 u q p hq1 hqu hp1 hpu
  exact cProof_cComp h1 (cProof_cComp h2 (cProof_cContraN (cM u q) (cM u p)))

theorem instB {u p q : PAM M} (hp1 : p ≠ 1) (hpu : p ≠ u) (hq1 : q ≠ 1) (hqu : q ≠ u) :
    O (cI (cQ 1 (cI (cM p 1) (cM q 1))) (cI (cM p u) (cM q u))) := by
  have h1 : O (cI (cQ 1 (cI (cM p 1) (cM q 1))) (cQ 1 (cI (cMtA 1 q) (cMtA 1 p)))) :=
    cProof_cRM 1 _ _ (cProof_cContra (cM p 1) (cM q 1))
  have h2 := tA_qinst1 1 u q p hq1 hqu hp1 hpu
  exact cProof_cComp h1 (cProof_cComp h2 (cProof_cContraN (cM q u) (cM p u)))

/-- The transport axiom of the machine at the element `u`. -/
theorem oldA34 {u p q : PAM M} (hp1 : p ≠ 1) (hpu : p ≠ u) (hq1 : q ≠ 1) (hqu : q ≠ u) :
    O (cI (cI (cI (cM p u) (cM q u)) (cI (cI (cM u p) (cM u q)) (eqHyp p q))) (eqHyp p q)) := by
  let T1 := cQ 1 (cI (cM 1 p) (cM 1 q))
  let T2 := cQ 1 (cI (cM p 1) (cM q 1))
  let J := cI (cM p u) (cM q u)
  let X := cI (cM u p) (cM u q)
  let K := cI J (cI X (eqHyp p q))
  have hX : CProofLP [T2, T1, K] X :=
    cProofLP_mp (cProofLP_of_proof (instA hp1 hpu hq1 hqu)) (cProofLP_mem mem1)
  have hJ : CProofLP [T2, T1, K] J :=
    cProofLP_mp (cProofLP_of_proof (instB hp1 hpu hq1 hqu)) (cProofLP_mem mem0)
  have hE : CProofLP [T2, T1, K] (cI T1 (cI T2 cF)) :=
    cProofLP_mp (cProofLP_mp (cProofLP_mem mem2) hJ) hX
  have hF : CProofLP [T2, T1, K] cF :=
    cProofLP_mp (cProofLP_mp hE (cProofLP_mem mem1)) (cProofLP_mem mem0)
  exact cProofLP_imp_intro (L := []) (cProofLP_imp_intro (cProofLP_imp_intro hF))

/-! ## The vacuous quantification -/

theorem oldVM {v ψ : PAM M} (hp : cPureMemA ψ = 1) (hv : cUsesVarA v ψ = 0) :
    O (cI ψ (cQ v ψ)) := cProof_cVacQuant v ψ hp hv

/-! ## The hull formulas -/

/-- The first hull formula of the machine at the element `a = Aa → ⊥`, bound index `d`. -/
def newB (Aa d : PAM M) : PAM M :=
  cQ d (cI (cQ d (cI (cI (cM (cI Aa cF) d) Aa) Aa)) Aa)

/-- The second hull formula of the machine. -/
def newY (Aa d h : PAM M) : PAM M :=
  cQ h (cI (cQ h (cI (cSubQA (PAM M) (cI Aa cF) h d) (newB Aa d))) Aa)

/-- The third hull formula of the machine. -/
def newP (Aa d h : PAM M) : PAM M :=
  cQ d (cI (newY Aa d h) (cM (cI Aa cF) d))

theorem hb_to_newB (Aa d : PAM M) : O (cI (cHBA (PAM M) (cI Aa cF) d) (newB Aa d)) := by
  let a := cI Aa cF
  let Mx := cM a d
  let K := cI (cI Mx Aa) Aa
  have inner1 : O (cI K (cI a Mx)) := by
    have hMA : CProofLP [cI Mx cF, a, K] (cI Mx Aa) :=
      cProofLP_imp_intro (cProofLP_mp (cProofLP_of_proof (cProof_cExFalso Aa))
        (cProofLP_mp (cProofLP_mem mem1) (cProofLP_head _ _)))
    have hA : CProofLP [cI Mx cF, a, K] Aa := cProofLP_mp (cProofLP_mem mem2) hMA
    have hF : CProofLP [cI Mx cF, a, K] cF := cProofLP_mp (cProofLP_mem mem1) hA
    have hM : CProofLP [a, K] Mx :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne Mx)) (cProofLP_imp_intro hF)
    exact cProofLP_imp_intro (L := []) (cProofLP_imp_intro hM)
  let X1 := cQ d K
  let X1' := cQ d (cI a Mx)
  have rm1 : O (cI X1 X1') := cProof_cRM d _ _ inner1
  let K2 := cI a (cI X1' cF)
  have inner2 : O (cI K2 (cI X1 Aa)) := by
    have h1 : CProofLP [a, X1, K2] X1' :=
      cProofLP_mp (cProofLP_of_proof rm1) (cProofLP_mem mem1)
    have h2 : CProofLP [a, X1, K2] (cI X1' cF) :=
      cProofLP_mp (cProofLP_mem mem2) (cProofLP_head _ _)
    have hF : CProofLP [a, X1, K2] cF := cProofLP_mp h2 h1
    have hA : CProofLP [X1, K2] Aa :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne Aa)) (cProofLP_imp_intro hF)
    exact cProofLP_imp_intro (L := []) (cProofLP_imp_intro hA)
  exact cProof_cRM d _ _ inner2

theorem newY_to_hs (Aa d h : PAM M) :
    O (cI (newY Aa d h) (cHSA (PAM M) (cI Aa cF) h d)) := by
  let a := cI Aa cF
  let Sub := cSubQA (PAM M) a h d
  let Z := cQ h (cI Sub (newB Aa d))
  let Z' := cQ h (cI Sub (cHBA (PAM M) a d))
  have zz : O (cI Z' Z) :=
    cProof_cRM h _ _ (cProof_cImpCongr (cProof_cId Sub) (hb_to_newB Aa d))
  let K3 := cI Z Aa
  have inner3 : O (cI K3 (cI a (cI Z' cF))) := by
    have h1 : CProofLP [Z', a, K3] Z :=
      cProofLP_mp (cProofLP_of_proof zz) (cProofLP_head _ _)
    have h2 : CProofLP [Z', a, K3] Aa := cProofLP_mp (cProofLP_mem mem2) h1
    have hF : CProofLP [Z', a, K3] cF := cProofLP_mp (cProofLP_mem mem1) h2
    exact cProofLP_imp_intro (L := []) (cProofLP_imp_intro (cProofLP_imp_intro hF))
  exact cProof_cRM h _ _ inner3

theorem hp_to_newP (Aa d h : PAM M) :
    O (cI (cHPA (PAM M) (cI Aa cF) h d) (newP Aa d h)) :=
  cProof_cRM d _ _ (cProof_cImpCongr (newY_to_hs Aa d h) (cProof_cId _))

/-- The core of the machine is refutable. -/
theorem oldNotCore (Aa d h : PAM M) (had : cI Aa cF ≠ d) (hah : cI Aa cF ≠ h)
    (hd1 : d ≠ 1) (hh1 : h ≠ 1) (ha1 : cI Aa cF ≠ 1) :
    O (cI (cQ (cI Aa cF) (cQ d (cI (newP Aa d h) (cI (newB Aa d) (eqHyp d h))))) cF) := by
  let a := cI Aa cF
  let e := eqHyp d h
  let HB := cHBA (PAM M) a d
  let HP := cHPA (PAM M) a h d
  let K := cI (newP Aa d h) (cI (newB Aa d) e)
  let R := cI HB (cI HP cF)
  -- under the element quantifier
  have theta : O (cI (cI e cF) (cI K R)) := by
    have hP : CProofLP [HP, HB, K, cI e cF] (newP Aa d h) :=
      cProofLP_mp (cProofLP_of_proof (hp_to_newP Aa d h)) (cProofLP_head _ _)
    have hB : CProofLP [HP, HB, K, cI e cF] (newB Aa d) :=
      cProofLP_mp (cProofLP_of_proof (hb_to_newB Aa d)) (cProofLP_mem mem1)
    have hE : CProofLP [HP, HB, K, cI e cF] e :=
      cProofLP_mp (cProofLP_mp (cProofLP_mem mem2) hP) hB
    have hF : CProofLP [HP, HB, K, cI e cF] cF := cProofLP_mp (cProofLP_mem mem3) hE
    exact cProofLP_imp_intro (L := [])
      (cProofLP_imp_intro (cProofLP_imp_intro (cProofLP_imp_intro hF)))
  have g : O (cQ a (cI (cI e cF) (cI K R))) := cProof_gen a theta
  have huse : cUsesVarA a e = 0 := by
    change cUsesVarA a (eqHyp d h) = 0
    unfold eqHyp
    simp only [cUsesVarA_cIA, cUsesVarA_cQA, cUsesVarA_cMA, cUsesVarA_cFA, ne_eq]
    exact ⟨⟨ha1, ⟨ha1, had⟩, ha1, hah⟩, ⟨ha1, ⟨had, ha1⟩, hah, ha1⟩, trivial⟩
  have vac : O (cI (cI e cF) (cQ a (cI e cF))) :=
    cProof_cVacQuant_neg a e (pure_eqHyp d h) huse
  have hull : O (cI (cQ a R) cF) := cProof_cHull a h d hah had
  have s2 : O (cI (cQ a K) e) := by
    have h1 : CProofLP [cI e cF, cQ a K] (cQ a (cI e cF)) :=
      cProofLP_mp (cProofLP_of_proof vac) (cProofLP_head _ _)
    have h2 : CProofLP [cI e cF, cQ a K] (cQ a (cI K R)) :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 (cI e cF) a (cI K R))) h1)
        (cProofLP_of_proof g)
    have h3 : CProofLP [cI e cF, cQ a K] (cQ a R) :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 K a R))
        (cProofLP_mem mem1)) h2
    have hF : CProofLP [cI e cF, cQ a K] cF := cProofLP_mp (cProofLP_of_proof hull) h3
    have hE : CProofLP [cQ a K] e :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne e)) (cProofLP_imp_intro hF)
    exact cProofLP_imp_intro (L := []) hE
  have s1 : O (cI (cQ a (cQ d K)) (cQ d (cQ a K))) := cProof_axA5' d a K
  have s3 : O (cI (cQ d (cQ a K)) (cQ d e)) := cProof_cRM d _ _ s2
  have s4 : O (cI e (cE h d)) := cProof_cA34Q 1 h d (Ne.symm hh1) (Ne.symm hd1)
  have s5 : O (cI (cQ d e) (cQ d (cE h d))) := cProof_cRM d _ _ s4
  have s6 : O (cI (cQ d (cE h d)) cF) := cProof_axA2 h d
  exact cProof_cComp s1 (cProof_cComp s3 (cProof_cComp s5 s6))

/-- The single axiom of the machine, from its three parts. -/
theorem oldG {x y z : PAM M} (hx : O x) (hy : O y) (hz : O (cI z cF)) :
    O (cI (cI x (cI y z)) cF) := by
  have h1 : CProofLP [cI x (cI y z)] z :=
    cProofLP_mp (cProofLP_mp (cProofLP_head _ _) (cProofLP_of_proof hx)) (cProofLP_of_proof hy)
  exact cProofLP_imp_intro (L := []) (cProofLP_mp (cProofLP_of_proof hz) h1)

end ConjectureMachines.Semantics.PA.Zf157
