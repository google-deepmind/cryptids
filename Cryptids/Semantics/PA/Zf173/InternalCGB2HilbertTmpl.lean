/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertBase

/-!
# Template Derivations Inside `PAM M` (`InternalCGB2HilbertTmpl`)

PA-internal mirror of `Semantics/Zf173/CGB2Core` §4.6–4.14 (`C_NEQ + G_B2`): gated atomic
transports, the template-shaped `G_B2` hull, antimonotone renaming and quantifier-free elimination,
the forward-substitution relation `Fwd`, pure-membership equality `cEqMuA` with `b7`-existence,
universal instantiation through `cEqMuA`, and diagonal-safe membership `cMemWA`.
-/

@[expose] public section


namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ZfcIndependentTm.Sigma1

section Templates

variable {M : Type} [PAStructure M] [PAModel M]

/-! ### Freshness helpers (replacing `omega`) -/

private theorem lt_succ_of_le' {x N : PAM M} (h : x ≤ N) : x < N + 1 :=
  lt_of_le_of_lt h (lt_succ_self_pam N)

private theorem fr4_1 (a b c d : PAM M) : a < max (max a b) (max c d) + 1 :=
  lt_succ_of_le' (le_trans (le_max_left a b) (le_max_left _ _))
private theorem fr4_2 (a b c d : PAM M) : b < max (max a b) (max c d) + 1 :=
  lt_succ_of_le' (le_trans (le_max_right a b) (le_max_left _ _))
private theorem fr4_3 (a b c d : PAM M) : c < max (max a b) (max c d) + 1 :=
  lt_succ_of_le' (le_trans (le_max_left c d) (le_max_right _ _))
private theorem fr4_4 (a b c d : PAM M) : d < max (max a b) (max c d) + 1 :=
  lt_succ_of_le' (le_trans (le_max_right c d) (le_max_right _ _))

private theorem fr6_1 (a b c d e f : PAM M) : a < max (max (max a b) (max c d)) (max e f) + 1 :=
  lt_succ_of_le' (le_trans (le_trans (le_max_left a b) (le_max_left _ _)) (le_max_left _ _))
private theorem fr6_2 (a b c d e f : PAM M) : b < max (max (max a b) (max c d)) (max e f) + 1 :=
  lt_succ_of_le' (le_trans (le_trans (le_max_right a b) (le_max_left _ _)) (le_max_left _ _))
private theorem fr6_3 (a b c d e f : PAM M) : c < max (max (max a b) (max c d)) (max e f) + 1 :=
  lt_succ_of_le' (le_trans (le_trans (le_max_left c d) (le_max_right _ _)) (le_max_left _ _))
private theorem fr6_4 (a b c d e f : PAM M) : d < max (max (max a b) (max c d)) (max e f) + 1 :=
  lt_succ_of_le' (le_trans (le_trans (le_max_right c d) (le_max_right _ _)) (le_max_left _ _))
private theorem fr6_5 (a b c d e f : PAM M) : e < max (max (max a b) (max c d)) (max e f) + 1 :=
  lt_succ_of_le' (le_trans (le_max_left e f) (le_max_right _ _))
private theorem fr6_6 (a b c d e f : PAM M) : f < max (max (max a b) (max c d)) (max e f) + 1 :=
  lt_succ_of_le' (le_trans (le_max_right e f) (le_max_right _ _))

private theorem ne_of_fresh {x N v : PAM M} (hx : x < N) (hv : N ≤ v) : v ≠ x :=
  ne_of_gt (lt_of_lt_of_le hx hv)

/-! ### Pure-membership and variable-occurrence helpers (on top of `InternalCGB2HilbertBase`) -/

private theorem pmA_cI {a b : PAM M} (ha : cPureMemA a = 1) (hb : cPureMemA b = 1) :
    cPureMemA (cIA (PAM M) a b) = 1 :=
  (cPureMemA_cIA a b).mpr ⟨ha, hb⟩

private theorem pmA_cQ (x : PAM M) {a : PAM M} (ha : cPureMemA a = 1) :
    cPureMemA (cQA (PAM M) x a) = 1 := by
  rw [cPureMemA_cQA]; exact ha

private theorem pmA_cM (a b : PAM M) : cPureMemA (cMA (PAM M) a b) = 1 := cPureMemA_cMA a b

private theorem pmA_cF : cPureMemA (cFA (PAM M)) = 1 := cPureMemA_cFA

private theorem pmA_zero : cPureMemA (0 : PAM M) = 1 := cPureMemA_zero

private theorem uvA_cI {v a b : PAM M} (ha : cUsesVarA v a = 0) (hb : cUsesVarA v b = 0) :
    cUsesVarA v (cIA (PAM M) a b) = 0 :=
  (cUsesVarA_cIA v a b).mpr ⟨ha, hb⟩

private theorem uvA_cQ {v x a : PAM M} (hx : v ≠ x) (ha : cUsesVarA v a = 0) :
    cUsesVarA v (cQA (PAM M) x a) = 0 :=
  (cUsesVarA_cQA v x a).mpr ⟨hx, ha⟩

private theorem uvA_cM {v a b : PAM M} (ha : v ≠ a) (hb : v ≠ b) :
    cUsesVarA v (cMA (PAM M) a b) = 0 :=
  (cUsesVarA_cMA v a b).mpr ⟨ha, hb⟩

private theorem uvA_cF (v : PAM M) : cUsesVarA v (cFA (PAM M)) = 0 := cUsesVarA_cFA v

private theorem uvA_of_le {v c : PAM M} (h : c ≤ v) : cUsesVarA v c = 0 := cUsesVarA_of_le h

/-! ### 4.6 Gated atomic transports from `A34Q` -/

/-- `¬E(d,h) → (M'(a,h) → M'(a,d))` for `a ∉ {d, h}`. -/
theorem cProof_cA3f (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) d h) (cFA (PAM M))) (cIA (PAM M)
      (cMA (PAM M) a h) (cMA (PAM M) a d))) := by
  let Sub := cQA (PAM M) a (cIA (PAM M) (cMA (PAM M) a h) (cMA (PAM M) a d))
  let SubL := cQA (PAM M) a (cIA (PAM M) (cMA (PAM M) h a) (cMA (PAM M) d a))
  have hA :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) Sub (cIA (PAM M) SubL (cFA (PAM M))))
    (cEA (PAM M) d h)) := cProof_cA34Q a d h had hah
  have hsub : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) d h) (cFA (PAM M))) Sub) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ ?_
    refine cProof_cAnd_left (b := SubL) ?_
    exact cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof hA) (cProofLP_head _ _)))
  have hT :=
    cProof_cT a (cIA (PAM M) (cMA (PAM M) a h) (cMA (PAM M) a d)) (pmA_cI (pmA_cM _ _) (pmA_cM _ _))
  exact cProof_cComp hsub hT

/-- `¬E(d,h) → (M'(h,a) → M'(d,a))` for `a ∉ {d, h}`. -/
theorem cProof_cA4f (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) d h) (cFA (PAM M))) (cIA (PAM M)
      (cMA (PAM M) h a) (cMA (PAM M) d a))) := by
  let Sub := cQA (PAM M) a (cIA (PAM M) (cMA (PAM M) a h) (cMA (PAM M) a d))
  let SubL := cQA (PAM M) a (cIA (PAM M) (cMA (PAM M) h a) (cMA (PAM M) d a))
  have hA :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) Sub (cIA (PAM M) SubL (cFA (PAM M))))
    (cEA (PAM M) d h)) := cProof_cA34Q a d h had hah
  have hsub : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) d h) (cFA (PAM M))) SubL) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ ?_
    refine cProof_cAnd_right (a := Sub) ?_
    exact cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof hA) (cProofLP_head _ _)))
  have hT :=
    cProof_cT a (cIA (PAM M) (cMA (PAM M) h a) (cMA (PAM M) d a)) (pmA_cI (pmA_cM _ _) (pmA_cM _ _))
  exact cProof_cComp hsub hT


/-! ### 4.7 Membership-style view: `cMtA p q := ¬M'(q, p)` (`p ∈ q`) -/

/-- Positive membership `p ∈ q` as the code `¬M'(q, p)`. -/
noncomputable def cMtA (p q : PAM M) : PAM M := cIA (PAM M) (cMA (PAM M) q p) (cFA (PAM M))

theorem paFun_cMtA {k : ℕ} {fp fq : (Fin k → PAM M) → PAM M} (hp : PAFunN k fp) (hq : PAFunN k fq) :
    PAFunN k (fun xs ↦ cMtA (fp xs) (fq xs)) :=
  paFun_cIA (paFun_cMA hq hp) (paFun_cFA k)

theorem cPureMemA_cMtA (p q : PAM M) : cPureMemA (cMtA p q) = 1 :=
  pmA_cI (pmA_cM _ _) pmA_cF

theorem cUsesVarA_cMtA_false {v p q : PAM M} (hp : v ≠ p) (hq : v ≠ q) :
    cUsesVarA v (cMtA p q) = 0 :=
  uvA_cI (uvA_cM hq hp) (uvA_cF v)

private theorem pmA_cAnd {a b : PAM M} (ha : cPureMemA a = 1) (hb : cPureMemA b = 1) :
    cPureMemA (cAndA a b) = 1 :=
  pmA_cI (pmA_cI ha (pmA_cI hb pmA_cF)) pmA_cF

private theorem pmA_cIff {a b : PAM M} (ha : cPureMemA a = 1) (hb : cPureMemA b = 1) :
    cPureMemA (cIffA a b) = 1 :=
  pmA_cAnd (pmA_cI ha hb) (pmA_cI hb ha)

private theorem uvA_cAnd {v a b : PAM M} (ha : cUsesVarA v a = 0) (hb : cUsesVarA v b = 0) :
    cUsesVarA v (cAndA a b) = 0 :=
  uvA_cI (uvA_cI ha (uvA_cI hb (uvA_cF v))) (uvA_cF v)

private theorem uvA_cIff {v a b : PAM M} (ha : cUsesVarA v a = 0) (hb : cUsesVarA v b = 0) :
    cUsesVarA v (cIffA a b) = 0 :=
  uvA_cAnd (uvA_cI ha hb) (uvA_cI hb ha)

/-- Contraposition `(a → b) → (¬b → ¬a)`. -/
theorem cProof_cContra (a b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a b) (cIA (PAM M) (cIA (PAM M) b (cFA (PAM M)))
    (cIA (PAM M) a (cFA (PAM M))))) := cProof_cB a b (cFA (PAM M))

/-- Contraposition of negations `(¬a → ¬b) → (b → a)`. -/
theorem cProof_cContraN (a b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cFA (PAM M))) (cIA (PAM M) b
    (cFA (PAM M)))) (cIA (PAM M) b a)) := by
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  refine cProofLP_mp (cProofLP_of_proof (cProof_cDne a)) (cProofLP_imp_intro ?_)
  exact cProofLP_mp (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))
    (cProofLP_head _ _)) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))

/-- Template `A3_fwd(a,d,h)`: `¬E(h,d) → (a ∈ h → a ∈ d)` for `a ∉ {d, h}`. -/
theorem tA_A3f (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) h d) (cFA (PAM M))) (cIA (PAM M)
      (cMtA a h) (cMtA a d))) :=
  cProof_cComp (cProof_cA4f a h d hah had) (cProof_cContra (cMA (PAM M) d a) (cMA (PAM M) h a))

/-- Template `A4_fwd(a,d,h)`: `¬E(h,d) → (h ∈ a → d ∈ a)` for `a ∉ {d, h}`. -/
theorem tA_A4f (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) h d) (cFA (PAM M))) (cIA (PAM M)
      (cMtA h a) (cMtA d a))) :=
  cProof_cComp (cProof_cA3f a h d hah had) (cProof_cContra (cMA (PAM M) a d) (cMA (PAM M) a h))

/-! ### 4.8 Template-shaped `G_B2` hull (`a` = hull-formula code) -/

noncomputable def tBinA (φ a d : PAM M) :
    PAM M := cQA (PAM M) d (cIA (PAM M) φ (cIA (PAM M) (cMtA d a) (cFA (PAM M))))
noncomputable def tBA (φ a d : PAM M) :
    PAM M := cQA (PAM M) d (cIA (PAM M) φ (cIA (PAM M) (tBinA φ a d) (cFA (PAM M))))
noncomputable def tSubA (a d h : PAM M) : PAM M := cQA (PAM M) a (cIA (PAM M) (cMtA a h) (cMtA a d))
noncomputable def tSA (φ a d h : PAM M) :
    PAM M := cQA (PAM M) h (cIA (PAM M) (tSubA a d h) (tBA φ a d))
noncomputable def tPA (φ a d h : PAM M) :
    PAM M :=
    cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) h (cIA (PAM M) (tSA φ a d h) (cIA (PAM M) φ
    (cFA (PAM M))))) (cIA (PAM M) (cMtA d a) (cFA (PAM M))))
noncomputable def tCoreA (φ a d h : PAM M) :
    PAM M := cQA (PAM M) a (cIA (PAM M) (tPA φ a d h) (cIA (PAM M) (tBA φ a d) (cFA (PAM M))))

theorem cProof_cImpCongr {a a' b b' : PAM M} (ha : CProofA (PAM M) (cIA (PAM M) a' a)) (hb : CProofA
    (PAM M) (cIA (PAM M) b b')) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a b) (cIA (PAM M) a' b')) :=
  cProof_cComp (cProof_mp (cProof_cB a' a b) ha) (cProof_mp (cProof_cB' a' b b') hb)

theorem cProof_cNegCongr {a b : PAM M} (h : CProofA (PAM M) (cIA (PAM M) a b)) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) b (cFA (PAM M))) (cIA (PAM M) a (cFA (PAM M)))) :=
  cProof_mp (cProof_cContra a b) h

private theorem tA_HB_to_tB (φ d : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cHBA (PAM M) φ d) (tBA φ φ d)) := by
  refine cProof_cRM d _ _ (cProof_cImpCongr (cProof_cId φ) (cProof_cNegCongr ?_))
  exact cProof_cRM d _ _ (cProof_cImpCongr (cProof_cId φ) (cProof_cDne (cMA (PAM M) φ d)))

private theorem tA_tSub_to_cSubQ (φ d h : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (tSubA φ d h) (cSubQA (PAM M) φ h d)) :=
  cProof_cRM φ _ _ (cProof_cContraN (cMA (PAM M) h φ) (cMA (PAM M) d φ))

/-- Template `¬core(φ, a := φ, d, h)` from the gated `G(φ, h, d)`. -/
theorem tA_GB2 (φ d h : PAM M) (hd : φ ≠ d) (hh : φ ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (tCoreA φ φ d h) (cFA (PAM M))) := by
  have hS :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) h (cIA (PAM M) (cSubQA (PAM M) φ h d)
    (cHBA (PAM M) φ d))) (tSA φ φ d h)) :=
    cProof_cRM h _ _ (cProof_cImpCongr (tA_tSub_to_cSubQ φ d h) (tA_HB_to_tB φ d))
  have hHS :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) h (cIA (PAM M) (tSA φ φ d h) (cIA (PAM M) φ
    (cFA (PAM M))))) (cHSA (PAM M) φ h d)) := by
    refine cProof_cRM h _ _ ?_
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cProofLP_mp (cProofLP_of_proof hS) (cProofLP_head _ _))) (cProofLP_mem (List.Mem.tail _
        (List.Mem.head _)))
  have hP : CProofA (PAM M) (cIA (PAM M) (cHPA (PAM M) φ h d) (tPA φ φ d h)) :=
    cProof_cRM d _ _ (cProof_cImpCongr hHS (cProof_cDni (cMA (PAM M) φ d)))
  have hcore : CProofA (PAM M) (cIA (PAM M) (tCoreA φ φ d h) (cCoreQA (PAM M) φ h d)) := by
    refine cProof_cRM φ _ _ ?_
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cProofLP_mp (cProofLP_of_proof hP) (cProofLP_head _ _)))
      (cProofLP_mp (cProofLP_of_proof (tA_HB_to_tB φ d)) (cProofLP_mem (List.Mem.tail _
        (List.Mem.head _))))
  exact cProof_cComp hcore (cProof_cHull φ h d hh hd)


/-! ### 4.9 Template derivations: `P → ∀d(¬φ → d ∉ a)`, antimonotone renaming, quantifier-free
elimination -/

/-- `P → ∀d.(¬φ → ¬(d ∈ a))` (needs the inner `S`-variable `h` unused in `φ`). -/
theorem tA_P_nphi (φ a d h : PAM M) (hp : cPureMemA φ = 1) (hh : cUsesVarA h φ = 0) :
    CProofA (PAM M) (cIA (PAM M) (tPA φ a d h) (cQA (PAM M) d (cIA (PAM M) (cIA (PAM M) φ
      (cFA (PAM M))) (cIA (PAM M) (cMtA d a) (cFA (PAM M)))))) := by
  have hn :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) φ (cFA (PAM M))) (cQA (PAM M) h (cIA (PAM M)
    (tSA φ a d h) (cIA (PAM M) φ (cFA (PAM M)))))) :=
    cProof_cComp (cProof_cVacQuant_neg h φ hp hh) (cProof_cRM h _ _
      (cProof_cK (cIA (PAM M) φ (cFA (PAM M))) (tSA φ a d h)))
  exact cProof_cRM d _ _ (cProof_mp (cProof_cB _ _ _) hn)

/-- Antimonotone renaming `∀x(A1x → ¬A2x) → (A1y → ¬A2y)` from `y ⇒ x` transports under `¬E(y,x)`.
-/
theorem tA_antimono (x y A1x A2x A1y A2y : PAM M)
    (hv1 : CProofA (PAM M) (cIA (PAM M) A1y (cQA (PAM M) x A1y))) (hv2 : CProofA (PAM M)
      (cIA (PAM M) A2y (cQA (PAM M) x A2y)))
    (f1 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)))
      (cIA (PAM M) A1y A1x)))
    (f2 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)))
      (cIA (PAM M) A2y A2x))) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M)))))
      (cIA (PAM M) A1y (cIA (PAM M) A2y (cFA (PAM M))))) := by
  have hinner :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M)))) (cIA (PAM M) A1y
    (cIA (PAM M) A2y (cEA (PAM M) y x)))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    refine cProofLP_mp (cProofLP_of_proof (cProof_cDne _)) (cProofLP_imp_intro ?_)
    -- context: [¬E, A2y, A1y, A1x → ¬A2x]
    have h1 : CProofLP [cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)), A2y, A1y,
      cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M)))] A1x :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof f1) (cProofLP_head _ _))
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have h2 : CProofLP [cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)), A2y, A1y,
      cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M)))] A2x :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof f2) (cProofLP_head _ _))
        (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    exact cProofLP_mp (cProofLP_mp (cProofLP_mem
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h1) h2
  have hq :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M)))))
    (cQA (PAM M) x (cIA (PAM M) A1y (cIA (PAM M) A2y (cEA (PAM M) y x))))) :=
    cProof_cRM x _ _ hinner
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
  -- context: [A2y, A1y, Q_x(...)]
  have hq1 : CProofLP [A2y, A1y,
    cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M))))] (cQA (PAM M) x (cIA (PAM M) A1y
    (cIA (PAM M) A2y (cEA (PAM M) y x)))) :=
    cProofLP_mp (cProofLP_of_proof hq) (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
  have hqa : CProofLP [A2y, A1y,
    cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M))))] (cQA (PAM M) x A1y) :=
    cProofLP_mp (cProofLP_of_proof hv1) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have hqb : CProofLP [A2y, A1y,
    cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M))))] (cQA (PAM M) x A2y) :=
    cProofLP_mp (cProofLP_of_proof hv2) (cProofLP_head _ _)
  have hq2 :=
    cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 A1y x (cIA (PAM M) A2y
    (cEA (PAM M) y x)))) hqa) hq1
  have hq3 :=
    cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 A2y x (cEA (PAM M) y x))) hqb) hq2
  exact cProofLP_mp (cProofLP_of_proof (cProof_axA2 y x)) hq3

/-- Generalized antimonotone renaming `∀x(A1x → ¬A2x) → ∀y(A1y → ¬A2y)`. -/
theorem tA_antimono_gen (x y A1x A2x A1y A2y : PAM M)
    (hv1 : CProofA (PAM M) (cIA (PAM M) A1y (cQA (PAM M) x A1y))) (hv2 : CProofA (PAM M)
      (cIA (PAM M) A2y (cQA (PAM M) x A2y)))
    (hvy : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA
      (PAM M))))) (cQA (PAM M) y (cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x
      (cFA (PAM M))))))))
    (f1 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)))
      (cIA (PAM M) A1y A1x)))
    (f2 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)))
      (cIA (PAM M) A2y A2x))) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) A1x (cIA (PAM M) A2x (cFA (PAM M)))))
      (cQA (PAM M) y (cIA (PAM M) A1y (cIA (PAM M) A2y (cFA (PAM M)))))) :=
  cProof_cComp hvy (cProof_cRM y _ _ (tA_antimono x y A1x A2x A1y A2y hv1 hv2 f1 f2))

/-- Core of the quantifier-free elimination `∀w(Aw → Bw) → (Au → Bu)` (template `p_qf_elim_imp`),
with an arbitrary hull formula `φ ↔ Au ∧ ¬Bu` whose code `a := φ` is fresh. -/
theorem tA_qf_elim_core (w u Aw Bw Au Bu φ hh : PAM M)
    (hφp : cPureMemA φ = 1) (hφu : φ ≠ u) (hφh : φ ≠ hh) (hhφ : cUsesVarA hh φ = 0)
    (hE1 : CProofA (PAM M) (cIA (PAM M) φ Au)) (hE2 : CProofA (PAM M) (cIA (PAM M) φ (cIA (PAM M) Bu
      (cFA (PAM M)))))
    (hI : CProofA (PAM M) (cIA (PAM M) Au (cIA (PAM M) (cIA (PAM M) Bu (cFA (PAM M))) φ)))
    (fA : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) u w) (cFA (PAM M)))
      (cIA (PAM M) Au Aw)))
    (fB : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) w u) (cFA (PAM M)))
      (cIA (PAM M) Bw Bu)))
    (fMw : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) w u) (cFA (PAM M))) (cIA (PAM M)
      (cMtA w φ) (cMtA u φ))))
    (fMu : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) u w) (cFA (PAM M))) (cIA (PAM M)
      (cMtA u φ) (cMtA w φ))))
    (v1 : CProofA (PAM M) (cIA (PAM M) Bw (cQA (PAM M) u Bw))) (v2 : CProofA (PAM M) (cIA (PAM M)
      (cMtA w φ) (cQA (PAM M) u (cMtA w φ))))
    (v3 : CProofA (PAM M) (cIA (PAM M) Au (cQA (PAM M) w Au))) (v4 : CProofA (PAM M) (cIA (PAM M)
      (cMtA u φ) (cQA (PAM M) w (cMtA u φ))))
    (v5 : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) u (cIA (PAM M) Bu (cIA (PAM M) (cMtA u φ) (cFA
      (PAM M))))) (cQA (PAM M) w (cQA (PAM M) u (cIA (PAM M) Bu (cIA (PAM M) (cMtA u φ)
      (cFA (PAM M))))))))
    (v6 : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) (cMtA w φ) (cFA
      (PAM M))))) (cQA (PAM M) u (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) (cMtA w φ)
      (cFA (PAM M))))))))
    (vH1 : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw Bw)) (cQA (PAM M) φ
      (cQA (PAM M) w (cIA (PAM M) Aw Bw)))))
    (vH2 : CProofA (PAM M) (cIA (PAM M) Au (cQA (PAM M) φ Au))) (vH3 : CProofA (PAM M) (cIA (PAM M)
      (cIA (PAM M) Bu (cFA (PAM M))) (cQA (PAM M) φ (cIA (PAM M) Bu (cFA (PAM M)))))) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw Bw)) (cIA (PAM M) Au Bu)) := by
  let P := tPA φ φ u hh
  let B := tBA φ φ u
  let Mu := cMtA u φ
  let Mw := cMtA w φ
  -- (i)+(ii): P → ∀u(Bu → ¬Mu)
  have hP1 :
    CProofA (PAM M) (cIA (PAM M) P (cQA (PAM M) u (cIA (PAM M) Bu (cIA (PAM M) Mu
    (cFA (PAM M)))))) := by
    refine cProof_cComp (tA_P_nphi φ φ u hh hφp hhφ) (cProof_cRM u _ _ ?_)
    exact cProof_mp (cProof_cB Bu (cIA (PAM M) φ (cFA (PAM M))) (cIA (PAM M) Mu (cFA (PAM M))))
      (cProof_cComp (cProof_cDni Bu) (cProof_cContra φ (cIA (PAM M) Bu
        (cFA (PAM M))) |> fun h => cProof_mp h hE2))
  -- (iii): ∀u(Bu → ¬Mu) → ∀w(Bw → ¬Mw)
  have hP2 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) u (cIA (PAM M) Bu (cIA (PAM M) Mu (cFA (PAM M)))))
    (cQA (PAM M) w (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA (PAM M)))))) :=
    tA_antimono_gen u w Bu Mu Bw Mw v1 v2 v5 fB fMw
  -- (v): ∀w(Aw → ¬Mw) → ∀u(Au → ¬Mu)
  have hP3 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) Mw (cFA (PAM M)))))
    (cQA (PAM M) u (cIA (PAM M) Au (cIA (PAM M) Mu (cFA (PAM M)))))) :=
    tA_antimono_gen w u Aw Mw Au Mu v3 v4 v6 fA fMu
  -- (iv): ∀w(Aw → Bw) → ∀w(Bw → ¬Mw) → ∀w(Aw → ¬Mw)
  have hcomb :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw Bw)) (cIA (PAM M) (cQA (PAM M) w
    (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA (PAM M))))) (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) Mw
    (cFA (PAM M))))))) := by
    have hb := cProof_cRM w _ _ (cProof_cB Aw Bw (cIA (PAM M) Mw (cFA (PAM M))))
    have hA1 :
      CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA
      (PAM M)))) (cIA (PAM M) Aw (cIA (PAM M) Mw (cFA (PAM M))))))
        (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA (PAM M))))) (cQA (PAM M) w
          (cIA (PAM M) Aw (cIA (PAM M) Mw (cFA (PAM M))))))) :=
      cProof_mp (cProof_cSwap (cQA (PAM M) w (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA (PAM M)))))
        (cQA (PAM M) w (cIA (PAM M) (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA (PAM M)))) (cIA (PAM M) Aw
          (cIA (PAM M) Mw (cFA (PAM M)))))) (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) Mw
          (cFA (PAM M))))))
        (cProof_cAxA1 (cIA (PAM M) Bw (cIA (PAM M) Mw (cFA (PAM M)))) w (cIA (PAM M) Aw
          (cIA (PAM M) Mw (cFA (PAM M)))))
    exact cProof_cComp hb hA1
  -- (vi): ∀u(Au → ¬Mu) → ∀u(φ → ¬Mu) = bin
  have hw2 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) u (cIA (PAM M) Au (cIA (PAM M) Mu (cFA (PAM M)))))
    (tBinA φ φ u)) :=
    cProof_cRM u _ _ (cProof_mp (cProof_cB φ Au (cIA (PAM M) Mu (cFA (PAM M)))) hE1)
  -- (vii): B → (φ → ¬bin)
  have hBT :
    CProofA (PAM M) (cIA (PAM M) B (cIA (PAM M) φ (cIA (PAM M) (tBinA φ φ u) (cFA (PAM M))))) := by
    exact cProof_cT u _ (pmA_cI hφp (pmA_cI (pmA_cQ _ (pmA_cI hφp
      (pmA_cI (cPureMemA_cMtA _ _) pmA_cF))) pmA_cF))
  -- (viii): [H1, H2, H3] ⊢ P → ¬B
  have hcore : CProofLP [cIA (PAM M) Bu (cFA (PAM M)), Au,
    cQA (PAM M) w (cIA (PAM M) Aw Bw)] (cIA (PAM M) P (cIA (PAM M) B (cFA (PAM M)))) := by
    refine cProofLP_imp_intro (cProofLP_imp_intro ?_)
    -- context [B, P, ¬Bu, Au, H1]
    have hqwb : CProofLP [B, P, cIA (PAM M) Bu (cFA (PAM M)), Au,
      cQA (PAM M) w (cIA (PAM M) Aw Bw)] (cQA (PAM M) w (cIA (PAM M) Bw (cIA (PAM M) Mw
      (cFA (PAM M))))) :=
      cProofLP_mp (cProofLP_of_proof hP2)
        (cProofLP_mp (cProofLP_of_proof hP1) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))
    have hqwa : CProofLP [B, P, cIA (PAM M) Bu (cFA (PAM M)), Au,
      cQA (PAM M) w (cIA (PAM M) Aw Bw)] (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) Mw
      (cFA (PAM M))))) :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof hcomb)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))))) hqwb
    have hbin : CProofLP [B, P, cIA (PAM M) Bu (cFA (PAM M)), Au,
      cQA (PAM M) w (cIA (PAM M) Aw Bw)] (tBinA φ φ u) :=
      cProofLP_mp (cProofLP_of_proof hw2) (cProofLP_mp (cProofLP_of_proof hP3) hqwa)
    have hφ : CProofLP [B, P, cIA (PAM M) Bu (cFA (PAM M)), Au,
      cQA (PAM M) w (cIA (PAM M) Aw Bw)] φ :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof hI)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact cProofLP_mp (cProofLP_mp (cProofLP_mp (cProofLP_of_proof hBT) (cProofLP_head _ _)) hφ)
      hbin
  have hvac : ∀ c ∈ [cIA (PAM M) Bu (cFA (PAM M)), Au, cQA (PAM M) w (cIA (PAM M) Aw Bw)],
    CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact vH3
    · exact vH2
    · exact vH1
  have hgen : CProofLP [cIA (PAM M) Bu (cFA (PAM M)), Au,
    cQA (PAM M) w (cIA (PAM M) Aw Bw)] (tCoreA φ φ u hh) := cProofLP_gen_vac φ hvac hcore
  have hbot : CProofLP [cIA (PAM M) Bu (cFA (PAM M)), Au,
    cQA (PAM M) w (cIA (PAM M) Aw Bw)] (cFA (PAM M)) :=
    cProofLP_mp (cProofLP_of_proof (tA_GB2 φ u hh hφu hφh)) hgen
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  exact cProofLP_mp (cProofLP_of_proof (cProof_cDne Bu)) (cProofLP_imp_intro hbot)


/-- Padded quantifier-free elimination `∀w(Aw → Bw) → (Au → Bu)` for pure atoms `Aw, Bw, Au, Bu`
with all variables `< N`, given the two transports under `¬E`. -/
theorem tA_qf_elim (w u Aw Bw Au Bu N : PAM M)
    (hpAw : cPureMemA Aw = 1) (hpBw : cPureMemA Bw = 1) (hpAu : cPureMemA Au = 1)
    (hpBu : cPureMemA Bu = 1) (hwN : w < N) (huN : u < N) (hwu : w ≠ u)
    (hN : ∀ v, N ≤ v → cUsesVarA v Aw = 0 ∧ cUsesVarA v Bw = 0 ∧ cUsesVarA v Au = 0 ∧
      cUsesVarA v Bu = 0)
    (hBw_u : cUsesVarA u Bw = 0) (hAw_u : cUsesVarA u Aw = 0)
    (hAu_w : cUsesVarA w Au = 0) (hBu_w : cUsesVarA w Bu = 0)
    (fA : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) u w) (cFA (PAM M)))
      (cIA (PAM M) Au Aw)))
    (fB : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) w u) (cFA (PAM M)))
      (cIA (PAM M) Bw Bu))) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw Bw)) (cIA (PAM M) Au Bu)) := by
  let φ := cIA (PAM M) (cQA (PAM M) N 0) (cAndA Au (cIA (PAM M) Bu (cFA (PAM M))))
  have hNφ : N < φ := lt_of_lt_of_le (right_lt_cQP N 0) (left_le_cIP _ _)
  have hφN := hN φ (le_of_lt hNφ)
  have hφu : φ ≠ u := ne_of_gt (lt_trans huN hNφ)
  have hφw : φ ≠ w := ne_of_gt (lt_trans hwN hNφ)
  have hp : cPureMemA φ = 1 :=
    pmA_cI (pmA_cQ _ pmA_zero) (pmA_cAnd hpAu (pmA_cI hpBu pmA_cF))
  have hgenN : CProofA (PAM M) (cQA (PAM M) N 0) := cProof_gen N cProof_zero
  have hE0 : CProofLP [φ] (cAndA Au (cIA (PAM M) Bu (cFA (PAM M)))) :=
    cProofLP_mp (cProofLP_head _ _) (cProofLP_of_proof hgenN)
  have hE1 : CProofA (PAM M) (cIA (PAM M) φ Au) := cProofLP_imp_intro (cProof_cAnd_left hE0)
  have hE2 : CProofA (PAM M) (cIA (PAM M) φ (cIA (PAM M) Bu (cFA (PAM M)))) :=
    cProofLP_imp_intro (cProof_cAnd_right hE0)
  have hI : CProofA (PAM M) (cIA (PAM M) Au (cIA (PAM M) (cIA (PAM M) Bu (cFA (PAM M))) φ)) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProof_cAnd_intro (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have fMw :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) w u) (cFA (PAM M))) (cIA (PAM M)
    (cMtA w φ) (cMtA u φ))) := tA_A4f φ u w hφu hφw
  have fMu :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) u w) (cFA (PAM M))) (cIA (PAM M)
    (cMtA u φ) (cMtA w φ))) := tA_A4f φ w u hφw hφu
  have v1 : CProofA (PAM M) (cIA (PAM M) Bw (cQA (PAM M) u Bw)) := cProof_cVacQuant u Bw hpBw hBw_u
  have v2 : CProofA (PAM M) (cIA (PAM M) (cMtA w φ) (cQA (PAM M) u (cMtA w φ))) :=
    cProof_cVacQuant u _ (cPureMemA_cMtA w φ) (cUsesVarA_cMtA_false (Ne.symm hwu) (Ne.symm hφu))
  have v3 : CProofA (PAM M) (cIA (PAM M) Au (cQA (PAM M) w Au)) := cProof_cVacQuant w Au hpAu hAu_w
  have v4 : CProofA (PAM M) (cIA (PAM M) (cMtA u φ) (cQA (PAM M) w (cMtA u φ))) :=
    cProof_cVacQuant w _ (cPureMemA_cMtA u φ) (cUsesVarA_cMtA_false hwu (Ne.symm hφw))
  have v5 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) u (cIA (PAM M) Bu (cIA (PAM M) (cMtA u φ)
    (cFA (PAM M))))) (cQA (PAM M) w (cQA (PAM M) u (cIA (PAM M) Bu (cIA (PAM M) (cMtA u φ)
    (cFA (PAM M))))))) :=
    cProof_cVacQuant w _
      (pmA_cQ _ (pmA_cI hpBu (pmA_cI (cPureMemA_cMtA _ _) pmA_cF)))
      (uvA_cQ hwu (uvA_cI hBu_w (uvA_cI (cUsesVarA_cMtA_false hwu (Ne.symm hφw)) (uvA_cF w))))
  have v6 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) (cMtA w φ)
    (cFA (PAM M))))) (cQA (PAM M) u (cQA (PAM M) w (cIA (PAM M) Aw (cIA (PAM M) (cMtA w φ)
    (cFA (PAM M))))))) :=
    cProof_cVacQuant u _
      (pmA_cQ _ (pmA_cI hpAw (pmA_cI (cPureMemA_cMtA _ _) pmA_cF)))
      (uvA_cQ (Ne.symm hwu) (uvA_cI hAw_u (uvA_cI (cUsesVarA_cMtA_false (Ne.symm hwu) (Ne.symm hφu))
        (uvA_cF u))))
  have vH1 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) Aw Bw)) (cQA (PAM M) φ (cQA (PAM M) w
    (cIA (PAM M) Aw Bw)))) :=
    cProof_cVacQuant φ _ (pmA_cQ _ (pmA_cI hpAw hpBw))
      (uvA_cQ hφw (uvA_cI hφN.1 hφN.2.1))
  have vH2 : CProofA (PAM M) (cIA (PAM M) Au (cQA (PAM M) φ Au)) :=
    cProof_cVacQuant φ Au hpAu hφN.2.2.1
  have vH3 :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) Bu (cFA (PAM M))) (cQA (PAM M) φ (cIA (PAM M) Bu
    (cFA (PAM M))))) :=
    cProof_cVacQuant_neg φ Bu hpBu hφN.2.2.2
  exact tA_qf_elim_core w u Aw Bw Au Bu φ (φ + 1) hp hφu (ne_of_lt (lt_succ_self_pam φ))
    (uvA_of_le (le_of_lt (lt_succ_self_pam φ)))
    hE1 hE2 hI fA fB fMw fMu v1 v2 v3 v4 v5 v6 vH1 vH2 vH3

/-! ### 4.10 Template forward-substitution relation `Fwd(w, h, d)` -/

/-- `Fwd(w, h, d) := ∀w(w ∈ h → w ∈ d) ∧ ∀w(h ∈ w → d ∈ w)`. -/
noncomputable def tFwdA (w h d : PAM M) : PAM M :=
  cAndA (cQA (PAM M) w (cIA (PAM M) (cMtA w h) (cMtA w d))) (cQA (PAM M) w (cIA (PAM M) (cMtA h w)
    (cMtA d w)))

private theorem pmA_tFwd (w h d : PAM M) : cPureMemA (tFwdA w h d) = 1 :=
  pmA_cAnd (pmA_cQ _ (pmA_cI (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)))
    (pmA_cQ _ (pmA_cI (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)))

private theorem uvA_tFwd {v w h d : PAM M} (hw : v ≠ w) (hh : v ≠ h) (hd : v ≠ d) :
    cUsesVarA v (tFwdA w h d) = 0 :=
  uvA_cAnd (uvA_cQ hw (uvA_cI (cUsesVarA_cMtA_false hw hh) (cUsesVarA_cMtA_false hw hd)))
    (uvA_cQ hw (uvA_cI (cUsesVarA_cMtA_false hh hw) (cUsesVarA_cMtA_false hd hw)))

/-- Template `A34Q_raw(w, d, h)`: `(Sub_t → ¬SubL_t) → E(h, d)` (from our `A34Q(w, h, d)`). -/
theorem tA_A34Qraw (w d h : PAM M) (hwd : w ≠ d) (hwh : w ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cMtA w h) (cMtA w d)))
      (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cMtA h w) (cMtA d w))) (cFA (PAM M))))
      (cEA (PAM M) h d)) := by
  have hA : CProofA (PAM M) (cA34QA (PAM M) w h d) := cProof_cA34Q w h d hwh hwd
  have hV :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cMA (PAM M) d w) (cMA (PAM M) h w)))
    (cQA (PAM M) w (cIA (PAM M) (cMtA w h) (cMtA w d)))) :=
    cProof_cRM w _ _ (cProof_cContra (cMA (PAM M) d w) (cMA (PAM M) h w))
  have hU :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cMA (PAM M) w d) (cMA (PAM M) w h)))
    (cQA (PAM M) w (cIA (PAM M) (cMtA h w) (cMtA d w)))) :=
    cProof_cRM w _ _ (cProof_cContra (cMA (PAM M) w d) (cMA (PAM M) w h))
  refine cProof_cComp ?_ hA
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
  exact cProofLP_mp
    (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cProofLP_mp (cProofLP_of_proof hV) (cProofLP_head _ _)))
    (cProofLP_mp (cProofLP_of_proof hU) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))

/-- Existence of forward image `∃ d, Fwd(w, h, d)` encoded as `¬∀ d, ¬Fwd(w, h, d)`. -/
theorem tA_exFwd (w h d : PAM M) (hwh : w ≠ h) (hwd : w ≠ d) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (tFwdA w h d) (cFA (PAM M))))
      (cFA (PAM M))) := by
  have h1 :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (tFwdA w h d) (cFA (PAM M))) (cEA (PAM M) h d)) :=
    cProof_cComp (cProof_cDne _) (tA_A34Qraw w d h hwd hwh)
  exact cProof_cComp (cProof_cRM d _ _ h1) (cProof_axA2 h d)


/-- Template `FwdM_A3_fwd(w, h, d, u)`: `Fwd(w,h,d) → (u ∈ h → u ∈ d)` (`h, d, u` distinct, `w ∉ {h,
d}`). -/
theorem tA_Fwd_A3f (w h d u : PAM M) (_hhd : h ≠ d) (hhu : h ≠ u) (hdu : d ≠ u) (hwh : w ≠
    h) (hwd : w ≠ d) :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w h d) (cIA (PAM M) (cMtA u h) (cMtA u d))) := by
  have hl :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w h d) (cQA (PAM M) w (cIA (PAM M) (cMtA w h)
    (cMtA w d)))) :=
    cProof_cAnd_elimL (cQA (PAM M) w (cIA (PAM M) (cMtA w h) (cMtA w d))) (cQA (PAM M) w
      (cIA (PAM M) (cMtA h w) (cMtA d w)))
  by_cases hwu : w = u
  · subst hwu
    exact cProof_cComp hl (cProof_cT w _ (pmA_cI (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)))
  · refine cProof_cComp hl (tA_qf_elim w u (cMtA w h) (cMtA w d) (cMtA u h) (cMtA u d)
      (max (max w u) (max h d) + 1)
      (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)
      (fr4_1 w u h d) (fr4_2 w u h d) hwu ?_ (cUsesVarA_cMtA_false (Ne.symm hwu) (Ne.symm hdu))
      (cUsesVarA_cMtA_false (Ne.symm hwu) (Ne.symm hhu)) (cUsesVarA_cMtA_false hwu hwh)
      (cUsesVarA_cMtA_false hwu hwd) (tA_A4f h w u (Ne.symm hwh) hhu) (tA_A4f d u w hdu
        (Ne.symm hwd)))
    intro v hv
    exact ⟨cUsesVarA_cMtA_false (ne_of_fresh (fr4_1 w u h d) hv) (ne_of_fresh (fr4_3 w u h d) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_1 w u h d) hv) (ne_of_fresh (fr4_4 w u h d) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_2 w u h d) hv) (ne_of_fresh (fr4_3 w u h d) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_2 w u h d) hv) (ne_of_fresh (fr4_4 w u h d) hv)⟩

/-- Template `FwdM_A4_fwd(w, h, d, u)`: `Fwd(w,h,d) → (h ∈ u → d ∈ u)` (`h, d, u` distinct, `w ∉ {h,
d}`). -/
theorem tA_Fwd_A4f (w h d u : PAM M) (_hhd : h ≠ d) (hhu : h ≠ u) (hdu : d ≠ u) (hwh : w ≠
    h) (hwd : w ≠ d) :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w h d) (cIA (PAM M) (cMtA h u) (cMtA d u))) := by
  have hr :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w h d) (cQA (PAM M) w (cIA (PAM M) (cMtA h w)
    (cMtA d w)))) :=
    cProof_cAnd_elimR (cQA (PAM M) w (cIA (PAM M) (cMtA w h) (cMtA w d))) (cQA (PAM M) w
      (cIA (PAM M) (cMtA h w) (cMtA d w)))
  by_cases hwu : w = u
  · subst hwu
    exact cProof_cComp hr (cProof_cT w _ (pmA_cI (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)))
  · refine cProof_cComp hr (tA_qf_elim w u (cMtA h w) (cMtA d w) (cMtA h u) (cMtA d u)
      (max (max w u) (max h d) + 1)
      (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)
      (fr4_1 w u h d) (fr4_2 w u h d) hwu ?_ (cUsesVarA_cMtA_false (Ne.symm hdu) (Ne.symm hwu))
      (cUsesVarA_cMtA_false (Ne.symm hhu) (Ne.symm hwu)) (cUsesVarA_cMtA_false hwh hwu)
      (cUsesVarA_cMtA_false hwd hwu) (tA_A3f h w u (Ne.symm hwh) hhu) (tA_A3f d u w hdu
        (Ne.symm hwd)))
    intro v hv
    exact ⟨cUsesVarA_cMtA_false (ne_of_fresh (fr4_3 w u h d) hv) (ne_of_fresh (fr4_1 w u h d) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_4 w u h d) hv) (ne_of_fresh (fr4_1 w u h d) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_3 w u h d) hv) (ne_of_fresh (fr4_2 w u h d) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_4 w u h d) hv) (ne_of_fresh (fr4_2 w u h d) hv)⟩


/-- Template `prove_FwdM_rev` core: `Fwd(w,x,y) → (My → Mx)` from the transport `¬E(y,x) → (My →
Mx)`,
via the `G_B2` hull at the padded formula `φ := ∀N.0 → ¬(Fwd(w,x,y) → Mx)`. -/
theorem tA_Fwd_rev_core (w x y Mx My N : PAM M)
    (hpMx : cPureMemA Mx = 1) (hpMy : cPureMemA My = 1)
    (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (_hwN : w < N) (_hxN : x < N) (_hyN : y < N)
    (hN : ∀ v, N ≤ v → cUsesVarA v Mx = 0 ∧ cUsesVarA v My = 0)
    (hxMy : cUsesVarA x My = 0)
    (fm : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEA (PAM M) y x) (cFA (PAM M)))
      (cIA (PAM M) My Mx))) :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w x y) (cIA (PAM M) My Mx)) := by
  let F := tFwdA w x y
  let φ := cIA (PAM M) (cQA (PAM M) N 0) (cIA (PAM M) (cIA (PAM M) F Mx) (cFA (PAM M)))
  have hNφ : N < φ := lt_of_lt_of_le (right_lt_cQP N 0) (left_le_cIP _ _)
  have hφx : φ ≠ x := ne_of_gt (lt_trans _hxN hNφ)
  have hφy : φ ≠ y := ne_of_gt (lt_trans _hyN hNφ)
  have hpF : cPureMemA F = 1 := pmA_tFwd w x y
  have hp : cPureMemA φ = 1 := pmA_cI (pmA_cQ _ pmA_zero) (pmA_cI (pmA_cI hpF hpMx) pmA_cF)
  have hpn : cPureMemA (cIA (PAM M) φ (cFA (PAM M))) = 1 := pmA_cI hp pmA_cF
  have hgenN : CProofA (PAM M) (cQA (PAM M) N 0) := cProof_gen N cProof_zero
  have hE : CProofA (PAM M) (cIA (PAM M) φ (cIA (PAM M) (cIA (PAM M) F Mx) (cFA (PAM M)))) :=
    cProofLP_imp_intro (cProofLP_mp (cProofLP_head φ []) (cProofLP_of_proof hgenN))
  have hI : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) F Mx) (cFA (PAM M))) φ) :=
    cProof_cK _ _
  -- 1. P → ∀x(x ∈ φ → ¬Mx)
  have hmx : CProofA (PAM M) (cIA (PAM M) Mx (cIA (PAM M) φ (cFA (PAM M)))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hE) (cProofLP_head _ _))
      (cProofLP_mp (cProofLP_of_proof (cProof_cK Mx F)) (cProofLP_mem (List.Mem.tail _
        (List.Mem.head _))))
  have hs1 :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) φ (cFA (PAM M))) (cIA (PAM M) (cMtA x φ)
    (cFA (PAM M)))) (cIA (PAM M) (cMtA x φ) (cIA (PAM M) Mx (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cProofLP_mp (cProofLP_of_proof hmx) (cProofLP_head _ _)))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have hPQ :
    CProofA (PAM M) (cIA (PAM M) (tPA φ φ x (φ +
    1)) (cQA (PAM M) x (cIA (PAM M) (cMtA x φ) (cIA (PAM M) Mx (cFA (PAM M)))))) :=
    cProof_cComp (tA_P_nphi φ φ x (φ +
      1) hp (uvA_of_le (le_of_lt (lt_succ_self_pam φ)))) (cProof_cRM x _ _ hs1)
  -- 2. ∀x(x ∈ φ → ¬Mx) → (y ∈ φ → ¬My)
  have hQe :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) (cMtA x φ) (cIA (PAM M) Mx
    (cFA (PAM M))))) (cIA (PAM M) (cMtA y φ) (cIA (PAM M) My (cFA (PAM M))))) :=
    tA_antimono x y (cMtA x φ) Mx (cMtA y φ) My
      (cProof_cVacQuant x _ (cPureMemA_cMtA y φ) (cUsesVarA_cMtA_false hxy (Ne.symm hφx)))
      (cProof_cVacQuant x My hpMy hxMy) (tA_A4f φ x y hφx hφy) fm
  -- 3. ¬(y ∈ φ) → ∀x.bin
  have hFx : CProofA (PAM M) (cIA (PAM M) φ F) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne F))
      (cProofLP_imp_intro ?_))
    have himp : CProofLP [cIA (PAM M) F (cFA (PAM M)), φ] (cIA (PAM M) F Mx) :=
      cProofLP_mp (cProofLP_of_proof (cProof_mp (cProof_cB' F (cFA (PAM M)) Mx)
        (cProof_cExFalso Mx))) (cProofLP_head _ _)
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hE) (cProofLP_mem (List.Mem.tail _
      (List.Mem.head _)))) himp
  have hcomb :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cMtA y φ) (cFA (PAM M))) (cIA (PAM M) φ (cIA (PAM M)
    (cMtA x φ) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    have hf : CProofLP [cMtA x φ, φ, cIA (PAM M) (cMtA y φ) (cFA (PAM M))] F :=
      cProofLP_mp (cProofLP_of_proof hFx) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    have hy : CProofLP [cMtA x φ, φ, cIA (PAM M) (cMtA y φ) (cFA (PAM M))] (cMtA y φ) :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_Fwd_A4f w x y φ hxy (Ne.symm hφx)
        (Ne.symm hφy) hwx hwy)) hf)
        (cProofLP_head _ _)
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hy
  have hvn :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cMtA y φ) (cFA (PAM M))) (cQA (PAM M) x (cIA (PAM M)
    (cMtA y φ) (cFA (PAM M))))) :=
    cProof_cVacQuant_neg x (cMtA y φ) (cPureMemA_cMtA _ _) (cUsesVarA_cMtA_false hxy (Ne.symm hφx))
  have hnq : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cMtA y φ) (cFA (PAM M))) (tBinA φ φ x)) :=
    cProof_cComp hvn (cProof_cRM x _ _ hcomb)
  have hnqq :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cMtA y φ) (cFA (PAM M))) (cQA (PAM M) x
    (tBinA φ φ x))) := cProof_cComp hvn (cProof_cRM x _ _ hnq)
  -- 4. My → ∀x.¬φ
  have h0 :
    CProofA (PAM M) (cIA (PAM M) (tBinA φ φ x) (cIA (PAM M) (cIA (PAM M) φ (cIA (PAM M)
    (tBinA φ φ x) (cFA (PAM M)))) (cIA (PAM M) φ (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_head _ _))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hstep :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (tBinA φ φ x)) (cIA (PAM M) (tBA φ φ x)
    (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M)))))) := by
    have h1 := cProof_cRM x _ _ h0
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof
        (cProof_cAxA1 (cIA (PAM M) φ (cIA (PAM M) (tBinA φ φ x) (cFA (PAM M)))) x (cIA (PAM M) φ
          (cFA (PAM M))))) (cProofLP_head _ _))
      (cProofLP_mp (cProofLP_of_proof h1) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))
  have hbody : CProofLP [cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M)))) (cFA (PAM M)),
    My] (cIA (PAM M) (tPA φ φ x (φ + 1)) (cIA (PAM M) (tBA φ φ x) (cFA (PAM M)))) := by
    refine cProofLP_imp_intro (cProofLP_imp_intro ?_)
    have hnmy : CProofLP [tBA φ φ x, tPA φ φ x (φ + 1),
      cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M)))) (cFA (PAM M)),
      My] (cIA (PAM M) (cMtA y φ) (cFA (PAM M))) := by
      refine cProofLP_imp_intro ?_
      have hq : CProofLP [cMtA y φ, tBA φ φ x, tPA φ φ x (φ + 1),
        cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M)))) (cFA (PAM M)), My]
          (cQA (PAM M) x (cIA (PAM M) (cMtA x φ) (cIA (PAM M) Mx (cFA (PAM M))))) :=
        cProofLP_mp (cProofLP_of_proof hPQ) (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))
      exact cProofLP_mp (cProofLP_mp (cProofLP_mp (cProofLP_of_proof hQe) hq) (cProofLP_head _ _))
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))))
    have hqq := cProofLP_mp (cProofLP_of_proof hnqq) hnmy
    have hqn := cProofLP_mp (cProofLP_mp (cProofLP_of_proof hstep) hqq) (cProofLP_head _ _)
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hqn
  have hvac : ∀ c ∈ [cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M)))) (cFA (PAM M)), My],
    CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact cProof_cVacQuant_neg φ _ (pmA_cQ _ hpn)
        (uvA_cQ hφx (uvA_cI (uvA_of_le (le_refl φ)) (uvA_cF φ)))
    · exact cProof_cVacQuant φ c hpMy (hN φ (le_of_lt hNφ)).2
  have hgen := cProofLP_gen_vac φ hvac hbody
  have hbot : CProofLP [cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M)))) (cFA (PAM M)),
    My] (cFA (PAM M)) :=
    cProofLP_mp (cProofLP_of_proof (tA_GB2 φ x (φ + 1) hφx (ne_of_lt (lt_succ_self_pam φ)))) hgen
  have hmyq : CProofA (PAM M) (cIA (PAM M) My (cQA (PAM M) x (cIA (PAM M) φ (cFA (PAM M))))) :=
    cProofLP_imp_intro (cProofLP_mp (cProofLP_of_proof (cProof_cDne _)) (cProofLP_imp_intro hbot))
  -- 5. My → ¬φ
  have hmyn : CProofA (PAM M) (cIA (PAM M) My (cIA (PAM M) φ (cFA (PAM M)))) :=
    cProof_cComp hmyq (cProof_cT x (cIA (PAM M) φ (cFA (PAM M))) hpn)
  -- 6. Fwd → (My → Mx)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  have hnn : CProofLP [My, F] (cIA (PAM M) F Mx) :=
    cProofLP_mp (cProofLP_of_proof (cProof_cDne (cIA (PAM M) F Mx)))
      (cProofLP_mp (cProofLP_of_proof (cProof_mp (cProof_cContra (cIA (PAM M) (cIA (PAM M) F Mx)
        (cFA (PAM M))) φ) hI))
        (cProofLP_mp (cProofLP_of_proof hmyn) (cProofLP_head _ _)))
  exact cProofLP_mp hnn (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))

/-- Template `cFwdM_A3_rev`: `Fwd(w,x,y) → (u ∈ y → u ∈ x)`. -/
theorem tA_Fwd_rev3 (w x y u : PAM M) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠
    x) (hwy : w ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w x y) (cIA (PAM M) (cMtA u y) (cMtA u x))) :=
  tA_Fwd_rev_core w x y (cMtA u x) (cMtA u y) (max (max w u) (max x y) + 1) (cPureMemA_cMtA _ _)
    (cPureMemA_cMtA _ _) hxy hwx hwy (fr4_1 w u x y) (fr4_3 w u x y) (fr4_4 w u x y)
    (fun _v hv => ⟨cUsesVarA_cMtA_false (ne_of_fresh (fr4_2 w u x y) hv) (ne_of_fresh
      (fr4_3 w u x y) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_2 w u x y) hv) (ne_of_fresh (fr4_4 w u x y) hv)⟩)
    (cUsesVarA_cMtA_false (Ne.symm hux) hxy) (tA_A3f u x y hux huy)

/-- Template `cFwdM_A4_rev`: `Fwd(w,x,y) → (y ∈ u → x ∈ u)`. -/
theorem tA_Fwd_rev4 (w x y u : PAM M) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠
    x) (hwy : w ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w x y) (cIA (PAM M) (cMtA y u) (cMtA x u))) :=
  tA_Fwd_rev_core w x y (cMtA x u) (cMtA y u) (max (max w u) (max x y) + 1) (cPureMemA_cMtA _ _)
    (cPureMemA_cMtA _ _) hxy hwx hwy (fr4_1 w u x y) (fr4_3 w u x y) (fr4_4 w u x y)
    (fun _v hv => ⟨cUsesVarA_cMtA_false (ne_of_fresh (fr4_3 w u x y) hv) (ne_of_fresh
      (fr4_2 w u x y) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_4 w u x y) hv) (ne_of_fresh (fr4_2 w u x y) hv)⟩)
    (cUsesVarA_cMtA_false hxy (Ne.symm hux)) (tA_A4f u x y hux huy)

/-! ### 4.11 Pure-membership equality `cEqMuA u x y` (explicit bound variable `u`) -/

/-- `cEqMuA u x y := ∀u((u ∈ x ↔ u ∈ y) ∧ (x ∈ u ↔ y ∈ u))`. -/
noncomputable def cEqMuA (u x y : PAM M) : PAM M :=
  cQA (PAM M) u (cAndA (cIffA (cMtA u x) (cMtA u y)) (cIffA (cMtA x u) (cMtA y u)))

theorem paFun_cEqMuA {k : ℕ} {fu fx fy : (Fin k → PAM M) → PAM M}
    (hu : PAFunN k fu) (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ cEqMuA (fu xs) (fx xs) (fy xs)) :=
  paFun_cQA hu (paFun_cAndA (paFun_cIffA (paFun_cMtA hu hx) (paFun_cMtA hu hy))
    (paFun_cIffA (paFun_cMtA hx hu) (paFun_cMtA hy hu)))

theorem cPureMemA_cEqMuA (u x y : PAM M) : cPureMemA (cEqMuA u x y) = 1 :=
  pmA_cQ _ (pmA_cAnd (pmA_cIff (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _))
    (pmA_cIff (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)))

/-- Forward image implies internal equality: `Fwd(w, y, x) → cEqMuA u y x`. -/
theorem tA_Fwd_to_EqM (w y x u : PAM M) (hyx : y ≠ x) (huy : u ≠ y) (hux : u ≠ x)
    (hwy : w ≠ y) (hwx : w ≠ x) (hwu : w ≠ u) :
    CProofA (PAM M) (cIA (PAM M) (tFwdA w y x) (cEqMuA u y x)) := by
  have a3f := tA_Fwd_A3f w y x u hyx (Ne.symm huy) (Ne.symm hux) hwy hwx
  have a3r := tA_Fwd_rev3 w y x u hyx huy hux hwy hwx
  have a4f := tA_Fwd_A4f w y x u hyx (Ne.symm huy) (Ne.symm hux) hwy hwx
  have a4r := tA_Fwd_rev4 w y x u hyx huy hux hwy hwx
  have hbody :
    CProofLP [tFwdA w y x] (cAndA (cIffA (cMtA u y) (cMtA u x)) (cIffA (cMtA y u) (cMtA x u))) := by
    have hF := cProofLP_head (tFwdA w y x) []
    exact cProof_cAnd_intro
      (cProof_cAnd_intro (cProofLP_mp (cProofLP_of_proof a3f) hF) (cProofLP_mp
        (cProofLP_of_proof a3r) hF))
      (cProof_cAnd_intro (cProofLP_mp (cProofLP_of_proof a4f) hF) (cProofLP_mp
        (cProofLP_of_proof a4r) hF))
  have hvac : ∀ c ∈ [tFwdA w y x], CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) u c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact cProof_cVacQuant u _ (pmA_tFwd w y x) (uvA_tFwd (Ne.symm hwu) huy hux)
  exact cProofLP_gen_vac u hvac hbody

/-- Existence of an internally equal witness: `∃ x, cEqMuA u y x` as `¬∀ x, ¬cEqMuA u y x`. -/
theorem tA_b7 (w y x u : PAM M) (hyx : y ≠ x) (huy : u ≠ y) (hux : u ≠ x)
    (hwy : w ≠ y) (hwx : w ≠ x) (hwu : w ≠ u) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) (cEqMuA u y x) (cFA (PAM M))))
      (cFA (PAM M))) :=
  cProof_cComp (cProof_cRM x _ _ (cProof_cNegCongr (tA_Fwd_to_EqM w y x u hyx huy hux hwy hwx hwu)))
    (tA_exFwd w y x hwy hwx)


/-! ### 4.12 Quantifier-free instantiation for single `cMtA`-holes and `cEqMuA` theory -/

/-- `∀w(w ∈ p → w ∈ q) → (u ∈ p → u ∈ q)` for `p, q ∉ {w, u}`. -/
theorem tA_qinst1 (w u p q : PAM M) (hpw : p ≠ w) (hpu : p ≠ u) (hqw : q ≠ w) (hqu : q ≠ u) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cMtA w p) (cMtA w q))) (cIA (PAM M)
      (cMtA u p) (cMtA u q))) := by
  by_cases hwu : w = u
  · subst hwu
    exact cProof_cT w _ (pmA_cI (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _))
  · refine tA_qf_elim w u (cMtA w p) (cMtA w q) (cMtA u p) (cMtA u q) (max (max w u) (max p q) + 1)
      (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)
      (fr4_1 w u p q) (fr4_2 w u p q) hwu ?_ (cUsesVarA_cMtA_false (Ne.symm hwu) (Ne.symm hqu))
      (cUsesVarA_cMtA_false (Ne.symm hwu) (Ne.symm hpu)) (cUsesVarA_cMtA_false hwu (Ne.symm hpw))
      (cUsesVarA_cMtA_false hwu (Ne.symm hqw)) (tA_A4f p w u hpw hpu) (tA_A4f q u w hqu hqw)
    intro v hv
    exact ⟨cUsesVarA_cMtA_false (ne_of_fresh (fr4_1 w u p q) hv) (ne_of_fresh (fr4_3 w u p q) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_1 w u p q) hv) (ne_of_fresh (fr4_4 w u p q) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_2 w u p q) hv) (ne_of_fresh (fr4_3 w u p q) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_2 w u p q) hv) (ne_of_fresh (fr4_4 w u p q) hv)⟩

/-- `∀w(p ∈ w → q ∈ w) → (p ∈ u → q ∈ u)` for `p, q ∉ {w, u}`. -/
theorem tA_qinst2 (w u p q : PAM M) (hpw : p ≠ w) (hpu : p ≠ u) (hqw : q ≠ w) (hqu : q ≠ u) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cMtA p w) (cMtA q w))) (cIA (PAM M)
      (cMtA p u) (cMtA q u))) := by
  by_cases hwu : w = u
  · subst hwu
    exact cProof_cT w _ (pmA_cI (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _))
  · refine tA_qf_elim w u (cMtA p w) (cMtA q w) (cMtA p u) (cMtA q u) (max (max w u) (max p q) + 1)
      (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _) (cPureMemA_cMtA _ _)
      (fr4_1 w u p q) (fr4_2 w u p q) hwu ?_ (cUsesVarA_cMtA_false (Ne.symm hqu) (Ne.symm hwu))
      (cUsesVarA_cMtA_false (Ne.symm hpu) (Ne.symm hwu)) (cUsesVarA_cMtA_false (Ne.symm hpw) hwu)
      (cUsesVarA_cMtA_false (Ne.symm hqw) hwu) (tA_A3f p w u hpw hpu) (tA_A3f q u w hqu hqw)
    intro v hv
    exact ⟨cUsesVarA_cMtA_false (ne_of_fresh (fr4_3 w u p q) hv) (ne_of_fresh (fr4_1 w u p q) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_4 w u p q) hv) (ne_of_fresh (fr4_1 w u p q) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_3 w u p q) hv) (ne_of_fresh (fr4_2 w u p q) hv),
      cUsesVarA_cMtA_false (ne_of_fresh (fr4_4 w u p q) hv) (ne_of_fresh (fr4_2 w u p q) hv)⟩

/-- Body of `cEqMuA`: `(u ∈ x ↔ u ∈ y) ∧ (x ∈ u ↔ y ∈ u)`. -/
noncomputable abbrev cEqBodyA (u x y : PAM M) :
    PAM M := cAndA (cIffA (cMtA u x) (cMtA u y)) (cIffA (cMtA x u) (cMtA y u))

private theorem eqbA_RF (u x y : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqBodyA u x y) (cIA (PAM M) (cMtA u x) (cMtA u y))) :=
  cProof_cComp (cProof_cAnd_elimL _ _) (cProof_cAnd_elimL _ _)
private theorem eqbA_RB (u x y : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqBodyA u x y) (cIA (PAM M) (cMtA u y) (cMtA u x))) :=
  cProof_cComp (cProof_cAnd_elimL _ _) (cProof_cAnd_elimR _ _)
private theorem eqbA_LF (u x y : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqBodyA u x y) (cIA (PAM M) (cMtA x u) (cMtA y u))) :=
  cProof_cComp (cProof_cAnd_elimR _ _) (cProof_cAnd_elimL _ _)
private theorem eqbA_LB (u x y : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqBodyA u x y) (cIA (PAM M) (cMtA y u) (cMtA x u))) :=
  cProof_cComp (cProof_cAnd_elimR _ _) (cProof_cAnd_elimR _ _)

/-- Build `cEqBodyA` from its four implications (in any context). -/
theorem eqbA_intro {L : List (PAM M)} {u x y : PAM M}
    (h1 : CProofLP L (cIA (PAM M) (cMtA u x) (cMtA u y))) (h2 : CProofLP L (cIA (PAM M) (cMtA u y)
      (cMtA u x)))
    (h3 : CProofLP L (cIA (PAM M) (cMtA x u) (cMtA y u))) (h4 : CProofLP L (cIA (PAM M) (cMtA y u)
      (cMtA x u))) :
    CProofLP L (cEqBodyA u x y) :=
  cProof_cAnd_intro (cProof_cAnd_intro h1 h2) (cProof_cAnd_intro h3 h4)

private theorem cProofLP_comp {L : List (PAM M)} {a b c : PAM M}
    (h1 : CProofLP L (cIA (PAM M) a b)) (h2 : CProofLP L (cIA (PAM M) b c)) :
      CProofLP L (cIA (PAM M) a c) :=
  cProofLP_imp_intro (cProofLP_mp (cProofLP_tail h2) (cProofLP_mp (cProofLP_tail h1)
    (cProofLP_head _ _)))

theorem tA_eqm_refl (u x : PAM M) : CProofA (PAM M) (cEqMuA u x x) :=
  cProof_gen u (@eqbA_intro M _ _ [] u x x (cProof_cId _) (cProof_cId _) (cProof_cId _)
    (cProof_cId _))

theorem tA_eqm_symm (u x y : PAM M) : CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cEqMuA u y x)) :=
  by
  refine cProof_cRM u _ _ ?_
  have hb := cProofLP_head (cEqBodyA u x y) []
  exact cProofLP_imp_intro (eqbA_intro (cProofLP_mp (cProofLP_of_proof (eqbA_RB u x y)) hb)
    (cProofLP_mp (cProofLP_of_proof (eqbA_RF u x y)) hb)
    (cProofLP_mp (cProofLP_of_proof (eqbA_LB u x y)) hb)
    (cProofLP_mp (cProofLP_of_proof (eqbA_LF u x y)) hb))

theorem tA_eqm_trans (u x y z : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cEqMuA u y z) (cEqMuA u x z))) := by
  have hbody :
    CProofA (PAM M) (cIA (PAM M) (cEqBodyA u x y) (cIA (PAM M) (cEqBodyA u y z)
    (cEqBodyA u x z))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    have hxy := cProofLP_mem (L := [cEqBodyA u y z,
      cEqBodyA u x y]) (List.Mem.tail _ (List.Mem.head _))
    have hyz := cProofLP_head (cEqBodyA u y z) [cEqBodyA u x y]
    exact eqbA_intro
      (cProofLP_comp (cProofLP_mp (cProofLP_of_proof (eqbA_RF u x y)) hxy)
        (cProofLP_mp (cProofLP_of_proof (eqbA_RF u y z)) hyz))
      (cProofLP_comp (cProofLP_mp (cProofLP_of_proof (eqbA_RB u y z)) hyz)
        (cProofLP_mp (cProofLP_of_proof (eqbA_RB u x y)) hxy))
      (cProofLP_comp (cProofLP_mp (cProofLP_of_proof (eqbA_LF u x y)) hxy)
        (cProofLP_mp (cProofLP_of_proof (eqbA_LF u y z)) hyz))
      (cProofLP_comp (cProofLP_mp (cProofLP_of_proof (eqbA_LB u y z)) hyz)
        (cProofLP_mp (cProofLP_of_proof (eqbA_LB u x y)) hxy))
  have h1 := cProof_cRM u _ _ hbody
  refine @cProofLP_imp_intro M _ _ [] _ _ ?_
  exact cProofLP_mp (cProofLP_of_proof (cProof_mp (cProof_cSwap (cQA (PAM M) u (cEqBodyA u y z))
    (cQA (PAM M) u (cIA (PAM M) (cEqBodyA u y z) (cEqBodyA u x z))) (cQA (PAM M) u
      (cEqBodyA u x z)))
    (cProof_cAxA1 (cEqBodyA u y z) u (cEqBodyA u x z))))
    (cProofLP_mp (cProofLP_of_proof h1) (cProofLP_head _ _))

private theorem eqmA_to_q (u x y : PAM M) {X : PAM M} (h : CProofA (PAM M) (cIA (PAM M)
    (cEqBodyA u x y) X)) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cQA (PAM M) u X)) := cProof_cRM u _ _ h

/-- `x ≡ y → (z ∈ x → z ∈ y)` for `z, u ∉ {x, y}`. -/
theorem tA_eqm_RF (u x y z : PAM M) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMtA z x) (cMtA z y))) :=
  cProof_cComp (eqmA_to_q u x y (eqbA_RF u x y)) (tA_qinst1 u z x y (Ne.symm hux) (Ne.symm hzx)
    (Ne.symm huy) (Ne.symm hzy))

/-- `x ≡ y → (z ∈ y → z ∈ x)` for `z, u ∉ {x, y}`. -/
theorem tA_eqm_RB (u x y z : PAM M) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMtA z y) (cMtA z x))) :=
  cProof_cComp (eqmA_to_q u x y (eqbA_RB u x y)) (tA_qinst1 u z y x (Ne.symm huy) (Ne.symm hzy)
    (Ne.symm hux) (Ne.symm hzx))

/-- `x ≡ y → (x ∈ z → y ∈ z)` for `z, u ∉ {x, y}`. -/
theorem tA_eqm_LF (u x y z : PAM M) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMtA x z) (cMtA y z))) :=
  cProof_cComp (eqmA_to_q u x y (eqbA_LF u x y)) (tA_qinst2 u z x y (Ne.symm hux) (Ne.symm hzx)
    (Ne.symm huy) (Ne.symm hzy))

/-- `x ≡ y → (y ∈ z → x ∈ z)` for `z, u ∉ {x, y}`. -/
theorem tA_eqm_LB (u x y z : PAM M) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMtA y z) (cMtA x z))) :=
  cProof_cComp (eqmA_to_q u x y (eqbA_LB u x y)) (tA_qinst2 u z y x (Ne.symm huy) (Ne.symm hzy)
    (Ne.symm hux) (Ne.symm hzx))

theorem cUsesVarA_cEqMuA_false {v u x y : PAM M} (hu : v ≠ u) (hx : v ≠ x) (hy : v ≠ y) :
    cUsesVarA v (cEqMuA u x y) = 0 :=
  uvA_cQ hu (uvA_cAnd (uvA_cIff (cUsesVarA_cMtA_false hu hx) (cUsesVarA_cMtA_false hu hy))
    (uvA_cIff (cUsesVarA_cMtA_false hx hu) (cUsesVarA_cMtA_false hy hu)))

/-- Alpha-renaming of the bound variable of `cEqMuA`. -/
theorem tA_eqm_rename (u u2 x y : PAM M) (hux : u ≠ x) (huy : u ≠ y) (hu2x : u2 ≠ x) (hu2y : u2 ≠
    y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cEqMuA u2 x y)) := by
  by_cases hu : u2 = u
  · subst hu; exact cProof_cId _
  · have hb : CProofLP [cEqMuA u x y] (cEqBodyA u2 x y) := by
      have he := cProofLP_head (cEqMuA u x y) []
      exact eqbA_intro (cProofLP_mp (cProofLP_of_proof (tA_eqm_RF u x y u2 hux huy hu2x hu2y)) he)
        (cProofLP_mp (cProofLP_of_proof (tA_eqm_RB u x y u2 hux huy hu2x hu2y)) he)
        (cProofLP_mp (cProofLP_of_proof (tA_eqm_LF u x y u2 hux huy hu2x hu2y)) he)
        (cProofLP_mp (cProofLP_of_proof (tA_eqm_LB u x y u2 hux huy hu2x hu2y)) he)
    have hvac : ∀ c ∈ [cEqMuA u x y], CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) u2 c)) := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact cProof_cVacQuant u2 _ (cPureMemA_cEqMuA u x y) (cUsesVarA_cEqMuA_false hu hu2x hu2y)
    exact cProofLP_imp_intro (cProofLP_gen_vac u2 hvac hb)

/-! ### 4.13 Universal instantiation through `cEqMuA`-existence -/

/-- `∀x.Px → Py` from a Leibniz transport `y ≡ x → (Px → Py)` (with `¬Py` vacuous in `x`). -/
theorem tA_ui_eq (x y u w Px Py : PAM M) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwu : w ≠ u)
    (hvPy : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) Py (cFA (PAM M))) (cQA (PAM M) x
      (cIA (PAM M) Py (cFA (PAM M))))))
    (leib : CProofA (PAM M) (cIA (PAM M) (cEqMuA u y x) (cIA (PAM M) Px Py))) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x Px) Py) := by
  have hc :
    CProofA (PAM M) (cIA (PAM M) Px (cIA (PAM M) (cIA (PAM M) Py (cFA (PAM M))) (cIA (PAM M)
    (cEqMuA u y x) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_mp (cProofLP_of_proof leib) (cProofLP_head _ _))
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hq := cProof_cRM x _ _ hc
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne Py))
    (cProofLP_imp_intro ?_))
  -- context [¬Py, Q_x Px]
  have h1 : CProofLP [cIA (PAM M) Py (cFA (PAM M)),
    cQA (PAM M) x Px] (cQA (PAM M) x (cIA (PAM M) (cIA (PAM M) Py (cFA (PAM M)))
    (cIA (PAM M) (cEqMuA u y x) (cFA (PAM M))))) :=
    cProofLP_mp (cProofLP_of_proof hq) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have h2 : CProofLP [cIA (PAM M) Py (cFA (PAM M)),
    cQA (PAM M) x Px] (cQA (PAM M) x (cIA (PAM M) Py (cFA (PAM M)))) :=
    cProofLP_mp (cProofLP_of_proof hvPy) (cProofLP_head _ _)
  have h3 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof
    (cProof_cAxA1 (cIA (PAM M) Py (cFA (PAM M))) x (cIA (PAM M) (cEqMuA u y x) (cFA (PAM M))))) h2)
      h1
  exact cProofLP_mp (cProofLP_of_proof (tA_b7 w y x u (Ne.symm hxy) huy hux hwy hwx hwu)) h3


/-! ### 4.14 Diagonal-safe membership `cMemWA w u a b := ∃w(w ≡_u a ∧ w ∈ b)` -/

/-- `cMemWA w u a b := ¬∀w(cEqMuA u w a → M'(b, w))`. -/
noncomputable def cMemWA (w u a b : PAM M) :
    PAM M :=
    cIA (PAM M) (cQA (PAM M) w (cIA (PAM M) (cEqMuA u w a) (cMA (PAM M) b w))) (cFA (PAM M))

theorem paFun_cMemWA {k : ℕ} {fw fu fa fb : (Fin k → PAM M) → PAM M}
    (hw : PAFunN k fw) (hu : PAFunN k fu) (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cMemWA (fw xs) (fu xs) (fa xs) (fb xs)) :=
  paFun_cIA (paFun_cQA hw (paFun_cIA (paFun_cEqMuA hu hw ha) (paFun_cMA hb hw))) (paFun_cFA k)

theorem cPureMemA_cMemWA (w u a b : PAM M) : cPureMemA (cMemWA w u a b) = 1 :=
  pmA_cI (pmA_cQ _ (pmA_cI (cPureMemA_cEqMuA _ _ _) (pmA_cM _ _))) pmA_cF

theorem cUsesVarA_cMemWA_false {v w u a b : PAM M} (hw : v ≠ w) (hu : v ≠ u) (ha : v ≠ a) (hb : v ≠
    b) :
    cUsesVarA v (cMemWA w u a b) = 0 :=
  uvA_cI (uvA_cQ hw (uvA_cI (cUsesVarA_cEqMuA_false hu hw ha) (uvA_cM hb hw))) (uvA_cF v)

/-- Basic renaming of `cMemWA` for pairwise distinct `w, u, w', u'` outside `{a, b}`. -/
private theorem tA_memW_rename_basic (w u w' u' a b : PAM M)
    (hwu : w ≠ u) (hww' : w ≠ w') (hwu' : w ≠ u') (_huw' : u ≠ w') (_huu' : u ≠ u') (hw'u' : w' ≠
      u')
    (hwa : w ≠ a) (hwb : w ≠ b) (hua : u ≠ a) (_hub : u ≠ b)
    (hw'a : w' ≠ a) (hw'b : w' ≠ b) (hu'a : u' ≠ a) (_hu'b : u' ≠ b) :
    CProofA (PAM M) (cIA (PAM M) (cMemWA w u a b) (cMemWA w' u' a b)) := by
  let S := max (max (max w u) (max w' u')) (max a b) + 1
  let u0 := S
  let w0 := S + 1
  have hSw : w < S := fr6_1 w u w' u' a b
  have hSu : u < S := fr6_2 w u w' u' a b
  have hSw' : w' < S := fr6_3 w u w' u' a b
  have hSu' : u' < S := fr6_4 w u w' u' a b
  have hSa : a < S := fr6_5 w u w' u' a b
  have hSb : b < S := fr6_6 w u w' u' a b
  have hS1 : S < w0 := lt_succ_self_pam S
  -- leib: w ≡ w' → (B(w',u') → B(w,u'))
  have hren : CProofA (PAM M) (cIA (PAM M) (cEqMuA u0 w w') (cEqMuA u' w w')) :=
    tA_eqm_rename u0 u' w w' (ne_of_gt hSw) (ne_of_gt hSw') (Ne.symm hwu') (Ne.symm hw'u')
  have heq :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u0 w w') (cIA (PAM M) (cEqMuA u' w a) (cEqMuA u' w' a))) :=
    by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    have h1 : CProofLP [cEqMuA u' w a, cEqMuA u0 w w'] (cEqMuA u' w' w) :=
      cProofLP_mp (cProofLP_of_proof (tA_eqm_symm u' w w'))
        (cProofLP_mp (cProofLP_of_proof hren) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans u' w' w a)) h1)
      (cProofLP_head _ _)
  have hm :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u0 w w') (cIA (PAM M) (cMA (PAM M) b w')
    (cMA (PAM M) b w))) :=
    cProof_cComp (tA_eqm_LF u0 w w' b (ne_of_gt hSw) (ne_of_gt hSw') (Ne.symm hwb) (Ne.symm hw'b))
      (cProof_cContraN (cMA (PAM M) b w) (cMA (PAM M) b w'))
  have hleib :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u0 w w') (cIA (PAM M) (cIA (PAM M) (cEqMuA u' w' a)
    (cMA (PAM M) b w')) (cIA (PAM M) (cEqMuA u' w a) (cMA (PAM M) b w)))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    have he := cProofLP_mem (L := [cEqMuA u' w a, cIA (PAM M) (cEqMuA u' w' a) (cMA (PAM M) b w'),
      cEqMuA u0 w w'])
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h1 := cProofLP_mp (cProofLP_mp (cProofLP_of_proof heq) he) (cProofLP_head _ _)
    have h2 := cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) h1
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hm) he) h2
  have hvPy :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEqMuA u' w a) (cMA (PAM M) b w))
    (cFA (PAM M))) (cQA (PAM M) w' (cIA (PAM M) (cIA (PAM M) (cEqMuA u' w a) (cMA (PAM M) b w))
    (cFA (PAM M))))) :=
    cProof_cVacQuant_neg w' _ (pmA_cI (cPureMemA_cEqMuA _ _ _) (pmA_cM _ _))
      (uvA_cI (cUsesVarA_cEqMuA_false hw'u' (Ne.symm hww') hw'a) (uvA_cM hw'b (Ne.symm hww')))
  have hui :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w' (cIA (PAM M) (cEqMuA u' w' a) (cMA (PAM M) b w')))
    (cIA (PAM M) (cEqMuA u' w a) (cMA (PAM M) b w))) :=
    tA_ui_eq w' w u0 w0 _ _ (Ne.symm hww') (ne_of_gt hSw') (ne_of_gt hSw) (ne_of_gt
      (lt_trans hSw' hS1))
      (ne_of_gt (lt_trans hSw hS1)) (ne_of_gt hS1) hvPy hleib
  have hbu :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEqMuA u' w a) (cMA (PAM M) b w))
    (cIA (PAM M) (cEqMuA u w a) (cMA (PAM M) b w))) :=
    cProof_cImpCongr (tA_eqm_rename u u' w a (Ne.symm hwu) hua (Ne.symm hwu') hu'a) (cProof_cId _)
  have hstep :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w' (cIA (PAM M) (cEqMuA u' w' a) (cMA (PAM M) b w')))
    (cIA (PAM M) (cEqMuA u w a) (cMA (PAM M) b w))) :=
    cProof_cComp hui hbu
  have hvac : ∀ c ∈ [cQA (PAM M) w' (cIA (PAM M) (cEqMuA u' w' a) (cMA (PAM M) b w'))],
    CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact cProof_cVacQuant w _ (pmA_cQ _ (pmA_cI (cPureMemA_cEqMuA _ _ _) (pmA_cM _ _)))
      (uvA_cQ hww' (uvA_cI (cUsesVarA_cEqMuA_false hwu' hww' hwa) (uvA_cM hwb hww')))
  have hgen :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) w' (cIA (PAM M) (cEqMuA u' w' a) (cMA (PAM M) b w')))
    (cQA (PAM M) w (cIA (PAM M) (cEqMuA u w a) (cMA (PAM M) b w)))) :=
    cProofLP_imp_intro (cProofLP_gen_vac w hvac (cProofLP_imp_elim (L := []) hstep))
  exact cProof_cNegCongr hgen

/-- General renaming of `cMemWA` (bound pair `(w,u)` to `(w',u')`, all outside `{a, b}`). -/
theorem tA_memW_rename (w u w' u' a b : PAM M) (hwu : w ≠ u) (hw'u' : w' ≠ u')
    (hwa : w ≠ a) (hwb : w ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hw'a : w' ≠ a) (hw'b : w' ≠ b) (hu'a : u' ≠ a) (hu'b : u' ≠ b) :
    CProofA (PAM M) (cIA (PAM M) (cMemWA w u a b) (cMemWA w' u' a b)) := by
  let S := max (max (max w u) (max w' u')) (max a b) + 1
  have hSw : w < S := fr6_1 w u w' u' a b
  have hSu : u < S := fr6_2 w u w' u' a b
  have hSw' : w' < S := fr6_3 w u w' u' a b
  have hSu' : u' < S := fr6_4 w u w' u' a b
  have hSa : a < S := fr6_5 w u w' u' a b
  have hSb : b < S := fr6_6 w u w' u' a b
  have hS1 : S < S + 1 := lt_succ_self_pam S
  have h1 := tA_memW_rename_basic w u S (S + 1) a b hwu (ne_of_lt hSw) (ne_of_lt (lt_trans hSw hS1))
    (ne_of_lt hSu) (ne_of_lt (lt_trans hSu hS1)) (ne_of_lt hS1)
    hwa hwb hua hub (ne_of_gt hSa) (ne_of_gt hSb) (ne_of_gt (lt_trans hSa hS1)) (ne_of_gt
      (lt_trans hSb hS1))
  have h2 := tA_memW_rename_basic S (S + 1) w' u' a b (ne_of_lt hS1) (ne_of_gt hSw') (ne_of_gt hSu')
    (ne_of_gt (lt_trans hSw' hS1)) (ne_of_gt (lt_trans hSu' hS1)) hw'u'
    (ne_of_gt hSa) (ne_of_gt hSb) (ne_of_gt (lt_trans hSa hS1))
      (ne_of_gt (lt_trans hSb hS1)) hw'a hw'b hu'a hu'b
  exact cProof_cComp h1 h2

/-- `x ≡ y → (mem(x, t) → mem(y, t))` (any `t`). -/
theorem tA_memW_cong_s (w u x y t : PAM M) (hwu : w ≠ u) (hwx : w ≠ x) (hwy : w ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMemWA w u x t) (cMemWA w u y t))) :=
      by
  have hb :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cIA (PAM M) (cEqMuA u w y)
    (cMA (PAM M) t w)) (cIA (PAM M) (cEqMuA u w x) (cMA (PAM M) t w)))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_trans u w x y)) (cProofLP_head _ _))
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hvac : ∀ c ∈ [cEqMuA u x y], CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact cProof_cVacQuant w _ (cPureMemA_cEqMuA u x y) (cUsesVarA_cEqMuA_false hwu hwx hwy)
  have hq :
    CProofLP [cEqMuA u x y] (cQA (PAM M) w (cIA (PAM M) (cIA (PAM M) (cEqMuA u w y)
    (cMA (PAM M) t w)) (cIA (PAM M) (cEqMuA u w x) (cMA (PAM M) t w)))) :=
    cProofLP_gen_vac w hvac (cProofLP_imp_elim (L := []) hb)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
  have hqx : CProofLP [cQA (PAM M) w (cIA (PAM M) (cEqMuA u w y) (cMA (PAM M) t w)), cMemWA w u x t,
    cEqMuA u x y]
      (cQA (PAM M) w (cIA (PAM M) (cEqMuA u w x) (cMA (PAM M) t w))) :=
    cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 (cIA (PAM M) (cEqMuA u w y)
      (cMA (PAM M) t w)) w
      (cIA (PAM M) (cEqMuA u w x) (cMA (PAM M) t w)))) (cProofLP_head _ _)) (cProofLP_tail
        (cProofLP_tail hq))
  exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) hqx

/-- `x ≡ y → (mem(s, x) → mem(s, y))` (any `s`). -/
theorem tA_memW_cong_t (w u x y s : PAM M) (hwu : w ≠ u) (hwx : w ≠ x) (hwy : w ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMemWA w u s x) (cMemWA w u s y))) :=
      by
  have hm :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cMA (PAM M) y w)
    (cMA (PAM M) x w))) :=
    cProof_cComp (tA_eqm_RF u x y w hux huy hwx hwy) (cProof_cContraN (cMA (PAM M) x w)
      (cMA (PAM M) y w))
  have hb :
    CProofA (PAM M) (cIA (PAM M) (cEqMuA u x y) (cIA (PAM M) (cIA (PAM M) (cEqMuA u w s)
    (cMA (PAM M) y w)) (cIA (PAM M) (cEqMuA u w s) (cMA (PAM M) x w)))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hm)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) (cProofLP_head _ _))
  have hvac : ∀ c ∈ [cEqMuA u x y], CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact cProof_cVacQuant w _ (cPureMemA_cEqMuA u x y) (cUsesVarA_cEqMuA_false hwu hwx hwy)
  have hq :
    CProofLP [cEqMuA u x y] (cQA (PAM M) w (cIA (PAM M) (cIA (PAM M) (cEqMuA u w s)
    (cMA (PAM M) y w)) (cIA (PAM M) (cEqMuA u w s) (cMA (PAM M) x w)))) :=
    cProofLP_gen_vac w hvac (cProofLP_imp_elim (L := []) hb)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
  have hqx : CProofLP [cQA (PAM M) w (cIA (PAM M) (cEqMuA u w s) (cMA (PAM M) y w)), cMemWA w u s x,
    cEqMuA u x y]
      (cQA (PAM M) w (cIA (PAM M) (cEqMuA u w s) (cMA (PAM M) x w))) :=
    cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 (cIA (PAM M) (cEqMuA u w s)
      (cMA (PAM M) y w)) w
      (cIA (PAM M) (cEqMuA u w s) (cMA (PAM M) x w)))) (cProofLP_head _ _)) (cProofLP_tail
        (cProofLP_tail hq))
  exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) hqx

/-- `mem(d, c) → d ∈ c` (plain atom `cMtA d c = ¬M'(c, d)`) for `d ≠ c`. -/
theorem tA_memW_to_mt (w u d c : PAM M) (hdc : d ≠ c) (hwu : w ≠ u) (hwd : w ≠ d) (hwc : w ≠ c)
    (hud : u ≠ d) (_huc : u ≠ c) :
    CProofA (PAM M) (cIA (PAM M) (cMemWA w u d c) (cMtA d c)) := by
  -- M'(c,d) → ∀w(w ≡ d → M'(c,w))
  have hb :
    CProofA (PAM M) (cIA (PAM M) (cMA (PAM M) c d) (cIA (PAM M) (cEqMuA u w d)
    (cMA (PAM M) c w))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
    exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cContraN (cMA (PAM M) c w)
      (cMA (PAM M) c d)))
      (cProofLP_mp (cProofLP_of_proof (tA_eqm_LF u w d c (Ne.symm hwu) hud (Ne.symm hwc)
        (Ne.symm hdc)))
        (cProofLP_head _ _))) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have hvac : ∀ e ∈ [cMA (PAM M) c d], CProofA (PAM M) (cIA (PAM M) e (cQA (PAM M) w e)) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact cProof_cVacQuant w _ (pmA_cM c d) (uvA_cM hwc hwd)
  have hq :
    CProofA (PAM M) (cIA (PAM M) (cMA (PAM M) c d) (cQA (PAM M) w (cIA (PAM M) (cEqMuA u w d)
    (cMA (PAM M) c w)))) :=
    cProofLP_imp_intro (cProofLP_gen_vac w hvac (cProofLP_imp_elim (L := []) hb))
  -- contrapose: ¬Q_w(...) → ¬M'(c,d)
  exact cProof_cNegCongr hq

/-- `d ∈ c → mem(d, c)` for `d ≠ c` (uses `cEqMuA`-existence). -/
theorem tA_mt_to_memW (w u d c : PAM M) (hdc : d ≠ c) (hwu : w ≠ u) (hwd : w ≠ d) (hwc : w ≠ c)
    (hud : u ≠ d) (_huc : u ≠ c) :
    CProofA (PAM M) (cIA (PAM M) (cMtA d c) (cMemWA w u d c)) := by
  let w0 := max (max w u) (max d c) + 1
  -- (w ≡ d → M'(c,w)) → (¬M'(c,d) → ¬(d ≡ w))
  have hb :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cEqMuA u w d) (cMA (PAM M) c w)) (cIA (PAM M)
    (cMtA d c) (cIA (PAM M) (cEqMuA u d w) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    -- context [d ≡ w, ¬M'(c,d), (w ≡ d → M'(c,w))]
    have hwd' : CProofLP [cEqMuA u d w, cMtA d c,
      cIA (PAM M) (cEqMuA u w d) (cMA (PAM M) c w)] (cEqMuA u w d) :=
      cProofLP_mp (cProofLP_of_proof (tA_eqm_symm u d w)) (cProofLP_head _ _)
    have hmw :=
      cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hwd'
    have hnmw : CProofLP [cEqMuA u d w, cMtA d c,
      cIA (PAM M) (cEqMuA u w d) (cMA (PAM M) c w)] (cMtA w c) :=
      cProofLP_mp (cProofLP_mp (cProofLP_of_proof (tA_eqm_LF u d w c hud (Ne.symm hwu) (Ne.symm hdc)
        (Ne.symm hwc))) (cProofLP_head _ _)) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    exact cProofLP_mp hnmw hmw
  have hvn : CProofA (PAM M) (cIA (PAM M) (cMtA d c) (cQA (PAM M) w (cMtA d c))) :=
    cProof_cVacQuant w _ (cPureMemA_cMtA d c) (cUsesVarA_cMtA_false hwd hwc)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro ?_)
  -- context [Q_w(w ≡ d → M'(c,w)), d ∈ c]
  have h1 : CProofLP [cQA (PAM M) w (cIA (PAM M) (cEqMuA u w d) (cMA (PAM M) c w)),
    cMtA d c] (cQA (PAM M) w (cIA (PAM M) (cMtA d c) (cIA (PAM M) (cEqMuA u d w) (cFA (PAM M))))) :=
    cProofLP_mp (cProofLP_of_proof (cProof_cRM w _ _ hb)) (cProofLP_head _ _)
  have h2 : CProofLP [cQA (PAM M) w (cIA (PAM M) (cEqMuA u w d) (cMA (PAM M) c w)),
    cMtA d c] (cQA (PAM M) w (cMtA d c)) :=
    cProofLP_mp (cProofLP_of_proof hvn) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have h3 :=
    cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 (cMtA d c) w (cIA (PAM M)
    (cEqMuA u d w) (cFA (PAM M))))) h2) h1
  exact cProofLP_mp (cProofLP_of_proof (tA_b7 w0 d w u (Ne.symm hwd) hud (Ne.symm hwu)
    (ne_of_gt (fr4_3 w u d c)) (ne_of_gt (fr4_1 w u d c)) (ne_of_gt (fr4_2 w u d c)))) h3

end Templates

end ConjectureMachines.Semantics.PA.Zf173
