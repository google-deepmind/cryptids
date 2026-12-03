/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalZFInterp
public import Cryptids.Semantics.PA.Zf173.InternalCGB2Hilbert
public import Cryptids.Semantics.PA.Zf173.BridgeND
public import Cryptids.Semantics.Zf173.ZFToCGB2Final

/-!
# Internal Compiler `MZFInconsistent M → CInconsistentA (PAM M)` (`InternalZFToCGB2`)

Proves the `ZF → C_NEQ + G_B2` direction inside every `PAModel M`:
1. Defines `CGB2AxNoPredA`, verifies renaming invariance via `ndProvA_gb2_hull`, and lifts
   `ND CGB2Ax` proofs (`ZFToCGB2Ax`, concrete `BisimKit` patterns, `0 ∈_Q 0 → ⊥`).
2. Proves renaming invariance of `foBisimA` and `foMemQA`, instantiating all 5 `BisimKit`
   conditions for `mzfProvable_interp_to_ndProvA` at arbitrary `x, y, z : PAM M`.
3. Lifts `ZFToCGB2Rep.nd_rep_core` at `N = 4` via `NDP AxPRaw`, predicate instantiation
   (`ndp_to_ndProvA_instPred`), renaming, `allI`/`allE`, `exAlpha`, and `ndProvA_freshAlpha`,
   proving `nd_repA` for arbitrary predicate-free `φ : PAM M`.
4. Concludes `mzfInconsistent_to_ndProvA_cgb2` and `mzfInconsistent_to_cInconsistentA`.
-/

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Semantics.Zf173
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173.HullP
open ZfcIndependentTm.Sigma1

/-! ## 1. Predicate-Free `CGB2AxNoPredA`, `ndProvA_gb2_hull`, and `(R)` Invariance -/

section CGB2Bridge

variable {M : Type} [PAStructure M] [PAModel M]

private theorem zero_ne_one_pam : (0 : PAM M) ≠ 1 := one_ne_zero_pam.symm

private theorem bEqA_ne_zero_iff_pam (a b : PAM M) : bEqA a b ≠ 0 ↔ a = b := by
  unfold bEqA
  split_ifs with h <;> simp [h, one_ne_zero_pam]

private theorem usesVarA_neg (v φ : PAM M) : usesVarA v (fNegA φ) = usesVarA v φ := by
  simp only [fNegA, usesVarA_imp, usesVarA_bot]
  rcases usesVarA_bit v φ with h | h <;> simp [h, bOrA, one_ne_zero_pam]

private theorem usesVarA_or (v φ ψ : PAM M) :
    usesVarA v (fOrA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  simp [fOrA, usesVarA_imp, usesVarA_neg]

private theorem usesVarA_and (v φ ψ : PAM M) :
    usesVarA v (fAndA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  simp [fAndA, usesVarA_neg, usesVarA_imp]

private theorem usesVarA_iff (v φ ψ : PAM M) :
    usesVarA v (fIffA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  simp only [fIffA, usesVarA_and, usesVarA_imp]
  rcases usesVarA_bit v φ with h | h <;> rcases usesVarA_bit v ψ with k | k <;>
    simp [h, k, bOrA, one_ne_zero_pam]

private theorem usesVarA_ex (v x φ : PAM M) :
    usesVarA v (fExA x φ) = bOrA (bEqA v x) (usesVarA v φ) := by
  simp [fExA, usesVarA_neg, usesVarA_all]

private theorem hasBoundA_neg (v φ : PAM M) : hasBoundA v (fNegA φ) = hasBoundA v φ := by
  simp only [fNegA, hasBoundA_imp, hasBoundA_bot]
  rcases hasBoundA_bit v φ with h | h <;> simp [h, bOrA, one_ne_zero_pam]

private theorem hasBoundA_or (v φ ψ : PAM M) :
    hasBoundA v (fOrA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  simp [fOrA, hasBoundA_imp, hasBoundA_neg]

private theorem hasBoundA_and (v φ ψ : PAM M) :
    hasBoundA v (fAndA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  simp [fAndA, hasBoundA_neg, hasBoundA_imp]

private theorem hasBoundA_iff (v φ ψ : PAM M) :
    hasBoundA v (fIffA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  simp only [fIffA, hasBoundA_and, hasBoundA_imp]
  rcases hasBoundA_bit v φ with h | h <;> rcases hasBoundA_bit v ψ with k | k <;>
    simp [h, k, bOrA, one_ne_zero_pam]

private theorem hasBoundA_ex (v x φ : PAM M) :
    hasBoundA v (fExA x φ) = bOrA (bEqA v x) (hasBoundA v φ) := by
  simp [fExA, hasBoundA_neg, hasBoundA_all]

private theorem substA_neg (u v φ : PAM M) : substA u v (fNegA φ) = fNegA (substA u v φ) := by
  simp [fNegA, substA_imp]

private theorem substA_or (u v φ ψ : PAM M) :
    substA u v (fOrA φ ψ) = fOrA (substA u v φ) (substA u v ψ) := by
  simp [fOrA, substA_imp, substA_neg]

private theorem substA_and (u v φ ψ : PAM M) :
    substA u v (fAndA φ ψ) = fAndA (substA u v φ) (substA u v ψ) := by
  simp [fAndA, substA_neg, substA_imp]

private theorem substA_iff (u v φ ψ : PAM M) :
    substA u v (fIffA φ ψ) = fIffA (substA u v φ) (substA u v ψ) := by
  simp [fIffA, substA_and, substA_imp]

private theorem substA_ex (u v x φ : PAM M) :
    substA u v (fExA x φ) = fExA x (if x = u then φ else substA u v φ) := by
  simp only [fExA, substA_neg, substA_all]
  split_ifs <;> rfl

private theorem renameA_neg (r φ : PAM M) : renameA r (fNegA φ) = fNegA (renameA r φ) := by
  simp [fNegA, renameA_imp]

private theorem renameA_or (r φ ψ : PAM M) :
    renameA r (fOrA φ ψ) = fOrA (renameA r φ) (renameA r ψ) := by
  simp [fOrA, renameA_imp, renameA_neg]

private theorem renameA_and (r φ ψ : PAM M) :
    renameA r (fAndA φ ψ) = fAndA (renameA r φ) (renameA r ψ) := by
  simp [fAndA, renameA_neg, renameA_imp]

private theorem renameA_iff (r φ ψ : PAM M) :
    renameA r (fIffA φ ψ) = fIffA (renameA r φ) (renameA r ψ) := by
  simp [fIffA, renameA_and, renameA_imp]

private theorem renameA_ex (r x φ : PAM M) :
    renameA r (fExA x φ) = fExA (rEval r x) (renameA r φ) := by
  simp [fExA, renameA_neg, renameA_all]

private theorem freshVarA_neg (φ : PAM M) : freshVarA (fNegA φ) = freshVarA φ := by
  simp only [fNegA, freshVarA_imp, freshVarA_bot]
  exact max_eq_left (zero_le_pam _)

private theorem freshVarA_or (φ ψ : PAM M) :
    freshVarA (fOrA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  simp [fOrA, freshVarA_imp, freshVarA_neg]

private theorem freshVarA_and (φ ψ : PAM M) :
    freshVarA (fAndA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  simp [fAndA, freshVarA_neg, freshVarA_imp]

private theorem freshVarA_iff (φ ψ : PAM M) :
    freshVarA (fIffA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  simp [fIffA, freshVarA_and, freshVarA_imp, max_comm]

private theorem freshVarA_ex (x φ : PAM M) :
    freshVarA (fExA x φ) = max (x + 1) (freshVarA φ) := by
  simp [fExA, freshVarA_neg, freshVarA_all]

private theorem two_mul_tri (n : ℕ) : 2 * ConjectureMachines.Zf173.Logic.tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ConjectureMachines.Zf173.Logic.tri_succ,
      show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring]
    omega

private theorem cPair_eq_cantorPair (a b : ℕ) :
    ConjectureMachines.Zf173.Logic.cPair a b = cantorPair b a := by
  unfold ConjectureMachines.Zf173.Logic.cPair cantorPair
  have h : 2 * ConjectureMachines.Zf173.Logic.tri (a + b) = (a + b) * (a + b + 1) :=
    two_mul_tri (a + b)
  have hdiv : ((b + a) * (b + a + 1)) / 2 = ConjectureMachines.Zf173.Logic.tri (a + b) := by
    rw [show b + a = a + b by omega, ← h, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hdiv]
  omega

private theorem pairC_natCast (a b : ℕ) :
    pairC (PAM M) (a : PAM M) (b : PAM M) =
      ((ConjectureMachines.Zf173.Logic.cPair a b : ℕ) : PAM M) := by
  rw [pairC_pam_eq, mPair_natCast, cPair_eq_cantorPair]

private theorem cFA_natCast :
    cFA (PAM M) = ((ConjectureMachines.Zf173.Logic.cF : ℕ) : PAM M) := by
  simp [cFA, ofNatA_pam, ConjectureMachines.Zf173.Logic.cF]

private theorem cIA_natCast (a b : ℕ) :
    cIA (PAM M) (a : PAM M) (b : PAM M) = ((ConjectureMachines.Zf173.Logic.cI a b : ℕ) : PAM M) :=
      by
  simp [cIA, pairC_natCast, ofNatA_pam, ConjectureMachines.Zf173.Logic.cI]

private theorem cMA_natCast (a b : ℕ) :
    cMA (PAM M) (a : PAM M) (b : PAM M) = ((ConjectureMachines.Zf173.Logic.cM a b : ℕ) : PAM M) :=
      by
  simp [cMA, pairC_natCast, ofNatA_pam, ConjectureMachines.Zf173.Logic.cM]

private theorem cQA_natCast (x a : ℕ) :
    cQA (PAM M) (x : PAM M) (a : PAM M) = ((ConjectureMachines.Zf173.Logic.cQ x a : ℕ) : PAM M) :=
      by
  simp [cQA, pairC_natCast, ofNatA_pam, ConjectureMachines.Zf173.Logic.cQ]

private theorem max_natCast (a b : ℕ) :
    max (a : PAM M) (b : PAM M) = ((max a b : ℕ) : PAM M) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (natCast_le_iff.mpr h), max_eq_right h]
  · rw [max_eq_left (natCast_le_iff.mpr h), max_eq_left h]

theorem toCGB2A_foFormulaToA :
    ∀ φ : FOFormula, toCGB2A (foFormulaToA φ : PAM M) = (toCGB2 φ : PAM M)
  | .bot => by simp [foFormulaToA, toCGB2, cFA_natCast]
  | .eq x y => by
    simp only [foFormulaToA, toCGB2A_eq, toCGB2, cEqMA, cEqM, cEqMuA, cEqMu, cIffA, cIff, cAndA,
      cAnd,
      cMtA, cMt, max_natCast]
    rw [show ((max x y : ℕ) : PAM M) + 1 = ((max x y + 1 : ℕ) : PAM M) by push_cast; rfl]
    simp only [cMA_natCast, cIA_natCast, cQA_natCast, cFA_natCast]
  | .mem x y => by
    simp only [foFormulaToA, toCGB2A_mem, toCGB2, cMemA, cMem, cMemWA, cMemW, cEqMuA, cEqMu, cIffA,
      cIff,
      cAndA, cAnd, cMtA, cMt, max_natCast]
    rw [show ((max x y : ℕ) : PAM M) + 1 = ((max x y + 1 : ℕ) : PAM M) by push_cast; rfl,
      show ((max x y : ℕ) : PAM M) + 2 = ((max x y + 2 : ℕ) : PAM M) by push_cast; rfl]
    simp only [cMA_natCast, cIA_natCast, cQA_natCast, cFA_natCast]
  | .imp φ ψ => by
    simp [foFormulaToA, toCGB2, toCGB2A_foFormulaToA φ, toCGB2A_foFormulaToA ψ, cIA_natCast]
  | .all x φ => by
    simp [foFormulaToA, toCGB2, toCGB2A_foFormulaToA φ, cQA_natCast]

private theorem foHullBA_foFormulaToA (φ : FOFormula) (c d : ℕ) :
    foHullBA (foFormulaToA φ : PAM M) (c : PAM M) (d : PAM M) = foFormulaToA (foHullB φ c d) := by
  simp [foHullBA, foHullB, foFormulaToA, fNegA]

private theorem foHullPA_foFormulaToA (φ : FOFormula) (c d h : ℕ) :
    foHullPA (foFormulaToA φ : PAM M) (c : PAM M) (d : PAM M) (h : PAM M) =
      foFormulaToA (foHullP φ c d h) := by
  simp [foHullPA, foHullSA, foSubA, foHullBA, foHullP, foHullS, foSub, foHullB, foFormulaToA, fNegA]

theorem noPredA_foFormulaToA : ∀ φ : FOFormula, noPredA (foFormulaToA φ : PAM M) = 1
  | .bot => noPredA_bot
  | .eq _ _ => noPredA_eq _ _
  | .mem _ _ => noPredA_mem _ _
  | .imp φ ψ => by
    simp [foFormulaToA, noPredA_imp, noPredA_foFormulaToA φ, noPredA_foFormulaToA ψ,
      bAndA, one_ne_zero_pam]
  | .all _ φ => by simp [foFormulaToA, noPredA_all, noPredA_foFormulaToA φ]

/-- Predicate-free restriction of `CGB2AxA` (closed under `(R)` via `ndProvA_gb2_hull`). -/
def CGB2AxNoPredA (ψ : PAM M) : Prop :=
  (∃ φ d h : PAM M, noPredA φ = 1 ∧ toCGB2A φ ≠ d ∧ toCGB2A φ ≠ h ∧
    ψ = fExA (toCGB2A φ) (fAndA (foHullPA φ (toCGB2A φ) d h) (foHullBA φ (toCGB2A φ) d)))

theorem paDef_cgb2AxNoPredA : PADef1 (fun ψ : PAM M ↦ CGB2AxNoPredA ψ) := by
  have pψ := paFun_proj (M := M) (0 : Fin 4)
  have pφ := paFun_proj (M := M) (Fin.last 1).castSucc.castSucc
  have pd := paFun_proj (M := M) (Fin.last 2).castSucc
  have ph := paFun_proj (M := M) (Fin.last 3)
  have ha := paFun_toCGB2A pφ
  have hbdy : PADefN 4 (fun zs : Fin 4 → PAM M ↦
      noPredA (zs (Fin.last 1).castSucc.castSucc) = 1 ∧
      toCGB2A (zs (Fin.last 1).castSucc.castSucc) ≠ zs (Fin.last 2).castSucc ∧
      toCGB2A (zs (Fin.last 1).castSucc.castSucc) ≠ zs (Fin.last 3) ∧
      zs 0 = fExA (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
        (fAndA (foHullPA (zs (Fin.last 1).castSucc.castSucc)
          (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
                  (zs (Fin.last 2).castSucc) (zs (Fin.last 3)))
               (foHullBA (zs (Fin.last 1).castSucc.castSucc)
                 (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
                  (zs (Fin.last 2).castSucc)))) :=
    paDef_and (paDef_eq (paFun_noPredA pφ) (paFun_const 1))
      (paDef_and (paDef_not (paDef_eq ha pd)) (paDef_and (paDef_not (paDef_eq ha ph))
        (paDef_eq pψ (paFun_fExA ha (paFun_fAndA (paFun_foHullPA pφ ha pd ph)
          (paFun_foHullBA pφ ha pd))))))
  have h2 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
      ∃ φ d h : PAM M, noPredA φ = 1 ∧ toCGB2A φ ≠ d ∧ toCGB2A φ ≠ h ∧
        xs 0 = fExA (toCGB2A φ) (fAndA (foHullPA φ (toCGB2A φ) d h) (foHullBA φ (toCGB2A φ) d))) :=
          by
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl
  exact h2

theorem cgb2AxNoPredA_to_cgb2AxA {ψ : PAM M} (h : CGB2AxNoPredA ψ) : CGB2AxA ψ := by
  rcases h with ⟨φ, d, h, _, hd, hh, hp⟩
  exact ⟨φ, d, h, hd, hh, hp⟩

theorem cgb2Ax_to_cgb2AxNoPredA :
    ∀ ψ : FOFormula, CGB2Ax ψ → CGB2AxNoPredA (M := M) (foFormulaToA ψ)
  | _, .hullRaw φ d h had hah => by
    refine ⟨foFormulaToA φ, (d : PAM M), (h : PAM M), noPredA_foFormulaToA φ, ?_, ?_, ?_⟩
    · rw [toCGB2A_foFormulaToA]; exact fun e ↦ had (natCast_inj_pam.mp e)
    · rw [toCGB2A_foFormulaToA]; exact fun e ↦ hah (natCast_inj_pam.mp e)
    · simp only [foFormulaToA,
        fExA, fAndA, fNegA, toCGB2A_foFormulaToA, foHullPA_foFormulaToA, foHullBA_foFormulaToA]

theorem nd_cgb2_to_ndProvA {Γ₀ : List FOFormula} {φ₀ : FOFormula} (d : ND CGB2Ax Γ₀ φ₀) :
    NDProvA (CGB2AxNoPredA (M := M)) (ctxToA Γ₀) (foFormulaToA φ₀) :=
  nd_to_ndProvA cgb2Ax_to_cgb2AxNoPredA d

theorem noPredA_renameA {rArg φ : PAM M} (hp : noPredA φ = 1) :
    noPredA (renameA rArg φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ : PAM M, noPredA φ₀ = 1 →
      noPredA (renameA r₀ φ₀) = 1) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        noPredA (xs 0) = 1 → noPredA (renameA (xs 1) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_eq (paFun_noPredA (paFun_renameA (paFun_proj 1) (paFun_proj 0))) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun r₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ hpc ↦ ?_) φ rArg hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz]; exact noPredA_of_fTag_le_two (Or.inl hz)
  · rw [h, renameA_eq, noPredA_eq]
  · rw [h, renameA_mem, noPredA_mem]
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, renameA_imp, noPredA_imp, bAndA_eq_one_iff]
    exact
      ⟨by rw [ih _ hlt₁ r₀ ((noPredA_bit (fArg1A c)).resolve_left hpc.1)]; exact one_ne_zero_pam,
       by
         rw [ih _ hlt₂ r₀ ((noPredA_bit (fArg2A c)).resolve_left hpc.2)]
         exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, renameA_all, noPredA_all]
    exact ih _ hlt₂ r₀ hpc

theorem noPredA_freshAlphaA {B φ : PAM M} (hp : noPredA φ = 1) :
    noPredA (freshAlphaA B φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M, noPredA φ₀ = 1 →
      noPredA (freshAlphaA B₀ φ₀) = 1) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        noPredA (xs 0) = 1 → noPredA (freshAlphaA (xs 1) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_eq (paFun_noPredA (paFun_freshAlphaA (paFun_proj 1) (paFun_proj 0))) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ hpc ↦ ?_) φ B hp
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]; exact noPredA_of_fTag_le_two (Or.inl hz)
  · rw [h, freshAlphaA_eq, noPredA_eq]
  · rw [h, freshAlphaA_mem, noPredA_mem]
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, freshAlphaA_imp, noPredA_imp, bAndA_eq_one_iff]
    exact
      ⟨by rw [ih _ hlt₁ B₀ ((noPredA_bit (fArg1A c)).resolve_left hpc.1)]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ _ ((noPredA_bit (fArg2A c)).resolve_left hpc.2)]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, freshAlphaA_all, noPredA_all]
    exact noPredA_substA (ih _ hlt₂ B₀ hpc)

theorem lt_toCGB2A_of_usesVarA {v φ : PAM M} (hp : noPredA φ = 1) (hu : usesVarA v φ = 1) :
    v < toCGB2A φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, noPredA φ₀ = 1 →
      usesVarA v₀ φ₀ = 1 → v₀ < toCGB2A φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        noPredA (xs 0) = 1 → usesVarA (xs 1) (xs 0) = 1 → xs 1 < toCGB2A (xs 0)) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
          (paDef_lt (paFun_proj 1) (paFun_toCGB2A (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ hpc huc ↦ ?_) φ v hp hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [usesVarA_of_fTag_zero hz] at huc; exact absurd huc zero_ne_one_pam
  · rw [h, usesVarA_eq, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam, bEqA_ne_zero_iff_pam] at huc
    rw [h, toCGB2A_eq]
    rcases huc with rfl | rfl
    · exact lt_cEqMA_left _ _
    · exact lt_cEqMA_right _ _
  · rw [h, usesVarA_mem, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam, bEqA_ne_zero_iff_pam] at huc
    rw [h, toCGB2A_mem]
    rcases huc with rfl | rfl
    · exact lt_cMemA_left (fArg1A c) (fArg2A c)
    · exact lt_cMemA_right (fArg1A c) (fArg2A c)
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, usesVarA_imp, bOrA_eq_one_iff] at huc
    rw [h, toCGB2A_imp]
    have hp1 : noPredA (fArg1A c) = 1 := by
      exact (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 : noPredA (fArg2A c) = 1 := by
      exact (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rcases huc with hu1 | hu2
    · have hu1' : usesVarA v₀ (fArg1A c) = 1 := by
        exact (usesVarA_bit v₀ (fArg1A c)).resolve_left hu1
      exact lt_of_lt_of_le (ih _ hlt₁ v₀ hp1 hu1') (left_le_cIP _ _)
    · have hu2' : usesVarA v₀ (fArg2A c) = 1 := by
        exact (usesVarA_bit v₀ (fArg2A c)).resolve_left hu2
      exact lt_of_lt_of_le (ih _ hlt₂ v₀ hp2 hu2') (right_le_cIP _ _)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, usesVarA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam] at huc
    rw [h, toCGB2A_all]
    rcases huc with rfl | hu2
    · exact right_lt_cQP (fArg1A c) (toCGB2A (fArg2A c))
    · have hu2' : usesVarA v₀ (fArg2A c) = 1 := by
        exact (usesVarA_bit v₀ (fArg2A c)).resolve_left hu2
      exact lt_trans (ih _ hlt₂ v₀ hpc hu2') (body_lt_cQP (fArg1A c) (toCGB2A (fArg2A c)))

private theorem usesVarA_toCGB2A_eq_zero {φ : PAM M} (hp : noPredA φ = 1) :
    usesVarA (toCGB2A φ) φ = 0 := by
  rcases usesVarA_bit (toCGB2A φ) φ with h0 | h1
  · exact h0
  · exact absurd (lt_toCGB2A_of_usesVarA hp h1) (lt_irrefl _)

private theorem ndProvA_notCongr {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h : NDProvA Ax Γ (fIffA φ ψ)) : NDProvA Ax Γ (fIffA (fNegA φ) (fNegA ψ)) :=
  ndProvA_impCongr h (ndProvA_iffRefl Ax Γ (fBotA M))

private theorem ndProvA_exCongr {Ax : PAM M → Prop} {Γ x φ₁ φ₂ : PAM M}
    (hfr : CtxFreshA x Γ) (hφ : NDProvA Ax Γ (fIffA φ₁ φ₂)) :
    NDProvA Ax Γ (fIffA (fExA x φ₁) (fExA x φ₂)) :=
  ndProvA_notCongr (ndProvA_allCongr hfr (ndProvA_notCongr hφ))

private theorem ndProvA_andCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fAndA φ₁ ψ₁) (fAndA φ₂ ψ₂)) :=
  ndProvA_notCongr (ndProvA_impCongr h1 (ndProvA_notCongr h2))

private theorem ndProvA_iffCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fIffA φ₁ ψ₁) (fIffA φ₂ ψ₂)) :=
  ndProvA_andCongr (ndProvA_impCongr h1 h2) (ndProvA_impCongr h2 h1)

private theorem ndProvA_orCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fOrA φ₁ ψ₁) (fOrA φ₂ ψ₂)) :=
  ndProvA_impCongr (ndProvA_notCongr h1) h2

private theorem foSubA_alpha (c s d h : PAM M) (hs : s ≠ c) (hsd : s ≠ d) (hsh : s ≠ h)
    (hcd : c ≠ d) (hch : c ≠ h) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foSubA c d h) (foSubA s d h)) := by
  have hren := ndProvA_alphaRename (Ax := CGB2AxNoPredA (M := M)) 0 c s
    (fImpA (fMemA c h) (fMemA c d))
    (by simp [hasBoundA_imp, bOrA])
    (by simp [hasBoundA_imp, bOrA])
    (by simp [usesVarA_imp, usesVarA_mem, bOrA, bEqA, hs, hsh, hsd])
  have hsub : substA c s (fImpA (fMemA c h) (fMemA c d)) = fImpA (fMemA s h) (fMemA s d) := by
    simp [substA_imp, substA_mem, hch.symm, hcd.symm]
  simpa only [foSubA, hsub] using hren

/-- Ergonomic `G_B2` hull inside `NDProvA CGB2AxNoPredA` for any predicate-free `φ : PAM M`. -/
theorem ndProvA_gb2_hull {Γ : PAM M} (φ c d h : PAM M) (hp : noPredA φ = 1)
    (hφc : usesVarA c φ = 0) (hcd : c ≠ d) (hch : c ≠ h) :
    NDProvA (CGB2AxNoPredA (M := M)) Γ (fExA c (fAndA (foHullPA φ c d h) (foHullBA φ c d))) := by
  let φ₁ : PAM M := fImpA (fImpA (fMemA d h) (fMemA d h)) φ
  let a : PAM M := toCGB2A φ₁
  have hp₁ : noPredA φ₁ = 1 := by
    simp [φ₁, noPredA_imp, hp, bAndA, one_ne_zero_pam]
  have ha_gt_d : d < a := by
    have hm : d < cMemA d h := lt_cMemA_left d h
    have hi1 : cMemA d h ≤ cIA (PAM M) (cMemA d h) (cMemA d h) := left_le_cIP _ _
    have hi2 : cIA (PAM M) (cMemA d h) (cMemA d h) ≤ a := by
      simpa only [a, φ₁, toCGB2A_imp, toCGB2A_mem] using left_le_cIP _ (toCGB2A φ)
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hi1) hi2
  have ha_gt_h : h < a := by
    have hm : h < cMemA d h := lt_cMemA_right d h
    have hi1 : cMemA d h ≤ cIA (PAM M) (cMemA d h) (cMemA d h) := left_le_cIP _ _
    have hi2 : cIA (PAM M) (cMemA d h) (cMemA d h) ≤ a := by
      simpa only [a, φ₁, toCGB2A_imp, toCGB2A_mem] using left_le_cIP _ (toCGB2A φ)
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hi1) hi2
  have had : a ≠ d := ne_of_gt ha_gt_d
  have hah : a ≠ h := ne_of_gt ha_gt_h
  let s : PAM M := max (max a (max c d)) (max h (freshVarA φ)) + 1
  have hraw : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fExA a (fAndA (foHullPA φ₁ a d h) (foHullBA φ₁ a d))) :=
    ndProvA_ax 0 ⟨φ₁, d, h, hp₁, had, hah, rfl⟩
  have hφ_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA φ₁ φ) :=
    ndProvA_iffI
      (ndProvA_impI (ndProvA_impE (ndProvA_hyp (ctxMemA_head _ 0))
        (ndProvA_id _ _ (fMemA d h))))
      (ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0)))))
  have ha_not_φ : usesVarA a φ = 0 := by
    have h1 := usesVarA_toCGB2A_eq_zero hp₁
    change usesVarA a φ₁ = 0 at h1
    rw [show φ₁ = fImpA (fImpA (fMemA d h) (fMemA d h)) φ from rfl,
      usesVarA_imp, bOrA_zero_iff] at h1
    exact h1.2
  have hB_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foHullBA φ₁ a d) (foHullBA φ a d)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hφ_iff (ndProvA_notCongr
      (ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hφ_iff (ndProvA_iffRefl _ 0 _)))))
  have hsa : s ≠ a := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _))
  have hsc : s ≠ c := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
      (lt_succ_self_pam _))
  have hsd : s ≠ d := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (lt_succ_self_pam _))
  have hsh : s ≠ h := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hsφ : usesVarA s φ = 0 := usesVarA_eq_zero_of_ge (le_of_lt (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)))
  have hSub_a_s : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foSubA a d h) (foSubA s d h)) :=
    foSubA_alpha a s d h hsa hsd hsh had hah
  let S_mid : PAM M → PAM M := fun x ↦ fAllA h (fImpA (foSubA s d h) (foHullBA φ x d))
  let P_mid : PAM M → PAM M :=
    fun x ↦ fAllA d (fImpA (fAllA h (fImpA (S_mid x) (fNegA φ))) (fNegA (fMemA d x)))
  have hS1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foHullSA φ₁ a d h) (S_mid a)) :=
    ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hSub_a_s hB_iff)
  have hP1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foHullPA φ₁ a d h) (P_mid a)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr
      (ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hS1 (ndProvA_notCongr hφ_iff)))
      (ndProvA_iffRefl _ 0 _))
  have hAnd1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAndA (foHullPA φ₁ a d h) (foHullBA φ₁ a d)) (fAndA (P_mid a) (foHullBA φ a d))) :=
    ndProvA_andCongr hP1 hB_iff
  have hex_mid_a : NDProvA (CGB2AxNoPredA (M := M)) 0 (fExA a (fAndA (P_mid a) (foHullBA φ a d))) :=
    ndProvA_impE (ndProvA_iffE1 (ndProvA_exCongr (ctxFreshA_zero a) hAnd1)) hraw
  have hsubst_body : substA a c (fAndA (P_mid a) (foHullBA φ a d)) =
      fAndA (P_mid c) (foHullBA φ c d) := by
    have hns : substA a c φ = φ := substA_noop (hasFreeA_eq_zero_of_usesVarA ha_not_φ)
    simp only [substA_and, P_mid, S_mid, foHullBA, foSubA, substA_all, substA_imp, substA_neg,
      substA_mem, had.symm, hah.symm, hsa, ↓reduceIte, hns]
  have hba : hasBoundA a (fAndA (P_mid a) (foHullBA φ a d)) = 0 := by
    have hbφ : hasBoundA a φ = 0 := hasBoundA_eq_zero_of_usesVarA ha_not_φ
    simp [hasBoundA_and, P_mid, S_mid, foHullBA, foSubA, hasBoundA_all, hasBoundA_imp,
      hasBoundA_neg, had, hah, hsa.symm, hbφ, bOrA, bEqA]
  have hex_mid_c : NDProvA (CGB2AxNoPredA (M := M)) 0 (fExA c (fAndA (P_mid c) (foHullBA φ c d))) :=
    by
    by_cases hac : a = c
    · subst hac; exact hex_mid_a
    · have huc' : usesVarA c (fAndA (P_mid a) (foHullBA φ a d)) = 0 := by
        simp [usesVarA_and, P_mid, S_mid, foHullBA, foSubA, usesVarA_all, usesVarA_imp,
          usesVarA_neg, usesVarA_mem, hcd, hch, hsc.symm, Ne.symm hac, hφc, bOrA, bEqA]
      have hbc : hasBoundA c (fAndA (P_mid a) (foHullBA φ a d)) = 0 :=
        hasBoundA_eq_zero_of_usesVarA huc'
      have hren := ndProvA_exAlpha (Ax := CGB2AxNoPredA (M := M)) 0 a c
        (fAndA (P_mid a) (foHullBA φ a d)) hba hbc huc'
      have hstep := ndProvA_impE (ndProvA_iffE1 hren) hex_mid_a
      rwa [hsubst_body] at hstep
  have hSub_s_c : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foSubA s d h) (foSubA c d h)) :=
    foSubA_alpha s c d h hsc.symm hcd hch hsd hsh
  have hS_full : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (S_mid c) (foHullSA φ c d h)) :=
    ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hSub_s_c (ndProvA_iffRefl _ 0 _))
  have hP_full : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (P_mid c) (foHullPA φ c d h)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr
      (ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hS_full (ndProvA_iffRefl _ 0 _)))
      (ndProvA_iffRefl _ 0 _))
  have hFinal : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAndA (P_mid c) (foHullBA φ c d)) (fAndA (foHullPA φ c d h) (foHullBA φ c d))) :=
    ndProvA_andCongr hP_full (ndProvA_iffRefl _ 0 _)
  exact ndProvA_weaken_nil Γ
    (ndProvA_impE (ndProvA_iffE1 (ndProvA_exCongr (ctxFreshA_zero c) hFinal)) hex_mid_c)

private theorem renameA_foHullBA (rArg φ c d : PAM M) :
    renameA rArg (foHullBA φ c d) = foHullBA (renameA rArg φ) (rEval rArg c) (rEval rArg d) := by
  simp [foHullBA, renameA_all, renameA_imp, renameA_neg, renameA_mem]

private theorem renameA_foHullPA (rArg φ c d h : PAM M) :
    renameA rArg (foHullPA φ c d h) =
      foHullPA (renameA rArg φ) (rEval rArg c) (rEval rArg d) (rEval rArg h) := by
  simp [foHullPA, foHullSA, foSubA, foHullBA, renameA_all, renameA_imp, renameA_neg, renameA_mem]

theorem ndProvA_rename_cgb2NoPred (rArg Γ φ : PAM M)
    (hd : NDProvA (CGB2AxNoPredA (M := M)) Γ φ) :
    NDProvA (CGB2AxNoPredA (M := M)) (ctxMapRenameA rArg Γ) (renameA rArg φ) := by
  refine ndProvA_rename paDef_cgb2AxNoPredA paDef_cgb2AxNoPredA (fun r₀ ψ₀ hψ ↦ ?_) rArg Γ φ hd
  rcases hψ with ⟨φ₀, d, h, hp₀, hd₀, hh₀, rfl⟩
  · simp only [renameA_ex, renameA_and, renameA_foHullPA, renameA_foHullBA]
    have huc : usesVarA (rEval r₀ (toCGB2A φ₀)) (renameA r₀ φ₀) = 0 := by
      rw [usesVarA_renameA]; exact usesVarA_toCGB2A_eq_zero hp₀
    exact ndProvA_gb2_hull (renameA r₀ φ₀) (rEval r₀ (toCGB2A φ₀)) (rEval r₀ d) (rEval r₀ h)
      (noPredA_renameA hp₀) huc ((rEval_inj r₀).ne hd₀) ((rEval_inj r₀).ne hh₀)

end CGB2Bridge

/-! ## 2. Renaming Invariance for `foBisimA`/`foMemQA` and Nonstandard `BisimKit` -/

section BisimRename

variable {M : Type} [PAStructure M] [PAModel M]

private theorem ndProvA_all_alpha_iff {Ax : PAM M → Prop} {x₁ x₂ φ₁ φ₂ : PAM M}
    (hb1 : hasBoundA x₁ φ₁ = 0) (hb2 : hasBoundA x₂ φ₂ = 0)
    (hy : ∀ y : PAM M, freshVarA φ₁ < y → freshVarA φ₂ < y →
      NDProvA Ax 0 (fIffA (substA x₁ y φ₁) (substA x₂ y φ₂))) :
    NDProvA Ax 0 (fIffA (fAllA x₁ φ₁) (fAllA x₂ φ₂)) := by
  let y := max (freshVarA φ₁) (freshVarA φ₂) + 1
  have hy1 : freshVarA φ₁ < y := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
  have hy2 : freshVarA φ₂ < y := lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)
  have hu1 : usesVarA y φ₁ = 0 := usesVarA_eq_zero_of_ge (le_of_lt hy1)
  have hu2 : usesVarA y φ₂ = 0 := usesVarA_eq_zero_of_ge (le_of_lt hy2)
  have ha1 := ndProvA_alphaRename (Ax := Ax) 0 x₁ y φ₁ hb1 (hasBoundA_eq_zero_of_usesVarA hu1) hu1
  have ha2 := ndProvA_alphaRename (Ax := Ax) 0 x₂ y φ₂ hb2 (hasBoundA_eq_zero_of_usesVarA hu2) hu2
  exact ndProvA_iffTrans ha1
    (ndProvA_iffTrans (ndProvA_allCongr (ctxFreshA_zero y) (hy y hy1 hy2)) (ndProvA_iffSym ha2))

private theorem ndProvA_ex_alpha_iff {Ax : PAM M → Prop} {x₁ x₂ φ₁ φ₂ : PAM M}
    (hb1 : hasBoundA x₁ φ₁ = 0) (hb2 : hasBoundA x₂ φ₂ = 0)
    (hy : ∀ y : PAM M, freshVarA φ₁ < y → freshVarA φ₂ < y →
      NDProvA Ax 0 (fIffA (substA x₁ y φ₁) (substA x₂ y φ₂))) :
    NDProvA Ax 0 (fIffA (fExA x₁ φ₁) (fExA x₂ φ₂)) := by
  refine ndProvA_notCongr (ndProvA_all_alpha_iff ?_ ?_ fun y hy1 hy2 ↦ ?_)
  · simp [hasBoundA_neg, hb1]
  · simp [hasBoundA_neg, hb2]
  · rw [freshVarA_neg] at hy1 hy2
    rw [substA_neg, substA_neg]
    exact ndProvA_notCongr (hy y hy1 hy2)

private theorem foSingMA_any_iff (Ax : PAM M → Prop) (z w x : PAM M)
    (hzw : z ≠ w) (hzx : z ≠ x) :
    NDProvA Ax 0 (fIffA (fAllA z (fIffA (fMemA z w) (fEqA z x))) (foSingMA w x)) := by
  have hz'w : max w x + 1 ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hz'x : max w x + 1 ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  refine ndProvA_all_alpha_iff (by simp [hasBoundA_iff])
    (by simp [hasBoundA_iff]) fun u _ _ ↦ ?_
  simp only [substA_iff, substA_mem, substA_eq, ↓reduceIte, hzw.symm, hzx.symm, hz'w.symm,
    hz'x.symm]
  exact ndProvA_iffRefl Ax 0 _

private theorem foPairMA_any_iff (Ax : PAM M → Prop) (z p x y : PAM M)
    (hzp : z ≠ p) (hzx : z ≠ x) (hzy : z ≠ y) :
    NDProvA Ax 0 (fIffA (fAllA z (fIffA (fMemA z p) (fOrA (fEqA z x) (fEqA z y))))
      (foPairMA p x y)) := by
  have hz'p : max p (max x y) + 1 ≠ p :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hz'x : max p (max x y) + 1 ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hz'y : max p (max x y) + 1 ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  refine ndProvA_all_alpha_iff (by simp [hasBoundA_iff, hasBoundA_or])
    (by simp [hasBoundA_iff, hasBoundA_or]) fun u _ _ ↦ ?_
  simp only [substA_iff, substA_or, substA_mem, substA_eq,
    ↓reduceIte, hzp.symm, hzx.symm, hzy.symm, hz'p.symm, hz'x.symm, hz'y.symm]
  exact ndProvA_iffRefl Ax 0 _

theorem ndProvA_foSingMA_rename (Ax : PAM M → Prop) (r w x : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foSingMA w x)) (foSingMA (rEval r w) (rEval r x))) := by
  let z := max w x + 1
  have hzw : z ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  simpa only [foSingMA, renameA_all, renameA_iff, renameA_mem, renameA_eq] using
    foSingMA_any_iff Ax (rEval r z) (rEval r w) (rEval r x)
      ((rEval_inj r).ne hzw) ((rEval_inj r).ne hzx)

theorem ndProvA_foPairMA_rename (Ax : PAM M → Prop) (r p x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foPairMA p x y)) (foPairMA (rEval r p) (rEval r x)
      (rEval r y))) := by
  let z := max p (max x y) + 1
  have hzp : z ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hzy : z ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  simpa only [foPairMA, renameA_all, renameA_iff, renameA_or, renameA_mem, renameA_eq] using
    foPairMA_any_iff Ax (rEval r z) (rEval r p) (rEval r x) (rEval r y)
      ((rEval_inj r).ne hzp) ((rEval_inj r).ne hzx) ((rEval_inj r).ne hzy)

private theorem ndProvA_substA_foSingMA (Ax : PAM M → Prop) (u v w x : PAM M)
    (hv : max w x + 1 < v) :
    NDProvA Ax 0 (fIffA (substA u v (foSingMA w x))
      (foSingMA (if w = u then v else w) (if x = u then v else x))) := by
  let z := max w x + 1
  have hzw : z ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  rw [show foSingMA w x = fAllA z (fIffA (fMemA z w) (fEqA z x)) from rfl]
  by_cases huz : u = z
  · subst huz
    rw [substA_all, ite_eq_left rfl, ite_eq_right hzw.symm, ite_eq_right hzx.symm]
    exact ndProvA_iffRefl Ax 0 _
  · have hvz : z ≠ v := ne_of_lt hv
    simp only [substA_all, ite_eq_right (Ne.symm huz), substA_iff, substA_mem, substA_eq]
    refine foSingMA_any_iff Ax z _ _ ?_ ?_
    · split_ifs <;> [exact hvz; exact hzw]
    · split_ifs <;> [exact hvz; exact hzx]

private theorem ndProvA_substA_foPairMA (Ax : PAM M → Prop) (u v p x y : PAM M)
    (hv : max p (max x y) + 1 < v) :
    NDProvA Ax 0 (fIffA (substA u v (foPairMA p x y))
      (foPairMA (if p = u then v else p) (if x = u then v else x) (if y = u then v else y))) := by
  let z := max p (max x y) + 1
  have hzp : z ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hzy : z ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  rw [show foPairMA p x y = fAllA z (fIffA (fMemA z p) (fOrA (fEqA z x) (fEqA z y))) from rfl]
  by_cases huz : u = z
  · subst huz
    rw [substA_all, ite_eq_left rfl, ite_eq_right hzp.symm, ite_eq_right hzx.symm,
      ite_eq_right hzy.symm]
    exact ndProvA_iffRefl Ax 0 _
  · have hvz : z ≠ v := ne_of_lt hv
    simp only [substA_all, ite_eq_right (Ne.symm huz), substA_iff, substA_or, substA_mem, substA_eq]
    refine foPairMA_any_iff Ax z _ _ _ ?_ ?_ ?_
    · split_ifs <;> [exact hvz; exact hzp]
    · split_ifs <;> [exact hvz; exact hzx]
    · split_ifs <;> [exact hvz; exact hzy]

private theorem hasBoundA_foSingMA_of_lt {v w x : PAM M} (hv : v ≤ max w x) :
    hasBoundA v (foSingMA w x) = 0 := by
  have hne : v ≠ max w x + 1 := ne_of_lt (lt_of_le_of_lt hv (lt_succ_self_pam _))
  simp [foSingMA, hasBoundA_all, hasBoundA_iff, bOrA, bEqA, hne]

private theorem hasBoundA_foPairMA_of_lt {v p x y : PAM M} (hv : v ≤ max p (max x y)) :
    hasBoundA v (foPairMA p x y) = 0 := by
  have hne : v ≠ max p (max x y) + 1 := ne_of_lt (lt_of_le_of_lt hv (lt_succ_self_pam _))
  simp [foPairMA, hasBoundA_all, hasBoundA_iff, hasBoundA_or, bOrA, bEqA, hne]

private theorem add_lt_add_nat_pam {a b : PAM M} {m n : ℕ} (hab : a ≤ b) (hmn : m < n) :
    a + (m : PAM M) < b + (n : PAM M) := by
  refine lt_of_lt_of_le (lt_succ_self_pam (a + (m : PAM M))) ?_
  rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
  exact add_le_add_pam hab (natCast_le_iff.mpr hmn)

private theorem lt_add_pos_pam (x : PAM M) {n : ℕ} (hn : 0 < n) : x < x + (n : PAM M) := by
  simpa only [Nat.cast_zero, add_zero] using add_lt_add_nat_pam (le_refl x) hn

private theorem freshVarA_foSingMA_lt (w x : PAM M) : max w x + 1 < freshVarA (foSingMA w x) := by
  simp only [foSingMA, freshVarA_all]
  exact lt_of_lt_of_le (lt_succ_self_pam (max w x + 1)) (le_max_left _ _)

private theorem freshVarA_foPairMA_lt (p x y : PAM M) :
    max p (max x y) + 1 < freshVarA (foPairMA p x y) := by
  simp only [foPairMA, freshVarA_all]
  exact lt_of_lt_of_le (lt_succ_self_pam _) (le_max_left _ _)

private theorem freshVarA_foKPairMA_bounds (p x y : PAM M) :
    max p (max x y) + 2 < freshVarA (foKPairMA p x y) := by
  let a := max p (max x y) + 1
  let b := a + 1
  have hb : b = max p (max x y) + 2 := by simp [b, a, add_assoc, one_add_one_eq_two]
  rw [← hb]
  simp only [foKPairMA, freshVarA_ex]
  exact lt_of_lt_of_le (lt_succ_self_pam b) (le_trans (le_max_left (b + 1) _) (le_max_right _ _))

private theorem foKPairMA_any_iff (Ax : PAM M → Prop) (a b p x y : PAM M)
    (hap : a ≠ p) (hax : a ≠ x) (hay : a ≠ y)
    (hbp : b ≠ p) (hbx : b ≠ x) (hby : b ≠ y) (hab : a ≠ b) :
    NDProvA Ax 0 (fIffA
      (fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))))
      (foKPairMA p x y)) := by
  let a' := max p (max x y) + 1
  let b' := a' + 1
  have ha'b' : a' ≠ b' := ne_of_lt (lt_succ_self_pam a')
  have ha'p : a' ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have ha'x : a' ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have ha'y : a' ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hb'p : b' ≠ p :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hb'x : b' ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hb'y : b' ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  let zbig := max (max a b) (max p (max x y)) + 10
  have hzbig_a : zbig ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_b : zbig ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_p : zbig ≠ p :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_x : zbig ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_add_pos_pam _ (by decide)))
  have hzbig_y : zbig ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_add_pos_pam _ (by decide)))
  have ha'lt : a' < zbig := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      add_lt_add_nat_pam (le_max_right (max a b) (max p (max x y))) (by decide : 1 < 10)
  have hb'lt : b' < zbig := by
    have hlt : max p (max x y) + 2 < zbig := by
      simpa only [Nat.cast_ofNat] using
        add_lt_add_nat_pam (le_max_right (max a b) (max p (max x y))) (by decide : 2 < 10)
    simpa only [b', a', add_assoc, one_add_one_eq_two] using hlt
  have hzbig_a' : zbig ≠ a' := ne_of_gt ha'lt
  have hzbig_b' : zbig ≠ b' := ne_of_gt hb'lt
  let sing_v : PAM M → PAM M := fun t ↦ fAllA zbig (fIffA (fMemA zbig t) (fEqA zbig x))
  let pair1_v : PAM M → PAM M :=
    fun t ↦ fAllA zbig (fIffA (fMemA zbig t) (fOrA (fEqA zbig x) (fEqA zbig y)))
  let pair2_v : PAM M → PAM M → PAM M :=
    fun t₁ t₂ ↦ fAllA zbig (fIffA (fMemA zbig p) (fOrA (fEqA zbig t₁) (fEqA zbig t₂)))
  have hL : NDProvA Ax 0 (fIffA
      (fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))))
      (fExA a (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))))) :=
    ndProvA_exCongr (ctxFreshA_zero a) (ndProvA_exCongr (ctxFreshA_zero b)
      (ndProvA_andCongr (ndProvA_iffSym (foSingMA_any_iff Ax zbig a x hzbig_a hzbig_x))
        (ndProvA_andCongr (ndProvA_iffSym (foPairMA_any_iff Ax zbig b x y hzbig_b hzbig_x hzbig_y))
          (ndProvA_iffSym (foPairMA_any_iff Ax zbig p a b hzbig_p hzbig_a hzbig_b)))))
  have hR : NDProvA Ax 0 (fIffA
      (fExA a' (fExA b' (fAndA (sing_v a') (fAndA (pair1_v b') (pair2_v a' b')))))
      (foKPairMA p x y)) :=
    ndProvA_exCongr (ctxFreshA_zero a') (ndProvA_exCongr (ctxFreshA_zero b')
      (ndProvA_andCongr (foSingMA_any_iff Ax zbig a' x hzbig_a' hzbig_x)
        (ndProvA_andCongr (foPairMA_any_iff Ax zbig b' x y hzbig_b' hzbig_x hzbig_y)
          (foPairMA_any_iff Ax zbig p a' b' hzbig_p hzbig_a' hzbig_b'))))
  have hbA : ∀ (t₁ t₂ : PAM M), t₁ ≠ zbig → t₂ ≠ zbig →
      hasBoundA t₁ (fAndA (sing_v t₁) (fAndA (pair1_v t₂) (pair2_v t₁ t₂))) = 0 :=
        fun t₁ t₂ h1 _ ↦ by
    simp [sing_v, pair1_v, pair2_v, hasBoundA_and, hasBoundA_all, hasBoundA_iff, hasBoundA_or, h1]
  have hbB : ∀ (t₁ t₂ : PAM M), t₁ ≠ zbig → t₂ ≠ zbig →
      hasBoundA t₂ (fAndA (sing_v t₁) (fAndA (pair1_v t₂) (pair2_v t₁ t₂))) = 0 :=
        fun t₁ t₂ _ h2 ↦ by
    simp [sing_v, pair1_v, pair2_v, hasBoundA_and, hasBoundA_all, hasBoundA_iff, hasBoundA_or, h2]
  have hM : NDProvA Ax 0 (fIffA
      (fExA a (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))))
      (fExA a' (fExA b' (fAndA (sing_v a') (fAndA (pair1_v b') (pair2_v a' b')))))) := by
    refine ndProvA_ex_alpha_iff ?_ ?_ fun ya hya1 hya2 ↦ ?_
    · simp [hasBoundA_ex, hbA a b hzbig_a.symm hzbig_b.symm, hab]
    · simp [hasBoundA_ex, hbA a' b' hzbig_a'.symm hzbig_b'.symm, ha'b']
    · have hya_gt : zbig < ya := by
        have hlt : zbig < freshVarA (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))) :=
          by
          simp only [sing_v, freshVarA_ex, freshVarA_and, freshVarA_all]
          exact lt_of_lt_of_le (lt_succ_self_pam zbig)
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
        exact lt_trans hlt hya1
      have hya_b : b ≠ ya :=
        ne_of_lt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
        (lt_add_pos_pam _ (by decide))) hya_gt)
      have hya_b' : b' ≠ ya := ne_of_lt (lt_trans hb'lt hya_gt)
      have hya_z : zbig ≠ ya := ne_of_lt hya_gt
      have hsL : substA a ya (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))) =
          fExA b (fAndA (sing_v ya) (fAndA (pair1_v b) (pair2_v ya b))) := by
        simp only [sing_v, pair1_v, pair2_v, substA_ex, substA_and, substA_all, substA_iff,
          substA_or, substA_mem, substA_eq,
          ite_eq_right hab.symm, ite_eq_right hzbig_a, ↓reduceIte, ite_eq_right hax.symm,
          ite_eq_right hay.symm, ite_eq_right hap.symm]
      have hsR : substA a' ya (fExA b' (fAndA (sing_v a') (fAndA (pair1_v b') (pair2_v a' b')))) =
          fExA b' (fAndA (sing_v ya) (fAndA (pair1_v b') (pair2_v ya b'))) := by
        simp only [sing_v, pair1_v, pair2_v, substA_ex, substA_and, substA_all, substA_iff,
          substA_or, substA_mem, substA_eq,
          ite_eq_right ha'b'.symm, ite_eq_right hzbig_a', ↓reduceIte,
          ite_eq_right ha'x.symm, ite_eq_right ha'y.symm, ite_eq_right ha'p.symm]
      rw [hsL, hsR]
      refine ndProvA_ex_alpha_iff (hbB ya b hya_z.symm hzbig_b.symm)
        (hbB ya b' hya_z.symm hzbig_b'.symm) fun yb _ _ ↦ ?_
      have hsub1 : substA b yb (fAndA (sing_v ya) (fAndA (pair1_v b) (pair2_v ya b))) =
          fAndA (sing_v ya) (fAndA (pair1_v yb) (pair2_v ya yb)) := by
        simp only [sing_v, pair1_v, pair2_v, substA_and, substA_all, substA_iff, substA_or,
          substA_mem, substA_eq, ite_eq_right hzbig_b, ↓reduceIte, ite_eq_right hya_b.symm,
          ite_eq_right hbx.symm, ite_eq_right hby.symm, ite_eq_right hbp.symm]
      have hsub2 : substA b' yb (fAndA (sing_v ya) (fAndA (pair1_v b') (pair2_v ya b'))) =
          fAndA (sing_v ya) (fAndA (pair1_v yb) (pair2_v ya yb)) := by
        simp only [sing_v, pair1_v, pair2_v, substA_and, substA_all, substA_iff, substA_or,
          substA_mem, substA_eq, ite_eq_right hzbig_b', ↓reduceIte, ite_eq_right hya_b'.symm,
          ite_eq_right hb'x.symm, ite_eq_right hb'y.symm, ite_eq_right hb'p.symm]
      rw [hsub1, hsub2]
      exact ndProvA_iffRefl Ax 0 _
  exact ndProvA_iffTrans hL (ndProvA_iffTrans hM hR)

theorem ndProvA_foKPairMA_rename (Ax : PAM M → Prop) (r p x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foKPairMA p x y)) (foKPairMA (rEval r p) (rEval r x)
      (rEval r y))) := by
  let a := max p (max x y) + 1
  let b := a + 1
  have hap : a ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hax : a ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hay : a ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hbp : b ≠ p :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hbx : b ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hby : b ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hab : a ≠ b := ne_of_lt (lt_succ_self_pam a)
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foKPairMA p x y))
      (fExA (rEval r a) (fExA (rEval r b) (fAndA (foSingMA (rEval r a) (rEval r x))
        (fAndA (foPairMA (rEval r b) (rEval r x) (rEval r y)) (foPairMA (rEval r p) (rEval r a)
          (rEval r b))))))) := by
    simp only [foKPairMA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _) (ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foSingMA_rename Ax r a x)
        (ndProvA_andCongr (ndProvA_foPairMA_rename Ax r b x y)
          (ndProvA_foPairMA_rename Ax r p a b))))
  exact ndProvA_iffTrans h1 (foKPairMA_any_iff Ax (rEval r a) (rEval r b) (rEval r p) (rEval r x)
    (rEval r y)
    ((rEval_inj r).ne hap) ((rEval_inj r).ne hax) ((rEval_inj r).ne hay)
    ((rEval_inj r).ne hbp) ((rEval_inj r).ne hbx) ((rEval_inj r).ne hby) ((rEval_inj r).ne hab))

private theorem substA_noop_of_hasFreeA_zero {x y φ : PAM M} (hf : hasFreeA x φ = 0) :
    substA x y φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, hasFreeA x₀ φ₀ = 0 →
      substA x₀ y₀ φ₀ = φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (xs 1) (xs 0) = 0 → substA (xs 1) (xs 2) (xs 0) = xs 0) :=
      paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hfc ↦ ?_) φ x y hf
  rcases fCasesA c with hz | h | h | h | h | h
  · exact substA_of_fTag_zero hz
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfc
    rw [h, substA_eq, ite_eq_right hfc.1.symm, ite_eq_right hfc.2.symm]
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfc
    rw [h, substA_mem, ite_eq_right hfc.1.symm, ite_eq_right hfc.2.symm]
  · rw [h, hasFreeA_pred] at hfc
    rw [h, substA_pred, fListSubstA_noop hfc]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfc
    rw [h, substA_imp, ih _ hlt₁ x₀ y₀ hfc.1, ih _ hlt₂ x₀ y₀ hfc.2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff, bEqA_ne_zero_iff_pam] at hfc
    rw [h, substA_all]
    by_cases hax : fArg1A c = x₀
    · rw [ite_eq_left hax]
    · rw [ite_eq_right hax]
      rcases hfc with hbad | hsub
      · exact absurd hbad.symm hax
      · rw [ih _ hlt₂ x₀ y₀ hsub]

private theorem ndProvA_substA_foKPairMA (Ax : PAM M → Prop) (u v p x y : PAM M)
    (hv : freshVarA (foKPairMA p x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foKPairMA p x y))
      (foKPairMA (if p = u then v else p) (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = p ∨ u = x ∨ u = y
  · have hle : u ≤ max p (max x y) := by
      rcases hu with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    let a := max p (max x y) + 1
    let b := a + 1
    have hua : a ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hub : b ≠ u :=
      ne_of_gt (lt_trans (lt_of_le_of_lt hle (lt_succ_self_pam _)) (lt_succ_self_pam _))
    have hvp : max a x + 1 < v := by
      have ha_eq : max a x = a :=
        max_eq_left (le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_succ_self_pam _)))
      have hb_eq : a + 1 = max p (max x y) + 2 := by simp [a, add_assoc, one_add_one_eq_two]
      rw [ha_eq, hb_eq]; exact lt_trans (freshVarA_foKPairMA_bounds p x y) hv
    have hvq1 : max b (max x y) + 1 < v := by
      have hle_b : max x y ≤ b :=
        le_of_lt (lt_trans (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
        (lt_succ_self_pam _))
      rw [max_eq_left hle_b]
      have hlt : b + 1 < freshVarA (foKPairMA p x y) := by
        simp only [foKPairMA, freshVarA_ex, freshVarA_and]
        exact lt_of_lt_of_le (by simpa [max_eq_left hle_b] using freshVarA_foPairMA_lt b x y)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact lt_trans hlt hv
    have hvq2 : max p (max a b) + 1 < v := by
      have hle_ab : max a b = b := max_eq_right (le_of_lt (lt_succ_self_pam a))
      have hle_pb : p ≤ b :=
        le_of_lt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
        (lt_succ_self_pam _))
      rw [hle_ab, max_eq_right hle_pb]
      have hlt : b + 1 < freshVarA (foKPairMA p x y) := by
        simp only [foKPairMA, freshVarA_ex, freshVarA_and]
        exact lt_of_lt_of_le (by simpa [hle_ab, hle_pb] using freshVarA_foPairMA_lt p a b)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact lt_trans hlt hv
    have hb_eq' : b = max p (max x y) + 2 := by simp [b, a, add_assoc, one_add_one_eq_two]
    have hva : a ≠ v := ne_of_lt (lt_trans (lt_of_lt_of_le (lt_succ_self_pam a)
      (by rw [show a + 1 = b from rfl, hb_eq'])) (lt_trans (freshVarA_foKPairMA_bounds p x y) hv))
    have hvb : b ≠ v :=
      ne_of_lt (by rw [hb_eq']; exact lt_trans (freshVarA_foKPairMA_bounds p x y) hv)
    have h_step : NDProvA Ax 0 (fIffA (substA u v (foKPairMA p x y))
        (fExA a (fExA b (fAndA (foSingMA a (if x = u then v else x))
          (fAndA (foPairMA b (if x = u then v else x) (if y = u then v else y))
                 (foPairMA (if p = u then v else p) a b)))))) := by
      have hs1 :
        NDProvA Ax 0 (fIffA (substA u v (foSingMA a x)) (foSingMA a (if x = u then v else x))) := by
        simpa only [ite_eq_right hua] using ndProvA_substA_foSingMA Ax u v a x hvp
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foPairMA b x y))
          (foPairMA b (if x = u then v else x) (if y = u then v else y))) := by
        simpa only [ite_eq_right hub] using ndProvA_substA_foPairMA Ax u v b x y hvq1
      have hs3 : NDProvA Ax 0 (fIffA (substA u v (foPairMA p a b))
          (foPairMA (if p = u then v else p) a b)) := by
        simpa only [ite_eq_right hua,
          ite_eq_right hub] using ndProvA_substA_foPairMA Ax u v p a b hvq2
      rw [show foKPairMA p x y =
        fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))) from rfl]
      rw [substA_ex, ite_eq_right hua, substA_ex, ite_eq_right hub, substA_and, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero a) (ndProvA_exCongr (ctxFreshA_zero b)
        (ndProvA_andCongr hs1 (ndProvA_andCongr hs2 hs3)))
    have hap' : a ≠ (if p = u then v else p) := by
      split_ifs <;> [exact hva; exact ne_of_gt (lt_of_le_of_lt (le_max_left _ _)
        (lt_succ_self_pam _))]
    have hax' : a ≠ (if x = u then v else x) := by
      split_ifs <;> [exact hva; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
    have hay' : a ≠ (if y = u then v else y) := by
      split_ifs <;> [exact hva; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
    have hbp' : b ≠ (if p = u then v else p) := by
      split_ifs <;> [exact hvb; exact ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _)
        (lt_succ_self_pam _)) (lt_succ_self_pam _))]
    have hbx' : b ≠ (if x = u then v else x) := by
      split_ifs <;> [exact hvb; exact ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_max_right _ _)) (lt_succ_self_pam _)) (lt_succ_self_pam _))]
    have hby' : b ≠ (if y = u then v else y) := by
      split_ifs <;> [exact hvb; exact ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans
        (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (lt_succ_self_pam _))]
    exact ndProvA_iffTrans h_step (foKPairMA_any_iff Ax a b (if p = u then v else p)
      (if x = u then v else x) (if y =
        u then v else y) hap' hax' hay' hbp' hbx' hby' (ne_of_lt (lt_succ_self_pam a)))
  · push Not at hu
    have hf : hasFreeA u (foKPairMA p x y) = 0 := by
      simp [hasFreeA_foKPairMA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2.1, hu.2.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.1.symm,
      ite_eq_right hu.2.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem foMemSA_any_iff (Ax : PAM M → Prop) (w x y : PAM M)
    (hwx : w ≠ x) (hwy : w ≠ y) :
    NDProvA Ax 0 (fIffA (fExA w (fAndA (foSingMA w x) (fMemA w y))) (foMemSA x y)) := by
  let w' := max x y + 1
  have hw'x : w' ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hw'y : w' ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  let zbig := max w (max x y) + 10
  have hzbig_w : zbig ≠ w :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide)))
  have hzbig_x : zbig ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_y : zbig ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_w' : zbig ≠ w' := ne_of_gt (by
    simpa only [Nat.cast_one,
      Nat.cast_ofNat] using add_lt_add_nat_pam (le_max_right w (max x y)) (by decide : 1 < 10))
  let s1 : PAM M → PAM M := fun t ↦ fAllA zbig (fIffA (fMemA zbig t) (fEqA zbig x))
  have hL : NDProvA Ax 0 (fIffA (fExA w (fAndA (foSingMA w x) (fMemA w y)))
      (fExA w (fAndA (s1 w) (fMemA w y)))) :=
    ndProvA_exCongr (ctxFreshA_zero w)
      (ndProvA_andCongr (ndProvA_iffSym (foSingMA_any_iff Ax zbig w x hzbig_w hzbig_x))
        (ndProvA_iffRefl Ax 0 _))
  have hR : NDProvA Ax 0 (fIffA (fExA w' (fAndA (s1 w') (fMemA w' y))) (foMemSA x y)) :=
    ndProvA_exCongr (ctxFreshA_zero w')
      (ndProvA_andCongr (foSingMA_any_iff Ax zbig w' x hzbig_w' hzbig_x) (ndProvA_iffRefl Ax 0 _))
  have hb : ∀ t, t ≠ zbig → hasBoundA t (fAndA (s1 t) (fMemA t y)) = 0 := fun t ht ↦ by
    simp [s1, hasBoundA_and, hasBoundA_all, hasBoundA_iff, ht]
  have hM : NDProvA Ax 0 (fIffA (fExA w (fAndA (s1 w) (fMemA w y)))
      (fExA w' (fAndA (s1 w') (fMemA w' y)))) := by
    refine ndProvA_ex_alpha_iff (hb w hzbig_w.symm) (hb w' hzbig_w'.symm) fun u _ _ ↦ ?_
    simp only [s1, substA_and, substA_all, substA_iff, substA_mem, substA_eq,
      ite_eq_right hzbig_w, ite_eq_right hzbig_w', ↓reduceIte, ite_eq_right hwx.symm,
        ite_eq_right hwy.symm,
      ite_eq_right hw'x.symm, ite_eq_right hw'y.symm]
    exact ndProvA_iffRefl Ax 0 _
  exact ndProvA_iffTrans hL (ndProvA_iffTrans hM hR)

theorem ndProvA_foMemSA_rename (Ax : PAM M → Prop) (r x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foMemSA x y)) (foMemSA (rEval r x) (rEval r y))) := by
  let w := max x y + 1
  have hwx : w ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hwy : w ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foMemSA x y))
      (fExA (rEval r w) (fAndA (foSingMA (rEval r w) (rEval r x)) (fMemA (rEval r w)
        (rEval r y))))) := by
    simp only [foMemSA, renameA_ex, renameA_and, renameA_mem]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foSingMA_rename Ax r w x) (ndProvA_iffRefl Ax 0 _))
  exact ndProvA_iffTrans h1 (foMemSA_any_iff Ax (rEval r w) (rEval r x) (rEval r y)
    ((rEval_inj r).ne hwx) ((rEval_inj r).ne hwy))

private theorem ndProvA_substA_foMemSA (Ax : PAM M → Prop) (u v x y : PAM M)
    (hv : freshVarA (foMemSA x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foMemSA x y))
      (foMemSA (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = x ∨ u = y
  · have hle : u ≤ max x y := hu.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
    let w := max x y + 1
    have huw : w ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hxw : x < w := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
    have hlt_w : max w x + 1 < freshVarA (foMemSA x y) := by
      rw [max_eq_left (le_of_lt hxw)]
      simp only [foMemSA, freshVarA_ex, freshVarA_and]
      exact lt_of_lt_of_le (by simpa [max_eq_left (le_of_lt hxw)] using freshVarA_foSingMA_lt w x)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hvw : w ≠ v := ne_of_lt (lt_trans (lt_of_lt_of_le (lt_succ_self_pam w) (by
      rw [max_eq_left (le_of_lt hxw)])) (lt_trans hlt_w hv))
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foMemSA x y))
        (fExA w (fAndA (foSingMA w (if x = u then v else x)) (fMemA w (if y =
          u then v else y))))) := by
      rw [show foMemSA x y = fExA w (fAndA (foSingMA w x) (fMemA w y)) from rfl]
      simp only [substA_ex, substA_and, substA_mem, ite_eq_right huw]
      exact ndProvA_exCongr (ctxFreshA_zero w)
        (ndProvA_andCongr (by simpa only [ite_eq_right huw] using
          ndProvA_substA_foSingMA Ax u v w x (lt_trans hlt_w hv)) (ndProvA_iffRefl Ax 0 _))
    refine ndProvA_iffTrans hstep (foMemSA_any_iff Ax w _ _ ?_ ?_)
    · split_ifs <;> [exact hvw; exact ne_of_gt hxw]
    · split_ifs <;> [exact hvw; exact ne_of_gt (lt_of_le_of_lt (le_max_right _ _)
        (lt_succ_self_pam _))]
  · push Not at hu
    have hf : hasFreeA u (foMemSA x y) = 0 := by
      simp [hasFreeA_foMemSA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem hasBoundA_foKPairMA_of_lt {v p x y : PAM M} (hv : v ≤ max p (max x y)) :
    hasBoundA v (foKPairMA p x y) = 0 := by
  let a := max p (max x y) + 1
  let b := a + 1
  have hva : v < a := lt_of_le_of_lt hv (lt_succ_self_pam _)
  have hvb : v < b := lt_trans hva (lt_succ_self_pam _)
  have h1 : v ≤ max a x := le_trans (le_of_lt hva) (le_max_left _ _)
  have h2 : v ≤ max b (max x y) := le_trans (le_of_lt hvb) (le_max_left _ _)
  have h3 : v ≤ max p (max a b) := le_trans hv (max_le_max (le_refl p)
    (le_trans (le_of_lt (lt_of_le_of_lt (le_max_right p (max x y)) (lt_succ_self_pam _)))
      (le_max_left a b)))
  rw [show foKPairMA p x y =
    fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hva, ne_of_lt hvb,
    hasBoundA_foSingMA_of_lt h1, hasBoundA_foPairMA_of_lt h2, hasBoundA_foPairMA_of_lt h3]

private theorem hasBoundA_foMemSA_of_lt {v x y : PAM M} (hv : v ≤ max x y) :
    hasBoundA v (foMemSA x y) = 0 := by
  let w := max x y + 1
  have hvw : v < w := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foMemSA x y = fExA w (fAndA (foSingMA w x) (fMemA w y)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvw,
    hasBoundA_foSingMA_of_lt (le_trans (le_of_lt hvw) (le_max_left _ _))]

private theorem foPairInA_any_iff (Ax : PAM M → Prop) (q r a b : PAM M)
    (hqr : q ≠ r) (hqa : q ≠ a) (hqb : q ≠ b) :
    NDProvA Ax 0 (fIffA (fExA q (fAndA (foKPairMA q a b) (foMemSA q r))) (foPairInA r a b)) := by
  let q' := max r (max a b) + 1
  have hq'r : q' ≠ r := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hq'a : q' ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hq'b : q' ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hbL : hasBoundA q (fAndA (foKPairMA q a b) (foMemSA q r)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foKPairMA_of_lt (le_max_left q (max a b)),
      hasBoundA_foMemSA_of_lt (le_max_left q r)]
  have hbR : hasBoundA q' (fAndA (foKPairMA q' a b) (foMemSA q' r)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foKPairMA_of_lt (le_max_left q' (max a b)),
      hasBoundA_foMemSA_of_lt (le_max_left q' r)]
  refine ndProvA_ex_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
  rw [freshVarA_and] at hy1 hy2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foKPairMA Ax q y q a b (lt_of_le_of_lt (le_max_left _ _) hy1)
  have h2 := ndProvA_substA_foMemSA Ax q y q r (lt_of_le_of_lt (le_max_right _ _) hy1)
  have h3 := ndProvA_substA_foKPairMA Ax q' y q' a b (lt_of_le_of_lt (le_max_left _ _) hy2)
  have h4 := ndProvA_substA_foMemSA Ax q' y q' r (lt_of_le_of_lt (le_max_right _ _) hy2)
  simp only [↓reduceIte, ite_eq_right hqa.symm, ite_eq_right hqb.symm,
    ite_eq_right hqr.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hq'a.symm, ite_eq_right hq'b.symm,
    ite_eq_right hq'r.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

theorem ndProvA_foPairInA_rename (Ax : PAM M → Prop) (r r₀ a b : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foPairInA r₀ a b))
      (foPairInA (rEval r r₀) (rEval r a) (rEval r b))) := by
  let q := max r₀ (max a b) + 1
  have hqr : q ≠ r₀ := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hqa : q ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hqb : q ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foPairInA r₀ a b))
      (fExA (rEval r q) (fAndA (foKPairMA (rEval r q) (rEval r a) (rEval r b)) (foMemSA (rEval r q)
        (rEval r r₀))))) := by
    simp only [foPairInA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foKPairMA_rename Ax r q a b) (ndProvA_foMemSA_rename Ax r q r₀))
  exact ndProvA_iffTrans h1 (foPairInA_any_iff Ax (rEval r q) (rEval r r₀) (rEval r a) (rEval r b)
    ((rEval_inj r).ne hqr) ((rEval_inj r).ne hqa) ((rEval_inj r).ne hqb))

private theorem hasBoundA_foPairInA_of_lt {v r a b : PAM M} (hv : v ≤ max r (max a b)) :
    hasBoundA v (foPairInA r a b) = 0 := by
  let q := max r (max a b) + 1
  have hvq : v < q := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvq,
    hasBoundA_foKPairMA_of_lt (le_trans (le_of_lt hvq) (le_max_left _ _)),
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hvq) (le_max_left _ _))]

private theorem ndProvA_substA_foPairInA (Ax : PAM M → Prop) (u v r a b : PAM M)
    (hv : freshVarA (foPairInA r a b) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foPairInA r a b))
      (foPairInA (if r = u then v else r) (if a = u then v else a) (if b = u then v else b))) := by
  by_cases hu : u = r ∨ u = a ∨ u = b
  · have hle : u ≤ max r (max a b) := by
      rcases hu with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    let q := max r (max a b) + 1
    have huq : q ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hfk : freshVarA (foKPairMA q a b) ≤ freshVarA (foPairInA r a b) := by
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfm : freshVarA (foMemSA q r) ≤ freshVarA (foPairInA r a b) := by
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hq_lt : q < freshVarA (foPairInA r a b) := by
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl,
        freshVarA_ex]
      exact lt_of_lt_of_le (lt_succ_self_pam q) (le_max_left _ _)
    have hvq : q ≠ v := ne_of_lt (lt_trans hq_lt hv)
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foPairInA r a b))
        (fExA q (fAndA (foKPairMA q (if a = u then v else a) (if b = u then v else b))
                       (foMemSA q (if r = u then v else r))))) := by
      have hs1 : NDProvA Ax 0 (fIffA (substA u v (foKPairMA q a b))
          (foKPairMA q (if a = u then v else a) (if b = u then v else b))) := by
        simpa only [ite_eq_right huq] using ndProvA_substA_foKPairMA Ax u v q a b
          (lt_of_le_of_lt hfk hv)
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foMemSA q r))
          (foMemSA q (if r = u then v else r))) := by
        simpa only [ite_eq_right huq] using ndProvA_substA_foMemSA Ax u v q r
          (lt_of_le_of_lt hfm hv)
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl]
      rw [substA_ex, ite_eq_right huq, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero q) (ndProvA_andCongr hs1 hs2)
    refine ndProvA_iffTrans hstep (foPairInA_any_iff Ax q _ _ _ ?_ ?_ ?_)
    · split_ifs <;> [exact hvq; exact ne_of_gt (lt_of_le_of_lt (le_max_left _ _)
        (lt_succ_self_pam _))]
    · split_ifs <;> [exact hvq; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
    · split_ifs <;> [exact hvq; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
  · push Not at hu
    have hf : hasFreeA u (foPairInA r a b) = 0 := by
      simp [hasFreeA_foPairInA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2.1, hu.2.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.1.symm,
      ite_eq_right hu.2.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem inner_ex_alpha (Ax : PAM M → Prop) (r u b v v' : PAM M)
    (hvr : v ≠ r) (hvu : v ≠ u) (hvb : v ≠ b)
    (hv'r : v' ≠ r) (hv'u : v' ≠ u) (hv'b : v' ≠ b) :
    NDProvA Ax 0 (fIffA (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))
                        (fExA v' (fAndA (foMemSA v' b) (foPairInA r u v')))) := by
  have hbL : hasBoundA v (fAndA (foMemSA v b) (foPairInA r u v)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left v b),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right u v) (le_max_right r (max u v)))]
  have hbR : hasBoundA v' (fAndA (foMemSA v' b) (foPairInA r u v')) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left v' b),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right u v') (le_max_right r (max u v')))]
  refine ndProvA_ex_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
  rw [freshVarA_and] at hy1 hy2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foMemSA Ax v y v b (lt_of_le_of_lt (le_max_left _ _) hy1)
  have h2 := ndProvA_substA_foPairInA Ax v y r u v (lt_of_le_of_lt (le_max_right _ _) hy1)
  have h3 := ndProvA_substA_foMemSA Ax v' y v' b (lt_of_le_of_lt (le_max_left _ _) hy2)
  have h4 := ndProvA_substA_foPairInA Ax v' y r u v' (lt_of_le_of_lt (le_max_right _ _) hy2)
  simp only [↓reduceIte, ite_eq_right hvb.symm, ite_eq_right hvr.symm,
    ite_eq_right hvu.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hv'b.symm, ite_eq_right hv'r.symm,
    ite_eq_right hv'u.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

private theorem inner_ex_sym_alpha (Ax : PAM M → Prop) (r a v u u' : PAM M)
    (hur : u ≠ r) (hua : u ≠ a) (huv : u ≠ v)
    (hu'r : u' ≠ r) (hu'a : u' ≠ a) (hu'v : u' ≠ v) :
    NDProvA Ax 0 (fIffA (fExA u (fAndA (foMemSA u a) (foPairInA r u v)))
                        (fExA u' (fAndA (foMemSA u' a) (foPairInA r u' v)))) := by
  have hbL : hasBoundA u (fAndA (foMemSA u a) (foPairInA r u v)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u a),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u v) (le_max_right r (max u v)))]
  have hbR : hasBoundA u' (fAndA (foMemSA u' a) (foPairInA r u' v)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u' a),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u' v) (le_max_right r (max u' v)))]
  refine ndProvA_ex_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
  rw [freshVarA_and] at hy1 hy2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foMemSA Ax u y u a (lt_of_le_of_lt (le_max_left _ _) hy1)
  have h2 := ndProvA_substA_foPairInA Ax u y r u v (lt_of_le_of_lt (le_max_right _ _) hy1)
  have h3 := ndProvA_substA_foMemSA Ax u' y u' a (lt_of_le_of_lt (le_max_left _ _) hy2)
  have h4 := ndProvA_substA_foPairInA Ax u' y r u' v (lt_of_le_of_lt (le_max_right _ _) hy2)
  simp only [↓reduceIte, ite_eq_right hua.symm, ite_eq_right hur.symm,
    ite_eq_right huv.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hu'a.symm, ite_eq_right hu'r.symm,
    ite_eq_right hu'v.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

private theorem left_all_alpha (Ax : PAM M → Prop) (r a b u v u' v' : PAM M)
    (hur : u ≠ r) (hua : u ≠ a) (hub : u ≠ b) (huv : u ≠ v)
    (hvr : v ≠ r) (hvb : v ≠ b)
    (hu'r : u' ≠ r) (hu'a : u' ≠ a) (hu'b : u' ≠ b) (hu'v' : u' ≠ v')
    (hv'r : v' ≠ r) (hv'b : v' ≠ b) :
    NDProvA Ax 0 (fIffA
      (fAllA u (fImpA (foMemSA u a) (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))))
      (fAllA u' (fImpA (foMemSA u' a) (fExA v' (fAndA (foMemSA v' b) (foPairInA r u' v')))))) := by
  let vz := max (max r (max a b)) (max (max u u') (max v v')) + 1
  have hvzr : vz ≠ r :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _))
  have hvza : vz ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have hvzb : vz ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have hvzu : vz ≠ u :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hvzu' : vz ≠ u' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hvzv : vz ≠ v :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hvzv' : vz ≠ v' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hu_lt_vz : u < vz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have hu'_lt_vz : u' < vz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have h1 : NDProvA Ax 0 (fIffA
      (fAllA u (fImpA (foMemSA u a) (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))))
      (fAllA u (fImpA (foMemSA u a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u vz)))))) :=
    ndProvA_allCongr (ctxFreshA_zero u) (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_alpha Ax r u b v vz hvr huv.symm hvb hvzr hvzu hvzb))
  have h2 : NDProvA Ax 0 (fIffA
      (fAllA u' (fImpA (foMemSA u' a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u' vz)))))
      (fAllA u' (fImpA (foMemSA u' a) (fExA v' (fAndA (foMemSA v' b) (foPairInA r u' v')))))) :=
    ndProvA_allCongr (ctxFreshA_zero u') (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_alpha Ax r u' b vz v' hvzr hvzu' hvzb hv'r hu'v'.symm hv'b))
  have hbL : hasBoundA u (fImpA (foMemSA u a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u vz)))) =
    0 := by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, hvzu.symm,
      hasBoundA_foMemSA_of_lt (le_max_left u a),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hu_lt_vz) (le_max_left vz b)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u vz) (le_max_right r (max u vz)))]
  have hbR :
    hasBoundA u' (fImpA (foMemSA u' a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u' vz)))) = 0 :=
    by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, hvzu'.symm,
      hasBoundA_foMemSA_of_lt (le_max_left u' a),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hu'_lt_vz) (le_max_left vz b)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u' vz) (le_max_right r (max u' vz)))]
  have hm : NDProvA Ax 0 (fIffA
      (fAllA u (fImpA (foMemSA u a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u vz)))))
      (fAllA u' (fImpA (foMemSA u' a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u' vz)))))) := by
    refine ndProvA_all_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
    rw [freshVarA_imp, freshVarA_ex, freshVarA_and] at hy1 hy2
    rw [substA_imp, substA_imp, substA_ex, substA_ex, ite_eq_right hvzu, ite_eq_right hvzu',
      substA_and, substA_and]
    have hy1_mem : freshVarA (foMemSA u a) < y := lt_of_le_of_lt (le_max_left _ _) hy1
    have hy1_mem2 : freshVarA (foMemSA vz b) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy1_pin : freshVarA (foPairInA r u vz) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy2_mem : freshVarA (foMemSA u' a) < y := lt_of_le_of_lt (le_max_left _ _) hy2
    have hy2_mem2 : freshVarA (foMemSA vz b) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have hy2_pin : freshVarA (foPairInA r u' vz) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have a1 := ndProvA_substA_foMemSA Ax u y u a hy1_mem
    have a2 := ndProvA_substA_foMemSA Ax u y vz b hy1_mem2
    have a3 := ndProvA_substA_foPairInA Ax u y r u vz hy1_pin
    have b1 := ndProvA_substA_foMemSA Ax u' y u' a hy2_mem
    have b2 := ndProvA_substA_foMemSA Ax u' y vz b hy2_mem2
    have b3 := ndProvA_substA_foPairInA Ax u' y r u' vz hy2_pin
    simp only [↓reduceIte, ite_eq_right hua.symm, ite_eq_right hub.symm,
      ite_eq_right hvzu, ite_eq_right hur.symm] at a1 a2 a3
    simp only [↓reduceIte, ite_eq_right hu'a.symm, ite_eq_right hu'b.symm,
      ite_eq_right hvzu', ite_eq_right hu'r.symm] at b1 b2 b3
    exact ndProvA_impCongr (ndProvA_iffTrans a1 (ndProvA_iffSym b1))
      (ndProvA_exCongr (ctxFreshA_zero vz) (ndProvA_andCongr (ndProvA_iffTrans a2
        (ndProvA_iffSym b2))
        (ndProvA_iffTrans a3 (ndProvA_iffSym b3))))
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans hm h2)

private theorem right_all_alpha (Ax : PAM M → Prop) (r a b u v u' v' : PAM M)
    (hvr : v ≠ r) (hva : v ≠ a) (hvb : v ≠ b) (huv : u ≠ v)
    (hur : u ≠ r) (hua : u ≠ a)
    (hv'r : v' ≠ r) (hv'a : v' ≠ a) (hv'b : v' ≠ b) (hu'v' : u' ≠ v')
    (hu'r : u' ≠ r) (hu'a : u' ≠ a) :
    NDProvA Ax 0 (fIffA
      (fAllA v (fImpA (foMemSA v b) (fExA u (fAndA (foMemSA u a) (foPairInA r u v)))))
      (fAllA v' (fImpA (foMemSA v' b) (fExA u' (fAndA (foMemSA u' a) (foPairInA r u' v')))))) := by
  let uz := max (max r (max a b)) (max (max u u') (max v v')) + 1
  have huzr : uz ≠ r :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _))
  have huza : uz ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have huzb : uz ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have huzu : uz ≠ u :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have huzu' : uz ≠ u' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have huzv : uz ≠ v :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have huzv' : uz ≠ v' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hv_lt_uz : v < uz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have hv'_lt_uz : v' < uz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have h1 : NDProvA Ax 0 (fIffA
      (fAllA v (fImpA (foMemSA v b) (fExA u (fAndA (foMemSA u a) (foPairInA r u v)))))
      (fAllA v (fImpA (foMemSA v b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v)))))) :=
    ndProvA_allCongr (ctxFreshA_zero v) (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_sym_alpha Ax r a v u uz hur hua huv huzr huza huzv))
  have h2 : NDProvA Ax 0 (fIffA
      (fAllA v' (fImpA (foMemSA v' b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v')))))
      (fAllA v' (fImpA (foMemSA v' b) (fExA u' (fAndA (foMemSA u' a) (foPairInA r u' v')))))) :=
    ndProvA_allCongr (ctxFreshA_zero v') (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_sym_alpha Ax r a v' uz u' huzr huza huzv' hu'r hu'a hu'v'))
  have hbL : hasBoundA v (fImpA (foMemSA v b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v)))) =
    0 := by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, huzv.symm,
      hasBoundA_foMemSA_of_lt (le_max_left v b),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hv_lt_uz) (le_max_left uz a)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right uz v) (le_max_right r (max uz v)))]
  have hbR :
    hasBoundA v' (fImpA (foMemSA v' b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v')))) = 0 :=
    by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, huzv'.symm,
      hasBoundA_foMemSA_of_lt (le_max_left v' b),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hv'_lt_uz) (le_max_left uz a)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right uz v') (le_max_right r (max uz v')))]
  have hm : NDProvA Ax 0 (fIffA
      (fAllA v (fImpA (foMemSA v b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v)))))
      (fAllA v' (fImpA (foMemSA v' b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v')))))) := by
    refine ndProvA_all_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
    rw [freshVarA_imp, freshVarA_ex, freshVarA_and] at hy1 hy2
    rw [substA_imp, substA_imp, substA_ex, substA_ex, ite_eq_right huzv, ite_eq_right huzv',
      substA_and, substA_and]
    have hy1_mem : freshVarA (foMemSA v b) < y := lt_of_le_of_lt (le_max_left _ _) hy1
    have hy1_mem2 : freshVarA (foMemSA uz a) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy1_pin : freshVarA (foPairInA r uz v) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy2_mem : freshVarA (foMemSA v' b) < y := lt_of_le_of_lt (le_max_left _ _) hy2
    have hy2_mem2 : freshVarA (foMemSA uz a) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have hy2_pin : freshVarA (foPairInA r uz v') < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have a1 := ndProvA_substA_foMemSA Ax v y v b hy1_mem
    have a2 := ndProvA_substA_foMemSA Ax v y uz a hy1_mem2
    have a3 := ndProvA_substA_foPairInA Ax v y r uz v hy1_pin
    have b1 := ndProvA_substA_foMemSA Ax v' y v' b hy2_mem
    have b2 := ndProvA_substA_foMemSA Ax v' y uz a hy2_mem2
    have b3 := ndProvA_substA_foPairInA Ax v' y r uz v' hy2_pin
    simp only [↓reduceIte, ite_eq_right hvb.symm, ite_eq_right hva.symm, ite_eq_right huzv,
      ite_eq_right hvr.symm] at a1 a2 a3
    simp only [↓reduceIte, ite_eq_right hv'b.symm, ite_eq_right hv'a.symm, ite_eq_right huzv',
      ite_eq_right hv'r.symm] at b1 b2 b3
    exact ndProvA_impCongr (ndProvA_iffTrans a1 (ndProvA_iffSym b1))
      (ndProvA_exCongr (ctxFreshA_zero uz) (ndProvA_andCongr (ndProvA_iffTrans a2
        (ndProvA_iffSym b2))
        (ndProvA_iffTrans a3 (ndProvA_iffSym b3))))
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans hm h2)

private theorem foIsBisimVA_any_iff (Ax : PAM M → Prop) (r a b u v : PAM M)
    (hra : r ≠ a) (hrb : r ≠ b) (hru : r ≠ u) (hrv : r ≠ v)
    (hab : a ≠ b) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v) :
    NDProvA Ax 0 (fIffA (foIsBisimVA r a b u v) (foIsBisimA r)) := by
  let a' := r + 1
  let b' := r + 2
  let u' := r + 3
  let v' := r + 4
  have hra' : r ≠ a' := ne_of_lt (lt_succ_self_pam r)
  have hrb' : r ≠ b' := ne_of_lt (lt_add_pos_pam r (by decide : 0 < 2))
  have hru' : r ≠ u' := ne_of_lt (lt_add_pos_pam r (by decide : 0 < 3))
  have hrv' : r ≠ v' := ne_of_lt (lt_add_pos_pam r (by decide : 0 < 4))
  have ha'b' : a' ≠ b' :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 2))
  have ha'u' : a' ≠ u' :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 3))
  have ha'v' : a' ≠ v' :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 4))
  have hb'u' : b' ≠ u' :=
    ne_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 2 < 3))
  have hb'v' : b' ≠ v' :=
    ne_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 2 < 4))
  have hu'v' : u' ≠ v' :=
    ne_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 3 < 4))
  let M0 : PAM M := max (max r (max a b)) (max (max u v) (max r v'))
  let bz := M0 + 1
  let uz := M0 + 10
  let vz := M0 + 11
  have hrM : r ≤ M0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have haM : a ≤ M0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hbM : b ≤ M0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have huM : u ≤ M0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hvM : v ≤ M0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hv'M : v' ≤ M0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have ha'M : a' ≤ M0 :=
    le_trans (le_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 4))) hv'M
  have hb'M : b' ≤ M0 :=
    le_trans (le_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 2 < 4))) hv'M
  have hu'M : u' ≤ M0 :=
    le_trans (le_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 3 < 4))) hv'M
  have hbz_uz : bz < uz := by
    simpa only [Nat.cast_one,
    Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl M0) (by decide : 1 < 10)
  have huz_vz : uz < vz := by
    simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl M0) (by decide : 10 < 11)
  have hlt_uz : ∀ {w : PAM M}, w ≤ M0 → w < uz := fun hw ↦
    lt_of_le_of_lt hw (lt_add_pos_pam M0 (by decide : 0 < 10))
  have hlt_vz : ∀ {w : PAM M}, w ≤ M0 → w < vz := fun hw ↦
    lt_trans (hlt_uz hw) huz_vz
  have hlt_bz : ∀ {w : PAM M}, w ≤ M0 → w < bz := fun hw ↦
    lt_of_le_of_lt hw (lt_succ_self_pam M0)
  have huzr : uz ≠ r := ne_of_gt (hlt_uz hrM)
  have huza : uz ≠ a := ne_of_gt (hlt_uz haM)
  have huzb : uz ≠ b := ne_of_gt (hlt_uz hbM)
  have huzu : uz ≠ u := ne_of_gt (hlt_uz huM)
  have huzv : uz ≠ v := ne_of_gt (hlt_uz hvM)
  have huza' : uz ≠ a' := ne_of_gt (hlt_uz ha'M)
  have huzb' : uz ≠ b' := ne_of_gt (hlt_uz hb'M)
  have hvzr : vz ≠ r := ne_of_gt (hlt_vz hrM)
  have hvza : vz ≠ a := ne_of_gt (hlt_vz haM)
  have hvzb : vz ≠ b := ne_of_gt (hlt_vz hbM)
  have hvzu : vz ≠ u := ne_of_gt (hlt_vz huM)
  have hvzv : vz ≠ v := ne_of_gt (hlt_vz hvM)
  have hvza' : vz ≠ a' := ne_of_gt (hlt_vz ha'M)
  have hvzb' : vz ≠ b' := ne_of_gt (hlt_vz hb'M)
  have huzvz : uz ≠ vz := ne_of_lt huz_vz
  have hbzr : bz ≠ r := ne_of_gt (hlt_bz hrM)
  have hbza : bz ≠ a := ne_of_gt (hlt_bz haM)
  have hbza' : bz ≠ a' := ne_of_gt (hlt_bz ha'M)
  have hbzuz : bz ≠ uz := ne_of_lt hbz_uz
  have hbzvz : bz ≠ vz := ne_of_lt (lt_trans hbz_uz huz_vz)
  have h1 : NDProvA Ax 0 (fIffA (foIsBisimVA r a b u v) (foIsBisimVA r a b uz vz)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_allCongr (ctxFreshA_zero b)
      (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
        (ndProvA_andCongr
          (left_all_alpha Ax r a b u v uz vz hru.symm hau.symm hbu.symm huv hrv.symm hbv.symm
            huzr huza huzb huzvz hvzr hvzb)
          (right_all_alpha Ax r a b u v uz vz hrv.symm hav.symm hbv.symm huv hru.symm hau.symm
            hvzr hvza hvzb huzvz huzr huza))))
  have h2 : NDProvA Ax 0 (fIffA (foIsBisimVA r a' b' uz vz) (foIsBisimVA r a' b' u' v')) :=
    ndProvA_allCongr (ctxFreshA_zero a') (ndProvA_allCongr (ctxFreshA_zero b')
      (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
        (ndProvA_andCongr
          (left_all_alpha Ax r a' b' uz vz u' v' huzr huza' huzb' huzvz hvzr hvzb'
            hru'.symm ha'u'.symm hb'u'.symm hu'v' hrv'.symm hb'v'.symm)
          (right_all_alpha Ax r a' b' uz vz u' v' hvzr hvza' hvzb' huzvz huzr huza'
            hrv'.symm ha'v'.symm hb'v'.symm hu'v' hru'.symm ha'u'.symm))))
  let body_b : PAM M → PAM M → PAM M := fun x y ↦
    fImpA (foPairInA r x y)
      (fAndA (fAllA uz (fImpA (foMemSA uz x) (fExA vz (fAndA (foMemSA vz y) (foPairInA r uz vz)))))
             (fAllA vz (fImpA (foMemSA vz y) (fExA uz (fAndA (foMemSA uz x) (foPairInA r uz vz))))))
  have h_b_aux : ∀ x y₁ y₂ : PAM M, x < uz → y₁ < uz → y₂ < uz →
      y₁ ≠ r → y₁ ≠ x → y₂ ≠ r → y₂ ≠ x →
      NDProvA Ax 0 (fIffA (fAllA y₁ (body_b x y₁)) (fAllA y₂ (body_b x y₂))) := by
    intro x y₁ y₂ hxuz hy1uz hy2uz hy1r hy1x hy2r hy2x
    have hx_lt_vz : x < vz := lt_trans hxuz huz_vz
    have hy1_lt_vz : y₁ < vz := lt_trans hy1uz huz_vz
    have hy2_lt_vz : y₂ < vz := lt_trans hy2uz huz_vz
    have hxuz' : x ≠ uz := ne_of_lt hxuz
    have hy1uz' : y₁ ≠ uz := ne_of_lt hy1uz
    have hy1vz' : y₁ ≠ vz := ne_of_lt hy1_lt_vz
    have hy2uz' : y₂ ≠ uz := ne_of_lt hy2uz
    have hy2vz' : y₂ ≠ vz := ne_of_lt hy2_lt_vz
    have hb1 : hasBoundA y₁ (body_b x y₁) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_imp, hasBoundA_and, hasBoundA_all, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hasBoundA_foPairInA_of_lt (le_trans (le_max_right x y₁) (le_max_right r (max x y₁))),
        ⟨hy1uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy1uz) (le_max_left uz x)),
          hy1vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₁),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy1uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hy1vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₁),
          hy1uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy1uz) (le_max_left uz x)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy1uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    have hb2 : hasBoundA y₂ (body_b x y₂) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_imp, hasBoundA_and, hasBoundA_all, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hasBoundA_foPairInA_of_lt (le_trans (le_max_right x y₂) (le_max_right r (max x y₂))),
        ⟨hy2uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy2uz) (le_max_left uz x)),
          hy2vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₂),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy2uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hy2vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₂),
          hy2uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy2uz) (le_max_left uz x)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy2uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    refine ndProvA_all_alpha_iff hb1 hb2 fun w hw1 hw2 ↦ ?_
    dsimp only [body_b] at hw1 hw2
    simp only [freshVarA_imp, freshVarA_and, freshVarA_all, freshVarA_ex, max_lt_iff] at hw1 hw2
    rcases hw1 with ⟨hw1_p1, ⟨_, hw1_m1, _, hw1_m2, hw1_p2⟩, _⟩
    rcases hw2 with ⟨hw2_p1, ⟨_, hw2_m1, _, hw2_m2, hw2_p2⟩, _⟩
    simp only [body_b, substA_imp, substA_and, substA_all, substA_ex, ite_eq_right hy1uz'.symm,
      ite_eq_right hy1vz'.symm,
      ite_eq_right hy2uz'.symm, ite_eq_right hy2vz'.symm]
    have s1 := ndProvA_substA_foPairInA Ax y₁ w r x y₁ hw1_p1
    have s2 := ndProvA_substA_foMemSA Ax y₁ w uz x hw1_m1
    have s3 := ndProvA_substA_foMemSA Ax y₁ w vz y₁ hw1_m2
    have s4 := ndProvA_substA_foPairInA Ax y₁ w r uz vz hw1_p2
    have t1 := ndProvA_substA_foPairInA Ax y₂ w r x y₂ hw2_p1
    have t2 := ndProvA_substA_foMemSA Ax y₂ w uz x hw2_m1
    have t3 := ndProvA_substA_foMemSA Ax y₂ w vz y₂ hw2_m2
    have t4 := ndProvA_substA_foPairInA Ax y₂ w r uz vz hw2_p2
    simp only [↓reduceIte, ite_eq_right hy1r.symm, ite_eq_right hy1x.symm, ite_eq_right hy1uz'.symm,
      ite_eq_right hy1vz'.symm] at s1 s2 s3 s4
    simp only [↓reduceIte, ite_eq_right hy2r.symm, ite_eq_right hy2x.symm, ite_eq_right hy2uz'.symm,
      ite_eq_right hy2vz'.symm] at t1 t2 t3 t4
    exact ndProvA_impCongr (ndProvA_iffTrans s1 (ndProvA_iffSym t1))
      (ndProvA_andCongr
        (ndProvA_allCongr (ctxFreshA_zero uz) (ndProvA_impCongr (ndProvA_iffTrans s2
          (ndProvA_iffSym t2))
          (ndProvA_exCongr (ctxFreshA_zero vz) (ndProvA_andCongr (ndProvA_iffTrans s3
            (ndProvA_iffSym t3))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4))))))
        (ndProvA_allCongr (ctxFreshA_zero vz) (ndProvA_impCongr (ndProvA_iffTrans s3
          (ndProvA_iffSym t3))
          (ndProvA_exCongr (ctxFreshA_zero uz) (ndProvA_andCongr (ndProvA_iffTrans s2
            (ndProvA_iffSym t2))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4)))))))
  have hb_mid1 : NDProvA Ax 0 (fIffA (foIsBisimVA r a b uz vz) (foIsBisimVA r a bz uz vz)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (h_b_aux a b bz (hlt_uz haM)
      (hlt_uz hbM) hbz_uz hrb.symm hab.symm hbzr hbza)
  have hb_mid2 : NDProvA Ax 0 (fIffA (foIsBisimVA r a' bz uz vz) (foIsBisimVA r a' b' uz vz)) :=
    ndProvA_allCongr (ctxFreshA_zero a') (h_b_aux a' bz b' (hlt_uz ha'M) hbz_uz
      (hlt_uz hb'M) hbzr hbza' hrb'.symm ha'b'.symm)
  have ha_mid : NDProvA Ax 0 (fIffA (foIsBisimVA r a bz uz vz) (foIsBisimVA r a' bz uz vz)) := by
    have ha_lt_bz : a < bz := hlt_bz haM
    have ha'_lt_bz : a' < bz := hlt_bz ha'M
    have ha_lt_uz : a < uz := hlt_uz haM
    have ha'_lt_uz : a' < uz := hlt_uz ha'M
    have hba1 : hasBoundA a (fAllA bz (body_b a bz)) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_all, hasBoundA_imp, hasBoundA_and, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hbza.symm,
        hasBoundA_foPairInA_of_lt (le_trans (le_max_left a bz) (le_max_right r (max a bz))),
        ⟨huza.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a),
          hvza.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha_lt_bz) (le_max_right vz bz)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hvza.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha_lt_bz) (le_max_right vz bz)),
          huza.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    have hba2 : hasBoundA a' (fAllA bz (body_b a' bz)) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_all, hasBoundA_imp, hasBoundA_and, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hbza'.symm,
        hasBoundA_foPairInA_of_lt (le_trans (le_max_left a' bz) (le_max_right r (max a' bz))),
        ⟨huza'.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a'),
          hvza'.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha'_lt_bz) (le_max_right vz bz)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha'_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hvza'.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha'_lt_bz) (le_max_right vz bz)),
          huza'.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a'),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha'_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    refine ndProvA_all_alpha_iff hba1 hba2 fun w hw1 hw2 ↦ ?_
    rw [freshVarA_all] at hw1 hw2
    simp only [freshVarA_imp, freshVarA_and, freshVarA_all, freshVarA_ex, max_lt_iff] at hw1 hw2
    rcases hw1 with ⟨_, hw1_p1, ⟨_, hw1_m1, _, hw1_m2, hw1_p2⟩, _⟩
    rcases hw2 with ⟨_, hw2_p1, ⟨_, hw2_m1, _, hw2_m2, hw2_p2⟩, _⟩
    simp only [substA_all, substA_imp, substA_and, substA_ex,
      ite_eq_right hbza, ite_eq_right huza, ite_eq_right hvza, ite_eq_right hbza',
        ite_eq_right huza', ite_eq_right hvza']
    have s1 := ndProvA_substA_foPairInA Ax a w r a bz hw1_p1
    have s2 := ndProvA_substA_foMemSA Ax a w uz a hw1_m1
    have s3 := ndProvA_substA_foMemSA Ax a w vz bz hw1_m2
    have s4 := ndProvA_substA_foPairInA Ax a w r uz vz hw1_p2
    have t1 := ndProvA_substA_foPairInA Ax a' w r a' bz hw2_p1
    have t2 := ndProvA_substA_foMemSA Ax a' w uz a' hw2_m1
    have t3 := ndProvA_substA_foMemSA Ax a' w vz bz hw2_m2
    have t4 := ndProvA_substA_foPairInA Ax a' w r uz vz hw2_p2
    simp only [↓reduceIte, ite_eq_right hra, ite_eq_right hbza, ite_eq_right huza,
      ite_eq_right hvza] at s1 s2 s3 s4
    simp only [↓reduceIte, ite_eq_right hra', ite_eq_right hbza', ite_eq_right huza',
      ite_eq_right hvza'] at t1 t2 t3 t4
    exact ndProvA_allCongr (ctxFreshA_zero bz) (ndProvA_impCongr (ndProvA_iffTrans s1
      (ndProvA_iffSym t1))
      (ndProvA_andCongr
        (ndProvA_allCongr (ctxFreshA_zero uz) (ndProvA_impCongr (ndProvA_iffTrans s2
          (ndProvA_iffSym t2))
          (ndProvA_exCongr (ctxFreshA_zero vz) (ndProvA_andCongr (ndProvA_iffTrans s3
            (ndProvA_iffSym t3))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4))))))
        (ndProvA_allCongr (ctxFreshA_zero vz) (ndProvA_impCongr (ndProvA_iffTrans s3
          (ndProvA_iffSym t3))
          (ndProvA_exCongr (ctxFreshA_zero uz) (ndProvA_andCongr (ndProvA_iffTrans s2
            (ndProvA_iffSym t2))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4))))))))
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans hb_mid1 (ndProvA_iffTrans ha_mid
    (ndProvA_iffTrans hb_mid2 h2)))

theorem ndProvA_foIsBisimA_rename (Ax : PAM M → Prop) (r r₀ : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foIsBisimA r₀)) (foIsBisimA (rEval r r₀))) := by
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foIsBisimA r₀))
      (foIsBisimVA (rEval r r₀) (rEval r (r₀ + 1)) (rEval r (r₀ + 2)) (rEval r (r₀ +
        3)) (rEval r (r₀ + 4)))) := by
    simp only [foIsBisimA, foIsBisimVA, renameA_all, renameA_imp, renameA_and, renameA_ex]
    exact ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_allCongr (ctxFreshA_zero _)
      (ndProvA_impCongr (ndProvA_foPairInA_rename Ax r r₀ _ _)
        (ndProvA_andCongr
          (ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_impCongr (ndProvA_foMemSA_rename Ax r _ _)
            (ndProvA_exCongr (ctxFreshA_zero _) (ndProvA_andCongr (ndProvA_foMemSA_rename Ax r _ _)
              (ndProvA_foPairInA_rename Ax r r₀ _ _)))))
          (ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_impCongr (ndProvA_foMemSA_rename Ax r _ _)
            (ndProvA_exCongr (ctxFreshA_zero _) (ndProvA_andCongr (ndProvA_foMemSA_rename Ax r _ _)
              (ndProvA_foPairInA_rename Ax r r₀ _ _))))))))
  have hinj := rEval_inj r
  refine ndProvA_iffTrans h1 (foIsBisimVA_any_iff Ax (rEval r r₀) (rEval r (r₀ + 1))
    (rEval r (r₀ + 2)) (rEval r (r₀ + 3)) (rEval r (r₀ + 4))
    (hinj.ne (ne_of_lt (lt_succ_self_pam r₀)))
    (hinj.ne (ne_of_lt (lt_add_pos_pam r₀ (by decide : 0 < 2))))
    (hinj.ne (ne_of_lt (lt_add_pos_pam r₀ (by decide : 0 < 3))))
    (hinj.ne (ne_of_lt (lt_add_pos_pam r₀ (by decide : 0 < 4))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by
      decide : 1 < 2))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by
      decide : 1 < 3))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by
      decide : 1 < 4))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by decide : 2 < 3))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by decide : 2 < 4))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by decide : 3 < 4)))))

private theorem hasBoundA_foIsBisimA_of_le {v r : PAM M} (hv : v ≤ r) :
    hasBoundA v (foIsBisimA r) = 0 := by
  have h1 : v < r + 1 := lt_of_le_of_lt hv (lt_succ_self_pam r)
  have h2 : v < r + 2 := lt_of_le_of_lt hv (lt_add_pos_pam r (by decide : 0 < 2))
  have h3 : v < r + 3 := lt_of_le_of_lt hv (lt_add_pos_pam r (by decide : 0 < 3))
  have h4 : v < r + 4 := lt_of_le_of_lt hv (lt_add_pos_pam r (by decide : 0 < 4))
  simp [foIsBisimA, foIsBisimVA, hasBoundA_all, hasBoundA_imp, hasBoundA_and, hasBoundA_ex,
    ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4,
    hasBoundA_foPairInA_of_lt (le_trans hv (le_max_left _ _)),
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt h3) (le_max_left _ _)),
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt h4) (le_max_left _ _))]

private theorem ndProvA_substA_foIsBisimA (Ax : PAM M → Prop) (u v r : PAM M)
    (hv : freshVarA (foIsBisimA r) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foIsBisimA r)) (foIsBisimA (if r = u then v else r))) := by
  by_cases hur : u = r
  · subst hur
    let a := u + 1; let b := u + 2; let x := u + 3; let y := u + 4
    have hua : a ≠ u := ne_of_gt (lt_succ_self_pam u)
    have hub : b ≠ u := ne_of_gt (lt_add_pos_pam u (by decide : 0 < 2))
    have hux : x ≠ u := ne_of_gt (lt_add_pos_pam u (by decide : 0 < 3))
    have huy : y ≠ u := ne_of_gt (lt_add_pos_pam u (by decide : 0 < 4))
    have hfr_p1 : freshVarA (foPairInA u a b) < v := by
      have hle : freshVarA (foPairInA u a b) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact lt_of_le_of_lt hle hv
    have hfr_m1 : freshVarA (foMemSA x a) < v := by
      have hle : freshVarA (foMemSA x a) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact lt_of_le_of_lt hle hv
    have hfr_m2 : freshVarA (foMemSA y b) < v := by
      have hle : freshVarA (foMemSA y b) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact lt_of_le_of_lt hle hv
    have hfr_p2 : freshVarA (foPairInA u x y) < v := by
      have hle : freshVarA (foPairInA u x y) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and,
          freshVarA_ex]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_max_right _ _)))))))
      exact lt_of_le_of_lt hle hv
    have hva : v ≠ a := by
      have hla : a < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all]
        exact lt_of_lt_of_le (lt_succ_self_pam a) (le_max_left _ _)
      exact ne_of_gt (lt_trans hla hv)
    have hvb : v ≠ b := by
      have hlb : b < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all]
        exact lt_of_lt_of_le (lt_succ_self_pam b) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact ne_of_gt (lt_trans hlb hv)
    have hvx : v ≠ x := by
      have hlx : x < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact lt_of_lt_of_le (lt_succ_self_pam x) (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact ne_of_gt (lt_trans hlx hv)
    have hvy : v ≠ y := by
      have hly : y < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact lt_of_lt_of_le (lt_succ_self_pam y) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact ne_of_gt (lt_trans hly hv)
    have hs1 : NDProvA Ax 0 (fIffA (substA u v (foPairInA u a b)) (foPairInA v a b)) := by
      simpa only [↓reduceIte, ite_eq_right hua,
        ite_eq_right hub] using ndProvA_substA_foPairInA Ax u v u a b hfr_p1
    have hs2 : NDProvA Ax 0 (fIffA (substA u v (foMemSA x a)) (foMemSA x a)) := by
      simpa only [ite_eq_right hux, ite_eq_right hua] using ndProvA_substA_foMemSA Ax u v x a hfr_m1
    have hs3 : NDProvA Ax 0 (fIffA (substA u v (foMemSA y b)) (foMemSA y b)) := by
      simpa only [ite_eq_right huy, ite_eq_right hub] using ndProvA_substA_foMemSA Ax u v y b hfr_m2
    have hs4 : NDProvA Ax 0 (fIffA (substA u v (foPairInA u x y)) (foPairInA v x y)) := by
      simpa only [↓reduceIte, ite_eq_right hux,
        ite_eq_right huy] using ndProvA_substA_foPairInA Ax u v u x y hfr_p2
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foIsBisimA u)) (foIsBisimVA v a b x y)) := by
      rw [show foIsBisimA u = foIsBisimVA u a b x y from rfl]
      simp only [foIsBisimVA, substA_all, substA_imp, substA_and, substA_ex,
        ite_eq_right hua, ite_eq_right hub, ite_eq_right hux, ite_eq_right huy]
      exact ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_allCongr (ctxFreshA_zero b)
        (ndProvA_impCongr hs1 (ndProvA_andCongr
          (ndProvA_allCongr (ctxFreshA_zero x) (ndProvA_impCongr hs2
            (ndProvA_exCongr (ctxFreshA_zero y) (ndProvA_andCongr hs3 hs4))))
          (ndProvA_allCongr (ctxFreshA_zero y) (ndProvA_impCongr hs3
            (ndProvA_exCongr (ctxFreshA_zero x) (ndProvA_andCongr hs2 hs4)))))))
    have hab' : a ≠ b :=
      ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by
      decide : 1 < 2))
    have hax' : a ≠ x :=
      ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by
      decide : 1 < 3))
    have hay' : a ≠ y :=
      ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by
      decide : 1 < 4))
    have hbx' : b ≠ x :=
      ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by decide : 2 < 3))
    have hby' : b ≠ y :=
      ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by decide : 2 < 4))
    have hxy' : x ≠ y :=
      ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by decide : 3 < 4))
    rw [ite_eq_left rfl]
    exact ndProvA_iffTrans hstep
      (foIsBisimVA_any_iff Ax v a b x y hva hvb hvx hvy hab' hax' hay' hbx' hby' hxy')
  · have hf : hasFreeA u (foIsBisimA r) = 0 := by
      simp only [hasFreeA_foIsBisimA, bEqA_zero_iff]
      exact hur
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right (Ne.symm hur)]
    exact ndProvA_iffRefl Ax 0 _

private theorem foBisimA_any_iff (Ax : PAM M → Prop) (r x y : PAM M) (hrx : r ≠ x) (hry : r ≠ y) :
    NDProvA Ax 0 (fIffA (fExA r (fAndA (foIsBisimA r) (foPairInA r x y))) (foBisimA x y)) := by
  let r' := max x y + 1
  have hr'x : r' ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hr'y : r' ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have hbL : hasBoundA r (fAndA (foIsBisimA r) (foPairInA r x y)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foIsBisimA_of_le (le_refl r),
      hasBoundA_foPairInA_of_lt (le_max_left r (max x y))]
  have hbR : hasBoundA r' (fAndA (foIsBisimA r') (foPairInA r' x y)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foIsBisimA_of_le (le_refl r'),
      hasBoundA_foPairInA_of_lt (le_max_left r' (max x y))]
  refine ndProvA_ex_alpha_iff hbL hbR fun w hw1 hw2 ↦ ?_
  rw [freshVarA_and] at hw1 hw2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foIsBisimA Ax r w r (lt_of_le_of_lt (le_max_left _ _) hw1)
  have h2 := ndProvA_substA_foPairInA Ax r w r x y (lt_of_le_of_lt (le_max_right _ _) hw1)
  have h3 := ndProvA_substA_foIsBisimA Ax r' w r' (lt_of_le_of_lt (le_max_left _ _) hw2)
  have h4 := ndProvA_substA_foPairInA Ax r' w r' x y (lt_of_le_of_lt (le_max_right _ _) hw2)
  simp only [↓reduceIte, ite_eq_right hrx.symm, ite_eq_right hry.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hr'x.symm, ite_eq_right hr'y.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

theorem ndProvA_foBisimA_rename (Ax : PAM M → Prop) (r x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foBisimA x y)) (foBisimA (rEval r x) (rEval r y))) := by
  let r₀ := max x y + 1
  have hrx : r₀ ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hry : r₀ ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foBisimA x y))
      (fExA (rEval r r₀) (fAndA (foIsBisimA (rEval r r₀)) (foPairInA (rEval r r₀) (rEval r x)
        (rEval r y))))) := by
    simp only [foBisimA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foIsBisimA_rename Ax r r₀) (ndProvA_foPairInA_rename Ax r r₀ x y))
  exact ndProvA_iffTrans h1 (foBisimA_any_iff Ax (rEval r r₀) (rEval r x) (rEval r y)
    ((rEval_inj r).ne hrx) ((rEval_inj r).ne hry))

private theorem hasBoundA_foBisimA_of_le {v x y : PAM M} (hv : v ≤ max x y) :
    hasBoundA v (foBisimA x y) = 0 := by
  let r := max x y + 1
  have hvr : v < r := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvr,
    hasBoundA_foIsBisimA_of_le (le_of_lt hvr),
    hasBoundA_foPairInA_of_lt (le_trans hv (le_max_right r (max x y)))]

private theorem ndProvA_substA_foBisimA (Ax : PAM M → Prop) (u v x y : PAM M)
    (hv : freshVarA (foBisimA x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foBisimA x y))
      (foBisimA (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = x ∨ u = y
  · have hle : u ≤ max x y := hu.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
    let r := max x y + 1
    have hur : r ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hrx : x < r := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
    have hry : y < r := lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)
    have hfr_i : freshVarA (foIsBisimA r) ≤ freshVarA (foBisimA x y) := by
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfr_p : freshVarA (foPairInA r x y) ≤ freshVarA (foBisimA x y) := by
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hr_lt : r < freshVarA (foBisimA x y) := by
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl,
        freshVarA_ex]
      exact lt_of_lt_of_le (lt_succ_self_pam r) (le_max_left _ _)
    have hvr : r ≠ v := ne_of_lt (lt_trans hr_lt hv)
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foBisimA x y))
        (fExA r (fAndA (foIsBisimA r) (foPairInA r (if x = u then v else x) (if y =
          u then v else y))))) := by
      have hs1 : NDProvA Ax 0 (fIffA (substA u v (foIsBisimA r)) (foIsBisimA r)) := by
        simpa only [ite_eq_right hur] using ndProvA_substA_foIsBisimA Ax u v r
          (lt_of_le_of_lt hfr_i hv)
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foPairInA r x y))
          (foPairInA r (if x = u then v else x) (if y = u then v else y))) := by
        simpa only [ite_eq_right hur] using ndProvA_substA_foPairInA Ax u v r x y
          (lt_of_le_of_lt hfr_p hv)
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl]
      rw [substA_ex, ite_eq_right hur, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero r) (ndProvA_andCongr hs1 hs2)
    refine ndProvA_iffTrans hstep (foBisimA_any_iff Ax r _ _ ?_ ?_)
    · split_ifs <;> [exact hvr; exact ne_of_gt hrx]
    · split_ifs <;> [exact hvr; exact ne_of_gt hry]
  · push Not at hu
    have hf : hasFreeA u (foBisimA x y) = 0 := by
      simp [hasFreeA_foBisimA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem foMemQA_any_iff (Ax : PAM M → Prop) (u x y : PAM M) (hux : u ≠ x) (huy : u ≠ y) :
    NDProvA Ax 0 (fIffA (fExA u (fAndA (foMemSA u y) (foBisimA x u))) (foMemQA x y)) := by
  let u' := max x y + 1
  have hu'x : u' ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hu'y : u' ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have hbL : hasBoundA u (fAndA (foMemSA u y) (foBisimA x u)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u y),
      hasBoundA_foBisimA_of_le (le_max_right x u)]
  have hbR : hasBoundA u' (fAndA (foMemSA u' y) (foBisimA x u')) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u' y),
      hasBoundA_foBisimA_of_le (le_max_right x u')]
  refine ndProvA_ex_alpha_iff hbL hbR fun w hw1 hw2 ↦ ?_
  rw [freshVarA_and] at hw1 hw2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foMemSA Ax u w u y (lt_of_le_of_lt (le_max_left _ _) hw1)
  have h2 := ndProvA_substA_foBisimA Ax u w x u (lt_of_le_of_lt (le_max_right _ _) hw1)
  have h3 := ndProvA_substA_foMemSA Ax u' w u' y (lt_of_le_of_lt (le_max_left _ _) hw2)
  have h4 := ndProvA_substA_foBisimA Ax u' w x u' (lt_of_le_of_lt (le_max_right _ _) hw2)
  simp only [↓reduceIte, ite_eq_right huy.symm, ite_eq_right hux.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hu'y.symm, ite_eq_right hu'x.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

theorem ndProvA_foMemQA_rename (Ax : PAM M → Prop) (r x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foMemQA x y)) (foMemQA (rEval r x) (rEval r y))) := by
  let u := max x y + 1
  have hux : u ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have huy : u ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foMemQA x y))
      (fExA (rEval r u) (fAndA (foMemSA (rEval r u) (rEval r y)) (foBisimA (rEval r x)
        (rEval r u))))) := by
    simp only [foMemQA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foMemSA_rename Ax r u y) (ndProvA_foBisimA_rename Ax r x u))
  exact ndProvA_iffTrans h1 (foMemQA_any_iff Ax (rEval r u) (rEval r x) (rEval r y)
    ((rEval_inj r).ne hux) ((rEval_inj r).ne huy))

end BisimRename

section BisimKitLift

variable {M : Type} [PAStructure M] [PAModel M]

private theorem foFormulaToA_not (φ : FOFormula) :
    foFormulaToA (FOFormula.not φ) = (fNegA (foFormulaToA φ) : PAM M) := rfl

private theorem foFormulaToA_and (φ ψ : FOFormula) :
    foFormulaToA (FOFormula.and φ ψ) = (fAndA (foFormulaToA φ) (foFormulaToA ψ) : PAM M) := rfl

private theorem foFormulaToA_or (φ ψ : FOFormula) :
    foFormulaToA (FOFormula.or φ ψ) = (fOrA (foFormulaToA φ) (foFormulaToA ψ) : PAM M) := rfl

private theorem foFormulaToA_iff (φ ψ : FOFormula) :
    foFormulaToA (FOFormula.iff φ ψ) = (fIffA (foFormulaToA φ) (foFormulaToA ψ) : PAM M) := rfl

private theorem foFormulaToA_ex (x : ℕ) (φ : FOFormula) :
    foFormulaToA (FOFormula.ex x φ) = (fExA (x : PAM M) (foFormulaToA φ) : PAM M) := rfl

private theorem foFormulaToA_foEmpty (e : ℕ) :
    foFormulaToA (foEmpty e) = (foEmptyA (e : PAM M) : PAM M) := by
  simp only [foEmpty, foEmptyA, foFormulaToA, FOFormula.not, fNegA, Nat.cast_add, Nat.cast_one]

private theorem foFormulaToA_foSingM (w x : ℕ) :
    foFormulaToA (foSingM w x) = (foSingMA (w : PAM M) (x : PAM M) : PAM M) := by
  simp only [foSingM, foSingMA, foFormulaToA, FOFormula.iff, FOFormula.and, FOFormula.not,
    fIffA, fAndA, fNegA, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foPairM (p x y : ℕ) :
    foFormulaToA (foPairM p x y) = (foPairMA (p : PAM M) (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foPairM, foPairMA, foFormulaToA, FOFormula.iff, FOFormula.and, FOFormula.or,
    FOFormula.not,
    fIffA, fAndA, fOrA, fNegA, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foKPairM (p x y : ℕ) :
    foFormulaToA (foKPairM p x y) = (foKPairMA (p : PAM M) (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foKPairM, foKPairMA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foSingM, foFormulaToA_foPairM, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foMemS (x y : ℕ) :
    foFormulaToA (foMemS x y) = (foMemSA (x : PAM M) (y : PAM M) : PAM M) := by
  rw [foMemS, foMemSA, foFormulaToA_ex, foFormulaToA_and, foFormulaToA_foSingM]
  simp only [foFormulaToA, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foPairIn (r a b : ℕ) :
    foFormulaToA (foPairIn r a b) = (foPairInA (r : PAM M) (a : PAM M) (b : PAM M) : PAM M) := by
  simp only [foPairIn, foPairInA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foKPairM, foFormulaToA_foMemS, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foIsBisimV (r a b u v : ℕ) :
    foFormulaToA (foIsBisimV r a b u v) =
      (foIsBisimVA (r : PAM M) (a : PAM M) (b : PAM M) (u : PAM M) (v : PAM M) : PAM M) := by
  simp only [foIsBisimV, foIsBisimVA,
    foFormulaToA_foPairIn, foFormulaToA_foMemS, foFormulaToA,
    FOFormula.ex, FOFormula.and, FOFormula.not, fExA, fAndA, fNegA]

private theorem foFormulaToA_foIsBisim (r : ℕ) :
    foFormulaToA (foIsBisim r) = (foIsBisimA (r : PAM M) : PAM M) := by
  simp only [foIsBisim, foIsBisimA, foFormulaToA_foIsBisimV, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]

private theorem foFormulaToA_foBisim (x y : ℕ) :
    foFormulaToA (foBisim x y) = (foBisimA (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foBisim, foBisimA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foIsBisim, foFormulaToA_foPairIn, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foMemQ (x y : ℕ) :
    foFormulaToA (foMemQ x y) = (foMemQA (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foMemQ, foMemQA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foMemS, foFormulaToA_foBisim, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem rEval_swap1 (a b v : PAM M) :
    rEval (rSwapsA (fConsA (mPair a b) 0)) v = swap1A a b v := by
  simp [rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair]

private theorem rename_swap1 (a b φ : PAM M) (hd : NDProvA (CGB2AxNoPredA (M := M)) 0 φ) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (renameA (rSwapsA (fConsA (mPair a b) 0)) φ) := by
  simpa using ndProvA_rename_cgb2NoPred (rSwapsA (fConsA (mPair a b) 0)) 0 φ hd

private theorem rEval_blockSwap3_lt {K : PAM M} (h3 : (3 : PAM M) ≤ K) {v : PAM M} (hv : v < 3) :
    rEval (rBlockSwapA 3 0 K) v = K + v := by
  rw [rEval_rBlockSwapA, blockSwapA, ite_eq_left (by simpa only [zero_add] using h3),
    ite_eq_left ⟨zero_le_pam v, by simpa only [zero_add] using hv⟩]
  have hv0 : v - 0 = v := by simpa only [add_zero] using add_sub_cancel_right_pam v 0
  rw [hv0]

private theorem rEval_blockSwap2_lt {K : PAM M} (h2 : (2 : PAM M) ≤ K) {v : PAM M} (hv : v < 2) :
    rEval (rBlockSwapA 2 0 K) v = K + v := by
  rw [rEval_rBlockSwapA, blockSwapA, ite_eq_left (by simpa only [zero_add] using h2),
    ite_eq_left ⟨zero_le_pam v, by simpa only [zero_add] using hv⟩]
  have hv0 : v - 0 = v := by simpa only [add_zero] using add_sub_cancel_right_pam v 0
  rw [hv0]

private theorem swap1A_self_left (a b : PAM M) : swap1A a b a = b := by simp [swap1A]

private theorem swap1A_ne {a b v : PAM M} (h1 : v ≠ a) (h2 : v ≠ b) : swap1A a b v = v := by
  simp [swap1A, h1, h2]

theorem foBisimA_refl (x : PAM M) : NDProvA (CGB2AxNoPredA (M := M)) 0 (foBisimA x x) := by
  have h0 : NDProvA (CGB2AxNoPredA (M := M)) 0 (foBisimA (0 : PAM M) 0) := by
    simpa only [ctxToA, foFormulaToA_foBisim, Nat.cast_zero] using
      nd_cgb2_to_ndProvA (M := M) ((bisimKit SOps.sOpsKit).refl [] 0)
  have hr := rename_swap1 0 x (foBisimA 0 0) h0
  have heq := ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) (rSwapsA (fConsA (mPair 0 x) 0)) 0 0
  rw [rEval_swap1, swap1A_self_left] at heq
  exact ndProvA_impE (ndProvA_iffE1 heq) hr

private theorem rename_01_to_xy {P : PAM M → PAM M → PAM M}
    (hRen : ∀ r x y : PAM M,
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (renameA r (P x y)) (P (rEval r x) (rEval r y))))
    (h01 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P 0 1)) (x y : PAM M) (hxy : x ≠ y) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (P x y) := by
  let K := max x y + 10
  have h2K : (2 : PAM M) ≤ K :=
    le_trans (by simpa only [Nat.cast_ofNat] using natCast_le_iff.mpr (by decide : 2 ≤ 10))
      (by simpa only [zero_add] using add_le_add_pam (zero_le_pam (max x y)) (le_refl (10 : PAM M)))
  have hKx : K ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
  have hKy : K ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
  have hK1x : K + 1 ≠ x :=
    ne_of_gt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _
    (by decide : 0 < 10))) (le_of_lt (lt_succ_self_pam K)))
  have hK1y : K + 1 ≠ y :=
    ne_of_gt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_add_pos_pam _
    (by decide : 0 < 10))) (le_of_lt (lt_succ_self_pam K)))
  have hKK1 : K ≠ K + 1 := ne_of_lt (lt_succ_self_pam K)
  have s0 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P K (K + 1)) := by
    have hr := ndProvA_rename_cgb2NoPred (rBlockSwapA 2 0 K) 0 (P 0 1) h01
    rw [ctxMapRenameA_zero] at hr
    have he := hRen (rBlockSwapA 2 0 K) 0 1
    have hv0 : rEval (rBlockSwapA 2 0 K) 0 = K := by
      have h :=
        rEval_blockSwap2_lt h2K
        (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 2))
      rwa [add_zero] at h
    have hv1 : rEval (rBlockSwapA 2 0 K) 1 = K + 1 :=
      rEval_blockSwap2_lt h2K
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 2))
    rw [hv0, hv1] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P x (K + 1)) := by
    have hr := rename_swap1 K x (P K (K + 1)) s0
    have he := hRen (rSwapsA (fConsA (mPair K x) 0)) K (K + 1)
    rw [rEval_swap1, swap1A_self_left, rEval_swap1, swap1A_ne hKK1.symm hK1x] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s2 := rename_swap1 (K + 1) y (P x (K + 1)) s1
  have he2 := hRen (rSwapsA (fConsA (mPair (K + 1) y) 0)) x (K + 1)
  rw [rEval_swap1, swap1A_ne hK1x.symm hxy, rEval_swap1, swap1A_self_left] at he2
  exact ndProvA_impE (ndProvA_iffE1 he2) s2

private theorem rename_012_to_xyz {P : PAM M → PAM M → PAM M → PAM M}
    (hRen : ∀ r x y z : PAM M,
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (renameA r (P x y z)) (P (rEval r x) (rEval r y)
      (rEval r z))))
    (h012 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P 0 1 2))
    (x y z : PAM M) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (P x y z) := by
  let K := max x (max y z) + 10
  have h3K : (3 : PAM M) ≤ K :=
    le_trans (by simpa only [Nat.cast_ofNat] using natCast_le_iff.mpr (by decide : 3 ≤ 10))
      (by
        simpa only [zero_add] using add_le_add_pam (zero_le_pam (max x (max y z)))
          (le_refl (10 : PAM M)))
  have hKx : K ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
  have hKy : K ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide : 0 < 10)))
  have hKz : K ≠ z :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide : 0 < 10)))
  have hK1x : K + 1 ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
    (lt_succ_self_pam K))
  have hK1y : K + 1 ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_succ_self_pam K))
  have hK1z : K + 1 ≠ z :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_succ_self_pam K))
  have hK2x : K + 2 ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
    (lt_add_pos_pam K (by decide : 0 < 2)))
  have hK2y : K + 2 ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_add_pos_pam K (by decide : 0 < 2)))
  have hK2z : K + 2 ≠ z :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_add_pos_pam K (by decide : 0 < 2)))
  have hKK1 : K ≠ K + 1 := ne_of_lt (lt_succ_self_pam K)
  have hKK2 : K ≠ K + 2 := ne_of_lt (lt_add_pos_pam K (by decide : 0 < 2))
  have hK1K2 : K + 1 ≠ K + 2 :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl K) (by
    decide : 1 < 2))
  have s0 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P K (K + 1) (K + 2)) := by
    have hr := ndProvA_rename_cgb2NoPred (rBlockSwapA 3 0 K) 0 (P 0 1 2) h012
    rw [ctxMapRenameA_zero] at hr
    have he := hRen (rBlockSwapA 3 0 K) 0 1 2
    have hv0 : rEval (rBlockSwapA 3 0 K) 0 = K := by
      have h :=
        rEval_blockSwap3_lt h3K
        (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 3))
      rwa [add_zero] at h
    have hv1 : rEval (rBlockSwapA 3 0 K) 1 = K + 1 :=
      rEval_blockSwap3_lt h3K
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 3))
    have hv2 : rEval (rBlockSwapA 3 0 K) 2 = K + 2 :=
      rEval_blockSwap3_lt h3K
        (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 3))
    rw [hv0, hv1, hv2] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P x (K + 1) (K + 2)) := by
    have hr := rename_swap1 K x (P K (K + 1) (K + 2)) s0
    have he := hRen (rSwapsA (fConsA (mPair K x) 0)) K (K + 1) (K + 2)
    rw [rEval_swap1, swap1A_self_left, rEval_swap1, swap1A_ne hKK1.symm hK1x,
      rEval_swap1, swap1A_ne hKK2.symm hK2x] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s2 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P x y (K + 2)) := by
    have hr := rename_swap1 (K + 1) y (P x (K + 1) (K + 2)) s1
    have he := hRen (rSwapsA (fConsA (mPair (K + 1) y) 0)) x (K + 1) (K + 2)
    rw [rEval_swap1, swap1A_ne hK1x.symm hxy, rEval_swap1, swap1A_self_left,
      rEval_swap1, swap1A_ne hK1K2.symm hK2y] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s3 := rename_swap1 (K + 2) z (P x y (K + 2)) s2
  have he3 := hRen (rSwapsA (fConsA (mPair (K + 2) z) 0)) x y (K + 2)
  rw [rEval_swap1, swap1A_ne hK2x.symm hxz, rEval_swap1, swap1A_ne hK2y.symm hyz,
    rEval_swap1, swap1A_self_left] at he3
  exact ndProvA_impE (ndProvA_iffE1 he3) s3

theorem foBisimA_symm (x y : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (foBisimA y x)) := by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_hyp (ctxMemA_head _ 0))
  · have h01 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (foBisimA 1 0)) := by
      have d :=
        nd_cgb2_to_ndProvA (M := M) (ND.impI ((bisimKit SOps.sOpsKit).symm
        [foBisim 0 1] 0 1 ND.hyp0))
      simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, Nat.cast_zero, Nat.cast_one] using d
    refine rename_01_to_xy (P := fun a b ↦ fImpA (foBisimA a b) (foBisimA b a)) (fun r a b ↦
      ?_) h01 x y hxy
    rw [renameA_imp]
    exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b) (ndProvA_foBisimA_rename _ r b a)

theorem foBisimA_b7 (x y : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fExA x (foBisimA x y)) := by
  by_cases hxy : x = y
  · subst hxy
    refine ndProvA_exI (hasBoundA_foBisimA_of_le (le_max_left x x)) (hasBoundA_foBisimA_of_le
      (le_max_left x x)) ?_
    rw [substA_self]
    exact foBisimA_refl x
  · have h01 :
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (fEqA 0 1) (fIffA (foBisimA 0 1) (foBisimA 1 1))) :=
      by
      have d :=
        nd_cgb2_to_ndProvA (M := M) (ND.impI ((bisimKit SOps.sOpsKit).bisim_congr
        [.eq 0 1] 0 1 1 1 ND.hyp0 (.eqRefl 1)))
      rw [ctxToA, foFormulaToA, foFormulaToA_iff, foFormulaToA_foBisim, foFormulaToA_foBisim] at d
      dsimp only [foFormulaToA] at d
      simpa only [Nat.cast_zero, Nat.cast_one] using d
    have hcongr :
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (fEqA x y) (fIffA (foBisimA x y) (foBisimA y y))) :=
      by
      refine rename_01_to_xy (P := fun a b ↦ fImpA (fEqA a b) (fIffA (foBisimA a b) (foBisimA b b)))
        (fun r a b ↦ ?_) h01 x y hxy
      rw [renameA_imp, renameA_eq, renameA_iff]
      exact ndProvA_impCongr (ndProvA_iffRefl _ 0 _)
        (ndProvA_iffCongr (ndProvA_foBisimA_rename _ r a b) (ndProvA_foBisimA_rename _ r b b))
    have hbody : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (fEqA x y) 0) (fExA x (foBisimA x y)) :=
      by
      have heqv :=
        ndProvA_impE (ndProvA_weaken_nil (fConsA (fEqA x y) 0) hcongr) (ndProvA_hyp
        (ctxMemA_head _ 0))
      have hb : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (fEqA x y) 0) (foBisimA x y) :=
        ndProvA_impE (ndProvA_iffE2 heqv) (ndProvA_weaken_nil _ (foBisimA_refl y))
      refine ndProvA_exI (hasBoundA_foBisimA_of_le (le_max_left _ _)) (hasBoundA_foBisimA_of_le
        (le_max_left _ _)) ?_
      rwa [substA_self]
    have hfx : hasFreeA x (fExA x (foBisimA x y)) = 0 := by
      simp [hasFreeA_ex, (bEqA_eq_one_iff x x).mpr rfl, bNotA, bAndA]
    exact ndProvA_exE (ctxFreshA_zero x) hfx (ndProvA_b7 _ 0 x y) hbody

theorem foBisimA_trans (x y z : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (fImpA (foBisimA x z)
      (foBisimA y z))) := by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · by_cases hyz : y = z
    · subst hyz; exact ndProvA_impI (ndProvA_impI (ndProvA_weaken_nil _ (foBisimA_refl y)))
    · by_cases hxz : x = z
      · subst hxz
        refine ndProvA_impI (ndProvA_impI ?_)
        exact ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm x y)) (ndProvA_hyp (ctxMemA_tail
          (ctxMemA_head _ 0)))
      · have h012 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foBisimA 0 2)
          (foBisimA 1 2))) := by
          have d := nd_cgb2_to_ndProvA (M := M) (ND.impI (ND.impI
            ((bisimKit SOps.sOpsKit).trans [foBisim 0 2, foBisim 0 1] 1 0 2
              ((bisimKit SOps.sOpsKit).symm [foBisim 0 2, foBisim 0 1] 0 1 ND.hyp1) ND.hyp0)))
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] using d
        refine rename_012_to_xyz (P := fun a b c ↦
          fImpA (foBisimA a b) (fImpA (foBisimA a c) (foBisimA b c)))
          (fun r a b c ↦ ?_) h012 x y z hxy hxz hyz
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foBisimA_rename _ r a c) (ndProvA_foBisimA_rename _ r b c))

theorem foMemQA_congrL (x y z : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (fImpA (foMemQA x z) (foMemQA y z))) :=
      by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · by_cases hxz : x = z
    · subst hxz
      have h01 :
        NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 0)
        (foMemQA 1 0))) := by
        have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 0).imp (foMemQ 1 0))) :=
          ND.impI (ND.impI (memQ_congrL (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
        have d := nd_cgb2_to_ndProvA (M := M) d0
        simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ, Nat.cast_zero,
          Nat.cast_one] using d
      refine rename_01_to_xy (P := fun a b ↦
        fImpA (foBisimA a b) (fImpA (foMemQA a a) (foMemQA b a)))
        (fun r a b ↦ ?_) h01 x y hxy
      rw [renameA_imp, renameA_imp]
      exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
        (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a a) (ndProvA_foMemQA_rename _ r b a))
    · by_cases hyz : y = z
      · subst hyz
        have h01 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 1)
          (foMemQA 1 1))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 1).imp (foMemQ 1 1))) :=
            ND.impI (ND.impI (memQ_congrL (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one] using d
        refine rename_01_to_xy (P := fun a b ↦
          fImpA (foBisimA a b) (fImpA (foMemQA a b) (foMemQA b b)))
          (fun r a b ↦ ?_) h01 x y hxy
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a b) (ndProvA_foMemQA_rename _ r b b))
      · have h012 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 2)
          (foMemQA 1 2))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 2).imp (foMemQ 1 2))) :=
            ND.impI (ND.impI (memQ_congrL (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using d
        refine rename_012_to_xyz (P := fun a b c ↦
          fImpA (foBisimA a b) (fImpA (foMemQA a c) (foMemQA b c)))
          (fun r a b c ↦ ?_) h012 x y z hxy hxz hyz
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a c) (ndProvA_foMemQA_rename _ r b c))

theorem foMemQA_congrR (x y z : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (fImpA (foMemQA z x) (foMemQA z y))) :=
      by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · by_cases hzx : z = x
    · subst hzx
      have h01 :
        NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 0)
        (foMemQA 0 1))) := by
        have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 0).imp (foMemQ 0 1))) :=
          ND.impI (ND.impI (memQ_congrR (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
        have d := nd_cgb2_to_ndProvA (M := M) d0
        simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ, Nat.cast_zero,
          Nat.cast_one] using d
      refine rename_01_to_xy (P := fun a b ↦
        fImpA (foBisimA a b) (fImpA (foMemQA a a) (foMemQA a b)))
        (fun r a b ↦ ?_) h01 z y hxy
      rw [renameA_imp, renameA_imp]
      exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
        (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a a) (ndProvA_foMemQA_rename _ r a b))
    · by_cases hzy : z = y
      · subst hzy
        have h01 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 1 0)
          (foMemQA 1 1))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 1 0).imp (foMemQ 1 1))) :=
            ND.impI (ND.impI (memQ_congrR (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one] using d
        refine rename_01_to_xy (P := fun a b ↦
          fImpA (foBisimA a b) (fImpA (foMemQA b a) (foMemQA b b)))
          (fun r a b ↦ ?_) h01 x z hxy
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r b a) (ndProvA_foMemQA_rename _ r b b))
      · have h012 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 2 0)
          (foMemQA 2 1))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 2 0).imp (foMemQ 2 1))) :=
            ND.impI (ND.impI (memQ_congrR (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using d
        refine rename_012_to_xyz (P := fun a b c ↦
          fImpA (foBisimA a b) (fImpA (foMemQA c a) (foMemQA c b)))
          (fun r a b c ↦ ?_) h012 x y z hxy (Ne.symm hzx) (Ne.symm hzy)
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r c a) (ndProvA_foMemQA_rename _ r c b))

end BisimKitLift

/-! ## 3. `NDP AxPRaw`, Soundness under `(P)`, and `NDP` Hull Helpers -/

section RepP

open ConjectureMachines.Semantics.PA.Zf173.HullP

namespace HullP

def FOFormulaP.onlyPred0 : FOFormulaP → Bool
  | .bot => true
  | .eq _ _ => true
  | .mem _ _ => true
  | .pred p _ _ => decide (p = 0)
  | .imp φ ψ => φ.onlyPred0 && ψ.onlyPred0
  | .all _ φ => φ.onlyPred0

@[simp] theorem FOFormulaP.onlyPred0_toFormulaP :
    ∀ φ : FOFormula, (toFormulaP φ).onlyPred0 = true
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.onlyPred0, onlyPred0_toFormulaP φ, onlyPred0_toFormulaP ψ]
  | .all _ φ => by simp [toFormulaP, FOFormulaP.onlyPred0, onlyPred0_toFormulaP φ]

@[simp] theorem FOFormulaP.onlyPred0_not (φ : FOFormulaP) : φ.not.onlyPred0 = φ.onlyPred0 := by
  simp [FOFormulaP.not, FOFormulaP.onlyPred0]

@[simp] theorem FOFormulaP.onlyPred0_and (φ ψ : FOFormulaP) :
    (φ.and ψ).onlyPred0 = (φ.onlyPred0 && ψ.onlyPred0) := by
  simp [FOFormulaP.and, FOFormulaP.not, FOFormulaP.onlyPred0]

@[simp] theorem FOFormulaP.onlyPred0_or (φ ψ : FOFormulaP) :
    (φ.or ψ).onlyPred0 = (φ.onlyPred0 && ψ.onlyPred0) := by
  simp [FOFormulaP.or, FOFormulaP.not, FOFormulaP.onlyPred0]

@[simp] theorem FOFormulaP.onlyPred0_iff (φ ψ : FOFormulaP) :
    (φ.iff ψ).onlyPred0 = (φ.onlyPred0 && ψ.onlyPred0) := by
  simp [FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.onlyPred0, Bool.and_comm]

@[simp] theorem FOFormulaP.onlyPred0_ex (x : ℕ) (φ : FOFormulaP) :
    (φ.ex x).onlyPred0 = φ.onlyPred0 := by
  simp [FOFormulaP.ex, FOFormulaP.not, FOFormulaP.onlyPred0]

end HullP

def foSubP (c d h : ℕ) : FOFormulaP := .all c (.imp (.mem c h) (.mem c d))

def foHullBP (φ : FOFormulaP) (c d : ℕ) : FOFormulaP :=
  .all d (.imp φ (.not (.all d (.imp φ (.not (.mem d c))))))

def foHullSP (φ : FOFormulaP) (c d h : ℕ) : FOFormulaP :=
  .all h (.imp (foSubP c d h) (foHullBP φ c d))

def foHullPP (φ : FOFormulaP) (c d h : ℕ) : FOFormulaP :=
  .all d (.imp (.all h (.imp (foHullSP φ c d h) (.not φ))) (.not (.mem d c)))

@[simp] theorem foSubP_onlyPred0 (c d h : ℕ) : (foSubP c d h).onlyPred0 = true := rfl
@[simp] theorem foHullBP_onlyPred0 (φ : FOFormulaP) (c d : ℕ) :
    (foHullBP φ c d).onlyPred0 = φ.onlyPred0 := by
  simp [foHullBP, FOFormulaP.onlyPred0, Bool.and_self]
@[simp] theorem foHullSP_onlyPred0 (φ : FOFormulaP) (c d h : ℕ) :
    (foHullSP φ c d h).onlyPred0 = φ.onlyPred0 := by
  simp [foHullSP, FOFormulaP.onlyPred0]
@[simp] theorem foHullPP_onlyPred0 (φ : FOFormulaP) (c d h : ℕ) :
    (foHullPP φ c d h).onlyPred0 = φ.onlyPred0 := by
  simp [foHullPP, FOFormulaP.onlyPred0, Bool.and_self]

def AxPRaw (ψ : FOFormulaP) : Prop :=
  (∃ ψ₀ : FOFormula, ψ = toFormulaP ψ₀ ∧ ND CGB2Ax [] ψ₀) ∨
  (∃ (φ : FOFormulaP) (c d h : ℕ), φ.onlyPred0 = true ∧ φ.predLenOK = true ∧
    φ.usesVar c = false ∧ c ≠ d ∧ c ≠ h ∧
    ψ = .ex c (.and (foHullPP φ c d h) (foHullBP φ c d)))

namespace HullP

def NDP.noPure {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Bool
  | _, _, .ax _ => true
  | _, _, .hyp _ => true
  | _, _, .weaken _ d => d.noPure
  | _, _, .impI d => d.noPure
  | _, _, .impE d1 d2 => d1.noPure && d2.noPure
  | _, _, .efq _ d => d.noPure
  | _, _, .dne d => d.noPure
  | _, _, .allI _ d => d.noPure
  | _, _, .allE _ _ d => d.noPure
  | _, _, .allDist d => d.noPure
  | _, _, .eqRefl _ => true
  | _, _, .eqTrans _ _ _ => true
  | _, _, .eqMemL _ _ _ => true
  | _, _, .eqMemR _ _ _ => true
  | _, _, .eqPred _ _ _ _ _ => true
  | _, _, .ofPure _ _ => false

def NDP.restrictBound {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ) (B : ℕ), d.varBound ≤ B → d.noPure = true →
      NDP (fun ψ ↦ Ax ψ ∧ ψ.freshVar ≤ B) Γ φ
  | _, _, .ax h, _, hB, _ => .ax ⟨h, le_trans (le_max_left _ _) hB⟩
  | _, _, .hyp h, _, _, _ => .hyp h
  | _, _, .weaken ψ d, B, hB, hnp =>
    .weaken ψ (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .impI d, B, hB, hnp => .impI (d.restrictBound B hB hnp)
  | _, _, .impE d1 d2, B, hB, hnp => by
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.noPure, Bool.and_eq_true] at hnp
    exact .impE (d1.restrictBound B hB.1 hnp.1) (d2.restrictBound B hB.2 hnp.2)
  | _, _, .efq φ d, B, hB, hnp =>
    .efq φ (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .dne d, B, hB, hnp => .dne (d.restrictBound B hB hnp)
  | _, _, .allI hfr d, B, hB, hnp =>
    .allI hfr (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .allE hbx hby d, B, hB, hnp =>
    .allE hbx hby (d.restrictBound B (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB))
      hnp)
  | _, _, .allDist d, B, hB, hnp =>
    .allDist (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .eqRefl x, _, _, _ => .eqRefl x
  | _, _, .eqTrans x y z, _, _, _ => .eqTrans x y z
  | _, _, .eqMemL x y z, _, _, _ => .eqMemL x y z
  | _, _, .eqMemR x y z, _, _, _ => .eqMemR x y z
  | _, _, .eqPred xs idx y hidx hok, _, _, _ => .eqPred xs idx y hidx hok
  | _, _, .ofPure _ _, _, _, hnp => by simp [NDP.noPure] at hnp

end HullP

section Soundness

variable {M : Type} [PAStructure M] [PAModel M]

private theorem foFormulaPToA_not (φ : FOFormulaP) :
    (foFormulaPToA φ.not : PAM M) = fNegA (foFormulaPToA φ) := rfl

private theorem foFormulaPToA_and (φ ψ : FOFormulaP) :
    (foFormulaPToA (φ.and ψ) : PAM M) = fAndA (foFormulaPToA φ) (foFormulaPToA ψ) := rfl

private theorem foFormulaPToA_ex (x : ℕ) (φ : FOFormulaP) :
    (foFormulaPToA (φ.ex x) : PAM M) = fExA (x : PAM M) (foFormulaPToA φ) := rfl

private theorem foFormulaPToA_foSubP (c d h : ℕ) :
    (foFormulaPToA (foSubP c d h) : PAM M) = foSubA (c : PAM M) (d : PAM M) (h : PAM M) := rfl

private theorem foFormulaPToA_foHullBP (φ : FOFormulaP) (c d : ℕ) :
    (foFormulaPToA (foHullBP φ c d) : PAM M) = foHullBA (foFormulaPToA φ) (c : PAM M) (d : PAM M) :=
      rfl

private theorem foFormulaPToA_foHullSP (φ : FOFormulaP) (c d h : ℕ) :
    (foFormulaPToA (foHullSP φ c d h) : PAM M) =
      foHullSA (foFormulaPToA φ) (c : PAM M) (d : PAM M) (h : PAM M) := rfl

private theorem foFormulaPToA_foHullPP (φ : FOFormulaP) (c d h : ℕ) :
    (foFormulaPToA (foHullPP φ c d h) : PAM M) =
      foHullPA (foFormulaPToA φ) (c : PAM M) (d : PAM M) (h : PAM M) := rfl

private theorem instPredA_foSubA (pIdx d₀ h₀ tmpl c d h : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foSubA c d h) = foSubA c d h := by
  simp only [foSubA, instPredA_all, instPredA_imp, instPredA_mem]

private theorem instPredA_foHullBA (pIdx d₀ h₀ tmpl φ c d : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foHullBA φ c d) = foHullBA (instPredA pIdx d₀ h₀ tmpl φ) c d := by
  simp only [foHullBA, instPredA_all, instPredA_imp, instPredA_neg, instPredA_mem]

private theorem instPredA_foHullSA (pIdx d₀ h₀ tmpl φ c d h : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foHullSA φ c d h) = foHullSA (instPredA pIdx d₀ h₀ tmpl φ) c d h :=
      by
  simp only [foHullSA, instPredA_all, instPredA_imp, instPredA_foSubA, instPredA_foHullBA]

private theorem instPredA_foHullPA (pIdx d₀ h₀ tmpl φ c d h : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foHullPA φ c d h) = foHullPA (instPredA pIdx d₀ h₀ tmpl φ) c d h :=
      by
  simp only [foHullPA, instPredA_all, instPredA_imp, instPredA_foHullSA, instPredA_neg,
    instPredA_mem]

private theorem noPredA_subst2A {d h x y φ : PAM M} (hp : noPredA φ = 1) :
    noPredA (subst2A d h x y φ) = 1 :=
  noPredA_substA (noPredA_substA (noPredA_substA hp))

private theorem usesVarA_subst2A_zero {v d h x y φ : PAM M}
    (hvd : v ≠ d) (hvh : v ≠ h) (hvx : v ≠ x) (hvy : v ≠ y) (hvf : usesVarA v φ = 0) :
    usesVarA v (subst2A d h x y φ) = 0 := by
  dsimp only [subst2A]
  set z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  by_cases hvz : v = z
  · have hfz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
    have hbz : hasBoundA z (substA d x (substA h z φ)) = 0 := by
      rw [hasBoundA_substA, hasBoundA_substA]
      exact hasBoundA_eq_zero_of_usesVarA hfz
    have hzy : z ≠ y := ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
      (lt_of_lt_of_le (lt_succ_self_pam _) (le_max_right _ _)))
    rw [hvz]
    exact usesVarA_substA_self hzy hbz
  · rw [usesVarA_substA_ne hvz hvy, usesVarA_substA_ne hvd hvx, usesVarA_substA_ne hvh hvz]
    exact hvf

private theorem noPredA_instPredA_foFormulaPToA {d₀ h₀ tmpl : PAM M} (ht : noPredA tmpl = 1) :
    ∀ φ : FOFormulaP, φ.onlyPred0 = true → φ.predLenOK = true →
      noPredA (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 1
  | .bot, _, _ => by rw [foFormulaPToA, instPredA_bot, noPredA_bot]
  | .eq _ _, _, _ => by rw [foFormulaPToA, instPredA_eq, noPredA_eq]
  | .mem _ _, _, _ => by rw [foFormulaPToA, instPredA_mem, noPredA_mem]
  | .pred p xs hok, hp0, _ => by
    simp only [FOFormulaP.onlyPred0, decide_eq_true_eq] at hp0
    subst hp0
    rw [foFormulaPToA, instPredA_pred, Nat.cast_zero, ite_eq_left rfl]
    exact noPredA_subst2A ht
  | .imp φ ψ, hp0, hok => by
    simp only [FOFormulaP.onlyPred0, Bool.and_eq_true] at hp0
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at hok
    rw [foFormulaPToA, instPredA_imp, noPredA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [noPredA_instPredA_foFormulaPToA ht φ hp0.1 hok.1]; exact one_ne_zero_pam,
           by rw [noPredA_instPredA_foFormulaPToA ht ψ hp0.2 hok.2]; exact one_ne_zero_pam⟩
  | .all x φ, hp0, hok => by
    rw [foFormulaPToA, instPredA_all, noPredA_all]
    exact noPredA_instPredA_foFormulaPToA ht φ hp0 hok

private theorem natCast_ne_pam' {a b : ℕ} (h : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem listUsesVar_eq_false_getElem {v : ℕ} :
    ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
      FOFormulaP.listUsesVar v xs = false → xs[i]'hi ≠ v
  | [], _, hi, _ => by simp at hi
  | a :: xs, 0, _, h => by
    simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff,
      FOFormulaP.natEq_eq_false_iff] at h
    exact Ne.symm h.1
  | _ :: xs, i + 1, hi, h => by
    simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff] at h
    exact listUsesVar_eq_false_getElem xs i (Nat.lt_of_succ_lt_succ hi) h.2

private theorem usesVarA_instPredA_foFormulaPToA {d₀ h₀ tmpl : PAM M} {v : ℕ}
    (hvd : (v : PAM M) ≠ d₀) (hvh : (v : PAM M) ≠ h₀) (hvt : usesVarA (v : PAM M) tmpl = 0) :
    ∀ φ : FOFormulaP, φ.onlyPred0 = true → φ.predLenOK = true → φ.usesVar v = false →
      usesVarA (v : PAM M) (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 0
  | .bot, _, _, _ => by rw [foFormulaPToA, instPredA_bot, usesVarA_bot]
  | .eq a b, _, _, hu => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_eq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' hu.1, natCast_ne_pam' hu.2⟩
  | .mem a b, _, _, hu => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_mem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' hu.1, natCast_ne_pam' hu.2⟩
  | .pred p xs hok, hp0, _, hu => by
    simp only [FOFormulaP.onlyPred0, decide_eq_true_eq] at hp0
    subst hp0
    simp only [FOFormulaP.usesVar] at hu
    have h0len : 0 < xs.length := by omega
    have h1len : 1 < xs.length := by omega
    have hne0 : (v : PAM M) ≠ ((xs[0]'h0len : ℕ) : PAM M) :=
      natCast_ne_pam' (Ne.symm (listUsesVar_eq_false_getElem xs 0 h0len hu))
    have hne1 : (v : PAM M) ≠ ((xs[1]'h1len : ℕ) : PAM M) :=
      natCast_ne_pam' (Ne.symm (listUsesVar_eq_false_getElem xs 1 h1len hu))
    rw [foFormulaPToA, instPredA_pred, Nat.cast_zero, ite_eq_left rfl]
    rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm,
      fListGetA_listNatToA xs 0 h0len]
    rw [show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm,
      fListGetA_listNatToA xs 1 h1len]
    exact usesVarA_subst2A_zero hvd hvh hne0 hne1 hvt
  | .imp φ ψ, hp0, hok, hu => by
    simp only [FOFormulaP.onlyPred0, Bool.and_eq_true] at hp0
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at hok
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_imp, usesVarA_imp, bOrA_zero_iff]
    exact ⟨usesVarA_instPredA_foFormulaPToA hvd hvh hvt φ hp0.1 hok.1 hu.1,
           usesVarA_instPredA_foFormulaPToA hvd hvh hvt ψ hp0.2 hok.2 hu.2⟩
  | .all x φ, hp0, hok, hu => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_all, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' hu.1,
           usesVarA_instPredA_foFormulaPToA hvd hvh hvt φ hp0 hok hu.2⟩

theorem axPRaw_sound {B : ℕ} {d₀ h₀ tmpl : PAM M}
    (hdB : (B : PAM M) ≤ d₀) (hhB : (B : PAM M) ≤ h₀)
    (htp : noPredA tmpl = 1)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0)
    (ψ : FOFormulaP) (hψ : AxPRaw ψ ∧ ψ.freshVar ≤ B) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (instPredA 0 d₀ h₀ tmpl (foFormulaPToA ψ)) := by
  rcases hψ with ⟨⟨ψ₀, rfl, hd₀⟩ | ⟨φ, c, d, h, hp0, hok, huc, hcd, hch, rfl⟩, hfr⟩
  · rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    exact nd_cgb2_to_ndProvA hd₀
  · have hcB : c < B := by
      simp only [FOFormulaP.ex, FOFormulaP.not, FOFormulaP.freshVar] at hfr
      omega
    have hcB' : (c : PAM M) < (B : PAM M) := natCast_lt_iff.mpr hcB
    have hcd₀ : (c : PAM M) ≠ d₀ := ne_of_lt (lt_of_lt_of_le hcB' hdB)
    have hch₀ : (c : PAM M) ≠ h₀ := ne_of_lt (lt_of_lt_of_le hcB' hhB)
    have hct : usesVarA (c : PAM M) tmpl = 0 := hTmpl (c : PAM M) hcB' hcd₀ hch₀
    have hpΦ : noPredA (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 1 :=
      noPredA_instPredA_foFormulaPToA htp φ hp0 hok
    have hucΦ : usesVarA (c : PAM M) (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 0 :=
      usesVarA_instPredA_foFormulaPToA hcd₀ hch₀ hct φ hp0 hok huc
    simp only [foFormulaPToA_ex, foFormulaPToA_and, foFormulaPToA_foHullPP, foFormulaPToA_foHullBP,
      instPredA_ex, instPredA_and, instPredA_foHullPA, instPredA_foHullBA]
    exact ndProvA_gb2_hull _ (c : PAM M) (d : PAM M) (h : PAM M)
      hpΦ hucΦ (natCast_ne_pam' hcd) (natCast_ne_pam' hch)

end Soundness

/-! ### 3a. `NDP` Derived Quantifier, Pure-`CGB2Ax` Lift, and Hull Helpers -/

section HullPHelpers

private def allE_via_eq_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (hall : NDP Ax Γ (.all x φ)) : NDP Ax Γ ψ := by
  by_cases hxy : x = y
  · subst hxy
    exact .impE (NDP.iffEL (.impE (NDP.weakenNil heq) (.eqRefl x))) (NDP.allE_same_any hall)
  · have hclosed : NDP Ax [] (.imp (.all x φ) ψ) := by
      refine .impI (NDP.byContra ?_)
      have hall_neg : NDP Ax [.not ψ, .all x φ] (.all x (.not (.eq x y))) := by
        refine NDP.allI_free (fun χ hχ ↦ ?_) (NDP.notI ?_)
        · cases hχ with
          | head => simp only [FOFormulaP.not, FOFormulaP.hasFree, hψ, Bool.or_false]
          | tail _ ht => cases ht with
            | head => simp only [FOFormulaP.hasFree, natEq_self, Bool.not_true, Bool.false_and]
            | tail _ ht2 => cases ht2
        · have hφ : NDP Ax [.eq x y, .not ψ, .all x φ] φ := NDP.allE_same_any NDP.hyp2
          have hiff : NDP Ax [.eq x y, .not ψ, .all x φ] (.iff φ ψ) :=
            .impE (NDP.weakenNil heq) NDP.hyp0
          exact NDP.notE NDP.hyp1 (.impE (NDP.iffEL hiff) hφ)
      have hne : NDP Ax [.not ψ, .all x φ] (.not (.eq y y)) := by
        have he := NDP.allE (x := x) (y := y)
          (by simp [FOFormulaP.not, FOFormulaP.hasBound])
          (by simp [FOFormulaP.not, FOFormulaP.hasBound]) hall_neg
        simpa only [FOFormulaP.not, FOFormulaP.subst, ↓reduceIte,
          ite_eq_right (Ne.symm hxy)] using he
      exact NDP.notE hne (.eqRefl y)
    exact .impE (NDP.weakenNil hclosed) hall

private def exI_via_eq_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (h : NDP Ax Γ ψ) : NDP Ax Γ (.ex x φ) :=
  NDP.notI (NDP.notE
    (allE_via_eq_P (NDP.impI (NDP.notCongr (.impE (NDP.weakenNil heq) NDP.hyp0)))
      (by simp only [FOFormulaP.not, FOFormulaP.hasFree, hψ, Bool.or_false]) NDP.hyp0)
    (NDP.weaken1 h))

private def allE_any_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ_eq : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (hall : NDP Ax Γ (.all x φ)) : NDP Ax Γ ψ := by
  by_cases hxy : x = y
  · rw [← hψ_eq hxy]; exact NDP.allE_same_any hall
  · exact allE_via_eq_P heq (hψ_ne hxy) hall

private def exI_any_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ_eq : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (h : NDP Ax Γ ψ) : NDP Ax Γ (.ex x φ) := by
  by_cases hxy : x = y
  · rw [← hψ_eq hxy] at h; exact NDP.exI_same h
  · exact exI_via_eq_P heq (hψ_ne hxy) h

private def allCongr_free_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {x : ℕ} {φ ψ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff (.all x φ) (.all x ψ)) := by
  refine NDP.iffI (.impI (NDP.allI_free (fun χ hχ ↦ ?_) ?_)) (.impI (NDP.allI_free (fun χ hχ ↦
    ?_) ?_))
  · cases hχ with
    | head => simp only [FOFormulaP.hasFree, natEq_self, Bool.not_true, Bool.false_and]
    | tail _ ht => exact hΓ χ ht
  · exact .impE (NDP.iffEL (NDP.weaken1 h)) (NDP.allE_same_any NDP.hyp0)
  · cases hχ with
    | head => simp only [FOFormulaP.hasFree, natEq_self, Bool.not_true, Bool.false_and]
    | tail _ ht => exact hΓ χ ht
  · exact .impE (NDP.iffER (NDP.weaken1 h)) (NDP.allE_same_any NDP.hyp0)

private def exCongr_free_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x : ℕ} {φ ψ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff (.ex x φ) (.ex x ψ)) :=
  NDP.notCongr (allCongr_free_P hΓ (NDP.notCongr h))

private def liftCGB2 {Γ : List FOFormulaP} {ψ₀ : FOFormula} (d : ND CGB2Ax [] ψ₀) :
    NDP AxPRaw Γ (toFormulaP ψ₀) :=
  NDP.weakenNil (NDP.ax (Or.inl ⟨ψ₀, rfl, d⟩))

private def eqCongrIff_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP Ax Γ (.eq a₁ a₂)) (hb : NDP Ax Γ (.eq b₁ b₂)) :
    NDP Ax Γ (.iff (.eq a₁ b₁) (.eq a₂ b₂)) :=
  NDP.iffI
    (.impI (NDP.eqTrans' (NDP.eqSymm (NDP.weaken1 ha)) (NDP.eqTrans' NDP.hyp0 (NDP.weaken1 hb))))
    (.impI (NDP.eqTrans' (NDP.weaken1 ha) (NDP.eqTrans' NDP.hyp0 (NDP.eqSymm (NDP.weaken1 hb)))))

private def memCongrIff_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP Ax Γ (.eq a₁ a₂)) (hb : NDP Ax Γ (.eq b₁ b₂)) :
    NDP Ax Γ (.iff (.mem a₁ b₁) (.mem a₂ b₂)) :=
  NDP.iffI
    (.impI (NDP.eqMemRE (NDP.weaken1 hb) (NDP.eqMemLE (NDP.weaken1 ha) NDP.hyp0)))
    (.impI (NDP.eqMemRE (NDP.eqSymm (NDP.weaken1 hb)) (NDP.eqMemLE (NDP.eqSymm (NDP.weaken1 ha))
      NDP.hyp0)))

private def foSubM_congrP {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foSubM a₁ b₁)) (toFormulaP (foSubM a₂ b₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSubM_congr (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) ha) hb

private def foSingM_congrP {Γ : List FOFormulaP} {w₁ w₂ x₁ x₂ : ℕ}
    (hw : NDP AxPRaw Γ (.eq w₁ w₂)) (hx : NDP AxPRaw Γ (.eq x₁ x₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foSingM w₁ x₁)) (toFormulaP (foSingM w₂ x₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSingM_congr (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hw) hx

private def foPairM_congrP {Γ : List FOFormulaP} {p₁ p₂ x₁ x₂ y₁ y₂ : ℕ}
    (hp : NDP AxPRaw Γ (.eq p₁ p₂)) (hx : NDP AxPRaw Γ (.eq x₁ x₂)) (hy : NDP AxPRaw Γ
      (.eq y₁ y₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foPairM p₁ x₁ y₁)) (toFormulaP (foPairM p₂ x₂ y₂))) :=
  .impE (.impE (.impE (liftCGB2 (ND.impI (ND.impI (ND.impI
    (foPairM_congr (Ax := CGB2Ax) ND.hyp2 ND.hyp1 ND.hyp0))))) hp) hx) hy

private def foKPairM_congrP {Γ : List FOFormulaP} {p₁ p₂ x₁ x₂ y₁ y₂ : ℕ}
    (hp : NDP AxPRaw Γ (.eq p₁ p₂)) (hx : NDP AxPRaw Γ (.eq x₁ x₂)) (hy : NDP AxPRaw Γ
      (.eq y₁ y₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foKPairM p₁ x₁ y₁)) (toFormulaP (foKPairM p₂ x₂ y₂))) :=
  .impE (.impE (.impE (liftCGB2 (ND.impI (ND.impI (ND.impI
    (foKPairM_congr (Ax := CGB2Ax) ND.hyp2 ND.hyp1 ND.hyp0))))) hp) hx) hy

private def foMemS_congrP {Γ : List FOFormulaP} {x₁ x₂ y₁ y₂ : ℕ}
    (hx : NDP AxPRaw Γ (.eq x₁ x₂)) (hy : NDP AxPRaw Γ (.eq y₁ y₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foMemS x₁ y₁)) (toFormulaP (foMemS x₂ y₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foMemS_congr (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hx) hy

private def foPairIn_congrP {Γ : List FOFormulaP} {r₁ r₂ a₁ a₂ b₁ b₂ : ℕ}
    (hr : NDP AxPRaw Γ (.eq r₁ r₂)) (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ
      (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foPairIn r₁ a₁ b₁)) (toFormulaP (foPairIn r₂ a₂ b₂))) :=
  .impE (.impE (.impE (liftCGB2 (ND.impI (ND.impI (ND.impI
    (foPairIn_congr (Ax := CGB2Ax) ND.hyp2 ND.hyp1 ND.hyp0))))) hr) ha) hb

private def hullB_elim_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d : ℕ}
    (hB : NDP Ax Γ (foHullBP φ c d)) (hex : NDP Ax Γ (.ex d φ)) :
    NDP Ax Γ (.ex d (.and φ (.mem d c))) := by
  have h1 : NDP Ax [foHullBP φ c d, .ex d φ] (.ex d (.and φ (.mem d c))) := by
    refine NDP.notI (NDP.notE NDP.hyp2 ?_)
    have hall_imp : NDP Ax [.all d (.not (.and φ (.mem d c))), foHullBP φ c d, .ex d φ]
        (.all d (.imp φ (.not (.mem d c)))) := by
      refine NDP.allI_free (fun χ hχ ↦ ?_) (.impI (NDP.notI ?_))
      · cases hχ with
        | head => simp [FOFormulaP.hasFree, natEq_self]
        | tail _ ht => cases ht with
          | head => simp [foHullBP, FOFormulaP.hasFree, natEq_self]
          | tail _ ht2 => cases ht2 with
            | head => simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
            | tail _ ht3 => cases ht3
      · exact NDP.notE (NDP.allE_same_any NDP.hyp2) (NDP.andI NDP.hyp1 NDP.hyp0)
    refine NDP.allI_free (fun χ hχ ↦ ?_) (NDP.notI ?_)
    · cases hχ with
      | head => simp [FOFormulaP.hasFree, natEq_self]
      | tail _ ht => cases ht with
        | head => simp [foHullBP, FOFormulaP.hasFree, natEq_self]
        | tail _ ht2 => cases ht2 with
          | head => simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
          | tail _ ht3 => cases ht3
    · exact NDP.notE (.impE (NDP.allE_same_any NDP.hyp2) NDP.hyp0) (NDP.weaken1 hall_imp)
  exact .impE (.impE (NDP.weakenNil (.impI (.impI h1))) hex) hB

private def hullP_upper_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d h : ℕ}
    (hP : NDP Ax Γ (foHullPP φ c d h)) (hm : NDP Ax Γ (.mem d c)) :
    NDP Ax Γ (.ex h φ) := by
  have h1 : NDP Ax [foHullPP φ c d h, .mem d c] (.ex h φ) := by
    refine NDP.notI (NDP.notE (.impE (NDP.allE_same_any NDP.hyp1) ?_) NDP.hyp2)
    have h2 : NDP Ax [.all h (.not φ)] (.all h (.imp (foHullSP φ c d h) (.not φ))) :=
      NDP.allI_free
        (fun χ hχ ↦ by
          cases hχ with
          | head => simp [FOFormulaP.hasFree, natEq_self]
          | tail _ ht => cases ht)
        (.impI (NDP.allE_same_any NDP.hyp1))
    exact .impE (NDP.weakenNil (.impI h2)) NDP.hyp0
  exact .impE (.impE (NDP.weakenNil (.impI (.impI h1))) hm) hP

private def hullP_hullS_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d h : ℕ}
    (hP : NDP Ax Γ (foHullPP φ c d h)) (hm : NDP Ax Γ (.mem d c)) :
    NDP Ax Γ (foHullSP φ c d h) := by
  have h1 : NDP Ax [foHullPP φ c d h, .mem d c] (foHullSP φ c d h) := by
    refine NDP.byContra (NDP.notE (.impE (NDP.allE_same_any NDP.hyp1) ?_) NDP.hyp2)
    have h2 : NDP Ax [.not (foHullSP φ c d h)] (.all h (.imp (foHullSP φ c d h) (.not φ))) :=
      NDP.allI_free (fun χ hχ ↦ by cases hχ with
        | head => simp [foHullSP, FOFormulaP.hasFree, FOFormulaP.not, natEq_self]
        | tail _ ht => cases ht)
        (.impI (NDP.absurd NDP.hyp0 NDP.hyp1))
    exact .impE (NDP.weakenNil (.impI h2)) NDP.hyp0
  exact .impE (.impE (NDP.weakenNil (.impI (.impI h1))) hm) hP

private def foSub_iff_foSubM_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {c d h : ℕ}
    (hcd : c ≠ d) (hch : c ≠ h) :
    NDP Ax Γ (.iff (foSubP c d h) (toFormulaP (foSubM h d))) := by
  let w := max h d + 1
  by_cases hcw : c = w
  · subst hcw; exact NDP.iffRefl _
  · have hren := NDP.alphaRename_nil (Ax := Ax) (x := c) (y := w)
      (φ := .imp (.mem c h) (.mem c d)) rfl (by
        simp [FOFormulaP.usesVar, FOFormulaP.natEq_false_of_ne' (Ne.symm hcw),
          FOFormulaP.natEq_false_of_ne' (show w ≠ h by omega),
          FOFormulaP.natEq_false_of_ne' (show w ≠ d by omega)])
    have hsub : (FOFormulaP.imp (.mem c h) (.mem c d)).subst c w = .imp (.mem w h) (.mem w d) := by
      simp [FOFormulaP.subst, ite_eq_right (Ne.symm hch), ite_eq_right (Ne.symm hcd)]
    rw [hsub] at hren
    exact NDP.weakenNil hren

private def hullS_elim_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d h : ℕ}
    (hcd : c ≠ d) (hch : c ≠ h)
    (hS : NDP Ax Γ (foHullSP φ c d h)) (hsub : NDP Ax Γ (toFormulaP (foSubM h d))) :
    NDP Ax Γ (foHullBP φ c d) :=
  .impE (NDP.allE_same_any hS) (.impE (NDP.iffER (foSub_iff_foSubM_P hcd hch)) hsub)

private def hull_seed_P {Γ : List FOFormulaP} (Φ Φa : FOFormulaP) (c d h a : ℕ)
    (hp0 : Φ.onlyPred0 = true) (hok : Φ.predLenOK = true) (hΦc : Φ.usesVar c = false)
    (hcongr : NDP AxPRaw [] (.imp (.eq h a) (.iff Φ Φa)))
    (hΦa : Φa.hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hca : c ≠ a) (hdh : d ≠ h) (hda : d ≠ a) :
    NDP AxPRaw Γ (.ex c (.and (foHullPP Φ c d h) (foHullBP Φa c d))) := by
  have hraw : NDP AxPRaw [] (.all h (.ex c (.and (foHullPP Φ c d h) (foHullBP Φ c d)))) :=
    NDP.allI rfl (NDP.ax (Or.inr ⟨Φ, c, d, h, hp0, hok, hΦc, hcd, hch, rfl⟩))
  have heq : NDP AxPRaw [] (.imp (.eq h a)
      (.iff (.ex c (.and (foHullPP Φ c d h) (foHullBP Φ c d)))
            (.ex c (.and (foHullPP Φ c d h) (foHullBP Φa c d))))) := by
    refine .impI (exCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hch,
          FOFormulaP.natEq_false_of_ne' hca]
      | tail _ ht => cases ht) ?_)
    refine andCongrG (NDP.iffRefl _) ?_
    refine allCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
          FOFormulaP.natEq_false_of_ne' hda]
      | tail _ ht => cases ht) ?_
    have hφiff : NDP AxPRaw [.eq h a] (.iff Φ Φa) := .impE (NDP.weakenNil hcongr) NDP.hyp0
    refine NDP.impCongr hφiff (NDP.notCongr (allCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
          FOFormulaP.natEq_false_of_ne' hda]
      | tail _ ht => cases ht) (NDP.impCongr hφiff (NDP.iffRefl _))))
  have hfree : (FOFormulaP.ex c (.and (foHullPP Φ c d h) (foHullBP Φa c d))).hasFree h = false := by
    simp [foHullPP, foHullBP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
      FOFormulaP.natEq_false_of_ne' (Ne.symm hch), hΦa]
  exact NDP.weakenNil (allE_via_eq_P heq hfree hraw)

private def hullP_upper'_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} (Φ Φu : FOFormulaP)
    {c d h u : ℕ}
    (hcongr : NDP Ax [] (.imp (.eq d u) (.iff Φ Φu)))
    (hΦu_d : Φu.hasFree d = false)
    (hdc : d ≠ c) (hdh : d ≠ h) (hdu : d ≠ u) (hhu : h ≠ u)
    (hP : NDP Ax Γ (foHullPP Φ c d h)) (hm : NDP Ax Γ (.mem u c)) :
    NDP Ax Γ (.ex h Φu) := by
  have hall : NDP Ax [foHullPP Φ c d h] (.all d (.imp (.mem d c) (.ex h Φ))) :=
    NDP.allI_free
      (fun χ hχ ↦ by
        cases hχ with
        | head => simp [foHullPP, FOFormulaP.hasFree, natEq_self]
        | tail _ ht => cases ht)
      (.impI (hullP_upper_P NDP.hyp1 NDP.hyp0))
  have h1 : NDP Ax Γ (.all d (.imp (.mem d c) (.ex h Φ))) :=
    .impE (NDP.weakenNil (.impI hall)) hP
  have himp : NDP Ax Γ (.imp (.mem u c) (.ex h Φu)) :=
    allE_via_eq_P (x := d) (y := u)
      (.impI (NDP.impCongr (memCongrIff_P NDP.hyp0 (.eqRefl c))
        (exCongr_free_P (fun χ hχ ↦ by cases hχ with
          | head =>
            simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
              FOFormulaP.natEq_false_of_ne' hhu]
          | tail _ ht => cases ht) (.impE (NDP.weakenNil hcongr) NDP.hyp0))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
            FOFormulaP.natEq_false_of_ne' hdu, FOFormulaP.natEq_false_of_ne' hdc, hΦu_d])
      h1
  exact .impE himp hm

private def hullP_hullB'_P {Γ : List FOFormulaP} (Φ Φp : FOFormulaP) {c d h u p : ℕ}
    (hcongr : NDP AxPRaw [] (.imp (.eq h p) (.iff Φ Φp)))
    (hΦp_h : Φp.hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hdu : d ≠ u) (hdp : d ≠ p) (hdh : d ≠ h) (hhu : h ≠ u) (hhp : h ≠
      p)
    (hP : NDP AxPRaw Γ (foHullPP Φ c d h)) (hm : NDP AxPRaw Γ (.mem u c))
    (hsub : NDP AxPRaw Γ (toFormulaP (foSubM p u))) :
    NDP AxPRaw Γ (foHullBP Φp c d) := by
  have hall1 : NDP AxPRaw [foHullPP Φ c d h]
      (.all d (.imp (.mem d c) (.all h (.imp (toFormulaP (foSubM h d)) (foHullBP Φ c d))))) := by
    refine NDP.allI_free
      (fun χ hχ ↦ by
        cases hχ with
        | head => simp [foHullPP, FOFormulaP.hasFree, natEq_self]
        | tail _ ht => cases ht)
      (.impI (NDP.allI_free (fun χ hχ ↦ ?_) (.impI ?_)))
    · cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
          FOFormulaP.natEq_false_of_ne' (Ne.symm hch)]
      | tail _ ht => cases ht with
        | head => simp [foHullPP, FOFormulaP.hasFree, FOFormulaP.not, natEq_self,
            FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
              FOFormulaP.natEq_false_of_ne' (Ne.symm hch)]
        | tail _ ht2 => cases ht2
    · exact hullS_elim_P hcd hch (hullP_hullS_P NDP.hyp2 NDP.hyp1) NDP.hyp0
  have hall2 : NDP AxPRaw Γ (.all h (.imp (toFormulaP (foSubM h u)) (foHullBP Φ c d))) := by
    have hstep := allE_via_eq_P (x := d) (y := u)
      (.impI (NDP.impCongr (memCongrIff_P NDP.hyp0 (.eqRefl c))
        (allCongr_free_P (fun χ hχ ↦ by cases hχ with
          | head =>
            simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
              FOFormulaP.natEq_false_of_ne' hhu]
          | tail _ ht =>
            cases ht) (NDP.impCongr (foSubM_congrP (.eqRefl h) NDP.hyp0) (NDP.iffRefl _)))))
      (by simp [FOFormulaP.hasFree, toFormulaP_hasFree, hasFree_foSubM, foHullBP,
            FOFormulaP.not, natEq_self, FOFormulaP.natEq_false_of_ne' hdu,
              FOFormulaP.natEq_false_of_ne' (Ne.symm hcd)])
      (.impE (NDP.weakenNil (.impI hall1)) hP)
    exact .impE hstep hm
  have himp : NDP AxPRaw Γ (.imp (toFormulaP (foSubM p u)) (foHullBP Φp c d)) :=
    allE_via_eq_P (x := h) (y := p)
      (.impI (NDP.impCongr (foSubM_congrP NDP.hyp0 (.eqRefl u))
        (allCongr_free_P (fun χ hχ ↦ by cases hχ with
          | head =>
            simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
              FOFormulaP.natEq_false_of_ne' hdp]
          | tail _ ht => cases ht) (by
            have hφiff : NDP AxPRaw [.eq h p] (.iff Φ Φp) := .impE (NDP.weakenNil hcongr) NDP.hyp0
            exact NDP.impCongr hφiff (NDP.notCongr (allCongr_free_P (fun χ hχ ↦ by cases hχ with
              | head =>
                simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
                  FOFormulaP.natEq_false_of_ne' hdp]
              | tail _ ht => cases ht) (NDP.impCongr hφiff (NDP.iffRefl _))))))))
      (by simp [FOFormulaP.hasFree, toFormulaP_hasFree, hasFree_foSubM, foHullBP,
            FOFormulaP.not, FOFormulaP.natEq_false_of_ne' hhp, FOFormulaP.natEq_false_of_ne' hhu,
            FOFormulaP.natEq_false_of_ne' (Ne.symm hch), hΦp_h])
      hall2
  exact .impE himp hsub

end HullPHelpers

/-! ## 4. Parametric `nd_sgen_P`, `kit_coll_P`, and `kit_sep_P` in `NDP AxPRaw` -/

section SGenCollSepP

local macro "hfp0" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
    FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not, foHullPP, foHullSP, foHullBP, foSubP,
    natEq_self, FOFormulaP.natEq_false_of_ne', toFormulaP_hasFree,
    hasFree_foSingM, hasFree_foPairM, hasFree_foKPairM, hasFree_foSubM,
    hasFree_foMemS, hasFree_foPairIn, hasFree_foEmpty])

local syntax "hfpa" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| hfpa [$ts,*]) =>
    `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
      FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not,
      natEq_self, FOFormulaP.natEq_false_of_ne', toFormulaP_hasFree,
      hasFree_foSingM, hasFree_foMemS, $ts,*])

local syntax "hfpx" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| hfpx [$ts,*]) =>
    `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
      FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not, foHullPP, foHullSP, foHullBP, foSubP,
      natEq_self, FOFormulaP.natEq_false_of_ne', toFormulaP_hasFree,
      hasFree_foSingM, hasFree_foPairM, hasFree_foKPairM, hasFree_foSubM,
      hasFree_foMemS, hasFree_foPairIn, hasFree_foEmpty, $ts,*])

private def hyp4P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {a b c d φ : FOFormulaP} :
    NDP Ax (a :: b :: c :: d :: φ :: Γ) φ :=
  NDP.weaken1 NDP.hyp3

private def wkHs_P {Γ : List FOFormulaP} {H φ : FOFormulaP} (hm : H ∈ Γ)
    (h : NDP AxPRaw [H] φ) : NDP AxPRaw Γ φ :=
  .impE (NDP.weakenNil (.impI h)) (NDP.hyp hm)

private def foEmpty_elim_P {Γ : List FOFormulaP} {e x : ℕ}
    (he : NDP AxPRaw Γ (toFormulaP (foEmpty e))) (hm : NDP AxPRaw Γ (.mem x e)) :
    NDP AxPRaw Γ .bot :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (SOps.foEmpty_elim' ND.hyp1 ND.hyp0)))) he) hm

private def foSingM_mem_self_P {Γ : List FOFormulaP} {w x : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) : NDP AxPRaw Γ (.mem x w) :=
  .impE (liftCGB2 (ND.impI (foSingM_mem_self (Ax := CGB2Ax) ND.hyp0))) hs

private def foSingM_eq_of_mem_P {Γ : List FOFormulaP} {w x z : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) (hm : NDP AxPRaw Γ (.mem z w)) :
    NDP AxPRaw Γ (.eq z x) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSingM_eq_of_mem (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs)
    hm

private def foSubM_elim_P {Γ : List FOFormulaP} {a b x : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSubM a b))) (hm : NDP AxPRaw Γ (.mem x a)) :
    NDP AxPRaw Γ (.mem x b) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSubM_elim (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs) hm

private def foSubM_of_sing_P {Γ : List FOFormulaP} {w x a : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) (hm : NDP AxPRaw Γ (.mem x a)) :
    NDP AxPRaw Γ (toFormulaP (foSubM w a)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSubM_of_sing (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs) hm

private def foMemS_intro_P {Γ : List FOFormulaP} {x y w : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) (hm : NDP AxPRaw Γ (.mem w y)) :
    NDP AxPRaw Γ (toFormulaP (foMemS x y)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foMemS_intro (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs) hm

private def foMemS_elim_P {Γ : List FOFormulaP} {x y w : ℕ} {θ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree w = false) (hθ : θ.hasFree w = false)
    (hwx : w ≠ x) (hwy : w ≠ y)
    (hm : NDP AxPRaw Γ (toFormulaP (foMemS x y)))
    (hbody : NDP AxPRaw ((.and (toFormulaP (foSingM w x)) (.mem w y)) :: Γ) θ) :
    NDP AxPRaw Γ θ := by
  have hlift : ND CGB2Ax [] (.imp (foMemS x y) (.ex w (.and (foSingM w x) (.mem w y)))) :=
    ND.impI (foMemS_elim (fun χ hχ ↦ by
      cases hχ with
      | head => simp [hasFree_foMemS, natEq_false_of_ne hwx, natEq_false_of_ne hwy]
      | tail _ ht => cases ht)
      (by simp [FOFormula.hasFree, natEq_self])
      hwx hwy ND.hyp0 (ND.exI_same ND.hyp0))
  exact NDP.exE_free hΓ hθ (.impE (liftCGB2 hlift) hm) hbody

private def nd_empty_ex_P {Γ : List FOFormulaP} (e : ℕ) :
    NDP AxPRaw Γ (.ex e (toFormulaP (foEmpty e))) :=
  liftCGB2 (nd_empty_ex e)

private def nd_sing_ex_P {Γ : List FOFormulaP} {w x : ℕ} (hwx : w ≠ x) :
    NDP AxPRaw Γ (.ex w (toFormulaP (foSingM w x))) :=
  liftCGB2 (nd_sing_ex hwx)

private def nd_supply_P {Γ : List FOFormulaP} (U A t : ℕ) (hUA : U ≠ A) (htU : t ≠ U) (htA : t ≠
    A) :
    NDP AxPRaw Γ (.ex U (.and (toFormulaP (foSubM A U))
      (.all t (.not (toFormulaP (foSingM U t)))))) :=
  liftCGB2 (SOps.nd_supply U A t hUA htU htA)

structure Fam1P (ψ : ℕ → FOFormulaP) (K : ℕ) : Type where
  free : ∀ (a v : ℕ), K ≤ a → K ≤ v → a ≠ v → (ψ a).hasFree v = false
  congr : ∀ (a b : ℕ), K ≤ a → K ≤ b → NDP AxPRaw [] (.imp (.eq a b) (.iff (ψ a) (ψ b)))
  pred0 : ∀ a : ℕ, (ψ a).onlyPred0 = true

structure Fam2P (R : ℕ → ℕ → FOFormulaP) (K : ℕ) : Type where
  free : ∀ (a b v : ℕ), K ≤ a → K ≤ b → K ≤ v → v ≠ a → v ≠ b → (R a b).hasFree v = false
  congr : ∀ (a₁ a₂ b₁ b₂ : ℕ), K ≤ a₁ → K ≤ a₂ → K ≤ b₁ → K ≤ b₂ →
    NDP AxPRaw [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (R a₁ b₁) (R a₂ b₂))))
  pred0 : ∀ a b : ℕ, (R a b).onlyPred0 = true

private def psc_P {ψ : ℕ → FOFormulaP} {K : ℕ} (hψ : Fam1P ψ K) {Γ : List FOFormulaP} {a b : ℕ}
    (h1 : K ≤ a) (h2 : K ≤ b) (h : NDP AxPRaw Γ (.eq a b)) : NDP AxPRaw Γ (.iff (ψ a) (ψ b)) :=
  .impE (NDP.weakenNil (hψ.congr a b h1 h2)) h

private def rcg_P {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K) {Γ : List FOFormulaP}
    {a₁ a₂ b₁ b₂ : ℕ} (h1 : K ≤ a₁) (h2 : K ≤ a₂) (h3 : K ≤ b₁) (h4 : K ≤ b₂)
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (R a₁ b₁) (R a₂ b₂)) :=
  .impE (.impE (NDP.weakenNil (hR.congr a₁ a₂ b₁ b₂ h1 h2 h3 h4)) ha) hb

/-! ### 4a. `nd_sgen_P` -/

def sgenPhiP (R : ℕ → ℕ → FOFormulaP) (T U e w' y' t q : ℕ) : FOFormulaP :=
  .or (.and (.eq t U) (.eq q e))
    (.ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM q w')) (.ex y' (.and (R w' y') (toFormulaP
      (foSingM t y')))))))

def sgenC1P (R : ℕ → ℕ → FOFormulaP) (T C w y : ℕ) : FOFormulaP :=
  .all w (.imp (.mem w T) (.imp (.ex y (R w y)) (.ex y (.and (toFormulaP (foMemS y C)) (R w y)))))

def sgenC2P (R : ℕ → ℕ → FOFormulaP) (T C w y : ℕ) : FOFormulaP :=
  .all y (.imp (toFormulaP (foMemS y C)) (.ex w (.and (.mem w T) (R w y))))

private theorem sgenPhiP_onlyPred0 (R : ℕ → ℕ → FOFormulaP) (hR0 : ∀ a b, (R a b).onlyPred0 = true)
    (T U e w' y' t q : ℕ) : (sgenPhiP R T U e w' y' t q).onlyPred0 = true := by
  simp [sgenPhiP, FOFormulaP.onlyPred0, hR0]

private theorem sgenPhiP_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T U e w' y' t q v : ℕ}
    (hvt : v ≠ t) (hvU : v ≠ U) (hvq : v ≠ q) (hve : v ≠ e) (hvT : v ≠ T)
    (hvK : K ≤ v) (hw'K : K ≤ w') (hy'K : K ≤ y') :
    (sgenPhiP R T U e w' y' t q).hasFree v = false := by
  by_cases hvw' : v = w'
  · subst hvw'; hfpx [sgenPhiP]
  · by_cases hvy' : v = y'
    · subst hvy'; hfpx [sgenPhiP]
    · hfpx [sgenPhiP, hR.free]

private theorem sgenC1P_hasFree_of {R : ℕ → ℕ → FOFormulaP} {T C w y v : ℕ}
    (hvT : v ≠ T) (hvC : v ≠ C)
    (hR : v = w ∨ v = y ∨ (R w y).hasFree v = false) :
    (sgenC1P R T C w y).hasFree v = false := by
  by_cases hvw : v = w
  · subst hvw; simp [sgenC1P, FOFormulaP.hasFree, natEq_self]
  · by_cases hvy : v = y
    · subst hvy; simp [sgenC1P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
        natEq_self, FOFormulaP.natEq_false_of_ne' hvT]
    · rcases hR with rfl | rfl | hRw
      · exact absurd rfl hvw
      · exact absurd rfl hvy
      · simp [sgenC1P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
          FOFormulaP.natEq_false_of_ne' hvw, FOFormulaP.natEq_false_of_ne' hvT,
          FOFormulaP.natEq_false_of_ne' hvy, toFormulaP_hasFree, hasFree_foMemS,
          FOFormulaP.natEq_false_of_ne' hvC, hRw]

private theorem sgenC2P_hasFree_of {R : ℕ → ℕ → FOFormulaP} {T C w y v : ℕ}
    (hvT : v ≠ T) (hvC : v ≠ C)
    (hR : v = w ∨ v = y ∨ (R w y).hasFree v = false) :
    (sgenC2P R T C w y).hasFree v = false := by
  by_cases hvy : v = y
  · subst hvy; simp [sgenC2P, FOFormulaP.hasFree, natEq_self]
  · by_cases hvw : v = w
    · subst hvw; simp [sgenC2P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
        natEq_self, toFormulaP_hasFree, hasFree_foMemS,
        FOFormulaP.natEq_false_of_ne' hvy, FOFormulaP.natEq_false_of_ne' hvC]
    · rcases hR with rfl | rfl | hRw
      · exact absurd rfl hvw
      · exact absurd rfl hvy
      · simp [sgenC2P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
          FOFormulaP.natEq_false_of_ne' hvy, toFormulaP_hasFree, hasFree_foMemS,
          FOFormulaP.natEq_false_of_ne' hvC, FOFormulaP.natEq_false_of_ne' hvw,
          FOFormulaP.natEq_false_of_ne' hvT, hRw]

private theorem sgenC1P_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T C w y v : ℕ} (hvw : v ≠ w) (hvT : v ≠ T) (hvy : v ≠ y) (hvC : v ≠ C)
    (hvK : K ≤ v) (hwK : K ≤ w) (hyK : K ≤ y) :
    (sgenC1P R T C w y).hasFree v = false :=
  sgenC1P_hasFree_of hvT hvC (Or.inr (Or.inr (hR.free w y v hwK hyK hvK hvw hvy)))

private theorem sgenC2P_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T C w y v : ℕ} (hvy : v ≠ y) (hvC : v ≠ C) (hvw : v ≠ w) (hvT : v ≠ T)
    (hvK : K ≤ v) (hwK : K ≤ w) (hyK : K ≤ y) :
    (sgenC2P R T C w y).hasFree v = false :=
  sgenC2P_hasFree_of hvT hvC (Or.inr (Or.inr (hR.free w y v hwK hyK hvK hvw hvy)))

private def sgenPhiP_congr_t {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (_hR : Fam2P R K)
    (T U e w' y' : ℕ) {t₁ t₂ q : ℕ}
    (h1 : t₁ ≠ w') (h2 : t₂ ≠ w') (h3 : t₁ ≠ y') (h4 : t₂ ≠ y') :
    NDP AxPRaw [] (.imp (.eq t₁ t₂) (.iff (sgenPhiP R T U e w' y' t₁ q)
      (sgenPhiP R T U e w' y' t₂ q))) :=
  .impI (orCongrG (andCongrG (eqCongrIff_P NDP.hyp0 (.eqRefl U)) (NDP.iffRefl _))
    (exCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' h1.symm,
          FOFormulaP.natEq_false_of_ne' h2.symm]
      | tail _ ht => cases ht) (andCongrG (NDP.iffRefl _) (andCongrG (NDP.iffRefl _)
      (exCongr_free_P (fun χ hχ ↦ by cases hχ with
        | head =>
          simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' h3.symm,
            FOFormulaP.natEq_false_of_ne' h4.symm]
        | tail _ ht =>
          cases ht) (andCongrG (NDP.iffRefl _) (foSingM_congrP NDP.hyp0 (.eqRefl y'))))))))

private def sgenPhiP_congr_q {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (_hR : Fam2P R K)
    (T U e w' y' : ℕ) {t q₁ q₂ : ℕ} (h1 : q₁ ≠ w') (h2 : q₂ ≠ w') :
    NDP AxPRaw [] (.imp (.eq q₁ q₂) (.iff (sgenPhiP R T U e w' y' t q₁)
      (sgenPhiP R T U e w' y' t q₂))) :=
  .impI (orCongrG (andCongrG (NDP.iffRefl _) (eqCongrIff_P NDP.hyp0 (.eqRefl e)))
    (exCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' h1.symm,
          FOFormulaP.natEq_false_of_ne' h2.symm]
      | tail _ ht => cases ht) (andCongrG (NDP.iffRefl _)
      (andCongrG (foSingM_congrP NDP.hyp0 (.eqRefl w')) (NDP.iffRefl _)))))

private def sgenHsP (R : ℕ → ℕ → FOFormulaP) (T U e tb c d h w' y' : ℕ) : FOFormulaP :=
  .and (toFormulaP (foEmpty e)) (.and (.and (toFormulaP (foSubM T U))
    (.all tb (.not (toFormulaP (foSingM U tb)))))
    (.and (foHullPP (sgenPhiP R T U e w' y' d h) c d h)
      (foHullBP (sgenPhiP R T U e w' y' d e) c d)))

private theorem sgenHsP_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T U e tb c d h w' y' v : ℕ}
    (hve : v ≠ e) (hvT : v ≠ T) (hvU : v ≠ U) (hvtb : v ≠ tb) (hvc : v ≠ c)
    (hvK : K ≤ v) (hw'K : K ≤ w') (hy'K : K ≤ y') :
    (sgenHsP R T U e tb c d h w' y').hasFree v = false := by
  by_cases hvd : v = d
  · subst hvd
    by_cases hvh : v = h <;> hfpx [sgenHsP]
  · by_cases hvh : v = h
    · subst hvh
      have hs := sgenPhiP_hasFree hR hvd hvU hve hve hvT hvK hw'K hy'K
      hfpx [sgenHsP, hs]
    · have hs1 := sgenPhiP_hasFree hR hvd hvU hvh hve hvT hvK hw'K hy'K
      have hs2 := sgenPhiP_hasFree hR hvd hvU hve hve hvT hvK hw'K hy'K
      hfpx [sgenHsP, hs1, hs2]

private def nd_sgen_P_aux {Γ : List FOFormulaP} (R : ℕ → ℕ →
    FOFormulaP) (K T C w y B c : ℕ) (hR : Fam2P R K)
    (hT : T < K) (hC : K ≤ C) (hw : K ≤ w) (hy : K ≤ y) (hCw : C ≠ w) (hCy : C ≠ y) (hwy : w ≠ y)
    (hBK : K ≤ B) (hBT : T < B) (hBC : C < B) (hBw : w < B) (hBy : y < B)
    (hcB : B + 9 < c) (hcFr : (sgenPhiP R T (B + 1) B (B + 5) (B + 6) (B + 3) (B + 4)).freshVar ≤
      c) :
    NDP AxPRaw Γ (.ex C (.and (sgenC1P R T C w y) (sgenC2P R T C w y))) := by
  let e := B
  let U := B + 1
  let tb := B + 2
  let d := B + 3
  let h := B + 4
  let w' := B + 5
  let y' := B + 6
  let p := B + 7
  let sy := B + 8
  have hGoal_free : ∀ {v : ℕ}, B ≤ v →
      (FOFormulaP.ex C (.and (sgenC1P R T C w y) (sgenC2P R T C w y))).hasFree v = false := by
    intro v hv
    have hvC : v ≠ C := by omega
    have hvT : v ≠ T := by omega
    have hvw : v ≠ w := by omega
    have hvy : v ≠ y := by omega
    have hvK : K ≤ v := by omega
    simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
      FOFormulaP.natEq_false_of_ne' hvC,
      sgenC1P_hasFree hR hvw hvT hvy hvC hvK hw hy,
      sgenC2P_hasFree hR hvy hvC hvw hvT hvK hw hy]
  apply NDP.weakenNil
  refine NDP.exE_free (by hfp0) (hGoal_free (by omega)) (nd_empty_ex_P e) ?_
  refine NDP.exE_free (by hfp0) (hGoal_free (by omega))
    (nd_supply_P U T tb (by omega) (by omega) (by omega)) ?_
  have hhull :
    NDP AxPRaw [.and (toFormulaP (foSubM T U)) (.all tb (.not (toFormulaP (foSingM U tb)))),
    toFormulaP (foEmpty e)]
      (.ex c (.and (foHullPP (sgenPhiP R T U e w' y' d h) c d h) (foHullBP
        (sgenPhiP R T U e w' y' d e) c d))) :=
    hull_seed_P _ _ c d h e (sgenPhiP_onlyPred0 R hR.pred0 _ _ _ _ _ _ _)
      (FOFormulaP.predLenOK_always _)
      (FOFormulaP.usesVar_of_ge_freshVar _ hcFr)
      (sgenPhiP_congr_q hR T U e w' y' (by omega) (by omega))
      (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine NDP.exE_free (by hfp0) (hGoal_free (by omega)) hhull ?_
  let Hs : FOFormulaP := sgenHsP R T U e tb c d h w' y'
  have hHs :
    NDP AxPRaw [.and (foHullPP (sgenPhiP R T U e w' y' d h) c d h) (foHullBP
    (sgenPhiP R T U e w' y' d e) c d),
      .and (toFormulaP (foSubM T U)) (.all tb (.not (toFormulaP (foSingM U tb)))),
        toFormulaP (foEmpty e)] Hs :=
    NDP.andI NDP.hyp2 (NDP.andI NDP.hyp1 NDP.hyp0)
  refine .impE (NDP.weakenNil (show NDP AxPRaw [] (.imp Hs _) from .impI ?_)) hHs
  have hE : NDP AxPRaw [Hs] (toFormulaP (foEmpty e)) := NDP.andEL NDP.hyp0
  have hSL : NDP AxPRaw [Hs] (toFormulaP (foSubM T U)) := NDP.andEL (NDP.andEL (NDP.andER NDP.hyp0))
  have hSR : NDP AxPRaw [Hs] (.all tb (.not (toFormulaP (foSingM U tb)))) :=
    NDP.andER (NDP.andEL (NDP.andER NDP.hyp0))
  have hP : NDP AxPRaw [Hs] (foHullPP (sgenPhiP R T U e w' y' d h) c d h) :=
    NDP.andEL (NDP.andER (NDP.andER NDP.hyp0))
  have hBe : NDP AxPRaw [Hs] (foHullBP (sgenPhiP R T U e w' y' d e) c d) :=
    NDP.andER (NDP.andER (NDP.andER NDP.hyp0))
  have hHs_d : Hs.hasFree d = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_h : Hs.hasFree h = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_w' : Hs.hasFree w' = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_y' : Hs.hasFree y' = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_p : Hs.hasFree p = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_sy : Hs.hasFree sy = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_w : Hs.hasFree w = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) hw (by omega)
      (by omega)
  have hHs_y : Hs.hasFree y = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega)
      (by omega)
  have hR_wy_p : (R w y).hasFree p = false := hR.free w y p hw hy (by omega) (by omega) (by omega)
  have hR_wy_sy : (R w y).hasFree sy = false :=
    hR.free w y sy hw hy (by omega) (by omega) (by omega)
  have hR_wy_h : (R w y).hasFree h = false := hR.free w y h hw hy (by omega) (by omega) (by omega)
  have hR_wy_d : (R w y).hasFree d = false := hR.free w y d hw hy (by omega) (by omega) (by omega)
  have hR_wy_w' : (R w y).hasFree w' = false :=
    hR.free w y w' hw hy (by omega) (by omega) (by omega)
  have hR_wy_y' : (R w y).hasFree y' = false :=
    hR.free w y y' hw hy (by omega) (by omega) (by omega)
  have hR_wy'_y : (R w y').hasFree y = false := hR.free w y' y hw (by omega) hy hwy.symm (by omega)
  have hR_wy'_w' : (R w y').hasFree w' = false :=
    hR.free w y' w' hw (by omega) (by omega) (by omega) (by omega)
  have hR_w'y_w : (R w' y).hasFree w = false := hR.free w' y w (by omega) hy hw (by omega) hwy
  have hR_w'y'_w : (R w' y').hasFree w = false :=
    hR.free w' y' w (by omega) (by omega) hw (by omega) (by omega)
  have hR_w'y'_y : (R w' y').hasFree y = false :=
    hR.free w' y' y (by omega) (by omega) hy (by omega) (by omega)
  have hR_wy_C : (R w y).hasFree C = false := hR.free w y C hw hy hC hCw hCy
  have hUc : NDP AxPRaw [Hs] (.mem U c) := by
    have hex : NDP AxPRaw [Hs] (.ex d (sgenPhiP R T U e w' y' d e)) :=
      exI_via_eq_P (x := d) (y := U) (sgenPhiP_congr_t hR T U e w' y' (by omega) (by omega)
        (by omega) (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (NDP.orIL (NDP.andI (.eqRefl U) (.eqRefl e)))
    refine NDP.exE_free (by hfpa [hHs_d]) (by hfpa []) (hullB_elim_P hBe hex) ?_
    refine NDP.orE (NDP.andEL NDP.hyp0) (NDP.eqMemLE (NDP.andEL NDP.hyp0) (NDP.andER NDP.hyp1)) ?_
    have hPhi_de_w' : (sgenPhiP R T U e w' y' d e).hasFree w' = false :=
      sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    refine NDP.exE_free (by hfpa [hHs_w', hPhi_de_w']) (by hfpa []) NDP.hyp0 ?_
    exact NDP.efqE (foEmpty_elim_P (wkHs_P (by simp) hE) (foSingM_mem_self_P (NDP.andEL
      (NDP.andER NDP.hyp0))))
  have hC1 : NDP AxPRaw [Hs] (sgenC1P R T c w y) := by
    refine NDP.allI_free (by hfpa [hHs_w]) (.impI (.impI ?_))
    refine NDP.exE_free (by hfpa [hHs_p, hR_wy_p]) (by hfpa [hR_wy_p]) (nd_sing_ex_P (w := p)
      (x := w) (by omega)) ?_
    have hsub : NDP AxPRaw [toFormulaP (foSingM p w), .ex y (R w y), .mem w T,
      Hs] (toFormulaP (foSubM p U)) :=
      foSubM_of_sing_P NDP.hyp0 (foSubM_elim_P (wkHs_P (by simp) hSL) NDP.hyp2)
    have hBp : NDP AxPRaw [toFormulaP (foSingM p w), .ex y (R w y), .mem w T,
      Hs] (foHullBP (sgenPhiP R T U e w' y' d p) c d) :=
      hullP_hullB'_P _ _ (u := U) (sgenPhiP_congr_q hR T U e w' y' (by omega) (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (wkHs_P (by simp) hP) (wkHs_P (by simp) hUc) hsub
    refine NDP.exE_free (by hfpa [hHs_y]) (by hfpa []) NDP.hyp1 ?_
    refine NDP.exE_free (by hfpa [hHs_sy, hR_wy_sy]) (by hfpa [hR_wy_sy]) (nd_sing_ex_P (w := sy)
      (x := y) (by omega)) ?_
    have hY : NDP AxPRaw [toFormulaP (foSingM sy y), R w y, toFormulaP (foSingM p w), .ex y (R w y),
      .mem w T, Hs]
        (.ex y' (.and (R w y') (toFormulaP (foSingM sy y')))) :=
      exI_via_eq_P (x := y') (y := y)
        (.impI (andCongrG (rcg_P hR (by omega) (by omega) (by omega) (by omega)
          (.eqRefl w) NDP.hyp0)
          (foSingM_congrP (.eqRefl sy) NDP.hyp0))) (by hfpa [hR_wy_y']) (NDP.andI NDP.hyp1 NDP.hyp0)
    have hW : NDP AxPRaw [toFormulaP (foSingM sy y), R w y, toFormulaP (foSingM p w), .ex y (R w y),
      .mem w T, Hs]
        (.ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM p w'))
          (.ex y' (.and (R w' y') (toFormulaP (foSingM sy y'))))))) :=
      exI_via_eq_P (x := w') (y := w)
        (.impI (andCongrG (memCongrIff_P NDP.hyp0 (.eqRefl T)) (andCongrG (foSingM_congrP
          (.eqRefl p) NDP.hyp0)
          (exCongr_free_P (by hfpa []) (andCongrG
            (rcg_P hR (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y'))
              (NDP.iffRefl _))))))
        (by hfpa [hR_wy'_w']) (NDP.andI hyp4P (NDP.andI NDP.hyp2 hY))
    have hex : NDP AxPRaw [toFormulaP (foSingM sy y), R w y, toFormulaP (foSingM p w),
      .ex y (R w y), .mem w T, Hs]
        (.ex d (sgenPhiP R T U e w' y' d p)) :=
      exI_via_eq_P (x := d) (y := sy) (sgenPhiP_congr_t hR T U e w' y' (by omega) (by omega)
        (by omega) (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (NDP.orIR hW)
    refine NDP.exE_free (by hfpa [hHs_d, hR_wy_d]) (by hfpa [hR_wy_d]) (hullB_elim_P (NDP.weaken1
      (NDP.weaken1 hBp)) hex) ?_
    refine NDP.orE (NDP.andEL NDP.hyp0) ?_ ?_
    · exact NDP.efqE (foEmpty_elim_P (wkHs_P (by simp) hE) (NDP.eqMemRE (NDP.andER NDP.hyp0)
        (foSingM_mem_self_P hyp4P)))
    · have hPhi_dp_w' : (sgenPhiP R T U e w' y' d p).hasFree w' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      have hPhi_dp_y' : (sgenPhiP R T U e w' y' d p).hasFree y' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      refine NDP.exE_free (by hfpa [hHs_w', hPhi_dp_w', hR_wy_w']) (by hfpa [hR_wy_w']) NDP.hyp0 ?_
      refine NDP.exE_free (by hfpa [hHs_y', hPhi_dp_y', hR_wy_y']) (by hfpa [hR_wy_y'])
        (NDP.andER (NDP.andER NDP.hyp0)) ?_
      have hw'w : NDP AxPRaw [.and (R w' y') (toFormulaP (foSingM d y')),
          .and (.mem w' T) (.and (toFormulaP (foSingM p w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM d y'))))),
          .ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM p w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM d y')))))),
          .and (sgenPhiP R T U e w' y' d p) (.mem d c), toFormulaP (foSingM sy y), R w y,
            toFormulaP (foSingM p w), .ex y (R w y),
          .mem w T, Hs] (.eq w' w) :=
        foSingM_eq_of_mem_P (NDP.weaken1 (NDP.weaken1 hyp4P)) (foSingM_mem_self_P
          (NDP.andEL (NDP.andER NDP.hyp1)))
      have hR' :=
        NDP.impE (NDP.iffEL (rcg_P hR (by omega) (by omega) (by omega) (by omega) hw'w
        (.eqRefl y')))
        (NDP.andEL NDP.hyp0)
      exact exI_via_eq_P (x := y) (y := y')
        (.impI (andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl c))
          (rcg_P hR (by omega) (by omega) (by omega) (by omega) (.eqRefl w) NDP.hyp0)))
        (by hfpa [hR_wy'_y]) (NDP.andI (foMemS_intro_P (NDP.andER NDP.hyp0) (NDP.andER NDP.hyp3))
          hR')
  have hC2 : NDP AxPRaw [Hs] (sgenC2P R T c w y) := by
    refine NDP.allI_free (by hfpa [hHs_y]) (.impI ?_)
    refine foMemS_elim_P (w := sy) (by hfpa [hHs_sy]) (by hfpa [hR_wy_sy]) (by omega)
      (by omega) NDP.hyp0 ?_
    have hex : NDP AxPRaw [.and (toFormulaP (foSingM sy y)) (.mem sy c), toFormulaP (foMemS y c),
      Hs] (.ex h (sgenPhiP R T U e w' y' sy h)) :=
      hullP_upper'_P _ _ (u := sy) (sgenPhiP_congr_t hR T U e w' y' (by omega) (by omega) (by omega)
        (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (wkHs_P (by simp) hP) (NDP.andER NDP.hyp0)
    refine NDP.exE_free (by hfpa [hHs_h]) (by hfpa [hR_wy_h]) hex ?_
    refine NDP.orE NDP.hyp0 ?_ ?_
    · have hUy : NDP AxPRaw [.and (.eq sy U) (.eq h e), sgenPhiP R T U e w' y' sy h,
          .and (toFormulaP (foSingM sy y)) (.mem sy c), toFormulaP (foMemS y c),
            Hs] (toFormulaP (foSingM U y)) :=
        .impE (NDP.iffEL (foSingM_congrP (NDP.andEL NDP.hyp0) (.eqRefl y))) (NDP.andEL NDP.hyp2)
      have hn : NDP AxPRaw [.and (.eq sy U) (.eq h e), sgenPhiP R T U e w' y' sy h,
          .and (toFormulaP (foSingM sy y)) (.mem sy c), toFormulaP (foMemS y c),
            Hs] (.not (toFormulaP (foSingM U y))) :=
        allE_via_eq_P (x := tb) (y := y)
          (.impI (NDP.notCongr (foSingM_congrP (.eqRefl U) NDP.hyp0)))
          (by hfpa []) (wkHs_P (by simp) hSR)
      exact NDP.efqE (NDP.notE hn hUy)
    · have hPhi_sy_w' : (sgenPhiP R T U e w' y' sy h).hasFree w' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      have hPhi_sy_y' : (sgenPhiP R T U e w' y' sy h).hasFree y' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      refine NDP.exE_free (by hfpa [hHs_w', hPhi_sy_w']) (by hfpa [hR_wy_w']) NDP.hyp0 ?_
      refine NDP.exE_free (by hfpa [hHs_y', hPhi_sy_y']) (by hfpa [hR_wy_y']) (NDP.andER
        (NDP.andER NDP.hyp0)) ?_
      have hy'y : NDP AxPRaw [.and (R w' y') (toFormulaP (foSingM sy y')),
          .and (.mem w' T) (.and (toFormulaP (foSingM h w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM sy y'))))),
          .ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM h w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM sy y')))))),
          sgenPhiP R T U e w' y' sy h, .and (toFormulaP (foSingM sy y)) (.mem sy c),
            toFormulaP (foMemS y c), Hs] (.eq y' y) :=
        foSingM_eq_of_mem_P (NDP.andEL hyp4P) (foSingM_mem_self_P (NDP.andER NDP.hyp0))
      have hR' :=
        NDP.impE (NDP.iffEL (rcg_P hR (by omega) (by omega) (by omega) (by omega)
        (.eqRefl w') hy'y))
        (NDP.andEL NDP.hyp0)
      exact exI_via_eq_P (x := w) (y := w')
        (.impI (andCongrG (memCongrIff_P NDP.hyp0 (.eqRefl T))
          (rcg_P hR (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y))))
        (by hfpa [hR_w'y_w]) (NDP.andI (NDP.andEL NDP.hyp1) hR')
  exact exI_via_eq_P (x := C) (y := c)
    (.impI (andCongrG
      (allCongr_free_P (by hfpa [hR_wy_C]) (NDP.impCongr (NDP.iffRefl _) (NDP.impCongr
        (NDP.iffRefl _)
        (exCongr_free_P (by hfpa [hR_wy_C]) (andCongrG (foMemS_congrP (.eqRefl y) NDP.hyp0)
          (NDP.iffRefl _))))))
      (allCongr_free_P (by hfpa [hR_wy_C]) (NDP.impCongr (foMemS_congrP (.eqRefl y) NDP.hyp0)
        (NDP.iffRefl _)))))
    (by
      have hC_ne_c : C ≠ c := by omega
      have hC_ne_T : C ≠ T := by omega
      change ((sgenC1P R T c w y).and (sgenC2P R T c w y)).hasFree C = false
      simp [FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not,
        sgenC1P_hasFree hR hCw hC_ne_T hCy hC_ne_c hC hw hy,
        sgenC2P_hasFree hR hCy hC_ne_c hCw hC_ne_T hC hw hy]) (NDP.andI hC1 hC2)

private def nd_sgen_P {Γ : List FOFormulaP} (R : ℕ → ℕ →
    FOFormulaP) (K T C w y : ℕ) (hR : Fam2P R K)
    (hT : T < K) (hC : K ≤ C) (hw : K ≤ w) (hy : K ≤ y) (hCw : C ≠ w) (hCy : C ≠ y) (hwy : w ≠ y) :
    NDP AxPRaw Γ (.ex C (.and (sgenC1P R T C w y) (sgenC2P R T C w y))) :=
  let B := max (max K T) (max C (max w y)) + 1
  let c := max (B + 9) (sgenPhiP R T (B + 1) B (B + 5) (B + 6) (B + 3) (B + 4)).freshVar + 1
  nd_sgen_P_aux R K T C w y B c hR hT hC hw hy hCw hCy hwy
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 4b. `kit_coll_P` -/

def collRP (θ : ℕ → ℕ → FOFormulaP) (u₀ : ℕ) : ℕ → ℕ → FOFormulaP := fun a b ↦
  .ex u₀ (.and (toFormulaP (foSingM a u₀)) (θ u₀ b))

private theorem collRP_hasFree {θ : ℕ → ℕ → FOFormulaP} {K : ℕ} (hθ : Fam2P θ K)
    {u₀ a b v : ℕ} (hva : v ≠ a) (hvb : v ≠ b) (hvK : K ≤ v) (hu₀K : K ≤ u₀) (hbK : K ≤ b) :
    (collRP θ u₀ a b).hasFree v = false := by
  by_cases hvu : v = u₀
  · subst hvu; hfpx [collRP]
  · hfpx [collRP, hθ.free]

private def cRc_P {θ : ℕ → ℕ → FOFormulaP} {K : ℕ} (hθ : Fam2P θ K) (u₀ : ℕ) (hu₀ : K ≤ u₀)
    {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha1 : a₁ ≠ u₀) (ha2 : a₂ ≠ u₀) (hb1 : b₁ ≠ u₀) (hb2 : b₂ ≠ u₀) (hb1K : K ≤ b₁) (hb2K : K ≤ b₂)
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (collRP θ u₀ a₁ b₁) (collRP θ u₀ a₂ b₂)) := by
  have h :
    NDP AxPRaw [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (collRP θ u₀ a₁ b₁)
    (collRP θ u₀ a₂ b₂)))) :=
    .impI (.impI (exCongr_free_P (by hfpx [hθ.free]) (andCongrG (foSingM_congrP NDP.hyp1
      (.eqRefl u₀))
      (rcg_P hθ hu₀ hu₀ hb1K hb2K (.eqRefl u₀) NDP.hyp0))))
  exact .impE (.impE (NDP.weakenNil h) ha) hb

private def fam2_collRP {θ : ℕ → ℕ → FOFormulaP} {K : ℕ} (hθ : Fam2P θ K) (u₀ K' : ℕ)
    (hu₀ : K ≤ u₀) (hK' : u₀ < K') : Fam2P (collRP θ u₀) K' where
  free a b v _ _ hv h1 h2 := by hfpx [collRP, hθ.free]
  congr _ _ _ _ h1 h2 h3 h4 :=
    .impI (.impI (cRc_P hθ u₀ hu₀ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) NDP.hyp1 NDP.hyp0))
  pred0 a b := by simp [collRP, hθ.pred0]

private def kit_coll_P_aux (Γ : List FOFormulaP) (θ : ℕ → ℕ →
    FOFormulaP) (K Bv A u y B : ℕ) (hθ : Fam2P θ K)
    (hBK : K ≤ Bv) (huK : K ≤ u) (hyK : K ≤ y) (hBu : Bv ≠ u) (hBy : Bv ≠ y) (huy : u ≠ y)
    (hAB : A ≠ Bv) (hAu : A ≠ u) (hAy : A ≠ y)
    (hB_K : K ≤ B) (hB_A : A < B) (hB_Bv : Bv < B) (hB_u : u < B) (hB_y : y < B) :
    NDP AxPRaw Γ (.imp (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y))))
      (.ex Bv (.and (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (.and (toFormulaP (foMemS y Bv))
        (θ u y)))))
        (.all y (.imp (toFormulaP (foMemS y Bv)) (.ex u (.and (toFormulaP (foMemS u A))
          (θ u y)))))))) := by
  let u₀ := B
  let K' := B + 1
  let c := K'
  let w := K' + 1
  let yv := K' + 2
  let ww := K' + 3
  let hC := fam2_collRP hθ u₀ K' (by omega) (by omega)
  let Hgen : FOFormulaP := .and (sgenC1P (collRP θ u₀) A c w yv) (sgenC2P (collRP θ u₀) A c w yv)
  have hc_K : K ≤ c := by omega
  have hu0_K : K ≤ u₀ := by omega
  have hw_K : K ≤ w := by omega
  have hyv_K : K ≤ yv := by omega
  have hww_K : K ≤ ww := by omega
  have hHgen_free : ∀ {v : ℕ}, K ≤ v → v ≠ A → v ≠ c → Hgen.hasFree v = false := by
    intro v hvK hvA hvc
    have hcr : v = w ∨ v = yv ∨ (collRP θ u₀ w yv).hasFree v = false := by
      by_cases hvw : v = w
      · exact Or.inl hvw
      · by_cases hvyv : v = yv
        · exact Or.inr (Or.inl hvyv)
        · exact Or.inr (Or.inr (collRP_hasFree hθ hvw hvyv hvK hu0_K hyv_K))
    simp [Hgen, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not,
      sgenC1P_hasFree_of hvA hvc hcr, sgenC2P_hasFree_of hvA hvc hcr]
  have hHgen_u : Hgen.hasFree u = false := hHgen_free huK hAu.symm (by omega)
  have hHgen_ww : Hgen.hasFree ww = false := hHgen_free hww_K (by omega) (by omega)
  have hHgen_y : Hgen.hasFree y = false := hHgen_free hyK hAy.symm (by omega)
  have hHgen_yv : Hgen.hasFree yv = false := hHgen_free hyv_K (by omega) (by omega)
  have hHgen_u0 : Hgen.hasFree u₀ = false := hHgen_free hu0_K (by omega) (by omega)
  have hHgen_w : Hgen.hasFree w = false := hHgen_free hw_K (by omega) (by omega)
  have hColl_w_yv_u0 : (collRP θ u₀ w yv).hasFree u₀ = false := by
    simp [collRP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  have hColl_ww_yv_u0 : (collRP θ u₀ ww yv).hasFree u₀ = false := by
    simp [collRP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  have hColl_w_y_u0 : (collRP θ u₀ w y).hasFree u₀ = false := by
    simp [collRP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  have hColl_ww_y_yv : (collRP θ u₀ ww y).hasFree yv = false :=
    collRP_hasFree hθ (by omega) (by omega) hyv_K hu0_K hyK
  have hColl_w_y_yv : (collRP θ u₀ w y).hasFree yv = false :=
    collRP_hasFree hθ (by omega) (by omega) hyv_K hu0_K hyK
  have hColl_ww_yv_w : (collRP θ u₀ ww yv).hasFree w = false :=
    collRP_hasFree hθ (by omega) (by omega) hw_K hu0_K hyv_K
  apply NDP.weakenNil
  refine .impI ?_
  refine NDP.exE_free (by hfpx [hθ.free]) (by hfpx [hθ.free])
    (nd_sgen_P (collRP θ u₀) K' A c w yv hC (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  have hC1 : NDP AxPRaw [Hgen,
      .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
      (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (.and (toFormulaP (foMemS y c)) (θ u y))))) :=
        by
    refine NDP.allI_free (by hfpx [hHgen_u]) (.impI ?_)
    refine foMemS_elim_P (w := ww) (by hfpx [hHgen_ww, hθ.free])
      (by hfpx [hθ.free]) (by omega) (by omega) NDP.hyp0 ?_
    have h1 : NDP AxPRaw [.and (toFormulaP (foSingM ww u)) (.mem ww A), toFormulaP (foMemS u A),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
        (.imp (.mem ww A) (.imp (.ex yv (collRP θ u₀ ww yv))
          (.ex yv (.and (toFormulaP (foMemS yv c)) (collRP θ u₀ ww yv))))) :=
      allE_via_eq_P (x := w) (y := ww)
        (.impI (NDP.impCongr (memCongrIff_P NDP.hyp0 (.eqRefl A))
          (NDP.impCongr (exCongr_free_P (by hfpx [collRP_hasFree hθ])
              (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
                NDP.hyp0 (.eqRefl yv)))
            (exCongr_free_P (by hfpx [collRP_hasFree hθ]) (andCongrG (NDP.iffRefl _)
              (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
                NDP.hyp0 (.eqRefl yv)))))))
        (by hfpx [hColl_ww_yv_w]) (NDP.andEL NDP.hyp2)
    have hθex : NDP AxPRaw [.and (toFormulaP (foSingM ww u)) (.mem ww A), toFormulaP (foMemS u A),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))] (.ex y (θ u y)) :=
      .impE (NDP.allE_same_any NDP.hyp3) NDP.hyp1
    refine NDP.exE_free (by hfpx [hHgen_y, hθ.free]) (by hfpx [hθ.free]) hθex ?_
    have hexR : NDP AxPRaw [θ u y, .and (toFormulaP (foSingM ww u)) (.mem ww A),
      toFormulaP (foMemS u A),
        Hgen,
          .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))] (.ex yv (collRP θ u₀ ww yv)) :=
      exI_via_eq_P (x := yv) (y := y)
        (.impI (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (.eqRefl ww) NDP.hyp0))
        (by hfpx [hColl_ww_y_yv])
        (exI_via_eq_P (x := u₀) (y := u)
          (.impI (andCongrG (foSingM_congrP (.eqRefl ww) NDP.hyp0)
            (rcg_P hθ (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y))))
          (by hfpx [hθ.free]) (NDP.andI (NDP.andEL NDP.hyp1) NDP.hyp0))
    refine NDP.exE_free (by hfpx [hHgen_yv, hθ.free]) (by hfpx [hθ.free])
      (.impE (.impE (NDP.weaken1 h1) (NDP.andER NDP.hyp1)) hexR) ?_
    refine NDP.exE_free (by hfpx [hHgen_u0, hColl_ww_yv_u0, hθ.free]) (by hfpx [hθ.free])
      (NDP.andER NDP.hyp0) ?_
    have hu₀u : NDP AxPRaw [.and (toFormulaP (foSingM ww u₀)) (θ u₀ yv),
        .and (toFormulaP (foMemS yv c)) (collRP θ u₀ ww yv),
        θ u y, .and (toFormulaP (foSingM ww u)) (.mem ww A), toFormulaP (foMemS u A),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))] (.eq u₀ u) :=
      foSingM_eq_of_mem_P (NDP.andEL NDP.hyp3) (foSingM_mem_self_P (NDP.andEL NDP.hyp0))
    have hθu :=
      NDP.impE (NDP.iffEL (rcg_P hθ (by omega) (by omega) (by omega) (by omega) hu₀u (.eqRefl yv)))
      (NDP.andER NDP.hyp0)
    exact exI_via_eq_P (x := y) (y := yv)
      (.impI (andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl c))
        (rcg_P hθ (by omega) (by omega) (by omega) (by omega) (.eqRefl u) NDP.hyp0)))
      (by hfpx [hθ.free]) (NDP.andI (NDP.andEL NDP.hyp1) hθu)
  have hC2 : NDP AxPRaw [Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
      (.all y (.imp (toFormulaP (foMemS y c)) (.ex u (.and (toFormulaP (foMemS u A)) (θ u y))))) :=
        by
    refine NDP.allI_free (by hfpx [hHgen_y]) (.impI ?_)
    have h2 : NDP AxPRaw [toFormulaP (foMemS y c),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
        (.imp (toFormulaP (foMemS y c)) (.ex w (.and (.mem w A) (collRP θ u₀ w y)))) :=
      allE_via_eq_P (x := yv) (y := y)
        (.impI (NDP.impCongr (foMemS_congrP NDP.hyp0 (.eqRefl c))
          (exCongr_free_P (by hfpx [collRP_hasFree hθ]) (andCongrG (NDP.iffRefl _)
            (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)
              (.eqRefl w) NDP.hyp0)))))
        (by hfpx [hColl_w_y_yv]) (NDP.andER NDP.hyp1)
    refine NDP.exE_free (by hfpx [hHgen_w, hθ.free]) (by hfpx [hθ.free]) (.impE h2 NDP.hyp0) ?_
    refine NDP.exE_free (by hfpx [hHgen_u0, hColl_w_y_u0, hθ.free]) (by hfpx [hθ.free])
      (NDP.andER NDP.hyp0) ?_
    exact exI_via_eq_P (x := u) (y := u₀)
      (.impI (andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl A))
        (rcg_P hθ (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y))))
      (by hfpx [hθ.free]) (NDP.andI (foMemS_intro_P (NDP.andEL NDP.hyp0) (NDP.andEL NDP.hyp1))
        (NDP.andER NDP.hyp0))
  exact exI_via_eq_P (x := Bv) (y := c)
    (.impI (andCongrG
      (allCongr_free_P (by hfpx [hθ.free]) (NDP.impCongr (NDP.iffRefl _)
        (exCongr_free_P (by hfpx [hθ.free]) (andCongrG (foMemS_congrP (.eqRefl y) NDP.hyp0)
          (NDP.iffRefl _)))))
      (allCongr_free_P (by hfpx [hθ.free]) (NDP.impCongr (foMemS_congrP (.eqRefl y) NDP.hyp0)
        (NDP.iffRefl _)))))
    (by hfpx [hθ.free]) (NDP.andI hC1 hC2)

private def kit_coll_P (Γ : List FOFormulaP) (θ : ℕ → ℕ →
    FOFormulaP) (K Bv A u y : ℕ) (hθ : Fam2P θ K)
    (hBK : K ≤ Bv) (huK : K ≤ u) (hyK : K ≤ y) (hBu : Bv ≠ u) (hBy : Bv ≠ y) (huy : u ≠ y)
    (hAB : A ≠ Bv) (hAu : A ≠ u) (hAy : A ≠ y) :
    NDP AxPRaw Γ (.imp (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y))))
      (.ex Bv (.and (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (.and (toFormulaP (foMemS y Bv))
        (θ u y)))))
        (.all y (.imp (toFormulaP (foMemS y Bv)) (.ex u (.and (toFormulaP (foMemS u A))
          (θ u y)))))))) :=
  let B := max (max K A) (max Bv (max u y)) + 1
  kit_coll_P_aux Γ θ K Bv A u y B hθ hBK huK hyK hBu hBy huy hAB hAu hAy
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 4c. `kit_sep_P` -/

def sepPhiP (ψ : ℕ → FOFormulaP) (A e z₀ t q : ℕ) : FOFormulaP :=
  .or (.and (.eq t A) (.eq q e))
    (.and (.mem t A) (.and (toFormulaP (foSingM q t)) (.ex z₀ (.and (toFormulaP (foSingM t z₀))
      (ψ z₀)))))

private theorem sepPhiP_onlyPred0 (ψ : ℕ → FOFormulaP) (hψ0 : ∀ a, (ψ a).onlyPred0 = true)
    (A e z₀ t q : ℕ) : (sepPhiP ψ A e z₀ t q).onlyPred0 = true := by
  simp [sepPhiP, FOFormulaP.onlyPred0, hψ0]

private theorem sepPhiP_hasFree {ψ : ℕ → FOFormulaP} {K : ℕ} (hψ : Fam1P ψ K)
    {A e z₀ t q v : ℕ} (hvt : v ≠ t) (hvA : v ≠ A) (hvq : v ≠ q) (hve : v ≠ e)
    (hvK : K ≤ v) (hz₀K : K ≤ z₀) :
    (sepPhiP ψ A e z₀ t q).hasFree v = false := by
  by_cases hvz : v = z₀
  · subst hvz; hfpx [sepPhiP]
  · hfpx [sepPhiP, hψ.free]

private def sepPhiP_congr_t {ψ : ℕ →
    FOFormulaP} (A e z₀ : ℕ) {t₁ t₂ q : ℕ} (h1 : t₁ ≠ z₀) (h2 : t₂ ≠ z₀) :
    NDP AxPRaw [] (.imp (.eq t₁ t₂) (.iff (sepPhiP ψ A e z₀ t₁ q) (sepPhiP ψ A e z₀ t₂ q))) :=
  .impI (orCongrG (andCongrG (eqCongrIff_P NDP.hyp0 (.eqRefl A)) (NDP.iffRefl _))
    (andCongrG (memCongrIff_P NDP.hyp0 (.eqRefl A)) (andCongrG (foSingM_congrP (.eqRefl q) NDP.hyp0)
      (exCongr_free_P (by hfp0) (andCongrG (foSingM_congrP NDP.hyp0 (.eqRefl z₀))
        (NDP.iffRefl _))))))

private def sepPhiP_congr_q (ψ : ℕ → FOFormulaP) (A e z₀ : ℕ) {t q₁ q₂ : ℕ} :
    NDP AxPRaw [] (.imp (.eq q₁ q₂) (.iff (sepPhiP ψ A e z₀ t q₁) (sepPhiP ψ A e z₀ t q₂))) :=
  .impI (orCongrG (andCongrG (NDP.iffRefl _) (eqCongrIff_P NDP.hyp0 (.eqRefl e)))
    (andCongrG (NDP.iffRefl _) (andCongrG (foSingM_congrP NDP.hyp0 (.eqRefl t)) (NDP.iffRefl _))))

private def sep_final_P {Γ : List FOFormulaP} (ψ : ℕ →
    FOFormulaP) (K B A z u X : ℕ) (hψ : Fam1P ψ K)
    (hBK : K ≤ B) (hzK : K ≤ z) (hBz : B ≠ z) (hBu : B ≠ u) (hAB : A ≠ B) (hXB : X ≠ B) (hXz : X ≠
      z) (hXu : X ≠ u)
    (hb : NDP AxPRaw Γ (.and (.all u (.imp (.mem u X) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z X)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) :
    NDP AxPRaw Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z B)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) :=
  exI_via_eq_P (x := B) (y := X)
    (.impI (andCongrG (allCongr_free_P (by hfpa []) (NDP.impCongr (memCongrIff_P
      (.eqRefl u) NDP.hyp0)
        (NDP.iffRefl _)))
      (allCongr_free_P (by hfpa [hψ.free]) (iffCongrG (foMemS_congrP (.eqRefl z) NDP.hyp0)
        (NDP.iffRefl _)))))
    (by hfpa [hψ.free]) hb

private def kit_sep_P_aux (Γ : List FOFormulaP) (ψ : ℕ →
    FOFormulaP) (K B A z u Bb c : ℕ) (hψ : Fam1P ψ K)
    (hBK : K ≤ B) (_hzK : K ≤ z) (_huK : K ≤ u) (hBz : B ≠ z) (hBu : B ≠ u) (_hzu : z ≠
      u) (hAB : A ≠ B)
    (hAz : A ≠ z) (hAu : A ≠ u)
    (hBb_K : K ≤ Bb) (hBb_A : A < Bb) (hBb_B : B < Bb) (hBb_z : z < Bb) (hBb_u : u < Bb)
    (hcB : Bb + 8 < c) (hcFr : (sepPhiP ψ A Bb (Bb + 5) (Bb + 3) (Bb + 4)).freshVar ≤ c) :
    NDP AxPRaw Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z B)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) := by
  let e := Bb
  let w₀ := Bb + 1
  let z₁ := Bb + 2
  let d := Bb + 3
  let h := Bb + 4
  let z₀ := Bb + 5
  let ww := Bb + 6
  let p := Bb + 7
  apply NDP.weakenNil
  refine NDP.byCases (φ := .ex w₀ (toFormulaP (foSingM A w₀))) ?_ ?_
  · refine NDP.exE_free (by hfp0) (by hfpx [hψ.free]) NDP.hyp0 ?_
    refine NDP.byCases (φ := .ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁))) ?_ ?_
    · refine NDP.exE_free (by hfp0) (by hfpx [hψ.free]) NDP.hyp0 ?_
      refine sep_final_P ψ K B A z u A hψ hBK _hzK hBz hBu hAB hAB hAz hAu
        (NDP.andI (NDP.allI_free (by hfpx [hψ.free]) (.impI (NDP.orIL NDP.hyp0)))
          (NDP.allI_free (by hfpx [hψ.free]) (NDP.iffI (.impI (NDP.andI NDP.hyp0 ?_))
            (.impI (NDP.andEL NDP.hyp0)))))
      refine foMemS_elim_P (w := ww) (by hfpx [hψ.free]) (by hfpx [hψ.free]) (by omega)
        (by omega) NDP.hyp0 ?_
      have hww : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A), toFormulaP (foMemS z A),
          .and (toFormulaP (foSingM w₀ z₁)) (ψ z₁),
          .ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁)), toFormulaP (foSingM A w₀),
          .ex w₀ (toFormulaP (foSingM A w₀))] (.eq ww w₀) :=
        foSingM_eq_of_mem_P hyp4P (NDP.andER NDP.hyp0)
      have hzz₁ : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A), toFormulaP (foMemS z A),
          .and (toFormulaP (foSingM w₀ z₁)) (ψ z₁),
          .ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁)), toFormulaP (foSingM A w₀),
          .ex w₀ (toFormulaP (foSingM A w₀))] (.eq z z₁) :=
        foSingM_eq_of_mem_P (NDP.andEL NDP.hyp2) (NDP.eqMemRE hww (foSingM_mem_self_P
          (NDP.andEL NDP.hyp0)))
      exact .impE (NDP.iffER (psc_P hψ (by omega) (by omega) hzz₁)) (NDP.andER NDP.hyp2)
    · refine NDP.exE_free (by hfpx [hψ.free]) (by hfpx [hψ.free]) (nd_empty_ex_P e) ?_
      refine sep_final_P ψ K B A z u e hψ hBK _hzK hBz hBu hAB (by omega) (by omega) (by omega)
        (NDP.andI (NDP.allI_free (by hfpx [hψ.free])
          (.impI (NDP.efqE (foEmpty_elim_P NDP.hyp1 NDP.hyp0))))
          (NDP.allI_free (by hfpx [hψ.free]) (NDP.iffI (.impI ?_) (.impI ?_))))
      · refine foMemS_elim_P (w := ww) (by hfpx [hψ.free]) (by hfpx [hψ.free]) (by omega)
          (by omega) NDP.hyp0 ?_
        exact NDP.efqE (foEmpty_elim_P NDP.hyp2 (NDP.andER NDP.hyp0))
      · refine foMemS_elim_P (w := ww) (by hfpx [hψ.free]) (by hfpx [hψ.free]) (by omega) (by omega)
          (NDP.andEL NDP.hyp0) ?_
        have hww : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z),
            toFormulaP (foEmpty e),
            .not (.ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁))), toFormulaP (foSingM A w₀),
            .ex w₀ (toFormulaP (foSingM A w₀))] (.eq ww w₀) :=
          foSingM_eq_of_mem_P hyp4P (NDP.andER NDP.hyp0)
        have hw₀z : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z),
            toFormulaP (foEmpty e),
            .not (.ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁))), toFormulaP (foSingM A w₀),
            .ex w₀ (toFormulaP (foSingM A w₀))] (toFormulaP (foSingM w₀ z)) :=
          .impE (NDP.iffEL (foSingM_congrP hww (.eqRefl z))) (NDP.andEL NDP.hyp0)
        exact NDP.efqE (NDP.notE NDP.hyp3 (exI_via_eq_P (x := z₁) (y := z)
          (.impI (andCongrG (foSingM_congrP (.eqRefl w₀) NDP.hyp0) (psc_P hψ (by omega)
            (by omega) NDP.hyp0)))
          (by hfpx [hψ.free]) (NDP.andI hw₀z (NDP.andER NDP.hyp1))))
  · refine NDP.exE_free (by hfp0) (by hfpx [hψ.free]) (nd_empty_ex_P e) ?_
    have hhull : NDP AxPRaw [toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))]
        (.ex c (.and (foHullPP (sepPhiP ψ A e z₀ d h) c d h)
          (foHullBP (sepPhiP ψ A e z₀ d e) c d))) :=
      hull_seed_P _ _ c d h e (sepPhiP_onlyPred0 ψ hψ.pred0 _ _ _ _ _)
        (FOFormulaP.predLenOK_always _)
        (FOFormulaP.usesVar_of_ge_freshVar _ hcFr) (sepPhiP_congr_q ψ A e z₀)
        (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    let Hsep : FOFormulaP :=
      .and (foHullPP (sepPhiP ψ A e z₀ d h) c d h) (foHullBP (sepPhiP ψ A e z₀ d e) c d)
    have hHsep_free : ∀ {v : ℕ}, K ≤ v → v ≠ d → v ≠ A → v ≠ h → v ≠ e → v ≠ c →
        (foHullPP (sepPhiP ψ A e z₀ d h) c d h).hasFree v = false ∧
        (foHullBP (sepPhiP ψ A e z₀ d e) c d).hasFree v = false := by
      intro v hvK hvd hvA hvh hve hvc
      have h1 : (sepPhiP ψ A e z₀ d h).hasFree v = false :=
        sepPhiP_hasFree hψ hvd hvA hvh hve hvK (by omega)
      have h2 : (sepPhiP ψ A e z₀ d e).hasFree v = false :=
        sepPhiP_hasFree hψ hvd hvA hve hve hvK (by omega)
      constructor <;> simp [FOFormulaP.hasFree,
        foHullPP, foHullSP, foHullBP, foSubP, FOFormulaP.not,
        FOFormulaP.natEq_false_of_ne' hvd, FOFormulaP.natEq_false_of_ne' hvh,
        FOFormulaP.natEq_false_of_ne' hvc, h1, h2]
    have hHsep_d : (foHullPP (sepPhiP ψ A e z₀ d h) c d h).hasFree d = false ∧
        (foHullBP (sepPhiP ψ A e z₀ d e) c d).hasFree d = false := by
      constructor <;> simp [FOFormulaP.hasFree,
        foHullPP, foHullSP, foHullBP, foSubP, FOFormulaP.not, natEq_self,
        FOFormulaP.natEq_false_of_ne' (show d ≠ h by omega),
        FOFormulaP.natEq_false_of_ne' (show d ≠ c by omega)]
    have hHsep_h : (foHullPP (sepPhiP ψ A e z₀ d h) c d h).hasFree h = false ∧
        (foHullBP (sepPhiP ψ A e z₀ d e) c d).hasFree h = false := by
      have h2 : (sepPhiP ψ A e z₀ d e).hasFree h = false :=
        sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      constructor <;> simp [FOFormulaP.hasFree,
        foHullPP, foHullSP, foHullBP, foSubP, FOFormulaP.not, natEq_self,
        FOFormulaP.natEq_false_of_ne' (show h ≠ d by omega),
        FOFormulaP.natEq_false_of_ne' (show h ≠ c by omega), h2]
    have hHsep_u := hHsep_free (v := u) _huK (by omega) hAu.symm (by omega) (by omega) (by omega)
    have hHsep_z := hHsep_free (v := z) _hzK (by omega) hAz.symm (by omega) (by omega) (by omega)
    have hHsep_ww :=
      hHsep_free (v := ww) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hHsep_z0 :=
      hHsep_free (v := z₀) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hHsep_p :=
      hHsep_free (v := p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSep_u_e_h : (sepPhiP ψ A e z₀ u e).hasFree h = false :=
      sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSep_ww_e_h : (sepPhiP ψ A e z₀ ww e).hasFree h = false :=
      sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSep_ww_h_z0 : (sepPhiP ψ A e z₀ ww h).hasFree z₀ = false := by
      simp [sepPhiP, FOFormulaP.hasFree, FOFormulaP.or, FOFormulaP.and, FOFormulaP.ex,
        FOFormulaP.not,
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ ww by omega),
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ A by omega),
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ h by omega),
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ e by omega),
        toFormulaP_hasFree, hasFree_foSingM, natEq_self]
    refine NDP.exE_free (by hfpa []) (by hfpa [hψ.free]) hhull ?_
    have hAc : NDP AxPRaw [Hsep,
        toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.mem A c) := by
      have hex : NDP AxPRaw [Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex d (sepPhiP ψ A e z₀ d e)) :=
        exI_via_eq_P (x := d) (y := A) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (NDP.orIL (NDP.andI (.eqRefl A) (.eqRefl e)))
      refine NDP.exE_free (by hfpa [Hsep, hHsep_d.1, hHsep_d.2]) (by hfpa []) (hullB_elim_P
        (NDP.andER NDP.hyp0) hex) ?_
      exact NDP.orE (NDP.andEL NDP.hyp0) (NDP.eqMemLE (NDP.andEL NDP.hyp0) (NDP.andER NDP.hyp1))
        (NDP.efqE (foEmpty_elim_P NDP.hyp3 (foSingM_mem_self_P (NDP.andEL (NDP.andER NDP.hyp0)))))
    refine sep_final_P ψ K B A z u c hψ hBK _hzK hBz hBu hAB (by omega) (by omega) (by omega)
      (NDP.andI (NDP.allI_free (by hfpa [Hsep, hHsep_u.1, hHsep_u.2]) (.impI ?_))
        (NDP.allI_free (by hfpa [Hsep, hHsep_z.1, hHsep_z.2, hψ.free]) (NDP.iffI (.impI ?_)
          (.impI ?_))))
    · have hex : NDP AxPRaw [.mem u c, Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex h (sepPhiP ψ A e z₀ u h)) :=
        hullP_upper'_P _ _ (u := u) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (NDP.andEL NDP.hyp1) NDP.hyp0
      refine NDP.exE_free (by hfpa [Hsep, hHsep_h.1, hHsep_h.2, hSep_u_e_h]) (by hfpa []) hex ?_
      exact NDP.orE NDP.hyp0 (NDP.orIR (NDP.andEL NDP.hyp0)) (NDP.orIL (NDP.andEL NDP.hyp0))
    · refine foMemS_elim_P (w := ww) (by hfpa [Hsep, hHsep_ww.1, hHsep_ww.2]) (by hfpa [hψ.free])
        (by omega) (by omega) NDP.hyp0 ?_
      have hex : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww c), toFormulaP (foMemS z c),
          Hsep, toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex h (sepPhiP ψ A e z₀ ww h)) :=
        hullP_upper'_P _ _ (u := ww) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (NDP.andEL NDP.hyp2) (NDP.andER NDP.hyp0)
      refine NDP.exE_free (by hfpa [Hsep, hHsep_h.1, hHsep_h.2, hSep_ww_e_h])
        (by hfpa [hψ.free]) hex ?_
      refine NDP.orE NDP.hyp0 ?_ ?_
      · have hAz : NDP AxPRaw [.and (.eq ww A) (.eq h e), sepPhiP ψ A e z₀ ww h,
            .and (toFormulaP (foSingM ww z)) (.mem ww c), toFormulaP (foMemS z c),
            Hsep, toFormulaP (foEmpty e),
              .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (toFormulaP (foSingM A z)) :=
          .impE (NDP.iffEL (foSingM_congrP (NDP.andEL NDP.hyp0) (.eqRefl z))) (NDP.andEL NDP.hyp2)
        exact NDP.efqE (NDP.notE (NDP.hyp (by simp)) (exI_via_eq_P (x := w₀) (y := z)
          (.impI (foSingM_congrP (.eqRefl A) NDP.hyp0)) (by hfpa []) hAz))
      · refine NDP.exE_free (by hfpa [Hsep, hHsep_z0.1, hHsep_z0.2, hSep_ww_h_z0])
          (by hfpa [hψ.free]) (NDP.andER (NDP.andER NDP.hyp0)) ?_
        have hzz₀ : NDP AxPRaw [.and (toFormulaP (foSingM ww z₀)) (ψ z₀),
            .and (.mem ww A) (.and (toFormulaP (foSingM h ww))
              (.ex z₀ (.and (toFormulaP (foSingM ww z₀)) (ψ z₀)))),
            sepPhiP ψ A e z₀ ww h, .and (toFormulaP (foSingM ww z)) (.mem ww c),
              toFormulaP (foMemS z c),
            Hsep, toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.eq z z₀) :=
          foSingM_eq_of_mem_P (NDP.andEL NDP.hyp0) (foSingM_mem_self_P (NDP.andEL NDP.hyp3))
        exact NDP.andI (foMemS_intro_P (NDP.andEL NDP.hyp3) (NDP.andEL NDP.hyp1))
          (.impE (NDP.iffER (psc_P hψ (by omega) (by omega) hzz₀)) (NDP.andER NDP.hyp0))
    · refine foMemS_elim_P (w := ww) (by hfpa [Hsep, hHsep_ww.1, hHsep_ww.2, hψ.free])
        (by hfpa [hψ.free]) (by omega) (by omega) (NDP.andEL NDP.hyp0) ?_
      refine NDP.exE_free (by hfpa [Hsep, hHsep_p.1, hHsep_p.2, hψ.free]) (by hfpa [hψ.free])
        (nd_sing_ex_P (w := p) (x := ww) (by omega)) ?_
      have hBp : NDP AxPRaw [toFormulaP (foSingM p ww),
        .and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z), Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (foHullBP (sepPhiP ψ A e z₀ d p) c d) :=
        hullP_hullB'_P _ _ (u := A) (sepPhiP_congr_q ψ A e z₀)
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (NDP.andEL NDP.hyp3) (NDP.weaken1 (NDP.weaken1 (NDP.weaken1 hAc)))
          (foSubM_of_sing_P NDP.hyp0 (NDP.andER NDP.hyp1))
      have hex : NDP AxPRaw [toFormulaP (foSingM p ww),
        .and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z), Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex d (sepPhiP ψ A e z₀ d p)) :=
        exI_via_eq_P (x := d) (y := ww) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (NDP.orIR (NDP.andI (NDP.andER NDP.hyp1) (NDP.andI NDP.hyp0
            (exI_via_eq_P (x := z₀) (y := z)
              (.impI (andCongrG (foSingM_congrP (.eqRefl ww) NDP.hyp0) (psc_P hψ (by omega)
                (by omega) NDP.hyp0)))
              (by hfpa [hψ.free]) (NDP.andI (NDP.andEL NDP.hyp1) (NDP.andER NDP.hyp2))))))
      refine NDP.exE_free (by hfpa [Hsep, hHsep_d.1, hHsep_d.2, hψ.free]) (by hfpa [hψ.free])
        (hullB_elim_P hBp hex) ?_
      refine NDP.orE (NDP.andEL NDP.hyp0) ?_ ?_
      · exact NDP.efqE (foEmpty_elim_P (NDP.hyp (by simp)) (NDP.eqMemRE (NDP.andER NDP.hyp0)
          (foSingM_mem_self_P NDP.hyp2)))
      · have hdww :
          NDP AxPRaw [.and (.mem d A) (.and (toFormulaP (foSingM p d))
          (.ex z₀ (.and (toFormulaP (foSingM d z₀)) (ψ z₀)))),
            .and (sepPhiP ψ A e z₀ d p) (.mem d c), toFormulaP (foSingM p ww),
            .and (toFormulaP (foSingM ww z)) (.mem ww A),
            .and (toFormulaP (foMemS z A)) (ψ z), Hsep,
            toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.eq d ww) :=
          foSingM_eq_of_mem_P NDP.hyp2 (foSingM_mem_self_P (NDP.andEL (NDP.andER NDP.hyp0)))
        exact foMemS_intro_P (NDP.andEL NDP.hyp3) (NDP.eqMemLE hdww (NDP.andER NDP.hyp1))

private def kit_sep_P (Γ : List FOFormulaP) (ψ : ℕ → FOFormulaP) (K B A z u : ℕ) (hψ : Fam1P ψ K)
    (hBK : K ≤ B) (hzK : K ≤ z) (huK : K ≤ u) (hBz : B ≠ z) (hBu : B ≠ u) (hzu : z ≠ u) (hAB : A ≠
      B)
    (hAz : A ≠ z) (hAu : A ≠ u) :
    NDP AxPRaw Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z B)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) :=
  let Bb := max (max K A) (max B (max z u)) + 1
  let c := max (Bb + 8) (sepPhiP ψ A Bb (Bb + 5) (Bb + 3) (Bb + 4)).freshVar + 1
  kit_sep_P_aux Γ ψ K B A z u Bb c hψ hBK hzK huK hBz hBu hzu hAB hAz hAu
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end SGenCollSepP

end RepP

/-! ## 5. Parametric Replacement (`nd_rep_core_P`) and Internal `nd_repA` -/

section RepCoreP

private abbrev kB0 : BisimKit := bisimKit SOps.sOpsKit

/-- Bounded axiom predicate handling both `NDP.ax` and `NDP.ofPure` without requiring `noPure`. -/
private def AxPRawBound (B : ℕ) (ψ : FOFormulaP) : Prop :=
  (∃ ψ₀ : FOFormula, ψ = toFormulaP ψ₀ ∧ AxPRaw (toFormulaP ψ₀)) ∨
  (AxPRaw ψ ∧ ψ.freshVar ≤ B)

private def restrictBound_axPRaw :
    ∀ {Γ φ} (d : NDP AxPRaw Γ φ) (B : ℕ), d.varBound ≤ B →
      NDP (AxPRawBound B) Γ φ
  | _, _, .ax h, _, hB => .ax (Or.inr ⟨h, le_trans (le_max_left _ _) hB⟩)
  | _, _, .hyp h, _, _ => .hyp h
  | _, _, .weaken ψ d, B, hB =>
    .weaken ψ (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .impI d, B, hB => .impI (restrictBound_axPRaw d B hB)
  | _, _, .impE d1 d2, B, hB => by
    simp only [NDP.varBound, max_le_iff] at hB
    exact .impE (restrictBound_axPRaw d1 B hB.1) (restrictBound_axPRaw d2 B hB.2)
  | _, _, .efq φ d, B, hB =>
    .efq φ (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .dne d, B, hB => .dne (restrictBound_axPRaw d B hB)
  | _, _, .allI hfr d, B, hB =>
    .allI hfr (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .allE hbx hby d, B, hB =>
    .allE hbx hby (restrictBound_axPRaw d B (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) hB)))
  | _, _, .allDist d, B, hB =>
    .allDist (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .eqRefl x, _, _ => .eqRefl x
  | _, _, .eqTrans x y z, _, _ => .eqTrans x y z
  | _, _, .eqMemL x y z, _, _ => .eqMemL x y z
  | _, _, .eqMemR x y z, _, _ => .eqMemR x y z
  | _, _, .eqPred xs idx y hidx hok, _, _ => .eqPred xs idx y hidx hok
  | _, _, .ofPure hpure d₀, _, _ => .ofPure (fun ψ₀ h₀ ↦ Or.inl ⟨ψ₀, rfl, hpure ψ₀ h₀⟩) d₀

private theorem varBound_restrictBound_axPRaw :
    ∀ {Γ φ} (d : NDP AxPRaw Γ φ) (B : ℕ) (hB : d.varBound ≤ B),
      (restrictBound_axPRaw d B hB).varBound = d.varBound
  | _, _, .ax _, _, _ => rfl
  | _, _, .hyp _, _, _ => rfl
  | _, _, .weaken _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .impI d, B, hB => varBound_restrictBound_axPRaw d B hB
  | _, _, .impE d1 d2, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound,
      varBound_restrictBound_axPRaw d1 B _, varBound_restrictBound_axPRaw d2 B _]
  | _, _, .efq _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .dne d, B, hB => varBound_restrictBound_axPRaw d B hB
  | _, _, .allI _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .allE _ _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .allDist d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .eqRefl _, _, _ => rfl
  | _, _, .eqTrans _ _ _, _, _ => rfl
  | _, _, .eqMemL _ _ _, _, _ => rfl
  | _, _, .eqMemR _ _ _, _, _ => rfl
  | _, _, .eqPred _ _ _ _ _, _, _ => rfl
  | _, _, .ofPure _ _, _, _ => rfl

private theorem noPredA_of_foFormulaPToA_eq_toFormulaP {M : Type} [PAStructure M] [PAModel M]
    {φ : FOFormulaP} {ψ₀ : FOFormula} {c d h : ℕ}
    (heq : toFormulaP ψ₀ = .ex c (.and (foHullPP φ c d h) (foHullBP φ c d))) :
    noPredA (foFormulaPToA φ : PAM M) = 1 := by
  have h1 : noPredA (foFormulaPToA (toFormulaP ψ₀) : PAM M) = 1 := by
    rw [foFormulaPToA_toFormulaP]; exact noPredA_foFormulaToA ψ₀
  rw [heq] at h1
  rcases noPredA_bit (foFormulaPToA φ : PAM M) with h0 | h1'
  · exfalso
    simp only [foFormulaPToA_ex, foFormulaPToA_and, foFormulaPToA_foHullPP, foFormulaPToA_foHullBP,
      foHullPA, foHullBA, foHullSA, foSubA, fExA, fAndA, fNegA,
      noPredA_imp, noPredA_all, noPredA_mem, h0, bAndA,
      one_ne_zero_pam, ↓reduceIte] at h1
    exact zero_ne_one_pam h1
  · exact h1'

private theorem toFormulaP_inj : ∀ {φ₁ φ₂ : FOFormula}, toFormulaP φ₁ = toFormulaP φ₂ → φ₁ = φ₂
  | .bot, .bot, _ => rfl
  | .eq _ _, .eq _ _, h => by cases h; rfl
  | .mem _ _, .mem _ _, h => by cases h; rfl
  | .imp _ _, .imp _ _, h => by
    simp only [toFormulaP, FOFormulaP.imp.injEq] at h
    rw [toFormulaP_inj h.1, toFormulaP_inj h.2]
  | .all _ _, .all _ _, h => by
    simp only [toFormulaP, FOFormulaP.all.injEq] at h
    rw [h.1, toFormulaP_inj h.2]

private theorem fListHasA_listNatToA_eq_zero {M : Type} [PAStructure M] [PAModel M] :
    ∀ (xs : List ℕ) (v : ℕ), FOFormulaP.listUsesVar v xs = false →
      fListHasA (v : PAM M) (listNatToA xs : PAM M) = 0
  | [], _, _ => fListHasA_zero _
  | a :: xs, v, h => by
    simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff,
      FOFormulaP.natEq_eq_false_iff] at h
    rw [listNatToA_cons, fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' h.1, fListHasA_listNatToA_eq_zero xs v h.2⟩

private theorem usesVarA_foFormulaPToA_eq_zero {M : Type} [PAStructure M] [PAModel M] :
    ∀ (φ : FOFormulaP) (v : ℕ), φ.usesVar v = false →
      usesVarA (v : PAM M) (foFormulaPToA φ) = 0
  | .bot, _, _ => usesVarA_bot _
  | .eq a b, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at h
    simp [foFormulaPToA, usesVarA_eq, bOrA, bEqA, natCast_ne_pam' h.1, natCast_ne_pam' h.2]
  | .mem a b, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at h
    simp [foFormulaPToA, usesVarA_mem, bOrA, bEqA, natCast_ne_pam' h.1, natCast_ne_pam' h.2]
  | .pred p xs _, v, h => by
    simp only [FOFormulaP.usesVar] at h
    rw [foFormulaPToA, usesVarA_pred]
    exact fListHasA_listNatToA_eq_zero xs v h
  | .imp φ₁ φ₂, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at h
    rw [foFormulaPToA, usesVarA_imp, usesVarA_foFormulaPToA_eq_zero φ₁ v h.1,
      usesVarA_foFormulaPToA_eq_zero φ₂ v h.2, bOrA]
    simp
  | .all z φ₁, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at h
    rw [foFormulaPToA, usesVarA_all, usesVarA_foFormulaPToA_eq_zero φ₁ v h.2]
    simp [bOrA, bEqA, natCast_ne_pam' h.1]

private theorem axPRawBound_sound {M : Type} [PAStructure M] [PAModel M]
    {B : ℕ} {d₀ h₀ tmpl : PAM M}
    (hdB : (B : PAM M) ≤ d₀) (hhB : (B : PAM M) ≤ h₀)
    (htp : noPredA tmpl = 1)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0)
    (ψ : FOFormulaP) (hψ : AxPRawBound B ψ) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (instPredA 0 d₀ h₀ tmpl (foFormulaPToA ψ)) := by
  rcases hψ with ⟨ψ₀, rfl, hraw⟩ | hbd
  · rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    rcases hraw with ⟨ψ₁, heq, hd₁⟩ | ⟨φ, c, d, h, _, _, huc, hcd, hch, heq⟩
    · have : ψ₀ = ψ₁ := toFormulaP_inj heq
      subst this; exact nd_cgb2_to_ndProvA hd₁
    · have hpφ : noPredA (foFormulaPToA φ : PAM M) = 1 :=
        noPredA_of_foFormulaPToA_eq_toFormulaP heq
      have hucA : usesVarA (c : PAM M) (foFormulaPToA φ) = 0 :=
        usesVarA_foFormulaPToA_eq_zero φ c huc
      have hcode : (foFormulaToA ψ₀ : PAM M) =
          fExA (c : PAM M) (fAndA (foHullPA (foFormulaPToA φ) c d h)
            (foHullBA (foFormulaPToA φ) c d)) := by
        rw [← foFormulaPToA_toFormulaP, heq, foFormulaPToA_ex, foFormulaPToA_and,
          foFormulaPToA_foHullPP, foFormulaPToA_foHullBP]
      rw [hcode]
      exact ndProvA_gb2_hull _ (c : PAM M) (d : PAM M) (h : PAM M)
        hpφ hucA (natCast_ne_pam' hcd) (natCast_ne_pam' hch)
  · exact axPRaw_sound hdB hhB htp hTmpl ψ hbd

/-! ### 5a. Pure `bisimKit` `NDP` lifts and `nd_rep_core_P` (`N = 4`) -/

private def foBisim_refl_P {Γ : List FOFormulaP} (a : ℕ) :
    NDP AxPRaw Γ (toFormulaP (foBisim a a)) :=
  liftCGB2 (kB0.refl [] a)

private def foBisim_symm_P {Γ : List FOFormulaP} {a b : ℕ}
    (h : NDP AxPRaw Γ (toFormulaP (foBisim a b))) :
    NDP AxPRaw Γ (toFormulaP (foBisim b a)) :=
  .impE (liftCGB2 (ND.impI (kB0.symm [foBisim a b] a b ND.hyp0))) h

private def foBisim_trans_P {Γ : List FOFormulaP} {a b c : ℕ}
    (h1 : NDP AxPRaw Γ (toFormulaP (foBisim a b)))
    (h2 : NDP AxPRaw Γ (toFormulaP (foBisim b c))) :
    NDP AxPRaw Γ (toFormulaP (foBisim a c)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.trans [foBisim b c,
    foBisim a b] a b c ND.hyp1 ND.hyp0)))) h1) h2

private def foBisim_congrP {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foBisim a₁ b₁)) (toFormulaP (foBisim a₂ b₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.bisim_congr _ a₁ a₂ b₁ b₂ ND.hyp1 ND.hyp0)))) ha) hb

private def foMemQ_congrP {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foMemQ a₁ b₁)) (toFormulaP (foMemQ a₂ b₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.memQ_congr _ a₁ a₂ b₁ b₂ ND.hyp1 ND.hyp0)))) ha) hb

private def foMemQ_intro_P {Γ : List FOFormulaP} {x y u : ℕ}
    (hm : NDP AxPRaw Γ (toFormulaP (foMemS u y)))
    (hb : NDP AxPRaw Γ (toFormulaP (foBisim x u))) :
    NDP AxPRaw Γ (toFormulaP (foMemQ x y)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.memQ_intro _ x y u ND.hyp1 ND.hyp0)))) hm) hb

private def memQ_of_memS_P {Γ : List FOFormulaP} {x y : ℕ}
    (hm : NDP AxPRaw Γ (toFormulaP (foMemS x y))) :
    NDP AxPRaw Γ (toFormulaP (foMemQ x y)) :=
  foMemQ_intro_P hm (foBisim_refl_P x)

private def foMemQ_elim_P {Γ : List FOFormulaP} {x y u : ℕ} {θ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree u = false) (hθ : θ.hasFree u = false)
    (hux : u ≠ x) (huy : u ≠ y)
    (hm : NDP AxPRaw Γ (toFormulaP (foMemQ x y)))
    (hbody : NDP AxPRaw ((.and (toFormulaP (foMemS u y)) (toFormulaP (foBisim x u))) :: Γ) θ) :
    NDP AxPRaw Γ θ := by
  have hlift : ND CGB2Ax [] (.imp (foMemQ x y) (.ex u (.and (foMemS u y) (foBisim x u)))) :=
    ND.impI (kB0.memQ_elim [foMemQ x y] x y u (.ex u (.and (foMemS u y) (foBisim x u)))
      (fun χ hχ ↦ by
        cases hχ with
        | head => rw [kB0.hasFree_memQ]; simp [natEq_false_of_ne hux, natEq_false_of_ne huy]
        | tail _ ht => cases ht)
      (by simp [FOFormula.hasFree, natEq_self])
      hux huy ND.hyp0 (ND.exI_same ND.hyp0))
  exact NDP.exE_free hΓ hθ (.impE (liftCGB2 hlift) hm) hbody

private theorem hasFree_foBisim (v a b : ℕ) :
    (foBisim a b).hasFree v = (natEq v a || natEq v b) :=
  kB0.hasFree_bisim v a b

private theorem hasFree_foMemQ (v a b : ℕ) :
    (foMemQ a b).hasFree v = (natEq v a || natEq v b) :=
  kB0.hasFree_memQ v a b

private def repPred (a b : ℕ) : FOFormulaP := .pred 0 [a, b] (by simp)

private def repBisimCongrP : FOFormulaP :=
  .all 20 (.all 21 (.all 22 (.all 23
    (.imp (toFormulaP (foBisim 20 21)) (.imp (toFormulaP (foBisim 22 23))
      (.iff (repPred 20 22) (repPred 21 23)))))))

private def repHsP : FOFormulaP :=
  .all 3 (.ex 1 (.all 2 (.imp (repPred 3 2) (toFormulaP (foBisim 2 1)))))

private def repRsP : FOFormulaP :=
  .ex 3 (.and (toFormulaP (foMemQ 3 0)) (repPred 3 2))

private def repBodyP : FOFormulaP :=
  .all 2 (.and (.imp (toFormulaP (foMemQ 2 1)) repRsP) (.imp repRsP (toFormulaP (foMemQ 2 1))))

private def repθP (a b : ℕ) : FOFormulaP :=
  .all 2 (.imp (repPred a 2) (toFormulaP (foBisim 2 b)))

private def repψP (c : ℕ) : FOFormulaP :=
  .ex 5 (.and (toFormulaP (foMemQ 5 0)) (.ex 6 (.and (repPred 5 6) (toFormulaP (foBisim 6 c)))))

private def repHBvP : FOFormulaP :=
  .and (.all 7 (.imp (toFormulaP (foMemS 7 0)) (.ex 8 (.and (toFormulaP (foMemS 8 9))
    (repθP 7 8)))))
    (.all 8 (.imp (toFormulaP (foMemS 8 9)) (.ex 7 (.and (toFormulaP (foMemS 7 0)) (repθP 7 8)))))

private def repHCP : FOFormulaP :=
  .and (.all 12 (.imp (.mem 12 10) (.or (.mem 12 9) (.eq 12 9))))
    (.all 11 (.iff (toFormulaP (foMemS 11 10)) (.and (toFormulaP (foMemS 11 9)) (repψP 11))))

private theorem repPred_hasFree (a b v : ℕ) :
    (repPred a b).hasFree v = (natEq v a || natEq v b) := by
  simp [repPred, FOFormulaP.hasFree]

private theorem repBisimCongrP_hasFree (v : ℕ) : repBisimCongrP.hasFree v = false := by
  by_cases h20 : v = 20
  · subst h20; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
  · by_cases h21 : v = 21
    · subst h21; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
    · by_cases h22 : v = 22
      · subst h22; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
      · by_cases h23 : v = 23
        · subst h23; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
        · simp [repBisimCongrP, FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' h20, FOFormulaP.natEq_false_of_ne' h21,
            FOFormulaP.natEq_false_of_ne' h22, FOFormulaP.natEq_false_of_ne' h23]

private theorem repHsP_hasFree {v : ℕ} (hv : v ≠ 0) : repHsP.hasFree v = false := by
  by_cases h3 : v = 3
  · subst h3; simp [repHsP, FOFormulaP.hasFree, natEq_self]
  · by_cases h1 : v = 1
    · subst h1; simp [repHsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
    · by_cases h2 : v = 2
      · subst h2; simp [repHsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
      · simp [repHsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
          toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
          FOFormulaP.natEq_false_of_ne' h3, FOFormulaP.natEq_false_of_ne' h1,
          FOFormulaP.natEq_false_of_ne' h2]

private theorem repRsP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv2 : v ≠ 2) : repRsP.hasFree v = false := by
  by_cases h3 : v = 3
  · subst h3; simp [repRsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  · simp [repRsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
      toFormulaP_hasFree, hasFree_foMemQ, repPred_hasFree,
      FOFormulaP.natEq_false_of_ne' hv0, FOFormulaP.natEq_false_of_ne' hv2,
      FOFormulaP.natEq_false_of_ne' h3]

private theorem repBodyP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv1 : v ≠ 1) : repBodyP.hasFree v = false :=
  by
  by_cases h2 : v = 2
  · subst h2; simp [repBodyP, FOFormulaP.hasFree, natEq_self]
  · simp [repBodyP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not,
      toFormulaP_hasFree, hasFree_foMemQ, repRsP_hasFree hv0 h2,
      FOFormulaP.natEq_false_of_ne' hv1, FOFormulaP.natEq_false_of_ne' h2]

private theorem repθP_hasFree {a b v : ℕ} (hva : v ≠ a) (hvb : v ≠ b) :
    (repθP a b).hasFree v = false := by
  by_cases h2 : v = 2
  · subst h2; simp [repθP, FOFormulaP.hasFree, natEq_self]
  · simp [repθP, FOFormulaP.hasFree, toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
      FOFormulaP.natEq_false_of_ne' hva, FOFormulaP.natEq_false_of_ne' hvb,
      FOFormulaP.natEq_false_of_ne' h2]

private theorem repψP_hasFree {c v : ℕ} (hv0 : v ≠ 0) (hvc : v ≠ c) : (repψP c).hasFree v = false :=
  by
  by_cases h5 : v = 5
  · subst h5; simp [repψP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  · by_cases h6 : v = 6
    · subst h6; simp [repψP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemQ, natEq_self]
    · simp [repψP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemQ, hasFree_foBisim, repPred_hasFree,
        FOFormulaP.natEq_false_of_ne' hv0, FOFormulaP.natEq_false_of_ne' hvc,
        FOFormulaP.natEq_false_of_ne' h5, FOFormulaP.natEq_false_of_ne' h6]

private theorem repHBvP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv9 : v ≠ 9) : repHBvP.hasFree v = false :=
  by
  by_cases h7 : v = 7
  · subst h7
    simp [repHBvP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.ex, FOFormulaP.not,
      toFormulaP_hasFree, hasFree_foMemS, natEq_self]
  · by_cases h8 : v = 8
    · subst h8
      simp [repHBvP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.ex, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS, natEq_self]
    · simp [repHBvP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.ex, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS, repθP_hasFree h7 h8,
        FOFormulaP.natEq_false_of_ne' hv0, FOFormulaP.natEq_false_of_ne' hv9,
        FOFormulaP.natEq_false_of_ne' h7, FOFormulaP.natEq_false_of_ne' h8]

private theorem repHCP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv9 : v ≠ 9) (hv10 : v ≠ 10) :
    repHCP.hasFree v = false := by
  by_cases h11 : v = 11
  · subst h11
    simp [repHCP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not,
      natEq_self]
  · by_cases h12 : v = 12
    · subst h12
      simp [repHCP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.or, FOFormulaP.iff,
        FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS,
          repψP_hasFree (c := 11) (v := 12) (by decide) (by decide), natEq_self]
    · simp [repHCP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.or, FOFormulaP.iff,
        FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS, repψP_hasFree hv0 h11,
        FOFormulaP.natEq_false_of_ne' hv9, FOFormulaP.natEq_false_of_ne' hv10,
        FOFormulaP.natEq_false_of_ne' h11, FOFormulaP.natEq_false_of_ne' h12]

private def repPred_eqCongr {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (repPred a₁ b₁) (repPred a₂ b₂)) := by
  have h1 : NDP AxPRaw Γ (.imp (repPred a₁ b₁) (repPred a₂ b₁)) :=
    .impE (.eqPred (p := 0) [a₁, b₁] 0 a₂ (by simp) (by simp)) ha
  have h2 : NDP AxPRaw Γ (.imp (repPred a₂ b₁) (repPred a₂ b₂)) :=
    .impE (.eqPred (p := 0) [a₂, b₁] 1 b₂ (by simp) (by simp)) hb
  have h3 : NDP AxPRaw Γ (.imp (repPred a₂ b₂) (repPred a₂ b₁)) :=
    .impE (.eqPred (p := 0) [a₂, b₂] 1 b₁ (by simp) (by simp)) (NDP.eqSymm hb)
  have h4 : NDP AxPRaw Γ (.imp (repPred a₂ b₁) (repPred a₁ b₁)) :=
    .impE (.eqPred (p := 0) [a₂, b₁] 0 a₁ (by simp) (by simp)) (NDP.eqSymm ha)
  exact NDP.iffI
    (.impI (.impE (NDP.weaken1 h2) (.impE (NDP.weaken1 h1) NDP.hyp0)))
    (.impI (.impE (NDP.weaken1 h4) (.impE (NDP.weaken1 h3) NDP.hyp0)))

private def repPred_bisimCongr {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha1 : a₁ < 20) (ha2 : a₂ < 20) (hb1 : b₁ < 20) (hb2 : b₂ < 20)
    (hB : NDP AxPRaw Γ repBisimCongrP)
    (ha : NDP AxPRaw Γ (toFormulaP (foBisim a₁ a₂)))
    (hb : NDP AxPRaw Γ (toFormulaP (foBisim b₁ b₂))) :
    NDP AxPRaw Γ (.iff (repPred a₁ b₁) (repPred a₂ b₂)) := by
  have s1 : NDP AxPRaw Γ (.all 21 (.all 22 (.all 23
      (.imp (toFormulaP (foBisim a₁ 21)) (.imp (toFormulaP (foBisim 22 23))
        (.iff (repPred a₁ 22) (repPred 21 23))))))) :=
    allE_via_eq_P (x := 20) (y := a₁)
      (.impI (allCongr_free_P
        (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 21 ≠ a₁)])
        (allCongr_free_P
          (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₁)])
          (allCongr_free_P
            (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₁)])
            (NDP.impCongr (foBisim_congrP NDP.hyp0 (.eqRefl 21))
              (NDP.impCongr (NDP.iffRefl _)
                (iffCongrG (repPred_eqCongr NDP.hyp0 (.eqRefl 22)) (NDP.iffRefl _))))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 20 ≠ a₁)])
      hB
  have s2 : NDP AxPRaw Γ (.all 22 (.all 23
      (.imp (toFormulaP (foBisim a₁ a₂)) (.imp (toFormulaP (foBisim 22 23))
        (.iff (repPred a₁ 22) (repPred a₂ 23)))))) :=
    allE_via_eq_P (x := 21) (y := a₂)
      (.impI (allCongr_free_P
        (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₂)])
        (allCongr_free_P
          (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₂)])
          (NDP.impCongr (foBisim_congrP (.eqRefl a₁) NDP.hyp0)
            (NDP.impCongr (NDP.iffRefl _)
              (iffCongrG (NDP.iffRefl _) (repPred_eqCongr NDP.hyp0 (.eqRefl 23))))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 21 ≠ a₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 21 ≠ a₂)])
      s1
  have s3 : NDP AxPRaw Γ (.all 23
      (.imp (toFormulaP (foBisim a₁ a₂)) (.imp (toFormulaP (foBisim b₁ 23))
        (.iff (repPred a₁ b₁) (repPred a₂ 23))))) :=
    allE_via_eq_P (x := 22) (y := b₁)
      (.impI (allCongr_free_P
        (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ b₁)])
        (NDP.impCongr (NDP.iffRefl _)
          (NDP.impCongr (foBisim_congrP NDP.hyp0 (.eqRefl 23))
            (iffCongrG (repPred_eqCongr (.eqRefl a₁) NDP.hyp0) (NDP.iffRefl _))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₂),
            FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ b₁)])
      s2
  have s4 : NDP AxPRaw Γ (.imp (toFormulaP (foBisim a₁ a₂)) (.imp (toFormulaP (foBisim b₁ b₂))
      (.iff (repPred a₁ b₁) (repPred a₂ b₂)))) :=
    allE_via_eq_P (x := 23) (y := b₂)
      (.impI (NDP.impCongr (NDP.iffRefl _)
        (NDP.impCongr (foBisim_congrP (.eqRefl b₁) NDP.hyp0)
          (iffCongrG (NDP.iffRefl _) (repPred_eqCongr (.eqRefl a₂) NDP.hyp0)))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₂),
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ b₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ b₂)])
      s3
  exact .impE (.impE s4 ha) hb

private def fam2_repθP : Fam2P repθP 7 where
  free a b v _ _ _ hva hvb := repθP_hasFree hva hvb
  congr a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ :=
    .impI (.impI (allCongr_free_P (by
        simp [FOFormulaP.hasFree,
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ a₁),
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ a₂),
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ b₁),
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ b₂)])
      (NDP.impCongr (repPred_eqCongr NDP.hyp1 (.eqRefl 2))
        (foBisim_congrP (.eqRefl 2) NDP.hyp0))))
  pred0 a b := by simp [repθP, repPred, FOFormulaP.onlyPred0]

private def fam1_repψP : Fam1P repψP 7 where
  free a v _ hv hav := repψP_hasFree (by omega) (Ne.symm hav)
  congr a₁ a₂ ha₁ ha₂ :=
    .impI (exCongr_free_P (by
        simp [FOFormulaP.hasFree,
          FOFormulaP.natEq_false_of_ne' (by omega : 5 ≠ a₁),
          FOFormulaP.natEq_false_of_ne' (by omega : 5 ≠ a₂)])
      (andCongrG (NDP.iffRefl _)
        (exCongr_free_P (by
            simp [FOFormulaP.hasFree,
              FOFormulaP.natEq_false_of_ne' (by omega : 6 ≠ a₁),
              FOFormulaP.natEq_false_of_ne' (by omega : 6 ≠ a₂)])
          (andCongrG (NDP.iffRefl _) (foBisim_congrP (.eqRefl 6) NDP.hyp0)))))
  pred0 a := by simp [repψP, repPred, FOFormulaP.onlyPred0]

local macro "rfr" : tactic =>
  `(tactic| simp (disch := decide) [List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
    FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not, natEq_self, FOFormulaP.natEq_false_of_ne',
    toFormulaP_hasFree, hasFree_foMemS, hasFree_foSingM, hasFree_foBisim, hasFree_foMemQ,
    repPred_hasFree, repBisimCongrP_hasFree, repHsP_hasFree, repRsP_hasFree, repBodyP_hasFree,
    repθP_hasFree, repψP_hasFree, repHBvP_hasFree, repHCP_hasFree])

private def nd_rep_core_P :
    NDP AxPRaw [] (.imp repBisimCongrP (.imp repHsP (.ex 1 repBodyP))) := by
  have hCat : ∀ (Δ : List FOFormulaP) (c : ℕ), repHCP ∈ Δ → c ≠ 11 → 7 ≤ c →
      NDP AxPRaw Δ (.iff (toFormulaP (foMemS c 10)) (.and (toFormulaP (foMemS c 9)) (repψP c))) :=
        by
    intro Δ c hmem hc11 hc7
    exact allE_via_eq_P (x := 11) (y := c)
      (φ := .iff (toFormulaP (foMemS 11 10)) (.and (toFormulaP (foMemS 11 9)) (repψP 11)))
      (.impI (iffCongrG (foMemS_congrP NDP.hyp0 (.eqRefl 10))
        (andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl 9))
          (.impE (NDP.weakenNil (fam1_repψP.congr 11 c (by decide) hc7)) NDP.hyp0))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foMemS, repψP_hasFree (by decide) (Ne.symm hc11),
            FOFormulaP.natEq_false_of_ne' (Ne.symm hc11)])
      (NDP.andER (NDP.hyp hmem))
  have hc1at : ∀ (Δ : List FOFormulaP) (a : ℕ), repHBvP ∈ Δ → a ≠ 7 → a ≠ 8 → 7 ≤ a →
      NDP AxPRaw Δ (.imp (toFormulaP (foMemS a 0)) (.ex 8 (.and (toFormulaP (foMemS 8 9))
        (repθP a 8)))) := by
    intro Δ a hmem ha7 ha8 haK
    exact allE_via_eq_P (x := 7) (y := a)
      (φ := .imp (toFormulaP (foMemS 7 0)) (.ex 8 (.and (toFormulaP (foMemS 8 9)) (repθP 7 8))))
      (.impI (NDP.impCongr (foMemS_congrP NDP.hyp0 (.eqRefl 0))
        (exCongr_free_P (by simp [FOFormulaP.hasFree,
              FOFormulaP.natEq_false_of_ne' (Ne.symm ha8)])
          (andCongrG (NDP.iffRefl _)
            (.impE (.impE (NDP.weakenNil (fam2_repθP.congr 7 a 8 8 (by decide) haK (by decide)
              (by decide)))
              NDP.hyp0) (.eqRefl 8))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foMemS,
              repθP_hasFree (Ne.symm ha7) (by decide : (7 : ℕ) ≠ 8),
            FOFormulaP.natEq_false_of_ne' (Ne.symm ha7)])
      (NDP.andEL (NDP.hyp hmem))
  refine .impI (.impI ?_)
  -- totality
  have htot : NDP AxPRaw [repHsP, repBisimCongrP]
      (.all 7 (.imp (toFormulaP (foMemS 7 0)) (.ex 8 (repθP 7 8)))) := by
    refine NDP.allI_free (by rfr) (.impI ?_)
    have h1 : NDP AxPRaw [toFormulaP (foMemS 7 0), repHsP, repBisimCongrP]
        (.ex 1 (.all 2 (.imp (repPred 7 2) (toFormulaP (foBisim 2 1))))) :=
      allE_via_eq_P (x := 3) (y := 7)
        (.impI (exCongr_free_P (by rfr) (allCongr_free_P (by rfr)
          (NDP.impCongr (repPred_eqCongr NDP.hyp0 (.eqRefl 2)) (NDP.iffRefl _)))))
        (by rfr) NDP.hyp1
    refine NDP.exE_free (by rfr) (by rfr) h1 ?_
    exact exI_via_eq_P (x := 8) (y := 1)
      (.impI (allCongr_free_P (by rfr) (NDP.impCongr (NDP.iffRefl _) (foBisim_congrP
        (.eqRefl 2) NDP.hyp0))))
      (by rfr) NDP.hyp0
  -- collection (`Bv = 9, A = 0, u = 7, y = 8`)
  have hcoll := NDP.impE (kit_coll_P [repHsP, repBisimCongrP] repθP 7 9 0 7 8 fam2_repθP
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) htot
  refine NDP.exE_free (φ := repHBvP) (by rfr) (by rfr) hcoll ?_
  -- separation (`B = 10, A = 9, z = 11, u = 12`)
  have hsep := kit_sep_P [repHBvP, repHsP, repBisimCongrP] repψP 7 10 9 11 12 fam1_repψP
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine NDP.exE_free (φ := repHCP) (by rfr) (by rfr) hsep ?_
  -- witness `1 := 10`
  refine exI_via_eq_P (x := 1) (y := 10)
    (.impI (allCongr_free_P (by rfr) (andCongrG
      (NDP.impCongr (foMemQ_congrP (.eqRefl 2) NDP.hyp0) (NDP.iffRefl _))
      (NDP.impCongr (NDP.iffRefl _) (foMemQ_congrP (.eqRefl 2) NDP.hyp0)))))
    (by rfr) ?_
  refine NDP.allI_free (by rfr) (NDP.andI (.impI ?_) (.impI ?_))
  · -- forward: `2 ∈Q 10 → ∃3 (3 ∈Q 0 ∧ P(3, 2))`
    refine foMemQ_elim_P (x := 2) (y := 10) (u := 13) (by rfr) (by rfr) (by decide)
      (by decide) NDP.hyp0 ?_
    refine NDP.cut (.impE (NDP.iffEL (hCat _ 13 (by simp) (by decide) (by decide)))
      (NDP.andEL NDP.hyp0)) ?_
    refine NDP.exE_free (x := 5) (by rfr) (by rfr) (NDP.andER NDP.hyp0) ?_
    refine NDP.exE_free (x := 6) (by rfr) (by rfr) (NDP.andER NDP.hyp0) ?_
    refine NDP.cut (foBisim_trans_P (NDP.andER NDP.hyp0) (foBisim_symm_P (NDP.andER NDP.hyp3))) ?_
    have hP52 : NDP AxPRaw [toFormulaP (foBisim 6 2),
        .and (repPred 5 6) (toFormulaP (foBisim 6 13)),
        .and (toFormulaP (foMemQ 5 0)) (.ex 6 (.and (repPred 5 6) (toFormulaP (foBisim 6 13)))),
        .and (toFormulaP (foMemS 13 9)) (repψP 13),
        .and (toFormulaP (foMemS 13 10)) (toFormulaP (foBisim 2 13)),
        toFormulaP (foMemQ 2 10), repHCP, repHBvP, repHsP, repBisimCongrP] (repPred 5 2) :=
      .impE (NDP.iffEL (repPred_bisimCongr (by decide) (by decide) (by decide) (by decide)
        (NDP.hyp (by simp)) (foBisim_refl_P 5) NDP.hyp0)) (NDP.andEL NDP.hyp1)
    exact exI_via_eq_P (x := 3) (y := 5)
      (.impI (andCongrG (foMemQ_congrP NDP.hyp0 (.eqRefl 0)) (repPred_eqCongr NDP.hyp0
        (.eqRefl 2))))
      (by rfr) (NDP.andI (NDP.andEL NDP.hyp2) hP52)
  · -- backward: `∃3 (3 ∈Q 0 ∧ P(3, 2)) → 2 ∈Q 10`
    refine NDP.exE_free (x := 3) (by rfr) (by rfr) NDP.hyp0 ?_
    refine foMemQ_elim_P (x := 3) (y := 0) (u := 14) (by rfr) (by rfr) (by decide) (by decide)
      (NDP.andEL NDP.hyp0) ?_
    have hP142 : NDP AxPRaw [.and (toFormulaP (foMemS 14 0)) (toFormulaP (foBisim 3 14)),
        .and (toFormulaP (foMemQ 3 0)) (repPred 3 2), repRsP,
        repHCP, repHBvP, repHsP, repBisimCongrP] (repPred 14 2) :=
      .impE (NDP.iffEL (repPred_bisimCongr (by decide) (by decide) (by decide) (by decide)
        (NDP.hyp (by simp)) (NDP.andER NDP.hyp0) (foBisim_refl_P 2))) (NDP.andER NDP.hyp1)
    refine NDP.cut hP142 ?_
    refine NDP.exE_free (x := 8) (by rfr) (by rfr)
      (.impE (hc1at _ 14 (by simp) (by decide) (by decide) (by decide)) (NDP.andEL NDP.hyp1)) ?_
    refine NDP.cut (.impE (NDP.allE_same_any (x := 2) (NDP.andER NDP.hyp0)) NDP.hyp1) ?_
    refine foMemQ_intro_P (u := 8) ?_ NDP.hyp0
    refine .impE (NDP.iffER (hCat _ 8 (by simp) (by decide) (by decide))) (NDP.andI
      (NDP.andEL NDP.hyp1) ?_)
    refine exI_via_eq_P (x := 5) (y := 14)
      (.impI (andCongrG (foMemQ_congrP NDP.hyp0 (.eqRefl 0))
        (exCongr_free_P (by rfr) (andCongrG (repPred_eqCongr NDP.hyp0 (.eqRefl 6))
          (NDP.iffRefl _)))))
      (by rfr) (NDP.andI (memQ_of_memS_P (NDP.andEL NDP.hyp3)) ?_)
    exact exI_via_eq_P (x := 6) (y := 2)
      (.impI (andCongrG (repPred_eqCongr (.eqRefl 14) NDP.hyp0) (foBisim_congrP NDP.hyp0
        (.eqRefl 8))))
      (by rfr) (NDP.andI NDP.hyp2 NDP.hyp0)

private theorem nd_rep_core_P_nonempty :
    Nonempty (NDP AxPRaw [] (.imp repBisimCongrP (.imp repHsP (.ex 1 repBodyP)))) :=
  ⟨nd_rep_core_P⟩

end RepCoreP

/-! ### 5b. Internal `nd_repA` via `(P)` + `rBlockSwapA` + `ndProvA_foBisimInterp_swap` -/

section RepInternal

variable {M : Type} [PAStructure M] [PAModel M]

private theorem bOrA_ne_zero_iff_pam (a b : PAM M) : bOrA a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  unfold Ne; rw [bOrA_zero_iff]; tauto

private theorem ndProvA_weaken1 {Ax : PAM M → Prop} {Γ ψ φ : PAM M}
    (hd : NDProvA Ax Γ φ) : NDProvA Ax (fConsA ψ Γ) φ :=
  ndProvA_weaken (ctxSubsetA_cons_tail ψ Γ) hd

private theorem hasBoundA_subst2A_eq (v d h x y φ : PAM M) :
    hasBoundA v (subst2A d h x y φ) = hasBoundA v φ := by
  simp only [subst2A, hasBoundA_substA]

private theorem foFormulaPToA_iff (φ ψ : FOFormulaP) :
    (foFormulaPToA (φ.iff ψ) : PAM M) = fIffA (foFormulaPToA φ) (foFormulaPToA ψ) := by
  simp only [FOFormulaP.iff, fIffA, foFormulaPToA_and, foFormulaPToA]

private theorem instPredA_repPred (d₀ h₀ tmpl : PAM M) (a b : ℕ) :
    instPredA 0 d₀ h₀ tmpl (foFormulaPToA (repPred a b)) =
      subst2A d₀ h₀ (a : PAM M) (b : PAM M) tmpl := by
  rw [repPred, foFormulaPToA, instPredA_pred, Nat.cast_zero, ite_eq_left rfl]
  rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm,
      fListGetA_listNatToA [a, b] 0 (by simp),
      show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm,
      fListGetA_listNatToA [a, b] 1 (by simp)]
  rfl

private theorem hasBoundA_foMemQA_of_le {v x y : PAM M} (hv : v ≤ max x y) :
    hasBoundA v (foMemQA x y) = 0 := by
  let u := max x y + 1
  have hvu : v < u := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foMemQA x y = fExA u (fAndA (foMemSA u y) (foBisimA x u)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvu,
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hvu) (le_max_left _ _)),
    hasBoundA_foBisimA_of_le (le_trans (le_of_lt hvu) (le_max_right _ _))]

private theorem ndProvA_substA_foMemQA (Ax : PAM M → Prop) (u v x y : PAM M)
    (hv : freshVarA (foMemQA x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foMemQA x y))
      (foMemQA (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = x ∨ u = y
  · have hle : u ≤ max x y := hu.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
    let w := max x y + 1
    have huw : w ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hxw : x < w := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
    have hyw : y < w := lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)
    have hfr_m : freshVarA (foMemSA w y) ≤ freshVarA (foMemQA x y) := by
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfr_b : freshVarA (foBisimA x w) ≤ freshVarA (foMemQA x y) := by
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hw_lt : w < freshVarA (foMemQA x y) := by
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl, freshVarA_ex]
      exact lt_of_lt_of_le (lt_succ_self_pam w) (le_max_left _ _)
    have hvw : w ≠ v := ne_of_lt (lt_trans hw_lt hv)
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foMemQA x y))
        (fExA w (fAndA (foMemSA w (if y = u then v else y)) (foBisimA (if x =
          u then v else x) w)))) := by
      have hs1 : NDProvA Ax 0 (fIffA (substA u v (foMemSA w y))
          (foMemSA w (if y = u then v else y))) := by
        simpa only [ite_eq_right huw] using ndProvA_substA_foMemSA Ax u v w y
          (lt_of_le_of_lt hfr_m hv)
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foBisimA x w))
          (foBisimA (if x = u then v else x) w)) := by
        simpa only [ite_eq_right huw] using ndProvA_substA_foBisimA Ax u v x w
          (lt_of_le_of_lt hfr_b hv)
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl,
        substA_ex, ite_eq_right huw, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero w) (ndProvA_andCongr hs1 hs2)
    refine ndProvA_iffTrans hstep (foMemQA_any_iff Ax w _ _ ?_ ?_)
    · split_ifs <;> [exact hvw; exact ne_of_gt hxw]
    · split_ifs <;> [exact hvw; exact ne_of_gt hyw]
  · push Not at hu
    have hf : hasFreeA u (foMemQA x y) = 0 := by
      simp [hasFreeA_foMemQA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem noPredA_foEmptyA (e : PAM M) : noPredA (foEmptyA e) = 1 := by
  simp [foEmptyA, noPredA_all, noPredA_neg, one_ne_zero_pam]

private theorem noPredA_foSingMA (w x : PAM M) : noPredA (foSingMA w x) = 1 := by
  simp only [foSingMA, noPredA_all]
  exact noPredA_iff_eq_one (noPredA_mem _ _) (noPredA_eq _ _)

private theorem noPredA_foPairMA (p x y : PAM M) : noPredA (foPairMA p x y) = 1 := by
  simp only [foPairMA, noPredA_all]
  exact noPredA_iff_eq_one (noPredA_mem _ _)
    (by simp [fOrA, noPredA_imp, noPredA_neg, bAndA, one_ne_zero_pam])

private theorem noPredA_foKPairMA (p x y : PAM M) : noPredA (foKPairMA p x y) = 1 := by
  dsimp only [foKPairMA]
  exact noPredA_ex_eq_one (noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foSingMA _ _)
    (noPredA_and_eq_one (noPredA_foPairMA _ _ _) (noPredA_foPairMA _ _ _))))

private theorem noPredA_foMemSA (x y : PAM M) : noPredA (foMemSA x y) = 1 := by
  dsimp only [foMemSA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foSingMA _ _) (noPredA_mem _ _))

private theorem noPredA_foPairInA (r a b : PAM M) : noPredA (foPairInA r a b) = 1 := by
  dsimp only [foPairInA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foKPairMA _ _ _) (noPredA_foMemSA _ _))

private theorem noPredA_foIsBisimA (r : PAM M) : noPredA (foIsBisimA r) = 1 := by
  simp only [foIsBisimA, foIsBisimVA, noPredA_all, noPredA_imp]
  have h1 := noPredA_foPairInA r (r + 1) (r + 2)
  have h2 := noPredA_foMemSA (r + 3) (r + 1)
  have h3 := noPredA_foMemSA (r + 4) (r + 2)
  have h4 := noPredA_foPairInA r (r + 3) (r + 4)
  have h5 := noPredA_foMemSA (r + 4) (r + 2)
  have h6 := noPredA_foMemSA (r + 3) (r + 1)
  have hL : noPredA (fAllA (r + 3) (fImpA (foMemSA (r + 3) (r + 1))
      (fExA (r + 4) (fAndA (foMemSA (r + 4) (r + 2)) (foPairInA r (r + 3) (r + 4)))))) = 1 := by
    simp [noPredA_all, noPredA_imp, h2, noPredA_ex_eq_one (noPredA_and_eq_one h3 h4), bAndA,
      one_ne_zero_pam]
  have hR : noPredA (fAllA (r + 4) (fImpA (foMemSA (r + 4) (r + 2))
      (fExA (r + 3) (fAndA (foMemSA (r + 3) (r + 1)) (foPairInA r (r + 3) (r + 4)))))) = 1 := by
    simp [noPredA_all, noPredA_imp, h5, noPredA_ex_eq_one (noPredA_and_eq_one h6 h4), bAndA,
      one_ne_zero_pam]
  simp [h1, noPredA_and_eq_one hL hR, bAndA, one_ne_zero_pam]

private theorem noPredA_foBisimA (x y : PAM M) : noPredA (foBisimA x y) = 1 := by
  dsimp only [foBisimA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foIsBisimA _) (noPredA_foPairInA _ _ _))

private theorem noPredA_foMemQA (x y : PAM M) : noPredA (foMemQA x y) = 1 := by
  dsimp only [foMemQA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foMemSA _ _) (noPredA_foBisimA _ _))

private theorem noPredA_foBisimInterp_interpA (φ : PAM M) (hp : noPredA φ = 1) :
    noPredA ((foBisimInterp M).interpA φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ noPredA φ₀ = 1 →
    noPredA ((foBisimInterp M).interpA φ₀) = 1) :=
    paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
      (paDef_eq (paFun_noPredA ((foBisimInterp M).paFun_interpA (paFun_proj 0))) (paFun_const 1))
  refine strong_ind1 hdef (fun c ih hpc ↦ ?_) φ hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [(foBisimInterp M).interpA_of_fTag_zero hz]; exact noPredA_bot
  · rw [h, (foBisimInterp M).interpA_eq]; exact noPredA_foBisimA _ _
  · rw [h, (foBisimInterp M).interpA_mem]; exact noPredA_foMemQA _ _
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rw [h, (foBisimInterp M).interpA_imp, noPredA_imp, ih _ hlt1 hp1, ih _ hlt2 hp2]
    simp [bAndA, one_ne_zero_pam]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, (foBisimInterp M).interpA_all, noPredA_all]
    exact ih _ hlt2 hpc

private theorem fListRenameA_ext {r₁ r₂ xs : PAM M}
    (h : ∀ v, fListHasA v xs ≠ 0 → rEval r₁ v = rEval r₂ v) :
    fListRenameA r₁ xs = fListRenameA r₂ xs := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦
      (∀ v, fListHasA v xs₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      fListRenameA r₁ xs₀ = fListRenameA r₂ xs₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_fListHasA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_proj (Fin.last 1)))
          (paFun_rEval (paFun_const r₂) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_fListRenameA (paFun_const r₁) (paFun_proj 0))
        (paFun_fListRenameA (paFun_const r₂) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) xs h
  by_cases h0 : c = 0
  · subst h0; simp [fListRenameA_zero]
  · rw [fConsA_eta h0, fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₁ (fListHeadA c) = rEval r₂ (fListHeadA c) :=
      hc (fListHeadA c) (by
        rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
        exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have htl : fListRenameA r₁ (fListTailA c) = fListRenameA r₂ (fListTailA c) :=
      ih (fListTailA c) (fListTailA_lt h0) fun v hv ↦ hc v (by
        rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
        exact Or.inr hv)
    rw [hhd, htl]

private theorem renameA_ext {r₁ r₂ φ : PAM M}
    (h : ∀ v, usesVarA v φ ≠ 0 → rEval r₁ v = rEval r₂ v) :
    renameA r₁ φ = renameA r₂ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦
      (∀ v, usesVarA v φ₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      renameA r₁ φ₀ = renameA r₂ φ₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_proj (Fin.last 1)))
          (paFun_rEval (paFun_const r₂) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_renameA (paFun_const r₁) (paFun_proj 0))
        (paFun_renameA (paFun_const r₂) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) φ h
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [h, renameA_eq, renameA_eq]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inr (by simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_mem, renameA_mem]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inr (by
      simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_pred, renameA_pred]
    congr 1
    exact fListRenameA_ext fun v hv ↦ hc v (by rw [h, usesVarA_pred]; exact hv)
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_imp, renameA_imp]
    rw [ih _ hlt1 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inl hv),
        ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inr hv)]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_all, renameA_all]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inr hv)
    rw [h1, h2]

private theorem fListRenameA_comp {r₁ r₂ r₃ xs : PAM M}
    (h : ∀ v, fListHasA v xs ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) :
    fListRenameA r₁ (fListRenameA r₂ xs) = fListRenameA r₃ xs := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦
      (∀ v, fListHasA v xs₀ ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) →
      fListRenameA r₁ (fListRenameA r₂ xs₀) = fListRenameA r₃ xs₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_fListHasA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_rEval (paFun_const r₂) (paFun_proj
          (Fin.last 1))))
          (paFun_rEval (paFun_const r₃) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_fListRenameA (paFun_const r₁) (paFun_fListRenameA (paFun_const r₂)
        (paFun_proj 0)))
        (paFun_fListRenameA (paFun_const r₃) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) xs h
  by_cases h0 : c = 0
  · subst h0; simp [fListRenameA_zero]
  · rw [fConsA_eta h0, fListRenameA_cons, fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₁ (rEval r₂ (fListHeadA c)) = rEval r₃ (fListHeadA c) :=
      hc (fListHeadA c) (by
        rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
        exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have htl := ih (fListTailA c) (fListTailA_lt h0) fun v hv ↦ hc v (by
      rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
      exact Or.inr hv)
    rw [hhd, htl]

private theorem renameA_comp {r₁ r₂ r₃ φ : PAM M}
    (h : ∀ v, usesVarA v φ ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) :
    renameA r₁ (renameA r₂ φ) = renameA r₃ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦
      (∀ v, usesVarA v φ₀ ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) →
      renameA r₁ (renameA r₂ φ₀) = renameA r₃ φ₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_rEval (paFun_const r₂) (paFun_proj
          (Fin.last 1))))
          (paFun_rEval (paFun_const r₃) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_renameA (paFun_const r₁) (paFun_renameA (paFun_const r₂) (paFun_proj 0)))
        (paFun_renameA (paFun_const r₃) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) φ h
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [h, renameA_eq, renameA_eq, renameA_eq]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inr (by simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_mem, renameA_mem, renameA_mem]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inr (by
      simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_pred, renameA_pred, renameA_pred]
    congr 1
    exact fListRenameA_comp fun v hv ↦ hc v (by rw [h, usesVarA_pred]; exact hv)
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_imp, renameA_imp, renameA_imp]
    rw [ih _ hlt1 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inl hv),
        ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inr hv)]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_all, renameA_all, renameA_all]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inr hv)
    rw [h1, h2]

private theorem renameA_rBlockSwapA_invol (len a b φ : PAM M) :
    renameA (rBlockSwapA len a b) (renameA (rBlockSwapA len a b) φ) = φ := by
  rw [renameA_comp (r₃ := 0) (fun v _ ↦ by
    rw [rEval_rBlockSwapA, rEval_rBlockSwapA, blockSwapA_invol, rEval_zero]), renameA_zero]

private theorem substA_eq_renameA_swap {u v φ : PAM M}
    (hbu : hasBoundA u φ = 0) (huv : usesVarA v φ = 0) :
    substA u v φ = renameA (rSwapsA (fConsA (mPair u v) 0)) φ := by
  let r := rSwapsA (fConsA (mPair u v) 0)
  have hdef : PADef1 (fun φ₀ : PAM M ↦
      hasBoundA u φ₀ = 0 → usesVarA v φ₀ = 0 → substA u v φ₀ = renameA r φ₀) :=
    paDef_imp (paDef_eq (paFun_hasBoundA (paFun_const u) (paFun_proj 0)) (paFun_const 0))
      (paDef_imp (paDef_eq (paFun_usesVarA (paFun_const v) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_substA (paFun_const u) (paFun_const v) (paFun_proj 0))
          (paFun_renameA (paFun_const r) (paFun_proj 0))))
  have hev : ∀ a : PAM M, a ≠ v → rEval r a = if a = u then v else a := by
    intro a hav
    simp only [r, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    by_cases hau : a = u
    · simp [hau]
    · simp [hau, hav]
  refine strong_ind1 hdef (fun c ih hbu₀ huv₀ ↦ ?_) φ hbu huv
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huv₀
    rw [h, substA_eq, renameA_eq, hev _ huv₀.1.symm, hev _ huv₀.2.symm]
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huv₀
    rw [h, substA_mem, renameA_mem, hev _ huv₀.1.symm, hev _ huv₀.2.symm]
  · rw [h, usesVarA_pred] at huv₀
    rw [h, substA_pred, renameA_pred]
    congr 1
    have hfl : ∀ xs : PAM M, fListHasA v xs = 0 → fListSubstA u v xs = fListRenameA r xs := by
      have hd : PADef1 (fun xs₀ : PAM M ↦
          fListHasA v xs₀ = 0 → fListSubstA u v xs₀ = fListRenameA r xs₀) :=
        paDef_imp (paDef_eq (paFun_fListHasA (paFun_const v) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_fListSubstA (paFun_const u) (paFun_const v) (paFun_proj 0))
            (paFun_fListRenameA (paFun_const r) (paFun_proj 0)))
      refine strong_ind1 hd fun x ihx hx ↦ ?_
      by_cases h0 : x = 0
      · subst h0; simp [fListSubstA_zero, fListRenameA_zero]
      · rw [fConsA_eta h0, fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hx
        rw [fConsA_eta h0, fListSubstA_cons, fListRenameA_cons, hev _ hx.1.symm,
          ihx _ (fListTailA_lt h0) hx.2]
    exact hfl _ huv₀
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hbu₀
    rw [h, usesVarA_imp, bOrA_zero_iff] at huv₀
    rw [h, substA_imp, renameA_imp, ih _ hlt1 hbu₀.1 huv₀.1, ih _ hlt2 hbu₀.2 huv₀.2]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbu₀
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huv₀
    rw [h, substA_all, renameA_all, ite_eq_right hbu₀.1.symm, hev _ huv₀.1.symm,
      ite_eq_right hbu₀.1.symm,
      ih _ hlt2 hbu₀.2 huv₀.2]

private theorem subst2A_eq_renameA_swap2 {d h x y φ : PAM M}
    (hdh : d ≠ h) (hdx : d ≠ x) (hdy : d ≠ y) (hhx : h ≠ x) (hhy : h ≠ y) (hxy : x ≠ y)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hux : usesVarA x φ = 0) (huy : usesVarA y φ = 0) :
    subst2A d h x y φ = renameA (rSwapsA (fConsA (mPair d x) (fConsA (mPair h y) 0))) φ := by
  have hbx : hasBoundA x φ = 0 := hasBoundA_eq_zero_of_usesVarA hux
  have hby : hasBoundA y φ = 0 := hasBoundA_eq_zero_of_usesVarA huy
  let w := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have huw : usesVarA w φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hwd : w ≠ d := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwh : w ≠ h := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwx : w ≠ x := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwy : w ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  rw [subst2A_eq_pivot hdh hwd hwh hwx hwy huw hbd hbh hbx hby]
  let r1 := rSwapsA (fConsA (mPair h w) 0)
  let r2 := rSwapsA (fConsA (mPair d x) 0)
  let r3 := rSwapsA (fConsA (mPair w y) 0)
  have hs1 : substA h w φ = renameA r1 φ := substA_eq_renameA_swap hbh huw
  have hbd1 : hasBoundA d (renameA r1 φ) = 0 := by
    have : d = rEval r1 d := by
      simp [r1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hdh,
      hwd.symm]
    conv_lhs => rw [this]
    rw [hasBoundA_renameA]; exact hbd
  have hux1 : usesVarA x (renameA r1 φ) = 0 := by
    have : x = rEval r1 x := by
      simp [r1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
      hhx.symm, hwx.symm]
    conv_lhs => rw [this]
    rw [usesVarA_renameA]; exact hux
  have hs2 : substA d x (renameA r1 φ) = renameA r2 (renameA r1 φ) :=
    substA_eq_renameA_swap hbd1 hux1
  have hbw2 : hasBoundA w (renameA r2 (renameA r1 φ)) = 0 := by
    have : w = rEval r2 (rEval r1 h) := by
      simp [r1, r2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hwd,
        hwx]
    conv_lhs => rw [this]
    rw [hasBoundA_renameA, hasBoundA_renameA]; exact hbh
  have huy2 : usesVarA y (renameA r2 (renameA r1 φ)) = 0 := by
    have : y = rEval r2 (rEval r1 y) := by
      simp [r1, r2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hhy.symm, hwy.symm, hdy.symm, hxy.symm]
    conv_lhs => rw [this]
    rw [usesVarA_renameA, usesVarA_renameA]; exact huy
  rw [hs1, hs2, substA_eq_renameA_swap hbw2 huy2]
  have hcomp1 :
    renameA r2 (renameA r1 φ) = renameA (rSwapsA (fConsA (mPair d x) (fConsA (mPair h w) 0))) φ :=
    by
    refine renameA_comp fun v hv ↦ ?_
    simp [r1, r2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
  rw [hcomp1]
  refine renameA_comp fun v hv ↦ ?_
  have hvx : v ≠ x := fun h' ↦ hv (h' ▸ hux)
  have hvy : v ≠ y := fun h' ↦ hv (h' ▸ huy)
  have hvw : v ≠ w := fun h' ↦ hv (h' ▸ huw)
  simp only [rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
  by_cases hvd : v = d
  · subst hvd; simp [hdh, hdy, hwd.symm, hwx.symm, hxy]
  · by_cases hvh : v = h
    · subst hvh; simp [hwd, hwx, hdy.symm, hxy.symm]
    · simp [hvd, hvh, hvx, hvy, hvw]

private theorem renameA_subst2A (rArg d h x y φ : PAM M)
    (hdh : d ≠ h) (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    renameA rArg (subst2A d h x y φ) =
      subst2A (rEval rArg d) (rEval rArg h) (rEval rArg x) (rEval rArg y) (renameA rArg φ) := by
  let w := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have huw : usesVarA w φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hwd : w ≠ d := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwh : w ≠ h := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwx : w ≠ x := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwy : w ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  rw [subst2A_eq_pivot hdh hwd hwh hwx hwy huw hbd hbh hbx hby,
    renameA_substA, renameA_substA, renameA_substA]
  symm
  refine subst2A_eq_pivot
    ((rEval_inj rArg).ne hdh) ((rEval_inj rArg).ne hwd) ((rEval_inj rArg).ne hwh)
    ((rEval_inj rArg).ne hwx) ((rEval_inj rArg).ne hwy) ?_ ?_ ?_ ?_ ?_
  · rw [usesVarA_renameA]; exact huw
  · rw [hasBoundA_renameA]; exact hbd
  · rw [hasBoundA_renameA]; exact hbh
  · rw [hasBoundA_renameA]; exact hbx
  · rw [hasBoundA_renameA]; exact hby

private theorem ndProvA_renameA_interpA (rArg φ : PAM M) (hp : noPredA φ = 1) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA rArg ((foBisimInterp M).interpA φ)) ((foBisimInterp M).interpA
        (renameA rArg φ))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ noPredA φ₀ = 1 →
      NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA rArg ((foBisimInterp M).interpA φ₀))
               ((foBisimInterp M).interpA (renameA rArg φ₀)))) :=
    paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
      (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const 0)
        (paFun_fIffA (paFun_renameA (paFun_const rArg) ((foBisimInterp M).paFun_interpA
          (paFun_proj 0)))
          ((foBisimInterp M).paFun_interpA (paFun_renameA (paFun_const rArg) (paFun_proj 0)))))
  refine strong_ind1 hdef (fun c ih hpc ↦ ?_) φ hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [(foBisimInterp M).interpA_of_fTag_zero hz, renameA_bot, renameA_of_fTag_zero hz,
      (foBisimInterp M).interpA_of_fTag_zero hz]
    exact ndProvA_iffRefl _ 0 _
  · rw [h, (foBisimInterp M).interpA_eq, renameA_eq, (foBisimInterp M).interpA_eq]
    exact ndProvA_foBisimA_rename _ rArg (fArg1A c) (fArg2A c)
  · rw [h, (foBisimInterp M).interpA_mem, renameA_mem, (foBisimInterp M).interpA_mem]
    exact ndProvA_foMemQA_rename _ rArg (fArg1A c) (fArg2A c)
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rw [h, (foBisimInterp M).interpA_imp, renameA_imp, renameA_imp, (foBisimInterp M).interpA_imp]
    exact ndProvA_impCongr (ih _ hlt1 hp1) (ih _ hlt2 hp2)
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, (foBisimInterp M).interpA_all, renameA_all, renameA_all, (foBisimInterp M).interpA_all]
    exact ndProvA_allCongr (ctxFreshA_zero _) (ih _ hlt2 hpc)

private theorem ndProvA_foBisimA_congr {Γ a a' b b' : PAM M}
    (ha : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA a a'))
    (hb : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA b b')) :
    NDProvA (CGB2AxNoPredA (M := M)) Γ (fIffA (foBisimA a b) (foBisimA a' b')) := by
  refine ndProvA_iffI (ndProvA_impI ?_) (ndProvA_impI ?_)
  · have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a b) Γ) (foBisimA a' b) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans a a' b))
        (ndProvA_weaken1 ha))
        (ndProvA_hyp (ctxMemA_head _ _))
    have h2 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a b) Γ) (foBisimA b a') :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a' b)) h1
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans b a' b')) h2)
      (ndProvA_weaken1 hb)
  · have ha' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA a' a) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a a')) (ndProvA_weaken1 ha)
    have hb' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA b' b) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm b b')) (ndProvA_weaken1 hb)
    have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA a b') :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans a' a b')) ha')
        (ndProvA_hyp (ctxMemA_head _ _))
    have h2 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA b' a) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a b')) h1
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans b' a b)) h2) hb'

private theorem ndProvA_foMemQA_congr {Γ a a' b b' : PAM M}
    (ha : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA a a'))
    (hb : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA b b')) :
    NDProvA (CGB2AxNoPredA (M := M)) Γ (fIffA (foMemQA a b) (foMemQA a' b')) := by
  refine ndProvA_iffI (ndProvA_impI ?_) (ndProvA_impI ?_)
  · have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a b) Γ) (foMemQA a' b) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrL a a' b))
        (ndProvA_weaken1 ha))
        (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrR b b' a'))
      (ndProvA_weaken1 hb)) h1
  · have ha' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a' b') Γ) (foBisimA a' a) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a a')) (ndProvA_weaken1 ha)
    have hb' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a' b') Γ) (foBisimA b' b) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm b b')) (ndProvA_weaken1 hb)
    have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a' b') Γ) (foMemQA a b') :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrL a' a b')) ha')
        (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrR b' b a)) hb') h1

private theorem ndProvA_all_alphaSwap (x y φ : PAM M) (hfy : hasFreeA y φ = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA x φ) (fAllA y (renameA (rSwapsA (fConsA (mPair x y) 0)) φ))) := by
  let r := rSwapsA (fConsA (mPair x y) 0)
  let B := max (freshVarA φ) (max x y + 1)
  have hB : freshVarA φ ≤ B := le_max_left _ _
  have hxB : x < B :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (le_max_right _ _)
  have hyB : y < B :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)) (le_max_right _ _)
  have hfa : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA φ (freshAlphaA B φ)) :=
    ndProvA_freshAlpha paDef_cgb2AxNoPredA 0 B φ hB
  have h1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (fAllA x φ) (fAllA x (freshAlphaA B φ))) :=
    ndProvA_allCongr (ctxFreshA_zero x) hfa
  have hbx : hasBoundA x (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hxB
  have hby : hasBoundA y (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hyB
  have hfy' : hasFreeA y (freshAlphaA B φ) = 0 := by rw [hasFreeA_freshAlphaA hB]; exact hfy
  have huy' : usesVarA y (freshAlphaA B φ) = 0 := by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, hfy', hby]; simp [bOrA]
  have h2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA x (freshAlphaA B φ)) (fAllA y (substA x y (freshAlphaA B φ)))) :=
    ndProvA_alphaRename 0 x y (freshAlphaA B φ) hbx hby huy'
  rw [substA_eq_renameA_swap hbx huy'] at h2
  have h3r : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (freshAlphaA B φ)) (renameA r φ)) := by
    have := ndProvA_rename_cgb2NoPred r 0 _ (ndProvA_iffSym hfa)
    simpa only [ctxMapRenameA_zero, renameA_iff] using this
  have h3 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA y (renameA r (freshAlphaA B φ))) (fAllA y (renameA r φ))) :=
    ndProvA_allCongr (ctxFreshA_zero y) h3r
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans h2 h3)

private theorem ndProvA_ex_alphaSwap (x y φ : PAM M) (hfy : hasFreeA y φ = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA x φ) (fExA y (renameA (rSwapsA (fConsA (mPair x y) 0)) φ))) := by
  have h1 := ndProvA_all_alphaSwap x y (fNegA φ) (by simp [fNegA, hasFreeA_imp, hfy, bOrA])
  rw [renameA_neg] at h1
  exact ndProvA_notCongr h1

private theorem ndProvA_foBisimInterp_swap {x y ψ : PAM M} (hp : noPredA ψ = 1)
    (huy : usesVarA y ψ = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA x y) 0)
      (fIffA ((foBisimInterp M).interpA ψ)
        ((foBisimInterp M).interpA (renameA (rSwapsA (fConsA (mPair x y) 0)) ψ))) := by
  let r := rSwapsA (fConsA (mPair x y) 0)
  have hdef : PADef1 (fun ψ₀ : PAM M ↦ noPredA ψ₀ = 1 → usesVarA y ψ₀ = 0 →
      NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA x y) 0)
        (fIffA ((foBisimInterp M).interpA ψ₀)
               ((foBisimInterp M).interpA (renameA r ψ₀)))) :=
    paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
      (paDef_imp (paDef_eq (paFun_usesVarA (paFun_const y) (paFun_proj 0)) (paFun_const 0))
        (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const (fConsA (foBisimA x y) 0))
          (paFun_fIffA ((foBisimInterp M).paFun_interpA (paFun_proj 0))
            ((foBisimInterp M).paFun_interpA (paFun_renameA (paFun_const r) (paFun_proj 0))))))
  have hstep_var : ∀ a : PAM M, a ≠ y →
      NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA x y) 0) (foBisimA a (rEval r a)) := by
    intro a hay
    simp only [r, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    by_cases hax : a = x
    · subst hax; rw [ite_eq_left rfl]; exact ndProvA_hyp (ctxMemA_head _ 0)
    · rw [ite_eq_right hax, ite_eq_right hay]; exact ndProvA_weaken_nil _ (foBisimA_refl a)
  refine strong_ind1 hdef (fun c ih hpc huc ↦ ?_) ψ hp huy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, (foBisimInterp M).interpA_of_fTag_zero hz]
    exact ndProvA_iffRefl _ _ _
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huc
    rw [h, renameA_eq, (foBisimInterp M).interpA_eq, (foBisimInterp M).interpA_eq]
    exact ndProvA_foBisimA_congr (hstep_var _ huc.1.symm) (hstep_var _ huc.2.symm)
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huc
    rw [h, renameA_mem, (foBisimInterp M).interpA_mem, (foBisimInterp M).interpA_mem]
    exact ndProvA_foMemQA_congr (hstep_var _ huc.1.symm) (hstep_var _ huc.2.symm)
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, usesVarA_imp, bOrA_zero_iff] at huc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rw [h, renameA_imp, (foBisimInterp M).interpA_imp, (foBisimInterp M).interpA_imp]
    exact ndProvA_impCongr (ih _ hlt1 hp1 huc.1) (ih _ hlt2 hp2 huc.2)
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huc
    rw [h, renameA_all, (foBisimInterp M).interpA_all, (foBisimInterp M).interpA_all]
    by_cases hzx : fArg1A c = x
    · have hrev : rEval r (fArg1A c) = y := by
        simp [r, hzx, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
      rw [hrev, hzx]
      have hfy_orig : hasFreeA y (fArg2A c) = 0 := hasFreeA_eq_zero_of_usesVarA huc.2
      have hfy_interp : hasFreeA y ((foBisimInterp M).interpA (fArg2A c)) = 0 := by
        rw [(foBisimInterp M).hasFreeA_interpA (fun _ _ _ ↦ hasFreeA_foBisimA _ _ _)
              (fun _ _ _ ↦ hasFreeA_foMemQA _ _ _) y (fArg2A c)]
        exact hfy_orig
      have halp := ndProvA_all_alphaSwap x y ((foBisimInterp M).interpA (fArg2A c)) hfy_interp
      have hri := ndProvA_allCongr (ctxFreshA_zero y) (ndProvA_renameA_interpA r (fArg2A c) hpc)
      exact ndProvA_weaken_nil _ (ndProvA_iffTrans halp hri)
    · have hrev : rEval r (fArg1A c) = fArg1A c := by
        simp [r, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hzx,
          huc.1.symm]
      rw [hrev]
      refine ndProvA_allCongr ?_ (ih _ hlt2 hpc huc.2)
      rw [ctxFreshA_cons_iff]
      refine ⟨?_, ctxFreshA_zero _⟩
      simp [hasFreeA_foBisimA, bOrA, bEqA, hzx, huc.1.symm]

private theorem pam_ne_nat {a b : ℕ} (h : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  natCast_ne_pam' h

private theorem nd_repA_bisimCongr {B' A φ1 Ψc : PAM M}
    (hB30 : (30 : PAM M) ≤ B') (hAB : B' < A)
    (hp1 : noPredA φ1 = 1) (hAφ1 : freshVarA φ1 < A) (_hAΨc : freshVarA Ψc < A)
    (hΨ_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA ((foBisimInterp M).interpA φ1) Ψc))
    (hbd : hasBoundA (A + 3) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hbh : hasBoundA (A + 2) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hTmpl : ∀ w : PAM M, w < B' → w ≠ A + 3 → w ≠ A + 2 →
      usesVarA w (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hr_hi : ∀ v : PAM M, v < B' → rEval (rBlockSwapA B' 0 A) (A + v) = v) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (instPredA 0 (A + 3) (A + 2) (renameA (rBlockSwapA B' 0 A) Ψc)
        (foFormulaPToA repBisimCongrP)) := by
  let I := foBisimInterp M
  let r : PAM M := rBlockSwapA B' 0 A
  let d₀ : PAM M := A + 3
  let h₀ : PAM M := A + 2
  let tmpl : PAM M := renameA r Ψc
  have hdB' : B' ≤ d₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 3)
  have hhB' : B' ≤ h₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 2)
  have hdh : d₀ ≠ h₀ := fun e ↦
    (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 3 ≠ 2) : (3 : PAM M)
      ≠ 2)
      ((add_left_inj_pam A).mp e)
  have h20 : (20 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 20 < 30))
    hB30
  have h21 : (21 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 21 < 30))
    hB30
  have h22 : (22 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 22 < 30))
    hB30
  have h23 : (23 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 23 < 30))
    hB30
  have h20_21 : (20 : PAM M) ≠ 21 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 20 ≠ 21)
  have h20_22 : (20 : PAM M) ≠ 22 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 20 ≠ 22)
  have h21_22 : (21 : PAM M) ≠ 22 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 21 ≠ 22)
  have h21_23 : (21 : PAM M) ≠ 23 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 21 ≠ 23)
  have h22_23 : (22 : PAM M) ≠ 23 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 22 ≠ 23)
  have hd20 : d₀ ≠ 20 := ne_of_gt (lt_of_lt_of_le h20 hdB')
  have hd21 : d₀ ≠ 21 := ne_of_gt (lt_of_lt_of_le h21 hdB')
  have hd22 : d₀ ≠ 22 := ne_of_gt (lt_of_lt_of_le h22 hdB')
  have hd23 : d₀ ≠ 23 := ne_of_gt (lt_of_lt_of_le h23 hdB')
  have hh20 : h₀ ≠ 20 := ne_of_gt (lt_of_lt_of_le h20 hhB')
  have hh21 : h₀ ≠ 21 := ne_of_gt (lt_of_lt_of_le h21 hhB')
  have hh22 : h₀ ≠ 22 := ne_of_gt (lt_of_lt_of_le h22 hhB')
  have hh23 : h₀ ≠ 23 := ne_of_gt (lt_of_lt_of_le h23 hhB')
  simp only [repBisimCongrP, foFormulaPToA, foFormulaPToA_iff, foFormulaPToA_toFormulaP,
    instPredA_all, instPredA_imp, instPredA_iff, instPredA_foFormulaToA, instPredA_repPred]
  simp only [foFormulaToA_foBisim, Nat.cast_ofNat]
  refine ndProvA_allI (ctxFreshA_zero _) (ndProvA_allI (ctxFreshA_zero _)
    (ndProvA_allI (ctxFreshA_zero _) (ndProvA_allI (ctxFreshA_zero _)
      (ndProvA_impI (ndProvA_impI ?_)))))
  let φr : PAM M := renameA r φ1
  have hpφr : noPredA φr = 1 := noPredA_renameA hp1
  have htmpl_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA tmpl (I.interpA φr)) := by
    have h1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA tmpl (renameA r (I.interpA φ1))) := by
      have := ndProvA_rename_cgb2NoPred r 0 _ (ndProvA_iffSym hΨ_iff)
      simpa only [ctxMapRenameA_zero, renameA_iff] using this
    exact ndProvA_iffTrans h1 (ndProvA_renameA_interpA r φ1 hp1)
  have hφr_lt : ∀ w : PAM M, w < B' → usesVarA w φr = 0 := fun w hw ↦ by
    have : w = rEval r (A + w) := (hr_hi w hw).symm
    rw [this, usesVarA_renameA]
    exact usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAφ1) (le_add_right_pam A w))
  have hpair_iff : ∀ u v : PAM M, u < B' → v < B' → u ≠ v →
      NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (subst2A d₀ h₀ u v tmpl)
          (I.interpA (renameA (rSwapsA (fConsA (mPair d₀ u) (fConsA (mPair h₀ v) 0))) φr))) := by
    intro u v hu hv huv
    let ruv := rSwapsA (fConsA (mPair d₀ u) (fConsA (mPair h₀ v) 0))
    have hdu : d₀ ≠ u := ne_of_gt (lt_of_lt_of_le hu hdB')
    have hdv : d₀ ≠ v := ne_of_gt (lt_of_lt_of_le hv hdB')
    have hhu : h₀ ≠ u := ne_of_gt (lt_of_lt_of_le hu hhB')
    have hhv : h₀ ≠ v := ne_of_gt (lt_of_lt_of_le hv hhB')
    have huu : usesVarA u tmpl = 0 := hTmpl u hu hdu.symm hhu.symm
    have huv' : usesVarA v tmpl = 0 := hTmpl v hv hdv.symm hhv.symm
    rw [subst2A_eq_renameA_swap2 hdh hdu hdv hhu hhv huv hbd hbh huu huv']
    have h1 :
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (renameA ruv tmpl) (renameA ruv (I.interpA φr))) :=
      by
      have := ndProvA_rename_cgb2NoPred ruv 0 _ htmpl_iff
      simpa only [ctxMapRenameA_zero, renameA_iff] using this
    exact ndProvA_iffTrans h1 (ndProvA_renameA_interpA ruv φr hpφr)
  let r20_22 := rSwapsA (fConsA (mPair d₀ 20) (fConsA (mPair h₀ 22) 0))
  let r21_22 := rSwapsA (fConsA (mPair d₀ 21) (fConsA (mPair h₀ 22) 0))
  let r21_23 := rSwapsA (fConsA (mPair d₀ 21) (fConsA (mPair h₀ 23) 0))
  have h_a : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (subst2A d₀ h₀ 20 22 tmpl) (I.interpA (renameA r20_22 φr))) :=
    hpair_iff 20 22 h20 h22 h20_22
  have h_c : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (subst2A d₀ h₀ 21 23 tmpl) (I.interpA (renameA r21_23 φr))) :=
    hpair_iff 21 23 h21 h23 h21_23
  have hu21 : usesVarA 21 (renameA r20_22 φr) = 0 := by
    have : (21 : PAM M) = rEval r20_22 21 := by
      simp [r20_22, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hd21.symm, hh21.symm, h20_21.symm, h21_22]
    conv_lhs => rw [this]
    rw [usesVarA_renameA]; exact hφr_lt 21 h21
  have hcomp1 : renameA (rSwapsA (fConsA (mPair 20 21) 0)) (renameA r20_22 φr) =
    renameA r21_22 φr := by
    refine renameA_comp fun v hv ↦ ?_
    have hv20 : v ≠ 20 := fun h' ↦ hv (h' ▸ hφr_lt 20 h20)
    have hv21 : v ≠ 21 := fun h' ↦ hv (h' ▸ hφr_lt 21 h21)
    have hv22 : v ≠ 22 := fun h' ↦ hv (h' ▸ hφr_lt 22 h22)
    simp only [r20_22, r21_22, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hvd : v = d₀
    · subst hvd; simp [hdh, hd22]
    · by_cases hvh : v = h₀
      · subst hvh; simp [hd22.symm, h20_22.symm, h21_22.symm]
      · simp [hvd, hvh, hv20, hv21, hv22]
  have hstep1 :
    NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA 22 23) (fConsA (foBisimA 20 21) 0))
      (fIffA (I.interpA (renameA r20_22 φr)) (I.interpA (renameA r21_22 φr))) := by
    have hs :=
      ndProvA_foBisimInterp_swap (x := 20) (y := 21) (ψ := renameA r20_22 φr)
      (noPredA_renameA hpφr) hu21
    rw [hcomp1] at hs
    exact ndProvA_weaken1 hs
  have hu23 : usesVarA 23 (renameA r21_22 φr) = 0 := by
    have : (23 : PAM M) = rEval r21_22 23 := by
      simp [r21_22, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hd23.symm, hh23.symm, h21_23.symm, h22_23.symm]
    conv_lhs => rw [this]
    rw [usesVarA_renameA]; exact hφr_lt 23 h23
  have hcomp2 : renameA (rSwapsA (fConsA (mPair 22 23) 0)) (renameA r21_22 φr) =
    renameA r21_23 φr := by
    refine renameA_comp fun v hv ↦ ?_
    have hv21 : v ≠ 21 := fun h' ↦ hv (h' ▸ hφr_lt 21 h21)
    have hv22 : v ≠ 22 := fun h' ↦ hv (h' ▸ hφr_lt 22 h22)
    have hv23 : v ≠ 23 := fun h' ↦ hv (h' ▸ hφr_lt 23 h23)
    simp only [r21_22, r21_23, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hvd : v = d₀
    · subst hvd; simp [hdh, hd22, hd23, h21_22, h21_23]
    · by_cases hvh : v = h₀
      · subst hvh; simp [hd22.symm, hd23.symm, h21_22.symm, h21_23.symm]
      · simp [hvd, hvh, hv21, hv22, hv23]
  have hstep2 :
    NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA 22 23) (fConsA (foBisimA 20 21) 0))
      (fIffA (I.interpA (renameA r21_22 φr)) (I.interpA (renameA r21_23 φr))) := by
    have hs :=
      ndProvA_foBisimInterp_swap (x := 22) (y := 23) (ψ := renameA r21_22 φr)
      (noPredA_renameA hpφr) hu23
    rw [hcomp2] at hs
    exact ndProvA_weaken (fun χ hχ ↦ by
      rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | h0
      · exact ctxMemA_head _ _
      · rw [ctxMemA_zero_iff] at h0; exact False.elim h0) hs
  exact ndProvA_iffTrans (ndProvA_weaken_nil _ h_a)
    (ndProvA_iffTrans hstep1 (ndProvA_iffTrans hstep2 (ndProvA_weaken_nil _ (ndProvA_iffSym h_c))))

private theorem nd_repA_step4_5a {B' A Ψc : PAM M}
    (hB30 : (30 : PAM M) ≤ B') (hAB : B' < A) (hAΨc : freshVarA Ψc < A)
    (hAbis21 : freshVarA (foBisimA (M := M) 2 1) < A)
    (hAmem21 : freshVarA (foMemQA (M := M) 2 1) < A)
    (hAmem30 : freshVarA (foMemQA (M := M) 3 0) < A)
    (hb0c : hasBoundA 0 Ψc = 0) (hb2c : hasBoundA 2 Ψc = 0) (hb3c : hasBoundA 3 Ψc = 0)
    (hbd : hasBoundA (A + 3) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hbh : hasBoundA (A + 2) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hTmpl : ∀ w : PAM M, w < B' → w ≠ A + 3 → w ≠ A + 2 →
      usesVarA w (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hr_lt : ∀ v : PAM M, v < B' → rEval (rBlockSwapA B' 0 A) v = A + v)
    (hr_hi : ∀ v : PAM M, v < B' → rEval (rBlockSwapA B' 0 A) (A + v) = v)
    (hP1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA (subst2A (A + 3) (A +
          2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)) (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) (subst2A (A + 3) (A +
            2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)))))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) (subst2A (A + 3) (A +
            2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)))) (foMemQA 2 1))))))) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fImpA
        (fAllA (A + 3) (fExA (A + 1) (fAllA (A + 2)
          (fImpA (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)
            (foBisimA (A + 2) (A + 1))))))
        (fExA (A + 1) (fAllA (A + 2) (fAndA
          (fImpA (foMemQA (A + 2) (A + 1)) (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc))))
          (fImpA (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)))
            (foMemQA (A + 2) (A + 1))))))) := by
  let r : PAM M := rBlockSwapA B' 0 A
  let d₀ : PAM M := A + 3
  let h₀ : PAM M := A + 2
  let tmpl : PAM M := renameA r Ψc
  let Ψs : PAM M := subst2A d₀ h₀ 3 2 tmpl
  have h0B : (0 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 30))
    hB30
  have h1B : (1 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 30))
    hB30
  have h2B : (2 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 30))
    hB30
  have h3B : (3 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 3 < 30))
    hB30
  have h01 : (0 : PAM M) ≠ 1 := zero_ne_one_pam
  have h02 : (0 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 2)
  have h03 : (0 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 3)
  have h23 : (2 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 2 ≠ 3)
  have hA1 : A ≠ 1 := ne_of_gt (lt_trans h1B hAB)
  have hA2 : A ≠ 2 := ne_of_gt (lt_trans h2B hAB)
  have hA3 : A ≠ 3 := ne_of_gt (lt_trans h3B hAB)
  have hd0 : d₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_trans h0B hAB) (le_add_right_pam A 3))
  have hh0 : h₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_trans h0B hAB) (le_add_right_pam A 2))
  have hd2 : d₀ ≠ 2 := ne_of_gt (lt_of_lt_of_le (lt_trans h2B hAB) (le_add_right_pam A 3))
  have hh2 : h₀ ≠ 2 := ne_of_gt (lt_of_lt_of_le (lt_trans h2B hAB) (le_add_right_pam A 2))
  have hd3 : d₀ ≠ 3 := ne_of_gt (lt_of_lt_of_le (lt_trans h3B hAB) (le_add_right_pam A 3))
  have hh3 : h₀ ≠ 3 := ne_of_gt (lt_of_lt_of_le (lt_trans h3B hAB) (le_add_right_pam A 2))
  have hdh : d₀ ≠ h₀ := fun e ↦ h23.symm ((add_left_inj_pam A).mp e)
  have hu0_Ψs : usesVarA 0 Ψs = 0 :=
    usesVarA_subst2A_zero hd0.symm hh0.symm h03 h02 (hTmpl 0 h0B hd0.symm hh0.symm)
  have hhb_0_Ψs : hasBoundA 0 Ψs = 0 := hasBoundA_eq_zero_of_usesVarA hu0_Ψs
  have hhb_A_Ψs : hasBoundA A Ψs = 0 := by
    rw [hasBoundA_subst2A_eq]
    have : A = rEval r 0 := by simpa only [add_zero] using (hr_lt 0 h0B).symm
    rw [this, hasBoundA_renameA]; exact hb0c
  have hhb_0_bis21 : hasBoundA 0 (foBisimA (M := M) 2 1) = 0 :=
    hasBoundA_foBisimA_of_le (zero_le_pam _)
  have hhb_0_mem21 : hasBoundA 0 (foMemQA (M := M) 2 1) = 0 :=
    hasBoundA_foMemQA_of_le (zero_le_pam _)
  have hhb_0_mem30 : hasBoundA 0 (foMemQA (M := M) 3 0) = 0 :=
    hasBoundA_foMemQA_of_le (zero_le_pam _)
  have hhb_A_bis21 : hasBoundA A (foBisimA (M := M) 2 1) = 0 :=
    hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge (le_of_lt hAbis21))
  have hhb_A_mem21 : hasBoundA A (foMemQA (M := M) 2 1) = 0 :=
    hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge (le_of_lt hAmem21))
  have hhb_A_mem30 : hasBoundA A (foMemQA (M := M) 3 0) = 0 :=
    hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge (le_of_lt hAmem30))
  have hhb_0_tmpl : hasBoundA 0 (renameA (rBlockSwapA B' 0 A) Ψc) = 0 :=
    (hasBoundA_subst2A_eq 0 d₀ h₀ 3 2 tmpl).symm.trans hhb_0_Ψs
  have hhb_A_tmpl : hasBoundA A (renameA (rBlockSwapA B' 0 A) Ψc) = 0 :=
    (hasBoundA_subst2A_eq A d₀ h₀ 3 2 tmpl).symm.trans hhb_A_Ψs
  have hP1_sub := ndProvA_allE (x := 0) (y := A)
    (by simp [hasBoundA_imp, hasBoundA_all, hasBoundA_ex, hasBoundA_and,
          bOrA, bEqA, hhb_0_tmpl, hhb_0_bis21, hhb_0_mem21, hhb_0_mem30, h01, h02, h03])
    (by simp [hasBoundA_imp, hasBoundA_all, hasBoundA_ex, hasBoundA_and,
          bOrA, bEqA, hhb_A_tmpl, hhb_A_bis21, hhb_A_mem21, hhb_A_mem30, hA1, hA2, hA3])
    (ndProvA_allI (ctxFreshA_zero 0) hP1)
  have hsub0_Ψs : substA 0 A (subst2A (A + 3) (A + 2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)) = Ψs :=
    substA_noop (hasFreeA_eq_zero_of_usesVarA hu0_Ψs)
  have hsub0_bis21 : substA 0 A (foBisimA (M := M) 2 1) = foBisimA 2 1 :=
    substA_noop (by simp [hasFreeA_foBisimA, bOrA, bEqA, h02, h01])
  have hsub0_mem21 : substA 0 A (foMemQA (M := M) 2 1) = foMemQA 2 1 :=
    substA_noop (by simp [hasFreeA_foMemQA, bOrA, bEqA, h02, h01])
  simp only [substA_imp, substA_all, substA_ex, substA_and,
    ite_eq_right h03.symm, ite_eq_right h01.symm, ite_eq_right h02.symm,
    hsub0_Ψs, hsub0_bis21, hsub0_mem21] at hP1_sub
  have hsub0_mem30 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (substA 0 A (foMemQA 3 0)) (foMemQA 3 A)) := by
    simpa only [ite_eq_right h03.symm, ↓reduceIte] using
      ndProvA_substA_foMemQA (CGB2AxNoPredA (M := M)) 0 A 3 0 hAmem30
  have hP2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψs (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 A) Ψs)))
          (fImpA (fExA 3 (fAndA (foMemQA 3 A) Ψs)) (foMemQA 2 1)))))) := by
    have hRhs := ndProvA_exCongr (ctxFreshA_zero 3)
      (ndProvA_andCongr hsub0_mem30 (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 Ψs))
    have hCon := ndProvA_exCongr (ctxFreshA_zero 1) (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_andCongr
        (ndProvA_impCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)) hRhs)
        (ndProvA_impCongr hRhs (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)))))
    exact ndProvA_impE (ndProvA_iffE1 (ndProvA_impCongr
      (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψs (foBisimA 2 1)))))) hCon))
      hP1_sub
  have hP3_raw := ndProvA_rename_cgb2NoPred r 0 _ hP2
  rw [ctxMapRenameA_zero] at hP3_raw
  have hr1 : rEval r 1 = A + 1 := hr_lt 1 h1B
  have hr2 : rEval r 2 = A + 2 := hr_lt 2 h2B
  have hr3 : rEval r 3 = A + 3 := hr_lt 3 h3B
  have hrA : rEval r A = 0 := by simpa only [add_zero] using hr_hi 0 h0B
  have hrA2 : rEval r (A + 2) = 2 := hr_hi 2 h2B
  have hrA3 : rEval r (A + 3) = 3 := hr_hi 3 h3B
  let r32 : PAM M := rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))
  let Ψ32 : PAM M := renameA r32 Ψc
  have hrΨs : renameA r Ψs = Ψ32 := by
    have hb3t : hasBoundA 3 tmpl = 0 :=
      hasBoundA_eq_zero_of_usesVarA (hTmpl 3 h3B hd3.symm hh3.symm)
    have hb2t : hasBoundA 2 tmpl = 0 :=
      hasBoundA_eq_zero_of_usesVarA (hTmpl 2 h2B hd2.symm hh2.symm)
    rw [show Ψs = subst2A d₀ h₀ 3 2 tmpl from rfl,
      renameA_subst2A r d₀ h₀ 3 2 tmpl hdh hbd hbh hb3t hb2t]
    dsimp only [d₀, h₀, tmpl]
    rw [hrA3, hrA2, hr3, hr2, renameA_rBlockSwapA_invol]
    exact subst2A_eq_renameA_swap2 h23.symm hd3.symm hh3.symm hd2.symm hh2.symm hdh hb3c hb2c
      (usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 3)))
      (usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 2)))
  simp only [renameA_imp, renameA_all, renameA_ex, renameA_and, hr1, hr2, hr3, hrΨs] at hP3_raw
  have hren_bis : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (foBisimA 2 1)) (foBisimA (A + 2) (A + 1))) := by
    simpa only [hr2, hr1] using ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) r 2 1
  have hren_mem21 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (foMemQA 2 1)) (foMemQA (A + 2) (A + 1))) := by
    simpa only [hr2, hr1] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) r 2 1
  have hren_mem3A : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (foMemQA 3 A)) (foMemQA (A + 3) 0)) := by
    simpa only [hr3, hrA] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) r 3 A
  have hL := ndProvA_allCongr (ctxFreshA_zero (A + 3)) (ndProvA_exCongr (ctxFreshA_zero (A + 1))
    (ndProvA_allCongr (ctxFreshA_zero (A +
      2)) (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψ32) hren_bis)))
  have hRhs :=
    ndProvA_exCongr (ctxFreshA_zero (A + 3)) (ndProvA_andCongr hren_mem3A (ndProvA_iffRefl _ 0 Ψ32))
  have hR := ndProvA_exCongr (ctxFreshA_zero (A + 1)) (ndProvA_allCongr (ctxFreshA_zero (A + 2))
    (ndProvA_andCongr (ndProvA_impCongr hren_mem21 hRhs) (ndProvA_impCongr hRhs hren_mem21)))
  exact ndProvA_impE (ndProvA_iffE1 (ndProvA_impCongr hL hR)) hP3_raw

private theorem nd_repA_step5b_ant {A Ψc : PAM M} (h3A : (3 : PAM M) < A)
    (hAΨc : freshVarA Ψc < A) (hΨc_f1 : hasFreeA 1 Ψc = 0) (hΨc_u1 : usesVarA 1 Ψc = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA
        (fAllA (A + 3) (fExA (A + 1) (fAllA (A + 2)
          (fImpA (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)
            (foBisimA (A + 2) (A + 1))))))
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψc (foBisimA 2 1)))))) := by
  have h1A : (1 : PAM M) < A :=
    lt_trans
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 3)) h3A
  have h2A : (2 : PAM M) < A :=
    lt_trans (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 3)) h3A
  have h12 : (1 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 2)
  have h13 : (1 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 3)
  have h23 : (2 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 2 ≠ 3)
  have hA1_1 : A + 1 ≠ 1 := ne_of_gt (lt_of_lt_of_le h1A (le_add_right_pam A 1))
  have hA1_2 : A + 1 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 1))
  have hA1_3 : A + 1 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 1))
  have hA2_2 : A + 2 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 2))
  have hA2_3 : A + 2 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 2))
  have hA3_1 : A + 3 ≠ 1 := ne_of_gt (lt_of_lt_of_le h1A (le_add_right_pam A 3))
  have hA3_2 : A + 3 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 3))
  have hA3_3 : A + 3 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 3))
  have hA1_A2 : A + 1 ≠ A + 2 := fun e ↦ h12 ((add_left_inj_pam A).mp e)
  have hA1_A3 : A + 1 ≠ A + 3 := fun e ↦ h13 ((add_left_inj_pam A).mp e)
  have hA2_A3 : A + 2 ≠ A + 3 := fun e ↦ h23 ((add_left_inj_pam A).mp e)
  have huA1 : usesVarA (A + 1) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 1))
  have huA2 : usesVarA (A + 2) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 2))
  have huA3 : usesVarA (A + 3) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 3))
  let r32 : PAM M := rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))
  let sw3 : PAM M := rSwapsA (fConsA (mPair (A + 3) 3) 0)
  let sw2 : PAM M := rSwapsA (fConsA (mPair (A + 2) 2) 0)
  let sw1 : PAM M := rSwapsA (fConsA (mPair (A + 1) 1) 0)
  let Ψ32 : PAM M := renameA r32 Ψc
  let Ψ3 : PAM M := renameA sw3 Ψc
  have hsw2_Ψ32 : renameA sw2 Ψ32 = Ψ3 := by
    refine renameA_comp fun v hv ↦ ?_
    have hvA3 : v ≠ A + 3 := fun h' ↦ hv (h' ▸ huA3)
    have hvA2 : v ≠ A + 2 := fun h' ↦ hv (h' ▸ huA2)
    simp only [sw2, sw3, r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hv3 : v = 3
    · subst hv3; simp [h23.symm, hA2_3.symm, hA3_3.symm, hA2_A3.symm, hA3_2]
    · by_cases hv2 : v = 2
      · subst hv2; simp [hv3, hA3_2.symm, hA2_A3, hA2_3]
      · simp [hv3, hv2, hvA3, hvA2]
  have hsw1_Ψ3 : renameA sw1 Ψ3 = Ψ3 := by
    conv_rhs => rw [← renameA_zero Ψ3]
    refine renameA_ext fun v hv ↦ ?_
    have hv1 : v ≠ 1 := by
      intro h'; subst h'
      have : (1 : PAM M) = rEval sw3 1 := by
        simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
          hA3_1.symm, h13]
      rw [this, usesVarA_renameA] at hv; exact hv hΨc_u1
    have hvA1 : v ≠ A + 1 := by
      intro h'; subst h'
      have : A + 1 = rEval sw3 (A + 1) := by
        simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
          hA1_A3, hA1_3]
      rw [this, usesVarA_renameA] at hv; exact hv huA1
    simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hv1,
      hvA1, rEval_zero]
  have hsw3_Ψ3 : renameA sw3 Ψ3 = Ψc := by
    conv_rhs => rw [← renameA_zero Ψc]
    refine renameA_comp fun v _ ↦ ?_
    simp only [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
      rEval_zero]
    by_cases h1 : v = A + 3
    · subst h1; simp [hA3_3.symm]
    · by_cases h2 : v = 3
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hf2_Ψ32 : hasFreeA 2 Ψ32 = 0 := by
    have : (2 : PAM M) = rEval r32 (A + 2) := by
      simp [r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hA2_2,
        h23, hA3_2.symm]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA2
  have hf1_Ψ3 : hasFreeA 1 Ψ3 = 0 := by
    have : (1 : PAM M) = rEval sw3 1 := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA3_1.symm, h13]
    rw [this, hasFreeA_renameA]; exact hΨc_f1
  have hf3_Ψ3 : hasFreeA 3 Ψ3 = 0 := by
    have : (3 : PAM M) = rEval sw3 (A + 3) := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA3
  have ha1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA (A + 2) (fImpA Ψ32 (foBisimA (A + 2) (A + 1))))
             (fAllA 2 (fImpA Ψ3 (foBisimA 2 (A + 1))))) := by
    have hs := ndProvA_all_alphaSwap (A + 2) 2 (fImpA Ψ32 (foBisimA (A + 2) (A + 1))) (by
      simp [hasFreeA_imp, hasFreeA_foBisimA, hf2_Ψ32, bOrA, bEqA, hA2_2.symm, hA1_2.symm])
    rw [renameA_imp, hsw2_Ψ32] at hs
    have hb : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw2 (foBisimA (A + 2) (A + 1))) (foBisimA 2 (A + 1))) := by
      have h := ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) sw2 (A + 2) (A + 1)
      simpa only [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        ↓reduceIte, hA1_A2, hA1_2] using h
    exact ndProvA_iffTrans hs (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψ3) hb))
  have ha2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA (A + 1) (fAllA 2 (fImpA Ψ3 (foBisimA 2 (A + 1)))))
             (fExA 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 1))))) := by
    have hs := ndProvA_ex_alphaSwap (A + 1) 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 (A + 1)))) (by
      simp [hasFreeA_all, hasFreeA_imp, hasFreeA_foBisimA, hf1_Ψ3, bAndA, bNotA, bOrA, bEqA,
        h12, hA1_1.symm])
    have h2ev : rEval sw1 2 = 2 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_2.symm, h12.symm]
    rw [renameA_all, h2ev, renameA_imp, hsw1_Ψ3] at hs
    have hb : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw1 (foBisimA 2 (A + 1))) (foBisimA 2 1)) := by
      have h := ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) sw1 2 (A + 1)
      simpa only [h2ev, sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
        swap1A, ↓reduceIte] using h
    exact ndProvA_iffTrans hs (ndProvA_exCongr (ctxFreshA_zero 1)
      (ndProvA_allCongr (ctxFreshA_zero 2) (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψ3) hb)))
  have ha3 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA (A + 3) (fExA 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 1)))))
             (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψc (foBisimA 2 1)))))) := by
    have hs := ndProvA_all_alphaSwap (A + 3) 3 (fExA 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 1)))) (by
      simp [hasFreeA_ex, hasFreeA_all, hasFreeA_imp, hasFreeA_foBisimA, hf3_Ψ3, bAndA, bNotA,
        bOrA, bEqA, h13.symm, h23.symm])
    have h1ev : rEval sw3 1 = 1 := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA3_1.symm, h13]
    have h2ev : rEval sw3 2 = 2 := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA3_2.symm, h23]
    rw [renameA_ex, h1ev, renameA_all, h2ev, renameA_imp, hsw3_Ψ3] at hs
    have hb : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw3 (foBisimA 2 1)) (foBisimA 2 1)) := by
      simpa only [h2ev, h1ev] using ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) sw3 2 1
    exact ndProvA_iffTrans hs (ndProvA_allCongr (ctxFreshA_zero 3)
      (ndProvA_exCongr (ctxFreshA_zero 1) (ndProvA_allCongr (ctxFreshA_zero 2)
        (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψc) hb))))
  exact ndProvA_iffTrans (ndProvA_allCongr (ctxFreshA_zero (A + 3))
    (ndProvA_iffTrans (ndProvA_exCongr (ctxFreshA_zero (A + 1)) ha1) ha2)) ha3

private theorem nd_repA_step5b_con {A Ψc : PAM M} (h3A : (3 : PAM M) < A)
    (hAΨc : freshVarA Ψc < A) (hΨc_f1 : hasFreeA 1 Ψc = 0) (hΨc_u1 : usesVarA 1 Ψc = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA
        (fExA (A + 1) (fAllA (A + 2) (fAndA
          (fImpA (foMemQA (A + 2) (A + 1)) (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc))))
          (fImpA (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)))
            (foMemQA (A + 2) (A + 1))))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 1)))))) := by
  have h0A : (0 : PAM M) < A :=
    lt_trans
    (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 3)) h3A
  have h1A : (1 : PAM M) < A :=
    lt_trans
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 3)) h3A
  have h2A : (2 : PAM M) < A :=
    lt_trans (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 3)) h3A
  have h01 : (0 : PAM M) ≠ 1 := zero_ne_one_pam
  have h02 : (0 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 2)
  have h03 : (0 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 3)
  have h12 : (1 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 2)
  have h13 : (1 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 3)
  have h23 : (2 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 2 ≠ 3)
  have hA1_0 : A + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le h0A (le_add_right_pam A 1))
  have hA1_1 : A + 1 ≠ 1 := ne_of_gt (lt_of_lt_of_le h1A (le_add_right_pam A 1))
  have hA1_2 : A + 1 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 1))
  have hA1_3 : A + 1 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 1))
  have hA2_0 : A + 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h0A (le_add_right_pam A 2))
  have hA2_2 : A + 2 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 2))
  have hA2_3 : A + 2 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 2))
  have hA3_0 : A + 3 ≠ 0 := ne_of_gt (lt_of_lt_of_le h0A (le_add_right_pam A 3))
  have hA3_2 : A + 3 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 3))
  have hA3_3 : A + 3 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 3))
  have hA1_A2 : A + 1 ≠ A + 2 := fun e ↦ h12 ((add_left_inj_pam A).mp e)
  have hA2_A3 : A + 2 ≠ A + 3 := fun e ↦ h23 ((add_left_inj_pam A).mp e)
  have huA1 : usesVarA (A + 1) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 1))
  have huA2 : usesVarA (A + 2) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 2))
  have huA3 : usesVarA (A + 3) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 3))
  let r32 : PAM M := rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))
  let sw3 : PAM M := rSwapsA (fConsA (mPair (A + 3) 3) 0)
  let sw2 : PAM M := rSwapsA (fConsA (mPair (A + 2) 2) 0)
  let sw1 : PAM M := rSwapsA (fConsA (mPair (A + 1) 1) 0)
  let Ψ32 : PAM M := renameA r32 Ψc
  let Ψ2 : PAM M := renameA sw2 Ψc
  have hsw3_Ψ32 : renameA sw3 Ψ32 = Ψ2 := by
    refine renameA_comp fun v hv ↦ ?_
    have hvA3 : v ≠ A + 3 := fun h' ↦ hv (h' ▸ huA3)
    have hvA2 : v ≠ A + 2 := fun h' ↦ hv (h' ▸ huA2)
    simp only [sw2, sw3, r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hv3 : v = 3
    · subst hv3; simp [h23.symm, hA2_3.symm]
    · by_cases hv2 : v = 2
      · subst hv2; simp [hA2_A3, hA2_2.symm, hA2_3]
      · simp [hv3, hv2, hvA3, hvA2]
  have hsw2_Ψ2 : renameA sw2 Ψ2 = Ψc := by
    conv_rhs => rw [← renameA_zero Ψc]
    refine renameA_comp fun v _ ↦ ?_
    simp only [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
      rEval_zero]
    by_cases h1 : v = A + 2
    · subst h1; simp [hA2_2.symm]
    · by_cases h2 : v = 2
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hsw1_Ψc : renameA sw1 Ψc = Ψc := by
    conv_rhs => rw [← renameA_zero Ψc]
    refine renameA_ext fun v hv ↦ ?_
    have hv1 : v ≠ 1 := fun h' ↦ hv (h' ▸ hΨc_u1)
    have hvA1 : v ≠ A + 1 := fun h' ↦ hv (h' ▸ huA1)
    simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hv1,
      hvA1, rEval_zero]
  have hf3_Ψ32 : hasFreeA 3 Ψ32 = 0 := by
    have : (3 : PAM M) = rEval r32 (A + 3) := by
      simp [r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hA3_2,
        hA2_A3.symm, hA3_3]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA3
  have hf2_Ψ2 : hasFreeA 2 Ψ2 = 0 := by
    have : (2 : PAM M) = rEval sw2 (A + 2) := by
      simp [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA2
  have hc1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA (A + 3) (fAndA (foMemQA (A + 3) 0) Ψ32))
             (fExA 3 (fAndA (foMemQA 3 0) Ψ2))) := by
    have hs := ndProvA_ex_alphaSwap (A + 3) 3 (fAndA (foMemQA (A + 3) 0) Ψ32) (by
      simp [hasFreeA_and, hasFreeA_foMemQA, hf3_Ψ32, bOrA, bEqA, hA3_3.symm, h03.symm])
    rw [renameA_and, hsw3_Ψ32] at hs
    have hm : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw3 (foMemQA (A + 3) 0)) (foMemQA 3 0)) := by
      have h := ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw3 (A + 3) 0
      simpa only [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        ↓reduceIte, hA3_0.symm, h03] using h
    exact ndProvA_iffTrans hs (ndProvA_exCongr (ctxFreshA_zero 3)
      (ndProvA_andCongr hm (ndProvA_iffRefl _ 0 Ψ2)))
  have hc2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA (A + 2) (fAndA
                (fImpA (foMemQA (A + 2) (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψ2)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ2)) (foMemQA (A + 2) (A + 1)))))
             (fAllA 2 (fAndA
                (fImpA (foMemQA 2 (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 (A + 1)))))) := by
    have hs := ndProvA_all_alphaSwap (A + 2) 2
      (fAndA (fImpA (foMemQA (A + 2) (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψ2)))
             (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ2)) (foMemQA (A + 2) (A + 1)))) (by
        simp [hasFreeA_and, hasFreeA_imp, hasFreeA_ex, hasFreeA_foMemQA, hf2_Ψ2,
          bAndA, bNotA, bOrA, bEqA, hA2_2.symm, hA1_2.symm, h23, h02.symm])
    have h3ev : rEval sw2 3 = 3 := by
      simp [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA2_3.symm, h23.symm]
    have h0ev : rEval sw2 0 = 0 := by
      simp [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA2_0.symm, h02]
    rw [renameA_and, renameA_imp, renameA_imp, renameA_ex, h3ev, renameA_and, hsw2_Ψ2] at hs
    have hm1 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw2 (foMemQA (A + 2) (A + 1))) (foMemQA 2 (A + 1))) := by
      have h := ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw2 (A + 2) (A + 1)
      simpa only [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        ↓reduceIte, hA1_A2, hA1_2] using h
    have hm2 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw2 (foMemQA 3 0)) (foMemQA 3 0)) := by
      simpa only [h3ev, h0ev] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw2 3 0
    have hEx2 := ndProvA_exCongr (ctxFreshA_zero 3) (ndProvA_andCongr hm2 (ndProvA_iffRefl _ 0 Ψc))
    exact ndProvA_iffTrans hs (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_andCongr (ndProvA_impCongr hm1 hEx2) (ndProvA_impCongr hEx2 hm1)))
  have hc3 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA (A + 1) (fAllA 2 (fAndA
                (fImpA (foMemQA 2 (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 (A + 1))))))
             (fExA 1 (fAllA 2 (fAndA
                (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 1)))))) := by
    have hs := ndProvA_ex_alphaSwap (A + 1) 1
      (fAllA 2 (fAndA (fImpA (foMemQA 2 (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                      (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 (A + 1))))) (by
        simp [hasFreeA_all, hasFreeA_and, hasFreeA_imp, hasFreeA_ex, hasFreeA_foMemQA, hΨc_f1,
          bAndA, bNotA, bOrA, bEqA, h12, hA1_1.symm, h13, h01.symm])
    have h2ev : rEval sw1 2 = 2 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_2.symm, h12.symm]
    have h3ev : rEval sw1 3 = 3 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_3.symm, h13.symm]
    have h0ev : rEval sw1 0 = 0 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_0.symm, h01]
    rw [renameA_all, h2ev, renameA_and, renameA_imp, renameA_imp, renameA_ex, h3ev,
      renameA_and, hsw1_Ψc] at hs
    have hm1 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw1 (foMemQA 2 (A + 1))) (foMemQA 2 1)) := by
      have h := ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw1 2 (A + 1)
      simpa only [h2ev, sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
        swap1A, ↓reduceIte] using h
    have hm2 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw1 (foMemQA 3 0)) (foMemQA 3 0)) := by
      simpa only [h3ev, h0ev] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw1 3 0
    have hEx3 := ndProvA_exCongr (ctxFreshA_zero 3) (ndProvA_andCongr hm2 (ndProvA_iffRefl _ 0 Ψc))
    exact ndProvA_iffTrans hs (ndProvA_exCongr (ctxFreshA_zero 1)
      (ndProvA_allCongr (ctxFreshA_zero 2)
        (ndProvA_andCongr (ndProvA_impCongr hm1 hEx3) (ndProvA_impCongr hEx3 hm1))))
  have hStep1 := ndProvA_exCongr (ctxFreshA_zero (A + 1)) (ndProvA_allCongr (ctxFreshA_zero (A + 2))
    (ndProvA_andCongr (ndProvA_impCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA (A +
      2) (A + 1))) hc1)
      (ndProvA_impCongr hc1 (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA (A + 2) (A +
        1))))))
  exact ndProvA_iffTrans hStep1 (ndProvA_iffTrans (ndProvA_exCongr (ctxFreshA_zero (A +
    1)) hc2) hc3)

/-- **Internal Replacement under `(foBisimA, foMemQA)`**: for every predicate-free `φ : PAM M`. -/
theorem nd_repA (φ : PAM M) (hp : noPredA φ = 1) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxRepA φ)) := by
  rcases nd_rep_core_P_nonempty with ⟨d_core⟩
  let I := foBisimInterp M
  let B : ℕ := max d_core.varBound 30
  have hdB : d_core.varBound ≤ B := le_max_left _ _
  have hB30_nat : 30 ≤ B := le_max_right _ _
  let B' : PAM M := (B : PAM M)
  have hB30 : (30 : PAM M) ≤ B' := by simpa only [Nat.cast_ofNat] using natCast_le_iff.mpr hB30_nat
  let φ1 : PAM M := fAllA 1 φ
  have hp1 : noPredA φ1 = 1 := by simp [φ1, noPredA_all, hp]
  let Ψ₀ : PAM M := I.interpA φ1
  have hpΨ₀ : noPredA Ψ₀ = 1 := noPredA_foBisimInterp_interpA φ1 hp1
  let F : PAM M := max B' (freshVarA Ψ₀) + 1
  have hFB : B' < F := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
  have hFΨ₀ : freshVarA Ψ₀ ≤ F := le_trans (le_max_right _ _) (le_of_lt (lt_succ_self_pam _))
  let Ψc : PAM M := freshAlphaA F Ψ₀
  have hpΨc : noPredA Ψc = 1 := noPredA_freshAlphaA hpΨ₀
  have hΨ_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA Ψ₀ Ψc) :=
    ndProvA_freshAlpha paDef_cgb2AxNoPredA 0 F Ψ₀ hFΨ₀
  have hΨc_b : ∀ v : PAM M, v < F → hasBoundA v Ψc = 0 := fun _ hv ↦ hasBoundA_freshAlphaA_lt hv
  have hΨc_f1 : hasFreeA 1 Ψc = 0 := by
    rw [hasFreeA_freshAlphaA hFΨ₀]
    simp [Ψ₀, φ1, I.interpA_all, hasFreeA_all, bEqA, bNotA, bAndA]
  let A₀ : PAM M := max (freshVarA (foBisimA (M := M) 2 1))
    (max (freshVarA (foMemQA (M := M) 2 1)) (freshVarA (foMemQA (M := M) 3 0)))
  let A : PAM M := max (max (max F (freshVarA φ1)) (freshVarA Ψc)) A₀ + 1
  have hAF : F < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hAB : B' < A := lt_trans hFB hAF
  have hAφ1 : freshVarA φ1 < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hAΨc : freshVarA Ψc < A :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)
  have hAbis21 : freshVarA (foBisimA (M := M) 2 1) < A :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)
  have hAmem21 : freshVarA (foMemQA (M := M) 2 1) < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (lt_succ_self_pam _)
  have hAmem30 : freshVarA (foMemQA (M := M) 3 0) < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (lt_succ_self_pam _)
  let r : PAM M := rBlockSwapA B' 0 A
  have hr_lt : ∀ v : PAM M, v < B' → rEval r v = A + v := fun v hv ↦ by
    rw [rEval_rBlockSwapA, blockSwapA, ite_eq_left (by simpa only [zero_add] using le_of_lt hAB),
      ite_eq_left ⟨zero_le_pam v, by simpa only [zero_add] using hv⟩]
    have hv0 : v - 0 = v := by simpa only [add_zero] using add_sub_cancel_right_pam v 0
    rw [hv0]
  have hr_hi : ∀ v : PAM M, v < B' → rEval r (A + v) = v := fun v hv ↦ by
    have hlt := hr_lt v hv
    have hinv : rEval r (rEval r v) = v := by
      rw [rEval_rBlockSwapA, rEval_rBlockSwapA, blockSwapA_invol]
    rw [← hlt, hinv]
  have h0B : (0 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 30))
    hB30
  have h1B : (1 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 30))
    hB30
  have h2B : (2 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 30))
    hB30
  have h3B : (3 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 3 < 30))
    hB30
  have hb0c : hasBoundA 0 Ψc = 0 := hΨc_b 0 (lt_trans h0B hFB)
  have hb1c : hasBoundA 1 Ψc = 0 := hΨc_b 1 (lt_trans h1B hFB)
  have hb2c : hasBoundA 2 Ψc = 0 := hΨc_b 2 (lt_trans h2B hFB)
  have hb3c : hasBoundA 3 Ψc = 0 := hΨc_b 3 (lt_trans h3B hFB)
  have hΨc_u1 : usesVarA 1 Ψc = 0 := by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, hΨc_f1, hb1c]; simp [bOrA]
  let d₀ : PAM M := A + 3
  let h₀ : PAM M := A + 2
  let tmpl : PAM M := renameA r Ψc
  have hdh : d₀ ≠ h₀ := fun e ↦
    (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 3 ≠ 2) : (3 : PAM M)
      ≠ 2)
      ((add_left_inj_pam A).mp e)
  have hdB' : B' ≤ d₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 3)
  have hhB' : B' ≤ h₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 2)
  have hpt : noPredA tmpl = 1 := noPredA_renameA hpΨc
  have hbd : hasBoundA d₀ tmpl = 0 := by
    have : d₀ = rEval r 3 := (hr_lt 3 h3B).symm
    rw [this, hasBoundA_renameA]; exact hb3c
  have hbh : hasBoundA h₀ tmpl = 0 := by
    have : h₀ = rEval r 2 := (hr_lt 2 h2B).symm
    rw [this, hasBoundA_renameA]; exact hb2c
  have hTmpl : ∀ w : PAM M, w < B' → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0 := by
    intro w hw _ _
    have : w = rEval r (A + w) := (hr_hi w hw).symm
    rw [this, usesVarA_renameA]
    exact usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A w))
  -- Step 1: instantiate `d_core` via `(P)` (`ndp_to_ndProvA_instPred`) + `axPRawBound_sound`
  let d_bd := restrictBound_axPRaw d_core B hdB
  have hP_raw := ndp_to_ndProvA_instPred
    (AxA := fun ψ : PAM M ↦ NDProvA (CGB2AxNoPredA (M := M)) 0 ψ)
    (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const 0) (paFun_proj 0))
    (axPRawBound_sound hdB' hhB' hpt hTmpl)
    d_bd B (by rw [varBound_restrictBound_axPRaw]; exact hdB)
    (NDP.predLenOK_always d_bd) hdh hbd hbh hTmpl
  have hP0 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (instPredA 0 d₀ h₀ tmpl (foFormulaPToA (.imp repBisimCongrP (.imp repHsP
        (.ex 1 repBodyP))))) :=
    ndProvA_mapAx (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const 0) (paFun_proj 0))
      paDef_cgb2AxNoPredA (fun _ h ↦ h) (by simpa [ctxInstPredPToA] using hP_raw)
  -- Step 2: discharge `instPredA 0 d₀ h₀ tmpl (foFormulaPToA repBisimCongrP)`
  have hBisCongr := nd_repA_bisimCongr hB30 hAB hp1 hAφ1 hAΨc hΨ_iff hbd hbh hTmpl hr_hi
  -- Step 3: MP with `hBisCongr`
  rw [foFormulaPToA, instPredA_imp] at hP0
  have hP1 := ndProvA_impE hP0 hBisCongr
  have hP1_eq : instPredA 0 d₀ h₀ tmpl (foFormulaPToA (.imp repHsP (.ex 1 repBodyP))) =
      fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA (subst2A d₀ h₀ 3 2 tmpl) (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) (subst2A d₀ h₀ 3 2 tmpl))))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) (subst2A d₀ h₀ 3 2 tmpl))) (foMemQA 2 1))))) := by
    simp only [repHsP, repBodyP, repRsP, foFormulaPToA, foFormulaPToA_ex, foFormulaPToA_and,
      foFormulaPToA_toFormulaP, instPredA_imp, instPredA_all,
      instPredA_ex, instPredA_and, instPredA_foFormulaToA,
      instPredA_repPred]
    simp only [foFormulaToA_foBisim, foFormulaToA_foMemQ, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
  rw [hP1_eq] at hP1
  -- Step 4 & 5a: `substA 0 A` then `renameA r`
  have hP3 := nd_repA_step4_5a hB30 hAB hAΨc hAbis21 hAmem21 hAmem30 hb0c hb2c hb3c
    hbd hbh hTmpl hr_lt hr_hi hP1
  -- Step 5b: alpha-swap `A + 3 ↦ 3`, `A + 2 ↦ 2`, `A + 1 ↦ 1`
  have hAnt_iff := nd_repA_step5b_ant (lt_trans h3B hAB) hAΨc hΨc_f1 hΨc_u1
  have hCon_iff := nd_repA_step5b_con (lt_trans h3B hAB) hAΨc hΨc_f1 hΨc_u1
  have hP4 := ndProvA_impE (ndProvA_iffE1 (ndProvA_impCongr hAnt_iff hCon_iff)) hP3
  -- Step 5c: replace `Ψc` by `Ψ₀ = I.interpA (fAllA 1 φ)`
  have hΨ_back := ndProvA_iffSym hΨ_iff
  have hFin_iff : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA
        (fImpA
          (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψc (foBisimA 2 1)))))
          (fExA 1 (fAllA 2 (fAndA
            (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
            (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 1))))))
        (fImpA
          (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψ₀ (foBisimA 2 1)))))
          (fExA 1 (fAllA 2 (fAndA
            (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)))
            (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)) (foMemQA 2 1))))))) := by
    have hL := ndProvA_allCongr (ctxFreshA_zero 3) (ndProvA_exCongr (ctxFreshA_zero 1)
      (ndProvA_allCongr (ctxFreshA_zero 2)
        (ndProvA_impCongr hΨ_back (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foBisimA 2 1)))))
    have hRhs := ndProvA_exCongr (ctxFreshA_zero 3)
      (ndProvA_andCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 3 0)) hΨ_back)
    have hR := ndProvA_exCongr (ctxFreshA_zero 1) (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_andCongr
        (ndProvA_impCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)) hRhs)
        (ndProvA_impCongr hRhs (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)))))
    exact ndProvA_impCongr hL hR
  have hP5 := ndProvA_impE (ndProvA_iffE1 hFin_iff) hP4
  have hGoal : (foBisimInterp M).interpA (foAxRepA φ) =
      fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψ₀ (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)) (foMemQA 2 1))))) := by
    simp only [foAxRepA, foAxRepRhsA, FOInterpCode.interpA_imp, FOInterpCode.interpA_all,
      FOInterpCode.interpA_ex, FOInterpCode.interpA_and, FOInterpCode.interpA_eq,
      FOInterpCode.interpA_mem, foBisimInterp, Ψ₀, φ1, I]
  rwa [hGoal]

end RepInternal

/-! ## 6. Lifting Ext/Pow/Uni/Inf and Main `ZF → CGB2` Theorems -/

section MainLink4a

variable {M : Type} [PAStructure M] [PAModel M]

private theorem foFormulaToA_interp_bisim :
    ∀ φ : FOFormula,
      (foFormulaToA (φ.interp foBisim foMemQ) : PAM M) =
        (foBisimInterp M).interpA (foFormulaToA φ)
  | .bot => by simp [FOFormula.interp, foFormulaToA]
  | .eq x y => by
    simp [FOFormula.interp, foFormulaToA, foFormulaToA_foBisim, foBisimInterp]
  | .mem x y => by
    simp [FOFormula.interp, foFormulaToA, foFormulaToA_foMemQ, foBisimInterp]
  | .imp φ₁ φ₂ => by
    simp [FOFormula.interp, foFormulaToA, (foBisimInterp M).interpA_imp,
      foFormulaToA_interp_bisim φ₁, foFormulaToA_interp_bisim φ₂]
  | .all x φ₁ => by
    simp [FOFormula.interp, foFormulaToA, (foBisimInterp M).interpA_all,
      foFormulaToA_interp_bisim φ₁]

private theorem nd_extA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxExtA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_ext (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF ConjectureMachines.axExt) : PAM M) = foAxExtA M := by
    simp [ConjectureMachines.axExt, foAxExtA, foFormulaToA, fAndA, fNegA]
  rwa [heq] at d

private theorem nd_powA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxPowA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_pow SOps.sOpsKit (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF ConjectureMachines.axPow) : PAM M) = foAxPowA M := by
    simp [ConjectureMachines.axPow, foAxPowA, foFormulaToA, fExA, fNegA]
  rwa [heq] at d

private theorem nd_uniA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxUniA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_uni SOps.sOpsKit (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF ConjectureMachines.axUni) : PAM M) = foAxUniA M := by
    simp [ConjectureMachines.axUni, foAxUniA, foFormulaToA, fExA, fAndA, fNegA]
  rwa [heq] at d

private theorem nd_infA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxInfA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_inf SOps.sOpsKit (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF ConjectureMachines.axInf) : PAM M) = foAxInfA M := by
    simp [ConjectureMachines.axInf, ConjectureMachines.axInfSingleton, foAxInfA,
      foAxInfSingletonA, foFormulaToA, fExA, fAndA, fNegA]
  rwa [heq] at d

/-- `NDProvA` form: internal `ZF` inconsistency implies internal `C_NEQ + G_B2` refutation. -/
theorem mzfInconsistent_to_ndProvA_cgb2 (h : MZFInconsistent M) :
    NDProvA (CGB2AxA (M := M)) 0 (fBotA M) := by
  rcases h with ⟨n, c, d, ht, hlast⟩
  have hM : NDProvA (CGB2AxNoPredA (M := M)) 0
      ((foBisimInterp M).interpA (decodeZFA (mBeta c d n))) :=
    mzfProvable_interp_to_ndProvA paDef_cgb2AxNoPredA (foBisimInterp M)
      (fun v a b hva hvb ↦ by simp [foBisimInterp, hasFreeA_foBisimA, bOrA, bEqA, hva, hvb])
      (fun v a b hva hvb ↦ by simp [foBisimInterp, hasFreeA_foMemQA, bOrA, bEqA, hva, hvb])
      foBisimA_refl foBisimA_b7 foBisimA_trans foMemQA_congrL foMemQA_congrR
      nd_extA nd_repA nd_powA nd_uniA nd_infA ht n (le_refl n)
  rw [hlast, decodeZFA_mZfMem, (foBisimInterp M).interpA_mem] at hM
  have hall : NDProvA (CGB2AxNoPredA (M := M)) 0 (fAllA 0 (foMemQA 0 0)) :=
    ndProvA_allI (ctxFreshA_zero 0) hM
  have href_pure : ND CGB2Ax [] (.imp (.all 0 (foMemQ 0 0)) .bot) := by
    let kB := bisimKit SOps.sOpsKit
    refine ND.impI ?_
    refine ND.exE_free (fun χ hχ ↦ by
      cases hχ with
      | head => simp [FOFormula.hasFree, kB.hasFree_memQ, natEq]
      | tail _ ht => cases ht) rfl (nd_empty_ex (Γ := [.all 0 (foMemQ 0 0)]) 1) ?_
    have h11 : ND CGB2Ax [foEmpty 1, .all 0 (foMemQ 0 0)] (foMemQ 1 1) :=
      ND.allE_via_eq (x := 0) (y := 1) (.impI (kB.memQ_congr _ 0 1 0 1 ND.hyp0 ND.hyp0))
        (by rw [kB.hasFree_memQ]; simp [natEq]) ND.hyp1
    refine kB.memQ_elim _ 1 1 2 _
      (by simp [FOFormula.hasFree, hasFree_foEmpty, kB.hasFree_memQ, natEq])
      rfl (by decide) (by decide) h11 ?_
    refine foMemS_elim (w := 3)
      (by simp [FOFormula.hasFree, hasFree_foMemS, hasFree_foEmpty,
            kB.hasFree_bisim, kB.hasFree_memQ, natEq])
      rfl (by decide) (by decide) (ND.andEL ND.hyp0) ?_
    exact foEmpty_elim ND.hyp2 (ND.andER ND.hyp0)
  have href : NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (fAllA 0 (foMemQA 0 0)) (fBotA M)) := by
    have hd := nd_cgb2_to_ndProvA (M := M) href_pure
    simpa only [ctxToA, foFormulaToA, foFormulaToA_foMemQ, Nat.cast_zero] using hd
  have hbot : NDProvA (CGB2AxNoPredA (M := M)) 0 (fBotA M) := ndProvA_impE href hall
  exact ndProvA_mapAx paDef_cgb2AxNoPredA paDef_cgb2AxA
    (fun _ hax ↦ ndProvA_ax 0 (cgb2AxNoPredA_to_cgb2AxA hax)) hbot

/-- Headline theorem: internal `ZF` inconsistency implies `CInconsistentA (PAM M)`. -/
theorem mzfInconsistent_to_cInconsistentA (h : MZFInconsistent M) :
    ZfcIndependentTm.Sigma1.CInconsistentA (PAM M) :=
  ndProvA_cgb2_to_cInconsistentA (mzfInconsistent_to_ndProvA_cgb2 h)

end MainLink4a

end ConjectureMachines.Semantics.PA.Zf173
