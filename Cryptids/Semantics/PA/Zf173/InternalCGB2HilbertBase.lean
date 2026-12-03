/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalEngine
public import Cryptids.Semantics.PA.Zf173.CEnumSoundnessBase

/-!
# Internal `C_NEQ + G_B2` Hilbert Base (`InternalCGB2HilbertBase`)

Mirrors `Cryptids.Semantics.Zf173.CGB2Core` §1–§4.5 inside an arbitrary `PAM M`:
`PADefN` for `CProofA (PAM M)`, the Łukasiewicz engine and `CProofLP` contexts, quantifier
basics from `A16`/`A5'`/`A2`, conjunctions, `VM`/`A34Q`/`¬Core` extraction from the gated `G`,
the raw-code predicates `cPureMemA`/`cUsesVarA` with `codeA_induction`, vacuous quantification
`cProof_cVacQuant` and self-instantiation `cProof_cT` for pure-`{M'}` codes.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ZfcIndependentTm.Sigma1

/-! ## 1. `PADefN` for `CProofA (PAM M)` and Pure-`{I, M, Q, E, F}` Combinators -/

section CProofCombinators

variable {M : Type} [PAStructure M] [PAModel M]

private theorem pam_cast_0' : (0 : PAM M) = ((0 : ℕ) : PAM M) := by simp
private theorem pam_cast_1' : (1 : PAM M) = ((1 : ℕ) : PAM M) := by simp
private theorem pam_cast_2' : (2 : PAM M) = ((2 : ℕ) : PAM M) := by simp
private theorem pam_cast_3' : (3 : PAM M) = ((3 : ℕ) : PAM M) := by simp
private theorem pam_cast_4' : (4 : PAM M) = ((4 : ℕ) : PAM M) := by simp
private theorem pam_cast_5' : (5 : PAM M) = ((5 : ℕ) : PAM M) := by simp

private theorem pne_nat' {a b : ℕ} (h : a ≠ b) : ((a : ℕ) : PAM M) ≠ ((b : ℕ) : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem pne01' : (0 : PAM M) ≠ 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using pne_nat' (M := M) (by decide : 0 ≠ 1)
private theorem pne02' : (0 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 2)
private theorem pne03' : (0 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 3)
private theorem pne04' : (0 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 4)
private theorem pne05' : (0 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 5)
private theorem pne12' : (1 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 2)
private theorem pne13' : (1 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 3)
private theorem pne14' : (1 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 4)
private theorem pne15' : (1 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 5)
private theorem pne23' : (2 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 3)
private theorem pne24' : (2 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 4)
private theorem pne25' : (2 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 5)
private theorem pne34' : (3 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 3 ≠ 4)
private theorem pne35' : (3 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 3 ≠ 5)
private theorem pne45' : (4 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 4 ≠ 5)

private theorem fTag_absurd'' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem pam_1_le_3' : (1 : PAM M) ≤ 3 := by
  rw [pam_cast_1', pam_cast_3', natCast_le_iff]; decide

private theorem pam_2_le_3' : (2 : PAM M) ≤ 3 := by
  rw [pam_cast_2', pam_cast_3', natCast_le_iff]; decide

private theorem pam_le3_ne4' {t : PAM M} (h : t ≤ 3) (h4 : t = 4) : False := by
  rw [h4, pam_cast_4', pam_cast_3', natCast_le_iff] at h; omega

private theorem pam_le3_ne5' {t : PAM M} (h : t ≤ 3) (h5 : t = 5) : False := by
  rw [h5, pam_cast_5', pam_cast_3', natCast_le_iff] at h; omega

private theorem tag_cases_six'' {t : PAM M} (ht : t < 6) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
  have h5 : t ≤ 5 := lt_add_one_iff_le.mp (by simpa [show (6 : PAM M) = 5 + 1 by ring] using ht)
  rcases le_iff_lt_or_eq.mp h5 with hlt5 | rfl
  · have h4 : t ≤ 4 := lt_add_one_iff_le.mp (by simpa [show (5 : PAM M) = 4 + 1 by ring] using hlt5)
    rcases le_iff_lt_or_eq.mp h4 with hlt4 | rfl
    · have h3 : t ≤ 3 :=
        lt_add_one_iff_le.mp (by simpa [show (4 : PAM M) = 3 + 1 by ring] using hlt4)
      rcases le_iff_lt_or_eq.mp h3 with hlt3 | rfl
      · have h2 : t ≤ 2 :=
          lt_add_one_iff_le.mp (by simpa [show (3 : PAM M) = 2 + 1 by ring] using hlt3)
        rcases le_iff_lt_or_eq.mp h2 with hlt2 | rfl
        · have h1 : t ≤ 1 :=
            lt_add_one_iff_le.mp (by simpa [show (2 : PAM M) = 1 + 1 by ring] using hlt2)
          rcases le_iff_lt_or_eq.mp h1 with hlt1 | rfl
          · exact Or.inl (le_zero_iff_pam.mp (lt_add_one_iff_le.mp
              (by simpa only [zero_add] using hlt1)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ### `PAFunN` and `PADefN` for `cIA`, `cQA`, `cMA`, `cEA`, `CProofA` -/

theorem paFun_pairC {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ pairC (PAM M) (fa xs) (fb xs)) :=
  paFunN_congr (fun xs ↦ (pairC_pam_eq (fa xs) (fb xs)).symm) (paFun_mPair hb ha)

theorem paFun_cIA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cIA (PAM M) (fa xs) (fb xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hb)) (paFun_const 4))
  simp [cIA, ofNatA_pam]

theorem paFun_cQA {k : ℕ} {fx fa : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (ha : PAFunN k fa) :
    PAFunN k (fun xs ↦ cQA (PAM M) (fx xs) (fa xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hx)) (paFun_const 5))
  simp [cQA, ofNatA_pam]

theorem paFun_cMA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cMA (PAM M) (fa xs) (fb xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hb)) (paFun_const 6))
  simp [cMA, ofNatA_pam]

theorem paFun_cEA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cEA (PAM M) (fa xs) (fb xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hb)) (paFun_const 7))
  simp [cEA, ofNatA_pam]

theorem paFun_cFA (k : ℕ) : PAFunN k (fun _ : Fin k → PAM M ↦ cFA (PAM M)) := by
  simpa [cFA, ofNatA_pam] using paFun_const (M := M) 2

theorem paFun_cAxA16A {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxA16A (PAM M) (fa xs) (fd xs) (fh xs)) := by
  have hcF := paFun_cFA (M := M) k
  exact paFun_cIA (paFun_cQA hh (paFun_cIA (paFun_cIA (paFun_cQA hh ha) hcF) hd))
    (paFun_cIA (paFun_cIA (paFun_cQA hh hd) hcF) ha)

theorem paFun_cAxA2A {k : ℕ} {fd fh : (Fin k → PAM M) → PAM M}
    (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxA2A (PAM M) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cQA hh (paFun_cEA hd hh)) (paFun_cFA k)

theorem paFun_cAxA5'A {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxA5'A (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cQA hd (paFun_cQA ha hh)) (paFun_cQA ha (paFun_cQA hd hh))

theorem paFun_cAxA7A {k : ℕ} {fa fd fh fu : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) (hu : PAFunN k fu) :
    PAFunN k (fun xs ↦ cAxA7A (PAM M) (fa xs) (fd xs) (fh xs) (fu xs)) :=
  paFun_cIA (paFun_cIA (paFun_cIA ha hu) hd) (paFun_cIA (paFun_cIA hd ha) (paFun_cIA hh ha))

theorem paFun_cVMQA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cVMQA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cMA hd hh) (paFun_cQA ha (paFun_cMA hd hh))

theorem paFun_cA34QA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cA34QA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cIA (paFun_cQA ha (paFun_cIA (paFun_cMA ha hh) (paFun_cMA ha hd)))
    (paFun_cIA (paFun_cQA ha (paFun_cIA (paFun_cMA hh ha) (paFun_cMA hd ha))) (paFun_cFA k)))
    (paFun_cEA hd hh)

theorem paFun_cHBA {k : ℕ} {fa fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cHBA (PAM M) (fa xs) (fh xs)) :=
  paFun_cQA hh (paFun_cIA ha (paFun_cIA (paFun_cQA hh (paFun_cIA ha (paFun_cMA ha hh)))
    (paFun_cFA k)))

theorem paFun_cSubQA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cSubQA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA ha (paFun_cIA (paFun_cMA hh ha) (paFun_cMA hd ha))

theorem paFun_cHSA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cHSA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA hd (paFun_cIA ha (paFun_cIA (paFun_cQA hd (paFun_cIA (paFun_cSubQA ha hd hh)
    (paFun_cHBA ha hh))) (paFun_cFA k)))

theorem paFun_cHPA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cHPA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA hh (paFun_cIA (paFun_cHSA ha hd hh) (paFun_cMA ha hh))

theorem paFun_cCoreQA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cCoreQA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA ha (paFun_cIA (paFun_cHBA ha hh) (paFun_cIA (paFun_cHPA ha hd hh) (paFun_cFA k)))

theorem paFun_cAxGA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxGA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cIA (paFun_cVMQA ha hd hh) (paFun_cIA (paFun_cA34QA ha hd hh)
    (paFun_cCoreQA ha hd hh))) (paFun_cFA k)

theorem paDef_isCProofStepA {k : ℕ} {fa fb fi : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) (hi : PAFunN k fi) :
    PADefN k (fun xs ↦ IsCProofStepA (PAM M) (fa xs) (fb xs) (fi xs)) := by
  have hfs := paFun_mBeta ha hb hi
  have h0 : PADefN k (fun xs ↦ mBeta (fa xs) (fb xs) (fi xs) = 0) :=
    paDef_eq hfs (paFun_const 0)
  have htri : ∀ {g : PAM M → PAM M → PAM M → PAM M},
      (∀ {m : ℕ} {fa' fd' fh' : (Fin m → PAM M) → PAM M},
        PAFunN m fa' → PAFunN m fd' → PAFunN m fh' → PAFunN m (fun xs ↦
          g (fa' xs) (fd' xs) (fh' xs))) →
      PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
        ∃ a₀ d₀ h₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ s = g a₀ d₀ h₀) := by
    intro g hg
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken hfs))
    have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
        zs (Fin.last k).castSucc.castSucc ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        zs (Fin.last (k + 1)).castSucc ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        zs (Fin.last (k + 2)) ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) =
          g (zs (Fin.last k).castSucc.castSucc) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k +
            2)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw) (paDef_and (paDef_le p2 hsw)
        (paDef_eq hsw (hg p0 p1 p2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have h16 := htri (g := cAxA16A (PAM M)) (fun h1 h2 h3 ↦ paFun_cAxA16A h1 h2 h3)
  have h2 : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ d₀ h₀ : PAM M, d₀ ≤ s ∧ h₀ ≤ s ∧ s = cAxA2A (PAM M) d₀ h₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1))
    have hsw := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
          (fi (Fin.init (Fin.init zs)))
        zs (Fin.last k).castSucc ≤ s ∧ zs (Fin.last (k + 1)) ≤ s ∧
        s = cAxA2A (PAM M) (zs (Fin.last k).castSucc) (zs (Fin.last (k + 1)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw) (paDef_eq hsw (paFun_cAxA2A p0 p1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have h5 := htri (g := cAxA5'A (PAM M)) (fun h1 h2 h3 ↦ paFun_cAxA5'A h1 h2 h3)
  have h7 : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ a₀ d₀ h₀ u₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ u₀ ≤ d₀ ∧
        s = cAxA7A (PAM M) a₀ d₀ h₀ u₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc.castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2)).castSucc
    have p3 := paFun_proj (M := M) (Fin.last (k + 3))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken hfs)))
    have hbdy : PADefN (k + 4) (fun zs : Fin (k + 4) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
          (fb (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
          (fi (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
        zs (Fin.last k).castSucc.castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 1)).castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 2)).castSucc ≤ s ∧
        zs (Fin.last (k + 3)) ≤ zs (Fin.last (k + 1)).castSucc.castSucc ∧
        s = cAxA7A (PAM M) (zs (Fin.last k).castSucc.castSucc.castSucc)
          (zs (Fin.last (k + 1)).castSucc.castSucc) (zs (Fin.last (k + 2)).castSucc)
          (zs (Fin.last (k + 3)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw)
        (paDef_and (paDef_le p2 hsw) (paDef_and (paDef_le p3 p1)
          (paDef_eq hsw (paFun_cAxA7A p0 p1 p2 p3)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex (paDef_ex hbdy))))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hG : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ a₀ d₀ h₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
        s = cAxGA (PAM M) a₀ d₀ h₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken hfs))
    have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
          (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs))))
        zs (Fin.last k).castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 1)).castSucc ≤ s ∧
        zs (Fin.last (k + 2)) ≤ s ∧
        zs (Fin.last k).castSucc.castSucc ≠ zs (Fin.last (k + 1)).castSucc ∧
        zs (Fin.last k).castSucc.castSucc ≠ zs (Fin.last (k + 2)) ∧
        s = cAxGA (PAM M) (zs (Fin.last k).castSucc.castSucc) (zs (Fin.last (k + 1)).castSucc)
          (zs (Fin.last (k + 2)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw)
        (paDef_and (paDef_le p2 hsw) (paDef_and (paDef_not (paDef_eq p0 p1))
          (paDef_and (paDef_not (paDef_eq p0 p2))
            (paDef_eq hsw (paFun_cAxGA p0 p1 p2))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hmp : PADefN k (fun xs ↦ ∃ j₁ j₂ : PAM M, j₁ < fi xs ∧ j₂ < fi xs ∧
      mBeta (fa xs) (fb xs) j₁ =
        cIA (PAM M) (mBeta (fa xs) (fb xs) j₂) (mBeta (fa xs) (fb xs) (fi xs))) := by
    have pj1 := paFun_proj (M := M) (Fin.last k).castSucc
    have pj2 := paFun_proj (M := M) (Fin.last (k + 1))
    have hfa2 := paFun_weaken (paFun_weaken ha)
    have hfb2 := paFun_weaken (paFun_weaken hb)
    have hfi2 := paFun_weaken (paFun_weaken hi)
    have hfs2 := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        zs (Fin.last k).castSucc < fi (Fin.init (Fin.init zs)) ∧
        zs (Fin.last (k + 1)) < fi (Fin.init (Fin.init zs)) ∧
        mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs))) (zs (Fin.last k).castSucc)
          =
          cIA (PAM M) (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
            (zs (Fin.last (k + 1))))
            (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
              (fi (Fin.init (Fin.init zs))))) :=
      paDef_and (paDef_lt pj1 hfi2) (paDef_and (paDef_lt pj2 hfi2)
        (paDef_eq (paFun_mBeta hfa2 hfb2 pj1) (paFun_cIA (paFun_mBeta hfa2 hfb2 pj2) hfs2)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hgen : PADefN k (fun xs ↦ ∃ j d₀ : PAM M, j < fi xs ∧
      d₀ ≤ mBeta (fa xs) (fb xs) (fi xs) ∧
      mBeta (fa xs) (fb xs) (fi xs) = cQA (PAM M) d₀ (mBeta (fa xs) (fb xs) j)) := by
    have pj := paFun_proj (M := M) (Fin.last k).castSucc
    have pd := paFun_proj (M := M) (Fin.last (k + 1))
    have hfa2 := paFun_weaken (paFun_weaken ha)
    have hfb2 := paFun_weaken (paFun_weaken hb)
    have hfi2 := paFun_weaken (paFun_weaken hi)
    have hfs2 := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        zs (Fin.last k).castSucc < fi (Fin.init (Fin.init zs)) ∧
        zs (Fin.last (k + 1)) ≤
          mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
            (fi (Fin.init (Fin.init zs))) ∧
        mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
          (fi (Fin.init (Fin.init zs))) =
          cQA (PAM M) (zs (Fin.last (k + 1)))
            (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
              (zs (Fin.last k).castSucc))) :=
      paDef_and (paDef_lt pj hfi2) (paDef_and (paDef_le pd hfs2)
        (paDef_eq hfs2 (paFun_cQA pd (paFun_mBeta hfa2 hfb2 pj))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  refine paDefN_congr (fun xs ↦ ?_)
    (paDef_or h0 (paDef_or h16 (paDef_or h2 (paDef_or h5 (paDef_or h7 (paDef_or hG
      (paDef_or hmp hgen)))))))
  simp only [IsCProofStepA, betaA_pam_eq, zeroA_pam, leA_pam_iff, ltA_pam_iff]

theorem paDef_cProofA {k : ℕ} {fw : (Fin k → PAM M) → PAM M} (hw : PAFunN k fw) :
    PADefN k (fun xs ↦ CProofA (PAM M) (fw xs)) := by
  have pLen := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
  have pa := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
  have pb := paFun_proj (M := M) (Fin.last (k + 2))
  have pi := paFun_proj (M := M) (Fin.last (k + 3))
  have hsteps : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      ∀ i : PAM M, i ≤ zs (Fin.last k).castSucc.castSucc →
        IsCProofStepA (PAM M) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) i) := by
    refine paDefN_congr (fun zs ↦ ?_)
      (paDef_all (paDef_imp (paDef_le pi (paFun_weaken pLen))
        (paDef_isCProofStepA (paFun_weaken pa) (paFun_weaken pb) pi)))
    simp only [Fin.snoc_last, Fin.init_snoc]
  have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      (∀ i : PAM M, i ≤ zs (Fin.last k).castSucc.castSucc →
        IsCProofStepA (PAM M) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) i) ∧
      mBeta (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2)))
          (zs (Fin.last k).castSucc.castSucc) = fw (Fin.init (Fin.init (Fin.init zs)))) :=
    paDef_and hsteps (paDef_eq (paFun_mBeta pa pb pLen) (paFun_weaken (paFun_weaken
      (paFun_weaken hw))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  constructor
  · rintro ⟨len, a, b, hs, he⟩
    refine ⟨cPairA (PAM M) len (cPairA (PAM M) a b), ?_, ?_⟩
    · simp only [cFstA, cSndA, pa_cUnpair_cPair pam_models_PA, leA_pam_iff] at hs ⊢
      exact hs
    · simp only [cFstA, cSndA, pa_cUnpair_cPair pam_models_PA, betaA_pam_eq] at he ⊢
      exact he
  · rintro ⟨n, hs, he⟩
    refine ⟨cFstA (PAM M) n, cFstA (PAM M) (cSndA (PAM M) n), cSndA (PAM M) (cSndA (PAM M) n), ?_,
      ?_⟩
    · simpa [leA_pam_iff] using hs
    · simpa [betaA_pam_eq] using he

/-! ### Base Rules & Łukasiewicz Propositional Combinators in `CProofA (PAM M)` -/

theorem cProof_zero : CProofA (PAM M) (0 : PAM M) := by
  simpa [zeroA_pam] using cProofA_zero (pam_models_PA (M := M))

theorem cProof_axA16 (a d h : PAM M) : CProofA (PAM M) (cAxA16A (PAM M) a d h) :=
  cProofA_axA16 pam_models_PA a d h

theorem cProof_axA2 (d h : PAM M) : CProofA (PAM M) (cAxA2A (PAM M) d h) :=
  cProofA_axA2 pam_models_PA d h

theorem cProof_axA5' (a d h : PAM M) : CProofA (PAM M) (cAxA5'A (PAM M) a d h) :=
  cProofA_axA5' pam_models_PA a d h

theorem cProof_axA7 (a d h u : PAM M) (hu : u ≤ d) : CProofA (PAM M) (cAxA7A (PAM M) a d h u) :=
  cProofA_axA7 pam_models_PA ((leA_pam_iff u d).mpr hu)

theorem cProof_axG (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cAxGA (PAM M) a d h) :=
  cProofA_axG pam_models_PA had hah

theorem cProof_mp {a b : PAM M} (hab : CProofA (PAM M) (cIA (PAM M) a b)) (ha : CProofA (PAM M) a) :
    CProofA (PAM M) b :=
  cProofA_mp pam_models_PA hab ha

theorem cProof_gen (d : PAM M) {a : PAM M} (ha : CProofA (PAM M) a) :
    CProofA (PAM M) (cQA (PAM M) d a) :=
  cProofA_gen pam_models_PA d ha


theorem left_le_cIP (a b : PAM M) : a ≤ cIA (PAM M) a b :=
  (leA_pam_iff a _).mp (pa_left_le_cI pam_models_PA a b)

theorem right_le_cIP (a b : PAM M) : b ≤ cIA (PAM M) a b :=
  (leA_pam_iff b _).mp (pa_right_le_cI pam_models_PA a b)

theorem left_le_cQP (x a : PAM M) : x ≤ cQA (PAM M) x a :=
  (leA_pam_iff x _).mp (pa_left_le_cQ pam_models_PA x a)

theorem right_le_cQP (x a : PAM M) : a ≤ cQA (PAM M) x a :=
  (leA_pam_iff a _).mp (pa_right_le_cQ pam_models_PA x a)

theorem left_lt_cMP (a b : PAM M) : a < cMA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : a ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_left_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h5 : (0 : PAM M) < ofNatA (PAM M) 6 := by
    rw [ofNatA_pam, pam_cast_0', natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cMA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h5 with ⟨w, hw⟩
    exact ⟨w, by unfold cMA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem right_lt_cMP (a b : PAM M) : b < cMA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : b ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_right_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h5 : (0 : PAM M) < ofNatA (PAM M) 6 := by
    rw [ofNatA_pam, pam_cast_0', natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cMA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h5 with ⟨w, hw⟩
    exact ⟨w, by unfold cMA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem left_lt_cEP (a b : PAM M) : a < cEA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : a ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_left_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h3 : (0 : PAM M) < ofNatA (PAM M) 7 := by
    rw [ofNatA_pam, pam_cast_0', natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cEA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h3 with ⟨w, hw⟩
    exact ⟨w, by unfold cEA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem right_lt_cEP (a b : PAM M) : b < cEA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : b ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_right_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h3 : (0 : PAM M) < ofNatA (PAM M) 7 := by
    rw [ofNatA_pam, pam_cast_0', natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cEA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h3 with ⟨w, hw⟩
    exact ⟨w, by unfold cEA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem right_lt_cQP (x a : PAM M) : x < cQA (PAM M) x a := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : x ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_right_le_pairC pam_models_PA a x)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h2 : (0 : PAM M) < ofNatA (PAM M) 5 := by
    rw [ofNatA_pam, pam_cast_0', natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x)) (cQA (PAM M) x a) :=
    by
    rcases (ltA_pam_iff _ _).mpr h2 with ⟨w, hw⟩
    exact ⟨w, by unfold cQA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem body_lt_cQP (x a : PAM M) : a < cQA (PAM M) x a := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : a ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_left_le_pairC pam_models_PA a x)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h2 : (0 : PAM M) < ofNatA (PAM M) 5 := by
    rw [ofNatA_pam, pam_cast_0', natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x)) (cQA (PAM M) x a) :=
    by
    rcases (ltA_pam_iff _ _).mpr h2 with ⟨w, hw⟩
    exact ⟨w, by unfold cQA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

/-! ### Łukasiewicz Propositional Combinators -/

-- The 35-step condensed detachment derivation (`cluk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem cluk1 (v0 v1 v2 v3 : PAM M) (h0 : v1 ≤ v2) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M)
      (cIA (PAM M) v2 v0) (cIA (PAM M) v3 v0))) :=
  cProof_axA7 v0 v2 v3 v1 h0

private theorem cluk2 (v0 v1 v2 v3 v4 : PAM M) (h0 : v3 ≤ v0) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))
      (cIA (PAM M) v1 v3)) (cIA (PAM M) v4 (cIA (PAM M) v1 v3))) :=
  cProof_mp (cluk1 (cIA (PAM M) v1 v3) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1)) v4
    (le_trans (left_le_cIP v0 v1) (left_le_cIP _ _))) (cluk1 v1 v3 v0 v2 h0)

private theorem cluk3 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v2 ≤ v3) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M)
      (cIA (PAM M) v3 v1) (cIA (PAM M) v4 v1))) (cIA (PAM M) v5 (cIA (PAM M) (cIA (PAM M) v3 v1)
      (cIA (PAM M) v4 v1)))) :=
  cProof_mp (cluk1 (cIA (PAM M) (cIA (PAM M) v3 v1) (cIA (PAM M) v4 v1)) (cIA (PAM M) v1 v2)
    (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) v5
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk2 v3 v1 v4 v2 v0 h0)

private theorem cluk4 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v1)
      (cIA (PAM M) v3 v1))) :=
  cProof_mp (cluk3 (cIA (PAM M) v1 0) v1 v2 (cIA (PAM M) v1 v2) v3 v0 (right_le_cIP v1 v2))
    (cluk1 v1 0 (cIA (PAM M) v1 v2) v3 (zero_le_pam _))

private theorem cluk5 (v0 v1 v2 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v0) (cIA (PAM M) v2 v0)) :=
  cProof_mp (cluk4 0 v0 v1 v2) cProof_zero

private theorem cluk6 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v1 v2))
      (cIA (PAM M) v3 (cIA (PAM M) v1 v2))) :=
  cProof_mp (cluk1 (cIA (PAM M) v1 v2) v1 (cIA (PAM M) v0 v1) v3 (right_le_cIP v0 v1))
    (cluk5 v1 v2 v0)

private theorem cluk7 (v0 v1 v2 v3 v4 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2))
      (cIA (PAM M) v3 v1)) (cIA (PAM M) v4 (cIA (PAM M) v3 v1))) :=
  cProof_mp (cluk1 (cIA (PAM M) v3 v1) (cIA (PAM M) v1 v2) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) v4
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk6 v3 v1 v2 v0)

private theorem cluk8 (v0 v1 v2 v3 v4 v5 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M) v3
      (cIA (PAM M) v2 v4))) (cIA (PAM M) v5 (cIA (PAM M) v3 (cIA (PAM M) v2 v4)))) :=
  cProof_mp (cluk1 (cIA (PAM M) v3 (cIA (PAM M) v2 v4)) (cIA (PAM M) v1 v2) (cIA (PAM M) v0
    (cIA (PAM M) v1 v2)) v5
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk7 v3 v2 v4 v1 v0)

private theorem cluk9 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
      (cIA (PAM M) v2 v3))) :=
  cProof_mp (cluk8 (cIA (PAM M) v3 0) v1 v2 (cIA (PAM M) (cIA (PAM M) v1 v2) v3) v3 v0)
    (cluk1 v3 0 (cIA (PAM M) v1 v2) v2 (zero_le_pam _))

private theorem cluk10 (v0 v1 v2 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M) v1 v2)) :=
  cProof_mp (cluk9 0 v0 v1 v2) cProof_zero

private theorem cluk11 (v0 v1 v2 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))) :=
  cProof_mp (cluk10 (cIA (PAM M) v1 0) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1)))
    (cluk1 v1 0 v0 v2 (zero_le_pam _))

private theorem cluk12 (v0 v1 v2 v3 v4 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2)
      (cIA (PAM M) v3 v2)) v0) (cIA (PAM M) v4 v0)) :=
  cProof_mp (cluk1 v0 v1 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M) v3 v2)) v4
    (le_trans (le_trans (right_le_cIP v0 v1) (left_le_cIP _ _)) (left_le_cIP _ _)))
    (cluk11 (cIA (PAM M) v0 v1) v2 v3)

private theorem cluk13 (v0 v1 v2 v3 v4 v5 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) (cIA (PAM M)
      (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))) (cIA (PAM M) v5 (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3)))) :=
  cProof_mp (cluk1 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3)) v1
    (cIA (PAM M) v0 v1) v5
    (right_le_cIP v0 v1)) (cluk12 v1 v2 v3 v4 v0)

private theorem cluk14 (v0 v1 v2 v3 v4 v5 v6 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA
      (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))) (cIA (PAM M) v5 v1)) (cIA (PAM M) v6
      (cIA (PAM M) v5 v1))) :=
  cProof_mp (cluk1 (cIA (PAM M) v5 v1) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
    (cIA (PAM M) v4 v3))
    (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))) v6
    (right_le_cIP v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))))
      (cluk13 v5 v1 v2 v3 v4 v0)

private theorem cluk15 (v0 v1 v2 v3 v4 v5 v6 v7 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M) v3
      (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v4) v5) (cIA (PAM M) v6 v5))))
      (cIA (PAM M) v7 (cIA (PAM M) v3 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v4) v5)
        (cIA (PAM M) v6 v5))))) :=
  cProof_mp (cluk1 (cIA (PAM M) v3 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v4) v5)
    (cIA (PAM M) v6 v5))) (cIA (PAM M) v1 v2) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) v7
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk14 v3 v2 v4 v5 v6 v1 v0)

private theorem cluk16 (v0 v1 v2 v3 v4 v5 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2)
      (cIA (PAM M) v3 v4)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v5) v4)
      (cIA (PAM M) v3 v4)))) :=
  cProof_mp (cluk15 (cIA (PAM M) (cIA (PAM M) v3 v4) 0) v1 v2 (cIA (PAM M) (cIA (PAM M) v1 v2)
    (cIA (PAM M) v3 v4)) v5 v4 v3 v0)
    (cluk1 (cIA (PAM M) v3 v4) 0 (cIA (PAM M) v1 v2) (cIA (PAM M) (cIA (PAM M) v2 v5) v4)
      (zero_le_pam _))

private theorem cluk17 (v0 v1 v2 v3 v4 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v3)) (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) v1 v4) v3) (cIA (PAM M) v2 v3))) :=
  cProof_mp (cluk16 0 v0 v1 v2 v3 v4) cProof_zero

private theorem cluk18 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v3)) (cIA (PAM M)
      (cIA (PAM M) v0 v3) (cIA (PAM M) v2 v3))) :=
  cProof_mp (cluk17 (cIA (PAM M) v3 0) v0 (cIA (PAM M) v0 v3) (cIA (PAM M) v2 v3) v1)
    (cluk1 v3 0 v0 v2 (zero_le_pam _))

private theorem cluk19 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M) (cIA (PAM M)
      (cIA (PAM M) v0 v3) v2) (cIA (PAM M) v1 v2))) :=
  cProof_mp (cluk18 v0 v3 (cIA (PAM M) (cIA (PAM M) v0 v3) v2) (cIA (PAM M) v1 v2))
    (cluk11 (cIA (PAM M) v0 v3) v2 v1)

private theorem cluk20 (v0 v1 v2 v3 v4 : PAM M) (h0 : v1 ≤ v2) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v3)
      (cIA (PAM M) v4 v0)) (cIA (PAM M) (cIA (PAM M) v2 v0) (cIA (PAM M) v4 v0))) :=
  cProof_mp (cluk19 (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M) v2 v0) (cIA (PAM M) v4 v0) v3)
    (cluk1 v0 v1 v2 v4 h0)

private theorem cluk21 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v3 ≤ v0) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))
      (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v3) v0) v4))
      (cIA (PAM M) v5 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v3) v0) v4))) :=
  cProof_mp (cluk1 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v3) v0) v4) (cIA (PAM M) v2 v1)
    (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1)) v5
    (right_le_cIP (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))) (cluk20 v1 v3 v0 v4 v2 h0)

private theorem cluk22 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v3 ≤ cIA (PAM M) v4 v2) (h1 : v5 ≤ v4) :
    CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
      (cIA (PAM M) v4 v2)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v5) v4)
      (cIA (PAM M) v1 v2)))) :=
  cProof_mp (cluk21 (cIA (PAM M) v4 v2) (cIA (PAM M) v1 v2) (cIA (PAM M) (cIA (PAM M) v2 v5) v4) v3
    (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v5) v4) (cIA (PAM M) v1 v2)) v0 h0)
    (cluk21 v4 v2 v1 v5 (cIA (PAM M) v1 v2) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
      (cIA (PAM M) v4 v2)) h1)

private theorem cluk23 (v0 v1 v2 v3 v4 : PAM M) (h0 : v2 ≤ cIA (PAM M) v3 v1) (h1 : v4 ≤ v3) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2)
      (cIA (PAM M) v3 v1)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v4) v3)
      (cIA (PAM M) v0 v1))) :=
  cProof_mp (cluk22 0 v0 v1 v2 v3 v4 h0 h1) cProof_zero

private theorem cluk24 (v0 v1 v2 v3 v4 : PAM M) (h0 : v4 ≤ v0) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2)
      (cIA (PAM M) v3 v1)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v4) v0)
      (cIA (PAM M) v3 v1))) :=
  cProof_mp (cluk17 (cIA (PAM M) (cIA (PAM M) v3 v1) 0) (cIA (PAM M) v0 v1) (cIA (PAM M)
    (cIA (PAM M) v1 v4) v0) (cIA (PAM M) v3 v1) v2)
    (cluk23 v3 v1 0 v0 v4 (zero_le_pam _) h0)

private theorem cluk25 (v0 v1 v2 v3 : PAM M) (h0 : v2 ≤ v3) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v3) (cIA (PAM M)
      (cIA (PAM M) v3 v1) (cIA (PAM M) v0 v1))) :=
  cProof_mp (cluk24 v3 (cIA (PAM M) v0 v1) (cIA (PAM M) v0 v1) (cIA (PAM M) v3 v1) v2 h0) (cluk18 v3
    (cIA (PAM M) v0 v1) v0 v1)

private theorem cluk26 (v0 v1 : PAM M) : CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v1)) :=
  cProof_mp (cluk6 (cIA (PAM M) v1 0) v1 v1 v0) (cluk5 v1 0 v1)

theorem cProof_cId (a : PAM M) : CProofA (PAM M) (cIA (PAM M) a a) :=
  cProof_mp (cluk26 0 a) cProof_zero

private theorem cluk28 (v0 v1 v2 : PAM M) (h0 : v1 ≤ v2) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M)
      (cIA (PAM M) v2 v0) v0)) :=
  cProof_mp (cluk24 v2 v0 v0 (cIA (PAM M) v2 v0) v1 h0) (cProof_cId (cIA (PAM M)
    (cIA (PAM M) v2 v0) v0))

private theorem cluk29 (v0 v1 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) v1)) :=
  cProof_mp (cluk10 (cIA (PAM M) v1 0) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) v1)) (cluk28 v1 0 v0
    (zero_le_pam _))

private theorem cluk30 (v0 v1 v2 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) (cIA (PAM M)
    (cIA (PAM M) v0 v2) v1) v1)) :=
  cProof_mp (cluk18 v0 v2 (cIA (PAM M) (cIA (PAM M) v0 v2) v1) v1) (cluk29 (cIA (PAM M) v0 v2) v1)

private theorem cluk31 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) v0 v3) v1) v1)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v3) v1)
      v1)) :=
  cProof_mp (cluk30 (cIA (PAM M) v0 v1) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v3) v1) v1) v2)
    (cluk30 v0 v1 v3)

private theorem cluk32 (v0 v1 v2 v3 : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v2)
      v3) (cIA (PAM M) (cIA (PAM M) v0 v2) v3)) :=
  cProof_mp (cluk25 (cIA (PAM M) v0 v2) v3 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v2)
    (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v2) le_rfl) (cluk31 v0 v2 v3 v1)

theorem cProof_cB (a b c : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a b) (cIA (PAM M) (cIA (PAM M) b c)
      (cIA (PAM M) a c))) :=
  cProof_mp (cluk32 a c b (cIA (PAM M) (cIA (PAM M) b c) (cIA (PAM M) a c))) (cluk25 a c b b le_rfl)

theorem cProof_cPeirce (a b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) a b) a) a) :=
  cProof_mp (cluk30 a a b) (cProof_cId a)

theorem cProof_cK (a b : PAM M) : CProofA (PAM M) (cIA (PAM M) a (cIA (PAM M) b a)) :=
  cProof_mp (cluk10 (cIA (PAM M) 0 b) a (cIA (PAM M) b a)) (cluk10 0 b a)

theorem cProof_cComp {a b c : PAM M} (hab : CProofA (PAM M) (cIA (PAM M) a b))
    (hbc : CProofA (PAM M) (cIA (PAM M) b c)) : CProofA (PAM M) (cIA (PAM M) a c) :=
  cProof_mp (cProof_mp (cProof_cB a b c) hab) hbc

theorem cProof_cSwap (a b c : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) b c)) (cIA (PAM M) b
      (cIA (PAM M) a c))) :=
  cProof_cComp (cProof_cB a (cIA (PAM M) b c) c)
    (cProof_mp (cProof_cB b (cIA (PAM M) (cIA (PAM M) b c) c) (cIA (PAM M) a c)) (cluk29 b c))

theorem cProof_cB' (a b c : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) b c) (cIA (PAM M) (cIA (PAM M) a b)
      (cIA (PAM M) a c))) :=
  cProof_mp (cProof_cSwap (cIA (PAM M) a b) (cIA (PAM M) b c) (cIA (PAM M) a c)) (cProof_cB a b c)

theorem cProof_cContr (a b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) a b)) (cIA (PAM M) a b)) :=
  cProof_cComp (cProof_mp (cProof_cB (cIA (PAM M) (cIA (PAM M) a b) a) a (cIA (PAM M) a b))
    (cProof_cPeirce a b)) (cProof_cPeirce (cIA (PAM M) a b) a)

theorem cProof_cS (a b c : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) b c)) (cIA (PAM M) (cIA (PAM M) a b)
      (cIA (PAM M) a c))) :=
  cProof_cComp
    (cProof_mp (cProof_cB' a (cIA (PAM M) b c) (cIA (PAM M) (cIA (PAM M) a b) (cIA (PAM M) a c)))
      (cProof_cB' a b c))
    (cProof_cComp (cProof_cSwap a (cIA (PAM M) a b) (cIA (PAM M) a c))
      (cProof_mp (cProof_cB' (cIA (PAM M) a b) (cIA (PAM M) a (cIA (PAM M) a c)) (cIA (PAM M) a c))
        (cProof_cContr a c)))

theorem cProof_cExFalso (x : PAM M) : CProofA (PAM M) (cIA (PAM M) (cFA (PAM M)) x) := by
  let T := cIA (PAM M) (cFA (PAM M)) (cFA (PAM M))
  have h1 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) 0 x) (cFA (PAM M))) T) :=
    cProof_mp (cProof_cK T _) (cProof_cId (cFA (PAM M)))
  have h2 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) 0 T) (cFA (PAM M))) x) :=
    cProof_mp (cProof_axA16 x T 0) (cProof_gen 0 h1)
  exact cProof_cComp (cProof_cK (cFA (PAM M)) (cQA (PAM M) 0 T)) h2


theorem cProof_cDne (x : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) x (cFA (PAM M))) (cFA (PAM M))) x) :=
  cProof_cComp (cProof_mp (cProof_cB' (cIA (PAM M) x (cFA (PAM M))) (cFA (PAM M)) x)
    (cProof_cExFalso x)) (cProof_cPeirce x (cFA (PAM M)))

/-! ### Standard-List Context Helpers `CProofLP` (for Fixed Short Derivations) -/

noncomputable def cImpListP : List (PAM M) → PAM M → PAM M
  | [], φ => φ
  | a :: L, φ => cIA (PAM M) a (cImpListP L φ)

abbrev CProofLP (L : List (PAM M)) (φ : PAM M) : Prop :=
  CProofA (PAM M) (cImpListP L φ)

theorem cProofLP_of_proof {L : List (PAM M)} {φ : PAM M} (h : CProofA (PAM M) φ) :
    CProofLP L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact cProof_mp (cProof_cK _ a) ih

theorem cProofLP_head (a : PAM M) (L : List (PAM M)) : CProofLP (a :: L) a := by
  induction L with
  | nil => exact cProof_cId a
  | cons b L ih => exact cProof_mp (cProof_cSwap b a (cImpListP L a)) (cProof_mp (cProof_cK _ b) ih)

theorem cProofLP_tail {a : PAM M} {L : List (PAM M)} {φ : PAM M} (h : CProofLP L φ) :
    CProofLP (a :: L) φ :=
  cProof_mp (cProof_cK _ a) h

theorem cProofLP_mem {L : List (PAM M)} {φ : PAM M} (h : φ ∈ L) : CProofLP L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact cProofLP_head φ L
    | tail _ hmem => exact cProofLP_tail (ih hmem)

private theorem cImpListP_mp (L : List (PAM M)) (a b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cImpListP L (cIA (PAM M) a b)) (cIA (PAM M) (cImpListP L a)
      (cImpListP L b))) := by
  induction L with
  | nil => exact cProof_cId (cIA (PAM M) a b)
  | cons y L ih =>
    exact cProof_cComp (cProof_mp (cProof_cB' y _ _) ih) (cProof_cS y (cImpListP L a)
      (cImpListP L b))

theorem cProofLP_mp {L : List (PAM M)} {a b : PAM M}
    (h1 : CProofLP L (cIA (PAM M) a b)) (h2 : CProofLP L a) : CProofLP L b :=
  cProof_mp (cProof_mp (cImpListP_mp L a b) h1) h2

private theorem cImpListP_push_in (a : PAM M) (L : List (PAM M)) (b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cImpListP L b)) (cImpListP L (cIA (PAM M) a b))) :=
      by
  induction L with
  | nil => exact cProof_cId (cIA (PAM M) a b)
  | cons x L ih =>
    exact cProof_cComp (cProof_cSwap a x (cImpListP L b)) (cProof_mp (cProof_cB' x _ _) ih)

theorem cProofLP_imp_intro {L : List (PAM M)} {a b : PAM M} (h : CProofLP (a :: L) b) :
    CProofLP L (cIA (PAM M) a b) :=
  cProof_mp (cImpListP_push_in a L b) h

theorem cProofLP_imp_elim {L : List (PAM M)} {a b : PAM M} (h : CProofLP L (cIA (PAM M) a b)) :
    CProofLP (a :: L) b :=
  cProofLP_mp (cProofLP_tail h) (cProofLP_head a L)

/-! ### Quantifier basics from `A16`, `A5'`, `A2` (`CGB2Core` §4.1) -/

theorem cProof_cAxA16 (a d h : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d a)
      (cFA (PAM M))) h))
      (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d h) (cFA (PAM M))) a)) :=
  cProof_axA16 a h d

theorem cProof_cAxA6 (d h : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) d h)
      (cFA (PAM M)))) (cFA (PAM M))) h) :=
  cProof_mp (cProof_cAxA16 h d (cIA (PAM M) (cQA (PAM M) d h) (cFA (PAM M))))
    (cProof_gen d (cProof_cId (cIA (PAM M) (cQA (PAM M) d h) (cFA (PAM M)))))

theorem cProof_cRM (d X Y : PAM M) (hXY : CProofA (PAM M) (cIA (PAM M) X Y)) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) d X) (cQA (PAM M) d Y)) := by
  let arg := cIA (PAM M) (cQA (PAM M) d X) (cFA (PAM M))
  have hst1 := cProof_cComp (cProof_cAxA6 d X) hXY
  have hcontra := cProof_mp (cProof_cAxA16 arg d Y) (cProof_gen d hst1)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne
    (cQA (PAM M) d Y)))
    (cProofLP_imp_intro ?_))
  exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hcontra) (cProofLP_head _ _))
    (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cProof_cAxA1 (a d h : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) d a) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h))
      (cQA (PAM M) d h))) := by
  let arg :=
    cIA (PAM M) (cQA (PAM M) d a) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M)))
  have ht1 :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cFA (PAM M))) (cQA (PAM M) d (cIA (PAM M)
    (cQA (PAM M) d a) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne _))
      (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof (cProof_cAxA6 d a)) (cProofLP_head _ _))
  have hrm1 :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) d a) (cFA (PAM M))))
    (cQA (PAM M) d arg)) := by
    refine cProof_cRM d (cIA (PAM M) (cQA (PAM M) d a) (cFA (PAM M))) arg ?_
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (a := cQA (PAM M) d a)
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 := cProof_cComp ht1 hrm1
  have ht3 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) a h) (cFA (PAM M)))
      (cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne _))
      (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof (cProof_cAxA6 d (cIA (PAM M) a h))) (cProofLP_head _ _))
  have hrm2 := cProof_cRM d (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M))) arg
    (cProof_cK (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M))) (cQA (PAM M) d a))
  have hbr2 := cProof_cComp ht3 hrm2
  have hant : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d arg) (cFA (PAM M))) h) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ ?_
    have ha : CProofLP [cIA (PAM M) (cQA (PAM M) d arg) (cFA (PAM M))] a :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne a))
        (cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
          (cProofLP_mp (cProofLP_of_proof hbr1) (cProofLP_head _ _))))
    have hah : CProofLP [cIA (PAM M) (cQA (PAM M) d arg) (cFA (PAM M))] (cIA (PAM M) a h) :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne (cIA (PAM M) a h)))
        (cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
          (cProofLP_mp (cProofLP_of_proof hbr2) (cProofLP_head _ _))))
    exact cProofLP_mp hah ha
  have hr0 := cProof_mp (cProof_cAxA16 arg d h) (cProof_gen d hant)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro
    (cProofLP_mp (cProofLP_of_proof (cProof_cDne (cQA (PAM M) d h))) (cProofLP_imp_intro ?_)))
  exact cProofLP_mp
    (cProofLP_mp (cProofLP_mp (cProofLP_of_proof hr0) (cProofLP_head _ _))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cProofLP_gen_list (d : PAM M) {L : List (PAM M)} {φ : PAM M} (h : CProofLP L φ) :
    CProofLP (L.map (cQA (PAM M) d)) (cQA (PAM M) d φ) := by
  induction L generalizing φ with
  | nil => exact cProof_gen d h
  | cons a _ ih =>
    have h1 := ih (cProofLP_imp_intro h)
    exact cProofLP_imp_elim
      (cProofLP_mp (cProofLP_of_proof (cProof_mp (cProof_cSwap (cQA (PAM M) d a)
        (cQA (PAM M) d (cIA (PAM M) a φ)) (cQA (PAM M) d φ)) (cProof_cAxA1 a d φ))) h1)

/-- Discharge a `cQA v`-mapped context whose members are all vacuous in `v`. -/
theorem cProofLP_discharge (v : PAM M) : ∀ (L : List (PAM M)) (ψ : PAM M),
    (∀ c ∈ L, CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) v c))) →
    CProofLP (L.map (cQA (PAM M) v)) ψ → CProofLP L ψ
  | [], _, _, h => h
  | a :: L, ψ, hL, h => by
    have h1 : CProofLP L (cIA (PAM M) (cQA (PAM M) v a) ψ) :=
      cProofLP_discharge v L _ (fun c hc ↦ hL c (List.Mem.tail _ hc)) (cProofLP_imp_intro h)
    exact cProofLP_mp (cProofLP_tail h1)
      (cProofLP_mp (cProofLP_of_proof (hL a (List.Mem.head _))) (cProofLP_head a L))

/-- Generalization over a context that is vacuous in the generalized variable. -/
theorem cProofLP_gen_vac (v : PAM M) {L : List (PAM M)} {φ : PAM M}
    (hL : ∀ c ∈ L, CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) v c))) (h : CProofLP L φ) :
    CProofLP L (cQA (PAM M) v φ) :=
  cProofLP_discharge v L _ hL (cProofLP_gen_list v h)

theorem cProof_cDomainD (x : PAM M) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cFA (PAM M))) (cFA (PAM M))) :=
  cProof_cComp (cProof_cRM x (cFA (PAM M)) (cEA (PAM M) 0 x) (cProof_cExFalso (cEA (PAM M) 0 x)))
    (cProof_axA2 0 x)

theorem cProofLP_mono {L₁ L₂ : List (PAM M)} {φ : PAM M} (hsub : ∀ x ∈ L₁, x ∈ L₂)
    (h : CProofLP L₁ φ) : CProofLP L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact cProofLP_of_proof h
  | cons a L₁ ih =>
    have h1 : CProofLP L₂ (cIA (PAM M) a φ) :=
      ih (fun x hx ↦ hsub x (List.Mem.tail a hx)) (cProofLP_imp_intro h)
    exact cProofLP_mp h1 (cProofLP_mem (hsub a (List.Mem.head _)))

/-- Double-negation introduction `x → ¬¬x`. -/
theorem cProof_cDni (x : PAM M) :
    CProofA (PAM M) (cIA (PAM M) x (cIA (PAM M) (cIA (PAM M) x (cFA (PAM M))) (cFA (PAM M)))) :=
  cluk29 x (cFA (PAM M))

/-! ### Conjunction combinators (`cAndA a b := ¬(a → ¬b)`, `CGB2Core` §4.2) -/

/-- Coded conjunction `a ∧ b := ¬(a → ¬b)`. -/
noncomputable def cAndA (a b : PAM M) : PAM M :=
  cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) b (cFA (PAM M)))) (cFA (PAM M))

/-- Coded biconditional `a ↔ b`. -/
noncomputable def cIffA (a b : PAM M) : PAM M :=
  cAndA (cIA (PAM M) a b) (cIA (PAM M) b a)

theorem paFun_cAndA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cAndA (fa xs) (fb xs)) :=
  paFun_cIA (paFun_cIA ha (paFun_cIA hb (paFun_cFA k))) (paFun_cFA k)

theorem paFun_cIffA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cIffA (fa xs) (fb xs)) :=
  paFun_cAndA (paFun_cIA ha hb) (paFun_cIA hb ha)

theorem cProof_cAnd_intro {L : List (PAM M)} {a b : PAM M}
    (ha : CProofLP L a) (hb : CProofLP L b) : CProofLP L (cAndA a b) :=
  cProofLP_imp_intro (cProofLP_mp (cProofLP_mp (cProofLP_head _ _) (cProofLP_tail ha))
    (cProofLP_tail hb))

theorem cProof_cAnd_left {L : List (PAM M)} {a b : PAM M} (h : CProofLP L (cAndA a b)) :
    CProofLP L a :=
  cProofLP_mp (cProofLP_of_proof (cProof_cDne a))
    (cProofLP_imp_intro (cProofLP_mp (cProofLP_tail h)
      (cProofLP_imp_intro (cProofLP_mp (cProofLP_of_proof (cProof_cExFalso (cIA (PAM M) b (cFA
        (PAM M)))))
        (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) (cProofLP_head _ _))))))

theorem cProof_cAnd_right {L : List (PAM M)} {a b : PAM M} (h : CProofLP L (cAndA a b)) :
    CProofLP L b :=
  cProofLP_mp (cProofLP_of_proof (cProof_cDne b))
    (cProofLP_imp_intro (cProofLP_mp (cProofLP_tail h)
      (cProofLP_imp_intro (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))))

theorem cProof_cAnd_elimL (a b : PAM M) : CProofA (PAM M) (cIA (PAM M) (cAndA a b) a) :=
  @cProofLP_imp_intro M _ _ [] (cAndA a b) a (cProof_cAnd_left (b := b) (cProofLP_head (cAndA a b)
    []))

theorem cProof_cAnd_elimR (a b : PAM M) : CProofA (PAM M) (cIA (PAM M) (cAndA a b) b) :=
  @cProofLP_imp_intro M _ _ [] (cAndA a b) b (cProof_cAnd_right (a := a) (cProofLP_head (cAndA a b)
    []))

theorem cProof_cAnd_intro2 (a b : PAM M) :
    CProofA (PAM M) (cIA (PAM M) a (cIA (PAM M) b (cAndA a b))) :=
  @cProofLP_imp_intro M _ _ [] a _ (cProofLP_imp_intro (cProof_cAnd_intro
    (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) (cProofLP_head b [a])))

/-! ### Extraction of `VM`, `A34Q`, and `¬Core` from the gated `G` (`CGB2Core` §4.3) -/

theorem cProof_cVM (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cMA (PAM M) d h) (cQA (PAM M) a (cMA (PAM M) d h))) := by
  let VM := cVMQA (PAM M) a d h
  let R := cIA (PAM M) (cA34QA (PAM M) a d h) (cCoreQA (PAM M) a d h)
  have hG : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) VM R) (cFA (PAM M))) :=
    cProof_axG a d h had hah
  have h1 := cProof_mp (cProof_cB' VM (cFA (PAM M)) R) (cProof_cExFalso R)
  exact cProof_mp (cProof_cDne VM) (cProof_cComp h1 hG)

theorem cProof_cA34Q (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cA34QA (PAM M) a d h) := by
  let VM := cVMQA (PAM M) a d h
  let A := cA34QA (PAM M) a d h
  let H := cCoreQA (PAM M) a d h
  have hG : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) VM (cIA (PAM M) A H)) (cFA (PAM M))) :=
    cProof_axG a d h had hah
  have h1 := cProof_cComp (cProof_mp (cProof_cB' A (cFA (PAM M)) H) (cProof_cExFalso H))
    (cProof_cK (cIA (PAM M) A H) VM)
  exact cProof_mp (cProof_cDne A) (cProof_cComp h1 hG)

theorem cProof_cHull (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cCoreQA (PAM M) a d h) (cFA (PAM M))) := by
  let VM := cVMQA (PAM M) a d h
  let A := cA34QA (PAM M) a d h
  let H := cCoreQA (PAM M) a d h
  have hG : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) VM (cIA (PAM M) A H)) (cFA (PAM M))) :=
    cProof_axG a d h had hah
  have h1 := cProof_cComp (cProof_cK H A) (cProof_cK (cIA (PAM M) A H) VM)
  exact cProof_cComp h1 hG

end CProofCombinators

/-! ## 2. Raw-Code Predicates `cPureMemA`, `cUsesVarA` and Code Induction -/

section RawCodes

variable {M : Type} [PAStructure M] [PAModel M]

private theorem rc_fstC_pam_eq (z : PAM M) : fstC (PAM M) z = (mUnpair z).2 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).2

private theorem rc_sndC_pam_eq (z : PAM M) : sndC (PAM M) z = (mUnpair z).1 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).1

private theorem rc_paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_fstC_pam_eq (f xs)).symm) (paFun_mUnpair_snd hf)

private theorem rc_paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_sndC_pam_eq (f xs)).symm) (paFun_mUnpair_fst hf)

private theorem rc_fstC_pairC (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

private theorem rc_sndC_pairC (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

private theorem rc_fstC_le (z : PAM M) : fstC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_fstC_le pam_models_PA z)

private theorem rc_sndC_le (z : PAM M) : sndC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_sndC_le pam_models_PA z)

private theorem rc_le_four_mul_self (x : PAM M) : x ≤ 4 * x := by
  have h : x * 1 ≤ x * 4 := by
    have h14 : (1 : PAM M) ≤ (4 : PAM M) := by
      simpa using natCast_le_iff.mpr (by decide : 1 ≤ 4)
    rcases h14 with ⟨d, hd⟩
    refine ⟨x * d, ?_⟩
    rw [← hd]; ring
  simpa [mul_one, mul_comm] using h

private theorem rc_mul_four_le_of_div4 (c : PAM M) : 4 * (c / 4) ≤ c := by
  have hdm := div_add_mod_pam c (4 : PAM M)
  have hle : 4 * (c / 4) ≤ 4 * (c / 4) + c % 4 := le_add_right_pam (4 * (c / 4)) (c % 4)
  rwa [hdm] at hle

private theorem rc_sub4_lt_self {c : PAM M} (hc : 4 ≤ c) : c - 4 < c := by
  have hadd : 4 + (c - 4) = c := add_sub_of_le_pam hc
  have hlt : c - 4 < c - 4 + 4 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff.mpr (by decide : 0 < 4)) (c - 4)
  calc c - 4 < c - 4 + 4 := hlt
    _ = 4 + (c - 4) := add_comm _ _
    _ = c := hadd

private theorem rc_sub4_div4_lt {c : PAM M} (hc : 4 ≤ c) : (c - 4) / 4 < c :=
  lt_of_le_of_lt (le_trans (rc_le_four_mul_self _) (rc_mul_four_le_of_div4 _)) (rc_sub4_lt_self hc)

theorem fstC_sub4_ltR {c : PAM M} (hc : 4 ≤ c) : fstC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (rc_fstC_le _) (rc_sub4_div4_lt hc)

theorem sndC_sub4_ltR {c : PAM M} (hc : 4 ≤ c) : sndC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (rc_sndC_le _) (rc_sub4_div4_lt hc)

private theorem rc_mod4_cases (c : PAM M) :
    c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by
  have h4pos : (0 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 0 < 4)
  have hlt : c % 4 < (4 : PAM M) := mod_lt_pam c h4pos
  by_cases h0 : c % 4 = 0
  · exact Or.inl h0
  · have h1le : (1 : PAM M) ≤ c % 4 := by
      have hpos : 0 < c % 4 := lt_of_le_of_ne (zero_le_pam _) (Ne.symm h0)
      rcases hpos with ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; ring⟩
    by_cases h1 : c % 4 = 1
    · exact Or.inr (Or.inl h1)
    · have h2le : (2 : PAM M) ≤ c % 4 := by
        have hlt1 : (1 : PAM M) < c % 4 := lt_of_le_of_ne h1le (Ne.symm h1)
        rcases hlt1 with ⟨k, hk⟩
        exact ⟨k, by rw [← hk]; ring⟩
      by_cases h2 : c % 4 = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · have h3le : (3 : PAM M) ≤ c % 4 := by
          have hlt2 : (2 : PAM M) < c % 4 := lt_of_le_of_ne h2le (Ne.symm h2)
          rcases hlt2 with ⟨k, hk⟩
          exact ⟨k, by rw [← hk]; ring⟩
        have hlt3 : c % 4 < (3 : PAM M) + 1 := by
          simpa [show (3 : PAM M) + 1 = 4 by ring] using hlt
        exact Or.inr (Or.inr (Or.inr (le_antisymm (lt_add_one_iff_le.mp hlt3) h3le)))

private theorem rc_mod4_ne {a b : ℕ} (hab : a ≠ b) {x : PAM M}
    (ha : x = (a : PAM M)) (hb : x = (b : PAM M)) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem rc_code_div_mod {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact (div_mod_eq_iff (a := 4 * p + r) (b := 4) (q := p) (r := r) hr).mpr rfl

theorem cIA_pam_eqR (a b : PAM M) : cIA (PAM M) a b = 4 * pairC (PAM M) a b + 4 := by
  simp [cIA, ofNatA_pam]

theorem cQA_pam_eqR (x a : PAM M) : cQA (PAM M) x a = 4 * pairC (PAM M) a x + 5 := by
  simp [cQA, ofNatA_pam]

theorem cMA_pam_eqR (x y : PAM M) : cMA (PAM M) x y = 4 * pairC (PAM M) x y + 6 := by
  simp [cMA, ofNatA_pam]

theorem cEA_pam_eqR (x y : PAM M) : cEA (PAM M) x y = 4 * pairC (PAM M) x y + 7 := by
  simp [cEA, ofNatA_pam]

theorem cFA_pam_eqR : cFA (PAM M) = (2 : PAM M) := by
  simp [cFA, ofNatA_pam]

private theorem rc_lt4 (n : ℕ) (h : n < 4) : ((n : ℕ) : PAM M) < 4 := by
  simpa using natCast_lt_iff (M := M).mpr h

private theorem rc_dec_cI (a b : PAM M) :
    4 ≤ cIA (PAM M) a b ∧ (cIA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cIA (PAM M) a b - 4) % 4 = 0 :=
  rc_code_div_mod (by rw [cIA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 0 (by decide))

private theorem rc_dec_cQ (x a : PAM M) :
    4 ≤ cQA (PAM M) x a ∧ (cQA (PAM M) x a - 4) / 4 = pairC (PAM M) a x ∧
      (cQA (PAM M) x a - 4) % 4 = 1 :=
  rc_code_div_mod (by rw [cQA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 1 (by decide))

private theorem rc_dec_cM (a b : PAM M) :
    4 ≤ cMA (PAM M) a b ∧ (cMA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cMA (PAM M) a b - 4) % 4 = 2 :=
  rc_code_div_mod (by rw [cMA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 2 (by decide))

private theorem rc_dec_cE (a b : PAM M) :
    4 ≤ cEA (PAM M) a b ∧ (cEA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cEA (PAM M) a b - 4) % 4 = 3 :=
  rc_code_div_mod (by rw [cEA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 3 (by decide))

/-- Every code `≥ 4` is exactly one of `cIA`, `cQA`, `cMA`, `cEA` of its unpaired components. -/
theorem code_casesA {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 ∧ c = cIA (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))) ∨
    ((c - 4) % 4 = 1 ∧ c = cQA (PAM M) (sndC (PAM M) ((c - 4) / 4)) (fstC (PAM M) ((c - 4) / 4))) ∨
    ((c - 4) % 4 = 2 ∧ c = cMA (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))) ∨
    ((c - 4) % 4 = 3 ∧ c = cEA (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))) :=
      by
  have hre : pairC (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4)) =
    (c - 4) / 4 :=
    pa_pairC_unpairC pam_models_PA _
  have hdm : 4 * ((c - 4) / 4) + (c - 4) % 4 = c - 4 := div_add_mod_pam (c - 4) 4
  have hc' : c - 4 + 4 = c := by rw [add_comm]; exact add_sub_of_le_pam hc
  have hcq : c = 4 * ((c - 4) / 4) + (c - 4) % 4 + 4 := by
    calc c = c - 4 + 4 := hc'.symm
      _ = 4 * ((c - 4) / 4) + (c - 4) % 4 + 4 := by rw [hdm]
  rcases rc_mod4_cases (c - 4) with h0 | h1 | h2 | h3
  · refine Or.inl ⟨h0, ?_⟩
    rw [cIA_pam_eqR, hre]
    rw [h0] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    rw [cQA_pam_eqR, hre]
    rw [h1] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)
  · refine Or.inr (Or.inr (Or.inl ⟨h2, ?_⟩))
    rw [cMA_pam_eqR, hre]
    rw [h2] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_⟩))
    rw [cEA_pam_eqR, hre]
    rw [h3] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)

/-- Structural induction over codes (atoms `< 4` and the four tags), for definable predicates. -/
theorem codeA_induction {P : PAM M → Prop} (hP : PADef1 P)
    (hatom : ∀ c : PAM M, c < 4 → P c)
    (hI : ∀ a b : PAM M, P a → P b → P (cIA (PAM M) a b))
    (hQ : ∀ x a : PAM M, P a → P (cQA (PAM M) x a))
    (hM : ∀ a b : PAM M, P (cMA (PAM M) a b))
    (hE : ∀ a b : PAM M, P (cEA (PAM M) a b)) (c : PAM M) : P c := by
  refine strong_ind1 hP (fun c ih ↦ ?_) c
  by_cases hc : c < 4
  · exact hatom c hc
  · have hc4 : 4 ≤ c := le_of_not_gt hc
    have i1 := ih _ (fstC_sub4_ltR hc4)
    have i2 := ih _ (sndC_sub4_ltR hc4)
    rcases code_casesA hc4 with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]; exact hI _ _ i1 i2
    · rw [he]; exact hQ _ _ i1
    · rw [he]; exact hM _ _
    · rw [he]; exact hE _ _

/-! ### `cPureMemA`: pure-`{M'}` codes (no `E` tag; atoms only `0` and `cF = 2`) -/

def cPureMemStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (c < 4 ∧ res = if c = 0 then 1 else if c = 2 then 1 else 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 0 ∧ ∃ r₁ r₂ : PAM M,
    L (fstC (PAM M) ((c - 4) / 4)) 0 r₁ ∧ L (sndC (PAM M) ((c - 4) / 4)) 0 r₂ ∧
    res = if r₁ = 1 then r₂ else 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 1 ∧ ∃ r₁ : PAM M, L (fstC (PAM M) ((c - 4) / 4)) 0 r₁ ∧ res = r₁) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 2 ∧ res = 1) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 3 ∧ res = 0)

theorem cPureMemStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : cPureMemStep L₁ c arg res) : cPureMemStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hm0, r₁, r₂, hl1, hl2, hr⟩ | ⟨hc, hm1, r₁, hl1, hr⟩ | h2 | h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hc, hm0, r₁, r₂,
      hm _ _ _ (fstC_sub4_ltR hc) hl1, hm _ _ _ (sndC_sub4_ltR hc) hl2, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hm1, r₁, hm _ _ _ (fstC_sub4_ltR hc) hl1, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

noncomputable def cPureMemSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := cPureMemStep
  mono := cPureMemStep_mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨hc0, hr1⟩ | ⟨hc, hm0, a₁, b₁, hl11, hl12, hr1⟩ | ⟨hc, hm1, a₁, hl11, hr1⟩ |
        ⟨hc, hm2, hr1⟩ | ⟨hc, hm3, hr1⟩ <;>
    rcases hs2 with ⟨hc0', hr2⟩ | ⟨hc', hm0', a₂, b₂, hl21, hl22, hr2⟩ | ⟨hc', hm1', a₂, hl21,
      hr2⟩ |
        ⟨hc', hm2', hr2⟩ | ⟨hc', hm3', hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0' (not_lt_of_ge hc)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      have hb : b₁ = b₂ := hdet _ _ _ _ (sndC_sub4_ltR hc) hl12 hl22
      rw [hr1, hr2, ha, hb]
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using hm0'))
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      rw [hr1, hr2, ha]
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using hm1'))
    · exact hr1.trans hr2.symm
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using hm2'))
    · exact hr1.trans hr2.symm
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_fstC hdiv
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_sndC hdiv
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)
    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4))
      (paDef_eq hfr (paFun_ite (paDef_eq hfc (paFun_const 0)) (paFun_const 1)
        (paFun_ite (paDef_eq hfc (paFun_const 2)) (paFun_const 1) (paFun_const 0))))
    have hdI := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 0))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_ite (paDef_eq (paFun_proj (Fin.last 3).castSucc) (paFun_const 1))
              (paFun_proj (Fin.last 4)) (paFun_const 0))))))))
    have hdQ := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 1))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken hp1)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3))))))
    have hdM := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 2))
      (paDef_eq hfr (paFun_const 1)))
    have hdE := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 3))
      (paDef_eq hfr (paFun_const 0)))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [cPureMemStep, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 (paDef_or hdI (paDef_or hdQ (paDef_or hdM hdE))))
  step_ex c arg ih := by
    by_cases hc0 : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cPureMemStep) cPureMemStep_mono c arg
          (if c = 0 then 1 else if c = 2 then 1 else 0) (Or.inl ⟨hc0, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hcpos : 4 ≤ c := le_of_not_gt hc0
      rcases rc_mod4_cases (c - 4) with hm0 | hm1 | hm2 | hm3
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) 0
        obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (sndC (PAM M) ((c - 4) / 4)) (sndC_sub4_ltR hcpos) 0
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend2 (Step := cPureMemStep) cPureMemStep_mono ht1 hl1 ht2 hl2 c arg
            (if r1 = 1 then r2 else 0) (fstC_sub4_ltR hcpos) (sndC_sub4_ltR hcpos)
            (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨hcpos, hm0, r1, r2, l1, l2, rfl⟩))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) 0
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := cPureMemStep) cPureMemStep_mono ht1 hl1 c arg
            r1 (fstC_sub4_ltR hcpos)
            (fun _ l1 ↦ Or.inr (Or.inr (Or.inl ⟨hcpos, hm1, r1, l1, rfl⟩)))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cPureMemStep) cPureMemStep_mono c arg 1
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcpos, hm2, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cPureMemStep) cPureMemStep_mono c arg 0
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcpos, hm3, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- `cPureMemA c = 1` iff `c` is a pure-`{M'}` code (mirrors `CGB2Core.cPureMem`). -/
noncomputable def cPureMemA (c : PAM M) : PAM M :=
  (cPureMemSpec M).eval c 0

theorem paFun_cPureMemA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cPureMemA (fc xs)) :=
  (cPureMemSpec M).paFun_app hc (paFun_const 0)

private theorem cPureMemA_spec_lt4 {c : PAM M} (hc : c < 4) :
    cPureMemA c = if c = 0 then 1 else if c = 2 then 1 else 0 := by
  have h := (cPureMemSpec M).spec c 0
  unfold cPureMemA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)

private theorem cPureMemA_pos_eq {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 → cPureMemA c = if cPureMemA (fstC (PAM M) ((c - 4) / 4)) = 1
      then cPureMemA (sndC (PAM M) ((c - 4) / 4)) else 0) ∧
    ((c - 4) % 4 = 1 → cPureMemA c = cPureMemA (fstC (PAM M) ((c - 4) / 4))) ∧
    ((c - 4) % 4 = 2 → cPureMemA c = 1) ∧
    ((c - 4) % 4 = 3 → cPureMemA c = 0) := by
  have h := (cPureMemSpec M).spec c 0
  unfold cPureMemA at h ⊢
  rcases h with ⟨hc0, _⟩ | ⟨_, hm0, r₁, r₂, ⟨_, hr1⟩, ⟨_, hr2⟩, hres⟩ |
      ⟨_, hm1, r₁, ⟨_, hr1⟩, hres⟩ | ⟨_, hm2, hres⟩ | ⟨_, hm3, hres⟩
  · exact absurd hc0 (not_lt_of_ge hc)
  · refine ⟨fun _ ↦ by rw [hres, hr1, hr2], ?_, ?_, ?_⟩
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using h3))
  · refine ⟨?_, fun _ ↦ by rw [hres, hr1], ?_, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using h0))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using h3))
  · refine ⟨?_, ?_, fun _ ↦ hres, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using h1))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using h3))
  · refine ⟨?_, ?_, ?_, fun _ ↦ hres⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using h2))

theorem cPureMemA_cIA_eq (a b : PAM M) :
    cPureMemA (cIA (PAM M) a b) = if cPureMemA a = 1 then cPureMemA b else 0 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cI a b
  have h := (cPureMemA_pos_eq hc).1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cPureMemA_cIA (a b : PAM M) :
    cPureMemA (cIA (PAM M) a b) = 1 ↔ cPureMemA a = 1 ∧ cPureMemA b = 1 := by
  rw [cPureMemA_cIA_eq]
  by_cases ha : cPureMemA a = 1
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right ha]
    exact ⟨fun h ↦ absurd h.symm one_ne_zero_pam, fun h ↦ absurd h.1 ha⟩

theorem cPureMemA_cQA (x a : PAM M) : cPureMemA (cQA (PAM M) x a) = cPureMemA a := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cQ x a
  have h := (cPureMemA_pos_eq hc).2.1 hr
  rwa [hq, rc_fstC_pairC] at h

theorem cPureMemA_cMA (a b : PAM M) : cPureMemA (cMA (PAM M) a b) = 1 := by
  obtain ⟨hc, _, hr⟩ := rc_dec_cM a b
  exact (cPureMemA_pos_eq hc).2.2.1 hr

theorem cPureMemA_cEA (a b : PAM M) : cPureMemA (cEA (PAM M) a b) = 0 := by
  obtain ⟨hc, _, hr⟩ := rc_dec_cE a b
  exact (cPureMemA_pos_eq hc).2.2.2 hr

theorem cPureMemA_zero : cPureMemA (0 : PAM M) = 1 := by
  rw [cPureMemA_spec_lt4 (by simpa using rc_lt4 (M := M) 0 (by decide)), ite_eq_left rfl]

theorem cPureMemA_cFA : cPureMemA (cFA (PAM M)) = 1 := by
  have h20 : (2 : PAM M) ≠ 0 := by simpa using pne_nat' (M := M) (by decide : (2 : ℕ) ≠ 0)
  rw [cFA_pam_eqR, cPureMemA_spec_lt4 (by simpa using rc_lt4 (M := M) 2 (by decide)),
    ite_eq_right h20,
    ite_eq_left rfl]

theorem cPureMemA_lt4 {c : PAM M} (hc : c < 4) (hp : cPureMemA c = 1) : c = 0 ∨ c = 2 := by
  rw [cPureMemA_spec_lt4 hc] at hp
  by_cases h0 : c = 0
  · exact Or.inl h0
  · rw [ite_eq_right h0] at hp
    by_cases h2 : c = 2
    · exact Or.inr h2
    · rw [ite_eq_right h2] at hp; exact absurd hp.symm one_ne_zero_pam

/-! ### `cUsesVarA v c`: variable occurrence on raw codes (`0` = unused) -/

def cUsesVarStep (L : PAM M → PAM M → PAM M → Prop) (c v res : PAM M) : Prop :=
  (c < 4 ∧ res = 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 0 ∧ ∃ r₁ r₂ : PAM M,
    L (fstC (PAM M) ((c - 4) / 4)) v r₁ ∧ L (sndC (PAM M) ((c - 4) / 4)) v r₂ ∧
    res = if r₁ = 0 then r₂ else 1) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 1 ∧ ∃ r₁ : PAM M, L (fstC (PAM M) ((c - 4) / 4)) v r₁ ∧
    res = if v = sndC (PAM M) ((c - 4) / 4) then 1 else r₁) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 2 ∧
    res = if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
      1 else 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 3 ∧
    res = if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
      1 else 0)

theorem cUsesVarStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : cUsesVarStep L₁ c arg res) : cUsesVarStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hm0, r₁, r₂, hl1, hl2, hr⟩ | ⟨hc, hm1, r₁, hl1, hr⟩ | h2 | h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hc, hm0, r₁, r₂,
      hm _ _ _ (fstC_sub4_ltR hc) hl1, hm _ _ _ (sndC_sub4_ltR hc) hl2, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hm1, r₁, hm _ _ _ (fstC_sub4_ltR hc) hl1, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

noncomputable def cUsesVarSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := cUsesVarStep
  mono := cUsesVarStep_mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨hc0, hr1⟩ | ⟨hc, hm0, a₁, b₁, hl11, hl12, hr1⟩ | ⟨hc, hm1, a₁, hl11, hr1⟩ |
        ⟨hc, hm2, hr1⟩ | ⟨hc, hm3, hr1⟩ <;>
    rcases hs2 with ⟨hc0', hr2⟩ | ⟨hc', hm0', a₂, b₂, hl21, hl22, hr2⟩ | ⟨hc', hm1', a₂, hl21,
      hr2⟩ |
        ⟨hc', hm2', hr2⟩ | ⟨hc', hm3', hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0' (not_lt_of_ge hc)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      have hb : b₁ = b₂ := hdet _ _ _ _ (sndC_sub4_ltR hc) hl12 hl22
      rw [hr1, hr2, ha, hb]
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using hm0'))
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      rw [hr1, hr2, ha]
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using hm1'))
    · exact hr1.trans hr2.symm
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using hm2'))
    · exact hr1.trans hr2.symm
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfk : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_fstC hdiv
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_sndC hdiv
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)
    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4)) (paDef_eq hfr (paFun_const 0))
    have hdI := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 0))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_ite (paDef_eq (paFun_proj (Fin.last 3).castSucc) (paFun_const 0))
              (paFun_proj (Fin.last 4)) (paFun_const 1))))))))
    have hdQ := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 1))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken hp1)
          (paFun_weaken hfk) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_ite (paDef_eq (paFun_weaken hfk) (paFun_weaken hp2))
            (paFun_const 1) (paFun_proj (Fin.last 3)))))))
    have hdM := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 2))
      (paDef_eq hfr (paFun_ite (paDef_eq hfk hp1) (paFun_const 1)
        (paFun_ite (paDef_eq hfk hp2) (paFun_const 1) (paFun_const 0)))))
    have hdE := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 3))
      (paDef_eq hfr (paFun_ite (paDef_eq hfk hp1) (paFun_const 1)
        (paFun_ite (paDef_eq hfk hp2) (paFun_const 1) (paFun_const 0)))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [cUsesVarStep, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 (paDef_or hdI (paDef_or hdQ (paDef_or hdM hdE))))
  step_ex c v ih := by
    by_cases hc0 : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cUsesVarStep) cUsesVarStep_mono c v 0 (Or.inl ⟨hc0, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hcpos : 4 ≤ c := le_of_not_gt hc0
      rcases rc_mod4_cases (c - 4) with hm0 | hm1 | hm2 | hm3
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) v
        obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (sndC (PAM M) ((c - 4) / 4)) (sndC_sub4_ltR hcpos) v
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend2 (Step := cUsesVarStep) cUsesVarStep_mono ht1 hl1 ht2 hl2 c v
            (if r1 = 0 then r2 else 1) (fstC_sub4_ltR hcpos) (sndC_sub4_ltR hcpos)
            (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨hcpos, hm0, r1, r2, l1, l2, rfl⟩))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) v
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := cUsesVarStep) cUsesVarStep_mono ht1 hl1 c v
            (if v = sndC (PAM M) ((c - 4) / 4) then 1 else r1) (fstC_sub4_ltR hcpos)
            (fun _ l1 ↦ Or.inr (Or.inr (Or.inl ⟨hcpos, hm1, r1, l1, rfl⟩)))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cUsesVarStep) cUsesVarStep_mono c v
            (if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
              1 else 0)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcpos, hm2, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cUsesVarStep) cUsesVarStep_mono c v
            (if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
              1 else 0)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcpos, hm3, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- `cUsesVarA v c = 0` iff the variable `v` does not occur in the raw code `c`
(`CGB2Core.cUsesVar`). -/
noncomputable def cUsesVarA (v c : PAM M) : PAM M :=
  (cUsesVarSpec M).eval c v

theorem paFun_cUsesVarA {k : ℕ} {fv fc : (Fin k → PAM M) → PAM M}
    (hv : PAFunN k fv) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cUsesVarA (fv xs) (fc xs)) :=
  (cUsesVarSpec M).paFun_app hc hv

theorem cUsesVarA_lt4 (v : PAM M) {c : PAM M} (hc : c < 4) : cUsesVarA v c = 0 := by
  have h := (cUsesVarSpec M).spec c v
  unfold cUsesVarA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)

private theorem cUsesVarA_pos_eq (v : PAM M) {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 → cUsesVarA v c = if cUsesVarA v (fstC (PAM M) ((c - 4) / 4)) = 0
      then cUsesVarA v (sndC (PAM M) ((c - 4) / 4)) else 1) ∧
    ((c - 4) % 4 = 1 → cUsesVarA v c = if v = sndC (PAM M) ((c - 4) / 4) then 1
      else cUsesVarA v (fstC (PAM M) ((c - 4) / 4))) ∧
    ((c - 4) % 4 = 2 → cUsesVarA v c = if v = fstC (PAM M) ((c - 4) / 4) then 1
      else if v = sndC (PAM M) ((c - 4) / 4) then 1 else 0) ∧
    ((c - 4) % 4 = 3 → cUsesVarA v c = if v = fstC (PAM M) ((c - 4) / 4) then 1
      else if v = sndC (PAM M) ((c - 4) / 4) then 1 else 0) := by
  have h := (cUsesVarSpec M).spec c v
  unfold cUsesVarA at h ⊢
  rcases h with ⟨hc0, _⟩ | ⟨_, hm0, r₁, r₂, ⟨_, hr1⟩, ⟨_, hr2⟩, hres⟩ |
      ⟨_, hm1, r₁, ⟨_, hr1⟩, hres⟩ | ⟨_, hm2, hres⟩ | ⟨_, hm3, hres⟩
  · exact absurd hc0 (not_lt_of_ge hc)
  · refine ⟨fun _ ↦ by rw [hres, hr1, hr2], ?_, ?_, ?_⟩
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using h3))
  · refine ⟨?_, fun _ ↦ by rw [hres, hr1], ?_, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using h0))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using h3))
  · refine ⟨?_, ?_, fun _ ↦ hres, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using h1))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using h3))
  · refine ⟨?_, ?_, ?_, fun _ ↦ hres⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using h2))

theorem cUsesVarA_cIA_eq (v a b : PAM M) :
    cUsesVarA v (cIA (PAM M) a b) = if cUsesVarA v a = 0 then cUsesVarA v b else 1 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cI a b
  have h := (cUsesVarA_pos_eq v hc).1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cQA_eq (v x a : PAM M) :
    cUsesVarA v (cQA (PAM M) x a) = if v = x then 1 else cUsesVarA v a := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cQ x a
  have h := (cUsesVarA_pos_eq v hc).2.1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cMA_eq (v a b : PAM M) :
    cUsesVarA v (cMA (PAM M) a b) = if v = a then 1 else if v = b then 1 else 0 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cM a b
  have h := (cUsesVarA_pos_eq v hc).2.2.1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cEA_eq (v a b : PAM M) :
    cUsesVarA v (cEA (PAM M) a b) = if v = a then 1 else if v = b then 1 else 0 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cE a b
  have h := (cUsesVarA_pos_eq v hc).2.2.2 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cIA (v a b : PAM M) :
    cUsesVarA v (cIA (PAM M) a b) = 0 ↔ cUsesVarA v a = 0 ∧ cUsesVarA v b = 0 := by
  rw [cUsesVarA_cIA_eq]
  by_cases ha : cUsesVarA v a = 0
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right ha]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd h.1 ha⟩

theorem cUsesVarA_cQA (v x a : PAM M) :
    cUsesVarA v (cQA (PAM M) x a) = 0 ↔ v ≠ x ∧ cUsesVarA v a = 0 := by
  rw [cUsesVarA_cQA_eq]
  by_cases hx : v = x
  · rw [ite_eq_left hx]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd hx h.1⟩
  · rw [ite_eq_right hx]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

theorem cUsesVarA_cMA (v a b : PAM M) :
    cUsesVarA v (cMA (PAM M) a b) = 0 ↔ v ≠ a ∧ v ≠ b := by
  rw [cUsesVarA_cMA_eq]
  by_cases ha : v = a
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd ha h.1⟩
  · rw [ite_eq_right ha]
    by_cases hb : v = b
    · rw [ite_eq_left hb]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd hb h.2⟩
    · rw [ite_eq_right hb]; exact ⟨fun _ ↦ ⟨ha, hb⟩, fun _ ↦ rfl⟩

theorem cUsesVarA_cEA (v a b : PAM M) :
    cUsesVarA v (cEA (PAM M) a b) = 0 ↔ v ≠ a ∧ v ≠ b := by
  rw [cUsesVarA_cEA_eq]
  by_cases ha : v = a
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd ha h.1⟩
  · rw [ite_eq_right ha]
    by_cases hb : v = b
    · rw [ite_eq_left hb]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd hb h.2⟩
    · rw [ite_eq_right hb]; exact ⟨fun _ ↦ ⟨ha, hb⟩, fun _ ↦ rfl⟩

theorem cUsesVarA_cFA (v : PAM M) : cUsesVarA v (cFA (PAM M)) = 0 :=
  cUsesVarA_lt4 v (by rw [cFA_pam_eqR]; simpa using rc_lt4 (M := M) 2 (by decide))

theorem cUsesVarA_zero (v : PAM M) : cUsesVarA v 0 = 0 :=
  cUsesVarA_lt4 v (by simpa using rc_lt4 (M := M) 0 (by decide))

theorem left_lt_cIP (a b : PAM M) : a < cIA (PAM M) a b := by
  rw [cIA_pam_eqR]
  have hle : a ≤ 4 * pairC (PAM M) a b :=
    le_trans ((leA_pam_iff _ _).mp (pa_left_le_pairC pam_models_PA a b)) (rc_le_four_mul_self _)
  have h4 : 4 * pairC (PAM M) a b < 4 * pairC (PAM M) a b + 4 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff (M := M).mpr
      (by decide : 0 < 4)) (4 * pairC (PAM M) a b)
  exact lt_of_le_of_lt hle h4

theorem right_lt_cIP (a b : PAM M) : b < cIA (PAM M) a b := by
  rw [cIA_pam_eqR]
  have hle : b ≤ 4 * pairC (PAM M) a b :=
    le_trans ((leA_pam_iff _ _).mp (pa_right_le_pairC pam_models_PA a b)) (rc_le_four_mul_self _)
  have h4 : 4 * pairC (PAM M) a b < 4 * pairC (PAM M) a b + 4 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff (M := M).mpr
      (by decide : 0 < 4)) (4 * pairC (PAM M) a b)
  exact lt_of_le_of_lt hle h4

/-- A raw code never uses a variable `≥` itself. -/
theorem cUsesVarA_of_le {v c : PAM M} (h : c ≤ v) : cUsesVarA v c = 0 := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ v₀ : PAM M, c₀ ≤ v₀ → cUsesVarA v₀ c₀ = 0) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ xs 0 ≤ xs 1 → cUsesVarA (xs 1) (xs 0) = 0) :=
      paDef_imp (paDef_le (paFun_proj 0) (paFun_proj 1))
        (paDef_eq (paFun_cUsesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine codeA_induction hdef ?_ ?_ ?_ ?_ ?_ c v h
  · intro c hc v₀ _; exact cUsesVarA_lt4 v₀ hc
  · intro a b iha ihb v₀ hv
    exact (cUsesVarA_cIA _ _ _).mpr ⟨iha v₀ (le_trans (le_of_lt (left_lt_cIP a b)) hv),
      ihb v₀ (le_trans (le_of_lt (right_lt_cIP a b)) hv)⟩
  · intro x a iha v₀ hv
    exact (cUsesVarA_cQA _ _ _).mpr ⟨ne_of_gt (lt_of_lt_of_le (right_lt_cQP x a) hv),
      iha v₀ (le_trans (le_of_lt (body_lt_cQP x a)) hv)⟩
  · intro a b v₀ hv
    exact (cUsesVarA_cMA _ _ _).mpr ⟨ne_of_gt (lt_of_lt_of_le (left_lt_cMP a b) hv),
      ne_of_gt (lt_of_lt_of_le (right_lt_cMP a b) hv)⟩
  · intro a b v₀ hv
    exact (cUsesVarA_cEA _ _ _).mpr ⟨ne_of_gt (lt_of_lt_of_le (left_lt_cEP a b) hv),
      ne_of_gt (lt_of_lt_of_le (right_lt_cEP a b) hv)⟩

theorem lt_of_cUsesVarA {v c : PAM M} (h : cUsesVarA v c ≠ 0) : v < c := by
  by_contra hvc
  exact h (cUsesVarA_of_le (le_of_not_gt hvc))

end RawCodes

/-! ## 3. Vacuous Quantification and Self-Instantiation for Pure Codes (`CGB2Core` §4.4–4.5) -/

section VacQuant

variable {M : Type} [PAStructure M] [PAModel M]

theorem cProof_cImp_vacQuant (v a b : PAM M)
    (ha : CProofA (PAM M) (cIA (PAM M) a (cQA (PAM M) v a)))
    (hb : CProofA (PAM M) (cIA (PAM M) b (cQA (PAM M) v b))) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a b) (cQA (PAM M) v (cIA (PAM M) a b))) := by
  have hb_to : CProofA (PAM M) (cIA (PAM M) b (cQA (PAM M) v (cIA (PAM M) a b))) :=
    cProof_cComp hb (cProof_cRM v b (cIA (PAM M) a b) (cProof_cK b a))
  have hna_to :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) a (cFA (PAM M))) (cQA (PAM M) v (cIA (PAM M) a b))) :=
    by
    have h1 := cProof_cComp (cProof_mp (cProof_cB _ a (cFA (PAM M))) (cProof_cAxA6 v a))
      (cProof_cDne (cQA (PAM M) v (cIA (PAM M) (cQA (PAM M) v a) (cFA (PAM M)))))
    have h2 := cProof_cComp (cProof_mp (cProof_cB a (cQA (PAM M) v a) (cFA (PAM M))) ha)
      (cProof_mp (cProof_cB' a (cFA (PAM M)) b) (cProof_cExFalso b))
    exact cProof_cComp h1 (cProof_cRM v (cIA (PAM M) (cQA (PAM M) v a) (cFA (PAM M)))
      (cIA (PAM M) a b) h2)
  refine @cProofLP_imp_intro M _ _ [] _ _
    (cProofLP_mp (cProofLP_of_proof (cProof_cDne (cQA (PAM M) v (cIA (PAM M) a b))))
      (cProofLP_imp_intro ?_))
  have hnb : CProofLP [cIA (PAM M) (cQA (PAM M) v (cIA (PAM M) a b)) (cFA (PAM M)), cIA (PAM M) a b]
      (cIA (PAM M) b (cFA (PAM M))) :=
    cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof hb_to) (cProofLP_head b _)))
  have ha' : CProofLP [cIA (PAM M) (cQA (PAM M) v (cIA (PAM M) a b)) (cFA (PAM M)),
    cIA (PAM M) a b] a :=
    cProofLP_mp (cProofLP_of_proof (cProof_cDne a))
      (cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
        (cProofLP_mp (cProofLP_of_proof hna_to) (cProofLP_head _ _))))
  exact cProofLP_mp hnb (cProofLP_mp (a := a) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    ha')

/-- Vacuous quantification `ψ → ∀v.ψ` for pure-`{M'}` codes not using `v`. -/
theorem cProof_cVacQuant (v φ : PAM M) (hp : cPureMemA φ = 1) (hv : cUsesVarA v φ = 0) :
    CProofA (PAM M) (cIA (PAM M) φ (cQA (PAM M) v φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, cPureMemA φ₀ = 1 → cUsesVarA v₀ φ₀ = 0 →
      CProofA (PAM M) (cIA (PAM M) φ₀ (cQA (PAM M) v₀ φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ cPureMemA (xs 0) = 1 →
        cUsesVarA (xs 1) (xs 0) = 0 →
        CProofA (PAM M) (cIA (PAM M) (xs 0) (cQA (PAM M) (xs 1) (xs 0)))) :=
      paDef_imp (paDef_eq (paFun_cPureMemA (paFun_proj 0)) (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_cUsesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
          (paDef_cProofA (paFun_cIA (paFun_proj 0) (paFun_cQA (paFun_proj 1) (paFun_proj 0)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine codeA_induction hdef ?_ ?_ ?_ ?_ ?_ φ v hp hv
  · intro c hc v₀ hpc _
    rcases cPureMemA_lt4 hc hpc with rfl | rfl
    · exact cProof_mp (cProof_cK (cQA (PAM M) v₀ 0) 0) (cProof_gen v₀ cProof_zero)
    · have h2 : (2 : PAM M) = cFA (PAM M) := cFA_pam_eqR.symm
      rw [h2]; exact cProof_cExFalso _
  · intro a b iha ihb v₀ hpc hvc
    rcases (cPureMemA_cIA a b).mp hpc with ⟨hpa, hpb⟩
    rcases (cUsesVarA_cIA v₀ a b).mp hvc with ⟨hva, hvb⟩
    exact cProof_cImp_vacQuant v₀ a b (iha v₀ hpa hva) (ihb v₀ hpb hvb)
  · intro z a iha v₀ hpc hvc
    rw [cPureMemA_cQA] at hpc
    rcases (cUsesVarA_cQA v₀ z a).mp hvc with ⟨_, hva⟩
    exact cProof_cComp (cProof_cRM z a (cQA (PAM M) v₀ a) (iha v₀ hpc hva)) (cProof_axA5' v₀ z a)
  · intro a b v₀ _ hvc
    rcases (cUsesVarA_cMA v₀ a b).mp hvc with ⟨hva, hvb⟩
    exact cProof_cVM v₀ a b hva hvb
  · intro a b v₀ hpc _
    rw [cPureMemA_cEA] at hpc; exact absurd hpc.symm one_ne_zero_pam

theorem cProof_cVacQuant_neg (v ψ : PAM M) (hp : cPureMemA ψ = 1) (hv : cUsesVarA v ψ = 0) :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cQA (PAM M) v (cIA (PAM M) ψ
      (cFA (PAM M))))) :=
  cProof_cImp_vacQuant v ψ (cFA (PAM M)) (cProof_cVacQuant v ψ hp hv)
    (cProof_cExFalso (cQA (PAM M) v (cFA (PAM M))))

private theorem cProof_cT_aux (x ψ φ : PAM M) (hpφ : cPureMemA φ = 1) (hx : φ ≠ x)
    (h1 : CProofA (PAM M) (cIA (PAM M) ψ (cIA (PAM M) φ (cFA (PAM M)))))
    (h2 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) φ)) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x ψ) ψ) := by
  let F := cFA (PAM M)
  let bin := cQA (PAM M) x (cIA (PAM M) φ (cMA (PAM M) φ x))
  let X := cIA (PAM M) φ (cIA (PAM M) bin F)
  let B := cQA (PAM M) x X
  let P := cHPA (PAM M) φ (φ + 1) x
  have s1 : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ F)) bin) :=
    cProof_cRM x (cIA (PAM M) φ F) (cIA (PAM M) φ (cMA (PAM M) φ x))
      (cProof_mp (cProof_cB' φ F (cMA (PAM M) φ x)) (cProof_cExFalso (cMA (PAM M) φ x)))
  have s2 : CProofLP [φ, cQA (PAM M) x (cIA (PAM M) φ F)] (cIA (PAM M) X F) := by
    refine cProofLP_imp_intro ?_
    have hnb : CProofLP [X, φ, cQA (PAM M) x (cIA (PAM M) φ F)] (cIA (PAM M) bin F) :=
      cProofLP_mp (cProofLP_head _ _) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    have hb : CProofLP [X, φ, cQA (PAM M) x (cIA (PAM M) φ F)] bin :=
      cProofLP_mp (cProofLP_of_proof s1)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact cProofLP_mp hnb hb
  have s3 : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) X F) (cQA (PAM M) x (cIA (PAM M) B F))) := by
    refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne _))
      (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof (cProof_cAxA6 x X)) (cProofLP_head _ _))
  have s34 :
    CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) X F) (cQA (PAM M) x (cIA (PAM M) B
    (cIA (PAM M) P F)))) :=
    cProof_cComp s3 (cProof_cRM x (cIA (PAM M) B F) (cIA (PAM M) B (cIA (PAM M) P F))
      (cProof_mp (cProof_cB' B F (cIA (PAM M) P F)) (cProof_cExFalso _)))
  have s14 : CProofLP [φ,
    cQA (PAM M) x (cIA (PAM M) φ F)] (cQA (PAM M) x (cIA (PAM M) B (cIA (PAM M) P F))) :=
    cProofLP_mp (cProofLP_of_proof s34) s2
  have hvac : ∀ c ∈ [φ, cQA (PAM M) x (cIA (PAM M) φ F)],
    CProofA (PAM M) (cIA (PAM M) c (cQA (PAM M) φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact cProof_cVacQuant c c hpφ (cUsesVarA_of_le le_rfl)
    · refine cProof_cVacQuant φ _ ?_ ?_
      · rw [cPureMemA_cQA]; exact (cPureMemA_cIA _ _).mpr ⟨hpφ, cPureMemA_cFA⟩
      · exact (cUsesVarA_cQA _ _ _).mpr ⟨hx, (cUsesVarA_cIA _ _ _).mpr ⟨cUsesVarA_of_le le_rfl,
          cUsesVarA_cFA _⟩⟩
  have s15 : CProofLP [φ,
    cQA (PAM M) x (cIA (PAM M) φ F)] (cQA (PAM M) φ (cQA (PAM M) x (cIA (PAM M) B
    (cIA (PAM M) P F)))) :=
    cProofLP_gen_vac φ hvac s14
  have s16 : CProofLP [φ,
    cQA (PAM M) x (cIA (PAM M) φ F)] (cQA (PAM M) x (cCoreQA (PAM M) φ (φ + 1) x)) :=
    cProofLP_mp (cProofLP_of_proof (cProof_axA5' x φ (cIA (PAM M) B (cIA (PAM M) P F)))) s15
  have hG : CProofA (PAM M) (cQA (PAM M) x (cIA (PAM M) (cCoreQA (PAM M) φ (φ + 1) x) F)) :=
    cProof_gen x (cProof_cHull φ (φ + 1) x (ne_of_lt (lt_succ_self_pam φ)) hx)
  have hQF : CProofLP [φ, cQA (PAM M) x (cIA (PAM M) φ F)] (cQA (PAM M) x F) :=
    cProofLP_mp (cProofLP_mp (cProofLP_of_proof (cProof_cAxA1 _ x F)) s16) (cProofLP_of_proof hG)
  have hF : CProofLP [φ, cQA (PAM M) x (cIA (PAM M) φ F)] F :=
    cProofLP_mp (cProofLP_of_proof (cProof_cDomainD x)) hQF
  have hF' : CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ F)) (cIA (PAM M) φ F)) :=
    @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_imp_intro hF)
  refine @cProofLP_imp_intro M _ _ [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne ψ))
    (cProofLP_imp_intro ?_))
  have hqn : CProofLP [cIA (PAM M) ψ F, cQA (PAM M) x ψ] (cQA (PAM M) x (cIA (PAM M) φ F)) :=
    cProofLP_mp (cProofLP_of_proof (cProof_cRM x ψ (cIA (PAM M) φ F) h1))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have ha : CProofLP [cIA (PAM M) ψ F, cQA (PAM M) x ψ] φ :=
    cProofLP_mp (cProofLP_of_proof h2) (cProofLP_head _ _)
  exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hF') hqn) ha

/-- Self-instantiation `∀x.ψ → ψ` for every pure-`{M'}` code `ψ`. -/
theorem cProof_cT (x ψ : PAM M) (hp : cPureMemA ψ = 1) :
    CProofA (PAM M) (cIA (PAM M) (cQA (PAM M) x ψ) ψ) := by
  have hpn : cPureMemA (cIA (PAM M) ψ (cFA (PAM M))) = 1 :=
    (cPureMemA_cIA _ _).mpr ⟨hp, cPureMemA_cFA⟩
  by_cases hx : cIA (PAM M) ψ (cFA (PAM M)) = x
  · have hp3 :
      cPureMemA (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M)))
      (cFA (PAM M))) = 1 :=
      (cPureMemA_cIA _ _).mpr ⟨(cPureMemA_cIA _ _).mpr ⟨hpn, cPureMemA_cFA⟩, cPureMemA_cFA⟩
    have hne : cIA (PAM M) (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M))) (cFA (PAM M)) ≠
      x := by
      rw [← hx]
      exact ne_of_gt (lt_trans (left_lt_cIP (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M)))
        (left_lt_cIP (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M))) (cFA (PAM M))))
    exact cProof_cT_aux x ψ _ hp3 hne
      (cProof_cComp (cProof_cDni ψ) (cProof_cDni (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M)))
        (cFA (PAM M)))))
      (cProof_cDni (cIA (PAM M) ψ (cFA (PAM M))))
  · exact cProof_cT_aux x ψ (cIA (PAM M) ψ (cFA (PAM M))) hpn hx (cProof_cDni ψ) (cProof_cId _)

end VacQuant

end ConjectureMachines.Semantics.PA.Zf173
