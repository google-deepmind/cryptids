/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.PAMBridge
public import Cryptids.Machines
public import Cryptids.Zf173.Core.MachineDef
public import Mathlib.Tactic.FinCases

/-!
# Parametric Bridge Between `Cryptids` `mHalts` and `ZfcIndependentTm.Sigma1.sigma1Halts`

Proves for **any** compatible pair `(tm : ZfcIndependentTm.TM N, cm : ConjectureMachines.Machine N
2)`
and **any** first-order model `[PAStructure M] [PAModel M]` of Peano Arithmetic:

  `mHalts M cm ↔ (PAM M ⊨ sigma1Halts tm)`

and instantiates it for `recordMachine` and `Machines.zf173` (`346/346` transitions checked).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open FirstOrder FirstOrder.Language
open ZfcIndependentTm.Sigma1
open ConjectureMachines
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

/-- Bit-for-bit transition-table compatibility between `ZfcIndependentTm.TM N` and
`ConjectureMachines.Machine N 2`. -/
def TMCompat {N : ℕ} (tm : ZfcIndependentTm.TM N) (cm : ConjectureMachines.Machine N 2) : Prop :=
  ∀ (q : Fin N) (b : Bool),
    let h : Fin 2 := if b then 1 else 0
    match cm.transition q h with
    | none => (tm.trans q b).next = none
    | some (w, d, q') =>
      (tm.trans q b).next = some q' ∧
      (tm.trans q b).write = (w == 1) ∧
      (tm.trans q b).dir = (match d with | .left => .L | .right => .R)

private def checkTMCompat {N : ℕ} (tm : ZfcIndependentTm.TM N)
    (cm : ConjectureMachines.Machine N 2) : Bool :=
  (List.finRange N).all fun q =>
    [false, true].all fun b =>
      let h : Fin 2 := if b then 1 else 0
      match cm.transition q h with
      | none => (tm.trans q b).next.isNone
      | some (w, d, q') =>
        ((tm.trans q b).next == some q') &&
        ((tm.trans q b).write == (w == 1)) &&
        ((tm.trans q b).dir == (match d with | .left => .L | .right => .R))

private theorem tmCompat_of_check {N : ℕ} {tm : ZfcIndependentTm.TM N}
    {cm : ConjectureMachines.Machine N 2} (h : checkTMCompat tm cm = true) :
    TMCompat tm cm := by
  intro q b
  unfold checkTMCompat at h
  rw [List.all_eq_true] at h
  have hq := h q (List.mem_finRange q)
  rw [List.all_eq_true] at hq
  have hb : b ∈ [false, true] := by cases b <;> simp
  have hqb := hq b hb
  dsimp only at hqb ⊢
  cases htr : cm.transition q (if b then 1 else 0) with
  | none =>
    rw [htr] at hqb
    exact Option.isNone_iff_eq_none.mp hqb
  | some val =>
    rcases val with ⟨w, d, q'⟩
    rw [htr] at hqb
    simp only [Bool.and_eq_true, beq_iff_eq] at hqb
    exact ⟨hqb.1.1, hqb.1.2, hqb.2⟩

/-- `ZfcIndependentTm.recordMachine` and `ConjectureMachines.Machines.zf173` match on all `346`
slots. -/
theorem recordMachine_tmCompat_zf173 :
    TMCompat ZfcIndependentTm.recordMachine Machines.zf173 :=
  tmCompat_of_check (by decide +kernel)

section HaltsBridge

variable {M : Type} [PAStructure M] [PAModel M]

/-- Encode an `MCfg N M` in `ZfcIndependentTm.Sigma1`'s `ZConfig` format `(q+1, (L, (c, R)))`. -/
noncomputable def mCfgToZCode {N : ℕ} (c : MCfg N M) : PAM M :=
  cPairA (PAM M) ((c.state.val + 1 : ℕ) : PAM M)
    (cPairA (PAM M) c.left (cPairA (PAM M) (c.head.val : PAM M) c.right))

theorem mCfgToZCode_mInit {N : ℕ} [NeZero N] :
    mCfgToZCode (mInit : MCfg N M) = initZConfigA (PAM M) := by
  simp [mCfgToZCode, mInit, initZConfigA, ofNatA_pam, zeroA_pam]

private theorem fin2_eq_of_bool (h : Fin 2) :
    h = (if (h == 1) then 1 else 0) := by
  fin_cases h <;> decide

private theorem fin2_val_eq_if_bool (h : Fin 2) :
    (h.val : PAM M) = ofNatA (PAM M) (if (h == 1) then 1 else 0) := by
  fin_cases h <;> simp [ofNatA_pam]

private theorem mBit_val_eq_mod2 (x : PAM M) :
    ((mBit x).val : PAM M) = modA (PAM M) x (ofNatA (PAM M) 2) := by
  rw [modA_pam_eq, ofNatA_pam, Nat.cast_ofNat]
  exact mBit_val_eq_mod x

private theorem mHalf_eq_div2 (x : PAM M) :
    mHalf x = divA (PAM M) x (ofNatA (PAM M) 2) := by
  rw [divA_pam_eq, ofNatA_pam]
  rfl

private theorem mCons_eq_add_mul2 (w : Fin 2) (x : PAM M) :
    mCons w x = addA (PAM M) (ofNatA (PAM M) (if (w == 1) then 1 else 0))
      (mulA (PAM M) (ofNatA (PAM M) 2) x) := by
  unfold mCons
  simp only [addA_pam, mulA_pam, ofNatA_pam]
  fin_cases w <;> first | (simp; done) | (simp; ring)

/-- Forward single-step correspondence between `mStep cm` and `ArithStepA (PAM M) tm`. -/
theorem arithStepA_of_mStep {N : ℕ} {tm : ZfcIndependentTm.TM N}
    {cm : ConjectureMachines.Machine N 2} (hcompat : TMCompat tm cm)
    (c : MCfg N M) :
    match mStep cm c with
    | none => ∃ z_halt : PAM M,
        ArithStepA (PAM M) tm (mCfgToZCode c) z_halt ∧ cFstA (PAM M) z_halt = zeroA (PAM M)
    | some c' =>
        ArithStepA (PAM M) tm (mCfgToZCode c) (mCfgToZCode c') := by
  have hPA := pam_models_PA (M := M)
  let b : Bool := (c.head == 1)
  have hcb : c.head = (if b then 1 else 0) := fin2_eq_of_bool c.head
  have hcomp := hcompat c.state b
  dsimp only at hcomp
  rw [← hcb] at hcomp
  unfold mStep
  cases htr : cm.transition c.state c.head with
  | none =>
    rw [htr] at hcomp
    -- Construct the halted next config with `q' = 0`
    let tr := tm.trans c.state b
    let w := ofNatA (PAM M) (if tr.write then 1 else 0)
    have hnext0 : (tm.trans c.state b).next = none := hcomp
    cases hdir : tr.dir with
    | L =>
      let z' := cPairA (PAM M) (zeroA (PAM M))
        (cPairA (PAM M) (divA (PAM M) c.left (ofNatA (PAM M) 2))
          (cPairA (PAM M) (modA (PAM M) c.left (ofNatA (PAM M) 2))
            (addA (PAM M) w (mulA (PAM M) (ofNatA (PAM M) 2) c.right))))
      refine ⟨z', ?_, by simp [z', cFstA, pa_cUnpair_cPair hPA]⟩
      unfold ArithStepA mCfgToZCode
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
      right
      refine ⟨c.state, b, by simp [ofNatA_pam], fin2_val_eq_if_bool c.head, ?_⟩
      simp only [tr, hdir, z', w, hnext0, stateToNat, ofNatA]
    | R =>
      let z' := cPairA (PAM M) (zeroA (PAM M))
        (cPairA (PAM M) (addA (PAM M) w (mulA (PAM M) (ofNatA (PAM M) 2) c.left))
          (cPairA (PAM M) (modA (PAM M) c.right (ofNatA (PAM M) 2))
            (divA (PAM M) c.right (ofNatA (PAM M) 2))))
      refine ⟨z', ?_, by simp [z', cFstA, pa_cUnpair_cPair hPA]⟩
      unfold ArithStepA mCfgToZCode
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
      right
      refine ⟨c.state, b, by simp [ofNatA_pam], fin2_val_eq_if_bool c.head, ?_⟩
      simp only [tr, hdir, z', w, hnext0, stateToNat, ofNatA]
  | some val =>
    rcases val with ⟨w, d, q'⟩
    rw [htr] at hcomp
    rcases hcomp with ⟨hnext, hwrite, hdir⟩
    unfold ArithStepA mCfgToZCode
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
    cases d with
    | left =>
      right
      refine ⟨c.state, b, by simp [ofNatA_pam], fin2_val_eq_if_bool c.head, ?_⟩
      simp only [hdir, hnext, hwrite, stateToNat, ofNatA_pam,
        mBit_val_eq_mod2, mHalf_eq_div2, mCons_eq_add_mul2]
    | right =>
      right
      refine ⟨c.state, b, by simp [ofNatA_pam], fin2_val_eq_if_bool c.head, ?_⟩
      simp only [hdir, hnext, hwrite, stateToNat, ofNatA_pam,
        mBit_val_eq_mod2, mHalf_eq_div2, mCons_eq_add_mul2]

private theorem arithStepA_det_pam {N : ℕ} {tm : ZfcIndependentTm.TM N} {z z₁ z₂ : PAM M}
    (h1 : ArithStepA (PAM M) tm z z₁) (h2 : ArithStepA (PAM M) tm z z₂) : z₁ = z₂ := by
  have hPA := pam_models_PA (M := M)
  unfold ArithStepA at h1 h2
  rcases h1 with ⟨hq0, rfl⟩ | ⟨q1, b1, hq1, hb1, htr1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨q2, _, hq2, _, _⟩
    · rfl
    · exact absurd (hq2.symm.trans hq0) (pa_succ_ne_zero hPA (ofNatA (PAM M) q2.val))
  · rcases h2 with ⟨hq0, _⟩ | ⟨q2, b2, hq2, hb2, htr2⟩
    · exact absurd (hq1.symm.trans hq0) (pa_succ_ne_zero hPA (ofNatA (PAM M) q1.val))
    · have hqeq : q1 = q2 := Fin.ext (by have := pa_ofNat_inj hPA (hq1.symm.trans hq2); omega)
      have hbeq : b1 = b2 := by
        have := pa_ofNat_inj hPA (hb1.symm.trans hb2)
        cases b1 <;> cases b2 <;> simp_all
      subst hqeq; subst hbeq
      cases hdir : (tm.trans q1 b1).dir <;> simp only [hdir] at htr1 htr2 <;> exact htr1.trans
        htr2.symm

/-- **Parametric Internal Halting Equivalence Inside Any `PAModel M`**:
`mHalts M cm ↔ (PAM M ⊨ sigma1Halts tm)`. -/
theorem mHalts_iff_sigma1Halts {N : ℕ} [NeZero N]
    {tm : ZfcIndependentTm.TM N} {cm : ConjectureMachines.Machine N 2}
    (hcompat : TMCompat tm cm) :
    mHalts M cm ↔ (PAM M ⊨ sigma1Halts tm) := by
  have hPA := pam_models_PA (M := M)
  have hfstM : ∀ z : PAM M, (mUnpair z).1 = cFstA (PAM M) z := fun z => by
    have h1 : cPairA (PAM M) (mUnpair z).1 (mUnpair z).2 = z := by
      rw [cPairA_pam_eq]; exact mPair_mUnpair z
    have h2 := congrArg (cFstA (PAM M)) h1
    simp only [cFstA, pa_cUnpair_cPair hPA] at h2
    rw [h2]; rfl
  have hsndM : ∀ z : PAM M, (mUnpair z).2 = cSndA (PAM M) z := fun z => by
    have h1 : cPairA (PAM M) (mUnpair z).1 (mUnpair z).2 = z := by
      rw [cPairA_pam_eq]; exact mPair_mUnpair z
    have h2 := congrArg (cSndA (PAM M)) h1
    simp only [cSndA, pa_cUnpair_cPair hPA] at h2
    rw [h2]; rfl
  rw [realize_sigma1Halts hPA tm]
  constructor
  · -- Forward: `mHalts M cm → ∃ k a b, IsHaltingHistoryA (PAM M) tm k a b`
    rintro ⟨n, f, ⟨c, d, h0, hsteps, hn⟩, hnone⟩
    -- Build `(a', b')` encoding `i ↦ mCfgToZCode (decodeMCfg (mBeta c d i))` for `i ≤ n`
    let trCode : PAM M → PAM M := fun u =>
      let q := (mUnpair u).1
      let r1 := (mUnpair u).2
      let h := (mUnpair r1).1
      let r2 := (mUnpair r1).2
      let L := (mUnpair r2).1
      let R := (mUnpair r2).2
      cPairA (PAM M) (q + 1) (cPairA (PAM M) L (cPairA (PAM M) h R))
    have htrCode_spec : ∀ x : MCfg N M, trCode (mEncodeCfg x) = mCfgToZCode x := fun x => by
      simp only [trCode, mEncodeCfg, mUnpair_mPair, mCfgToZCode, Nat.cast_add, Nat.cast_one]
    have htrCode_def : DefinableFun1 (PAM M) trCode := by
      have heq : trCode = fun u =>
          let q := cFstA (PAM M) u
          let r1 := cSndA (PAM M) u
          let h := cFstA (PAM M) r1
          let r2 := cSndA (PAM M) r1
          let L := cFstA (PAM M) r2
          let R := cSndA (PAM M) r2
          cPairA (PAM M) (succA (PAM M) q) (cPairA (PAM M) L (cPairA (PAM M) h R)) := by
        funext u
        simp only [trCode, hfstM, hsndM, succA_pam]
      rw [heq]
      have fq := pa_definableFun1_cFst hPA
      have fr1 := pa_definableFun1_cSnd hPA
      have fh := (pa_definableFun1_cFst hPA).comp fr1
      have fr2 := (pa_definableFun1_cSnd hPA).comp fr1
      have fL := (pa_definableFun1_cFst hPA).comp fr2
      have fR := (pa_definableFun1_cSnd hPA).comp fr2
      exact DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.succ.comp fq)
        (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fL
          (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fh fR))
    have hP : Definable1 (PAM M) (fun m => ∃ a b : PAM M,
        ∀ i : PAM M, leA (PAM M) i m → betaA (PAM M) a b i = trCode (betaA (PAM M) c d i)) := by
      let fm : PAM M → PAM M := cFstA (PAM M)
      let fa : PAM M → PAM M := fun u => cFstA (PAM M) (cSndA (PAM M) u)
      let fb : PAM M → PAM M := fun u => cSndA (PAM M) (cSndA (PAM M) u)
      have hfm := pa_definableFun1_cFst hPA
      have hfa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have hfb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_u : DefinableFun2 (PAM M) (fun u i => betaA (PAM M) (fa u) (fb u) i) := by
        have heq : (fun u i => betaA (PAM M) (fa u) (fb u) i) =
            fun u i =>
              modA (PAM M) (fa u) (addA (PAM M) (ofNatA (PAM M) 1) (mulA (PAM M) (succA (PAM M) i)
              (fb u))) := by
          funext u i
          change modA (PAM M) (fa u) (succA (PAM M) (mulA (PAM M) (succA (PAM M) i) (fb u))) =
            modA (PAM M) (fa u) (addA (PAM M) (ofNatA (PAM M) 1) (mulA (PAM M) (succA (PAM M) i)
              (fb u)))
          rw [show ofNatA (PAM M) 1 = succA (PAM M) (zeroA (PAM M)) from rfl, pa_succ_add hPA,
            pa_zero_add hPA]
        rw [heq]
        exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA (PAM M) 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
              (DefinableFun2.comp_left hfb)))
      have hrhs : DefinableFun1 (PAM M) (fun i => trCode (betaA (PAM M) c d i)) :=
        htrCode_def.comp (pa_definableFun1_beta hPA (DefinableFun1.const c)
          (DefinableFun1.const d) DefinableFun1.id)
      exact Definable1.ex_pair hPA
        (R := fun m a b => ∀ i : PAM M,
          leA (PAM M) i m → betaA (PAM M) a b i = trCode (betaA (PAM M) c d i))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hfm)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hrhs))))
    have hmap : ∀ m : PAM M, ∃ a b : PAM M,
        ∀ i : PAM M, leA (PAM M) i m → betaA (PAM M) a b i = trCode (betaA (PAM M) c d i) := by
      refine pa_induction hPA hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA (PAM M)) (zeroA (PAM M)) (zeroA (PAM M))
            (trCode (betaA (PAM M) c d (zeroA (PAM M)))) with ⟨a0, b0, _, hb0⟩
        exact ⟨a0, b0, fun i hi => by rw [pa_le_antisymm hPA hi (pa_zero_le hPA i), hb0]⟩
      · rintro m ⟨a, b, ha⟩
        rcases pa_beta_extend hPA a b (succA (PAM M) m)
            (trCode (betaA (PAM M) c d (succA (PAM M) m))) with ⟨a', b', hag, hs⟩
        refine ⟨a', b', fun i hi => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with him | rfl
        · exact (hag i ((pa_lt_succ_iff_le hPA).mpr him)).trans (ha i him)
        · exact hs
    rcases hmap n with ⟨a0, b0, ha0⟩
    have hfin_step := arithStepA_of_mStep (M := M) hcompat f
    rw [hnone] at hfin_step
    rcases hfin_step with ⟨z_halt, hstep_halt, hq_halt⟩
    rcases pa_beta_extend hPA a0 b0 (succA (PAM M) n) z_halt with ⟨a, b, hag, hsn⟩
    refine ⟨succA (PAM M) n, a, b, z_halt, ⟨?_, ?_, hsn⟩, hq_halt⟩
    · rw [hag (zeroA (PAM M)) ((pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA n)),
        ha0 (zeroA (PAM M)) (pa_zero_le hPA n), betaA_pam_eq, zeroA_pam, h0, htrCode_spec,
        mCfgToZCode_mInit]
    · intro i hi
      have hi_le : leA (PAM M) i n := (pa_lt_succ_iff_le hPA).mp hi
      by_cases hin : i = n
      · subst hin
        rw [hag i hi, ha0 i (pa_le_refl hPA i), betaA_pam_eq, hn, htrCode_spec, hsn]
        exact hstep_halt
      · have hi_lt : ltA (PAM M) i n := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_le, hin⟩
        have hsi_le : leA (PAM M) (succA (PAM M) i) n := by
          rcases hi_lt with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← pa_add_succ hPA]⟩
        have hsi_lt : ltA (PAM M) (succA (PAM M) i) (succA (PAM M) n) :=
          (pa_lt_succ_iff_le hPA).mpr hsi_le
        rcases hsteps i ((ltA_pam_iff i n).mp hi_lt) with ⟨x, y, hx, hy, hst⟩
        rw [hag i hi, ha0 i hi_le, betaA_pam_eq, hx, htrCode_spec,
          hag (succA (PAM M) i) hsi_lt, ha0 (succA (PAM M) i) hsi_le, betaA_pam_eq, succA_pam,
          hy, htrCode_spec]
        have hst' := arithStepA_of_mStep (M := M) hcompat x
        rwa [hst] at hst'
  · -- Backward: `(∃ k a b, IsHaltingHistoryA (PAM M) tm k a b) → mHalts M cm`
    rintro ⟨k, a, b, z_halt, ⟨h0, hsteps, hk⟩, hq0⟩
    let Inv : PAM M → Prop := fun m =>
      (∃ i : PAM M, leA (PAM M) i m ∧ ∃ c : MCfg N M,
        betaA (PAM M) a b i = mCfgToZCode c ∧ mStep cm c = none ∧ mTracesTo cm i mInit c) ∨
      (leA (PAM M) m k → ∃ c : MCfg N M,
        betaA (PAM M) a b m = mCfgToZCode c ∧ mTracesTo cm m mInit c)
    -- Express `Inv` using `PADefN 1` (`pam_ind_pred`) via `paDef_mTracesToCode` +
    -- `paDef_mHaltedCode`!
    let zToM : PAM M → PAM M := fun z =>
      let q1 := cFstA (PAM M) z
      let rest := cSndA (PAM M) z
      let L := cFstA (PAM M) rest
      let cr := cSndA (PAM M) rest
      let h := cFstA (PAM M) cr
      let R := cSndA (PAM M) cr
      mPair (subA (PAM M) q1 (ofNatA (PAM M) 1)) (mPair h (mPair L R))
    have hzToM_spec : ∀ c : MCfg N M, zToM (mCfgToZCode c) = mEncodeCfg c := fun c => by
      simp only [zToM, mCfgToZCode, cFstA, cSndA, pa_cUnpair_cPair hPA, mEncodeCfg]
      have hsub : subA (PAM M) ((c.state.val + 1 : ℕ) : PAM M) (ofNatA (PAM M) 1) =
        (c.state.val : PAM M) := by
        apply pa_sub_eq_of_add_eq hPA
        simp only [addA_pam, ofNatA_pam, Nat.cast_add, Nat.cast_one]
        ring
      rw [hsub]
    have hmCfgToZCode_of_eq : ∀ (z : PAM M) (c : MCfg N M),
        cFstA (PAM M) z = ((c.state.val + 1 : ℕ) : PAM M) → zToM z = mEncodeCfg c →
        z = mCfgToZCode c := fun z c hq hm => by
      have h1 : (c.state.val : PAM M) = subA (PAM M) (cFstA (PAM M) z) (ofNatA (PAM M) 1) := by
        rw [hq]
        exact (pa_sub_eq_of_add_eq hPA
          (by simp only [addA_pam, ofNatA_pam, Nat.cast_add, Nat.cast_one]; ring)).symm
      obtain ⟨_, h2⟩ := mPair_injective hm
      obtain ⟨hh, h3⟩ := mPair_injective h2
      obtain ⟨hL, hR⟩ := mPair_injective h3
      unfold mCfgToZCode
      rw [← hq, ← hL, ← hh, ← hR]
      simp only [pa_cPair_cUnpair hPA]
    -- Use `paDef_mTracesToCode` + `paDef_mHaltedCode` to get `PADefN 1 Inv`
    have hzToM_paFun : ∀ {j : ℕ} {f : (Fin j → PAM M) → PAM M},
        PAFunN j f → PAFunN j (fun args => zToM (f args)) := by
      intro j f hf
      -- Use `mUnpair` (`paFun_mUnpair`) since `cPairA x y = mPair x y`.
      have hsub1 : ∀ x : PAM M, subA (PAM M) x (ofNatA (PAM M) 1) = x - 1 := fun x => by
        rcases pa_cases hPA x with rfl | ⟨y, rfl⟩
        · rw [zeroA_pam, sub_eq_zero_of_le_pam (zero_le_pam _)]
          have hne : ¬ ∃ d : PAM M, addA (PAM M) (ofNatA (PAM M) 1) d = zeroA (PAM M) := by
            rintro ⟨d, hd⟩
            rw [show ofNatA (PAM M) 1 = succA (PAM M) (zeroA (PAM M)) from rfl,
              pa_succ_add hPA] at hd
            exact pa_succ_ne_zero hPA _ hd
          exact dite_eq_right hne
        · rw [succA_pam]
          have h1 : subA (PAM M) (y + 1) (ofNatA (PAM M) 1) = y :=
            pa_sub_eq_of_add_eq hPA (by simp only [addA_pam, ofNatA_pam]; ring)
          rw [h1, add_sub_cancel_right_pam]
      have heq : (fun args => zToM (f args)) = fun args =>
          let z := f args
          let q1 := (mUnpair z).1
          let rest := (mUnpair z).2
          let L := (mUnpair rest).1
          let cr := (mUnpair rest).2
          let h := (mUnpair cr).1
          let R := (mUnpair cr).2
          mPair (q1 - 1) (mPair h (mPair L R)) := by
        funext args
        simp only [zToM, ← hfstM, ← hsndM, hsub1]
      rw [heq]
      have hq1 := paFun_mUnpair_fst hf
      have hrest := paFun_mUnpair_snd hf
      have hL := paFun_mUnpair_fst hrest
      have hcr := paFun_mUnpair_snd hrest
      have hh := paFun_mUnpair_fst hcr
      have hR := paFun_mUnpair_snd hcr
      exact paFun_mPair (paFun_sub hq1 (paFun_const 1))
        (paFun_mPair hh (paFun_mPair hL hR))
    have hBeta_eq_mBeta : ∀ i : PAM M, betaA (PAM M) a b i = mBeta a b i :=
      fun i => betaA_pam_eq a b i
    have hValidZ : ∀ {j : ℕ} {fi : (Fin j → PAM M) → PAM M}, PAFunN j fi →
        PADefN j (fun args => ∃ c : MCfg N M,
          betaA (PAM M) a b (fi args) = mCfgToZCode c ∧ mTracesTo cm (fi args) mInit c) := by
      intro j fi hfi
      have hbz : PAFunN j (fun args => mBeta a b (fi args)) :=
        paFun_mBeta (paFun_const a) (paFun_const b) hfi
      have htr :=
        paDef_mTracesToCode cm hfi (paFun_const (mEncodeCfg (mInit : MCfg N M))) (hzToM_paFun hbz)
      have hqpos : PADefN j (fun args => 0 < (mUnpair (mBeta a b (fi args))).1) :=
        paDef_lt (paFun_const 0) (paFun_mUnpair_fst hbz)
      refine paDefN_congr (fun args => ?_) (paDef_and hqpos htr)
      constructor
      · rintro ⟨hqpos', a0, c, ha0, hc, htr'⟩
        have ha0' : a0 = mInit := mEncodeCfg_injective ha0.symm
        subst ha0'
        have hfst : cFstA (PAM M) (mBeta a b (fi args)) = (mUnpair (mBeta a b (fi args))).1 :=
          (hfstM _).symm
        have hqeq : cFstA (PAM M) (mBeta a b (fi args)) = ((c.state.val + 1 : ℕ) : PAM M) := by
          obtain ⟨hqsub, _⟩ := mPair_injective hc
          have hsub : subA (PAM M) (cFstA (PAM M) (mBeta a b (fi args))) (ofNatA (PAM M) 1) =
            (c.state.val : PAM M) := hqsub
          rcases hqpos' with ⟨r, hr⟩
          have hq_succ : cFstA (PAM M) (mBeta a b (fi args)) = r + 1 := by
            rw [hfst, ← hr]; ring
          have hr_eq : r = (c.state.val : PAM M) := by
            rw [hq_succ] at hsub
            have h1 : subA (PAM M) (r + 1) (ofNatA (PAM M) 1) = r :=
              pa_sub_eq_of_add_eq hPA (by simp only [addA_pam, ofNatA_pam]; ring)
            exact h1.symm.trans hsub
          rw [hq_succ, hr_eq, Nat.cast_add, Nat.cast_one]
        refine ⟨c, ?_, htr'⟩
        rw [hBeta_eq_mBeta]
        exact hmCfgToZCode_of_eq (mBeta a b (fi args)) c hqeq hc
      · rintro ⟨c, hbc, htr'⟩
        rw [hBeta_eq_mBeta] at hbc
        refine ⟨?_, mInit, c, rfl, by rw [hbc, hzToM_spec], htr'⟩
        have hfst : (mUnpair (mBeta a b (fi args))).1 = ((c.state.val + 1 : ℕ) : PAM M) := by
          rw [hbc, mCfgToZCode, cPairA_pam_eq, mUnpair_mPair]
        rw [hfst]
        exact ⟨(c.state.val : PAM M), by simp [Nat.cast_add, Nat.cast_one]; ring⟩
    have hInv_def : PADefN 1 (fun args : Fin 1 → PAM M => Inv (args 0)) := by
      have hleft : PADefN 1 (fun args : Fin 1 → PAM M =>
          ∃ i : PAM M, leA (PAM M) i (args 0) ∧ ∃ c : MCfg N M,
            betaA (PAM M) a b i = mCfgToZCode c ∧ mStep cm c = none ∧ mTracesTo cm i mInit c) := by
        have h2 : PADefN 2 (fun w : Fin 2 → PAM M =>
            w (Fin.last 1) ≤ w 0 ∧
            (∃ c : MCfg N M, betaA (PAM M) a b (w (Fin.last 1)) = mCfgToZCode c ∧
              mTracesTo cm (w (Fin.last 1)) mInit c) ∧
            (∃ c : MCfg N M, zToM (mBeta a b (w (Fin.last 1))) = mEncodeCfg c ∧
              mStep cm c = none)) :=
          paDef_and (paDef_le (paFun_proj (Fin.last 1)) (paFun_proj 0))
            (paDef_and (hValidZ (paFun_proj (Fin.last 1)))
              (paDef_mHaltedCode cm (hzToM_paFun (paFun_mBeta (paFun_const a) (paFun_const b)
                (paFun_proj (Fin.last 1))))))
        refine paDefN_congr (fun args => ?_) (paDef_ex h2)
        refine exists_congr fun i => ?_
        simp only [Fin.snoc_last, leA_pam_iff]
        constructor
        · rintro ⟨hle, ⟨c, hbc, htr⟩, ⟨c', hzm, hnone⟩⟩
          rw [hBeta_eq_mBeta] at hbc
          rw [hbc, hzToM_spec] at hzm
          have hc_eq : c = c' := mEncodeCfg_injective hzm
          subst hc_eq
          exact ⟨hle, c, by rwa [hBeta_eq_mBeta], hnone, htr⟩
        · rintro ⟨hle, c, hbc, hnone, htr⟩
          refine ⟨hle, ⟨c, hbc, htr⟩, ⟨c, ?_, hnone⟩⟩
          rw [← hBeta_eq_mBeta, hbc, hzToM_spec]
      have hright : PADefN 1 (fun args : Fin 1 → PAM M =>
          leA (PAM M) (args 0) k → ∃ c : MCfg N M,
            betaA (PAM M) a b (args 0) = mCfgToZCode c ∧ mTracesTo cm (args 0) mInit c) :=
        paDef_imp (paDef_le (paFun_proj 0) (paFun_const k)) (hValidZ (paFun_proj 0))
      exact paDef_or hleft hright
    have hall : ∀ m : PAM M, Inv m := by
      refine ind1 hInv_def ?_ ?_
      · right
        intro _
        exact ⟨mInit, h0.trans mCfgToZCode_mInit.symm, mTracesTo_zero cm mInit⟩
      · intro m ih
        rcases ih with ⟨i, hi, c, hbc, hnone, htr⟩ | hlive
        · left
          exact ⟨i, pa_le_trans hPA hi ⟨1, rfl⟩, c, hbc, hnone, htr⟩
        · by_cases hmk : leA (PAM M) (m + 1) k
          · have hm_lt : ltA (PAM M) m k := by
              rcases hmk with ⟨r, hr⟩
              exact ⟨r, by rw [← hr]; simp only [addA_pam, succA_pam]; ring⟩
            have hm_le : leA (PAM M) m k := ((pa_lt_iff_le_and_ne hPA).mp hm_lt).1
            rcases hlive hm_le with ⟨c, hbc, htr⟩
            have hst_sim := arithStepA_of_mStep (M := M) hcompat c
            cases hmc : mStep cm c with
            | none =>
              left
              exact ⟨m, ⟨1, rfl⟩, c, hbc, hmc, htr⟩
            | some c' =>
              rw [hmc] at hst_sim
              right
              intro _
              have hstep_m := hsteps m hm_lt
              rw [hbc] at hstep_m
              have hnext_eq : betaA (PAM M) a b (m + 1) = mCfgToZCode c' := by
                rw [← succA_pam]
                exact arithStepA_det_pam hstep_m hst_sim
              exact ⟨c', hnext_eq, mTracesTo_snoc htr hmc⟩
          · right
            intro hle
            exact absurd hle hmk
    rcases hall k with ⟨i, _, c, _, hnone, htr⟩ | hlive
    · exact ⟨i, c, htr, hnone⟩
    · rcases hlive (pa_le_refl hPA k) with ⟨c, hbc, _⟩
      rw [hk] at hbc
      have hq_pos : cFstA (PAM M) z_halt = ((c.state.val + 1 : ℕ) : PAM M) := by
        rw [hbc, mCfgToZCode]
        simp [cFstA, pa_cUnpair_cPair hPA]
      rw [hq0] at hq_pos
      have hcast : ((c.state.val + 1 : ℕ) : PAM M) = succA (PAM M) (ofNatA (PAM M) c.state.val) :=
        by
        rw [succA_pam, ofNatA_pam, Nat.cast_add, Nat.cast_one]
      exact (pa_succ_ne_zero hPA (ofNatA (PAM M) c.state.val) (hcast.symm.trans hq_pos.symm)).elim

/-- Specialized halting bridge for `Machines.zf173` and `ZfcIndependentTm.recordMachine`. -/
theorem mHalts_zf173_iff_sigma1Halts :
    mHalts M Machines.zf173 ↔ (PAM M ⊨ sigma1Halts ZfcIndependentTm.recordMachine) :=
  mHalts_iff_sigma1Halts recordMachine_tmCompat_zf173

end HaltsBridge

end ConjectureMachines.Semantics.PA.Zf173
