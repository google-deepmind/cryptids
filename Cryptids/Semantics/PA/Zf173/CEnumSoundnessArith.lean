/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.CEnumSimArith
public import Cryptids.Semantics.PA.Zf173.ArithVMSoundness
public import Cryptids.Semantics.PA.Zf173.CEnumSoundnessBase

/-!
# End-to-End Arithmetic Equivalence Inside Any `A ⊨ PA` (`CEnumSoundnessArith`)

Proves internal enumerator soundness (`ArithRMHalts → CInconsistentA`) by combining:
- `ZfcIndependentTm.Sigma1.cEnumStep_sim_recordProgA` (`CEnumSimArith`)
- `Cryptids.Semantics.PA.Zf173.CEnumSoundnessBase` (`CStoreProofInv`, `cStoreProofInv_step`,
  `cEnumStepA_ne_of_some`)
- `Cryptids.Semantics.PA.Zf173.ArithVMSoundness` (`recordMachine_sigma1Halts_iff_rmHalts`,
  `arithRMStepCode_det`)

to establish, inside **every** first-order model `A ⊨ PA`:

  `sigma1Halts_iff_cInconsistentA : (A ⊨ sigma1Halts recordMachine) ↔ CInconsistentA A`
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open FirstOrder FirstOrder.Language
open ZfcIndependentTm.VMCorrectness

section RMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_definableFun1_beta_ab' (a b : A) :
    DefinableFun1 A (fun i => betaA A a b i) :=
  pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) DefinableFun1.id

/-- Shifted agreement of two `ArithRMReaches` traces starting from the same state at offset `i₀`. -/
theorem arithRMReaches_shift_agree {R P : ℕ} {prog : RMProg R P}
    {k a b m am bm i₀ : A} {s₀ sₖ s₁ s_mid : ArithRMState A R P}
    (h1 : ArithRMReaches A prog k a b s₀ sₖ)
    (hmid : betaA A a b i₀ = encodeRMStateA A s_mid)
    (h2 : ArithRMReaches A prog m am bm s_mid s₁) :
    ∀ j : A, leA A (addA A i₀ j) k → leA A j m →
      betaA A a b (addA A i₀ j) = betaA A am bm j := by
  have hdef : Definable1 A (fun j =>
      leA A (addA A i₀ j) k → leA A j m → betaA A a b (addA A i₀ j) = betaA A am bm j) := by
    have hadd := DefinableFun1.add_left i₀
    exact (Definable1.comp2 Definable2.le hadd (DefinableFun1.const k)).imp
      ((Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const m)).imp
        (Definable1.eq_funs ((pa_definableFun1_beta_ab' hPA a b).comp hadd)
          (pa_definableFun1_beta_ab' hPA am bm)))
  refine pa_induction hPA hdef ?_ ?_
  · intro _ _; rw [pa_add_zero hPA, hmid, h2.1]
  · intro j ih hle_k hle_m
    have hlt1 : ltA A (addA A i₀ j) k := by
      rcases hle_k with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_add_succ hPA, pa_add_succ hPA, pa_succ_add hPA]⟩
    have hlt2 : ltA A j m := by
      rcases hle_m with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt1).1 ((pa_lt_iff_le_and_ne hPA).mp hlt2).1
    have hs1 := h1.2.1 (addA A i₀ j) hlt1
    have hs2 := h2.2.1 j hlt2
    rw [← hcur] at hs2
    rw [pa_add_succ hPA]
    exact arithRMStepCode_det hPA hs1 hs2

/-- Once an `ArithRMReaches` trace hits a `.halt` state `s_h`, it stays constant at `s_h`. -/
theorem arithRMReaches_halted_const {R P : ℕ} {prog : RMProg R P}
    {m a b t : A} {s₀ s₁ s_h : ArithRMState A R P}
    (hr : ArithRMReaches A prog m a b s₀ s₁)
    (ht : betaA A a b t = encodeRMStateA A s_h)
    (hh : prog s_h.pc = .halt) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = encodeRMStateA A s_h := by
  have hdef : Definable1 A (fun d =>
      leA A (addA A t d) m → betaA A a b (addA A t d) = encodeRMStateA A s_h) := by
    have hadd := DefinableFun1.add_left t
    exact (Definable1.comp2 Definable2.le hadd (DefinableFun1.const m)).imp
      (Definable1.eq_funs ((pa_definableFun1_beta_ab' hPA a b).comp hadd)
        (DefinableFun1.const (encodeRMStateA A s_h)))
  refine pa_induction hPA hdef ?_ ?_
  · intro _; rw [pa_add_zero hPA, ht]
  · intro d ih hle
    have hlt : ltA A (addA A t d) m := by
      rcases hle with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, pa_add_succ hPA, pa_add_succ hPA, pa_succ_add hPA]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hstep := hr.2.1 (addA A t d) hlt
    rw [hcur] at hstep
    have hstay : ArithRMStepCode A prog (encodeRMStateA A s_h) (encodeRMStateA A s_h) :=
      ⟨s_h, s_h, rfl, rfl, by unfold ArithRMStep; rw [hh]⟩
    rw [pa_add_succ hPA]
    exact arithRMStepCode_det hPA hstep hstay

/-- **Core RM Budget-Advancement Lemma**: given a halting RM trace `(k, a, b)` ending at `s_halt`,
any `ArithRMReaches` from `s` (at index `i₀` with `i₀ + d₀ = k`) to a distinct non-halted state `s'`
strictly decreases the remaining RM step budget (`d₁ < d₀`). -/
theorem arithRMReaches_advance_nonhalted {R P : ℕ} {prog : RMProg R P}
    {k a b i₀ d₀ m am bm : A} {s₀ s_halt s s' : ArithRMState A R P}
    (hhalt_tr : ArithRMReaches A prog k a b s₀ s_halt)
    (hhalt : prog s_halt.pc = .halt)
    (hid : addA A i₀ d₀ = k)
    (hcur : betaA A a b i₀ = encodeRMStateA A s)
    (hreach : ArithRMReaches A prog m am bm s s')
    (hs'_live : prog s'.pc ≠ .halt)
    (hne : s ≠ s') :
    ∃ d₁ : A, addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = encodeRMStateA A s' ∧ ltA A d₁ d₀ := by
  rcases pa_le_total hPA m d₀ with ⟨d₁, hmd⟩ | ⟨r, hdr⟩
  · have him_le_k : leA A (addA A i₀ m) k :=
      ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid]⟩
    have hag := arithRMReaches_shift_agree hPA hhalt_tr hcur hreach m him_le_k (pa_le_refl hPA m)
    rw [hreach.2.2] at hag
    have hm_ne : m ≠ zeroA A := by
      intro hm0
      rw [hm0, pa_add_zero hPA, hcur] at hag
      exact hne (pa_encodeRMState_inj hPA hag)
    rcases pa_cases hPA m with hm0 | ⟨m', rfl⟩
    · exact absurd hm0 hm_ne
    · refine ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid], hag, ⟨m', ?_⟩⟩
      rw [pa_add_succ hPA, pa_add_comm hPA d₁ m', ← pa_succ_add hPA, hmd]
  · have hd0_le_m : leA A d₀ m := ⟨r, hdr⟩
    have hag := arithRMReaches_shift_agree hPA hhalt_tr hcur hreach d₀
      (by rw [hid]; exact pa_le_refl hPA k) hd0_le_m
    rw [hid, hhalt_tr.2.2] at hag
    have hconst := arithRMReaches_halted_const hPA hreach hag.symm hhalt r
      (by rw [hdr]; exact pa_le_refl hPA m)
    rw [hdr, hreach.2.2] at hconst
    have hseq := pa_encodeRMState_inj hPA hconst
    rw [hseq] at hs'_live
    exact absurd hhalt hs'_live

omit [L_arith.Structure A] hPA in
private theorem recordTree_pcCand_ne_halt :
    (recordTree.toRMProg id) ⟨21, by decide⟩ ≠ .halt := by
  decide

omit [L_arith.Structure A] hPA in
private theorem recordTree_size_gtCand : 21 < recordTree.size := by
  rw [recordTree_size]; decide

/-- Program counter `21` (the `cEnumStep` loop head) of `recordTree.toRMProg id`. -/
private abbrev pcCand : Fin recordTree.size := ⟨21, recordTree_size_gtCand⟩

omit hPA in
/-- Code of the register machine state at the loop head holding store `st`. -/
private noncomputable def encAtCand (st : CStoreA A) : A :=
  encodeRMStateA A (⟨pcCand, storeToRegsA A st⟩ : ArithRMState A recordNumRegs recordTree.size)

omit hPA in
private theorem storeToRegsA_ne_of_ne {st st' : CStoreA A}
    (h : st'.np ≠ st.np ∨ st'.pl ≠ st.pl) :
    (⟨pcCand, storeToRegsA A st⟩ : ArithRMState A recordNumRegs recordTree.size) ≠
      ⟨pcCand, storeToRegsA A st'⟩ := by
  intro heq
  have hregs := congrArg ArithRMState.regs heq
  rcases h with hnp | hpl
  · exact hnp (congrFun hregs ⟨0, by decide⟩).symm
  · exact hpl (congrFun hregs ⟨8, by decide⟩).symm

omit hPA in
private theorem arithRMHalts_treeProg_of_recordLogicalProg
    {s : ArithRMState A recordNumRegs recordTree.size}
    (hh : ArithRMHalts A recordLogicalProg ⟨s.pc.cast recordTree_size, s.regs⟩) :
    ArithRMHalts A (recordTree.toRMProg id) s := by
  have hcast_eq : recordTree.size = recordProgLen := recordTree_size
  cases hcast_eq
  exact hh

omit hPA in
private theorem arithRecordCanonicalState_eq_storeToRegsA' :
    arithRecordCanonicalState A =
      ⟨pcCand.cast recordTree_size, storeToRegsA A (cInitStoreA A)⟩ := by
  cases h : arithRecordCanonicalState A with
  | mk pc regs =>
    have hpc : pc = pcCand.cast recordTree_size := by
      have := congrArg ArithRMState.pc h
      simpa [arithRecordCanonicalState, ArithRMState.ofNat, recordCanonicalState] using this.symm
    have hregs : regs = storeToRegsA A (cInitStoreA A) := by
      have := congrArg ArithRMState.regs h
      have h' : regs = fun i => ofNatA A (recordCanonicalState.regs i) := by
        simpa [arithRecordCanonicalState, ArithRMState.ofNat] using this.symm
      rw [h']; funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
    rw [hpc, hregs]

omit hPA in
private theorem encAtCand_eq (st : CStoreA A) :
    encAtCand st =
      cPairA A (ofNatA A 21) (cPairA A st.np (cPairA A st.mem.t (cPairA A st.mem.w
        (cPairA A (zeroA A) (cPairA A st.mem.d (cPairA A st.mem.h
          (cPairA A (zeroA A) (cPairA A (zeroA A) (cPairA A st.pl (zeroA A)))))))))) := rfl

private theorem pa_definableFun1_cPairA_f' {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

private theorem definableFun1_encAtCand_dec :
    DefinableFun1 A (fun w => encAtCand (decodeCStoreA A (cSndA A w))) := by
  have fstc : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
  have fnp : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).np) :=
    (pa_definableFun1_cFst hPA).comp fstc
  have fpl : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).pl) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp fstc)
  have fm : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A w))) :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fstc)
  have ft : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.t) :=
    (pa_definableFun1_cFst hPA).comp fm
  have fw : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.w) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp fm)
  have fd : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.d) :=
    (pa_definableFun1_cFst hPA).comp
      ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fm))
  have fh : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.h) :=
    (pa_definableFun1_cSnd hPA).comp
      ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fm))
  have heq : (fun w => encAtCand (decodeCStoreA A (cSndA A w))) =
      (fun w => cPairA A (ofNatA A 21)
        (cPairA A (decodeCStoreA A (cSndA A w)).np
          (cPairA A (decodeCStoreA A (cSndA A w)).mem.t
            (cPairA A (decodeCStoreA A (cSndA A w)).mem.w
              (cPairA A (zeroA A)
                (cPairA A (decodeCStoreA A (cSndA A w)).mem.d
                  (cPairA A (decodeCStoreA A (cSndA A w)).mem.h
                    (cPairA A (zeroA A) (cPairA A (zeroA A)
                      (cPairA A (decodeCStoreA A (cSndA A w)).pl (zeroA A))))))))))) := by
    funext w; exact encAtCand_eq _
  rw [heq]
  exact pa_definableFun1_cPairA_f' hPA (DefinableFun1.const _)
    (pa_definableFun1_cPairA_f' hPA fnp (pa_definableFun1_cPairA_f' hPA ft
      (pa_definableFun1_cPairA_f' hPA fw (pa_definableFun1_cPairA_f' hPA
        (DefinableFun1.const (zeroA A)) (pa_definableFun1_cPairA_f' hPA fd
          (pa_definableFun1_cPairA_f' hPA fh (pa_definableFun1_cPairA_f' hPA
            (DefinableFun1.const (zeroA A)) (pa_definableFun1_cPairA_f' hPA
              (DefinableFun1.const (zeroA A)) (pa_definableFun1_cPairA_f' hPA fpl
                (DefinableFun1.const (zeroA A)))))))))))

private theorem definable2_cStoreProofInv_dec :
    Definable2 A (fun (_ w : A) => CStoreProofInv A hPA (decodeCStoreA A (cSndA A w))) := by
  have fstc : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
  have fm : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A w))) :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fstc)
  have ft : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.t) :=
    (pa_definableFun1_cFst hPA).comp fm
  have fw : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.w) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp fm)
  have fh : DefinableFun1 A (fun w => (decodeCStoreA A (cSndA A w)).mem.h) :=
    (pa_definableFun1_cSnd hPA).comp
      ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fm))
  refine Definable2.of_right ?_
  unfold CStoreProofInv
  exact (Definable1.comp_fun (pa_definable1_cProofSwA hPA) ft).and
    ((Definable1.comp_fun (pa_definable1_cProofSwA hPA) fh).and
      (Definable1.comp_fun (pa_definable1_cStackAllProofA hPA) fw))

private theorem definable1_enumInv (k a b : A) :
    Definable1 A (fun d : A => ∀ w : A,
      addA A (cFstA A w) d = k →
      betaA A a b (cFstA A w) = encAtCand (decodeCStoreA A (cSndA A w)) →
      CStoreProofInv A hPA (decodeCStoreA A (cSndA A w)) →
      CInconsistentA A) := by
  refine Definable1.all ?_
  have fi : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
  have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
    Definable2.eq_fun2
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
      (DefinableFun2.const k)
  have h2 : Definable2 A (fun (_ w : A) => betaA A a b (cFstA A w) =
      encAtCand (decodeCStoreA A (cSndA A w))) :=
    Definable2.of_right (Definable1.eq_funs ((pa_definableFun1_beta_ab' hPA a b).comp fi)
      (definableFun1_encAtCand_dec hPA))
  exact h1.imp (h2.imp ((definable2_cStoreProofInv_dec hPA).imp
    (Definable2.const (CInconsistentA A))))

/-- Loop invariant for the backward enumerator soundness induction. -/
private def EnumInv (k a b d : A) : Prop :=
  ∀ w : A,
    addA A (cFstA A w) d = k →
    betaA A a b (cFstA A w) = encAtCand (decodeCStoreA A (cSndA A w)) →
    CStoreProofInv A hPA (decodeCStoreA A (cSndA A w)) →
    CInconsistentA A

private theorem enumInv_step {k a b : A} {s_halt : ArithRMState A recordNumRegs recordTree.size}
    (hhalt_tr : ArithRMReaches A (recordTree.toRMProg id) k a b
      ⟨pcCand, storeToRegsA A (cInitStoreA A)⟩ s_halt)
    (hhalt_pc : (recordTree.toRMProg id) s_halt.pc = .halt)
    (d : A) (ih : ∀ y : A, ltA A y d → EnumInv hPA k a b y) : EnumInv hPA k a b d := by
  intro w hid hcur hinv
  have hstep_inv := cStoreProofInv_step hPA hinv
  have hsim := cEnumStep_sim_recordProgA hPA (decodeCStoreA A (cSndA A w))
  cases hce : cEnumStepA A (decodeCStoreA A (cSndA A w)) with
  | none =>
    rw [hce] at hstep_inv
    exact hstep_inv
  | some st' =>
    rw [hce] at hstep_inv hsim
    rcases hsim with ⟨len, am, bm, hreach⟩
    have hne : (⟨pcCand, storeToRegsA A (decodeCStoreA A (cSndA A w))⟩ :
          ArithRMState A recordNumRegs recordTree.size) ≠ ⟨pcCand, storeToRegsA A st'⟩ :=
      storeToRegsA_ne_of_ne (cEnumStepA_ne_of_some hPA hce)
    have hcur' : betaA A a b (cFstA A w) =
        encodeRMStateA A (⟨pcCand, storeToRegsA A (decodeCStoreA A (cSndA A w))⟩ :
          ArithRMState A recordNumRegs recordTree.size) := hcur
    rcases arithRMReaches_advance_nonhalted hPA hhalt_tr hhalt_pc hid hcur' hreach
        recordTree_pcCand_ne_halt hne with ⟨d', hid', hbm, hd'_lt⟩
    have hw'1 : cFstA A (cPairA A (addA A (cFstA A w) len) (encodeCStoreA A st')) =
        addA A (cFstA A w) len := by
      simp only [cFstA, pa_cUnpair_cPair hPA]
    have hw'2 : decodeCStoreA A
        (cSndA A (cPairA A (addA A (cFstA A w) len) (encodeCStoreA A st'))) = st' := by
      simp only [cSndA, pa_cUnpair_cPair hPA, pa_decodeCStoreA_encode hPA]
    have h1 : addA A (cFstA A (cPairA A (addA A (cFstA A w) len) (encodeCStoreA A st'))) d' = k :=
      by
      rw [hw'1]; exact hid'
    have h2 : betaA A a b (cFstA A (cPairA A (addA A (cFstA A w) len) (encodeCStoreA A st'))) =
        encAtCand (decodeCStoreA A
          (cSndA A (cPairA A (addA A (cFstA A w) len) (encodeCStoreA A st')))) := by
      rw [hw'1, hw'2]; exact hbm
    have h3 : CStoreProofInv A hPA (decodeCStoreA A
        (cSndA A (cPairA A (addA A (cFstA A w) len) (encodeCStoreA A st')))) := by
      rw [hw'2]; exact hstep_inv
    exact ih d' hd'_lt _ h1 h2 h3

/-- **Backward Enumerator Soundness Inside Any `A ⊨ PA`**:
if `recordLogicalProg` halts from `arithRecordCanonicalState A`, then `CInconsistentA A`. -/
theorem cInconsistentA_of_rmHalts
    (hrm : ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A)) :
    CInconsistentA A := by
  rw [arithRecordCanonicalState_eq_storeToRegsA'] at hrm
  have hrm' : ArithRMHalts A (recordTree.toRMProg id)
      (⟨pcCand, storeToRegsA A (cInitStoreA A)⟩ : ArithRMState A recordNumRegs recordTree.size) :=
    arithRMHalts_treeProg_of_recordLogicalProg
      (s := ⟨pcCand, storeToRegsA A (cInitStoreA A)⟩) hrm
  rcases hrm' with ⟨k, a, b, s_halt, hhalt_tr, hhalt_pc⟩
  have hdef : Definable1 A (EnumInv hPA k a b) := definable1_enumInv hPA k a b
  have hall : ∀ d : A, EnumInv hPA k a b d :=
    pa_strong_induction hPA hdef (enumInv_step hPA hhalt_tr hhalt_pc)
  have hw0_1 : cFstA A (cPairA A (zeroA A) (encodeCStoreA A (cInitStoreA A))) = zeroA A := by
    simp only [cFstA, pa_cUnpair_cPair hPA]
  have hw0_2 : decodeCStoreA A
      (cSndA A (cPairA A (zeroA A) (encodeCStoreA A (cInitStoreA A)))) = cInitStoreA A := by
    simp only [cSndA, pa_cUnpair_cPair hPA, pa_decodeCStoreA_encode hPA]
  have h1 : addA A (cFstA A (cPairA A (zeroA A) (encodeCStoreA A (cInitStoreA A)))) k = k := by
    rw [hw0_1, pa_zero_add hPA]
  have h2 : betaA A a b (cFstA A (cPairA A (zeroA A) (encodeCStoreA A (cInitStoreA A)))) =
      encAtCand (decodeCStoreA A (cSndA A (cPairA A (zeroA A) (encodeCStoreA A
        (cInitStoreA A))))) := by
    rw [hw0_1, hw0_2]; exact hhalt_tr.1
  have h3 : CStoreProofInv A hPA
      (decodeCStoreA A (cSndA A (cPairA A (zeroA A) (encodeCStoreA A (cInitStoreA A))))) := by
    rw [hw0_2]; exact cStoreProofInv_init hPA
  exact hall k _ h1 h2 h3

/-- **End-to-End Arithmetic Halting-Inconsistency Equivalence Inside ANY `A ⊨ PA`**:
`(A ⊨ sigma1Halts recordMachine) ↔ CInconsistentA A`. -/
theorem sigma1Halts_iff_cInconsistentA :
    (A ⊨ sigma1Halts recordMachine) ↔ CInconsistentA A :=
  ⟨fun h => cInconsistentA_of_rmHalts hPA (recordMachine_rmHalts_of_sigma1Halts hPA h),
   sigma1Halts_of_cInconsistentA hPA⟩

end RMSoundness

end ZfcIndependentTm.Sigma1
