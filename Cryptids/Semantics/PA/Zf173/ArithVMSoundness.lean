/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.ArithVM

/-!
# Arithmetic VM Soundness (`ArithVMSoundness`)

Proves the converse of `ZfcIndependentTm.Sigma1.recordMachine_sigma1Halts_of_rmHalts` inside
**any** first-order model `A ⊨ PA` (including nonstandard models):

  `(A ⊨ sigma1Halts recordMachine) → ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A)`

Combined with `recordMachine_sigma1Halts_of_rmHalts`, this yields the full internal `PA`
biconditional between `recordMachine` halting and `recordLogicalProg` halting from
`arithRecordCanonicalState A`.
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open FirstOrder FirstOrder.Language
open ZfcIndependentTm
open ZfcIndependentTm.Bootloader
open ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.VMCorrectness.LeftShiftArithHW

/-! ## 1. Determinism and Budget Subtraction for `ArithStepA` and `ArithRMStep` -/

section Determinism

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in private theorem ofNat_zero_eq' : ofNatA A 0 = zeroA A := rfl
omit hPA in private theorem ofNat_one_eq' : ofNatA A 1 = succA A (zeroA A) := rfl

private theorem pa_ofNat_succ_ne_zero (n : ℕ) : ofNatA A (n + 1) ≠ zeroA A :=
  pa_succ_ne_zero hPA (ofNatA A n)

theorem arithStepA_det {N : ℕ} {M : TM N} {z z₁ z₂ : A}
    (h1 : ArithStepA A M z z₁) (h2 : ArithStepA A M z z₂) : z₁ = z₂ := by
  unfold ArithStepA at h1 h2
  rcases h1 with ⟨hq0, rfl⟩ | ⟨q1, b1, hq1, hb1, htr1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨q2, _, hq2, _, _⟩
    · rfl
    · exact absurd (hq2.symm.trans hq0) (pa_ofNat_succ_ne_zero hPA q2.val)
  · rcases h2 with ⟨hq0, _⟩ | ⟨q2, b2, hq2, hb2, htr2⟩
    · exact absurd (hq1.symm.trans hq0) (pa_ofNat_succ_ne_zero hPA q1.val)
    · have hqeq : q1 = q2 := by
        have hnat := pa_ofNat_inj hPA (hq1.symm.trans hq2)
        exact Fin.ext (by omega)
      have hbeq : b1 = b2 := by
        have hnat := pa_ofNat_inj hPA (hb1.symm.trans hb2)
        cases b1 <;> cases b2 <;> simp_all
      subst hqeq; subst hbeq
      cases hdir : (M.trans q1 b1).dir <;> simp only [hdir] at htr1 htr2 <;> exact htr1.trans
        htr2.symm

theorem arithRMStep_det {R P : ℕ} {prog : RMProg R P} {s s₁ s₂ : ArithRMState A R P}
    (h1 : ArithRMStep A prog s s₁) (h2 : ArithRMStep A prog s s₂) : s₁ = s₂ := by
  unfold ArithRMStep at h1 h2
  cases hpi : prog s.pc with
  | halt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | jmp tgt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | inc k nxt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | decNZ k zNxt nzNxt =>
    simp only [hpi] at h1 h2
    rcases h1 with ⟨hz1, rfl⟩ | ⟨r1, hs1, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨r2, hs2, _⟩
      · rfl
      · exact absurd (hs2.symm.trans hz1) (pa_succ_ne_zero hPA r2)
    · rcases h2 with ⟨hz2, _⟩ | ⟨r2, hs2, rfl⟩
      · exact absurd (hs1.symm.trans hz2) (pa_succ_ne_zero hPA r1)
      · have hr : r1 = r2 := pa_succ_inj hPA (hs1.symm.trans hs2)
        subst hr; rfl

theorem arithRMStepCode_det {R P : ℕ} {prog : RMProg R P} {u v₁ v₂ : A}
    (h1 : ArithRMStepCode A prog u v₁) (h2 : ArithRMStepCode A prog u v₂) : v₁ = v₂ := by
  rcases h1 with ⟨s1, s1', hu1, rfl, hst1⟩
  rcases h2 with ⟨s2, s2', hu2, rfl, hst2⟩
  have hs : s1 = s2 := pa_encodeRMState_inj hPA (hu1.symm.trans hu2)
  subst hs
  exact congrArg (encodeRMStateA A) (arithRMStep_det hPA hst1 hst2)

private theorem pa_definableFun1_beta_ab (a b : A) :
    DefinableFun1 A (fun i => betaA A a b i) := by
  have heq : (fun i => betaA A a b i) =
      fun i => modA A a (addA A (ofNatA A 1) (mulA A (succA A i) b)) := by
    funext i
    simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  rw [heq]
  exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
    (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
      (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))

/-- Shifted agreement of two `ArithReachesA` traces starting from the same config at offset `i₀`. -/
theorem arithReachesA_shift_agree {N : ℕ} {M : TM N}
    {k a b z₀ zₖ m am bm z₁ i₀ : A}
    (h1 : ArithReachesA A M k a b z₀ zₖ)
    (h2 : ArithReachesA A M m am bm (betaA A a b i₀) z₁) :
    ∀ j : A, leA A (addA A i₀ j) k → leA A j m →
      betaA A a b (addA A i₀ j) = betaA A am bm j := by
  have hdef : Definable1 A (fun j =>
      leA A (addA A i₀ j) k → leA A j m → betaA A a b (addA A i₀ j) = betaA A am bm j) := by
    have hadd := DefinableFun1.add_left i₀
    have hle1 : Definable1 A (fun j => leA A (addA A i₀ j) k) :=
      Definable1.comp2 Definable2.le hadd (DefinableFun1.const k)
    have hle2 : Definable1 A (fun j => leA A j m) :=
      Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const m)
    have heq : Definable1 A (fun j => betaA A a b (addA A i₀ j) = betaA A am bm j) :=
      Definable1.eq_funs ((pa_definableFun1_beta_ab hPA a b).comp hadd)
        (pa_definableFun1_beta_ab hPA am bm)
    exact hle1.imp (hle2.imp heq)
  refine pa_induction hPA hdef ?_ ?_
  · intro _ _
    rw [pa_add_zero hPA, h2.1]
  · intro j ih hle_k hle_m
    have hlt1 : ltA A (addA A i₀ j) k := by
      rcases hle_k with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_add_succ hPA, pa_add_succ hPA, pa_succ_add hPA]⟩
    have hlt2 : ltA A j m := by
      rcases hle_m with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hle1' : leA A (addA A i₀ j) k := ((pa_lt_iff_le_and_ne hPA).mp hlt1).1
    have hle2' : leA A j m := ((pa_lt_iff_le_and_ne hPA).mp hlt2).1
    have hcur := ih hle1' hle2'
    have hs1 := h1.2.1 (addA A i₀ j) hlt1
    have hs2 := h2.2.1 j hlt2
    rw [← hcur] at hs2
    rw [pa_add_succ hPA]
    exact arithStepA_det hPA hs1 hs2

/-- Once an `ArithReachesA` trace reaches a halted config (`cFstA = 0`), it stays constant. -/
theorem arithReachesA_halted_const {N : ℕ} {M : TM N}
    {m a b z₀ z₁ t : A}
    (hr : ArithReachesA A M m a b z₀ z₁)
    (hh : cFstA A (betaA A a b t) = zeroA A) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t := by
  have hdef : Definable1 A (fun d =>
      leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t) := by
    have hadd := DefinableFun1.add_left t
    have hle : Definable1 A (fun d => leA A (addA A t d) m) :=
      Definable1.comp2 Definable2.le hadd (DefinableFun1.const m)
    have heq : Definable1 A (fun d => betaA A a b (addA A t d) = betaA A a b t) :=
      Definable1.eq_funs ((pa_definableFun1_beta_ab hPA a b).comp hadd)
        (DefinableFun1.const (betaA A a b t))
    exact hle.imp heq
  refine pa_induction hPA hdef ?_ ?_
  · intro _; rw [pa_add_zero hPA]
  · intro d ih hle
    have hlt : ltA A (addA A t d) m := by
      rcases hle with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, pa_add_succ hPA, pa_add_succ hPA, pa_succ_add hPA]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hstep := hr.2.1 (addA A t d) hlt
    rw [hcur] at hstep
    have hstay : ArithStepA A M (betaA A a b t) (betaA A a b t) := Or.inl ⟨hh, rfl⟩
    rw [pa_add_succ hPA]
    exact arithStepA_det hPA hstep hstay

/-- **Core TM Budget-Advancement Lemma**: given a halting trace `(k, a, b)` ending at `z_halt`
(`cFstA z_halt = 0`), any `ArithReach` from `beta a b i₀` to a non-halted config `z₁`
(`cFstA z₁ ≠ 0`) lands strictly within `k` at some `i₁ = i₀ + m ≤ k`; and if `z₁ ≠ beta a b i₀`,
the remaining distance strictly decreases (`d₁ < d₀`). -/
theorem arithReachesA_advance_nonhalted {N : ℕ} {M : TM N}
    {k a b z₀ z_halt i₀ d₀ z₁ : A}
    (hhalt_tr : ArithReachesA A M k a b z₀ z_halt)
    (hq_halt : cFstA A z_halt = zeroA A)
    (hid : addA A i₀ d₀ = k)
    (hreach : ArithReach A M (betaA A a b i₀) z₁)
    (hz1_live : cFstA A z₁ ≠ zeroA A) :
    ∃ m d₁ : A, addA A m d₁ = d₀ ∧ addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = z₁ ∧ (betaA A a b i₀ ≠ z₁ → ltA A d₁ d₀) := by
  rcases hreach with ⟨m, am, bm, hr_m⟩
  rcases pa_le_total hPA m d₀ with ⟨d₁, hmd⟩ | ⟨r, hdr⟩
  · have him_le_k : leA A (addA A i₀ m) k :=
      ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid]⟩
    have hag := arithReachesA_shift_agree hPA hhalt_tr hr_m m him_le_k (pa_le_refl hPA m)
    rw [hr_m.2.2] at hag
    refine ⟨m, d₁, hmd, by rw [pa_add_assoc hPA, hmd, hid], hag, fun hne => ?_⟩
    have hm_ne : m ≠ zeroA A := by
      intro hm0
      rw [hm0, pa_add_zero hPA] at hag
      exact hne hag
    rcases pa_cases hPA m with hm0 | ⟨m', rfl⟩
    · exact absurd hm0 hm_ne
    · refine ⟨m', ?_⟩
      rw [pa_add_succ hPA, pa_add_comm hPA d₁ m', ← pa_succ_add hPA, hmd]
  -- Contradiction: `d₀ ≤ m` implies `hr_m` hits `z_halt` at step `d₀` and stutters to `z₁ = z_halt`
  · have hd0_le_m : leA A d₀ m := ⟨r, hdr⟩
    have hag := arithReachesA_shift_agree hPA hhalt_tr hr_m d₀
      (by rw [hid]; exact pa_le_refl hPA k) hd0_le_m
    rw [hid, hhalt_tr.2.2] at hag
    have hq_d0 : cFstA A (betaA A am bm d₀) = zeroA A := by rw [← hag]; exact hq_halt
    have hconst := arithReachesA_halted_const hPA hr_m hq_d0 r
      (by rw [hdr]; exact pa_le_refl hPA m)
    rw [hdr, hr_m.2.2] at hconst
    exact absurd (by rw [hconst, hq_d0]) hz1_live

/-- Strictly positive-step reachability (`≥ 1` `ArithStepA` step) inside `A ⊨ PA`. -/
def ArithReachPos {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ z₁ : A) : Prop :=
  ∃ z_mid : A, ArithStepA A M z₀ z_mid ∧ ArithReach A M z_mid z₁

theorem arithReachPos_trans_right {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReachPos A M z₀ z₁) (h2 : ArithReach A M z₁ z₂) :
    ArithReachPos A M z₀ z₂ := by
  rcases h1 with ⟨zm, hst, hr⟩
  exact ⟨zm, hst, arithReach_trans hPA hr h2⟩

theorem arithReachPos_of_ne {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hr : ArithReach A M z₀ z₁) (hne : z₀ ≠ z₁) : ArithReachPos A M z₀ z₁ := by
  rcases hr with ⟨m, am, bm, h0, hsteps, hm⟩
  rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
  · exact absurd (h0.symm.trans hm) hne
  · have h0lt : ltA A (zeroA A) (succA A m') :=
      (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA m')
    have hst0 : ArithStepA A M z₀ (betaA A am bm (succA A (zeroA A))) := by
      rw [← h0]; exact hsteps (zeroA A) h0lt
    -- Shift `(am, bm)` left by 1 to witness `ArithReach A M (beta am bm 1) z₁`
    have hP : Definable1 A (fun t => ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j)) := by
      let ft : A → A := cFstA A
      let fa : A → A := fun u => cFstA A (cSndA A u)
      let fb : A → A := fun u => cSndA A (cSndA A u)
      have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
      have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
        have heq : (fun u j => betaA A (fa u) (fb u) j) =
            fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
          funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
        rw [heq]
        exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
              (DefinableFun2.comp_left hfb)))
      have hbeta_rhs : DefinableFun1 A (fun j => betaA A am bm (succA A j)) :=
        (pa_definableFun1_beta_ab hPA am bm).comp DefinableFun1.succ
      exact Definable1.ex_pair hPA
        (R := fun t a' b' => ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hft)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
    have hshift : ∀ t : A, ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j) := by
      refine pa_induction hPA hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A am bm (succA A
          (zeroA A))) with
          ⟨a0, b0, _, h0'⟩
        exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
      · rintro t ⟨a', b', ha'⟩
        rcases pa_beta_extend hPA a' b' (succA A t) (betaA A am bm (succA A (succA A t))) with
          ⟨a'', b'', hag, hst⟩
        refine ⟨a'', b'', fun j hj => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjt | rfl
        · exact (hag j ((pa_lt_succ_iff_le hPA).mpr hjt)).trans (ha' j hjt)
        · exact hst
    rcases hshift m' with ⟨a', b', ha'⟩
    refine ⟨betaA A am bm (succA A (zeroA A)), hst0, m', a', b',
      ha' (zeroA A) (pa_zero_le hPA m'), fun j hj => ?_, (ha' m' (pa_le_refl hPA m')).trans hm⟩
    have hj_le : leA A j m' := ((pa_lt_iff_le_and_ne hPA).mp hj).1
    have hsj_le : leA A (succA A j) m' := by
      rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    rw [ha' j hj_le, ha' (succA A j) hsj_le]
    exact hsteps (succA A j) ((pa_lt_succ_iff_le hPA).mpr hsj_le)

/-- Strictly positive-step TM budget advancement: if `ArithReachPos A M (beta a b i₀) z₁`
with `cFstA z₁ ≠ 0`, then remaining distance strictly decreases (`d₁ < d₀`). -/
theorem arithReachesA_advance_pos {N : ℕ} {M : TM N}
    {k a b z₀ z_halt i₀ d₀ z₁ : A}
    (hhalt_tr : ArithReachesA A M k a b z₀ z_halt)
    (hq_halt : cFstA A z_halt = zeroA A)
    (hid : addA A i₀ d₀ = k)
    (hreach : ArithReachPos A M (betaA A a b i₀) z₁)
    (hz1_live : cFstA A z₁ ≠ zeroA A) :
    ∃ m d₁ : A, addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = z₁ ∧ ltA A d₁ d₀ := by
  rcases hreach with ⟨z_mid, hstep0, hrest⟩
  -- `d₀` must be `succ d₀'`, because if `d₀ = 0` then `beta i₀ = z_halt` so `z_mid = z_halt` and
  -- `z₁ = z_halt`
  rcases pa_cases hPA d₀ with rfl | ⟨d₀', rfl⟩
  · have hi_k : i₀ = k := by simpa [pa_add_zero hPA] using hid
    have hq_i0 : cFstA A (betaA A a b i₀) = zeroA A := by rw [hi_k, hhalt_tr.2.2]; exact hq_halt
    have hmid_eq : z_mid = betaA A a b i₀ := arithStepA_det hPA hstep0 (Or.inl ⟨hq_i0, rfl⟩)
    rcases hrest with ⟨m, am, bm, hr⟩
    have hq_0 : cFstA A (betaA A am bm (zeroA A)) = zeroA A := by rw [hr.1, hmid_eq]; exact hq_i0
    have hconst :=
      arithReachesA_halted_const hPA hr hq_0 m (by rw [pa_zero_add hPA]; exact pa_le_refl hPA m)
    rw [pa_zero_add hPA, hr.2.2] at hconst
    exact absurd (by rw [hconst, hq_0]) hz1_live
  · have hilt : ltA A i₀ k := ⟨d₀', by simpa [pa_add_succ hPA] using hid⟩
    have hmid_eq : z_mid = betaA A a b (succA A i₀) :=
      arithStepA_det hPA hstep0 (hhalt_tr.2.1 i₀ hilt)
    rw [hmid_eq] at hrest
    have hid' : addA A (succA A i₀) d₀' = k := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
    rcases arithReachesA_advance_nonhalted hPA hhalt_tr hq_halt hid' hrest hz1_live with
      ⟨m, d₁, hmd, hid1, hbm, _⟩
    refine ⟨succA A m, d₁, ?_, ?_, ?_⟩
    · rw [pa_add_succ hPA, ← pa_succ_add hPA]; exact hid1
    · rw [pa_add_succ hPA, ← pa_succ_add hPA]; exact hbm
    · exact ⟨m, by rw [pa_add_succ hPA, pa_add_comm hPA d₁ m, hmd]⟩

end Determinism

/-! ## 2. Positive-Step Simulation (`ArithReachPos`) for Live `LeftShiftArithHW` Steps -/

section PositiveStep

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem twRun1_arithReachPos {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReachPos A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  unfold twRun1 at hrun
  cases hst : twStep M q wl (c :: rs) with
  | none => simp [hst] at hrun
  | some res =>
    rcases res with ⟨optQ, wl1, wr1⟩
    cases optQ with
    | none => simp [hst] at hrun
    | some q1 =>
      simp only [hst] at hrun
      cases wr1 with
      | nil =>
        cases f with
        | zero => simp [twRun] at hrun
        | succ _ =>
          unfold twRun at hrun
          split at hrun
          · simp at hrun
          · simp [twStep] at hrun
      | cons c1 rs1 =>
        exact ⟨winCfgA A q1 wl1 c1 rs1 Lext Rext,
          twStep_arithSound_go hPA M Lext Rext hst,
          twRun_arithSound hPA M Lext Rext stop f hrun⟩

private theorem pa_two_mul_two' (x : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 2) x) = mulA A (ofNatA A 4) x := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

omit hPA in
private theorem twRun1_atRoot_q' {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have hstop_at : ∀ f0 q0 wl0 wr0, twRun M hw.atRoot f0 q0 wl0 wr0 = some (qOut, wl', wr') →
      hw.atRoot qOut wl' = true := by
    intro f0
    induction f0 with
    | zero => intro _ _ _ h; simp [twRun] at h
    | succ f0 ih =>
      intro q0 wl0 wr0 h
      unfold twRun at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact hs
      · cases hst0 : twStep M q0 wl0 wr0 with
        | none => simp [hst0] at h
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at h
          | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
  unfold twRun1 at hrun
  cases hst0 : twStep M q wl wr with
  | none => simp [hst0] at hrun
  | some res0 =>
    rcases res0 with ⟨oq, w1, r1⟩
    cases oq with
    | none => simp [hst0] at hrun
    | some q1 =>
      simp only [hst0] at hrun
      have hat := hstop_at f q1 w1 r1 hrun
      simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
      exact hat.1

omit hPA in
private theorem twRun_atRoot_q' {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have haux : ∀ f0 q1 wl1 wr1, twRun M hw.atRoot f0 q1 wl1 wr1 = some (qOut, wl', wr') →
      hw.atRoot qOut wl' = true := by
    intro f0
    induction f0 with
    | zero => intro _ _ _ h; simp [twRun] at h
    | succ f0 ih =>
      intro q1 wl1 wr1 h
      unfold twRun at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact hs
      · cases hst0 : twStep M q1 wl1 wr1 with
        | none => simp [hst0] at h
        | some res0 =>
          rcases res0 with ⟨oq, w2, r2⟩
          cases oq with
          | none => simp [hst0] at h
          | some q2 => simp only [hst0] at h; exact ih q2 w2 r2 h
  have hat := haux f q wl wr hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
  exact hat.1

omit hPA in
private theorem twRun1_atGate_wl' {N : ℕ} (M : TM N) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M atGate f q wl wr = some (qOut, wl', wr')) :
    wl' = [] := by
  have hstop_at : ∀ f0 q0 wl0 wr0, twRun M atGate f0 q0 wl0 wr0 = some (qOut, wl', wr') →
      atGate qOut wl' = true := by
    intro f0
    induction f0 with
    | zero => intro _ _ _ h; simp [twRun] at h
    | succ f0 ih =>
      intro q0 wl0 wr0 h
      unfold twRun at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩; exact hs
      · cases hst0 : twStep M q0 wl0 wr0 with
        | none => simp [hst0] at h
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at h
          | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
  unfold twRun1 at hrun
  cases hst0 : twStep M q wl wr with
  | none => simp [hst0] at hrun
  | some res0 =>
    rcases res0 with ⟨oq, w1, r1⟩
    cases oq with
    | none => simp [hst0] at hrun
    | some q1 =>
      simp only [hst0] at hrun
      have hat := hstop_at f q1 w1 r1 hrun
      simpa [atGate, List.isEmpty_iff] using hat

omit [L_arith.Structure A] hPA in
private theorem bitsToNat_lt_pow2 (xs : List Bool) : bitsToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem pa_pow2_ne_zero (x : A) : pow2A A x ≠ zeroA A := by
  intro hz
  have hpos := pa_pow2_pos hPA x
  rw [hz] at hpos
  exact pa_lt_irrefl hPA (zeroA A) hpos

private theorem listCodeA_inj_same_len {xs ys : List Bool} (hlen : xs.length = ys.length)
    {t₁ t₂ : A} (heq : listCodeA A xs t₁ = listCodeA A ys t₂) :
    bitsToNat xs = bitsToNat ys ∧ t₁ = t₂ := by
  unfold listCodeA at heq
  rw [← hlen] at heq
  have hne := pa_pow2_ne_zero hPA (ofNatA A xs.length)
  have hlt1 : ltA A (ofNatA A (bitsToNat xs)) (pow2A A (ofNatA A xs.length)) := by
    rw [pa_pow2_ofNat hPA]; exact (pa_ofNat_lt_iff hPA).mpr (bitsToNat_lt_pow2 xs)
  have hlt2 : ltA A (ofNatA A (bitsToNat ys)) (pow2A A (ofNatA A xs.length)) := by
    rw [pa_pow2_ofNat hPA]
    exact (pa_ofNat_lt_iff hPA).mpr (by rw [hlen]; exact bitsToNat_lt_pow2 ys)
  have heq1 : addA A (mulA A (pow2A A (ofNatA A xs.length)) t₁) (ofNatA A (bitsToNat xs)) =
      addA A (mulA A (pow2A A (ofNatA A xs.length)) t₂) (ofNatA A (bitsToNat ys)) := by
    rw [pa_add_comm hPA _ (ofNatA A (bitsToNat xs)),
      pa_add_comm hPA _ (ofNatA A (bitsToNat ys))]
    exact heq
  have hdiv1 := pa_div_eq_of_eq_mul_add hPA hne (rfl : addA A (mulA A _ t₁) _ = _) hlt1
  have hdiv2 := pa_div_eq_of_eq_mul_add hPA hne heq1 hlt2
  exact ⟨pa_ofNat_inj hPA (hdiv1.2.symm.trans hdiv2.2), hdiv1.1.symm.trans hdiv2.1⟩

private theorem pa_two_mul_inj {x y : A} (h : mulA A (ofNatA A 2) x = mulA A (ofNatA A 2) y) :
    x = y := by
  have h1 := pa_div_two_mul_add hPA false x
  have h2 := pa_div_two_mul_add hPA false y
  simp only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq', pa_zero_add hPA] at h1 h2
  rw [← h1, h, h2]

private theorem pa_even_ne_odd (x y : A) :
    mulA A (ofNatA A 2) x ≠ addA A (ofNatA A 1) (mulA A (ofNatA A 2) y) := by
  intro h
  have hm1 := pa_mod_two_mul_add hPA false x
  have hm2 := pa_mod_two_mul_add hPA true y
  simp only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq', pa_zero_add hPA] at hm1
  simp only [↓reduceIte] at hm2
  rw [h, hm2] at hm1
  exact pa_succ_ne_zero hPA (zeroA A) hm1

private theorem onesCodeA_even_inj (n : A) :
    ∀ n' x y : A,
      onesCodeA A n (mulA A (ofNatA A 2) x) = onesCodeA A n' (mulA A (ofNatA A 2) y) →
      n = n' ∧ x = y := by
  let P : A → Prop := fun k =>
    ∀ w : A,
      onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))) =
        onesCodeA A (cFstA A w) (mulA A (ofNatA A 2) (cSndA A (cSndA A w))) →
      k = cFstA A w ∧ cFstA A (cSndA A w) = cSndA A (cSndA A w)
  have hdef : Definable1 A P := by
    refine Definable1.all ?_
    have fn' : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
    have fx : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have fy : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hlhs :
      DefinableFun2 A (fun k w => onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w)))) :=
      DefinableFun2.app2 (pa_definableFun2_onesCode hPA) DefinableFun2.fst
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (DefinableFun2.comp_right fx))
    have hrhs :
      DefinableFun2 A (fun _ w => onesCodeA A (cFstA A w) (mulA A (ofNatA A 2) (cSndA A
      (cSndA A w)))) :=
      DefinableFun2.app2 (pa_definableFun2_onesCode hPA) (DefinableFun2.comp_right fn')
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (DefinableFun2.comp_right fy))
    exact (Definable2.eq_fun2 hlhs hrhs).imp
      ((Definable2.eq_fun2 DefinableFun2.fst (DefinableFun2.comp_right fn')).and
        (Definable2.of_right (Definable1.eq_funs fx fy)))
  have hall : ∀ k : A, P k := by
    refine pa_induction hPA hdef ?_ ?_
    · intro w heq
      rw [onesCodeA_zero hPA] at heq
      rcases pa_cases hPA (cFstA A w) with h0 | ⟨m', hm'⟩
      · rw [h0, onesCodeA_zero hPA] at heq
        exact ⟨h0.symm, pa_two_mul_inj hPA heq⟩
      · rw [hm', onesCodeA_succ_left hPA] at heq
        exact absurd heq (pa_even_ne_odd hPA _ _)
    · intro k ih w heq
      rw [onesCodeA_succ_left hPA] at heq
      rcases pa_cases hPA (cFstA A w) with h0 | ⟨m', hm'⟩
      · rw [h0, onesCodeA_zero hPA] at heq
        exact absurd heq.symm (pa_even_ne_odd hPA _ _)
      · rw [hm', onesCodeA_succ_left hPA] at heq
        have hinner : onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))) =
            onesCodeA A m' (mulA A (ofNatA A 2) (cSndA A (cSndA A w))) := by
          have hd1 :=
            pa_div_two_mul_add hPA true (onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))))
          have hd2 :=
            pa_div_two_mul_add hPA true (onesCodeA A m' (mulA A (ofNatA A 2) (cSndA A (cSndA A w))))
          simp only [↓reduceIte] at hd1 hd2
          rw [← hd1, heq, hd2]
        let w' := cPairA A m' (cSndA A w)
        have hw'1 : cFstA A w' = m' := by simp [w', cFstA, pa_cUnpair_cPair hPA]
        have hw'2 : cSndA A w' = cSndA A w := by simp [w', cSndA, pa_cUnpair_cPair hPA]
        have hres := ih w' (by simpa [hw'1, hw'2] using hinner)
        rw [hw'1, hw'2] at hres
        exact ⟨by rw [hm', hres.1], hres.2⟩
  intro n' x y heq
  let w := cPairA A n' (cPairA A x y)
  have hw := hall n w (by simpa [w, cFstA, cSndA, pa_cUnpair_cPair hPA] using heq)
  simpa [w, cFstA, cSndA, pa_cUnpair_cPair hPA] using hw

private theorem fileCodeA_inj :
    ∀ {xs ys : List A}, xs.length = ys.length →
      fileCodeA A xs (zeroA A) = fileCodeA A ys (zeroA A) → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [fileCodeA] at heq
    have h1 := onesCodeA_even_inj hPA (succA A x) (succA A y)
      (fileCodeA A xs (zeroA A)) (fileCodeA A ys (zeroA A)) heq
    have hxy : x = y := pa_succ_inj hPA h1.1
    have hxs : xs = ys := fileCodeA_inj (by simp at hlen; omega) h1.2
    rw [hxy, hxs]

private theorem frameCodeA_regs_eq {N R P : ℕ} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (ρ : List Bool)
    {s₁ s₂ : ArithRMState A R P} {n₁ n₂ : A}
    (heq : frameCodeA A hw sitePath ρ s₁ n₁ = frameCodeA A hw sitePath ρ s₂ n₂) :
    s₁.regs = s₂.regs := by
  unfold frameCodeA winCfgA at heq
  have hL := (pa_cPair_inj hPA (pa_cPair_inj hPA heq).2).1
  have hlen : (treeWinL hw.winWidth (sitePath s₁.pc)).length =
      (treeWinL hw.winWidth (sitePath s₂.pc)).length := by
    rw [treeWinL_length, treeWinL_length]
  rcases listCodeA_inj_same_len hPA hlen hL with ⟨_, hones⟩
  rw [← pa_two_mul_two' hPA, ← pa_two_mul_two' hPA] at hones
  rcases onesCodeA_even_inj hPA n₁ n₂ _ _ hones with ⟨_, h2f⟩
  have hlist : List.ofFn s₁.regs = List.ofFn s₂.regs :=
    fileCodeA_inj hPA (by simp) (pa_two_mul_inj hPA h2f)
  funext r
  have hget := congrArg (fun l => l[r.val]?) hlist
  simpa [List.getElem?_ofFn, r.isLt] using hget

omit [L_arith.Structure A] hPA in
private def regPrefixA' {R : ℕ} (regs : Fin R → A) (k : Fin R) : List A :=
  (List.ofFn regs).take k.val

omit [L_arith.Structure A] hPA in
private def regSuffixA' {R : ℕ} (regs : Fin R → A) (k : Fin R) : List A :=
  (List.ofFn regs).drop (k.val + 1)

omit [L_arith.Structure A] hPA in
private theorem regPrefixA'_length {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    (regPrefixA' regs k).length = k.val := by
  simp [regPrefixA']

omit [L_arith.Structure A] hPA in
private theorem ofFn_splitA' {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    List.ofFn regs = regPrefixA' regs k ++ [regs k] ++ regSuffixA' regs k := by
  apply List.ext_getElem
  · simp [regPrefixA', regSuffixA']; omega
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.append_assoc]
    rcases lt_trichotomy i k.val with hlt | rfl | hgt
    · have hlen : i < (regPrefixA' regs k).length := by simpa [regPrefixA'] using hlt
      rw [List.getElem_append_left hlen]; simp [regPrefixA']
    · have hlen1 : (regPrefixA' regs k).length ≤ k.val := by simp [regPrefixA']
      rw [List.getElem_append_right hlen1, List.getElem_append_left (by simp [regPrefixA'])]
      simp [regPrefixA']
    · have hlen1 : (regPrefixA' regs k).length ≤ i := by simp [regPrefixA']; omega
      rw [List.getElem_append_right hlen1]
      have hlen2 : ([regs k]).length ≤ i - (regPrefixA' regs k).length := by
        simp [regPrefixA']; omega
      rw [List.getElem_append_right hlen2]
      simp only [regPrefixA', regSuffixA', List.getElem_drop, List.getElem_ofFn,
        List.length_take, List.length_ofFn, List.length_singleton]
      congr 1; apply Fin.ext; dsimp only; omega

/-- **Positive-step (`≥ 1` TM step) simulation of any live non-halt `ArithRMStep`** inside `A ⊨ PA`.
100% parametric (zero `decide` over concrete program sites!). -/
theorem arith_rmStep_sound_pos {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReachPos A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') := by
  have hls := hsites s.pc
  simp only [checkLiveSite, liveSuccsOk, hlive, ↓reduceIte, Bool.and_eq_true] at hls
  rcases hls with ⟨hsucc, hsc⟩
  cases hprog : prog s.pc with
  | halt => exact absurd hprog hn_halt
  | jmp tgt =>
    unfold ArithRMStep at hstep
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    unfold checkTreeSite at hsc
    simp only [hprog] at hsc
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath s.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      have hqOut := twRun1_atRoot_q' M hw f hrun
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      subst hqOut; subst hwl'; subst hwr'
      have htw := twRun1_arithReachPos hPA M
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
        (listCodeA A ρ (zeroA A)) hw.atRoot f hrun
      refine ⟨n, hsucc, ?_⟩
      simpa only [frameCodeA, winCfgA, listCodeA_append hPA] using htw
  | inc kReg nxt =>
    rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep n with
      ⟨n', hlive', hreach⟩
    have hne : frameCodeA A hw sitePath ρ s n ≠ frameCodeA A hw sitePath ρ s' n' := by
      intro heq
      have hregs := frameCodeA_regs_eq hPA hw sitePath ρ heq
      unfold ArithRMStep at hstep; simp only [hprog] at hstep; subst hstep
      have hr := congrFun hregs kReg; simp only [↓reduceIte] at hr
      have hlt : ltA A (s.regs kReg) (succA A (s.regs kReg)) :=
        ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
      rw [← hr] at hlt; exact pa_lt_irrefl hPA _ hlt
    exact ⟨n', hlive', arithReachPos_of_ne hPA hreach hne⟩
  | decNZ kReg zNxt nzNxt =>
    have hstep0 := hstep
    unfold ArithRMStep at hstep
    simp only [hprog] at hstep
    rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc_r, rfl⟩
    · -- Zero branch: `twRun1_arithReachPos` at gate entry + existing gadget & return reaches!
      have hparts : hw.checkChains M = true ∧ hw.checkCore M = true := by
        unfold checkArithHW at hhw; simpa [Bool.and_eq_true] using hhw
      rcases hparts with ⟨hCh, hCo⟩
      unfold checkChains at hCh
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        List.mem_range] at hCh
      have hchD0 : hw.chainD 0 = hw.delBegin := hCh.1.2
      have hchD_step : ∀ j, 1 ≤ j → j ≤ R + 1 →
          M.trans (hw.chainD j) false = Transition.go false .L (hw.chainD (j - 1)) ∧
          M.trans (hw.chainD j) true = Transition.go true .L (hw.chainD j) := fun j hj1 hj2 => by
        have h := hCh.2 (j - 1) (by omega)
        have hj : j - 1 + 1 = j := by omega
        rw [hj] at h; exact ⟨h.1.2, h.2⟩
      unfold checkCore at hCo
      simp only [Bool.and_eq_true, beq_iff_eq] at hCo
      rcases hCo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩,
        hdelB0⟩, hdelB1⟩, hdelT0⟩, _⟩, _⟩, _⟩,
        _⟩, _⟩, hretZ0⟩, hretZ1⟩, _⟩, hreadZ1⟩
      simp only [hprog, Bool.and_eq_true] at hsucc
      unfold checkTreeSite at hsc
      simp only [hprog] at hsc
      rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
      cases hrunG : twRun1 M atGate f hw.root
          (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
      | none => simp [hrunG] at hsc
      | some resG =>
        rcases resG with ⟨qG, wlG, wrG⟩
        simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
        rcases hsc with ⟨⟨hqG, hbackZ⟩, _⟩
        subst hqG
        have hwlG := twRun1_atGate_wl' M f hrunG
        subst hwlG
        unfold backTo at hbackZ
        cases wrG with
        | nil => simp at hbackZ
        | cons bG rest =>
          cases bG with
          | false => simp at hbackZ
          | true =>
            dsimp only at hbackZ
            rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
            cases hrest_eq : rest with
            | nil =>
              cases f with
              | zero => simp [twRun] at hbackZ
              | succ _ =>
                rw [hrest_eq] at hbackZ; unfold twRun at hbackZ
                by_cases hat : hw.atRoot hw.readZero [true] = true
                · simp [hat, frameIs, treeWinR] at hbackZ
                · simp [hat, twStep] at hbackZ
            | cons cRest rsRest =>
              rw [hrest_eq] at hrunG hbackZ
              cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
              | none => simp [hrunZ] at hbackZ
              | some resZ =>
                rcases resZ with ⟨qZ, wlZ, wrZ⟩
                have hqZ := twRun_atRoot_q' M hw f hrunZ
                simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                rcases hbackZ with ⟨hwlZ, hwrZ⟩
                subst hqZ; subst hwlZ; subst hwrZ
                let pre := regPrefixA' s.regs kReg
                let post := regSuffixA' s.regs kReg
                set F := fileCodeA A (List.ofFn s.regs) (zeroA A)
                set Fpost := fileCodeA A post (zeroA A)
                set Lbody := onesCodeA A n (mulA A (ofNatA A 4) F)
                set Rrho := listCodeA A ρ (zeroA A)
                set Rwin := listCodeA A (cRest :: rsRest) Rrho
                set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
                have htw_pos : ArithReachPos A M
                    (frameCodeA A hw sitePath ρ s n)
                    (cfgRC A (hw.chainD (kReg.val +
                      2)) Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin))) := by
                  have htw := twRun1_arithReachPos hPA M Lbody Rrho atGate f hrunG
                  have h1 : winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc))
                      (!((sitePath s.pc).headD false)) hw.homeGuard Lbody Rrho =
                      frameCodeA A hw sitePath ρ s n := by
                    unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
                  have h2 :
                    winCfgA A (hw.chainD (kReg.val + 2)) [] true (cRest :: rsRest) Lbody Rrho =
                      cfgRC A (hw.chainD (kReg.val +
                        2)) Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin)) := by
                    rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]; rfl
                  rwa [h1, h2] at htw
                have htop0 := (hchD_step (kReg.val + 2) (by omega) (by omega)).1
                have htop1 := (hchD_step (kReg.val + 2) (by omega) (by omega)).2
                have hscanL := arith_scanLeft_ones hPA M (hw.chainD (kReg.val + 2)) htop1 n
                  (mulA A (ofNatA A 4) F) Rwin
                have h4F :
                  mulA A (ofNatA A 4) F =
                  addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) F)) := by
                  rw [ofNat_zero_eq', pa_zero_add hPA, pa_two_mul_two' hPA]
                have hs_last : ArithStepA A M
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 4) F)
                      (onesCodeA A n (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin))))
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 2) F)
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))) := by
                  rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA, h4F]
                  simpa [ofNat_zero_eq', pa_zero_add hPA, onesCodeA_succ_left hPA] using
                    arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                      (L' := mulA A (ofNatA A 2) F) (R := onesCodeA A n Rwin) htop1
                have hfile_split : F = fileCodeA A pre (addA A (ofNatA A 1)
                    (mulA A (ofNatA A 2) (onesCodeA A (s.regs kReg)
                      (mulA A (ofNatA A 2) Fpost)))) := by
                  dsimp only [F, pre, post, Fpost]
                  rw [ofFn_splitA' s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    onesCodeA_succ_left hPA]
                have hB2 : ArithStepA A M
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 2) F)
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))
                    (cfgRC A (hw.chainD (pre.length + 1))
                      (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                        (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost)))))
                      (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))) := by
                  rw [hfile_split]
                  have hL0 : mulA A (ofNatA A 2) (fileCodeA A pre (addA A (ofNatA A 1)
                      (mulA A (ofNatA A 2) (onesCodeA A (s.regs kReg)
                        (mulA A (ofNatA A 2) Fpost))))) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) _) :=
                        (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)) :=
                    (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  rw [hL0, hR0]
                  have hst := arithStepA_cfgRC_L hPA (b := false) (c := false) (w := false)
                    (L' := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                      (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost)))))
                    (R := onesCodeA A (succA A n) Rwin) htop0
                  have hpre_len : pre.length = kReg.val := regPrefixA'_length s.regs kReg
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub] at hst
                  simpa [ofNat_zero_eq', pa_zero_add hPA, pa_two_mul_two' hPA] using hst
                have hpre_len : pre.length = kReg.val := regPrefixA'_length s.regs kReg
                have hB3 := arith_chainScan hPA M hw.chainD (R + 1)
                  (fun j h1 h2 => (hchD_step j h1 h2).1) (fun j h1 h2 => (hchD_step j h1 h2).2)
                  pre (by omega) true
                  (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                  (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))
                rw [hchD0, pa_two_mul_two' hPA] at hB3
                rw [show (if true = true then 1 else 0) = 1 from rfl] at hB3
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                  rw [hz, onesCodeA_zero hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hs1 : ArithStepA A M
                      (cfgRC A hw.delBegin (mulA A (ofNatA A 2) Fpost) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Fpost (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre)))) := by
                    rw [hF0]
                    simpa [ofNat_zero_eq', pa_zero_add hPA] using
                      arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true) (L' := Fpost)
                        (R := Rpre) hdelB1
                  have hs2 : ArithStepA A M
                      (cfgRC A hw.delTest Fpost (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre))))
                      (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre))) := by
                    have hR0 :
                      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) =
                        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2) Rpre))) :=
                      (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    rw [hR0]
                    simpa [ofNat_zero_eq', pa_zero_add hPA] using
                      arithStepA_cfgRC_R hPA (b := false) (w := false)
                        (L := Fpost) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT0
                  exact arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
                have hC2 := arith_decZeroReturn hPA M hw.retZ hw.delBegin hw.delTest hw.readZero
                  hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 pre (mulA A (ofNatA A 2) Fpost)
                  (onesCodeA A (succA A n) Rwin)
                have hfile_eq :
                  fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                  (mulA A (ofNatA A 2) Fpost))) = F := by
                  dsimp only [F, pre, post, Fpost]
                  rw [ofFn_splitA' s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    hz, onesCodeA_succ_left hPA, onesCodeA_zero hPA]
                rw [hfile_eq] at hC2
                have hD := arith_scanRight_ones hPA M hw.readZero hreadZ1 (succA A n)
                  (mulA A (ofNatA A 4) F) Rwin
                have hL_eq : onesCodeA A (succA A n) (mulA A (ofNatA A 4) F) =
                    listCodeA A [true] Lbody := by
                  rw [onesCodeA_succ_left hPA, listCodeA_cons hPA, listCodeA_nil hPA]; rfl
                rw [hL_eq] at hD
                have hE := twRun_arithSound hPA M Lbody Rrho hw.atRoot f hrunZ
                rw [winCfgA_eq_cfgRC hPA] at hE
                have hE_eq :
                  winCfgA A hw.root (treeWinL hw.winWidth (sitePath zNxt))
                  (!((sitePath zNxt).headD false))
                    hw.homeGuard Lbody Rrho = frameCodeA A hw sitePath ρ ⟨zNxt, s.regs⟩ n := by
                  unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
                rw [hE_eq] at hE
                refine ⟨n, hsucc.1, ?_⟩
                exact arithReachPos_trans_right hPA htw_pos
                  (arithReach_trans hPA hscanL
                    (arithReach_trans hPA (arithReach_single hPA hs_last)
                      (arithReach_trans hPA (arithReach_single hPA hB2)
                        (arithReach_trans hPA hB3
                          (arithReach_trans hPA hC1
                            (arithReach_trans hPA hC2 (arithReach_trans hPA hD hE)))))))
    -- Nonzero branch: `s'.regs kReg ≠ s.regs kReg` implies `frameCodeA ≠ frameCodeA'`
    · rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep0
        n with
        ⟨n', hlive', hreach⟩
      have hne : frameCodeA A hw sitePath ρ s n ≠
          frameCodeA A hw sitePath ρ ⟨nzNxt, fun r => if r = kReg then r' else s.regs r⟩ n' := by
        intro heq
        have hregs := frameCodeA_regs_eq hPA hw sitePath ρ heq
        have hr := congrFun hregs kReg; simp only [↓reduceIte] at hr
        rw [hsucc_r] at hr
        have hlt : ltA A r' (succA A r') := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
        rw [hr] at hlt; exact pa_lt_irrefl hPA r' hlt
      exact ⟨n', hlive', arithReachPos_of_ne hPA hreach hne⟩

end PositiveStep

/-! ## 3. Local Definability & Backward RM Transfer Helpers -/

section BackwardRM

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
private theorem def2_exists_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∃ a ∈ xs, R a x y) := by
  induction xs with
  | nil => exact Definable2.equiv (fun _ _ => by simp) (Definable2.const False)
  | cons a as ih =>
    exact Definable2.equiv (fun x y => by simp)
      ((hR a (by simp)).or (ih (fun b hb => hR b (by simp [hb]))))

omit hPA in
private theorem def2_forall_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∀ a ∈ xs, R a x y) := by
  induction xs with
  | nil => exact Definable2.equiv (fun _ _ => by simp) (Definable2.const True)
  | cons a as ih =>
    exact Definable2.equiv (fun x y => by simp)
      ((hR a (by simp)).and (ih (fun b hb => hR b (by simp [hb]))))

omit hPA in
private theorem def1_exists_mem {α : Type*} (xs : List α) {P : α → A → Prop}
    (hP : ∀ a ∈ xs, Definable1 A (P a)) :
    Definable1 A (fun x => ∃ a ∈ xs, P a x) := by
  induction xs with
  | nil => exact Definable1.equiv (fun _ => by simp) (Definable1.const False)
  | cons a as ih =>
    exact Definable1.equiv (fun x => by simp)
      ((hP a (by simp)).or (ih (fun b hb => hP b (by simp [hb]))))

omit hPA in
private noncomputable def iterSndB (A : Type) [L_arith.Structure A] : ℕ → A → A
  | 0, z => z
  | n + 1, z => iterSndB A n (cSndA A z)

private theorem pa_defFun1_iterSndB (n : ℕ) : DefinableFun1 A (iterSndB A n) := by
  induction n with
  | zero => exact DefinableFun1.id
  | succ n ih => exact ih.comp (pa_definableFun1_cSnd hPA)

private theorem pa_defFun1_unpackFinB {n : ℕ} (i : Fin n) :
    DefinableFun1 A (fun z => unpackFinA A n z i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [unpackFinA] using pa_definableFun1_cFst hPA
    · simpa [unpackFinA] using (ih j).comp (pa_definableFun1_cSnd hPA)

private theorem pa_packFinB_unpackFin_iff :
    ∀ {n : ℕ} (z : A), z = packFinA A (unpackFinA A n z) ↔ iterSndB A n z = zeroA A
  | 0, z => by simp [packFinA, iterSndB]
  | n + 1, z => by
    simp only [packFinA, unpackFinA, Fin.cons_zero, Fin.cons_succ, iterSndB]
    constructor
    · intro h
      have h2 : cSndA A z = packFinA A (unpackFinA A n (cSndA A z)) := by
        calc cSndA A z = cSndA A (cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z)))) :=
              congrArg (cSndA A) h
          _ = packFinA A (unpackFinA A n (cSndA A z)) :=
              (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
      exact (pa_packFinB_unpackFin_iff (cSndA A z)).mp h2
    · intro h
      have hsnd := (pa_packFinB_unpackFin_iff (cSndA A z)).mpr h
      calc z = cPairA A (cFstA A z) (cSndA A z) := (pa_cPair_cUnpair hPA z).symm
        _ = cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z))) := by rw [← hsnd]

private theorem pa_exists_encodeRMStateB_iff {R P : ℕ} (u : A) :
    (∃ s : ArithRMState A R P, u = encodeRMStateA A s) ↔
      (∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) ∧
      iterSndB A R (cSndA A u) = zeroA A := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨s.pc, List.mem_finRange _, by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]⟩, ?_⟩
    have hsnd : cSndA A (encodeRMStateA A s) = packFinA A s.regs :=
      (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
    rw [hsnd, ← pa_packFinB_unpackFin_iff hPA, pa_unpackFin_packFin hPA]
  · rintro ⟨⟨pc, _, hfst⟩, hsnd⟩
    refine ⟨⟨pc, unpackFinA A R (cSndA A u)⟩, ?_⟩
    have hpack := (pa_packFinB_unpackFin_iff hPA (cSndA A u)).mpr hsnd
    unfold encodeRMStateA; rw [← hfst, ← hpack, pa_cPair_cUnpair hPA]

private theorem pa_def1_exists_encodeRMStateB (R P : ℕ) :
    Definable1 A (fun u => ∃ s : ArithRMState A R P, u = encodeRMStateA A s) := by
  refine Definable1.equiv (fun u => pa_exists_encodeRMStateB_iff hPA u) ?_
  exact (def1_exists_mem (List.finRange P) (fun _ _ =>
      Definable1.eq_const_right (pa_definableFun1_cFst hPA))).and
    (Definable1.eq_const_right ((pa_defFun1_iterSndB hPA R).comp (pa_definableFun1_cSnd hPA)))

private theorem pa_def2_arithRMStepCodeB {R P : ℕ} (prog : RMProg R P) :
    Definable2 A (ArithRMStepCode A prog) := by
  let r1 : Fin R → A → A := fun i u => unpackFinA A R (cSndA A u) i
  have hr1 : ∀ i : Fin R, DefinableFun1 A (r1 i) := fun i =>
    (pa_defFun1_unpackFinB hPA i).comp (pa_definableFun1_cSnd hPA)
  have heq : ∀ u₁ u₂ : A, ArithRMStepCode A prog u₁ u₂ ↔
      iterSndB A R (cSndA A u₁) = zeroA A ∧
      iterSndB A R (cSndA A u₂) = zeroA A ∧
      (∃ pc ∈ List.finRange P,
        cFstA A u₁ = ofNatA A pc.val ∧
        match prog pc with
        | .halt => u₂ = u₁
        | .jmp tgt => cFstA A u₂ = ofNatA A tgt.val ∧ ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁
        | .inc k nxt =>
          cFstA A u₂ = ofNatA A nxt.val ∧ r1 k u₂ = succA A (r1 k u₁) ∧
          ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁
        | .decNZ k zNxt nzNxt =>
          (r1 k u₁ = zeroA A ∧ cFstA A u₂ = ofNatA A zNxt.val ∧
            ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) ∨
          (r1 k u₁ = succA A (r1 k u₂) ∧ cFstA A u₂ = ofNatA A nzNxt.val ∧
            ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁)) := by
    intro u₁ u₂
    constructor
    · rintro ⟨s₁, s₂, rfl, rfl, hstep⟩
      have h1 := (pa_exists_encodeRMStateB_iff hPA (encodeRMStateA A s₁)).mp ⟨s₁, rfl⟩
      have h2 := (pa_exists_encodeRMStateB_iff hPA (encodeRMStateA A s₂)).mp ⟨s₂, rfl⟩
      have hr1_s : ∀ (s : ArithRMState A R P) i, r1 i (encodeRMStateA A s) = s.regs i :=
        fun s i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hpc_s : ∀ s : ArithRMState A R P, cFstA A (encodeRMStateA A s) = ofNatA A s.pc.val :=
        fun s => by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      refine ⟨h1.2, h2.2, s₁.pc, List.mem_finRange _, hpc_s s₁, ?_⟩
      unfold ArithRMStep at hstep
      cases hpi : prog s₁.pc with
      | halt => simp only [hpi] at hstep; subst hstep; rfl
      | jmp tgt =>
        simp only [hpi] at hstep; subst hstep; exact ⟨hpc_s _, fun i _ => by rw [hr1_s, hr1_s]⟩
      | inc k nxt =>
        simp only [hpi] at hstep; subst hstep
        refine ⟨hpc_s _, by rw [hr1_s, hr1_s]; simp, fun i _ hne => by
          rw [hr1_s, hr1_s]; simp [hne]⟩
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hstep
        rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
        · left; exact ⟨by rw [hr1_s, hz], hpc_s _, fun i _ => by rw [hr1_s, hr1_s]⟩
        · right; exact ⟨by rw [hr1_s, hr1_s, hsucc]; simp, hpc_s _, fun i _ hne => by
            rw [hr1_s, hr1_s]; simp [hne]⟩
    · rintro ⟨hs1, hs2, pc, _, hpc1, hbr⟩
      have hpack1 := (pa_packFinB_unpackFin_iff hPA (cSndA A u₁)).mpr hs1
      have hpack2 := (pa_packFinB_unpackFin_iff hPA (cSndA A u₂)).mpr hs2
      let s₁ : ArithRMState A R P := ⟨pc, fun i => r1 i u₁⟩
      have hu1 : u₁ = encodeRMStateA A s₁ := by
        unfold encodeRMStateA; rw [← hpc1, ← hpack1, pa_cPair_cUnpair hPA]
      cases hpi : prog pc with
      | halt =>
        simp only [hpi] at hbr; subst hbr
        exact ⟨s₁, s₁, hu1, hu1, by dsimp only [ArithRMStep, s₁]; rw [hpi]⟩
      | jmp tgt =>
        simp only [hpi] at hbr; rcases hbr with ⟨hpc2, hregs⟩
        let s₂ : ArithRMState A R P := ⟨tgt, fun i => r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => hregs i (List.mem_finRange i)
          dsimp only [encodeRMStateA]; rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | inc k nxt =>
        simp only [hpi] at hbr; rcases hbr with ⟨hpc2, hk, hother⟩
        let s₂ : ArithRMState A R P := ⟨nxt, fun i => if i = k then succA A (r1 k u₁) else r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => by
            by_cases hi : i = k
            · subst hi; simp [s₂, hk]
            · simp [s₂, hi, hother i (List.mem_finRange i) hi]
          dsimp only [encodeRMStateA]; rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hz, hpc2, hregs⟩ | ⟨hsucc, hpc2, hother⟩
        · let s₂ : ArithRMState A R P := ⟨zNxt, fun i => r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => hregs i (List.mem_finRange i)
            dsimp only [encodeRMStateA]; rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          exact ⟨s₁, s₂, hu1, hu2, by
            dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inl ⟨hz, rfl⟩⟩
        · let s₂ : ArithRMState A R P := ⟨nzNxt, fun i => if i = k then r1 k u₂ else r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => by
              by_cases hi : i = k
              · subst hi; simp [s₂]
              · simp [s₂, hi, hother i (List.mem_finRange i) hi]
            dsimp only [encodeRMStateA]; rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          exact ⟨s₁, s₂, hu1, hu2, by
            dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inr ⟨r1 k u₂, hsucc, rfl⟩⟩
  refine Definable2.equiv (fun u₁ u₂ => heq u₁ u₂) ?_
  have hs1 : Definable2 A (fun u₁ _ => iterSndB A R (cSndA A u₁) = zeroA A) :=
    Definable2.of_left (Definable1.eq_const_right ((pa_defFun1_iterSndB hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  have hs2 : Definable2 A (fun _ u₂ => iterSndB A R (cSndA A u₂) = zeroA A) :=
    Definable2.of_right (Definable1.eq_const_right ((pa_defFun1_iterSndB hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  refine hs1.and (hs2.and (def2_exists_mem (List.finRange P) (fun pc _ => ?_)))
  refine (Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))).and ?_
  have heqRegs : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) :=
    def2_forall_mem (List.finRange R) (fun i _ =>
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i)))
  cases prog pc with
  | halt => exact Definable2.eq_fun2 DefinableFun2.snd DefinableFun2.fst
  | jmp _ =>
    exact (Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))).and heqRegs
  | inc k _ =>
    refine (Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))).and ?_
    refine (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 k))
      (DefinableFun2.comp_left (DefinableFun1.succ.comp (hr1 k)))).and ?_
    exact def2_forall_mem (List.finRange R) (fun i _ =>
      (Definable2.const (i ≠ k)).imp
        (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
  | decNZ k zNxt nzNxt =>
    have hbrZ := (Definable2.of_left (Definable1.eq_const_right (c := zeroA A) (hr1 k))).and
      ((Definable2.of_right (Definable1.eq_const_right (c := ofNatA A zNxt.val)
        (pa_definableFun1_cFst hPA))).and heqRegs)
    have hbrNZ := (Definable2.eq_fun2 (DefinableFun2.comp_left (hr1 k))
        (DefinableFun2.comp_right (DefinableFun1.succ.comp (hr1 k)))).and
      ((Definable2.of_right (Definable1.eq_const_right (c := ofNatA A nzNxt.val)
        (pa_definableFun1_cFst hPA))).and
        (def2_forall_mem (List.finRange R) (fun i _ =>
          (Definable2.const (i ≠ k)).imp
            (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left
              (hr1 i))))))
    exact hbrZ.or hbrNZ

omit hPA in
def ArithRMHaltsCodeB (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (u : A) : Prop :=
  ∃ s : ArithRMState A R P, u = encodeRMStateA A s ∧ ArithRMHalts A prog s

theorem pa_def1_arithRMHaltsCodeB {R P : ℕ} (prog : RMProg R P) :
    Definable1 A (ArithRMHaltsCodeB A prog) := by
  let fk : A → A := cFstA A
  let fa : A → A := fun w => cFstA A (cSndA A w)
  let fb : A → A := fun w => cSndA A (cSndA A w)
  have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  let betaF : A → A → A := fun w i => betaA A (fa w) (fb w) i
  have hbeta_eq : betaF = fun w i =>
    modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A i) (fb w))) := by
    funext w i; simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  have hbetaF : DefinableFun2 A betaF := by
    rw [hbeta_eq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
          (DefinableFun2.comp_left hfb)))
  have hbetaS : DefinableFun2 A (fun w i => betaF w (succA A i)) := by
    have heq : (fun w i => betaF w (succA A i)) =
        fun w i => modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A (succA A i)) (fb w))) := by
      funext w i
      simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.comp_right (DefinableFun1.succ.comp DefinableFun1.succ))
          (DefinableFun2.comp_left hfb)))
  let haltPCs : List (Fin P) := (List.finRange P).filter fun pc =>
    match prog pc with | .halt => true | _ => false
  have hchar : ∀ u : A, ArithRMHaltsCodeB A prog u ↔
      (∃ s₀ : ArithRMState A R P, u = encodeRMStateA A s₀) ∧
      ∃ w : A,
        betaF w (zeroA A) = u ∧
        (∀ i : A, ltA A i (fk w) → ArithRMStepCode A prog (betaF w i) (betaF w (succA A i))) ∧
        iterSndB A R (cSndA A (betaF w (fk w))) = zeroA A ∧
        (∃ pc ∈ haltPCs, cFstA A (betaF w (fk w)) = ofNatA A pc.val) := by
    intro u
    constructor
    · rintro ⟨s₀, rfl, k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hpc⟩
      have hfk' : fk (cPairA A k (cPairA A a b)) = k := by simp [fk, cFstA, pa_cUnpair_cPair hPA]
      have hfa' : fa (cPairA A k (cPairA A a b)) = a := by
        simp [fa, cFstA, cSndA, pa_cUnpair_cPair hPA]
      have hfb' : fb (cPairA A k (cPairA A a b)) = b := by simp [fb, cSndA, pa_cUnpair_cPair hPA]
      refine ⟨⟨s₀, rfl⟩, cPairA A k (cPairA A a b), by simpa [betaF, hfa', hfb'] using h0,
        by simpa [betaF, hfk', hfa', hfb'] using hsteps, ?_, ?_⟩
      · have hbw : betaF (cPairA A k (cPairA A a b)) k = encodeRMStateA A sₖ := by
          simpa [betaF, hfa', hfb'] using hk
        rw [hfk', hbw]
        exact ((pa_exists_encodeRMStateB_iff hPA (encodeRMStateA A sₖ)).mp ⟨sₖ, rfl⟩).2
      · have hbw : betaF (cPairA A k (cPairA A a b)) k = encodeRMStateA A sₖ := by
          simpa [betaF, hfa', hfb'] using hk
        rw [hfk', hbw]
        exact ⟨sₖ.pc, by simp [haltPCs, hpc], by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]⟩
    · rintro ⟨⟨s₀, rfl⟩, w, h0, hsteps, hsnd, pc, hmem, hfst⟩
      have hpc : prog pc = .halt := by
        simp only [haltPCs, List.mem_filter, List.mem_finRange, true_and] at hmem
        cases hp : prog pc <;> simp [hp] at hmem; rfl
      rcases (pa_exists_encodeRMStateB_iff hPA _).mpr ⟨⟨pc, List.mem_finRange _, hfst⟩,
        hsnd⟩ with ⟨sₖ, hsₖ⟩
      have hpc_eq : sₖ.pc = pc := by
        have heq := congrArg (cFstA A) hsₖ
        rw [hfst] at heq
        simp only [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA] at heq
        exact Fin.ext (pa_ofNat_inj hPA heq.symm)
      exact ⟨s₀, rfl, fk w, fa w, fb w, sₖ, ⟨h0, hsteps, hsₖ⟩, by rwa [hpc_eq]⟩
  refine Definable1.equiv (fun u => hchar u) ?_
  have hbeta0 : DefinableFun1 A (fun w => betaF w (zeroA A)) :=
    DefinableFun1.app2 hbetaF DefinableFun1.id (DefinableFun1.const (zeroA A))
  have hbetak : DefinableFun1 A (fun w => betaF w (fk w)) :=
    DefinableFun1.app2 hbetaF DefinableFun1.id hfk
  exact (pa_def1_exists_encodeRMStateB hPA R P).and
    (Definable1.ex
      ((Definable2.eq_fun2 (DefinableFun2.comp_right hbeta0) DefinableFun2.fst).and
        ((Definable2.of_right (Definable1.all
            ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)).imp
              (Definable2.app2 (pa_def2_arithRMStepCodeB hPA prog) hbetaF hbetaS)))).and
          ((Definable2.of_right (Definable1.eq_const_right
              (((pa_defFun1_iterSndB hPA R).comp (pa_definableFun1_cSnd hPA)).comp hbetak))).and
            (Definable2.of_right (def1_exists_mem haltPCs (fun _ _ =>
              Definable1.eq_const_right ((pa_definableFun1_cFst hPA).comp hbetak))))))))

private theorem arithRMHalts_reflB {R P : ℕ} (prog : RMProg R P)
    (s : ArithRMState A R P) (hp : prog s.pc = .halt) : ArithRMHalts A prog s := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (encodeRMStateA A s) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, s, ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩, hp⟩

private theorem arithRMHalts_of_stepB {R P : ℕ} (prog : RMProg R P)
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁) (hh : ArithRMHalts A prog s₁) :
    ArithRMHalts A prog s₀ := by
  rcases arithRMStep_single_step hPA prog hs with ⟨a₁, b₁, hr1⟩
  rcases hh with ⟨k₂, a₂, b₂, sₖ, hr2, hp⟩
  rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
  exact ⟨addA A (ofNatA A 1) k₂, a, b, sₖ, hr, hp⟩

/-- Backward single-step stripping for `ArithRMHalts`: if `s₀` steps to `s₁` and `s₀` halts,
then `s₁` halts. -/
theorem arithRMHalts_of_step_bwd {R P : ℕ} (prog : RMProg R P)
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁)
    (hh : ArithRMHalts A prog s₀) :
    ArithRMHalts A prog s₁ := by
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hp⟩
  rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
  · have hsk : s₀ = sₖ := pa_encodeRMState_inj hPA (h0.symm.trans hk)
    rw [← hsk] at hp
    have hs1 : s₁ = s₀ := by unfold ArithRMStep at hs; rw [hp] at hs; exact hs
    subst hs1
    exact arithRMHalts_reflB hPA prog s₁ hp
  · -- Shift the `β`-sequence left by 1 via `pa_induction`
    have h0_lt : ltA A (zeroA A) (succA A k') :=
      (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA k')
    have hstep0 := hsteps (zeroA A) h0_lt
    rw [h0] at hstep0
    have hb1 : betaA A a b (succA A (zeroA A)) = encodeRMStateA A s₁ :=
      arithRMStepCode_det hPA hstep0 ⟨s₀, s₁, rfl, rfl, hs⟩
    have hP : Definable1 A (fun m => ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j)) := by
      let fm : A → A := cFstA A
      let fa : A → A := fun u => cFstA A (cSndA A u)
      let fb : A → A := fun u => cSndA A (cSndA A u)
      have hfm : DefinableFun1 A fm := pa_definableFun1_cFst hPA
      have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
        have heq : (fun u j => betaA A (fa u) (fb u) j) =
            fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
          funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
        rw [heq]
        exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
              (DefinableFun2.comp_left hfb)))
      have hbeta_rhs : DefinableFun1 A (fun j => betaA A a b (succA A j)) :=
        (pa_definableFun1_beta_ab hPA a b).comp DefinableFun1.succ
      exact Definable1.ex_pair hPA
        (R := fun m a' b' => ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hfm)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
    have hshift : ∀ m : A, ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j) := by
      refine pa_induction hPA hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b
          (succA A (zeroA A))) with
          ⟨a0, b0, _, h0'⟩
        exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
      · rintro m ⟨a', b', ha'⟩
        rcases pa_beta_extend hPA a' b' (succA A m) (betaA A a b (succA A (succA A m))) with
          ⟨a'', b'', hagree, hsm⟩
        refine ⟨a'', b'', fun j hj => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · exact (hagree j ((pa_lt_succ_iff_le hPA).mpr hjm)).trans (ha' j hjm)
        · exact hsm
    rcases hshift k' with ⟨a', b', ha'⟩
    refine ⟨k', a', b', sₖ, ⟨(ha' (zeroA A) (pa_zero_le hPA k')).trans hb1, fun i hi => ?_,
      (ha' k' (pa_le_refl hPA k')).trans hk⟩, hp⟩
    have hsi_le : leA A (succA A i) k' := by
      rcases hi with ⟨d, hd⟩; exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hi_le : leA A i k' := ((pa_lt_iff_le_and_ne hPA).mp hi).1
    have hsi_lt : ltA A (succA A i) (succA A k') := (pa_lt_succ_iff_le hPA).mpr hsi_le
    rw [ha' i hi_le, ha' (succA A i) hsi_le]
    exact hsteps (succA A i) hsi_lt

omit hPA in
private theorem rmStep_arithRMStepB {R P : ℕ} (prog : RMProg R P) {s₁ s₂ : RMState R P}
    (h : rmStep prog s₁ = some s₂) :
    ArithRMStep A prog (ArithRMState.ofNat A s₁) (ArithRMState.ofNat A s₂) := by
  unfold rmStep at h
  unfold ArithRMStep ArithRMState.ofNat
  dsimp only
  cases hpi : prog s₁.pc with
  | halt => simp [hpi] at h
  | jmp tgt => simp only [hpi, Option.some.injEq] at h; subst h; rfl
  | inc k nxt =>
    simp only [hpi, Option.some.injEq] at h; subst h
    congr 1; funext r
    by_cases hr : r = k
    · subst hr; simp [updateReg, pa_ofNat_succ]
    · simp [updateReg, hr]
  | decNZ k zNxt nzNxt =>
    simp only [hpi] at h
    cases hk : s₁.regs k with
    | zero =>
      simp only [hk, Option.some.injEq] at h; subst h
      left; exact ⟨by simp [hk, ofNat_zero_eq'], rfl⟩
    | succ r' =>
      simp only [hk, Option.some.injEq] at h; subst h
      right; refine ⟨ofNatA A r', by simp [hk, pa_ofNat_succ], ?_⟩
      congr 1; funext r
      by_cases hr : r = k
      · subst hr; simp [updateReg]
      · simp [updateReg, hr]

private theorem arithRMHalts_of_rmSteps_bwd {R P : ℕ} {prog : RMProg R P} :
    ∀ {k : ℕ} {s₁ s₂ : RMState R P},
      rmSteps prog k s₁ = some s₂ →
      ArithRMHalts A prog (ArithRMState.ofNat A s₁) →
      ArithRMHalts A prog (ArithRMState.ofNat A s₂)
  | 0, _, _, h, hh => by
    simp only [rmSteps, Option.some.injEq] at h; subst h; exact hh
  | k + 1, s₁, s₂, h, hh => by
    unfold rmSteps at h
    cases hs : rmStep prog s₁ with
    | none => simp [hs] at h
    | some sm =>
      simp only [hs] at h
      exact arithRMHalts_of_rmSteps_bwd h
        (arithRMHalts_of_step_bwd hPA prog (rmStep_arithRMStepB prog hs) hh)

theorem arithRMHalts_of_rmStepsEq_bwd {R P : ℕ} {prog : RMProg R P} {k : ℕ} {s₁ s₂ : RMState R P}
    (h : ((rmSteps prog k s₁).map (rmStateEq · s₂)).getD false = true)
    (hh : ArithRMHalts A prog (ArithRMState.ofNat A s₁)) :
    ArithRMHalts A prog (ArithRMState.ofNat A s₂) := by
  cases hrs : rmSteps prog k s₁ with
  | none => simp [hrs] at h
  | some sm =>
    simp only [hrs, Option.map_some, Option.getD_some] at h
    rw [eq_of_rmStateEq h] at hrs
    exact arithRMHalts_of_rmSteps_bwd hPA hrs hh

/-- Backward bypass theorem: if the inlined program `prog'` halts from `s₀`, so does `prog`. -/
theorem arithRMHalts_bypass_bwd {R P : ℕ} (prog prog' : RMProg R P)
    (hb : ∀ pc : Fin P, isBypassStep prog prog' pc = true) (s₀ : ArithRMState A R P)
    (hh : ArithRMHalts A prog' s₀) :
    ArithRMHalts A prog s₀ := by
  have hb' : ∀ pc : Fin P, prog' pc = prog pc ∨
      ∃ i : Fin P, prog pc = .jmp i ∧ prog' pc = prog i := by
    intro pc
    have hpc := hb pc
    unfold isBypassStep at hpc
    simp only [Bool.or_eq_true, beq_iff_eq] at hpc
    rcases hpc with hEq | hJmp
    · exact Or.inl hEq
    · right
      cases hp : prog pc with
      | jmp i =>
        simp only [hp] at hJmp
        cases hi : prog i with
        | jmp _ => simp [hi] at hJmp
        | inc _ _ | decNZ _ _ _ | halt =>
          simp only [hi, beq_iff_eq] at hJmp
          exact ⟨i, rfl, hJmp.trans hi.symm⟩
      | inc _ _ | decNZ _ _ _ | halt => simp [hp] at hJmp
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let P_bp : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cSndA A w →
      ArithRMHaltsCodeB A prog (cSndA A w)
  have hP_def : Definable1 A P_bp := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (pa_definableFun1_beta_ab hPA a b).comp fi
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cSndA A w) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCodeB A prog (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_def1_arithRMHaltsCodeB hPA prog) fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_bp d := by
    refine pa_induction hPA hP_def ?_ ?_
    · intro w hi hbw
      have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hi
      rw [hik, hk] at hbw
      rw [← hbw]
      rcases hb' sₖ.pc with hEq | ⟨j, hjmp, hbp⟩
      · exact ⟨sₖ, rfl, arithRMHalts_reflB hPA prog sₖ (hEq.symm.trans hhalt)⟩
      · have hsj : ArithRMStep A prog sₖ ⟨j, sₖ.regs⟩ := by unfold ArithRMStep; rw [hjmp]
        exact ⟨sₖ, rfl, arithRMHalts_of_stepB hPA prog hsj
          (arithRMHalts_reflB hPA prog ⟨j, sₖ.regs⟩ (hbp.symm.trans hhalt))⟩
    · intro d ih w hid hbw
      have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [pa_add_succ hPA] using hid⟩
      rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
      have hu_eq : cSndA A w = encodeRMStateA A s₁ := hbw.symm.trans h1
      rw [hu_eq]
      let w' := cPairA A (succA A (cFstA A w)) (encodeRMStateA A s₂)
      have hid' : addA A (cFstA A w') d = k := by
        simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
      have hbw' : betaA A a b (cFstA A w') = cSndA A w' := by
        simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
      rcases ih w' hid' hbw' with ⟨s₂', hs2eq, hh2⟩
      simp only [w', cSndA, pa_cUnpair_cPair hPA] at hs2eq
      rw [← pa_encodeRMState_inj hPA hs2eq] at hh2
      rcases hb' s₁.pc with hEq | ⟨j, hjmp, hbp⟩
      · have hst_p : ArithRMStep A prog s₁ s₂ := by unfold ArithRMStep at hst12 ⊢; rwa [← hEq]
        exact ⟨s₁, rfl, arithRMHalts_of_stepB hPA prog hst_p hh2⟩
      · have hs1j : ArithRMStep A prog s₁ ⟨j, s₁.regs⟩ := by unfold ArithRMStep; rw [hjmp]
        cases hpj : prog j with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_of_stepB hPA prog hs1j
            (arithRMHalts_reflB hPA prog ⟨j, s₁.regs⟩ hpj)⟩
        | _ =>
          have hsj2 : ArithRMStep A prog ⟨j, s₁.regs⟩ s₂ := by
            unfold ArithRMStep at hst12 ⊢
            dsimp only
            rw [hbp, hpj] at hst12
            rw [hpj]
            exact hst12
          exact ⟨s₁, rfl, arithRMHalts_of_stepB hPA prog hs1j
            (arithRMHalts_of_stepB hPA prog hsj2 hh2)⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  rcases hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h0) with ⟨s0', hs0eq, hh0⟩
  simp only [w0, cSndA, pa_cUnpair_cPair hPA] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

end BackwardRM

/-! ## 4. Main Arithmetic VM Soundness Theorem (`A ⊨ sigma1Halts recordMachine → ArithRMHalts`) -/

section MainVMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_defFun1_fileCode_mapB {R : ℕ} (fs : List (Fin R))
    (g : Fin R → A → A) (hg : ∀ r : Fin R, DefinableFun1 A (g r)) :
    DefinableFun1 A (fun u => fileCodeA A (fs.map (fun r => g r u)) (zeroA A)) := by
  induction fs with
  | nil => simp only [List.map_nil, fileCodeA]; exact DefinableFun1.const (zeroA A)
  | cons r rs ih =>
    simp only [List.map_cons, fileCodeA]
    exact DefinableFun1.app2 (pa_definableFun2_onesCode hPA)
      (DefinableFun1.succ.comp (hg r))
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 2)) ih)

omit [L_arith.Structure A] hPA in
private theorem ofFn_eq_map_finRangeB {α : Type*} {R : ℕ} (f : Fin R → α) :
    List.ofFn f = (List.finRange R).map f := by
  apply List.ext_getElem <;> simp

private theorem arithRMStep_exists {R P : ℕ} (prog : RMProg R P) (s : ArithRMState A R P) :
    ∃ s' : ArithRMState A R P, ArithRMStep A prog s s' := by
  unfold ArithRMStep
  cases prog s.pc with
  | halt => exact ⟨s, rfl⟩
  | jmp tgt => exact ⟨⟨tgt, s.regs⟩, rfl⟩
  | inc k nxt => exact ⟨⟨nxt, fun r => if r = k then succA A (s.regs k) else s.regs r⟩, rfl⟩
  | decNZ k zNxt nzNxt =>
    rcases pa_cases hPA (s.regs k) with hz | ⟨r', hsucc⟩
    · exact ⟨⟨zNxt, s.regs⟩, Or.inl ⟨hz, rfl⟩⟩
    · exact ⟨⟨nzNxt, fun r => if r = k then r' else s.regs r⟩, Or.inr ⟨r', hsucc, rfl⟩⟩

/-- Parametric backward contextual DAG VM soundness inside any `A ⊨ PA`:
if `M` halts from `frameCodeA A hw sitePath ρ s₀ n₀`, then `prog` halts from `s₀`. -/
theorem arith_rmHalts_of_haltsFrom {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hhalts : ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀)) :
    ArithRMHalts A prog s₀ := by
  rcases hhalts with ⟨z_halt, ⟨k, a, b, hhalt_tr⟩, hq_halt⟩
  let FrameRel : A → A → Prop := fun u z =>
    ∃ (s : ArithRMState A R P) (n : A),
      live s.pc = true ∧ u = encodeRMStateA A s ∧ z = frameCodeA A hw sitePath ρ s n
  have hFrameRel_def : Definable2 A FrameRel := by
    let gReg : Fin R → A → A := fun r u => unpackFinA A R (cSndA A u) r
    have hgReg : ∀ r : Fin R, DefinableFun1 A (gReg r) := fun r =>
      (pa_defFun1_unpackFinB hPA r).comp (pa_definableFun1_cSnd hPA)
    have hfile := pa_defFun1_fileCode_mapB hPA (List.finRange R) gReg hgReg
    let winTerm : Fin P → A → A → A := fun pc u n =>
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc))
        (!((sitePath pc).headD false)) (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4)
          (fileCodeA A ((List.finRange R).map (fun r => gReg r u)) (zeroA A))))
        (zeroA A)
    have hwinTerm : ∀ pc : Fin P, DefinableFun2 A (winTerm pc) := fun pc => by
      dsimp only [winTerm]; unfold winCfgA
      exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.const (ofNatA A (hw.root.val + 1)))
        (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
          (DefinableFun2.app2 DefinableFun2.add
            (DefinableFun2.const (ofNatA A (bitsToNat (treeWinL hw.winWidth (sitePath pc)))))
            (DefinableFun2.app2 DefinableFun2.mul
              (DefinableFun2.const (pow2A A (ofNatA A (treeWinL hw.winWidth (sitePath pc)).length)))
              (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
                DefinableFun2.snd
                (DefinableFun2.app2 DefinableFun2.mul
                  (DefinableFun2.const (ofNatA A 4))
                  (DefinableFun2.comp_left hfile)))))
          (DefinableFun2.const (cPairA A (ofNatA A (if !((sitePath pc).headD false) then 1 else 0))
            (listCodeA A (hw.homeGuard ++ ρ) (zeroA A)))))
    let livePCs : List (Fin P) := (List.finRange P).filter live
    have hchar : ∀ u z : A, FrameRel u z ↔
        iterSndB A R (cSndA A u) = zeroA A ∧
        ∃ pc ∈ livePCs, cFstA A u = ofNatA A pc.val ∧ ∃ n : A, z = winTerm pc u n := by
      intro u z
      constructor
      · rintro ⟨s, n, hlive, rfl, rfl⟩
        have hs := (pa_exists_encodeRMStateB_iff hPA (encodeRMStateA A s)).mp ⟨s, rfl⟩
        refine ⟨hs.2, s.pc, by simp [livePCs, hlive],
          by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA], n, ?_⟩
        simp only [winTerm, frameCodeA, winCfgA, listCodeA, ofFn_eq_map_finRangeB, gReg,
          encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      · rintro ⟨hsnd, pc, hmem, hpc, n, rfl⟩
        have hlive : live pc = true := by
          simp only [livePCs, List.mem_filter, List.mem_finRange, true_and] at hmem; exact hmem
        have hpack := (pa_packFinB_unpackFin_iff hPA (cSndA A u)).mpr hsnd
        let s : ArithRMState A R P := ⟨pc, fun r => unpackFinA A R (cSndA A u) r⟩
        refine ⟨s, n, hlive, ?_, ?_⟩
        · unfold encodeRMStateA; rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]
        · simp only [winTerm, frameCodeA, winCfgA, listCodeA, ofFn_eq_map_finRangeB, gReg, s]
    refine Definable2.equiv (fun u z => hchar u z) ?_
    refine (Definable2.of_left (Definable1.eq_const_right
        ((pa_defFun1_iterSndB hPA R).comp (pa_definableFun1_cSnd hPA)))).and
      (def2_exists_mem livePCs (fun pc _ => ?_))
    refine (Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))).and
      (Definable2.of_pair hPA (Definable1.ex ?_))
    exact Definable2.eq_fun2
      (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
      (DefinableFun2.app2 (g := winTerm pc) (hwinTerm pc)
        (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
        DefinableFun2.snd)
  let P_sound : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k →
      FrameRel (cSndA A w) (betaA A a b (cFstA A w)) →
      ArithRMHaltsCodeB A prog (cSndA A w)
  have hP_def : Definable1 A P_sound := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (pa_definableFun1_beta_ab hPA a b).comp fi
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => FrameRel (cSndA A w) (betaA A a b (cFstA A w))) :=
      Definable2.of_right (Definable1.comp2 hFrameRel_def fu hbeta1)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCodeB A prog (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_def1_arithRMHaltsCodeB hPA prog) fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_sound d := by
    refine pa_strong_induction hPA hP_def ?_
    rintro d ih w hid ⟨s, n, hlive, hu_eq, hz_eq⟩
    rw [hu_eq]
    by_cases hhp : prog s.pc = .halt
    · exact ⟨s, rfl, arithRMHalts_reflB hPA prog s hhp⟩
    · rcases arithRMStep_exists hPA prog s with ⟨s', hstep⟩
      rcases arith_rmStep_sound_pos hPA M hw f prog sitePath live ρ
          hhw hsites hlive hhp hstep n with ⟨n', hlive', hreach⟩
      rw [← hz_eq] at hreach
      have hz'_live : cFstA A (frameCodeA A hw sitePath ρ s' n') ≠ zeroA A := by
        unfold frameCodeA winCfgA
        simp only [cFstA, pa_cUnpair_cPair hPA]
        exact pa_ofNat_succ_ne_zero hPA hw.root.val
      rcases arithReachesA_advance_pos hPA hhalt_tr hq_halt hid hreach hz'_live with
        ⟨m, d', hid', hbm, hd'_lt⟩
      let w' := cPairA A (addA A (cFstA A w) m) (encodeRMStateA A s')
      have hw'1 : cFstA A w' = addA A (cFstA A w) m := by simp [w', cFstA, pa_cUnpair_cPair hPA]
      have hw'2 : cSndA A w' = encodeRMStateA A s' := by simp [w', cSndA, pa_cUnpair_cPair hPA]
      rcases ih d' hd'_lt w' (by rwa [hw'1])
        (by rw [hw'1, hw'2]; exact ⟨s', n', hlive', rfl, hbm⟩) with
        ⟨s'', hs''_eq, hh'⟩
      rw [hw'2] at hs''_eq
      rw [← pa_encodeRMState_inj hPA hs''_eq] at hh'
      exact ⟨s, rfl, arithRMHalts_of_stepB hPA prog hstep hh'⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  have hw0_1 : cFstA A w0 = zeroA A := by simp [w0, cFstA, pa_cUnpair_cPair hPA]
  have hw0_2 : cSndA A w0 = encodeRMStateA A s₀ := by simp [w0, cSndA, pa_cUnpair_cPair hPA]
  rcases hall k w0 (by rw [hw0_1, pa_zero_add hPA])
      (by rw [hw0_1, hw0_2, hhalt_tr.1]; exact ⟨s₀, n₀, hstart, rfl, rfl⟩) with ⟨s0', hs0eq, hh0⟩
  rw [hw0_2] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

/-- Backward `ArithHaltsFrom` along any `ArithReach` to a non-halted configuration. -/
theorem arithHaltsFrom_of_reach_bwd {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hreach : ArithReach A M z₀ z₁) (hz1_live : cFstA A z₁ ≠ zeroA A)
    (hh : ArithHaltsFrom A M z₀) :
    ArithHaltsFrom A M z₁ := by
  rcases hh with ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have hreach' : ArithReach A M (betaA A a b (zeroA A)) z₁ := by rwa [htr.1]
  rcases arithReachesA_advance_nonhalted hPA htr hq_halt (pa_zero_add hPA k) hreach' hz1_live with
    ⟨m, d, _, hmd_k, hbm, _⟩
  rw [pa_zero_add hPA] at hmd_k hbm
  -- Extract the suffix `[m .. m+d]` of `beta a b` via `pa_induction`
  have hP : Definable1 A (fun t => ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j)) := by
    let ft : A → A := cFstA A
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
      have heq : (fun u j => betaA A (fa u) (fb u) j) =
          fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
        funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have hbeta_rhs : DefinableFun1 A (fun j => betaA A a b (addA A m j)) :=
      (pa_definableFun1_beta_ab hPA a b).comp (DefinableFun1.add_left m)
    exact Definable1.ex_pair hPA
      (R := fun t a' b' => ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j))
      (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
        (DefinableFun2.comp_left hft)).imp
        (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
  have hshift : ∀ t : A, ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j) := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b
        (addA A m (zeroA A))) with
        ⟨a0, b0, _, h0'⟩
      exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
    · rintro t ⟨a', b', ha'⟩
      rcases pa_beta_extend hPA a' b' (succA A t) (betaA A a b (addA A m (succA A t))) with
        ⟨a'', b'', hag, hst⟩
      refine ⟨a'', b'', fun j hj => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjt | rfl
      · exact (hag j ((pa_lt_succ_iff_le hPA).mpr hjt)).trans (ha' j hjt)
      · exact hst
  rcases hshift d with ⟨a', b', ha'⟩
  refine ⟨z_halt, ⟨d, a', b', ?_, ?_, ?_⟩, hq_halt⟩
  · rw [ha' (zeroA A) (pa_zero_le hPA d), pa_add_zero hPA, hbm]
  · intro j hj
    have hj_le : leA A j d := ((pa_lt_iff_le_and_ne hPA).mp hj).1
    have hsj_le : leA A (succA A j) d := by
      rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hmj_lt : ltA A (addA A m j) k := by
      rcases hj with ⟨r, hr⟩
      exact ⟨r, by rw [← hmd_k, ← hr, pa_add_assoc hPA]⟩
    rw [ha' j hj_le, ha' (succA A j) hsj_le, pa_add_succ hPA]
    exact htr.2.1 (addA A m j) hmj_lt
  · rw [ha' d (pa_le_refl hPA d), hmd_k, htr.2.2]

/-- Backward contextual DAG VM soundness for `recordInlineProg` inside any `A ⊨ PA`:
if `recordMachine` halts from `initZConfigA A`, then `recordInlineProg` halts from
`ArithRMState.ofNat A recordBootPhysState`. -/
theorem recordInlineProg_rmHalts_of_sigma1Halts
    (hsig : A ⊨ sigma1Halts recordMachine) :
    ArithRMHalts A recordInlineProg (ArithRMState.ofNat A recordBootPhysState) := by
  rcases (realize_sigma1Halts hPA recordMachine).mp hsig with ⟨k, a, b, z_halt, htr, hq_halt⟩
  have hhalts_init : ArithHaltsFrom A recordMachine (initZConfigA A) :=
    ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have hframe_eq :
      ofNatA A (zConfigToNat recordBootedZConfig) =
        frameCodeA A recordHW recordSitePath recordInitRho
          (ArithRMState.ofNat A recordBootPhysState) (ofNatA A recordInitPad) := by
    rw [← frameCodeA_ofNat hPA recordHW recordSitePath recordBase recordInitRho
      recordBootPhysState recordInitPad]
    exact congrArg (ofNatA A) (ArithBoot.zConfigToNat_of_toConfig_eq recordBoot_frame)
  have hboot_reach : ArithReach A recordMachine (initZConfigA A)
      (frameCodeA A recordHW recordSitePath recordInitRho
        (ArithRMState.ofNat A recordBootPhysState) (ofNatA A recordInitPad)) := by
    rw [← hframe_eq]
    exact ArithBoot.recordMachine_boot_arithA hPA
  have hboot_live : cFstA A (frameCodeA A recordHW recordSitePath recordInitRho
      (ArithRMState.ofNat A recordBootPhysState) (ofNatA A recordInitPad)) ≠ zeroA A := by
    unfold frameCodeA winCfgA
    simp only [cFstA, pa_cUnpair_cPair hPA]
    exact pa_ofNat_succ_ne_zero hPA recordHW.root.val
  have hhalts_boot := arithHaltsFrom_of_reach_bwd hPA hboot_reach hboot_live hhalts_init
  exact arith_rmHalts_of_haltsFrom hPA recordMachine recordHW recordWindowFuel
    recordInlineProg recordSitePath recordLive recordInitRho
    recordHW_valid recordSites_valid
    (ArithRMState.ofNat A recordBootPhysState) recordInitState_live (ofNatA A recordInitPad)
    hhalts_boot

omit [L_arith.Structure A] hPA in
private theorem recordBoot_phys_eqB :
    rmStateEq recordBootPhysState
        ⟨recordBootLogicalState.pc, fun r => recordBootLogicalState.regs (recordInvPhysReg r)⟩ =
      true := by
  decide +kernel

/-- **Full Backward Arithmetic VM Soundness Theorem (`A ⊨ PA`)**:
if `recordMachine` has a `Σ₁` halting history inside `A ⊨ PA`, then `recordLogicalProg` has a
`β`-coded halting trajectory inside `A` from `arithRecordCanonicalState A`. -/
theorem recordMachine_rmHalts_of_sigma1Halts
    (hsig : A ⊨ sigma1Halts recordMachine) :
    ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A) := by
  have hinline : ArithRMHalts A recordInlineProg (ArithRMState.ofNat A recordBootPhysState) :=
    recordInlineProg_rmHalts_of_sigma1Halts hPA hsig
  have hphys : ArithRMHalts A recordProg (ArithRMState.ofNat A recordBootPhysState) :=
    arithRMHalts_bypass_bwd hPA recordProg recordInlineProg recordBypass_valid _ hinline
  have hperm :
      ArithRMHalts A (fun pc => mapRMInstr recordPhysReg (recordLogicalProg pc))
        ⟨(ArithRMState.ofNat A recordBootLogicalState).pc,
          fun r => (ArithRMState.ofNat A recordBootLogicalState).regs (recordInvPhysReg r)⟩ := by
    have hst_eq : (⟨(ArithRMState.ofNat A recordBootLogicalState).pc,
        fun r => (ArithRMState.ofNat A recordBootLogicalState).regs (recordInvPhysReg r)⟩ :
        ArithRMState A recordNumRegs recordProgLen) =
        ArithRMState.ofNat A recordBootPhysState := by
      have hnat := eq_of_rmStateEq recordBoot_phys_eqB
      cases hnat
      rfl
    rw [hst_eq]
    exact (arithRMHalts_congr_prog recordProg
      (fun pc => mapRMInstr recordPhysReg (recordLogicalProg pc)) recordPermProg_eq _).mp hphys
  have hboot_log : ArithRMHalts A recordLogicalProg (ArithRMState.ofNat A recordBootLogicalState) :=
    (arithRMHalts_perm_iff hPA recordPhysReg recordInvPhysReg
      recordPerm_inv1 recordPerm_inv2 recordLogicalProg _).mp hperm
  have hchain : ArithRMHalts A recordLogicalProg (ArithRMState.ofNat A recordBootLogicalState) →
      ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A) :=
    recordBoot_lift_segments
      (Q := fun st => ArithRMHalts A recordLogicalProg (ArithRMState.ofNat A st) →
        ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A))
      (fun h hq hh => hq (arithRMHalts_of_rmStepsEq_bwd hPA h hh))
      id
  exact hchain hboot_log

/-- **Bidirectional Arithmetic VM Equivalence inside any `A ⊨ PA`**:
`(A ⊨ sigma1Halts recordMachine) ↔ ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A)`.
-/
theorem recordMachine_sigma1Halts_iff_rmHalts :
    (A ⊨ sigma1Halts recordMachine) ↔
      ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A) :=
  ⟨recordMachine_rmHalts_of_sigma1Halts hPA, recordMachine_sigma1Halts_of_rmHalts hPA⟩

end MainVMSoundness

end ZfcIndependentTm.Sigma1
