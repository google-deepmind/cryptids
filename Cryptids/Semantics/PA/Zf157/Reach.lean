/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Kit
public import Cryptids.Semantics.PA.Zf157.ArithPhys
public import Cryptids.Zf157.Core.RMProg
public import Cryptids.Zf173.Core.CEnumSimArith
public import Cryptids.Semantics.PA.Zf173.ArithVMSoundness

/-!
# The register program inside a model of PA: reachability with named registers

`R s t`: the register program goes from `s` to `t` along a coded run whose length is an
element of the model.  `Hlt s`: it halts from `s`.  Both are definable when the registers are
given by definable functions, so they can be used in inductions inside the model.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N regOf finOf)

/-! ## Following a halting run (any model, any program) -/

section Follow
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem stepCode_halt {R P : ℕ} {prog : RMProg R P} {s : ArithRMState A R P} {v : A}
    (hh : prog s.pc = .halt) (h : ArithRMStepCode A prog (encodeRMStateA A s) v) :
    v = encodeRMStateA A s := by
  rcases h with ⟨s₁, s₁', hu, rfl, hst⟩
  have hs : s₁ = s := pa_encodeRMState_inj hPA hu.symm
  subst hs
  unfold ArithRMStep at hst
  rw [hh] at hst
  rw [hst]

theorem lt_iff_succ_le {x y : A} : ltA A x y ↔ leA A (succA A x) y := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [pa_succ_add hPA, ← pa_add_succ hPA, hz]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [pa_add_succ hPA, ← pa_succ_add hPA, hz]⟩

/-- A run from a state on a halting run stays on that run until its end; if it ends at a state
that is not a halt, it ends before the halt. -/
theorem follow {R P : ℕ} {prog : RMProg R P} {k a b : A} {s₀ sₖ : ArithRMState A R P}
    (hmain : ArithRMReaches A prog k a b s₀ sₖ) (hhalt : prog sₖ.pc = .halt)
    {i m a' b' : A} {s t : ArithRMState A R P} (hi : leA A i k)
    (hs : betaA A a b i = encodeRMStateA A s)
    (hr : ArithRMReaches A prog m a' b' s t) (ht : prog t.pc ≠ .halt) :
    leA A (addA A i m) k ∧ betaA A a b (addA A i m) = encodeRMStateA A t := by
  have hQ : Definable1 A (fun j => leA A j m →
      (leA A (addA A i j) k → betaA A a' b' j = betaA A a b (addA A i j)) ∧
      (leA A k (addA A i j) → betaA A a' b' j = betaA A a b k)) := by
    have hb' : DefinableFun1 A (fun j => betaA A a' b' j) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a') (DefinableFun1.const b')
        DefinableFun1.id
    have hij : DefinableFun1 A (fun j => addA A i j) := DefinableFun1.add_left i
    have hb : DefinableFun1 A (fun j => betaA A a b (addA A i j)) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) hij
    exact (Definable1.le_funs DefinableFun1.id (DefinableFun1.const m)).imp
      (((Definable1.le_funs hij (DefinableFun1.const k)).imp (Definable1.eq_funs hb' hb)).and
       ((Definable1.le_funs (DefinableFun1.const k) hij).imp
         (Definable1.eq_funs hb' (DefinableFun1.const (betaA A a b k)))))
  have key : ∀ j, leA A j m →
      (leA A (addA A i j) k → betaA A a' b' j = betaA A a b (addA A i j)) ∧
      (leA A k (addA A i j) → betaA A a' b' j = betaA A a b k) := by
    refine pa_induction hPA hQ ?_ ?_
    · intro _
      rw [pa_add_zero hPA]
      refine ⟨fun _ => hr.1.trans hs.symm, fun hk => ?_⟩
      have e : i = k := pa_le_antisymm hPA hi hk
      rw [hr.1, ← hs, e]
    · intro j ih hj
      have hjm : ltA A j m := (lt_iff_succ_le hPA).mpr hj
      have hjle : leA A j m := ((pa_lt_iff_le_and_ne hPA).mp hjm).1
      obtain ⟨ih1, ih2⟩ := ih hjle
      have hstep := hr.2.1 j hjm
      rw [pa_add_succ hPA]
      rcases pa_lt_trichotomy hPA (addA A i j) k with hlt | heq | hgt
      · have h1 := ih1 ((pa_lt_iff_le_and_ne hPA).mp hlt).1
        have hmainstep := hmain.2.1 (addA A i j) hlt
        rw [h1] at hstep
        have heq' := arithRMStepCode_det hPA hstep hmainstep
        refine ⟨fun _ => heq', fun hk => ?_⟩
        have hle : leA A (succA A (addA A i j)) k := (lt_iff_succ_le hPA).mp hlt
        have e : succA A (addA A i j) = k := pa_le_antisymm hPA hle hk
        rw [heq', e]
      · have h2 := ih2 (by rw [heq]; exact pa_le_refl hPA k)
        rw [h2, hmain.2.2] at hstep
        have hv := stepCode_halt hPA hhalt hstep
        refine ⟨fun hle => ?_, fun _ => ?_⟩
        · exfalso
          rw [heq] at hle
          exact pa_lt_irrefl hPA k ((lt_iff_succ_le hPA).mpr hle)
        · rw [hv, hmain.2.2]
      · have hkle : leA A k (addA A i j) := ((pa_lt_iff_le_and_ne hPA).mp hgt).1
        have h2 := ih2 hkle
        rw [h2, hmain.2.2] at hstep
        have hv := stepCode_halt hPA hhalt hstep
        refine ⟨fun hle => ?_, fun _ => ?_⟩
        · exfalso
          have h3 : ltA A (addA A i j) k := (lt_iff_succ_le hPA).mpr hle
          exact pa_lt_irrefl hPA k (pa_lt_trans hPA hgt h3)
        · rw [hv, hmain.2.2]
  obtain ⟨k1, k2⟩ := key m (pa_le_refl hPA m)
  rcases pa_le_total hPA (addA A i m) k with hle | hge
  · exact ⟨hle, by rw [← k1 hle, hr.2.2]⟩
  · exfalso
    have h := k2 hge
    rw [hr.2.2, hmain.2.2] at h
    have e : t = sₖ := pa_encodeRMState_inj hPA h
    exact ht (e ▸ hhalt)

omit hPA in
theorem arithStep_inc_iff {R P : ℕ} {prog : RMProg R P} {s s' : ArithRMState A R P}
    {k : Fin R} {nxt : Fin P} (h : prog s.pc = .inc k nxt) :
    ArithRMStep A prog s s' ↔
      s' = { pc := nxt, regs := fun r => if r = k then succA A (s.regs k) else s.regs r } := by
  unfold ArithRMStep
  rw [h]

omit hPA in
theorem arithStep_jmp_iff {R P : ℕ} {prog : RMProg R P} {s s' : ArithRMState A R P}
    {tgt : Fin P} (h : prog s.pc = .jmp tgt) :
    ArithRMStep A prog s s' ↔ s' = { pc := tgt, regs := s.regs } := by
  unfold ArithRMStep
  rw [h]

omit hPA in
theorem arithStep_dec_iff {R P : ℕ} {prog : RMProg R P} {s s' : ArithRMState A R P}
    {k : Fin R} {zN nzN : Fin P} (h : prog s.pc = .decNZ k zN nzN) :
    ArithRMStep A prog s s' ↔
      ((s.regs k = zeroA A ∧ s' = { pc := zN, regs := s.regs }) ∨
        (∃ r' : A, s.regs k = succA A r' ∧
          s' = { pc := nzN, regs := fun r => if r = k then r' else s.regs r })) := by
  unfold ArithRMStep
  rw [h]

end Follow

/-! ## Named registers over the model -/

section Named
variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M

/-- Registers in the order `W, Y, T, L, A, D, H, X`. -/
def mk8 (w y t l a d h x : PAM M) : Reg → PAM M
  | .W => w | .Y => y | .T => t | .L => l | .A => a | .D => d | .H => h | .X => x

def fin8 (ρ : Reg → PAM M) : Fin z157NumRegs → PAM M := fun i => ρ (regOf i)

def st (n : ℕ) (hn : n < z157Len) (ρ : Reg → PAM M) :
    ArithRMState (PAM M) z157NumRegs z157Len := ⟨⟨n, hn⟩, fin8 ρ⟩

theorem regOf_inj {i k : Fin 8} (h : regOf i = regOf k) : i = k := by
  have := congrArg finOf h
  rwa [ConjectureMachines.Zf157.RM.finOf_regOf, ConjectureMachines.Zf157.RM.finOf_regOf] at this

omit [PAStructure M] [PAModel M] in
theorem fin8_update (ρ : Reg → PAM M) (k : Fin 8) (v : PAM M) :
    fin8 (Function.update ρ (regOf k) v) = fun i => if i = k then v else fin8 ρ i := by
  funext i
  unfold fin8
  by_cases h : i = k
  · subst h
    simp
  · have h' : regOf i ≠ regOf k := fun e => h (regOf_inj e)
    simp [h, h']

/-- One step of the register program from a site that is not a halt. -/
def Step1 (s t : ℕ × (Reg → PAM M)) : Prop :=
  ∃ (hs : s.1 < z157Len) (ht : t.1 < z157Len),
    ArithRMStep A z157GhostProg (st s.1 hs s.2) (st t.1 ht t.2)

/-- Reachability along a coded run. -/
def R (s t : ℕ × (Reg → PAM M)) : Prop :=
  ∃ (hs : s.1 < z157Len) (ht : t.1 < z157Len) (k a b : PAM M),
    ArithRMReaches A z157GhostProg k a b (st s.1 hs s.2) (st t.1 ht t.2)

theorem R.refl (s : ℕ × (Reg → PAM M)) (hs : s.1 < z157Len) : R s s := by
  obtain ⟨a, b, _, h0⟩ := pa_beta_extend (pam_models_PA (M := M)) (zeroA A) (zeroA A) (zeroA A)
    (encodeRMStateA A (st s.1 hs s.2))
  exact ⟨hs, hs, zeroA A, a, b, h0, fun i hi => absurd hi (pa_not_lt_zero pam_models_PA i), h0⟩

theorem R.trans {s t u : ℕ × (Reg → PAM M)} (h1 : R s t) (h2 : R t u) : R s u := by
  obtain ⟨hs, ht, k₁, a₁, b₁, hr1⟩ := h1
  obtain ⟨_, hu, k₂, a₂, b₂, hr2⟩ := h2
  obtain ⟨a, b, hr⟩ := arithRMReaches_trans pam_models_PA z157GhostProg hr1 hr2
  exact ⟨hs, hu, _, a, b, hr⟩

theorem R.of_step {s t : ℕ × (Reg → PAM M)} (h : Step1 s t) : R s t := by
  obtain ⟨hs, ht, hst⟩ := h
  obtain ⟨a, b, hr⟩ := arithRMStep_single_step pam_models_PA z157GhostProg hst
  exact ⟨hs, ht, _, a, b, hr⟩

omit [PAModel M] in
theorem R.to {s : ℕ × (Reg → PAM M)} {n : ℕ} {ρ ρ' : Reg → PAM M} (h : R s (n, ρ))
    (e : ρ = ρ') : R s (n, ρ') := e ▸ h

theorem site_lt {n : ℕ} (h : z157N n ≠ .halt) : n < z157Len := by
  by_contra hc
  apply h
  unfold z157N
  rw [dite_eq_right hc]

theorem z157N_eq {n : ℕ} (hn : n < z157Len) : z157N n = ConjectureMachines.Zf157.RM.toNI
    (z157GhostProg ⟨n, hn⟩) := by
  unfold z157N
  rw [dite_eq_left hn]

theorem step_inc {n q : ℕ} {r : Reg} (h : z157N n = .inc r q) (ρ : Reg → PAM M) :
    Step1 (n, ρ) (q, Function.update ρ r (ρ r + 1)) := by
  have hn : n < z157Len := site_lt (by rw [h]; exact fun e => by cases e)
  rw [z157N_eq hn] at h
  cases hi : z157GhostProg ⟨n, hn⟩ with
  | inc k nxt =>
    rw [hi] at h
    simp only [ConjectureMachines.Zf157.RM.toNI, NI.inc.injEq] at h
    obtain ⟨hk, hq⟩ := h
    subst hk hq
    refine ⟨hn, nxt.isLt, ?_⟩
    refine (arithStep_inc_iff (s := st n hn ρ) hi).mpr ?_
    change st nxt.val nxt.isLt _ = _
    unfold st
    rw [fin8_update]
    simp only [succA_pam]
    rfl
  | decNZ k z nz => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | jmp q' => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | halt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h

omit [PAModel M] in
theorem step_jmp {n q : ℕ} (h : z157N n = .jmp q) (ρ : Reg → PAM M) :
    Step1 (n, ρ) (q, ρ) := by
  have hn : n < z157Len := site_lt (by rw [h]; exact fun e => by cases e)
  rw [z157N_eq hn] at h
  cases hi : z157GhostProg ⟨n, hn⟩ with
  | jmp tgt =>
    rw [hi] at h
    simp only [ConjectureMachines.Zf157.RM.toNI, NI.jmp.injEq] at h
    subst h
    refine ⟨hn, tgt.isLt, ?_⟩
    exact (arithStep_jmp_iff (s := st n hn ρ) hi).mpr rfl
  | decNZ k z nz => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | inc k nxt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | halt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h

omit [PAModel M] in
theorem step_dec_zero {n z nz : ℕ} {r : Reg} (h : z157N n = .dec r z nz) {ρ : Reg → PAM M}
    (h0 : ρ r = 0) : Step1 (n, ρ) (z, ρ) := by
  have hn : n < z157Len := site_lt (by rw [h]; exact fun e => by cases e)
  rw [z157N_eq hn] at h
  cases hi : z157GhostProg ⟨n, hn⟩ with
  | decNZ k zN nzN =>
    rw [hi] at h
    simp only [ConjectureMachines.Zf157.RM.toNI, NI.dec.injEq] at h
    obtain ⟨hk, hz, hnz⟩ := h
    subst hk hz hnz
    refine ⟨hn, zN.isLt, ?_⟩
    exact (arithStep_dec_iff (s := st n hn ρ) hi).mpr (Or.inl ⟨h0, rfl⟩)
  | inc k nxt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | jmp q' => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | halt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h

theorem step_dec_succ {n z nz : ℕ} {r : Reg} (h : z157N n = .dec r z nz) {ρ : Reg → PAM M}
    {v : PAM M} (hv : ρ r = v + 1) : Step1 (n, ρ) (nz, Function.update ρ r v) := by
  have hn : n < z157Len := site_lt (by rw [h]; exact fun e => by cases e)
  rw [z157N_eq hn] at h
  cases hi : z157GhostProg ⟨n, hn⟩ with
  | decNZ k zN nzN =>
    rw [hi] at h
    simp only [ConjectureMachines.Zf157.RM.toNI, NI.dec.injEq] at h
    obtain ⟨hk, hz, hnz⟩ := h
    subst hk hz hnz
    refine ⟨hn, nzN.isLt, ?_⟩
    refine (arithStep_dec_iff (s := st n hn ρ) hi).mpr (Or.inr ⟨v, ?_, ?_⟩)
    · change ρ (regOf k) = succA A v
      rw [hv, succA_pam]
    · change st nzN.val nzN.isLt _ = _
      unfold st
      rw [fin8_update]
  | inc k nxt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | jmp q' => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | halt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h

/-! ## Halting -/

def Hlt (s : ℕ × (Reg → PAM M)) : Prop :=
  ∃ hs : s.1 < z157Len, ArithRMHalts A z157GhostProg (st s.1 hs s.2)

theorem Hlt.of_R {s t : ℕ × (Reg → PAM M)} (h : R s t) (ht : Hlt t) : Hlt s := by
  obtain ⟨hs, ht', k₁, a₁, b₁, hr1⟩ := h
  obtain ⟨_, k₂, a₂, b₂, sₖ, hr2, hh⟩ := ht
  obtain ⟨a, b, hr⟩ := arithRMReaches_trans pam_models_PA z157GhostProg hr1 hr2
  exact ⟨hs, _, a, b, sₖ, hr, hh⟩

theorem Hlt.of_halt {n : ℕ} (hn : n < z157Len) (h : z157N n = .halt) (ρ : Reg → PAM M) :
    Hlt (n, ρ) := by
  obtain ⟨_, _, k, a, b, hr⟩ := R.refl (M := M) (n, ρ) hn
  refine ⟨hn, k, a, b, st n hn ρ, hr, ?_⟩
  rw [z157N_eq hn] at h
  cases hi : z157GhostProg ⟨n, hn⟩ with
  | halt => exact hi
  | inc k nxt => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | jmp q' => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h
  | decNZ k z nz => rw [hi] at h; simp [ConjectureMachines.Zf157.RM.toNI] at h

/-! ## Definability -/

theorem paFun_packFin {k : ℕ} : ∀ {n : ℕ} {F : Fin n → (Fin k → PAM M) → PAM M},
    (∀ i, PAFunN k (F i)) → PAFunN k (fun xs => packFinA (PAM M) (fun i => F i xs))
  | 0, _, _ => paFun_const (0 : PAM M)
  | n + 1, F, h => by
    have ih := paFun_packFin (F := fun i => F i.succ) (fun i => h i.succ)
    refine paFunN_congr (fun xs => ?_) (paFun_mPair (h 0) ih)
    change _ = cPairA (PAM M) (F 0 xs) (packFinA (PAM M) (fun i => F i.succ xs))
    rw [cPairA_pam_eq]

theorem paFun_enc {k : ℕ} (n : ℕ) (hn : n < z157Len) {f : Reg → (Fin k → PAM M) → PAM M}
    (hf : ∀ r, PAFunN k (f r)) :
    PAFunN k (fun xs => encodeRMStateA (PAM M) (st n hn (fun r => f r xs))) := by
  have hp := paFun_packFin (F := fun (i : Fin z157NumRegs) xs => f (regOf i) xs)
    (fun i => hf (regOf i))
  refine paFunN_congr (fun xs => ?_) (paFun_mPair (paFun_const ((n : ℕ) : PAM M)) hp)
  change _ = cPairA (PAM M) (ofNatA (PAM M) n) (packFinA (PAM M) (fin8 (fun r => f r xs)))
  rw [cPairA_pam_eq, ofNatA_pam]
  rfl

theorem R_iff_code {n m : ℕ} (hn : n < z157Len) (hm : m < z157Len) (ρ ρ' : Reg → PAM M) :
    R (n, ρ) (m, ρ') ↔ ArithRMReachesExistsCode (PAM M) z157GhostProg
      (encodeRMStateA (PAM M) (st n hn ρ)) (encodeRMStateA (PAM M) (st m hm ρ')) := by
  constructor
  · rintro ⟨_, _, k, a, b, hr⟩
    exact ⟨_, _, k, a, b, rfl, rfl, hr⟩
  · rintro ⟨s₁, s₂, k, a, b, h1, h2, hr⟩
    have e1 := pa_encodeRMState_inj (pam_models_PA (M := M)) h1
    have e2 := pa_encodeRMState_inj (pam_models_PA (M := M)) h2
    subst e1 e2
    exact ⟨hn, hm, k, a, b, hr⟩

/-- Reachability between sites, with registers given by definable functions, is definable. -/
theorem paDef_R {k : ℕ} (n m : ℕ) {f g : Reg → (Fin k → PAM M) → PAM M}
    (hf : ∀ r, PAFunN k (f r)) (hg : ∀ r, PAFunN k (g r)) :
    PADefN k (fun xs => R (n, fun r => f r xs) (m, fun r => g r xs)) := by
  by_cases hn : n < z157Len
  · by_cases hm : m < z157Len
    · exact paDefN_congr (fun xs => (R_iff_code hn hm _ _).symm)
        (paDef_of_definable2
          (pa_definable2_arithRMReachesExists (pam_models_PA (M := M)) z157GhostProg)
          (paFun_enc n hn hf) (paFun_enc m hm hg))
    · exact paDefN_congr (fun xs => ⟨False.elim, fun ⟨_, h, _⟩ => hm h⟩) (paDef_false k)
  · exact paDefN_congr (fun xs => ⟨False.elim, fun ⟨h, _⟩ => hn h⟩) (paDef_false k)

theorem Hlt_iff_code {n : ℕ} (hn : n < z157Len) (ρ : Reg → PAM M) :
    Hlt (n, ρ) ↔ ArithRMHaltsCodeB (PAM M) z157GhostProg
      (encodeRMStateA (PAM M) (st n hn ρ)) := by
  constructor
  · rintro ⟨_, hh⟩
    exact ⟨_, rfl, hh⟩
  · rintro ⟨s, h1, hh⟩
    have e1 := pa_encodeRMState_inj (pam_models_PA (M := M)) h1
    subst e1
    exact ⟨hn, hh⟩

theorem paDef_Hlt {k : ℕ} (n : ℕ) {f : Reg → (Fin k → PAM M) → PAM M}
    (hf : ∀ r, PAFunN k (f r)) :
    PADefN k (fun xs => Hlt (n, fun r => f r xs)) := by
  by_cases hn : n < z157Len
  · exact paDefN_congr (fun xs => (Hlt_iff_code hn _).symm)
      (paDef_of_definable1
        (pa_def1_arithRMHaltsCodeB (pam_models_PA (M := M)) z157GhostProg)
        (paFun_enc n hn hf))
  · exact paDefN_congr (fun xs => ⟨False.elim, fun ⟨h, _⟩ => hn h⟩) (paDef_false k)

omit [PAModel M] in
theorem paFun_mk8 {k : ℕ} {w y t l a d h x : (Fin k → PAM M) → PAM M}
    (hw : PAFunN k w) (hy : PAFunN k y) (ht : PAFunN k t) (hl : PAFunN k l)
    (ha : PAFunN k a) (hd : PAFunN k d) (hh : PAFunN k h) (hx : PAFunN k x) :
    ∀ r, PAFunN k (fun xs => mk8 (w xs) (y xs) (t xs) (l xs) (a xs) (d xs) (h xs) (x xs) r) := by
  intro r
  cases r <;> assumption

omit [PAModel M] in
theorem paFun_update {k : ℕ} {f : Reg → (Fin k → PAM M) → PAM M} (hf : ∀ r, PAFunN k (f r))
    (r₀ : Reg) {v : (Fin k → PAM M) → PAM M} (hv : PAFunN k v) :
    ∀ r, PAFunN k (fun xs => Function.update (fun r' => f r' xs) r₀ (v xs) r) := by
  intro r
  by_cases h : r = r₀
  · subst h
    simpa using hv
  · simpa [Function.update_of_ne h] using hf r

end Named

end ConjectureMachines.Zf157.Arith
