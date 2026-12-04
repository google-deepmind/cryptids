/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.VMCorrectness
public import Cryptids.Zf173.Core.ArithInterface
public import Cryptids.Zf173.Core.ArithVM
public import Cryptids.Zf173.Core.CProofArith

/-!
# Arithmetic `C` Enumerator Simulation Inside `A ⊨ PA`

Internalizes the enumerator register-machine simulation inside any model `A ⊨ PA`:
- Register-state packing (`mkRegsA`, `updateRegA`, `encodeRegsA`, `decodeRegsA`)
- `ArithRMReachesExistsCode` and its definability (`pa_definable2_arithRMReachesExists`)
- Static `DAGTree` resolution helpers and big-step simulation `SubExecA`
- Full single-step and multi-step enumerator simulation (`cEnumStep_sim_recordProgA`).
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open ZfcIndependentTm.VMCorrectness
open FirstOrder FirstOrder.Language

section RegHelpers

noncomputable def mkRegsA (A : Type) (np t w a d h s1 s2 pl : A) : Fin recordNumRegs → A
  | ⟨0, _⟩ => np
  | ⟨1, _⟩ => t
  | ⟨2, _⟩ => w
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => d
  | ⟨5, _⟩ => h
  | ⟨6, _⟩ => s1
  | ⟨7, _⟩ => s2
  | ⟨8, _⟩ => pl

def updateRegA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) (v : A) : Fin R → A :=
  fun r => if r = k then v else regs r

theorem updateRegA_mkRegsA_0 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨0, by decide⟩ v =
      mkRegsA A v t w a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_1 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨1, by decide⟩ v =
      mkRegsA A np v w a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_2 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨2, by decide⟩ v =
      mkRegsA A np t v a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_3 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨3, by decide⟩ v =
      mkRegsA A np t w v d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_4 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨4, by decide⟩ v =
      mkRegsA A np t w a v h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_5 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨5, by decide⟩ v =
      mkRegsA A np t w a d v s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_6 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨6, by decide⟩ v =
      mkRegsA A np t w a d h v s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_7 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨7, by decide⟩ v =
      mkRegsA A np t w a d h s1 v pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem updateRegA_mkRegsA_8 {A : Type} (np t w a d h s1 s2 pl v : A) :
    updateRegA (mkRegsA A np t w a d h s1 s2 pl) ⟨8, by decide⟩ v =
      mkRegsA A np t w a d h s1 s2 v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

end RegHelpers

section RMReachesDefinability

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
private theorem definable2_exists_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∃ a ∈ xs, R a x y) := by
  induction xs with
  | nil =>
    refine Definable2.equiv (fun _ _ => ?_) (Definable2.const False)
    simp
  | cons a as ih =>
    have ha := hR a (by simp)
    have has := ih (fun b hb => hR b (by simp [hb]))
    refine Definable2.equiv (fun x y => ?_) (ha.or has)
    simp

omit hPA in
private theorem definable2_forall_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∀ a ∈ xs, R a x y) := by
  induction xs with
  | nil =>
    refine Definable2.equiv (fun _ _ => ?_) (Definable2.const True)
    simp
  | cons a as ih =>
    have ha := hR a (by simp)
    have has := ih (fun b hb => hR b (by simp [hb]))
    refine Definable2.equiv (fun x y => ?_) (ha.and has)
    simp

omit hPA in
private theorem definable1_exists_mem {α : Type*} (xs : List α) {P : α → A → Prop}
    (hP : ∀ a ∈ xs, Definable1 A (P a)) :
    Definable1 A (fun x => ∃ a ∈ xs, P a x) := by
  induction xs with
  | nil =>
    refine Definable1.equiv (fun _ => ?_) (Definable1.const False)
    simp
  | cons a as ih =>
    have ha := hP a (by simp)
    have has := ih (fun b hb => hP b (by simp [hb]))
    refine Definable1.equiv (fun x => ?_) (ha.or has)
    simp

omit hPA in
noncomputable def iterSndA (A : Type) [L_arith.Structure A] : ℕ → A → A
  | 0, z => z
  | n + 1, z => iterSndA A n (cSndA A z)

theorem pa_definableFun1_iterSndA (n : ℕ) : DefinableFun1 A (iterSndA A n) := by
  induction n with
  | zero => exact DefinableFun1.id
  | succ n ih => exact ih.comp (pa_definableFun1_cSnd hPA)

theorem pa_definableFun1_unpackFinA {n : ℕ} (i : Fin n) :
    DefinableFun1 A (fun z => unpackFinA A n z i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [unpackFinA] using pa_definableFun1_cFst hPA
    · simpa [unpackFinA] using (ih j).comp (pa_definableFun1_cSnd hPA)

theorem pa_packFinA_unpackFinA_iff :
    ∀ {n : ℕ} (z : A), z = packFinA A (unpackFinA A n z) ↔ iterSndA A n z = zeroA A
  | 0, z => by simp [packFinA, iterSndA]
  | n + 1, z => by
    simp only [packFinA, unpackFinA, Fin.cons_zero, Fin.cons_succ, iterSndA]
    constructor
    · intro h
      have hpair := congrArg (cSndA A) h
      have h2 : cSndA A z = packFinA A (unpackFinA A n (cSndA A z)) := by
        calc cSndA A z
            = cSndA A (cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z)))) := hpair
          _ = packFinA A (unpackFinA A n (cSndA A z)) :=
              (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
      exact (pa_packFinA_unpackFinA_iff (cSndA A z)).mp h2
    · intro h
      have hsnd := (pa_packFinA_unpackFinA_iff (cSndA A z)).mpr h
      calc z = cPairA A (cFstA A z) (cSndA A z) := (pa_cPair_cUnpair hPA z).symm
        _ = cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z))) := by rw [← hsnd]

theorem pa_iterSndA_packFinA :
    ∀ {n : ℕ} (f : Fin n → A), iterSndA A n (packFinA A f) = zeroA A :=
  fun f => (pa_packFinA_unpackFinA_iff hPA _).mp (by rw [pa_unpackFin_packFin hPA])

theorem pa_exists_encodeRMState_iff {R P : ℕ} (u : A) :
    (∃ s : ArithRMState A R P, u = encodeRMStateA A s) ↔
      (∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) ∧
      iterSndA A R (cSndA A u) = zeroA A := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨s.pc, List.mem_finRange _, ?_⟩, ?_⟩
    · simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [encodeRMStateA, cSndA, (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2]
      exact pa_iterSndA_packFinA hPA s.regs
  · rintro ⟨⟨pc, _, hpc⟩, hsnd⟩
    refine ⟨⟨pc, unpackFinA A R (cSndA A u)⟩, ?_⟩
    have hpack : cSndA A u = packFinA A (unpackFinA A R (cSndA A u)) :=
      (pa_packFinA_unpackFinA_iff hPA (cSndA A u)).mpr hsnd
    unfold encodeRMStateA
    rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]

theorem pa_definable1_exists_encodeRMState {R P : ℕ} :
    Definable1 A (fun u => ∃ s : ArithRMState A R P, u = encodeRMStateA A s) := by
  refine Definable1.equiv (fun u => pa_exists_encodeRMState_iff hPA u) ?_
  have hpc : Definable1 A (fun u => ∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) :=
    definable1_exists_mem (List.finRange P) (fun pc _ =>
      Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  have hsnd : Definable1 A (fun u => iterSndA A R (cSndA A u) = zeroA A) :=
    Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA))
  exact hpc.and hsnd

theorem pa_definable2_arithRMStepCode {R P : ℕ} (prog : RMProg R P) :
    Definable2 A (ArithRMStepCode A prog) := by
  let r1 : Fin R → A → A := fun i u => unpackFinA A R (cSndA A u) i
  have hr1 : ∀ i : Fin R, DefinableFun1 A (r1 i) := fun i =>
    (pa_definableFun1_unpackFinA hPA i).comp (pa_definableFun1_cSnd hPA)
  have heq : ∀ u₁ u₂ : A, ArithRMStepCode A prog u₁ u₂ ↔
      iterSndA A R (cSndA A u₁) = zeroA A ∧
      iterSndA A R (cSndA A u₂) = zeroA A ∧
      (∃ pc ∈ List.finRange P,
        cFstA A u₁ = ofNatA A pc.val ∧
        match prog pc with
        | .halt => u₂ = u₁
        | .jmp tgt =>
          cFstA A u₂ = ofNatA A tgt.val ∧ ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁
        | .inc k nxt =>
          cFstA A u₂ = ofNatA A nxt.val ∧
          r1 k u₂ = succA A (r1 k u₁) ∧
          ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁
        | .decNZ k zNxt nzNxt =>
          (r1 k u₁ = zeroA A ∧ cFstA A u₂ = ofNatA A zNxt.val ∧
            ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) ∨
          (r1 k u₁ = succA A (r1 k u₂) ∧ cFstA A u₂ = ofNatA A nzNxt.val ∧
            ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁)) := by
    intro u₁ u₂
    constructor
    · rintro ⟨s₁, s₂, rfl, rfl, hstep⟩
      have h1 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₁)).mp ⟨s₁, rfl⟩
      have h2 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₂)).mp ⟨s₂, rfl⟩
      have hr1_s1 : ∀ i, r1 i (encodeRMStateA A s₁) = s₁.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hr1_s2 : ∀ i, r1 i (encodeRMStateA A s₂) = s₂.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hpc1 : cFstA A (encodeRMStateA A s₁) = ofNatA A s₁.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      have hpc2 : cFstA A (encodeRMStateA A s₂) = ofNatA A s₂.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      refine ⟨h1.2, h2.2, s₁.pc, List.mem_finRange _, hpc1, ?_⟩
      unfold ArithRMStep at hstep
      cases hpi : prog s₁.pc with
      | halt => simp only [hpi] at hstep; subst hstep; rfl
      | jmp tgt =>
        simp only [hpi] at hstep; subst hstep
        exact ⟨hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
      | inc k nxt =>
        simp only [hpi] at hstep; subst hstep
        refine ⟨hpc2, ?_, fun i _ hne => ?_⟩
        · rw [hr1_s1, hr1_s2]; simp
        · rw [hr1_s1, hr1_s2]; simp [hne]
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hstep
        rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
        · left; refine ⟨by rw [hr1_s1, hz], hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
        · right
          refine ⟨by rw [hr1_s1, hr1_s2, hsucc]; simp, hpc2, fun i _ hne => ?_⟩
          rw [hr1_s1, hr1_s2]; simp [hne]
    · rintro ⟨hs1, hs2, pc, _, hpc1, hbr⟩
      have hpack1 : cSndA A u₁ = packFinA A (r1 · u₁) := (pa_packFinA_unpackFinA_iff hPA _).mpr hs1
      have hpack2 : cSndA A u₂ = packFinA A (r1 · u₂) := (pa_packFinA_unpackFinA_iff hPA _).mpr hs2
      let s₁ : ArithRMState A R P := ⟨pc, fun i => r1 i u₁⟩
      have hu1 : u₁ = encodeRMStateA A s₁ := by
        unfold encodeRMStateA; rw [← hpc1, ← hpack1, pa_cPair_cUnpair hPA]
      cases hpi : prog pc with
      | halt =>
        simp only [hpi] at hbr
        subst hbr
        exact ⟨s₁, s₁, hu1, hu1, by dsimp only [ArithRMStep, s₁]; rw [hpi]⟩
      | jmp tgt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hregs⟩
        let s₂ : ArithRMState A R P := ⟨tgt, fun i => r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = (fun i => r1 i u₁) :=
            funext fun i => hregs i (List.mem_finRange i)
          dsimp only [encodeRMStateA, s₂]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | inc k nxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hk, hother⟩
        let s₂ : ArithRMState A R P := ⟨nxt, fun i => if i = k then succA A (r1 k u₁) else r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = s₂.regs := by
            funext i
            by_cases hi : i = k
            · subst hi; simp [s₂, hk]
            · simp [s₂, hi, hother i (List.mem_finRange i) hi]
          dsimp only [encodeRMStateA]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hz, hpc2, hregs⟩ | ⟨hsucc, hpc2, hother⟩
        · let s₂ : ArithRMState A R P := ⟨zNxt, fun i => r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => hregs i (List.mem_finRange i)
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inl ⟨hz, rfl⟩
        · let s₂ : ArithRMState A R P := ⟨nzNxt, fun i => if i = k then r1 k u₂ else r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := by
              funext i
              by_cases hi : i = k
              · subst hi; simp [s₂]
              · simp [s₂, hi, hother i (List.mem_finRange i) hi]
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inr ⟨r1 k u₂, hsucc, rfl⟩
  refine Definable2.equiv (fun u₁ u₂ => heq u₁ u₂) ?_
  have hs1 : Definable2 A (fun u₁ _ => iterSndA A R (cSndA A u₁) = zeroA A) :=
    Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  have hs2 : Definable2 A (fun _ u₂ => iterSndA A R (cSndA A u₂) = zeroA A) :=
    Definable2.of_right (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  refine hs1.and (hs2.and ?_)
  refine definable2_exists_mem (List.finRange P) (fun pc _ => ?_)
  have hpc1 : Definable2 A (fun u₁ _ => cFstA A u₁ = ofNatA A pc.val) :=
    Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  refine hpc1.and ?_
  have heqRegs : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) :=
    definable2_forall_mem (List.finRange R) (fun i _ =>
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i)))
  cases hpi : prog pc with
  | halt => exact Definable2.eq_fun2 DefinableFun2.snd DefinableFun2.fst
  | jmp tgt =>
    have hpc2 : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A tgt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    exact hpc2.and heqRegs
  | inc k nxt =>
    have hpc2 : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A nxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hk : Definable2 A (fun u₁ u₂ => r1 k u₂ = succA A (r1 k u₁)) :=
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 k))
        (DefinableFun2.comp_left (DefinableFun1.succ.comp (hr1 k)))
    have hother : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) :=
      definable2_forall_mem (List.finRange R) (fun i _ =>
        (Definable2.const (i ≠ k)).imp
          (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
    exact hpc2.and (hk.and hother)
  | decNZ k zNxt nzNxt =>
    have hz : Definable2 A (fun u₁ _ => r1 k u₁ = zeroA A) :=
      Definable2.of_left (Definable1.eq_const_right (hr1 k))
    have hpcZ : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A zNxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hsucc : Definable2 A (fun u₁ u₂ => r1 k u₁ = succA A (r1 k u₂)) :=
      Definable2.eq_fun2 (DefinableFun2.comp_left (hr1 k))
        (DefinableFun2.comp_right (DefinableFun1.succ.comp (hr1 k)))
    have hpcNZ : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A nzNxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hother : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) :=
      definable2_forall_mem (List.finRange R) (fun i _ =>
        (Definable2.const (i ≠ k)).imp
          (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
    exact (hz.and (hpcZ.and heqRegs)).or (hsucc.and (hpcNZ.and hother))

private theorem pa_definableFun1_cPairA_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

omit hPA in
def ArithRMReachesExistsCode (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (u₁ u₂ : A) : Prop :=
  ∃ (s₁ s₂ : ArithRMState A R P) (len a b : A),
    u₁ = encodeRMStateA A s₁ ∧ u₂ = encodeRMStateA A s₂ ∧ ArithRMReaches A prog len a b s₁ s₂

theorem pa_definable2_arithRMReachesExists {R P : ℕ} (prog : RMProg R P) :
    Definable2 A (ArithRMReachesExistsCode A prog) := by
  let fk : A → A := fun w => cFstA A (cSndA A w)
  let fa : A → A := fun w => cFstA A (cSndA A (cSndA A w))
  let fb : A → A := fun w => cSndA A (cSndA A (cSndA A w))
  let fu1 : A → A := fun w => cFstA A (cFstA A w)
  let fu2 : A → A := fun w => cSndA A (cFstA A w)
  have hfk : DefinableFun1 A fk := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfa : DefinableFun1 A fa :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hfb : DefinableFun1 A fb :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hfu1 : DefinableFun1 A fu1 := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cFst hPA)
  have hfu2 : DefinableFun1 A fu2 := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cFst hPA)
  let betaF : A → A → A := fun w i => betaA A (fa w) (fb w) i
  have hbeta_eq : betaF = fun w i =>
    modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A i) (fb w))) := by
    funext w i
    simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  have hbetaF : DefinableFun2 A betaF := by
    rw [hbeta_eq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.comp_right DefinableFun1.succ)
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
  let StepBody : A → A → Prop := fun w i =>
    ltA A i (fk w) → ArithRMStepCode A prog (betaF w i) (betaF w (succA A i))
  have hStepBody : Definable2 A StepBody :=
    (Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)).imp
      (Definable2.app2 (pa_definable2_arithRMStepCode hPA prog) hbetaF hbetaS)
  have hAllSteps : Definable1 A (fun w => ∀ i : A, StepBody w i) :=
    Definable1.all hStepBody
  have hB0 : Definable1 A (fun w => betaF w (zeroA A) = fu1 w) :=
    Definable1.eq_funs (DefinableFun1.app2 hbetaF DefinableFun1.id (DefinableFun1.const (zeroA A)))
      hfu1
  have hBk : Definable1 A (fun w => betaF w (fk w) = fu2 w) :=
    Definable1.eq_funs (DefinableFun1.app2 hbetaF DefinableFun1.id hfk) hfu2
  let Body : A → A → Prop := fun u p =>
    betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) (zeroA A) = cFstA A u ∧
    (∀ i : A, ltA A i (cFstA A p) →
      ArithRMStepCode A prog
        (betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) i)
        (betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) (succA A i))) ∧
    betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) (cFstA A p) = cSndA A u
  have hBody_def : Definable1 A (fun w => Body (cFstA A w) (cSndA A w)) :=
    Definable1.equiv (fun w => by simp only [Body, betaF, fk, fa, fb, fu1, fu2]; rfl)
      (hB0.and (hAllSteps.and hBk))
  have hex_body : Definable1 A (fun u => ∃ p : A, Body u p) :=
    pa_definable1_ex hPA hBody_def
  have hs1 := pa_definable1_exists_encodeRMState (R := R) (P := P) hPA
  have hs2 := pa_definable1_exists_encodeRMState (R := R) (P := P) hPA
  refine Definable2.of_pair hPA (Definable1.equiv (fun u => ?_)
    ((Definable1.comp_fun hs1 (pa_definableFun1_cFst hPA)).and
      ((Definable1.comp_fun hs2 (pa_definableFun1_cSnd hPA)).and hex_body)))
  simp only [ArithRMReachesExistsCode]
  constructor
  · rintro ⟨s₁, s₂, len, a, b, hu1, hu2, h0, hsteps, hk⟩
    refine ⟨⟨s₁, hu1⟩, ⟨s₂, hu2⟩, cPairA A len (cPairA A a b), ?_⟩
    simp only [Body, cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨h0.trans hu1.symm, hsteps, hk.trans hu2.symm⟩
  · rintro ⟨⟨s₁, hu1⟩, ⟨s₂, hu2⟩, p, h0, hsteps, hk⟩
    exact ⟨s₁, s₂, cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p),
      hu1, hu2, h0.trans hu1, hsteps, hk.trans hu2⟩

end RMReachesDefinability

section DAGTreeArithSim

inductive DAGExit : Type where
  | norm
  | brk (depth : ℕ)
  | cont (depth : ℕ)
  | contBrk (depth : ℕ)
  | halt
  deriving DecidableEq, Repr

def dagSubTree {R : ℕ} (t : DAGTree R) : List Bool → Option (DAGTree R)
  | [] => some t
  | false :: p => match t with | .node _ l _ => dagSubTree l p | .leaf _ => none
  | true :: p => match t with | .node _ _ r => dagSubTree r p | .leaf _ => none

def dagExitTarget {R : ℕ} (root : DAGTree R) (pref : List Bool) : DAGExit → Option (Fin root.size)
  | .halt => none
  | .norm => (root.afterPath pref).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .brk d => (DAGTree.cutPath pref false d).bind fun sc =>
      (root.afterPath sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .cont d => (DAGTree.cutPath pref true d).bind fun sc =>
      (root.locate sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .contBrk d => (DAGTree.cutPath pref true d).bind fun sc =>
      (root.afterPath sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none

private theorem dagTree_size_pos {R : ℕ} (t : DAGTree R) (hw : t.wellFormed = true) :
    0 < t.size := by
  induction t with
  | leaf _ => simp [DAGTree.size]
  | node n l r ihl _ =>
    simp only [DAGTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
    have hl := ihl hw.1.2
    simp only [DAGTree.size]
    omega

private theorem dagSubTree_append_node {R : ℕ} (root l r : DAGTree R) (n : ℕ) (pref : List Bool)
    (h : dagSubTree root pref = some (.node n l r)) :
    dagSubTree root (pref ++ [false]) = some l ∧ dagSubTree root (pref ++ [true]) = some r := by
  induction pref generalizing root with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at h
    subst h
    simp [dagSubTree]
  | cons b p ih =>
    cases root with
    | leaf _ => cases b <;> simp [dagSubTree] at h
    | node m rl rr =>
      cases b
      · simp only [dagSubTree, List.cons_append] at h ⊢
        exact ih rl h
      · simp only [dagSubTree, List.cons_append] at h ⊢
        exact ih rr h

private theorem dagLocate_subTree_node {R : ℕ} (root l r : DAGTree R) (n : ℕ) (pref : List Bool)
    (b k : ℕ) (hsub : dagSubTree root pref = some (.node n l r))
    (hloc : root.locate pref b = some k) :
    root.locate (pref ++ [false]) b = some k ∧
    root.locate (pref ++ [true]) b = some (k + l.size) := by
  induction pref generalizing root b with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub
    subst hsub
    simp only [DAGTree.locate, Option.some.injEq] at hloc
    subst hloc
    simp [DAGTree.locate]
  | cons c p ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node m rl rr =>
      cases c
      · simp only [dagSubTree] at hsub
        simp only [DAGTree.locate, List.cons_append] at hloc ⊢
        exact ih rl b hsub hloc
      · simp only [dagSubTree] at hsub
        simp only [DAGTree.locate, List.cons_append] at hloc ⊢
        exact ih rr (b + rl.size) hsub hloc

private theorem dagLocate_lt_size {R : ℕ} (root : DAGTree R) (hw : root.wellFormed = true)
    (path : List Bool) (b k : ℕ) (hloc : root.locate path b = some k) :
    b ≤ k ∧ k < b + root.size := by
  induction path generalizing root b with
  | nil =>
    simp only [DAGTree.locate, Option.some.injEq] at hloc
    subst hloc
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (dagTree_size_pos root hw)⟩
  | cons c p ih =>
    cases root with
    | leaf op =>
      simp only [DAGTree.locate] at hloc
      split at hloc
      · simp only [Option.some.injEq] at hloc
        subst hloc
        simp [DAGTree.size]
      · cases hloc
    | node n l r =>
      simp only [DAGTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
      cases c
      · simp only [DAGTree.locate] at hloc
        rcases ih l hw.1.2 b hloc with ⟨h1, h2⟩
        simp only [DAGTree.size]
        omega
      · simp only [DAGTree.locate] at hloc
        rcases ih r hw.2 (b + l.size) hloc with ⟨h1, h2⟩
        simp only [DAGTree.size]
        omega

private theorem dagNthSiteAux_of_subTree_leaf {R : ℕ} (root : DAGTree R) (hw : root.wellFormed =
    true)
    (op : DAGPrim R) (b i : ℕ) (revPre pref : List Bool)
    (hsub : dagSubTree root pref = some (.leaf op))
    (hloc : root.locate pref b = some i) :
    root.nthSiteAux (i - b) revPre = some (revPre.reverse ++ pref, op) := by
  induction pref generalizing root b revPre with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub
    subst hsub
    simp only [DAGTree.locate, Option.some.injEq] at hloc
    subst hloc
    simp [DAGTree.nthSiteAux]
  | cons c p ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node n l r =>
      simp only [DAGTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
      cases c
      · simp only [dagSubTree] at hsub
        simp only [DAGTree.locate] at hloc
        rcases dagLocate_lt_size l hw.1.2 p b i hloc with ⟨hle, hlt⟩
        have hlt' : i - b < l.size := by omega
        simp only [DAGTree.nthSiteAux, hlt', ↓reduceIte]
        have hrec := ih l hw.1.2 b (false :: revPre) hsub hloc
        simpa [List.reverse_cons, List.append_assoc] using hrec
      · simp only [dagSubTree] at hsub
        simp only [DAGTree.locate] at hloc
        rcases dagLocate_lt_size r hw.2 p (b + l.size) i hloc with ⟨hle, hlt⟩
        have hnlt : ¬ (i - b < l.size) := by omega
        simp only [DAGTree.nthSiteAux, hnlt, ↓reduceIte]
        have hsub_eq : i - b - l.size = i - (b + l.size) := by omega
        rw [hsub_eq]
        have hrec := ih r hw.2 (b + l.size) (true :: revPre) hsub hloc
        simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem dagLocate_append_false_eq {R : ℕ} (t : DAGTree R) (p : List Bool) (b : ℕ) :
    t.locate (p ++ [false]) b = t.locate p b := by
  induction t generalizing p b with
  | leaf op =>
    cases p <;> simp [DAGTree.locate]
  | node n l r ihl ihr =>
    cases p with
    | nil => simp [DAGTree.locate]
    | cons c p' =>
      cases c <;> simp [DAGTree.locate, ihl, ihr]

private theorem dagAfterPath_append_true {R : ℕ} (t : DAGTree R) (pref : List Bool) :
    t.afterPath (pref ++ [true]) = t.afterPath pref := by
  simp only [DAGTree.afterPath, DAGTree.succPath, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, DAGTree.succPathRev]
  cases h : DAGTree.succPathRev pref.reverse with
  | none => simp
  | some q =>
    simp only [Option.map_some, Option.bind_some, List.reverse_cons]
    exact dagLocate_append_false_eq t q.reverse 0

private theorem dagAfterPath_append_false {R : ℕ} (t : DAGTree R) (pref : List Bool) :
    t.afterPath (pref ++ [false]) = t.locate (pref ++ [true]) 0 := by
  simp [DAGTree.afterPath, DAGTree.succPath, DAGTree.succPathRev]

private theorem dagCutPath_append_false_one (pref : List Bool) :
    DAGTree.cutPath (pref ++ [false]) false 1 = some pref := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_false_succ (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [false]) false (d + 2) = DAGTree.cutPath pref false (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_false_true (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [false]) true (d + 1) = DAGTree.cutPath pref true (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_true_one (pref : List Bool) :
    DAGTree.cutPath (pref ++ [true]) true 1 = some pref := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_true_succ (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [true]) true (d + 2) = DAGTree.cutPath pref true (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_true_false (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [true]) false (d + 1) = DAGTree.cutPath pref false (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagExitTarget_norm_append_false {R : ℕ} {root l r : DAGTree R} {n : ℕ}
    (hw : root.wellFormed = true) (pref : List Bool)
    (hsub : dagSubTree root pref = some (.node n l r))
    (entryPC : Fin root.size) (hloc : root.locate pref 0 = some entryPC.val) :
    ∃ rPC : Fin root.size,
      root.locate (pref ++ [true]) 0 = some rPC.val ∧
      rPC.val = entryPC.val + l.size ∧
      dagExitTarget root (pref ++ [false]) .norm = some rPC := by
  have hlt_locs := dagLocate_subTree_node root l r n pref 0 entryPC.val hsub hloc
  rcases dagLocate_lt_size root hw (pref ++ [true]) 0 _ hlt_locs.2 with ⟨_, hlt⟩
  have hlt' : entryPC.val + l.size < root.size := by omega
  refine ⟨⟨entryPC.val + l.size, hlt'⟩, hlt_locs.2, rfl, ?_⟩
  simp [dagExitTarget, dagAfterPath_append_false, hlt_locs.2, hlt']

private theorem dagExitTarget_cont_one_append_true {R : ℕ} (root : DAGTree R) (pref : List Bool)
    (entryPC : Fin root.size) (hloc : root.locate pref 0 = some entryPC.val) :
    dagExitTarget root (pref ++ [true]) (.cont 1) = some entryPC := by
  simp only [dagExitTarget, dagCutPath_append_true_one, Option.bind_some, hloc,
    entryPC.isLt, ↓reduceDIte]

private def dagReqCounts {R : ℕ} : DAGTree R → ℕ × ℕ
  | .leaf op =>
    match op with
    | .inc _ => (1, 0)
    | .dec _ => (2, 0)
    | .clrDec _ => (1, 0)
    | .decCont1 _ => (1, 2)
    | .jmpSib => (1, 0)
    | .jmpLR => (0, 0)
    | .jmpRZ => (1, 2)
    | .breakTo d => (d + 1, 0)
    | .continueTo d => (0, d)
    | .incContinue _ d => (0, d)
    | .incBreak _ d => (d + 1, 0)
    | .halt => (0, 0)
  | .node _ l r =>
    let (lb, lc) := dagReqCounts l
    let (rb, rc) := dagReqCounts r
    (max (lb - 1) rb, max lc (rc - 1))

private theorem recordTree_reqCounts : dagReqCounts recordTree = (0, 0) := by
  decide +kernel

private theorem dagReqCounts_le_of_subTree {R : ℕ} (root u : DAGTree R) (pref : List Bool)
    (b₀ c₀ : ℕ) (hsub : dagSubTree root pref = some u)
    (hb : (dagReqCounts root).1 ≤ b₀) (hc : (dagReqCounts root).2 ≤ c₀) :
    (dagReqCounts u).1 ≤ b₀ + pref.count false ∧ (dagReqCounts u).2 ≤ c₀ + pref.count true := by
  induction pref generalizing root b₀ c₀ with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub
    subst hsub
    exact ⟨hb, hc⟩
  | cons x p ih =>
    cases root with
    | leaf _ => cases x <;> simp [dagSubTree] at hsub
    | node _ l r =>
      simp only [dagReqCounts] at hb hc
      cases x
      · simp only [dagSubTree] at hsub
        have hl := ih l (b₀ + 1) c₀ hsub (by omega) (by omega)
        simpa [List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hl
      · simp only [dagSubTree] at hsub
        have hr := ih r b₀ (c₀ + 1) hsub (by omega) (by omega)
        simpa [List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

private theorem dagSubTree_append_exists {R : ℕ} (root u : DAGTree R) (p : List Bool) (x : Bool)
    (hsub : dagSubTree root (p ++ [x]) = some u) :
    ∃ n l r, dagSubTree root p = some (.node n l r) := by
  induction p generalizing root with
  | nil =>
    cases root with
    | leaf _ => cases x <;> simp [dagSubTree] at hsub
    | node n l r => exact ⟨n, l, r, rfl⟩
  | cons c p' ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node n l r =>
      cases c <;> simp only [List.cons_append, dagSubTree] at hsub ⊢
      · exact ih l hsub
      · exact ih r hsub

private theorem dagLocate_of_subTree {R : ℕ} (root u : DAGTree R) (p : List Bool) (b : ℕ)
    (hsub : dagSubTree root p = some u) : ∃ k, root.locate p b = some k := by
  induction p generalizing root b with
  | nil => exact ⟨b, by simp [DAGTree.locate]⟩
  | cons c p' ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node _ l r =>
      cases c <;> simp only [dagSubTree, DAGTree.locate] at hsub ⊢
      · exact ih l b hsub
      · exact ih r _ hsub

private theorem dagAfterPath_some_of_count_false {R : ℕ} (root u : DAGTree R)
    (hw : root.wellFormed = true) (p : List Bool)
    (hsub : dagSubTree root p = some u) (hcnt : 1 ≤ p.count false) :
    ∃ k, k < root.size ∧ root.afterPath p = some k := by
  induction p using List.reverseRecOn generalizing u with
  | nil => simp at hcnt
  | append_singleton pref x ih =>
    rcases dagSubTree_append_exists root u pref x hsub with ⟨n, l, r, hnode⟩
    cases x
    · have hrt := (dagSubTree_append_node root l r n pref hnode).2
      rcases dagLocate_of_subTree root r (pref ++ [true]) 0 hrt with ⟨k, hloc⟩
      have hlt := (dagLocate_lt_size root hw (pref ++ [true]) 0 k hloc).2
      simp only [Nat.zero_add] at hlt
      exact ⟨k, hlt, by simpa [dagAfterPath_append_false] using hloc⟩
    · have hcnt' : 1 ≤ pref.count false := by
        simpa [List.count_append] using hcnt
      rcases ih (.node n l r) hnode hcnt' with ⟨k, hlt, ha⟩
      exact ⟨k, hlt, by simpa [dagAfterPath_append_true] using ha⟩

private theorem dagCutPath_false_one_some {R : ℕ} (root u : DAGTree R) (p : List Bool)
    (hsub : dagSubTree root p = some u) (hcnt : 1 ≤ p.count false) :
    ∃ sc usc, DAGTree.cutPath p false 1 = some sc ∧ dagSubTree root sc = some usc ∧
      sc.count false = p.count false - 1 := by
  induction p using List.reverseRecOn generalizing u with
  | nil => simp at hcnt
  | append_singleton pref x ih =>
    rcases dagSubTree_append_exists root u pref x hsub with ⟨n, l, r, hnode⟩
    cases x
    · refine ⟨pref, .node n l r, dagCutPath_append_false_one pref, hnode, ?_⟩
      simp [List.count_append]
    · have hcnt' : 1 ≤ pref.count false := by
        simpa [List.count_append] using hcnt
      rcases ih (.node n l r) hnode hcnt' with ⟨sc, usc, hcut, hsc_sub, hsc_cnt⟩
      refine ⟨sc, usc, ?_, hsc_sub, ?_⟩
      · simpa [DAGTree.cutPath, DAGTree.cutPathRev] using hcut
      · simpa [List.count_append] using hsc_cnt

private theorem dagCutPath_append_true_false_one (pref : List Bool) :
    DAGTree.cutPath (pref ++ [true]) false 1 = DAGTree.cutPath pref false 1 := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem recordLogicalProg_cast (pc : Fin recordTree.size) :
    recordLogicalProg (pc.cast recordTree_size) = recordTree.toRMProg id pc := by
  dsimp only [recordLogicalProg]
  have h : (pc.cast recordTree_size).cast recordTree_size.symm = pc := by
    ext; rfl
  rw [h]

section SubExecA

variable {A : Type} [L_arith.Structure A]

def SubExecA (A : Type) [L_arith.Structure A] (u : DAGTree recordNumRegs)
    (regs₀ : Fin recordNumRegs → A) (ex : DAGExit) (regs₁ : Fin recordNumRegs → A) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin recordTree.size),
    dagSubTree recordTree pref = some u →
    recordTree.locate pref 0 = some k₀.val →
    match ex with
    | .halt => ArithRMHalts A (recordTree.toRMProg id) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin recordTree.size,
        dagExitTarget recordTree pref ex = some tgt →
        ∃ len a b : A,
          ArithRMReaches A (recordTree.toRMProg id) len a b ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

variable (hPA : A ⊨ PA)
include hPA

theorem subExecA_inc (r : Fin recordNumRegs) (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf (.inc r)) regs .norm (updateRegA regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .inc r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.inc r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hprog : recordTree.toRMProg id k₀ = .inc r ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hk, hklt]
    have hstep : ArithRMStep A (recordTree.toRMProg id)
        ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, updateRegA regs r (succA A (regs r))⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]; rfl
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_decZero (r : Fin recordNumRegs) {regs : Fin recordNumRegs → A}
    (hz : regs r = zeroA A) :
    SubExecA A (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .dec r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.dec r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hreq := (dagReqCounts_le_of_subTree recordTree (.leaf (.dec r)) pref 0 0 hsub
      (by rw [recordTree_reqCounts])
      (by rw [recordTree_reqCounts])).1
    simp only [dagReqCounts, Nat.zero_add] at hreq
    rcases dagAfterPath_some_of_count_false recordTree (.leaf (.dec r)) recordTree_wellFormed pref
      hsub (by omega) with ⟨nz, hnzlt, hnz⟩
    have hprog : recordTree.toRMProg id k₀ = .decNZ r ⟨k, hklt⟩ ⟨nz, hnzlt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hnz, hklt, hnzlt]
    have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, regs⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hz, rfl⟩
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_decSucc {r : Fin recordNumRegs} {regs : Fin recordNumRegs → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA A (.leaf (.dec r)) regs .norm (updateRegA regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .dec r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.dec r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hreq := (dagReqCounts_le_of_subTree recordTree (.leaf (.dec r)) pref 0 0 hsub
      (by rw [recordTree_reqCounts])
      (by rw [recordTree_reqCounts])).1
    simp only [dagReqCounts, Nat.zero_add] at hreq
    rcases dagCutPath_false_one_some recordTree (.leaf (.dec r)) pref hsub (by omega) with
      ⟨sc, usc, hsc, hsc_sub, hsc_cnt⟩
    rcases dagAfterPath_some_of_count_false recordTree usc recordTree_wellFormed sc hsc_sub
      (by omega) with ⟨z, hzlt, hz⟩
    have hprog : recordTree.toRMProg id k₀ = .decNZ r ⟨z, hzlt⟩ ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hz, hk, hzlt, hklt]
    have hstep : ArithRMStep A (recordTree.toRMProg id)
        ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, updateRegA regs r v⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v, hsucc, rfl⟩
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_clrDec (r : Fin recordNumRegs) (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf (.clrDec r)) regs .norm (updateRegA regs r (zeroA A)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .clrDec r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.clrDec r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    let tgtFin : Fin recordTree.size := ⟨k, hklt⟩
    have hprog : recordTree.toRMProg id k₀ = .decNZ r tgtFin k₀ := by
      simp [tgtFin, DAGTree.toRMProg, hsite, DAGTree.resolveSite, hk, hklt, hloc, k₀.isLt]
    let packUpdZero : A → A := fun rc =>
      packFinA A (updateRegA (unpackFinA A recordNumRegs rc) r (zeroA A))
    have hpackUpdZero_def : DefinableFun1 A packUpdZero := by
      have hfin9 : ∀ (i : Fin recordNumRegs),
          DefinableFun1 A (fun rc => if i = r then zeroA A else unpackFinA A recordNumRegs rc i) :=
            by
        intro i
        by_cases hir : i = r
        · simpa [hir] using DefinableFun1.const (zeroA A)
        · simpa [hir] using pa_definableFun1_unpackFinA hPA i
      have heq_list : ∀ rc : A, packUpdZero rc =
          cPairA A (if (0 : Fin recordNumRegs) =
            r then zeroA A else unpackFinA A recordNumRegs rc 0)
            (cPairA A (if (1 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 1)
            (cPairA A (if (2 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 2)
            (cPairA A (if (3 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 3)
            (cPairA A (if (4 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 4)
            (cPairA A (if (5 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 5)
            (cPairA A (if (6 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 6)
            (cPairA A (if (7 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 7)
            (cPairA A (if (8 : Fin recordNumRegs) =
              r then zeroA A else unpackFinA A recordNumRegs rc 8)
              (zeroA A))))))))) := by
        intro rc
        simp [packUpdZero, packFinA, updateRegA]
      rw [funext heq_list]
      exact pa_definableFun1_cPairA_f hPA (hfin9 0)
        (pa_definableFun1_cPairA_f hPA (hfin9 1)
        (pa_definableFun1_cPairA_f hPA (hfin9 2)
        (pa_definableFun1_cPairA_f hPA (hfin9 3)
        (pa_definableFun1_cPairA_f hPA (hfin9 4)
        (pa_definableFun1_cPairA_f hPA (hfin9 5)
        (pa_definableFun1_cPairA_f hPA (hfin9 6)
        (pa_definableFun1_cPairA_f hPA (hfin9 7)
        (pa_definableFun1_cPairA_f hPA (hfin9 8) (DefinableFun1.const (zeroA A))))))))))
    have hP : Definable1 A (fun v => ∀ rc : A,
        iterSndA A recordNumRegs rc = zeroA A →
        unpackFinA A recordNumRegs rc r = v →
        ArithRMReachesExistsCode A (recordTree.toRMProg id)
          (cPairA A (ofNatA A k₀.val) rc)
          (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc))) := by
      let fv : A → A := cFstA A
      let frc : A → A := cSndA A
      have hfv : DefinableFun1 A fv := pa_definableFun1_cFst hPA
      have hfrc : DefinableFun1 A frc := pa_definableFun1_cSnd hPA
      have hiter := Definable1.eq_const_right (c := zeroA A)
        ((pa_definableFun1_iterSndA hPA recordNumRegs).comp hfrc)
      have hunp := Definable1.eq_funs ((pa_definableFun1_unpackFinA hPA r).comp hfrc) hfv
      have hs1 : DefinableFun1 A (fun x => cPairA A (ofNatA A k₀.val) (frc x)) :=
        pa_definableFun1_cPairA_f hPA (DefinableFun1.const _) hfrc
      have hs2 : DefinableFun1 A (fun x => cPairA A (ofNatA A tgtFin.val) (packUpdZero (frc x))) :=
        pa_definableFun1_cPairA_f hPA (DefinableFun1.const _) (hpackUpdZero_def.comp hfrc)
      have hreach :=
        Definable1.comp2 (pa_definable2_arithRMReachesExists hPA (recordTree.toRMProg id)) hs1 hs2
      exact Definable1.equiv (fun _ => Iff.rfl) (Definable1.all (Definable2.of_pair hPA
        (hiter.imp (hunp.imp hreach))))
    have hloop : ∀ (v rc : A), iterSndA A recordNumRegs rc = zeroA A →
        unpackFinA A recordNumRegs rc r = v →
        ArithRMReachesExistsCode A (recordTree.toRMProg id)
          (cPairA A (ofNatA A k₀.val) rc)
          (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc)) := by
      refine pa_induction hPA hP ?_ ?_
      · intro rc hrc hrv
        have hpack : rc = packFinA A (unpackFinA A recordNumRegs rc) :=
          (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
        let rs := unpackFinA A recordNumRegs rc
        have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
          unfold encodeRMStateA; rw [← hpack]
        have hrs_upd : updateRegA rs r (zeroA A) = rs := by
          funext i
          dsimp only [updateRegA]
          split
          · subst_vars; exact hrv.symm
          · rfl
        have hs1_eq : cPairA A (ofNatA A tgtFin.val) (packUpdZero rc) =
            encodeRMStateA A ⟨tgtFin, rs⟩ := by
          simp only [packUpdZero, encodeRMStateA, rs, hrs_upd]
        have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, rs⟩ ⟨tgtFin, rs⟩ := by
          dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hrv, rfl⟩
        rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
        exact ⟨⟨k₀, rs⟩, ⟨tgtFin, rs⟩, ofNatA A 1, a, b, hs0_eq, hs1_eq, hreach⟩
      · intro v' ih rc hrc hrv
        have hpack : rc = packFinA A (unpackFinA A recordNumRegs rc) :=
          (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
        let rs := unpackFinA A recordNumRegs rc
        let rs' := updateRegA rs r v'
        let rc' := packFinA A rs'
        have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
          unfold encodeRMStateA; rw [← hpack]
        have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, rs⟩ ⟨k₀, rs'⟩ := by
          dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v', hrv, rfl⟩
        rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a1, b1, hreach1⟩
        have hrc' : iterSndA A recordNumRegs rc' = zeroA A := pa_iterSndA_packFinA hPA rs'
        have hrv' : unpackFinA A recordNumRegs rc' r = v' := by
          simp [rc', pa_unpackFin_packFin hPA, rs', updateRegA]
        rcases ih rc' hrc' hrv' with ⟨s₁', s₂', len2, a2, b2, hs1', hs2', hreach2⟩
        have hs1'_eq : s₁' = ⟨k₀, rs'⟩ :=
          pa_encodeRMState_inj hPA (hs1'.symm.trans rfl)
        subst hs1'_eq
        have hupd_eq : updateRegA (unpackFinA A recordNumRegs rc') r (zeroA A) =
            updateRegA rs r (zeroA A) := by
          funext i
          simp only [rc', pa_unpackFin_packFin hPA, rs', updateRegA]
          split <;> rfl
        have hs2'_eq : s₂' = ⟨tgtFin, updateRegA rs r (zeroA A)⟩ := by
          apply pa_encodeRMState_inj hPA
          rw [← hs2', ← hupd_eq]
          rfl
        subst hs2'_eq
        rcases arithRMReaches_trans hPA (recordTree.toRMProg id) hreach1 hreach2 with ⟨a, b, hreach⟩
        exact ⟨⟨k₀, rs⟩, ⟨tgtFin, updateRegA rs r (zeroA A)⟩,
          addA A (ofNatA A 1) len2, a, b, hs0_eq, rfl, hreach⟩
    have hmain := hloop (regs r) (packFinA A regs)
      (pa_iterSndA_packFinA hPA regs) (by rw [pa_unpackFin_packFin hPA])
    rcases hmain with ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
    have hs1_eq : s₁ = ⟨k₀, regs⟩ := pa_encodeRMState_inj hPA (h1.symm.trans rfl)
    have hs2_eq : s₂ = ⟨tgtFin, updateRegA regs r (zeroA A)⟩ := by
      apply pa_encodeRMState_inj hPA
      rw [← h2]
      simp [packUpdZero, pa_unpackFin_packFin hPA, encodeRMStateA]
    subst hs1_eq; subst hs2_eq
    exact ⟨len, a, b, hreach⟩
  · cases hfin

theorem subExecA_breakTo (d : ℕ) (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .breakTo d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.breakTo d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hprog : recordTree.toRMProg id k₀ = .jmp ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, regs⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_continueTo (d : ℕ) (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .continueTo d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.continueTo d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hprog : recordTree.toRMProg id k₀ = .jmp ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, regs⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_incContinue (r : Fin recordNumRegs) (d : ℕ) (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf (.incContinue r d)) regs (.cont d)
      (updateRegA regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .incContinue r d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.incContinue r d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hprog : recordTree.toRMProg id k₀ = .inc r ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    have hstep : ArithRMStep A (recordTree.toRMProg id)
        ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, updateRegA regs r (succA A (regs r))⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]; rfl
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_incBreak (r : Fin recordNumRegs) (d : ℕ) (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf (.incBreak r d)) regs (.brk d)
      (updateRegA regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .incBreak r d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.incBreak r d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin
    subst hfin
    have hprog : recordTree.toRMProg id k₀ = .inc r ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    have hstep : ArithRMStep A (recordTree.toRMProg id)
        ⟨k₀, regs⟩ ⟨⟨k, hklt⟩, updateRegA regs r (succA A (regs r))⟩ := by
      dsimp only [ArithRMStep]; rw [hprog]; rfl
    rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
    exact ⟨ofNatA A 1, a, b, hreach⟩
  · cases hfin

theorem subExecA_halt (regs : Fin recordNumRegs → A) :
    SubExecA A (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hsite : recordTree.nthSite k₀.val = some (pref, .halt) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed .halt 0 k₀.val
        [] pref hsub hloc
  have hprog : recordTree.toRMProg id k₀ = .halt := by
    simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite]
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
      (encodeRMStateA A ⟨k₀, regs⟩) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, ⟨k₀, regs⟩,
    ⟨h0, fun i hi => absurd hi (pa_not_lt_zero hPA i), h0⟩, hprog⟩

omit hPA in
theorem subExecA_nodeLeftHalt {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ .halt regs₁) :
    SubExecA A (.node n l r) regs₀ .halt regs₁ := by
  intro pref k₀ hsub hloc
  exact hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1

omit hPA in
theorem subExecA_nodeLeftBrk1 {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ (.brk 1) regs₁) :
    SubExecA A (.node n l r) regs₀ .norm regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
    tgt
  simpa [dagExitTarget, dagCutPath_append_false_one] using htgt

omit hPA in
theorem subExecA_nodeLeftBrkSucc {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ (.brk (d + 2)) regs₁) :
    SubExecA A (.node n l r) regs₀ (.brk (d + 1)) regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
    tgt
  simpa [dagExitTarget, dagCutPath_append_false_succ] using htgt

omit hPA in
theorem subExecA_nodeLeftCont {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → A} (hd : 0 < d)
    (hl : SubExecA A l regs₀ (.cont d) regs₁) :
    SubExecA A (.node n l r) regs₀ (.cont d) regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
    tgt
  cases d with
  | zero => omega
  | succ d' => simpa [dagExitTarget, dagCutPath_append_false_true] using htgt

theorem subExecA_nodeSeqHalt {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ .halt regs₂) :
    SubExecA A (.node n l r) regs₀ .halt regs₂ := by
  intro pref k₀ hsub hloc
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc with
    ⟨len2, a2, b2, sk, h2, hhalt⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A len1 len2, a, b, sk, h, hhalt⟩

theorem subExecA_nodeSeqNorm {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ .norm regs₂) :
    SubExecA A (.node n l r) regs₀ .norm regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  have htgtR : dagExitTarget recordTree (pref ++ [true]) .norm = some tgt := by
    simpa [dagExitTarget, dagAfterPath_append_true] using htgt
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR with
    ⟨len2, a2, b2, h2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A len1 len2, a, b, h⟩

theorem subExecA_nodeSeqBrk {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → A} (hd : 0 < d)
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ (.brk d) regs₂) :
    SubExecA A (.node n l r) regs₀ (.brk d) regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.brk d) = some tgt := by
    cases d with
    | zero => omega
    | succ d' => simpa [dagExitTarget, dagCutPath_append_true_false] using htgt
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR with
    ⟨len2, a2, b2, h2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A len1 len2, a, b, h⟩

theorem subExecA_nodeSeqContEsc {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ (.cont (d + 2)) regs₂) :
    SubExecA A (.node n l r) regs₀ (.cont (d + 1)) regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.cont (d + 2)) = some tgt := by
    simpa [dagExitTarget, dagCutPath_append_true_succ] using htgt
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR with
    ⟨len2, a2, b2, h2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A len1 len2, a, b, h⟩

theorem subExecA_nodeSeqContLoop {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ regs₃ : Fin recordNumRegs → A} {ex : DAGExit}
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ (.cont 1) regs₂)
    (ih : SubExecA A (.node n l r) regs₂ ex regs₃) :
    SubExecA A (.node n l r) regs₀ ex regs₃ := by
  intro pref k₀ hsub hloc
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc
      k₀ (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc) with
    ⟨len2, a2, b2, h2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a12, b12, h12⟩
  cases ex with
  | halt =>
    rcases ih pref k₀ hsub hloc with ⟨len3, a3, b3, sk, h3, hhalt⟩
    rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h12 h3 with ⟨a, b, h⟩
    exact ⟨addA A (addA A len1 len2) len3, a, b, sk, h, hhalt⟩
  | norm =>
    intro tgt htgt
    rcases ih pref k₀ hsub hloc tgt htgt with ⟨len3, a3, b3, h3⟩
    rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h12 h3 with ⟨a, b, h⟩
    exact ⟨addA A (addA A len1 len2) len3, a, b, h⟩
  | brk d =>
    intro tgt htgt
    rcases ih pref k₀ hsub hloc tgt htgt with ⟨len3, a3, b3, h3⟩
    rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h12 h3 with ⟨a, b, h⟩
    exact ⟨addA A (addA A len1 len2) len3, a, b, h⟩
  | cont d =>
    intro tgt htgt
    rcases ih pref k₀ hsub hloc tgt htgt with ⟨len3, a3, b3, h3⟩
    rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h12 h3 with ⟨a, b, h⟩
    exact ⟨addA A (addA A len1 len2) len3, a, b, h⟩
  | contBrk d =>
    intro tgt htgt
    rcases ih pref k₀ hsub hloc tgt htgt with ⟨len3, a3, b3, h3⟩
    rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h12 h3 with ⟨a, b, h⟩
    exact ⟨addA A (addA A len1 len2) len3, a, b, h⟩

omit hPA in
private def checkDecCont1Aux {R : ℕ} (root : DAGTree R) (revPre : List Bool) : DAGTree R → Bool
  | .leaf (.decCont1 r) => (root.resolveSite id (revPre.reverse, .decCont1 r)).isSome
  | .leaf _ => true
  | .node _ l r =>
    checkDecCont1Aux root (false :: revPre) l && checkDecCont1Aux root (true :: revPre) r

omit hPA in
private theorem recordTree_decCont1_resolved :
    checkDecCont1Aux recordTree [] recordTree = true := by
  decide +kernel

omit hPA in
private theorem checkDecCont1Aux_sound {R : ℕ} (root t : DAGTree R) (revPre pref : List Bool)
    (r : Fin R) (hchk : checkDecCont1Aux root revPre t = true)
    (hsub : dagSubTree t pref = some (.leaf (.decCont1 r))) :
    (root.resolveSite id (revPre.reverse ++ pref, .decCont1 r)).isSome = true := by
  induction pref generalizing t revPre with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub; subst hsub
    simpa [checkDecCont1Aux] using hchk
  | cons b p ih =>
    cases t with
    | leaf _ => cases b <;> simp [dagSubTree] at hsub
    | node _ l r =>
      simp only [checkDecCont1Aux, Bool.and_eq_true] at hchk
      cases b
      · simpa [List.reverse_cons, List.append_assoc] using ih l (false :: revPre) hchk.1 hsub
      · simpa [List.reverse_cons, List.append_assoc] using ih r (true :: revPre) hchk.2 hsub

theorem subExecA_decCont1_zero (r : Fin recordNumRegs) {regs : Fin recordNumRegs → A}
    (hz : regs r = zeroA A) :
    SubExecA A (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .decCont1 r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.decCont1 r) 0 k₀.val
        [] pref hsub hloc
  have hall : (recordTree.resolveSite id (pref, .decCont1 r)).isSome = true := by
    simpa using checkDecCont1Aux_sound recordTree recordTree
      [] pref r recordTree_decCont1_resolved hsub
  rcases Option.isSome_iff_exists.mp hall with ⟨ins, hins⟩
  have hins' := hins
  simp only [DAGTree.resolveSite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hins'
  rcases hins' with ⟨zSc, hzSc, z, hz_a, nzSc, hnzSc, nz, hnz_l, zF, hzF, nzF, hnzF, hins_eq⟩
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨zSc', hzSc', z', hz_a', hzF'⟩
  rw [hzSc] at hzSc'; cases hzSc'
  rw [hz_a] at hz_a'; cases hz_a'
  rw [hzF] at hzF'; cases hzF'
  have hprog : recordTree.toRMProg id k₀ = .decNZ r tgt nzF := by
    rw [DAGTree.toRMProg, hsite, Option.bind_some, hins, Option.getD_some, ← hins_eq]; rfl
  have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hz, rfl⟩
  rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

theorem subExecA_decCont1_succ {r : Fin recordNumRegs} {regs : Fin recordNumRegs → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA A (.leaf (.decCont1 r)) regs (.cont 1) (updateRegA regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .decCont1 r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.decCont1 r) 0 k₀.val
        [] pref hsub hloc
  have hall : (recordTree.resolveSite id (pref, .decCont1 r)).isSome = true := by
    simpa using checkDecCont1Aux_sound recordTree recordTree
      [] pref r recordTree_decCont1_resolved hsub
  rcases Option.isSome_iff_exists.mp hall with ⟨ins, hins⟩
  have hins' := hins
  simp only [DAGTree.resolveSite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hins'
  rcases hins' with ⟨zSc, hzSc, z, hz_a, nzSc, hnzSc, nz, hnz_l, zF, hzF, nzF, hnzF, hins_eq⟩
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨nzSc', hnzSc', nz', hnz_l', hnzF'⟩
  rw [hnzSc] at hnzSc'; cases hnzSc'
  rw [hnz_l] at hnz_l'; cases hnz_l'
  rw [hnzF] at hnzF'; cases hnzF'
  have hprog : recordTree.toRMProg id k₀ = .decNZ r zF tgt := by
    rw [DAGTree.toRMProg, hsite, Option.bind_some, hins, Option.getD_some, ← hins_eq]; rfl
  have hstep : ArithRMStep A (recordTree.toRMProg id) ⟨k₀, regs⟩ ⟨tgt, updateRegA regs r v⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v, hsucc, rfl⟩
  rcases arithRMStep_single_step hPA (recordTree.toRMProg id) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

theorem subExecA_nodeSeqContBrk1 {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ (.contBrk 1) regs₂) :
    SubExecA A (.node n l r) regs₀ .norm regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.contBrk 1) = some tgt := by
    simpa [dagExitTarget, dagCutPath_append_true_one] using htgt
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR with
    ⟨len2, a2, b2, h2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A len1 len2, a, b, h⟩

theorem subExecA_nodeSeqContBrkEsc {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → A}
    (hl : SubExecA A l regs₀ .norm regs₁)
    (hr : SubExecA A r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecA A (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  rcases hl (pref ++ [false]) k₀
      (dagSubTree_append_node recordTree l r n pref hsub).1
      (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1
      rPC hrTgt with ⟨len1, a1, b1, h1⟩
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.contBrk (d + 2)) = some tgt := by
    simpa [dagExitTarget, dagCutPath_append_true_succ] using htgt
  rcases hr (pref ++ [true]) rPC
      (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR with
    ⟨len2, a2, b2, h2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A len1 len2, a, b, h⟩

omit hPA in
private theorem arithRMHalts_castProg {R P Q : ℕ} (heq : P = Q)
    (p₁ : RMProg R P) (p₂ : RMProg R Q)
    (hcongr : ∀ pc : Fin P, p₂ (pc.cast heq) =
      match p₁ pc with
      | .halt => .halt
      | .jmp t => .jmp (t.cast heq)
      | .inc r nxt => .inc r (nxt.cast heq)
      | .decNZ r z nz => .decNZ r (z.cast heq) (nz.cast heq))
    (s₀ : ArithRMState A R P) (h : ArithRMHalts A p₁ s₀) :
    ArithRMHalts A p₂ ⟨s₀.pc.cast heq, s₀.regs⟩ := by
  subst heq
  have hpeq : p₂ = p₁ := by
    funext pc
    have h1 := hcongr pc
    cases hp : p₁ pc <;> simpa [hp] using h1
  rw [hpeq]
  exact h

omit hPA in
theorem arithRMHalts_recordLogicalProg_of_treeProg
    {s₀ : ArithRMState A recordNumRegs recordTree.size}
    (h : ArithRMHalts A (recordTree.toRMProg id) s₀) :
    ArithRMHalts A recordLogicalProg ⟨s₀.pc.cast recordTree_size, s₀.regs⟩ := by
  refine arithRMHalts_castProg recordTree_size (recordTree.toRMProg id) recordLogicalProg
    (fun pc => ?_) s₀ h
  have h1 : recordLogicalProg (pc.cast recordTree_size) = recordTree.toRMProg id pc :=
    recordLogicalProg_cast pc
  rw [h1]
  cases recordTree.toRMProg id pc <;> rfl

end SubExecA

end DAGTreeArithSim

section RecordDAGA


variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def mkRegsCodeA (A : Type) [L_arith.Structure A] (np t w a d h s1 s2 pl : A) : A :=
  cPairA A np (cPairA A t (cPairA A w (cPairA A a (cPairA A d (cPairA A h
    (cPairA A s1 (cPairA A s2 (cPairA A pl (zeroA A)))))))))

omit hPA in
theorem packFinA_mkRegsA (np t w a d h s1 s2 pl : A) :
    packFinA A (mkRegsA A np t w a d h s1 s2 pl) = mkRegsCodeA A np t w a d h s1 s2 pl := by
  simp [packFinA, mkRegsA, mkRegsCodeA]

omit hPA in
def SubReachesRegsA (A : Type) [L_arith.Structure A] (k₀ tgt : Fin recordTree.size)
    (r₀ r₁ : Fin recordNumRegs → A) : Prop :=
  ArithRMReachesExistsCode A (recordTree.toRMProg id)
    (cPairA A (ofNatA A k₀.val) (packFinA A r₀))
    (cPairA A (ofNatA A tgt.val) (packFinA A r₁))

theorem subReachesRegsA_iff {k₀ tgt : Fin recordTree.size} {r₀ r₁ : Fin recordNumRegs → A} :
    SubReachesRegsA A k₀ tgt r₀ r₁ ↔
      ∃ len a b : A, ArithRMReaches A (recordTree.toRMProg id) len a b ⟨k₀, r₀⟩ ⟨tgt, r₁⟩ := by
  constructor
  · rintro ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
    have hs1 : s₁ = ⟨k₀, r₀⟩ := pa_encodeRMState_inj hPA h1.symm
    have hs2 : s₂ = ⟨tgt, r₁⟩ := pa_encodeRMState_inj hPA h2.symm
    subst hs1; subst hs2
    exact ⟨len, a, b, hreach⟩
  · rintro ⟨len, a, b, hreach⟩
    exact ⟨⟨k₀, r₀⟩, ⟨tgt, r₁⟩, len, a, b, rfl, rfl, hreach⟩

theorem subReachesRegsA_trans {k₀ k₁ k₂ : Fin recordTree.size} {r₀ r₁ r₂ : Fin recordNumRegs → A}
    (h1 : SubReachesRegsA A k₀ k₁ r₀ r₁) (h2 : SubReachesRegsA A k₁ k₂ r₁ r₂) :
    SubReachesRegsA A k₀ k₂ r₀ r₂ := by
  rcases (subReachesRegsA_iff hPA).mp h1 with ⟨len1, a1, b1, hr1⟩
  rcases (subReachesRegsA_iff hPA).mp h2 with ⟨len2, a2, b2, hr2⟩
  rcases arithRMReaches_trans hPA (recordTree.toRMProg id) hr1 hr2 with ⟨a, b, hr⟩
  exact (subReachesRegsA_iff hPA).mpr ⟨addA A len1 len2, a, b, hr⟩

theorem subReachesRegsA_of_subExecA {u : DAGTree recordNumRegs} {ex : DAGExit}
    {r₀ r₁ : Fin recordNumRegs → A} (hsub_ex : SubExecA A u r₀ ex r₁)
    {pref : List Bool} {k₀ tgt : Fin recordTree.size}
    (hsub : dagSubTree recordTree pref = some u)
    (hloc : recordTree.locate pref 0 = some k₀.val)
    (htgt : dagExitTarget recordTree pref ex = some tgt) :
    SubReachesRegsA A k₀ tgt r₀ r₁ := by
  cases ex with
  | halt => simp [dagExitTarget] at htgt
  | norm => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | brk _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | cont _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | contBrk _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)

private theorem pa_definableFun1_cPairA_f' {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

private theorem pa_definable1_subReachesRegsA (k₀ tgt : Fin recordTree.size)
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8 : A → A}
    (hf0 : DefinableFun1 A f0) (hf1 : DefinableFun1 A f1) (hf2 : DefinableFun1 A f2)
    (hf3 : DefinableFun1 A f3) (hf4 : DefinableFun1 A f4) (hf5 : DefinableFun1 A f5)
    (hf6 : DefinableFun1 A f6) (hf7 : DefinableFun1 A f7) (hf8 : DefinableFun1 A f8)
    (hg0 : DefinableFun1 A g0) (hg1 : DefinableFun1 A g1) (hg2 : DefinableFun1 A g2)
    (hg3 : DefinableFun1 A g3) (hg4 : DefinableFun1 A g4) (hg5 : DefinableFun1 A g5)
    (hg6 : DefinableFun1 A g6) (hg7 : DefinableFun1 A g7) (hg8 : DefinableFun1 A g8) :
    Definable1 A (fun x => SubReachesRegsA A k₀ tgt
      (mkRegsA A (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x))
      (mkRegsA A (g0 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x) (g6 x) (g7 x) (g8 x))) := by
  have hmc0 : DefinableFun1 A (fun x => cPairA A (ofNatA A k₀.val)
      (mkRegsCodeA A (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x))) :=
    pa_definableFun1_cPairA_f' hPA (DefinableFun1.const _)
      (pa_definableFun1_cPairA_f' hPA hf0 (pa_definableFun1_cPairA_f' hPA hf1
        (pa_definableFun1_cPairA_f' hPA hf2 (pa_definableFun1_cPairA_f' hPA hf3
          (pa_definableFun1_cPairA_f' hPA hf4 (pa_definableFun1_cPairA_f' hPA hf5
            (pa_definableFun1_cPairA_f' hPA hf6 (pa_definableFun1_cPairA_f' hPA hf7
              (pa_definableFun1_cPairA_f' hPA hf8 (DefinableFun1.const (zeroA A)))))))))))
  have hmc1 : DefinableFun1 A (fun x => cPairA A (ofNatA A tgt.val)
      (mkRegsCodeA A (g0 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x) (g6 x) (g7 x) (g8 x))) :=
    pa_definableFun1_cPairA_f' hPA (DefinableFun1.const _)
      (pa_definableFun1_cPairA_f' hPA hg0 (pa_definableFun1_cPairA_f' hPA hg1
        (pa_definableFun1_cPairA_f' hPA hg2 (pa_definableFun1_cPairA_f' hPA hg3
          (pa_definableFun1_cPairA_f' hPA hg4 (pa_definableFun1_cPairA_f' hPA hg5
            (pa_definableFun1_cPairA_f' hPA hg6 (pa_definableFun1_cPairA_f' hPA hg7
              (pa_definableFun1_cPairA_f' hPA hg8 (DefinableFun1.const (zeroA A)))))))))))
  refine Definable1.equiv (fun x => ?_)
    (Definable1.comp2 (pa_definable2_arithRMReachesExists hPA (recordTree.toRMProg id)) hmc0 hmc1)
  simp only [SubReachesRegsA, packFinA_mkRegsA]

omit hPA in
private theorem pa_definableFun1_add_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => addA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

private theorem pa_definableFun1_sub_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => subA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_sub hPA) hf hg

private theorem pa_definableFun1_tri_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => triA A (f x)) :=
  (pa_definableFun1_tri hPA).comp hf

private theorem pa_definableFun1_cFstA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cFstA A (f x)) :=
  (pa_definableFun1_cFst hPA).comp hf

private theorem pa_definableFun1_cSndA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cSndA A (f x)) :=
  (pa_definableFun1_cSnd hPA).comp hf

private theorem pa_sub_zero (x : A) : subA A x (zeroA A) = x :=
  pa_sub_eq_of_add_eq hPA (pa_zero_add hPA x)

private theorem pa_lt_of_lt_of_le {x y z : A} (h1 : ltA A x y) (h2 : leA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, pa_succ_add hPA]⟩

private theorem pa_definable1_all' {P : A → A → Prop}
    (hP : Definable1 A (fun u => P (cFstA A u) (cSndA A u))) :
    Definable1 A (fun x => ∀ y : A, P x y) :=
  Definable1.all (Definable2.of_pair hPA hP)

-- `dagNd_3 .. dagNd_11`: equality test `h = s1`
private theorem dagNd_3_zeroA (np t w a d h s2 pl : A) :
    SubExecA A dagNd_3 (mkRegsA A np t w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)

private theorem dagNd_3_succA (np t w a d h v s2 pl : A) :
    SubExecA A dagNd_3 (mkRegsA A np t w a d h (succA A v) s2 pl) (.cont 1)
      (mkRegsA A np t w a d h v s2 pl) := by
  have hdec : SubExecA A dagNd_1 (mkRegsA A np t w a d h (succA A v) s2 pl) .norm
      (mkRegsA A np t w a d h v s2 pl) := by
    rw [← updateRegA_mkRegsA_6 np t w a d h (succA A v) s2 pl v]
    exact subExecA_decSucc hPA rfl
  exact subExecA_nodeSeqContEsc hPA hdec (subExecA_continueTo hPA 2 _)

private theorem dagNd_5_zeroA (np t w a d h s2 pl : A) :
    SubExecA A dagNd_5 (mkRegsA A np t w a d h (zeroA A) s2 pl) (.brk 1)
      (mkRegsA A np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeSeqBrk hPA (by decide) (dagNd_3_zeroA hPA np t w a d h s2 pl)
    (subExecA_breakTo hPA 1 _)

private theorem dagNd_5_succA (np t w a d h v s2 pl : A) :
    SubExecA A dagNd_5 (mkRegsA A np t w a d h (succA A v) s2 pl) (.cont 1)
      (mkRegsA A np t w a d h v s2 pl) :=
  subExecA_nodeLeftCont (by decide) (dagNd_3_succA hPA np t w a d h v s2 pl)

private theorem dagNd_6_runsA (np t w a d s2 pl : A) :
    ∀ h s1 : A,
      (h = s1 → SubExecA A dagNd_6 (mkRegsA A np t w a d h s1 s2 pl) .norm
        (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
      (h ≠ s1 →
        (∃ h' : A, SubExecA A dagNd_6 (mkRegsA A np t w a d h s1 s2 pl) (.brk 1)
          (mkRegsA A np t w a d h' (zeroA A) s2 pl)) ∨
        (∃ s1' : A, ltA A (zeroA A) s1' ∧
          SubExecA A dagNd_6 (mkRegsA A np t w a d h s1 s2 pl) .norm
            (mkRegsA A np t w a d (zeroA A) s1' s2 pl))) := by
  intro h s1
  have heq_case : ∀ n : A, SubExecA A dagNd_6 (mkRegsA A np t w a d n n s2 pl) .norm
      (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl) := by
    intro n pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d n n s2 pl) (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) DefinableFun1.id DefinableFun1.id
        (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (pa_induction hPA hP ?_ ?_) n
    · exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
    · intro m ih
      have hdec5 : SubExecA A dagNd_0 (mkRegsA A np t w a d (succA A m) (succA A m) s2 pl) .norm
          (mkRegsA A np t w a d m (succA A m) s2 pl) := by
        rw [← updateRegA_mkRegsA_5 np t w a d (succA A m) (succA A m) s2 pl m]
        exact subExecA_decSucc hPA rfl
      have h5 := dagNd_5_succA hPA np t w a d m m s2 pl
      rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec5
        (dagSubTree_append_node recordTree dagNd_0 dagNd_5 4 pref hsub).1
        (dagLocate_subTree_node recordTree dagNd_0 dagNd_5 4 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h5
        (dagSubTree_append_node recordTree dagNd_0 dagNd_5 4 pref hsub).2 hrLoc
        (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)
  have hlt_case : ∀ n d1 : A, ltA A (zeroA A) d1 →
      SubExecA A dagNd_6 (mkRegsA A np t w a d n (addA A n d1) s2 pl) .norm
        (mkRegsA A np t w a d (zeroA A) d1 s2 pl) := by
    intro n d1 _ pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d n (addA A n d1) s2 pl)
        (mkRegsA A np t w a d (zeroA A) d1 s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) DefinableFun1.id
        (pa_definableFun1_add_f DefinableFun1.id (DefinableFun1.const d1))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const d1)
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (pa_induction hPA hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) d1 = succA A (addA A m d1) := pa_succ_add hPA m d1
      have hdec5 :
        SubExecA A dagNd_0 (mkRegsA A np t w a d (succA A m) (addA A (succA A m) d1) s2 pl) .norm
          (mkRegsA A np t w a d m (addA A (succA A m) d1) s2 pl) := by
        rw [← updateRegA_mkRegsA_5 np t w a d (succA A m) (addA A (succA A m) d1) s2 pl m]
        exact subExecA_decSucc hPA rfl
      have h5 : SubExecA A dagNd_5 (mkRegsA A np t w a d m (addA A (succA A m) d1) s2 pl) (.cont 1)
          (mkRegsA A np t w a d m (addA A m d1) s2 pl) := by
        rw [hsucc_eq]
        exact dagNd_5_succA hPA np t w a d m (addA A m d1) s2 pl
      rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec5
        (dagSubTree_append_node recordTree dagNd_0 dagNd_5 4 pref hsub).1
        (dagLocate_subTree_node recordTree dagNd_0 dagNd_5 4 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h5
        (dagSubTree_append_node recordTree dagNd_0 dagNd_5 4 pref hsub).2 hrLoc
        (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)
  have hgt_case : ∀ n d1 : A,
      SubExecA A dagNd_6 (mkRegsA A np t w a d (addA A n (succA A d1)) n s2 pl) (.brk 1)
        (mkRegsA A np t w a d d1 (zeroA A) s2 pl) := by
    intro n d1 pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d (addA A n (succA A d1)) n s2 pl)
        (mkRegsA A np t w a d d1 (zeroA A) s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d)
        (pa_definableFun1_add_f DefinableFun1.id (DefinableFun1.const (succA A d1)))
        DefinableFun1.id (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const d1) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (pa_induction hPA hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      have hdec5 : SubExecA A dagNd_0 (mkRegsA A np t w a d (succA A d1) (zeroA A) s2 pl) .norm
          (mkRegsA A np t w a d d1 (zeroA A) s2 pl) := by
        rw [← updateRegA_mkRegsA_5 np t w a d (succA A d1) (zeroA A) s2 pl d1]
        exact subExecA_decSucc hPA rfl
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeSeqBrk hPA (by decide) hdec5 (dagNd_5_zeroA hPA np t w a d d1 s2 pl))
        hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) (succA A d1) = succA A (addA A m (succA A d1)) :=
        pa_succ_add hPA m (succA A d1)
      have hdec5 : SubExecA A dagNd_0
          (mkRegsA A np t w a d (addA A (succA A m) (succA A d1)) (succA A m) s2 pl) .norm
          (mkRegsA A np t w a d (addA A m (succA A d1)) (succA A m) s2 pl) := by
        rw [hsucc_eq,
          ← updateRegA_mkRegsA_5 np t w a d (succA A (addA A m (succA A d1))) (succA A m) s2 pl
          (addA A m (succA A d1))]
        exact subExecA_decSucc hPA rfl
      have h5 := dagNd_5_succA hPA np t w a d (addA A m (succA A d1)) m s2 pl
      rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec5
        (dagSubTree_append_node recordTree dagNd_0 dagNd_5 4 pref hsub).1
        (dagLocate_subTree_node recordTree dagNd_0 dagNd_5 4 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h5
        (dagSubTree_append_node recordTree dagNd_0 dagNd_5 4 pref hsub).2 hrLoc
        (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)
  constructor
  · rintro rfl; exact heq_case h
  · intro hne
    rcases pa_lt_trichotomy hPA h s1 with hlt | heq | hgt
    · rcases hlt with ⟨d1, hd1⟩
      have hd1_pos : ltA A (zeroA A) (succA A d1) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA d1)
      refine Or.inr ⟨succA A d1, hd1_pos, ?_⟩
      rw [← hd1]; exact hlt_case h (succA A d1) hd1_pos
    · exact absurd heq hne
    · rcases hgt with ⟨d1, hd1⟩
      refine Or.inl ⟨d1, ?_⟩
      rw [← hd1]; exact hgt_case s1 d1

private theorem dagNd_9_runsA (np t w a d s1 s2 pl : A) (h : A) :
    SubExecA A dagNd_9 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a d (zeroA A) s1 s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun h => SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl) (mkRegsA A np t w a d (zeroA A) s1 s2 pl)) :=
    pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) DefinableFun1.id (DefinableFun1.const s1)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const s1)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) h
  · exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih
    have hdec5 : SubExecA A dagNd_0 (mkRegsA A np t w a d (succA A m) s1 s2 pl) .norm
        (mkRegsA A np t w a d m s1 s2 pl) := by
      rw [← updateRegA_mkRegsA_5 np t w a d (succA A m) s1 s2 pl m]
      exact subExecA_decSucc hPA rfl
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec5
      (dagSubTree_append_node recordTree dagNd_0 dagNd_8 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_0 dagNd_8 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 :=
      subReachesRegsA_of_subExecA hPA (subExecA_continueTo hPA 1 (mkRegsA A np t w a d m s1 s2 pl))
      (dagSubTree_append_node recordTree dagNd_0 dagNd_8 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)

private theorem dagNd_10_runsA (np t w a d s2 pl : A) (h s1 : A) :
    SubExecA A dagNd_10 (mkRegsA A np t w a d h s1 s2 pl) (.brk 1)
      (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl) (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 h
  · intro h_curr
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqBrk hPA (by decide) (dagNd_9_runsA hPA np t w a d (zeroA A) s2 pl h_curr)
        (dagNd_5_zeroA hPA np t w a d (zeroA A) s2 pl))
      hsub hloc htgt
  · intro m ih h_curr
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 :=
      subReachesRegsA_of_subExecA hPA (dagNd_9_runsA hPA np t w a d (succA A m) s2 pl h_curr)
      (dagSubTree_append_node recordTree dagNd_9 dagNd_5 5 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_9 dagNd_5 5 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA (dagNd_5_succA hPA np t w a d (zeroA A) m s2 pl)
      (dagSubTree_append_node recordTree dagNd_9 dagNd_5 5 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 (ih (zeroA A)))

private theorem dagNd_11_runsA (np t w a d h s1 s2 pl : A) :
    (h = s1 → SubExecA A dagNd_11 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
    (h ≠ s1 → SubExecA A dagNd_11 (mkRegsA A np t w a d h s1 s2 pl) (.brk 1)
      (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl)) := by
  constructor
  · intro heq
    have h6 := (dagNd_6_runsA hPA np t w a d s2 pl h s1).1 heq
    have h7 : SubExecA A dagNd_7 (mkRegsA A np t w a d h s1 s2 pl) (.brk 1)
        (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl) :=
      subExecA_nodeSeqBrk hPA (by decide) h6 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)
    exact subExecA_nodeLeftBrk1 h7
  · intro hne
    rcases (dagNd_6_runsA hPA np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · have h7 : SubExecA A dagNd_7 (mkRegsA A np t w a d h s1 s2 pl) .norm
          (mkRegsA A np t w a d h' (zeroA A) s2 pl) :=
        subExecA_nodeLeftBrk1 h6
      exact subExecA_nodeSeqBrk hPA (by decide) h7 (dagNd_10_runsA hPA np t w a d s2 pl h'
        (zeroA A))
    · rcases pa_cases hPA s1' with hzs | ⟨v', rfl⟩
      · exact absurd hzs (fun hz => pa_lt_irrefl hPA _ (hz ▸ hs1'))
      · have hdec6 : SubExecA A dagNd_1 (mkRegsA A np t w a d (zeroA A) (succA A v') s2 pl) .norm
            (mkRegsA A np t w a d (zeroA A) v' s2 pl) := by
          rw [← updateRegA_mkRegsA_6 np t w a d (zeroA A) (succA A v') s2 pl v']
          exact subExecA_decSucc hPA rfl
        have h7 : SubExecA A dagNd_7 (mkRegsA A np t w a d h s1 s2 pl) .norm
            (mkRegsA A np t w a d (zeroA A) v' s2 pl) :=
          subExecA_nodeSeqNorm hPA h6 hdec6
        exact subExecA_nodeSeqBrk hPA (by decide) h7 (dagNd_10_runsA hPA np t w a d s2 pl
          (zeroA A) v')

-- Helper: move/copy loops `dagNd_19`, `dagNd_26`, `dagNd_29`
private theorem dagNd_19_runsA (np t w a d h pl : A) (_k s1 s2 : A) :
    SubExecA A dagNd_19 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a d h (addA A s1 s2) (zeroA A) pl) := by
  intro pref k₀ hsub hloc tgt htgt
  -- Note `k` unused; induct on `s2` generalizing `s1`
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s2 => ∀ s1 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w a d h (addA A s1 s2) (zeroA A) pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s2 s1
  · intro s1'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨7, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1'
    have hdec7 : SubExecA A dagNd_17 (mkRegsA A np t w a d h s1' (succA A m) pl) .norm
        (mkRegsA A np t w a d h s1' m pl) := by
      rw [← updateRegA_mkRegsA_7 np t w a d h s1' (succA A m) pl m]
      exact subExecA_decSucc hPA rfl
    have hinc6 : SubExecA A dagNd_18 (mkRegsA A np t w a d h s1' m pl) (.cont 1)
        (mkRegsA A np t w a d h (succA A s1') m pl) := by
      rw [← updateRegA_mkRegsA_6 np t w a d h s1' m pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec7
      (dagSubTree_append_node recordTree dagNd_17 dagNd_18 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_17 dagNd_18 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc6
      (dagSubTree_append_node recordTree dagNd_17 dagNd_18 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A s1')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_25_runsA (np t a d h s1 pl : A) (w s2 : A) :
    SubExecA A dagNd_25 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t (addA A w s2) a d h s1 (zeroA A) pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s2 => ∀ w : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t (addA A w s2) a d h s1 (zeroA A) pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (pa_definableFun1_cSnd hPA)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h) (DefinableFun1.const s1)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const s1) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s2 w
  · intro w'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨7, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih w'
    have hdec7 : SubExecA A dagNd_17 (mkRegsA A np t w' a d h s1 (succA A m) pl) .norm
        (mkRegsA A np t w' a d h s1 m pl) := by
      rw [← updateRegA_mkRegsA_7 np t w' a d h s1 (succA A m) pl m]
      exact subExecA_decSucc hPA rfl
    have hinc2 : SubExecA A dagNd_24 (mkRegsA A np t w' a d h s1 m pl) (.cont 1)
        (mkRegsA A np t (succA A w') a d h s1 m pl) := by
      rw [← updateRegA_mkRegsA_2 np t w' a d h s1 m pl (succA A w')]
      exact subExecA_incContinue hPA ⟨2, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec7
      (dagSubTree_append_node recordTree dagNd_17 dagNd_24 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_17 dagNd_24 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc2
      (dagSubTree_append_node recordTree dagNd_17 dagNd_24 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A w')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_28_runsA (np t w a d pl : A) (h s1 s2 : A) :
    SubExecA A dagNd_28 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a d (addA A h s1) (zeroA A) s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w a d (addA A h s1) (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 h
  · intro h'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih h'
    have hdec6 : SubExecA A dagNd_1 (mkRegsA A np t w a d h' (succA A m) s2 pl) .norm
        (mkRegsA A np t w a d h' m s2 pl) := by
      rw [← updateRegA_mkRegsA_6 np t w a d h' (succA A m) s2 pl m]
      exact subExecA_decSucc hPA rfl
    have hinc5 : SubExecA A dagNd_27 (mkRegsA A np t w a d h' m s2 pl) (.cont 1)
        (mkRegsA A np t w a d (succA A h') m s2 pl) := by
      rw [← updateRegA_mkRegsA_5 np t w a d h' m s2 pl (succA A h')]
      exact subExecA_incContinue hPA ⟨5, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec6
      (dagSubTree_append_node recordTree dagNd_1 dagNd_27 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_1 dagNd_27 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc5
      (dagSubTree_append_node recordTree dagNd_1 dagNd_27 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A h')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

-- Cantor unpairing `dagNd_23` (on `w`)
private theorem dagNd_16_zeroA (np t w a d h s2 pl : A) :
    SubExecA A dagNd_16 (mkRegsA A np t w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)

private theorem dagNd_16_succA (np t w a d h c s2 pl : A) :
    SubExecA A dagNd_16 (mkRegsA A np t w a d h (succA A c) s2 pl) (.cont 1)
      (mkRegsA A np t w a d h c (succA A s2) pl) := by
  have hdec6 : SubExecA A dagNd_1 (mkRegsA A np t w a d h (succA A c) s2 pl) .norm
      (mkRegsA A np t w a d h c s2 pl) := by
    rw [← updateRegA_mkRegsA_6 np t w a d h (succA A c) s2 pl c]
    exact subExecA_decSucc hPA rfl
  have hinc7 : SubExecA A dagNd_15 (mkRegsA A np t w a d h c s2 pl) (.cont 2)
      (mkRegsA A np t w a d h c (succA A s2) pl) := by
    rw [← updateRegA_mkRegsA_7 np t w a d h c s2 pl (succA A s2)]
    exact subExecA_incContinue hPA ⟨7, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc hPA hdec6 hinc7

private theorem dagNd_22_step_zeroA (np t w a d h s2 pl : A) :
    SubExecA A dagNd_22 (mkRegsA A np t w a d h (zeroA A) s2 pl) (.cont 1)
      (mkRegsA A np t w a d h (succA A s2) (zeroA A) pl) := by
  have h16 := dagNd_16_zeroA hPA np t w a d h s2 pl
  have h19 := dagNd_19_runsA hPA np t w a d h pl (zeroA A) (zeroA A) s2
  rw [pa_zero_add hPA] at h19
  have h20 : SubExecA A dagNd_20 (mkRegsA A np t w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np t w a d h s2 (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h16 h19
  have hinc6 : SubExecA A dagNd_21 (mkRegsA A np t w a d h s2 (zeroA A) pl) (.cont 2)
      (mkRegsA A np t w a d h (succA A s2) (zeroA A) pl) := by
    rw [← updateRegA_mkRegsA_6 np t w a d h s2 (zeroA A) pl (succA A s2)]
    exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc hPA h20 hinc6

private theorem dagNd_22_step_succA (np t w a d h c s2 pl : A) :
    SubExecA A dagNd_22 (mkRegsA A np t w a d h (succA A c) s2 pl) (.cont 1)
      (mkRegsA A np t w a d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (by decide)
    (subExecA_nodeLeftCont (by decide) (dagNd_16_succA hPA np t w a d h c s2 pl))

private theorem dagNd_23_leA (np t a d_r h pl : A) :
    ∀ k c s2 : A, leA A k c →
      SubExecA A dagNd_23 (mkRegsA A np t k a d_r h c s2 pl) .norm
        (mkRegsA A np t (zeroA A) a d_r h (subA A c k) (addA A s2 k) pl) := by
  intro k c s2 hle pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun k => ∀ cs : A, leA A k (cFstA A cs) → SubReachesRegsA A k₀ tgt
      (mkRegsA A np t k a d_r h (cFstA A cs) (cSndA A cs) pl)
      (mkRegsA A np t (zeroA A) a d_r h (subA A (cFstA A cs) k) (addA A (cSndA A cs) k) pl)) := by
    let fk : A → A := cFstA A
    let fcs : A → A := cSndA A
    let fc : A → A := fun u => cFstA A (fcs u)
    let fs2 : A → A := fun u => cSndA A (fcs u)
    have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
    have hfcs : DefinableFun1 A fcs := pa_definableFun1_cSnd hPA
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFstA_f hPA hfcs
    have hfs2 : DefinableFun1 A fs2 := pa_definableFun1_cSndA_f hPA hfcs
    have hle_def : Definable1 A (fun u => leA A (fk u) (fc u)) := Definable1.le_funs hfk hfc
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) hfk (DefinableFun1.const a)
      (DefinableFun1.const d_r) (DefinableFun1.const h) hfc hfs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const a)
      (DefinableFun1.const d_r) (DefinableFun1.const h)
      (pa_definableFun1_sub_f hPA hfc hfk) (pa_definableFun1_add_f hfs2 hfk)
        (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (hle_def.imp hr)
  have hmain := (pa_induction hPA hP ?_ ?_) k (cPairA A c s2)
  · simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hmain
    exact hmain hle
  · intro cs _
    rw [pa_sub_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨2, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih cs hle'
    have hpos : ltA A (zeroA A) (succA A m) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA m)
    have hlt_c : ltA A (zeroA A) (cFstA A cs) := pa_lt_of_lt_of_le hPA hpos hle'
    rcases pa_cases hPA (cFstA A cs) with hzc | ⟨c'', hc''⟩
    · rw [hzc] at hlt_c; exact absurd hlt_c (pa_not_lt_zero hPA _)
    · have hle'' : leA A m c'' := by
        rcases hle' with ⟨d', hd'⟩
        exact ⟨d', pa_succ_inj hPA (by rw [← pa_succ_add hPA, hd', hc''])⟩
      have hdec2 :
        SubExecA A dagNd_14 (mkRegsA A np t (succA A m) a d_r h (cFstA A cs) (cSndA A cs) pl) .norm
          (mkRegsA A np t m a d_r h (cFstA A cs) (cSndA A cs) pl) := by
        rw [← updateRegA_mkRegsA_2 np t (succA A m) a d_r h (cFstA A cs) (cSndA A cs) pl m]
        exact subExecA_decSucc hPA rfl
      have h23 :
        SubExecA A dagNd_22 (mkRegsA A np t m a d_r h (cFstA A cs) (cSndA A cs) pl) (.cont 1)
          (mkRegsA A np t m a d_r h c'' (succA A (cSndA A cs)) pl) := by
        rw [hc'']
        exact dagNd_22_step_succA hPA np t m a d_r h c'' (cSndA A cs) pl
      rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec2
        (dagSubTree_append_node recordTree dagNd_14 dagNd_22 6 pref hsub).1
        (dagLocate_subTree_node recordTree dagNd_14 dagNd_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h23
        (dagSubTree_append_node recordTree dagNd_14 dagNd_22 6 pref hsub).2 hrLoc
        (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
      have ih' := ih (cPairA A c'' (succA A (cSndA A cs))) (by
        simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hle'')
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
      have hsub_eq : subA A (cFstA A cs) (succA A m) = subA A c'' m := by
        rw [hc'']
        have hs1 : addA A (succA A m) (subA A c'' m) = succA A c'' := by
          rw [pa_succ_add hPA, pa_add_sub_of_le hle'']
        exact pa_sub_eq_of_add_eq hPA hs1
      have hadd_eq : addA A (succA A (cSndA A cs)) m = addA A (cSndA A cs) (succA A m) := by
        rw [pa_succ_add hPA, pa_add_succ hPA]
      rw [hsub_eq, ← hadd_eq]
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_23_step_diag_reachesA (np t a d_r h pl : A)
    {pref : List Bool} {k₀ tgt : Fin recordTree.size}
    (hsub : dagSubTree recordTree pref = some dagNd_23)
    (hloc : recordTree.locate pref 0 = some k₀.val)
    (_htgt : dagExitTarget recordTree pref .norm = some tgt) :
    ∀ c s2 k' r1 r2 : A,
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t k' a d_r h (addA A (addA A c s2) (ofNatA A 1)) (zeroA A) pl)
        (mkRegsA A np t (zeroA A) a d_r h r1 r2 pl) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t (addA A k' (addA A c (ofNatA A 1))) a d_r h c s2 pl)
        (mkRegsA A np t (zeroA A) a d_r h r1 r2 pl) := by
  intro c s2 k' r1 r2 hnext'
  have hP : Definable1 A (fun c => ∀ u : A,
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t (cSndA A u) a d_r h (addA A (addA A c (cFstA A u)) (ofNatA A 1))
          (zeroA A) pl)
        (mkRegsA A np t (zeroA A) a d_r h r1 r2 pl) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t (addA A (cSndA A u) (addA A c (ofNatA A 1))) a d_r h c (cFstA A u) pl)
        (mkRegsA A np t (zeroA A) a d_r h r1 r2 pl)) := by
    let fc : A → A := cFstA A
    let fu : A → A := cSndA A
    let fs2 : A → A := fun x => cFstA A (fu x)
    let fk' : A → A := fun x => cSndA A (fu x)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hfu : DefinableFun1 A fu := pa_definableFun1_cSnd hPA
    have hfs2 : DefinableFun1 A fs2 := pa_definableFun1_cFstA_f hPA hfu
    have hfk' : DefinableFun1 A fk' := pa_definableFun1_cSndA_f hPA hfu
    have h_next := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) hfk'
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_add_f hfc hfs2) (DefinableFun1.const (ofNatA A 1)))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const pl)
    have h_cur := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f hfk' (pa_definableFun1_add_f hfc (DefinableFun1.const (ofNatA A 1))))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      hfc hfs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (h_next.imp h_cur)
  have hmain := (pa_induction hPA hP ?_ ?_) c (cPairA A s2 k')
  · simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hmain
    exact hmain hnext'
  · intro u hnx
    have hadd_eq : addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1)) = succA A (cSndA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA,
        pa_add_zero hPA]
    have hdec2 : SubExecA A dagNd_14
        (mkRegsA A np t (addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1))) a d_r h (zeroA A)
          (cFstA A u) pl) .norm
        (mkRegsA A np t (cSndA A u) a d_r h (zeroA A) (cFstA A u) pl) := by
      rw [hadd_eq,
        ← updateRegA_mkRegsA_2 np t (succA A (cSndA A u)) a d_r h (zeroA A) (cFstA A u) pl
        (cSndA A u)]
      exact subExecA_decSucc hPA rfl
    have h23 := dagNd_22_step_zeroA hPA np t (cSndA A u) a d_r h (cFstA A u) pl
    have hsuc_eq : succA A (cFstA A u) = addA A (addA A (zeroA A) (cFstA A u)) (ofNatA A 1) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA,
        pa_add_zero hPA]
    rw [hsuc_eq] at h23
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec2
      (dagSubTree_append_node recordTree dagNd_14 dagNd_22 6 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_14 dagNd_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h23
      (dagSubTree_append_node recordTree dagNd_14 dagNd_22 6 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 hnx)
  · intro m ih u hnx
    have hadd_eq : addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1)) =
        succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))) := by
      rw [pa_succ_add hPA, pa_add_succ hPA]
    have hdec2 : SubExecA A dagNd_14
        (mkRegsA A np t (addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1))) a d_r h (succA A m)
          (cFstA A u) pl) .norm
        (mkRegsA A np t (addA A (cSndA A u) (addA A m (ofNatA A 1))) a d_r h (succA A m)
          (cFstA A u) pl) := by
      rw [hadd_eq,
        ← updateRegA_mkRegsA_2 np t (succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))))
        a d_r h (succA A m) (cFstA A u) pl (addA A (cSndA A u) (addA A m (ofNatA A 1)))]
      exact subExecA_decSucc hPA rfl
    have h23 :=
      dagNd_22_step_succA hPA np t (addA A (cSndA A u) (addA A m (ofNatA A 1))) a d_r h m
      (cFstA A u) pl
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec2
      (dagSubTree_append_node recordTree dagNd_14 dagNd_22 6 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_14 dagNd_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h23
      (dagSubTree_append_node recordTree dagNd_14 dagNd_22 6 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    let u' := cPairA A (succA A (cFstA A u)) (cSndA A u)
    have hcs' : addA A m (succA A (cFstA A u)) = addA A (succA A m) (cFstA A u) := by
      rw [pa_add_succ hPA, pa_succ_add hPA]
    have ih' := ih u' (by
      simp only [u', cFstA, cSndA, pa_cUnpair_cPair hPA] at hnx hcs' ⊢
      rw [hcs']
      exact hnx)
    simp only [u', cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_23_diagA (np t a d_r h pl : A) (w : A) :
    SubExecA A dagNd_23 (mkRegsA A np t w a d_r h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t (zeroA A) a d_r h (fstC A w) (sndC A w) pl) := by
  let x := fstC A w
  let y := sndC A w
  have hw_eq : w = pairC A x y := (pa_pairC_unpairC hPA w).symm
  have hxy : addA A (triA A (addA A x y)) y = w := by
    rw [hw_eq, pairC, cPairA, pa_add_comm hPA y x]
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun t_rem => ∀ d : A, addA A d t_rem = addA A x y →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t (addA A (subA A (triA A (addA A x y)) (triA A d)) y) a d_r h d (zeroA A) pl)
        (mkRegsA A np t (zeroA A) a d_r h x y pl)) := by
    let ft : A → A := cFstA A
    let fd : A → A := cSndA A
    have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
    have hfd : DefinableFun1 A fd := pa_definableFun1_cSnd hPA
    have heq := Definable1.eq_const_right (c := addA A x y) (pa_definableFun1_add_f hfd hft)
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f
        (pa_definableFun1_sub_f hPA (DefinableFun1.const (triA A (addA A x y)))
          (pa_definableFun1_tri_f hPA hfd))
        (DefinableFun1.const y))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      hfd (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const x) (DefinableFun1.const y) (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (heq.imp hr)
  have hmain := (pa_induction hPA hP ?_ ?_) (addA A x y) (zeroA A) (pa_zero_add hPA _)
  · simpa [pa_tri_zero hPA, pa_sub_zero hPA, hxy] using hmain
  · intro d hd
    rw [pa_add_zero hPA] at hd
    rw [hd, pa_sub_eq_of_add_eq hPA (pa_add_zero hPA (triA A (addA A x y))), pa_zero_add hPA]
    have hle : leA A y (addA A x y) := ⟨x, by rw [pa_add_comm hPA]⟩
    have h24le := dagNd_23_leA hPA np t a d_r h pl y (addA A x y) (zeroA A) hle
    have hsub_xy : subA A (addA A x y) y = x := pa_sub_eq_of_add_eq hPA (pa_add_comm hPA y x)
    rw [hsub_xy, pa_zero_add hPA] at h24le
    exact subReachesRegsA_of_subExecA hPA h24le hsub hloc htgt
  · intro m ih d hd
    have hd_succ : addA A (succA A d) m = addA A x y := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]; exact hd
    have hle_succ : leA A (succA A d) (addA A x y) := ⟨m, hd_succ⟩
    have htri_le : leA A (triA A (succA A d)) (triA A (addA A x y)) := pa_tri_mono hPA hle_succ
    let rem := subA A (triA A (addA A x y)) (triA A (succA A d))
    have htri_sum : addA A (triA A (succA A d)) rem = triA A (addA A x y) :=
      pa_add_sub_of_le htri_le
    have hsub_d : subA A (triA A (addA A x y)) (triA A d) = addA A (succA A d) rem := by
      apply pa_sub_eq_of_add_eq hPA
      rw [← htri_sum, pa_tri_succ hPA, pa_add_assoc hPA]
    have hk_eq : addA A (subA A (triA A (addA A x y)) (triA A d)) y =
        addA A (addA A rem y) (addA A d (ofNatA A 1)) := by
      have hsuc : succA A d = addA A d (ofNatA A 1) := by
        rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA, pa_add_zero hPA]
      rw [hsub_d, hsuc, pa_add_assoc hPA, pa_add_comm hPA (addA A d (ofNatA A 1)) (addA A rem y)]
    have hih : SubReachesRegsA A k₀ tgt
        (mkRegsA A np t (addA A rem y) a d_r h (addA A (addA A d (zeroA A)) (ofNatA A 1))
          (zeroA A) pl)
        (mkRegsA A np t (zeroA A) a d_r h x y pl) := by
      have hs1 : addA A (addA A d (zeroA A)) (ofNatA A 1) = succA A d := by
        rw [pa_add_zero hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA,
          pa_add_zero hPA]
      rw [hs1]
      exact ih (succA A d) hd_succ
    rw [hk_eq]
    exact dagNd_23_step_diag_reachesA hPA np t a d_r h pl hsub hloc htgt d (zeroA A)
      (addA A rem y) x y hih

private theorem dagNd_26_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_26 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t (sndC A w) a d h (fstC A w) (zeroA A) pl) := by
  have h24 := dagNd_23_diagA hPA np t a d h pl w
  have h26 := dagNd_25_runsA hPA np t a d h (fstC A w) pl (zeroA A) (sndC A w)
  rw [pa_zero_add hPA] at h26
  exact subExecA_nodeSeqNorm hPA h24 h26

private theorem dagNd_29_runsA (np t w a d pl : A) :
    SubExecA A dagNd_29 (mkRegsA A np t w a d (zeroA A) (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl) := by
  have h27 := dagNd_26_runsA hPA np t w a d (zeroA A) pl
  have h29 := dagNd_28_runsA hPA np t (sndC A w) a d pl (zeroA A) (fstC A w) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm hPA h27 h29

private theorem dagNd_30_runsA (np t w a d h s1 pl : A) :
    (h = s1 → SubExecA A dagNd_30 (mkRegsA A np t w a d h s1 (zeroA A) pl) .halt
      (mkRegsA A np t w a d (zeroA A) (zeroA A) (zeroA A) pl)) ∧
    (h ≠ s1 → SubExecA A dagNd_30 (mkRegsA A np t w a d h s1 (zeroA A) pl) .norm
      (mkRegsA A np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl)) := by
  constructor
  · intro heq
    exact subExecA_nodeLeftHalt (subExecA_nodeSeqHalt hPA
      ((dagNd_11_runsA hPA np t w a d h s1 (zeroA A) pl).1 heq) (subExecA_halt hPA _))
  · intro hne
    exact subExecA_nodeSeqNorm hPA
      (subExecA_nodeLeftBrk1 ((dagNd_11_runsA hPA np t w a d h s1 (zeroA A) pl).2 hne))
      (dagNd_29_runsA hPA np t w a d pl)

private theorem pa_definable1_all2' {P : A → A → A → Prop}
    (hP : Definable1 A (fun u => P (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u)))) :
    Definable1 A (fun m => ∀ x y : A, P m x y) := by
  have h1 : Definable1 A (fun m => ∀ p : A, P m (cFstA A p) (cSndA A p)) :=
    pa_definable1_all' hPA hP
  refine Definable1.equiv (fun m => ?_) h1
  constructor
  · intro h p
    exact h (cFstA A p) (cSndA A p)
  · intro h x y
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using h (cPairA A x y)

private theorem pa_definable1_all3' {P : A → A → A → A → Prop}
    (hP : Definable1 A (fun u =>
      P (cFstA A u) (cFstA A (cSndA A u))
        (cFstA A (cSndA A (cSndA A u))) (cSndA A (cSndA A (cSndA A u))))) :
    Definable1 A (fun m => ∀ x y z : A, P m x y z) := by
  have h1 : Definable1 A (fun m => ∀ p : A,
      P m (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))) :=
    pa_definable1_all' hPA hP
  refine Definable1.equiv (fun m => ?_) h1
  constructor
  · intro h p
    exact h (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))
  · intro h x y z
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using h (cPairA A x (cPairA A y z))

omit hPA in
private theorem pa_definableFun1_mul_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => mulA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.mul hf hg

-- `dagNd_36 .. dagNd_50`: pop/fetch next proof-word code from `(np, pl)` to `(a, pl')`
private theorem dagNd_36_runsA (t w a d h s2 : A) :
    ∀ np s1 pl : A, SubExecA A dagNd_36 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A (zeroA A) t w a d h (addA A s1 np) s2 (addA A pl np)) := by
  intro np s1 pl pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun np => ∀ s1 pl : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A (zeroA A) t w a d h (addA A s1 np) s2 (addA A pl np))) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hs1 : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpl : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      hm (DefinableFun1.const t) (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h) hs1 (DefinableFun1.const s2) hpl
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const s2) (pa_definableFun1_add_f hpl hm)
  refine (pa_induction hPA hP ?_ ?_) np s1 pl
  · intro s1' pl'
    rw [pa_add_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨0, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1' pl'
    have hdec0 : SubExecA A dagNd_33 (mkRegsA A (succA A m) t w a d h s1' s2 pl') .norm
        (mkRegsA A m t w a d h s1' s2 pl') := by
      rw [← updateRegA_mkRegsA_0 (succA A m) t w a d h s1' s2 pl' m]
      exact subExecA_decSucc hPA rfl
    have hinc8 : SubExecA A dagNd_34 (mkRegsA A m t w a d h s1' s2 pl') .norm
        (mkRegsA A m t w a d h s1' s2 (succA A pl')) := by
      rw [← updateRegA_mkRegsA_8 m t w a d h s1' s2 pl' (succA A pl')]
      exact subExecA_inc hPA ⟨8, by decide⟩ _
    have hinc6 : SubExecA A dagNd_21 (mkRegsA A m t w a d h s1' s2 (succA A pl')) (.cont 2)
        (mkRegsA A m t w a d h (succA A s1') s2 (succA A pl')) := by
      rw [← updateRegA_mkRegsA_6 m t w a d h s1' s2 (succA A pl') (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h37 : SubExecA A dagNd_35 (mkRegsA A m t w a d h s1' s2 pl') (.cont 1)
        (mkRegsA A m t w a d h (succA A s1') s2 (succA A pl')) :=
      subExecA_nodeSeqContEsc hPA hinc8 hinc6
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec0
      (dagSubTree_append_node recordTree dagNd_33 dagNd_35 3 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_33 dagNd_35 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h37
      (dagSubTree_append_node recordTree dagNd_33 dagNd_35 3 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A s1') (succA A pl')
    rw [pa_succ_add hPA, ← pa_add_succ hPA, pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_39_runsA (t w a d h s2 pl : A) :
    ∀ np s1 : A, SubExecA A dagNd_39 (mkRegsA A np t w a d h s1 s2 pl) (.contBrk 1)
      (mkRegsA A (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl) := by
  intro np s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ np : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.succ.comp (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_cFst hPA)))
      (DefinableFun1.const t) (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 np
  · intro np'
    rw [pa_add_zero hPA]
    have hinc0 : SubExecA A dagNd_37 (mkRegsA A np' t w a d h (zeroA A) s2 pl) .norm
        (mkRegsA A (succA A np') t w a d h (zeroA A) s2 pl) := by
      rw [← updateRegA_mkRegsA_0 np' t w a d h (zeroA A) s2 pl (succA A np')]
      exact subExecA_inc hPA ⟨0, by decide⟩ _
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc hPA hinc0 (subExecA_decCont1_zero hPA ⟨6, by decide⟩ rfl))
      hsub hloc htgt
  · intro m ih np'
    have hinc0 : SubExecA A dagNd_37 (mkRegsA A np' t w a d h (succA A m) s2 pl) .norm
        (mkRegsA A (succA A np') t w a d h (succA A m) s2 pl) := by
      rw [← updateRegA_mkRegsA_0 np' t w a d h (succA A m) s2 pl (succA A np')]
      exact subExecA_inc hPA ⟨0, by decide⟩ _
    have hdec6 : SubExecA A dagNd_38 (mkRegsA A (succA A np') t w a d h (succA A m) s2 pl) (.cont 1)
        (mkRegsA A (succA A np') t w a d h m s2 pl) := by
      rw [← updateRegA_mkRegsA_6 (succA A np') t w a d h (succA A m) s2 pl m]
      exact subExecA_decCont1_succ hPA rfl
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hinc0
      (dagSubTree_append_node recordTree dagNd_37 dagNd_38 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_37 dagNd_38 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hdec6
      (dagSubTree_append_node recordTree dagNd_37 dagNd_38 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A np')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

open Classical in
private theorem dagNd_41_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_41 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A (if pl = zeroA A then succA A np else np) t w a d h (zeroA A) (zeroA A)
        (if pl = zeroA A then np else subA A pl (ofNatA A 1))) := by
  rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
  · simp only [↓reduceIte]
    have h32 : SubExecA A dagNd_32 (mkRegsA A np t w a d h (zeroA A) (zeroA A) (zeroA A)) .norm
        (mkRegsA A np t w a d h (zeroA A) (zeroA A) (zeroA A)) :=
      subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨8, by decide⟩ rfl)
    have h36 := dagNd_36_runsA hPA t w a d h (zeroA A) np (zeroA A) (zeroA A)
    simp only [pa_zero_add hPA] at h36
    have h39 := dagNd_39_runsA hPA t w a d h (zeroA A) np (zeroA A) np
    simp only [pa_zero_add hPA] at h39
    exact subExecA_nodeSeqNorm hPA h32 (subExecA_nodeSeqContBrk1 hPA h36 h39)
  · have hsub_one : subA A (succA A p) (ofNatA A 1) = p := by
      apply pa_sub_eq_of_add_eq hPA
      rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_comm hPA (succA A (zeroA A)) p,
        pa_add_succ hPA, pa_add_zero hPA]
    rw [ite_eq_right (pa_succ_ne_zero hPA p), ite_eq_right (pa_succ_ne_zero hPA p), hsub_one]
    have hdec : SubExecA A dagNd_31 (mkRegsA A np t w a d h (zeroA A) (zeroA A) (succA A p)) .norm
        (mkRegsA A np t w a d h (zeroA A) (zeroA A) p) := by
      rw [← updateRegA_mkRegsA_8 np t w a d h (zeroA A) (zeroA A) (succA A p) p]
      exact subExecA_decSucc hPA rfl
    exact subExecA_nodeLeftBrk1 (subExecA_nodeSeqBrk hPA (by decide) hdec
      (subExecA_breakTo hPA 1 _))

private theorem dagNd_42_zeroA (np t w a d h s1 s2 : A) :
    SubExecA A dagNd_42 (mkRegsA A np t w a d h s1 s2 (zeroA A)) .norm
      (mkRegsA A np t w a d h s1 s2 (zeroA A)) :=
  subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨8, by decide⟩ rfl)

private theorem dagNd_42_step_succA (np t w a d h c s2 k r1 r2 : A)
    {pref : List Bool} {k₀ tgt : Fin recordTree.size}
    (hsub : dagSubTree recordTree pref = some dagNd_42)
    (hloc : recordTree.locate pref 0 = some k₀.val)
    (_htgt : dagExitTarget recordTree pref .norm = some tgt)
    (ih : SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h c (succA A s2) k)
      (mkRegsA A np t w a d h r1 r2 (zeroA A))) :
    SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h (succA A c) s2 (succA A k))
      (mkRegsA A np t w a d h r1 r2 (zeroA A)) := by
  have hdec8 : SubExecA A dagNd_31 (mkRegsA A np t w a d h (succA A c) s2 (succA A k)) .norm
      (mkRegsA A np t w a d h (succA A c) s2 k) := by
    rw [← updateRegA_mkRegsA_8 np t w a d h (succA A c) s2 (succA A k) k]
    exact subExecA_decSucc hPA rfl
  have h22 := dagNd_22_step_succA hPA np t w a d h c s2 k
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := subReachesRegsA_of_subExecA hPA hdec8
    (dagSubTree_append_node recordTree dagNd_31 dagNd_22 6 pref hsub).1
    (dagLocate_subTree_node recordTree dagNd_31 dagNd_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
  have h2 := subReachesRegsA_of_subExecA hPA h22
    (dagSubTree_append_node recordTree dagNd_31 dagNd_22 6 pref hsub).2 hrLoc
    (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
  exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)

private theorem dagNd_42_leA (np t w a d h : A) :
    ∀ k c s2 : A, leA A k c →
      SubExecA A dagNd_42 (mkRegsA A np t w a d h c s2 k) .norm
        (mkRegsA A np t w a d h (subA A c k) (addA A s2 k) (zeroA A)) := by
  intro k c s2 hk pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun k => ∀ cs : A, leA A k (cFstA A cs) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h (cFstA A cs) (cSndA A cs) k)
        (mkRegsA A np t w a d h (subA A (cFstA A cs) k) (addA A (cSndA A cs) k) (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    have hfk : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hfc : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfs2 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact (Definable1.le_funs hfk hfc).imp
      (pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h) hfc hfs2 hfk
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (pa_definableFun1_sub_f hPA hfc hfk) (pa_definableFun1_add_f hfs2 hfk)
        (DefinableFun1.const (zeroA A)))
  have hmain := (pa_induction hPA hP ?_ ?_) k (cPairA A c s2)
  · have hk' : leA A k (cFstA A (cPairA A c s2)) := by
      simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hk
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hmain hk'
  · intro cs _
    rw [pa_sub_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (dagNd_42_zeroA hPA np t w a d h (cFstA A cs) (cSndA A cs)) hsub hloc htgt
  · intro m ih cs hm
    rcases pa_cases hPA (cFstA A cs) with hcz | ⟨c', hc'⟩
    · exfalso
      rw [hcz] at hm
      exact pa_succ_ne_zero hPA m (pa_le_antisymm hPA hm (pa_zero_le hPA _))
    · have hm' : leA A m c' := by
        rcases hm with ⟨d', hd'⟩
        exact ⟨d', pa_succ_inj hPA (by rw [← pa_succ_add hPA, hd', hc'])⟩
      have ih' := ih (cPairA A c' (succA A (cSndA A cs)))
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
      have ih'' := ih' hm'
      have hc_eq : mkRegsA A np t w a d h (succA A c') (cSndA A cs) (succA A m) =
          mkRegsA A np t w a d h (cFstA A cs) (cSndA A cs) (succA A m) := by rw [hc']
      rw [← hc_eq]
      refine dagNd_42_step_succA hPA np t w a d h c' (cSndA A cs) m
        (subA A (cFstA A cs) (succA A m)) (addA A (cSndA A cs) (succA A m))
        hsub hloc htgt ?_
      have hsub_eq : subA A (cFstA A cs) (succA A m) = subA A c' m := by
        rw [hc']
        have hs1 : addA A (succA A m) (subA A c' m) = succA A c' := by
          rw [pa_succ_add hPA, pa_add_sub_of_le hm']
        exact pa_sub_eq_of_add_eq hPA hs1
      have hadd_eq : addA A (succA A (cSndA A cs)) m = addA A (cSndA A cs) (succA A m) := by
        rw [pa_succ_add hPA, pa_add_succ hPA]
      rw [hsub_eq, ← hadd_eq]
      exact ih''

private theorem dagNd_42_step_diag_reachesA (np t w a d h : A)
    {pref : List Bool} {k₀ tgt : Fin recordTree.size}
    (hsub : dagSubTree recordTree pref = some dagNd_42)
    (hloc : recordTree.locate pref 0 = some k₀.val)
    (htgt : dagExitTarget recordTree pref .norm = some tgt) :
    ∀ c s2 k' r1 r2 : A,
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h (addA A (addA A c s2) (ofNatA A 1)) (zeroA A) k')
        (mkRegsA A np t w a d h r1 r2 (zeroA A)) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h c s2 (addA A k' (addA A c (ofNatA A 1))))
        (mkRegsA A np t w a d h r1 r2 (zeroA A)) := by
  intro c s2 k' r1 r2 hnext'
  have hP : Definable1 A (fun c => ∀ u : A,
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h (addA A (addA A c (cFstA A u)) (ofNatA A 1)) (zeroA A) (cSndA A u))
        (mkRegsA A np t w a d h r1 r2 (zeroA A)) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h c (cFstA A u) (addA A (cSndA A u) (addA A c (ofNatA A 1))))
        (mkRegsA A np t w a d h r1 r2 (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    let fc : A → A := cFstA A
    let fs2 : A → A := fun z => cFstA A (cSndA A z)
    let fk' : A → A := fun z => cSndA A (cSndA A z)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hfs2 : DefinableFun1 A fs2 :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfk' : DefinableFun1 A fk' :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have h1 : Definable1 A (fun z => SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h
          (addA A (addA A (fc z) (fs2 z)) (ofNatA A 1)) (zeroA A) (fk' z))
        (mkRegsA A np t w a d h r1 r2 (zeroA A))) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (pa_definableFun1_add_f (pa_definableFun1_add_f hfc hfs2) (DefinableFun1.const
          (ofNatA A 1)))
        (DefinableFun1.const (zeroA A)) hfk'
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const (zeroA A))
    have h2 : Definable1 A (fun z => SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h (fc z) (fs2 z)
          (addA A (fk' z) (addA A (fc z) (ofNatA A 1))))
        (mkRegsA A np t w a d h r1 r2 (zeroA A))) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        hfc hfs2 (pa_definableFun1_add_f hfk' (pa_definableFun1_add_f hfc (DefinableFun1.const
          (ofNatA A 1))))
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const (zeroA A))
    exact h1.imp h2
  have hrun := (pa_induction hPA hP ?_ ?_) c (cPairA A s2 k')
  · have hnext'' : SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h (addA A (addA A c (cFstA A (cPairA A s2 k'))) (ofNatA A 1))
          (zeroA A) (cSndA A (cPairA A s2 k')))
        (mkRegsA A np t w a d h r1 r2 (zeroA A)) := by
      simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hnext'
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hrun hnext''
  · intro u hu
    have h01 : addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1)) = succA A (cSndA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA,
        pa_add_zero hPA]
    have h02 : addA A (addA A (zeroA A) (cFstA A u)) (ofNatA A 1) = succA A (cFstA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA,
        pa_add_zero hPA]
    rw [h01]
    rw [h02] at hu
    have hdec8 :
      SubExecA A dagNd_31 (mkRegsA A np t w a d h (zeroA A) (cFstA A u) (succA A (cSndA A u))) .norm
        (mkRegsA A np t w a d h (zeroA A) (cFstA A u) (cSndA A u)) := by
      rw [← updateRegA_mkRegsA_8 np t w a d h (zeroA A) (cFstA A u) (succA A (cSndA A u))
        (cSndA A u)]
      exact subExecA_decSucc hPA rfl
    have h23 := dagNd_22_step_zeroA hPA np t w a d h (cFstA A u) (cSndA A u)
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec8
      (dagSubTree_append_node recordTree dagNd_31 dagNd_22 6 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_31 dagNd_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h23
      (dagSubTree_append_node recordTree dagNd_31 dagNd_22 6 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 hu)
  · intro m ih u hm_next
    have hk_eq : addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1)) =
        succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))) := by
      rw [pa_succ_add hPA, pa_add_succ hPA]
    have hsum_eq : addA A (addA A (succA A m) (cFstA A u)) (ofNatA A 1) =
        addA A (addA A m (succA A (cFstA A u))) (ofNatA A 1) := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]
    rw [hk_eq]
    rw [hsum_eq] at hm_next
    refine dagNd_42_step_succA hPA np t w a d h m (cFstA A u)
      (addA A (cSndA A u) (addA A m (ofNatA A 1))) r1 r2 hsub hloc htgt ?_
    have ih' := ih (cPairA A (succA A (cFstA A u)) (cSndA A u))
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
    exact ih' hm_next

private theorem dagNd_42_diagA (np t w a d h pl : A) :
    SubExecA A dagNd_42 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t w a d h (fstC A pl) (sndC A pl) (zeroA A)) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  let x := fstC A pl
  let y := sndC A pl
  have hpl_eq : pl = pairC A x y := (pa_pairC_unpairC hPA pl).symm
  have hxy : addA A (triA A (addA A x y)) y = pl := by
    rw [hpl_eq, pairC, cPairA, pa_add_comm hPA y x]
  have hP : Definable1 A (fun rem => ∀ d_loop : A,
      addA A d_loop rem = addA A x y →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h d_loop (zeroA A)
          (addA A (subA A (triA A (addA A x y)) (triA A d_loop)) y))
        (mkRegsA A np t w a d h x y (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    let fd : A → A := cSndA A
    let frem : A → A := cFstA A
    have hfd : DefinableFun1 A fd := pa_definableFun1_cSnd hPA
    have hfrem : DefinableFun1 A frem := pa_definableFun1_cFst hPA
    have heq : Definable1 A (fun u => addA A (fd u) (frem u) = addA A x y) :=
      Definable1.eq_const_right (pa_definableFun1_add_f hfd hfrem)
    have hpl_fun :
      DefinableFun1 A (fun u => addA A (subA A (triA A (addA A x y)) (triA A (fd u))) y) :=
      pa_definableFun1_add_f (pa_definableFun1_sub_f hPA (DefinableFun1.const _)
        (pa_definableFun1_tri_f hPA hfd)) (DefinableFun1.const y)
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      hfd (DefinableFun1.const (zeroA A)) hpl_fun
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const x) (DefinableFun1.const y) (DefinableFun1.const (zeroA A))
    exact heq.imp hr
  have hmain := (pa_induction hPA hP ?_ ?_) (addA A x y) (zeroA A) (pa_zero_add hPA _)
  · simpa [pa_tri_zero hPA, pa_sub_zero hPA, hxy] using hmain
  · intro d_loop hd
    rw [pa_add_zero hPA] at hd
    rw [hd, pa_sub_eq_of_add_eq hPA (pa_add_zero hPA (triA A (addA A x y))), pa_zero_add hPA]
    have hle : leA A y (addA A x y) := ⟨x, by rw [pa_add_comm hPA]⟩
    have h43le := dagNd_42_leA hPA np t w a d h y (addA A x y) (zeroA A) hle
    have hsub_xy : subA A (addA A x y) y = x := pa_sub_eq_of_add_eq hPA (pa_add_comm hPA y x)
    rw [hsub_xy, pa_zero_add hPA] at h43le
    exact subReachesRegsA_of_subExecA hPA h43le hsub hloc htgt
  · intro m ih d_loop hd
    have hd_succ : addA A (succA A d_loop) m = addA A x y := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]; exact hd
    have hle_succ : leA A (succA A d_loop) (addA A x y) := ⟨m, hd_succ⟩
    have htri_le : leA A (triA A (succA A d_loop)) (triA A (addA A x y)) := pa_tri_mono hPA hle_succ
    let rem := subA A (triA A (addA A x y)) (triA A (succA A d_loop))
    have htri_sum : addA A (triA A (succA A d_loop)) rem = triA A (addA A x y) :=
      pa_add_sub_of_le htri_le
    have hsub_d : subA A (triA A (addA A x y)) (triA A d_loop) = addA A (succA A d_loop) rem := by
      apply pa_sub_eq_of_add_eq hPA
      rw [← htri_sum, pa_tri_succ hPA, pa_add_assoc hPA]
    have hk_eq : addA A (subA A (triA A (addA A x y)) (triA A d_loop)) y =
        addA A (addA A rem y) (addA A d_loop (ofNatA A 1)) := by
      have hsuc : succA A d_loop = addA A d_loop (ofNatA A 1) := by
        rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA, pa_add_zero hPA]
      rw [hsub_d, hsuc, pa_add_assoc hPA,
        pa_add_comm hPA (addA A d_loop (ofNatA A 1)) (addA A rem y)]
    have hih : SubReachesRegsA A k₀ tgt
        (mkRegsA A np t w a d h (addA A (addA A d_loop (zeroA A)) (ofNatA A 1)) (zeroA A)
          (addA A rem y))
        (mkRegsA A np t w a d h x y (zeroA A)) := by
      have hs1 : addA A (addA A d_loop (zeroA A)) (ofNatA A 1) = succA A d_loop := by
        rw [pa_add_zero hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA,
          pa_add_zero hPA]
      rw [hs1]
      exact ih (succA A d_loop) hd_succ
    rw [hk_eq]
    exact dagNd_42_step_diag_reachesA hPA np t w a d h hsub hloc htgt d_loop (zeroA A)
      (addA A rem y) x y hih

private theorem dagNd_44_runsA (np t w a d h s1 : A) :
    ∀ pl s2 : A, SubExecA A dagNd_44 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a d h s1 (zeroA A) (addA A pl s2)) := by
  intro pl s2 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s2 => ∀ pl : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w a d h s1 (zeroA A) (addA A pl s2))) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const s1) (pa_definableFun1_cFst hPA) (pa_definableFun1_cSnd hPA)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const s1) (DefinableFun1.const (zeroA A))
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
  refine (pa_induction hPA hP ?_ ?_) s2 pl
  · intro pl'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨7, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih pl'
    have hdec : SubExecA A dagNd_17 (mkRegsA A np t w a d h s1 (succA A m) pl') .norm
        (mkRegsA A np t w a d h s1 m pl') := by
      rw [← updateRegA_mkRegsA_7 np t w a d h s1 (succA A m) pl' m]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A dagNd_43 (mkRegsA A np t w a d h s1 m pl') (.cont 1)
        (mkRegsA A np t w a d h s1 m (succA A pl')) := by
      rw [← updateRegA_mkRegsA_8 np t w a d h s1 m pl' (succA A pl')]
      exact subExecA_incContinue hPA ⟨8, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_17 dagNd_43 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_17 dagNd_43 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (dagSubTree_append_node recordTree dagNd_17 dagNd_43 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A pl')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_45_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_45 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t w a d h (fstC A pl) (zeroA A) (sndC A pl)) := by
  have h43 := dagNd_42_diagA hPA np t w a d h pl
  have h45 := dagNd_44_runsA hPA np t w a d h (fstC A pl) (zeroA A) (sndC A pl)
  rw [pa_zero_add hPA] at h45
  exact subExecA_nodeSeqNorm hPA h43 h45

private theorem dagNd_47_runsA (np t w d h s2 pl : A) :
    ∀ a s1 : A, SubExecA A dagNd_47 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w (addA A a s1) d h (zeroA A) s2 pl) := by
  intro a s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ a : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w (addA A a s1) d h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 a
  · intro a'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih a'
    have hdec : SubExecA A dagNd_1 (mkRegsA A np t w a' d h (succA A m) s2 pl) .norm
        (mkRegsA A np t w a' d h m s2 pl) := by
      rw [← updateRegA_mkRegsA_6 np t w a' d h (succA A m) s2 pl m]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A dagNd_46 (mkRegsA A np t w a' d h m s2 pl) (.cont 1)
        (mkRegsA A np t w (succA A a') d h m s2 pl) := by
      rw [← updateRegA_mkRegsA_3 np t w a' d h m s2 pl (succA A a')]
      exact subExecA_incContinue hPA ⟨3, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_1 dagNd_46 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_1 dagNd_46 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (dagSubTree_append_node recordTree dagNd_1 dagNd_46 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A a')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

open Classical in
private theorem dagNd_49_runsA (np t w d h pl : A) :
    let code := if pl = zeroA A then np else subA A pl (ofNatA A 1)
    let np' := if pl = zeroA A then succA A np else np
    SubExecA A dagNd_49 (mkRegsA A np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np' t w (fstC A code) d h (zeroA A) (zeroA A) (sndC A code)) := by
  intro code np'
  have h42 := dagNd_41_runsA hPA np t w (zeroA A) d h pl
  have h46 := dagNd_45_runsA hPA np' t w (zeroA A) d h code
  have h48 := dagNd_47_runsA hPA np' t w d h (zeroA A) (sndC A code) (zeroA A) (fstC A code)
  rw [pa_zero_add hPA] at h48
  have h49 : SubExecA A dagNd_48 (mkRegsA A np' t w (zeroA A) d h (zeroA A) (zeroA A) code) .norm
      (mkRegsA A np' t w (fstC A code) d h (zeroA A) (zeroA A) (sndC A code)) :=
    subExecA_nodeSeqNorm hPA h46 h48
  exact subExecA_nodeSeqNorm hPA h42 h49

-- `dagNd_51 .. dagNd_59`: `PAIR_CORE_5` (`decCont1`-based Cantor pairing) & `p0`
private theorem dagNd_51_runsA (np t a d h s2 pl : A) :
    ∀ w s1 : A, SubExecA A dagNd_51 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t (zeroA A) a d h (addA A s1 w) s2 pl) := by
  intro w s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun w => ∀ s1 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t (zeroA A) a d h (addA A s1 w) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) w s1
  · intro s1'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨2, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1'
    have hdec : SubExecA A dagNd_14 (mkRegsA A np t (succA A m) a d h s1' s2 pl) .norm
        (mkRegsA A np t m a d h s1' s2 pl) := by
      rw [← updateRegA_mkRegsA_2 np t (succA A m) a d h s1' s2 pl m]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A dagNd_18 (mkRegsA A np t m a d h s1' s2 pl) (.cont 1)
        (mkRegsA A np t m a d h (succA A s1') s2 pl) := by
      rw [← updateRegA_mkRegsA_6 np t m a d h s1' s2 pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_14 dagNd_18 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_14 dagNd_18 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (dagSubTree_append_node recordTree dagNd_14 dagNd_18 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A s1')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_54_runsA (np w a d h s2 pl : A) :
    ∀ t s1 : A, SubExecA A dagNd_54 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np (zeroA A) w a d h (addA A s1 t) s2 pl) := by
  intro t s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun t => ∀ s1 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np (zeroA A) w a d h (addA A s1 t) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (pa_definableFun1_cFst hPA) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) t s1
  · intro s1'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨1, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1'
    have hdec : SubExecA A dagNd_53 (mkRegsA A np (succA A m) w a d h s1' s2 pl) .norm
        (mkRegsA A np m w a d h s1' s2 pl) := by
      rw [← updateRegA_mkRegsA_1 np (succA A m) w a d h s1' s2 pl m]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A dagNd_18 (mkRegsA A np m w a d h s1' s2 pl) (.cont 1)
        (mkRegsA A np m w a d h (succA A s1') s2 pl) := by
      rw [← updateRegA_mkRegsA_6 np m w a d h s1' s2 pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_53 dagNd_18 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_53 dagNd_18 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (dagSubTree_append_node recordTree dagNd_53 dagNd_18 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A s1')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_56_step_succA (np t w ar d h c s2 pl : A) :
    SubExecA A dagNd_56 (mkRegsA A np t w ar d h (succA A c) s2 pl) (.cont 1)
      (mkRegsA A np t w ar d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (by decide)
    (subExecA_nodeLeftCont (by decide) (dagNd_16_succA hPA np t w ar d h c s2 pl))

private theorem dagNd_56_zero_zeroA (np w ar d h k pl : A) :
    SubExecA A dagNd_56 (mkRegsA A np (zeroA A) w ar d h (zeroA A) k pl) (.contBrk 1)
      (mkRegsA A np (zeroA A) w ar d h (zeroA A) k pl) := by
  have h54 := dagNd_54_runsA hPA np w ar d h k pl (zeroA A) (zeroA A)
  rw [pa_add_zero hPA] at h54
  have h55 : SubExecA A dagNd_55 (mkRegsA A np (zeroA A) w ar d h (zeroA A) k pl) .norm
      (mkRegsA A np (zeroA A) w ar d h (zeroA A) k pl) :=
    subExecA_nodeSeqNorm hPA (dagNd_16_zeroA hPA np (zeroA A) w ar d h k pl) h54
  exact subExecA_nodeSeqContBrkEsc hPA h55 (subExecA_decCont1_zero hPA ⟨6, by decide⟩ rfl)

private theorem dagNd_57_step_diag_reachesA (np w ar d h pl m r_s2 : A)
    {pref : List Bool} {k₀ tgt : Fin recordTree.size}
    (hsub : dagSubTree recordTree pref = some dagNd_57)
    (hloc : recordTree.locate pref 0 = some k₀.val)
    (_htgt : dagExitTarget recordTree pref .norm = some tgt) :
    ∀ c t_c k_c : A, addA A t_c c = succA A m →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np (zeroA A) w ar d h m (succA A (addA A k_c c)) pl)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) r_s2 pl) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t_c w ar d h c k_c pl)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) r_s2 pl) := by
  intro c t_c k_c hsum hnext
  have hP : Definable1 A (fun c => ∀ t_c k_c : A, addA A t_c c = succA A m →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np (zeroA A) w ar d h m (succA A (addA A k_c c)) pl)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) r_s2 pl) →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t_c w ar d h c k_c pl)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) r_s2 pl)) := by
    refine pa_definable1_all2' hPA ?_
    let fc : A → A := cFstA A
    let ft : A → A := fun u => cFstA A (cSndA A u)
    let fk : A → A := fun u => cSndA A (cSndA A u)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hft : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfk : DefinableFun1 A fk := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have heq : Definable1 A (fun u => addA A (ft u) (fc u) = succA A m) :=
      Definable1.eq_const_right (pa_definableFun1_add_f hft hfc)
    have hr1 := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const m) (DefinableFun1.succ.comp (pa_definableFun1_add_f hfk hfc))
      (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const r_s2) (DefinableFun1.const pl)
    have hr2 := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) hft (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      hfc hfk (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const r_s2) (DefinableFun1.const pl)
    exact heq.imp (hr1.imp hr2)
  refine (pa_induction hPA hP ?_ ?_) c t_c k_c hsum hnext
  · intro t' k' htc hnx
    rw [pa_add_zero hPA] at htc hnx
    have hinc1 : SubExecA A dagNd_52 (mkRegsA A np t' w ar d h (zeroA A) k' pl) .norm
        (mkRegsA A np (succA A t') w ar d h (zeroA A) k' pl) := by
      rw [← updateRegA_mkRegsA_1 np t' w ar d h (zeroA A) k' pl (succA A t')]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have h54 := dagNd_54_runsA hPA np w ar d h k' pl (succA A t') (zeroA A)
    rw [pa_zero_add hPA] at h54
    have h55 : SubExecA A dagNd_55 (mkRegsA A np (succA A t') w ar d h (zeroA A) k' pl) .norm
        (mkRegsA A np (zeroA A) w ar d h (succA A t') k' pl) :=
      subExecA_nodeSeqNorm hPA (dagNd_16_zeroA hPA np (succA A t') w ar d h k' pl) h54
    have hdec6 : SubExecA A dagNd_38 (mkRegsA A np (zeroA A) w ar d h (succA A t') k' pl) (.cont 1)
        (mkRegsA A np (zeroA A) w ar d h t' k' pl) := by
      rw [← updateRegA_mkRegsA_6 np (zeroA A) w ar d h (succA A t') k' pl t']
      exact subExecA_decCont1_succ hPA rfl
    have h56s : SubExecA A dagNd_56 (mkRegsA A np (zeroA A) w ar d h t' k' pl) (.cont 1)
        (mkRegsA A np (zeroA A) w ar d h m (succA A k') pl) := by
      rw [htc]
      exact dagNd_56_step_succA hPA np (zeroA A) w ar d h m k' pl
    have h56_full :
      SubExecA A dagNd_56 (mkRegsA A np (succA A t') w ar d h (zeroA A) k' pl) (.cont 1)
        (mkRegsA A np (zeroA A) w ar d h m (succA A k') pl) :=
      subExecA_nodeSeqContLoop hPA h55 hdec6 h56s
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hinc1
      (dagSubTree_append_node recordTree dagNd_52 dagNd_56 6 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_52 dagNd_56 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h56_full
      (dagSubTree_append_node recordTree dagNd_52 dagNd_56 6 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 hnx)
  · intro c' ihc t' k' htc hnx
    have hinc1 : SubExecA A dagNd_52 (mkRegsA A np t' w ar d h (succA A c') k' pl) .norm
        (mkRegsA A np (succA A t') w ar d h (succA A c') k' pl) := by
      rw [← updateRegA_mkRegsA_1 np t' w ar d h (succA A c') k' pl (succA A t')]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have h56s := dagNd_56_step_succA hPA np (succA A t') w ar d h c' k' pl
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hinc1
      (dagSubTree_append_node recordTree dagNd_52 dagNd_56 6 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_52 dagNd_56 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h56s
      (dagSubTree_append_node recordTree dagNd_52 dagNd_56 6 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have htc' : addA A (succA A t') c' = succA A m := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]; exact htc
    have hnx' : SubReachesRegsA A k₀ tgt
        (mkRegsA A np (zeroA A) w ar d h m (succA A (addA A (succA A k') c')) pl)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) r_s2 pl) := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]; exact hnx
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 (ihc (succA A t')
      (succA A k') htc' hnx'))

/-- `PAIR_CORE_5` (`dagNd_57`) inside `A ⊨ PA`: `(t, s1, k) → (0, 0, k + pairC A t s1)`. -/
private theorem dagNd_57_runsA (np w ar d h pl : A) :
    ∀ t s1 k : A, SubExecA A dagNd_57 (mkRegsA A np t w ar d h s1 k pl) .norm
      (mkRegsA A np (zeroA A) w ar d h (zeroA A) (addA A k (pairC A t s1)) pl) := by
  intro t s1 k pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun S => ∀ t0 s10 k0 : A, addA A t0 s10 = S →
      SubReachesRegsA A k₀ tgt
        (mkRegsA A np t0 w ar d h s10 k0 pl)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) (addA A k0 (pairC A t0 s10)) pl)) := by
    refine pa_definable1_all3' hPA ?_
    let fS : A → A := cFstA A
    let ft : A → A := fun u => cFstA A (cSndA A u)
    let fs1 : A → A := fun u => cFstA A (cSndA A (cSndA A u))
    let fk : A → A := fun u => cSndA A (cSndA A (cSndA A u))
    have hS : DefinableFun1 A fS := pa_definableFun1_cFst hPA
    have hft : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfs1 : DefinableFun1 A fs1 :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hfk : DefinableFun1 A fk :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have heq : Definable1 A (fun u => addA A (ft u) (fs1 u) = fS u) :=
      Definable1.eq_funs (pa_definableFun1_add_f hft hfs1) hS
    have hpc : DefinableFun1 A (fun u => pairC A (ft u) (fs1 u)) :=
      pa_definableFun1_cPairA_f' hPA hfs1 hft
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) hft (DefinableFun1.const w) (DefinableFun1.const ar)
      (DefinableFun1.const d) (DefinableFun1.const h) hfs1 hfk (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (pa_definableFun1_add_f hfk hpc) (DefinableFun1.const pl)
    exact heq.imp hr
  refine (pa_induction hPA hP ?_ ?_) (addA A t s1) t s1 k rfl
  · intro t0 s10 k0 h0
    rcases (pa_add_eq_zero_iff hPA).mp h0 with ⟨rfl, rfl⟩
    have hinc1 : SubExecA A dagNd_52 (mkRegsA A np (zeroA A) w ar d h (zeroA A) k0 pl) .norm
        (mkRegsA A np (ofNatA A 1) w ar d h (zeroA A) k0 pl) := by
      rw [← updateRegA_mkRegsA_1 np (zeroA A) w ar d h (zeroA A) k0 pl (ofNatA A 1)]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have h54 := dagNd_54_runsA hPA np w ar d h k0 pl (ofNatA A 1) (zeroA A)
    rw [pa_zero_add hPA] at h54
    have h55 : SubExecA A dagNd_55 (mkRegsA A np (ofNatA A 1) w ar d h (zeroA A) k0 pl) .norm
        (mkRegsA A np (zeroA A) w ar d h (ofNatA A 1) k0 pl) :=
      subExecA_nodeSeqNorm hPA (dagNd_16_zeroA hPA np (ofNatA A 1) w ar d h k0 pl) h54
    have hdec6 : SubExecA A dagNd_38 (mkRegsA A np (zeroA A) w ar d h (ofNatA A 1) k0 pl) (.cont 1)
        (mkRegsA A np (zeroA A) w ar d h (zeroA A) k0 pl) := by
      rw [← updateRegA_mkRegsA_6 np (zeroA A) w ar d h (ofNatA A 1) k0 pl (zeroA A)]
      exact subExecA_decCont1_succ hPA rfl
    have hcp0 : pairC A (zeroA A) (zeroA A) = zeroA A := by
      change cPairA A (zeroA A) (zeroA A) = zeroA A
      simp [cPairA, pa_add_zero hPA, pa_tri_zero hPA]
    rw [hcp0, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrk1 hPA hinc1
        (subExecA_nodeSeqContLoop hPA h55 hdec6 (dagNd_56_zero_zeroA hPA np w ar d h k0 pl)))
      hsub hloc htgt
  · intro m ih t0 s10 k0 hsum
    have ih' := ih (zeroA A) m (succA A (addA A k0 s10)) (pa_zero_add hPA m)
    have hcp_eq : addA A (succA A (addA A k0 s10)) (pairC A (zeroA A) m) =
        addA A k0 (pairC A t0 s10) := by
      change addA A (succA A (addA A k0 s10)) (addA A (triA A (addA A m (zeroA A))) m) =
        addA A k0 (addA A (triA A (addA A s10 t0)) s10)
      rw [pa_add_zero hPA, pa_add_comm hPA s10 t0, hsum, pa_tri_succ hPA]
      calc addA A (succA A (addA A k0 s10)) (addA A (triA A m) m)
          = succA A (addA A (addA A k0 s10) (addA A (triA A m) m)) := pa_succ_add hPA _ _
        _ = addA A (addA A k0 s10) (succA A (addA A (triA A m) m)) := (pa_add_succ hPA _ _).symm
        _ = addA A (addA A k0 s10) (addA A (triA A m) (succA A m)) := by rw [← pa_add_succ hPA]
        _ = addA A k0 (addA A s10 (addA A (triA A m) (succA A m))) := pa_add_assoc hPA _ _ _
        _ = addA A k0 (addA A (addA A (triA A m) (succA A m)) s10) := by
            rw [pa_add_comm hPA s10 _]
    rw [hcp_eq] at ih'
    exact dagNd_57_step_diag_reachesA hPA np w ar d h pl m (addA A k0 (pairC A t0 s10))
      hsub hloc htgt s10 t0 k0 hsum ih'

private theorem dagNd_59_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_59 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h51 := dagNd_51_runsA hPA np t a d h (zeroA A) pl w (zeroA A)
  have h57 := dagNd_57_runsA hPA np (zeroA A) a d h pl t w (zeroA A)
  have h25 := dagNd_25_runsA hPA np (zeroA A) a d h (zeroA A) pl (zeroA A) (pairC A t w)
  simp only [pa_zero_add hPA] at h51 h57 h25
  exact subExecA_nodeSeqNorm hPA h51 (subExecA_nodeSeqNorm hPA h57 h25)

private theorem dagNd_61_runsA (np w a d pl : A) :
    ∀ t h s1 : A, SubExecA A dagNd_61 (mkRegsA A np t w a d h s1 (zeroA A) pl) .norm
      (mkRegsA A np (addA A t h) w a d (zeroA A) (addA A s1 h) (zeroA A) pl) := by
  intro t h s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun h => ∀ t s1 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 (zeroA A) pl)
      (mkRegsA A np (addA A t h) w a d (zeroA A) (addA A s1 h) (zeroA A) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have ht : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs1 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) ht (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) hm hs1 (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (pa_definableFun1_add_f ht hm) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const (zeroA A))
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) h t s1
  · intro t' s1'
    rw [pa_add_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih t' s1'
    have hdec : SubExecA A dagNd_0 (mkRegsA A np t' w a d (succA A m) s1' (zeroA A) pl) .norm
        (mkRegsA A np t' w a d m s1' (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_5 np t' w a d (succA A m) s1' (zeroA A) pl m]
      exact subExecA_decSucc hPA rfl
    have hinc1 : SubExecA A dagNd_52 (mkRegsA A np t' w a d m s1' (zeroA A) pl) .norm
        (mkRegsA A np (succA A t') w a d m s1' (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_1 np t' w a d m s1' (zeroA A) pl (succA A t')]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have hinc6 : SubExecA A dagNd_21 (mkRegsA A np (succA A t') w a d m s1' (zeroA A) pl) (.cont 2)
        (mkRegsA A np (succA A t') w a d m (succA A s1') (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_6 np (succA A t') w a d m s1' (zeroA A) pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h67 : SubExecA A dagNd_60 (mkRegsA A np t' w a d m s1' (zeroA A) pl) (.cont 1)
        (mkRegsA A np (succA A t') w a d m (succA A s1') (zeroA A) pl) :=
      subExecA_nodeSeqContEsc hPA hinc1 hinc6
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_0 dagNd_60 3 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_0 dagNd_60 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h67
      (dagSubTree_append_node recordTree dagNd_0 dagNd_60 3 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A t') (succA A s1')
    rw [pa_succ_add hPA, ← pa_add_succ hPA, pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_62_runsA (np t w a d h s1 pl : A) :
    SubExecA A dagNd_62 (mkRegsA A np t w a d h s1 (zeroA A) pl) .norm
      (mkRegsA A np (addA A t h) w a d (addA A s1 h) (zeroA A) (zeroA A) pl) := by
  have h68 := dagNd_61_runsA hPA np w a d pl t h s1
  have h29 := dagNd_28_runsA hPA np (addA A t h) w a d pl (zeroA A) (addA A s1 h) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm hPA h68 h29

private theorem dagNd_63_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_63 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np h (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := dagNd_59_runsA hPA np t w a d h pl
  have h69 := dagNd_62_runsA hPA np (zeroA A) (pairC A t w) a d h (zeroA A) pl
  simp only [pa_zero_add hPA] at h69
  exact subExecA_nodeSeqNorm hPA h65 h69

-- `dagNd_65 .. dagNd_172`: `d`/`a`/`opI`/`unpH`/`a7Head`/`aToT`/`gate` blocks
private theorem dagNd_65_runsA (np w a h pl : A) :
    ∀ t d s1 : A, SubExecA A dagNd_65 (mkRegsA A np t w a d h s1 (zeroA A) pl) .norm
      (mkRegsA A np (addA A t d) w a (zeroA A) h (addA A s1 d) (zeroA A) pl) := by
  intro t d s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun d => ∀ t s1 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 (zeroA A) pl)
      (mkRegsA A np (addA A t d) w a (zeroA A) h (addA A s1 d) (zeroA A) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have ht : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs1 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) ht (DefinableFun1.const w) (DefinableFun1.const a)
      hm (DefinableFun1.const h) hs1 (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (pa_definableFun1_add_f ht hm) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const (zeroA A)) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) d t s1
  · intro t' s1'
    rw [pa_add_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨4, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih t' s1'
    have hdec : SubExecA A dagNd_64 (mkRegsA A np t' w a (succA A m) h s1' (zeroA A) pl) .norm
        (mkRegsA A np t' w a m h s1' (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_4 np t' w a (succA A m) h s1' (zeroA A) pl m]
      exact subExecA_decSucc hPA rfl
    have hinc1 : SubExecA A dagNd_52 (mkRegsA A np t' w a m h s1' (zeroA A) pl) .norm
        (mkRegsA A np (succA A t') w a m h s1' (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_1 np t' w a m h s1' (zeroA A) pl (succA A t')]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have hinc6 : SubExecA A dagNd_21 (mkRegsA A np (succA A t') w a m h s1' (zeroA A) pl) (.cont 2)
        (mkRegsA A np (succA A t') w a m h (succA A s1') (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_6 np (succA A t') w a m h s1' (zeroA A) pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h67 : SubExecA A dagNd_60 (mkRegsA A np t' w a m h s1' (zeroA A) pl) (.cont 1)
        (mkRegsA A np (succA A t') w a m h (succA A s1') (zeroA A) pl) :=
      subExecA_nodeSeqContEsc hPA hinc1 hinc6
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_64 dagNd_60 3 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_64 dagNd_60 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h67
      (dagSubTree_append_node recordTree dagNd_64 dagNd_60 3 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A t') (succA A s1')
    rw [pa_succ_add hPA, ← pa_add_succ hPA, pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_67_runsA (np t w a h s2 pl : A) :
    ∀ d s1 : A, SubExecA A dagNd_67 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a (addA A d s1) h (zeroA A) s2 pl) := by
  intro d s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ d : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w a (addA A d s1) h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (pa_definableFun1_cSnd hPA) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const h) (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2)
      (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 d
  · intro d'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih d'
    have hdec : SubExecA A dagNd_1 (mkRegsA A np t w a d' h (succA A m) s2 pl) .norm
        (mkRegsA A np t w a d' h m s2 pl) := by
      rw [← updateRegA_mkRegsA_6 np t w a d' h (succA A m) s2 pl m]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A dagNd_66 (mkRegsA A np t w a d' h m s2 pl) (.cont 1)
        (mkRegsA A np t w a (succA A d') h m s2 pl) := by
      rw [← updateRegA_mkRegsA_4 np t w a d' h m s2 pl (succA A d')]
      exact subExecA_incContinue hPA ⟨4, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_1 dagNd_66 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_1 dagNd_66 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (dagSubTree_append_node recordTree dagNd_1 dagNd_66 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A d')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_69_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_69 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np d (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := dagNd_59_runsA hPA np t w a d h pl
  have h72 := dagNd_65_runsA hPA np (pairC A t w) a h pl (zeroA A) d (zeroA A)
  have h74 := dagNd_67_runsA hPA np (addA A (zeroA A) d) (pairC A t w) a h (zeroA A) pl
    (zeroA A) (addA A (zeroA A) d)
  simp only [pa_zero_add hPA] at h72 h74
  have h75 :
    SubExecA A dagNd_68 (mkRegsA A np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np d (pairC A t w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h72 h74
  exact subExecA_nodeSeqNorm hPA h65 h75

private theorem dagNd_71_runsA (np w a d h s2 pl : A) (t : A) :
    SubExecA A dagNd_71 (mkRegsA A np t w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np (addA A t (ofNatA A 4)) w a d h (zeroA A) s2 pl) := by
  have hi1 : SubExecA A dagNd_52 (mkRegsA A np t w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np (succA A t) w a d h (zeroA A) s2 pl) := by
    rw [← updateRegA_mkRegsA_1 np t w a d h (zeroA A) s2 pl (succA A t)]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  have hi2 : SubExecA A dagNd_52 (mkRegsA A np (succA A t) w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np (succA A (succA A t)) w a d h (zeroA A) s2 pl) := by
    rw [← updateRegA_mkRegsA_1 np (succA A t) w a d h (zeroA A) s2 pl (succA A (succA A t))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  have hi3 : SubExecA A dagNd_52 (mkRegsA A np (succA A (succA A t)) w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl) := by
    rw [← updateRegA_mkRegsA_1 np (succA A (succA A t)) w a d h (zeroA A) s2 pl
      (succA A (succA A (succA A t)))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  have hi4 :
    SubExecA A dagNd_52 (mkRegsA A np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl) .norm
      (mkRegsA A np (addA A t (ofNatA A 4)) w a d h (zeroA A) s2 pl) := by
    have hs4 : succA A (succA A (succA A (succA A t))) = addA A t (ofNatA A 4) := by
      rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, pa_add_succ hPA,
        show ofNatA A 3 = succA A (ofNatA A 2) from rfl, pa_add_succ hPA,
        show ofNatA A 2 = succA A (ofNatA A 1) from rfl, pa_add_succ hPA,
        show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA, pa_add_zero hPA]
    rw [← hs4, ← updateRegA_mkRegsA_1 np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl
      (succA A (succA A (succA A (succA A t))))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  exact subExecA_nodeSeqNorm hPA (subExecA_nodeSeqNorm hPA hi1 hi2)
    (subExecA_nodeSeqNorm hPA hi3 hi4)

private theorem dagNd_73_runsA (np w a d h pl : A) :
    ∀ m t : A, SubExecA A dagNd_73 (mkRegsA A np t w a d h (zeroA A) m pl) (.contBrk 1)
      (mkRegsA A np (addA A t (mulA A (ofNatA A 4) (succA A m))) w a d h (zeroA A) (zeroA A) pl) :=
        by
  intro m t pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun m => ∀ t : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h (zeroA A) m pl)
      (mkRegsA A np (addA A t (mulA A (ofNatA A 4) (succA A m))) w a d h (zeroA A) (zeroA A) pl)) :=
        by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (pa_definableFun1_cSnd hPA) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_mul_f (DefinableFun1.const (ofNatA A 4))
          (DefinableFun1.succ.comp (pa_definableFun1_cFst hPA))))
      (DefinableFun1.const w) (DefinableFun1.const a) (DefinableFun1.const d)
      (DefinableFun1.const h) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) m t
  · intro t'
    have hm1 : mulA A (ofNatA A 4) (succA A (zeroA A)) = ofNatA A 4 := by
      rw [pa_mul_succ hPA, pa_mul_zero hPA, pa_zero_add hPA]
    rw [hm1]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc hPA (dagNd_71_runsA hPA np w a d h (zeroA A) pl t')
        (subExecA_decCont1_zero hPA ⟨7, by decide⟩ rfl))
      hsub hloc htgt
  · intro m' ih t'
    have h71 := dagNd_71_runsA hPA np w a d h (succA A m') pl t'
    have hdec7 :
      SubExecA A dagNd_72 (mkRegsA A np (addA A t' (ofNatA A 4)) w a d h (zeroA A) (succA A m') pl)
      (.cont 1)
        (mkRegsA A np (addA A t' (ofNatA A 4)) w a d h (zeroA A) m' pl) := by
      rw [← updateRegA_mkRegsA_7 np (addA A t' (ofNatA A 4)) w a d h (zeroA A) (succA A m') pl m']
      exact subExecA_decCont1_succ hPA rfl
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA h71
      (dagSubTree_append_node recordTree dagNd_71 dagNd_72 5 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_71 dagNd_72 5 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hdec7
      (dagSubTree_append_node recordTree dagNd_71 dagNd_72 5 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (addA A t' (ofNatA A 4))
    have hmul4 : addA A (addA A t' (ofNatA A 4)) (mulA A (ofNatA A 4) (succA A m')) =
        addA A t' (mulA A (ofNatA A 4) (succA A (succA A m'))) := by
      rw [pa_mul_succ hPA (ofNatA A 4) (succA A m'), pa_add_assoc hPA,
        pa_add_comm hPA (ofNatA A 4) (mulA A (ofNatA A 4) (succA A m'))]
    rw [hmul4] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_75_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_75 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np (cISwA A (fstC A w) t) (sndC A w) a d h (zeroA A) (zeroA A) pl) := by
  have h26 := dagNd_26_runsA hPA np t w a d h pl
  have h57 := dagNd_57_runsA hPA np (sndC A w) a d h pl t (fstC A w) (zeroA A)
  have h73 := dagNd_73_runsA hPA np (sndC A w) a d h pl (pairC A t (fstC A w)) (zeroA A)
  simp only [pa_zero_add hPA] at h57 h73
  have hci : mulA A (ofNatA A 4) (succA A (pairC A t (fstC A w))) = cISwA A (fstC A w) t :=
    pa_mul_succ hPA (ofNatA A 4) (pairC A t (fstC A w))
  rw [hci] at h73
  have h74 : SubExecA A dagNd_74 (mkRegsA A np t (sndC A w) a d h (fstC A w) (zeroA A) pl) .norm
      (mkRegsA A np (cISwA A (fstC A w) t) (sndC A w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqContBrk1 hPA h57 h73
  exact subExecA_nodeSeqNorm hPA h26 h74

private theorem dagNd_79_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_79 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t w a d (addA A h (fstC A pl)) (zeroA A) (zeroA A) (sndC A pl)) :=
  subExecA_nodeSeqNorm hPA (dagNd_45_runsA hPA np t w a d h pl)
    (dagNd_28_runsA hPA np t w a d (sndC A pl) h (fstC A pl) (zeroA A))

private theorem dagNd_86_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_86 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np (cISwA A t (addA A d (fstC A pl))) w a (addA A d (fstC A pl)) h
        (zeroA A) (zeroA A) (sndC A pl)) := by
  have h45 := dagNd_45_runsA hPA np t w a d h pl
  have h67 := dagNd_67_runsA hPA np t w a h (zeroA A) (sndC A pl) d (fstC A pl)
  have h87 : SubExecA A dagNd_85
      (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np t w a (addA A d (fstC A pl)) h (zeroA A) (zeroA A) (sndC A pl)) :=
    subExecA_nodeSeqNorm hPA h45 h67
  have h69 := dagNd_69_runsA hPA np t w a (addA A d (fstC A pl)) h (sndC A pl)
  have h76 := dagNd_75_runsA hPA np (addA A d (fstC A pl)) (pairC A t w) a
    (addA A d (fstC A pl)) h (sndC A pl)
  rw [pa_fstC_pairC hPA, pa_sndC_pairC hPA] at h76
  have h85 : SubExecA A dagNd_76
      (mkRegsA A np t w a (addA A d (fstC A pl)) h (zeroA A) (zeroA A) (sndC A pl)) .norm
      (mkRegsA A np (cISwA A t (addA A d (fstC A pl))) w a (addA A d (fstC A pl)) h
        (zeroA A) (zeroA A) (sndC A pl)) :=
    subExecA_nodeSeqNorm hPA h69 h76
  exact subExecA_nodeSeqNorm hPA h87 h85

private theorem dagNd_81_runsA (np w d h pl : A) :
    ∀ t a s1 : A, SubExecA A dagNd_81 (mkRegsA A np t w a d h s1 (zeroA A) pl) .norm
      (mkRegsA A np (addA A t a) w (zeroA A) d h (addA A s1 a) (zeroA A) pl) := by
  intro t a s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun a => ∀ t s1 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 (zeroA A) pl)
      (mkRegsA A np (addA A t a) w (zeroA A) d h (addA A s1 a) (zeroA A) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have ht : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs1 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) ht (DefinableFun1.const w) hm
      (DefinableFun1.const d) (DefinableFun1.const h) hs1 (DefinableFun1.const (zeroA A))
      (DefinableFun1.const pl)
      (DefinableFun1.const np) (pa_definableFun1_add_f ht hm) (DefinableFun1.const w)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) a t s1
  · intro t' s1'
    rw [pa_add_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨3, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih t' s1'
    have hdec : SubExecA A dagNd_50 (mkRegsA A np t' w (succA A m) d h s1' (zeroA A) pl) .norm
        (mkRegsA A np t' w m d h s1' (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_3 np t' w (succA A m) d h s1' (zeroA A) pl m]
      exact subExecA_decSucc hPA rfl
    have hinc1 : SubExecA A dagNd_52 (mkRegsA A np t' w m d h s1' (zeroA A) pl) .norm
        (mkRegsA A np (succA A t') w m d h s1' (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_1 np t' w m d h s1' (zeroA A) pl (succA A t')]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have hinc6 : SubExecA A dagNd_21 (mkRegsA A np (succA A t') w m d h s1' (zeroA A) pl) (.cont 2)
        (mkRegsA A np (succA A t') w m d h (succA A s1') (zeroA A) pl) := by
      rw [← updateRegA_mkRegsA_6 np (succA A t') w m d h s1' (zeroA A) pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h67 : SubExecA A dagNd_60 (mkRegsA A np t' w m d h s1' (zeroA A) pl) (.cont 1)
        (mkRegsA A np (succA A t') w m d h (succA A s1') (zeroA A) pl) :=
      subExecA_nodeSeqContEsc hPA hinc1 hinc6
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_50 dagNd_60 3 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_50 dagNd_60 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h67
      (dagSubTree_append_node recordTree dagNd_50 dagNd_60 3 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A t') (succA A s1')
    rw [pa_succ_add hPA, ← pa_add_succ hPA, pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem dagNd_83_runsA (np t w a d h pl : A) :
    SubExecA A dagNd_83 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np a (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := dagNd_59_runsA hPA np t w a d h pl
  have h87 := dagNd_81_runsA hPA np (pairC A t w) d h pl (zeroA A) a (zeroA A)
  have h48 := dagNd_47_runsA hPA np (addA A (zeroA A) a) (pairC A t w) d h (zeroA A) pl
    (zeroA A) (addA A (zeroA A) a)
  simp only [pa_zero_add hPA] at h87 h48
  have h88 :
    SubExecA A dagNd_82 (mkRegsA A np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np a (pairC A t w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h87 h48
  exact subExecA_nodeSeqNorm hPA h65 h88

private theorem dagNd_141_runsA (np t w d h pl : A) :
    ∀ a s1 s2 : A, SubExecA A dagNd_141 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w (zeroA A) d h (addA A s1 a) (addA A s2 a) pl) := by
  intro a s1 s2 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun a => ∀ s1 s2 : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w (zeroA A) d h (addA A s1 a) (addA A s2 a) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hs1 : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs2 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w) hm
      (DefinableFun1.const d) (DefinableFun1.const h) hs1 hs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (pa_definableFun1_add_f hs2 hm) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) a s1 s2
  · intro s1' s2'
    rw [pa_add_zero hPA, pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨3, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1' s2'
    have hdec : SubExecA A dagNd_50 (mkRegsA A np t w (succA A m) d h s1' s2' pl) .norm
        (mkRegsA A np t w m d h s1' s2' pl) := by
      rw [← updateRegA_mkRegsA_3 np t w (succA A m) d h s1' s2' pl m]
      exact subExecA_decSucc hPA rfl
    have hinc7 : SubExecA A dagNd_139 (mkRegsA A np t w m d h s1' s2' pl) .norm
        (mkRegsA A np t w m d h s1' (succA A s2') pl) := by
      rw [← updateRegA_mkRegsA_7 np t w m d h s1' s2' pl (succA A s2')]
      exact subExecA_inc hPA ⟨7, by decide⟩ _
    have hinc6 : SubExecA A dagNd_21 (mkRegsA A np t w m d h s1' (succA A s2') pl) (.cont 2)
        (mkRegsA A np t w m d h (succA A s1') (succA A s2') pl) := by
      rw [← updateRegA_mkRegsA_6 np t w m d h s1' (succA A s2') pl (succA A s1')]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h56 : SubExecA A dagNd_140 (mkRegsA A np t w m d h s1' s2' pl) (.cont 1)
        (mkRegsA A np t w m d h (succA A s1') (succA A s2') pl) :=
      subExecA_nodeSeqContEsc hPA hinc7 hinc6
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_50 dagNd_140 3 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_50 dagNd_140 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h56
      (dagSubTree_append_node recordTree dagNd_50 dagNd_140 3 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A s1') (succA A s2')
    rw [pa_succ_add hPA, ← pa_add_succ hPA, pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

open Classical in
private theorem dagNd_144_runsA (np t w a d h s1 s2 pl : A) :
    SubExecA A dagNd_144 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np (if h = s1 then zeroA A else t) w a d (zeroA A) (zeroA A) s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (dagNd_11_runsA hPA np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecA A dagNd_143 (mkRegsA A np t w a d (zeroA A) (zeroA A) s2 pl) .norm
        (mkRegsA A np (zeroA A) w a d (zeroA A) (zeroA A) s2 pl) := by
      rw [← updateRegA_mkRegsA_1 np t w a d (zeroA A) (zeroA A) s2 pl (zeroA A)]
      exact subExecA_clrDec hPA ⟨1, by decide⟩ _
    exact subExecA_nodeSeqNorm hPA h11 hclr
  · rw [ite_eq_right heq]
    exact subExecA_nodeLeftBrk1 ((dagNd_11_runsA hPA np t w a d h s1 s2 pl).2 heq)

private theorem dagNd_146_runsA (np t w a s1 s2 pl : A) :
    ∀ h d : A, SubExecA A dagNd_146 (mkRegsA A np t w a d h s1 s2 pl) .norm
      (mkRegsA A np t w a (zeroA A) (addA A h d) s1 s2 pl) := by
  intro h d pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun d => ∀ h : A, SubReachesRegsA A k₀ tgt
      (mkRegsA A np t w a d h s1 s2 pl)
      (mkRegsA A np t w a (zeroA A) (addA A h d) s1 s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (pa_definableFun1_cFst hPA) (pa_definableFun1_cSnd hPA)
      (DefinableFun1.const s1) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const (zeroA A))
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const s1) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) d h
  · intro h'
    rw [pa_add_zero hPA]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨4, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih h'
    have hdec : SubExecA A dagNd_64 (mkRegsA A np t w a (succA A m) h' s1 s2 pl) .norm
        (mkRegsA A np t w a m h' s1 s2 pl) := by
      rw [← updateRegA_mkRegsA_4 np t w a (succA A m) h' s1 s2 pl m]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A dagNd_27 (mkRegsA A np t w a m h' s1 s2 pl) (.cont 1)
        (mkRegsA A np t w a m (succA A h') s1 s2 pl) := by
      rw [← updateRegA_mkRegsA_5 np t w a m h' s1 s2 pl (succA A h')]
      exact subExecA_incContinue hPA ⟨5, by decide⟩ 1 _
    rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (dagSubTree_append_node recordTree dagNd_64 dagNd_27 2 pref hsub).1
      (dagLocate_subTree_node recordTree dagNd_64 dagNd_27 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (dagSubTree_append_node recordTree dagNd_64 dagNd_27 2 pref hsub).2 hrLoc
      (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
    have ih' := ih (succA A h')
    rw [pa_succ_add hPA, ← pa_add_succ hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

open Classical in
private theorem dagNd_148_runsA (np t w d h a pl : A) :
    SubExecA A dagNd_148 (mkRegsA A np t w (zeroA A) d h a a pl)
      (if a = d then .norm else .brk 1)
      (mkRegsA A np (if a = h then zeroA A else t) w (zeroA A) (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) pl) := by
  have h141a := dagNd_144_runsA hPA np t w (zeroA A) d h a a pl
  have h19 := dagNd_19_runsA hPA np (if h = a then zeroA A else t) w (zeroA A) d (zeroA A) pl
    (zeroA A) (zeroA A) a
  have h143 := dagNd_146_runsA hPA np (if h = a then zeroA A else t) w (zeroA A)
    (addA A (zeroA A) a) (zeroA A) pl (zeroA A) d
  simp only [pa_zero_add hPA] at h19 h143
  have h141 : SubExecA A dagNd_145
      (mkRegsA A np t w (zeroA A) d h a a pl) .norm
      (mkRegsA A np (if h = a then zeroA A else t) w (zeroA A) d (zeroA A) a (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h141a h19
  have hha : (if h = a then zeroA A else t) = (if a = h then zeroA A else t) := by
    by_cases hh : a = h <;> simp [hh, Ne.symm]
  rw [hha] at h141 h143
  have h11 :=
    dagNd_11_runsA hPA np (if a = h then zeroA A else t) w (zeroA A) (zeroA A) d a (zeroA A) pl
  by_cases had : a = d
  · rw [ite_eq_left had]
    exact subExecA_nodeSeqNorm hPA h141 (subExecA_nodeSeqNorm hPA h143 (h11.1 had.symm))
  · rw [ite_eq_right had]
    exact subExecA_nodeSeqBrk hPA (by decide) h141
      (subExecA_nodeSeqBrk hPA (by decide) h143 (h11.2 (Ne.symm had)))

end RecordDAGA

section AxBodyRefl

inductive AxAtom : Type
  | inc1 | p0 | ph | pd | pa | opI | unpH | a7Head | aToT | gate
  deriving DecidableEq, Repr

def dagTreeEq {R : ℕ} : DAGTree R → DAGTree R → Bool
  | .leaf o₁, .leaf o₂ => o₁ == o₂
  | .node n₁ l₁ r₁, .node n₂ l₂ r₂ => (n₁ == n₂) && dagTreeEq l₁ l₂ && dagTreeEq r₁ r₂
  | _, _ => false

theorem dagTreeEq_eq {R : ℕ} {t₁ t₂ : DAGTree R} (h : dagTreeEq t₁ t₂ = true) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf o₁ =>
    cases t₂ with
    | leaf o₂ => simp only [dagTreeEq, beq_iff_eq] at h; rw [h]
    | node _ _ _ => simp [dagTreeEq] at h
  | node n₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [dagTreeEq] at h
    | node n₂ l₂ r₂ =>
      simp only [dagTreeEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ihl h.1.2, ihr h.2]

def parseAxAtoms : DAGTree recordNumRegs → Option (List AxAtom)
  | .leaf op => if op == .inc ⟨1, by decide⟩ then some [.inc1] else none
  | .node n l r =>
    let t := DAGTree.node n l r
    if dagTreeEq t dagNd_59 then some [.p0]
    else if dagTreeEq t dagNd_63 then some [.ph]
    else if dagTreeEq t dagNd_69 then some [.pd]
    else if dagTreeEq t dagNd_83 then some [.pa]
    else if dagTreeEq t dagNd_75 then some [.opI]
    else if dagTreeEq t dagNd_79 then some [.unpH]
    else if dagTreeEq t dagNd_86 then some [.a7Head]
    else if dagTreeEq t dagNd_141 then some [.aToT]
    else if dagTreeEq t dagNd_148 then some [.gate]
    else
      match parseAxAtoms l, parseAxAtoms r with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none

private theorem parseAxAtoms_ne_nil {t : DAGTree recordNumRegs} {xs : List AxAtom}
    (hp : parseAxAtoms t = some xs) : xs ≠ [] := by
  induction t generalizing xs with
  | leaf op =>
    simp only [parseAxAtoms] at hp
    split_ifs at hp
    simp only [Option.some.injEq] at hp; subst hp; simp
  | node n l r ihl ihr =>
    simp only [parseAxAtoms] at hp
    split_ifs at hp
    all_goals
      try (simp only [Option.some.injEq] at hp; subst hp; simp)
    cases hpl : parseAxAtoms l <;> cases hpr : parseAxAtoms r <;>
      simp only [hpl, hpr, Option.some.injEq, reduceCtorEq] at hp
    have := ihl hpl
    subst hp
    intro hnil
    exact this (List.append_eq_nil_iff.mp hnil).1

/-! `C_NEQ + G_B2` axiom-generator chunks (209 tokens -> 232 + 1 = 233 `AxAtom` steps).
Stack order after `axTokensBody`: `[cAxA34_GB2A, cAxA5'SwA, cAxA126_GB2A, cAxA7SwA, cQSwA u h, t]`,
`t' = cAxG_GB2A` (if `a ≠ d2 ∧ a ≠ h2`).
Note: `axTk9 == axTk12` (both evaluate `cHullB_GB2A A a d2`, reusing a single `axTk9_exec` proof!).
-/
private def axTk1 : List AxAtom := [.ph, .pd, .opI, .inc1, .unpH, .pa, .pd, .opI, .a7Head, .pd, .pa,
    .opI, .ph, .pa, .opI, .opI, .opI]
private def axTk2 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI]
private def axTk3 : List AxAtom := [.ph, .pa, .opI, .inc1, .pd, .opI, .inc1, .ph, .pd, .opI, .inc1,
    .pa, .opI, .inc1, .opI]
private def axTk4a : List AxAtom := [.pa, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pd, .opI, .ph,
    .opI, .inc1]
private def axTk4b : List AxAtom := [.pd, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pa, .opI,
    .opI]
private def axTk5 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .pd, .ph, .opI, .inc1, .inc1, .pa,
    .opI, .inc1, .opI]
private def axTk6a : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .pa, .pd, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
private def axTk6b : List AxAtom := [.ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI]
private def axTk6c : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .opI]
private def axTk7 : List AxAtom := [.pa, .pa, .pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1,
    .p0, .inc1, .inc1, .opI, .opI, .ph, .opI, .inc1]
private def axTk8 : List AxAtom := [.pa, .ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
private def axTk9 : List AxAtom := axTk7
private def axTk10 : List AxAtom := [.opI, .pd, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI, .pd,
    .opI, .inc1]
private def axTk11 : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI, .opI, .pa, .opI, .inc1, .opI, .opI, .p0, .inc1, .inc1, .opI, .aToT]

private def axTokensBody : List AxAtom :=
  axTk1 ++ axTk2 ++ axTk3 ++ axTk4a ++ axTk4b ++ axTk5 ++ axTk6a ++ axTk6b ++ axTk6c ++
  axTk7 ++ axTk8 ++ axTk9 ++ axTk10 ++ axTk11

private def axTokensGate : List AxAtom := axTokensBody ++ [.gate]

private theorem parseAxAtoms_dagNd_164 : parseAxAtoms dagNd_164 = some axTokensGate := by
  decide +kernel

end AxBodyRefl

section AxSymArith


private structure AxSymA (A : Type) where
  np : A
  t : A
  stk : List A
  w0 : A
  a : A
  d : A
  h : A
  s1 : A
  s2 : A
  pl : A

private noncomputable def foldStkA {A : Type} [L_arith.Structure A] (w0 : A) : List A → A
  | [] => w0
  | x :: xs => pairC A x (foldStkA w0 xs)

private noncomputable def AxSymA.toRegs {A : Type} [L_arith.Structure A] (s : AxSymA A) :
    Fin recordNumRegs → A :=
  mkRegsA A s.np s.t (foldStkA s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

open Classical in
private noncomputable def axSymStepNormA {A : Type} [L_arith.Structure A]
    (s : AxSymA A) : AxAtom → Option (AxSymA A)
  | .inc1 => some { s with t := addA A s.t (ofNatA A 1) }
  | .p0 =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      some { s with stk := s.t :: s.stk, t := zeroA A }
    else none
  | .ph =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      some { s with stk := s.t :: s.stk, t := s.h }
    else none
  | .pd =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      some { s with stk := s.t :: s.stk, t := s.d }
    else none
  | .pa =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      some { s with stk := s.t :: s.stk, t := s.a }
    else none
  | .opI =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      match s.stk with
      | top :: rest => some { s with t := cISwA A top s.t, stk := rest }
      | [] => none
    else none
  | .unpH =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      some { s with h := addA A s.h (fstC A s.pl), pl := sndC A s.pl }
    else none
  | .a7Head =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      let d' := addA A s.d (fstC A s.pl)
      some { s with d := d', t := cISwA A s.t d', pl := sndC A s.pl }
    else none
  | .aToT =>
    if s.s1 = zeroA A ∧ s.s2 = zeroA A then
      some { s with s1 := s.a, s2 := s.a, a := zeroA A }
    else none
  | .gate => none

open Classical in
private noncomputable def axSymExecA {A : Type} [L_arith.Structure A] :
    List AxAtom → AxSymA A → Option (DAGExit × AxSymA A)
  | [], s => some (.norm, s)
  | [.gate], s =>
    if s.a = zeroA A ∧ s.s1 = s.s2 then
      some (if s.s1 = s.d then .norm else .brk 1, { s with
        t := if s.s1 = s.h then zeroA A else s.t,
        d := zeroA A, h := zeroA A, s1 := zeroA A, s2 := zeroA A })
    else none
  | a :: xs, s => (axSymStepNormA s a).bind fun s' => axSymExecA xs s'

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
private theorem axSymExecA_cons_cons (a b : AxAtom) (xs : List AxAtom) (s : AxSymA A) :
    axSymExecA (a :: b :: xs) s =
      (axSymStepNormA s a).bind fun s' => axSymExecA (b :: xs) s' := by
  cases a <;> rfl

omit hPA in
private theorem axSymExecA_append_split (xs ys : List AxAtom) (hxs : xs ≠ []) (hys : ys ≠ [])
    (s : AxSymA A) (res : DAGExit × AxSymA A)
    (h : axSymExecA (xs ++ ys) s = some res) :
    ∃ smid, axSymExecA xs s = some (.norm, smid) ∧ axSymExecA ys smid = some res := by
  induction xs generalizing s with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' =>
        classical
        simp only [List.singleton_append, axSymExecA, Option.bind_eq_some_iff] at h
        rcases h with ⟨smid, ha, hrest⟩
        refine ⟨smid, ?_, hrest⟩
        cases a <;> simp_all [axSymExecA, axSymStepNormA]
    | cons b xs' =>
      simp only [List.cons_append, axSymExecA, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨s1, ha, hrest⟩
      rcases ih (by simp) s1 hrest with ⟨smid, h1, h2⟩
      exact ⟨smid, ⟨s1, ha, h1⟩, h2⟩

omit hPA in
private theorem axSymExecA_append_norm (xs ys : List AxAtom)
    (hng : xs.all (fun a => a != .gate) = true) (hy2 : 2 ≤ ys.length)
    (s s1 : AxSymA A) (res : DAGExit × AxSymA A)
    (hx : axSymExecA xs s = some (.norm, s1)) (hy : axSymExecA ys s1 = some res) :
    axSymExecA (xs ++ ys) s = some res := by
  induction xs generalizing s with
  | nil =>
    simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl⟩
    exact hy
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hng
    cases xs with
    | nil =>
      rcases ys with _ | ⟨y1, ys'⟩
      · simp at hy2
      · rcases ys' with _ | ⟨y2, ys''⟩
        · simp at hy2
        · cases a
          case gate => exact absurd rfl hng.1
          all_goals
            simp only [List.singleton_append, axSymExecA] at hx ⊢
            rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
            rcases hrest with ⟨_, rfl⟩
            rw [ha, Option.bind_some, ← axSymExecA_cons_cons]
            exact hy
    | cons b xs' =>
      simp only [List.cons_append, axSymExecA] at hx ⊢
      rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
      rw [ha, Option.bind_some]
      exact ih hng.2 s' hrest

omit hPA in
private theorem axSymExecA_append_gate (xs : List AxAtom)
    (hxs : xs ≠ []) (hng : xs.all (fun a => a != .gate) = true) (s s1 : AxSymA A)
    (hx : axSymExecA xs s = some (.norm, s1)) :
    axSymExecA (xs ++ [.gate]) s = axSymExecA [.gate] s1 := by
  induction xs generalizing s with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hng
    cases xs with
    | nil =>
      cases a
      case gate => exact absurd rfl hng.1
      all_goals
        simp only [axSymExecA, List.singleton_append] at hx ⊢
        rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hrest
        rcases hrest with ⟨_, rfl⟩
        simp [ha]
    | cons b xs' =>
      simp only [List.cons_append, axSymExecA] at hx ⊢
      rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
      rw [ha, Option.bind_some]
      exact ih (by simp) hng.2 s' hrest

omit hPA in
private theorem axSymExecA_exit_ne_cont_halt (xs : List AxAtom) (s : AxSymA A)
    (ex : DAGExit) (s' : AxSymA A) (h : axSymExecA xs s = some (ex, s')) :
    (∀ d, ex ≠ .cont d) ∧ (∀ d, ex ≠ .contBrk d) ∧ ex ≠ .halt ∧ (∀ d, ex = .brk d → d = 1) := by
  induction xs generalizing s with
  | nil =>
    simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
      (fun _ hb => by cases hb)⟩
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases a
      case gate =>
        dsimp only [axSymExecA] at h
        by_cases hc0 : s.a = zeroA A ∧ s.s1 = s.s2
        · rw [ite_eq_left hc0] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          by_cases hd : s.s1 = s.d
          · rw [ite_eq_left hd]
            exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
              (fun _ hb => by cases hb)⟩
          · rw [ite_eq_right hd]
            exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
              (fun _ hb => by cases hb; rfl)⟩
        · rw [ite_eq_right hc0] at h; cases h
      all_goals
        simp only [axSymExecA] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h1⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, _⟩
        exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
          (fun _ hb => by cases hb)⟩
    | cons b xs' =>
      rw [axSymExecA_cons_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨s1, _, h1⟩
      exact ih s1 h1

private theorem axSymStepNormA_runs (a : AxAtom) (s s' : AxSymA A)
    (h : axSymStepNormA s a = some s') :
    match a with
    | .inc1 => SubExecA A dagNd_52 s.toRegs .norm s'.toRegs
    | .p0 => SubExecA A dagNd_59 s.toRegs .norm s'.toRegs
    | .ph => SubExecA A dagNd_63 s.toRegs .norm s'.toRegs
    | .pd => SubExecA A dagNd_69 s.toRegs .norm s'.toRegs
    | .pa => SubExecA A dagNd_83 s.toRegs .norm s'.toRegs
    | .opI => SubExecA A dagNd_75 s.toRegs .norm s'.toRegs
    | .unpH => SubExecA A dagNd_79 s.toRegs .norm s'.toRegs
    | .a7Head => SubExecA A dagNd_86 s.toRegs .norm s'.toRegs
    | .aToT => SubExecA A dagNd_141 s.toRegs .norm s'.toRegs
    | .gate => True := by
  cases a
  · simp only [axSymStepNormA, Option.some.injEq] at h; subst h
    dsimp only [AxSymA.toRegs]
    rw [show addA A s.t (ofNatA A 1) = succA A s.t from by
          rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA, pa_add_zero hPA],
        ← updateRegA_mkRegsA_1 s.np s.t (foldStkA s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl
          (succA A s.t)]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_59_runsA hPA np t (foldStkA w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_63_runsA hPA np t (foldStkA w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_69_runsA hPA np t (foldStkA w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_83_runsA hPA np t (foldStkA w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [AxSymA.toRegs, foldStkA, pa_fstC_pairC hPA, pa_sndC_pairC hPA] using
        dagNd_75_runsA hPA np t (pairC A top (foldStkA w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_79_runsA hPA np t (foldStkA w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_86_runsA hPA np t (foldStkA w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = zeroA A ∧ s2 = zeroA A
    · have h0_eq : some (AxSymA.mk np t stk w0 (zeroA A) d h0 a0 a0 pl) = some s' :=
        Eq.trans (ite_eq_left hss).symm h
      rcases Option.some.inj h0_eq with rfl
      rcases hss with ⟨rfl, rfl⟩
      simpa only [AxSymA.toRegs, pa_zero_add hPA] using
        dagNd_141_runsA hPA np t (foldStkA w0 stk) d h0 pl a0 (zeroA A) (zeroA A)
    · exact absurd (Eq.trans (ite_eq_right hss).symm h) (by simp)
  · cases h

private theorem parseAxAtoms_soundA (t : DAGTree recordNumRegs) :
    ∀ (xs : List AxAtom) (s s' : AxSymA A) (ex : DAGExit),
      parseAxAtoms t = some xs →
      axSymExecA xs s = some (ex, s') →
      SubExecA A t s.toRegs ex s'.toRegs := by
  induction t with
  | leaf op =>
    intro xs s s' ex hp hex
    simp only [parseAxAtoms] at hp
    split_ifs at hp with h0
    · simp only [Option.some.injEq] at hp; subst hp
      simp only [beq_iff_eq] at h0; subst h0
      simp only [axSymExecA] at hex
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormA_runs hPA .inc1 s smid ha
  | node n l r ihl ihr =>
    intro xs s s' ex hp hex
    simp only [parseAxAtoms] at hp
    split_ifs at hp with h1 h2 h3 h4 h5 h6 h7 h8 h9
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h1]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .p0 s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h2]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .ph s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h3]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .pd s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h4]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .pa s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h5]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .opI s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h6]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .unpH s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h7]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .a7Head s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h8]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecA, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; exact axSymStepNormA_runs hPA .aToT s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h9]
      rcases s with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [axSymExecA] at hex
      by_cases hok : sa = zeroA A ∧ s1 = s2
      · rw [ite_eq_left hok] at hex
        rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl⟩
        subst hs
        simpa [AxSymA.toRegs] using dagNd_148_runsA hPA np t0 (foldStkA w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at hex
        cases hex
    · cases hpl : parseAxAtoms l <;> cases hpr : parseAxAtoms r <;>
        simp only [hpl, hpr, Option.some.injEq, reduceCtorEq] at hp
      subst hp
      have hneL := parseAxAtoms_ne_nil hpl
      have hneR := parseAxAtoms_ne_nil hpr
      rcases axSymExecA_append_split _ _ hneL hneR s (ex, s') hex with ⟨smid, hL, hR⟩
      have dL := ihl _ s smid .norm hpl hL
      have dR := ihr _ smid s' ex hpr hR
      cases ex with
      | norm => exact subExecA_nodeSeqNorm hPA dL dR
      | brk d =>
        have hd1 : d = 1 := (axSymExecA_exit_ne_cont_halt _ _ _ _ hR).2.2.2 d rfl
        subst hd1
        exact subExecA_nodeSeqBrk hPA (by decide) dL dR
      | cont d => exact absurd rfl ((axSymExecA_exit_ne_cont_halt _ _ _ _ hR).1 d)
      | contBrk d => exact absurd rfl ((axSymExecA_exit_ne_cont_halt _ _ _ _ hR).2.1 d)
      | halt => exact absurd rfl (axSymExecA_exit_ne_cont_halt _ _ _ _ hR).2.2.1

private theorem pa_cIA_add_one (x y : A) : addA A (cISwA A x y) (ofNatA A 1) = cQSwA A y x := by
  simp only [cISwA, cQSwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_cQA_add_one (y x : A) : addA A (cQSwA A y x) (ofNatA A 1) = cMSwA A x y := by
  simp only [cQSwA, cMSwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_cMA_add_one (x y : A) : addA A (cMSwA A x y) (ofNatA A 1) = cESwA A x y := by
  simp only [cMSwA, cESwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_zero_add_two_cFA : addA A (addA A (zeroA A) (ofNatA A 1)) (ofNatA A 1) = cFA A :=
  by
  rw [pa_zero_add hPA, pa_ofNat_add hPA]; rfl

omit hPA in
private theorem eq_self_true {α : Type*} (x : α) : (x = x) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

omit hPA in
private theorem true_and_true : (True ∧ True) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

omit hPA in
private theorem ite_true_self {α : Type*} (t f : α) : (if True then t else f) = t := rfl

private theorem axTk1_exec (np t w a d h pl : A) (stk0 : List A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    axSymExecA axTk1 ⟨np, t, stk0, w, a, d, h, zeroA A, zeroA A, pl⟩ =
      some (.norm, ⟨np, cAxA7SwA A a d2 h2 d, cQSwA A d h :: t :: stk0, w, a, d2, h2,
        zeroA A, zeroA A, p2.2⟩) := by
  dsimp only [axTk1, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA, fstC, sndC,
    unpairC]
  rfl

private theorem axTk2_exec (np t w a d2 h2 p22 : A) (stk1 : List A) :
    axSymExecA axTk2 ⟨np, t, stk1, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cAxA2SwA A d2 h2, t :: stk1, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk2, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some,
    pa_cIA_add_one hPA, pa_cQA_add_one hPA, pa_cMA_add_one hPA, pa_zero_add_two_cFA hPA]
  rfl

private theorem axTk3_exec (np t w a d2 h2 p22 : A) (stk2 : List A) :
    axSymExecA axTk3 ⟨np, t, stk2, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cAxA5'SwA A a d2 h2, t :: stk2, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk3, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA]
  rfl

private theorem axTk4a_exec (np t w a d2 h2 p22 : A) (stk3 : List A) :
    axSymExecA axTk4a ⟨np, t, stk3, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A h2 (cISwA A (cISwA A (cQSwA A h2 a) (cFA A)) d2), t :: stk3,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk4a, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA,
    pa_zero_add_two_cFA hPA]

private theorem axTk4b_exec (np a16l w a d2 h2 p22 : A) (stk4 : List A) :
    axSymExecA axTk4b ⟨np, a16l, stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cISwA A a16l (cISwA A (cISwA A (cQSwA A h2 d2) (cFA A)) a), stk4,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk4b, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA,
    pa_zero_add_two_cFA hPA]

private theorem axTk5_exec (np t w a d2 h2 p22 : A) (stk4 : List A) :
    axSymExecA axTk5 ⟨np, t, stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cVMQSwA A a d2 h2, t :: stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk5, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA, pa_cQA_add_one hPA]
  rfl

private theorem axTk6a_exec (np t w a d2 h2 p22 : A) (stk5 : List A) :
    axSymExecA axTk6a ⟨np, t, stk5, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A a (cISwA A (cMSwA A a h2) (cMSwA A a d2)), t :: stk5,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk6a, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA, pa_cQA_add_one hPA]

private theorem axTk6b_exec (np a3q w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk6b ⟨np, a3q, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm,
        ⟨np, cISwA A a3q (cISwA A (cQSwA A a (cISwA A (cMSwA A h2 a) (cMSwA A d2 a))) (cFA A)),
        stk6,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk6b, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some,
    pa_cIA_add_one hPA, pa_cQA_add_one hPA, pa_zero_add_two_cFA hPA]

private theorem axTk6c_exec (np a34p w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk6c ⟨np, a34p, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cISwA A a34p (cESwA A d2 h2), stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩) :=
        by
  dsimp only [axTk6c, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some,
    pa_cIA_add_one hPA, pa_cQA_add_one hPA, pa_cMA_add_one hPA]

private theorem axTk7_exec (np t w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk7 ⟨np, t, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cHBSwA A a h2, t :: stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk7, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some,
    pa_cIA_add_one hPA, pa_cQA_add_one hPA, pa_zero_add_two_cFA hPA]
  rfl

private theorem axTk8_exec (np t w a d2 h2 p22 : A) (stk7 : List A) :
    axSymExecA axTk8 ⟨np, t, stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cSubQSwA A a d2 h2, a :: t :: stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩) :=
        by
  dsimp only [axTk8, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA, pa_cQA_add_one hPA]
  rfl

private theorem axTk10_exec (np hb subq w a d2 h2 p22 : A) (stk7 : List A) :
    axSymExecA axTk10 ⟨np, hb, subq :: a :: stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A d2 (cISwA A a (cISwA A (cQSwA A d2 (cISwA A subq hb)) (cFA A))),
        stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  dsimp only [axTk10, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some, pa_cIA_add_one hPA,
    pa_zero_add_two_cFA hPA]

private theorem axTk11_exec (np hs hb a34q vmq w a d2 h2 p22 : A) (stk5 : List A) :
    axSymExecA axTk11 ⟨np, hs, hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np,
        cISwA A (cISwA A vmq (cISwA A a34q (cQSwA A a (cISwA A hb (cISwA A (cQSwA A h2 (cISwA A hs
          (cMSwA A a h2))) (cFA A)))))) (cFA A),
        stk5, w, zeroA A, d2, h2, a, a, p22⟩) := by
  dsimp only [axTk11, axSymExecA, axSymStepNormA]
  simp only [true_and_true, ite_true_self, Option.bind_some,
    pa_cIA_add_one hPA, pa_cQA_add_one hPA, pa_zero_add_two_cFA hPA]

open Classical in
private theorem axSymExecA_brk_of_ax (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let stk5 := [cAxA16SwA A a d2 h2, cAxA5'SwA A a d2 h2, cAxA2SwA A d2 h2,
      cAxA7SwA A a d2 h2 d, cQSwA A d h, t]
    let t' := if a = h2 then zeroA A else cAxGSwA A a d2 h2
    axSymExecA axTokensGate ⟨np, t, [], w, a, d, h, zeroA A, zeroA A, pl⟩ =
      some (if a = d2 then .norm else .brk 1, ⟨np, t', stk5, w, zeroA A, zeroA A, zeroA A, zeroA A,
        zeroA A, p2.2⟩) := by
  dsimp only
  set p1 := unpairC A pl
  set p2 := unpairC A p1.2
  set d2 := addA A d p2.1
  set h2 := addA A h p1.1
  let stk1 : List A := [cQSwA A d h, t]
  let stk2 : List A := cAxA7SwA A a d2 h2 d :: stk1
  let stk3 : List A := cAxA2SwA A d2 h2 :: stk2
  let stk4 : List A := cAxA5'SwA A a d2 h2 :: stk3
  let stk5 : List A := cAxA16SwA A a d2 h2 :: stk4
  let a16l := cQSwA A h2 (cISwA A (cISwA A (cQSwA A h2 a) (cFA A)) d2)
  let vmq  := cVMQSwA A a d2 h2
  let a3q  := cQSwA A a (cISwA A (cMSwA A a h2) (cMSwA A a d2))
  let a34p := cISwA A a3q (cISwA A (cQSwA A a (cISwA A (cMSwA A h2 a) (cMSwA A d2 a))) (cFA A))
  let a34q := cA34QSwA A a d2 h2
  let hb   := cHBSwA A a h2
  let subq := cSubQSwA A a d2 h2
  let hs   := cHSSwA A a d2 h2
  let s0  : AxSymA A := ⟨np, t, [], w, a, d, h, zeroA A, zeroA A, pl⟩
  let s1  : AxSymA A := ⟨np, cAxA7SwA A a d2 h2 d, stk1, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s2  : AxSymA A := ⟨np, cAxA2SwA A d2 h2, stk2, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s3  : AxSymA A := ⟨np, cAxA5'SwA A a d2 h2, stk3, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s4a : AxSymA A := ⟨np, a16l, stk4, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s4b : AxSymA A := ⟨np, cAxA16SwA A a d2 h2, stk4, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s5  : AxSymA A := ⟨np, vmq, stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s6a : AxSymA A := ⟨np, a3q, vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s6b : AxSymA A := ⟨np, a34p, vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s6c : AxSymA A := ⟨np, a34q, vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s7  : AxSymA A := ⟨np, hb, a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s8  : AxSymA A := ⟨np, subq, a :: hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A,
    p2.2⟩
  let s9  : AxSymA A := ⟨np, hb, subq :: a :: hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A,
    zeroA A, p2.2⟩
  let s10 : AxSymA A := ⟨np, hs, hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s11 : AxSymA A := ⟨np, cAxGSwA A a d2 h2, stk5, w, zeroA A, d2, h2, a, a, p2.2⟩
  have h1  : axSymExecA axTk1  s0  = some (.norm, s1)  := axTk1_exec hPA np t w a d h pl []
  have h2_ : axSymExecA axTk2  s1  = some (.norm, s2)  :=
    axTk2_exec hPA np (cAxA7SwA A a d2 h2 d) w a d2 h2 p2.2 stk1
  have h3  : axSymExecA axTk3  s2  = some (.norm, s3)  :=
    axTk3_exec hPA np (cAxA2SwA A d2 h2) w a d2 h2 p2.2 stk2
  have h4a : axSymExecA axTk4a s3  = some (.norm, s4a) :=
    axTk4a_exec hPA np (cAxA5'SwA A a d2 h2) w a d2 h2 p2.2 stk3
  have h4b : axSymExecA axTk4b s4a = some (.norm, s4b) :=
    axTk4b_exec hPA np a16l w a d2 h2 p2.2 stk4
  have h5  : axSymExecA axTk5  s4b = some (.norm, s5)  :=
    axTk5_exec hPA np (cAxA16SwA A a d2 h2) w a d2 h2 p2.2 stk4
  have h6a : axSymExecA axTk6a s5  = some (.norm, s6a) := axTk6a_exec hPA np vmq w a d2 h2 p2.2 stk5
  have h6b : axSymExecA axTk6b s6a = some (.norm, s6b) :=
    axTk6b_exec hPA np a3q w a d2 h2 p2.2 (vmq :: stk5)
  have h6c : axSymExecA axTk6c s6b = some (.norm, s6c) :=
    axTk6c_exec hPA np a34p w a d2 h2 p2.2 (vmq :: stk5)
  have h7  : axSymExecA axTk7  s6c = some (.norm, s7)  :=
    axTk7_exec hPA np a34q w a d2 h2 p2.2 (vmq :: stk5)
  have h8  : axSymExecA axTk8  s7  = some (.norm, s8)  :=
    axTk8_exec hPA np hb w a d2 h2 p2.2 (a34q :: vmq :: stk5)
  have h9  : axSymExecA axTk9  s8  = some (.norm, s9)  :=
    axTk7_exec hPA np subq w a d2 h2 p2.2 (a :: hb :: a34q :: vmq :: stk5)
  have h10 : axSymExecA axTk10 s9  = some (.norm, s10) :=
    axTk10_exec hPA np hb subq w a d2 h2 p2.2 (hb :: a34q :: vmq :: stk5)
  have h11 : axSymExecA axTk11 s10 = some (.norm, s11) :=
    axTk11_exec hPA np hs hb a34q vmq w a d2 h2 p2.2 stk5
  have h10_11 := axSymExecA_append_norm axTk10 axTk11 (by decide) (by decide) s9 s10 (.norm,
    s11) h10 h11
  have h9_11  := axSymExecA_append_norm axTk9 _ (by decide) (by decide) s8 s9 _ h9 h10_11
  have h8_11  := axSymExecA_append_norm axTk8 _ (by decide) (by decide) s7 s8 _ h8 h9_11
  have h7_11  := axSymExecA_append_norm axTk7 _ (by decide) (by decide) s6c s7 _ h7 h8_11
  have h6c_11 := axSymExecA_append_norm axTk6c _ (by decide) (by decide) s6b s6c _ h6c h7_11
  have h6b_11 := axSymExecA_append_norm axTk6b _ (by decide) (by decide) s6a s6b _ h6b h6c_11
  have h6a_11 := axSymExecA_append_norm axTk6a _ (by decide) (by decide) s5 s6a _ h6a h6b_11
  have h5_11  := axSymExecA_append_norm axTk5 _ (by decide) (by decide) s4b s5 _ h5 h6a_11
  have h4b_11 := axSymExecA_append_norm axTk4b _ (by decide) (by decide) s4a s4b _ h4b h5_11
  have h4a_11 := axSymExecA_append_norm axTk4a _ (by decide) (by decide) s3 s4a _ h4a h4b_11
  have h3_11  := axSymExecA_append_norm axTk3 _ (by decide) (by decide) s2 s3 _ h3 h4a_11
  have h2_11  := axSymExecA_append_norm axTk2 _ (by decide) (by decide) s1 s2 _ h2_ h3_11
  have hbody  := axSymExecA_append_norm axTk1 _ (by decide) (by decide) s0 s1 _ h1 h2_11
  change axSymExecA axTokensBody s0 = some (.norm, s11) at hbody
  rw [axTokensGate, axSymExecA_append_gate axTokensBody (by decide) (by decide) _ _ hbody]
  dsimp only [axSymExecA, s11, stk5, stk4, stk3, stk2, stk1]
  rw [ite_eq_left ⟨rfl, rfl⟩]

open Classical in
private theorem dagNd_164_runsA (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let mem' := (cStepCmdA A (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A,
      zeroA A⟩
    SubExecA A dagNd_164 (mkRegsA A np t w a d h (zeroA A) (zeroA A) pl)
      (if a = d2 then .norm else .brk 1)
      (mkRegsA A np (if a = h2 then zeroA A else cAxGSwA A a d2 h2) mem'.w (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) (zeroA A) p2.2) := by
  have hex := axSymExecA_brk_of_ax hPA np t w a d h pl
  have hd := parseAxAtoms_soundA hPA dagNd_164 axTokensGate _ _ _
    parseAxAtoms_dagNd_164 hex
  simpa [AxSymA.toRegs, foldStkA, cStepCmdA] using hd

private theorem dagNd_168_runsA (np t w d h pl : A) :
    let p := unpairC A pl
    let mem' := (cStepCmdA A (.mp p.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
    SubExecA A dagNd_168 (mkRegsA A np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np mem'.t mem'.w (zeroA A) mem'.d mem'.h (zeroA A) (zeroA A) p.2) := by
  set x := fstC A pl
  set pl' := sndC A pl
  have h93 := dagNd_86_runsA hPA np t w (zeroA A) d h pl
  have h53 := dagNd_54_runsA hPA np w (zeroA A) (addA A d x) h (zeroA A) pl'
    (cISwA A t (addA A d x)) (zeroA A)
  rw [pa_zero_add hPA] at h53
  have h11 := dagNd_11_runsA hPA np (zeroA A) w (zeroA A) (addA A d x) h
    (cISwA A t (addA A d x)) (zeroA A) pl'
  by_cases heq : h = cISwA A t (addA A d x)
  · have h11' := h11.1 heq
    have h176 : SubExecA A dagNd_166
        (mkRegsA A np (zeroA A) w (zeroA A) (addA A d x) h (cISwA A t (addA A d x))
          (zeroA A) pl') .norm
        (mkRegsA A np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h11' (dagNd_69_runsA hPA np (zeroA A) w (zeroA A) (addA A d x)
        (zeroA A) pl')
    have h177 : SubExecA A dagNd_167
        (mkRegsA A np (cISwA A t (addA A d x)) w (zeroA A) (addA A d x) h (zeroA A)
          (zeroA A) pl') .norm
        (mkRegsA A np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h53 h176
    have h178 : SubExecA A dagNd_168 (mkRegsA A np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
        (mkRegsA A np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h93 h177
    dsimp only [x, pl', fstC, sndC] at heq
    dsimp only [cStepCmdA, fstC, sndC]
    rw [ite_eq_left heq]
    exact h178
  · have h11' := h11.2 heq
    have h176 : SubExecA A dagNd_166
        (mkRegsA A np (zeroA A) w (zeroA A) (addA A d x) h (cISwA A t (addA A d x))
          (zeroA A) pl') .norm
        (mkRegsA A np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeLeftBrk1 h11'
    have h177 : SubExecA A dagNd_167
        (mkRegsA A np (cISwA A t (addA A d x)) w (zeroA A) (addA A d x) h (zeroA A)
          (zeroA A) pl') .norm
        (mkRegsA A np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h53 h176
    have h178 : SubExecA A dagNd_168 (mkRegsA A np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
        (mkRegsA A np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h93 h177
    dsimp only [x, pl', fstC, sndC] at heq
    dsimp only [cStepCmdA, fstC, sndC]
    rw [ite_eq_right heq]
    exact h178

private theorem dagNd_173_runsA (np t w d h pl : A) :
    SubExecA A dagNd_173 (mkRegsA A np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (mkRegsA A np h w (zeroA A) d (addA A t h) (zeroA A) (zeroA A) pl) := by
  have h53 := dagNd_54_runsA hPA np w (zeroA A) d h (zeroA A) pl t (zeroA A)
  have h69 := dagNd_62_runsA hPA np (zeroA A) w (zeroA A) d h t pl
  rw [pa_zero_add hPA] at h53 h69
  exact subExecA_nodeSeqNorm hPA h53 h69

noncomputable def storeToRegsA (A : Type) [L_arith.Structure A] (st : CStoreA A) :
    Fin recordNumRegs → A :=
  mkRegsA A st.np st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A) st.pl

open Classical in
theorem cEnumStep_sim_recordProgA (st : CStoreA A) :
    match cEnumStepA A st with
    | none =>
      ArithRMHalts A (recordTree.toRMProg id) ⟨⟨21, by decide⟩, storeToRegsA A st⟩
    | some st' =>
      ∃ len a b : A,
        ArithRMReaches A (recordTree.toRMProg id) len a b
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩ ⟨⟨21, by decide⟩, storeToRegsA A st'⟩ := by
  have hsub_31 : dagSubTree recordTree [false] = some dagNd_30 := rfl
  have hloc_31 : recordTree.locate [false] 0 = some 0 := rfl
  have htgt_31 : dagExitTarget recordTree [false] .norm = some ⟨21, by decide⟩ := by decide +kernel
  have hsub_50 : dagSubTree recordTree [true, false, false] = some dagNd_49 := rfl
  have hloc_50 : recordTree.locate [true, false, false] 0 = some 21 := rfl
  have htgt_50 : dagExitTarget recordTree [true, false, false] .norm = some ⟨38, by decide⟩ := by
    decide +kernel
  have hsub_181 : dagSubTree recordTree [true, false, true, false] = some dagNd_172 := rfl
  have hloc_181 : recordTree.locate [true, false, true, false] 0 = some 38 := rfl
  have htgt_181_norm : dagExitTarget recordTree [true, false, true, false] .norm =
      some ⟨2618, by decide⟩ := by decide +kernel
  have htgt_181_cont : dagExitTarget recordTree [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide
  have hsub_182 : dagSubTree recordTree [true, false, true, true] = some dagNd_173 := rfl
  have hloc_182 : recordTree.locate [true, false, true, true] 0 = some 2618 := rfl
  have htgt_182_norm : dagExitTarget recordTree [true, false, true, true] .norm =
      some ⟨2625, by decide⟩ := by decide +kernel
  have hsub_36 : dagSubTree recordTree [true, true] = some dagNd_21 := rfl
  have hloc_36 : recordTree.locate [true, true] 0 = some 2625 := rfl
  have htgt_36_cont : dagExitTarget recordTree [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = zeroA A then st.np else subA A st.pl (ofNatA A 1)
  set np' := if st.pl = zeroA A then succA A st.np else st.np
  have h50 := dagNd_49_runsA hPA st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
  rcases h50 [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50 with
    ⟨l50, a50, b50, hr50⟩
  rcases pa_cases hPA (fstC A code) with hc0 | ⟨k, hck⟩
  · have hr50_0 : ArithRMReaches A (recordTree.toRMProg id) l50 a50 b50
        ⟨⟨21, by decide⟩, storeToRegsA A st⟩
        ⟨⟨38, by decide⟩, mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h
          (zeroA A) (zeroA A) (sndC A code)⟩ := by
      rw [hc0] at hr50; exact hr50
    have hdec3 : SubExecA A dagNd_50
        (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code))
        (.brk 1)
        (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code)) :=
      subExecA_decZero hPA ⟨3, by decide⟩ rfl
    have h181 : SubExecA A dagNd_172
        (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code))
        .norm
        (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code)) :=
      subExecA_nodeLeftBrk1 hdec3
    rcases h181 [true, false, true,
      false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨2618, by decide⟩ htgt_181_norm with
      ⟨l181, a181, b181, hr181⟩
    have h182 := dagNd_173_runsA hPA np' st.mem.t st.mem.w st.mem.d st.mem.h (sndC A code)
    rcases h182 [true, false, true,
      true] ⟨2618, by decide⟩ hsub_182 hloc_182 ⟨2625, by decide⟩ htgt_182_norm with
      ⟨l182, a182, b182, hr182⟩
    have h36 : SubExecA A dagNd_21
        (mkRegsA A np' st.mem.h st.mem.w (zeroA A) st.mem.d (addA A st.mem.t st.mem.h)
          (zeroA A) (zeroA A) (sndC A code))
        (.cont 2)
        (mkRegsA A np' st.mem.h st.mem.w (zeroA A) st.mem.d (addA A st.mem.t st.mem.h)
          (ofNatA A 1) (zeroA A) (sndC A code)) := by
      rw [← updateRegA_mkRegsA_6 np' st.mem.h st.mem.w (zeroA A) st.mem.d
        (addA A st.mem.t st.mem.h) (zeroA A) (zeroA A) (sndC A code) (ofNatA A 1)]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    rcases h36 [true, true] ⟨2625, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont with
      ⟨l36, a36, b36, hr36⟩
    rcases arithRMReaches_trans hPA _ hr50_0 hr181 with ⟨aa1, bb1, hra1⟩
    rcases arithRMReaches_trans hPA _ hra1 hr182 with ⟨aa2, bb2, hra2⟩
    rcases arithRMReaches_trans hPA _ hra2 hr36 with ⟨aa3, bb3, hra3⟩
    have h31 := dagNd_30_runsA hPA np' st.mem.h st.mem.w (zeroA A) st.mem.d
      (addA A st.mem.t st.mem.h) (ofNatA A 1) (sndC A code)
    by_cases hsum : addA A st.mem.t st.mem.h = ofNatA A 1
    · have hcstep : cEnumStepA A st = none := by
        have hdec : cDecodeStepA A code = (.shift, sndC A code) := by
          unfold cDecodeStepA; rw [ite_eq_left hc0]
        unfold cEnumStepA cStepPlA
        change (match (match (cDecodeStepA A code).1 with
          | .ax a x y =>
            match cStepCmdA A (.ax a x y) st.mem with
            | none => none
            | some mem' =>
              if a = addA A st.mem.d x then some (sndC A (cDecodeStepA A code).2, ⟨zeroA A, mem'.w,
                fstC A (cDecodeStepA A code).2, zeroA A⟩)
              else some ((cDecodeStepA A code).2, mem')
          | cmd =>
            match cStepCmdA A cmd st.mem with
            | none => none
            | some mem' => some ((cDecodeStepA A code).2, mem')) with
          | none => none
          | some (pl', mem') => (some ⟨np', pl', mem'⟩ : Option (CStoreA A))) = none
        rw [hdec]; simp [cStepCmdA, hsum]
      rw [hcstep]
      rcases h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 with ⟨l31, a31, b31, sk, hr31, hhalt⟩
      rcases arithRMReaches_trans hPA _ hra3 hr31 with ⟨aa4, bb4, hra4⟩
      exact ⟨_, aa4, bb4, sk, hra4, hhalt⟩
    · have hcstep : cEnumStepA A st = some ⟨np', sndC A code,
          ⟨st.mem.h, sndC A st.mem.w, st.mem.d, fstC A st.mem.w⟩⟩ := by
        have hdec : cDecodeStepA A code = (.shift, sndC A code) := by
          unfold cDecodeStepA; rw [ite_eq_left hc0]
        unfold cEnumStepA cStepPlA
        change (match (match (cDecodeStepA A code).1 with
          | .ax a x y =>
            match cStepCmdA A (.ax a x y) st.mem with
            | none => none
            | some mem' =>
              if a = addA A st.mem.d x then some (sndC A (cDecodeStepA A code).2, ⟨zeroA A, mem'.w,
                fstC A (cDecodeStepA A code).2, zeroA A⟩)
              else some ((cDecodeStepA A code).2, mem')
          | cmd =>
            match cStepCmdA A cmd st.mem with
            | none => none
            | some mem' => some ((cDecodeStepA A code).2, mem')) with
          | none => none
          | some (pl', mem') => (some ⟨np', pl', mem'⟩ : Option (CStoreA A))) = _
        rw [hdec]; simp [cStepCmdA, hsum]
      rw [hcstep]
      rcases h31.2 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 ⟨21, by decide⟩ htgt_31 with
        ⟨l31, a31, b31, hr31⟩
      rcases arithRMReaches_trans hPA _ hra3 hr31 with ⟨aa4, bb4, hra4⟩
      exact ⟨_, aa4, bb4, hra4⟩
  · rcases pa_cases hPA k with rfl | ⟨a, rfl⟩
    · have hfc1 : fstC A code = ofNatA A 1 := hck
      have hr50_1 : ArithRMReaches A (recordTree.toRMProg id) l50 a50 b50
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩
          ⟨⟨38, by decide⟩, mkRegsA A np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)⟩ := by
        rw [hfc1] at hr50; exact hr50
      have hdec3a : SubExecA A dagNd_50
          (mkRegsA A np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code)) := by
        rw [← updateRegA_mkRegsA_3 np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h
          (zeroA A) (zeroA A) (sndC A code) (zeroA A)]
        exact subExecA_decSucc hPA rfl
      have h175 : SubExecA A dagNd_165
          (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code)) :=
        subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨3, by decide⟩ rfl)
      set mem_mp := (cStepCmdA A (.mp (fstC A (sndC A code))) st.mem).getD
        ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
      have h178 := dagNd_168_runsA hPA np' st.mem.t st.mem.w st.mem.d st.mem.h (sndC A code)
      have h179 : SubExecA A dagNd_169
          (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (mkRegsA A np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqNorm hPA h175 h178
      have h180 : SubExecA A dagNd_171
          (mkRegsA A np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          (.cont 2)
          (mkRegsA A np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqContEsc hPA h179 (subExecA_continueTo hPA 3 _)
      have h181 : SubExecA A dagNd_172
          (mkRegsA A np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          (.cont 1)
          (mkRegsA A np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqContEsc hPA hdec3a h180
      rcases h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
        ⟨l181, a181, b181, hr181⟩
      rcases arithRMReaches_trans hPA _ hr50_1 hr181 with ⟨aa, bb, hra⟩
      have hmp : cEnumStepA A st = some ⟨np', sndC A (sndC A code), mem_mp⟩ := by
        have hdec : cDecodeStepA A code = (.mp (fstC A (sndC A code)), sndC A (sndC A code)) := by
          have hfc0 : fstC A code ≠ zeroA A := by
            rw [hfc1]; exact pa_succ_ne_zero hPA (zeroA A)
          unfold cDecodeStepA
          rw [ite_eq_right hfc0, ite_eq_left hfc1]
        unfold cEnumStepA cStepPlA
        change (match (match (cDecodeStepA A code).1 with
          | .ax a x y =>
            match cStepCmdA A (.ax a x y) st.mem with
            | none => none
            | some mem' =>
              if a = addA A st.mem.d x then some (sndC A (cDecodeStepA A code).2, ⟨zeroA A, mem'.w,
                fstC A (cDecodeStepA A code).2, zeroA A⟩)
              else some ((cDecodeStepA A code).2, mem')
          | cmd =>
            match cStepCmdA A cmd st.mem with
            | none => none
            | some mem' => some ((cDecodeStepA A code).2, mem')) with
          | none => none
          | some (pl', mem') => (some ⟨np', pl', mem'⟩ : Option (CStoreA A))) = _
        rw [hdec]; dsimp only [mem_mp, cStepCmdA]; split_ifs <;> rfl
      rw [hmp]
      exact ⟨_, aa, bb, hra⟩
    · have ha_sub : subA A (fstC A code) (ofNatA A 2) = a := by
        apply pa_sub_eq_of_add_eq hPA
        rw [hck, show ofNatA A 2 = succA A (ofNatA A 1) from rfl, pa_succ_add hPA,
          show ofNatA A 1 = succA A (zeroA A) from rfl, pa_succ_add hPA, pa_zero_add hPA]
      have hr50_a : ArithRMReaches A (recordTree.toRMProg id) l50 a50 b50
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩
          ⟨⟨38, by decide⟩, mkRegsA A np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)⟩ := by
        rw [hck] at hr50; exact hr50
      have hdec3a : SubExecA A dagNd_50
          (mkRegsA A np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code))
          .norm
          (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)) := by
        rw [← updateRegA_mkRegsA_3 np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
          (zeroA A) (zeroA A) (sndC A code) (succA A a)]
        exact subExecA_decSucc hPA rfl
      have hdec3b : SubExecA A dagNd_50
          (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code))
          .norm
          (mkRegsA A np' st.mem.t st.mem.w a st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)) := by
        rw [← updateRegA_mkRegsA_3 np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
          (zeroA A) (zeroA A) (sndC A code) a]
        exact subExecA_decSucc hPA rfl
      set mem_ax :=
        (cStepCmdA A (.ax a (fstC A (sndC A (sndC A code))) (fstC A (sndC A code))) st.mem).getD
        ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
      set rest := sndC A (sndC A (sndC A code))
      have hne0 : fstC A code ≠ zeroA A := by rw [hck]; exact pa_succ_ne_zero hPA _
      have hne1 : fstC A code ≠ ofNatA A 1 := by
        intro heq1
        rw [hck, show ofNatA A 1 = succA A (zeroA A) from rfl] at heq1
        exact pa_succ_ne_zero hPA a (pa_succ_inj hPA heq1)
      have hdec :
        cDecodeStepA A code = (.ax a (fstC A (sndC A (sndC A code))) (fstC A (sndC A code)),
        rest) := by
        unfold cDecodeStepA; rw [ite_eq_right hne0, ite_eq_right hne1, ha_sub]
      have h174 := dagNd_164_runsA hPA np' st.mem.t st.mem.w a st.mem.d st.mem.h (sndC A code)
      by_cases had : a = addA A st.mem.d (fstC A (sndC A (sndC A code)))
      · set t_mid := if a = addA A st.mem.h (fstC A (sndC A code)) then zeroA A
          else
            cAxGSwA A a (addA A st.mem.d (fstC A (sndC A (sndC A code)))) (addA A st.mem.h
            (fstC A (sndC A code)))
        have h174' : SubExecA A dagNd_164
            (mkRegsA A np' st.mem.t st.mem.w a st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (mkRegsA A np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) rest) :=
              by
          have hex :
            (if a = addA A st.mem.d (fstC A (sndC A (sndC A code))) then (DAGExit.norm : DAGExit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecA A dagNd_165
            (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (mkRegsA A np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) rest) :=
          subExecA_nodeSeqNorm hPA hdec3b h174'
        have hmp_ne : ∀ v : A, zeroA A ≠ cISwA A t_mid v := by
          intro v heq
          unfold cISwA at heq
          rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, pa_add_succ hPA] at heq
          exact pa_succ_ne_zero hPA _ heq.symm
        have h168_raw := dagNd_168_runsA hPA np' t_mid mem_ax.w (zeroA A) (zeroA A) rest
        have h168 : SubExecA A dagNd_168
            (mkRegsA A np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A)
              (zeroA A) rest) .norm
            (mkRegsA A np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) := by
          simpa [cStepCmdA, hmp_ne, pa_zero_add hPA, unpairC, fstC, sndC] using h168_raw
        have h179 : SubExecA A dagNd_169
            (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (mkRegsA A np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqNorm hPA h165 h168
        have h180 : SubExecA A dagNd_171
            (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.cont 2)
            (mkRegsA A np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqContEsc hPA h179 (subExecA_continueTo hPA 3 _)
        have h181 : SubExecA A dagNd_172
            (mkRegsA A np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h (zeroA A)
              (zeroA A) (sndC A code)) (.cont 1)
            (mkRegsA A np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqContEsc hPA hdec3a h180
        rcases h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
          ⟨l181, a181, b181, hr181⟩
        rcases arithRMReaches_trans hPA _ hr50_a hr181 with ⟨aa, bb, hra⟩
        have hax : cEnumStepA A st = some ⟨np', sndC A rest, ⟨zeroA A, mem_ax.w, fstC A rest,
          zeroA A⟩⟩ := by
          unfold cEnumStepA cStepPlA
          change (match (match (cDecodeStepA A code).1 with
            | .ax a x y =>
              match cStepCmdA A (.ax a x y) st.mem with
              | none => none
              | some mem' =>
                if a = addA A st.mem.d x then some (sndC A (cDecodeStepA A code).2,
                  ⟨zeroA A, mem'.w, fstC A (cDecodeStepA A code).2, zeroA A⟩)
                else some ((cDecodeStepA A code).2, mem')
            | cmd =>
              match cStepCmdA A cmd st.mem with
              | none => none
              | some mem' => some ((cDecodeStepA A code).2, mem')) with
            | none => none
            | some (pl', mem') => (some ⟨np', pl', mem'⟩ : Option (CStoreA A))) = _
          rw [hdec]; dsimp only [mem_ax, cStepCmdA]; rw [ite_eq_left had]; rfl
        rw [hax]
        exact ⟨_, aa, bb, hra⟩
      · have ht_eq : (if a = addA A st.mem.h (fstC A (sndC A code)) then zeroA A
            else cAxGSwA A a (addA A st.mem.d (fstC A (sndC A (sndC A code)))) (addA A st.mem.h
              (fstC A (sndC A code)))) = mem_ax.t := by
          dsimp only [mem_ax, cStepCmdA, Option.getD_some]
          by_cases hah : a = addA A st.mem.h (fstC A (sndC A code)) <;> simp [had, hah]
        have hmd : mem_ax.d = zeroA A := rfl
        have hmh : mem_ax.h = zeroA A := rfl
        have h174' : SubExecA A dagNd_164
            (mkRegsA A np' st.mem.t st.mem.w a st.mem.d st.mem.h (zeroA A) (zeroA A) (sndC A code))
              (.brk 1)
            (mkRegsA A np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) := by
          have hex :
            (if a = addA A st.mem.d (fstC A (sndC A (sndC A code))) then (DAGExit.norm : DAGExit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h175 : SubExecA A dagNd_165
            (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.brk 1)
            (mkRegsA A np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqBrk hPA (by decide) hdec3b h174'
        have h179 : SubExecA A dagNd_169
            (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (mkRegsA A np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeLeftBrk1 h175
        have h180 : SubExecA A dagNd_171
            (mkRegsA A np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.cont 2)
            (mkRegsA A np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqContEsc hPA h179 (subExecA_continueTo hPA 3 _)
        have h181 : SubExecA A dagNd_172
            (mkRegsA A np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h (zeroA A)
              (zeroA A) (sndC A code)) (.cont 1)
            (mkRegsA A np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqContEsc hPA hdec3a h180
        rcases h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
          ⟨l181, a181, b181, hr181⟩
        rcases arithRMReaches_trans hPA _ hr50_a hr181 with ⟨aa, bb, hra⟩
        have hax : cEnumStepA A st = some ⟨np', rest, mem_ax⟩ := by
          unfold cEnumStepA cStepPlA
          change (match (match (cDecodeStepA A code).1 with
            | .ax a x y =>
              match cStepCmdA A (.ax a x y) st.mem with
              | none => none
              | some mem' =>
                if a = addA A st.mem.d x then some (sndC A (cDecodeStepA A code).2,
                  ⟨zeroA A, mem'.w, fstC A (cDecodeStepA A code).2, zeroA A⟩)
                else some ((cDecodeStepA A code).2, mem')
            | cmd =>
              match cStepCmdA A cmd st.mem with
              | none => none
              | some mem' => some ((cDecodeStepA A code).2, mem')) with
            | none => none
            | some (pl', mem') => (some ⟨np', pl', mem'⟩ : Option (CStoreA A))) = _
          rw [hdec]; dsimp only [mem_ax, cStepCmdA]; rw [ite_eq_right had]; rfl
        rw [hax]
        exact ⟨_, aa, bb, hra⟩

omit hPA in
private theorem arithRecordCanonicalState_eq_storeToRegsA :
    arithRecordCanonicalState A =
      ⟨(⟨21, by decide⟩ : Fin recordTree.size).cast recordTree_size,
        storeToRegsA A (cInitStoreA A)⟩ := by
  cases h : arithRecordCanonicalState A with
  | mk pc regs =>
    have hpc : pc = (⟨21, by decide⟩ : Fin recordTree.size).cast recordTree_size := by
      have := congrArg ArithRMState.pc h
      simpa [arithRecordCanonicalState, ArithRMState.ofNat, recordCanonicalState] using this.symm
    have hregs : regs = storeToRegsA A (cInitStoreA A) := by
      have := congrArg ArithRMState.regs h
      have h' : regs = fun i => ofNatA A (recordCanonicalState.regs i) := by
        simpa [arithRecordCanonicalState, ArithRMState.ofNat] using this.symm
      rw [h']
      funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
    rw [hpc, hregs]

private theorem pa_definableFun1_beta_left' (a b : A) :
    DefinableFun1 A (fun i => betaA A a b i) :=
  DefinableFun1.app2 (g := modA A) (pa_definableFun2_mod hPA) (DefinableFun1.const a)
    (DefinableFun1.comp DefinableFun1.succ
      (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))

private theorem subReaches22_iff (st₁ st₂ : CStoreA A) :
    SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
      (storeToRegsA A st₁) (storeToRegsA A st₂) ↔
      ∃ len a b : A, ArithRMReaches A (recordTree.toRMProg id) len a b
        ⟨⟨21, by decide⟩, storeToRegsA A st₁⟩ ⟨⟨21, by decide⟩, storeToRegsA A st₂⟩ :=
  subReachesRegsA_iff hPA

set_option maxHeartbeats 600000 in
-- large proof term elaboration
theorem arithRMHalts_of_cEnumHaltsA (hc : ArithCEnumHalts A) :
    ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A) := by
  rcases hc with ⟨k, a, b, stₖ, ⟨h0, hsteps, hk⟩, hnone⟩
  have hP : Definable1 A (fun i => leA A i k →
      SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
        (storeToRegsA A (cInitStoreA A)) (storeToRegsA A (decodeCStoreA A (betaA A a b i)))) := by
    have hfi : DefinableFun1 A (fun i => i) := DefinableFun1.id
    have hle : Definable1 A (fun i => leA A i k) :=
      Definable1.le_funs hfi (DefinableFun1.const k)
    let fbi : A → A := fun i => betaA A a b i
    let fnp : A → A := fun i => cFstA A (fbi i)
    let fpl : A → A := fun i => cFstA A (cSndA A (fbi i))
    let fm : A → A := fun i => cSndA A (cSndA A (fbi i))
    let ft : A → A := fun i => cFstA A (fm i)
    let fw : A → A := fun i => cFstA A (cSndA A (fm i))
    let fd : A → A := fun i => cFstA A (cSndA A (cSndA A (fm i)))
    let fh : A → A := fun i => cSndA A (cSndA A (cSndA A (fm i)))
    have hbi : DefinableFun1 A fbi := pa_definableFun1_beta_left' hPA a b
    have hnp : DefinableFun1 A fnp := (pa_definableFun1_cFst hPA).comp hbi
    have hpl : DefinableFun1 A fpl :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hbi)
    have hm : DefinableFun1 A fm :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hbi)
    have ht : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp hm
    have hw : DefinableFun1 A fw :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hm)
    have hd : DefinableFun1 A fd :=
      (pa_definableFun1_cFst hPA).comp
        ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
    have hh : DefinableFun1 A fh :=
      (pa_definableFun1_cSnd hPA).comp
        ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
    have hst_code : DefinableFun1 A (fun i =>
        cPairA A (ofNatA A 21) (packFinA A (storeToRegsA A (decodeCStoreA A (betaA A a b i))))) :=
          by
      have heq : (fun i => cPairA A (ofNatA A 21)
            (packFinA A (storeToRegsA A (decodeCStoreA A (betaA A a b i))))) =
          (fun i => cPairA A (ofNatA A 21) (mkRegsCodeA A (fnp i) (ft i) (fw i) (zeroA A)
            (fd i) (fh i) (zeroA A) (zeroA A) (fpl i))) := by
        funext i
        dsimp only [storeToRegsA, decodeCStoreA, decodeCMemA, fnp, ft, fw, fd, hh, fm, fpl, fbi]
        rw [packFinA_mkRegsA]
      rw [heq]
      exact pa_definableFun1_cPairA_f' hPA (DefinableFun1.const _)
        (pa_definableFun1_cPairA_f' hPA hnp (pa_definableFun1_cPairA_f' hPA ht
          (pa_definableFun1_cPairA_f' hPA hw (pa_definableFun1_cPairA_f' hPA
            (DefinableFun1.const (zeroA A)) (pa_definableFun1_cPairA_f' hPA hd
              (pa_definableFun1_cPairA_f' hPA hh (pa_definableFun1_cPairA_f' hPA
                (DefinableFun1.const (zeroA A)) (pa_definableFun1_cPairA_f' hPA
                  (DefinableFun1.const (zeroA A)) (pa_definableFun1_cPairA_f' hPA hpl
                    (DefinableFun1.const (zeroA A)))))))))))
    exact hle.imp (Definable1.comp2 (pa_definable2_arithRMReachesExists hPA
      (recordTree.toRMProg id))
      (DefinableFun1.const _) hst_code)
  have hreach_k : SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
      (storeToRegsA A (cInitStoreA A)) (storeToRegsA A stₖ) := by
    have hind := (pa_induction hPA hP ?_ ?_) k (pa_le_refl hPA k)
    · simpa only [hk, pa_decodeCStoreA_encode hPA] using hind
    · intro _
      rw [h0, pa_decodeCStoreA_encode hPA]
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeRMStateA A (⟨(⟨21, by decide⟩ : Fin recordTree.size),
            storeToRegsA A (cInitStoreA A)⟩ :
            ArithRMState A recordNumRegs recordTree.size)) with ⟨a₀, b₀, _, h0'⟩
      exact (subReaches22_iff hPA (cInitStoreA A) (cInitStoreA A)).mpr
        ⟨zeroA A, a₀, b₀, h0', (fun i hi => absurd hi (pa_not_lt_zero hPA i)), h0'⟩
    · intro m ih hm_le
      have hm_lt : ltA A m k := by
        rcases hm_le with ⟨d, hd⟩
        exact ⟨d, by rw [pa_add_succ hPA, ← pa_succ_add hPA, hd]⟩
      have hm_le' : leA A m k := by
        rcases hm_le with ⟨d, hd⟩
        exact ⟨succA A d, by rw [pa_add_succ hPA, ← pa_succ_add hPA, hd]⟩
      rcases (subReaches22_iff hPA (cInitStoreA A) (decodeCStoreA A (betaA A a b m))).mp
          (ih hm_le') with ⟨l1, a1, b1, hr1⟩
      have hstep := hsteps m hm_lt
      have hsim := cEnumStep_sim_recordProgA hPA (decodeCStoreA A (betaA A a b m))
      have hce : cEnumStepA A (decodeCStoreA A (betaA A a b m)) =
          some (decodeCStoreA A (betaA A a b (succA A m))) := by
        simpa only [ArithCEnumStepCode, pa_decodeCStoreA_encode hPA] using hstep
      rw [hce] at hsim
      rcases hsim with ⟨l2, a2, b2, hr2⟩
      rcases arithRMReaches_trans hPA _ hr1 hr2 with ⟨aa, bb, hra⟩
      exact (subReaches22_iff hPA (cInitStoreA A) (decodeCStoreA A (betaA A a b (succA A m)))).mpr
        ⟨addA A l1 l2, aa, bb, hra⟩
  rcases (subReaches22_iff hPA (cInitStoreA A) stₖ).mp hreach_k with ⟨l_all, a_all, b_all, hr_all⟩
  have hsim_none := cEnumStep_sim_recordProgA hPA stₖ
  rw [hnone] at hsim_none
  rcases hsim_none with ⟨l_end, a_end, b_end, sk, hr_end, hhalt⟩
  rcases arithRMReaches_trans hPA _ hr_all hr_end with ⟨aa, bb, hfin⟩
  have htree_halts : ArithRMHalts A (recordTree.toRMProg id)
      ⟨⟨21, by decide⟩, storeToRegsA A (cInitStoreA A)⟩ :=
    ⟨addA A l_all l_end, aa, bb, sk, hfin, hhalt⟩
  rw [arithRecordCanonicalState_eq_storeToRegsA]
  exact arithRMHalts_recordLogicalProg_of_treeProg htree_halts

set_option maxHeartbeats 400000 in
-- large proof term elaboration
/-- **End-to-End Arithmetic Proof-to-Halting Theorem (`CInconsistentA A → A ⊨ sigma1Halts
recordMachine`)**
for any first-order model `A ⊨ PA`. -/
theorem sigma1Halts_of_cInconsistentA (hinc : CInconsistentA A) :
    A ⊨ sigma1Halts recordMachine :=
  recordMachine_sigma1Halts_of_rmHalts hPA
    (arithRMHalts_of_cEnumHaltsA hPA (cEnumHaltsA_of_cInconsistentA hPA hinc))

end AxSymArith

end ZfcIndependentTm.Sigma1
