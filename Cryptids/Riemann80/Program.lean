/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann80.VM
public import Cryptids.Semantics.Riemann120.Program

/-!
# 5-Register Shunia Program Verification for `riemann_80` (`Cryptids.Riemann80.Program`)

Proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`) that our
91-site logical 5-register program `shuniaLogicalProg` implements Shunia's
`ShuniaCounterexample(n)` search:

1. `stage_spec`: one stage from `stageState M` (`n = M + 2`) computes `shuniaProd n - 1`,
   `shuniaDeficit n`, `quarterClock (n - 1)`, and halts iff `ShuniaCounterexample (M + 2)`,
   otherwise advancing to `stageState (M + 1)`.
2. `rmHalts_stage5_iff_exists_counterexample`:
   `RMHalts shuniaLogicalProg (stageState 5) ↔ ∃ M : ℕ, Riemann120.ShuniaCounterexample (M + 2)`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann80.Program

open ZfcIndependentTm
open ZfcIndependentTm.VMCorrectness
open ConjectureMachines.Riemann80
open ConjectureMachines.Riemann120
  (shuniaProd offsetDigits shuniaDeficit quarterClock ShuniaCounterexample)
open ConjectureMachines.Riemann120.Layer2
  (shuniaProd_pos shuniaProd_step shuniaCounterexample_iff_sub_pos)

/-! ## 1. 5-Register State Helpers & Multi-Step Combinators -/

/-- Construct a 5-register vector `[m, j, x, f, v]`. -/
def mkR (m j x f v : ℕ) : Fin numRegs → ℕ
  | ⟨0, _⟩ => m
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => x
  | ⟨3, _⟩ => f
  | ⟨4, _⟩ => v

/-- Construct an RM state at program counter `pc` with registers `[m, j, x, f, v]`. -/
def mkS (pc : ℕ) (m j x f v : ℕ) (h : pc < progLen := by decide) :
    RMState numRegs progLen :=
  ⟨⟨pc, h⟩, mkR m j x f v⟩

private theorem mkS_pc_eq {pc₁ pc₂ : ℕ} (heq : pc₁ = pc₂) (m j x f v : ℕ)
    (h₁ : pc₁ < progLen) (h₂ : pc₂ < progLen) :
    mkS pc₁ m j x f v h₁ = mkS pc₂ m j x f v h₂ := by
  subst heq; rfl

private theorem stageState_eq (M : ℕ) : stageState M = mkS 90 0 0 0 M 0 := by
  unfold stageState mkS
  congr 1
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem updateReg_0 (m j x f v a : ℕ) :
    updateReg (mkR m j x f v) ⟨0, by decide⟩ a = mkR a j x f v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem updateReg_1 (m j x f v a : ℕ) :
    updateReg (mkR m j x f v) ⟨1, by decide⟩ a = mkR m a x f v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem updateReg_2 (m j x f v a : ℕ) :
    updateReg (mkR m j x f v) ⟨2, by decide⟩ a = mkR m j a f v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem updateReg_3 (m j x f v a : ℕ) :
    updateReg (mkR m j x f v) ⟨3, by decide⟩ a = mkR m j x a v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem updateReg_4 (m j x f v a : ℕ) :
    updateReg (mkR m j x f v) ⟨4, by decide⟩ a = mkR m j x f a := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem rmSteps_add (k₁ k₂ : ℕ) (s₁ s₂ s₃ : RMState numRegs progLen)
    (h₁ : rmSteps shuniaLogicalProg k₁ s₁ = some s₂)
    (h₂ : rmSteps shuniaLogicalProg k₂ s₂ = some s₃) :
    rmSteps shuniaLogicalProg (k₁ + k₂) s₁ = some s₃ := by
  induction k₁ generalizing s₁ with
  | zero =>
    simp only [rmSteps, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | succ k₁ ih =>
    rw [Nat.succ_add]
    unfold rmSteps at h₁ ⊢
    cases hs : rmStep shuniaLogicalProg s₁ with
    | none => simp [hs] at h₁
    | some sm =>
      simp only [hs] at h₁ ⊢
      exact ih sm h₁

/-- Positive-step deterministic reachability in `shuniaLogicalProg`. -/
def RMEval (s₁ s₂ : RMState numRegs progLen) : Prop :=
  ∃ k : ℕ, 0 < k ∧ rmSteps shuniaLogicalProg k s₁ = some s₂

private theorem RMEval.single {s₁ s₂ : RMState numRegs progLen}
    (h : rmStep shuniaLogicalProg s₁ = some s₂) : RMEval s₁ s₂ :=
  ⟨1, Nat.zero_lt_one, by simp [rmSteps, h]⟩

private theorem RMEval.trans {s₁ s₂ s₃ : RMState numRegs progLen}
    (h₁ : RMEval s₁ s₂) (h₂ : RMEval s₂ s₃) : RMEval s₁ s₃ := by
  rcases h₁ with ⟨k₁, hk₁, hs₁⟩
  rcases h₂ with ⟨k₂, hk₂, hs₂⟩
  exact ⟨k₁ + k₂, by omega, rmSteps_add k₁ k₂ s₁ s₂ s₃ hs₁ hs₂⟩

private theorem RMEval.halts_iff {s₁ s₂ : RMState numRegs progLen}
    (h : RMEval s₁ s₂) : RMHalts shuniaLogicalProg s₁ ↔ RMHalts shuniaLogicalProg s₂ := by
  rcases h with ⟨_, _, hs⟩
  exact rmHalts_of_steps hs

private theorem step_jmp (pc tgt : ℕ) (hpc : pc < progLen := by decide)
    (htgt : tgt < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .jmp ⟨tgt, htgt⟩ := by decide) (m j x f v : ℕ) :
    RMEval (mkS pc m j x f v hpc) (mkS tgt m j x f v htgt) :=
  RMEval.single (by simp [rmStep, mkS, hi])

private theorem step_inc0 (pc nxt : ℕ) (hpc : pc < progLen := by decide)
    (hnxt : nxt < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .inc ⟨0, by decide⟩ ⟨nxt, hnxt⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x f v hpc) (mkS nxt (m + 1) j x f v hnxt) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nxt, hnxt⟩, updateReg (mkR m j x f v) ⟨0, by decide⟩ (m + 1)⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_0])

private theorem step_inc1 (pc nxt : ℕ) (hpc : pc < progLen := by decide)
    (hnxt : nxt < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .inc ⟨1, by decide⟩ ⟨nxt, hnxt⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x f v hpc) (mkS nxt m (j + 1) x f v hnxt) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nxt, hnxt⟩, updateReg (mkR m j x f v) ⟨1, by decide⟩ (j + 1)⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_1])

private theorem step_inc2 (pc nxt : ℕ) (hpc : pc < progLen := by decide)
    (hnxt : nxt < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .inc ⟨2, by decide⟩ ⟨nxt, hnxt⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x f v hpc) (mkS nxt m j (x + 1) f v hnxt) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nxt, hnxt⟩, updateReg (mkR m j x f v) ⟨2, by decide⟩ (x + 1)⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_2])

private theorem step_inc3 (pc nxt : ℕ) (hpc : pc < progLen := by decide)
    (hnxt : nxt < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .inc ⟨3, by decide⟩ ⟨nxt, hnxt⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x f v hpc) (mkS nxt m j x (f + 1) v hnxt) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nxt, hnxt⟩, updateReg (mkR m j x f v) ⟨3, by decide⟩ (f + 1)⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_3])

private theorem step_inc4 (pc nxt : ℕ) (hpc : pc < progLen := by decide)
    (hnxt : nxt < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .inc ⟨4, by decide⟩ ⟨nxt, hnxt⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x f v hpc) (mkS nxt m j x f (v + 1) hnxt) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nxt, hnxt⟩, updateReg (mkR m j x f v) ⟨4, by decide⟩ (v + 1)⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_4])

private theorem step_dec0_z (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨0, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (j x f v : ℕ) :
    RMEval (mkS pc 0 j x f v hpc) (mkS z 0 j x f v hz) :=
  RMEval.single (by simp [rmStep, mkS, hi, mkR])

private theorem step_dec0_s (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨0, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc (m + 1) j x f v hpc) (mkS nz m j x f v hnz) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nz, hnz⟩, updateReg (mkR (m + 1) j x f v) ⟨0, by decide⟩ m⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_0])

private theorem step_dec1_z (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨1, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m x f v : ℕ) :
    RMEval (mkS pc m 0 x f v hpc) (mkS z m 0 x f v hz) :=
  RMEval.single (by simp [rmStep, mkS, hi, mkR])

private theorem step_dec1_s (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨1, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m (j + 1) x f v hpc) (mkS nz m j x f v hnz) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nz, hnz⟩, updateReg (mkR m (j + 1) x f v) ⟨1, by decide⟩ j⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_1])

private theorem step_dec2_z (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨2, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j f v : ℕ) :
    RMEval (mkS pc m j 0 f v hpc) (mkS z m j 0 f v hz) :=
  RMEval.single (by simp [rmStep, mkS, hi, mkR])

private theorem step_dec2_s (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨2, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j (x + 1) f v hpc) (mkS nz m j x f v hnz) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nz, hnz⟩, updateReg (mkR m j (x + 1) f v) ⟨2, by decide⟩ x⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_2])

private theorem step_dec3_z (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨3, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x v : ℕ) :
    RMEval (mkS pc m j x 0 v hpc) (mkS z m j x 0 v hz) :=
  RMEval.single (by simp [rmStep, mkS, hi, mkR])

private theorem step_dec3_s (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨3, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x (f + 1) v hpc) (mkS nz m j x f v hnz) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nz, hnz⟩, updateReg (mkR m j x (f + 1) v) ⟨3, by decide⟩ f⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_3])

private theorem step_dec4_z (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨4, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x f : ℕ) :
    RMEval (mkS pc m j x f 0 hpc) (mkS z m j x f 0 hz) :=
  RMEval.single (by simp [rmStep, mkS, hi, mkR])

private theorem step_dec4_s (pc z nz : ℕ) (hpc : pc < progLen := by decide)
    (hz : z < progLen := by decide) (hnz : nz < progLen := by decide)
    (hi : shuniaLogicalProg ⟨pc, hpc⟩ = .decNZ ⟨4, by decide⟩ ⟨z, hz⟩ ⟨nz, hnz⟩ := by decide)
    (m j x f v : ℕ) :
    RMEval (mkS pc m j x f (v + 1) hpc) (mkS nz m j x f v hnz) :=
  RMEval.single (by
    unfold rmStep mkS; dsimp only; rw [hi]; dsimp only
    change some (⟨⟨nz, hnz⟩, updateReg (mkR m j x f (v + 1)) ⟨4, by decide⟩ v⟩ :
      RMState numRegs progLen) = _
    rw [updateReg_4])

/-! ## 2. Parametric Subroutine Specifications -/

private theorem eval_move_j_v {a : ℕ} (ha : a < progLen) (ha1 : a + 1 < progLen)
    (ha2 : a + 2 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨4, by decide⟩ ⟨a, ha⟩)
    (m j x f v : ℕ) :
    RMEval (mkS a m j x f v ha) (mkS (a + 2) m 0 x f (v + j) ha2) := by
  induction j generalizing v with
  | zero => simpa using step_dec1_z a (a + 2) (a + 1) ha ha2 ha1 h0 m x f v
  | succ j ih =>
    have hstep := (step_dec1_s a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f v).trans
      (step_inc4 (a + 1) a ha1 ha h1 m j x f v)
    have hr := ih (v + 1)
    have hv : v + 1 + j = v + (j + 1) := by omega
    rw [hv] at hr
    exact hstep.trans hr

private theorem eval_move_m_x {a : ℕ} (ha : a < progLen) (ha1 : a + 1 < progLen)
    (ha2 : a + 2 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha⟩ = .decNZ ⟨0, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨2, by decide⟩ ⟨a, ha⟩)
    (m j x f v : ℕ) :
    RMEval (mkS a m j x f v ha) (mkS (a + 2) 0 j (x + m) f v ha2) := by
  induction m generalizing x with
  | zero => simpa using step_dec0_z a (a + 2) (a + 1) ha ha2 ha1 h0 j x f v
  | succ m ih =>
    have hstep := (step_dec0_s a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f v).trans
      (step_inc2 (a + 1) a ha1 ha h1 m j x f v)
    have hr := ih (x + 1)
    have hx : x + 1 + m = x + (m + 1) := by omega
    rw [hx] at hr
    exact hstep.trans hr

private theorem eval_move_v_j {a : ℕ} (ha : a < progLen) (ha1 : a + 1 < progLen)
    (ha2 : a + 2 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨1, by decide⟩ ⟨a, ha⟩)
    (m j x f v : ℕ) :
    RMEval (mkS a m j x f v ha) (mkS (a + 2) m (j + v) x f 0 ha2) := by
  induction v generalizing j with
  | zero => simpa using step_dec4_z a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f
  | succ v ih =>
    have hstep := (step_dec4_s a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f v).trans
      (step_inc1 (a + 1) a ha1 ha h1 m j x f v)
    have hr := ih (j + 1)
    have hj : j + 1 + v = j + (v + 1) := by omega
    rw [hj] at hr
    exact hstep.trans hr

private theorem eval_move_v_f {a : ℕ} (ha : a < progLen) (ha1 : a + 1 < progLen)
    (ha2 : a + 2 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨3, by decide⟩ ⟨a, ha⟩)
    (m j x f v : ℕ) :
    RMEval (mkS a m j x f v ha) (mkS (a + 2) m j x (f + v) 0 ha2) := by
  induction v generalizing f with
  | zero => simpa using step_dec4_z a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f
  | succ v ih =>
    have hstep := (step_dec4_s a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f v).trans
      (step_inc3 (a + 1) a ha1 ha h1 m j x f v)
    have hr := ih (f + 1)
    have hf : f + 1 + v = f + (v + 1) := by omega
    rw [hf] at hr
    exact hstep.trans hr

private theorem eval_move_m_f {a : ℕ} (ha : a < progLen) (ha1 : a + 1 < progLen)
    (ha2 : a + 2 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha⟩ = .decNZ ⟨0, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨3, by decide⟩ ⟨a, ha⟩)
    (m j x f v : ℕ) :
    RMEval (mkS a m j x f v ha) (mkS (a + 2) 0 j x (f + m) v ha2) := by
  induction m generalizing f with
  | zero => simpa using step_dec0_z a (a + 2) (a + 1) ha ha2 ha1 h0 j x f v
  | succ m ih =>
    have hstep := (step_dec0_s a (a + 2) (a + 1) ha ha2 ha1 h0 m j x f v).trans
      (step_inc3 (a + 1) a ha1 ha h1 m j x f v)
    have hr := ih (f + 1)
    have hf : f + 1 + m = f + (m + 1) := by omega
    rw [hf] at hr
    exact hstep.trans hr

private theorem eval_copy_restore_j {a : ℕ}
    (ha0 : a < progLen) (ha1 : a + 1 < progLen) (ha2 : a + 2 < progLen)
    (ha3 : a + 3 < progLen) (ha4 : a + 4 < progLen) (ha5 : a + 5 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha0⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 3, ha3⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨0, by decide⟩ ⟨a + 2, ha2⟩)
    (h2 : shuniaLogicalProg ⟨a + 2, ha2⟩ = .inc ⟨4, by decide⟩ ⟨a, ha0⟩)
    (h3 : shuniaLogicalProg ⟨a + 3, ha3⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 5, ha5⟩ ⟨a + 4, ha4⟩)
    (h4 : shuniaLogicalProg ⟨a + 4, ha4⟩ = .inc ⟨1, by decide⟩ ⟨a + 3, ha3⟩)
    (m j x f v : ℕ) :
    RMEval (mkS a m j x f v ha0) (mkS (a + 5) (m + j) (j + v) x f 0 ha5) := by
  have hcopy : ∀ m j v,
      RMEval (mkS a m j x f v ha0) (mkS (a + 3) (m + j) 0 x f (v + j) ha3) := by
    intro m j
    induction j generalizing m with
    | zero => intro v; simpa using step_dec1_z a (a + 3) (a + 1) ha0 ha3 ha1 h0 m x f v
    | succ j ih =>
      intro v
      have hs := ((step_dec1_s a (a + 3) (a + 1) ha0 ha3 ha1 h0 m j x f v).trans
        (step_inc0 (a + 1) (a + 2) ha1 ha2 h1 m j x f v)).trans
        (step_inc4 (a + 2) a ha2 ha0 h2 (m + 1) j x f v)
      have hrest := ih (m + 1) (v + 1)
      have hm : m + 1 + j = m + (j + 1) := by omega
      have hv : v + 1 + j = v + (j + 1) := by omega
      rw [hm, hv] at hrest
      exact hs.trans hrest
  have hrest := eval_move_v_j ha3 ha4 ha5 h3 h4 (m + j) 0 x f (v + j)
  have hpc := mkS_pc_eq (pc₁ := a + 3 + 2) (pc₂ := a + 5) (by omega)
    (m + j) (0 + (v + j)) x f 0 (by omega) ha5
  have hvj : 0 + (v + j) = j + v := by omega
  rw [hpc, hvj] at hrest
  exact (hcopy m j v).trans hrest

private theorem eval_fold {a : ℕ}
    (ha0 : a < progLen) (ha1 : a + 1 < progLen) (ha2 : a + 2 < progLen)
    (ha3 : a + 3 < progLen) (ha4 : a + 4 < progLen) (ha5 : a + 5 < progLen)
    (ha6 : a + 6 < progLen) (ha7 : a + 7 < progLen) (ha8 : a + 8 < progLen)
    (ha9 : a + 9 < progLen)
    (hm0 : shuniaLogicalProg ⟨a, ha0⟩ = .decNZ ⟨0, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (hm1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨2, by decide⟩ ⟨a, ha0⟩)
    (hc0 : shuniaLogicalProg ⟨a + 2, ha2⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 5, ha5⟩ ⟨a + 3, ha3⟩)
    (hc1 : shuniaLogicalProg ⟨a + 3, ha3⟩ = .inc ⟨0, by decide⟩ ⟨a + 4, ha4⟩)
    (hc2 : shuniaLogicalProg ⟨a + 4, ha4⟩ = .inc ⟨4, by decide⟩ ⟨a + 2, ha2⟩)
    (hc3 : shuniaLogicalProg ⟨a + 5, ha5⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 7, ha7⟩ ⟨a + 6, ha6⟩)
    (hc4 : shuniaLogicalProg ⟨a + 6, ha6⟩ = .inc ⟨1, by decide⟩ ⟨a + 5, ha5⟩)
    (hx0 : shuniaLogicalProg ⟨a + 7, ha7⟩ = .decNZ ⟨2, by decide⟩ ⟨a + 9, ha9⟩ ⟨a + 8, ha8⟩)
    (hx1 : shuniaLogicalProg ⟨a + 8, ha8⟩ = .inc ⟨0, by decide⟩ ⟨a + 2, ha2⟩)
    (m j f v : ℕ) :
    RMEval (mkS a m j 0 f v ha0) (mkS (a + 9) (j + m * (j + v + 1)) (j + v) 0 f 0 ha9) := by
  have h1 := eval_move_m_x ha0 ha1 ha2 hm0 hm1 m j 0 f v
  rw [Nat.zero_add] at h1
  have h2 := eval_copy_restore_j ha2 ha3 ha4 ha5 ha6 ha7 hc0 hc1 hc2 hc3 hc4 0 j m f v
  have hpc2 := mkS_pc_eq (pc₁ := a + 2 + 5) (pc₂ := a + 7) (by omega)
    (0 + j) (j + v) m f 0 (by omega) ha7
  rw [hpc2, Nat.zero_add] at h2
  have hloop : ∀ x acc,
      RMEval (mkS (a + 7) acc (j + v) x f 0 ha7)
        (mkS (a + 9) (acc + x * (j + v + 1)) (j + v) 0 f 0 ha9) := by
    intro x
    induction x with
    | zero =>
      intro acc
      simpa using step_dec2_z (a + 7) (a + 9) (a + 8) ha7 ha9 ha8 hx0 acc (j + v) f 0
    | succ x ih =>
      intro acc
      have hs1 := (step_dec2_s (a + 7) (a + 9) (a + 8) ha7 ha9 ha8 hx0 acc (j + v) x f 0).trans
        (step_inc0 (a + 8) (a + 2) ha8 ha2 hx1 acc (j + v) x f 0)
      have hs2 := eval_copy_restore_j ha2 ha3 ha4 ha5 ha6 ha7 hc0 hc1 hc2 hc3 hc4
        (acc + 1) (j + v) x f 0
      have hpcs2 := mkS_pc_eq (pc₁ := a + 2 + 5) (pc₂ := a + 7) (by omega)
        (acc + 1 + (j + v)) (j + v + 0) x f 0 (by omega) ha7
      have hzv : j + v + 0 = j + v := Nat.add_zero _
      rw [hpcs2, hzv] at hs2
      have hs3 := ih (acc + 1 + (j + v))
      have heq : acc + 1 + (j + v) + x * (j + v + 1) = acc + (x + 1) * (j + v + 1) := by
        rw [Nat.succ_mul]; omega
      rw [heq] at hs3
      exact (hs1.trans hs2).trans hs3
  exact (h1.trans h2).trans (hloop m j)

private theorem eval_divide {a : ℕ}
    (ha0 : a < progLen) (ha1 : a + 1 < progLen) (ha2 : a + 2 < progLen)
    (ha3 : a + 3 < progLen) (ha4 : a + 4 < progLen) (ha5 : a + 5 < progLen)
    (ha6 : a + 6 < progLen) (ha7 : a + 7 < progLen) (ha8 : a + 8 < progLen)
    (ha9 : a + 9 < progLen) (ha10 : a + 10 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha0⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 2, ha2⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .inc ⟨4, by decide⟩ ⟨a, ha0⟩)
    (h2 : shuniaLogicalProg ⟨a + 2, ha2⟩ = .decNZ ⟨0, by decide⟩ ⟨a + 4, ha4⟩ ⟨a + 3, ha3⟩)
    (h3 : shuniaLogicalProg ⟨a + 3, ha3⟩ = .inc ⟨2, by decide⟩ ⟨a + 2, ha2⟩)
    (h4 : shuniaLogicalProg ⟨a + 4, ha4⟩ = .decNZ ⟨2, by decide⟩ ⟨a + 10, ha10⟩ ⟨a + 5, ha5⟩)
    (h5 : shuniaLogicalProg ⟨a + 5, ha5⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 7, ha7⟩ ⟨a + 6, ha6⟩)
    (h6 : shuniaLogicalProg ⟨a + 6, ha6⟩ = .inc ⟨1, by decide⟩ ⟨a + 4, ha4⟩)
    (h7 : shuniaLogicalProg ⟨a + 7, ha7⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 9, ha9⟩ ⟨a + 8, ha8⟩)
    (h8 : shuniaLogicalProg ⟨a + 8, ha8⟩ = .inc ⟨4, by decide⟩ ⟨a + 7, ha7⟩)
    (h9 : shuniaLogicalProg ⟨a + 9, ha9⟩ = .inc ⟨0, by decide⟩ ⟨a + 4, ha4⟩)
    (B j f v : ℕ) :
    RMEval (mkS a B j 0 f v ha0)
      (mkS (a + 10) (B / (j + v + 1)) (B % (j + v + 1)) 0 f (j + v - B % (j + v + 1)) ha10) := by
  let J := j + v
  have hs1 := eval_move_j_v ha0 ha1 ha2 h0 h1 B j 0 f v
  rw [Nat.add_comm v j] at hs1
  have hs2 := eval_move_m_x ha2 ha3 ha4 h2 h3 B 0 0 f J
  have hpcs2 := mkS_pc_eq (pc₁ := a + 2 + 2) (pc₂ := a + 4) (by omega)
    0 0 (0 + B) f J (by omega) ha4
  rw [hpcs2, Nat.zero_add] at hs2
  have hloop : ∀ x q r u, r + u = J →
      RMEval (mkS (a + 4) q r x f u ha4)
        (mkS (a + 10) (q + (x + r) / (J + 1)) ((x + r) % (J + 1)) 0 f
          (J - (x + r) % (J + 1)) ha10) := by
    intro x
    induction x with
    | zero =>
      intro q r u hru
      have hrlt : r < J + 1 := by omega
      have hdiv : (0 + r) / (J + 1) = 0 := by rw [Nat.zero_add]; exact Nat.div_eq_of_lt hrlt
      have hmod : (0 + r) % (J + 1) = r := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hrlt
      have hu : J - r = u := by omega
      have hq0 : q + 0 = q := Nat.add_zero q
      rw [hdiv, hmod, hu, hq0]
      exact step_dec2_z (a + 4) (a + 10) (a + 5) ha4 ha10 ha5 h4 q r f u
    | succ x ih =>
      intro q r u hru
      cases u with
      | zero =>
        have hrJ : r = J := by omega
        have hmv := eval_move_j_v ha7 ha8 ha9 h7 h8 q r x f 0
        have hpcmv := mkS_pc_eq (pc₁ := a + 7 + 2) (pc₂ := a + 9) (by omega)
          q 0 x f (0 + r) (by omega) ha9
        have h0r : 0 + r = J := by omega
        rw [hpcmv, h0r] at hmv
        have hstep1 := ((step_dec2_s (a + 4) (a + 10) (a + 5) ha4 ha10 ha5 h4 q r x f 0).trans
          (step_dec4_z (a + 5) (a + 7) (a + 6) ha5 ha7 ha6 h5 q r x f)).trans
          (hmv.trans (step_inc0 (a + 9) (a + 4) ha9 ha4 h9 q 0 x f J))
        have hrest := ih (q + 1) 0 J (by omega)
        have hd : q + 1 + (x + 0) / (J + 1) = q + (x + 1 + r) / (J + 1) := by
          have h1 : x + 1 + r = x + (J + 1) := by omega
          have hx0 : x + 0 = x := Nat.add_zero x
          rw [hx0, h1, Nat.add_div_right x (by omega : 0 < J + 1)]
          omega
        have hm : (x + 0) % (J + 1) = (x + 1 + r) % (J + 1) := by
          have h1 : x + 1 + r = x + (J + 1) := by omega
          rw [Nat.add_zero, h1, Nat.add_mod_right]
        rw [hd, hm] at hrest
        exact hstep1.trans hrest
      | succ u =>
        have hstep1 := ((step_dec2_s (a + 4) (a + 10) (a + 5) ha4 ha10 ha5 h4 q r x f (u + 1)).trans
          (step_dec4_s (a + 5) (a + 7) (a + 6) ha5 ha7 ha6 h5 q r x f u)).trans
          (step_inc1 (a + 6) (a + 4) ha6 ha4 h6 q r x f u)
        have hrest := ih q (r + 1) u (by omega)
        have hxr : x + (r + 1) = x + 1 + r := by omega
        rw [hxr] at hrest
        exact hstep1.trans hrest
  simpa [J, Nat.zero_add, Nat.add_zero] using (hs1.trans hs2).trans (hloop B 0 0 J (by omega))

private theorem eval_halve_f {a : ℕ}
    (ha0 : a < progLen) (ha1 : a + 1 < progLen) (ha2 : a + 2 < progLen)
    (ha3 : a + 3 < progLen) (ha4 : a + 4 < progLen) (ha5 : a + 5 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha0⟩ = .decNZ ⟨3, by decide⟩ ⟨a + 3, ha3⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .decNZ ⟨3, by decide⟩ ⟨a + 3, ha3⟩ ⟨a + 2, ha2⟩)
    (h2 : shuniaLogicalProg ⟨a + 2, ha2⟩ = .inc ⟨4, by decide⟩ ⟨a, ha0⟩)
    (h3 : shuniaLogicalProg ⟨a + 3, ha3⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 5, ha5⟩ ⟨a + 4, ha4⟩)
    (h4 : shuniaLogicalProg ⟨a + 4, ha4⟩ = .inc ⟨3, by decide⟩ ⟨a + 3, ha3⟩)
    (m j x f : ℕ) :
    RMEval (mkS a m j x f 0 ha0) (mkS (a + 5) m j x (f / 2) 0 ha5) := by
  have hloop : ∀ f v, RMEval (mkS a m j x f v ha0) (mkS (a + 3) m j x 0 (v + f / 2) ha3) := by
    intro f
    induction f using Nat.strong_induction_on with
    | h f ih =>
      intro v
      match f with
      | 0 => simpa using step_dec3_z a (a + 3) (a + 1) ha0 ha3 ha1 h0 m j x v
      | 1 =>
        have hs := (step_dec3_s a (a + 3) (a + 1) ha0 ha3 ha1 h0 m j x 0 v).trans
          (step_dec3_z (a + 1) (a + 3) (a + 2) ha1 ha3 ha2 h1 m j x v)
        simpa using hs
      | f' + 2 =>
        have hs := ((step_dec3_s a (a + 3) (a + 1) ha0 ha3 ha1 h0 m j x (f' + 1) v).trans
          (step_dec3_s (a + 1) (a + 3) (a + 2) ha1 ha3 ha2 h1 m j x f' v)).trans
          (step_inc4 (a + 2) a ha2 ha0 h2 m j x f' v)
        have hr := ih f' (by omega) (v + 1)
        have heq : v + 1 + f' / 2 = v + (f' + 2) / 2 := by omega
        rw [heq] at hr
        exact hs.trans hr
  have hmv := eval_move_v_f ha3 ha4 ha5 h3 h4 m j x 0 (0 + f / 2)
  rw [Nat.zero_add, Nat.zero_add,
    mkS_pc_eq (pc₁ := a + 3 + 2) (pc₂ := a + 5) (by omega) _ _ _ _ _ _ ha5] at hmv
  have hl := hloop f 0
  rw [Nat.zero_add] at hl
  exact hl.trans hmv

private theorem eval_halve_j {a : ℕ}
    (ha0 : a < progLen) (ha1 : a + 1 < progLen) (ha2 : a + 2 < progLen)
    (ha3 : a + 3 < progLen) (ha4 : a + 4 < progLen) (ha5 : a + 5 < progLen)
    (h0 : shuniaLogicalProg ⟨a, ha0⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 3, ha3⟩ ⟨a + 1, ha1⟩)
    (h1 : shuniaLogicalProg ⟨a + 1, ha1⟩ = .decNZ ⟨1, by decide⟩ ⟨a + 3, ha3⟩ ⟨a + 2, ha2⟩)
    (h2 : shuniaLogicalProg ⟨a + 2, ha2⟩ = .inc ⟨4, by decide⟩ ⟨a, ha0⟩)
    (h3 : shuniaLogicalProg ⟨a + 3, ha3⟩ = .decNZ ⟨4, by decide⟩ ⟨a + 5, ha5⟩ ⟨a + 4, ha4⟩)
    (h4 : shuniaLogicalProg ⟨a + 4, ha4⟩ = .inc ⟨1, by decide⟩ ⟨a + 3, ha3⟩)
    (m j x f : ℕ) :
    RMEval (mkS a m j x f 0 ha0) (mkS (a + 5) m (j / 2) x f 0 ha5) := by
  have hloop : ∀ j v, RMEval (mkS a m j x f v ha0) (mkS (a + 3) m 0 x f (v + j / 2) ha3) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro v
      match j with
      | 0 => simpa using step_dec1_z a (a + 3) (a + 1) ha0 ha3 ha1 h0 m x f v
      | 1 =>
        have hs := (step_dec1_s a (a + 3) (a + 1) ha0 ha3 ha1 h0 m 0 x f v).trans
          (step_dec1_z (a + 1) (a + 3) (a + 2) ha1 ha3 ha2 h1 m x f v)
        simpa using hs
      | j' + 2 =>
        have hs := ((step_dec1_s a (a + 3) (a + 1) ha0 ha3 ha1 h0 m (j' + 1) x f v).trans
          (step_dec1_s (a + 1) (a + 3) (a + 2) ha1 ha3 ha2 h1 m j' x f v)).trans
          (step_inc4 (a + 2) a ha2 ha0 h2 m j' x f v)
        have hr := ih j' (by omega) (v + 1)
        have heq : v + 1 + j' / 2 = v + (j' + 2) / 2 := by omega
        rw [heq] at hr
        exact hs.trans hr
  have hmv := eval_move_v_j ha3 ha4 ha5 h3 h4 m 0 x f (0 + j / 2)
  rw [Nat.zero_add, Nat.zero_add,
    mkS_pc_eq (pc₁ := a + 3 + 2) (pc₂ := a + 5) (by omega) _ _ _ _ _ _ ha5] at hmv
  have hl := hloop j 0
  rw [Nat.zero_add] at hl
  exact hl.trans hmv

/-! ## 3. Phase-by-Phase Shunia Stage Verification -/

private theorem eval_prod_body (J f : ℕ) :
    RMEval (mkS 0 (shuniaProd (J + 1) - 1) J 0 f 0)
      (mkS 40 (shuniaProd (J + 2) - 1) (J + 1) 0 f 0) := by
  have hpos1 : 0 < shuniaProd (J + 1) := shuniaProd_pos (J + 1)
  have hinc : RMEval (mkS 0 (shuniaProd (J + 1) - 1) J 0 f 0)
      (mkS 1 (shuniaProd (J + 1) - 1) (J + 1) 0 f 0) :=
    step_inc1 0 1 (m := shuniaProd (J + 1) - 1) (j := J) (x := 0) (f := f) (v := 0)
  have hdiv : RMEval (mkS 1 (shuniaProd (J + 1) - 1) (J + 1) 0 f 0)
      (mkS 11 ((shuniaProd (J + 1) - 1) / (J + 2)) ((shuniaProd (J + 1) - 1) % (J + 2)) 0 f
        (J + 1 - (shuniaProd (J + 1) - 1) % (J + 2))) := by
    simpa [Nat.add_zero] using eval_divide (a := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (shuniaProd (J + 1) - 1) (J + 1) f 0
  set B := shuniaProd (J + 1) - 1
  set q := B / (J + 2)
  set r := B % (J + 2)
  set u := J + 1 - r
  have hrlt : r < J + 2 := Nat.mod_lt B (by omega)
  have hru : r + u = J + 1 := by omega
  have hqr : r + q * (J + 2) = B := by
    have hdm : q * (J + 2) + r = B := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod B (J + 2)
    omega
  have hB1 : B + 1 = shuniaProd (J + 1) := by omega
  have hfold1 := eval_fold (a := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfold2 := eval_fold (a := 22) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfold3 := eval_fold (a := 31) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hstep_A := shuniaProd_step (J := J + 2) (by omega)
  have hJsub : J + 2 - 1 = J + 1 := by omega
  rw [hJsub] at hstep_A
  have htr : RMEval (mkS 11 q r 0 f u) (mkS 40 (shuniaProd (J + 2) - 1) (J + 1) 0 f 0) := by
    cases hu : u with
    | zero =>
      have hrJ : r = J + 1 := by omega
      have hmul : (q + 1) * (J + 2) = shuniaProd (J + 1) := by
        rw [Nat.succ_mul]; omega
      have hdvd : (J + 2) ∣ shuniaProd (J + 1) := ⟨q + 1, by rw [Nat.mul_comm]; exact hmul.symm⟩
      have hA : shuniaProd (J + 2) = (J + 2) * shuniaProd (J + 1) := by
        simpa [hdvd] using hstep_A
      have hs0 : RMEval (mkS 11 q r 0 f 0) (mkS 22 q (J + 1) 0 f 0) := by
        simpa [hrJ] using step_dec4_z 11 22 12 (m := q) (j := r) (x := 0) (f := f)
      have hs1 : RMEval (mkS 22 q (J + 1) 0 f 0) (mkS 31 B (J + 1) 0 f 0) := by
        have hf := hfold2 q (J + 1) f 0
        have hJ2 : J + 1 + 0 + 1 = J + 2 := by omega
        have hm : J + 1 + q * (J + 1 + 0 + 1) = B := by rw [hJ2]; omega
        simpa [hm] using hf
      have hs2 : RMEval (mkS 31 B (J + 1) 0 f 0)
          (mkS 40 (shuniaProd (J + 2) - 1) (J + 1) 0 f 0) := by
        have hf := hfold3 B (J + 1) f 0
        have hJ2 : J + 1 + 0 + 1 = J + 2 := by omega
        have hm : J + 1 + B * (J + 1 + 0 + 1) = shuniaProd (J + 2) - 1 := by
          rw [hJ2, hA, ← hB1, Nat.mul_comm (J + 2) (B + 1), Nat.add_one_mul]
          omega
        simpa [hm] using hf
      exact (hs0.trans hs1).trans hs2
    | succ u' =>
      have hnotdvd : ¬ (J + 2) ∣ shuniaProd (J + 1) := by
        intro ⟨k, hk⟩
        have hrem : (B + 1) % (J + 2) = 0 := by rw [hB1, hk, Nat.mul_mod_right]
        have hr1 : r + 1 < J + 2 := by omega
        have hrem' : (B + 1) % (J + 2) = r + 1 := by
          have : B + 1 = q * (J + 2) + (r + 1) := by omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1]
        omega
      have hA : shuniaProd (J + 2) = (J + 2) ^ 2 * shuniaProd (J + 1) := by
        simpa [hnotdvd] using hstep_A
      have hs0 := (step_dec4_s 11 22 12 (m := q) (j := r) (x := 0) (f := f) (v := u')).trans
        (step_inc4 12 13 (m := q) (j := r) (x := 0) (f := f) (v := u'))
      have hs1 : RMEval (mkS 13 q r 0 f (u' + 1)) (mkS 22 B (J + 1) 0 f 0) := by
        have hf := hfold1 q r f (u' + 1)
        have hru' : r + (u' + 1) = J + 1 := by omega
        have hJ2 : r + (u' + 1) + 1 = J + 2 := by omega
        have hm : r + q * (r + (u' + 1) + 1) = B := by rw [hJ2]; exact hqr
        rw [hm, hru'] at hf
        exact hf
      have hs2 : RMEval (mkS 22 B (J + 1) 0 f 0)
          (mkS 31 ((J + 2) * shuniaProd (J + 1) - 1) (J + 1) 0 f 0) := by
        have hf := hfold2 B (J + 1) f 0
        have hJ2 : J + 1 + 0 + 1 = J + 2 := by omega
        have hm : J + 1 + B * (J + 1 + 0 + 1) = (J + 2) * shuniaProd (J + 1) - 1 := by
          rw [hJ2, ← hB1, Nat.mul_comm (J + 2) (B + 1), Nat.add_one_mul]; omega
        simpa [hm] using hf
      have hs3 : RMEval (mkS 31 ((J + 2) * shuniaProd (J + 1) - 1) (J + 1) 0 f 0)
          (mkS 40 (shuniaProd (J + 2) - 1) (J + 1) 0 f 0) := by
        have hf := hfold3 ((J + 2) * shuniaProd (J + 1) - 1) (J + 1) f 0
        have hpos2 : 1 ≤ (J + 2) * shuniaProd (J + 1) := Nat.mul_pos (by omega) hpos1
        have hJ2 : J + 1 + 0 + 1 = J + 2 := by omega
        have hm : J + 1 + ((J + 2) * shuniaProd (J + 1) - 1) * (J + 1 + 0 + 1) =
            shuniaProd (J + 2) - 1 := by
          rw [hJ2, hA, Nat.pow_two, Nat.mul_assoc]
          have hsub : ((J + 2) * shuniaProd (J + 1) - 1) + 1 = (J + 2) * shuniaProd (J + 1) := by
            omega
          have hmul : ((J + 2) * shuniaProd (J + 1) - 1) * (J + 2) + (J + 2) =
              (J + 2) * ((J + 2) * shuniaProd (J + 1)) := by
            rw [← Nat.add_one_mul, hsub, Nat.mul_comm]
          omega
        simpa [hm] using hf
      exact ((hs0.trans hs1).trans hs2).trans hs3
  exact (hinc.trans hdiv).trans htr

private theorem eval_product (M : ℕ) :
    RMEval (mkS 0 0 0 0 M 0) (mkS 42 (shuniaProd (M + 2) - 1) (M + 1) 0 0 0) := by
  have hloop : ∀ rem J,
      RMEval (mkS 0 (shuniaProd (J + 1) - 1) J 0 rem 0)
        (mkS 42 (shuniaProd (J + rem + 2) - 1) (J + rem + 1) 0 0 0) := by
    intro rem
    induction rem with
    | zero =>
      intro J
      exact (eval_prod_body J 0).trans (step_dec3_z 40 42 41 (m := _) (j := _) (x := 0) (v := 0))
    | succ rem ih =>
      intro J
      have hb := eval_prod_body J (rem + 1)
      have hj := (step_dec3_s 40 42 41 (m := shuniaProd (J + 2) - 1) (j := J + 1)
        (x := 0) (f := rem) (v := 0)).trans
        (step_jmp 41 0 (m := shuniaProd (J + 2) - 1) (j := J + 1) (x := 0) (f := rem) (v := 0))
      have hrest := ih (J + 1)
      have h1 : J + 1 + rem + 2 = J + (rem + 1) + 2 := by omega
      have h2 : J + 1 + rem + 1 = J + (rem + 1) + 1 := by omega
      rw [h1, h2] at hrest
      exact (hb.trans hj).trans hrest
  have h0 : shuniaProd 1 - 1 = 0 := by decide
  simpa [h0, Nat.zero_add] using hloop M 0

private theorem eval_digits (B J : ℕ) (hJ : 1 ≤ J) :
    RMEval (mkS 42 B J 0 0 0) (mkS 60 0 J 0 (J - offsetDigits (J + 1) B) 0) := by
  have hseed : ∀ j f v,
      RMEval (mkS 42 B j 0 f v) (mkS 45 B 0 0 (f + j) (v + j)) := by
    intro j
    induction j with
    | zero => intro f v; simpa using step_dec1_z 42 45 43 (m := B) (x := 0) (f := f) (v := v)
    | succ j ih =>
      intro f v
      have hs := ((step_dec1_s 42 45 43 (m := B) (j := j) (x := 0) (f := f) (v := v)).trans
        (step_inc3 43 44 (m := B) (j := j) (x := 0) (f := f) (v := v))).trans
        (step_inc4 44 42 (m := B) (j := j) (x := 0) (f := f + 1) (v := v))
      have hr := ih (f + 1) (v + 1)
      have hf : f + 1 + j = f + (j + 1) := by omega
      have hv : v + 1 + j = v + (j + 1) := by omega
      rw [hf, hv] at hr
      exact hs.trans hr
  have hdrain : ∀ m j v, RMEval (mkS 45 m j 0 0 v) (mkS 58 0 j 0 0 v) := by
    intro m
    induction m with
    | zero => intro j v; exact step_dec0_z 45 58 46 (j := j) (x := 0) (f := 0) (v := v)
    | succ m ih =>
      intro j v
      have hs := ((step_dec0_s 45 58 46 (m := m) (j := j) (x := 0) (f := 0) (v := v)).trans
        (step_dec3_z 46 57 47 (m := m) (j := j) (x := 0) (v := v))).trans
        (step_jmp 57 45 (m := m) (j := j) (x := 0) (f := 0) (v := v))
      exact hs.trans (ih j v)
  have hloop : ∀ m j f v, j + v = J →
      ∃ j' v', j' + v' = J ∧
        RMEval (mkS 45 m j 0 f v) (mkS 58 0 j' 0 (f - offsetDigits (J + 1) m) v') := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j f v hjv
      cases m with
      | zero =>
        refine ⟨j, v, hjv, ?_⟩
        simpa [offsetDigits] using step_dec0_z 45 58 46 (j := j) (x := 0) (f := f) (v := v)
      | succ m' =>
        cases f with
        | zero =>
          refine ⟨j, v, hjv, ?_⟩
          simpa using hdrain (m' + 1) j v
        | succ f' =>
          have hstep1 :=
            (step_dec0_s 45 58 46 (m := m') (j := j) (x := 0) (f := f' + 1) (v := v)).trans
            (step_dec3_s 46 57 47 (m := m') (j := j) (x := 0) (f := f') (v := v))
          have hdiv := eval_divide (a := 47) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) m' j f' v
          have hjmp := step_jmp 57 45 (m := m' / (J + 1)) (j := m' % (J + 1)) (x := 0)
            (f := f') (v := J - m' % (J + 1))
          have hdiv' : RMEval (mkS 47 m' j 0 f' v)
              (mkS 57 (m' / (J + 1)) (m' % (J + 1)) 0 f' (J - m' % (J + 1))) := by
            simpa [hjv] using hdiv
          have hlt : m' / (J + 1) < m' + 1 := Nat.lt_succ_of_le (Nat.div_le_self m' (J + 1))
          have hmodlt : m' % (J + 1) < J + 1 := Nat.mod_lt m' (by omega)
          rcases ih (m' / (J + 1)) hlt (m' % (J + 1)) f' (J - m' % (J + 1)) (by omega) with
            ⟨j', v', hjv', hrest⟩
          have hod : offsetDigits (J + 1) (m' + 1) = 1 + offsetDigits (J + 1) (m' / (J + 1)) := by
            rw [offsetDigits]
            have hge2 : 2 ≤ J + 1 := by omega
            simp [hge2]
          have hsub : f' - offsetDigits (J + 1) (m' / (J + 1)) =
              f' + 1 - offsetDigits (J + 1) (m' + 1) := by
            rw [hod]; omega
          rw [hsub] at hrest
          exact ⟨j', v', hjv', ((hstep1.trans hdiv').trans hjmp).trans hrest⟩
  have h1 : RMEval (mkS 42 B J 0 0 0) (mkS 45 B 0 0 J J) := by
    simpa [Nat.zero_add] using hseed J 0 0
  rcases hloop B 0 J J (by omega) with ⟨j', v', hjv', h2⟩
  have h3 := eval_move_v_j (a := 58) (by decide) (by decide) (by decide)
    (by decide) (by decide) 0 j' 0 (J - offsetDigits (J + 1) B) v'
  simpa [hjv'] using (h1.trans h2).trans h3

private theorem eval_width_loop (m j x f : ℕ) :
    RMEval (mkS 65 m j x f 0)
      (mkS 82 m 0 (x + quarterClock j) (f / 2 ^ quarterClock j) 0) := by
  induction j using Nat.strong_induction_on generalizing x f with
  | h j ih =>
    cases j with
    | zero =>
      simpa [quarterClock] using step_dec1_z 65 82 66 (m := m) (x := x) (f := f) (v := 0)
    | succ j' =>
      have hd := step_dec1_s 65 82 66 (m := m) (j := j') (x := x) (f := f) (v := 0)
      have hhf := eval_halve_f (a := 66) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        m j' x f
      have hhj1 := eval_halve_j (a := 71) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        m j' x (f / 2)
      have hhj2 := eval_halve_j (a := 76) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        m (j' / 2) x (f / 2)
      have hinc := step_inc2 81 65 (m := m) (j := j' / 2 / 2) (x := x) (f := f / 2) (v := 0)
      have hdiv4 : j' / 2 / 2 = j' / 4 := Nat.div_div_eq_div_mul j' 2 2
      rw [hdiv4] at hhj2 hinc
      have hlt : j' / 4 < j' + 1 := Nat.lt_succ_of_le (Nat.div_le_self j' 4)
      have hrest := ih (j' / 4) hlt (x + 1) (f / 2)
      have hq : quarterClock (j' + 1) = 1 + quarterClock (j' / 4) := by rw [quarterClock]
      have hx_eq : x + 1 + quarterClock (j' / 4) = x + quarterClock (j' + 1) := by rw [hq]; omega
      have hf_eq : (f / 2) / 2 ^ quarterClock (j' / 4) = f / 2 ^ quarterClock (j' + 1) := by
        rw [hq, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_one]
      rw [hx_eq, hf_eq] at hrest
      exact ((((hd.trans hhf).trans hhj1).trans hhj2).trans hinc).trans hrest

private theorem eval_clr_x (m x : ℕ) :
    RMEval (mkS 87 m 0 x 0 0) (mkS 88 m 0 0 0 0) := by
  induction x with
  | zero => exact step_dec2_z 87 88 87 (m := m) (j := 0) (f := 0) (v := 0)
  | succ x ih =>
    exact (step_dec2_s 87 88 87 (m := m) (j := 0) (x := x) (f := 0) (v := 0)).trans ih

private theorem eval_compare_and_move (m x f : ℕ) :
    (0 < f - x → RMHalts shuniaLogicalProg (mkS 82 m 0 x f 0)) ∧
    (f - x = 0 → RMEval (mkS 82 m 0 x f 0) (mkS 90 0 0 0 m 0)) := by
  have hsub : ∀ x f,
      (0 < f - x → RMEval (mkS 82 m 0 x f 0) (mkS 85 m 0 0 (f - x) 0)) ∧
      (f - x = 0 → ∃ x', RMEval (mkS 82 m 0 x f 0) (mkS 85 m 0 x' 0 0)) := by
    intro x
    induction x with
    | zero =>
      intro f
      constructor
      · intro _; simpa using step_dec2_z 82 85 83 (m := m) (j := 0) (f := f) (v := 0)
      · intro hf
        have hf0 : f = 0 := by omega
        subst hf0
        exact ⟨0, step_dec2_z 82 85 83 (m := m) (j := 0) (f := 0) (v := 0)⟩
    | succ x ih =>
      intro f
      cases f with
      | zero =>
        constructor
        · intro h; exfalso; omega
        · intro _
          exact ⟨x,
            (step_dec2_s 82 85 83 (m := m) (j := 0) (x := x) (f := 0) (v := 0)).trans
            (step_dec3_z 83 85 84 (m := m) (j := 0) (x := x) (v := 0))⟩
      | succ f' =>
        have hs :=
          ((step_dec2_s 82 85 83 (m := m) (j := 0) (x := x) (f := f' + 1) (v := 0)).trans
          (step_dec3_s 83 85 84 (m := m) (j := 0) (x := x) (f := f') (v := 0))).trans
          (step_jmp 84 82 (m := m) (j := 0) (x := x) (f := f') (v := 0))
        rcases ih f' with ⟨hpos, hzero⟩
        constructor
        · intro h
          have h' : 0 < f' - x := by omega
          simpa [Nat.succ_sub_succ] using hs.trans (hpos h')
        · intro h
          have h' : f' - x = 0 := by omega
          rcases hzero h' with ⟨x', hr⟩
          exact ⟨x', hs.trans hr⟩
  rcases hsub x f with ⟨hpos, hzero⟩
  constructor
  · intro hp
    have hev := hpos hp
    have hd : f - x = (f - x - 1) + 1 := by omega
    have hto86 : RMEval (mkS 85 m 0 0 (f - x) 0) (mkS 86 m 0 0 (f - x - 1) 0) := by
      rw [hd]
      exact step_dec3_s 85 87 86 (m := m) (j := 0) (x := 0) (f := f - x - 1) (v := 0)
    have h86 : shuniaLogicalProg ⟨86, by decide⟩ = .halt := by decide
    have hhalt : RMHalts shuniaLogicalProg (mkS 86 m 0 0 (f - x - 1) 0) :=
      TM.Terminates.halt (by simp [rmStep, mkS, h86])
    exact ((hev.trans hto86).halts_iff).mpr hhalt
  · intro hz
    rcases hzero hz with ⟨x', hev⟩
    have h85 := step_dec3_z 85 87 86 (m := m) (j := 0) (x := x') (v := 0)
    have h87 := eval_clr_x m x'
    have h88 := eval_move_m_f (a := 88) (by decide) (by decide) (by decide)
      (by decide) (by decide) m 0 0 0 0
    simpa [Nat.zero_add] using ((hev.trans h85).trans h87).trans h88

/-- Complete single-stage specification: from `stageState M` (`n = M + 2`),
halts if `ShuniaCounterexample (M + 2)` and advances to `stageState (M + 1)` otherwise. -/
theorem stage_spec (M : ℕ) :
    (ShuniaCounterexample (M + 2) → RMHalts shuniaLogicalProg (stageState M)) ∧
    (¬ ShuniaCounterexample (M + 2) → RMEval (stageState M) (stageState (M + 1))) := by
  have hj0 : RMEval (stageState M) (mkS 0 0 0 0 M 0) := by
    rw [stageState_eq]
    exact step_jmp 90 0 (m := 0) (j := 0) (x := 0) (f := M) (v := 0)
  have hprod := eval_product M
  have hdig := eval_digits (shuniaProd (M + 2) - 1) (M + 1) (by omega)
  have hdef : M + 1 - offsetDigits (M + 1 + 1) (shuniaProd (M + 2) - 1) = shuniaDeficit (M + 2) :=
    rfl
  rw [hdef] at hdig
  have hcopy := eval_copy_restore_j (a := 60) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    0 (M + 1) 0 (shuniaDeficit (M + 2)) 0
  have hwidth := eval_width_loop (M + 1) (M + 1) 0 (shuniaDeficit (M + 2))
  have hto82 : RMEval (stageState M)
      (mkS 82 (M + 1) 0 (quarterClock (M + 1))
        (shuniaDeficit (M + 2) / 2 ^ quarterClock (M + 1)) 0) := by
    have h1 := ((hj0.trans hprod).trans hdig).trans
      (by simpa [Nat.zero_add, Nat.add_zero] using hcopy)
    exact h1.trans (by simpa [Nat.zero_add] using hwidth)
  rcases eval_compare_and_move (M + 1) (quarterClock (M + 1))
      (shuniaDeficit (M + 2) / 2 ^ quarterClock (M + 1)) with ⟨hH, hC⟩
  have hiff := shuniaCounterexample_iff_sub_pos (M + 2)
  have hm1 : M + 2 - 1 = M + 1 := by omega
  rw [hm1] at hiff
  constructor
  · intro hce
    exact hto82.halts_iff.mpr (hH (hiff.mp hce))
  · intro hnce
    have hz : shuniaDeficit (M + 2) / 2 ^ quarterClock (M + 1) - quarterClock (M + 1) = 0 := by
      rcases Nat.eq_zero_or_pos
        (shuniaDeficit (M + 2) / 2 ^ quarterClock (M + 1) - quarterClock (M + 1)) with hz | h0
      · exact hz
      · exact False.elim (hnce (hiff.mpr h0))
    rw [stageState_eq (M + 1)]
    exact hto82.trans (hC hz)

/-! ## 4. Halting Equivalence for `stageState M` & Elimination of `2 ≤ n ≤ 6` -/

private theorem shuniaCounterexample_em (n : ℕ) :
    ShuniaCounterexample n ∨ ¬ ShuniaCounterexample n := by
  unfold ShuniaCounterexample
  exact Decidable.em _

private theorem rmHalts_of_exists_counterexample (M : ℕ) :
    (∃ k : ℕ, ShuniaCounterexample (M + k + 2)) → RMHalts shuniaLogicalProg (stageState M) := by
  rintro ⟨k, hk⟩
  induction k generalizing M with
  | zero => exact (stage_spec M).1 (by simpa using hk)
  | succ k ih =>
    rcases shuniaCounterexample_em (M + 2) with hce | hce
    · exact (stage_spec M).1 hce
    · exact ((stage_spec M).2 hce).halts_iff.mpr (ih (M + 1) (by simpa [Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hk))

private theorem rmSteps_add_eq (a b : ℕ) (s₁ s₂ : RMState numRegs progLen)
    (ha : rmSteps shuniaLogicalProg a s₁ = some s₂) :
    rmSteps shuniaLogicalProg (a + b) s₁ = rmSteps shuniaLogicalProg b s₂ := by
  induction a generalizing s₁ with
  | zero =>
    simp only [rmSteps, Option.some.injEq] at ha
    subst ha
    simp
  | succ a' iha =>
    rw [Nat.succ_add]
    unfold rmSteps at ha
    cases hs : rmStep shuniaLogicalProg s₁ with
    | none => simp [hs] at ha
    | some sm =>
      simp only [hs] at ha
      rw [rmSteps, hs]
      exact iha sm ha

/-- Exact constructive halting characterization for `stageState M`. -/
theorem rmHalts_stage_iff (M : ℕ) :
    RMHalts shuniaLogicalProg (stageState M) ↔ ∃ k : ℕ, ShuniaCounterexample (M + k + 2) := by
  constructor
  · intro ht
    have haux : ∀ s, RMHalts shuniaLogicalProg s →
        ∃ N c, rmSteps shuniaLogicalProg N s = some c ∧ rmStep shuniaLogicalProg c = none := by
      intro s ht'
      induction ht' with
      | @halt s hnone => exact ⟨0, s, rfl, hnone⟩
      | @step s s' hst _ ih =>
        rcases ih with ⟨N, c, hN, hc⟩
        exact ⟨N + 1, c, by simp [rmSteps, hst, hN], hc⟩
    rcases haux _ ht with ⟨N, c, hN, hc⟩
    have hgo : ∀ N M,
        (∃ c, rmSteps shuniaLogicalProg N (stageState M) = some c ∧
          rmStep shuniaLogicalProg c = none) →
        ∃ k : ℕ, ShuniaCounterexample (M + k + 2) := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro M ⟨c, hN, hc⟩
        rcases shuniaCounterexample_em (M + 2) with hce | hce
        · exact ⟨0, by simpa using hce⟩
        · rcases (stage_spec M).2 hce with ⟨k, hkpos, hstep⟩
          have hkle : k ≤ N := by
            rcases Decidable.em (k ≤ N) with hkle | hlt
            · exact hkle
            · exfalso
              have hsplit : k = N + (k - N) := by omega
              rw [hsplit, rmSteps_add_eq N (k - N) (stageState M) c hN] at hstep
              have hpos_rem : k - N = (k - N - 1) + 1 := by omega
              rw [hpos_rem] at hstep
              simp [rmSteps, hc] at hstep
          have hrem : rmSteps shuniaLogicalProg (N - k) (stageState (M + 1)) = some c := by
            have hsplit : N = k + (N - k) := by omega
            rw [hsplit, rmSteps_add_eq k (N - k) (stageState M) (stageState (M + 1)) hstep] at hN
            exact hN
          rcases ih (N - k) (by omega) (M + 1) ⟨c, hrem, hc⟩ with ⟨k', hk'⟩
          exact ⟨k' + 1, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk'⟩
    exact hgo N M ⟨c, hN, hc⟩
  · exact rmHalts_of_exists_counterexample M

private theorem shuniaDeficit_eq_zero_of_le_6 :
    shuniaDeficit 2 = 0 ∧ shuniaDeficit 3 = 0 ∧ shuniaDeficit 4 = 0 ∧
    shuniaDeficit 5 = 0 ∧ shuniaDeficit 6 = 0 := by
  have h2 : offsetDigits 2 3 = 2 := by
    rw [offsetDigits]; simp only [show 2 ≤ 2 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 2 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h3 : offsetDigits 3 35 = 3 := by
    rw [offsetDigits]; simp only [show 2 ≤ 3 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 3 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 3 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h4 : offsetDigits 4 143 = 4 := by
    rw [offsetDigits]; simp only [show 2 ≤ 4 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 4 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 4 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 4 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h5 : offsetDigits 5 3599 = 5 := by
    rw [offsetDigits]; simp only [show 2 ≤ 5 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 5 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 5 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 5 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 5 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h6 : offsetDigits 6 21599 = 6 := by
    rw [offsetDigits]; simp only [show 2 ≤ 6 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 6 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 6 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 6 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 6 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 6 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have hp2 : shuniaProd 2 - 1 = 3 := by decide
  have hp3 : shuniaProd 3 - 1 = 35 := by decide
  have hp4 : shuniaProd 4 - 1 = 143 := by decide
  have hp5 : shuniaProd 5 - 1 = 3599 := by decide
  have hp6 : shuniaProd 6 - 1 = 21599 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [shuniaDeficit, hp2, hp3, hp4, hp5, hp6, h2, h3, h4, h5, h6]

private theorem not_counterexample_of_deficit_zero {n : ℕ} (h : shuniaDeficit n = 0) :
    ¬ ShuniaCounterexample n := by
  unfold ShuniaCounterexample
  rw [h]
  have hpos : 0 < (quarterClock (n - 1) + 1) * 2 ^ quarterClock (n - 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  omega

/-- Constructive equivalence from `stageState 5` (`n ≥ 7`) to all `n ≥ 2`. -/
theorem rmHalts_stage5_iff_exists_counterexample :
    RMHalts shuniaLogicalProg (stageState 5) ↔
      ∃ M : ℕ, ShuniaCounterexample (M + 2) := by
  rw [rmHalts_stage_iff 5]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨5 + k, hk⟩
  · rintro ⟨M, hM⟩
    rcases shuniaDeficit_eq_zero_of_le_6 with ⟨h2, h3, h4, h5, h6⟩
    match M with
    | 0 => exact False.elim (not_counterexample_of_deficit_zero h2 hM)
    | 1 => exact False.elim (not_counterexample_of_deficit_zero h3 hM)
    | 2 => exact False.elim (not_counterexample_of_deficit_zero h4 hM)
    | 3 => exact False.elim (not_counterexample_of_deficit_zero h5 hM)
    | 4 => exact False.elim (not_counterexample_of_deficit_zero h6 hM)
    | k + 5 => exact ⟨k, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hM⟩

end ConjectureMachines.Riemann80.Program
