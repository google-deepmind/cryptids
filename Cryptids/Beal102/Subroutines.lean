/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Beal102.Step

/-!
# Outer Routing, `CopyPrev`, and Euclidean `GCD` Subroutines (`Cryptids.Beal102.Subroutines`)

Proves the tape-level transitions of `beal102` outside `IsPow3`:
1. `boot_two`: 2-step blank-tape boot to `pEntry B0 2` (`S = 2`).
2. `phase0_false` and `phase0_true`: Phase-0 advance `S ↦ S + 1` and split `S ↦ (S - 1, 1)`.
3. `rEnd_final`, `rEnd_cross`, `asDu_one`, `asDu_ge_two`, `phase1_false`, `phase2_false`:
   Phase-1/2 rejection cleanup and `AdvanceSplit` `(U, V) ↦ (U - 1, V + 1)` (or `S + 1` at `U = 1`).
4. `copyPrev_phase1` and `copyPrev_phase2`: polymorphic non-destructive block copier `CopyPrev`.
5. `gcd_coprime` and `gcd_not_coprime`: symmetric Euclidean subtraction `GCD` on `1^U 0 1^V`.
-/

@[expose] public section

namespace ConjectureMachines.Beal102

/-! ## Canonical Subroutine Boundary Configurations -/

/-- Entry configuration of `IsPow3` on `[L] 0 1^n 0^∞` (`n ≥ 1`): head in `q_P_n1` one cell left
of the rightmost `1` of `1^n` (on the separator `0` when `n = 1`). -/
def pEntry (L : ListBlank (Fin 2)) (n : ℕ) : Cfg 102 2 :=
  ⟨q_P_n1, mkL (ones (n - 1) (L.cons 0)) (ones 1 B0)⟩

/-- `True` exit configuration of `IsPow3` on `[L] 0 1^n 0^∞`: head in `q_PT_p0` on the cell
immediately left of the separator `0` before `1^n`. -/
def ptOut (L : ListBlank (Fin 2)) (n : ℕ) : Cfg 102 2 :=
  ⟨q_PT_p0, mkL L ((ones n B0).cons 0)⟩

/-- `False` exit configuration of `IsPow3` on `[L] 0 1^n 0^∞` (`n ≥ 2`): head in `q_PF_ln` one
cell left of the rightmost `1` of `1^n`. -/
def pfOut (L : ListBlank (Fin 2)) (n : ℕ) : Cfg 102 2 :=
  ⟨q_PF_ln, mkL (ones (n - 1) (L.cons 0)) (ones 1 B0)⟩

/-- Common decrement point of `AdvanceSplit` on `0^∞ 1^U 0 1^(V+1) 0^∞` (`U ≥ 1`). -/
def asDuCfg (U V : ℕ) : Cfg 102 2 :=
  ⟨q_AS_du, mkL (ones U B0) (ones (V + 1) B0)⟩

/-- Halting configuration at `(q_G_halt_chk, 0)`. -/
def haltCfg (L : ListBlank (Fin 2)) : Cfg 102 2 :=
  ⟨q_G_halt_chk, ⟨0, L, B0⟩⟩

theorem step_haltCfg (L : ListBlank (Fin 2)) : step beal102 (haltCfg L) = none :=
  tr_G_halt_chk_0_none L B0

/-- 2-step blank-tape boot from `init` to `pEntry B0 2` (`S = 2`). -/
theorem boot_two : nSteps beal102 2 init = some (pEntry B0 2) := by
  unfold pEntry
  rw [show 2 - 1 = 1 by rfl, B0_cons_zero]
  rfl

/-! ## Right-End `00`-Router (`q_R_end1`) -/

theorem rEnd_final (L : ListBlank (Fin 2)) (j m : ℕ) (hjm : 1 ≤ j + m) :
    Run ⟨q_R_end1, Tape.mk' (ones j (L.cons 0)) (ones m B0)⟩ (pEntry L (j + m)) := by
  refine Run.sweep (sweepR tr_R_end1_1 m _ _) ?_
  rw [← ones_add, mk'_B0]
  refine Run.step (tr_R_end1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_R_end0_0 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (tr_R_end_bk_0 _ _) ?_
  rw [B0_cons_zero]
  obtain ⟨k, hk⟩ : ∃ k, m + j = k + 1 := ⟨m + j - 1, by omega⟩
  rw [hk, ones_succ, mkL_cons]
  refine Run.step (tr_AS_bk_1 _ _) ?_
  apply Run.eq
  unfold pEntry
  rw [show j + m - 1 = k by omega]
  rfl

theorem rEnd_cross (L R_tail : ListBlank (Fin 2)) (j m k : ℕ) :
    Run ⟨q_R_end1, Tape.mk' (ones j L) (ones m ((ones (k + 1) R_tail).cons 0))⟩
      ⟨q_R_end1, Tape.mk' (ones 1 ((ones (m + j) L).cons 0)) (ones k R_tail)⟩ := by
  refine Run.sweep (sweepR tr_R_end1_1 m _ _) ?_
  rw [← ones_add, mk'_cons]
  refine Run.step (tr_R_end1_0 _ _) ?_
  rw [ones_succ, mk'_cons]
  refine Run.step (tr_R_end0_1 _ _) ?_
  exact Run.refl _

/-! ## Phase 0 Routing & `AdvanceSplit` -/

theorem incS_run (S : ℕ) :
    Run1 ⟨q_INC_S, Tape.mk' B0 (ones S B0)⟩ (pEntry B0 (S + 1)) := by
  refine Run.trans_run1 ⟨S, sweepR tr_INC_S_1 S _ _⟩ ?_
  rw [mk'_B0]
  refine Run1.step (tr_INC_S_0 _ _) ?_
  apply Run.eq
  unfold pEntry
  rw [Nat.add_sub_cancel, B0_cons_zero]
  rfl

theorem phase0_false (S : ℕ) (hS : 1 ≤ S) :
    Run1 (pfOut B0 S) (pEntry B0 (S + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
  unfold pfOut
  rw [Nat.add_sub_cancel]
  refine Run.trans_run1 ⟨m, sweepL tr_PF_ln_1 m _ _⟩ ?_
  rw [← ones_add, mkL_cons]
  refine Run1.step (tr_PF_ln_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (tr_PF_p01_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (tr_PF_to_inc_0 _ _) ?_
  rw [B0_cons_zero]
  exact (incS_run (m + 1)).toRun

theorem phase0_true (S : ℕ) (hS : 2 ≤ S) :
    Run1 (ptOut B0 S) (pEntry (ones (S - 1) B0) 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 2 := ⟨S - 2, by omega⟩
  unfold ptOut
  rw [mkL_B0]
  refine Run1.step (tr_PT_p0_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (tr_P0T_s0_0 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (sweepR tr_P0T_rs_1 (u + 2) _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_P0T_rs_0 _ _) ?_
  rw [show u + 2 = (u + 1) + 1 by omega, ones_succ (u + 1), mkL_cons]
  refine Run.step (tr_P0T_b2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_AS_bk_1 _ _) ?_
  apply Run.eq
  unfold pEntry
  rw [show u + 2 - 1 = u + 1 by omega]
  rfl

theorem asDu_one (V : ℕ) :
    Run1 (asDuCfg 1 V) (pEntry B0 (V + 2)) := by
  unfold asDuCfg
  rw [ones_succ, ones_zero, mkL_cons]
  refine Run1.step (tr_AS_du_1 _ _) ?_
  rw [mkL_B0]
  refine Run.step (tr_AS_cu_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (tr_PF_to_inc_0 _ _) ?_
  rw [B0_cons_zero]
  exact (incS_run (V + 1)).toRun

theorem asDu_ge_two (U V : ℕ) (hU : 2 ≤ U) :
    Run1 (asDuCfg U V) (pEntry (ones (U - 1) B0) (V + 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
  unfold asDuCfg
  rw [show u + 2 = (u + 1) + 1 by omega, ones_succ (u + 1), mkL_cons]
  refine Run1.step (tr_AS_du_1 _ _) ?_
  rw [ones_succ u, mkL_cons]
  refine Run.step (tr_AS_cu_1 _ _) ?_
  rw [← ones_succ u, mk'_cons]
  refine Run.step (tr_R_end1_0 _ _) ?_
  rw [ones_succ V, mk'_cons]
  refine Run.step (tr_R_end0_1 _ _) ?_
  have hfin := rEnd_final (ones (u + 1) B0) 1 V (by omega)
  rw [show 1 + V = V + 1 by omega] at hfin
  rw [show u + 2 - 1 = u + 1 by omega]
  exact hfin

theorem phase1_false (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    Run1 (pfOut (ones U B0) V) (asDuCfg U V) := by
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 1 := ⟨U - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  unfold pfOut
  rw [Nat.add_sub_cancel]
  refine Run.trans_run1 ⟨v, sweepL tr_PF_ln_1 v _ _⟩ ?_
  rw [← ones_add, mkL_cons]
  refine Run1.step (tr_PF_ln_0 _ _) ?_
  rw [ones_succ u, mkL_cons]
  refine Run.step (tr_PF_p01_1 _ _) ?_
  refine Run.sweep (sweepL tr_PF_lprev_1 u _ _) ?_
  rw [mkL_B0, ← ones_succ' u]
  refine Run.step (tr_PF_lprev_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (tr_PF_p12_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (tr_AS_s0_0 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (sweepR tr_AS_ru_1 (u + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_AS_ru_0 _ _) ?_
  apply Run.eq
  unfold asDuCfg
  rw [ones_succ (v + 1)]

theorem lv0_to_asDu (U V k : ℕ) (_hU : 1 ≤ U) (hV : 1 ≤ V) :
    Run1 ⟨q_P2F_lv0, mkL (zeros k (ones V ((ones U B0).cons 0))) B0⟩ (asDuCfg U V) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  refine Run.trans_run1 ⟨k, skipZeroL_B0 tr_P2F_lv0_0 k _⟩ ?_
  rw [ones_succ v, mkL_cons]
  refine Run1.step (tr_P2F_lv0_1 _ _) ?_
  refine Run.sweep (sweepL tr_AS_lv_1 v _ _) ?_
  rw [← ones_succ' v B0, mkL_cons]
  refine Run.step (tr_AS_lv_0 _ _) ?_
  apply Run.eq
  unfold asDuCfg
  rw [ones_succ (v + 1)]

theorem phase2_false (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    Run1 (pfOut (ones V ((ones U B0).cons 0)) U) (asDuCfg U V) := by
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 1 := ⟨U - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  unfold pfOut
  rw [Nat.add_sub_cancel]
  refine Run.trans_run1 ⟨u, sweepL tr_PF_ln_1 u _ _⟩ ?_
  rw [← ones_add, mkL_cons]
  refine Run1.step (tr_PF_ln_0 _ _) ?_
  rw [ones_succ v, mkL_cons]
  refine Run.step (tr_PF_p01_1 _ _) ?_
  refine Run.sweep (sweepL tr_PF_lprev_1 v _ _) ?_
  rw [← ones_succ' v, mkL_cons]
  refine Run.step (tr_PF_lprev_0 _ _) ?_
  rw [ones_succ u, mkL_cons]
  refine Run.step (tr_PF_p12_1 _ _) ?_
  rw [← ones_succ u, mk'_cons]
  refine Run.step (tr_P2F_ru1_0 _ _) ?_
  refine Run.sweep (sweepR tr_P2F_rv_1 (v + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_P2F_rv_0 _ _) ?_
  refine Run.sweep (eraseR tr_P2F_eu_1 (u + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_P2F_eu_0 _ _) ?_
  rw [B0_cons_zero]
  have hlv := lv0_to_asDu (u + 1) (v + 1) (u + 1 + 1) (by omega) (by omega)
  rw [zeros_succ' (u + 1)] at hlv
  exact hlv.toRun

/-! ## Polymorphic `CopyPrev` (`q_CP_r1` .. `q_CP_phase`) -/

/-- Config at `q_CP_chk` after `c + 1` units of `1^X` copied (`x_rem + (c + 1) = X`). -/
def cpChkCfg (rest0 : ListBlank (Fin 2)) (Y x_rem c : ℕ) : Cfg 102 2 :=
  ⟨q_CP_chk, mkL (ones x_rem rest0)
    ((ones c ((ones Y ((ones (c + 1) B0).cons 0)).cons 0)).cons 0)⟩

private theorem cp_first (rest0 : ListBlank (Fin 2)) (Y x_rem : ℕ) :
    Run ⟨q_CP_r1, Tape.mk' ((ones x_rem rest0).cons 0) ((ones Y B0).cons 0)⟩
      (cpChkCfg rest0 Y x_rem 0) := by
  rw [mk'_cons]
  refine Run.step (tr_CP_r1_0 _ _) ?_
  refine Run.sweep (sweepR tr_CP_r2_1 Y _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_CP_r2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_CP_r3_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_CP_l3_0 _ _) ?_
  refine Run.sweep (sweepL tr_CP_l2_1 Y _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_CP_l2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_CP_l1_0 _ _) ?_
  exact Run.refl _

private theorem cp_step (rest0 : ListBlank (Fin 2)) (Y x_rem c : ℕ) :
    Run (cpChkCfg rest0 Y (x_rem + 1) c) (cpChkCfg rest0 Y x_rem (c + 1)) := by
  unfold cpChkCfg
  rw [ones_succ x_rem, mkL_cons]
  refine Run.step (tr_CP_chk_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_CP_fill_0 _ _) ?_
  refine Run.sweep (sweepR tr_CP_r1_1 c _ _) ?_
  rw [← ones_succ' c, mk'_cons]
  refine Run.step (tr_CP_r1_0 _ _) ?_
  refine Run.sweep (sweepR tr_CP_r2_1 Y _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_CP_r2_0 _ _) ?_
  refine Run.sweep (sweepR tr_CP_r3_1 (c + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_CP_r3_0 _ _) ?_
  refine Run.sweep (sweepL tr_CP_l3_1 (c + 1) _ _) ?_
  rw [← ones_succ' (c + 1) B0, mkL_cons]
  refine Run.step (tr_CP_l3_0 _ _) ?_
  refine Run.sweep (sweepL tr_CP_l2_1 Y _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_CP_l2_0 _ _) ?_
  refine Run.sweep (sweepL tr_CP_l1_1 (c + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_CP_l1_0 _ _) ?_
  exact Run.refl _

private theorem cp_steps (rest0 : ListBlank (Fin 2)) (Y k c : ℕ) :
    Run (cpChkCfg rest0 Y k c) (cpChkCfg rest0 Y 0 (c + k)) := by
  induction k generalizing c with
  | zero => rw [Nat.add_zero]; exact Run.refl _
  | succ k ih =>
    refine (cp_step rest0 Y k c).trans ?_
    rw [show c + (k + 1) = (c + 1) + k by omega]
    exact ih (c + 1)

theorem copyPrev_phase1 (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    Run1 (ptOut (ones U B0) V) (pEntry (ones V ((ones U B0).cons 0)) U) := by
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 1 := ⟨U - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  unfold ptOut
  rw [ones_succ u, mkL_cons]
  refine Run1.step (tr_PT_p0_1 _ _) ?_
  refine (cp_first B0 (v + 1) u).trans ?_
  refine (cp_steps B0 (v + 1) u 0).trans ?_
  rw [Nat.zero_add]
  unfold cpChkCfg
  rw [ones_zero, mkL_B0]
  refine Run.step (tr_CP_chk_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (tr_CP_phase_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (tr_CP_p1_s_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (tr_CP_p1_f_0 _ _) ?_
  have hc1 := rEnd_cross B0 ((ones (u + 1) B0).cons 0) 1 u v
  refine hc1.trans ?_
  have hc2 := rEnd_cross ((ones (u + 1) B0).cons 0) B0 1 v u
  refine hc2.trans ?_
  have hf := rEnd_final (ones (v + 1) ((ones (u + 1) B0).cons 0)) 1 u (by omega)
  rw [show 1 + u = u + 1 by omega] at hf
  exact hf

/-- Entry to symmetric Euclidean `GCD` with `z` extra zeros accumulated after `L`. -/
def gcdRoundCfg (L : ListBlank (Fin 2)) (z X Y : ℕ) : Cfg 102 2 :=
  ⟨q_G_z0, Tape.mk' ((ones X (zeros (z + 1) L)).cons 0) (ones Y B0)⟩

theorem copyPrev_phase2 (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    Run1 (ptOut (ones V ((ones U B0).cons 0)) U)
      (gcdRoundCfg (ones V ((ones U B0).cons 0)) 0 U V) := by
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 1 := ⟨U - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  let rest0 := (ones (u + 1) B0).cons 0
  unfold ptOut
  rw [ones_succ v, mkL_cons]
  refine Run1.step (tr_PT_p0_1 _ _) ?_
  refine (cp_first rest0 (u + 1) v).trans ?_
  refine (cp_steps rest0 (u + 1) v 0).trans ?_
  rw [Nat.zero_add]
  unfold cpChkCfg
  rw [ones_zero]
  dsimp only [rest0]
  rw [mkL_cons]
  refine Run.step (tr_CP_chk_0 _ _) ?_
  rw [ones_succ u, mkL_cons]
  refine Run.step (tr_CP_phase_1 _ _) ?_
  rw [← ones_succ u, mk'_cons]
  refine Run.step (tr_CP_p2_s_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_CP_p2_f_0 _ _) ?_
  refine Run.sweep (sweepR tr_CP_p2_r1_1 v _ _) ?_
  rw [← ones_succ' v, mk'_cons]
  refine Run.step (tr_CP_p2_r1_0 _ _) ?_
  refine Run.sweep (sweepR tr_CP_p2_r2_1 (u + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_CP_p2_r2_0 _ _) ?_
  apply Run.eq
  unfold gcdRoundCfg
  rfl

/-! ## Symmetric Euclidean Subtraction `GCD` (`q_G_z0` .. `q_G_halt_chk`) -/

def gcdSubCfg (L : ListBlank (Fin 2)) (z a m b : ℕ) : Cfg 102 2 :=
  ⟨q_G_eb, mkL (ones b ((ones m ((ones a (zeros (z + 1) L)).cons 0)).cons 0)) B0⟩

private theorem gcd_round_start (L : ListBlank (Fin 2)) (z X y : ℕ) :
    Run (gcdRoundCfg L z X (y + 1)) (gcdSubCfg L z X 0 (y + 1)) := by
  unfold gcdRoundCfg
  rw [ones_succ y, mk'_cons]
  refine Run.step (tr_G_z0_1 _ _) ?_
  refine Run.sweep (sweepR tr_G_ry_1 y _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_ry_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_bk0_0 _ _) ?_
  rw [B0_cons_zero]
  apply Run.eq
  unfold gcdSubCfg
  rw [ones_zero, ones_succ y]

private theorem gcd_unit_both_pos (L : ListBlank (Fin 2)) (z a m b : ℕ) :
    Run (gcdSubCfg L z (a + 2) m (b + 2)) (gcdSubCfg L z (a + 1) (m + 1) (b + 1)) := by
  unfold gcdSubCfg
  rw [ones_succ (b + 1), mkL_cons]
  refine Run.step (tr_G_eb_1 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (sweepL tr_G_sb_1 (b + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_sb_0 _ _) ?_
  refine Run.sweep (sweepL tr_G_sm_1 m _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_sm_0 _ _) ?_
  rw [ones_succ (a + 1), mkL_cons]
  refine Run.step (tr_G_da_1 _ _) ?_
  rw [ones_succ a, mkL_cons]
  refine Run.step (tr_G_ca_1 _ _) ?_
  rw [← ones_succ a, mk'_cons]
  refine Run.step (tr_G_a1_s_0 _ _) ?_
  rw [← ones_succ m]
  refine Run.sweep (sweepR tr_G_a1_rm_1 (m + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_G_a1_rm_0 _ _) ?_
  rw [ones_succ b, mk'_cons]
  refine Run.step (tr_G_a1_cb_1 _ _) ?_
  refine Run.sweep (sweepR tr_G_rb_1 b _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_rb_0 _ _) ?_
  rw [B0_cons_zero, ← ones_succ' b]
  exact Run.refl _

private theorem gcd_units (L : ListBlank (Fin 2)) (z k a m b : ℕ) :
    Run (gcdSubCfg L z (a + 1 + k) m (b + 1 + k)) (gcdSubCfg L z (a + 1) (m + k) (b + 1)) := by
  induction k generalizing m with
  | zero => simp only [Nat.add_zero]; exact Run.refl _
  | succ k ih =>
    rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega,
        show b + 1 + (k + 1) = (b + 1 + k) + 1 by omega]
    have h1 := gcd_unit_both_pos L z (a + k) m (b + k)
    rw [show a + k + 2 = a + 1 + k + 1 by omega, show b + k + 2 = b + 1 + k + 1 by omega,
        show a + k + 1 = a + 1 + k by omega, show b + k + 1 = b + 1 + k by omega] at h1
    refine h1.trans ?_
    rw [show m + (k + 1) = (m + 1) + k by omega]
    exact ih (m + 1)

private theorem gcd_gt_step (L : ListBlank (Fin 2)) (z d y : ℕ) :
    Run (gcdSubCfg L z ((d + 1) + 1 + y) 0 (y + 1)) (gcdSubCfg L z (d + 1) 0 (y + 1)) := by
  have hu := gcd_units L z y (d + 1) 0 0
  rw [show 0 + 1 + y = y + 1 by omega, show 0 + y = y by omega] at hu
  refine hu.trans ?_
  unfold gcdSubCfg
  rw [ones_succ 0, ones_zero, mkL_cons]
  refine Run.step (tr_G_eb_1 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (tr_G_sb_0 _ _) ?_
  refine Run.sweep (sweepL tr_G_sm_1 y _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_sm_0 _ _) ?_
  rw [show d + 1 + 1 = (d + 1) + 1 by rfl, ones_succ (d + 1), mkL_cons]
  refine Run.step (tr_G_da_1 _ _) ?_
  rw [ones_succ d, mkL_cons]
  refine Run.step (tr_G_ca_1 _ _) ?_
  rw [← ones_succ d, mk'_cons]
  refine Run.step (tr_G_a1_s_0 _ _) ?_
  rw [← ones_succ y]
  refine Run.sweep (sweepR tr_G_a1_rm_1 (y + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_G_a1_rm_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_a1_cb_0 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (tr_G_lm0_0 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (sweepL tr_G_lm_1 (y + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_lm_0 _ _) ?_
  exact gcd_round_start L z (d + 1) y

private theorem gcd_lt_step (L : ListBlank (Fin 2)) (z x d : ℕ) :
    Run (gcdSubCfg L z (x + 1) 0 ((d + 1) + 1 + x)) (gcdSubCfg L (z + 1) (x + 1) 0 (d + 1)) := by
  have hu := gcd_units L z x 0 0 (d + 1)
  rw [show 0 + 1 + x = x + 1 by omega, show 0 + x = x by omega] at hu
  refine hu.trans ?_
  unfold gcdSubCfg
  rw [show d + 1 + 1 = (d + 1) + 1 by rfl, ones_succ (d + 1), mkL_cons]
  refine Run.step (tr_G_eb_1 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (sweepL tr_G_sb_1 (d + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_sb_0 _ _) ?_
  refine Run.sweep (sweepL tr_G_sm_1 x _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_sm_0 _ _) ?_
  rw [ones_succ 0, ones_zero, mkL_cons]
  refine Run.step (tr_G_da_1 _ _) ?_
  rw [zeros_succ z, mkL_cons]
  refine Run.step (tr_G_ca_0 _ _) ?_
  rw [← zeros_succ z, mk'_cons]
  refine Run.step (tr_G_a0_s_0 _ _) ?_
  rw [← zeros_succ (z + 1), ← ones_succ x]
  refine Run.sweep (sweepR tr_G_a0_rm_1 (x + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_G_a0_rm_0 _ _) ?_
  rw [ones_succ d, mk'_cons]
  refine Run.step (tr_G_a0_cb_1 _ _) ?_
  refine Run.sweep (sweepR tr_G_ry_1 d _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_ry_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_bk0_0 _ _) ?_
  rw [B0_cons_zero, ones_zero, ← ones_succ d]
  exact Run.refl _

private theorem gcd_eq_end (L : ListBlank (Fin 2)) (z x : ℕ) :
    Run (gcdSubCfg L z (x + 1) 0 (x + 1))
      ⟨q_G_halt_chk, mkL (ones x (zeros (z + 2) L)) B0⟩ := by
  have hu := gcd_units L z x 0 0 0
  rw [show 0 + 1 + x = x + 1 by omega, show 0 + x = x by omega] at hu
  refine hu.trans ?_
  unfold gcdSubCfg
  rw [ones_succ 0, ones_zero, mkL_cons]
  refine Run.step (tr_G_eb_1 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (tr_G_sb_0 _ _) ?_
  refine Run.sweep (sweepL tr_G_sm_1 x _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_G_sm_0 _ _) ?_
  rw [ones_succ 0, ones_zero, mkL_cons]
  refine Run.step (tr_G_da_1 _ _) ?_
  rw [zeros_succ z, mkL_cons]
  refine Run.step (tr_G_ca_0 _ _) ?_
  rw [← zeros_succ z, mk'_cons]
  refine Run.step (tr_G_a0_s_0 _ _) ?_
  rw [← zeros_succ (z + 1), ← ones_succ x]
  refine Run.sweep (sweepR tr_G_a0_rm_1 (x + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_G_a0_rm_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_G_a0_cb_0 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (tr_G_end0_0 _ _) ?_
  rw [B0_cons_zero, ones_succ x, mkL_cons]
  refine Run.step (tr_G_end1_1 _ _) ?_
  rw [B0_cons_zero]
  exact Run.refl _

private theorem gcdSub_loop (L : ListBlank (Fin 2)) (s : ℕ) :
    ∀ X Y z : ℕ, X + Y ≤ s → 1 ≤ X → 1 ≤ Y →
      ((Nat.gcd X Y = 1 → ∃ z', Run (gcdSubCfg L z X 0 Y) (haltCfg (zeros (z' + 1) L))) ∧
       (Nat.gcd X Y ≠ 1 →
         ∃ z', Run (gcdSubCfg L z X 0 Y) ⟨q_P2F_lv0, mkL (zeros (z' + 1) L) B0⟩)) := by
  induction s with
  | zero => intros; exfalso; omega
  | succ s ih =>
    intro X Y z hsum hX hY
    have htri : X = Y ∨ X < Y ∨ Y < X := by
      by_cases h1 : X = Y
      · exact Or.inl h1
      · by_cases h2 : X < Y
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by omega))
    rcases htri with rfl | hlt | hgt
    · obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
      have hgcd : Nat.gcd (x + 1) (x + 1) = x + 1 := Nat.gcd_self (x + 1)
      constructor
      · intro hg1
        have hx0 : x = 0 := by omega
        subst hx0
        refine ⟨z, ?_⟩
        refine (gcd_eq_end L z 0).trans ?_
        rw [ones_zero, zeros_succ (z + 1), mkL_cons]
        exact Run.refl _
      · intro hgn1
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        refine ⟨z, ?_⟩
        refine (gcd_eq_end L z (x' + 1)).trans ?_
        rw [ones_succ x', mkL_cons]
        refine Run.step (tr_G_halt_chk_1 _ _) ?_
        rw [B0_cons_zero]
        refine Run.sweep (eraseL_B0 tr_G_eclean_1 x' _) ?_
        rw [zeros_succ (z + 1), mkL_cons]
        refine Run.step (tr_G_eclean_0 _ _) ?_
        rw [B0_cons_zero]
        exact Run.refl _
    · obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, Y = (d + 1) + 1 + x := ⟨Y - (x + 1) - 1, by omega⟩
      have hstep := gcd_lt_step L z x d
      have hgcd_eq : Nat.gcd (x + 1) ((d + 1) + 1 + x) = Nat.gcd (x + 1) (d + 1) := by
        have h1 := Nat.gcd_sub_self_right (m := x + 1) (n := (d + 1) + 1 + x) (by omega)
        rw [show (d + 1) + 1 + x - (x + 1) = d + 1 by omega] at h1
        exact h1.symm
      obtain ⟨ih1, ih2⟩ := ih (x + 1) (d + 1) (z + 1) (by omega) (by omega) (by omega)
      constructor
      · intro hg1; rw [hgcd_eq] at hg1; obtain ⟨z', hz'⟩ := ih1 hg1; exact ⟨z', hstep.trans hz'⟩
      · intro hgn1; rw [hgcd_eq] at hgn1; obtain ⟨z', hz'⟩ := ih2 hgn1; exact ⟨z', hstep.trans hz'⟩
    · obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, X = (d + 1) + 1 + y := ⟨X - (y + 1) - 1, by omega⟩
      have hstep := gcd_gt_step L z d y
      have hgcd_eq : Nat.gcd ((d + 1) + 1 + y) (y + 1) = Nat.gcd (d + 1) (y + 1) := by
        rw [Nat.gcd_comm, show (d + 1) + 1 + y = (d + 1) + (y + 1) by omega,
            Nat.gcd_add_self_right, Nat.gcd_comm]
      obtain ⟨ih1, ih2⟩ := ih (d + 1) (y + 1) z (by omega) (by omega) (by omega)
      constructor
      · intro hg1; rw [hgcd_eq] at hg1; obtain ⟨z', hz'⟩ := ih1 hg1; exact ⟨z', hstep.trans hz'⟩
      · intro hgn1; rw [hgcd_eq] at hgn1; obtain ⟨z', hz'⟩ := ih2 hgn1; exact ⟨z', hstep.trans hz'⟩

theorem gcd_coprime (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hg : Nat.gcd U V = 1) :
    ∃ L_h, Run (gcdRoundCfg (ones V ((ones U B0).cons 0)) 0 U V) (haltCfg L_h) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  let L0 := ones (v + 1) ((ones U B0).cons 0)
  have h0 := gcd_round_start L0 0 U v
  obtain ⟨z', hz'⟩ := (gcdSub_loop L0 (U + (v + 1)) U (v + 1) 0 le_rfl hU (by omega)).1 hg
  exact ⟨zeros (z' + 1) L0, h0.trans hz'⟩

theorem gcd_not_coprime (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hg : Nat.gcd U V ≠ 1) :
    Run1 (gcdRoundCfg (ones V ((ones U B0).cons 0)) 0 U V) (asDuCfg U V) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  let L0 := ones (v + 1) ((ones U B0).cons 0)
  have h0 := gcd_round_start L0 0 U v
  obtain ⟨z', hz'⟩ := (gcdSub_loop L0 (U + (v + 1)) U (v + 1) 0 le_rfl hU (by omega)).2 hg
  exact (h0.trans hz').trans_run1 (lv0_to_asDu U (v + 1) (z' + 1) hU (by omega))

end ConjectureMachines.Beal102
