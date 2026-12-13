/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Beal102.Arith
public import Cryptids.Beal102.Subroutines

/-!
# Polymorphic `IsPow3` Gadget Verification (`Cryptids.Beal102.IsPow3`)

Proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`) that for any
left prefix `L : ListBlank (Fin 2)` and any `n ≥ 1`:
- if `isPow3 n = true`, `pEntry L n` reaches `ptOut L n` in at least one step (`isPow3_run_true`);
- if `isPow3 n = false`, `pEntry L n` reaches `pfOut L n` in at least one step (`isPow3_run_false`).
-/

@[expose] public section

namespace ConjectureMachines.Beal102

/-! ## Workspace Configurations of `IsPow3` -/

/-- Common base-start point at `q_OV_z1` on `[L] 0 1^n 0 [0] 1^B 0^∞` (`n ≥ 2, B ≥ 2`). -/
def ovZ1Cfg (L : ListBlank (Fin 2)) (n B : ℕ) : Cfg 102 2 :=
  ⟨q_OV_z1, mkL ((ones n (L.cons 0)).cons 0) ((ones B B0).cons 0)⟩

/-- Inner multiplication unit configuration at `q_MUL_U` on
`[L] 0 1^s 0 1^r 0 1^u 0 [1^v] 0 1^e 0 1^p 0^∞`. -/
def mulCfg (L : ListBlank (Fin 2)) (s r u v e p : ℕ) : Cfg 102 2 :=
  ⟨q_MUL_U, Tape.mk'
    ((ones u ((ones r ((ones s (L.cons 0)).cons 0)).cons 0)).cons 0)
    (ones v ((ones e ((ones p B0).cons 0)).cons 0))⟩

/-! ## `n = 1` Fast Path and `n ≥ 2` Initialization to `ovZ1Cfg` -/

theorem isPow3_one (L : ListBlank (Fin 2)) :
    Run1 (pEntry L 1) (ptOut L 1) := by
  unfold pEntry
  rw [Nat.sub_self, ones_zero, mkL_cons]
  exact Run1.step (tr_P_n1_0 _ _) (Run.refl _)

private theorem pi_to_ovZ1 (L : ListBlank (Fin 2)) (n : ℕ) (hn : 2 ≤ n) :
    Run1 (pEntry L n) (ovZ1Cfg L n 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold pEntry
  rw [show m + 2 - 1 = m + 1 by omega, ones_succ m, mkL_cons]
  refine Run1.step (tr_P_n1_1 _ _) ?_
  rw [ones_succ 0, ones_zero, mk'_cons]
  refine Run.step (tr_PI_rn_1 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_rn_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_z1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_b1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_b2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_OV_lb_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_OV_lb_0 _ _) ?_
  apply Run.eq
  unfold ovZ1Cfg
  rfl

private theorem ovZ1_to_mulCfg (L : ListBlank (Fin 2)) (n B : ℕ) (hn : 2 ≤ n) (hB : 2 ≤ B) :
    Run (ovZ1Cfg L n B) (mulCfg L 0 n 0 B 1 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 2 := ⟨B - 2, by omega⟩
  unfold ovZ1Cfg
  rw [mkL_cons]
  refine Run.step (tr_OV_z1_0 _ _) ?_
  refine Run.sweep (sweepL tr_OV_ln_1 (m + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_OV_ln_0 _ _) ?_
  rw [ones_succ (m + 1), mk'_cons]
  refine Run.step (tr_OV_sh_n0_1 _ _) ?_
  refine Run.sweep (sweepR tr_OV_sh_nr_1 (m + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_OV_sh_nr_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_OV_sh_b_s_0 _ _) ?_
  rw [ones_succ (b' + 1), mk'_cons]
  refine Run.step (tr_OV_sh_b0_1 _ _) ?_
  refine Run.sweep (sweepR tr_OV_sh_br_1 (b' + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_OV_sh_br_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_w5_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_w6_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_w7_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_PI_w8_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MV0_lp_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MP_le_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MP_le_0 _ _) ?_
  rw [← ones_succ (b' + 1)]
  refine Run.sweep (sweepL tr_MP_lb_1 (b' + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MP_lb_0 _ _) ?_
  apply Run.eq
  unfold mulCfg
  simp only [ones_zero, ← ones_succ (m + 1)]
  rfl

/-! ## Inner Unit Transfers (`q_MUL_U`) -/

private theorem mul_unit_ok (L : ListBlank (Fin 2)) (s r u v e p : ℕ) :
    Run (mulCfg L s (r + 1) u (v + 1) e p) (mulCfg L (s + 1) r (u + 1) v e p) := by
  unfold mulCfg
  rw [ones_succ v, mk'_cons]
  refine Run.step (tr_MUL_U_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MU_fill_0 _ _) ?_
  refine Run.sweep (sweepL tr_MU_lu_1 u _ _) ?_
  rw [← ones_succ' u, mkL_cons]
  refine Run.step (tr_MU_lu_0 _ _) ?_
  rw [ones_succ r, mkL_cons]
  refine Run.step (tr_MU_chk_r_1 _ _) ?_
  refine Run.sweep (sweepL tr_MU_lr_1 r _ _) ?_
  rw [← ones_succ' r, mkL_cons]
  refine Run.step (tr_MU_lr_0 _ _) ?_
  rw [ones_succ r, mk'_cons]
  refine Run.step (tr_MU_dec_r_1 _ _) ?_
  refine Run.sweep (sweepR tr_MU_rr_1 r _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_MU_rr_0 _ _) ?_
  refine Run.sweep (sweepR tr_MU_ru_1 (u + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_MU_ru_0 _ _) ?_
  apply Run.eq
  rw [← ones_succ s]

private theorem mul_units_ok (L : ListBlank (Fin 2)) (k s r u v e p : ℕ) :
    Run (mulCfg L s (r + k) u (v + k) e p) (mulCfg L (s + k) r (u + k) v e p) := by
  induction k generalizing s u with
  | zero => simp only [Nat.add_zero]; exact Run.refl _
  | succ k ih =>
    rw [show r + (k + 1) = (r + k) + 1 by omega, show v + (k + 1) = (v + k) + 1 by omega]
    refine (mul_unit_ok L s (r + k) u (v + k) e p).trans ?_
    rw [show s + (k + 1) = (s + 1) + k by omega, show u + (k + 1) = (u + 1) + k by omega]
    exact ih (s + 1) (u + 1)

/-! ## `v = 0` Ruler Reset & Decrement `p` (`q_MV0_*`) -/

private theorem mul_v0_to_cp (L : ListBlank (Fin 2)) (s r b e p' : ℕ) :
    Run (mulCfg L s r b 0 e (p' + 1))
      ⟨q_MV0_cp, mkL (ones p' ((ones e ((ones b
        (((ones r ((ones s (L.cons 0)).cons 0)).cons 0).cons 0)).cons 0)).cons 0)) B0⟩ := by
  unfold mulCfg
  rw [ones_zero, mk'_cons]
  refine Run.step (tr_MUL_U_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MV0_fh_0 _ _) ?_
  refine Run.sweep (sweepL tr_MV0_lb_1 b _ _) ?_
  rw [← ones_succ' b, mkL_cons]
  refine Run.step (tr_MV0_lb_0 _ _) ?_
  rw [ones_succ b, mk'_cons]
  refine Run.step (tr_MV0_z0_1 _ _) ?_
  refine Run.sweep (sweepR tr_MV0_rb_1 b _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_MV0_rb_0 _ _) ?_
  refine Run.sweep (sweepR tr_MV0_re_1 e _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_MV0_re_0 _ _) ?_
  refine Run.sweep (sweepR tr_MV0_rp_1 (p' + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_MV0_rp_0 _ _) ?_
  rw [B0_cons_zero, ones_succ p', mkL_cons]
  refine Run.step (tr_MV0_dp_1 _ _) ?_
  rw [B0_cons_zero]
  exact Run.refl _

private theorem mul_chunk_more (L : ListBlank (Fin 2)) (s r b e p'' : ℕ)
    (hr : b ≤ r) :
    Run (mulCfg L s r 0 b e (p'' + 2)) (mulCfg L (s + b) (r - b) 0 b e (p'' + 1)) := by
  have hu := mul_units_ok L b s (r - b) 0 0 e (p'' + 2)
  rw [show r - b + b = r by omega, Nat.zero_add] at hu
  refine hu.trans ?_
  refine (mul_v0_to_cp L (s + b) (r - b) b e (p'' + 1)).trans ?_
  rw [ones_succ p'', mkL_cons]
  refine Run.step (tr_MV0_cp_1 _ _) ?_
  refine Run.sweep (sweepL tr_MV0_lp_1 p'' _ _) ?_
  rw [← ones_succ' p'' B0, mkL_cons]
  refine Run.step (tr_MV0_lp_0 _ _) ?_
  refine Run.sweep (sweepL tr_MP_le_1 e _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MP_le_0 _ _) ?_
  refine Run.sweep (sweepL tr_MP_lb_1 b _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MP_lb_0 _ _) ?_
  exact Run.refl _

/-! ## Overflow Handler (`r = 0` mid-chunk: `q_OV_*`) -/

private theorem mul_overflow (L : ListBlank (Fin 2)) (n b u v e p' : ℕ)
    (hn : 2 ≤ n) (huv : u + (v + 1) = b) :
    (e = 2 → Run (mulCfg L n 0 u (v + 1) 2 (p' + 1)) (pfOut L n)) ∧
    (3 ≤ e → Run (mulCfg L n 0 u (v + 1) e (p' + 1)) (ovZ1Cfg L n (b + 1))) := by
  have hpre : Run (mulCfg L n 0 u (v + 1) e (p' + 1))
      ⟨q_OV_lp, mkL (zeros (p' + 2)
        (ones e ((ones (b + 1) (((ones n (L.cons 0)).cons 0).cons 0)).cons 0))) B0⟩ := by
    unfold mulCfg
    rw [ones_zero, ones_succ v, mk'_cons]
    refine Run.step (tr_MUL_U_1 _ _) ?_
    rw [mkL_cons]
    refine Run.step (tr_MU_fill_0 _ _) ?_
    refine Run.sweep (sweepL tr_MU_lu_1 u _ _) ?_
    rw [← ones_succ' u, mkL_cons]
    refine Run.step (tr_MU_lu_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (tr_MU_chk_r_0 _ _) ?_
    rw [mk'_cons]
    refine Run.step (tr_OV_s0_0 _ _) ?_
    refine Run.sweep (sweepR tr_OV_ru_1 (u + 1) _ _) ?_
    rw [mk'_cons]
    refine Run.step (tr_OV_ru_0 _ _) ?_
    refine Run.sweep (sweepR tr_OV_rv_1 v _ _) ?_
    have hmerge : ones v ((ones (u + 1) (((ones n (L.cons 0)).cons 0).cons 0)).cons 1) =
        ones (b + 1) (((ones n (L.cons 0)).cons 0).cons 0) := by
      rw [← ones_succ' v, ← ones_add, show v + 1 + (u + 1) = b + 1 by omega]
    rw [hmerge, mk'_cons]
    refine Run.step (tr_OV_rv_0 _ _) ?_
    refine Run.sweep (sweepR tr_OV_re_1 e _ _) ?_
    rw [mk'_cons]
    refine Run.step (tr_OV_re_0 _ _) ?_
    refine Run.sweep (eraseR tr_OV_ep_1 (p' + 1) _ _) ?_
    rw [mk'_B0]
    refine Run.step (tr_OV_ep_0 _ _) ?_
    rw [B0_cons_zero, ← zeros_succ' (p' + 1)]
    exact Run.refl _
  constructor
  · rintro rfl
    refine hpre.trans ?_
    refine Run.sweep (skipZeroL_B0 tr_OV_lp_0 (p' + 2) _) ?_
    rw [ones_succ 1, mkL_cons]
    refine Run.step (tr_OV_lp_1 _ _) ?_
    rw [B0_cons_zero, ones_succ 0, ones_zero, mkL_cons]
    refine Run.step (tr_OV_e1_1 _ _) ?_
    rw [B0_cons_zero, mkL_cons]
    refine Run.step (tr_OV_e2_0 _ _) ?_
    rw [B0_cons_zero]
    refine Run.sweep (eraseL_B0 tr_OV_eb_f2_1 (b + 1) _) ?_
    rw [mkL_cons]
    refine Run.step (tr_OV_eb_f2_0 _ _) ?_
    rw [B0_cons_zero, mkL_cons]
    refine Run.step (tr_OV_fn_0 _ _) ?_
    rw [B0_cons_zero]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 = (m + 1) + 1 by omega, ones_succ (m + 1), mkL_cons]
    refine Run.step (tr_OV_fn_1 _ _) ?_
    apply Run.eq
    unfold pfOut
    rw [show m + 2 - 1 = m + 1 by omega]
    rfl
  · intro he3
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 3 := ⟨e - 3, by omega⟩
    refine hpre.trans ?_
    refine Run.sweep (skipZeroL_B0 tr_OV_lp_0 (p' + 2) _) ?_
    rw [show e' + 3 = (e' + 2) + 1 by omega, ones_succ (e' + 2), mkL_cons]
    refine Run.step (tr_OV_lp_1 _ _) ?_
    rw [B0_cons_zero, show e' + 2 = (e' + 1) + 1 by omega, ones_succ (e' + 1), mkL_cons]
    refine Run.step (tr_OV_e1_1 _ _) ?_
    rw [B0_cons_zero, ones_succ e', mkL_cons]
    refine Run.step (tr_OV_e2_1 _ _) ?_
    rw [B0_cons_zero]
    refine Run.sweep (eraseL_B0 tr_OV_e3_1 e' _) ?_
    rw [mkL_cons]
    refine Run.step (tr_OV_e3_0 _ _) ?_
    rw [B0_cons_zero]
    refine Run.sweep (sweepL tr_OV_lb_1 (b + 1) _ _) ?_
    rw [mkL_cons]
    refine Run.step (tr_OV_lb_0 _ _) ?_
    exact Run.refl _

/-! ## Round-End (`q_MR_*`), Exact Match (`q_EX_*`), and `00`-Shuttle (`q_NR_*`) -/

private theorem mul_round_end_to_mr (L : ListBlank (Fin 2)) (s_pre r b e : ℕ) :
    Run (mulCfg L s_pre (r + b) 0 b e 1)
      ⟨q_MR_chk_r, mkL (ones r ((ones (s_pre + b) (L.cons 0)).cons 0))
        ((ones (b + 1) ((ones (e + 1) ((ones 1 B0).cons 0)).cons 0)).cons 0)⟩ := by
  have hu := mul_units_ok L b s_pre r 0 0 e 1
  rw [Nat.zero_add] at hu
  refine hu.trans ?_
  refine (mul_v0_to_cp L (s_pre + b) r b e 0).trans ?_
  rw [ones_zero, mkL_cons]
  refine Run.step (tr_MV0_cp_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_MR_p0_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_MR_p1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MR_s0_0 _ _) ?_
  refine Run.sweep (sweepL tr_MR_le_1 (e + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MR_le_0 _ _) ?_
  refine Run.sweep (sweepL tr_MR_lb_1 b _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_MR_lb_0 _ _) ?_
  rw [← ones_succ b, mkL_cons]
  refine Run.step (tr_MR_z1_0 _ _) ?_
  exact Run.refl _

private theorem mr_exact_match (L : ListBlank (Fin 2)) (n b e : ℕ) (hn : 2 ≤ n) (he1 : 1 ≤ e) :
    (e < 3 →
      Run ⟨q_MR_chk_r, mkL (ones 0 ((ones n (L.cons 0)).cons 0))
            ((ones (b + 1) ((ones (e + 1) ((ones 1 B0).cons 0)).cons 0)).cons 0)⟩
        (pfOut L n)) ∧
    (3 ≤ e →
      Run ⟨q_MR_chk_r, mkL (ones 0 ((ones n (L.cons 0)).cons 0))
            ((ones (b + 1) ((ones (e + 1) ((ones 1 B0).cons 0)).cons 0)).cons 0)⟩
        (ptOut L n)) := by
  obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 1 := ⟨e - 1, by omega⟩
  have hpre :
      Run ⟨q_MR_chk_r, mkL (ones 0 ((ones n (L.cons 0)).cons 0))
            ((ones (b + 1) ((ones (e0 + 2) ((ones 1 B0).cons 0)).cons 0)).cons 0)⟩
        ⟨q_EX_e1, mkL (ones e0 ((zeros (b + 3) (ones n (L.cons 0))).cons 0)) B0⟩ := by
    rw [ones_zero, mkL_cons]
    refine Run.step (tr_MR_chk_r_0 _ _) ?_
    rw [mk'_cons]
    refine Run.step (tr_EX_s0_0 _ _) ?_
    refine Run.sweep (eraseR tr_EX_rb_1 (b + 1) _ _) ?_
    rw [mk'_cons]
    refine Run.step (tr_EX_rb_0 _ _) ?_
    refine Run.sweep (sweepR tr_EX_re_1 (e0 + 2) _ _) ?_
    rw [mk'_cons]
    refine Run.step (tr_EX_re_0 _ _) ?_
    rw [ones_succ 0, ones_zero, mk'_cons]
    refine Run.step (tr_EX_ep1_1 _ _) ?_
    rw [B0_cons_zero, mkL_cons]
    refine Run.step (tr_EX_ep0_0 _ _) ?_
    rw [B0_cons_zero, show e0 + 2 = (e0 + 1) + 1 by omega, ones_succ (e0 + 1), mkL_cons]
    refine Run.step (tr_EX_de_plus_1 _ _) ?_
    rw [B0_cons_zero, ones_succ e0, mkL_cons]
    refine Run.step (tr_EX_d1_1 _ _) ?_
    rw [B0_cons_zero]
    apply Run.eq
    congr 3
    rw [zeros_succ' (b + 2), zeros_succ' (b + 1)]
  constructor
  · intro hlt3
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hcases : e0 = 0 ∨ e0 = 1 := by
      by_cases h0 : e0 = 0
      · exact Or.inl h0
      · exact Or.inr (by omega)
    rcases hcases with rfl | rfl
    · refine hpre.trans ?_
      rw [ones_zero, mkL_cons]
      refine Run.step (tr_EX_e1_0 _ _) ?_
      rw [B0_cons_zero]
      refine Run.sweep (skipZeroL_B0 tr_OV_fn_0 (b + 3) _) ?_
      rw [show m + 2 = (m + 1) + 1 by omega, ones_succ (m + 1), mkL_cons]
      refine Run.step (tr_OV_fn_1 _ _) ?_
      apply Run.eq
      unfold pfOut
      rw [show m + 2 - 1 = m + 1 by omega]
      rfl
    · refine hpre.trans ?_
      rw [ones_succ 0, ones_zero, mkL_cons]
      refine Run.step (tr_EX_e1_1 _ _) ?_
      rw [B0_cons_zero, mkL_cons]
      refine Run.step (tr_EX_e2_0 _ _) ?_
      rw [B0_cons_zero]
      refine Run.sweep (skipZeroL_B0 tr_OV_fn_0 (b + 3) _) ?_
      rw [show m + 2 = (m + 1) + 1 by omega, ones_succ (m + 1), mkL_cons]
      refine Run.step (tr_OV_fn_1 _ _) ?_
      apply Run.eq
      unfold pfOut
      rw [show m + 2 - 1 = m + 1 by omega]
      rfl
  · intro hge3
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', e0 = e' + 2 := ⟨e0 - 2, by omega⟩
    refine hpre.trans ?_
    rw [show e' + 2 = (e' + 1) + 1 by omega, ones_succ (e' + 1), mkL_cons]
    refine Run.step (tr_EX_e1_1 _ _) ?_
    rw [B0_cons_zero, ones_succ e', mkL_cons]
    refine Run.step (tr_EX_e2_1 _ _) ?_
    rw [B0_cons_zero]
    refine Run.sweep (eraseL_B0 tr_EX_e3_1 e' _) ?_
    rw [mkL_cons]
    refine Run.step (tr_EX_e3_0 _ _) ?_
    rw [B0_cons_zero]
    refine Run.sweep (skipZeroL_B0 tr_EX_tn_0 (b + 3) _) ?_
    rw [show m + 2 = (m + 1) + 1 by omega, ones_succ (m + 1), mkL_cons]
    refine Run.step (tr_EX_tn_1 _ _) ?_
    refine Run.sweep (sweepL tr_PT_ln_1 (m + 1) _ _) ?_
    rw [← ones_succ' (m + 1) B0, mkL_cons]
    refine Run.step (tr_PT_ln_0 _ _) ?_
    exact Run.refl _

def nrCsCfg (L : ListBlank (Fin 2)) (s_rem r_acc b e p_acc : ℕ) : Cfg 102 2 :=
  ⟨q_NR_cs, mkL (ones s_rem (L.cons 0))
    (((ones r_acc ((ones (b + 1)
      ((ones (e + 1) ((ones p_acc B0).cons 0)).cons 0)).cons 0)).cons 0).cons 0)⟩

private theorem nr_shuttle_step (L : ListBlank (Fin 2)) (s_rem r' b e p' : ℕ) :
    Run (nrCsCfg L (s_rem + 1) (r' + 1) b e (p' + 1))
      (nrCsCfg L s_rem (r' + 2) b e (p' + 2)) := by
  unfold nrCsCfg
  rw [ones_succ s_rem, mkL_cons]
  refine Run.step (tr_NR_cs_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_NR_f1_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_NR_f2_0 _ _) ?_
  refine Run.sweep (sweepR tr_NR_r1_1 (r' + 1) _ _) ?_
  rw [← ones_succ' (r' + 1), mk'_cons]
  refine Run.step (tr_NR_r1_0 _ _) ?_
  rw [ones_succ b, mk'_cons]
  refine Run.step (tr_NR_r0_1 _ _) ?_
  refine Run.sweep (sweepR tr_NR_r1_1 b _ _) ?_
  rw [← ones_succ' b, mk'_cons]
  refine Run.step (tr_NR_r1_0 _ _) ?_
  rw [ones_succ e, mk'_cons]
  refine Run.step (tr_NR_r0_1 _ _) ?_
  refine Run.sweep (sweepR tr_NR_r1_1 e _ _) ?_
  rw [← ones_succ' e, mk'_cons]
  refine Run.step (tr_NR_r1_0 _ _) ?_
  rw [ones_succ p', mk'_cons]
  refine Run.step (tr_NR_r0_1 _ _) ?_
  refine Run.sweep (sweepR tr_NR_r1_1 p' _ _) ?_
  rw [← ones_succ' p', mk'_B0]
  refine Run.step (tr_NR_r1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (tr_NR_r0_0 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (tr_NR_app_0 _ _) ?_
  refine Run.sweep (sweepL tr_NR_l1_1 (p' + 1) _ _) ?_
  rw [← ones_succ' (p' + 1) B0, mkL_cons]
  refine Run.step (tr_NR_l1_0 _ _) ?_
  rw [ones_succ e, mkL_cons]
  refine Run.step (tr_NR_l0_1 _ _) ?_
  refine Run.sweep (sweepL tr_NR_l1_1 e _ _) ?_
  rw [← ones_succ' e, mkL_cons]
  refine Run.step (tr_NR_l1_0 _ _) ?_
  rw [ones_succ b, mkL_cons]
  refine Run.step (tr_NR_l0_1 _ _) ?_
  refine Run.sweep (sweepL tr_NR_l1_1 b _ _) ?_
  rw [← ones_succ' b, mkL_cons]
  refine Run.step (tr_NR_l1_0 _ _) ?_
  rw [show r' + 1 + 1 = (r' + 1) + 1 by rfl, ones_succ (r' + 1), mkL_cons]
  refine Run.step (tr_NR_l0_1 _ _) ?_
  refine Run.sweep (sweepL tr_NR_l1_1 (r' + 1) _ _) ?_
  rw [← ones_succ' (r' + 1), mkL_cons]
  refine Run.step (tr_NR_l1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (tr_NR_l0_0 _ _) ?_
  exact Run.refl _

private theorem nr_shuttle_steps (L : ListBlank (Fin 2)) (k r' b e p' : ℕ) :
    Run (nrCsCfg L k (r' + 1) b e (p' + 1))
      (nrCsCfg L 0 (r' + 1 + k) b e (p' + 1 + k)) := by
  induction k generalizing r' p' with
  | zero => simp only [Nat.add_zero]; exact Run.refl _
  | succ k ih =>
    refine (nr_shuttle_step L k r' b e p').trans ?_
    have h := ih (r' + 1) (p' + 1)
    rw [show r' + 1 + 1 + k = r' + 1 + (k + 1) by omega,
        show p' + 1 + 1 + k = p' + 1 + (k + 1) by omega] at h
    exact h

private theorem mr_next_round (L : ListBlank (Fin 2)) (s_tot r' b e : ℕ) (hs : 1 ≤ s_tot) :
    Run ⟨q_MR_chk_r, mkL (ones (r' + 1) ((ones s_tot (L.cons 0)).cons 0))
          ((ones (b + 1) ((ones (e + 1) ((ones 1 B0).cons 0)).cons 0)).cons 0)⟩
      (mulCfg L 0 (s_tot + (r' + 1)) 0 b (e + 1) s_tot) := by
  obtain ⟨sm, rfl⟩ : ∃ sm, s_tot = sm + 1 := ⟨s_tot - 1, by omega⟩
  rw [ones_succ r', mkL_cons]
  refine Run.step (tr_MR_chk_r_1 _ _) ?_
  refine Run.sweep (sweepL tr_NR_init_lr_1 r' _ _) ?_
  rw [← ones_succ' r', mkL_cons]
  refine Run.step (tr_NR_init_lr_0 _ _) ?_
  rw [ones_succ sm, mkL_cons]
  refine Run.step (tr_NR_init_ds_1 _ _) ?_
  refine (nr_shuttle_steps L sm r' b e 0).trans ?_
  unfold nrCsCfg
  rw [ones_zero, mkL_cons]
  refine Run.step (tr_NR_cs_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_NR_dn1_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (tr_NR_dn2_0 _ _) ?_
  refine Run.sweep (sweepR tr_NR_dnr_1 (r' + 1 + sm) _ _) ?_
  rw [← ones_succ' (r' + 1 + sm), mk'_cons]
  refine Run.step (tr_NR_dnr_0 _ _) ?_
  rw [ones_succ b, mk'_cons]
  refine Run.step (tr_NR_dnb_1 _ _) ?_
  apply Run.eq
  unfold mulCfg
  simp only [ones_zero]
  rw [show r' + 1 + sm + 1 = sm + 1 + (r' + 1) by omega,
      show 0 + 1 + sm = sm + 1 by omega]

/-! ## Multi-Chunk Multiplication (`p * b` vs `n`) -/

private theorem mul_chunks_ok (L : ListBlank (Fin 2)) (k s r b e p_rem : ℕ)
    (hr : k * b ≤ r) :
    Run (mulCfg L s r 0 b e (p_rem + 1 + k))
      (mulCfg L (s + k * b) (r - k * b) 0 b e (p_rem + 1)) := by
  induction k generalizing s r with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]; exact Run.refl _
  | succ k ih =>
    have hb_le : b ≤ r := by
      rw [Nat.succ_mul] at hr; omega
    rw [show p_rem + 1 + (k + 1) = (p_rem + k) + 2 by omega]
    refine (mul_chunk_more L s r b e (p_rem + k) hb_le).trans ?_
    have h2 : k * b ≤ r - b := by
      rw [Nat.succ_mul] at hr; omega
    have hih := ih (s + b) (r - b) h2
    rw [show p_rem + 1 + k = p_rem + k + 1 by omega,
        show s + b + k * b = s + (k + 1) * b by rw [Nat.succ_mul]; omega,
        show r - b - k * b = r - (k + 1) * b by rw [Nat.succ_mul]; omega] at hih
    exact hih

/-- One full fitting multiplication round from `mulCfg L 0 n 0 b e p` (`p * b ≤ n`). -/
private theorem mul_round_fit (L : ListBlank (Fin 2)) (n b e p : ℕ)
    (_hn : 2 ≤ n) (_hb : 2 ≤ b) (_he : 1 ≤ e) (hp : 1 ≤ p) (hfit : p * b ≤ n) :
    Run (mulCfg L 0 n 0 b e p)
      ⟨q_MR_chk_r, mkL (ones (n - p * b) ((ones (p * b) (L.cons 0)).cons 0))
        ((ones (b + 1) ((ones (e + 1) ((ones 1 B0).cons 0)).cons 0)).cons 0)⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 1 + k := ⟨p - 1, by omega⟩
  have h1 : k * b ≤ n := by
    rw [Nat.add_mul, Nat.one_mul] at hfit; omega
  have hc := mul_chunks_ok L k 0 n b e 0 h1
  rw [Nat.zero_add, Nat.zero_add] at hc
  refine hc.trans ?_
  have h2 : n - k * b = (n - (1 + k) * b) + b := by
    rw [Nat.add_mul, Nat.one_mul] at hfit ⊢; omega
  rw [h2]
  have hm := mul_round_end_to_mr L (k * b) (n - (1 + k) * b) b e
  rw [show k * b + b = (1 + k) * b by rw [Nat.add_mul, Nat.one_mul]; omega] at hm
  exact hm

private theorem mul_round_overflow (L : ListBlank (Fin 2)) (n b e p : ℕ)
    (hn : 2 ≤ n) (hb : 2 ≤ b) (_hp : 1 ≤ p) (hov : n < p * b) :
    (e = 2 → Run (mulCfg L 0 n 0 b 2 p) (pfOut L n)) ∧
    (3 ≤ e → Run (mulCfg L 0 n 0 b e p) (ovZ1Cfg L n (b + 1))) := by
  let q := n / b
  have hdiv : b * q + n % b = n := Nat.div_add_mod n b
  have hqb : q * b ≤ n := by rw [Nat.mul_comm]; omega
  have hmod_lt : n % b < b := Nat.mod_lt n (by omega)
  have hq_lt_p : q < p := by
    by_cases hge : p ≤ q
    · exfalso
      have hpm : p * b ≤ q * b := Nat.mul_le_mul hge (Nat.le_refl b)
      omega
    · omega
  obtain ⟨p_rem, hp_eq⟩ : ∃ p_rem, p = p_rem + 1 + q := ⟨p - 1 - q, by omega⟩
  have hreach : Run (mulCfg L 0 n 0 b e p)
      (mulCfg L n 0 (n % b) (b - n % b - 1 + 1) e (p_rem + 1)) := by
    rw [hp_eq]
    refine (mul_chunks_ok L q 0 n b e p_rem hqb).trans ?_
    rw [Nat.zero_add]
    have hu := mul_units_ok L (n % b) (q * b) 0 0 (b - n % b) e (p_rem + 1)
    rw [Nat.zero_add] at hu
    have hrem : n - q * b = n % b := by rw [Nat.mul_comm]; omega
    have hb_eq : (b - n % b) + (n % b) = b := by omega
    have hsum : q * b + n % b = n := by rw [Nat.mul_comm]; omega
    have hsub1 : b - n % b = b - n % b - 1 + 1 := by omega
    rw [hrem]
    rw [hb_eq, hsum, hsub1] at hu
    exact hu
  have hov_end := mul_overflow L n b (n % b) (b - n % b - 1) e p_rem hn (by omega)
  constructor
  · rintro rfl; exact hreach.trans (hov_end.1 rfl)
  · intro he3; exact hreach.trans (hov_end.2 he3)

/-! ## Matching `hasExpFrom` and `hasBaseFrom` -/

private theorem add_one_le_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k + 1 ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ k + 1 := by omega
    have hmul : (k + 1) * 2 ≤ b ^ k * b := Nat.mul_le_mul ih hb
    rw [Nat.pow_succ]
    omega

private theorem ovZ1_lt_sq (L : ListBlank (Fin 2)) (n b : ℕ)
    (hn : 2 ≤ n) (hb : 2 ≤ b) (hbn : b ≤ n) (hlt2 : n < b ^ 2) :
    Run (ovZ1Cfg L n b) (pfOut L n) := by
  refine (ovZ1_to_mulCfg L n b hn hb).trans ?_
  by_cases hbeq : b = n
  · subst hbeq
    have hfit := mul_round_fit L b b 1 1 hn hb le_rfl le_rfl (by simp)
    rw [Nat.one_mul, Nat.sub_self] at hfit
    exact hfit.trans ((mr_exact_match L b b 1 hn le_rfl).1 (by omega))
  · have hblt : b < n := by omega
    have hfit := mul_round_fit L n b 1 1 hn hb le_rfl le_rfl (by simp; omega)
    rw [Nat.one_mul] at hfit
    refine hfit.trans ?_
    obtain ⟨r', hr'⟩ : ∃ r', n - b = r' + 1 := ⟨n - b - 1, by omega⟩
    rw [hr']
    have hnr := mr_next_round L b r' b 1 (by omega)
    rw [show b + (r' + 1) = n by omega] at hnr
    refine hnr.trans ?_
    have hov : n < b * b := by
      rw [show b ^ 2 = b * b by rw [Nat.pow_succ, Nat.pow_one]] at hlt2
      exact hlt2
    exact (mul_round_overflow L n b 2 b hn hb (by omega) hov).1 rfl

private theorem hasBaseFrom_false_of_lt_sq (n b fuel : ℕ) (hlt : n < b ^ 2) :
    hasBaseFrom n b fuel = false := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [hasBaseFrom_succ]
    simp [hlt]

private theorem exp_loop_spec (L : ListBlank (Fin 2)) (n b : ℕ)
    (hn : 2 ≤ n) (hb : 2 ≤ b) (hb2 : b ^ 2 ≤ n) :
    ∀ fuel e : ℕ, 1 ≤ e → b ^ (e - 1) < n → n - e ≤ fuel →
      ((hasExpFrom n b e fuel = true → Run (mulCfg L 0 n 0 b e (b ^ (e - 1))) (ptOut L n)) ∧
       (hasExpFrom n b e fuel = false →
         (b ^ 2 = n ∧ Run (mulCfg L 0 n 0 b e (b ^ (e - 1))) (pfOut L n)) ∨
         (b ^ 2 < n ∧ Run (mulCfg L 0 n 0 b e (b ^ (e - 1))) (ovZ1Cfg L n (b + 1))))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he hpow_lt hfuel
    exfalso
    have hle : (e - 1) + 1 ≤ b ^ (e - 1) := add_one_le_pow hb (e - 1)
    omega
  | succ fuel ih =>
    intro e he hpow_lt hfuel
    have hp_pos : 1 ≤ b ^ (e - 1) := Nat.pow_pos (by omega)
    have hpb : b ^ (e - 1) * b = b ^ e := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [hasExpFrom_succ]
    by_cases heq : b ^ e = n
    · simp only [beq_iff_eq.mpr heq, ↓reduceIte]
      have hfit : b ^ (e - 1) * b ≤ n := by omega
      have hmr := mul_round_fit L n b e (b ^ (e - 1)) hn hb he hp_pos hfit
      rw [hpb, heq, Nat.sub_self] at hmr
      by_cases he3 : 3 ≤ e
      · simp only [decide_eq_true he3]
        constructor
        · intro _; exact hmr.trans ((mr_exact_match L n b e hn he).2 he3)
        · intro h; cases h
      · have hdec : decide (3 ≤ e) = false := decide_eq_false he3
        rw [hdec]
        have he2 : e = 2 := by
          by_cases he1 : e = 1
          · exfalso; subst he1; rw [Nat.pow_one] at heq
            have : b * 2 ≤ b * b := Nat.mul_le_mul (Nat.le_refl b) hb
            rw [Nat.pow_succ, Nat.pow_one] at hb2
            omega
          · omega
        constructor
        · intro h; cases h
        · intro _
          refine Or.inl ⟨?_, hmr.trans ((mr_exact_match L n b e hn he).1 (by omega))⟩
          subst he2; exact heq
    · have hneq : (b ^ e == n) = false := beq_eq_false_iff_ne.mpr heq
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : n < b ^ e
      · simp only [hgt, ↓reduceIte]
        have he3 : 3 ≤ e := by
          by_cases hle2 : e ≤ 2
          · exfalso
            have hle_pow : b ^ e ≤ b ^ 2 := Nat.pow_le_pow_right (by omega) hle2
            omega
          · omega
        have hb2_lt : b ^ 2 < n := by
          have hle_pow : b ^ 2 ≤ b ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hov := (mul_round_overflow L n b e (b ^ (e - 1)) hn hb hp_pos (by omega)).2 he3
        constructor
        · intro h; cases h
        · intro _; exact Or.inr ⟨hb2_lt, hov⟩
      · simp only [hgt, ↓reduceIte]
        have hlt : b ^ e < n := by omega
        have he_lt_n : e < n := Nat.lt_trans (base_pow_gt_exp hb e) hlt
        have hmr := mul_round_fit L n b e (b ^ (e - 1)) hn hb he hp_pos (by omega)
        rw [hpb] at hmr
        obtain ⟨r', hr'⟩ : ∃ r', n - b ^ e = r' + 1 := ⟨n - b ^ e - 1, by omega⟩
        rw [hr'] at hmr
        have hnr := mr_next_round L (b ^ e) r' b e (Nat.pow_pos (by omega))
        rw [show b ^ e + (r' + 1) = n by omega] at hnr
        have hstep : Run (mulCfg L 0 n 0 b e (b ^ (e - 1)))
            (mulCfg L 0 n 0 b (e + 1) (b ^ ((e + 1) - 1))) := by
          rw [Nat.add_sub_cancel]
          exact hmr.trans hnr
        obtain ⟨ih_t, ih_f⟩ := ih (e + 1) (by omega)
          (by rw [Nat.add_sub_cancel]; exact hlt) (by omega)
        constructor
        · intro ht; exact hstep.trans (ih_t ht)
        · intro hf
          rcases ih_f hf with ⟨hsq, hrun⟩ | ⟨hsq, hrun⟩
          · exact Or.inl ⟨hsq, hstep.trans hrun⟩
          · exact Or.inr ⟨hsq, hstep.trans hrun⟩

private theorem base_loop_spec (L : ListBlank (Fin 2)) (n : ℕ) (hn : 2 ≤ n) :
    ∀ fuel b : ℕ, 2 ≤ b → b ≤ n → n + 1 - b ≤ fuel →
      ((hasBaseFrom n b fuel = true → Run (ovZ1Cfg L n b) (ptOut L n)) ∧
       (hasBaseFrom n b fuel = false → Run (ovZ1Cfg L n b) (pfOut L n))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b _ hbn hfuel
    exfalso; omega
  | succ fuel ih =>
    intro b hb hbn hfuel
    rw [hasBaseFrom_succ]
    by_cases hlt2 : n < b ^ 2
    · simp only [hlt2, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro _; exact ovZ1_lt_sq L n b hn hb hbn hlt2
    · simp only [hlt2, ↓reduceIte]
      have hb2 : b ^ 2 ≤ n := by omega
      have hstart := ovZ1_to_mulCfg L n b hn hb
      have hexp_spec := exp_loop_spec L n b hn hb hb2 n 1 le_rfl
        (by rw [Nat.sub_self, Nat.pow_zero]; omega) (by omega)
      rw [Nat.sub_self, Nat.pow_zero] at hexp_spec
      cases hexp : hasExpFrom n b 1 n with
      | true =>
        simp only [↓reduceIte]
        constructor
        · intro _; exact hstart.trans (hexp_spec.1 hexp)
        · intro h; cases h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hexp_spec.2 hexp with ⟨hsq, hpf⟩ | ⟨hb2_lt, hov⟩
        · have hnext_lt : n < (b + 1) ^ 2 := by
            rw [← hsq]
            exact Nat.pow_lt_pow_left (by omega) (by decide)
          rw [hasBaseFrom_false_of_lt_sq n (b + 1) fuel hnext_lt]
          constructor
          · intro h; cases h
          · intro _; exact hstart.trans hpf
        · have hb1_le_n : b + 1 ≤ n := by
            have h1 : b * 2 ≤ b * b := Nat.mul_le_mul (Nat.le_refl b) hb
            rw [Nat.pow_succ, Nat.pow_one] at hb2_lt
            omega
          obtain ⟨ih_t, ih_f⟩ := ih (b + 1) (by omega) hb1_le_n (by omega)
          constructor
          · intro ht; exact (hstart.trans hov).trans (ih_t ht)
          · intro hf; exact (hstart.trans hov).trans (ih_f hf)

/-! ## Top-Level Polymorphic `IsPow3` Specifications -/

/-- Whenever `isPow3 n = true` (`n ≥ 1`), `pEntry L n` reaches `ptOut L n` in `≥ 1` steps. -/
theorem isPow3_run_true (L : ListBlank (Fin 2)) (n : ℕ) (hn : 1 ≤ n) (h : isPow3 n = true) :
    Run1 (pEntry L n) (ptOut L n) := by
  unfold isPow3 at h
  by_cases hn1 : n = 1
  · subst hn1; exact isPow3_one L
  · have hne1 : (n == 1) = false := beq_eq_false_iff_ne.mpr hn1
    rw [hne1] at h
    have hn2 : 2 ≤ n := by omega
    have hnl2 : ¬ (n < 2) := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hnl2] at h
    exact (pi_to_ovZ1 L n hn2).trans_run ((base_loop_spec L n hn2 n 2 le_rfl hn2 (by omega)).1 h)

/-- Whenever `isPow3 n = false` (`n ≥ 1`, hence `n ≥ 2`), `pEntry L n` reaches `pfOut L n` in
`≥ 1` steps. -/
theorem isPow3_run_false (L : ListBlank (Fin 2)) (n : ℕ) (hn : 1 ≤ n) (h : isPow3 n = false) :
    Run1 (pEntry L n) (pfOut L n) := by
  unfold isPow3 at h
  by_cases hn1 : n = 1
  · subst hn1; simp at h
  · have hne1 : (n == 1) = false := beq_eq_false_iff_ne.mpr hn1
    rw [hne1] at h
    have hn2 : 2 ≤ n := by omega
    have hnl2 : ¬ (n < 2) := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hnl2] at h
    exact (pi_to_ovZ1 L n hn2).trans_run ((base_loop_spec L n hn2 n 2 le_rfl hn2 (by omega)).2 h)

end ConjectureMachines.Beal102

