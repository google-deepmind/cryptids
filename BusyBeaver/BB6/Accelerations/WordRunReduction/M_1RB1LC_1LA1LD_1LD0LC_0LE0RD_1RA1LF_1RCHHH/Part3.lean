/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Shared Proof Module `Part3` for `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver
open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

private theorem era_hub_entry_16_p (n : ℕ) (R : BaseR) :
    BR 16 (.sEL1, [], .r1 2 :: repP n R) (.sARB, [], repP (n + 1) R) :=
  BR.of_reachesIn (era_hub_entry_16 (repP n R))

private theorem era_hub_exit_35_p (n : ℕ) (R : BaseR) :
    BR 35 (.sEL1, [], .r1 4 :: repP n R) (.sEL1, [], .r1 2 :: repP (n + 1) R) :=
  BR.of_reachesIn (era_hub_exit_35 (repP n R))

private theorem era_subhub_reflect_47_p (L : BaseL) (n : ℕ) (R : BaseR) :
    BR 47 (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: L, .r1 4 :: repP n R)
      (.sARB, (0, 1) :: L, repP (n + 2) R) :=
  BR.of_reachesIn (era_subhub_reflect_47 L (repP n R))

private theorem sEL1_01_20_r1_4_p (L : BaseL) (n : ℕ) (R : BaseR) :
    BR 47 (.sEL1, (0, 1) :: (2, 0) :: L, .r1 4 :: repP n R)
      (.sARB, (0, 0) :: L, repP (n + 2) R) :=
  BR.of_reachesIn (sEL1_01_20_r1_4 L (repP n R))

private theorem repCons_pos (s : SegR) {n : ℕ} (hn : 1 ≤ n) (R : BaseR) :
    repCons s n R = s :: repCons s (n - 1) R := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem repQ_pos {n : ℕ} (hn : 1 ≤ n) (L : BaseL) :
    repQ n L = (0, 0) :: (1, 0) :: repQ (n - 1) L := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem repP_one_repP (n : ℕ) (R : BaseR) :
    repP 1 (repP n R) = repP (n + 1) R := rfl

private theorem encBlocks_snoc (A : List ℕ) (x : ℕ) (R : BaseR) :
    encBlocks A (repP x (.r3 :: R)) = encBlocks (A ++ [x]) R := by
  rw [encBlocks_append]; rfl

private theorem encBlocks_snoc2 (A : List ℕ) (x y : ℕ) (R : BaseR) :
    encBlocks A (repP x (.r3 :: repP y (.r3 :: R))) = encBlocks (A ++ [x, y]) R := by
  rw [encBlocks_append]; rfl

private theorem encBlocks_snoc_snoc (A : List ℕ) (x y : ℕ) (R : BaseR) :
    encBlocks A (repP x (.r3 :: repP y (.r3 :: R))) = encBlocks ((A ++ [x]) ++ [y]) R := by
  rw [encBlocks_append, encBlocks_append]; rfl

/-! ### Local Helpers & Tail Abbreviations -/

private theorem revL_split_head (H : ℕ) (A : List ℕ) :
    ∃ msL cL, revL A ((2, 0) :: repQ H []) = (2, 0) :: repQ cL (revL msL []) ∧
      msL ++ [cL] = H :: A := by
  rcases list_eq_nil_or_snoc A with rfl | ⟨A', aLast, rfl⟩
  · exact ⟨[], H, rfl, rfl⟩
  · refine ⟨H :: A', aLast, ?_, by simp⟩
    rw [revL_append]
    rfl

private theorem fibB_k4_ge (k' : ℕ) : 11 ≤ fibB (k' + 4) := by
  have h2 := fibB_ge_three (k' + 2) (by omega)
  have h1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have h3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  omega

private theorem fibB_k3_ge (k' : ℕ) : 6 ≤ fibB (k' + 3) := by
  have h2 := fibB_ge_three (k' + 2) (by omega)
  have h1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have h3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  omega

def tailM2_m1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 4) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

def tailM3_m1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 3))
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))

def tailTk_m3 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2) - 3) (.r1 2 :: .r3 :: baseT k')

/-! ### Family `M2(k' + 2)` and `M2Z(k' + 2)` -/

theorem bounce_M2_halt_gt (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx : fibB (k' + 4) + 1 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM2_m1 k'))
      (.sARA, (0, 1) :: repQ (x - fibB (k' + 4) - 1) (revL A ((2, 0) :: repQ (A.sum + x - 2) [])),
        repP (2 * fibB (k' + 4)) (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))) := by
  have h4 := fibB_k4_ge k'
  set L_under := revL A ((2, 0) :: repQ (A.sum + x - 2) [])
  have hH : A.sum + (x - 1) - 1 = A.sum + x - 2 := by omega
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM2_m1 k')).cast_dst (by
    have hq : x - 1 = (fibB (k' + 4) - 1) + (x - fibB (k' + 4)) := by omega
    have hr : fibB (k' + 4) - 1 = (fibB (k' + 4) - 1) + 0 := by omega
    (conv_lhs => rw [hH, hq]; dsimp only [tailM2_m1]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 1) 1 (by omega) [] trivial
    (x - fibB (k' + 4)) 0 L_under (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons] at h2
  have h3 := (subhub_r12_step1_nil (1 + 2 * (fibB (k' + 4) - 1))
    ((0, 1) :: repQ (x - fibB (k' + 4)) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
      have hq : x - fibB (k' + 4) = (x - fibB (k' + 4) - 1) + 1 := by omega
      have ha : 1 + 2 * (fibB (k' + 4) - 1) = 2 * fibB (k' + 4) - 1 := by omega
      (conv_lhs => rw [hq, ha]); try rfl)
  have h4' := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 4) - 1) L_under)
    (2 * fibB (k' + 4) - 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
      have ha : 2 * fibB (k' + 4) - 1 + 2 = 2 * fibB (k' + 4) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under,
        encBlocks [] (repP (2 * fibB (k' + 4) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
          :: .r1 3 :: tailTk_m3 k')))
      (conv_lhs => rw [baseT_split_three k', ha]); try rfl)
  have h5 := m2_m3_halt_turn [] (2 * fibB (k' + 4)) ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under)
    (tailTk_m3 k')
  simp only [revL] at h5
  have h6 := BR.of_reachesIn (sEL1_00_r1_4 (repQ (2 * fibB (k' + 4))
    ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h7 := sARA_sweep_Q (2 * fibB (k' + 4)) ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under)
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M2_eq (k' : ℕ) (A : List ℕ) (hA : AllPos A) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [fibB (k' + 4) - 1]) (.r3 :: tailM2_m1 k'))
      (.sARB, [], repP (4 * A.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8)
        (.r3 :: encBlocks (((2 * A.sum + fibB (k' + 4) - 3) :: (A.sum + fibB (k' + 4) - 2) :: A)
          ++ [2 * fibB (k' + 4)])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + fibB (k' + 4) - 2) A
  have hH : A.sum + (fibB (k' + 4) - 1) - 1 = A.sum + fibB (k' + 4) - 2 := by omega
  have h1 := (eatStream_nonempty A hA (fibB (k' + 4) - 1) (by omega) (.r3 :: tailM2_m1 k')).cast_dst
    (by
    have hq : fibB (k' + 4) - 1 = (fibB (k' + 4) - 1) + 0 := by omega
    (conv_lhs => rw [hH, hrev]; dsimp only [tailM2_m1]; rw [hq]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 1) 1 (by omega) [] trivial 0 0
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repQ, repCons] at h2
  have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (2 * fibB (k' + 4) - 1) (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3
        :: tailTk_m3 k')) :=
    h2.cast_dst (by
      have ha : 1 + 2 * (fibB (k' + 4) - 1) = 2 * fibB (k' + 4) - 1 := by omega
      (conv_lhs => rw [ha, baseT_split_three k']); try rfl)
  have h3 := (m2_m3_eq_turn_nil (2 * fibB (k' + 4) - 1) (repQ cL (revL msL []))
    (tailTk_m3 k')).cast_dst (by
    have ha : 2 * fibB (k' + 4) - 1 + 1 = 2 * fibB (k' + 4) := by omega
    rw [ha])
  have h4' := BR.of_reachesIn (sEL1_00_r1_4 (repQ (2 * fibB (k' + 4))
    ((0, 0) :: repQ cL (revL msL [])))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h5 := sARA_sweep_Q (2 * fibB (k' + 4)) ((0, 0) :: repQ cL (revL msL []))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h6 := (sARA_00_flush msL cL (repP (2 * fibB (k' + 4)) (.r2 :: .r1 2
    :: repP 5 (.r3 :: tailTk_m3 k')))).cast_dst (by
    (conv_lhs => rw [encStream_eq_noEnd, hcat]); try rfl)
  have h7 := (m2_m3_eq_pass2_r12 k' (A.sum + fibB (k' + 4) - 2) (2 * fibB (k' + 4)) (by omega) (by
    omega) A hA).cast_dst (by
    have hp : 2 * (A.sum + fibB (k' + 4) - 2 + A.sum) + 2 * fibB (k' + 4) + fibB (k' + 2) - 4 =
        4 * A.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8 := by omega
    have hh : A.sum + fibB (k' + 4) - 2 + A.sum - 1 = 2 * A.sum + fibB (k' + 4) - 3 := by omega
    rw [hp, hh])
  exact (h1.trans (h2'.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M2_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx1 : 2 ≤ x) (hx2 : x ≤ fibB (k' + 4) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM2_m1 k'))
      (.sARB, [], repP (7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9)
        (.r3 :: encBlocks (A ++ [fibB (k' + 4) + x]) (repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM2_m1 k')).cast_dst (by
    have hq : x - 1 = (x - 1) + 0 := by omega
    have hr : fibB (k' + 4) - 1 = (x - 1) + (fibB (k' + 4) - x) := by omega
    (conv_lhs => rw [hrev, hq]; dsimp only [tailM2_m1]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by omega) [] trivial 0
    (fibB (k' + 4) - x)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repQ] at h2
  have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (2 * x - 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h2.cast_dst (by
      have ha : 1 + 2 * (x - 1) = 2 * x - 1 := by omega
      have hr : fibB (k' + 4) - x = (fibB (k' + 4) - x - 1) + 1 := by omega
      (conv_lhs => rw [ha, hr]); try rfl)
  have h3 := (sARB_01_20_step_to_00 (2 * x - 1) (by omega) [] trivial (repQ cL (revL msL []))
    (repCons (.r1 3) (fibB (k' + 4) - x - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      simp only [bounceOut, encBlocks]
      have ha : 2 * x - 1 + 2 * 1 = 2 * x + 1 := by omega
      rw [ha])
  by_cases hlt : x < fibB (k' + 4) - 1
  · have h3' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * x + 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
      h3.cast_dst (by
        have hr : fibB (k' + 4) - x - 1 = (fibB (k' + 4) - x - 2) + 1 := by omega
        (conv_lhs => rw [hr]); try rfl)
    have h4' := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))).cast_dst (by
        (conv_lhs => simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
          (conv_lhs => rw [encBlocks_snoc]); try rfl)
    have h6 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6)
        (.r3 :: encBlocks (A ++ [(fibB (k' + 4) + x - 1) + 1]) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - x - 2)
        (2 * (A.sum + (x - 1) - 1) + A.sum)
        (A ++ [2 * x + 2]) (validMids_append_one (2 * x + 2) hA)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 4) - x - 2) =
              3 * A.sum + fibB (k' + 4) + x - 6 := by omega
          have hl : 2 * x + 2 + (fibB (k' + 4) - x - 2) = fibB (k' + 4) + x - 1 + 1 := by omega
          rw [hp, hl])
    have h7 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + x - 6) (fibB (k' + 4) + x - 1) A hA
      (.r1 2 :: .r3 :: baseT (k' + 2))
    have h8 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + x - 6 + 1) (fibB (k' + 4) + x) A hA
      (by omega)).cast_dst (by
      have hp : 2 * (3 * A.sum + fibB (k' + 4) + x - 6 + 1) + A.sum + (fibB (k' + 4) + x)
        + fibB (k' + 2) + 1 =
          7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9 := by omega
      rw [hp])
    have h7' : BR 40 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6 + 1)
        (.r3 :: encBlocks A (repP (fibB (k' + 4) + x + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))) :=
      h7.cast_dst (by
      have hl : fibB (k' + 4) + x - 1 + 2 = fibB (k' + 4) + x + 1 := by omega
      (conv_lhs => rw [hl]); try rfl)
    exact (h1.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7'.trans h8))))))).mono
      (by omega)
  · have hxeq : x = fibB (k' + 4) - 1 := by omega
    subst hxeq
    have h3' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * fibB (k' + 4) - 1) (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))) :=
      h3.cast_dst (by
        have ha : 2 * (fibB (k' + 4) - 1) + 1 = 2 * fibB (k' + 4) - 1 := by omega
        have hr : fibB (k' + 4) - (fibB (k' + 4) - 1) - 1 = 0 := by omega
        (conv_lhs => rw [ha, hr]); try rfl)
    have h4' := subhub_r12_step1_nil (2 * fibB (k' + 4) - 1) ((0, 0) :: repQ cL (revL msL []))
      (.r1 2 :: .r3 :: baseT (k' + 2))
    have h5 := (sEL1_00_drain_to_hub msL cL (repP (2 * fibB (k' + 4) - 1)
      (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      (conv_lhs => rw [hcat, repP_one_repP]); try rfl)
    have h6 := hub_drain_list (A.sum + (fibB (k' + 4) - 1 - 1) - 1) A hA
      (repP ((2 * fibB (k' + 4) - 1) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
    have h7 := (m2_m3_hub_finish k' (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum)
      (2 * fibB (k' + 4) - 1) A hA (by omega)).cast_dst (by
        have hp : 2 * (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum) + A.sum +
            (2 * fibB (k' + 4) - 1) + fibB (k' + 2) + 1 =
            7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 4) - 1) - 9 := by omega
        have hl : 2 * fibB (k' + 4) - 1 = fibB (k' + 4) + (fibB (k' + 4) - 1) := by omega
        rw [hp, hl])
    exact (h1.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M2_x1_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: .r1 2 :: .r3 :: tailM2_m1 k')
      (.sARB, [], repP (3 * fibB (k' + 4) + fibB (k' + 2) - 1)
        (.r3 :: repP (fibB (k' + 4)) (.r3 :: repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  have hr : tailM2_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)) := by
    unfold tailM2_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := BR.of_reachesIn (x1_nil_entry (repCons (.r1 3) (fibB (k' + 4) - 2)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
  have h2 := (BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - 2) 0 [2] trivial
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, Nat.zero_add] at h2
  have h2' : BR 0 _ (.sEL1, [], .r1 2 :: repP (fibB (k' + 4) - 2)
      (.r3 :: encBlocks ([] ++ [(fibB (k' + 4) - 1) + 1]) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))) :=
    h2.cast_dst (by
      have hl : 2 + (fibB (k' + 4) - 2) = fibB (k' + 4) - 1 + 1 := by omega
      (conv_lhs => rw [hl]); try rfl)
  have h3 := (hub_r1_2_step1 (fibB (k' + 4) - 2) (fibB (k' + 4) - 1) [] trivial
    (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
    have hl : fibB (k' + 4) - 1 + 2 = fibB (k' + 4) + 1 := by omega
    rw [hl])
  have h4' := (m2_m3_hub_finish k' (fibB (k' + 4) - 2 + 1) (fibB (k' + 4)) [] trivial (by
    omega)).cast_dst (by
    have hp : 2 * (fibB (k' + 4) - 2 + 1) + [].sum + fibB (k' + 4) + fibB (k' + 2) + 1 =
        3 * fibB (k' + 4) + fibB (k' + 2) - 1 := by simp; omega
    (conv_lhs => simp only [List.nil_append, encBlocks, hp]); try rfl)
  exact (h1.trans (h2'.trans (h3.trans h4'))).mono (by omega)

theorem bounce_M2_halt_x1 (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 4) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM2_m1 k'))
      (.sARA, (0, 1) :: repQ (a - fibB (k' + 4)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        repP (fibB (k' + 4)) (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 4))
          (repP 6 (.r3 :: tailTk_m3 k')))) := by
  have h4 := fibB_k4_ge k'
  set L_under := revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) [])
  have hr : tailM2_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)) := by
    unfold tailM2_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      (conv_lhs => rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 4) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 4) - 2) + (a - fibB (k' + 4) + 1) := by omega
      have hr2 : fibB (k' + 4) - 2 = (fibB (k' + 4) - 2) + 0 := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 2) 1 (by omega) [2] trivial
    (a - fibB (k' + 4) + 1) 0 L_under (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 4) + 1) L_under,
      repP ((fibB (k' + 4) - 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 4))
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 4) - 2) = (fibB (k' + 4) - 2) + 1 := by omega
      have h2a : 2 + (fibB (k' + 4) - 2) = fibB (k' + 4) := by omega
      (conv_lhs => rw [h1a, h2a]); try rfl)
  have h4' := (subhub_r12_step1_cons (fibB (k' + 4) - 2) (fibB (k' + 4)) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 4) + 1) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
      rfl)
  have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 4)) L_under) (fibB (k' + 4) - 2)
    (.r3 :: repP (fibB (k' + 4) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      have h1a : fibB (k' + 4) - 2 + 2 = fibB (k' + 4) := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 4)) L_under,
        encBlocks [fibB (k' + 4)] (repP (fibB (k' + 4) + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3
          :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
      (conv_lhs => rw [baseT_split_three k', h1a]); try rfl)
  have h6 := m2_m3_halt_turn [fibB (k' + 4)] (fibB (k' + 4)) ((0, 1)
    :: repQ (a - fibB (k' + 4)) L_under) (tailTk_m3 k')
  simp only [revL] at h6
  have h7 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 4)) ((2, 0) :: repQ (fibB (k' + 4)) ((0, 1)
      :: repQ (a - fibB (k' + 4)) L_under)))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h8 := sARA_sweep_Q (fibB (k' + 4)) ((2, 0) :: repQ (fibB (k' + 4))
    ((0, 1) :: repQ (a - fibB (k' + 4)) L_under))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h9 := sARA_20_r2_r12 (fibB (k' + 4)) (repQ (fibB (k' + 4))
    ((0, 1) :: repQ (a - fibB (k' + 4)) L_under))
    (repP 5 (.r3 :: tailTk_m3 k'))
  have h10 := sARA_sweep_Q (fibB (k' + 4)) ((0, 1) :: repQ (a - fibB (k' + 4)) L_under)
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 4)) (repP 6 (.r3 :: tailTk_m3 k')))
  exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans
    (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_M2_x1_eq (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [fibB (k' + 4) - 1])
      (.r1 2 :: .r3 :: tailM2_m1 k'))
      (.sARB, [], repP (4 * A_pre.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8)
        (.r3 :: encBlocks (((2 * A_pre.sum + fibB (k' + 4) - 3) :: (A_pre.sum + fibB (k' + 4) - 2)
          :: A_pre) ++ [fibB (k' + 4), fibB (k' + 4)])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + fibB (k' + 4) - 2) A_pre
  have hH : A_pre.sum + (fibB (k' + 4) - 1) - 1 = A_pre.sum + fibB (k' + 4) - 2 := by omega
  have hr : tailM2_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)) := by
    unfold tailM2_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre (fibB (k' + 4) - 1) (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      have hq : fibB (k' + 4) - 1 = (fibB (k' + 4) - 2) + 1 := by omega
      (conv_lhs => rw [hH, hrev, hq]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (fibB (k' + 4) - 2) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 4) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).cast_dst (by
      have hq : fibB (k' + 4) - 2 = (fibB (k' + 4) - 2) + 0 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 4) - 2) 1 (by omega) [2] trivial 0 0
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repQ, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      encBlocks [(fibB (k' + 4) - 2) + 1] (repP (fibB (k' + 4))
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: tailTk_m3 k'))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 4) - 2) = (fibB (k' + 4) - 2) + 1 := by omega
      have h2a : 2 + (fibB (k' + 4) - 2) = fibB (k' + 4) := by omega
      (conv_lhs => rw [h1a, h2a, baseT_split_three k']); try rfl)
  have h4' := (m2_m3_eq_turn_cons (fibB (k' + 4) - 2) (fibB (k' + 4)) [] trivial
    (repQ cL (revL msL [])) (tailTk_m3 k')).cast_dst (by
    have h1a : fibB (k' + 4) - 2 + 2 = fibB (k' + 4) := by omega
    (conv_lhs => simp only [revL, h1a]); try rfl)
  have h5 := BR.of_reachesIn (sEL1_00_r1_4 (repQ (fibB (k' + 4)) ((2, 0)
    :: repQ (fibB (k' + 4)) ((0, 0) :: repQ cL (revL msL []))))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h6 := sARA_sweep_Q (fibB (k' + 4)) ((2, 0) :: repQ (fibB (k' + 4))
    ((0, 0) :: repQ cL (revL msL [])))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h7 := sARA_20_r2_r12 (fibB (k' + 4)) (repQ (fibB (k' + 4)) ((0, 0) :: repQ cL (revL msL [])))
    (repP 5 (.r3 :: tailTk_m3 k'))
  have h8 := sARA_sweep_Q (fibB (k' + 4)) ((0, 0) :: repQ cL (revL msL []))
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 4)) (repP 6 (.r3 :: tailTk_m3 k')))
  have h9 := (sARA_00_flush msL cL (repP (fibB (k' + 4)) (.r2 :: .r1 1
    :: repCons (.r1 3) (fibB (k' + 4)) (repP 6 (.r3 :: tailTk_m3 k'))))).cast_dst (by
    (conv_lhs => rw [encStream_eq_noEnd, hcat]); try rfl)
  have h10 := (m2_m3_eq_pass2_r11 k' (A_pre.sum + fibB (k' + 4) - 2) (fibB (k' + 4)) (by omega) (by
    omega)
    A_pre hA_pre [] trivial (fibB (k' + 4)) (by omega)).cast_dst (by
      have hp : 2 * (A_pre.sum + fibB (k' + 4) - 2 + A_pre.sum) + fibB (k' + 4) + [].sum
        + fibB (k' + 4) + fibB (k' + 2) - 4 =
          4 * A_pre.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8 := by simp; omega
      have hh : A_pre.sum + fibB (k' + 4) - 2 + A_pre.sum - 1 = 2 * A_pre.sum
        + fibB (k' + 4) - 3 := by omega
      simp only [List.nil_append, List.append_assoc, List.cons_append] at *
      rw [hp, hh])
  exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans
    (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_M2_x1_lt (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 4) - 2) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM2_m1 k'))
      (.sARB, [], repP (7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * a - 6)
        (.r3 :: encBlocks (A_pre ++ [a + 1, fibB (k' + 4)]) (repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + a - 1) A_pre
  have hr : tailM2_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)) := by
    unfold tailM2_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a ha1
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 4) - 2)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      have hq : a = (a - 1) + 1 := by omega
      (conv_lhs => rw [hrev, hq]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 4) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).cast_dst (by
      have hq : a - 1 = (a - 1) + 0 := by omega
      have hr2 : fibB (k' + 4) - 2 = (a - 1) + (fibB (k' + 4) - a - 1) := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (a - 1) 1 (by omega) [2] trivial 0
    (fibB (k' + 4) - a - 1)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repQ] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP a (.r3 :: encBlocks [a + 1] (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - a - 2)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h3.cast_dst (by
      have h1a : 1 + (a - 1) = a := by omega
      have h2a : 2 + (a - 1) = a + 1 := by omega
      have hr2 : fibB (k' + 4) - a - 1 = (fibB (k' + 4) - a - 2) + 1 := by omega
      (conv_lhs => rw [h1a, h2a, hr2]); try rfl)
  have h4' := (sARB_01_20_step_to_00 a ha1 [a + 1] ⟨by omega, trivial⟩ (repQ cL (revL msL []))
    (repCons (.r1 3) (fibB (k' + 4) - a - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      simp only [bounceOut, addLast, encBlocks]
      have h2a : a + 1 + 1 = a + 2 := by omega
      rw [h2a])
  by_cases hlt : a < fibB (k' + 4) - 2
  · have h4'' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (a + 1) (.r3 :: encBlocks [a + 2] (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - a - 3)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
      h4'.cast_dst (by
        have hr2 : fibB (k' + 4) - a - 2 = (fibB (k' + 4) - a - 3) + 1 := by omega
        (conv_lhs => rw [hr2]); try rfl)
    have h5 := (sARB_00_drain_r13 (a + 1) (by omega) [a + 2] ⟨by omega, trivial⟩ msL cL
      (repCons (.r1 3) (fibB (k' + 4) - a - 3) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))).cast_dst (by
        simp only [coreOut, addLast, encBlocks, hcat]
        have h1a : a + 1 - 1 + 1 = a + 1 := by omega
        have h2a : a + 2 + 1 = a + 3 := by omega
        rw [h1a, h2a])
    have h6 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
      (repP (a + 1) (.r3 :: repP (a + 3) (.r3 :: repCons (.r1 3) (fibB (k' + 4) - a - 3)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
          change _ = (Mode.sEL1, [], .r1 2 :: repP (2 * (A_pre.sum + a - 1) + A_pre.sum)
            (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [a + 3]) (repCons (.r1 3)
              (fibB (k' + 4) - a - 3)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
          (conv_lhs => rw [encBlocks_snoc_snoc]); try rfl)
    have h7 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 4) + a - 5)
        (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [(fibB (k' + 4) - 1) + 1])
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - a - 3)
        (2 * (A_pre.sum + a - 1) + A_pre.sum)
        ((A_pre ++ [a + 1]) ++ [a + 3]) (validMids_append_one (a + 3)
          (allPos_append hA_pre ⟨by omega, trivial⟩))
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 4) - a - 3) =
              3 * A_pre.sum + fibB (k' + 4) + a - 5 := by omega
          have hl : a + 3 + (fibB (k' + 4) - a - 3) = fibB (k' + 4) - 1 + 1 := by omega
          rw [hp, hl])
    have h8 := (hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 4) + a - 5) (fibB (k' + 4) - 1)
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
        (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by
        have hl : fibB (k' + 4) - 1 + 2 = fibB (k' + 4) + 1 := by omega
        rw [hl])
    have h9 := (m2_m3_hub_finish k' (3 * A_pre.sum + fibB (k' + 4) + a - 5 + 1) (fibB (k' + 4))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 2 * (3 * A_pre.sum + fibB (k' + 4) + a - 5 + 1) + (A_pre ++ [a + 1]).sum +
            fibB (k' + 4) + fibB (k' + 2) + 1 =
            7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * a - 6 := by
          simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
        have hcat2 : (A_pre ++ [a + 1]) ++ [fibB (k' + 4)] = A_pre ++ [a + 1, fibB (k' + 4)] := by
          simp
        rw [hp, hcat2])
    exact (h1.trans (h2.trans (h3'.trans (h4''.trans (h5.trans (h6.trans
      (h7.trans (h8.trans h9)))))))).mono (by omega)
  · have haeq : a = fibB (k' + 4) - 2 := by omega
    subst haeq
    have h4'' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP ((fibB (k' + 4) - 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 4))
          (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
      h4'.cast_dst (by
        have h2a : fibB (k' + 4) - 2 + 2 = fibB (k' + 4) := by omega
        have hr2 : fibB (k' + 4) - (fibB (k' + 4) - 2) - 2 = 0 := by omega
        (conv_lhs => rw [h2a, hr2]); try rfl)
    have h5 := subhub_r12_step1_cons (fibB (k' + 4) - 2) (fibB (k' + 4)) [] trivial
      ((0, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT (k' + 2))
    have h6 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 4) - 2)
      (.r3 :: repP (fibB (k' + 4) + 1)
      (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
        (conv_lhs => rw [hcat]); try rfl)
    have h7 := (hub_drain_list (A_pre.sum + (fibB (k' + 4) - 2) - 1) A_pre hA_pre
      (repP (fibB (k' + 4) - 2 + 1) (.r3 :: repP (fibB (k' + 4) + 1)
        (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
          (conv_lhs => rw [encBlocks_snoc]); try rfl)
    have h8 := (m2_m3_hub_finish k' (2 * (A_pre.sum + (fibB (k' + 4) - 2) - 1) + A_pre.sum)
      (fibB (k' + 4))
      (A_pre ++ [fibB (k' + 4) - 2 + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩) (by
        omega)).cast_dst (by
        have hp : 2 * (2 * (A_pre.sum + (fibB (k' + 4) - 2) - 1) + A_pre.sum) +
            (A_pre ++ [fibB (k' + 4) - 2 + 1]).sum + fibB (k' + 4) + fibB (k' + 2) + 1 =
            7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 4) - 2) - 6 := by
          simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
        have hcat2 : (A_pre ++ [fibB (k' + 4) - 2 + 1]) ++ [fibB (k' + 4)] =
            A_pre ++ [fibB (k' + 4) - 2 + 1, fibB (k' + 4)] := by simp
        rw [hp, hcat2])
    exact (h1.trans (h2.trans (h3'.trans (h4''.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
      (by omega)

theorem bounce_M2Z_nil (k' a : ℕ) (_ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a [], repP 1 (.r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (2 * a + fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 5)
        (.r1 3 :: baseT (k' + 1)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have h1 := sARB_01_bounce_r13 0 (repQ a []) (.r1 2 :: .r3 :: baseT (k' + 2))
  simp only [repCons] at h1
  have h2 := sEL1_r1_4_sweep_chain_nil [] trivial a (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))
  have h3 := (era_hub_entry_16_p (a + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))).cast_dst
    (by
    (conv_lhs => rw [baseT_split_three k']); try rfl)
  have h4 := m2_m3_halt_turn [] (a + 1) [] (tailTk_m3 k')
  simp only [revL] at h4
  have h5 := sEL1_00_drain_to_hub [] (a + 1) (repP 5 (.r3 :: tailTk_m3 k'))
  simp only [List.nil_append] at h5
  have h6 := hub_drain_list (a + 1) [] trivial (repP 6 (.r3 :: tailTk_m3 k'))
  simp only [List.sum_nil, Nat.add_zero] at h6
  have h7 := (finish_hub_climb k' (fibB (k' + 2) - 3) (2 * (a + 1)) 6 [] trivial (by
    omega)).cast_dst (by
    have hp : 2 * (a + 1) + (fibB (k' + 2) - 3) + 2 = 2 * a + fibB (k' + 2) + 1 := by omega
    have hc : 6 + (fibB (k' + 2) - 3) - fibB k' = fibB (k' + 1) + 5 := by omega
    (conv_lhs => simp only [encBlocks, hp, hc]); try rfl)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M2Z_cons (k' a0 : ℕ) (A_rest : List ℕ) (hA : AllPos A_rest) (a : ℕ) (ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1
      (.r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (2 * a0 + A_rest.sum + a + fibB (k' + 2) + 1)
        (.r3 :: encBlocks (A_rest ++ [a]) (repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have h1 := sARB_01_bounce_r13 0 (repQ a (revL A_rest ((2, 0) :: repQ a0 [])))
    (.r1 2 :: .r3 :: baseT (k' + 2))
  simp only [repCons] at h1
  have h2 := sEL1_r1_4_sweep_chain_H A_rest hA a0 a (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))
  have h3 := m2_m3_hub_finish k' a0 a A_rest hA ha
  exact (h1.trans (h2.trans h3)).mono (by omega)

/-! ### Family `M3(k' + 2)` and `M3Z(k' + 2)` -/

private theorem bounce_M3_cross_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx : fibB (k' + 4) ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM3_m1 k'))
      (.sARB, (0, 1) :: repQ (x - fibB (k' + 4)) (revL A ((2, 0) :: repQ (A.sum + x - 2) [])),
        repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 1)
          (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  set L_under := revL A ((2, 0) :: repQ (A.sum + x - 2) [])
  have hH : A.sum + (x - 1) - 1 = A.sum + x - 2 := by omega
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM3_m1 k')).cast_dst (by
    have hq : x - 1 = fibB (k' + 3) + (x - 1 - fibB (k' + 3)) := by omega
    have hr : fibB (k' + 3) = fibB (k' + 3) + 0 := by omega
    (conv_lhs => rw [hH, hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3)) 1 (by omega) [] trivial
    (x - 1 - fibB (k' + 3)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons] at h2
  have h3' := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 3))
    ((0, 1) :: repQ (x - 1 - fibB (k' + 3)) L_under)
    (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
      (by
      have hq : x - 1 - fibB (k' + 3) = (x - fibB (k' + 3) - 2) + 1 := by omega
      have ha : 1 + 2 * fibB (k' + 3) = 2 * fibB (k' + 3) + 1 := by omega
      (conv_lhs => rw [hq, ha]); try rfl)
  have h4' := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 2) L_under)
    (2 * fibB (k' + 3) + 1) (.r1 2 :: .r3 :: repCons (.r1 3) (fibB (k' + 2))
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      change _ = (Mode.sARB, (0, 1) :: repQ (x - fibB (k' + 3) - 2) L_under,
        repP (2 * fibB (k' + 3) + 3) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
      (conv_lhs => rw [repCons_pos (.r1 3) (by have := fibB_ge_three (k' + 2) (by omega); omega)]);
        try rfl)
  have h5 := (subhub_r12_step2_nil (2 * fibB (k' + 3) + 1)
    ((0, 1) :: repQ (x - fibB (k' + 3) - 2) L_under)
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      have hq : x - fibB (k' + 3) - 2 = (x - fibB (k' + 3) - 3) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 3) L_under) (2 * fibB (k' + 3) + 1)
    (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
      have hq : x - fibB (k' + 3) - 3 = (fibB (k' + 2) - 1) + (x - fibB (k' + 4)) := by omega
      have hr : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 1) + (x - fibB (k' + 4))) L_under,
        repP (2 * fibB (k' + 3) + 3) (.r3 :: encBlocks [2] (repCons (.r1 3)
          ((fibB (k' + 2) - 1) + 0)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
      conv_lhs => rw [hq]
      simp only [encBlocks, ← hr]; try rfl)
  have h7 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) (2 * fibB (k' + 3) + 3) (by
    omega) [2] trivial
    (x - fibB (k' + 4)) 0 L_under (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h7
  have h7' : BR 0 _ (.sARB, (0, 1) :: repQ (x - fibB (k' + 4)) L_under,
      repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
    h7.cast_dst (by
      have h1a : 2 * fibB (k' + 3) + 3 + (fibB (k' + 2) - 1) = fibB (k' + 4) + fibB (k' + 3) := by
        omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      rw [h1a, h2a])
  exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7')))))).mono (by omega)

theorem bounce_M3_halt_gt (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx : fibB (k' + 4) + 1 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM3_m1 k'))
      (.sARA, (0, 1) :: repQ (x - fibB (k' + 4) - 1) (revL A ((2, 0) :: repQ (A.sum + x - 2) [])),
        repP (fibB (k' + 4) + fibB (k' + 3) + 1)
          (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6
            (.r3 :: tailTk_m3 k')))) := by
  have h4 := fibB_k4_ge k'
  set L_under := revL A ((2, 0) :: repQ (A.sum + x - 2) [])
  have h1 := (bounce_M3_cross_mid k' A hA x (by omega)).cast_dst (by
    have hq : x - fibB (k' + 4) = (x - fibB (k' + 4) - 1) + 1 := by omega
    have ha : fibB (k' + 4) + fibB (k' + 3) = (fibB (k' + 4) + fibB (k' + 3) - 1) + 1 := by omega
    change _ = (Mode.sARB, (0, 1) :: repQ ((x - fibB (k' + 4) - 1) + 1) L_under,
      repP ((fibB (k' + 4) + fibB (k' + 3) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
    simp only [encBlocks, ← hq, ← ha]; try rfl)
  have h2 := subhub_r12_step1_cons (fibB (k' + 4) + fibB (k' + 3) - 1) (fibB (k' + 2) + 1)
    [] trivial
    ((0, 1) :: repQ ((x - fibB (k' + 4) - 1) + 1) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))
  have h3 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 4) - 1) L_under)
    (fibB (k' + 4) + fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 2) + 2)
      (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst (by
      have ha : fibB (k' + 4) + fibB (k' + 3) - 1 + 2 = fibB (k' + 4) + fibB (k' + 3) + 1 := by
        omega
      change _ = (Mode.sARB, (0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under,
        encBlocks [fibB (k' + 4) + fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
      (conv_lhs => rw [baseT_split_three k', ha]); try rfl)
  have h4' := m2_m3_halt_turn [fibB (k' + 4) + fibB (k' + 3) + 1] (fibB (k' + 2) + 1)
    ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under) (tailTk_m3 k')
  simp only [revL] at h4'
  have h5 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 4) + fibB (k' + 3) + 1)
      ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under))) (repP 5 (.r3 :: tailTk_m3 k')))
  have h6 := sARA_sweep_Q (fibB (k' + 2) + 1)
    ((2, 0) :: repQ (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 1) :: repQ
      (x - fibB (k' + 4) - 1) L_under))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h7 := sARA_20_r2_r12 (fibB (k' + 2) + 1)
    (repQ (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 1) :: repQ (x - fibB (k' + 4) - 1) L_under))
    (repP 5 (.r3 :: tailTk_m3 k'))
  have h8 := sARA_sweep_Q (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 1)
    :: repQ (x - fibB (k' + 4) - 1) L_under)
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6 (.r3 :: tailTk_m3 k')))
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans (h7.trans h8))))))).mono (by
    omega)

theorem bounce_M3_eq (k' : ℕ) (A : List ℕ) (hA : AllPos A) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [fibB (k' + 4) - 1]) (.r3 :: tailM3_m1 k'))
      (.sARB, [], repP (4 * A.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8)
        (.r3 :: encBlocks (((2 * A.sum + fibB (k' + 4) - 3) :: (A.sum + fibB (k' + 4) - 2) :: A) ++
            [fibB (k' + 4) + fibB (k' + 3) + 1, fibB (k' + 2) + 1])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + fibB (k' + 4) - 2) A
  have h1 := (bounce_M3_cross_mid k' A hA (fibB (k' + 4)) le_rfl).cast_dst (by
    simp only [Nat.sub_self, repQ]
    have ha : fibB (k' + 4) + fibB (k' + 3) = (fibB (k' + 4) + fibB (k' + 3) - 1) + 1 := by omega
    change _ = (Mode.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      encBlocks [(fibB (k' + 4) + fibB (k' + 3) - 1) + 1] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
    (conv_lhs => rw [hrev, baseT_split_three k', ha]); try rfl)
  have h2 := (m2_m3_eq_turn_cons (fibB (k' + 4) + fibB (k' + 3) - 1) (fibB (k' + 2) + 1) [] trivial
    (repQ cL (revL msL [])) (tailTk_m3 k')).cast_dst (by
      have ha : fibB (k' + 4) + fibB (k' + 3) - 1 + 2 = fibB (k' + 4) + fibB (k' + 3) + 1 := by
        omega
      (conv_lhs => simp only [revL, ha]); try rfl)
  have h3 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 4) + fibB (k' + 3) + 1)
      ((0, 0) :: repQ cL (revL msL []))))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h4' := sARA_sweep_Q (fibB (k' + 2) + 1)
    ((2, 0) :: repQ (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL [])))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h5 := sARA_20_r2_r12 (fibB (k' + 2) + 1)
    (repQ (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL [])))
    (repP 5 (.r3 :: tailTk_m3 k'))
  have h6 := sARA_sweep_Q (fibB (k' + 4) + fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL []))
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6 (.r3 :: tailTk_m3 k')))
  have h7 := (sARA_00_flush msL cL (repP (fibB (k' + 4) + fibB (k' + 3) + 1)
    (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6 (.r3 :: tailTk_m3 k'))))).cast_dst
      (by
      (conv_lhs => rw [encStream_eq_noEnd, hcat]); try rfl)
  have h8 := (m2_m3_eq_pass2_r11 k' (A.sum + fibB (k' + 4) - 2) (fibB (k' + 4) + fibB (k' + 3) + 1)
    (by omega) (by omega) A hA [] trivial (fibB (k' + 2) + 1) (by omega)).cast_dst (by
      have hp : 2 * (A.sum + fibB (k' + 4) - 2 + A.sum) + (fibB (k' + 4) + fibB (k' + 3) + 1) +
          [].sum + (fibB (k' + 2) + 1) + fibB (k' + 2) - 4 =
          4 * A.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8 := by simp; omega
      have hh : A.sum + fibB (k' + 4) - 2 + A.sum - 1 = 2 * A.sum + fibB (k' + 4) - 3 := by omega
      simp only [List.nil_append, List.append_assoc, List.cons_append] at *
      rw [hp, hh])
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans (h7.trans h8))))))).mono (by
    omega)

theorem bounce_M3_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx1 : 2 ≤ x) (hx2 : x ≤ fibB (k' + 4) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM3_m1 k'))
      (.sARB, [], repP (7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9)
        (.r3 :: encBlocks (A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM3_m1 k')).cast_dst (by
    rw [hrev])
  by_cases hlt1 : x < fibB (k' + 3)
  · have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((x - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((x - 1) + (fibB (k' + 3) - x + 1))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))))) :=
      h1.cast_dst (by
        have hq : x - 1 = (x - 1) + 0 := by omega
        have hr : fibB (k' + 3) = (x - 1) + (fibB (k' + 3) - x + 1) := by omega
        (conv_lhs => rw [hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
    have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by
      omega) [] trivial 0 (fibB (k' + 3) - x + 1)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))))).mono (Nat.zero_le _)
    simp only [bounceOut, encBlocks, repQ] at h2
    have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP (2 * x - 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - x)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))))) :=
      h2.cast_dst (by
        have ha : 1 + 2 * (x - 1) = 2 * x - 1 := by omega
        have hr : fibB (k' + 3) - x + 1 = (fibB (k' + 3) - x) + 1 := by omega
        (conv_lhs => rw [ha, hr]); try rfl)
    have h3' := (sARB_01_20_step_to_00 (2 * x - 1) (by omega) [] trivial (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 3) - x) (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
        simp only [bounceOut, encBlocks]
        have ha : 2 * x - 1 + 2 * 1 = 2 * x + 1 := by omega
        have hr : fibB (k' + 3) - x = (fibB (k' + 3) - x - 1) + 1 := by omega
        (conv_lhs => rw [ha, hr]); try rfl)
    have h4' := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 3) - x - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
        (conv_lhs => simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 3) - x - 1)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))))).cast_dst (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
    have h6 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 3) + x - 5)
        (.r3 :: encBlocks (A ++ [(fibB (k' + 3) + x) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 3) - x - 1)
        (2 * (A.sum + (x - 1) - 1) + A.sum)
        (A ++ [2 * x + 2]) (validMids_append_one (2 * x + 2) hA)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 3) - x - 1) =
              3 * A.sum + fibB (k' + 3) + x - 5 := by omega
          have hl : 2 * x + 2 + (fibB (k' + 3) - x - 1) = fibB (k' + 3) + x + 1 := by omega
          (conv_lhs => rw [hp, hl]); try rfl)
    have h7 := (hub_r1_2_step1 (3 * A.sum + fibB (k' + 3) + x - 5) (fibB (k' + 3) + x) A hA
      (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
        (by
        (conv_lhs => rw [repCons_pos (.r1 3) (by
          have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
    have h8 := (hub_r1_2_step2_r13 (3 * A.sum + fibB (k' + 3) + x - 5 + 1) (fibB (k' + 3) + x) A hA
      (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))).cast_dst (by
        have hcat2 : A ++ [fibB (k' + 3) + x + 1, 2] = (A ++ [fibB (k' + 3) + 1 + x]) ++ [2] := by
          have : fibB (k' + 3) + x + 1 = fibB (k' + 3) + 1 + x := by omega
          simp [this]
        rw [hcat2])
    have h9 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6)
        (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1])
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) (3 * A.sum + fibB (k' + 3) + x - 5 + 1
        + 1)
        ((A ++ [fibB (k' + 3) + 1 + x]) ++ [2]) (validMids_append_one 2
          (allPos_append hA ⟨by omega, trivial⟩))
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 3 * A.sum + fibB (k' + 3) + x - 5 + 1 + 1 + (fibB (k' + 2) - 1) =
              3 * A.sum + fibB (k' + 4) + x - 6 := by omega
          have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
          rw [hp, hl])
    have h10 := (hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + x - 6) (fibB (k' + 2))
      (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩)
        (.r1 2 :: .r3 :: baseT (k' + 2))).cast_dst (by rfl)
    have h11 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + x - 6 + 1) (fibB (k' + 2) + 1)
      (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 2 * (3 * A.sum + fibB (k' + 4) + x - 6 + 1) + (A ++ [fibB (k' + 3) + 1 + x]).sum +
            (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 =
            7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9 := by
          simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
        have hcat2 : (A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1] =
            A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1] := by simp
        rw [hp, hcat2])
    exact (h1'.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
      (h9.trans (h10.trans h11)))))))))).mono (by omega)
  · by_cases heq1 : x = fibB (k' + 3)
    · subst heq1
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 3) - 1) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((fibB (k' + 3) - 1) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))) :=
        h1.cast_dst (by
          have hq : fibB (k' + 3) - 1 = (fibB (k' + 3) - 1) + 0 := by omega
          have hr : fibB (k' + 3) = (fibB (k' + 3) - 1) + 1 := by omega
          (conv_lhs => rw [hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3) - 1) 1 (by
        omega) [] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repQ, repCons] at h2
      have h3' := (sARB_01_20_step_to_00 (1 + 2 * (fibB (k' + 3) - 1)) (by
        omega) [] trivial (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          simp only [bounceOut, encBlocks]
          have ha : 1 + 2 * (fibB (k' + 3) - 1) + 2 * 1 = 2 * fibB (k' + 3) + 1 := by omega
          rw [ha])
      have h4' := (subhub_r12_step1_nil (2 * fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          (conv_lhs => rw [repCons_pos (.r1 3) (by
            have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
      have h5 := (sEL1_00_drain_to_hub msL cL (repP (2 * fibB (k' + 3) + 1)
        (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
          (conv_lhs => rw [hcat]); try rfl)
      have h6 := hub_drain_list (A.sum + (fibB (k' + 3) - 1) - 1) A hA
        (repP (2 * fibB (k' + 3) + 2) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
      have h7 := (hub_r1_2_step2_r13 (2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum)
        (2 * fibB (k' + 3)) A hA
        (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          have hcat2 : A ++ [2 * fibB (k' + 3) + 1, 2] = (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)])
            ++ [2] := by
            have : 2 * fibB (k' + 3) + 1 = fibB (k' + 3) + 1 + fibB (k' + 3) := by omega
            simp [this]
          rw [hcat2])
      have h8 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6)
          (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) ++ [fibB (k' + 2) + 1])
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
        ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1)
          (2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum + 1)
          ((A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) ++ [2])
          (validMids_append_one 2 (allPos_append hA ⟨by omega, trivial⟩))
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
            rw [bounceOut_append_single]
            have hp : 2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum + 1 + (fibB (k' + 2) - 1) =
                3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6 := by omega
            have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
            rw [hp, hl])
      have h9 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6) (fibB (k' + 2))
        (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) (allPos_append hA ⟨by omega, trivial⟩)
          (.r1 2 :: .r3 :: baseT (k' + 2))
      have h10 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6 + 1)
        (fibB (k' + 2) + 1)
        (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) (allPos_append hA ⟨by omega, trivial⟩) (by
          omega)).cast_dst (by
          have hp : 2 * (3 * A.sum + fibB (k' + 4) + fibB (k' + 3) - 6 + 1) +
              (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]).sum + (fibB (k' + 2) + 1) + fibB (k' + 2)
                + 1 =
              7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * fibB (k' + 3) - 9 := by
            simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
          have hcat2 : (A ++ [fibB (k' + 3) + 1 + fibB (k' + 3)]) ++ [fibB (k' + 2) + 1] =
              A ++ [fibB (k' + 3) + 1 + fibB (k' + 3), fibB (k' + 2) + 1] := by simp
          rw [hp, hcat2])
      exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans
        (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
    · -- x ≥ bk1 + 1
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ (fibB (k' + 3) + (x - 1 - fibB (k' + 3)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) (fibB (k' + 3) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))) :=
        h1.cast_dst (by
          have hq : x - 1 = fibB (k' + 3) + (x - 1 - fibB (k' + 3)) := by omega
          have hr : fibB (k' + 3) = fibB (k' + 3) + 0 := by omega
          (conv_lhs => rw [hq]; dsimp only [tailM3_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3)) 1 (by omega) [] trivial
        (x - 1 - fibB (k' + 3)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons] at h2
      by_cases heq2 : x = fibB (k' + 3) + 1
      · subst heq2
        simp only [Nat.add_sub_cancel, Nat.sub_self, repQ] at h1' h2
        have h3' := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 3))
          ((0, 1) :: (2, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))).cast_dst (by
            have ha : 1 + 2 * fibB (k' + 3) = 2 * fibB (k' + 3) + 1 := by omega
            (conv_lhs => rw [ha, repCons_pos (.r1 3) (by
              have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
        have h4' := sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 3) + 1)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 3) + 1) ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h6 := (sEL1_00_drain_to_hub msL cL (repP (2 * fibB (k' + 3) + 1)
          (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
            (conv_lhs => rw [hcat]); try rfl)
        have h7 := (hub_drain_list (A.sum + fibB (k' + 3) - 1) A hA
          (repP (2 * fibB (k' + 3) + 2) (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
              have hcat2 : encBlocks A (repP (2 * fibB (k' + 3) + 2) (.r3 :: repP 2 (.r3 ::
                  repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                    :: baseT (k' + 2))))) =
                  encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) ++ [2])
                    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                      :: baseT (k' + 2))) := by
                have : 2 * fibB (k' + 3) + 2 = fibB (k' + 3) + 1 + (fibB (k' + 3) + 1) := by omega
                rw [encBlocks_append, encBlocks_append, this]; rfl
              rw [hcat2])
        have h8 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4)
          + (fibB (k' + 3) + 1) - 6)
            (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)])
              ++ [fibB (k' + 2) + 1])
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
          ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1)
            (2 * (A.sum + fibB (k' + 3) - 1) + A.sum)
            ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) ++ [2])
            (validMids_append_one 2 (allPos_append hA ⟨by omega, trivial⟩))
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
              rw [bounceOut_append_single]
              have hp : 2 * (A.sum + fibB (k' + 3) - 1) + A.sum + (fibB (k' + 2) - 1) =
                  3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6 := by omega
              have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
              rw [hp, hl])
        have h9 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6)
          (fibB (k' + 2))
          (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) (allPos_append hA ⟨by omega, trivial⟩)
            (.r1 2 :: .r3 :: baseT (k' + 2))
        have h10 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6 + 1)
          (fibB (k' + 2) + 1)
          (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) (allPos_append hA ⟨by omega, trivial⟩)
            (by omega)).cast_dst (by
            have hp : 2 * (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 6 + 1) +
                (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]).sum + (fibB (k' + 2) + 1)
                  + fibB (k' + 2) + 1 =
                7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 3) + 1) - 9 := by
              simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
            have hcat2 : (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1)]) ++ [fibB (k' + 2) + 1] =
                A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 1), fibB (k' + 2) + 1] := by simp
            rw [hp, hcat2])
        exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5.trans
          (h6.trans (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
      · -- x ≥ bk1 + 2
        have h3' := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 3))
          ((0, 1) :: repQ (x - 1 - fibB (k' + 3)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))).cast_dst (by
            have hq : x - 1 - fibB (k' + 3) = (x - fibB (k' + 3) - 2) + 1 := by omega
            have ha : 1 + 2 * fibB (k' + 3) = 2 * fibB (k' + 3) + 1 := by omega
            (conv_lhs => rw [hq, ha, repCons_pos (.r1 3) (by
              have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
        have h4' := era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 2)
          ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 3) + 1)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 3) + 1)
          ((0, 1) :: repQ (x - fibB (k' + 3) - 2) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        by_cases heq3 : x = fibB (k' + 3) + 2
        · subst heq3
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h3' h4' h5
          have h6 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 3) + 1)
            (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
                change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                  repP (2 * fibB (k' + 3) + 3) (.r3 :: encBlocks [2]
                    (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 2)
                    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
                (conv_lhs => rw [repCons_pos (.r1 3) (by
                  have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
          have h7 := (sARB_00_drain_r13 (2 * fibB (k' + 3) + 3) (by
            omega) [2] ⟨by omega, trivial⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))).cast_dst (by
              (conv_lhs => simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h8 := (hub_drain_list (A.sum + (fibB (k' + 3) + 2 - 1) - 1) A hA
            (repP (2 * fibB (k' + 3) + 3) (.r3 :: repP 3 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 2)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
                have hcat2 : encBlocks A (repP (2 * fibB (k' + 3) + 3) (.r3 :: repP 3 (.r3 ::
                    repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                      :: baseT (k' + 2))))) =
                    encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) ++ [3])
                      (repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                        :: baseT (k' + 2))) := by
                  have : 2 * fibB (k' + 3) + 3 = fibB (k' + 3) + 1 + (fibB (k' + 3) + 2) := by omega
                  rw [encBlocks_append, encBlocks_append, this]; rfl
                rw [hcat2])
          have h9 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4)
            + (fibB (k' + 3) + 2) - 6)
              (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)])
                ++ [fibB (k' + 2) + 1])
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
            ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 2)
              (2 * (A.sum + (fibB (k' + 3) + 2 - 1) - 1) + A.sum)
              ((A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) ++ [3])
              (validMids_append_one 3 (allPos_append hA ⟨by omega, trivial⟩))
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst
                (by
                rw [bounceOut_append_single]
                have hp : 2 * (A.sum + (fibB (k' + 3) + 2 - 1) - 1) + A.sum + (fibB (k' + 2) - 2) =
                    3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6 := by omega
                have hl : 3 + (fibB (k' + 2) - 2) = fibB (k' + 2) + 1 := by omega
                rw [hp, hl])
          have h10 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6)
            (fibB (k' + 2))
            (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) (allPos_append hA ⟨by omega, trivial⟩)
              (.r1 2 :: .r3 :: baseT (k' + 2))
          have h11 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6 + 1)
            (fibB (k' + 2) + 1)
            (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) (allPos_append hA ⟨by omega, trivial⟩)
              (by omega)).cast_dst (by
              have hp : 2 * (3 * A.sum + fibB (k' + 4) + (fibB (k' + 3) + 2) - 6 + 1) +
                  (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]).sum + (fibB (k' + 2) + 1)
                    + fibB (k' + 2) + 1 =
                  7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 3) + 2) - 9 := by
                simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
              have hcat2 : (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2)]) ++ [fibB (k' + 2) + 1] =
                  A ++ [fibB (k' + 3) + 1 + (fibB (k' + 3) + 2), fibB (k' + 2) + 1] := by simp
              rw [hp, hcat2])
          exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
            (h9.trans (h10.trans h11)))))))))).mono (by omega)
        · -- bk1 + 3 ≤ x ≤ bk2 - 1
          have h5' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (x - fibB (k' + 3) - 3)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (2 * fibB (k' + 3) + 1) (.r3 :: repP 2
                (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
            h5.cast_dst (by
              have hq : x - fibB (k' + 3) - 2 = (x - fibB (k' + 3) - 3) + 1 := by omega
              (conv_lhs => rw [hq]); try rfl)
          have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 3) - 3)
            ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 3) + 1)
              (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
              have hq : x - fibB (k' + 3) - 3 = (x - fibB (k' + 3) - 3) + 0 := by omega
              have hr : fibB (k' + 2) - 1 = (x - fibB (k' + 3) - 3) + (fibB (k' + 4) - x) := by
                omega
              change _ = (Mode.sARB, (0, 1) :: repQ ((x - fibB (k' + 3) - 3) + 0)
                ((2, 0) :: repQ cL (revL msL [])),
                repP (2 * fibB (k' + 3) + 3) (.r3 :: encBlocks [2]
                  (repCons (.r1 3) ((x - fibB (k' + 3) - 3) + (fibB (k' + 4) - x))
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
              simp only [encBlocks, ← hq, ← hr]; try rfl)
          have h7 := (BR.of_reachesIn (subhub_multi_bounce (x - fibB (k' + 3) - 3)
            (2 * fibB (k' + 3) + 3) (by omega)
            [2] trivial 0 (fibB (k' + 4) - x) ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h7
          have h7' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP (fibB (k' + 3) + x) (.r3 :: encBlocks [x - fibB (k' + 3) - 1]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 1)
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
            h7.cast_dst (by
              have h1a : 2 * fibB (k' + 3) + 3 + (x - fibB (k' + 3) - 3) = fibB (k' + 3) + x := by
                omega
              have h2a : 2 + (x - fibB (k' + 3) - 3) = x - fibB (k' + 3) - 1 := by omega
              have hr : fibB (k' + 4) - x = (fibB (k' + 4) - x - 1) + 1 := by omega
              (conv_lhs => rw [h1a, h2a, hr]); try rfl)
          have h8 := (sARB_01_20_step_to_00 (fibB (k' + 3) + x) (by omega) [x - fibB (k' + 3) - 1]
            ⟨by omega, trivial⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 4) - x - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))).cast_dst (by
              simp only [bounceOut, addLast, encBlocks]
              have h2a : x - fibB (k' + 3) - 1 + 1 = x - fibB (k' + 3) := by omega
              rw [h2a])
          by_cases hlt2 : x < fibB (k' + 4) - 1
          · have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 3) + x + 1) (.r3 :: encBlocks [x - fibB (k' + 3)]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2)
                    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
              h8.cast_dst (by
                have hr : fibB (k' + 4) - x - 1 = (fibB (k' + 4) - x - 2) + 1 := by omega
                (conv_lhs => rw [hr]); try rfl)
            have h9 := (sARB_00_drain_r13 (fibB (k' + 3) + x + 1) (by omega) [x - fibB (k' + 3)]
              ⟨by omega, trivial⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2)))).cast_dst (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : fibB (k' + 3) + x + 1 - 1 + 1 = fibB (k' + 3) + 1 + x := by omega
                rw [h1a])
            have h10 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
              (repP (fibB (k' + 3) + 1 + x) (.r3 :: repP (x - fibB (k' + 3) + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                  :: baseT (k' + 2)))))).cast_dst (by
                  change _ = (Mode.sEL1, [], .r1 2 :: repP (2 * (A.sum + (x - 1) - 1) + A.sum)
                    (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + x]) ++ [x - fibB (k' + 3) + 1])
                      (repCons (.r1 3) (fibB (k' + 4) - x - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                        :: baseT (k' + 2)))))
                  (conv_lhs => rw [encBlocks_snoc_snoc]); try rfl)
            have h11 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 4) + x - 6)
                (.r3 :: encBlocks ((A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1])
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
              ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - x - 2)
                (2 * (A.sum + (x - 1) - 1) + A.sum)
                ((A ++ [fibB (k' + 3) + 1 + x]) ++ [x - fibB (k' + 3) + 1])
                (validMids_append_one (x - fibB (k' + 3) + 1) (allPos_append hA ⟨by omega,
                  trivial⟩))
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst
                  (by
                  rw [bounceOut_append_single]
                  have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 4) - x - 2) =
                      3 * A.sum + fibB (k' + 4) + x - 6 := by omega
                  have hl : x - fibB (k' + 3) + 1 + (fibB (k' + 4) - x - 2) = fibB (k' + 2)
                    + 1 := by omega
                  rw [hp, hl])
            have h12 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 4) + x - 6) (fibB (k' + 2))
              (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩)
                (.r1 2 :: .r3 :: baseT (k' + 2))
            have h13 := (m2_m3_hub_finish k' (3 * A.sum + fibB (k' + 4) + x - 6 + 1)
              (fibB (k' + 2) + 1)
              (A ++ [fibB (k' + 3) + 1 + x]) (allPos_append hA ⟨by omega, trivial⟩) (by
                omega)).cast_dst (by
                have hp : 2 * (3 * A.sum + fibB (k' + 4) + x - 6 + 1)
                  + (A ++ [fibB (k' + 3) + 1 + x]).sum +
                    (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 =
                    7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * x - 9 := by
                  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                have hcat2 : (A ++ [fibB (k' + 3) + 1 + x]) ++ [fibB (k' + 2) + 1] =
                    A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1] := by simp
                rw [hp, hcat2])
            exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans (h11.trans (h12.trans h13)))))))))))).mono (by omega)
          · have hxeq : x = fibB (k' + 4) - 1 := by omega
            subst hxeq
            have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP ((fibB (k' + 4) + fibB (k' + 3) - 1) + 1) (.r3
                  :: encBlocks [] (repP (fibB (k' + 2) + 1)
                  (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
              h8.cast_dst (by
                have h1a : fibB (k' + 3) + (fibB (k' + 4) - 1) + 1
                  = (fibB (k' + 4) + fibB (k' + 3) - 1) + 1 := by omega
                have h2a : fibB (k' + 4) - 1 - fibB (k' + 3) = fibB (k' + 2) + 1 := by omega
                have hr : fibB (k' + 4) - (fibB (k' + 4) - 1) - 1 = 0 := by omega
                (conv_lhs => rw [h1a, h2a, hr]); try rfl)
            have h9 := subhub_r12_step1_cons (fibB (k' + 4) + fibB (k' + 3) - 1) (fibB (k' + 2) + 1)
              [] trivial
              ((0, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT (k' + 2))
            have h10 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 4) + fibB (k' + 3) - 1)
              (.r3 :: repP (fibB (k' + 2) + 2) (.r1 2 :: .r3 :: .r1 2 :: .r3
                :: baseT (k' + 2))))).cast_dst (by
                (conv_lhs => rw [hcat]); try rfl)
            have h11 := (hub_drain_list (A.sum + (fibB (k' + 4) - 1 - 1) - 1) A hA
              (repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 2)
                (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
                  have h1a : fibB (k' + 4) + fibB (k' + 3) = fibB (k' + 3) + 1
                    + (fibB (k' + 4) - 1) := by omega
                  (conv_lhs => rw [h1a, encBlocks_snoc]); try rfl)
            have h12 := (m2_m3_hub_finish k' (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum)
              (fibB (k' + 2) + 1)
              (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1)]) (allPos_append hA ⟨by omega,
                trivial⟩) (by omega)).cast_dst (by
                have hp : 2 * (2 * (A.sum + (fibB (k' + 4) - 1 - 1) - 1) + A.sum) +
                    (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1)]).sum + (fibB (k' + 2) + 1)
                      + fibB (k' + 2) + 1 =
                    7 * A.sum + 3 * fibB (k' + 4) + fibB (k' + 2)
                      + 3 * (fibB (k' + 4) - 1) - 9 := by
                  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                have hcat2 : (A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1)]) ++ [fibB (k' + 2) + 1]
                  =
                    A ++ [fibB (k' + 3) + 1 + (fibB (k' + 4) - 1), fibB (k' + 2) + 1] := by simp
                rw [hp, hcat2])
            exact (h1'.trans (h2.trans (h3'.trans (h4'.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans (h11.trans h12))))))))))).mono (by omega)

theorem bounce_M3_x1_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: .r1 2 :: .r3 :: tailM3_m1 k')
      (.sARB, [], repP (3 * fibB (k' + 4) + fibB (k' + 2) - 1)
        (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP (fibB (k' + 2) + 1)
          (.r3 :: repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1)))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  have hr : tailM3_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))) := by
    unfold tailM3_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := BR.of_reachesIn (x1_nil_entry (repCons (.r1 3) (fibB (k' + 3) - 1)
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))))
  have h2 := (BR.of_reachesIn (hub_multi_bounce (fibB (k' + 3) - 1) 0 [2] trivial
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, Nat.zero_add] at h2
  have h2' : BR 0 _ (.sEL1, [], .r1 2 :: repP (fibB (k' + 3) - 1)
      (.r3 :: encBlocks ([] ++ [fibB (k' + 3) + 1]) (.r1 2 :: .r1 3
        :: repCons (.r1 3) (fibB (k' + 2))
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h2.cast_dst (by
      have hl : 2 + (fibB (k' + 3) - 1) = fibB (k' + 3) + 1 := by omega
      (conv_lhs => rw [hl]); try rfl)
  have h3' := (hub_r1_2_step1 (fibB (k' + 3) - 1) (fibB (k' + 3)) [] trivial
    (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
      (by
      (conv_lhs => rw [repCons_pos (.r1 3) (by have := fibB_ge_three (k' + 2) (by omega); omega)]);
        try rfl)
  have h4' := (hub_r1_2_step2_r13 (fibB (k' + 3) - 1 + 1) (fibB (k' + 3)) [] trivial
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by rfl)
  have h5 : BR 0 _ (.sEL1, [], .r1 2 :: repP (fibB (k' + 4) - 2)
      (.r3 :: encBlocks ([fibB (k' + 3) + 1] ++ [fibB (k' + 2) + 1])
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
    ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) (fibB (k' + 3) - 1 + 1 + 1)
      ([fibB (k' + 3) + 1] ++ [2]) (validMids_append_one 2 ⟨by omega, trivial⟩)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
        rw [bounceOut_append_single]
        have hp : fibB (k' + 3) - 1 + 1 + 1 + (fibB (k' + 2) - 1) = fibB (k' + 4) - 2 := by omega
        have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
        rw [hp, hl])
  have h6 := hub_r1_2_step1 (fibB (k' + 4) - 2) (fibB (k' + 2)) [fibB (k' + 3) + 1] ⟨by omega,
    trivial⟩
    (.r1 2 :: .r3 :: baseT (k' + 2))
  have h7 := (m2_m3_hub_finish k' (fibB (k' + 4) - 2 + 1) (fibB (k' + 2) + 1) [fibB (k' + 3) + 1]
    ⟨by omega, trivial⟩ (by omega)).cast_dst (by
    have hp : 2 * (fibB (k' + 4) - 2 + 1) + [fibB (k' + 3) + 1].sum + (fibB (k' + 2) + 1)
      + fibB (k' + 2) + 1 =
        3 * fibB (k' + 4) + fibB (k' + 2) - 1 := by simp; omega
    (conv_lhs => simp only [List.cons_append, List.nil_append, encBlocks, hp]); try rfl)
  exact (h1.trans (h2'.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

private theorem bounce_M3_x1_cross_mid (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 4) - 1 ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM3_m1 k'))
      (.sARB, (0, 1) :: repQ (a - (fibB (k' + 4) - 1)) (revL A_pre
        ((2, 0) :: repQ (A_pre.sum + a - 1) [])),
        repP (fibB (k' + 4) - 1) (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP (fibB (k' + 2) + 1)
          (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  set L_under := revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) [])
  have hr : tailM3_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))) := by
    unfold tailM3_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))))).cast_dst (by
      (conv_lhs => rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 3) - 1) + (a - fibB (k' + 3)) := by omega
      have hr2 : fibB (k' + 3) - 1 = (fibB (k' + 3) - 1) + 0 := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h3' := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3) - 1) 1 (by omega) [2] trivial
    (a - fibB (k' + 3)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2))))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3'
  have h3'' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 3)) L_under,
      repP ((fibB (k' + 3) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 3) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2))
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))) :=
    h3'.cast_dst (by
      have h1a : 1 + (fibB (k' + 3) - 1) = (fibB (k' + 3) - 1) + 1 := by omega
      have h2a : 2 + (fibB (k' + 3) - 1) = fibB (k' + 3) + 1 := by omega
      (conv_lhs => rw [h1a, h2a]); try rfl)
  have h4' := (subhub_r12_step1_cons (fibB (k' + 3) - 1) (fibB (k' + 3) + 1) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 3)) L_under)
    (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
      (by
      have hq : a - fibB (k' + 3) = (a - fibB (k' + 3) - 1) + 1 := by omega
      (conv_lhs => rw [hq, repCons_pos (.r1 3) (by
        have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
  have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 3) - 1) L_under) (fibB (k' + 3) - 1)
    (.r3 :: repP (fibB (k' + 3) + 2)
      (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
      have h1a : fibB (k' + 3) - 1 + 2 = fibB (k' + 3) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 3) - 1) L_under,
        repP (fibB (k' + 3) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 3) + 2)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))))
      simp only [encBlocks, ← h1a]; try rfl)
  have h6 := (subhub_r12_step2_cons (fibB (k' + 3)) (fibB (k' + 3)) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 3) - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      have hq : a - fibB (k' + 3) - 1 = (a - fibB (k' + 3) - 2) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h7 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 3) - 2) L_under) (fibB (k' + 3))
    (.r3 :: encBlocks [fibB (k' + 3) + 1, 2]
      (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))))).cast_dst (by
      have hq : a - fibB (k' + 3) - 2 = (fibB (k' + 2) - 1) + (a - (fibB (k' + 4) - 1)) := by omega
      have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h8 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) (fibB (k' + 3) + 2) (by
    omega)
    [fibB (k' + 3) + 1, 2] ⟨by omega, trivial⟩ (a - (fibB (k' + 4) - 1)) 0 L_under
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h8
  have h8' : BR 0 _ (.sARB, (0, 1) :: repQ (a - (fibB (k' + 4) - 1)) L_under,
      repP (fibB (k' + 4) - 1) (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
    h8.cast_dst (by
      have h1a : fibB (k' + 3) + 2 + (fibB (k' + 2) - 1) = fibB (k' + 4) - 1 := by omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      rw [h1a, h2a])
  exact (h1.trans (h2.trans (h3''.trans (h4'.trans (h5.trans (h6.trans (h7.trans h8'))))))).mono (by
    omega)

theorem bounce_M3_halt_x1 (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 4) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM3_m1 k'))
      (.sARA, (0, 1) :: repQ (a - fibB (k' + 4)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        repP (fibB (k' + 4)) (.r2 :: .r1 1 :: repCons (.r1 3) (fibB (k' + 3) + 1)
          (.r3 :: repCons (.r1 3) (fibB (k' + 2) + 1) (repP 6 (.r3 :: tailTk_m3 k'))))) := by
  have h4 := fibB_k4_ge k'
  set L_under := revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) [])
  have h1 := (bounce_M3_x1_cross_mid k' A_pre hA_pre a (by omega)).cast_dst (by
    have hq : a - (fibB (k' + 4) - 1) = (a - fibB (k' + 4)) + 1 := by omega
    have ha1 : fibB (k' + 4) - 1 = (fibB (k' + 4) - 2) + 1 := by omega
    change _ = (Mode.sARB, (0, 1) :: repQ ((a - fibB (k' + 4)) + 1) L_under,
      repP ((fibB (k' + 4) - 2) + 1) (.r3 :: encBlocks [fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
    simp only [encBlocks, ← hq, ← ha1]; try rfl)
  have h2 := subhub_r12_step1_cons (fibB (k' + 4) - 2) (fibB (k' + 2) + 1) [fibB (k' + 3) + 1]
    ⟨by omega, trivial⟩
    ((0, 1) :: repQ ((a - fibB (k' + 4)) + 1) L_under) (.r1 2 :: .r3 :: baseT (k' + 2))
  have h3 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 4)) L_under) (fibB (k' + 4) - 2)
    (.r3 :: encBlocks [fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 2)
      (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
      have ha1 : fibB (k' + 4) - 2 + 2 = fibB (k' + 4) := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 4)) L_under,
        encBlocks [fibB (k' + 4), fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
      (conv_lhs => rw [baseT_split_three k', ha1]); try rfl)
  have h4' := m2_m3_halt_turn [fibB (k' + 4), fibB (k' + 3) + 1] (fibB (k' + 2) + 1)
    ((0, 1) :: repQ (a - fibB (k' + 4)) L_under) (tailTk_m3 k')
  have h5 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 2) + 1) (revL [fibB (k' + 4), fibB (k' + 3) + 1]
      ((0, 1) :: repQ (a - fibB (k' + 4)) L_under)))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h6 := sARA_sweep_Q (fibB (k' + 2) + 1)
    (revL [fibB (k' + 4), fibB (k' + 3) + 1] ((0, 1) :: repQ (a - fibB (k' + 4)) L_under))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h7 := sARA_drain_from_r12 (fibB (k' + 4)) [fibB (k' + 3) + 1] (fibB (k' + 2) + 1)
    ((0, 1) :: repQ (a - fibB (k' + 4)) L_under) (repP 5 (.r3 :: tailTk_m3 k'))
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M3_x1_eq (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [fibB (k' + 4) - 1])
      (.r1 2 :: .r3 :: tailM3_m1 k'))
      (.sARB, [], repP (4 * A_pre.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8)
        (.r3 :: encBlocks (((2 * A_pre.sum + fibB (k' + 4) - 3) :: (A_pre.sum + fibB (k' + 4) - 2)
          :: A_pre) ++
            [fibB (k' + 4), fibB (k' + 3) + 1, fibB (k' + 2) + 1])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + fibB (k' + 4) - 2) A_pre
  have hH : A_pre.sum + (fibB (k' + 4) - 1) - 1 = A_pre.sum + fibB (k' + 4) - 2 := by omega
  have h1 := (bounce_M3_x1_cross_mid k' A_pre hA_pre (fibB (k' + 4) - 1) le_rfl).cast_dst (by
    simp only [Nat.sub_self, repQ]
    have ha : fibB (k' + 4) - 1 = (fibB (k' + 4) - 2) + 1 := by omega
    change _ = (Mode.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      encBlocks [(fibB (k' + 4) - 2) + 1, fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: tailTk_m3 k')))
    (conv_lhs => rw [hH, hrev, baseT_split_three k', ha]); try rfl)
  have h2 := (m2_m3_eq_turn_cons (fibB (k' + 4) - 2) (fibB (k' + 2) + 1) [fibB (k' + 3) + 1]
    ⟨by omega, trivial⟩
    (repQ cL (revL msL [])) (tailTk_m3 k')).cast_dst (by
      have ha : fibB (k' + 4) - 2 + 2 = fibB (k' + 4) := by omega
      rw [ha])
  have h3 := BR.of_reachesIn (sEL1_00_r1_4
    (repQ (fibB (k' + 2) + 1) (revL [fibB (k' + 4), fibB (k' + 3) + 1]
      ((0, 0) :: repQ cL (revL msL []))))
    (repP 5 (.r3 :: tailTk_m3 k')))
  have h4' := sARA_sweep_Q (fibB (k' + 2) + 1)
    (revL [fibB (k' + 4), fibB (k' + 3) + 1] ((0, 0) :: repQ cL (revL msL [])))
    (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k'))
  have h5 := sARA_drain_from_r12 (fibB (k' + 4)) [fibB (k' + 3) + 1] (fibB (k' + 2) + 1)
    ((0, 0) :: repQ cL (revL msL [])) (repP 5 (.r3 :: tailTk_m3 k'))
  have h6 := (sARA_00_flush msL cL (repP (fibB (k' + 4)) (.r2 :: .r1 1
    :: encDrainHead [fibB (k' + 3) + 1] (fibB (k' + 2) + 1)
    (repP 6 (.r3 :: tailTk_m3 k'))))).cast_dst (by
      (conv_lhs => rw [encStream_eq_noEnd, hcat]); try rfl)
  have h7 := (m2_m3_eq_pass2_r11 k' (A_pre.sum + fibB (k' + 4) - 2) (fibB (k' + 4)) (by omega) (by
    omega)
    A_pre hA_pre [fibB (k' + 3) + 1] ⟨by omega, trivial⟩ (fibB (k' + 2) + 1) (by
      omega)).cast_dst (by
      have hp : 2 * (A_pre.sum + fibB (k' + 4) - 2 + A_pre.sum) + fibB (k' + 4)
        + [fibB (k' + 3) + 1].sum +
          (fibB (k' + 2) + 1) + fibB (k' + 2) - 4 =
          4 * A_pre.sum + 4 * fibB (k' + 4) + fibB (k' + 2) - 8 := by simp; omega
      have hh : A_pre.sum + fibB (k' + 4) - 2 + A_pre.sum - 1 = 2 * A_pre.sum
        + fibB (k' + 4) - 3 := by omega
      simp only [List.append_assoc, List.cons_append, List.nil_append] at *
      rw [hp, hh])
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem bounce_M3_x1_lt (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 4) - 2) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM3_m1 k'))
      (.sARB, [], repP (7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * a - 6)
        (.r3 :: encBlocks (A_pre ++ [a + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h3 := fibB_k3_ge k'
  have h4 := fibB_k4_ge k'
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + a - 1) A_pre
  have hr : tailM3_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))) := by
    unfold tailM3_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a ha1
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))))).cast_dst (by
      have hq : a = (a - 1) + 1 := by omega
      (conv_lhs => rw [hrev, hq]); try rfl)
  have h2 := BR.of_reachesIn (x1_entry (repQ (a - 1) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 3) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))))
  by_cases hlt1 : a < fibB (k' + 3) - 1
  · have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((a - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((a - 1) + (fibB (k' + 3) - a))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))))) :=
      h2.cast_dst (by
        have hq : a - 1 = (a - 1) + 0 := by omega
        have hr2 : fibB (k' + 3) - 1 = (a - 1) + (fibB (k' + 3) - a) := by omega
        (conv_lhs => rw [hq]; rw [hr2]); try rfl)
    have h3' := (BR.of_reachesIn (subhub_multi_bounce (a - 1) 1 (by
      omega) [2] trivial 0 (fibB (k' + 3) - a)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2))))).mono (Nat.zero_le _)
    simp only [bounceOut, addLast, encBlocks, repQ] at h3'
    have h3'' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP a (.r3 :: encBlocks [a + 1] (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - a - 1)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))))) :=
      h3'.cast_dst (by
        have h1a : 1 + (a - 1) = a := by omega
        have h2a : 2 + (a - 1) = a + 1 := by omega
        have hr2 : fibB (k' + 3) - a = (fibB (k' + 3) - a - 1) + 1 := by omega
        (conv_lhs => rw [h1a, h2a, hr2]); try rfl)
    have h4' := (sARB_01_20_step_to_00 a ha1 [a + 1] ⟨by omega, trivial⟩ (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 3) - a - 1)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).cast_dst (by
        simp only [bounceOut, addLast, encBlocks]
        have h2a : a + 1 + 1 = a + 2 := by omega
        have hr2 : fibB (k' + 3) - a - 1 = (fibB (k' + 3) - a - 2) + 1 := by omega
        (conv_lhs => rw [h2a, hr2]); try rfl)
    have h5 := (sARB_00_drain_r13 (a + 1) (by omega) [a + 2] ⟨by omega, trivial⟩ msL cL
      (repCons (.r1 3) (fibB (k' + 3) - a - 2)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).cast_dst (by
        simp only [coreOut, addLast, encBlocks, hcat]
        have h1a : a + 1 - 1 + 1 = a + 1 := by omega
        have h2a : a + 2 + 1 = a + 3 := by omega
        rw [h1a, h2a])
    have h6 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
      (repP (a + 1) (.r3 :: repP (a + 3) (.r3 :: repCons (.r1 3) (fibB (k' + 3) - a - 2)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))))).cast_dst (by
          change _ = (Mode.sEL1, [], .r1 2 :: repP (2 * (A_pre.sum + a - 1) + A_pre.sum)
            (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [a + 3]) (repCons (.r1 3)
              (fibB (k' + 3) - a - 2)
              (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2))))))
          (conv_lhs => rw [encBlocks_snoc_snoc]); try rfl)
    have h7 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 3) + a - 4)
        (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [fibB (k' + 3) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 3) - a - 2)
        (2 * (A_pre.sum + a - 1) + A_pre.sum)
        ((A_pre ++ [a + 1]) ++ [a + 3]) (validMids_append_one (a + 3)
          (allPos_append hA_pre ⟨by omega, trivial⟩))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 3) - a - 2) =
              3 * A_pre.sum + fibB (k' + 3) + a - 4 := by omega
          have hl : a + 3 + (fibB (k' + 3) - a - 2) = fibB (k' + 3) + 1 := by omega
          (conv_lhs => rw [hp, hl]); try rfl)
    have h8 := (hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 3) + a - 4) (fibB (k' + 3))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
      (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).cast_dst
        (by
        (conv_lhs => rw [repCons_pos (.r1 3) (by
          have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
    have h9 := (hub_r1_2_step2_r13 (3 * A_pre.sum + fibB (k' + 3) + a - 4 + 1) (fibB (k' + 3))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
      (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))).cast_dst (by
        have hcat2 : (A_pre ++ [a + 1]) ++ [fibB (k' + 3) + 1, 2]
          = (A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [2] := by simp
        rw [hcat2])
    have h10 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 4) + a - 5)
        (.r3 :: encBlocks ((A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [fibB (k' + 2) + 1])
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) (3 * A_pre.sum + fibB (k' + 3) + a - 4
        + 1 + 1)
        ((A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [2])
        (validMids_append_one 2 (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩))
        (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 3 * A_pre.sum + fibB (k' + 3) + a - 4 + 1 + 1 + (fibB (k' + 2) - 1) =
              3 * A_pre.sum + fibB (k' + 4) + a - 5 := by omega
          have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
          rw [hp, hl])
    have h11 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 4) + a - 5) (fibB (k' + 2))
      (A_pre ++ [a + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩)
      (.r1 2 :: .r3 :: baseT (k' + 2))
    have h12 := (m2_m3_hub_finish k' (3 * A_pre.sum + fibB (k' + 4) + a - 5 + 1) (fibB (k' + 2) + 1)
      (A_pre ++ [a + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩)
        (by omega)).cast_dst (by
        have hp : 2 * (3 * A_pre.sum + fibB (k' + 4) + a - 5 + 1)
          + (A_pre ++ [a + 1, fibB (k' + 3) + 1]).sum +
            (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 =
            7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * a - 6 := by
          simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
        have hcat2 : (A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [fibB (k' + 2) + 1] =
            A_pre ++ [a + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1] := by simp
        rw [hp, hcat2])
    exact (h1.trans (h2'.trans (h3''.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
      (h9.trans (h10.trans (h11.trans h12))))))))))).mono (by omega)
  · by_cases heq1 : a = fibB (k' + 3) - 1
    · subst heq1
      have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 3) - 2) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((fibB (k' + 3) - 2) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))) :=
        h2.cast_dst (by
          have hq : fibB (k' + 3) - 1 - 1 = (fibB (k' + 3) - 2) + 0 := by omega
          have hr2 : fibB (k' + 3) - 1 = (fibB (k' + 3) - 2) + 1 := by omega
          (conv_lhs => rw [hq]; rw [hr2]); try rfl)
      have h3' := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3) - 2) 1 (by
        omega) [2] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, encBlocks, repQ, repCons] at h3'
      have h3'' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
          repP (fibB (k' + 3) - 1) (.r3 :: encBlocks [fibB (k' + 3)]
            (.r1 3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2))
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
        h3'.cast_dst (by
          have h1a : 1 + (fibB (k' + 3) - 2) = fibB (k' + 3) - 1 := by omega
          have h2a : 2 + (fibB (k' + 3) - 2) = fibB (k' + 3) := by omega
          (conv_lhs => rw [h1a, h2a]); try rfl)
      have h4' := (sARB_01_20_step_to_00 (fibB (k' + 3) - 1) (by omega) [fibB (k' + 3)] ⟨by omega,
        trivial⟩
        (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          simp only [bounceOut, addLast, encBlocks]
          change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
            repP ((fibB (k' + 3) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 3) + 1)
              (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2))
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))))
          rfl)
      have h5 := (subhub_r12_step1_cons (fibB (k' + 3) - 1) (fibB (k' + 3) + 1) [] trivial
        ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          (conv_lhs => rw [repCons_pos (.r1 3) (by
            have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
      have h6 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 3) - 1)
        (.r3 :: repP (fibB (k' + 3) + 2)
        (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
          (conv_lhs => rw [hcat]); try rfl)
      have h7 := (hub_drain_list (A_pre.sum + (fibB (k' + 3) - 1) - 1) A_pre hA_pre
        (repP (fibB (k' + 3) - 1 + 1) (.r3 :: repP (fibB (k' + 3) + 2)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
              (conv_lhs => rw [encBlocks_snoc]); try rfl)
      have h8 := (hub_r1_2_step2_r13 (2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum)
        (fibB (k' + 3))
        (A_pre ++ [fibB (k' + 3) - 1 + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
        (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2)))).cast_dst (by
          have hcat2 : (A_pre ++ [fibB (k' + 3) - 1 + 1]) ++ [fibB (k' + 3) + 1, 2] =
              (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1]) ++ [2] := by simp
          rw [hcat2])
      have h9 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 4)
        + (fibB (k' + 3) - 1) - 5)
          (.r3 :: encBlocks ((A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1])
            ++ [fibB (k' + 2) + 1])
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
        ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1)
          (2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum + 1)
          ((A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1]) ++ [2])
          (validMids_append_one 2 (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩))
          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
            rw [bounceOut_append_single]
            have hp : 2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum + 1
              + (fibB (k' + 2) - 1) =
                3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) - 1) - 5 := by omega
            have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
            rw [hp, hl])
      have h10 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) - 1) - 5)
        (fibB (k' + 2))
        (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega,
          ⟨by omega, trivial⟩⟩)
        (.r1 2 :: .r3 :: baseT (k' + 2))
      have h11 := (m2_m3_hub_finish k' (3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) - 1) - 5 + 1)
        (fibB (k' + 2) + 1)
        (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega,
          ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
          have hp : 2 * (3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) - 1) - 5 + 1) +
              (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1]).sum + (fibB (k' + 2) + 1)
                + fibB (k' + 2) + 1 =
              7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * (fibB (k' + 3) - 1) - 6 := by
            simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
          have hcat2 : (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1]) ++ [fibB (k' + 2) + 1]
            =
              A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1] := by simp
          rw [hp, hcat2])
      exact (h1.trans (h2'.trans (h3''.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
        (h9.trans (h10.trans h11)))))))))).mono (by omega)
    · -- a ≥ bk1
      have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 3) - 1) + (a - fibB (k' + 3)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((fibB (k' + 3) - 1) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))) :=
        h2.cast_dst (by
          have hq : a - 1 = (fibB (k' + 3) - 1) + (a - fibB (k' + 3)) := by omega
          have hr2 : fibB (k' + 3) - 1 = (fibB (k' + 3) - 1) + 0 := by omega
          (conv_lhs => rw [hq]; rw [hr2]); try rfl)
      have h3' := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 3) - 1) 1 (by omega) [2] trivial
        (a - fibB (k' + 3)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, encBlocks, repCons] at h3'
      have h3'' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 3))
        ((2, 0) :: repQ cL (revL msL [])),
          repP ((fibB (k' + 3) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 3) + 1)
            (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2))
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))) :=
        h3'.cast_dst (by
          have h1a : 1 + (fibB (k' + 3) - 1) = (fibB (k' + 3) - 1) + 1 := by omega
          have h2a : 2 + (fibB (k' + 3) - 1) = fibB (k' + 3) + 1 := by omega
          (conv_lhs => rw [h1a, h2a]); try rfl)
      by_cases heq2 : a = fibB (k' + 3)
      · subst heq2
        simp only [Nat.sub_self, repQ] at h2' h3''
        have h4' := (subhub_r12_step1_cons (fibB (k' + 3) - 1) (fibB (k' + 3) + 1) [] trivial
          ((0, 1) :: (2, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))).cast_dst (by
            (conv_lhs => rw [repCons_pos (.r1 3) (by
              have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
        have h5 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (fibB (k' + 3) - 1)
          (.r3 :: repP (fibB (k' + 3) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
            have h1a : fibB (k' + 3) - 1 + 2 = fibB (k' + 3) + 1 := by omega
            change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
              repP (fibB (k' + 3) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 3) + 2)
                (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))))
            simp only [encBlocks, ← h1a]; try rfl)
        have h6 := subhub_r12_step2_cons (fibB (k' + 3)) (fibB (k' + 3)) [] trivial
          ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        have h7 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 3))
          (.r3 :: encBlocks [fibB (k' + 3) + 1, 2]
            (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))))).cast_dst (by
              (conv_lhs => rw [hcat]); try rfl)
        have h8 := (hub_drain_list (A_pre.sum + fibB (k' + 3) - 1) A_pre hA_pre
          (repP (fibB (k' + 3) + 1) (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP 2
            (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2))))))).cast_dst (by
              have hcat2 : encBlocks A_pre (repP (fibB (k' + 3) + 1)
                (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP 2
                  (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                    :: baseT (k' + 2)))))) =
                  encBlocks ((A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1]) ++ [2])
                    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                      :: baseT (k' + 2))) := by
                rw [encBlocks_append, encBlocks_append]; rfl
              rw [hcat2])
        have h9 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 4)
          + fibB (k' + 3) - 5)
            (.r3 :: encBlocks ((A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1])
              ++ [fibB (k' + 2) + 1])
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
          ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1)
            (2 * (A_pre.sum + fibB (k' + 3) - 1) + A_pre.sum)
            ((A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1]) ++ [2])
            (validMids_append_one 2 (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩))
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
              rw [bounceOut_append_single]
              have hp : 2 * (A_pre.sum + fibB (k' + 3) - 1) + A_pre.sum + (fibB (k' + 2) - 1) =
                  3 * A_pre.sum + fibB (k' + 4) + fibB (k' + 3) - 5 := by omega
              have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
              rw [hp, hl])
        have h10 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 4) + fibB (k' + 3) - 5)
          (fibB (k' + 2))
          (A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega,
            ⟨by omega, trivial⟩⟩)
          (.r1 2 :: .r3 :: baseT (k' + 2))
        have h11 := (m2_m3_hub_finish k' (3 * A_pre.sum + fibB (k' + 4) + fibB (k' + 3) - 5 + 1)
          (fibB (k' + 2) + 1)
          (A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega,
            ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
            have hp : 2 * (3 * A_pre.sum + fibB (k' + 4) + fibB (k' + 3) - 5 + 1) +
                (A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1]).sum + (fibB (k' + 2) + 1)
                  + fibB (k' + 2) + 1 =
                7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * fibB (k' + 3) - 6 := by
              simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
            have hcat2 : (A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1]) ++ [fibB (k' + 2) + 1] =
                A_pre ++ [fibB (k' + 3) + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1] := by simp
            rw [hp, hcat2])
        exact (h1.trans (h2'.trans (h3''.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
          (h9.trans (h10.trans h11)))))))))).mono (by omega)
      · -- a ≥ bk1 + 1
        have h4' := (subhub_r12_step1_cons (fibB (k' + 3) - 1) (fibB (k' + 3) + 1) [] trivial
          ((0, 1) :: repQ (a - fibB (k' + 3)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
            :: baseT (k' + 2)))).cast_dst (by
            have hq : a - fibB (k' + 3) = (a - fibB (k' + 3) - 1) + 1 := by omega
            (conv_lhs => rw [hq, repCons_pos (.r1 3) (by
              have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
        have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 3) - 1)
          ((2, 0) :: repQ cL (revL msL []))) (fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 3) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))).cast_dst (by
            have h1a : fibB (k' + 3) - 1 + 2 = fibB (k' + 3) + 1 := by omega
            change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 3) - 1)
              ((2, 0) :: repQ cL (revL msL [])),
              repP (fibB (k' + 3) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 3) + 2)
                (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))))
            simp only [encBlocks, ← h1a]; try rfl)
        have h6 := subhub_r12_step2_cons (fibB (k' + 3)) (fibB (k' + 3)) [] trivial
          ((0, 1) :: repQ (a - fibB (k' + 3) - 1) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
        by_cases heq3 : a = fibB (k' + 3) + 1
        · subst heq3
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h2' h3'' h4' h5 h6
          have h7 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (fibB (k' + 3))
            (.r3 :: encBlocks [fibB (k' + 3) + 1, 2]
              (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2))))).cast_dst (by
                change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                  repP (fibB (k' + 3) + 2) (.r3 :: encBlocks [fibB (k' + 3) + 1, 2]
                    (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 2)
                      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))
                (conv_lhs => rw [repCons_pos (.r1 3) (by
                  have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
          have h8 := (sARB_00_drain_r13 (fibB (k' + 3) + 2) (by omega) [fibB (k' + 3) + 1, 2]
            ⟨by omega, ⟨by omega, trivial⟩⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))).cast_dst (by
              (conv_lhs => simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h9 := (hub_drain_list (A_pre.sum + (fibB (k' + 3) + 1) - 1) A_pre hA_pre
            (repP (fibB (k' + 3) + 2) (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP 3
              (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2))))))).cast_dst (by
                have hcat2 : encBlocks A_pre (repP (fibB (k' + 3) + 2)
                  (.r3 :: repP (fibB (k' + 3) + 1) (.r3 :: repP 3
                    (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                      :: baseT (k' + 2)))))) =
                    encBlocks ((A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1]) ++ [3])
                      (repCons (.r1 3) (fibB (k' + 2) - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                        :: baseT (k' + 2))) := by
                  rw [encBlocks_append, encBlocks_append]; rfl
                rw [hcat2])
          have h10 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 4)
            + (fibB (k' + 3) + 1) - 5)
              (.r3 :: encBlocks ((A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1])
                ++ [fibB (k' + 2) + 1])
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
            ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 2)
              (2 * (A_pre.sum + (fibB (k' + 3) + 1) - 1) + A_pre.sum)
              ((A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1]) ++ [3])
              (validMids_append_one 3 (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩))
              (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst
                (by
                rw [bounceOut_append_single]
                have hp : 2 * (A_pre.sum + (fibB (k' + 3) + 1) - 1) + A_pre.sum
                  + (fibB (k' + 2) - 2) =
                    3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 5 := by omega
                have hl : 3 + (fibB (k' + 2) - 2) = fibB (k' + 2) + 1 := by omega
                rw [hp, hl])
          have h11 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 5)
            (fibB (k' + 2))
            (A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1])
              (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩)
            (.r1 2 :: .r3 :: baseT (k' + 2))
          have h12 := (m2_m3_hub_finish k' (3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 5
            + 1) (fibB (k' + 2) + 1)
            (A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1])
              (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
              have hp : 2 * (3 * A_pre.sum + fibB (k' + 4) + (fibB (k' + 3) + 1) - 5 + 1) +
                  (A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1]).sum + (fibB (k' + 2) + 1)
                    + fibB (k' + 2) + 1 =
                  7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2)
                    + 3 * (fibB (k' + 3) + 1) - 6 := by
                simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
              have hcat2 : (A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1])
                ++ [fibB (k' + 2) + 1] =
                  A_pre ++ [fibB (k' + 3) + 1 + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1] := by simp
              rw [hp, hcat2])
          exact (h1.trans (h2'.trans (h3''.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
            (h9.trans (h10.trans (h11.trans h12))))))))))).mono (by omega)
        · -- bk1 + 2 ≤ a ≤ bk2 - 2
          have h6' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (a - fibB (k' + 3) - 2)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (fibB (k' + 3)) (.r3 :: encBlocks [fibB (k' + 3) + 1, 2]
                (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                  :: baseT (k' + 2))))) :=
            h6.cast_dst (by
              have hq : a - fibB (k' + 3) - 1 = (a - fibB (k' + 3) - 2) + 1 := by omega
              (conv_lhs => rw [hq]); try rfl)
          have h7 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 3) - 2)
            ((2, 0) :: repQ cL (revL msL []))) (fibB (k' + 3)) (.r3 :: encBlocks [fibB (k' + 3) + 1,
              2]
              (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2))))).cast_dst (by
              have hq : a - fibB (k' + 3) - 2 = (a - fibB (k' + 3) - 2) + 0 := by omega
              have hr2 : fibB (k' + 2) - 1 = (a - fibB (k' + 3) - 2) + (fibB (k' + 4) - a - 1) := by
                omega
              (conv_lhs => rw [hq]; rw [hr2]); try rfl)
          have h8 := (BR.of_reachesIn (subhub_multi_bounce (a - fibB (k' + 3) - 2)
            (fibB (k' + 3) + 2) (by omega)
            [fibB (k' + 3) + 1, 2] ⟨by omega, trivial⟩ 0 (fibB (k' + 4) - a - 1)
              ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h8
          have h8' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP a (.r3 :: encBlocks [fibB (k' + 3) + 1, a - fibB (k' + 3)]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - a - 2)
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
            h8.cast_dst (by
              have h1a : fibB (k' + 3) + 2 + (a - fibB (k' + 3) - 2) = a := by omega
              have h2a : 2 + (a - fibB (k' + 3) - 2) = a - fibB (k' + 3) := by omega
              have hr2 : fibB (k' + 4) - a - 1 = (fibB (k' + 4) - a - 2) + 1 := by omega
              (conv_lhs => rw [h1a, h2a, hr2]); try rfl)
          have h9 := (sARB_01_20_step_to_00 a ha1 [fibB (k' + 3) + 1, a - fibB (k' + 3)]
            ⟨by omega, ⟨by omega, trivial⟩⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 4) - a - 2) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
              :: baseT (k' + 2)))).cast_dst (by
              (conv_lhs => simp only [bounceOut, addLast, encBlocks]); try rfl)
          by_cases hlt2 : a < fibB (k' + 4) - 2
          · have h9' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (a + 1) (.r3 :: encBlocks [fibB (k' + 3) + 1, a - fibB (k' + 3) + 1]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 4) - a - 3)
                    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
              h9.cast_dst (by
                have hr2 : fibB (k' + 4) - a - 2 = (fibB (k' + 4) - a - 3) + 1 := by omega
                (conv_lhs => rw [hr2]); try rfl)
            have h10 := (sARB_00_drain_r13 (a + 1) (by omega) [fibB (k' + 3) + 1,
              a - fibB (k' + 3) + 1]
              ⟨by omega, ⟨by omega, trivial⟩⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 4) - a - 3) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                :: baseT (k' + 2)))).cast_dst (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : a + 1 - 1 + 1 = a + 1 := by omega
                rw [h1a])
            have h11 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
              (repP (a + 1) (.r3 :: repP (fibB (k' + 3) + 1) (.r3
                :: repP (a - fibB (k' + 3) + 1 + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 4) - a - 3) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                  :: baseT (k' + 2))))))).cast_dst (by
                  have hcat2 : encBlocks A_pre (repP (a + 1) (.r3 :: repP (fibB (k' + 3) + 1)
                      (.r3 :: repP (a - fibB (k' + 3) + 1 + 1)
                        (.r3 :: repCons (.r1 3) (fibB (k' + 4) - a - 3)
                          (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))) =
                      encBlocks ((A_pre ++ [a + 1, fibB (k' + 3) + 1])
                        ++ [a - fibB (k' + 3) + 1 + 1])
                        (repCons (.r1 3) (fibB (k' + 4) - a - 3) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
                          :: baseT (k' + 2))) := by
                    rw [encBlocks_append, encBlocks_append]; rfl
                  rw [hcat2])
            have h12 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 4) + a - 5)
                (.r3 :: encBlocks ((A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [fibB (k' + 2) + 1])
                  (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))) :=
              ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 4) - a - 3)
                (2 * (A_pre.sum + a - 1) + A_pre.sum)
                ((A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [a - fibB (k' + 3) + 1 + 1])
                (validMids_append_one (a - fibB (k' + 3) + 1 + 1)
                  (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩))
                (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst
                  (by
                  rw [bounceOut_append_single]
                  have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 4) - a - 3) =
                      3 * A_pre.sum + fibB (k' + 4) + a - 5 := by omega
                  have hl : a - fibB (k' + 3) + 1 + 1 + (fibB (k' + 4) - a - 3) = fibB (k' + 2)
                    + 1 := by omega
                  rw [hp, hl])
            have h13 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 4) + a - 5) (fibB (k' + 2))
              (A_pre ++ [a + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega,
                ⟨by omega, trivial⟩⟩)
              (.r1 2 :: .r3 :: baseT (k' + 2))
            have h14 := (m2_m3_hub_finish k' (3 * A_pre.sum + fibB (k' + 4) + a - 5 + 1)
              (fibB (k' + 2) + 1)
              (A_pre ++ [a + 1, fibB (k' + 3) + 1]) (allPos_append hA_pre ⟨by omega,
                ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
                have hp : 2 * (3 * A_pre.sum + fibB (k' + 4) + a - 5 + 1) +
                    (A_pre ++ [a + 1, fibB (k' + 3) + 1]).sum + (fibB (k' + 2) + 1) + fibB (k' + 2)
                      + 1 =
                    7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2) + 3 * a - 6 := by
                  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                have hcat2 : (A_pre ++ [a + 1, fibB (k' + 3) + 1]) ++ [fibB (k' + 2) + 1] =
                    A_pre ++ [a + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1] := by simp
                rw [hp, hcat2])
            exact (h1.trans (h2'.trans (h3''.trans (h4'.trans (h5.trans
              (h6'.trans (h7.trans (h8'.trans
              (h9'.trans (h10.trans (h11.trans (h12.trans (h13.trans h14))))))))))))).mono (by
                omega)
          · have haeq : a = fibB (k' + 4) - 2 := by omega
            subst haeq
            have h9' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP ((fibB (k' + 4) - 2) + 1) (.r3 :: encBlocks [fibB (k' + 3) + 1]
                  (repP (fibB (k' + 2) + 1)
                  (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))) :=
              h9.cast_dst (by
                have h2a : fibB (k' + 4) - 2 - fibB (k' + 3) + 1 = fibB (k' + 2) + 1 := by omega
                have hr2 : fibB (k' + 4) - (fibB (k' + 4) - 2) - 2 = 0 := by omega
                (conv_lhs => rw [h2a, hr2]); try rfl)
            have h10 := subhub_r12_step1_cons (fibB (k' + 4) - 2) (fibB (k' + 2) + 1)
              [fibB (k' + 3) + 1]
              ⟨by omega, trivial⟩ ((0, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT (k' + 2))
            have h11 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 4) - 2)
              (.r3 :: encBlocks [fibB (k' + 3) + 1] (repP (fibB (k' + 2) + 2)
                (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
                  (conv_lhs => rw [hcat]); try rfl)
            have h12 := (hub_drain_list (A_pre.sum + (fibB (k' + 4) - 2) - 1) A_pre hA_pre
              (repP (fibB (k' + 4) - 2 + 1) (.r3 :: repP (fibB (k' + 3) + 1)
                (.r3 :: repP (fibB (k' + 2) + 2)
                (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k' + 2)))))).cast_dst (by
                  (conv_lhs => rw [encBlocks_snoc2]); try rfl)
            have h13 := (m2_m3_hub_finish k' (2 * (A_pre.sum + (fibB (k' + 4) - 2) - 1) + A_pre.sum)
              (fibB (k' + 2) + 1)
              (A_pre ++ [fibB (k' + 4) - 2 + 1, fibB (k' + 3) + 1])
              (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
                have hp : 2 * (2 * (A_pre.sum + (fibB (k' + 4) - 2) - 1) + A_pre.sum) +
                    (A_pre ++ [fibB (k' + 4) - 2 + 1, fibB (k' + 3) + 1]).sum + (fibB (k' + 2) + 1)
                      + fibB (k' + 2) + 1 =
                    7 * A_pre.sum + 3 * fibB (k' + 4) + fibB (k' + 2)
                      + 3 * (fibB (k' + 4) - 2) - 6 := by
                  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
                have hcat2 : (A_pre ++ [fibB (k' + 4) - 2 + 1, fibB (k' + 3) + 1])
                  ++ [fibB (k' + 2) + 1] =
                    A_pre ++ [fibB (k' + 4) - 2 + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1] := by
                      simp
                rw [hp, hcat2])
            exact (h1.trans (h2'.trans (h3''.trans (h4'.trans (h5.trans
              (h6'.trans (h7.trans (h8'.trans
              (h9'.trans (h10.trans (h11.trans (h12.trans h13)))))))))))).mono (by omega)

theorem bounce_M3Z_nil (k' a : ℕ) (_ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a [],
        repP 1 (repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))
      (.sARB, [], repP (2 * a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1)))
        (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 5)
          (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h1 := sARB_01_bounce_r13 0 (repQ a [])
    (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
  simp only [repCons] at h1
  have h2 := (sEL1_r1_4_sweep_chain_nil [] trivial a
    (.r1 2 :: .r3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      (conv_lhs => rw [repCons_pos (.r1 3) (by have := fibB_ge_three (k' + 2) (by omega); omega)]);
        try rfl)
  have h3 := era_hub_entry_16_p (a + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3)
    (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
  have h4 := BR.of_reachesIn (sARB_sweep_P (a + 2) []
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
  have h5 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ a [])
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
  have h6 := BR.of_reachesIn (sEL1_r1_4_sweep_Q a []
    (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))))
  have h7 := era_hub_exit_35_p a (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))))
  have h8 := (BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) (a + 1) [2] trivial
    (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast] at h8
  have h8' : BR 0 _ (.sEL1, [], .r1 2 :: repP (a + fibB (k' + 2))
      (.r3 :: encBlocks ([] ++ [fibB (k' + 2) + 1]) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))) :=
    h8.cast_dst (by
      have hp : a + 1 + (fibB (k' + 2) - 1) = a + fibB (k' + 2) := by omega
      have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      (conv_lhs => rw [hp, hl]); try rfl)
  have h9 := hub_r1_2_step1 (a + fibB (k' + 2)) (fibB (k' + 2)) [] trivial
    (.r1 2 :: .r3 :: baseT (k' + 2))
  have h10 := (m2_m3_hub_finish k' (a + fibB (k' + 2) + 1) (fibB (k' + 2) + 1) [] trivial (by
    omega)).cast_dst (by
    have hp : 2 * (a + fibB (k' + 2) + 1) + [].sum + (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 =
        2 * a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1)) := by simp; omega
    (conv_lhs => simp only [List.nil_append, encBlocks, hp]); try rfl)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans
    (h7.trans (h8'.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_M3Z_cons (k' a0 : ℕ) (A_rest : List ℕ) (hA : AllPos A_rest) (a : ℕ) (ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []),
        repP 1 (repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
          :: baseT (k' + 2))))
      (.sARB, [], repP (2 * a0 + A_rest.sum + a + 2 * (fibB (k' + 3)
        + fibB (k' + 2) - fibB (k' + 1)))
        (.r3 :: encBlocks (A_rest ++ [a, fibB (k' + 2) + 1])
          (repP (fibB (k' + 1) + 5) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h1 := sARB_01_bounce_r13 0 (repQ a (revL A_rest ((2, 0) :: repQ a0 [])))
    (repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))
  simp only [repCons] at h1
  have h2 := (sEL1_r1_4_sweep_chain_H A_rest hA a0 a
    (.r1 2 :: .r3 :: repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      have ha1 : a + 1 = (a - 1) + 2 := by omega
      (conv_lhs => rw [ha1, repCons_pos (.r1 3) (by
        have := fibB_ge_three (k' + 2) (by omega); omega)]); try rfl)
  have h3 := (hub_r1_2_step2_r13 a0 (a - 1) A_rest hA
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))).cast_dst (by
      have hcat2 : A_rest ++ [a - 1 + 1, 2] = (A_rest ++ [a]) ++ [2] := by
        have : a - 1 + 1 = a := by omega
        simp [this]
      rw [hcat2])
  have h4 : BR 0 _ (.sEL1, [], .r1 2 :: repP (a0 + fibB (k' + 2))
      (.r3 :: encBlocks ((A_rest ++ [a]) ++ [fibB (k' + 2) + 1]) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
        :: baseT (k' + 2)))) :=
    ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) (a0 + 1) ((A_rest ++ [a]) ++ [2])
      (validMids_append_one 2 (allPos_append hA ⟨ha, trivial⟩))
      (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)))).mono (Nat.zero_le _)).cast_dst (by
        rw [bounceOut_append_single]
        have hp : a0 + 1 + (fibB (k' + 2) - 1) = a0 + fibB (k' + 2) := by omega
        have hl : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
        rw [hp, hl])
  have h5 := hub_r1_2_step1 (a0 + fibB (k' + 2)) (fibB (k' + 2)) (A_rest ++ [a])
    (allPos_append hA ⟨ha, trivial⟩) (.r1 2 :: .r3 :: baseT (k' + 2))
  have h6 := (m2_m3_hub_finish k' (a0 + fibB (k' + 2) + 1) (fibB (k' + 2) + 1) (A_rest ++ [a])
    (allPos_append hA ⟨ha, trivial⟩) (by omega)).cast_dst (by
      have hp : 2 * (a0 + fibB (k' + 2) + 1) + (A_rest ++ [a]).sum + (fibB (k' + 2) + 1)
        + fibB (k' + 2) + 1 =
          2 * a0 + A_rest.sum + a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1)) := by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
      have hcat2 : (A_rest ++ [a]) ++ [fibB (k' + 2) + 1] = A_rest ++ [a, fibB (k' + 2) + 1] := by
        simp
      rw [hp, hcat2])
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH
