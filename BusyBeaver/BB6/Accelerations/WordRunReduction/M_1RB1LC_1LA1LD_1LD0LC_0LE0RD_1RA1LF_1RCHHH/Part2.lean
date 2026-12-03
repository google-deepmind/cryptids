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
# Shared Proof Module `Part2` for `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`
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

private theorem sEL1_01_nil_r1_4_p (n : ℕ) (R : BaseR) :
    BR 31 (.sEL1, [(0, 1)], .r1 4 :: repP n R) (.sEL1, [], .r1 2 :: repP (n + 1) R) :=
  BR.of_reachesIn (sEL1_01_nil_r1_4 (repP n R))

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

/-! ### Local Combinators -/

private theorem revL_split_head (H : ℕ) (A : List ℕ) :
    ∃ msL cL, revL A ((2, 0) :: repQ H []) = (2, 0) :: repQ cL (revL msL []) ∧
      msL ++ [cL] = H :: A := by
  rcases list_eq_nil_or_snoc A with rfl | ⟨A', aLast, rfl⟩
  · exact ⟨[], H, rfl, rfl⟩
  · refine ⟨H :: A', aLast, ?_, by simp⟩
    rw [revL_append]
    rfl

private theorem sARB_01_bounce_chain_r13 (ms : List ℕ) (m : ℕ) (L : BaseL) (R : BaseR) :
    BR 36 (.sARB, (0, 1) :: L, encBlocks ms (repP (m + 1) (.r1 3 :: R)))
      (.sEL1, L, .r1 4 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))) := by
  have h1 := sARB_sweep_encBlocks ms ((0, 1) :: L) (repP (m + 1) (.r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_sweep_P (m + 1) (revL ms ((0, 1) :: L)) (.r1 3 :: R))
  have h3 := BR.of_reachesIn (sARB_01_r13_entry (repQ m (revL ms ((0, 1) :: L))) R)
  have h4 := sEL1_10_flush_revL ms m ((0, 1) :: L) (.r1 2 :: .r3 :: R)
  have h5 := BR.of_reachesIn (sARB_01_r13_exit L (encStream ms (repCons (.r1 3) m
    (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

private theorem sEL1_01_to_Z_finish_nil (H p1 : ℕ) (R : BaseR) :
    BR 40 (.sEL1, (0, 1) :: (2, 0) :: repQ (H + 1) [], .r1 4 :: repP p1 (.r1 3 :: R))
      (.sARB, [], repP (H + 2 * p1 + 4) (.r3 :: .r1 2 :: .r3 :: R)) := by
  have h1 := sEL1_01_20_to_Z_turn_nil H p1 [] R
  have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q H [] (.r3 :: repCons (.r1 3) (p1 + 1)
    (.r1 2 :: .r3 :: R)))
  have h3 := era_hub_exit_35_p H (.r3 :: repCons (.r1 3) (p1 + 1) (.r1 2 :: .r3 :: R))
  have h4 := (BR.of_reachesIn (hub_multi_bounce (p1 + 1) (H + 1) [] trivial
    (.r1 2 :: .r3 :: R))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks] at h4
  have h5 := era_hub_entry_16_p (H + 1 + 2 * (p1 + 1)) (.r3 :: .r1 2 :: .r3 :: R)
  have h5' : BR 16 _ (.sARB, [], repP (H + 2 * p1 + 4) (.r3 :: .r1 2 :: .r3 :: R)) :=
    h5.cast_dst (by
      have hp : H + 1 + 2 * (p1 + 1) + 1 = H + 2 * p1 + 4 := by omega
      (conv_lhs => rw [hp]); try rfl)
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5')))).mono (by omega)

private theorem sEL1_01_to_Z_finish_cons (H aLast p1 : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre)
    (R : BaseR) :
    BR 40 (.sEL1, (0, 1) :: (2, 0) :: repQ (aLast + 1) (revL A_pre ((2, 0) :: repQ H [])),
        .r1 4 :: repP p1 (.r1 3 :: R))
      (.sARB, [], repP (H + p1 + 2) (.r3 :: encBlocks (A_pre ++ [aLast + p1 + 2])
        (.r1 2 :: .r3 :: R))) := by
  have h1 := sEL1_01_20_to_Z_turn_nil aLast p1 (revL A_pre ((2, 0) :: repQ H [])) R
  have h2 := (sEL1_r1_4_sweep_chain_H A_pre hA_pre H aLast (.r3 :: repCons (.r1 3) (p1 + 1)
    (.r1 2 :: .r3 :: R))).cast_dst (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
  have h3 : BR 0 _ (.sEL1, [], .r1 2 :: repP (H + (p1 + 1)) (.r3 :: encBlocks
    (A_pre ++ [aLast + 1 + (p1 + 1)]) (.r1 2 :: .r3 :: R))) :=
    ((BR.of_reachesIn (hub_multi_bounce (p1 + 1) H (A_pre ++ [aLast + 1])
      (validMids_append_one (aLast + 1) hA_pre) (.r1 2 :: .r3 :: R))).mono (Nat.zero_le _)).cast_dst
        (by
        rw [bounceOut_append_single])
  have h4 := (era_hub_entry_16_p (H + (p1 + 1)) (.r3 :: encBlocks (A_pre ++ [aLast + 1 + (p1 + 1)])
    (.r1 2 :: .r3 :: R))).cast_dst (by
    have hp : H + (p1 + 1) + 1 = H + p1 + 2 := by omega
    have hl : aLast + 1 + (p1 + 1) = aLast + p1 + 2 := by omega
    rw [hp, hl])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

private theorem sEL1_01_to_Z_cons_finish_nil (H m0 m : ℕ) (ms : List ℕ) (R : BaseR) :
    BR 40 (.sEL1, (0, 1) :: (2, 0) :: repQ (H + 1) [],
        .r1 4 :: repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
      (.sARB, [], repP (H + 2 * m0 + 6)
        (.r3 :: .r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R)))) := by
  have h1 := sEL1_01_20_to_Z_turn_cons H m0 m ms [] R
  have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q H []
    (.r3 :: repCons (.r1 3) (m0 + 2) (.r1 2 :: encStream ms (repCons (.r1 3) m
      (.r1 2 :: .r3 :: R)))))
  have h3 := era_hub_exit_35_p H (.r3 :: repCons (.r1 3) (m0 + 2)
    (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))
  have h4 := (BR.of_reachesIn (hub_multi_bounce (m0 + 2) (H + 1) [] trivial
    (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks] at h4
  have h5 := (era_hub_entry_16_p (H + 1 + 2 * (m0 + 2)) (.r3 :: .r1 2
    :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R)))).cast_dst (by
      have hp : H + 1 + 2 * (m0 + 2) + 1 = H + 2 * m0 + 6 := by omega
      rw [hp])
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

private theorem sEL1_01_to_Z_cons_finish_cons (H aLast m0 m : ℕ) (A_pre ms : List ℕ)
    (hA_pre : AllPos A_pre) (R : BaseR) :
    BR 40 (.sEL1, (0, 1) :: (2, 0) :: repQ (aLast + 1) (revL A_pre ((2, 0) :: repQ H [])),
        .r1 4 :: repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
      (.sARB, [], repP (H + m0 + 3)
        (.r3 :: encBlocks (A_pre ++ [aLast + m0 + 3])
          (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))) := by
  have h1 := sEL1_01_20_to_Z_turn_cons aLast m0 m ms (revL A_pre ((2, 0) :: repQ H [])) R
  have h2 := (sEL1_r1_4_sweep_chain_H A_pre hA_pre H aLast
    (.r3 :: repCons (.r1 3) (m0 + 2) (.r1 2 :: encStream ms (repCons (.r1 3) m
      (.r1 2 :: .r3 :: R))))).cast_dst (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
  have h3 : BR 0 _ (.sEL1, [], .r1 2 :: repP (H + (m0 + 2))
      (.r3 :: encBlocks (A_pre ++ [aLast + 1 + (m0 + 2)])
        (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))) :=
    ((BR.of_reachesIn (hub_multi_bounce (m0 + 2) H (A_pre ++ [aLast + 1])
      (validMids_append_one (aLast + 1) hA_pre)
      (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))).mono
        (Nat.zero_le _)).cast_dst (by
        rw [bounceOut_append_single])
  have h4 := (era_hub_entry_16_p (H + (m0 + 2)) (.r3 :: encBlocks (A_pre ++ [aLast + 1 + (m0 + 2)])
        (.r1 2 :: encStream ms (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))).cast_dst (by
      have hp : H + (m0 + 2) + 1 = H + m0 + 3 := by omega
      have hl : aLast + 1 + (m0 + 2) = aLast + m0 + 3 := by omega
      rw [hp, hl])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

/-! ### Tail Abbreviations -/

def tailM1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
    (.r1 2 :: .r3 :: baseT (k' + 1)))

def tailM1_m1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
    (.r1 2 :: .r3 :: baseT (k' + 1)))

def tailM1Z (k' : ℕ) : BaseR :=
  .r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))

def tailM2 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 4)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

def tailM2Z (k' : ℕ) : BaseR :=
  .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)

def tailM3 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 3) + 1)
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))

def tailM3Z (k' : ℕ) : BaseR :=
  .r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

/-! ### Family `S(1)` and `Z(1)` -/

theorem bounce_S1 (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx : 3 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: baseT 1))
      (.sARB, [], repP (A.sum + x - 1) (.r3 :: encBlocks A (repP (x - 2) (.r1 3 :: baseT 2)))) := by
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: baseT 1)).cast_dst (by
    have hq : repQ (x - 1) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) =
        repQ (fibB 1 + 1 + (x - 3)) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) :=
      congrArg (fun n => repQ n _) (by simp [fibB]; omega)
    (conv_lhs => rw [hq]); try rfl)
  have h2 := climbTk_pass 1 0 (x - 3) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))
  simp only [Nat.zero_add] at h2
  have h3 := (sARB_01_bounce_r13 (fibB 2 + 1) (repQ (x - 3) (revL A
    ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))) (baseTm1 1)).cast_dst (by
    rw [baseT_succ_cons 1])
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A hA (A.sum + (x - 1) - 1) (x - 3)
    (.r1 3 :: baseT 2)).cast_dst (by
    have hp : A.sum + (x - 1) - 1 + 1 = A.sum + x - 1 := by omega
    have hc : x - 3 + 1 = x - 2 := by omega
    rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_Z1_nil (a : ℕ) (ha : 2 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a [], repP 1 (.r3 :: baseT 1))
      (.sARB, [], repP a (.r1 3 :: baseT 2)) := by
  have hq : repQ a [] = repQ (fibB 1 + 1 + (a - 2)) [] :=
    congrArg (fun n => repQ n []) (by simp [fibB]; omega)
  rw [hq]
  have h1 := climbTk_pass 1 0 (a - 2) []
  simp only [Nat.zero_add] at h1
  have h2 := (sARB_01_bounce_r13 (fibB 2 + 1) (repQ (a - 2) []) (baseTm1 1)).cast_dst (by
    rw [baseT_succ_cons 1])
  have h3 := sEL1_r1_4_sweep_chain_nil [] trivial (a - 2) (.r1 3 :: baseT 2)
  have h4 := (era_hub_entry_16_p (a - 2 + 1) (.r1 3 :: baseT 2)).cast_dst (by
    have ha_eq : a - 2 + 1 + 1 = a := by omega
    rw [ha_eq])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_Z1_cons (a0 : ℕ) (A_rest : List ℕ) (hA : AllPos A_rest) (a : ℕ) (ha : 2 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1 (.r3 :: baseT 1))
      (.sARB, [], repP (a0 + 1) (.r3 :: encBlocks A_rest (repP (a - 1) (.r1 3 :: baseT 2)))) := by
  have hq : repQ a (revL (a0 :: A_rest) []) = repQ (fibB 1 + 1 + (a - 2))
    (revL (a0 :: A_rest) []) :=
    congrArg (fun n => repQ n _) (by simp [fibB]; omega)
  rw [hq]
  have h1 := climbTk_pass 1 0 (a - 2) (revL A_rest ((2, 0) :: repQ a0 []))
  simp only [Nat.zero_add] at h1
  have h2 := (sARB_01_bounce_r13 (fibB 2 + 1) (repQ (a - 2) (revL A_rest ((2, 0) :: repQ a0 [])))
    (baseTm1 1)).cast_dst (by
    rw [baseT_succ_cons 1])
  have h3 := (sEL1_r1_4_sweep_chain_to_arb_H A_rest hA a0 (a - 2) (.r1 3 :: baseT 2)).cast_dst (by
    have hc : a - 2 + 1 = a - 1 := by omega
    rw [hc])
  exact (h1.trans (h2.trans h3)).mono (by omega)

/-! ### Family `S(k' + 2)` -/

theorem bounce_S_gt (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx : fibB (k' + 2) + 2 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (A.sum + x - 1) (.r3 :: encBlocks A (repP (x - fibB (k' + 2) - 1)
        (.r1 3 :: baseT (k' + 3))))) := by
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: baseT (k' + 2))).cast_dst (by
    have hq : repQ (x - 1) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) =
        repQ (fibB (k' + 2) + 1 + (x - fibB (k' + 2) - 2)) (revL A
          ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])) :=
      congrArg (fun n => repQ n _) (by omega)
    (conv_lhs => rw [hq]); try rfl)
  have h2 := climbTk_pass (k' + 2) 0 (x - fibB (k' + 2) - 2) (revL A
    ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))
  simp only [Nat.zero_add] at h2
  have h3 := (sARB_01_bounce_r13 (fibB (k' + 3) + 1)
    (repQ (x - fibB (k' + 2) - 2) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) [])))
      (baseTm1 (k' + 2))).cast_dst (by
      rw [baseT_succ_cons (k' + 2)])
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A hA (A.sum + (x - 1) - 1) (x - fibB (k' + 2) - 2)
    (.r1 3 :: baseT (k' + 3))).cast_dst (by
      have hp : A.sum + (x - 1) - 1 + 1 = A.sum + x - 1 := by omega
      have hc : x - fibB (k' + 2) - 2 + 1 = x - fibB (k' + 2) - 1 := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

private theorem bounce_S_eq_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [fibB (k' + 2)]) (.r3 :: baseT (k' + 2)))
      (.sEL1, (0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) []),
        .r1 4 :: repP (fibB (k' + 3)) (.r1 3 :: baseT (k' + 1))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h1 := eatStream_nonempty A hA (fibB (k' + 2)) (by omega) (.r3 :: baseT (k' + 2))
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial 0 0
    (revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])) (.r1 2 :: .r3 :: baseT k'))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons, Nat.add_zero] at h2
  have h3 := (sARB_r3_r12_wrap (1 + 2 * fibB (k' + 2))
    ((0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])) (.r3 :: baseT k')).cast_dst
      (by
      have hq : 1 + 2 * fibB (k' + 2) = fibB k' + 1 + fibB (k' + 3) := by omega
      rw [hq])
  have h4 := climbTk_pass k' 0 (fibB (k' + 3)) ((0, 1) :: revL A ((2, 0)
    :: repQ (A.sum + fibB (k' + 2) - 1) []))
  simp only [Nat.zero_add] at h4
  have h5 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
    (repQ (fibB (k' + 3)) ((0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])))
      (baseTm1 k')).cast_dst (by
      rw [baseT_succ_cons k'])
  have h6 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3))
    ((0, 1) :: revL A ((2, 0) :: repQ (A.sum + fibB (k' + 2) - 1) [])) (.r1 3 :: baseT (k' + 1)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)

theorem bounce_S_eq_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: encStream [fibB (k' + 2)] (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (fibB (k' + 4) + fibB (k' + 3)) (.r3 :: .r1 2 :: .r3
        :: baseT (k' + 1))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  have h1 := bounce_S_eq_mid k' [] trivial
  simp only [List.nil_append, List.sum_nil, Nat.zero_add, revL] at h1
  have hq : fibB (k' + 2) - 1 = (fibB (k' + 2) - 2) + 1 := by omega
  rw [hq] at h1
  have h2 := (sEL1_01_to_Z_finish_nil (fibB (k' + 2) - 2) (fibB (k' + 3)) (baseT (k' + 1))).cast_dst
    (by
    have hp : fibB (k' + 2) - 2 + 2 * fibB (k' + 3) + 4 = fibB (k' + 4) + fibB (k' + 3) := by omega
    rw [hp])
  exact (h1.trans h2).mono (by omega)

theorem bounce_S_eq_cons (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (aLast : ℕ)
    (haLast : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre ++ [aLast]) ++ [fibB (k' + 2)])
      (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP ((A_pre ++ [aLast]).sum + fibB (k' + 4) - 1)
        (.r3 :: encBlocks (A_pre ++ [aLast + fibB (k' + 3) + 1]) (.r1 2 :: .r3
          :: baseT (k' + 1)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_S_eq_mid k' (A_pre ++ [aL' + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_finish_cons ((A_pre ++ [aL' + 1]).sum + fibB (k' + 2) - 1) aL'
      (fibB (k' + 3)) A_pre hA_pre (baseT (k' + 1))).cast_dst (by
        have hp : (A_pre ++ [aL' + 1]).sum + fibB (k' + 2) - 1 + fibB (k' + 3) + 2 =
            (A_pre ++ [aL' + 1]).sum + fibB (k' + 4) - 1 := by omega
        have hl : aL' + fibB (k' + 3) + 2 = aL' + 1 + fibB (k' + 3) + 1 := by omega
        rw [hp, hl])
    exact (h1.trans h2).mono (by omega)

theorem bounce_S_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx1 : 2 ≤ x)
    (hx2 : x ≤ fibB (k' + 2)) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (3 * A.sum + fibB (k' + 2) + x - 3)
        (.r3 :: encBlocks A (repP (x + fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: baseT (k' + 2))
  have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((x - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
      repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((x - 1) + (fibB (k' + 2) - x + 1))
        (.r1 2 :: .r3 :: baseT k')))) :=
    h1.cast_dst (by
      have hq : x - 1 = (x - 1) + 0 := by omega
      have hr : fibB (k' + 2) = (x - 1) + (fibB (k' + 2) - x + 1) := by omega
      (conv_lhs => rw [hrev, hq]; dsimp only [baseT]; rw [hr]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by omega) [] trivial 0
    (fibB (k' + 2) - x + 1)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repQ] at h2
  have h3 : BR 40 (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (1 + 2 * (x - 1)) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x)
        (.r1 2 :: .r3 :: baseT k'))))
      (.sARB, (0, 0) :: repQ cL (revL msL []),
      repP (2 * x + 1) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - x) (.r1 2 :: .r3 :: baseT k'))) :=
    (sARB_01_20_step_to_00 (1 + 2 * (x - 1)) (by omega) [] trivial (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 2) - x) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        simp only [bounceOut, encBlocks]
        have ha : 1 + 2 * (x - 1) + 2 * 1 = 2 * x + 1 := by omega
        rw [ha])
  have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP (1 + 2 * (x - 1)) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x)
        (.r1 2 :: .r3 :: baseT k')))) :=
    h2.cast_dst (by
      have hr : fibB (k' + 2) - x + 1 = (fibB (k' + 2) - x) + 1 := by omega
      (conv_lhs => rw [hr]); try rfl)
  by_cases hlt : x < fibB (k' + 2)
  · have h3' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * x + 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x - 1)
          (.r1 2 :: .r3 :: baseT k')))) :=
      h3.cast_dst (by
        have hr : fibB (k' + 2) - x = (fibB (k' + 2) - x - 1) + 1 := by omega
        (conv_lhs => rw [hr]); try rfl)
    have h4 := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 2) - x - 1) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        (conv_lhs => simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - x - 1) (.r1 2 :: .r3 :: baseT k')))
    have h6 := (finish_hub_climb k' (fibB (k' + 2) - x - 1) (2 * (A.sum + (x - 1) - 1) + A.sum)
      (2 * x + 2) A hA (by omega)).cast_dst (by
        have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 2) - x - 1) + 2 =
            3 * A.sum + fibB (k' + 2) + x - 3 := by omega
        have hc : 2 * x + 2 + (fibB (k' + 2) - x - 1) - fibB k' = x + fibB (k' + 1) + 3 := by omega
        rw [hp, hc])
    exact (h1'.trans (h2'.trans (h3'.trans (h4.trans (h5.trans h6))))).mono (by omega)
  · have hxeq : x = fibB (k' + 2) := by omega
    subst hxeq
    simp only [Nat.sub_self, repCons] at h1' h2' h3
    have h4 := (sARB_r3_r12_wrap (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
      (.r3 :: baseT k')).cast_dst (by
      have hq : 2 * fibB (k' + 2) + 1 = fibB k' + 1 + fibB (k' + 3) := by omega
      rw [hq])
    have h5 := climbTk_pass k' 0 (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))
    simp only [Nat.zero_add] at h5
    have h6 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
      (repQ (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))) (baseTm1 k')).cast_dst (by
        rw [baseT_succ_cons k'])
    have h7 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))
      (.r1 3 :: baseT (k' + 1)))
    have h8 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 3))
      (.r1 3 :: baseT (k' + 1)))).cast_dst (by
      (conv_lhs => rw [hcat]); try rfl)
    have h9 := hub_drain_list (A.sum + (fibB (k' + 2) - 1) - 1) A hA
      (repP (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1)))
    have h10 := (era_hub_entry_16_p (2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum)
      (.r3 :: encBlocks A (repP (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1))))).cast_dst (by
        have hp : 2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum + 1 =
            3 * A.sum + fibB (k' + 2) + fibB (k' + 2) - 3 := by omega
        have hc : fibB (k' + 3) + 1 = fibB (k' + 2) + fibB (k' + 1) + 3 := by omega
        rw [hp, hc])
    exact (h1'.trans (h2'.trans (h3.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_S_x1_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: .r1 2 :: .r3 :: baseT (k' + 2))
      (.sARB, [], repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 3)
        (.r1 3 :: baseT (k' + 1)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hr : baseT (k' + 2) = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r3 :: baseT k') := by
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := BR.of_reachesIn (x1_nil_entry (repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r3 :: baseT k')))
  have h2 := (finish_hub_climb k' (fibB (k' + 2) - 1) 0 2 [] trivial (by omega)).cast_dst (by
    have hp : 0 + (fibB (k' + 2) - 1) + 2 = fibB (k' + 2) + 1 := by omega
    have hc : 2 + (fibB (k' + 2) - 1) - fibB k' = fibB (k' + 1) + 3 := by omega
    (conv_lhs => simp only [encBlocks, hp, hc]); try rfl)
  exact (h1.trans h2).mono (by omega)

private theorem bounce_S_x1_climb_mid (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 2) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sEL1, (0, 1) :: repQ (a - fibB (k' + 2)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        .r1 4 :: repP (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 1) + 3)
          (.r1 3 :: baseT (k' + 1)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hr : baseT (k' + 2) = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r3 :: baseT k') := by
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      (conv_lhs => rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) (revL A_pre
    ((2, 0) :: repQ (A_pre.sum + a - 1) [])))
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r3 :: baseT k')))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 2) - 1) + (a - fibB (k' + 2)) := by omega
      have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by omega) [2] trivial
    (a - fibB (k' + 2)) 0 (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
    (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 2)) (revL A_pre
    ((2, 0) :: repQ (A_pre.sum + a - 1) [])),
      repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k'))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 2) - 1) = fibB (k' + 2) := by omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      rw [h1a, h2a])
  set L0 := (0, 1) :: repQ (a - fibB (k' + 2)) (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
  have h4 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2)) L0
    (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
  have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 2)) L0)
    (repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
  have h6 := (sARB_r3_r12_wrap (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 2)) L0)
    (.r3 :: baseT k')).cast_dst (by
    have hq : fibB (k' + 2) + 1 = fibB k' + 1 + (fibB (k' + 1) + 2) := by omega
    rw [hq])
  have h7 := climbTk_pass k' 0 (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)
  simp only [Nat.zero_add] at h7
  have h8 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
    (repQ (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)) (baseTm1 k')).cast_dst (by
      have hq : fibB (k' + 2) = (fibB (k' + 2) - 1) + 1 := by omega
      (conv_lhs => rw [baseT_succ_cons k', hq]); try rfl)
  have h9 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) - 1) (fibB (k' + 1) + 2) L0
    (.r1 3 :: baseT (k' + 1))
  have h10 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) - 1) L0
    (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans
    (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_S_x1_gt (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 2) + 1 ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (A_pre.sum + a) (.r3 :: encBlocks A_pre (repP (a - fibB (k' + 2))
        (tailM1 k')))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h1 := (bounce_S_x1_climb_mid k' A_pre hA_pre a (by omega)).cast_dst (by
    have hq : a - fibB (k' + 2) = (a - fibB (k' + 2) - 1) + 1 := by omega
    (conv_lhs => rw [hq]); try rfl)
  set L1 := repQ (a - fibB (k' + 2) - 1) (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
  have h2 := (era_subhub_reflect_47_p L1 (fibB (k' + 2) - 1) (.r3
    :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1)))).cast_dst (by
      have hp : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: L1, encBlocks [fibB (k' + 2) + 1]
        (repP ((fibB (k' + 1) + 2) + 1) (.r1 3 :: baseT (k' + 1))))
      simp only [encBlocks, ← hp]; try rfl)
  have h3 := (sARB_01_bounce_chain_r13 [fibB (k' + 2) + 1] (fibB (k' + 1) + 2) L1
    (baseT (k' + 1))).cast_dst (by
    rfl)
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A_pre hA_pre (A_pre.sum + a - 1)
    (a - fibB (k' + 2) - 1) (tailM1 k')).cast_dst (by
      have hp : A_pre.sum + a - 1 + 1 = A_pre.sum + a := by omega
      have hc : a - fibB (k' + 2) - 1 + 1 = a - fibB (k' + 2) := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_S_x1_eq_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: encStream [fibB (k' + 2)] (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (3 * fibB (k' + 2) + 2) (.r3 :: tailM1Z k')) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have h1 := bounce_S_x1_climb_mid k' [] trivial (fibB (k' + 2)) le_rfl
  simp only [Nat.sub_self, repQ, List.nil_append, List.sum_nil, Nat.zero_add, revL] at h1
  have hq : repQ (fibB (k' + 2) - 1) [] = repQ ((fibB (k' + 2) - 2) + 1) [] :=
    congrArg (fun n => repQ n []) (by omega)
  have h1' : BR 40 _ (.sEL1, (0, 1) :: (2, 0) :: repQ ((fibB (k' + 2) - 2) + 1) [],
      .r1 4 :: repP (fibB (k' + 2) - 1) (.r3 :: encBlocks [] (repP ((fibB (k' + 1) + 2) + 1)
        (.r1 3 :: baseT (k' + 1))))) :=
    h1.cast_dst (by (conv_lhs => rw [hq]); try rfl)
  have h2 := (sEL1_01_to_Z_cons_finish_nil (fibB (k' + 2) - 2) (fibB (k' + 2) - 1)
    (fibB (k' + 1) + 2) [] (baseT (k' + 1))).cast_dst (by
      have hp : fibB (k' + 2) - 2 + 2 * (fibB (k' + 2) - 1) + 6 = 3 * fibB (k' + 2) + 2 := by omega
      (conv_lhs => rw [hp]); try rfl)
  exact (h1'.trans h2).mono (by omega)

theorem bounce_S_x1_eq_cons (k' : ℕ) (A_pre' : List ℕ) (hA : AllPos A_pre') (aLast : ℕ)
    (haL : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre' ++ [aLast]) ++ [fibB (k' + 2)])
      (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP ((A_pre' ++ [aLast]).sum + 2 * fibB (k' + 2) + 1)
        (.r3 :: encBlocks (A_pre' ++ [aLast + fibB (k' + 2) + 1]) (tailM1Z k'))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_S_x1_climb_mid k' (A_pre' ++ [aL' + 1]) (allPos_append hA ⟨by omega, trivial⟩)
      (fibB (k' + 2)) le_rfl
    simp only [Nat.sub_self, repQ] at h1
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_cons_finish_cons ((A_pre' ++ [aL' + 1]).sum + fibB (k' + 2) - 1) aL'
      (fibB (k' + 2) - 1) (fibB (k' + 1) + 2) A_pre' [] hA (baseT (k' + 1))).cast_dst (by
        have hp : (A_pre' ++ [aL' + 1]).sum + fibB (k' + 2) - 1 + (fibB (k' + 2) - 1) + 3 =
            (A_pre' ++ [aL' + 1]).sum + 2 * fibB (k' + 2) + 1 := by omega
        have hl : aL' + (fibB (k' + 2) - 1) + 3 = aL' + 1 + fibB (k' + 2) + 1 := by omega
        (conv_lhs => rw [hp, hl]); try rfl)
    exact (h1.trans h2).mono (by omega)

theorem bounce_S_x1_lt (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 2) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: baseT (k' + 2)))
      (.sARB, [], repP (3 * A_pre.sum + fibB (k' + 2) + a - 2)
        (.r3 :: encBlocks (A_pre ++ [a + 1]) (repP (fibB (k' + 1) + 3)
          (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + a - 1) A_pre
  have hr : baseT (k' + 2) = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: .r3 :: baseT k') := by
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a ha1
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      have hq : a = (a - 1) + 1 := by omega
      (conv_lhs => rw [hrev, hq]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: .r3 :: baseT k')))).cast_dst (by
      have hq : a - 1 = (a - 1) + 0 := by omega
      have hr2 : fibB (k' + 2) - 1 = (a - 1) + (fibB (k' + 2) - a) := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (a - 1) 1 (by omega) [2] trivial 0
    (fibB (k' + 2) - a)
    ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repQ] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
      repP a (.r3 :: encBlocks [a + 1] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 1)
        (.r1 2 :: .r3 :: baseT k')))) :=
    h3.cast_dst (by
      have h1a : 1 + (a - 1) = a := by omega
      have h2a : 2 + (a - 1) = a + 1 := by omega
      have hr2 : fibB (k' + 2) - a = (fibB (k' + 2) - a - 1) + 1 := by omega
      (conv_lhs => rw [h1a, h2a, hr2]); try rfl)
  have h4 := (sARB_01_20_step_to_00 a ha1 [a + 1] ⟨by omega, trivial⟩ (repQ cL (revL msL []))
    (repCons (.r1 3) (fibB (k' + 2) - a - 1) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      simp only [bounceOut, addLast, encBlocks]
      have h2a : a + 1 + 1 = a + 2 := by omega
      rw [h2a])
  by_cases hlt : a < fibB (k' + 2) - 1
  · have h4' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (a + 1) (.r3 :: encBlocks [a + 2] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
          (.r1 2 :: .r3 :: baseT k')))) :=
      h4.cast_dst (by
        have hr2 : fibB (k' + 2) - a - 1 = (fibB (k' + 2) - a - 2) + 1 := by omega
        (conv_lhs => rw [hr2]); try rfl)
    have h5 := (sARB_00_drain_r13 (a + 1) (by omega) [a + 2] ⟨by omega, trivial⟩ msL cL
      (repCons (.r1 3) (fibB (k' + 2) - a - 2) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        simp only [coreOut, addLast, encBlocks, hcat]
        have h1a : a + 1 - 1 + 1 = a + 1 := by omega
        have h2a : a + 2 + 1 = a + 3 := by omega
        rw [h1a, h2a])
    have h6 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
      (repP (a + 1) (.r3 :: repP (a + 3) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
        (.r1 2 :: .r3 :: baseT k'))))).cast_dst (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
    have h7 := (finish_hub_climb k' (fibB (k' + 2) - a - 2) (2 * (A_pre.sum + a - 1) + A_pre.sum)
      (a + 3) (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 2) - a - 2) + 2 =
            3 * A_pre.sum + fibB (k' + 2) + a - 2 := by omega
        have hc : a + 3 + (fibB (k' + 2) - a - 2) - fibB k' = fibB (k' + 1) + 3 := by omega
        rw [hp, hc])
    exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans h7)))))).mono (by omega)
  · have haeq : a = fibB (k' + 2) - 1 := by omega
    subst haeq
    have h4' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k'))) :=
      h4.cast_dst (by
        have h1a : fibB (k' + 2) - 1 + 1 = fibB (k' + 2) := by omega
        have h2a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
        have h3a : fibB (k' + 2) - (fibB (k' + 2) - 1) - 1 = 0 := by omega
        (conv_lhs => rw [h1a, h2a, h3a]); try rfl)
    set L0 := (0, 0) :: repQ cL (revL msL [])
    have h5 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2)) L0
      (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
    have h6 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 2)) L0)
      (repP (fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')))
    have h7 := (sARB_r3_r12_wrap (fibB (k' + 2) + 1) ((2, 0) :: repQ (fibB (k' + 2)) L0)
      (.r3 :: baseT k')).cast_dst (by
      have hq : fibB (k' + 2) + 1 = fibB k' + 1 + (fibB (k' + 1) + 2) := by omega
      rw [hq])
    have h8 := climbTk_pass k' 0 (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)
    simp only [Nat.zero_add] at h8
    have h9 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1)
      (repQ (fibB (k' + 1) + 2) ((2, 0) :: repQ (fibB (k' + 2)) L0)) (baseTm1 k')).cast_dst (by
        have hq : fibB (k' + 2) = (fibB (k' + 2) - 1) + 1 := by omega
        (conv_lhs => rw [baseT_succ_cons k', hq]); try rfl)
    have h10 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) - 1) (fibB (k' + 1) + 2) L0
      (.r1 3 :: baseT (k' + 1))
    have h11 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) - 1) L0
      (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))
    have h12 := (sEL1_00_drain_to_hub msL cL
      (repP (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3
        :: baseT (k' + 1))))).cast_dst (by
        have h1a : fibB (k' + 2) - 1 + 1 = fibB (k' + 2) := by omega
        change _ = (Mode.sEL1, [], .r1 2 :: encDrainTail ((A_pre.sum + (fibB (k' + 2) - 1) - 1)
          :: A_pre)
          (repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1)))))
        (conv_lhs => rw [hcat, repP_one_repP, h1a]); try rfl)
    have h13 := (hub_drain_list (A_pre.sum + (fibB (k' + 2) - 1) - 1) A_pre hA_pre
      (repP (fibB (k' + 2)) (.r3 :: repP (fibB (k' + 1) + 3) (.r1 3 :: baseT (k' + 1))))).cast_dst
        (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
    have h14 := (era_hub_entry_16_p (2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum)
      (.r3 :: encBlocks (A_pre ++ [fibB (k' + 2)]) (repP (fibB (k' + 1) + 3)
        (.r1 3 :: baseT (k' + 1))))).cast_dst (by
        have hp : 2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum + 1 =
            3 * A_pre.sum + fibB (k' + 2) + (fibB (k' + 2) - 1) - 2 := by omega
        have hl : [fibB (k' + 2)] = [fibB (k' + 2) - 1 + 1] := congrArg (fun n => [n]) (by omega)
        (conv_lhs => rw [hp, hl]); try rfl)
    exact (h1.trans (h2.trans (h3'.trans (h4'.trans (h5.trans (h6.trans (h7.trans (h8.trans
      (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans h14))))))))))))).mono (by omega)

/-! ### Family `Z(k' + 2)` -/

theorem bounce_Z_gt_nil (k' a : ℕ) (ha : fibB (k' + 2) + 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a [], repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (a - fibB (k' + 2) + 1) (.r1 3 :: baseT (k' + 3))) := by
  have hq : repQ a [] = repQ (fibB (k' + 2) + 1 + (a - fibB (k' + 2) - 1)) [] :=
    congrArg (fun n => repQ n []) (by omega)
  rw [hq]
  have h1 := climbTk_pass (k' + 2) 0 (a - fibB (k' + 2) - 1) []
  simp only [Nat.zero_add] at h1
  have h2 := (sARB_01_bounce_r13 (fibB (k' + 3) + 1) (repQ (a - fibB (k' + 2) - 1) [])
    (baseTm1 (k' + 2))).cast_dst (by
    rw [baseT_succ_cons (k' + 2)])
  have h3 := sEL1_r1_4_sweep_chain_nil [] trivial (a - fibB (k' + 2) - 1) (.r1 3 :: baseT (k' + 3))
  have h4 := (era_hub_entry_16_p (a - fibB (k' + 2) - 1 + 1) (.r1 3 :: baseT (k' + 3))).cast_dst (by
    have ha_eq : a - fibB (k' + 2) - 1 + 1 + 1 = a - fibB (k' + 2) + 1 := by omega
    rw [ha_eq])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_Z_gt_cons (k' a0 : ℕ) (A_rest : List ℕ) (hA : AllPos A_rest) (a : ℕ)
    (ha : fibB (k' + 2) + 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (a0 + 1) (.r3 :: encBlocks A_rest (repP (a - fibB (k' + 2))
        (.r1 3 :: baseT (k' + 3))))) := by
  have hq : repQ a (revL (a0 :: A_rest) []) =
      repQ (fibB (k' + 2) + 1 + (a - fibB (k' + 2) - 1)) (revL (a0 :: A_rest) []) :=
    congrArg (fun n => repQ n _) (by omega)
  rw [hq]
  have h1 := climbTk_pass (k' + 2) 0 (a - fibB (k' + 2) - 1) (revL A_rest ((2, 0) :: repQ a0 []))
  simp only [Nat.zero_add] at h1
  have h2 := (sARB_01_bounce_r13 (fibB (k' + 3) + 1)
    (repQ (a - fibB (k' + 2) - 1) (revL A_rest ((2, 0) :: repQ a0 []))) (baseTm1 (k' + 2))).cast_dst
      (by
      rw [baseT_succ_cons (k' + 2)])
  have h3 := (sEL1_r1_4_sweep_chain_to_arb_H A_rest hA a0 (a - fibB (k' + 2) - 1)
    (.r1 3 :: baseT (k' + 3))).cast_dst (by
    have hc : a - fibB (k' + 2) - 1 + 1 = a - fibB (k' + 2) := by omega
    rw [hc])
  exact (h1.trans (h2.trans h3)).mono (by omega)

private theorem bounce_Z_eq_mid (k' : ℕ) (L : BaseL) :
    BR 40 (.sARB, (0, 1) :: repQ (fibB (k' + 2)) L, repP 1 (.r3 :: baseT (k' + 2)))
      (.sEL1, (0, 1) :: L, .r1 4 :: repP (fibB (k' + 3)) (.r1 3 :: baseT (k' + 1))) := by
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h1 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial 0 0 L
    (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons, Nat.add_zero] at h1
  have h2 := (sARB_r3_r12_wrap (1 + 2 * fibB (k' + 2)) ((0, 1) :: L) (.r3 :: baseT k')).cast_dst (by
    have hq : 1 + 2 * fibB (k' + 2) = fibB k' + 1 + fibB (k' + 3) := by omega
    rw [hq])
  have h3 := climbTk_pass k' 0 (fibB (k' + 3)) ((0, 1) :: L)
  simp only [Nat.zero_add] at h3
  have h4 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1) (repQ (fibB (k' + 3)) ((0, 1) :: L))
    (baseTm1 k')).cast_dst (by
    rw [baseT_succ_cons k'])
  have h5 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3)) ((0, 1) :: L)
    (.r1 3 :: baseT (k' + 1)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem bounce_Z_eq_nil (k' : ℕ) :
    BR 40 (.sARB, (0, 1) :: repQ (fibB (k' + 2)) [], repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (fibB (k' + 3) + 2) (.r1 3 :: baseT (k' + 1))) := by
  have h1 := bounce_Z_eq_mid k' []
  have h2 := sEL1_01_nil_r1_4_p (fibB (k' + 3)) (.r1 3 :: baseT (k' + 1))
  have h3 := (era_hub_entry_16_p (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1))).cast_dst (by
    rfl)
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem bounce_Z_eq_single (k' a0 : ℕ) (ha0 : 1 ≤ a0) :
    BR 40 (.sARB, (0, 1) :: repQ (fibB (k' + 2)) (revL [a0] []), repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (a0 + fibB (k' + 4) + fibB (k' + 1) + 3) (.r3 :: .r1 2 :: .r3
        :: baseT (k' + 1))) := by
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  rcases a0 with _ | a0'
  · omega
  · have h1 := bounce_Z_eq_mid k' ((2, 0) :: repQ (a0' + 1) [])
    have h2 := (sEL1_01_to_Z_finish_nil a0' (fibB (k' + 3)) (baseT (k' + 1))).cast_dst (by
      have hp : a0' + 2 * fibB (k' + 3) + 4 = a0' + 1 + fibB (k' + 4) + fibB (k' + 1) + 3 := by
        omega
      rw [hp])
    exact (h1.trans h2).mono (by omega)

theorem bounce_Z_eq_cons (k' a0 aLast : ℕ) (haL : 1 ≤ aLast) (A_mid : List ℕ) (hA : AllPos A_mid) :
    BR 40 (.sARB, (0, 1) :: repQ (fibB (k' + 2)) (revL (a0 :: (A_mid ++ [aLast])) []),
      repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (a0 + fibB (k' + 3) + 2)
        (.r3 :: encBlocks (A_mid ++ [aLast + fibB (k' + 3) + 1]) (.r1 2 :: .r3
          :: baseT (k' + 1)))) := by
  rcases aLast with _ | aL'
  · omega
  · have h1 := (bounce_Z_eq_mid k' (revL (A_mid ++ [aL' + 1]) ((2, 0) :: repQ a0 []))).cast_dst (by
      (conv_lhs => rw [revL_append]; simp only [revL]); try rfl)
    have h2 := (sEL1_01_to_Z_finish_cons a0 aL' (fibB (k' + 3)) A_mid hA (baseT (k' + 1))).cast_dst
      (by
      have hl : aL' + fibB (k' + 3) + 2 = aL' + 1 + fibB (k' + 3) + 1 := by omega
      rw [hl])
    exact (h1.trans h2).mono (by omega)

theorem bounce_Z_lt_nil (k' a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 2) - 1) :
    BR 40 (.sARB, (0, 1) :: repQ a [], repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (fibB (k' + 3) + 2) (.r1 3 :: baseT (k' + 1))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have h1 : BR 0 (.sARB, (0, 1) :: repQ a [], repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, (0, 1) :: [], repP (1 + 2 * a) (.r3 :: .r1 3 :: repCons (.r1 3)
        (fibB (k' + 2) - a - 1) (.r1 2 :: .r3 :: baseT k'))) := by
    have hr : fibB (k' + 2) = a + (fibB (k' + 2) - a) := by omega
    have hq : a = a + 0 := by omega
    have hsub := (BR.of_reachesIn (subhub_multi_bounce a 1 (by omega) [] trivial 0
      (fibB (k' + 2) - a) []
      (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
    simp only [bounceOut, encBlocks, repQ] at hsub
    have hsrc : (Mode.sARB, (0, 1) :: repQ a [], repP 1 (.r3 :: baseT (k' + 2))) =
        (Mode.sARB, (0, 1) :: repQ (a + 0) [], repP 1 (.r3 :: encBlocks []
          (repCons (.r1 3) (a + (fibB (k' + 2) - a)) (.r1 2 :: .r3 :: baseT k')))) := by
      (conv_lhs => rw [hq]; dsimp only [baseT]; rw [hr]); try rfl
    rw [hsrc]
    exact hsub.cast_dst (by
      have hr2 : fibB (k' + 2) - a = (fibB (k' + 2) - a - 1) + 1 := by omega
      (conv_lhs => rw [hr2]); try rfl)
  have h2 := (BR.of_reachesIn (universal_bounce_core [] trivial (1 + 2 * a) (by omega) [(0, 1)]
    (repCons (.r1 3) (fibB (k' + 2) - a - 1) (.r1 2 :: .r3 :: baseT k')))).mono (Nat.zero_le _)
  simp only [coreOut, encBlocks] at h2
  have h3 := sEL1_01_nil_r1_4_p (1 + 2 * a) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - a - 1)
    (.r1 2 :: .r3 :: baseT k'))
  have h4 := (BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - a - 1) (2 * a + 2) [] trivial
    (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
  simp only [bounceOut, encBlocks] at h4
  have h3' : BR 31 _ (.sEL1, [], .r1 2 :: repP (2 * a + 2) (.r3 :: repCons (.r1 3)
    (fibB (k' + 2) - a - 1) (.r1 2 :: .r3 :: baseT k'))) :=
    h3.cast_dst (by
      have hp : 1 + 2 * a + 1 = 2 * a + 2 := by omega
      (conv_lhs => rw [hp]); try rfl)
  have h5 := era_hub_entry_16_p (2 * a + 2 + 2 * (fibB (k' + 2) - a - 1))
    (.r3 :: .r1 2 :: .r3 :: baseT k')
  have h6 := (sARB_r3_r12_wrap (2 * a + 2 + 2 * (fibB (k' + 2) - a - 1) + 1) []
    (.r3 :: baseT k')).cast_dst (by
    have hq : 2 * a + 2 + 2 * (fibB (k' + 2) - a - 1) + 1 = fibB k' + 1 + fibB (k' + 3) := by omega
    rw [hq])
  have h7 := climbTk_pass k' 0 (fibB (k' + 3)) []
  simp only [Nat.zero_add] at h7
  have h8 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1) (repQ (fibB (k' + 3)) [])
    (baseTm1 k')).cast_dst (by
    rw [baseT_succ_cons k'])
  have h9 := sEL1_r1_4_sweep_chain_nil [] trivial (fibB (k' + 3)) (.r1 3 :: baseT (k' + 1))
  have h10 := era_hub_entry_16_p (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans
    (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)

theorem bounce_Z_lt_cons (k' a0 : ℕ) (A_rest : List ℕ) (hA : AllPos A_rest) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 2) - 1) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, [], repP (2 * a0 + A_rest.sum + fibB (k' + 2) - a)
        (.r3 :: encBlocks A_rest (repP (a + fibB (k' + 1) + 4) (.r1 3 :: baseT (k' + 1))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib2 : fibB (k' + 2) = fibB (k' + 1) + fibB k' + 2 := rfl
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head a0 A_rest
  have h1 : BR 0 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []), repP 1 (.r3 :: baseT (k' + 2)))
      (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP (1 + 2 * a) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 1)
          (.r1 2 :: .r3 :: baseT k')))) := by
    have hq : a = a + 0 := by omega
    have hr : fibB (k' + 2) = a + (fibB (k' + 2) - a) := by omega
    have hsub := (BR.of_reachesIn (subhub_multi_bounce a 1 (by omega) [] trivial 0
      (fibB (k' + 2) - a)
      ((2, 0) :: repQ cL (revL msL [])) (.r1 2 :: .r3 :: baseT k'))).mono (Nat.zero_le _)
    simp only [bounceOut, encBlocks, repQ] at hsub
    have hsrc : (Mode.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []),
      repP 1 (.r3 :: baseT (k' + 2))) =
        (Mode.sARB, (0, 1) :: repQ (a + 0) ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) (a + (fibB (k' + 2) - a))
            (.r1 2 :: .r3 :: baseT k')))) := by
      (conv_lhs => dsimp only [revL]; rw [hrev, hq]; dsimp only [baseT]; rw [hr]); try rfl
    rw [hsrc]
    exact hsub.cast_dst (by
      have hr2 : fibB (k' + 2) - a = (fibB (k' + 2) - a - 1) + 1 := by omega
      (conv_lhs => rw [hr2]); try rfl)
  have h2 := (sARB_01_20_step_to_00 (1 + 2 * a) (by omega) [] trivial (repQ cL (revL msL []))
    (repCons (.r1 3) (fibB (k' + 2) - a - 1) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
      simp only [bounceOut, encBlocks]
      have ha_eq : 1 + 2 * a + 2 * 1 = 2 * a + 3 := by omega
      rw [ha_eq])
  by_cases hlt : a < fibB (k' + 2) - 1
  · have h2' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * a + 3) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
          (.r1 2 :: .r3 :: baseT k')))) :=
      h2.cast_dst (by
        have hr2 : fibB (k' + 2) - a - 1 = (fibB (k' + 2) - a - 2) + 1 := by omega
        (conv_lhs => rw [hr2]); try rfl)
    have h3 := (sARB_00_drain_r13 (2 * a + 3) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 2) - a - 2) (.r1 2 :: .r3 :: baseT k'))).cast_dst (by
        (conv_lhs => simp only [coreOut, encBlocks, hcat]); try rfl)
    have h4 := hub_drain_list a0 A_rest hA
      (repP (2 * a + 4) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2) (.r1 2 :: .r3 :: baseT k')))
    have h5 := (finish_hub_climb k' (fibB (k' + 2) - a - 2) (2 * a0 + A_rest.sum)
      (2 * a + 4) A_rest hA (by omega)).cast_dst (by
      have hp : 2 * a0 + A_rest.sum + (fibB (k' + 2) - a - 2) + 2 = 2 * a0 + A_rest.sum
        + fibB (k' + 2) - a := by omega
      have hc : 2 * a + 4 + (fibB (k' + 2) - a - 2) - fibB k' = a + fibB (k' + 1) + 4 := by omega
      rw [hp, hc])
    exact (h1.trans (h2'.trans (h3.trans (h4.trans h5)))).mono (by omega)
  · have haeq : a = fibB (k' + 2) - 1 := by omega
    subst haeq
    have h2' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
        repP (2 * fibB (k' + 2) + 1) (.r3 :: .r1 2 :: .r3 :: baseT k')) :=
      h2.cast_dst (by
        have h1a : 2 * (fibB (k' + 2) - 1) + 3 = 2 * fibB (k' + 2) + 1 := by omega
        have h2a : fibB (k' + 2) - (fibB (k' + 2) - 1) - 1 = 0 := by omega
        (conv_lhs => rw [h1a, h2a]); try rfl)
    have h3 := (sARB_r3_r12_wrap (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
      (.r3 :: baseT k')).cast_dst (by
      have hq : 2 * fibB (k' + 2) + 1 = fibB k' + 1 + fibB (k' + 3) := by omega
      rw [hq])
    have h4 := climbTk_pass k' 0 (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))
    simp only [Nat.zero_add] at h4
    have h5 := (sARB_01_bounce_r13 (fibB (k' + 1) + 1) (repQ (fibB (k' + 3))
      ((0, 0) :: repQ cL (revL msL []))) (baseTm1 k')).cast_dst (by
      rw [baseT_succ_cons k'])
    have h6 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3)) ((0, 0) :: repQ cL (revL msL []))
      (.r1 3 :: baseT (k' + 1)))
    have h7 := (sEL1_00_drain_to_hub msL cL (repP (fibB (k' + 3))
      (.r1 3 :: baseT (k' + 1)))).cast_dst (by
      (conv_lhs => rw [hcat]); try rfl)
    have h8 := hub_drain_list a0 A_rest hA (repP (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1)))
    have h9 := (era_hub_entry_16_p (2 * a0 + A_rest.sum) (.r3 :: encBlocks A_rest
      (repP (fibB (k' + 3) + 1) (.r1 3 :: baseT (k' + 1))))).cast_dst (by
        have hp : 2 * a0 + A_rest.sum + 1 = 2 * a0 + A_rest.sum + fibB (k' + 2) -
          (fibB (k' + 2) - 1) := by omega
        have hc : fibB (k' + 3) + 1 = fibB (k' + 2) - 1 + fibB (k' + 1) + 4 := by omega
        rw [hp, hc])
    exact (h1.trans (h2'.trans (h3.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans h9)))))))).mono (by omega)

/-! ### Family `M1(k' + 2)` and `M1Z(k' + 2)` -/

private theorem bounce_M1_climb_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx : fibB (k' + 3) + 1 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM1_m1 k'))
      (.sEL1, (0, 1) :: repQ (x - fibB (k' + 3) - 1) (revL A ((2, 0)
        :: repQ (A.sum + (x - 1) - 1) [])),
        .r1 4 :: repP (fibB (k' + 2) + fibB (k' + 3)) (.r3 :: repP 2
          (.r1 3 :: baseT (k' + 2)))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  set H := A.sum + (x - 1) - 1
  set L_under := revL A ((2, 0) :: repQ H [])
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM1_m1 k')).cast_dst (by
    have hq : repQ (x - 1) L_under = repQ (fibB (k' + 2) + (x - 1 - fibB (k' + 2))) L_under :=
      congrArg (fun n => repQ n L_under) (by omega)
    (conv_lhs => rw [hq]; dsimp only [tailM1_m1]); try rfl)
  have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial
    (x - 1 - fibB (k' + 2)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
      (Nat.zero_le _)
  simp only [bounceOut, encBlocks, repCons] at h2
  have h3 := subhub_r12_step1_nil (1 + 2 * fibB (k' + 2))
    ((0, 1) :: repQ (x - 1 - fibB (k' + 2)) L_under)
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
  have h3' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (x - fibB (k' + 2) - 2) L_under,
      .r1 4 :: repP (2 * fibB (k' + 2) + 1) (.r1 2 :: .r3 :: .r1 3
        :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))) :=
    h3.cast_dst (by
      have hq : x - 1 - fibB (k' + 2) = (x - fibB (k' + 2) - 2) + 1 := by omega
      have ha : 1 + 2 * fibB (k' + 2) = 2 * fibB (k' + 2) + 1 := by omega
      (conv_lhs => rw [hq, ha]); try rfl)
  have h4 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 2) L_under) (2 * fibB (k' + 2) + 1)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
      :: baseT (k' + 1)))).cast_dst (by
      rfl)
  have h5 := (subhub_r12_step2_nil (2 * fibB (k' + 2) + 1)
    ((0, 1) :: repQ (x - fibB (k' + 2) - 2) L_under)
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hq : x - fibB (k' + 2) - 2 = (x - fibB (k' + 2) - 3) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 3) L_under) (2 * fibB (k' + 2) + 1)
    (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
      :: baseT (k' + 1))))).cast_dst (by
      have hq : x - fibB (k' + 2) - 3 = fibB (k' + 1) + (x - fibB (k' + 3) - 1) := by omega
      have hr : fibB (k' + 1) = fibB (k' + 1) + 0 := by omega
      change _ = (Mode.sARB, (0, 1) :: repQ (fibB (k' + 1) + (x - fibB (k' + 3) - 1)) L_under,
        repP (2 * fibB (k' + 2) + 3) (.r3 :: encBlocks [2] (repCons (.r1 3) (fibB (k' + 1) + 0)
          (.r1 2 :: .r3 :: baseT (k' + 1)))))
      conv_lhs => rw [hq]
      simp only [encBlocks, ← hr]; try rfl)
  have h7 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 1)) (2 * fibB (k' + 2) + 3) (by
    omega) [2] trivial
    (x - fibB (k' + 3) - 1) 0 L_under (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h7
  set L1 := (0, 1) :: repQ (x - fibB (k' + 3) - 1) L_under
  have h7' : BR 0 _ (.sARB, L1, repP (fibB (k' + 2) + fibB (k' + 3) + 1)
      (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))) :=
    h7.cast_dst (by
      have h1a : 2 * fibB (k' + 2) + 3 + fibB (k' + 1) = fibB (k' + 2) + fibB (k' + 3) + 1 := by
        omega
      have h2a : 2 + fibB (k' + 1) = fibB (k' + 1) + 2 := by omega
      rw [h1a, h2a])
  have h8 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2) + fibB (k' + 3) + 1) L1
    (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
  have h9 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L1)
    (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
  have h10 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2) ((2, 0) :: repQ
    (fibB (k' + 2) + fibB (k' + 3) + 1) L1)
    (.r3 :: baseT (k' + 1))).cast_dst (by
      have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
      rw [hq])
  have h11 := climbTk_pass (k' + 1) 0 1 ((2, 0) :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L1)
  simp only [Nat.zero_add] at h11
  have h12 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
    (repQ 1 ((2, 0) :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L1)) (baseTm1 (k' + 1))).cast_dst
      (by
      rw [baseT_succ_cons (k' + 1)])
  have h13 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) + fibB (k' + 3)) 1 L1
    (.r1 3 :: baseT (k' + 2))
  have h14 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) + fibB (k' + 3)) L1
    (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans (h7'.trans (h8.trans
    (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans h14))))))))))))).mono (by omega)

theorem bounce_M1_gt (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx : fibB (k' + 3) + 2 ≤ x) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP (A.sum + x - 1) (.r3 :: encBlocks A (repP (x - fibB (k' + 3) - 1)
        (tailM2 k')))) := by
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  have h1 := (bounce_M1_climb_mid k' A hA x (by omega)).cast_dst (by
    have hq : x - fibB (k' + 3) - 1 = (x - fibB (k' + 3) - 2) + 1 := by omega
    (conv_lhs => rw [hq]); try rfl)
  set L1 := repQ (x - fibB (k' + 3) - 2) (revL A ((2, 0) :: repQ (A.sum + (x - 1) - 1) []))
  have h2 := (era_subhub_reflect_47_p L1 (fibB (k' + 2) + fibB (k' + 3))
    (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))).cast_dst (by
      have hp : fibB (k' + 2) + fibB (k' + 3) + 2 = fibB (k' + 4) := by omega
      change _ = (Mode.sARB, (0, 1) :: L1, encBlocks [fibB (k' + 4)]
        (repP 2 (.r1 3 :: baseT (k' + 2))))
      simp only [encBlocks, ← hp]; try rfl)
  have h3 := (sARB_01_bounce_chain_r13 [fibB (k' + 4)] 1 L1 (baseT (k' + 2))).cast_dst (by rfl)
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A hA (A.sum + (x - 1) - 1) (x - fibB (k' + 3) - 2)
    (tailM2 k')).cast_dst (by
    have hp : A.sum + (x - 1) - 1 + 1 = A.sum + x - 1 := by omega
    have hc : x - fibB (k' + 3) - 2 + 1 = x - fibB (k' + 3) - 1 := by omega
    rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_M1_eq_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: encStream [fibB (k' + 3)] (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP (2 * fibB (k' + 4) + fibB (k' + 3)) (.r3 :: tailM2Z k')) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  have h1 := bounce_M1_climb_mid k' [] trivial (fibB (k' + 3) + 1) le_rfl
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_self, repQ, List.nil_append,
    List.sum_nil, Nat.zero_add, revL] at h1
  have h1' : BR 40 _ (.sEL1, (0, 1) :: (2, 0) :: repQ ((fibB (k' + 3) - 2) + 1) [],
      .r1 4 :: repP (fibB (k' + 2) + fibB (k' + 3)) (.r3 :: encBlocks []
        (repP 2 (.r1 3 :: baseT (k' + 2))))) :=
    h1.cast_dst (by
      have hq : fibB (k' + 3) - 1 = (fibB (k' + 3) - 2) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h2 := (sEL1_01_to_Z_cons_finish_nil (fibB (k' + 3) - 2) (fibB (k' + 2) + fibB (k' + 3))
    1 [] (baseT (k' + 2))).cast_dst (by
      have hp : fibB (k' + 3) - 2 + 2 * (fibB (k' + 2) + fibB (k' + 3)) + 6 =
          2 * fibB (k' + 4) + fibB (k' + 3) := by omega
      (conv_lhs => rw [hp]); try rfl)
  exact (h1'.trans h2).mono (by omega)

theorem bounce_M1_eq_cons (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (aLast : ℕ)
    (haL : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre ++ [aLast]) ++ [fibB (k' + 3)])
      (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP ((A_pre ++ [aLast]).sum + fibB (k' + 4) + fibB (k' + 3))
        (.r3 :: encBlocks (A_pre ++ [aLast + fibB (k' + 4)]) (tailM2Z k'))) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  have hfib4 : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_M1_climb_mid k' (A_pre ++ [aL' + 1]) (allPos_append hA_pre ⟨by omega,
      trivial⟩) (fibB (k' + 3) + 1) le_rfl
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h1
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_cons_finish_cons ((A_pre ++ [aL' + 1]).sum + fibB (k' + 3) - 1) aL'
      (fibB (k' + 2) + fibB (k' + 3)) 1 A_pre [] hA_pre (baseT (k' + 2))).cast_dst (by
        have hp : (A_pre ++ [aL' + 1]).sum + fibB (k' + 3) - 1 + (fibB (k' + 2) + fibB (k' + 3)) + 3
          =
            (A_pre ++ [aL' + 1]).sum + fibB (k' + 4) + fibB (k' + 3) := by omega
        have hl : aL' + (fibB (k' + 2) + fibB (k' + 3)) + 3 = aL' + 1 + fibB (k' + 4) := by omega
        (conv_lhs => rw [hp, hl]); try rfl)
    exact (h1.trans h2).mono (by omega)

theorem bounce_M1_mid (k' : ℕ) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx1 : 2 ≤ x) (hx2 : x ≤ fibB (k' + 3)) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tailM1_m1 k'))
      (.sARB, [], repP (3 * A.sum + fibB (k' + 3) + x - 3)
        (.r3 :: encBlocks (A ++ [x + fibB (k' + 2) + 1]) (repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A.sum + (x - 1) - 1) A
  have h1 := (eatStream_nonempty A hA (x - 1) (by omega) (.r3 :: tailM1_m1 k')).cast_dst (by
    rw [hrev])
  by_cases hlt_bk : x < fibB (k' + 2)
  · have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((x - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((x - 1) + (fibB (k' + 2) - x + 1))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h1.cast_dst (by
        have hq : x - 1 = (x - 1) + 0 := by omega
        have hr : fibB (k' + 2) = (x - 1) + (fibB (k' + 2) - x + 1) := by omega
        (conv_lhs => rw [hq]; dsimp only [tailM1_m1]; rw [hr]); try rfl)
    have h2 := (BR.of_reachesIn (subhub_multi_bounce (x - 1) 1 (by
      omega) [] trivial 0 (fibB (k' + 2) - x + 1)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
        (Nat.zero_le _)
    simp only [bounceOut, encBlocks, repQ] at h2
    have h2' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP (2 * x - 1) (.r3 :: encBlocks [] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - x)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h2.cast_dst (by
        have ha : 1 + 2 * (x - 1) = 2 * x - 1 := by omega
        have hr : fibB (k' + 2) - x + 1 = (fibB (k' + 2) - x) + 1 := by omega
        (conv_lhs => rw [ha, hr]); try rfl)
    have h3 := (sARB_01_20_step_to_00 (2 * x - 1) (by omega) [] trivial (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 2) - x) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        simp only [bounceOut, encBlocks]
        have ha : 2 * x - 1 + 2 * 1 = 2 * x + 1 := by omega
        have hr : fibB (k' + 2) - x = (fibB (k' + 2) - x - 1) + 1 := by omega
        (conv_lhs => rw [ha, hr]); try rfl)
    have h4 := (sARB_00_drain_r13 (2 * x + 1) (by omega) [] trivial msL cL
      (repCons (.r1 3) (fibB (k' + 2) - x - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        (conv_lhs => simp only [coreOut, encBlocks, hcat]); try rfl)
    have h5 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
      (repP (2 * x + 2) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - x - 1)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst
          (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
    have h6 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A.sum + fibB (k' + 2) + x - 5)
        (.r3 :: encBlocks (A ++ [(x + fibB (k' + 2)) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
            :: baseT (k' + 1))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - x - 1)
        (2 * (A.sum + (x - 1) - 1) + A.sum)
        (A ++ [2 * x + 2]) (validMids_append_one (2 * x + 2) hA)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 2) - x - 1) =
              3 * A.sum + fibB (k' + 2) + x - 5 := by omega
          have hl : 2 * x + 2 + (fibB (k' + 2) - x - 1) = x + fibB (k' + 2) + 1 := by omega
          (conv_lhs => rw [hp, hl]); try rfl)
    have h7 := hub_r1_2_step1 (3 * A.sum + fibB (k' + 2) + x - 5) (x + fibB (k' + 2)) A hA
      (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
    have h8 := (hub_r1_2_step2_r13 (3 * A.sum + fibB (k' + 2) + x - 5 + 1) (x + fibB (k' + 2)) A hA
      (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
        have hcat2 : A ++ [x + fibB (k' + 2) + 1, 2] = (A ++ [x + fibB (k' + 2) + 1]) ++ [2] := by
          simp
        (conv_lhs => rw [hcat2, encBlocks_append]); try rfl)
    have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (3 * A.sum + fibB (k' + 2) + x - 5 + 1
      + 1) 2
      (A ++ [x + fibB (k' + 2) + 1]) (allPos_append hA ⟨by omega, trivial⟩) (by omega)).cast_dst (by
        have hp : 3 * A.sum + fibB (k' + 2) + x - 5 + 1 + 1 + fibB (k' + 1) + 2 =
            3 * A.sum + fibB (k' + 3) + x - 3 := by omega
        have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
        rw [hp, hc])
    exact (h1'.trans (h2'.trans (h3.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans h9)))))))).mono (by omega)
  · by_cases heq_bk : x = fibB (k' + 2)
    · subst heq_bk
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 1) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) ((fibB (k' + 2) - 1) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h1.cast_dst (by
          have hq : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
          have hr : fibB (k' + 2) = (fibB (k' + 2) - 1) + 1 := by omega
          (conv_lhs => rw [hq]; dsimp only [tailM1_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by
        omega) [] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repQ, repCons] at h2
      have h3 := (sARB_01_20_step_to_00 (1 + 2 * (fibB (k' + 2) - 1)) (by
        omega) [] trivial (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1)))).cast_dst (by
          simp only [bounceOut, encBlocks]
          have ha : 1 + 2 * (fibB (k' + 2) - 1) + 2 * 1 = 2 * fibB (k' + 2) + 1 := by omega
          rw [ha])
      have h4 := subhub_r12_step1_nil (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
      have h5 := (sEL1_00_drain_to_hub msL cL
        (repP (2 * fibB (k' + 2) + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
          (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
          (conv_lhs => rw [hcat]); try rfl)
      have h6 := hub_drain_list (A.sum + (fibB (k' + 2) - 1) - 1) A hA
        (repP (2 * fibB (k' + 2) + 2) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
          (.r1 2 :: .r3 :: baseT (k' + 1))))
      have h7 := (hub_r1_2_step2_r13 (2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum)
        (2 * fibB (k' + 2)) A hA
        (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
          have hcat2 : A ++ [2 * fibB (k' + 2) + 1, 2] = (A ++ [2 * fibB (k' + 2) + 1]) ++ [2] := by
            simp
          (conv_lhs => rw [hcat2, encBlocks_append]); try rfl)
      have h8 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A.sum + (fibB (k' + 2) - 1) - 1)
        + A.sum + 1) 2
        (A ++ [2 * fibB (k' + 2) + 1]) (allPos_append hA ⟨by omega, trivial⟩) (by
          omega)).cast_dst (by
          have hp : 2 * (A.sum + (fibB (k' + 2) - 1) - 1) + A.sum + 1 + fibB (k' + 1) + 2 =
              3 * A.sum + fibB (k' + 3) + fibB (k' + 2) - 3 := by omega
          have hl : 2 * fibB (k' + 2) + 1 = fibB (k' + 2) + fibB (k' + 2) + 1 := by omega
          have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
          rw [hp, hl, hc])
      exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
        (by omega)
    · -- x ≥ bk + 1
      have h1' : BR 100 _ (.sARB, (0, 1) :: repQ (fibB (k' + 2) + (x - 1 - fibB (k' + 2)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [] (repCons (.r1 3) (fibB (k' + 2) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h1.cast_dst (by
          have hq : x - 1 = fibB (k' + 2) + (x - 1 - fibB (k' + 2)) := by omega
          have hr : fibB (k' + 2) = fibB (k' + 2) + 0 := by omega
          (conv_lhs => rw [hq]; dsimp only [tailM1_m1]; rw [hr]); try rfl)
      have h2 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2)) 1 (by omega) [] trivial
        (x - 1 - fibB (k' + 2)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1))))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons] at h2
      by_cases heq_bk1 : x = fibB (k' + 2) + 1
      · subst heq_bk1
        simp only [Nat.add_sub_cancel, Nat.sub_self, repQ] at h1' h2
        have h3 := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 2)) ((0, 1) :: (2, 0)
          :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
            have ha : 1 + 2 * fibB (k' + 2) = 2 * fibB (k' + 2) + 1 := by omega
            (conv_lhs => rw [ha]); try rfl)
        have h4 := sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 2) + 1)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 2) + 1) ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h6 := (sEL1_00_drain_to_hub msL cL
          (repP (2 * fibB (k' + 2) + 1) (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
            (conv_lhs => rw [hcat]); try rfl)
        have h7 := (hub_drain_list (A.sum + fibB (k' + 2) - 1) A hA
          (repP (2 * fibB (k' + 2) + 2) (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
              (conv_lhs => rw [encBlocks_snoc]); try rfl)
        have h8 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A.sum + fibB (k' + 2) - 1)
          + A.sum) 2
          (A ++ [2 * fibB (k' + 2) + 2]) (allPos_append hA ⟨by omega, trivial⟩) (by
            omega)).cast_dst (by
            have hp : 2 * (A.sum + fibB (k' + 2) - 1) + A.sum + fibB (k' + 1) + 2 =
                3 * A.sum + fibB (k' + 3) + (fibB (k' + 2) + 1) - 3 := by omega
            have hl : 2 * fibB (k' + 2) + 2 = (fibB (k' + 2) + 1) + fibB (k' + 2) + 1 := by omega
            have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
            rw [hp, hl, hc])
        exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
          (by omega)
      · -- x ≥ bk + 2
        have h3 := (subhub_r12_step1_nil (1 + 2 * fibB (k' + 2))
          ((0, 1) :: repQ (x - 1 - fibB (k' + 2)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
            have hq : x - 1 - fibB (k' + 2) = (x - fibB (k' + 2) - 2) + 1 := by omega
            have ha : 1 + 2 * fibB (k' + 2) = 2 * fibB (k' + 2) + 1 := by omega
            (conv_lhs => rw [hq, ha]); try rfl)
        have h4 := era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 2)
          ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 2) + 1)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h5 := subhub_r12_step2_nil (2 * fibB (k' + 2) + 1)
          ((0, 1) :: repQ (x - fibB (k' + 2) - 2) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        by_cases heq_bk2 : x = fibB (k' + 2) + 2
        · subst heq_bk2
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h3 h4 h5
          have h6 := sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (2 * fibB (k' + 2) + 1)
            (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))
          have h6' : BR 47 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
              repP (2 * fibB (k' + 2) + 3) (.r3 :: encBlocks [2] (.r1 3
                :: repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h6.cast_dst (by
              change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (2 * fibB (k' + 2) + 3) (.r3 :: repP 2 (.r3 :: .r1 3
                  :: repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))))
              (conv_lhs => rw [repCons_pos (.r1 3) (by
                have := fibB_pos (k' + 1) (by omega); omega)]); try rfl)
          have h7 := (sARB_00_drain_r13 (2 * fibB (k' + 2) + 3) (by
            omega) [2] ⟨by omega, trivial⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              (conv_lhs => simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h8 := (hub_drain_list (A.sum + (fibB (k' + 2) + 2 - 1) - 1) A hA
            (repP (2 * fibB (k' + 2) + 3) (.r3 :: repP 3 (.r3 :: repCons (.r1 3) (fibB (k' + 1) - 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
                (conv_lhs => rw [encBlocks_snoc]); try rfl)
          have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1) - 1)
            (2 * (A.sum + (fibB (k' + 2) + 2 - 1) - 1) + A.sum) 3
            (A ++ [2 * fibB (k' + 2) + 3]) (allPos_append hA ⟨by omega, trivial⟩) (by
              omega)).cast_dst (by
              have hp : 2 * (A.sum + (fibB (k' + 2) + 2 - 1) - 1) + A.sum + (fibB (k' + 1) - 1) + 2
                =
                  3 * A.sum + fibB (k' + 3) + (fibB (k' + 2) + 2) - 3 := by omega
              have hl : 2 * fibB (k' + 2) + 3 = (fibB (k' + 2) + 2) + fibB (k' + 2) + 1 := by omega
              have hc : 3 + (fibB (k' + 1) - 1) - fibB (k' + 1) = 2 := by omega
              rw [hp, hl, hc])
          exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5.trans
            (h6'.trans (h7.trans (h8.trans h9)))))))).mono (by omega)
        · -- bk + 3 ≤ x ≤ bk1
          have h5' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (x - fibB (k' + 2) - 3)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (2 * fibB (k' + 2) + 1) (.r3 :: repP 2
                (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h5.cast_dst (by
              have hq : x - fibB (k' + 2) - 2 = (x - fibB (k' + 2) - 3) + 1 := by omega
              (conv_lhs => rw [hq]); try rfl)
          have h6 := (era_subhub_reflect_47_p (repQ (x - fibB (k' + 2) - 3)
            ((2, 0) :: repQ cL (revL msL []))) (2 * fibB (k' + 2) + 1)
              (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
                (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
              have hq : x - fibB (k' + 2) - 3 = (x - fibB (k' + 2) - 3) + 0 := by omega
              have hr : fibB (k' + 1) = (x - fibB (k' + 2) - 3) + (fibB (k' + 3) - x + 1) := by
                omega
              change _ = (Mode.sARB, (0, 1) :: repQ ((x - fibB (k' + 2) - 3) + 0)
                ((2, 0) :: repQ cL (revL msL [])),
                repP (2 * fibB (k' + 2) + 3) (.r3 :: encBlocks [2]
                  (repCons (.r1 3) ((x - fibB (k' + 2) - 3) + (fibB (k' + 3) - x + 1))
                    (.r1 2 :: .r3 :: baseT (k' + 1)))))
              simp only [encBlocks, ← hq, ← hr]; try rfl)
          have h7 := (BR.of_reachesIn (subhub_multi_bounce (x - fibB (k' + 2) - 3)
            (2 * fibB (k' + 2) + 3) (by omega)
            [2] trivial 0 (fibB (k' + 3) - x + 1) ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h7
          have h7' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP (fibB (k' + 2) + x) (.r3 :: encBlocks [x - fibB (k' + 2) - 1]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - x) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h7.cast_dst (by
              have h1a : 2 * fibB (k' + 2) + 3 + (x - fibB (k' + 2) - 3) = fibB (k' + 2) + x := by
                omega
              have h2a : 2 + (x - fibB (k' + 2) - 3) = x - fibB (k' + 2) - 1 := by omega
              have hr : fibB (k' + 3) - x + 1 = (fibB (k' + 3) - x) + 1 := by omega
              (conv_lhs => rw [h1a, h2a, hr]); try rfl)
          have h8 := (sARB_01_20_step_to_00 (fibB (k' + 2) + x) (by omega) [x - fibB (k' + 2) - 1]
            ⟨by omega, trivial⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 3) - x) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              simp only [bounceOut, addLast, encBlocks]
              have h2a : x - fibB (k' + 2) - 1 + 1 = x - fibB (k' + 2) := by omega
              rw [h2a])
          by_cases hlt_bk1 : x < fibB (k' + 3)
          · have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 2) + x + 1) (.r3 :: encBlocks [x - fibB (k' + 2)]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - x - 1)
                    (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
              h8.cast_dst (by
                have hr : fibB (k' + 3) - x = (fibB (k' + 3) - x - 1) + 1 := by omega
                (conv_lhs => rw [hr]); try rfl)
            have h9 := (sARB_00_drain_r13 (fibB (k' + 2) + x + 1) (by omega) [x - fibB (k' + 2)]
              ⟨by omega, trivial⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 3) - x - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst
                (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : fibB (k' + 2) + x + 1 - 1 + 1 = x + fibB (k' + 2) + 1 := by omega
                rw [h1a])
            have h10 := (hub_drain_list (A.sum + (x - 1) - 1) A hA
              (repP (x + fibB (k' + 2) + 1) (.r3 :: repP (x - fibB (k' + 2) + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 3) - x - 1) (.r1 2 :: .r3
                  :: baseT (k' + 1)))))).cast_dst (by (conv_lhs => rw [encBlocks_snoc]); try rfl)
            have h11 := (finish_hub_climb (k' + 1) (fibB (k' + 3) - x - 1)
              (2 * (A.sum + (x - 1) - 1) + A.sum) (x - fibB (k' + 2) + 1)
              (A ++ [x + fibB (k' + 2) + 1]) (allPos_append hA ⟨by omega, trivial⟩) (by
                omega)).cast_dst (by
                have hp : 2 * (A.sum + (x - 1) - 1) + A.sum + (fibB (k' + 3) - x - 1) + 2 =
                    3 * A.sum + fibB (k' + 3) + x - 3 := by omega
                have hc : x - fibB (k' + 2) + 1 + (fibB (k' + 3) - x - 1) - fibB (k' + 1) = 2 := by
                  omega
                rw [hp, hc])
            exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans h11)))))))))).mono (by omega)
          · have hxeq : x = fibB (k' + 3) := by omega
            subst hxeq
            have h8' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 2) + fibB (k' + 3) + 1)
                  (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))) :=
              h8.cast_dst (by
                have h2a : fibB (k' + 3) - fibB (k' + 2) = fibB (k' + 1) + 2 := by omega
                (conv_lhs => rw [Nat.sub_self, h2a]); try rfl)
            set L0 := (0, 0) :: repQ cL (revL msL [])
            have h9 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 2) + fibB (k' + 3) + 1) L0
              (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
            have h10 := BR.of_reachesIn (base_sARB_r3_clean (repQ
              (fibB (k' + 2) + fibB (k' + 3) + 1) L0)
              (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))
            have h11 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2) ((2, 0)
              :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L0)
              (.r3 :: baseT (k' + 1))).cast_dst (by
                have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
                rw [hq])
            have h12 := climbTk_pass (k' + 1) 0 1 ((2, 0) :: repQ
              (fibB (k' + 2) + fibB (k' + 3) + 1) L0)
            simp only [Nat.zero_add] at h12
            have h13 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
              (repQ 1 ((2, 0) :: repQ (fibB (k' + 2) + fibB (k' + 3) + 1) L0))
                (baseTm1 (k' + 1))).cast_dst (by
                rw [baseT_succ_cons (k' + 1)])
            have h14 := sEL1_r1_4_sweep_revL_step [] trivial (fibB (k' + 2) + fibB (k' + 3)) 1 L0
              (.r1 3 :: baseT (k' + 2))
            have h15 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 2) + fibB (k' + 3)) L0
              (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))
            have h16 := (sEL1_00_drain_to_hub msL cL
              (repP (fibB (k' + 2) + fibB (k' + 3)) (.r3 :: repP 2
                (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                (conv_lhs => rw [hcat]); try rfl)
            have h17 := (hub_drain_list (A.sum + (fibB (k' + 3) - 1) - 1) A hA
              (repP (fibB (k' + 2) + fibB (k' + 3) + 1) (.r3 :: repP 2
                (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                  (conv_lhs => rw [encBlocks_snoc]); try rfl)
            have h18 := (era_hub_entry_16_p (2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum)
              (.r3 :: encBlocks (A ++ [fibB (k' + 2) + fibB (k' + 3) + 1])
                (repP 2 (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                have hp : 2 * (A.sum + (fibB (k' + 3) - 1) - 1) + A.sum + 1 =
                    3 * A.sum + fibB (k' + 3) + fibB (k' + 3) - 3 := by omega
                have hl : fibB (k' + 2) + fibB (k' + 3) + 1 = fibB (k' + 3) + fibB (k' + 2)
                  + 1 := by omega
                rw [hp, hl])
            exact (h1'.trans (h2.trans (h3.trans (h4.trans (h5'.trans
              (h6.trans (h7'.trans (h8'.trans
              (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans
                (h17.trans h18))))))))))))))))).mono (by omega)

theorem bounce_M1_x1_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: .r1 2 :: .r3 :: tailM1_m1 k')
      (.sARB, [], repP (fibB (k' + 3) + 1) (.r3 :: repP (fibB (k' + 2) + 1)
        (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  have hr : tailM1_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))) := by
    unfold tailM1_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := BR.of_reachesIn (x1_nil_entry (repCons (.r1 3) (fibB (k' + 2) - 1)
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))
  have h2 := (BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - 1) 0 [2] trivial
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, Nat.zero_add] at h2
  have h2' : BR 0 _ (.sEL1, [], .r1 2 :: repP (fibB (k' + 2) - 1)
      (.r3 :: encBlocks ([] ++ [fibB (k' + 2) + 1]) (.r1 2 :: .r1 3
        :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
    h2.cast_dst (by
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      (conv_lhs => rw [h2a]); try rfl)
  have h3 := hub_r1_2_step1 (fibB (k' + 2) - 1) (fibB (k' + 2)) [] trivial
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
  have h4 := (hub_r1_2_step2_r13 (fibB (k' + 2) - 1 + 1) (fibB (k' + 2)) [] trivial
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      rfl)
  have h5 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (fibB (k' + 2) - 1 + 1 + 1) 2
    [fibB (k' + 2) + 1] ⟨by omega, trivial⟩ (by omega)).cast_dst (by
      have hp : fibB (k' + 2) - 1 + 1 + 1 + fibB (k' + 1) + 2 = fibB (k' + 3) + 1 := by omega
      have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
      (conv_lhs => simp only [encBlocks, hp, hc]); try rfl)
  exact (h1.trans (h2'.trans (h3.trans (h4.trans h5)))).mono (by omega)

private theorem bounce_M1_x1_climb_mid (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 3) ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sEL1, (0, 1) :: repQ (a - fibB (k' + 3)) (revL A_pre ((2, 0)
        :: repQ (A_pre.sum + a - 1) [])),
        .r1 4 :: repP (fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 2) + 1)
          (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  set L_under := revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) [])
  have hr : tailM1_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))) := by
    unfold tailM1_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a (by omega)
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
      (conv_lhs => rw [repQ_pos (by omega)]); try rfl)
  have h2 := (BR.of_reachesIn (x1_entry (repQ (a - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
      (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
      have hq : a - 1 = (fibB (k' + 2) - 1) + (a - fibB (k' + 2)) := by omega
      have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
      (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by omega) [2] trivial
    (a - fibB (k' + 2)) 0 L_under
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
      (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h3
  have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 2)) L_under,
      repP ((fibB (k' + 2) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
        (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
          (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
    h3.cast_dst (by
      have h1a : 1 + (fibB (k' + 2) - 1) = (fibB (k' + 2) - 1) + 1 := by omega
      have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
      (conv_lhs => rw [h1a, h2a]); try rfl)
  have h4 := (subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 2)) L_under)
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hq : a - fibB (k' + 2) = (a - fibB (k' + 2) - 1) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 1) L_under) (fibB (k' + 2) - 1)
    (.r3 :: repP (fibB (k' + 2) + 2)
      (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
        :: baseT (k' + 1))))).cast_dst (by
        have h1a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
        change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 2) - 1) L_under,
          repP (fibB (k' + 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))))
        simp only [encBlocks, ← h1a]; try rfl)
  have h6 := (subhub_r12_step2_cons (fibB (k' + 2)) (fibB (k' + 2)) [] trivial
    ((0, 1) :: repQ (a - fibB (k' + 2) - 1) L_under)
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hq : a - fibB (k' + 2) - 1 = (a - fibB (k' + 2) - 2) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h7 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 2) L_under) (fibB (k' + 2))
    (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
      (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        have hq : a - fibB (k' + 2) - 2 = fibB (k' + 1) + (a - fibB (k' + 3)) := by omega
        have hr2 : fibB (k' + 1) = fibB (k' + 1) + 0 := by omega
        (conv_lhs => rw [hq]; rw [hr2]); try rfl)
  have h8 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 1)) (fibB (k' + 2) + 2) (by omega)
    [fibB (k' + 2) + 1, 2] ⟨by omega, trivial⟩ (a - fibB (k' + 3)) 0 L_under
    (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
  simp only [bounceOut, addLast, encBlocks, repCons] at h8
  set L1 := (0, 1) :: repQ (a - fibB (k' + 3)) L_under
  have h8' : BR 0 _ (.sARB, L1, repP (fibB (k' + 3))
      (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
        (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))) :=
    h8.cast_dst (by
      have h1a : fibB (k' + 2) + 2 + fibB (k' + 1) = fibB (k' + 3) := by omega
      have h2a : 2 + fibB (k' + 1) = fibB (k' + 1) + 2 := by omega
      rw [h1a, h2a])
  have h9 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 3)) L1
    (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
      (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))))
  have h10 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 3)) L1)
    (repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3
      :: baseT (k' + 1)))))
  have h11 := sARB_sweep_encBlocks [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L1)
    (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))
  have h12 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2)
    (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L1)) (.r3 :: baseT (k' + 1))).cast_dst
      (by
      have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
      rw [hq])
  have h13 := climbTk_pass (k' + 1) 0 1 (revL [fibB (k' + 2) + 1]
    ((2, 0) :: repQ (fibB (k' + 3)) L1))
  simp only [Nat.zero_add] at h13
  have h14 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
    (repQ 1 (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L1)))
      (baseTm1 (k' + 1))).cast_dst (by
      have hq : fibB (k' + 3) = (fibB (k' + 3) - 1) + 1 := by omega
      (conv_lhs => rw [baseT_succ_cons (k' + 1), hq]); try rfl)
  have h15 := sEL1_r1_4_sweep_revL_step [fibB (k' + 2) + 1] ⟨by omega, trivial⟩
    (fibB (k' + 3) - 1) 1 L1 (.r1 3 :: baseT (k' + 2))
  have h16 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3) - 1) L1
    (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))
  exact (h1.trans (h2.trans (h3'.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8'.trans
    (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans
      (h15.trans h16))))))))))))))).mono (by omega)

theorem bounce_M1_x1_gt (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha : fibB (k' + 3) + 1 ≤ a) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sARB, [], repP (A_pre.sum + a) (.r3 :: encBlocks A_pre (repP (a - fibB (k' + 3))
        (tailM3 k')))) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  have h1 := (bounce_M1_x1_climb_mid k' A_pre hA_pre a (by omega)).cast_dst (by
    have hq : a - fibB (k' + 3) = (a - fibB (k' + 3) - 1) + 1 := by omega
    (conv_lhs => rw [hq]); try rfl)
  set L1 := repQ (a - fibB (k' + 3) - 1) (revL A_pre ((2, 0) :: repQ (A_pre.sum + a - 1) []))
  have h2 := (era_subhub_reflect_47_p L1 (fibB (k' + 3) - 1) (.r3
    :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2))))).cast_dst (by
      have hp : fibB (k' + 3) - 1 + 2 = fibB (k' + 3) + 1 := by omega
      change _ = (Mode.sARB, (0, 1) :: L1, encBlocks [fibB (k' + 3) + 1,
        fibB (k' + 2) + 1] (repP 2 (.r1 3 :: baseT (k' + 2))))
      simp only [encBlocks, ← hp]; try rfl)
  have h3 := (sARB_01_bounce_chain_r13 [fibB (k' + 3) + 1, fibB (k' + 2) + 1] 1 L1
    (baseT (k' + 2))).cast_dst (by rfl)
  have h4 := (sEL1_r1_4_sweep_chain_to_arb_H A_pre hA_pre (A_pre.sum + a - 1)
    (a - fibB (k' + 3) - 1) (tailM3 k')).cast_dst (by
      have hp : A_pre.sum + a - 1 + 1 = A_pre.sum + a := by omega
      have hc : a - fibB (k' + 3) - 1 + 1 = a - fibB (k' + 3) := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem bounce_M1_x1_eq_nil (k' : ℕ) :
    BR 40 (.sARA, [], .r1 2 :: encStream [fibB (k' + 3)] (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sARB, [], repP (3 * fibB (k' + 3) + 2) (.r3 :: tailM3Z k')) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  have h1 := bounce_M1_x1_climb_mid k' [] trivial (fibB (k' + 3)) le_rfl
  simp only [Nat.sub_self, repQ, List.nil_append, List.sum_nil, Nat.zero_add, revL] at h1
  have h1' : BR 40 _ (.sEL1, (0, 1) :: (2, 0) :: repQ ((fibB (k' + 3) - 2) + 1) [],
      .r1 4 :: repP (fibB (k' + 3) - 1) (.r3 :: encBlocks [fibB (k' + 2) + 1]
        (repP 2 (.r1 3 :: baseT (k' + 2))))) :=
    h1.cast_dst (by
      have hq : fibB (k' + 3) - 1 = (fibB (k' + 3) - 2) + 1 := by omega
      (conv_lhs => rw [hq]); try rfl)
  have h2 := (sEL1_01_to_Z_cons_finish_nil (fibB (k' + 3) - 2) (fibB (k' + 3) - 1)
    1 [fibB (k' + 2) + 1] (baseT (k' + 2))).cast_dst (by
      have hp : fibB (k' + 3) - 2 + 2 * (fibB (k' + 3) - 1) + 6 = 3 * fibB (k' + 3) + 2 := by omega
      (conv_lhs => rw [hp]); try rfl)
  exact (h1'.trans h2).mono (by omega)

theorem bounce_M1_x1_eq_cons (k' : ℕ) (A_pre' : List ℕ) (hA : AllPos A_pre') (aLast : ℕ)
    (haL : 1 ≤ aLast) :
    BR 40 (.sARA, [], .r1 2 :: encStream ((A_pre' ++ [aLast]) ++ [fibB (k' + 3)])
      (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sARB, [], repP ((A_pre' ++ [aLast]).sum + 2 * fibB (k' + 3) + 1)
        (.r3 :: encBlocks (A_pre' ++ [aLast + fibB (k' + 3) + 1]) (tailM3Z k'))) := by
  have hge := fibB_ge_three (k' + 3) (by omega)
  rcases aLast with _ | aL'
  · omega
  · have h1 := bounce_M1_x1_climb_mid k' (A_pre' ++ [aL' + 1]) (allPos_append hA ⟨by omega,
      trivial⟩) (fibB (k' + 3)) le_rfl
    simp only [Nat.sub_self, repQ] at h1
    rw [revL_append] at h1
    simp only [revL] at h1
    have h2 := (sEL1_01_to_Z_cons_finish_cons ((A_pre' ++ [aL' + 1]).sum + fibB (k' + 3) - 1) aL'
      (fibB (k' + 3) - 1) 1 A_pre' [fibB (k' + 2) + 1] hA (baseT (k' + 2))).cast_dst (by
        have hp : (A_pre' ++ [aL' + 1]).sum + fibB (k' + 3) - 1 + (fibB (k' + 3) - 1) + 3 =
            (A_pre' ++ [aL' + 1]).sum + 2 * fibB (k' + 3) + 1 := by omega
        have hl : aL' + (fibB (k' + 3) - 1) + 3 = aL' + 1 + fibB (k' + 3) + 1 := by omega
        (conv_lhs => rw [hp, hl]); try rfl)
    exact (h1.trans h2).mono (by omega)

theorem bounce_M1_x1_lt (k' : ℕ) (A_pre : List ℕ) (hA_pre : AllPos A_pre) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ fibB (k' + 3) - 1) :
    BR 40 (.sARA, [], .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tailM1_m1 k'))
      (.sARB, [], repP (3 * A_pre.sum + fibB (k' + 3) + a - 2)
        (.r3 :: encBlocks (A_pre ++ [a + 1, fibB (k' + 2) + 1]) (repP 2
          (.r1 3 :: baseT (k' + 2))))) := by
  have hge := fibB_ge_three (k' + 2) (by omega)
  have hb1 : 1 ≤ fibB (k' + 1) := fibB_pos (k' + 1) (by omega)
  have hfib3 : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
  obtain ⟨msL, cL, hrev, hcat⟩ := revL_split_head (A_pre.sum + a - 1) A_pre
  have hr : tailM1_m1 k' = .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))) := by
    unfold tailM1_m1
    exact repCons_pos (.r1 3) (by omega) _
  rw [hr]
  have h1 := (eatStream_nonempty A_pre hA_pre a ha1
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 2) - 1)
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
      have hq : a = (a - 1) + 1 := by omega
      (conv_lhs => rw [hrev, hq]); try rfl)
  have h2 := BR.of_reachesIn (x1_entry (repQ (a - 1) ((2, 0) :: repQ cL (revL msL [])))
    (repCons (.r1 3) (fibB (k' + 2) - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
      (.r1 2 :: .r3 :: baseT (k' + 1)))))
  by_cases hlt_bk : a < fibB (k' + 2) - 1
  · have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((a - 1) + 0) ((2, 0) :: repQ cL (revL msL [])),
        repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((a - 1) + (fibB (k' + 2) - a))
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h2.cast_dst (by
        have hq : a - 1 = (a - 1) + 0 := by omega
        have hr2 : fibB (k' + 2) - 1 = (a - 1) + (fibB (k' + 2) - a) := by omega
        (conv_lhs => rw [hq]; rw [hr2]); try rfl)
    have h3 := (BR.of_reachesIn (subhub_multi_bounce (a - 1) 1 (by
      omega) [2] trivial 0 (fibB (k' + 2) - a)
      ((2, 0) :: repQ cL (revL msL []))
      (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
        (Nat.zero_le _)
    simp only [bounceOut, addLast, encBlocks, repQ] at h3
    have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
        repP a (.r3 :: encBlocks [a + 1] (.r1 3 :: repCons (.r1 3) (fibB (k' + 2) - a - 1)
          (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
      h3.cast_dst (by
        have h1a : 1 + (a - 1) = a := by omega
        have h2a : 2 + (a - 1) = a + 1 := by omega
        have hr2 : fibB (k' + 2) - a = (fibB (k' + 2) - a - 1) + 1 := by omega
        (conv_lhs => rw [h1a, h2a, hr2]); try rfl)
    have h4 := (sARB_01_20_step_to_00 a ha1 [a + 1] ⟨by omega, trivial⟩ (repQ cL (revL msL []))
      (repCons (.r1 3) (fibB (k' + 2) - a - 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        simp only [bounceOut, addLast, encBlocks]
        have h2a : a + 1 + 1 = a + 2 := by omega
        have hr2 : fibB (k' + 2) - a - 1 = (fibB (k' + 2) - a - 2) + 1 := by omega
        (conv_lhs => rw [h2a, hr2]); try rfl)
    have h5 := (sARB_00_drain_r13 (a + 1) (by omega) [a + 2] ⟨by omega, trivial⟩ msL cL
      (repCons (.r1 3) (fibB (k' + 2) - a - 2) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
        (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
        simp only [coreOut, addLast, encBlocks, hcat]
        have h1a : a + 1 - 1 + 1 = a + 1 := by omega
        have h2a : a + 2 + 1 = a + 3 := by omega
        rw [h1a, h2a])
    have h6 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
      (repP (a + 1) (.r3 :: repP (a + 3) (.r3 :: repCons (.r1 3) (fibB (k' + 2) - a - 2)
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))))).cast_dst
          (by
          change _ = (Mode.sEL1, [], .r1 2 :: repP (2 * (A_pre.sum + a - 1) + A_pre.sum)
            (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [a + 3]) (repCons (.r1 3)
              (fibB (k' + 2) - a - 2)
              (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))))
          (conv_lhs => rw [encBlocks_snoc_snoc]); try rfl)
    have h7 : BR 0 _ (.sEL1, [], .r1 2 :: repP (3 * A_pre.sum + fibB (k' + 2) + a - 4)
        (.r3 :: encBlocks ((A_pre ++ [a + 1]) ++ [fibB (k' + 2) + 1])
          (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
            :: baseT (k' + 1))))) :=
      ((BR.of_reachesIn (hub_multi_bounce (fibB (k' + 2) - a - 2)
        (2 * (A_pre.sum + a - 1) + A_pre.sum)
        ((A_pre ++ [a + 1]) ++ [a + 3]) (validMids_append_one (a + 3)
          (allPos_append hA_pre ⟨by omega, trivial⟩))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single]
          have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 2) - a - 2) =
              3 * A_pre.sum + fibB (k' + 2) + a - 4 := by omega
          have hl : a + 3 + (fibB (k' + 2) - a - 2) = fibB (k' + 2) + 1 := by omega
          (conv_lhs => rw [hp, hl]); try rfl)
    have h8 := hub_r1_2_step1 (3 * A_pre.sum + fibB (k' + 2) + a - 4) (fibB (k' + 2))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
      (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
    have h9 := (hub_r1_2_step2_r13 (3 * A_pre.sum + fibB (k' + 2) + a - 4 + 1) (fibB (k' + 2))
      (A_pre ++ [a + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
      (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
        have hcat2 : (A_pre ++ [a + 1]) ++ [fibB (k' + 2) + 1, 2]
          = (A_pre ++ [a + 1, fibB (k' + 2) + 1]) ++ [2] := by simp
        (conv_lhs => rw [hcat2, encBlocks_append]); try rfl)
    have h10 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (3 * A_pre.sum + fibB (k' + 2) + a - 4
      + 1 + 1) 2
      (A_pre ++ [a + 1, fibB (k' + 2) + 1]) (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩)
        (by omega)).cast_dst (by
        have hp : 3 * A_pre.sum + fibB (k' + 2) + a - 4 + 1 + 1 + fibB (k' + 1) + 2 =
            3 * A_pre.sum + fibB (k' + 3) + a - 2 := by omega
        have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
        rw [hp, hc])
    exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans (h6.trans
      (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
  · by_cases heq_bkm1 : a = fibB (k' + 2) - 1
    · subst heq_bkm1
      have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 2) + 0)
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((fibB (k' + 2) - 2) + 1)
            (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h2.cast_dst (by
          have hq : fibB (k' + 2) - 1 - 1 = (fibB (k' + 2) - 2) + 0 := by omega
          have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 2) + 1 := by omega
          (conv_lhs => rw [hq]; rw [hr2]); try rfl)
      have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 2) 1 (by
        omega) [2] trivial 0 1
        ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))).mono
          (Nat.zero_le _)
      simp only [bounceOut, addLast, encBlocks, repQ, repCons] at h3
      have h3' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
          repP (fibB (k' + 2) - 1) (.r3 :: encBlocks [fibB (k' + 2)]
            (.r1 3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
        h3.cast_dst (by
          have h1a : 1 + (fibB (k' + 2) - 2) = fibB (k' + 2) - 1 := by omega
          have h2a : 2 + (fibB (k' + 2) - 2) = fibB (k' + 2) := by omega
          (conv_lhs => rw [h1a, h2a]); try rfl)
      have h4 := (sARB_01_20_step_to_00 (fibB (k' + 2) - 1) (by omega) [fibB (k' + 2)] ⟨by omega,
        trivial⟩
        (repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1)))).cast_dst (by
          simp only [bounceOut, addLast, encBlocks]
          change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
            repP ((fibB (k' + 2) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
              (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
                (.r1 2 :: .r3 :: baseT (k' + 1))))))
          rfl)
      have h5 := subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
        ((0, 0) :: repQ cL (revL msL []))
        (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
      have h6 := (sEL1_00_drain_to_hub msL cL
        (repP (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
            (conv_lhs => rw [hcat]); try rfl)
      have h7 := (hub_drain_list (A_pre.sum + (fibB (k' + 2) - 1) - 1) A_pre hA_pre
        (repP (fibB (k' + 2) - 1 + 1) (.r3 :: repP (fibB (k' + 2) + 2)
          (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
            (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
              (conv_lhs => rw [encBlocks_snoc]); try rfl)
      have h8 := (hub_r1_2_step2_r13 (2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum)
        (fibB (k' + 2))
        (A_pre ++ [fibB (k' + 2) - 1 + 1]) (allPos_append hA_pre ⟨by omega, trivial⟩)
        (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
          have hcat2 : (A_pre ++ [fibB (k' + 2) - 1 + 1]) ++ [fibB (k' + 2) + 1, 2] =
              (A_pre ++ [fibB (k' + 2) - 1 + 1, fibB (k' + 2) + 1]) ++ [2] := by simp
          (conv_lhs => rw [hcat2, encBlocks_append]); try rfl)
      have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A_pre.sum
        + (fibB (k' + 2) - 1) - 1) + A_pre.sum + 1) 2
        (A_pre ++ [fibB (k' + 2) - 1 + 1, fibB (k' + 2) + 1]) (allPos_append hA_pre ⟨by omega,
          ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
          have hp : 2 * (A_pre.sum + (fibB (k' + 2) - 1) - 1) + A_pre.sum + 1 + fibB (k' + 1) + 2 =
              3 * A_pre.sum + fibB (k' + 3) + (fibB (k' + 2) - 1) - 2 := by omega
          have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
          rw [hp, hc])
      exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans (h6.trans
        (h7.trans (h8.trans h9)))))))).mono (by omega)
    · -- a ≥ bk
      have h2' : BR 197 _ (.sARB, (0, 1) :: repQ ((fibB (k' + 2) - 1) + (a - fibB (k' + 2)))
        ((2, 0) :: repQ cL (revL msL [])),
          repP 1 (.r3 :: encBlocks [2] (repCons (.r1 3) ((fibB (k' + 2) - 1) + 0)
            (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h2.cast_dst (by
          have hq : a - 1 = (fibB (k' + 2) - 1) + (a - fibB (k' + 2)) := by omega
          have hr2 : fibB (k' + 2) - 1 = (fibB (k' + 2) - 1) + 0 := by omega
          (conv_lhs => rw [hq]; rw [hr2]); try rfl)
      have h3 := (BR.of_reachesIn (subhub_multi_bounce (fibB (k' + 2) - 1) 1 (by omega) [2] trivial
        (a - fibB (k' + 2)) 0 ((2, 0) :: repQ cL (revL msL []))
        (.r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3
          :: baseT (k' + 1))))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, encBlocks, repCons] at h3
      have h3' : BR 0 _ (.sARB, (0, 1) :: repQ (a - fibB (k' + 2))
        ((2, 0) :: repQ cL (revL msL [])),
          repP ((fibB (k' + 2) - 1) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 1)
            (.r3 :: .r1 2 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1) + 1)
              (.r1 2 :: .r3 :: baseT (k' + 1)))))) :=
        h3.cast_dst (by
          have h1a : 1 + (fibB (k' + 2) - 1) = (fibB (k' + 2) - 1) + 1 := by omega
          have h2a : 2 + (fibB (k' + 2) - 1) = fibB (k' + 2) + 1 := by omega
          (conv_lhs => rw [h1a, h2a]); try rfl)
      by_cases heq_bk : a = fibB (k' + 2)
      · subst heq_bk
        simp only [Nat.sub_self, repQ] at h2' h3'
        have h4 := subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
          ((0, 1) :: (2, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h5 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (fibB (k' + 2) - 1)
          (.r3 :: repP (fibB (k' + 2) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
              have h1a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
              change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 2)
                  (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
                    (.r1 2 :: .r3 :: baseT (k' + 1))))))
              simp only [encBlocks, ← h1a]; try rfl)
        have h6 := subhub_r12_step2_cons (fibB (k' + 2)) (fibB (k' + 2)) [] trivial
          ((0, 0) :: repQ cL (revL msL []))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        have h7 := (sEL1_00_drain_to_hub msL cL
          (repP (fibB (k' + 2)) (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
            (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))))).cast_dst (by
              (conv_lhs => rw [hcat]); try rfl)
        have h8 := (hub_drain_list (A_pre.sum + fibB (k' + 2) - 1) A_pre hA_pre
          (repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2
            (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))))).cast_dst
              (by
              (conv_lhs => rw [encBlocks_snoc2]); try rfl)
        have h9 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (2 * (A_pre.sum + fibB (k' + 2) - 1)
          + A_pre.sum) 2
          (A_pre ++ [fibB (k' + 2) + 1, fibB (k' + 2) + 1]) (allPos_append hA_pre ⟨by omega,
            ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
            have hp : 2 * (A_pre.sum + fibB (k' + 2) - 1) + A_pre.sum + fibB (k' + 1) + 2 =
                3 * A_pre.sum + fibB (k' + 3) + fibB (k' + 2) - 2 := by omega
            have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
            rw [hp, hc])
        exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
          (h6.trans (h7.trans (h8.trans h9)))))))).mono (by omega)
      · -- a ≥ bk + 1
        have h4 := (subhub_r12_step1_cons (fibB (k' + 2) - 1) (fibB (k' + 2) + 1) [] trivial
          ((0, 1) :: repQ (a - fibB (k' + 2)) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
            have hq : a - fibB (k' + 2) = (a - fibB (k' + 2) - 1) + 1 := by omega
            (conv_lhs => rw [hq]); try rfl)
        have h5 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 1)
          ((2, 0) :: repQ cL (revL msL []))) (fibB (k' + 2) - 1) (.r3 :: repP (fibB (k' + 2) + 2)
            (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
              (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
              have h1a : fibB (k' + 2) - 1 + 2 = fibB (k' + 2) + 1 := by omega
              change _ = (Mode.sARB, (0, 1) :: repQ (a - fibB (k' + 2) - 1)
                ((2, 0) :: repQ cL (revL msL [])),
                repP (fibB (k' + 2) + 1) (.r3 :: encBlocks [] (repP (fibB (k' + 2) + 2)
                  (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
                    (.r1 2 :: .r3 :: baseT (k' + 1))))))
              simp only [encBlocks, ← h1a]; try rfl)
        have h6 := subhub_r12_step2_cons (fibB (k' + 2)) (fibB (k' + 2)) [] trivial
          ((0, 1) :: repQ (a - fibB (k' + 2) - 1) ((2, 0) :: repQ cL (revL msL [])))
          (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
        by_cases heq_bk1 : a = fibB (k' + 2) + 1
        · subst heq_bk1
          simp only [Nat.add_sub_cancel_left, Nat.sub_self, repQ] at h2' h3' h4 h5 h6
          have h7 := (sEL1_01_20_r1_4_p (repQ cL (revL msL [])) (fibB (k' + 2))
            (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
              (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
                change _ = (Mode.sARB, (0, 0) :: repQ cL (revL msL []),
                  repP (fibB (k' + 2) + 2) (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
                    (.r1 3 :: repCons (.r1 3) (fibB (k' + 1) - 1)
                      (.r1 2 :: .r3 :: baseT (k' + 1)))))
                (conv_lhs => rw [repCons_pos (.r1 3) (by
                  have := fibB_pos (k' + 1) (by omega); omega)]); try rfl)
          have h8 := (sARB_00_drain_r13 (fibB (k' + 2) + 2) (by omega) [fibB (k' + 2) + 1, 2]
            ⟨by omega, ⟨by omega, trivial⟩⟩ msL cL
            (repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              (conv_lhs => simp only [coreOut, addLast, encBlocks, hcat]); try rfl)
          have h9 := (hub_drain_list (A_pre.sum + (fibB (k' + 2) + 1) - 1) A_pre hA_pre
            (repP (fibB (k' + 2) + 2) (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 3
              (.r3 :: repCons (.r1 3) (fibB (k' + 1) - 1) (.r1 2 :: .r3
                :: baseT (k' + 1))))))).cast_dst (by
                (conv_lhs => rw [encBlocks_snoc2]); try rfl)
          have h10 := (finish_hub_climb (k' + 1) (fibB (k' + 1) - 1)
            (2 * (A_pre.sum + (fibB (k' + 2) + 1) - 1) + A_pre.sum) 3
            (A_pre ++ [fibB (k' + 2) + 2, fibB (k' + 2) + 1])
            (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
              have hp : 2 * (A_pre.sum + (fibB (k' + 2) + 1) - 1) + A_pre.sum + (fibB (k' + 1) - 1)
                + 2 =
                  3 * A_pre.sum + fibB (k' + 3) + (fibB (k' + 2) + 1) - 2 := by omega
              have hc : 3 + (fibB (k' + 1) - 1) - fibB (k' + 1) = 2 := by omega
              rw [hp, hc])
          exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
            (h6.trans (h7.trans (h8.trans (h9.trans h10))))))))).mono (by omega)
        · -- bk + 2 ≤ a ≤ bk1 - 1
          have h6' : BR 40 _ (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: repQ (a - fibB (k' + 2) - 2)
            ((2, 0) :: repQ cL (revL msL [])),
              .r1 4 :: repP (fibB (k' + 2)) (.r3 :: encBlocks [fibB (k' + 2) + 1, 2]
                (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h6.cast_dst (by
              have hq : a - fibB (k' + 2) - 1 = (a - fibB (k' + 2) - 2) + 1 := by omega
              (conv_lhs => rw [hq]); try rfl)
          have h7 := (era_subhub_reflect_47_p (repQ (a - fibB (k' + 2) - 2)
            ((2, 0) :: repQ cL (revL msL []))) (fibB (k' + 2)) (.r3 :: encBlocks [fibB (k' + 2) + 1,
              2]
              (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))).cast_dst (by
                have hq : a - fibB (k' + 2) - 2 = (a - fibB (k' + 2) - 2) + 0 := by omega
                have hr2 : fibB (k' + 1) = (a - fibB (k' + 2) - 2) + (fibB (k' + 3) - a) := by omega
                (conv_lhs => rw [hq]; rw [hr2]); try rfl)
          have h8 := (BR.of_reachesIn (subhub_multi_bounce (a - fibB (k' + 2) - 2)
            (fibB (k' + 2) + 2) (by omega)
            [fibB (k' + 2) + 1, 2] ⟨by omega, trivial⟩ 0 (fibB (k' + 3) - a)
              ((2, 0) :: repQ cL (revL msL []))
            (.r1 2 :: .r3 :: baseT (k' + 1)))).mono (Nat.zero_le _)
          simp only [bounceOut, addLast, encBlocks, repQ] at h8
          have h8' : BR 0 _ (.sARB, (0, 1) :: (2, 0) :: repQ cL (revL msL []),
              repP a (.r3 :: encBlocks [fibB (k' + 2) + 1, a - fibB (k' + 2)]
                (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - a - 1)
                  (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
            h8.cast_dst (by
              have h1a : fibB (k' + 2) + 2 + (a - fibB (k' + 2) - 2) = a := by omega
              have h2a : 2 + (a - fibB (k' + 2) - 2) = a - fibB (k' + 2) := by omega
              have hr2 : fibB (k' + 3) - a = (fibB (k' + 3) - a - 1) + 1 := by omega
              (conv_lhs => rw [h1a, h2a, hr2]); try rfl)
          have h9 := (sARB_01_20_step_to_00 a ha1 [fibB (k' + 2) + 1, a - fibB (k' + 2)]
            ⟨by omega, ⟨by omega, trivial⟩⟩ (repQ cL (revL msL []))
            (repCons (.r1 3) (fibB (k' + 3) - a - 1) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
              (conv_lhs => simp only [bounceOut, addLast, encBlocks]); try rfl)
          by_cases hlt_bk1m1 : a < fibB (k' + 3) - 1
          · have h9' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (a + 1) (.r3 :: encBlocks [fibB (k' + 2) + 1, a - fibB (k' + 2) + 1]
                  (.r1 3 :: repCons (.r1 3) (fibB (k' + 3) - a - 2)
                    (.r1 2 :: .r3 :: baseT (k' + 1))))) :=
              h9.cast_dst (by
                have hr2 : fibB (k' + 3) - a - 1 = (fibB (k' + 3) - a - 2) + 1 := by omega
                (conv_lhs => rw [hr2]); try rfl)
            have h10 := (sARB_00_drain_r13 (a + 1) (by omega) [fibB (k' + 2) + 1,
              a - fibB (k' + 2) + 1]
              ⟨by omega, ⟨by omega, trivial⟩⟩ msL cL
              (repCons (.r1 3) (fibB (k' + 3) - a - 2) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst
                (by
                simp only [coreOut, addLast, encBlocks, hcat]
                have h1a : a + 1 - 1 + 1 = a + 1 := by omega
                rw [h1a])
            have h11 := (hub_drain_list (A_pre.sum + a - 1) A_pre hA_pre
              (repP (a + 1) (.r3 :: repP (fibB (k' + 2) + 1) (.r3
                :: repP (a - fibB (k' + 2) + 1 + 1)
                (.r3 :: repCons (.r1 3) (fibB (k' + 3) - a - 2) (.r1 2 :: .r3
                  :: baseT (k' + 1))))))).cast_dst (by
                  (conv_lhs => rw [encBlocks_snoc2]); try rfl)
            have h12 := (finish_hub_climb (k' + 1) (fibB (k' + 3) - a - 2)
              (2 * (A_pre.sum + a - 1) + A_pre.sum) (a - fibB (k' + 2) + 1 + 1)
              (A_pre ++ [a + 1, fibB (k' + 2) + 1])
              (allPos_append hA_pre ⟨by omega, ⟨by omega, trivial⟩⟩) (by omega)).cast_dst (by
                have hp : 2 * (A_pre.sum + a - 1) + A_pre.sum + (fibB (k' + 3) - a - 2) + 2 =
                    3 * A_pre.sum + fibB (k' + 3) + a - 2 := by omega
                have hc : a - fibB (k' + 2) + 1 + 1 + (fibB (k' + 3) - a - 2) - fibB (k' + 1)
                  = 2 := by omega
                rw [hp, hc])
            exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
              (h6'.trans (h7.trans (h8'.trans
              (h9'.trans (h10.trans (h11.trans h12))))))))))).mono (by omega)
          · have haeq : a = fibB (k' + 3) - 1 := by omega
            subst haeq
            have h9' : BR 40 _ (.sARB, (0, 0) :: repQ cL (revL msL []),
                repP (fibB (k' + 3)) (.r3 :: repP (fibB (k' + 2) + 1)
                  (.r3 :: repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1))))) :=
              h9.cast_dst (by
                have h1a : fibB (k' + 3) - 1 + 1 = fibB (k' + 3) := by omega
                have h2a : fibB (k' + 3) - 1 - fibB (k' + 2) + 1 = fibB (k' + 1) + 2 := by omega
                have h3a : fibB (k' + 3) - (fibB (k' + 3) - 1) - 1 = 0 := by omega
                (conv_lhs => rw [h1a, h2a, h3a]); try rfl)
            set L0 := (0, 0) :: repQ cL (revL msL [])
            have h10 := BR.of_reachesIn (sARB_sweep_P (fibB (k' + 3)) L0
              (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
                (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))))
            have h11 := BR.of_reachesIn (base_sARB_r3_clean (repQ (fibB (k' + 3)) L0)
              (repP (fibB (k' + 2) + 1) (.r3 :: repP (fibB (k' + 1) + 2)
                (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))))
            have h12 := sARB_sweep_encBlocks [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L0)
              (repP (fibB (k' + 1) + 2) (.r3 :: .r1 2 :: .r3 :: baseT (k' + 1)))
            have h13 := (sARB_r3_r12_wrap (fibB (k' + 1) + 2)
              (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L0))
                (.r3 :: baseT (k' + 1))).cast_dst (by
                have hq : fibB (k' + 1) + 2 = fibB (k' + 1) + 1 + 1 := by omega
                rw [hq])
            have h14 := climbTk_pass (k' + 1) 0 1 (revL [fibB (k' + 2) + 1]
              ((2, 0) :: repQ (fibB (k' + 3)) L0))
            simp only [Nat.zero_add] at h14
            have h15 := (sARB_01_bounce_r13 (fibB (k' + 2) + 1)
              (repQ 1 (revL [fibB (k' + 2) + 1] ((2, 0) :: repQ (fibB (k' + 3)) L0)))
                (baseTm1 (k' + 1))).cast_dst (by
                have hq : fibB (k' + 3) = (fibB (k' + 3) - 1) + 1 := by omega
                (conv_lhs => rw [baseT_succ_cons (k' + 1), hq]); try rfl)
            have h16 := sEL1_r1_4_sweep_revL_step [fibB (k' + 2) + 1] ⟨by omega, trivial⟩
              (fibB (k' + 3) - 1) 1 L0 (.r1 3 :: baseT (k' + 2))
            have h17 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (fibB (k' + 3) - 1) L0
              (.r3 :: repP (fibB (k' + 2) + 1) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))
            have h18 := (sEL1_00_drain_to_hub msL cL
              (repP (fibB (k' + 3) - 1) (.r3 :: repP (fibB (k' + 2) + 1)
                (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))).cast_dst (by
                (conv_lhs => rw [hcat]); try rfl)
            have h19 := (hub_drain_list (A_pre.sum + (fibB (k' + 3) - 1) - 1) A_pre hA_pre
              (repP (fibB (k' + 3) - 1 + 1) (.r3 :: repP (fibB (k' + 2) + 1)
                (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))))).cast_dst (by
                (conv_lhs => rw [encBlocks_snoc2]); try rfl)
            have h20 := (era_hub_entry_16_p (2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum)
              (.r3 :: encBlocks (A_pre ++ [fibB (k' + 3) - 1 + 1, fibB (k' + 2) + 1])
                (repP 2 (.r1 3 :: baseT (k' + 2))))).cast_dst (by
                have hp : 2 * (A_pre.sum + (fibB (k' + 3) - 1) - 1) + A_pre.sum + 1 =
                    3 * A_pre.sum + fibB (k' + 3) + (fibB (k' + 3) - 1) - 2 := by omega
                rw [hp])
            exact (h1.trans (h2'.trans (h3'.trans (h4.trans (h5.trans
              (h6'.trans (h7.trans (h8'.trans
              (h9'.trans (h10.trans (h11.trans (h12.trans (h13.trans
                (h14.trans (h15.trans (h16.trans
                (h17.trans (h18.trans (h19.trans h20))))))))))))))))))).mono (by omega)

theorem bounce_M1Z_nil (k' a : ℕ) (_ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a [],
        repP 1 (repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))
      (.sARB, [], repP (a + fibB (k' + 1) + 3) (.r3 :: repP 2 (.r1 3 :: baseT (k' + 2)))) := by
  have h1 := sARB_01_bounce_r13 0 (repQ a [])
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
  simp only [repCons] at h1
  have h2 := sEL1_r1_4_sweep_chain_nil [] trivial a
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))
  have h3 := era_hub_entry_16_p (a + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1))
    (.r1 2 :: .r3 :: baseT (k' + 1)))
  have h4 := BR.of_reachesIn (sARB_sweep_P (a + 2) []
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))
  have h5 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ a [])
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1))))
  have h6 := BR.of_reachesIn (sEL1_r1_4_sweep_Q a []
    (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))))
  have h7 := era_hub_exit_35_p a (.r3 :: repP 2 (.r3 :: repCons (.r1 3) (fibB (k' + 1))
    (.r1 2 :: .r3 :: baseT (k' + 1))))
  have h8 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (a + 1) 2 [] trivial (by
    omega)).cast_dst (by
    have hp : a + 1 + fibB (k' + 1) + 2 = a + fibB (k' + 1) + 3 := by omega
    have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
    (conv_lhs => simp only [encBlocks, hp, hc]); try rfl)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono (by
    omega)

theorem bounce_M1Z_cons (k' a0 : ℕ) (A_rest : List ℕ) (hA : AllPos A_rest) (a : ℕ) (ha : 1 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL (a0 :: A_rest) []),
        repP 1 (repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))))
      (.sARB, [], repP (a0 + fibB (k' + 1) + 3)
        (.r3 :: encBlocks (A_rest ++ [a]) (repP 2 (.r1 3 :: baseT (k' + 2))))) := by
  have h1 := sARB_01_bounce_r13 0 (repQ a (revL A_rest ((2, 0) :: repQ a0 [])))
    (repCons (.r1 3) (fibB (k' + 1) + 1) (.r1 2 :: .r3 :: baseT (k' + 1)))
  simp only [repCons] at h1
  have h2 := (sEL1_r1_4_sweep_chain_H A_rest hA a0 a
    (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3
      :: baseT (k' + 1)))).cast_dst (by
      have ha_eq : a + 1 = (a - 1) + 2 := by omega
      rw [ha_eq])
  have h3 := (hub_r1_2_step2_r13 a0 (a - 1) A_rest hA
    (repCons (.r1 3) (fibB (k' + 1)) (.r1 2 :: .r3 :: baseT (k' + 1)))).cast_dst (by
      have hcat : A_rest ++ [a - 1 + 1, 2] = (A_rest ++ [a]) ++ [2] := by
        have : a - 1 + 1 = a := by omega
        simp [this]
      (conv_lhs => rw [hcat, encBlocks_append]); try rfl)
  have h4 := (finish_hub_climb (k' + 1) (fibB (k' + 1)) (a0 + 1) 2 (A_rest ++ [a])
    (allPos_append hA ⟨ha, trivial⟩) (by omega)).cast_dst (by
      have hp : a0 + 1 + fibB (k' + 1) + 2 = a0 + fibB (k' + 1) + 3 := by omega
      have hc : 2 + fibB (k' + 1) - fibB (k' + 1) = 2 := by omega
      rw [hp, hc])
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH
