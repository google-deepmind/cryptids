/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ReductionSupport.WeakCollatz13.Machine
public import Cryptids.ReductionSupport.WeakCollatz13.Spec

/-!
# Blank initialization, endpoint test and complete arithmetic step

All paths below are proved against `Machines.weakCollatz13` using this
repository's native configurations and finite-step semantics. The shared
unary-hole design is inspired by calr3's Collatz machines; the shifted value,
endpoint marker and blank initialization are specific to this thirteen-state
construction.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

open Role
open scoped ConjectureMachines.WeakCollatz13

/-- State A (the halving-back state) is just left of n consecutive ones. -/
def Stage (n : Nat) : Cfg 13 2 := cfgL back blank (ones n blank)

/-- Five native transitions create the first three-one stage from blank tape. -/
theorem blank_to_stage_three : Rch1 startBlank (Stage 3) := by
  exact ⟨4, rfl⟩

/-- State L reading zero is the native undefined transition: equality halts. -/
theorem fill_probe_zero (r : Nat) :
    HaltAt (cfgL fill ((0 : Fin 2) ::: blank) (ones r blank)) := by
  refine ⟨cfgL probe blank ((1 : Fin 2) ::: ones r blank), ?_, ?_⟩
  · rw [cfgL_cons]
    exact sL rfl
  · rfl

/-- With a strictly internal marker, K/L/A collects the entire block without
changing its length. This is the actual transition-level cleanup proof. -/
theorem fill_probe_positive (c r : Nat) (hc : 1 ≤ c) :
    Rch (cfgL fill ((0 : Fin 2) ::: ones c blank) (ones r blank)) (Stage (c + r + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  wc13L; wc13L
  wc13Ln n
  unfold Stage
  rw [← ones_succ, ← ones_succ, ones_add,
    show n + (r + 1 + 1) = n + 1 + r + 1 by omega]
  wc13Done

/-- Literal odd-overflow paths, before the final marker test. Here c is the
remaining marker position, so c=0 is the potential equality case. -/
theorem ol_over_to_fill (c e s : Nat) (hs : s ≤ 1) :
    Rch (OL (c + 1) e s)
      (cfgL fill ((0 : Fin 2) ::: ones c blank) (ones (e + s + 2) blank)) := by
  unfold OL
  wc13R
  wc13Rn e
  wc13R
  rcases s with _ | s
  · refine blankR ?_
    wc13L
    wc13Ln (e + 1)
    rw [← ones_succ']
    wc13Done
  · obtain rfl : s = 0 := by omega
    wc13R
    refine blankR ?_
    wc13L
    wc13Ln (e + 2)
    rw [← ones_succ']
    wc13Done

theorem ol_over_zero (e s : Nat) (hs : s ≤ 1) : HaltAt (OL 1 e s) :=
  HaltAt.back (ol_over_to_fill 0 e s hs) (fill_probe_zero (e + s + 2))

theorem ol_over_positive (c e s : Nat) (hc : 1 ≤ c) (hs : s ≤ 1) :
    Rch (OL (c + 1) e s) (Stage (c + e + s + 3)) := by
  refine Rch.tr (ol_over_to_fill c e s hs) ?_
  have h := fill_probe_positive c (e + s + 2) hc
  rw [show c + (e + s + 2) + 1 = c + e + s + 3 by omega] at h
  exact h

/-- Below the endpoint, the odd loop returns directly; no final right scan. -/
theorem ol_end (e s : Nat) : Rch (OL 0 e s) (CF e s) := by
  unfold OL CF
  rw [ones_zero, cfgL_blank]
  wc13R
  rw [cons_blank]
  wc13Done

/-- The new-round preparation reuses the ordinary halving states. -/
theorem stage_start (n : Nat) (hn : 1 ≤ n) :
    Rch (Stage n) (HL 1 (n - 1) 0) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  unfold Stage
  rw [cfgL_blank]
  wc13R; wc13R
  unfold HL
  rw [show l + 1 - 1 = l by omega, ones_zero, cons_blank]
  wc13Done

/-- Even stages compute the shifted first half M/2-1. -/
theorem stage_even (M : Nat) (hM : 6 ≤ M) (heven : M % 2 = 0) :
    Rch (Stage (M - 3)) (RS M) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 4 := ⟨M / 2 - 2, by omega⟩
  refine Rch.tr (stage_start _ (by omega)) ?_
  rw [show 2 * k + 4 - 3 - 1 = 0 + 2 * k by omega]
  refine Rch.tr (hl_loop k 1 0 0) ?_
  rw [Nat.zero_add]
  refine Rch.tr (hl_even (1 + k) k (by omega)) ?_
  unfold RS ES CS
  rw [show 1 + k - 1 = k by omega,
    show (2 * k + 4) / 2 - 1 - 1 = k by omega,
    show 2 * k + 4 - 1 - ((2 * k + 4) / 2 - 1) = k + 2 by omega]
  wc13Done

/-- Odd helper stages overflow safely and increase the stage bound by three. -/
theorem stage_odd (M : Nat) (hM : 7 ≤ M) (hodd : M % 2 = 1) :
    Rch (Stage (M - 3)) (Stage M) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 5 := ⟨M / 2 - 2, by omega⟩
  have hprep : Rch (Stage (2 * k + 5 - 3)) (OL (k + 2) 2 (k - 1)) := by
    refine Rch.tr (stage_start _ (by omega)) ?_
    rw [show 2 * k + 5 - 3 - 1 = 1 + 2 * k by omega]
    refine Rch.tr (hl_loop k 1 1 0) ?_
    rw [Nat.zero_add]
    have h := hl_odd (1 + k) k (by omega)
    rw [show 1 + k + 1 = k + 2 by omega] at h
    exact h
  obtain ⟨i, s, hks, hs⟩ : ∃ i s, k - 1 = s + 2 * i ∧ s ≤ 1 :=
    ⟨(k - 1) / 2, (k - 1) % 2, by omega, by omega⟩
  obtain ⟨c, hc, hcpos⟩ : ∃ c, k + 2 = c + 1 + i ∧ 1 ≤ c :=
    ⟨k + 1 - i, by omega, by omega⟩
  refine Rch.tr hprep ?_
  rw [hc, hks]
  refine Rch.tr (ol_loop i (c + 1) 2 s) ?_
  refine Rch.tr (ol_over_positive c (2 + 3 * i) s hcpos hs) ?_
  rw [show c + (2 + 3 * i) + s + 3 = 2 * k + 5 by omega]
  wc13Done

theorem stage_finish (M : Nat) (hM : 6 ≤ M) (heven : M % 2 = 0) :
    Rch (Stage M) (RS (M + 6)) := by
  have h1 := stage_odd (M + 3) (by omega) (by omega)
  rw [show M + 3 - 3 = M by omega] at h1
  refine Rch.tr h1 ?_
  have h2 := stage_even (M + 6) (by omega) (by omega)
  rw [show M + 6 - 3 = M + 3 by omega] at h2
  exact h2

theorem blank_reaches_round_six : Rch startBlank (RS 6) :=
  Rch.tr blank_to_stage_three.reach (stage_even 6 (by decide) (by decide))

/-- The literal native table reaches its first arithmetic checkpoint in 19 moves. -/
theorem blank_boot_nineteen :
    ErdosTernary15.nSteps weakCollatz13 19 startBlank = some (RS 6) := rfl

/-- The M/read-zero branch is reached exactly at the value-two halving exit. -/
theorem hl_two (r : Nat) : Rch (HL 0 0 r) (Stage (r + 3)) := by
  unfold HL
  wc13L; wc13L; wc13L
  unfold Stage
  wc13Done

theorem step_two (M : Nat) (hM : 6 ≤ M) (heven : M % 2 = 0) :
    Rch1 (ES M 2) (RS (M + 6)) := by
  unfold ES CS
  refine Rch1.trans_reach (disp_mark 0 (M - 1 - 2)) ?_
  refine Rch.tr (hl_two _) ?_
  rw [show M - 1 - 2 + 3 = M by omega]
  exact stage_finish M hM heven

/-- Encoded value one represents original three and follows the ordinary
odd update to encoded three, rather than invoking a round restart. -/
theorem step_one (M : Nat) (hM : 6 ≤ M) : Rch1 (ES M 1) (ES M 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 4 := ⟨M - 4, by omega⟩
  unfold ES CS CF
  rw [Nat.sub_self, ones_zero,
    show k + 4 - 1 - 1 = k + 2 by omega,
    show k + 4 - 1 - 3 = k by omega]
  refine Rch1.trans_reach (stepR1
    (R := (0 : Fin 2) ::: ones (k + 2) blank) (w := 0) (q' := hop1)
    (by rw [ListBlank.head_cons]; rfl)) ?_
  rw [ListBlank.tail_cons]
  wc13R; wc13L; wc13L; wc13L; wc13R
  rw [cons_blank]
  wc13Done

/-- Exact arithmetic on the endpoint-shifted tape. Equality halts through
the overflow marker test; genuine overflow reaches the all-ones A stage. -/
theorem step_odd_large (M v : Nat) (hv : v % 2 = 1) (h3 : 3 ≤ v)
    (hM : v < M) (hlo : 6 ≤ M) (hmod : M % 3 = 0) :
    (M < f v → Rch1 (ES M v) (Stage M)) ∧
    (f v = M → HaltAt (ES M v)) ∧
    (f v < M → Rch1 (ES M v) (ES M (f v))) := by
  obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 3 := ⟨v / 2 - 1, by omega⟩
  have ht : f (2 * k + 3) = 3 * k + 6 := by rw [f_odd _ hv]; omega
  rw [ht]
  obtain ⟨r, hr⟩ : ∃ r, r = M - 1 - (2 * k + 3) := ⟨_, rfl⟩
  have hs : Rch1 (ES M (2 * k + 3)) (OL (k + 1) 2 (r + k - 1)) := by
    unfold ES CS
    rw [show 2 * k + 3 - 1 = (2 * k + 1) + 1 by omega, ← hr]
    refine Rch1.trans_reach (disp_mark _ _) ?_
    have h := hl_loop k 0 1 r
    rw [show 1 + 2 * k = 2 * k + 1 by omega, Nat.zero_add] at h
    exact Rch.tr h (hl_odd _ _ (by omega))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hgap : M + 3 ≤ 3 * k + 6 := by omega
    obtain ⟨i, e, he, he1⟩ : ∃ i e, r + k - 1 = e + 2 * i ∧ e ≤ 1 :=
      ⟨(r + k - 1) / 2, (r + k - 1) % 2, by omega, by omega⟩
    obtain ⟨c, hc, hcpos⟩ : ∃ c, k + 1 = c + 1 + i ∧ 1 ≤ c :=
      ⟨k - i, by omega, by omega⟩
    refine Rch1.trans_reach hs ?_
    rw [hc, he]
    refine Rch.tr (ol_loop i (c + 1) 2 e) ?_
    refine Rch.tr (ol_over_positive c (2 + 3 * i) e hcpos he1) ?_
    rw [show c + (2 + 3 * i) + e + 3 = M by omega]
    wc13Done
  · have hr' : r = k + 2 := by omega
    refine HaltAt.back hs.reach ?_
    have hl := ol_loop k 1 2 1
    rw [show 1 + k = k + 1 by omega,
      show 1 + 2 * k = r + k - 1 by omega] at hl
    exact HaltAt.back hl (ol_over_zero (2 + 3 * k) 1 (by decide))
  · have hk : k + 3 ≤ r := by omega
    refine Rch1.trans_reach hs ?_
    have hloop := ol_loop (k + 1) 0 2 (r - k - 3)
    rw [show 0 + (k + 1) = k + 1 by omega,
      show r - k - 3 + 2 * (k + 1) = r + k - 1 by omega,
      show 2 + 3 * (k + 1) = 3 * k + 5 by omega] at hloop
    refine Rch.tr hloop ?_
    refine Rch.tr (ol_end (3 * k + 5) (r - k - 3)) ?_
    unfold ES CS
    rw [show 3 * k + 6 - 1 = 3 * k + 5 by omega,
      show M - 1 - (3 * k + 6) = r - k - 3 by omega]
    wc13Done

/-- Full shifted-value macro contract, proved against the transition table. -/
theorem shifted_step (M v : Nat) (hM : 6 ≤ M) (hmod : M % 6 = 0)
    (hv : 1 ≤ v) (hvm : v < M) :
    (v = 2 → Rch1 (ES M v) (RS (M + 6))) ∧
    (M < f v → Rch1 (ES M v) (RS (M + 6))) ∧
    (f v = M → HaltAt (ES M v)) ∧
    (v ≠ 2 → f v < M → Rch1 (ES M v) (ES M (f v))) := by
  by_cases ht : v = 2
  · subst v
    have hf : f 2 = 0 := by decide
    rw [hf]
    exact ⟨fun _ => step_two M hM (by omega),
      fun h => by exfalso; omega, fun h => by exfalso; omega, fun h => False.elim (h rfl)⟩
  rcases Nat.mod_two_eq_zero_or_one v with heven | hodd
  · have hf := f_even v heven
    have e := step_even (M - 1) v heven (by omega) (by omega)
    change Rch1 (ES M v) (ES M (v / 2 - 1)) at e
    rw [hf]
    exact ⟨fun h => False.elim (ht h), fun h => by exfalso; omega,
      fun h => by exfalso; omega, fun _ _ => e⟩
  rcases Nat.lt_or_ge v 3 with hsmall | hlarge
  · have hv1 : v = 1 := by omega
    subst v
    have hf : f 1 = 3 := by decide
    rw [hf]
    exact ⟨fun h => by exfalso; omega, fun h => by exfalso; omega,
      fun h => by exfalso; omega, fun _ _ => step_one M hM⟩
  · have o := step_odd_large M v hodd hlarge hvm hM (by omega)
    exact ⟨fun h => False.elim (ht h),
      fun h => Rch1.trans_reach (o.1 h) (stage_finish M hM (by omega)),
      o.2.1, fun _ h => o.2.2 h⟩

end ConjectureMachines.WeakCollatz13
