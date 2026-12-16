/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.WeakCollatz75

/-!
# Arithmetic for the 13-state shifted-value Collatz machine

The tape encodes an original `terras` value `n` as `v = n - 2`. The machine
therefore applies `f v = terras (v + 2) - 2` and aborts at encoded value 2
(original value 4). Its encoded bounds are multiples of six.

A cycle with maximum M has a period at most M. Both the period search and
the orbit check are bounded, so we can decide whether M is a cycle maximum.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

abbrev tc : ℕ → ℕ := terras
abbrev it (k x : ℕ) : ℕ := terras^[k] x

theorem it_zero (x : ℕ) : it 0 x = x := rfl

theorem it_succ (k x : ℕ) : it (k + 1) x = tc (it k x) :=
  Function.iterate_succ_apply' terras k x

theorem it_succ' (k x : ℕ) : it (k + 1) x = it k (tc x) :=
  Function.iterate_succ_apply terras k x

theorem it_add (a b x : ℕ) : it (a + b) x = it a (it b x) :=
  Function.iterate_add_apply terras a b x

theorem tc_even (v : ℕ) (hv : v % 2 = 0) : tc v = v / 2 := by
  unfold tc terras
  rw [ite_eq_left hv]

theorem tc_odd (v : ℕ) (hv : v % 2 = 1) : tc v = (3 * v + 1) / 2 := by
  unfold tc terras
  rw [ite_eq_right (by omega)]

theorem tc_ne_self (v : ℕ) (hv : 0 < v) : tc v ≠ v := by
  unfold tc terras
  split <;> omega

def f (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 - 1 else (3 * v + 3) / 2

theorem f_even (v : ℕ) (hv : v % 2 = 0) : f v = v / 2 - 1 := by
  unfold f
  rw [ite_eq_left hv]

theorem f_odd (v : ℕ) (hv : v % 2 = 1) : f v = (3 * v + 3) / 2 := by
  unfold f
  rw [ite_eq_right (by omega)]

theorem conjugacy {v : ℕ} (hv : 1 ≤ v) : f v + 2 = tc (v + 2) := by
  unfold f tc terras
  split <;> split <;> omega

theorem tc_small_iff_four {n : ℕ} (hn : 3 ≤ n) : tc n ≤ 2 ↔ n = 4 := by
  unfold tc terras
  split <;> constructor <;> intro h <;> omega

/-- A nontrivial positive cycle of the native shortcut map. -/
def Counter : Prop := ∃ x k : ℕ, 3 ≤ x ∧ 0 < k ∧ it k x = x

theorem counter_iff_exists_cycle : Counter ↔
    ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by
  constructor
  · rintro ⟨x, k, hx, hk, hcycle⟩
    exact ⟨x, k, by omega, by omega, hcycle, by omega, by omega⟩
  · rintro ⟨x, k, hx, hk, hcycle, hne1, hne2⟩
    exact ⟨x, k, by omega, by omega, hcycle⟩

/-- All tests for a maximum of a nontrivial cycle have finite bounds. -/
def CycleMax (M : ℕ) : Prop :=
  ∃ k ≤ M, 0 < k ∧ it k M = M ∧ ∀ t ≤ k, 3 ≤ it t M ∧ it t M ≤ M

instance (M : ℕ) : Decidable (CycleMax M) := by
  unfold CycleMax
  infer_instance

/-- Extract a bounded witness and locate its maximum in the original orbit. -/
theorem cycle_max_of_return {x k : ℕ} (hx : 3 ≤ x) (hk : 0 < k) (h : it k x = x) :
    ∃ M, CycleMax M ∧ ∃ i < k, it i x = M := by
  obtain ⟨M, j, _, hj, hjM, heq, hb, hi⟩ :=
    WeakCollatz75.exists_bounded_cycle_max hx hk h
  exact ⟨M, ⟨j, Nat.le_trans hjM (Nat.sub_le _ _), hj, heq, fun t _ => hb t⟩, hi⟩

/-- No nontrivial cycle has maximum below n. -/
def NoCyc (n : ℕ) : Prop := ∀ M < n, ¬ CycleMax M

theorem NoCyc.mono {m n : ℕ} (h : NoCyc n) (hmn : m ≤ n) : NoCyc m :=
  fun M hM => h M (Nat.lt_of_lt_of_le hM hmn)

/-- A round stops on the trivial orbit or on reaching or exceeding the bound. -/
def Stop (n v : ℕ) : Prop := v ≤ 2 ∨ n ≤ v

instance (n v : ℕ) : Decidable (Stop n v) := by
  unfold Stop
  infer_instance

theorem first_stop {n x : ℕ} (h : ∃ i, Stop n (it (i + 1) x)) :
    ∃ i, Stop n (it (i + 1) x) ∧ ∀ j, j < i → ¬ Stop n (it (j + 1) x) :=
  ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

/-- If the first n+1 iterates stay in [3,n), a repeated value gives a
    smaller cycle. Thus the finite search for a stop must succeed. -/
theorem reach_stop (n : ℕ) (hn : 8 ≤ n) (hc : NoCyc n) (x : ℕ) :
    ∃ i, Stop n (it (i + 1) x) := by
  by_cases h : ∃ i ≤ n, Stop n (it (i + 1) x)
  · obtain ⟨i, _, hi⟩ := h
    exact ⟨i, hi⟩
  have hb (i : ℕ) (hi : i ≤ n) : 3 ≤ it (i + 1) x ∧ it (i + 1) x < n := by
    have hs : ¬ Stop n (it (i + 1) x) := fun hs => h ⟨i, hi, hs⟩
    exact ⟨Nat.lt_of_not_ge (fun h => hs (.inl h)), Nat.lt_of_not_ge (fun h => hs (.inr h))⟩
  let g (i : ℕ) := it (i + 1) x - 3
  have hg (i : ℕ) (hi : i ≤ n - 4 + 1) : g i < n - 4 + 1 := by
    have := hb i (by omega)
    dsimp only [g]
    omega
  obtain ⟨a, b, hab, hbn, heq⟩ :=
    WeakCollatz75.nat_pigeonhole_constructive (n - 4) g hg
  have ha := hb a (by omega)
  have heq' : it (a + 1) x = it (b + 1) x := by
    have := hb b (by omega)
    dsimp only [g] at heq
    omega
  have hcycle : it (b - a) (it (a + 1) x) = it (a + 1) x := by
    rw [← it_add, show b - a + (a + 1) = b + 1 by omega]
    exact heq'.symm
  obtain ⟨M, hM, i, hi, hmax⟩ := cycle_max_of_return ha.1 (by omega) hcycle
  rw [← it_add, ← Nat.add_assoc] at hmax
  exact False.elim (hc M (hmax ▸ (hb (i + a) (by omega)).2) hM)

/-- Every maximum of a nontrivial cycle is an eligible original round bound. -/
theorem cycle_maximum_mod_six {M k : ℕ} (hk : 0 < k) (hcycle : it k M = M)
    (hbound : ∀ t ≤ k, 3 ≤ it t M ∧ it t M ≤ M) : 8 ≤ M ∧ M % 6 = 2 := by
  have hfirst : 3 ≤ tc M ∧ tc M ≤ M := by
    simpa only [it_succ, it_zero] using hbound 1 hk
  have heven : M % 2 = 0 := by
    unfold tc terras at hfirst
    split at hfirst
    · assumption
    · omega
  have hM : 6 ≤ M := by rw [tc_even M heven] at hfirst; omega
  let p := it (k - 1) M
  have hp : 3 ≤ p ∧ p ≤ M := hbound (k - 1) (by omega)
  have hpred : tc p = M := by
    change tc (it (k - 1) M) = M
    rw [← it_succ, show k - 1 + 1 = k by omega, hcycle]
  have hpodd : p % 2 = 1 := by
    unfold tc terras at hpred
    split at hpred <;> omega
  rw [tc_odd p hpodd] at hpred
  constructor <;> omega

/-- Search only up to the maximum of the supplied cycle. -/
theorem exists_top_eligible (h : Counter) :
    ∃ M, 8 ≤ M ∧ M % 6 = 2 ∧ NoCyc M ∧
      ∃ k, 0 < k ∧ it k M = M ∧ ∀ t ≤ k, 3 ≤ it t M ∧ it t M ≤ M := by
  obtain ⟨x, k, hx, hk, hcycle⟩ := h
  obtain ⟨N, hN, _⟩ := cycle_max_of_return hx hk hcycle
  have hex : ∃ M, CycleMax M := ⟨N, hN⟩
  obtain ⟨j, _, hj, heq, hb⟩ := Nat.find_spec hex
  have hm := cycle_maximum_mod_six hj heq hb
  exact ⟨Nat.find hex, hm.1, hm.2, fun _ h => Nat.find_min hex h, j, hj, heq, hb⟩

end ConjectureMachines.WeakCollatz13
