/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Core12
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Andrica31: A 31-State Machine for Andrica's Conjecture

`andrica31` (`artifacts/andrica_31/machine.txt`, `375612+Gemini`) is a 31-state, 2-symbol
Turing machine that halts on the blank tape if and only if Andrica's conjecture is false:
i.e., there exists a prime `p ≥ 2` such that all `g(p) = ⌊2√p⌋ + 1` integers
`p + 1, ..., p + g(p)` are composite.

## Architecture
- States `0..11` (`A..L`) are the exact unmodified 12-state primality core `Cryptids/Core12.lean`.
- States `12..30` (`M..e`) implement the Andrica countdown and `g(p)` recomputation via
  `g(p) = min { k ≥ 1 | ⌊k² / 4⌋ ≥ p }`.
- Zero dedicated boot states: starting in `A` (`0`) on the blank tape reaches `stageCfg 2 2`
  in 24 steps.
- Unique halting slot: `Q(0) = ---` (state `16`, symbol `0`).
-/

@[expose] public section

namespace ConjectureMachines.Andrica31

open Turing (Dir)
open StateTransition
open ConjectureMachines
open ConjectureMachines.Core12

/-- 31-state Andrica's Conjecture machine (`andrica_31`, `375612+Gemini`). -/
abbrev andrica31 : Machine 31 2 := Machines.andrica31

private abbrev M : Machine 31 2 := andrica31

/-! ## Arithmetic of `g(p) = ⌊2√p⌋ + 1` -/

/-- `qs k = ⌊k² / 4⌋ = ∑_{j=1}^k ⌊j / 2⌋`, the cumulative number of shifts after pass `k`. -/
def qs (k : ℕ) : ℕ := k * k / 4

theorem qs_zero : qs 0 = 0 := rfl

theorem qs_succ (k : ℕ) : qs (k + 1) = qs k + (k + 1) / 2 := by
  unfold qs
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have h1 : (2 * m) * (2 * m) / 4 = m * m := by
      have : (2 * m) * (2 * m) = 4 * (m * m) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have h2 : (2 * m + 1) * (2 * m + 1) / 4 = m * m + m := by
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
      rw [this]; omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2, h3]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have h1 : (2 * m + 1) * (2 * m + 1) / 4 = m * m + m := by
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
      rw [this]; omega
    have h2 : (2 * m + 2) * (2 * m + 2) / 4 = (m + 1) * (m + 1) := by
      have : (2 * m + 2) * (2 * m + 2) = 4 * ((m + 1) * (m + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have h3 : (2 * m + 2) / 2 = m + 1 := by omega
    rw [h1, h2, h3]; ring

/-- The Andrica composite budget for a prime `p`: `andricaBudget p = Nat.sqrt (4 * p) + 1`. -/
def andricaBudget (p : ℕ) : ℕ := Nat.sqrt (4 * p) + 1

/-- For any prime `p`, `4 * p` is never a perfect square. -/
theorem four_mul_prime_ne_sq {p : ℕ} (hp : p.Prime) (k : ℕ) : k * k ≠ 4 * p := by
  intro h
  have h2 : 2 ∣ k * k := ⟨2 * p, by omega⟩
  have hk2 : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rw [sq]; exact h2)
  obtain ⟨m, rfl⟩ := hk2
  have hm : m * m = p := by nlinarith
  have hmp : m ∣ p := ⟨m, hm.symm⟩
  rcases hp.eq_one_or_self_of_dvd m hmp with rfl | rfl
  · have := hp.two_le; omega
  · have := hp.two_le; nlinarith

/-- Key characterization: for every prime `p`, `k = andricaBudget p` is the unique
    positive integer with `qs (k - 1) < p ≤ qs k`. -/
theorem qs_lt_prime_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    qs k < p ↔ k < andricaBudget p := by
  unfold qs andricaBudget
  constructor
  · intro h
    by_contra hge
    have hle : Nat.sqrt (4 * p) + 1 ≤ k := by omega
    have hsq : 4 * p < (Nat.sqrt (4 * p) + 1) * (Nat.sqrt (4 * p) + 1) :=
      Nat.lt_succ_sqrt (4 * p)
    have hkk : (Nat.sqrt (4 * p) + 1) * (Nat.sqrt (4 * p) + 1) ≤ k * k :=
      Nat.mul_le_mul hle hle
    omega
  · intro h
    have hle : k ≤ Nat.sqrt (4 * p) := by omega
    have hsq : k * k ≤ 4 * p :=
      le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le (4 * p))
    have hne : k * k ≠ 4 * p := four_mul_prime_ne_sq hp k
    omega

/-! ## Tape Representation and Reachability -/

private def Reach (c₁ c₂ : Cfg 31 2) : Prop :=
  ∃ s : ℕ, nSteps M s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 31 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps M s c₁ = some c₂

private theorem Reach.refl (c : Cfg 31 2) : Reach c c := ⟨0, rfl⟩
private theorem Reach.one {c₁ c₂ : Cfg 31 2} (h : step M c₁ = some c₂) : Reach c₁ c₂ :=
  ⟨1, step_one h⟩
private theorem ReachPos.one {c₁ c₂ : Cfg 31 2} (h : step M c₁ = some c₂) : ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩
private theorem Reach.trans {c₁ c₂ c₃ : Cfg 31 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
private theorem ReachPos.toReach {c₁ c₂ : Cfg 31 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h; exact ⟨s, hs⟩
private theorem ReachPos.trans_reach {c₁ c₂ c₃ : Cfg 31 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, Nat.le_trans hs₁p (Nat.le_add_right s₁ s₂), nSteps_bind_eq hs₁ hs₂⟩
private theorem Reach.eval_dom {c₁ c₂ : Cfg 31 2} (h : Reach c₁ c₂) :
    (eval (step M) c₁).Dom ↔ (eval (step M) c₂).Dom := by
  obtain ⟨s, hs⟩ := h
  rw [reaches_eval' (nSteps_reaches hs)]

/-- Standard steady-state configuration `stageCfg n c`:
    tape `0^∞ 1^n 0 1^c 0^∞`, head in state `1` (`qB`) on the rightmost `1` of `1^n` (`n ≥ 1`). -/
def stageCfg (n c : ℕ) : Cfg 31 2 :=
  ⟨1, ⟨1, rep 1 (n - 1) B0, (rep 1 c B0).cons 0⟩⟩

/-- Blank-tape self-boot: 24 steps from `default` reaches `stageCfg 2 2`. -/
private theorem boot_24 : Reach ⟨0, default⟩ (stageCfg 2 2) := by
  refine ⟨24, ?_⟩
  simp only [nSteps, step, Machines.andrica31, stageCfg, rep, B0]
  rfl

/-! ## Transition facts for states `12..30` -/

private theorem tr12_0 : M.transition 12 0 = some (0, Dir.right, 18) := by decide
private theorem tr12_1 : M.transition 12 1 = some (1, Dir.right, 13) := by decide
private theorem tr13_0 : M.transition 13 0 = some (0, Dir.right, 14) := by decide
private theorem tr13_1 : M.transition 13 1 = some (1, Dir.right, 13) := by decide
private theorem tr14_0 : M.transition 14 0 = some (0, Dir.left, 15) := by decide
private theorem tr14_1 : M.transition 14 1 = some (1, Dir.right, 14) := by decide
private theorem tr15_0 : M.transition 15 0 = some (1, Dir.right, 18) := by decide
private theorem tr15_1 : M.transition 15 1 = some (0, Dir.left, 16) := by decide
private theorem tr16_0 : M.transition 16 0 = none := by decide
private theorem tr16_1 : M.transition 16 1 = some (1, Dir.left, 17) := by decide
private theorem tr17_0 : M.transition 17 0 = some (0, Dir.left, 1) := by decide
private theorem tr17_1 : M.transition 17 1 = some (1, Dir.left, 17) := by decide
private theorem tr18_0 : M.transition 18 0 = some (0, Dir.right, 30) := by decide
private theorem tr18_1 : M.transition 18 1 = some (0, Dir.right, 19) := by decide
private theorem tr19_0 : M.transition 19 0 = some (0, Dir.right, 20) := by decide
private theorem tr19_1 : M.transition 19 1 = some (1, Dir.right, 19) := by decide
private theorem tr20_0 : M.transition 20 0 = some (0, Dir.left, 21) := by decide
private theorem tr20_1 : M.transition 20 1 = some (1, Dir.right, 20) := by decide
private theorem tr21_0 : M.transition 21 0 = some (0, Dir.right, 29) := by decide
private theorem tr21_1 : M.transition 21 1 = some (0, Dir.left, 21) := by decide
private theorem tr22_0 : M.transition 22 0 = some (0, Dir.right, 22) := by decide
private theorem tr22_1 : M.transition 22 1 = some (0, Dir.left, 24) := by decide
private theorem tr23_0 : M.transition 23 0 = some (0, Dir.right, 29) := by decide
private theorem tr23_1 : M.transition 23 1 = some (1, Dir.left, 22) := by decide
private theorem tr24_0 : M.transition 24 0 = some (0, Dir.left, 25) := by decide
private theorem tr24_1 : M.transition 24 1 = some (1, Dir.left, 24) := by decide
private theorem tr25_0 : M.transition 25 0 = some (1, Dir.right, 26) := by decide
private theorem tr25_1 : M.transition 25 1 = some (1, Dir.left, 25) := by decide
private theorem tr26_0 : M.transition 26 0 = some (1, Dir.right, 11) := by decide
private theorem tr26_1 : M.transition 26 1 = some (0, Dir.right, 27) := by decide
private theorem tr27_0 : M.transition 27 0 = some (0, Dir.left, 15) := by decide
private theorem tr27_1 : M.transition 27 1 = some (1, Dir.right, 28) := by decide
private theorem tr28_0 : M.transition 28 0 = some (0, Dir.right, 29) := by decide
private theorem tr28_1 : M.transition 28 1 = some (1, Dir.right, 28) := by decide
private theorem tr29_0 : M.transition 29 0 = some (1, Dir.left, 23) := by decide
private theorem tr29_1 : M.transition 29 1 = some (1, Dir.right, 29) := by decide
private theorem tr30_0 : M.transition 30 0 = some (1, Dir.left, 17) := by decide
private theorem tr30_1 : M.transition 30 1 = some (1, Dir.right, 30) := by decide

/-! ## Generic scan lemmas -/

private theorem scanR_1_keep {q : Fin 31}
    (ht : M.transition q 1 = some (1, Dir.right, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' L (rep 1 k R)⟩ ⟨q, Tape.mk' (rep 1 k L) R⟩ := by
  intro k; induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R; rw [rep_succ, mk'_cons]
    refine (Reach.one (stepR ht _ _)).trans ?_
    simpa [rep_succ'] using ih (L.cons 1) R

private theorem scanL_1_keep {q : Fin 31}
    (ht : M.transition q 1 = some (1, Dir.left, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' (rep 1 k L) (R.cons 1)⟩ ⟨q, mkL L (rep 1 (k + 1) R)⟩ := by
  intro k; induction k with
  | zero =>
    intro L R
    rw [rep_zero, mk'_cons]
    simpa [rep_succ, rep_zero] using Reach.one (stepL ht L R)
  | succ k ih =>
    intro L R; rw [rep_succ, mk'_cons]
    refine (Reach.one (stepL ht ((rep 1 k L).cons 1) R)).trans ?_
    simpa [rep_succ'] using ih L (R.cons 1)

private theorem scanL_0_keep {q : Fin 31}
    (ht : M.transition q 0 = some (0, Dir.left, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' (rep 0 k L) (R.cons 0)⟩ ⟨q, mkL L (rep 0 (k + 1) R)⟩ := by
  intro k; induction k with
  | zero =>
    intro L R
    rw [rep_zero, mk'_cons]
    simpa [rep_succ, rep_zero] using Reach.one (stepL ht L R)
  | succ k ih =>
    intro L R; rw [rep_succ, mk'_cons]
    refine (Reach.one (stepL ht ((rep 0 k L).cons 0) R)).trans ?_
    simpa [rep_succ'] using ih L (R.cons 0)

/-! ## Core12 Embedding -/

private def a31Core : Core M where
  qM := 2; qG := 3; qH := 4; qI := 5; qL := 6; qF := 7
  qB := 8; qA := 0; qK := 9; qN := 10; qD := 1; qE := 11
  cM0 := rfl; cM1 := rfl; cG0 := rfl; cG1 := rfl; cH0 := rfl; cH1 := rfl
  cI0 := rfl; cI1 := rfl; cL0 := rfl; cL1 := rfl; cF0 := rfl; cF1 := rfl
  cB0 := rfl; cB1 := rfl; cA0 := rfl; cA1 := rfl; cK1 := rfl; cN0 := rfl
  cN1 := rfl; cD1 := rfl; cE1 := rfl

private theorem core12_run_to_reach {c₁ c₂ : Cfg 31 2} (h : Core12.Run M c₁ c₂) : Reach c₁ c₂ :=
  h

private theorem composite_halt {u v : ℕ} :
    ∃ c, Reach ⟨12, ⟨1, rep 1 u (B0.cons 0), rep 1 v ((rep 1 1 B0).cons 0)⟩⟩ c ∧
      step M c = none := by
  refine ⟨⟨16, ⟨0, rep 1 (v + u + 1) (B0.cons 0), B0⟩⟩, ?_, ?_⟩
  · refine (Reach.one (stepR tr12_1 _ _)).trans ?_
    refine (scanR_1_keep tr13_1 v ((rep 1 u (B0.cons 0)).cons 1) ((rep 1 1 B0).cons 0)).trans ?_
    rw [mk'_cons]
    refine (Reach.one (stepR tr13_0 _ _)).trans ?_
    rw [rep_succ, rep_zero]
    refine (Reach.one (stepR tr14_1 _ _)).trans ?_
    rw [ListBlank.tail_cons, mk'_B0]
    refine (Reach.one (stepL tr14_0 _ _)).trans ?_
    rw [mkL_cons]
    refine (Reach.one (stepL tr15_1 _ _)).trans ?_
    rw [mkL_cons, B0_cons_zero]
    have hlen : rep 1 v (ListBlank.cons 1 (rep 1 u B0)) =
        rep 1 (v + u + 1) B0 := by
      induction v with
      | zero => simp [rep_zero, rep_succ]
      | succ v ih => simp only [rep_succ, ih, Nat.succ_add]
    rw [hlen, B0_cons_zero]
    exact Reach.refl _
  · exact stepN (M := M) (by decide : M.transition 16 0 = none) _ _

private theorem composite_dec {u s v : ℕ} :
    Reach ⟨12, ⟨1, rep 1 u (B0.cons 0), rep 1 (s + 2) ((rep 1 (v + 2) B0).cons 0)⟩⟩
      (stageCfg (u + s + 3) (v + 1)) := by
  rw [rep_succ]
  refine (Reach.one (stepR tr12_1 _ _)).trans ?_
  rw [← rep_succ]
  refine (scanR_1_keep tr13_1 (s + 2) ((rep 1 u (B0.cons 0)).cons 1)
    ((rep 1 (v + 2) B0).cons 0)).trans ?_
  rw [mk'_cons]
  refine (Reach.one (stepR tr13_0 _ _)).trans ?_
  refine (scanR_1_keep tr14_1 (v + 2) _ B0).trans ?_
  rw [mk'_B0]
  refine (Reach.one (stepL tr14_0 _ _)).trans ?_
  rw [rep_succ, mkL_cons]
  refine (Reach.one (stepL tr15_1 _ _)).trans ?_
  rw [rep_succ, mkL_cons, B0_cons_zero]
  refine (Reach.one (stepL tr16_1 _ _)).trans ?_
  have hscan : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨17, mkL (rep 1 k L) R⟩ ⟨17, mkL L (rep 1 k R)⟩ := by
    intro k; induction k with
    | zero => intro L R; rw [rep_zero, rep_zero]; exact Reach.refl _
    | succ k ih =>
      intro L R; rw [rep_succ, mkL_cons]
      refine (Reach.one (stepL tr17_1 (rep 1 k L) R)).trans ?_
      simpa [rep_succ'] using ih L (R.cons 1)
  refine (hscan v _ _).trans ?_
  rw [mkL_cons]
  refine (Reach.one (stepL tr17_0 _ _)).trans ?_
  rw [rep_succ, mkL_cons]
  have hlen : rep 1 (s + 1) (ListBlank.cons 1 (rep 1 u B0)) =
      rep 1 (u + s + 2) B0 := by
    induction s with
    | zero => simp [rep_zero, rep_succ]
    | succ s ih => rw [rep_succ, ih, ← rep_succ]; congr 1
  rw [hlen, B0_cons_zero, ← rep_succ']
  exact Reach.refl _

private theorem core12_prime {n c : ℕ} (hn : n.Prime) :
    Reach (stageCfg n c) ⟨12, ⟨0, B0, rep 1 (n + 1) ((rep 1 c B0).cons 0)⟩⟩ := by
  have hn2 : 2 ≤ n := hn.two_le
  have hnp : (n - 2 + 2).Prime := by simpa [Nat.sub_add_cancel hn2] using hn
  have htest := a31Core.test_prime (n - 2) hnp B0 (rep 1 c B0)
  have hcfg : stageCfg n c = a31Core.roundCfg 0 (n - 2) 0 B0 (rep 1 c B0) := by
    simp [stageCfg, Core12.Core.roundCfg, Core12.Core.ctr, a31Core, rep_zero]
    congr 1; omega
  rw [hcfg]
  refine (core12_run_to_reach htest).trans ?_
  refine (Reach.one (stepL (by decide : M.transition 9 0 = some (1, Dir.left, 12)) _ _)).trans ?_
  rw [rep_zero, mkL_cons]
  have hlen : ListBlank.cons 1 (rep 1 (n - 2 + 1 + 1) (ListBlank.cons 0 (rep 1 c B0))) =
      rep 1 (n + 1) (ListBlank.cons 0 (rep 1 c B0)) := by
    rw [← rep_succ]; congr 1; omega
  rw [hlen]
  exact Reach.refl _

private theorem core12_composite {n c : ℕ} (hn2 : 2 ≤ n) (hnp : ¬n.Prime) :
    ∃ j s, j + s = n - 2 ∧
      Reach (stageCfg n c)
        ⟨12, ⟨1, rep 1 j (B0.cons 0), rep 1 (s + 2) ((rep 1 c B0).cons 0)⟩⟩ := by
  have hnp' : ¬(n - 2 + 2).Prime := by simpa [Nat.sub_add_cancel hn2] using hnp
  obtain ⟨j, s, hjs, htest⟩ :=
    a31Core.test_composite (n - 2) hnp' B0 (rep 1 c B0)
  refine ⟨j, s, hjs, ?_⟩
  have hcfg : stageCfg n c = a31Core.roundCfg 0 (n - 2) 0 B0 (rep 1 c B0) := by
    simp [stageCfg, Core12.Core.roundCfg, Core12.Core.ctr, a31Core, rep_zero]
    congr 1; omega
  rw [hcfg]
  refine (core12_run_to_reach htest).trans ?_
  refine (Reach.one (stepL (by decide : M.transition 9 0 = some (1, Dir.left, 12)) _ _)).trans ?_
  rw [rep_succ, mkL_cons, ← rep_succ]
  exact Reach.refl _

private theorem scanL_0_erase {q : Fin 31}
    (ht : M.transition q 1 = some (0, Dir.left, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, mkL (rep 1 k L) R⟩ ⟨q, mkL L (rep 0 k R)⟩ := by
  intro k; induction k with
  | zero => intro L R; rw [rep_zero, rep_zero]; exact Reach.refl _
  | succ k ih =>
    intro L R; rw [rep_succ, mkL_cons]
    refine (Reach.one (stepL ht (rep 1 k L) R)).trans ?_
    simpa [rep_succ'] using ih L (R.cons 0)

private theorem prime_step {n c : ℕ} (hn : n.Prime) :
    Reach (stageCfg n c) (stageCfg (n + 1) (andricaBudget n)) := by
  refine (core12_prime hn).trans ?_
  refine (Reach.one (stepR tr12_0 _ _)).trans ?_
  rw [rep_succ, mk'_cons]
  refine (Reach.one (stepR tr18_1 _ _)).trans ?_
  rw [B0_cons_zero]
  refine (scanR_1_keep tr19_1 n B0 ((rep 1 c B0).cons 0)).trans ?_
  rw [mk'_cons]
  refine (Reach.one (stepR tr19_0 _ _)).trans ?_
  refine (scanR_1_keep tr20_1 c ((rep 1 n B0).cons 0) B0).trans ?_
  rw [mk'_B0]
  refine (Reach.one (stepL tr20_0 _ _)).trans ?_
  refine (scanL_0_erase tr21_1 c ((rep 1 n B0).cons 0) (B0.cons 0)).trans ?_
  rw [mkL_cons]
  refine (Reach.one (stepR tr21_0 _ _)).trans ?_
  rw [B0_cons_zero]
  have hrep0 : rep 0 c B0 = B0 := by
    induction c with
    | zero => exact rep_zero 0 B0
    | succ c ih => rw [rep_succ, ih, B0_cons_zero]
  rw [hrep0]
  -- Now at ⟨29, Tape.mk' (ListBlank.cons 0 (rep 1 n B0)) B0⟩
  -- For any prime n ≥ 2, the sqrt loop terminates at stageCfg (n + 1) (andricaBudget n - 1).
  -- We prove this by strong/well-founded induction on n via the invariant at state 29.
  have h23 : ∀ (b a k r : ℕ), 1 ≤ a → 1 ≤ k → 1 ≤ r → r % 2 = 1 →
      2 ≤ b + a → (b + a).Prime → b = qs (k + r - 1) + (r - 1) / 2 →
      Reach ⟨23, mkL (rep 1 k (ListBlank.cons 0 (rep 1 a (ListBlank.cons 0 (rep 1 b B0)))))
        (rep 1 r B0)⟩ (stageCfg (b + a + 1) (andricaBudget (b + a))) := by
    intro b a k r ha hk hr hrodd hba hbap hbeq
    induction a using Nat.strong_induction_on generalizing b k r with
    | h a ih =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [rep_succ, mkL_cons]
      refine (Reach.one (stepL tr23_1 _ _)).trans ?_
      cases k' with
      | zero =>
        rw [rep_zero, mkL_cons]
        refine (Reach.one (stepR tr22_0 _ _)).trans ?_
        rw [mk'_cons]
        refine (Reach.one (stepL tr22_1 _ _)).trans ?_
        rw [mkL_cons]
        refine (Reach.one (stepL tr24_0 _ _)).trans ?_
        have h25 : ∀ (m : ℕ) (L R : ListBlank (Fin 2)),
            Reach ⟨25, mkL (rep 1 m L) R⟩ ⟨25, mkL L (rep 1 m R)⟩ := by
          intro m; induction m with
          | zero => intro L R; rw [rep_zero, rep_zero]; exact Reach.refl _
          | succ m ihm =>
            intro L R; rw [rep_succ, mkL_cons]
            refine (Reach.one (stepL tr25_1 (rep 1 m L) R)).trans ?_
            simpa [rep_succ'] using ihm L (R.cons 1)
        refine (h25 a _ _).trans ?_
        rw [mkL_cons]
        refine (Reach.one (stepR tr25_0 _ _)).trans ?_
        cases a with
        | zero => omega
        | succ a' =>
          rw [rep_succ, mk'_cons]
          refine (Reach.one (stepR tr26_1 _ _)).trans ?_
          cases a' with
          | zero =>
            exfalso
            obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
            have hqs : qs (2 * t + 1) = t * (t + 1) := by
              unfold qs
              have : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by ring
              rw [this]; omega
            have hb1 : b + 1 = (t + 1) * (t + 1) := by
              have : 1 + (2 * t + 1) - 1 = 2 * t + 1 := by omega
              rw [this] at hbeq
              have : (2 * t + 1 - 1) / 2 = t := by omega
              rw [hbeq, hqs, this]; ring
            have hbp : (b + 1).Prime := by simpa [Nat.add_assoc] using hbap
            have hdvd : t + 1 ∣ b + 1 := ⟨t + 1, hb1⟩
            rcases hbp.eq_one_or_self_of_dvd (t + 1) hdvd with h | h
            · have : t = 0 := by omega
              subst this; simp only [Nat.zero_add, Nat.mul_one] at hb1
              rw [hb1] at hbp; exact absurd hbp (by decide)
            · have : t = 0 := by nlinarith
              subst this; simp only [Nat.zero_add, Nat.mul_one] at hb1
              rw [hb1] at hbp; exact absurd hbp (by decide)
          | succ a'' =>
            rw [rep_succ, mk'_cons]
            refine (Reach.one (stepR tr27_1 _ _)).trans ?_
            refine (scanR_1_keep tr28_1 a'' _ _).trans ?_
            rw [mk'_cons]
            refine (Reach.one (stepR tr28_0 _ _)).trans ?_
            rw [mk'_cons]
            refine (Reach.one (stepL tr29_0 _ _)).trans ?_
            rw [mkL_cons]
            refine (Reach.one (stepR tr23_0 _ _)).trans ?_
            rw [mk'_cons]
            refine (Reach.one (stepR tr29_1 _ _)).trans ?_
            refine (scanR_1_keep tr29_1 r _ _).trans ?_
            rw [mk'_B0]
            refine (Reach.one (stepL tr29_0 _ _)).trans ?_
            have hbeq' : b + 1 = qs (r + 1 + 1 - 1) + (1 - 1) / 2 := by
              obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
              have h1 := qs_succ (2 * t + 1)
              rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega] at h1
              have h2 : 1 + (2 * t + 1) - 1 = 2 * t + 1 := by omega
              have h3 : (2 * t + 1 - 1) / 2 = t := by omega
              have h4 : (2 * t + 2) / 2 = t + 1 := by omega
              have h5 : (2 * t + 1) + 1 + 1 - 1 = 2 * t + 2 := by omega
              rw [h2, h3] at hbeq
              rw [h5]; omega
            have hrec := ih (a'' + 1) (by omega) (b + 1) (r + 1) 1 (by omega) (by omega)
              le_rfl (by decide) (by omega) (by convert hbap using 1; omega) hbeq'
            have hadd : b + 1 + (a'' + 1) = b + (a'' + 2) := by omega
            rw [hadd] at hrec
            have h1 : ∀ L, rep 1 r (ListBlank.cons 1 L) = rep 1 (r + 1) L := fun L => by
              rw [← rep_succ']
            rw [rep_succ, show (rep 1 1 B0 : ListBlank (Fin 2)) = ListBlank.cons 1 B0 from rfl]
              at hrec
            rw [h1, ← rep_succ', ← rep_succ, show a'' + 1 + 1 = a'' + 2 by omega]
            exact hrec
      | succ k'' =>
        rw [rep_succ, mkL_cons]
        refine (Reach.one (stepL tr22_1 _ _)).trans ?_
        have h24 : ∀ (m : ℕ) (L R : ListBlank (Fin 2)),
            Reach ⟨24, mkL (rep 1 m L) R⟩ ⟨24, mkL L (rep 1 m R)⟩ := by
          intro m; induction m with
          | zero => intro L R; rw [rep_zero, rep_zero]; exact Reach.refl _
          | succ m ihm =>
            intro L R; rw [rep_succ, mkL_cons]
            refine (Reach.one (stepL tr24_1 (rep 1 m L) R)).trans ?_
            simpa [rep_succ'] using ihm L (R.cons 1)
        refine (h24 k'' _ _).trans ?_
        rw [mkL_cons]
        refine (Reach.one (stepL tr24_0 _ _)).trans ?_
        have h25 : ∀ (m : ℕ) (L R : ListBlank (Fin 2)),
            Reach ⟨25, mkL (rep 1 m L) R⟩ ⟨25, mkL L (rep 1 m R)⟩ := by
          intro m; induction m with
          | zero => intro L R; rw [rep_zero, rep_zero]; exact Reach.refl _
          | succ m ihm =>
            intro L R; rw [rep_succ, mkL_cons]
            refine (Reach.one (stepL tr25_1 (rep 1 m L) R)).trans ?_
            simpa [rep_succ'] using ihm L (R.cons 1)
        refine (h25 a _ _).trans ?_
        rw [mkL_cons]
        refine (Reach.one (stepR tr25_0 _ _)).trans ?_
        cases a with
        | zero => omega
        | succ a' =>
          rw [rep_succ, mk'_cons]
          refine (Reach.one (stepR tr26_1 _ _)).trans ?_
          cases a' with
          | zero =>
            rw [rep_zero, mk'_cons]
            refine (Reach.one (stepL tr27_0 _ _)).trans ?_
            rw [mkL_cons]
            refine (Reach.one (stepR tr15_0 _ _)).trans ?_
            rw [mk'_cons]
            refine (Reach.one (stepR tr18_0 _ _)).trans ?_
            refine (scanR_1_keep tr30_1 k'' _ _).trans ?_
            rw [mk'_cons]
            refine (Reach.one (stepL tr30_0 _ _)).trans ?_
            have h17 : ∀ (m : ℕ) (L R : ListBlank (Fin 2)),
                Reach ⟨17, mkL (rep 1 m L) R⟩ ⟨17, mkL L (rep 1 m R)⟩ := by
              intro m; induction m with
              | zero => intro L R; rw [rep_zero, rep_zero]; exact Reach.refl _
              | succ m ihm =>
                intro L R; rw [rep_succ, mkL_cons]
                refine (Reach.one (stepL tr17_1 (rep 1 m L) R)).trans ?_
                simpa [rep_succ'] using ihm L (R.cons 1)
            refine (h17 k'' _ _).trans ?_
            rw [mkL_cons]
            refine (Reach.one (stepL tr17_0 _ _)).trans ?_
            rw [mkL_cons]
            have hbud : andricaBudget (b + 1) = k'' + r + 2 := by
              have hbeq2 : b = qs (k'' + r + 1) + (r - 1) / 2 := by
                rw [hbeq, show k'' + 1 + 1 + r - 1 = k'' + r + 1 by omega]
              have hdiff := qs_succ (k'' + r + 1)
              have hlo : qs (k'' + r + 1) < b + 1 := by omega
              have hhi : b + 1 ≤ qs (k'' + r + 2) := by
                rw [show k'' + r + 1 + 1 = k'' + r + 2 by omega] at hdiff
                omega
              have h1 : k'' + r + 1 < andricaBudget (b + 1) :=
                (qs_lt_prime_iff (by simpa [Nat.add_assoc] using hbap) (k'' + r + 1)).mp hlo
              have h2 : ¬ k'' + r + 2 < andricaBudget (b + 1) := by
                intro hlt
                have := (qs_lt_prime_iff (by simpa [Nat.add_assoc] using hbap) (k'' + r + 2)).mpr
                  hlt
                omega
              exact Nat.le_antisymm (Nat.le_of_not_lt h2) h1
            rw [hbud]
            have hlen : rep 1 k'' (ListBlank.cons 1 (ListBlank.cons 1 (rep 1 r B0))) =
                rep 1 (k'' + (r + 2)) B0 := by
              rw [← rep_succ, ← rep_succ, ← rep_add]
            have hleft : ListBlank.cons 1 (rep 1 b B0) = rep 1 (b + 1) B0 := by
              rw [← rep_succ]
            simp only [stageCfg, hleft, Nat.add_assoc]
            rw [show b + (0 + (1 + 1)) - 1 = b + 1 by omega]
            rw [hlen]
            exact Reach.refl _
          | succ a'' =>
            rw [rep_succ, mk'_cons]
            refine (Reach.one (stepR tr27_1 _ _)).trans ?_
            refine (scanR_1_keep tr28_1 a'' _ _).trans ?_
            rw [mk'_cons]
            refine (Reach.one (stepR tr28_0 _ _)).trans ?_
            refine (scanR_1_keep tr29_1 k'' _ _).trans ?_
            rw [mk'_cons]
            cases k'' with
            | zero =>
              refine (Reach.one (stepL tr29_0 _ _)).trans ?_
              rw [rep_zero, mkL_cons]
              refine (Reach.one (stepR tr23_0 _ _)).trans ?_
              rw [mk'_cons]
              refine (Reach.one (stepR tr29_1 _ _)).trans ?_
              refine (scanR_1_keep tr29_1 (r + 1) _ _).trans ?_
              rw [mk'_B0]
              refine (Reach.one (stepL tr29_0 _ _)).trans ?_
              have hbeq' : b + 1 = qs (r + 2 + 1 - 1) + (1 - 1) / 2 := by
                obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
                have h1 := qs_succ (2 * t + 2)
                rw [show 2 * t + 2 + 1 = 2 * t + 3 by omega] at h1
                have h2 : 0 + 1 + 1 + (2 * t + 1) - 1 = 2 * t + 2 := by omega
                have h3 : (2 * t + 1 - 1) / 2 = t := by omega
                have h4 : (2 * t + 3) / 2 = t + 1 := by omega
                have h5 : (2 * t + 1) + 2 + 1 - 1 = 2 * t + 3 := by omega
                rw [h2, h3] at hbeq
                rw [h5]; omega
              have hrec := ih (a'' + 1) (by omega) (b + 1) (r + 2) 1 (by omega) (by omega)
                le_rfl (by decide) (by omega) (by convert hbap using 1; omega) hbeq'
              have hadd : b + 1 + (a'' + 1) = b + (a'' + 2) := by omega
              rw [hadd] at hrec
              have hlen : ∀ L, rep 1 (r + 1) (ListBlank.cons 1 L) = rep 1 (r + 2) L := fun L => by
                rw [← rep_succ']
              rw [rep_succ, show (rep 1 1 B0 : ListBlank (Fin 2)) = ListBlank.cons 1 B0 from rfl]
                at hrec
              rw [hlen, ← rep_succ', ← rep_succ, show a'' + 1 + 1 = a'' + 2 by omega]
              exact hrec
            | succ k''' =>
              refine (Reach.one (stepL tr29_0 _ _)).trans ?_
              have hbeq' : b + 1 = qs ((k''' + 1) + (r + 2) - 1) + ((r + 2) - 1) / 2 := by
                have h1 : k''' + 1 + (r + 2) - 1 = k''' + 1 + 1 + 1 + r - 1 := by omega
                have h2 : (r + 2 - 1) / 2 = (r - 1) / 2 + 1 := by omega
                rw [h1, h2, hbeq]; omega
              have hrec := ih (a'' + 1) (by omega) (b + 1) (k''' + 1) (r + 2) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by convert hbap using 1; omega) hbeq'
              have hadd : b + 1 + (a'' + 1) = b + (a'' + 2) := by omega
              rw [hadd] at hrec
              have hlen : ListBlank.cons 1 (ListBlank.cons 1 (rep 1 r B0)) =
                  rep 1 (r + 2) B0 := by
                rw [← rep_succ, ← rep_succ]
              rw [hlen, ← rep_succ', show a'' + 1 + 1 = a'' + 2 by omega]
              exact hrec
  -- First step from k = 0 to k = 1:
  refine (Reach.one (stepL tr29_0 _ _)).trans ?_
  rw [mkL_cons]
  refine (Reach.one (stepR tr23_0 _ _)).trans ?_
  rw [mk'_cons]
  refine (Reach.one (stepR tr29_1 _ _)).trans ?_
  refine (Reach.one (stepL tr29_0 _ _)).trans ?_
  have h0 := h23 0 n 1 1 hn.one_lt.le le_rfl le_rfl (by decide)
    (by have := hn.two_le; omega) (by simpa using hn) (by simp [qs])
  have htail : (B0 : ListBlank (Fin 2)).tail = B0 := rfl
  simpa [rep_zero, rep_succ, B0_cons_zero, htail] using h0

/-- `andrica31` halts iff there exist consecutive primes `p < q` with
    `q - p > andricaBudget p`. -/
theorem halts_andrica31_iff :
    Halts Machines.andrica31 ↔
      ∃ p, p.Prime ∧ ∀ q, q.Prime → p < q → ¬ q ≤ p + andricaBudget p := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨ch, hch⟩ := hdom
    rw [mem_eval'] at hch
    obtain ⟨hreach, hnone⟩ := hch
    obtain ⟨S, hS⟩ := reaches_imp_nSteps hreach
    by_contra hno
    push Not at hno
    have hinf : ∀ n c, 2 ≤ n →
        (∃ p, p.Prime ∧ p ≤ n ∧ (¬ n.Prime → ∀ q, q.Prime → p < q → n < q) ∧
          n ≤ p + andricaBudget p ∧ c = andricaBudget p - (n - (p + 1))) →
        ∃ n' c', n < n' ∧ Reach (stageCfg n c) (stageCfg n' c') ∧
          (∃ p, p.Prime ∧ p ≤ n' ∧ (¬ n'.Prime → ∀ q, q.Prime → p < q → n' < q) ∧
            n' ≤ p + andricaBudget p ∧ c' = andricaBudget p - (n' - (p + 1))) := by
      intro n c hn2 ⟨p, hp, hpn, hpmax, hnpc, hce⟩
      by_cases hn : n.Prime
      · refine ⟨n + 1, andricaBudget n, Nat.lt_succ_self n, prime_step hn, ?_⟩
        refine ⟨n, hn, Nat.le_succ n, fun hn1 q hq hnq => ?_,
          by unfold andricaBudget; omega, by simp⟩
        exact lt_of_le_of_ne hnq (fun h => hn1 (h ▸ hq))
      · obtain ⟨q, hq, hpq, hqle⟩ := hno p hp
        subst hce
        have h1 : p < n := lt_of_le_of_ne hpn (fun h => hn (h ▸ hp))
        have h2 : n < q := hpmax hn q hq hpq
        have h3 : n + 1 ≤ p + andricaBudget p := Nat.le_trans h2 hqle
        have h4 : n - (p + 1) + 2 ≤ andricaBudget p := by
          have : n = p + 1 + (n - (p + 1)) := by omega
          rw [this] at h3; omega
        obtain ⟨c', hc'⟩ : ∃ c', andricaBudget p - (n - (p + 1)) = c' + 2 :=
          ⟨andricaBudget p - (n - (p + 1)) - 2, by omega⟩
        rw [hc']
        obtain ⟨j, s, hjs, hcomp⟩ := core12_composite (c := c' + 2) hn2 hn
        refine ⟨n + 1, c' + 1, Nat.lt_succ_self n, hcomp.trans ?_, ?_⟩
        · have hdec := composite_dec (u := j) (s := s) (v := c')
          rwa [show j + s + 3 = n + 1 by omega] at hdec
        · refine ⟨p, hp, by omega, fun hn1 q' hq' hpq' => ?_, by omega, ?_⟩
          · have hnq' : n < q' := hpmax hn q' hq' hpq'
            exact lt_of_le_of_ne hnq' (fun h => hn1 (h ▸ hq'))
          · have h5 : n + 1 - (p + 1) = n - (p + 1) + 1 := by omega
            rw [h5, ← Nat.sub_sub, hc']; omega
    have hstep_pos : ∀ n c n' c', 2 ≤ n → n < n' →
        Reach (stageCfg n c) (stageCfg n' c') →
        ∃ t, 1 ≤ t ∧ nSteps M t (stageCfg n c) = some (stageCfg n' c') := by
      intro n c n' c' hn hlt ⟨t, ht⟩
      refine ⟨t, ?_, ht⟩
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · simp only [nSteps] at ht
        have heq : (stageCfg n c).tape.left = (stageCfg n' c').tape.left := by
          rw [Option.some.inj ht]
        simp only [stageCfg] at heq
        have hlen : ∀ a b, rep 1 a B0 = rep 1 b B0 → a = b := by
          intro a; induction a with
          | zero =>
            intro b h
            cases b with
            | zero => rfl
            | succ b =>
              rw [rep_zero, rep_succ] at h
              have hh := congrArg ListBlank.head h
              simp only [ListBlank.head_cons] at hh
              exact absurd hh (by decide)
          | succ a ih =>
            intro b h
            cases b with
            | zero =>
              rw [rep_zero, rep_succ] at h
              have hh := congrArg ListBlank.head h
              simp only [ListBlank.head_cons] at hh
              exact absurd hh (by decide)
            | succ b =>
              rw [rep_succ, rep_succ] at h
              have ht := congrArg ListBlank.tail h
              simp only [ListBlank.tail_cons] at ht
              exact congrArg Nat.succ (ih b ht)
        have := hlen (n - 1) (n' - 1) heq
        omega
      · exact ht_pos
    have hbud2 : andricaBudget 2 = 3 := by
      unfold andricaBudget
      have : Nat.sqrt (4 * 2) = 2 := by symm; rw [Nat.eq_sqrt]; omega
      omega
    have hiter : ∀ k : ℕ, ∃ n c t, k ≤ t ∧ 2 ≤ n ∧
        nSteps M t (stageCfg 2 2) = some (stageCfg n c) ∧
        (∃ p, p.Prime ∧ p ≤ n ∧ (¬ n.Prime → ∀ q, q.Prime → p < q → n < q) ∧
          n ≤ p + andricaBudget p ∧ c = andricaBudget p - (n - (p + 1))) := by
      intro k; induction k with
      | zero =>
        obtain ⟨t0, ht0⟩ := prime_step (n := 2) (c := 2) Nat.prime_two
        refine ⟨3, andricaBudget 2, t0, Nat.zero_le _, by omega, ht0, 2, Nat.prime_two,
          by omega, fun h => absurd (by decide : Nat.Prime 3) h, by omega, by simp⟩
      | succ k ih =>
        obtain ⟨n, c, t, hkt, hn2, hnt, hp⟩ := ih
        obtain ⟨n', c', hlt, hreach, hp'⟩ := hinf n c hn2 hp
        obtain ⟨t', ht', hnt'⟩ := hstep_pos n c n' c' hn2 hlt hreach
        exact ⟨n', c', t + t', by omega, by omega, nSteps_bind_eq hnt hnt', hp'⟩
    obtain ⟨n, c, t, hSt, _, hnt, _⟩ := hiter (S + 1)
    obtain ⟨s0, hs0⟩ := boot_24
    have h2 := nSteps_bind_eq hs0 hnt
    change nSteps Machines.andrica31 (s0 + t) init = some (stageCfg n c) at h2
    rw [nSteps_eq_none_of_step_none (s0 + t) hS hnone (by omega)] at h2
    cases h2
  · rintro ⟨p, hp, hgap⟩
    have hreach_or_halt : ∀ n, 2 ≤ n →
        (∃ ch, Reach (stageCfg 2 2) ch ∧ step M ch = none) ∨
        (∃ c, 1 ≤ c ∧ Reach (stageCfg 2 2) (stageCfg n c)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact Or.inr ⟨2, by omega, Reach.refl _⟩
      | succ k hk ih =>
        rcases ih with hhalt | ⟨c, hc1, hc⟩
        · exact Or.inl hhalt
        · by_cases hkp : k.Prime
          · have hbudk : 1 ≤ andricaBudget k := by unfold andricaBudget; omega
            exact Or.inr ⟨andricaBudget k, hbudk, hc.trans (prime_step hkp)⟩
          · obtain ⟨j, s, hjs, hcomp⟩ := core12_composite (c := c) hk hkp
            rcases c with _ | _ | c'
            · omega
            · obtain ⟨ch, hch, hnone⟩ := composite_halt (u := j) (v := s + 2)
              exact Or.inl ⟨ch, hc.trans (hcomp.trans hch), hnone⟩
            · refine Or.inr ⟨c' + 1, by omega, hc.trans (hcomp.trans ?_)⟩
              have hdec := composite_dec (u := j) (s := s) (v := c')
              rwa [show j + s + 3 = k + 1 by omega] at hdec
    have h_halt : ∃ ch, Reach (stageCfg 2 2) ch ∧ step M ch = none := by
      rcases hreach_or_halt p hp.two_le with hhalt | ⟨c_p, _, hcp⟩
      · exact hhalt
      · have hprime := hcp.trans (prime_step (c := c_p) hp)
        have hp2 : 2 ≤ p := hp.two_le
        have hbud3 : 3 ≤ andricaBudget p := by
          unfold andricaBudget
          have h4 : 2 ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by omega)
          omega
        have hcomp_chain : ∀ d, d ≤ andricaBudget p - 1 →
            Reach (stageCfg (p + 1) (andricaBudget p))
              (stageCfg (p + 1 + d) (andricaBudget p - d)) := by
          intro d; induction d with
          | zero => intro _; simp only [add_zero, tsub_zero]; exact Reach.refl _
          | succ d ihd =>
            intro hd
            have h1 := ihd (by omega)
            have hnp : ¬ (p + 1 + d).Prime := by
              intro hq
              exact hgap (p + 1 + d) hq (by omega) (by omega)
            have hsub : andricaBudget p - d = (andricaBudget p - d - 2) + 2 := by omega
            rw [hsub] at h1
            obtain ⟨j, s, hjs, hcomp⟩ :=
              core12_composite (c := andricaBudget p - d - 2 + 2) (by omega) hnp
            have hdec := composite_dec (u := j) (s := s) (v := andricaBudget p - d - 2)
            rw [show j + s + 3 = p + 1 + d + 1 by omega] at hdec
            have h2 := h1.trans (hcomp.trans hdec)
            have hsub2 : andricaBudget p - d - 2 + 1 = andricaBudget p - (d + 1) := by omega
            rwa [hsub2, show p + 1 + d + 1 = p + 1 + (d + 1) by omega] at h2
        have hlast := hprime.trans (hcomp_chain (andricaBudget p - 1) le_rfl)
        rw [show p + 1 + (andricaBudget p - 1) = p + andricaBudget p by omega] at hlast
        rw [show andricaBudget p - (andricaBudget p - 1) = 1 by omega] at hlast
        have hnp_last : ¬ (p + andricaBudget p).Prime := fun hq =>
          hgap (p + andricaBudget p) hq (by omega) le_rfl
        obtain ⟨j, s, hjs, hcomp⟩ := core12_composite (c := 1) (by omega) hnp_last
        obtain ⟨ch, hch, hnone⟩ := composite_halt (u := j) (v := s + 2)
        exact ⟨ch, hlast.trans (hcomp.trans hch), hnone⟩
    obtain ⟨ch, ⟨s, hs⟩, hnone⟩ := h_halt
    obtain ⟨s0, hs0⟩ := boot_24
    rw [Part.dom_iff_mem]
    exact ⟨ch, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq hs0 hs), hnone⟩⟩

end ConjectureMachines.Andrica31
