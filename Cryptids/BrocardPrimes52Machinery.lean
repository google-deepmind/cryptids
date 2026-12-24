/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52
public import Cryptids.Core12

/-!
# Machinery for `brocard_primes_52`

Transition lemmas, the embedded `Core12` primality test instance, and the macro-step
simulation of the outer prime-square controller.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_add nSteps_bind_eq
  step_one reaches_imp_nSteps nSteps_eq_none_of_step_none stepR stepL stepN rep rep_zero
  rep_succ rep_add sweepR sweepL Run Run1 mkL mkL_cons mk'_cons mk'_B0 mkL_B0)

/-- The 52-state machine. -/
abbrev M : Machine 52 2 := _root_.ConjectureMachines.BrocardPrimes52.brocardPrimes52

/-- Embedded `Core12` primality test: `M=2 G=3 H=4 I=5 L=6 F=7 B=8 A=49 K=9 N=10 D=1 E=11`. -/
def core : Core12.Core M where
  qM := 2
  qG := 3
  qH := 4
  qI := 5
  qL := 6
  qF := 7
  qB := 8
  qA := 49
  qK := 9
  qN := 10
  qD := 1
  qE := 11
  cM0 := rfl
  cM1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cL0 := rfl
  cL1 := rfl
  cF0 := rfl
  cF1 := rfl
  cB0 := rfl
  cB1 := rfl
  cA0 := rfl
  cA1 := rfl
  cK1 := rfl
  cN0 := rfl
  cN1 := rfl
  cD1 := rfl
  cE1 := rfl

/-- Right-hand blocks of a stage: `a` ones, a zero, `d` ones, a zero, `c` ones. -/
def Rcore (a d c : ℕ) : ListBlank (Fin 2) :=
  rep 1 a ((rep 1 d ((rep 1 c B0).cons 0)).cons 0)

/-- A stage configuration: the core is at `D` on the last cell of a block of `b + 2` ones,
followed (to the right) by the three blocks `a, d, c`. -/
def S (b a d c : ℕ) : Cfg 52 2 := core.roundCfg 0 b 0 B0 (Rcore a d c)

/-- Exit of the core after a prime, at state `12` reading `0`. -/
def P12 (b a d c : ℕ) : Cfg 52 2 :=
  ⟨12, ⟨0, B0, rep 1 (b + 3) ((Rcore a d c).cons 0)⟩⟩

/-- Exit of the core after a composite with largest proper divisor `j + 1`. -/
def C12 (j s a d c : ℕ) : Cfg 52 2 :=
  ⟨12, ⟨1, rep 1 j (B0.cons 0), rep 1 (s + 2) ((Rcore a d c).cons 0)⟩⟩

/-- The prime exit of the core reaches `P12`. -/
theorem S_to_P12 {b a d c : ℕ} (hp : (b + 2).Prime) :
    Run M (S b a d c) (P12 b a d c) := by
  refine Run.trans (core.test_prime b hp B0 (Rcore a d c)) ?_
  unfold Core12.Core.exitCfg P12
  refine Run.step ?_ (Run.refl _)
  exact stepL (M := M) (q := 9) (q' := 12) (a := 0) (b := 1) rfl _ _

/-- A composite exit of the core reaches `C12` with the core's `j, s`. -/
theorem S_to_C12 {b a d c : ℕ} {j s : ℕ}
    (h : Run M (S b a d c) (core.exitCfg (j + 1) s B0 (Rcore a d c))) :
    Run M (S b a d c) (C12 j s a d c) := by
  refine Run.trans h ?_
  unfold Core12.Core.exitCfg C12
  have hstep : step M ⟨9, ⟨0, rep 1 (j + 1) (B0.cons 0), rep 1 (s + 1) ((Rcore a d c).cons 0)⟩⟩ =
      some ⟨12, ⟨1, rep 1 j (B0.cons 0), rep 1 (s + 2) ((Rcore a d c).cons 0)⟩⟩ := by
    have := stepL (M := M) (q := 9) (q' := 12) (a := 0) (b := 1) rfl
      (rep 1 (j + 1) (B0.cons 0)) (rep 1 (s + 1) ((Rcore a d c).cons 0))
    simpa [rep_succ] using this
  exact Run.step hstep (Run.refl _)

/-- On a composite candidate, the core's exit divisor `j + 2` is the largest proper divisor of
`b + 2`, and the exit reaches `C12 j s`. -/
theorem core_composite_data (b : ℕ) (hc : ¬ (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    ∃ j s, j + s = b ∧ 2 ≤ j + 2 ∧ j + 2 ≤ b + 1 ∧ (j + 2) ∣ (b + 2) ∧
      (∀ i, j + 2 < i → i ≤ b + 1 → ¬ i ∣ (b + 2)) ∧
      Run M (core.roundCfg 0 b 0 Lc R) (core.exitCfg (j + 1) s Lc R) := by
  obtain ⟨jt, hjt_le, hjt_dvd, hjt_max, hrun⟩ := core.test b Lc R
  have hjt_pos : 0 < jt := by
    by_contra h0
    have h0' : jt = 0 := by omega
    apply hc
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun k hk hkd => ?_⟩
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have := Nat.eq_zero_of_zero_dvd hkd
        omega
      · have hk1 : k = 1 := by omega
        exact hk1
    · exfalso
      subst h0'
      have hk1 : k - 1 + 1 = k := by omega
      exact hjt_max (k - 1) (by omega) (by omega) (by rw [hk1]; exact hkd)
  obtain ⟨j, rfl⟩ : ∃ j, jt = j + 1 := ⟨jt - 1, by omega⟩
  have hs : b + 1 - (j + 1) = b - j := by omega
  rw [hs] at hrun
  refine ⟨j, b - j, by omega, by omega, by omega, by simpa using hjt_dvd, ?_, hrun⟩
  intro i hi hle hdiv
  exact hjt_max (i - 1) (by omega) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hdiv)

/-- `13` sweeps over ones to the right. -/
theorem sweep13 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨13, Tape.mk' L (rep 1 k R)⟩ = some ⟨13, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 13) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `14` sweeps over ones to the right. -/
theorem sweep14 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨14, Tape.mk' L (rep 1 k R)⟩ = some ⟨14, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 14) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `15` sweeps over ones to the right. -/
theorem sweep15 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨15, Tape.mk' L (rep 1 k R)⟩ = some ⟨15, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 15) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- `16` sweeps over ones to the right. -/
theorem sweep16 (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨16, Tape.mk' L (rep 1 k R)⟩ = some ⟨16, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR (M := M) (q := 16) (a := 1) (b := 1) (fun L R => stepR rfl L R) k L R

/-- Left context after the `12`-step. -/
def L14 (b : ℕ) : ListBlank (Fin 2) :=
  (rep 1 (b + 3) (B0.cons 0)).cons 0

/-- Left context after scanning the `a`-block. -/
def L15 (b a : ℕ) : ListBlank (Fin 2) :=
  (rep 1 a (L14 b)).cons 0

/-- Left context after scanning the `d`-block. -/
def L16 (b a d : ℕ) : ListBlank (Fin 2) :=
  (rep 1 d (L15 b a)).cons 0

/-- State `16` on the cell after the `c`-block. -/
def q16cfg (b a d c : ℕ) : Cfg 52 2 :=
  ⟨16, ⟨0, rep 1 c (L16 b a d), B0⟩⟩

/-- From the prime exit, the scan reaches the end of the `c`-block. -/
theorem P12_to_q16 (b a d c : ℕ) : Run M (P12 b a d c) (q16cfg b a d c) := by
  unfold P12 q16cfg L16 L15 L14 Rcore
  -- `12` reads the left zero and moves to the block.
  refine Run.step (stepR (M := M) (q := 12) (q' := 13) (a := 0) (b := 0) rfl B0
    (rep 1 (b + 3) ((rep 1 a ((rep 1 d ((rep 1 c B0).cons 0)).cons 0)).cons 0))) ?_
  -- `13` crosses the block.
  refine Run.sweep (sweep13 (b + 3) (B0.cons 0)
    (((rep 1 a ((rep 1 d ((rep 1 c B0).cons 0)).cons 0)).cons 0))) ?_
  -- `13` reads the separator.
  refine Run.step (by
    simpa only [mk'_cons] using
      stepR (M := M) (q := 13) (q' := 14) (a := 0) (b := 0) rfl
        (rep 1 (b + 3) (B0.cons 0))
        (rep 1 a ((rep 1 d ((rep 1 c B0).cons 0)).cons 0))) ?_
  -- `14` crosses the `a` block.
  refine Run.sweep (sweep14 a ((rep 1 (b + 3) (B0.cons 0)).cons 0)
    ((rep 1 d ((rep 1 c B0).cons 0)).cons 0)) ?_
  refine Run.step (by
    simpa only [mk'_cons] using
      stepR (M := M) (q := 14) (q' := 15) (a := 0) (b := 0) rfl
        (rep 1 a ((rep 1 (b + 3) (B0.cons 0)).cons 0))
        (rep 1 d ((rep 1 c B0).cons 0))) ?_
  -- `15` crosses the `d` block.
  refine Run.sweep (sweep15 d ((rep 1 a ((rep 1 (b + 3) (B0.cons 0)).cons 0)).cons 0)
    ((rep 1 c B0).cons 0)) ?_
  refine Run.step (by
    simpa only [mk'_cons] using
      stepR (M := M) (q := 15) (q' := 16) (a := 0) (b := 0) rfl
        (rep 1 d ((rep 1 a ((rep 1 (b + 3) (B0.cons 0)).cons 0)).cons 0))
        (rep 1 c B0)) ?_
  -- `16` crosses the `c` block.
  exact Run.sweep (sweep16 c ((rep 1 d ((rep 1 a ((rep 1 (b + 3) (B0.cons 0)).cons 0)).cons 0)).cons 0)
    B0) (Run.refl _)

/-- `19` sweeps left over ones. -/
theorem sweep19L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨19, mkL (rep 1 k L) R⟩ = some ⟨19, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 19) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

/-- `20` sweeps left over ones. -/
theorem sweep20L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨20, mkL (rep 1 k L) R⟩ = some ⟨20, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 20) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

/-- `22` sweeps left over ones. -/
theorem sweep22L (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨22, mkL (rep 1 k L) R⟩ = some ⟨22, mkL L (rep 1 k R)⟩ :=
  sweepL (M := M) (q := 22) (a := 1) (b := 1) (fun L R => stepL rfl L R) k L R

theorem rep1_tail (k : ℕ) :
    rep 1 k (((B0.cons 0).cons 0).cons 1) = rep 1 (k + 1) B0 := by
  induction k with
  | zero => simp [rep_succ, rep_zero, B0_cons_zero]
  | succ k ih =>
    simp only [rep_succ]
    rw [ih]
    simp only [rep_succ]

/-- The `c`-block countdown: state `16` on the cell after the `c` block ends at state `19`
on the separator left of the block, with `max 1 (c-1)` ones left. -/
theorem c_countdown (Ltail : ListBlank (Fin 2)) (c : ℕ) (hc : 1 ≤ c) :
    Run M ⟨16, ⟨0, rep 1 c (Ltail.cons 0), B0⟩⟩
      ⟨19, ⟨0, Ltail, rep 1 (max 1 (c - 1)) B0⟩⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  subst hk
  cases k with
  | zero =>
    -- `c = 1`: erase the only cell, bounce, restore it.
    have h1 : step M ⟨16, ⟨0, rep 1 1 (Ltail.cons 0), B0⟩⟩ =
        some ⟨17, mkL (rep 1 1 (Ltail.cons 0)) (B0.cons 0)⟩ :=
      stepL (M := M) (q := 16) (q' := 17) (a := 0) (b := 0) rfl _ _
    refine Run.step h1 ?_
    have h2 : step M ⟨17, mkL (rep 1 1 (Ltail.cons 0)) (B0.cons 0)⟩ =
        some ⟨18, mkL (Ltail.cons 0) ((B0.cons 0).cons 0)⟩ := by
      simpa only [rep_succ, rep_zero, mkL_cons] using
        stepL (M := M) (q := 17) (q' := 18) (a := 1) (b := 0) rfl
          (Ltail.cons 0) (B0.cons 0)
    refine Run.step h2 ?_
    have h3 : step M ⟨18, mkL (Ltail.cons 0) ((B0.cons 0).cons 0)⟩ =
        some ⟨17, Tape.mk' (Ltail.cons 0) ((B0.cons 0).cons 0)⟩ := by
      simpa only [mkL_cons] using
        stepR (M := M) (q := 18) (q' := 17) (a := 0) (b := 0) rfl
          Ltail ((B0.cons 0).cons 0)
    refine Run.step h3 ?_
    have h4 : step M ⟨17, Tape.mk' (Ltail.cons 0) ((B0.cons 0).cons 0)⟩ =
        some ⟨19, ⟨0, Ltail, rep 1 1 B0⟩⟩ := by
      have hx := stepL (M := M) (q := 17) (q' := 19) (a := 0) (b := 1) rfl
        (Ltail.cons 0) (B0.cons 0)
      simpa only [mk'_cons, mk'_B0, mkL_cons, rep_succ, rep_zero, B0_cons_zero] using hx
    refine Run.step h4 ?_
    exact Run.refl _
  | succ k =>
    -- `c = k + 2 ≥ 2`: erase the last cell, return to the separator.
    let c := k + 2
    have h1 : step M ⟨16, ⟨0, rep 1 (k + 2) (Ltail.cons 0), B0⟩⟩ =
        some ⟨17, mkL (rep 1 (k + 2) (Ltail.cons 0)) (B0.cons 0)⟩ :=
      stepL (M := M) (q := 16) (q' := 17) (a := 0) (b := 0) rfl _ _
    refine Run.step h1 ?_
    have h2 : step M ⟨17, mkL (rep 1 (k + 2) (Ltail.cons 0)) (B0.cons 0)⟩ =
        some ⟨18, mkL (rep 1 (k + 1) (Ltail.cons 0)) ((B0.cons 0).cons 0)⟩ := by
      simpa only [rep_succ, mkL_cons] using
        stepL (M := M) (q := 17) (q' := 18) (a := 1) (b := 0) rfl
          (rep 1 (k + 1) (Ltail.cons 0)) (B0.cons 0)
    refine Run.step h2 ?_
    have h3 : step M ⟨18, mkL (rep 1 (k + 1) (Ltail.cons 0)) ((B0.cons 0).cons 0)⟩ =
        some ⟨19, mkL (rep 1 k (Ltail.cons 0)) (((B0.cons 0).cons 0).cons 1)⟩ := by
      simpa only [rep_succ, mkL_cons] using
        stepL (M := M) (q := 18) (q' := 19) (a := 1) (b := 1) rfl
          (rep 1 k (Ltail.cons 0)) ((B0.cons 0).cons 0)
    refine Run.step h3 ?_
    -- sweep left over the remaining `k` ones
    refine Run.sweep (sweep19L k (Ltail.cons 0) (((B0.cons 0).cons 0).cons 1)) ?_
    -- now at the separator with `k + 1` ones to the right
    have h4 : (⟨19, mkL (Ltail.cons 0) (rep 1 k (((B0.cons 0).cons 0).cons 1))⟩ :
        Cfg 52 2) = ⟨19, ⟨0, Ltail, rep 1 (k + 1) B0⟩⟩ := by
      simp only [mkL_cons, rep1_tail, rep_succ]
    rw [h4]
    exact Run.refl _

/-- The prime branch: a prime candidate with a nonempty `a` block advances the
stage, decrements `a`, extends `d`, and decrements the countdown. -/
theorem prime_macro {b a d c : ℕ} (hb : (b + 2).Prime) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Run M (S b a d c) (S (b + 1) (a - 1) (d + 1) (max 1 (c - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  let A14 := (rep 1 (b + 3) (B0.cons 0)).cons 0
  let A15 := (rep 1 (m + 1) A14).cons 0
  let A16 := (rep 1 d A15).cons 0
  let c' := max 1 (c - 1)
  have hpath : Run M (S b (m + 1) d c) ⟨19, ⟨0, rep 1 d A15, rep 1 c' B0⟩⟩ := by
    refine Run.trans (S_to_P12 hb) ?_
    refine Run.trans (P12_to_q16 b (m + 1) d c) ?_
    simpa [q16cfg, L16, L15, L14, A16, A15, A14, c'] using
      c_countdown (rep 1 d A15) c hc
  refine Run.trans hpath ?_
  -- `19` reads the separator and steps onto the last `d` cell
  have h19 : step M ⟨19, ⟨0, rep 1 d A15, rep 1 c' B0⟩⟩ =
      some ⟨20, mkL (rep 1 d A15) ((rep 1 c' B0).cons 0)⟩ :=
    stepL (M := M) (q := 19) (q' := 20) (a := 0) (b := 0) rfl
      (rep 1 d A15) (rep 1 c' B0)
  refine Run.step h19 ?_
  -- `20` sweeps the `d` block left
  refine Run.sweep (sweep20L d A15 ((rep 1 c' B0).cons 0)) ?_
  -- `20` reads the separator (`0`) and writes `1`, moving left
  have h20 : step M ⟨20, mkL A15 (rep 1 d ((rep 1 c' B0).cons 0))⟩ =
      some ⟨21, mkL (rep 1 (m + 1) A14) ((rep 1 d ((rep 1 c' B0).cons 0)).cons 1)⟩ := by
    simpa only [A15, mkL_cons] using
      stepL (M := M) (q := 20) (q' := 21) (a := 0) (b := 1) rfl
        (rep 1 (m + 1) A14) (rep 1 d ((rep 1 c' B0).cons 0))
  refine Run.step h20 ?_
  -- `21` reads the last `a` cell (`1`), erases it and moves left
  have h21 : step M ⟨21, mkL (rep 1 (m + 1) A14)
      ((rep 1 d ((rep 1 c' B0).cons 0)).cons 1)⟩ =
      some ⟨22, mkL (rep 1 m A14) (((rep 1 d ((rep 1 c' B0).cons 0)).cons 1).cons 0)⟩ := by
    simpa only [rep_succ, rep_zero, mkL_cons] using
      stepL (M := M) (q := 21) (q' := 22) (a := 1) (b := 0) rfl
        (rep 1 m A14) ((rep 1 d ((rep 1 c' B0).cons 0)).cons 1)
  refine Run.step h21 ?_
  -- `22` sweeps the remaining `m` ones left
  let Rq := (((rep 1 d ((rep 1 c' B0).cons 0)).cons 1).cons 0)
  refine Run.sweep (sweep22L m A14 Rq) ?_
  -- `22` erases the separator and enters the core at `1`
  have h22 : step M ⟨22, mkL A14 (rep 1 m Rq)⟩ =
      some ⟨1, mkL (rep 1 (b + 3) (B0.cons 0)) ((rep 1 m Rq).cons 0)⟩ := by
    simpa only [A14, Rq, rep_succ, rep_zero, mkL_cons, B0_cons_zero] using
      stepL (M := M) (q := 22) (q' := 1) (a := 0) (b := 0) rfl
        (rep 1 (b + 3) (B0.cons 0)) (rep 1 m Rq)
  refine Run.step h22 ?_
  -- the result is the next stage
  have hfinal : (⟨1, mkL (rep 1 (b + 3) (B0.cons 0)) ((rep 1 m Rq).cons 0)⟩ :
      Cfg 52 2) = S (b + 1) m (d + 1) c' := by
    simp only [S, core, Rcore, Rq, c', rep_succ, rep_zero, mkL_cons,
      B0_cons_zero, Core12.Core.roundCfg, Core12.Core.ctr]
  exact Run.eq hfinal

end ConjectureMachines.BrocardPrimes52
