/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Lemoine24

/-!
# Lemoine23

The 23-state binary Turing machine `lemoine_23` halts on the blank tape if and only if
Lemoine's conjecture is false: there exists an odd integer `n ≥ 7` that cannot be written as
`p + 2 * q` with `p` and `q` prime.

## Architecture

The proof works with `raw23`, obtained from `lemoine23` by the 3-cycle `perm23`
(`0 ↦ 10 ↦ 12 ↦ 0`), so that states `0..22` match the numbering of `Lemoine24.raw24`
(with `goldbach_21` counter kernel states `0..20`, left-block entry `21`, and divisor-step-2
state `22`). State `0` serves as the single-transition boot helper (`0(0) = 0L1` is hit once at
step `4` from the blank tape in state `12`; `0(1) = 1L14` copies `14(1)` in steady state), and
the old states `0` and `16` are merged into `16 = [0L13, 0L17]`.

1. **Pairs.** A candidate `(a, b)` with `a + b = n` is `0 1^(a+1) 0 1^(b+1) 0` with the head on
   the leftmost `1` in state `21`. Stage `n` starts at `(n - 1, 1)` and scans `a` downwards.
2. **Kernel.** Same counter-tape trial-division kernel as `lemoine_24` with divisor step `2`
   (state `22`): the left block tries `3, 5, 7, …` and passes iff it is an odd prime; the right
   block tries `4, 6, 8, …` and passes iff it is twice a prime. On failure, `5` scans right to the
   end of the block, bounces `5(0) → 0L4 → 4(1) → 1R22 → 22(0) → 0R5`, and crosses the right block
   if present before returning in `14` to the separator `0` to shift it one cell left.
3. **Outer loop.** A failed pair moves to `(a - 1, b + 1)`; a passing pair merges to `(n + 1, 1)`,
   the start of stage `n + 2`; `a = 0` and `a = 1` halt in state `21` reading `0`. Since `b = 1`
   occurs only at the start of an odd stage where `a` is even (`¬ LeftOK a`), `right_eval` is only
   ever called with `b ≥ 2`.
4. **Boot.** From the blank tape in state `12` (`0` in `lemoine_23`), the machine reaches `(6, 1)`
   (stage `7`) in 54 steps.
-/

@[expose] public section

namespace ConjectureMachines.Lemoine23

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open Goldbach21 (counterTape append_replicate_cons append_replicate_add NoFactorFrom IsPrime
  not_isPrime_zero not_isPrime_one)
open Lemoine25 (HasLemoinePair)
open Lemoine24 (LeftOK RightOK KP)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- 23-state Lemoine machine (`lemoine_23`). -/
abbrev lemoine23 : Machine 23 2 := Machines.lemoine23

/-- Internal copy of `lemoine23` matching `Lemoine24.raw24` state numbering (`0..22`). -/
def raw23 : Machine 23 2 := Machine.ofRows [
  [some (0, .left, 1), some (1, .left, 14)],
  [some (0, .right, 9), some (1, .right, 21)],
  [some (1, .right, 15), some (1, .left, 2)],
  [some (1, .left, 16), some (1, .right, 4)],
  [some (0, .left, 0), some (1, .right, 22)],
  [some (0, .left, 4), some (1, .right, 5)],
  [some (0, .right, 7), some (0, .left, 7)],
  [some (1, .left, 16), some (1, .left, 20)],
  [some (1, .right, 1), some (0, .left, 8)],
  [some (1, .right, 9), some (0, .right, 10)],
  [some (1, .right, 11), some (1, .right, 10)],
  [some (0, .left, 12), some (0, .left, 18)],
  [some (1, .left, 13), some (1, .left, 12)],
  [some (1, .left, 5), some (0, .left, 2)],
  [some (0, .left, 21), some (1, .left, 14)],
  [some (1, .right, 3), some (1, .right, 15)],
  [some (0, .left, 13), some (0, .left, 17)],
  [some (0, .right, 21), some (1, .left, 17)],
  [some (1, .left, 19), some (1, .left, 18)],
  [some (0, .left, 20), some (0, .left, 8)],
  [some (0, .right, 1), some (0, .left, 20)],
  [none, some (1, .right, 3)],
  [some (0, .right, 5), some (1, .right, 6)]
]

/-- Bijection mapping `raw23` state indices to `lemoine23` state indices (`0 ↦ 10 ↦ 12 ↦ 0`). -/
def perm23 (q : Fin 23) : Fin 23 :=
  if q = 0 then 10 else if q = 10 then 12 else if q = 12 then 0 else q

theorem transition_perm23 (q : Fin 23) (a : Fin 2) :
    lemoine23.transition (perm23 q) a =
      (raw23.transition q a).map fun t => (t.1, t.2.1, perm23 t.2.2) := by
  revert q a; decide

theorem step_perm23 (q : Fin 23) (T : Tape (Fin 2)) :
    step lemoine23 ⟨perm23 q, T⟩ =
      (step raw23 ⟨q, T⟩).map fun c => ⟨perm23 c.state, c.tape⟩ := by
  simp only [step, transition_perm23, Option.map_map]
  rcases raw23.transition q T.head with _ | ⟨a, d, q'⟩ <;> rfl

theorem respects_perm23 :
    Respects (step raw23) (step lemoine23)
      fun c₁ c₂ => c₂ = ⟨perm23 c₁.state, c₁.tape⟩ := by
  intro c₁ c₂ h
  subst h
  obtain ⟨q, T⟩ := c₁
  rcases e : step raw23 ⟨q, T⟩ with _ | c
  · simpa [step_perm23] using e
  · exact ⟨⟨perm23 c.state, c.tape⟩, rfl, Relation.TransGen.single (by simp [step_perm23, e])⟩

/-- Halting of `lemoine23` from state `0` equals halting of `raw23` from state `12`. -/
theorem halts_lemoine23_iff_raw23 :
    ConjectureMachines.Halts lemoine23 ↔ (eval (step raw23) ⟨12, default⟩).Dom := by
  have h0 : (⟨0, default⟩ : Cfg 23 2) = ⟨perm23 12, default⟩ := by simp [perm23]
  exact tr_eval_dom' respects_perm23 (a₁ := ⟨12, default⟩) (a₂ := ⟨0, default⟩) h0

/-! ### Steps, scans and reachability -/

private theorem nSteps_eval_dom {n : ℕ} {c c' : Cfg 23 2}
    (h : nSteps raw23 n c = some c') :
    (eval (step raw23) c).Dom ↔ (eval (step raw23) c').Dom := by
  rw [reaches_eval' (nSteps_reaches h)]

private theorem step_nSteps {n : ℕ} {c c₁ c₂ : Cfg 23 2}
    (h₁ : step raw23 c = some c₁) (h₂ : nSteps raw23 n c₁ = some c₂) :
    nSteps raw23 (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

private theorem sR {q q' : Fin 23} {a b : Fin 2}
    (h : raw23.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step raw23 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, h, Tape.mk', Tape.write, Tape.move]

private theorem sL {q q' : Fin 23} {a b : Fin 2}
    (h : raw23.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step raw23 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp [step, h, ErdosTernary15.Tape.mkL, Tape.mk', Tape.write, Tape.move]

private theorem sLL {q q' : Fin 23} {a b : Fin 2}
    (h : raw23.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step raw23 ⟨q, mkL (L.cons a) R⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp [step, h, ErdosTernary15.Tape.mkL, Tape.write, Tape.move]

private theorem sLR {q q' : Fin 23} {a b : Fin 2}
    (h : raw23.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step raw23 ⟨q, mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, h, ErdosTernary15.Tape.mkL, Tape.mk', Tape.write, Tape.move]

private theorem sLR_B0 {q q' : Fin 23} {b : Fin 2}
    (h : raw23.transition q 0 = some (b, .right, q')) (R : ListBlank (Fin 2)) :
    step raw23 ⟨q, mkL B0 R⟩ = some ⟨q', Tape.mk' (B0.cons b) R⟩ := by
  have h' := sLR h B0 R
  rw [B0_cons_zero] at h'
  exact h'

private theorem sL_B0 {q q' : Fin 23} {b : Fin 2}
    (h : raw23.transition q 0 = some (b, .left, q')) (L : ListBlank (Fin 2)) :
    step raw23 ⟨q, Tape.mk' L B0⟩ = some ⟨q', mkL L (B0.cons b)⟩ := by
  have h' := sL h L B0
  rw [B0_cons_zero] at h'
  exact h'

private theorem scanL {q : Fin 23} {a b : Fin 2}
    (h : raw23.transition q a = some (b, .left, q)) (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 k ⟨q, mkL (ListBlank.append (List.replicate k a) L) R⟩ =
      some ⟨q, mkL L (ListBlank.append (List.replicate k b) R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, sLL h]
    simp only [Option.bind_some]
    rw [ih (R.cons b), append_replicate_cons]

private theorem scanR {q : Fin 23} {a b : Fin 2}
    (h : raw23.transition q a = some (b, .right, q)) (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 k ⟨q, Tape.mk' L (ListBlank.append (List.replicate k a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate k b) L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, sR h]
    simp only [Option.bind_some]
    rw [ih (L.cons b), append_replicate_cons]

private theorem step_halt21 (L R : ListBlank (Fin 2)) :
    step raw23 ⟨21, Tape.mk' L (R.cons 0)⟩ = none := by
  rw [Goldbach21.Tape.mk'_cons]; rfl

private theorem mkL_cons_eq_mk' (L R : ListBlank (Fin 2)) (a : Fin 2) :
    mkL (L.cons a) R = Tape.mk' L (R.cons a) := by
  simp [ErdosTernary15.Tape.mkL, Tape.mk']

private def ReachPos (c₁ c₂ : Cfg 23 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps raw23 s c₁ = some c₂

private theorem reachPos_of {s : ℕ} {c₁ c₂ : Cfg 23 2} (hs : 1 ≤ s)
    (h : nSteps raw23 s c₁ = some c₂) : ReachPos c₁ c₂ := ⟨s, hs, h⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 23 2} (h₁ : ReachPos c₁ c₂)
    (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁; obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-! ### Kernel configurations -/

/-- State `6` about to try the divisor `k + 2` on a block of value `k + 3 + r`. -/
def cfg6 (k r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 23 2 :=
  ⟨6, Tape.mk' ((ListBlank.append (List.replicate (k + 2) 1) (L.cons 0)).cons 1)
    (ListBlank.append (List.replicate (r + 1) 1) (R.cons 0))⟩

/-- Counter phase of a round (state `9`). -/
def cfg9 (A B m r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 23 2 :=
  ⟨9, Tape.mk' (counterTape A B L)
    ((ListBlank.append (List.replicate (m + 1) 1)
      ((ListBlank.append (List.replicate r 1) (R.cons 0)).cons 0)).cons 1)⟩

/-- Passing exit: state `6` on the `0` just right of a block of value `p`. -/
def passExit (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 23 2 :=
  ⟨6, Tape.mk' (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)) (R.cons 0)⟩

/-- Failing exit: state `5` just past the `0` after a block of value `p` (after `22(0) → 0R5`). -/
def failExit (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 23 2 :=
  ⟨5, Tape.mk' ((ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)).cons 0) R⟩

/-! ### Kernel building blocks -/

private theorem k_9_to_11 (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + (m + 1))
      ⟨9, Tape.mk' L ((ListBlank.append (List.replicate m 1) (R.cons 0)).cons 1)⟩ =
      some ⟨11, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) R⟩ := by
  refine nSteps_bind_eq (step_one (sR (q := 9) (q' := 10) (a := 1) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanR (q := 10) (a := 1) (b := 1) rfl m _ _) ?_
  exact step_one (sR (q := 10) (q' := 11) (a := 0) (b := 1) rfl _ _)

private theorem k_11_one_to_19 (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + ((m + 1) + 1))
      ⟨11, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) (R.cons 1)⟩ =
      some ⟨19, mkL L ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ := by
  refine nSteps_bind_eq (step_one (sL (q := 11) (q' := 18) (a := 1) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 18) (a := 1) (b := 1) rfl (m + 1) _ _) ?_
  exact step_one (sLL (q := 18) (q' := 19) (a := 0) (b := 1) rfl _ _)

private theorem k_11_zero_to_13 (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + ((m + 1) + 1))
      ⟨11, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) (R.cons 0)⟩ =
      some ⟨13, mkL L ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ := by
  refine nSteps_bind_eq (step_one (sL (q := 11) (q' := 12) (a := 0) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 12) (a := 1) (b := 1) rfl (m + 1) _ _) ?_
  exact step_one (sLL (q := 12) (q' := 13) (a := 0) (b := 1) rfl _ _)

private theorem k_19_b0_to_9 (A : ℕ) (Lb R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + (A + (2 + A)))
      ⟨19, mkL (counterTape A 0 Lb) R⟩ =
      some ⟨9, Tape.mk' (counterTape 0 A Lb) R⟩ := by
  unfold counterTape
  simp only [List.replicate_zero, ListBlank.append]
  refine nSteps_bind_eq (step_one (sLL (q := 19) (q' := 20) (a := 0) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 20) (a := 1) (b := 0) rfl A _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq
    (step_nSteps (sLR (q := 20) (q' := 1) (a := 0) (b := 0) rfl _ _)
      (step_one (by
        rw [List.replicate_succ, ListBlank.append]
        exact sR (q := 1) (q' := 9) (a := 0) (b := 0) rfl _ _))) ?_
  exact scanR (q := 9) (a := 0) (b := 1) rfl A _ _

private theorem k_19_bsucc_to_9 (A b : ℕ) (Lb R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + (b + (2 + b)))
      ⟨19, mkL (counterTape A (b + 1) Lb) R⟩ =
      some ⟨9, Tape.mk' (counterTape (A + 1) b Lb) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (sLL (q := 19) (q' := 8) (a := 1) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 8) (a := 1) (b := 0) rfl b _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq
    (step_nSteps (sLR (q := 8) (q' := 1) (a := 0) (b := 1) rfl _ _)
      (step_one (by
        rw [List.replicate_succ, ListBlank.append]
        exact sR (q := 1) (q' := 9) (a := 0) (b := 0) rfl _ _))) ?_
  exact scanR (q := 9) (a := 0) (b := 1) rfl b _ _

private theorem k_13_bsucc_to_6 (A b : ℕ) (Lb R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + (b + (1 + (b + 4))))
      ⟨13, mkL (counterTape A (b + 1) Lb) (((R.cons 1).cons 1).cons 1)⟩ =
      some ⟨6, Tape.mk'
        ((ListBlank.append (List.replicate (A + b + 4) 1) (Lb.cons 0)).cons 1) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (sLL (q := 13) (q' := 2) (a := 1) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 2) (a := 1) (b := 1) rfl b _ _) ?_
  refine nSteps_bind_eq (step_one (sLR (q := 2) (q' := 15) (a := 0) (b := 1) rfl _ _)) ?_
  refine nSteps_bind_eq (scanR (q := 15) (a := 1) (b := 1) rfl b _ _) ?_
  have h_cnt : ListBlank.append (List.replicate b 1)
      ((ListBlank.append (List.replicate A 1) (Lb.cons 0)).cons 1) =
      ListBlank.append (List.replicate (A + b + 1) 1) (Lb.cons 0) := by
    rw [append_replicate_cons, append_replicate_add]
    have : b + 1 + A = A + b + 1 := by omega
    rw [this]
  rw [h_cnt]
  refine step_nSteps (sR (q := 15) (q' := 3) (a := 0) (b := 1) rfl _ _) ?_
  refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
  refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
  exact step_one (sR (q := 22) (q' := 6) (a := 1) (b := 1) rfl _ _)

private theorem k_13_bsucc_over (A b : ℕ) (Lb R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + (b + (1 + (b + 4))))
      ⟨13, mkL (counterTape A (b + 1) Lb) (((R.cons 0).cons 1).cons 1)⟩ =
      some (failExit (A + b + 3) Lb R) := by
  unfold counterTape failExit
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (sLL (q := 13) (q' := 2) (a := 1) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 2) (a := 1) (b := 1) rfl b _ _) ?_
  refine nSteps_bind_eq (step_one (sLR (q := 2) (q' := 15) (a := 0) (b := 1) rfl _ _)) ?_
  refine nSteps_bind_eq (scanR (q := 15) (a := 1) (b := 1) rfl b _ _) ?_
  have h_cnt : ListBlank.append (List.replicate b 1)
      ((ListBlank.append (List.replicate A 1) (Lb.cons 0)).cons 1) =
      ListBlank.append (List.replicate (A + b + 1) 1) (Lb.cons 0) := by
    rw [append_replicate_cons, append_replicate_add]
    have : b + 1 + A = A + b + 1 := by omega
    rw [this]
  rw [h_cnt]
  refine step_nSteps (sR (q := 15) (q' := 3) (a := 0) (b := 1) rfl _ _) ?_
  refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
  refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
  have h_len : A + b + 3 + 1 = A + b + 1 + 1 + 1 + 1 := by omega
  rw [h_len, List.replicate_succ, ListBlank.append, List.replicate_succ, ListBlank.append,
    List.replicate_succ, ListBlank.append]
  exact step_one (sR (q := 22) (q' := 5) (a := 0) (b := 0) rfl _ _)

private theorem bounce_5_to_fail (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 3
      ⟨5, Tape.mk' ((ListBlank.append (List.replicate (k + 1) 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨5, Tape.mk' (((ListBlank.append (List.replicate (k + 1) 1) L).cons 1).cons 0) R⟩ := by
  refine step_nSteps (sL (q := 5) (q' := 4) (a := 0) (b := 0) rfl _ _) ?_
  rw [mkL_cons_eq_mk']
  refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
  exact step_one (sR (q := 22) (q' := 5) (a := 0) (b := 0) rfl _ _)

private theorem k_13_b0_to_fail (A m : ℕ) (Lb R : ListBlank (Fin 2)) :
    nSteps raw23 (1 + ((m + 4) + 3))
      ⟨13, mkL (counterTape (A + 1) 0 Lb)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ =
      some (failExit (A + m + 3) Lb R) := by
  unfold counterTape failExit
  simp only [List.replicate_zero, ListBlank.append]
  refine nSteps_bind_eq (step_one (sLL (q := 13) (q' := 5) (a := 0) (b := 1) rfl _ _)) ?_
  rw [List.replicate_succ, ListBlank.append, mkL_cons_eq_mk']
  have h_r : (((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1).cons 1).cons 1 =
      ListBlank.append (List.replicate (m + 4) 1) (R.cons 0) := by
    rw [show m + 4 = m + 1 + 1 + 1 + 1 by omega]
    simp [List.replicate_succ, ListBlank.append]
  rw [h_r]
  refine nSteps_bind_eq (scanR (q := 5) (a := 1) (b := 1) rfl (m + 4) _ _) ?_
  rw [append_replicate_add]
  have h_eq : m + 4 + A = (A + m + 2) + 1 + 1 := by omega
  rw [h_eq, List.replicate_succ, ListBlank.append, List.replicate_succ, ListBlank.append]
  exact bounce_5_to_fail (A + m + 2) (Lb.cons 0) R

private theorem k_round_enter (k : ℕ) (Lb Rr : ListBlank (Fin 2)) :
    nSteps raw23 (2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + 1))))))
      ⟨6, Tape.mk' ((ListBlank.append (List.replicate (k + 2) 1) (Lb.cons 0)).cons 1)
        ((Rr.cons 1).cons 1)⟩ =
      some ⟨1, Tape.mk' ((Lb.cons 0).cons 1)
        (ListBlank.append (0 :: (List.replicate k 0 ++ [1])) ((Rr.cons 0).cons 1))⟩ := by
  refine nSteps_bind_eq
    (step_nSteps (sL (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _)
      (step_one (sLL (q := 7) (q' := 20) (a := 1) (b := 1) rfl _ _))) ?_
  refine nSteps_bind_eq (scanL (q := 20) (a := 1) (b := 0) rfl (k + 2) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (sLR (q := 20) (q' := 1) (a := 0) (b := 0) rfl _ _)
      (step_one (sR (q := 1) (q' := 9) (a := 0) (b := 0) rfl _ _))) ?_
  refine nSteps_bind_eq (scanR (q := 9) (a := 0) (b := 1) rfl (k + 1) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (sR (q := 9) (q' := 10) (a := 1) (b := 0) rfl _ _)
      (step_nSteps (sR (q := 10) (q' := 11) (a := 0) (b := 1) rfl _ _)
        (step_nSteps (sL (q := 11) (q' := 18) (a := 1) (b := 0) rfl _ _)
          (step_nSteps (sLL (q := 18) (q' := 18) (a := 1) (b := 1) rfl _ _)
            (step_nSteps (sLL (q := 18) (q' := 19) (a := 0) (b := 1) rfl _ _)
              (step_one (sLL (q := 19) (q' := 8) (a := 1) (b := 0) rfl _ _))))))) ?_
  refine nSteps_bind_eq (scanL (q := 8) (a := 1) (b := 0) rfl k _ _) ?_
  rw [append_replicate_cons, List.replicate_succ, ListBlank.append]
  apply step_one
  simpa [ListBlank.append_assoc] using
    sLR (q := 8) (q' := 1) (a := 0) (b := 1) rfl
      (Lb.cons 0) (ListBlank.append (0 :: List.replicate k 0) (((Rr.cons 0).cons 1).cons 1))

private theorem k_round_enter0 (k : ℕ) (Lb R : ListBlank (Fin 2)) :
    nSteps raw23 (2 + ((k + 2) + (2 + ((k + 1) + 2))))
      ⟨6, Tape.mk' ((ListBlank.append (List.replicate (k + 2) 1) (Lb.cons 0)).cons 1)
        ((R.cons 0).cons 1)⟩ =
      some ⟨11, Tape.mk' (ListBlank.append (List.replicate (0 + 1) 1)
        ((counterTape 0 (k + 1) Lb).cons 0)) (R.cons 0)⟩ := by
  refine nSteps_bind_eq
    (step_nSteps (sL (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _)
      (step_one (sLL (q := 7) (q' := 20) (a := 1) (b := 1) rfl _ _))) ?_
  refine nSteps_bind_eq (scanL (q := 20) (a := 1) (b := 0) rfl (k + 2) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (sLR (q := 20) (q' := 1) (a := 0) (b := 0) rfl _ _)
      (step_one (sR (q := 1) (q' := 9) (a := 0) (b := 0) rfl _ _))) ?_
  refine nSteps_bind_eq (scanR (q := 9) (a := 0) (b := 1) rfl (k + 1) _ _) ?_
  refine step_nSteps (sR (q := 9) (q' := 10) (a := 1) (b := 0) rfl _ _) ?_
  exact step_one (sR (q := 10) (q' := 11) (a := 0) (b := 1) rfl _ _)

private theorem cfg6_enter (k r' : ℕ) (L R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps raw23 s (cfg6 k (r' + 1) L R) = some (cfg9 1 k 0 r' L R) := by
  have h_rep : ListBlank.append (List.replicate (r' + 1 + 1) 1) (R.cons 0) =
      ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1).cons 1 := rfl
  unfold cfg6 cfg9
  rw [h_rep]
  have h1 := k_round_enter k L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  have h0_to_9 (L_b R_m : ListBlank (Fin 2)) :
      nSteps raw23 (1 + k)
        ⟨1, Tape.mk' ((L_b.cons 0).cons 1)
          (ListBlank.append (0 :: (List.replicate k 0 ++ [1])) R_m)⟩ =
        some ⟨9, Tape.mk' (counterTape 1 k L_b) (R_m.cons 1)⟩ := by
    rw [ListBlank.append, ListBlank.append_assoc, ListBlank.append, ListBlank.append]
    refine nSteps_bind_eq (step_one (sR (q := 1) (q' := 9) (a := 0) (b := 0) rfl _ _)) ?_
    exact scanR (q := 9) (a := 0) (b := 1) rfl k _ _
  have h := nSteps_bind_eq h1 (h0_to_9 L _)
  exact ⟨_, by omega, h⟩

private theorem cfg9_step_b0 (A m r' : ℕ) (L R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps raw23 s (cfg9 A 0 m (r' + 1) L R) = some (cfg9 0 A (m + 1) r' L R) := by
  have h := nSteps_bind_eq
    (k_9_to_11 (m + 1) (counterTape A 0 L)
      ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1))
    (nSteps_bind_eq
      (k_11_one_to_19 (m + 1) (counterTape A 0 L)
        (ListBlank.append (List.replicate r' 1) (R.cons 0)))
      (k_19_b0_to_9 A L ((ListBlank.append (List.replicate (m + 1 + 1) 1)
        ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 0)).cons 1)))
  exact ⟨_, by omega, h⟩

private theorem cfg9_step_bsucc (A b m r' : ℕ) (L R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps raw23 s (cfg9 A (b + 1) m (r' + 1) L R) = some (cfg9 (A + 1) b (m + 1) r' L R) := by
  have h := nSteps_bind_eq
    (k_9_to_11 (m + 1) (counterTape A (b + 1) L)
      ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1))
    (nSteps_bind_eq
      (k_11_one_to_19 (m + 1) (counterTape A (b + 1) L)
        (ListBlank.append (List.replicate r' 1) (R.cons 0)))
      (k_19_bsucc_to_9 A b L ((ListBlank.append (List.replicate (m + 1 + 1) 1)
        ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 0)).cons 1)))
  exact ⟨_, by omega, h⟩

private theorem cfg9_drain (k r A B m : ℕ) (L R : ListBlank (Fin 2))
    (hAB : A + B = k + 1) (hdvd : (k + 2) ∣ B + m + 2) :
    ∃ A' B', A' + B' = k + 1 ∧ (k + 2) ∣ B' + (m + r) + 2 ∧
      ∃ s, nSteps raw23 s (cfg9 A B m r L R) = some (cfg9 A' B' (m + r) 0 L R) := by
  induction r generalizing A B m with
  | zero =>
    exact ⟨A, B, hAB, by simpa using hdvd, 0, rfl⟩
  | succ r' ih =>
    cases B with
    | zero =>
      obtain ⟨s₁, _, hs₁⟩ := cfg9_step_b0 A m r' L R
      have hdvd' : (k + 2) ∣ A + (m + 1) + 2 := by
        have h_eq : A + (m + 1) + 2 = (0 + m + 2) + (k + 2) := by omega
        rw [h_eq]
        exact Nat.dvd_add_self_right.mpr hdvd
      obtain ⟨A', B', hAB', hdvd'', s₂, hs₂⟩ := ih 0 A (m + 1) (by omega) hdvd'
      have h_mr : m + 1 + r' = m + (r' + 1) := by omega
      rw [h_mr] at hdvd'' hs₂
      exact ⟨A', B', hAB', hdvd'', s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
    | succ b =>
      obtain ⟨s₁, _, hs₁⟩ := cfg9_step_bsucc A b m r' L R
      have hdvd' : (k + 2) ∣ b + (m + 1) + 2 := by
        have h_eq : b + (m + 1) + 2 = b + 1 + m + 2 := by omega
        rwa [h_eq]
      obtain ⟨A', B', hAB', hdvd'', s₂, hs₂⟩ := ih (A + 1) b (m + 1) (by omega) hdvd'
      have h_mr : m + 1 + r' = m + (r' + 1) := by omega
      rw [h_mr] at hdvd'' hs₂
      exact ⟨A', B', hAB', hdvd'', s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem cfg6_dvd (k r' : ℕ) (L R : ListBlank (Fin 2)) (hdvd : (k + 2) ∣ (k + 4 + r')) :
    ReachPos (cfg6 k (r' + 1) L R) (failExit (k + 4 + r') L R) := by
  obtain ⟨s₀, hs₀p, hs₀⟩ := cfg6_enter k r' L R
  obtain ⟨A', B', hAB', hdvd', s₁, hs₁⟩ := cfg9_drain k r' 1 k 0 L R (by omega) (by simp)
  simp only [Nat.zero_add] at hdvd' hs₁
  have hB0 : B' = 0 := by
    have h_eq1 : k + 4 + r' = (r' + 2) + (k + 2) := by omega
    have h_eq2 : B' + r' + 2 = B' + (r' + 2) := by omega
    rw [h_eq1, Nat.dvd_add_self_right] at hdvd
    rw [h_eq2] at hdvd'
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_left hdvd).mpr hdvd') (by omega)
  subst hB0
  have hA : A' = k + 1 := by omega
  subst hA
  have h_fin := nSteps_bind_eq (k_9_to_11 (r' + 1) (counterTape (k + 1) 0 L) (R.cons 0))
    (nSteps_bind_eq (k_11_zero_to_13 (r' + 1) (counterTape (k + 1) 0 L) R)
      (k_13_b0_to_fail k (r' + 1) L R))
  have h_p : k + (r' + 1) + 3 = k + 4 + r' := by omega
  rw [h_p] at h_fin
  exact reachPos_of (by omega) (nSteps_bind_eq hs₀ (nSteps_bind_eq hs₁ h_fin))

private theorem cfg6_ndvd (k r' : ℕ) (L R : ListBlank (Fin 2))
    (hdvd : ¬ (k + 2) ∣ (k + 4 + r')) :
    ReachPos (cfg6 k (r' + 1) L R)
      ⟨6, Tape.mk' ((ListBlank.append (List.replicate (k + 4) 1) (L.cons 0)).cons 1)
        (ListBlank.append (List.replicate r' 1) (R.cons 0))⟩ := by
  obtain ⟨s₀, hs₀p, hs₀⟩ := cfg6_enter k r' L R
  obtain ⟨A', B', hAB', hdvd', s₁, hs₁⟩ := cfg9_drain k r' 1 k 0 L R (by omega) (by simp)
  simp only [Nat.zero_add] at hdvd' hs₁
  cases B' with
  | zero =>
    exfalso
    apply hdvd
    have h_eq1 : k + 4 + r' = (r' + 2) + (k + 2) := by omega
    rw [h_eq1, Nat.dvd_add_self_right]
    simpa using hdvd'
  | succ b =>
    have h_fin := nSteps_bind_eq (k_9_to_11 (r' + 1) (counterTape A' (b + 1) L) (R.cons 0))
      (nSteps_bind_eq (k_11_zero_to_13 (r' + 1) (counterTape A' (b + 1) L) R)
        (k_13_bsucc_to_6 A' b L (ListBlank.append (List.replicate r' 1) (R.cons 0))))
    have h_k : A' + b + 4 = k + 4 := by omega
    rw [h_k] at h_fin
    exact reachPos_of (by omega) (nSteps_bind_eq hs₀ (nSteps_bind_eq hs₁ h_fin))

private theorem cfg6_zero (k : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (cfg6 k 0 L R) (failExit (k + 3) L R) := by
  have h := nSteps_bind_eq (k_round_enter0 k L R)
    (nSteps_bind_eq (k_11_zero_to_13 0 (counterTape 0 (k + 1) L) R)
      (k_13_bsucc_over 0 k L R))
  have h_eq : 0 + k + 3 = k + 3 := by omega
  rw [h_eq] at h
  exact reachPos_of (by omega) h

private theorem KP_zero (k : ℕ) : ¬ KP k 0 := fun h => by have := h.1; omega

private theorem KP_one (k : ℕ) (hd : ¬ (k + 2) ∣ (k + 4 + 0)) : KP k (0 + 1) := by
  refine ⟨rfl, fun j hj hdvd => ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact hd (by simpa using hdvd)

private theorem KP_step (k r : ℕ) (hd : ¬ (k + 2) ∣ (k + 4 + (r + 1))) :
    KP k (r + 1 + 1) ↔ KP (k + 2) r := by
  constructor
  · rintro ⟨hr, hj⟩
    refine ⟨by omega, fun j hj' hdvd => hj (j + 1) (by omega) ?_⟩
    have e1 : k + 2 + 2 * (j + 1) = k + 2 + 2 + 2 * j := by omega
    have e2 : k + 3 + (r + 1 + 1) = k + 2 + 3 + r := by omega
    rw [e1, e2]; exact hdvd
  · rintro ⟨hr, hj⟩
    refine ⟨by omega, fun j hj' hdvd => ?_⟩
    rcases j with _ | j
    · apply hd
      have e2 : k + 4 + (r + 1) = k + 3 + (r + 1 + 1) := by omega
      rw [e2]; simpa using hdvd
    · have e1 : k + 2 + 2 * (j + 1) = k + 2 + 2 + 2 * j := by omega
      have e2 : k + 3 + (r + 1 + 1) = k + 2 + 3 + r := by omega
      rw [e1, e2] at hdvd
      exact hj j (by omega) hdvd

private theorem cfg6_eval (r : ℕ) : ∀ k (L R : ListBlank (Fin 2)),
    (KP k r → ReachPos (cfg6 k r L R) (passExit (k + 3 + r) L R)) ∧
    (¬ KP k r → ReachPos (cfg6 k r L R) (failExit (k + 3 + r) L R)) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro k L R
  rcases r with _ | r'
  · exact ⟨fun h => absurd h (KP_zero k), fun _ => cfg6_zero k L R⟩
  · by_cases hdvd : (k + 2) ∣ (k + 4 + r')
    · have hnot : ¬ KP k (r' + 1) := fun h => h.2 0 (by omega) (by
        have e : k + 3 + (r' + 1) = k + 4 + r' := by omega
        rw [e]; simpa using hdvd)
      have e : k + 3 + (r' + 1) = k + 4 + r' := by omega
      rw [e]
      exact ⟨fun h => absurd h hnot, fun _ => cfg6_dvd k r' L R hdvd⟩
    · have hstep := cfg6_ndvd k r' L R hdvd
      rcases r' with _ | r''
      · have hKP := KP_one k hdvd
        have e : k + 3 + (0 + 1) = k + 4 := by omega
        rw [e]
        exact ⟨fun _ => hstep, fun h => absurd hKP h⟩
      · have hih := ih r'' (by omega) (k + 2) L R
        have hiff := KP_step k r'' hdvd
        have e : k + 3 + (r'' + 1 + 1) = k + 2 + 3 + r'' := by omega
        rw [e]
        have hstep' : ReachPos (cfg6 k (r'' + 1 + 1) L R) (cfg6 (k + 2) r'' L R) := hstep
        exact ⟨fun h => reachPos_trans hstep' (hih.1 (hiff.mp h)),
          fun h => reachPos_trans hstep' (hih.2 (fun h' => h (hiff.mpr h')))⟩

/-! ### Entries and what the two tests decide -/

/-- Head on the first `1` of a block of value `p` in state `q` (`21`: left test, `1`: right
test). -/
def entryCfg (q : Fin 23) (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 23 2 :=
  ⟨q, Tape.mk' (L.cons 0) (ListBlank.append (List.replicate (p + 1) 1) (R.cons 0))⟩

/-- Candidate pair `(a, b)`: `0 1^(a+1) 0 1^(b+1) 0` with the head on the first `1` in state
`21`. -/
def pairCfg (a b : ℕ) : Cfg 23 2 :=
  ⟨21, Tape.mk' B0 (ListBlank.append (List.replicate (a + 1) 1)
    ((ListBlank.append (List.replicate (b + 1) 1) B0).cons 0))⟩

/-- Start `(n - 1, 1)` of stage `n = 2 * w + 7`. -/
def stageCfg (w : ℕ) : Cfg 23 2 := pairCfg (2 * w + 6) 1

private theorem pairCfg_eq (a b : ℕ) :
    pairCfg a b = entryCfg 21 a B0 (ListBlank.append (List.replicate (b + 1) 1) B0) := by
  simp only [pairCfg, entryCfg, B0_cons_zero]

private theorem two_dvd_of_even_dvd {d n : ℕ} (hd : d % 2 = 0) (h : d ∣ n) : n % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨d / 2, by omega⟩ h)

private theorem KP_one_iff (r : ℕ) : KP 1 r ↔ LeftOK (r + 4) := by
  constructor
  · rintro ⟨hr, hj⟩
    refine ⟨by omega, by omega, fun d hd1 hd2 hdvd => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one d with he | he
    · have := two_dvd_of_even_dvd (d := d) he hdvd
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
      apply hj (e - 1) (by omega)
      have e1 : 1 + 2 + 2 * (e - 1) = 2 * e + 1 := by omega
      have e2 : 1 + 3 + r = r + 4 := by omega
      rw [e1, e2]; exact hdvd
  · rintro ⟨hodd, -, hnf⟩
    refine ⟨by omega, fun j hj hdvd => ?_⟩
    have e2 : 1 + 3 + r = r + 4 := by omega
    rw [e2] at hdvd
    exact hnf (1 + 2 + 2 * j) (by omega) (by omega) hdvd

private theorem KP_two_iff (r : ℕ) : KP 2 r ↔ RightOK (r + 5) := by
  constructor
  · rintro ⟨hr, hj⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s + 1 := ⟨r / 2, by omega⟩
    have hq : (2 * s + 1 + 5) / 2 = s + 3 := by omega
    refine ⟨by omega, ?_⟩
    rw [hq]
    refine ⟨by omega, fun d hd1 hd2 hdvd => ?_⟩
    apply hj (d - 2) (by omega)
    have e1 : 2 + 2 + 2 * (d - 2) = 2 * d := by omega
    have e2 : 2 + 3 + (2 * s + 1) = 2 * (s + 3) := by omega
    rw [e1, e2]
    exact Nat.mul_dvd_mul_left 2 hdvd
  · rintro ⟨heven, -, hnf⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s + 1 := ⟨r / 2, by omega⟩
    have hq : (2 * s + 1 + 5) / 2 = s + 3 := by omega
    rw [hq] at hnf
    refine ⟨by omega, fun j hj hdvd => ?_⟩
    have e1 : 2 + 2 + 2 * j = 2 * (2 + j) := by omega
    have e2 : 2 + 3 + (2 * s + 1) = 2 * (s + 3) := by omega
    rw [e1, e2] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    exact hnf (2 + j) (by omega) (by omega)
      ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hc, Nat.mul_assoc])⟩

private theorem entry_four_steps (r : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps raw23 4 ⟨21, Tape.mk' L (ListBlank.append (List.replicate (r + 4 + 1) 1) (R.cons 0))⟩ =
      some ⟨6, Tape.mk' ((((L.cons 1).cons 1).cons 1).cons 1)
        (ListBlank.append (List.replicate (r + 1) 1) (R.cons 0))⟩ := by
  have h_rep : ListBlank.append (List.replicate (r + 4 + 1) 1) (R.cons 0) =
      ((((ListBlank.append (List.replicate (r + 1) 1) (R.cons 0)).cons 1).cons 1).cons 1).cons 1 :=
    rfl
  rw [h_rep]
  refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
  refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
  refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
  exact step_one (sR (q := 22) (q' := 6) (a := 1) (b := 1) rfl _ _)

private theorem left_eval_ge2 (p : ℕ) (hp : 2 ≤ p) (L R : ListBlank (Fin 2)) :
    (LeftOK p → ReachPos (entryCfg 21 p L R) (passExit p L R)) ∧
    (¬ LeftOK p → ReachPos (entryCfg 21 p L R) (failExit p L R)) := by
  match p, hp with
  | 2, _ =>
    refine ⟨fun h => absurd h.1 (by decide), fun _ => reachPos_of (s := 4) (by omega) ?_⟩
    unfold entryCfg failExit
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
    exact step_one (sR (q := 22) (q' := 5) (a := 0) (b := 0) rfl _ _)
  | 3, _ =>
    have h3 : LeftOK 3 := by decide
    refine ⟨fun _ => reachPos_of (s := 4) (by omega) ?_, fun h => absurd h3 h⟩
    unfold entryCfg passExit
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
    exact step_one (sR (q := 22) (q' := 6) (a := 1) (b := 1) rfl _ _)
  | r + 4, _ =>
    have h4 : nSteps raw23 4 (entryCfg 21 (r + 4) L R) = some (cfg6 1 r L R) :=
      entry_four_steps r (L.cons 0) R
    have hev := cfg6_eval r 1 L R
    have e : 1 + 3 + r = r + 4 := by omega
    rw [e] at hev
    exact ⟨fun h => reachPos_trans (reachPos_of (by omega) h4) (hev.1 ((KP_one_iff r).mpr h)),
      fun h => reachPos_trans (reachPos_of (by omega) h4)
        (hev.2 (fun h' => h ((KP_one_iff r).mp h')))⟩

/-- Shared shift step: from state `21` on the last `1` of a block of `a + 2` ones followed by `0`
and `R'`, move the separator one cell left and return to state `21` at the start of `1^(a+1)`. -/
private theorem shift_back (a : ℕ) (R' : ListBlank (Fin 2)) :
    nSteps raw23 (1 + (1 + (1 + ((a + 1) + 1))))
      ⟨21, mkL (ListBlank.append (List.replicate (a + 2) 1) (B0.cons 0)) (R'.cons 0)⟩ =
      some ⟨21, Tape.mk' B0 (ListBlank.append (List.replicate (a + 1) 1)
        ((R'.cons 1).cons 0))⟩ := by
  have hl : ListBlank.append (List.replicate (a + 2) 1) (B0.cons 0) =
      (ListBlank.append (List.replicate (a + 1) 1) (B0.cons 0)).cons 1 := rfl
  rw [hl, mkL_cons_eq_mk']
  refine nSteps_bind_eq (step_one (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _)) ?_
  refine nSteps_bind_eq (step_one (sL (q := 3) (q' := 16) (a := 0) (b := 1) rfl _ _)) ?_
  refine nSteps_bind_eq (step_one (sLL (q := 16) (q' := 17) (a := 1) (b := 0) rfl _ _)) ?_
  refine nSteps_bind_eq (scanL (q := 17) (a := 1) (b := 1) rfl (a + 1) _ _) ?_
  exact step_one (sLR_B0 (q := 17) (q' := 21) (b := 0) rfl _)

/-- From `failExit b L B0` with `L` ending in `1^(a+2)` and `b ≥ 1`, scan back to the separator
and shift it one cell left to reach `pairCfg a (b + 1)`. -/
private theorem failExit_right_to_pair (a b : ℕ) (hb : 1 ≤ b) :
    ReachPos (failExit b (ListBlank.append (List.replicate (a + 2) 1) B0) B0)
      (pairCfg a (b + 1)) := by
  have h1 : nSteps raw23 (1 + (1 + (1 + (b + 1))))
      (failExit b (ListBlank.append (List.replicate (a + 2) 1) B0) B0) =
      some ⟨21, mkL (ListBlank.append (List.replicate (a + 2) 1) (B0.cons 0))
        ((ListBlank.append (List.replicate (b + 1) 1) B0).cons 0)⟩ := by
    unfold failExit
    refine nSteps_bind_eq (step_one (sL_B0 (q := 5) (q' := 4) (b := 0) rfl _)) ?_
    refine nSteps_bind_eq (step_one (sLL (q := 4) (q' := 0) (a := 0) (b := 0) rfl _ _)) ?_
    rw [List.replicate_succ, ListBlank.append]
    refine nSteps_bind_eq (step_one (sLL (q := 0) (q' := 14) (a := 1) (b := 1) rfl _ _)) ?_
    refine nSteps_bind_eq (scanL (q := 14) (a := 1) (b := 1) rfl b _ _) ?_
    rw [B0_cons_zero]
    have h_res : ListBlank.append (List.replicate b 1) ((B0.cons 0).cons 1) =
        ListBlank.append (List.replicate (b + 1) 1) B0 := by
      rw [append_replicate_cons, B0_cons_zero]
    rw [h_res]
    exact step_one (sLL (q := 14) (q' := 21) (a := 0) (b := 0) rfl _ _)
  have h2 := shift_back a (ListBlank.append (List.replicate (b + 1) 1) B0)
  have e : (⟨21, Tape.mk' B0 (ListBlank.append (List.replicate (a + 1) 1)
      (((ListBlank.append (List.replicate (b + 1) 1) B0).cons 1).cons 0))⟩ : Cfg 23 2) =
      pairCfg a (b + 1) := by
    simp only [pairCfg]; rfl
  rw [e] at h2
  exact reachPos_of (by omega) (nSteps_bind_eq h1 h2)

/-- From `failExit (a + 1) B0 (1^(b+1) 0)` (left block failed), cross the right block, bounce,
and shift the separator one cell left to reach `pairCfg a (b + 1)`. -/
private theorem failExit_left_to_pair (a b : ℕ) (hb : 1 ≤ b) :
    ReachPos (failExit (a + 1) B0 (ListBlank.append (List.replicate (b + 1) 1) B0))
      (pairCfg a (b + 1)) := by
  have h1 : nSteps raw23 ((b + 1) + 3)
      (failExit (a + 1) B0 (ListBlank.append (List.replicate (b + 1) 1) B0)) =
      some (failExit b (ListBlank.append (List.replicate (a + 2) 1) B0) B0) := by
    unfold failExit
    refine nSteps_bind_eq (scanR (q := 5) (a := 1) (b := 1) rfl (b + 1) _ _) ?_
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    exact bounce_5_to_fail b'
      ((ListBlank.append (List.replicate (a + 1 + 1) 1) (B0.cons 0)).cons 0) B0
  exact reachPos_trans (reachPos_of (by omega) h1) (failExit_right_to_pair a b hb)

private theorem right_eval_ge3 (p : ℕ) (hp : 3 ≤ p) (L R : ListBlank (Fin 2)) :
    (RightOK p → ReachPos (entryCfg 1 p L R) (passExit p L R)) ∧
    (¬ RightOK p → ReachPos (entryCfg 1 p L R) (failExit p L R)) := by
  match p, hp with
  | 3, _ =>
    refine ⟨fun h => absurd h.1 (by decide), fun _ => reachPos_of (s := 5) (by omega) ?_⟩
    unfold entryCfg failExit
    refine step_nSteps (sR (q := 1) (q' := 21) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
    exact step_one (sR (q := 22) (q' := 5) (a := 0) (b := 0) rfl _ _)
  | 4, _ =>
    have h4 : RightOK 4 := by decide
    refine ⟨fun _ => reachPos_of (s := 5) (by omega) ?_, fun h => absurd h4 h⟩
    unfold entryCfg passExit
    refine step_nSteps (sR (q := 1) (q' := 21) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 4) (q' := 22) (a := 1) (b := 1) rfl _ _) ?_
    exact step_one (sR (q := 22) (q' := 6) (a := 1) (b := 1) rfl _ _)
  | r + 5, _ =>
    have h5 : nSteps raw23 5 (entryCfg 1 (r + 5) L R) = some (cfg6 2 r L R) :=
      step_nSteps (sR (q := 1) (q' := 21) (a := 1) (b := 1) rfl _ _)
        (entry_four_steps r ((L.cons 0).cons 1) R)
    have hev := cfg6_eval r 2 L R
    have e : 2 + 3 + r = r + 5 := by omega
    rw [e] at hev
    exact ⟨fun h => reachPos_trans (reachPos_of (by omega) h5) (hev.1 ((KP_two_iff r).mpr h)),
      fun h => reachPos_trans (reachPos_of (by omega) h5)
        (hev.2 (fun h' => h ((KP_two_iff r).mp h')))⟩

/-- Direct right-failure for `b = 2`: `4(0) → 0L0 → 0(1) → 1L14 → 14(1)² → 14(0) → 0L21`, then
`shift_back`. -/
private theorem right_fail_two (a : ℕ) :
    ReachPos (entryCfg 1 2 (ListBlank.append (List.replicate (a + 2) 1) B0) B0)
      (pairCfg a 3) := by
  have h1 : nSteps raw23 8
      (entryCfg 1 2 (ListBlank.append (List.replicate (a + 2) 1) B0) B0) =
      some ⟨21, mkL (ListBlank.append (List.replicate (a + 2) 1) (B0.cons 0))
        ((ListBlank.append (List.replicate 3 1) B0).cons 0)⟩ := by
    unfold entryCfg
    refine step_nSteps (sR (q := 1) (q' := 21) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sL (q := 4) (q' := 0) (a := 0) (b := 0) rfl _ _) ?_
    refine step_nSteps (sLL (q := 0) (q' := 14) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sLL (q := 14) (q' := 14) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sLL (q := 14) (q' := 14) (a := 1) (b := 1) rfl _ _) ?_
    rw [B0_cons_zero]
    exact step_one (sLL (q := 14) (q' := 21) (a := 0) (b := 0) rfl _ _)
  have h2 := shift_back a (ListBlank.append (List.replicate 3 1) B0)
  have e : (⟨21, Tape.mk' B0 (ListBlank.append (List.replicate (a + 1) 1)
      (((ListBlank.append (List.replicate 3 1) B0).cons 1).cons 0))⟩ : Cfg 23 2) =
      pairCfg a 3 := by
    simp only [pairCfg]; rfl
  rw [e] at h2
  exact reachPos_of (by omega) (nSteps_bind_eq h1 h2)

/-- After a passing left test: enter the right block. -/
private theorem left_pass (a b : ℕ) :
    ReachPos (passExit a B0 (ListBlank.append (List.replicate (b + 1) 1) B0))
      (entryCfg 1 b (ListBlank.append (List.replicate (a + 1) 1) B0) B0) := by
  have h : nSteps raw23 3
      (passExit a B0 (ListBlank.append (List.replicate (b + 1) 1) B0)) =
      some ⟨1, Tape.mk' ((ListBlank.append (List.replicate (a + 1) 1) (B0.cons 0)).cons 0)
        ((ListBlank.append (List.replicate b 1) B0).cons 1)⟩ := by
    unfold passExit
    refine step_nSteps (sR (q := 6) (q' := 7) (a := 0) (b := 0) rfl _ _) ?_
    refine step_nSteps (sL (q := 7) (q' := 20) (a := 1) (b := 1) rfl _ _) ?_
    exact step_one (sLR (q := 20) (q' := 1) (a := 0) (b := 0) rfl _ _)
  have e : (⟨1, Tape.mk' ((ListBlank.append (List.replicate (a + 1) 1) (B0.cons 0)).cons 0)
        ((ListBlank.append (List.replicate b 1) B0).cons 1)⟩ : Cfg 23 2) =
      entryCfg 1 b (ListBlank.append (List.replicate (a + 1) 1) B0) B0 := by
    unfold entryCfg
    rw [B0_cons_zero]
    rfl
  rw [e] at h
  exact reachPos_of (by omega) h

/-- After a passing right test: merge the two blocks and shift the end separator left to reach
`pairCfg (a + b + 1) 1`. -/
private theorem right_pass (a b : ℕ) :
    ReachPos (passExit b (ListBlank.append (List.replicate (a + 1) 1) B0) B0)
      (pairCfg (a + b + 1) 1) := by
  have h : nSteps raw23
      (1 + (1 + (1 + (1 + (b + (1 + (b + (1 + (1 + (1 + ((a + b + 2) + 1)))))))))))
      (passExit b (ListBlank.append (List.replicate (a + 1) 1) B0) B0) =
      some (pairCfg (a + b + 1) 1) := by
    unfold passExit pairCfg
    refine nSteps_bind_eq (step_one (sR (q := 6) (q' := 7) (a := 0) (b := 0) rfl _ _)) ?_
    refine nSteps_bind_eq (step_one (sL_B0 (q := 7) (q' := 16) (b := 1) rfl _)) ?_
    refine nSteps_bind_eq (step_one (sLL (q := 16) (q' := 13) (a := 0) (b := 0) rfl _ _)) ?_
    refine nSteps_bind_eq (step_one (sLL (q := 13) (q' := 2) (a := 1) (b := 0) rfl _ _)) ?_
    refine nSteps_bind_eq (scanL (q := 2) (a := 1) (b := 1) rfl b _ _) ?_
    refine nSteps_bind_eq (step_one (sLR (q := 2) (q' := 15) (a := 0) (b := 1) rfl _ _)) ?_
    refine nSteps_bind_eq (scanR (q := 15) (a := 1) (b := 1) rfl b _ _) ?_
    refine nSteps_bind_eq (step_one (sR (q := 15) (q' := 3) (a := 0) (b := 1) rfl _ _)) ?_
    refine nSteps_bind_eq (step_one (sL (q := 3) (q' := 16) (a := 0) (b := 1) rfl _ _)) ?_
    have hL : (ListBlank.append (List.replicate b 1)
        ((ListBlank.append (List.replicate (a + 1) 1) B0).cons 1)).cons 1 =
        (ListBlank.append (List.replicate (a + b + 2) 1) B0).cons 1 := by
      rw [append_replicate_cons, append_replicate_add,
        show b + 1 + (a + 1) = a + b + 2 by omega]
    rw [hL]
    refine nSteps_bind_eq (step_one (sLL (q := 16) (q' := 17) (a := 1) (b := 0) rfl _ _)) ?_
    refine nSteps_bind_eq (scanL (q := 17) (a := 1) (b := 1) rfl (a + b + 2) _ _) ?_
    exact step_one (sLR_B0 (q := 17) (q' := 21) (b := 0) rfl _)
  exact reachPos_of (by omega) h

/-! ### Pair transitions -/

private theorem pair_left_fail (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ¬ LeftOK (a + 1)) :
    ReachPos (pairCfg (a + 1) b) (pairCfg a (b + 1)) := by
  rw [pairCfg_eq]
  exact reachPos_trans ((left_eval_ge2 (a + 1) (by omega) B0 _).2 h)
    (failExit_left_to_pair a b hb)

private theorem pair_right_fail (a b : ℕ) (hb : 2 ≤ b) (hl : LeftOK (a + 1))
    (hr : ¬ RightOK b) : ReachPos (pairCfg (a + 1) b) (pairCfg a (b + 1)) := by
  rw [pairCfg_eq]
  rcases Nat.eq_or_lt_of_le hb with rfl | hgt
  · exact reachPos_trans ((left_eval_ge2 (a + 1) (by have := hl.2.1; omega) B0 _).1 hl)
      (reachPos_trans (left_pass (a + 1) 2) (right_fail_two a))
  · exact reachPos_trans ((left_eval_ge2 (a + 1) (by have := hl.2.1; omega) B0 _).1 hl)
      (reachPos_trans (left_pass (a + 1) b)
        (reachPos_trans ((right_eval_ge3 b (by omega) _ B0).2 hr)
          (failExit_right_to_pair a b (by omega))))

private theorem pair_pass (a b : ℕ) (_hb : 2 ≤ b) (hl : LeftOK a) (hr : RightOK b) :
    ReachPos (pairCfg a b) (pairCfg (a + b + 1) 1) := by
  rw [pairCfg_eq]
  have hb3 : 3 ≤ b := by have := hr.1; have := hr.2.1; omega
  exact reachPos_trans ((left_eval_ge2 a (by have := hl.2.1; omega) B0 _).1 hl)
    (reachPos_trans (left_pass a b)
      (reachPos_trans ((right_eval_ge3 b hb3 _ B0).1 hr) (right_pass a b)))

private theorem pair_zero_halts (b : ℕ) :
    ∃ s c, nSteps raw23 s (pairCfg 0 b) = some c ∧ step raw23 c = none := by
  rw [pairCfg_eq]
  have h : nSteps raw23 4 (entryCfg 21 0 B0 (ListBlank.append (List.replicate (b + 1) 1) B0)) =
      some ⟨21, Tape.mk' B0
        (((ListBlank.append (List.replicate (b + 1) 1) B0).cons 1).cons 0)⟩ := by
    unfold entryCfg
    rw [B0_cons_zero]
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sL (q := 3) (q' := 16) (a := 0) (b := 1) rfl _ _) ?_
    refine step_nSteps (sLL (q := 16) (q' := 17) (a := 1) (b := 0) rfl _ _) ?_
    have h4 := step_one (sLR_B0 (q := 17) (q' := 21) (b := 0) rfl
      (((ListBlank.append (List.replicate (b + 1) 1) B0).cons 1).cons 0))
    simpa [B0_cons_zero] using h4
  exact ⟨4, _, h, step_halt21 _ _⟩

private theorem pair_one_halts (b : ℕ) :
    ∃ s c, nSteps raw23 s (pairCfg 1 b) = some c ∧ step raw23 c = none := by
  rw [pairCfg_eq]
  have h : nSteps raw23 6 (entryCfg 21 1 B0 (ListBlank.append (List.replicate (b + 1) 1) B0)) =
      some ⟨21, mkL B0
        (((((ListBlank.append (List.replicate (b + 1) 1) B0).cons 0).cons 1).cons 1).cons 0)⟩ := by
    unfold entryCfg
    rw [B0_cons_zero]
    refine step_nSteps (sR (q := 21) (q' := 3) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sR (q := 3) (q' := 4) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sL (q := 4) (q' := 0) (a := 0) (b := 0) rfl _ _) ?_
    refine step_nSteps (sLL (q := 0) (q' := 14) (a := 1) (b := 1) rfl _ _) ?_
    refine step_nSteps (sLL (q := 14) (q' := 14) (a := 1) (b := 1) rfl _ _) ?_
    conv_lhs => rw [← B0_cons_zero]
    exact step_one (sLL (q := 14) (q' := 21) (a := 0) (b := 0) rfl _ _)
  have hhalt : step raw23
      ⟨21, mkL B0
        (((((ListBlank.append (List.replicate (b + 1) 1) B0).cons 0).cons 1).cons 1).cons 0)⟩ =
      none := by
    let R := (((ListBlank.append (List.replicate (b + 1) 1) B0).cons 0).cons 1).cons 1
    change step raw23 ⟨21, mkL B0 (R.cons 0)⟩ = none
    rw [show mkL B0 (R.cons 0) = Tape.mk' B0 ((R.cons 0).cons 0) by
      rw [← mkL_cons_eq_mk']
      exact congrArg (fun x => mkL x _) B0_cons_zero.symm]
    exact step_halt21 _ _
  exact ⟨6, _, h, hhalt⟩

/-! ### Stages -/

private theorem search (w : ℕ) :
    ∀ a b : ℕ, a + b = 2 * w + 7 → 1 ≤ b → (b = 1 → a % 2 = 0) →
      (∀ a', a < a' → a' < 2 * w + 7 → ¬ (LeftOK a' ∧ RightOK (2 * w + 7 - a'))) →
      (HasLemoinePair (2 * w + 7) → ReachPos (pairCfg a b) (stageCfg (w + 1))) ∧
      (¬ HasLemoinePair (2 * w + 7) →
        ∃ s c, nSteps raw23 s (pairCfg a b) = some c ∧ step raw23 c = none) := by
  intro a
  induction a with
  | zero =>
    intro b hab hb _ hinv
    refine ⟨fun ⟨p, q, hp, hq, heq⟩ => ?_, fun _ => pair_zero_halts b⟩
    exfalso
    have hp2 := hp.1
    have hq2 := hq.1
    apply hinv p (by omega) (by omega)
    have h2q : 2 * w + 7 - p = 2 * q := by omega
    rw [h2q]
    refine ⟨⟨by omega, hp⟩, by omega, ?_⟩
    rwa [show 2 * q / 2 = q by omega]
  | succ a ih =>
    intro b hab hb hbeven hinv
    cases a with
    | zero =>
      refine ⟨fun ⟨p, q, hp, hq, heq⟩ => ?_, fun _ => pair_one_halts b⟩
      exfalso
      have hp2 := hp.1
      have hq2 := hq.1
      apply hinv p (by omega) (by omega)
      have h2q : 2 * w + 7 - p = 2 * q := by omega
      rw [h2q]
      refine ⟨⟨by omega, hp⟩, by omega, ?_⟩
      rwa [show 2 * q / 2 = q by omega]
    | succ a' =>
      by_cases hl : LeftOK (a' + 2)
      · have hb2 : 2 ≤ b := by
          rcases Nat.eq_or_lt_of_le hb with rfl | hlt
          · have := hbeven rfl; have := hl.1; omega
          · omega
        by_cases hr : RightOK b
        · have hpair : HasLemoinePair (2 * w + 7) := by
            refine ⟨a' + 2, b / 2, hl.2, hr.2, ?_⟩
            have := hr.1
            omega
          refine ⟨fun _ => ?_, fun hno => absurd hpair hno⟩
          have h := pair_pass (a' + 2) b hb2 hl hr
          have e : pairCfg (a' + 2 + b + 1) 1 = stageCfg (w + 1) := by
            unfold stageCfg; congr 1; omega
          rwa [e] at h
        · have hstep := pair_right_fail (a' + 1) b hb2 hl hr
          have hinv' : ∀ x, a' + 1 < x → x < 2 * w + 7 →
              ¬ (LeftOK x ∧ RightOK (2 * w + 7 - x)) := by
            intro x h1 h2 hok
            rcases Nat.eq_or_lt_of_le (show a' + 2 ≤ x by omega) with rfl | hlt
            · exact hr (by rw [show b = 2 * w + 7 - (a' + 2) by omega]; exact hok.2)
            · exact hinv x hlt h2 hok
          have hrec := ih (b + 1) (by omega) (by omega) (by omega) hinv'
          exact ⟨fun hok => reachPos_trans hstep (hrec.1 hok), fun hno => by
            obtain ⟨s₂, c, hs₂, hc⟩ := hrec.2 hno
            obtain ⟨s₁, _, hs₁⟩ := hstep
            exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hc⟩⟩
      · have hstep := pair_left_fail (a' + 1) b (by omega) hb hl
        have hinv' : ∀ x, a' + 1 < x → x < 2 * w + 7 →
            ¬ (LeftOK x ∧ RightOK (2 * w + 7 - x)) := by
          intro x h1 h2 hok
          rcases Nat.eq_or_lt_of_le (show a' + 2 ≤ x by omega) with rfl | hlt
          · exact hl hok.1
          · exact hinv x hlt h2 hok
        have hrec := ih (b + 1) (by omega) (by omega) (by omega) hinv'
        exact ⟨fun hok => reachPos_trans hstep (hrec.1 hok), fun hno => by
          obtain ⟨s₂, c, hs₂, hc⟩ := hrec.2 hno
          obtain ⟨s₁, _, hs₁⟩ := hstep
          exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hc⟩⟩

private theorem stage_advance (w : ℕ) (h : HasLemoinePair (2 * w + 7)) :
    ReachPos (stageCfg w) (stageCfg (w + 1)) := by
  unfold stageCfg
  exact (search w (2 * w + 6) 1 (by omega) le_rfl (fun _ => by omega)
    (fun a' h1 h2 => by omega)).1 h

private theorem stage_halt (w : ℕ) (h : ¬ HasLemoinePair (2 * w + 7)) :
    ∃ s c, nSteps raw23 s (stageCfg w) = some c ∧ step raw23 c = none := by
  unfold stageCfg
  exact (search w (2 * w + 6) 1 (by omega) le_rfl (fun _ => by omega)
    (fun a' h1 h2 => by omega)).2 h

private theorem counterexample_or_all_stages (N : ℕ) :
    (∃ w : ℕ, ¬ HasLemoinePair (2 * w + 7)) ∨ ∀ w < N, HasLemoinePair (2 * w + 7) := by
  induction N with
  | zero => exact Or.inr fun w hw => absurd hw (Nat.not_lt_zero w)
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · exact if hN : HasLemoinePair (2 * N + 7) then
        Or.inr fun w hw => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
          · exact hall w hw'
          · exact hN
      else
        Or.inl ⟨N, hN⟩

private theorem stage_iter_bounded (N : ℕ) (hall : ∀ w < N, HasLemoinePair (2 * w + 7)) :
    ∃ s, N ≤ s ∧ nSteps raw23 s (stageCfg 0) = some (stageCfg N) := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, hNs, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨s₂, hs₂p, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem stage_reach_or_halt (w : ℕ) :
    (∃ s, nSteps raw23 s (stageCfg 0) = some (stageCfg w)) ∨
    (∃ s c, nSteps raw23 s (stageCfg 0) = some c ∧ step raw23 c = none) := by
  induction w with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ w ih =>
    rcases ih with ⟨s₁, hs₁⟩ | hhalt
    · exact if hw : HasLemoinePair (2 * w + 7) then
        let ⟨s₂, _, hs₂⟩ := stage_advance w hw
        Or.inl ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
      else
        let ⟨s₂, c, hs₂, hnone⟩ := stage_halt w hw
        Or.inr ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
    · exact Or.inr hhalt

/-! ### Boot and main theorem -/

/-- From the blank tape in state `12`, `raw23` reaches `(6, 1)`, the start of stage `7`. -/
private theorem boot_54 : nSteps raw23 54 ⟨12, default⟩ = some (stageCfg 0) := by
  have h : nSteps raw23 54 ⟨12, default⟩ =
      some ⟨21, ⟨1, ListBlank.mk ([] ++ List.replicate 1 0),
        ListBlank.mk [1, 1, 1, 1, 1, 1, 0, 1, 1]⟩⟩ := rfl
  rw [h, Goldbach21.mk_append_replicate_zero]
  rfl

/-- Constructive equivalence: `lemoine_23` halts on the blank tape if and only if some odd
integer `n = 2 * w + 7` has no representation `p + 2 * q` with `IsPrime p` and `IsPrime q`. -/
theorem halts_lemoine23_iff :
    ConjectureMachines.Halts lemoine23 ↔ ∃ w : ℕ, ¬ HasLemoinePair (2 * w + 7) := by
  rw [halts_lemoine23_iff_raw23, nSteps_eval_dom boot_54]
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases counterexample_or_all_stages (k + 1) with hce | hall
    · exact hce
    · obtain ⟨s, hks, hs⟩ := stage_iter_bounded (k + 1) hall
      have h_eq_none := nSteps_eq_none_of_step_none s hk hnone (by omega)
      rw [h_eq_none] at hs
      cases hs
  · rintro ⟨w, hw⟩
    have h_halt : ∃ s c, nSteps raw23 s (stageCfg 0) = some c ∧ step raw23 c = none := by
      rcases stage_reach_or_halt w with ⟨s₁, hs₁⟩ | hhalt
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt w hw
        exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
      · exact hhalt
    obtain ⟨s, c, hs, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

/-- 24-state Lemoine reference machine (`lemoine_24`). -/
abbrev reference : BundledMachine 2 := Machines.lemoine24.bundle

/-- 23-state Lemoine candidate machine (`lemoine_23`). -/
abbrev candidate : BundledMachine 2 := Machines.lemoine23.bundle

/-- The 23-state candidate machine halts on the blank tape if and only if the 24-state reference
machine `lemoine_24` does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_lemoine23_iff.trans Lemoine24.halts_lemoine24_iff.symm

/-- The candidate has 1 fewer state than the 24-state reference (`23 < 24`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by decide

end ConjectureMachines.Lemoine23
