/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# OddPerfect24

The 24-state Turing machine `odd_perfect_24` halts on the blank tape if and only if an odd
perfect number exists.

## Provenance and Attribution

The machine was found by GPT 6.2 Astra and published by Pascal Ochem (November 2026;
`https://www.lirmm.fr/~ochem/opn/opn24.py`), together with a Lean proof
(`https://www.lirmm.fr/~ochem/opn/OddPerfect24.lean`); it is listed on the Cryptids page of
the bbchallenge wiki. Adam R Sophie has another Lean proof of it
(`adamrsophie/OddPerfectNumber`). The proofs in this file are by Daniel Veljjanoski, with
Claude (Anthropic) as assistant (November 2026), first published in
`veljjanoski/odd-perfect-machine`. The tape and step helpers (`B0` to `stepL`) and the last
steps of `halts_iff_exists_sig` follow `Cryptids/ErdosTernary15.lean`.

## Machine Layout

States `0`–`23` of the table are `A`–`X`; `A` is the start state. The machine tests the odd
numbers `N = 5, 7, 9, …` in turn, each by the trials `m = 2, …, N`. At the start of trial `m`
the tape is `1^s 0 1^r 0 1^a 0 F`: a budget `1^s 0 1^r` with `s + r = N`, where `s` is `1` plus
the sum of the divisors `d` of `N` with `2 ≤ d < m`; a block `1^a` with `a + m = N`; and a field
`F = 0 1^(m - 1)` of `m` cells, whose `0` is the hole.

* Walk (`T`, `B`–`H`): for each cell of `1^a` the hole moves one cell to the right, or from the
  last cell of `F` back to the first, so it ends on the first cell exactly when `m ∣ a`, i.e.
  when `m ∣ N`.
* Choice (`I`, `J`): if the hole is not on the first cell, `J` fills it, and `S`, `A` move the
  separator one cell to the left: `1^a` loses its last cell and the old separator is the hole of
  trial `m + 1`.
* Charge (`K`–`S`): if `m ∣ N`, `m` units pass from `1^r` to `1^s`, one for each cell of `F`,
  while the hole moves along `F`; then `S`, `A` start trial `m + 1`.
* Failed charge (`U`, `V`, `W`, `X`): a unit that finds `1^r` empty ends the trials of `N`. If
  `1^a` is empty (`m = N`) and the failed unit is the first of the charge, then `s = N`: the
  divisors of `N` below `N` add up to `N`, and `V` reads `0`, the one undefined cell. Otherwise
  `N` is not perfect: `V` (if `1^a` is empty) or `W` (if not), then `X` and the restart (`K`–`S`,
  then `A`, `O`–`S`, `A`) write the start tape of `N + 2`.
* Start: from the blank tape the machine reaches the first trial of `N = 5` after 125 steps.

## Proof Outline

`start` runs the first 125 steps by `rfl`. `walk_all` (from `walk_mid` and `walk_wrap`) is the
walk, `choice_next` and `choice_charge` the choice, `charge_full` and `charge_part` (from the
single units) the charge, and `fail_halt`, `fail_v`, `fail_a` and `restart` the failed charge.
`trials` chains the trials of one `N`, with `sig N m` the spent budget at trial `m`, and `number`
gives the outcome for `N`: a halt if `sig N N = N`, else the first trial of `N + 2`. `reach`
iterates over `N = 5, 7, …`, and `halts_iff_exists_sig` is the halting equivalence
`Halts oddPerfect24 ↔ ∃ n, Odd n ∧ sig n n = n` (`1` and `3` fail the test). It uses only
`propext` and `Quot.sound`: `sig` is defined by recursion, not as a `Finset` sum, because `Finset`
intervals of `ℕ` depend on `Classical.choice` (through `Nat.instLocallyFiniteOrder`), and so does
Mathlib's `Nat.Perfect`. `perfect_iff_sig` (`sig N N = N` is `Nat.Perfect N` for `N > 0`) then
gives `halts_iff_exists_odd_perfect`: `Halts oddPerfect24 ↔ ∃ n, Odd n ∧ Nat.Perfect n`.
-/

@[expose] public section

namespace ConjectureMachines.OddPerfect24

open Turing (Dir)
open StateTransition

/-- The 24-state odd perfect number machine (`odd_perfect_24`), loaded from
`artifacts/odd_perfect_24/machine.txt` in `Machines.lean`. States `0`–`23` are `A`–`X`. -/
abbrev oddPerfect24 : Machine 24 2 := Machines.oddPerfect24

/-! ## Tape and step helpers -/

/-- The all-blank half tape. -/
def B0 : ListBlank (Fin 2) := ListBlank.mk []

theorem B0_cons_zero : B0.cons 0 = B0 := ListBlank.cons_head_tail B0

/-- Head on the first cell of `L`. -/
def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

/-- `n` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine 24 2) (n : ℕ) : Cfg 24 2 → Option (Cfg 24 2) :=
  Nat.rec (motive := fun _ => Cfg 24 2 → Option (Cfg 24 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    n

@[simp] theorem nSteps_zero (M : Machine 24 2) (c : Cfg 24 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine 24 2) (n : ℕ) (c : Cfg 24 2) :
    nSteps M (n + 1) c = (step M c).bind (nSteps M n) := rfl

theorem nSteps_reaches {M : Machine 24 2} {n : ℕ} {c c' : Cfg 24 2}
    (h : nSteps M n c = some c') : Reaches (step M) c c' := by
  induction n generalizing c with
  | zero =>
    injection h with h'
    subst h'
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, hstep, hrest⟩ := h
    exact Relation.ReflTransGen.head hstep (ih hrest)

theorem nSteps_add {M : Machine 24 2} (m n : ℕ) (c : Cfg 24 2) :
    nSteps M (m + n) c = (nSteps M m c).bind (nSteps M n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine 24 2} {m n : ℕ} {c c₁ c₂ : Cfg 24 2}
    (h₁ : nSteps M m c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (m + n) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine 24 2} {n : ℕ} {c c₁ c₂ : Cfg 24 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine 24 2} {c c₁ : Cfg 24 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine 24 2} {a b : Cfg 24 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine 24 2} {k : ℕ} (s : ℕ) {a b : Cfg 24 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

theorem stepR {q q' : Fin 24} {a b : Fin 2}
    (h : oddPerfect24.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step oddPerfect24 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 24} {a b : Fin 2}
    (h : oddPerfect24.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step oddPerfect24 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition table, one lemma per cell -/

theorem sA_0 (L R) : step oddPerfect24 ⟨0, ⟨0, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sA_1 (L R) : step oddPerfect24 ⟨0, ⟨1, L, R⟩⟩ = some ⟨19, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sB_0 (L R) : step oddPerfect24 ⟨1, ⟨0, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sB_1 (L R) : step oddPerfect24 ⟨1, ⟨1, L, R⟩⟩ = some ⟨2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sC_0 (L R) : step oddPerfect24 ⟨2, ⟨0, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sC_1 (L R) : step oddPerfect24 ⟨2, ⟨1, L, R⟩⟩ = some ⟨2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sD_0 (L R) : step oddPerfect24 ⟨3, ⟨0, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sD_1 (L R) : step oddPerfect24 ⟨3, ⟨1, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sE_0 (L R) : step oddPerfect24 ⟨4, ⟨0, L, R⟩⟩ = some ⟨6, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sE_1 (L R) : step oddPerfect24 ⟨4, ⟨1, L, R⟩⟩ = some ⟨5, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sF_0 (L R) : step oddPerfect24 ⟨5, ⟨0, L, R⟩⟩ = some ⟨7, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sF_1 (L R) : step oddPerfect24 ⟨5, ⟨1, L, R⟩⟩ = some ⟨5, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sG_0 (L R) : step oddPerfect24 ⟨6, ⟨0, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sG_1 (L R) : step oddPerfect24 ⟨6, ⟨1, L, R⟩⟩ = some ⟨6, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sH_0 (L R) : step oddPerfect24 ⟨7, ⟨0, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sH_1 (L R) : step oddPerfect24 ⟨7, ⟨1, L, R⟩⟩ = some ⟨7, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sI_0 (L R) : step oddPerfect24 ⟨8, ⟨0, L, R⟩⟩ = some ⟨10, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sI_1 (L R) : step oddPerfect24 ⟨8, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sJ_0 (L R) : step oddPerfect24 ⟨9, ⟨0, L, R⟩⟩ = some ⟨18, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sJ_1 (L R) : step oddPerfect24 ⟨9, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sK_0 (L R) : step oddPerfect24 ⟨10, ⟨0, L, R⟩⟩ = some ⟨11, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sK_1 (L R) : step oddPerfect24 ⟨10, ⟨1, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL_0 (L R) : step oddPerfect24 ⟨11, ⟨0, L, R⟩⟩ = some ⟨12, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL_1 (L R) : step oddPerfect24 ⟨11, ⟨1, L, R⟩⟩ = some ⟨11, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sM_0 (L R) : step oddPerfect24 ⟨12, ⟨0, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_1 (L R) : step oddPerfect24 ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sN_0 (L R) : step oddPerfect24 ⟨13, ⟨0, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sN_1 (L R) : step oddPerfect24 ⟨13, ⟨1, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sO_0 (L R) : step oddPerfect24 ⟨14, ⟨0, L, R⟩⟩ = some ⟨15, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sO_1 (L R) : step oddPerfect24 ⟨14, ⟨1, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sP_0 (L R) : step oddPerfect24 ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sP_1 (L R) : step oddPerfect24 ⟨15, ⟨1, L, R⟩⟩ = some ⟨15, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sQ_0 (L R) : step oddPerfect24 ⟨16, ⟨0, L, R⟩⟩ = some ⟨17, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sQ_1 (L R) : step oddPerfect24 ⟨16, ⟨1, L, R⟩⟩ = some ⟨16, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR_0 (L R) : step oddPerfect24 ⟨17, ⟨0, L, R⟩⟩ = some ⟨18, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sR_1 (L R) : step oddPerfect24 ⟨17, ⟨1, L, R⟩⟩ = some ⟨10, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sS_0 (L R) : step oddPerfect24 ⟨18, ⟨0, L, R⟩⟩ = some ⟨0, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sS_1 (L R) : step oddPerfect24 ⟨18, ⟨1, L, R⟩⟩ = some ⟨18, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sT_0 (L R) : step oddPerfect24 ⟨19, ⟨0, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sT_1 (L R) : step oddPerfect24 ⟨19, ⟨1, L, R⟩⟩ = some ⟨19, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sU_0 (L R) : step oddPerfect24 ⟨20, ⟨0, L, R⟩⟩ = some ⟨21, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sU_1 (L R) : step oddPerfect24 ⟨20, ⟨1, L, R⟩⟩ = some ⟨22, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sV_0 (L R : ListBlank (Fin 2)) : step oddPerfect24 ⟨21, ⟨0, L, R⟩⟩ = none := rfl
theorem sV_1 (L R) : step oddPerfect24 ⟨21, ⟨1, L, R⟩⟩ = some ⟨23, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW_0 (L R) : step oddPerfect24 ⟨22, ⟨0, L, R⟩⟩ = some ⟨23, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW_1 (L R) : step oddPerfect24 ⟨22, ⟨1, L, R⟩⟩ = some ⟨22, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sX_0 (L R) : step oddPerfect24 ⟨23, ⟨0, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sX_1 (L R) : step oddPerfect24 ⟨23, ⟨1, L, R⟩⟩ = some ⟨23, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

/-! ## Start: from the blank tape to the event of `N = 5` -/

/-- From the blank tape the machine reaches, after 125 steps, the tape `1 0 1111 0 111 0 0 1`
(trial 2 of `N = 5`) in state `T`, head on the last cell of the third block. -/
theorem start_125 : nSteps oddPerfect24 125 init =
    some ⟨19, ⟨1, ListBlank.mk [1, 1, 0, 1, 1, 1, 1, 0, 1], ListBlank.mk [0, 0, 1]⟩⟩ := by
  rfl

/-! ## Blocks of ones and sweeps -/

/-- `k` ones in front of `L` (nearest first). -/
def ones (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 1) L

theorem ones_zero (L : ListBlank (Fin 2)) : ones 0 L = L := rfl

theorem ones_succ (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = (ones k L).cons 1 := rfl

theorem ones_succ' (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = ones k (L.cons 1) := by
  rw [ones, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem ones_add (j k : ℕ) (L : ListBlank (Fin 2)) : ones (j + k) L = ones j (ones k L) := by
  rw [ones, List.replicate_add, ListBlank.append_assoc]
  rfl

/-- A state that moves right over ones (`1 R` to itself) crosses `k` ones. -/
theorem sweepR {q : Fin 24}
    (h : ∀ L R, step oddPerfect24 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps oddPerfect24 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, ones_succ, mk'_cons, h, Option.bind_some, ih, ones_succ']

/-- A state that moves left over ones (`1 L` to itself) crosses `k` ones. -/
theorem sweepL {q : Fin 24}
    (h : ∀ L R, step oddPerfect24 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps oddPerfect24 k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, ones_succ, mkL_cons, h, Option.bind_some, ih, ones_succ']

/-! ## Configurations

Tape words are written left to right; a half tape is read from the head outwards.
States: `A` = 0, `B` = 1, `C` = 2, `D` = 3, `E` = 4, `F` = 5, `G` = 6, `H` = 7, `I` = 8, `J` = 9,
`K` = 10, `L` = 11, `M` = 12, `N` = 13, `O` = 14, `P` = 15, `Q` = 16, `R` = 17, `S` = 18, `T` = 19,
`U` = 20, `V` = 21, `W` = 22, `X` = 23. -/

/-- The cells left of the third block: `1^s 0 1^r 0`, read from the right. -/
def lft (s r : ℕ) : ListBlank (Fin 2) := (ones r ((ones s B0).cons 0)).cons 0

/-- The field `1^u 0 1^v` (`m = u + v + 1` cells, the hole at cell `u + 1`), then blanks. -/
def field (u v : ℕ) : ListBlank (Fin 2) := ones u ((ones v B0).cons 0)

/-- Start of a trial: tape `1^s 0 1^r 0 1^a 0 F` with the field `F = field u v`; `T` on the last
cell of `1^a` (on the `0` left of it when `a = 0`). A trial starts with `u = 0`. -/
def trial (s r a u v : ℕ) : Cfg 24 2 := ⟨19, mkL (ones a (lft s r)) ((field u v).cons 0)⟩

/-- The a-walk: `B` on the third block, with `j` ones to its left and `k` from the head on
(`k = 0`: `B` is on the separator before the field). -/
def walkB (s r j k u v : ℕ) : Cfg 24 2 :=
  ⟨1, Tape.mk' (ones j (lft s r)) (ones k ((field u v).cons 0))⟩

/-- The charge: `K` left of the field hole, `u` field ones to its left (`u = 0`: on the
separator). -/
def chargeK (s r a u v : ℕ) : Cfg 24 2 :=
  ⟨10, mkL (ones u ((ones a (lft s r)).cons 0)) ((ones v B0).cons 0)⟩

/-- The cells left of the right block in the restart: `1^q 0 0`, read from the right. -/
def dbl (q : ℕ) : ListBlank (Fin 2) := ((ones q B0).cons 0).cons 0

/-- The restart: tape `1^q 0 0 1^(j + w)`, `K` on the `j`-th one of the right block. -/
def restartK (q j w : ℕ) : Cfg 24 2 := ⟨10, mkL (ones j (dbl q)) (ones w B0)⟩

/-- The start lemma in this notation: the event of `N = 5` is `trial 1 4 3 0 1`. -/
theorem start : nSteps oddPerfect24 125 init = some (trial 1 4 3 0 1) := start_125

/-! ## Chaining runs -/

/-- `c` reaches `c'` in some number of steps. -/
def Run (c c' : Cfg 24 2) : Prop := ∃ k, nSteps oddPerfect24 k c = some c'

theorem Run.refl (c : Cfg 24 2) : Run c c := ⟨0, rfl⟩

theorem Run.trans {c c₁ c₂ : Cfg 24 2} (h₁ : Run c c₁) (h₂ : Run c₁ c₂) : Run c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.of_nSteps {k : ℕ} {c c' : Cfg 24 2} (h : nSteps oddPerfect24 k c = some c') :
    Run c c' := ⟨k, h⟩

theorem Run.step {c c₁ c₂ : Cfg 24 2} (h₁ : step oddPerfect24 c = some c₁) (h₂ : Run c₁ c₂) :
    Run c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {k : ℕ} {c c₁ c₂ : Cfg 24 2} (h₁ : nSteps oddPerfect24 k c = some c₁)
    (h₂ : Run c₁ c₂) : Run c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {c c₁ : Cfg 24 2} (h : c = c₁) : Run c c₁ := h ▸ Run.refl c

/-! ## The a-walk (states `B`-`H`)

One round per cell of the third block: the field hole moves one cell to the right, or from the
last cell back to the first. -/

/-- A round that moves the hole one cell right. -/
theorem walk_mid (s r j k u v : ℕ) :
    Run (walkB s r j (k + 1) u (v + 1)) (walkB s r (j + 1) k (u + 1) v) := by
  unfold walkB
  rw [ones_succ k, mk'_cons]
  refine Run.step (sB_1 _ _) ?_
  refine Run.sweep (sweepR sC_1 k _ _) ?_
  rw [mk'_cons]
  refine Run.step (sC_0 _ _) ?_
  rw [field]
  refine Run.sweep (sweepR sD_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [ones_succ v, mk'_cons]
  refine Run.step (sE_1 _ _) ?_
  rw [← ones_succ u]
  refine Run.sweep (sweepL sF_1 (u + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sF_0 _ _) ?_
  refine Run.sweep (sweepL sH_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sH_0 _ _) ?_
  exact Run.eq rfl

/-- A round that moves the hole from the last cell of the field to the first. -/
theorem walk_wrap (s r j k u : ℕ) :
    Run (walkB s r j (k + 1) u 0) (walkB s r (j + 1) k 0 u) := by
  unfold walkB
  rw [ones_succ k, mk'_cons]
  refine Run.step (sB_1 _ _) ?_
  refine Run.sweep (sweepR sC_1 k _ _) ?_
  rw [mk'_cons]
  refine Run.step (sC_0 _ _) ?_
  rw [field]
  refine Run.sweep (sweepR sD_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [ones_zero, mk'_B0]
  refine Run.step (sE_0 _ _) ?_
  rw [B0_cons_zero, ← ones_succ u]
  refine Run.sweep (sweepL sG_1 (u + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sG_0 _ _) ?_
  rw [ones_succ u, mk'_cons]
  refine Run.step (sE_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sF_0 _ _) ?_
  refine Run.sweep (sweepL sH_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sH_0 _ _) ?_
  exact Run.eq rfl

/-- The whole walk over `k` cells, with a field of `v₀ + 1` cells. -/
theorem walk_all (s r v₀ : ℕ) : ∀ k j u, u ≤ v₀ →
    Run (walkB s r j k u (v₀ - u))
      (walkB s r (j + k) 0 ((u + k) % (v₀ + 1)) (v₀ - (u + k) % (v₀ + 1))) := by
  intro k
  induction k with
  | zero =>
    intro j u hu
    rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hu)]
    exact Run.refl _
  | succ k ih =>
    intro j u hu
    rcases Nat.lt_or_ge u v₀ with h | h
    · have hv : v₀ - u = (v₀ - (u + 1)) + 1 := by omega
      rw [hv]
      refine Run.trans (walk_mid s r j k u (v₀ - (u + 1))) ?_
      have := ih (j + 1) (u + 1) h
      rw [show j + 1 + k = j + (k + 1) by omega, show u + 1 + k = u + (k + 1) by omega] at this
      exact this
    · have hu' : u = v₀ := le_antisymm hu h
      subst hu'
      rw [Nat.sub_self]
      refine Run.trans (walk_wrap s r j k u) ?_
      have := ih (j + 1) 0 (Nat.zero_le _)
      rw [show j + 1 + k = j + (k + 1) by omega, Nat.zero_add, Nat.sub_zero] at this
      rw [show u + (k + 1) = k + (u + 1) by omega, Nat.add_mod_right]
      exact this

/-- `I` on the first cell of the field, after the walk. -/
def Icfg (s r a u v : ℕ) : Cfg 24 2 := ⟨8, Tape.mk' ((ones a (lft s r)).cons 0) (field u v)⟩

/-- From the start of a trial with a field of `v + 1` cells to `I`: the hole is at cell
`a % (v + 1) + 1`. -/
theorem trial_walk (s r a v : ℕ) :
    Run (trial s r a 0 v) (Icfg s r a (a % (v + 1)) (v - a % (v + 1))) := by
  unfold trial
  refine Run.sweep (sweepL sT_1 a _ _) ?_
  rw [lft, mkL_cons]
  refine Run.step (sT_0 _ _) ?_
  have h := walk_all s r v a 0 0 (Nat.zero_le _)
  simp only [Nat.zero_add, Nat.sub_zero] at h
  refine Run.trans (c₁ := walkB s r 0 a 0 v) (Run.eq rfl) (Run.trans h ?_)
  unfold walkB
  rw [ones_zero, mk'_cons]
  refine Run.step (sB_0 _ _) ?_
  exact Run.eq rfl

/-! ## Choice (`I`, `J`) and charge (`K`-`S`) -/

/-- `S` walks left to the separator and `A` shortens the third block by one: the next trial, whose
field is the old separator followed by the `k + w` ones. -/
theorem next_trial (s r a k w : ℕ) :
    Run ⟨18, mkL (ones k ((ones (a + 1) (lft s r)).cons 0)) (ones w B0)⟩
      (trial s r a 0 (k + w)) := by
  refine Run.sweep (sweepL sS_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sS_0 _ _) ?_
  rw [ones_succ a, mkL_cons]
  refine Run.step (sA_1 _ _) ?_
  unfold trial field
  rw [ones_zero, ones_add]
  exact Run.refl _

/-- Not divisible (the hole is not at the first cell): `J` fills the hole, next trial. -/
theorem choice_next (s r a u v : ℕ) :
    Run (Icfg s r (a + 1) (u + 1) v) (trial s r a 0 (u + 1 + (v + 1))) := by
  unfold Icfg field
  rw [ones_succ u, mk'_cons]
  refine Run.step (sI_1 _ _) ?_
  refine Run.sweep (sweepR sJ_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (sJ_0 _ _) ?_
  rw [← ones_succ', ← ones_succ v]
  exact next_trial s r a (u + 1) (v + 1)

/-- Divisible (the hole is at the first cell): the charge starts. -/
theorem choice_charge (s r a v : ℕ) : Run (Icfg s r a 0 v) (chargeK s r a 0 v) := by
  unfold Icfg field
  rw [ones_zero, mk'_cons]
  refine Run.step (sI_0 _ _) ?_
  exact Run.refl _

/-- One unit of the charge, up to `Q` filling the hole: `r - 1`, `s + 1`. -/
theorem unit_front (s r a u v : ℕ) :
    Run (chargeK s (r + 1) a u v)
      ⟨17, Tape.mk' (ones (u + 1) ((ones a (lft (s + 1) r)).cons 0)) (ones v B0)⟩ := by
  unfold chargeK
  refine Run.sweep (sweepL sK_1 u _ _) ?_
  rw [mkL_cons]
  refine Run.step (sK_0 _ _) ?_
  refine Run.sweep (sweepL sL_1 a _ _) ?_
  rw [lft, mkL_cons]
  refine Run.step (sL_0 _ _) ?_
  refine Run.sweep (sweepL sM_1 (r + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sM_0 _ _) ?_
  rw [ones_succ r, mk'_cons]
  refine Run.step (sN_1 _ _) ?_
  refine Run.sweep (sweepR sO_1 r _ _) ?_
  rw [mk'_cons]
  refine Run.step (sO_0 _ _) ?_
  refine Run.sweep (sweepR sP_1 a _ _) ?_
  rw [mk'_cons]
  refine Run.step (sP_0 _ _) ?_
  refine Run.sweep (sweepR sQ_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (sQ_0 _ _) ?_
  exact Run.eq rfl

/-- A unit that is not the last one of the charge: the hole moves one cell right. -/
theorem unit_mid (s r a u v : ℕ) :
    Run (chargeK s (r + 1) a u (v + 1)) (chargeK (s + 1) r a (u + 1) v) := by
  refine Run.trans (unit_front s r a u (v + 1)) ?_
  rw [ones_succ v, mk'_cons]
  refine Run.step (sR_1 _ _) ?_
  exact Run.eq rfl

/-- The last unit of a full charge, then the next trial. -/
theorem unit_last (s r a u : ℕ) :
    Run (chargeK s (r + 1) (a + 1) u 0) (trial (s + 1) r a 0 (u + 1)) := by
  refine Run.trans (unit_front s r (a + 1) u 0) ?_
  rw [ones_zero, mk'_B0]
  refine Run.step (sR_0 _ _) ?_
  rw [B0_cons_zero, show B0 = ones 0 B0 from rfl]
  exact next_trial (s + 1) r a (u + 1) 0

/-- A full charge: `v + 1` more units are paid, then the next trial. -/
theorem charge_full (a : ℕ) : ∀ v s r u, v + 1 ≤ r →
    Run (chargeK s r (a + 1) u v) (trial (s + (v + 1)) (r - (v + 1)) a 0 (u + (v + 1))) := by
  intro v
  induction v with
  | zero =>
    intro s r u hr
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [show r + 1 - (0 + 1) = r by omega]
    exact unit_last s r a u
  | succ v ih =>
    intro s r u hr
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Run.trans (unit_mid s r (a + 1) u v) ?_
    have := ih (s + 1) r (u + 1) (by omega)
    rw [show s + 1 + (v + 1) = s + (v + 1 + 1) by omega,
      show r - (v + 1) = r + 1 - (v + 1 + 1) by omega,
      show u + 1 + (v + 1) = u + (v + 1 + 1) by omega] at this
    exact this

/-- A charge that runs out: after `r ≤ v` units the budget is empty. -/
theorem charge_part (a : ℕ) : ∀ r s u v, r ≤ v →
    Run (chargeK s r a u v) (chargeK (s + r) 0 a (u + r) (v - r)) := by
  intro r
  induction r with
  | zero => intro s u v _; exact Run.refl _
  | succ r ih =>
    intro s u v hr
    obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    refine Run.trans (unit_mid s r a u v) ?_
    have := ih (s + 1) (u + 1) v (by omega)
    rw [show s + 1 + r = s + (r + 1) by omega, show u + 1 + r = u + (r + 1) by omega,
      show v - r = v + 1 - (r + 1) by omega] at this
    exact this

/-- `U` right after a failed unit: tape `1^q 0 1^a 0 F`, `U` on the first cell of `1^a`. -/
def Ucfg (q a u v : ℕ) : Cfg 24 2 :=
  ⟨20, Tape.mk' ((ones q B0).cons 0) (ones a ((field u v).cons 0))⟩

/-- The unit that finds the budget empty: `M` writes its `1`, `N` reads the empty budget. -/
theorem unit_fail (s a u v : ℕ) : Run (chargeK s 0 a u v) (Ucfg (s + 1) a u v) := by
  unfold chargeK
  refine Run.sweep (sweepL sK_1 u _ _) ?_
  rw [mkL_cons]
  refine Run.step (sK_0 _ _) ?_
  refine Run.sweep (sweepL sL_1 a _ _) ?_
  rw [lft, ones_zero, mkL_cons]
  refine Run.step (sL_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sM_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sN_0 _ _) ?_
  exact Run.eq rfl

/-! ## Failed charge (`U`, `V`, `W`, `X`) and restart -/

/-- Third block not empty: `U` zeroes its first cell, `W` fills the field separator, `X` the
hole. -/
theorem fail_a (q a u v : ℕ) : Run (Ucfg q (a + 1) u v) (restartK q (u + (a + 1)) (v + 1)) := by
  unfold Ucfg field
  rw [ones_succ a, mk'_cons]
  refine Run.step (sU_1 _ _) ?_
  refine Run.sweep (sweepR sW_1 a _ _) ?_
  rw [mk'_cons]
  refine Run.step (sW_0 _ _) ?_
  refine Run.sweep (sweepR sX_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (sX_0 _ _) ?_
  unfold restartK dbl
  rw [ones_add, ← ones_succ a, ← ones_succ v]
  exact Run.refl _

/-- The halting configuration: `V` on a `0`, the one undefined cell. -/
def haltCfg (q v : ℕ) : Cfg 24 2 := ⟨21, ⟨0, dbl q, ones v B0⟩⟩

theorem step_haltCfg (q v : ℕ) : step oddPerfect24 (haltCfg q v) = none := sV_0 _ _

/-- Third block empty and the failed unit is the first one of the charge: halt. -/
theorem fail_halt (q v : ℕ) : Run (Ucfg q 0 0 v) (haltCfg q v) := by
  unfold Ucfg field
  rw [ones_zero, ones_zero, mk'_cons]
  refine Run.step (sU_0 _ _) ?_
  rw [mk'_cons]
  exact Run.refl _

/-- Third block empty, not the first unit: `V` passes, `X` fills the hole. -/
theorem fail_v (q u v : ℕ) : Run (Ucfg q 0 (u + 1) v) (restartK q (u + 1) (v + 1)) := by
  unfold Ucfg field
  rw [ones_zero, mk'_cons]
  refine Run.step (sU_0 _ _) ?_
  rw [ones_succ u, mk'_cons]
  refine Run.step (sV_1 _ _) ?_
  refine Run.sweep (sweepR sX_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (sX_0 _ _) ?_
  unfold restartK
  rw [← ones_succ', ← ones_succ v]
  exact Run.refl _

/-- The restart: from `1^(q + 1) 0 0 1^(j + w)` to the first trial with `s = 1`, `r = q + 1`,
`a = j + w` and the field `0 1`. -/
theorem restart (q j w : ℕ) : Run (restartK (q + 1) j w) (trial 1 (q + 1) (j + w) 0 1) := by
  unfold restartK dbl
  refine Run.sweep (sweepL sK_1 j _ _) ?_
  rw [mkL_cons]
  refine Run.step (sK_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL_0 _ _) ?_
  refine Run.sweep (sweepL sM_1 (q + 1) _ _) ?_
  rw [mkL_B0]
  refine Run.step (sM_0 _ _) ?_
  rw [ones_succ q, mk'_cons]
  refine Run.step (sN_1 _ _) ?_
  refine Run.sweep (sweepR sO_1 q _ _) ?_
  rw [mk'_cons]
  refine Run.step (sO_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sP_0 _ _) ?_
  rw [← ones_add]
  refine Run.sweep (sweepR sQ_1 (j + w) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sQ_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR_0 _ _) ?_
  rw [B0_cons_zero, ← ones_succ]
  refine Run.sweep (sweepL sS_1 (j + w + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sS_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sA_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sO_0 _ _) ?_
  refine Run.sweep (sweepR sP_1 (j + w + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sP_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sQ_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR_0 _ _) ?_
  rw [B0_cons_zero, mkL_cons]
  refine Run.step (sS_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sS_0 _ _) ?_
  rw [ones_succ (j + w), mkL_cons]
  refine Run.step (sA_1 _ _) ?_
  exact Run.eq rfl

/-! ## One number `N`: the trials `m = 2, ..., N` -/

/-- `c` reaches `c'` in at least one step. -/
def Run1 (c c' : Cfg 24 2) : Prop := ∃ k, 1 ≤ k ∧ nSteps oddPerfect24 k c = some c'

theorem Run1.toRun {c c' : Cfg 24 2} (h : Run1 c c') : Run c c' :=
  let ⟨k, _, hk⟩ := h
  ⟨k, hk⟩

theorem Run1.trans_run {c c₁ c₂ : Cfg 24 2} (h₁ : Run1 c c₁) (h₂ : Run c₁ c₂) : Run1 c c₂ := by
  obtain ⟨k₁, hk, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run.trans_run1 {c c₁ c₂ : Cfg 24 2} (h₁ : Run c c₁) (h₂ : Run1 c₁ c₂) : Run1 c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, hk, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run1.sweep_step {k : ℕ} {c c₁ c₂ c₃ : Cfg 24 2} (h₁ : nSteps oddPerfect24 k c = some c₁)
    (h₂ : step oddPerfect24 c₁ = some c₂) (h₃ : Run c₂ c₃) : Run1 c c₃ :=
  Run.trans_run1 ⟨k, h₁⟩ (Run1.trans_run ⟨1, le_rfl, step_one h₂⟩ h₃)

/-- `trial_walk` with at least one step (the step of `T` onto the third block). -/
theorem trial_walk1 (s r a v : ℕ) :
    Run1 (trial s r a 0 v) (Icfg s r a (a % (v + 1)) (v - a % (v + 1))) := by
  unfold trial
  refine Run1.sweep_step (c₂ := ⟨1, Tape.mk' (lft s r) (ones a ((field 0 v).cons 0))⟩)
    (sweepL sT_1 a _ _) ?_ ?_
  · rw [lft, mkL_cons]
    exact sT_0 _ _
  · have h := walk_all s r v a 0 0 (Nat.zero_le _)
    simp only [Nat.zero_add, Nat.sub_zero] at h
    refine Run.trans (c₁ := walkB s r 0 a 0 v) (Run.eq rfl) (Run.trans h ?_)
    unfold walkB
    rw [ones_zero, mk'_cons]
    refine Run.step (sB_0 _ _) ?_
    exact Run.eq rfl

/-- The sum of the divisors `d` of `N` with `d < m` (the term `d = 0` adds `0`); for `m ≥ 2` it is
`1` plus the divisors with `2 ≤ d < m`: the spent budget at trial `m`. Defined by recursion, not as
a `Finset` sum, so that `halts_iff_exists_sig` does not depend on `Classical.choice`. -/
def sig (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sig N m + if m ∣ N then m else 0

theorem sig_succ (N m : ℕ) : sig N (m + 1) = sig N m + if m ∣ N then m else 0 := rfl

theorem sig_two (N : ℕ) : sig N 2 = 1 := by
  change (0 + if 0 ∣ N then 0 else 0) + (if 1 ∣ N then 1 else 0) = 1
  rw [ite_eq_left (Nat.one_dvd N)]
  split <;> rfl

theorem sig_mono (N m : ℕ) : ∀ k, sig N m ≤ sig N (m + k) := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, sig_succ N (m + k)]
    omega

/-- `sig` as a `Finset` sum. -/
theorem sig_eq_sum (N : ℕ) : ∀ m, sig N m = ∑ d ∈ Finset.range m, if d ∣ N then d else 0
  | 0 => (Finset.sum_range_zero _).symm
  | m + 1 => by rw [sig_succ, Finset.sum_range_succ, sig_eq_sum N m]

theorem perfect_iff_sig (N : ℕ) (hN : 0 < N) : Nat.Perfect N ↔ sig N N = N := by
  have h : ∑ i ∈ N.properDivisors, i = sig N N := by
    rw [sig_eq_sum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, Nat.properDivisors,
      Finset.sum_filter]
    simp
  rw [Nat.Perfect, h]
  omega

/-- What the rest of the trials of `N` lead to: a halt if `N` is perfect, else the first trial of
`N + 2`. -/
def Out (N : ℕ) (c : Cfg 24 2) : Prop :=
  (sig N N = N → ∃ q v, Run c (haltCfg q v)) ∧ (sig N N ≠ N → Run1 c (trial 1 (N + 1) N 0 1))

theorem Out.of_run {N : ℕ} {c c' : Cfg 24 2} (h : Run c c') (ho : Out N c') : Out N c := by
  refine ⟨fun hp => ?_, fun hn => Run.trans_run1 h (ho.2 hn)⟩
  obtain ⟨q, v, hv⟩ := ho.1 hp
  exact ⟨q, v, h.trans hv⟩

theorem mod_eq_zero_iff_dvd' {N a m : ℕ} (h : a + m = N) : a % m = 0 ↔ m ∣ N := by
  rw [Nat.dvd_iff_mod_eq_zero, ← h, Nat.add_mod_right]

/-- Trial `m = v + 1` when `m ∤ N`: on to trial `m + 1`. -/
theorem trial_nodiv (N s r a v : ℕ) (ham : a + (v + 1) = N) (hd : ¬ (v + 1) ∣ N) :
    ∃ a', a = a' + 1 ∧ Run (trial s r a 0 v) (trial s r a' 0 (v + 1)) := by
  have hmod : a % (v + 1) ≠ 0 := fun h => hd ((mod_eq_zero_iff_dvd' ham).1 h)
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hmod
    · omega⟩
  obtain ⟨u, hu⟩ : ∃ u, (a' + 1) % (v + 1) = u + 1 := ⟨(a' + 1) % (v + 1) - 1, by omega⟩
  have hlt : (a' + 1) % (v + 1) < v + 1 := Nat.mod_lt _ (Nat.succ_pos v)
  refine ⟨a', rfl, ?_⟩
  have h₁ := (trial_walk1 s r (a' + 1) v).toRun
  rw [hu] at h₁
  have h₂ := choice_next s r a' u (v - (u + 1))
  rw [show u + 1 + (v - (u + 1) + 1) = v + 1 by omega] at h₂
  exact h₁.trans h₂

/-- Trial `m = v + 1` when `m ∣ N` and the budget has `r ≥ m`: the charge is paid. -/
theorem trial_div (N s r a v : ℕ) (ham : a + (v + 1) = N) (hd : (v + 1) ∣ N) (hr : v + 1 ≤ r)
    (hs : 1 ≤ s) (hsr : s + r = N) :
    ∃ a', a = a' + 1 ∧ Run (trial s r a 0 v) (trial (s + (v + 1)) (r - (v + 1)) a' 0 (v + 1)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  refine ⟨a', rfl, ?_⟩
  have h₁ := (trial_walk1 s r (a' + 1) v).toRun
  rw [(mod_eq_zero_iff_dvd' ham).2 hd, Nat.sub_zero] at h₁
  have h₃ := charge_full a' v s r 0 hr
  rw [Nat.zero_add] at h₃
  exact h₁.trans ((choice_charge s r (a' + 1) v).trans h₃)

/-- Trial `m = v + 1` when `m ∣ N` and `r < m`: the charge fails. Halt if `m = N` and the budget was
empty at the first unit, else the first trial of `N + 2`. -/
theorem trial_fail (N s r a v : ℕ) (ham : a + (v + 1) = N) (hd : (v + 1) ∣ N) (hr : r ≤ v)
    (hsr : s + r = N) (hss : s = sig N (v + 1)) : Out N (trial s r a 0 v) := by
  have h₁ := trial_walk1 s r a v
  rw [(mod_eq_zero_iff_dvd' ham).2 hd, Nat.sub_zero] at h₁
  have h₂ := (choice_charge s r a v).trans
    ((charge_part a r s 0 v hr).trans (unit_fail (s + r) a (0 + r) (v - r)))
  rw [Nat.zero_add, hsr] at h₂
  have hU := h₁.trans_run h₂
  -- `hU : Run1 (trial s r a 0 v) (Ucfg (N + 1) a r (v - r))`
  rcases Nat.eq_zero_or_pos a with ha | ha
  · -- `m = N`: the third block is empty
    subst ha
    have hsN : s = sig N N := by rw [hss]; congr 1; omega
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      exact ⟨fun _ => ⟨N + 1, v - 0, hU.toRun.trans (fail_halt (N + 1) (v - 0))⟩,
        fun hn => absurd (by omega : sig N N = N) hn⟩
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      refine ⟨fun hp => absurd hp (by omega), fun _ => ?_⟩
      have h₄ := (fail_v (N + 1) r' (v - (r' + 1))).trans (restart N (r' + 1) (v - (r' + 1) + 1))
      rw [show r' + 1 + (v - (r' + 1) + 1) = N by omega] at h₄
      exact hU.trans_run h₄
  · -- `m < N`: the budget ran out before `m = N`, so `N` is not perfect
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hbig : N < sig N N := by
      have h₅ := sig_mono N (v + 1 + 1) (N - (v + 1 + 1))
      rw [sig_succ N (v + 1), ite_eq_left hd, ← hss,
        show v + 1 + 1 + (N - (v + 1 + 1)) = N by omega] at h₅
      omega
    refine ⟨fun hp => absurd hp (by omega), fun _ => ?_⟩
    have h₄ := (fail_a (N + 1) a' r (v - r)).trans (restart N (r + (a' + 1)) (v - r + 1))
    rw [show r + (a' + 1) + (v - r + 1) = N by omega] at h₄
    exact hU.trans_run h₄

theorem sig_pos (N m : ℕ) (hm : 2 ≤ m) : 1 ≤ sig N m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 + k := ⟨m - 2, by omega⟩
  have h := sig_mono N 2 k
  rw [sig_two] at h
  exact h

theorem Out.congr {N s r a u v s' r' a' u' v' : ℕ} (h₁ : s = s') (h₂ : r = r') (h₃ : a = a')
    (h₄ : u = u') (h₅ : v = v') (h : Out N (trial s r a u v)) : Out N (trial s' r' a' u' v') := by
  subst h₁ h₂ h₃ h₄ h₅
  exact h

/-- The trials `m, m + 1, ..., N` of `N`, started with the budget `sig N m` spent. -/
theorem trials (N : ℕ) : ∀ k m, m + k = N → 2 ≤ m → sig N m ≤ N →
    Out N (trial (sig N m) (N - sig N m) (N - m) 0 (m - 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm hm2 hs
    have h1 := sig_pos N m hm2
    exact trial_fail N (sig N m) (N - sig N m) (N - m) (m - 1) (by omega)
      (by rw [show m - 1 + 1 = N by omega]) (by omega) (by omega)
      (by rw [show m - 1 + 1 = m by omega])
  | succ k ih =>
    intro m hm hm2 hs
    have h1 := sig_pos N m hm2
    have hsucc := sig_succ N m
    have hd' : ∀ P : Prop, (m - 1 + 1 ∣ N → P) → m ∣ N → P := fun P f h =>
      f (by rw [show m - 1 + 1 = m by omega]; exact h)
    by_cases hd : m ∣ N
    · rw [ite_eq_left hd] at hsucc
      by_cases hfit : m ≤ N - sig N m
      · obtain ⟨a', ha', hrun⟩ := trial_div N (sig N m) (N - sig N m) (N - m) (m - 1) (by omega)
          (hd' _ id hd) (by omega) h1 (by omega)
        have hIH := ih (m + 1) (by omega) (by omega) (by omega)
        exact Out.of_run hrun (Out.congr (by omega) (by omega) (by omega) rfl (by omega) hIH)
      · exact trial_fail N (sig N m) (N - sig N m) (N - m) (m - 1) (by omega) (hd' _ id hd)
          (by omega) (by omega) (by rw [show m - 1 + 1 = m by omega])
    · rw [ite_eq_right hd] at hsucc
      obtain ⟨a', ha', hrun⟩ := trial_nodiv N (sig N m) (N - sig N m) (N - m) (m - 1) (by omega)
        (fun h => hd (by rw [show m - 1 + 1 = m by omega] at h; exact h))
      have hIH := ih (m + 1) (by omega) (by omega) (by omega)
      exact Out.of_run hrun (Out.congr (by omega) (by omega) (by omega) rfl (by omega) hIH)

/-- The first trial of `N` (the event of `N`). -/
def ev (N : ℕ) : Cfg 24 2 := trial 1 (N - 1) (N - 2) 0 1

/-- One number: from the event of `N`, halt if `N` is perfect, else the event of `N + 2`. -/
theorem number (N : ℕ) (hN : 2 ≤ N) : Out N (ev N) := by
  have h := trials N (N - 2) 2 (by omega) le_rfl (by rw [sig_two]; omega)
  rw [sig_two] at h
  exact h

theorem ev_succ (N : ℕ) : trial 1 (N + 1) N 0 1 = ev (N + 2) := by
  unfold ev
  rw [show N + 2 - 1 = N + 1 by omega, show N + 2 - 2 = N by omega]

/-! ## Halting equivalence -/

/-- None of `5, 7, ..., 5 + 2 (i - 1)` passes the test (`sig N N = N`, i.e. is perfect). -/
def Clear (i : ℕ) : Prop := ∀ j < i, sig (5 + 2 * j) (5 + 2 * j) ≠ 5 + 2 * j

theorem clear_or_witness (i : ℕ) :
    Clear i ∨ ∃ j < i, sig (5 + 2 * j) (5 + 2 * j) = 5 + 2 * j := by
  induction i with
  | zero => exact Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih =>
    rcases ih with hc | ⟨j, hj, h⟩
    · by_cases h : sig (5 + 2 * i) (5 + 2 * i) = 5 + 2 * i
      · exact Or.inr ⟨i, Nat.lt_succ_self i, h⟩
      · refine Or.inl fun j hj => ?_
        rcases Nat.lt_or_ge j i with hji | hji
        · exact hc j hji
        · rw [show j = i by omega]; exact h
    · exact Or.inr ⟨j, by omega, h⟩

/-- If no odd `N` with `5 ≤ N < 5 + 2 i` is perfect, the machine reaches the event of `5 + 2 i`,
in at least `i` steps. -/
theorem reach (i : ℕ) (hc : Clear i) :
    ∃ t, i ≤ t ∧ nSteps oddPerfect24 t init = some (ev (5 + 2 * i)) := by
  induction i with
  | zero => exact ⟨125, by omega, start⟩
  | succ i ih =>
    obtain ⟨t, hti, ht⟩ := ih fun j hj => hc j (by omega)
    have hn := (number (5 + 2 * i) (by omega)).2 (hc i (Nat.lt_succ_self i))
    rw [ev_succ, show 5 + 2 * i + 2 = 5 + 2 * (i + 1) by omega] at hn
    obtain ⟨k, hk, hrun⟩ := hn
    exact ⟨t + k, by omega, nSteps_bind_eq ht hrun⟩

/-- The least witness has none below it. -/
theorem first_witness (i : ℕ) (h : sig (5 + 2 * i) (5 + 2 * i) = 5 + 2 * i) :
    ∃ j, Clear j ∧ sig (5 + 2 * j) (5 + 2 * j) = 5 + 2 * j := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases clear_or_witness i with hc | ⟨j, hj, hw⟩
  · exact ⟨i, hc, h⟩
  · exact ih j hj hw

/-- The 24-state machine halts on the blank tape if and only if some odd `n` has `sig n n = n`:
the divisors of `n` below `n` add up to `n`. Free of `Classical.choice`. -/
theorem halts_iff_exists_sig :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n, Odd n ∧ sig n n = n := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clear_or_witness (k + 1) with hc | ⟨j, -, hw⟩
    · obtain ⟨t, hkt, ht⟩ := reach (k + 1) hc
      rw [nSteps_eq_none_of_step_none t hk hnone (by omega)] at ht
      cases ht
    · exact ⟨5 + 2 * j, ⟨j + 2, by omega⟩, hw⟩
  · rintro ⟨n, ⟨i, rfl⟩, hp⟩
    have hi : 2 ≤ i := by
      rcases i with _ | _ | i
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · omega
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    have hw : sig (5 + 2 * i) (5 + 2 * i) = 5 + 2 * i := by
      rw [show 5 + 2 * i = 2 * (i + 2) + 1 by omega]
      exact hp
    obtain ⟨j, hc, hj⟩ := first_witness i hw
    obtain ⟨t, -, ht⟩ := reach j hc
    obtain ⟨q, v, k, hk⟩ := (number (5 + 2 * j) (by omega)).1 hj
    rw [Part.dom_iff_mem]
    exact ⟨haltCfg q v, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq ht hk), step_haltCfg q v⟩⟩

/-- The 24-state machine halts on the blank tape if and only if an odd perfect number exists. -/
theorem halts_iff_exists_odd_perfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n, Odd n ∧ Nat.Perfect n := by
  rw [halts_iff_exists_sig]
  refine exists_congr fun n => and_congr_right fun hn => (perfect_iff_sig n ?_).symm
  obtain ⟨i, rfl⟩ := hn
  omega

end ConjectureMachines.OddPerfect24
