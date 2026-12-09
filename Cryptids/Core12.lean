/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines

/-!
# Core12: a 12-State Primality Core

A unary trial-division primality test in 12 states of a 2-symbol Turing machine, with the divisors
running downward. It is the primality test of `legendre_20` (`Cryptids/Legendre20.lean`) and
`oppermann_21` (`Cryptids/Oppermann21.lean`): `Core M` lists the 21 cells of the core inside a
machine `M` with any number of states, and all lemmas take such a `Core M`.

## Provenance and Attribution

The core is a variant of the 14-state primality kernel of the 19-state Goldbach machine
`goldbach_19` by Teruhashisama (`Cryptids/Goldbach19.lean`); the variant and its proof are by Daniel
Veljjanoski, with Claude (Anthropic) as assistant (December 2026). Twenty of the core's 21 cells are
cells of that kernel, under the same state letters: the counting pass (`M G H I L F B`), the scan
back of the end check (`A`), the eraser `N`, and `D : 1 → 0 L E`, `E : 1 → 1 L N`. The one new cell
is `K : 1 → 1 R D`: the kernel goes from `K` to `D` through two more states (`J`, `C`), three cells
to the right, and its next divisor is one larger; here `D` follows at once, one cell to the right,
and the next divisor is one smaller. New in use: the test is entered at the right end of the block
(state `D` on its last `1`), so the divisors run downward from `m - 1`, and there is a single exit,
`K` reading `0`. The tape and step helpers (`B0` to `stepL`) are those of
`Cryptids/ErdosTernary15.lean`, stated for any number of states (`Machine n 2`); `Tape.mkL` is `mkL`
here, and `mkL_B0`, `nSteps_cons` and `stepN` are added.

## Contents

Tape and step helpers, blocks, sweeps, chained runs, `Core` itself, one step lemma per core cell,
the core's seven scans, the configurations of the test, `round_setup`, the passes (`pass_step`,
`pass_wrap`, `passes`), the end check (`end_exit`, `end_next`), the full round (`round_exit`,
`round_next`), its arithmetic (`dvd_iff_mod`), the test as a whole (`rounds`, `test`,
`test_prime`, `test_composite`), and `decPrime`, a scoped primality instance free of
`Classical.choice`.

## Main Results

For a block of `b + 2` ones entered by `D` on its last `1` (`roundCfg 0 b 0`): `test_prime`: if
`b + 2` is prime, `K` reads a `0` on the cell left of the block and the block is unchanged;
`test_composite`: otherwise `K` reads a `0` inside the block with a `1` on its left. In both cases
the cells from the one left of the block to the block's last cell hold ones but for that `0`, and
the rest of the tape is untouched. What a machine does next is its own cell `(K, 0)`.
-/

@[expose] public section

namespace ConjectureMachines.Core12

open Turing (Dir)
open StateTransition

variable {n : ℕ}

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

/-- `k` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine n 2) (k : ℕ) : Cfg n 2 → Option (Cfg n 2) :=
  Nat.rec (motive := fun _ => Cfg n 2 → Option (Cfg n 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    k

@[simp] theorem nSteps_zero (M : Machine n 2) (c : Cfg n 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine n 2) (k : ℕ) (c : Cfg n 2) :
    nSteps M (k + 1) c = (step M c).bind (nSteps M k) := rfl

theorem nSteps_reaches {M : Machine n 2} {k : ℕ} {c c' : Cfg n 2}
    (h : nSteps M k c = some c') : Reaches (step M) c c' := by
  induction k generalizing c with
  | zero =>
    injection h with h'
    subst h'
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, hstep, hrest⟩ := h
    exact Relation.ReflTransGen.head hstep (ih hrest)

theorem nSteps_add {M : Machine n 2} (j k : ℕ) (c : Cfg n 2) :
    nSteps M (j + k) c = (nSteps M j c).bind (nSteps M k) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine n 2} {j k : ℕ} {c c₁ c₂ : Cfg n 2}
    (h₁ : nSteps M j c = some c₁) (h₂ : nSteps M k c₁ = some c₂) :
    nSteps M (j + k) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine n 2} {k : ℕ} {c c₁ c₂ : Cfg n 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M k c₁ = some c₂) :
    nSteps M (k + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine n 2} {c c₁ : Cfg n 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine n 2} {a b : Cfg n 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine n 2} {k : ℕ} (s : ℕ) {a b : Cfg n 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

/-- A cell that writes `b` and moves right. -/
theorem stepR {M : Machine n 2} {q q' : Fin n} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-- A cell that writes `b` and moves left. -/
theorem stepL {M : Machine n 2} {q q' : Fin n} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-- An undefined cell: the machine halts. -/
theorem stepN {M : Machine n 2} {q : Fin n} {a : Fin 2}
    (h : M.transition q a = none) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = none := by
  simp only [step, h, Option.map_none]

/-! ## Blocks -/

/-- `k` cells holding `a` in front of `L` (nearest first). -/
def rep (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k a) L

theorem rep_zero (a : Fin 2) (L : ListBlank (Fin 2)) : rep a 0 L = L := rfl

theorem rep_succ (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) :
    rep a (k + 1) L = (rep a k L).cons a :=
  rfl

theorem rep_succ' (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) :
    rep a (k + 1) L = rep a k (L.cons a) := by
  rw [rep, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem rep_add (a : Fin 2) (j k : ℕ) (L : ListBlank (Fin 2)) :
    rep a (j + k) L = rep a j (rep a k L) := by
  rw [rep, List.replicate_add, ListBlank.append_assoc]
  rfl

/-! ## Sweeps and chained runs -/

/-- A state that reads `a`, writes `b` and moves right to itself crosses `k` cells `a`. -/
theorem sweepR {M : Machine n 2} {q : Fin n} {a b : Fin 2}
    (h : ∀ L R, step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons b) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, Tape.mk' L (rep a k R)⟩ = some ⟨q, Tape.mk' (rep b k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mk'_cons, h, Option.bind_some, ih, rep_succ']

/-- A state that reads `a`, writes `b` and moves left to itself crosses `k` cells `a`. -/
theorem sweepL {M : Machine n 2} {q : Fin n} {a b : Fin 2}
    (h : ∀ L R, step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, mkL L (R.cons b)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, mkL (rep a k L) R⟩ = some ⟨q, mkL L (rep b k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mkL_cons, h, Option.bind_some, ih, rep_succ']

/-- `c` reaches `c'` in some number of steps of `M`. -/
def Run (M : Machine n 2) (c c' : Cfg n 2) : Prop := ∃ k, nSteps M k c = some c'

theorem Run.refl {M : Machine n 2} (c : Cfg n 2) : Run M c c := ⟨0, rfl⟩

theorem Run.trans {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : Run M c c₁) (h₂ : Run M c₁ c₂) :
    Run M c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : step M c = some c₁)
    (h₂ : Run M c₁ c₂) : Run M c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {M : Machine n 2} {k : ℕ} {c c₁ c₂ : Cfg n 2} (h₁ : nSteps M k c = some c₁)
    (h₂ : Run M c₁ c₂) : Run M c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {M : Machine n 2} {c c₁ : Cfg n 2} (h : c = c₁) : Run M c c₁ := h ▸ Run.refl c

/-- `c` reaches `c'` in at least one step of `M`. -/
def Run1 (M : Machine n 2) (c c' : Cfg n 2) : Prop := ∃ k, 1 ≤ k ∧ nSteps M k c = some c'

theorem Run1.run {M : Machine n 2} {c c' : Cfg n 2} (h : Run1 M c c') : Run M c c' := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

theorem Run1.of_step {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : step M c = some c₁)
    (h₂ : Run M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k, hk⟩ := h₂
  exact ⟨k + 1, by omega, nSteps_cons h₁ hk⟩

theorem Run1.trans_run {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : Run1 M c c₁)
    (h₂ : Run M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k₁, hk, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run.trans_run1 {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : Run M c c₁)
    (h₂ : Run1 M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, hk, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

/-! ## The core inside a machine -/

/-- The 21 cells of the 12-state core inside a machine `M`: the twelve states and, for each cell the
test uses, its entry in the table. The three cells `(K, 0)` (the exit), `(D, 0)` and `(E, 0)` are
not part of the core: the test never reads the last two, and each machine gives them its own
value. -/
structure Core (M : Machine n 2) where
  /-- pass start; wrap check -/
  qM : Fin n
  /-- rebuild the counter, erase the marker -/
  qG : Fin n
  /-- scan right, refill the split -/
  qH : Fin n
  /-- take one unit of the dividend, or see its end -/
  qI : Fin n
  /-- scan back, restore the marker -/
  qL : Fin n
  /-- erase back through the counter -/
  qF : Fin n
  /-- erase the counter on a wrap -/
  qB : Fin n
  /-- end of the dividend: scan back, restore the marker -/
  qA : Fin n
  /-- read the counter cell left of the marker: divisible or not -/
  qK : Fin n
  /-- erase the old counter -/
  qN : Fin n
  /-- next divisor: reopen the marker as the split; also the test entry -/
  qD : Fin n
  /-- step over the new marker -/
  qE : Fin n
  cM0 : M.transition qM 0 = some (0, .right, qG)
  cM1 : M.transition qM 1 = some (1, .left, qB)
  cG0 : M.transition qG 0 = some (1, .right, qG)
  cG1 : M.transition qG 1 = some (0, .right, qH)
  cH0 : M.transition qH 0 = some (1, .right, qI)
  cH1 : M.transition qH 1 = some (1, .right, qH)
  cI0 : M.transition qI 0 = some (0, .left, qA)
  cI1 : M.transition qI 1 = some (0, .left, qL)
  cL0 : M.transition qL 0 = some (1, .left, qF)
  cL1 : M.transition qL 1 = some (1, .left, qL)
  cF0 : M.transition qF 0 = some (1, .right, qM)
  cF1 : M.transition qF 1 = some (0, .left, qF)
  cB0 : M.transition qB 0 = some (0, .right, qM)
  cB1 : M.transition qB 1 = some (0, .left, qB)
  cA0 : M.transition qA 0 = some (1, .left, qK)
  cA1 : M.transition qA 1 = some (1, .left, qA)
  cK1 : M.transition qK 1 = some (1, .right, qD)
  cN0 : M.transition qN 0 = some (0, .left, qB)
  cN1 : M.transition qN 1 = some (0, .left, qN)
  cD1 : M.transition qD 1 = some (0, .left, qE)
  cE1 : M.transition qE 1 = some (1, .left, qN)

namespace Core

variable {M : Machine n 2} (c : Core M)

/-! ### One step lemma per cell of the core -/

theorem sM0 (L R) : step M ⟨c.qM, ⟨0, L, R⟩⟩ = some ⟨c.qG, Tape.mk' (L.cons 0) R⟩ := stepR c.cM0 L R
theorem sM1 (L R) : step M ⟨c.qM, ⟨1, L, R⟩⟩ = some ⟨c.qB, mkL L (R.cons 1)⟩ := stepL c.cM1 L R
theorem sG0 (L R) : step M ⟨c.qG, ⟨0, L, R⟩⟩ = some ⟨c.qG, Tape.mk' (L.cons 1) R⟩ := stepR c.cG0 L R
theorem sG1 (L R) : step M ⟨c.qG, ⟨1, L, R⟩⟩ = some ⟨c.qH, Tape.mk' (L.cons 0) R⟩ := stepR c.cG1 L R
theorem sH0 (L R) : step M ⟨c.qH, ⟨0, L, R⟩⟩ = some ⟨c.qI, Tape.mk' (L.cons 1) R⟩ := stepR c.cH0 L R
theorem sH1 (L R) : step M ⟨c.qH, ⟨1, L, R⟩⟩ = some ⟨c.qH, Tape.mk' (L.cons 1) R⟩ := stepR c.cH1 L R
theorem sI0 (L R) : step M ⟨c.qI, ⟨0, L, R⟩⟩ = some ⟨c.qA, mkL L (R.cons 0)⟩ := stepL c.cI0 L R
theorem sI1 (L R) : step M ⟨c.qI, ⟨1, L, R⟩⟩ = some ⟨c.qL, mkL L (R.cons 0)⟩ := stepL c.cI1 L R
theorem sL0 (L R) : step M ⟨c.qL, ⟨0, L, R⟩⟩ = some ⟨c.qF, mkL L (R.cons 1)⟩ := stepL c.cL0 L R
theorem sL1 (L R) : step M ⟨c.qL, ⟨1, L, R⟩⟩ = some ⟨c.qL, mkL L (R.cons 1)⟩ := stepL c.cL1 L R
theorem sF0 (L R) : step M ⟨c.qF, ⟨0, L, R⟩⟩ = some ⟨c.qM, Tape.mk' (L.cons 1) R⟩ := stepR c.cF0 L R
theorem sF1 (L R) : step M ⟨c.qF, ⟨1, L, R⟩⟩ = some ⟨c.qF, mkL L (R.cons 0)⟩ := stepL c.cF1 L R
theorem sB0 (L R) : step M ⟨c.qB, ⟨0, L, R⟩⟩ = some ⟨c.qM, Tape.mk' (L.cons 0) R⟩ := stepR c.cB0 L R
theorem sB1 (L R) : step M ⟨c.qB, ⟨1, L, R⟩⟩ = some ⟨c.qB, mkL L (R.cons 0)⟩ := stepL c.cB1 L R
theorem sA0 (L R) : step M ⟨c.qA, ⟨0, L, R⟩⟩ = some ⟨c.qK, mkL L (R.cons 1)⟩ := stepL c.cA0 L R
theorem sA1 (L R) : step M ⟨c.qA, ⟨1, L, R⟩⟩ = some ⟨c.qA, mkL L (R.cons 1)⟩ := stepL c.cA1 L R
theorem sK1 (L R) : step M ⟨c.qK, ⟨1, L, R⟩⟩ = some ⟨c.qD, Tape.mk' (L.cons 1) R⟩ := stepR c.cK1 L R
theorem sN0 (L R) : step M ⟨c.qN, ⟨0, L, R⟩⟩ = some ⟨c.qB, mkL L (R.cons 0)⟩ := stepL c.cN0 L R
theorem sN1 (L R) : step M ⟨c.qN, ⟨1, L, R⟩⟩ = some ⟨c.qN, mkL L (R.cons 0)⟩ := stepL c.cN1 L R
theorem sD1 (L R) : step M ⟨c.qD, ⟨1, L, R⟩⟩ = some ⟨c.qE, mkL L (R.cons 0)⟩ := stepL c.cD1 L R
theorem sE1 (L R) : step M ⟨c.qE, ⟨1, L, R⟩⟩ = some ⟨c.qN, mkL L (R.cons 1)⟩ := stepL c.cE1 L R

/-! ### The core's seven scans -/

/-- `H` runs right over `k` ones. -/
theorem H_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qH, Tape.mk' L (rep 1 k R)⟩ = some ⟨c.qH, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR c.sH1 k L R

/-- `G` runs right over `k` zeros and fills them. -/
theorem G_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qG, Tape.mk' L (rep 0 k R)⟩ = some ⟨c.qG, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR c.sG0 k L R

/-- `L` runs left over `k` ones. -/
theorem L_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qL, mkL (rep 1 k L) R⟩ = some ⟨c.qL, mkL L (rep 1 k R)⟩ :=
  sweepL c.sL1 k L R

/-- `A` runs left over `k` ones. -/
theorem A_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qA, mkL (rep 1 k L) R⟩ = some ⟨c.qA, mkL L (rep 1 k R)⟩ :=
  sweepL c.sA1 k L R

/-- `F` runs left over `k` ones and erases them. -/
theorem F_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qF, mkL (rep 1 k L) R⟩ = some ⟨c.qF, mkL L (rep 0 k R)⟩ :=
  sweepL c.sF1 k L R

/-- `B` runs left over `k` ones and erases them. -/
theorem B_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qB, mkL (rep 1 k L) R⟩ = some ⟨c.qB, mkL L (rep 0 k R)⟩ :=
  sweepL c.sB1 k L R

/-- `N` runs left over `k` ones and erases them. -/
theorem N_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qN, mkL (rep 1 k L) R⟩ = some ⟨c.qN, mkL L (rep 0 k R)⟩ :=
  sweepL c.sN1 k L R

/-! ## The test: configurations

The block under test is `m` ones on cells `1 .. m`. Cells `0` and `-1` hold `0` at the entry; `Lc`
is whatever lies left of cell `-1`, `R` whatever lies right of the `0` that ends the block. The test
tries the divisors `e = m - 1, m - 2, ...` in rounds. During the round of `e` the cells `0 .. e - 1`
are a counter: all ones but a single `0` (the "a-zero"), which moves one cell right per pass and
wraps; cell `e` is the marker. -/

/-- The counter seen from the marker, nearest cell first: `b` ones, the a-zero, `a` ones, the `0` on
cell `-1`, then `Lc`. -/
def ctr (a b : ℕ) (Lc : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  rep 1 b ((rep 1 a (Lc.cons 0)).cons 0)

/-- Left of the head during a pass, nearest first: `s` ones, the marker `0`, the counter. -/
def passL (a b s : ℕ) (Lc : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  rep 1 s ((ctr a b Lc).cons 0)

/-- Pass configuration: state `I` on the next cell of the dividend. Left of it `s` ones, the marker,
the counter with `a` ones left and `b` ones right of the a-zero (so the divisor is `a + b + 1`);
from the head on, `t` ones and the `0` that ends the block. -/
def passCfg (a b s t : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qI, Tape.mk' (passL a b s Lc) (rep 1 t (R.cons 0))⟩

/-- Round start: state `D` on a `1`, the cell that becomes the split. Left of it the cells of the
old counter and its marker, now `b + 1` ones, the a-zero and `a` ones; right of it `t` ones and the
`0` that ends the block. The round is the one of the divisor `a + b + 1`. -/
def roundCfg (a b t : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qD, ⟨1, ctr a (b + 1) Lc, rep 1 t (R.cons 0)⟩⟩

/-- The test entry is a round start: `D` on the last `1` of a block of `b + 2` ones, two `0`s on its
left, a `0` on its right (`a = 0`, `t = 0`). -/
theorem roundCfg_entry (b : ℕ) (Lc R : ListBlank (Fin 2)) :
    c.roundCfg 0 b 0 Lc R = ⟨c.qD, ⟨1, rep 1 (b + 1) ((Lc.cons 0).cons 0), R.cons 0⟩⟩ := rfl

theorem rep_zero_cons_zero (a b : ℕ) (X : ListBlank (Fin 2)) :
    rep 0 a ((rep 0 b X).cons 0) = (rep 0 (a + b) X).cons 0 := by
  have h : a + (b + 1) = a + b + 1 := rfl
  rw [← rep_succ 0 b X, ← rep_add 0 a (b + 1) X, h, rep_succ]

/-! ## The test: round setup -/

/-- Round setup. From a round start, whatever the old counter holds (`a` ones, the a-zero, `b + 1`
ones): `D` opens the split, `E` steps over the new marker cell, `N` erases down to the a-zero, `B`
erases the rest, `M` and `G` rebuild the counter with the a-zero on cell `0` and open the marker,
`H` refills the split. The result is the first pass configuration of the divisor `a + b + 1`:
counter `0 1^(a+b)`, one `1` between marker and head. -/
theorem round_setup (a b t : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.roundCfg a b t Lc R) (c.passCfg 0 (a + b) 1 t Lc R) := by
  unfold roundCfg passCfg passL ctr
  refine Run.step (c.sD1 _ _) ?_
  rw [rep_succ 1 b, mkL_cons]
  refine Run.step (c.sE1 _ _) ?_
  refine Run.sweep (c.N_ones b _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sN0 _ _) ?_
  refine Run.sweep (c.B_ones a _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sB0 _ _) ?_
  rw [rep_zero_cons_zero, mk'_cons]
  refine Run.step (c.sM0 _ _) ?_
  refine Run.sweep (c.G_zeros (a + b) _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sG1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sH0 _ _) ?_
  exact Run.eq rfl

/-! ## The test: passes

One pass takes one unit of the dividend: `I` erases the cell under the head (the new split), `L`
runs back and restores the marker, `F` erases the ones right of the a-zero and fills the a-zero, `M`
and `G` rebuild them one cell further right and reopen the marker, `H` runs right and refills the
split. So the a-zero moves one cell right. When it stands next to the marker (`b = 0`), `F` fills it
at once, `M` reads the restored marker, `B` wipes the whole counter and the a-zero starts again on
cell `0`. -/

/-- One pass, the a-zero not next to the marker: it moves one cell right. -/
theorem pass_step (a b s t : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a (b + 1) s (t + 1) Lc R) (c.passCfg (a + 1) b (s + 1) t Lc R) := by
  unfold passCfg passL ctr
  rw [rep_succ 1 t, mk'_cons]
  refine Run.step (c.sI1 _ _) ?_
  refine Run.sweep (c.L_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sL0 _ _) ?_
  refine Run.sweep (c.F_ones (b + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sF0 _ _) ?_
  rw [rep_succ 0 b, mk'_cons]
  refine Run.step (c.sM0 _ _) ?_
  refine Run.sweep (c.G_zeros b _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sG1 _ _) ?_
  refine Run.sweep (c.H_ones s _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sH0 _ _) ?_
  exact Run.eq rfl

/-- One pass, the a-zero next to the marker: the counter wraps, the a-zero is back on cell `0`. -/
theorem pass_wrap (a s t : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a 0 s (t + 1) Lc R) (c.passCfg 0 a (s + 1) t Lc R) := by
  unfold passCfg passL ctr
  rw [rep_succ 1 t, mk'_cons]
  refine Run.step (c.sI1 _ _) ?_
  refine Run.sweep (c.L_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sL0 _ _) ?_
  rw [rep_zero 1 ((rep 1 a (Lc.cons 0)).cons 0), mkL_cons]
  refine Run.step (c.sF0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sM1 _ _) ?_
  rw [← rep_succ 1 a (Lc.cons 0)]
  refine Run.sweep (c.B_ones (a + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sB0 _ _) ?_
  rw [rep_succ 0 a, mk'_cons]
  refine Run.step (c.sM0 _ _) ?_
  refine Run.sweep (c.G_zeros a _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sG1 _ _) ?_
  refine Run.sweep (c.H_ones s _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sH0 _ _) ?_
  exact Run.eq rfl

theorem succ_mod_lt {k e : ℕ} (h : k % e + 1 < e) : (k + 1) % e = k % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

theorem succ_mod_eq {k e : ℕ} (h : k % e + 1 = e) : (k + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

/-- `k` passes of the divisor `e + 1`, from a counter with the a-zero on cell `0`: the a-zero is
then on cell `k % (e + 1)`, the head `k` cells further right. -/
theorem passes (e s : ℕ) (Lc R : ListBlank (Fin 2)) (k : ℕ) : ∀ t,
    Run M (c.passCfg 0 e s (t + k) Lc R)
      (c.passCfg (k % (e + 1)) (e - k % (e + 1)) (s + k) t Lc R) := by
  induction k with
  | zero =>
    intro t
    exact Run.eq (by simp)
  | succ k ih =>
    intro t
    have ht : t + (k + 1) = t + 1 + k := by omega
    rw [ht]
    refine Run.trans (ih (t + 1)) ?_
    have hlt : k % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (k % (e + 1)) e with h | h
    · have hb : e - k % (e + 1) = (e - k % (e + 1) - 1) + 1 := by omega
      have hm : (k + 1) % (e + 1) = k % (e + 1) + 1 := succ_mod_lt (by omega)
      have e1 : e - (k % (e + 1) + 1) = e - k % (e + 1) - 1 := by omega
      rw [hm, e1, hb]
      exact c.pass_step (k % (e + 1)) (e - k % (e + 1) - 1) (s + k) t Lc R
    · have he : k % (e + 1) = e := by omega
      have hm : (k + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      exact c.pass_wrap e (s + k) t Lc R

/-! ## The test: end check and the full round

When the dividend is used up (`t = 0`), `I` reads the `0` that ends the block. `A` runs back over
the `s` ones and writes a `1` on the marker cell, and `K` reads the counter cell left of it. If that
cell is the a-zero (`b = 0`), `K` reads `0`: the divisor divides, and this is where the core's
lemmas stop. Otherwise `K : 1 R D` puts `D` on the marker cell: the round start of the next lower
divisor. -/

/-- Exit configuration: state `K` reading the `0` of the a-zero. Left of it `a` ones and the `0` on
cell `-1`; right of it the restored marker cell and `s` ones (`s + 1` ones), then the `0` that ends
the block. The divisor that was found is `a + 1`, and the hole is on cell `a`. -/
def exitCfg (a s : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qK, ⟨0, rep 1 a (Lc.cons 0), rep 1 (s + 1) (R.cons 0)⟩⟩

/-- End check, the a-zero next to the marker: `K` reads it. -/
theorem end_exit (a s : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a 0 s 0 Lc R) (c.exitCfg a s Lc R) := by
  unfold passCfg passL ctr exitCfg
  rw [rep_zero 1 (R.cons 0), mk'_cons]
  refine Run.step (c.sI0 _ _) ?_
  refine Run.sweep (c.A_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sA0 _ _) ?_
  rw [rep_zero 1 ((rep 1 a (Lc.cons 0)).cons 0), mkL_cons]
  exact Run.eq rfl

/-- End check, the a-zero not next to the marker: `K` reads a `1` and hands to `D` on the marker
cell, the round start of the divisor one lower (`a + b + 1` instead of `a + b + 2`), with the old
counter left as it is. -/
theorem end_next (a b s : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a (b + 1) s 0 Lc R) (c.roundCfg a b s Lc R) := by
  unfold roundCfg passCfg passL ctr
  rw [rep_zero 1 (R.cons 0), mk'_cons]
  refine Run.step (c.sI0 _ _) ?_
  refine Run.sweep (c.A_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sA0 _ _) ?_
  rw [rep_succ 1 b ((rep 1 a (Lc.cons 0)).cons 0), mkL_cons]
  refine Run.step (c.sK1 _ _) ?_
  rw [mk'_cons]
  exact Run.eq rfl

/-- A full round of the divisor `a + b + 1`, on a block of `a + b + t + 2` ones, when the a-zero
ends next to the marker: the test exits with the hole on cell `a + b`. -/
theorem round_exit (a b t : ℕ) (Lc R : ListBlank (Fin 2)) (h : t % (a + b + 1) = a + b) :
    Run M (c.roundCfg a b t Lc R) (c.exitCfg (a + b) (t + 1) Lc R) := by
  refine Run.trans (c.round_setup a b t Lc R) ?_
  have hp := c.passes (a + b) 1 Lc R t 0
  rw [Nat.zero_add, h, Nat.sub_self, Nat.add_comm 1 t] at hp
  exact Run.trans hp (c.end_exit (a + b) (t + 1) Lc R)

/-- A full round of the divisor `a + b + 1` when the a-zero does not end next to the marker: the
round start of the divisor `a + b`, one cell further left, the same block. -/
theorem round_next (a b t : ℕ) (Lc R : ListBlank (Fin 2)) (h : t % (a + b + 1) < a + b) :
    Run M (c.roundCfg a b t Lc R)
      (c.roundCfg (t % (a + b + 1)) (a + b - t % (a + b + 1) - 1) (t + 1) Lc R) := by
  refine Run.trans (c.round_setup a b t Lc R) ?_
  have hp := c.passes (a + b) 1 Lc R t 0
  have hb : a + b - t % (a + b + 1) = (a + b - t % (a + b + 1) - 1) + 1 := by omega
  rw [Nat.zero_add, hb, Nat.add_comm 1 t] at hp
  exact Run.trans hp (c.end_next _ _ _ Lc R)

end Core

/-! ## The arithmetic of a round

In the round of the divisor `e + 1` the block has `e + t + 2` ones, `t` of them right of the split
when the round starts, and the round makes `t` passes. -/

/-- The divisor `e + 1` divides the block of `e + t + 2` ones iff after `t` passes the a-zero stands
next to the marker (on cell `e`). -/
theorem dvd_iff_mod (e t : ℕ) : (e + 1) ∣ (e + t + 2) ↔ t % (e + 1) = e := by
  have h1 : e + t + 2 = (t + 1) + (e + 1) := by omega
  rw [h1, Nat.dvd_add_self_right]
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  constructor
  · intro h
    have h0 : (t + 1) % (e + 1) = 0 := Nat.mod_eq_zero_of_dvd h
    rcases Nat.lt_or_ge (t % (e + 1)) e with hl | hl
    · have hm : (t + 1) % (e + 1) = t % (e + 1) + 1 := Core.succ_mod_lt (by omega)
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (Core.succ_mod_eq (by omega))

/-- If the divisor `e + 1` does not divide, the a-zero ends left of cell `e`. -/
theorem mod_lt_of_not_dvd (e t : ℕ) (h : ¬ (e + 1) ∣ (e + t + 2)) : t % (e + 1) < e := by
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hne : t % (e + 1) ≠ e := fun h' => h ((dvd_iff_mod e t).2 h')
  omega

namespace Core

variable {M : Machine n 2} (c : Core M)

/-! ## The test as a whole

The rounds run down from the entry divisor. Each round either exits (its divisor divides) or hands
to the round of the divisor one lower, on the same block; the divisor `1` always divides, so the
test ends. -/

/-- The rounds from the divisor `e + 1` down. From a round start of the divisor `e + 1` (whatever
the old counter holds) on a block of `e + t + 2` ones, the test exits with the hole on cell `j`,
where `j + 1` is the largest divisor of `e + t + 2` that is at most `e + 1`. -/
theorem rounds (e : ℕ) : ∀ (a b t : ℕ) (Lc R : ListBlank (Fin 2)), a + b = e →
    ∃ j, j ≤ e ∧ (j + 1) ∣ (e + t + 2) ∧ (∀ i, j < i → i ≤ e → ¬ (i + 1) ∣ (e + t + 2)) ∧
      Run M (c.roundCfg a b t Lc R) (c.exitCfg j (e + t + 1 - j) Lc R) := by
  induction e with
  | zero =>
    intro a b t Lc R hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    refine ⟨0, Nat.le_refl 0, Nat.one_dvd _, fun i h1 h2 => absurd h1 (by omega), ?_⟩
    have h := c.round_exit 0 0 t Lc R (Nat.mod_one t)
    have hs : 0 + t + 1 - 0 = t + 1 := by omega
    rw [hs]
    exact h
  | succ e ih =>
    intro a b t Lc R hab
    by_cases hd : (e + 1 + 1) ∣ (e + 1 + t + 2)
    · have hmod : t % (a + b + 1) = a + b := by
        rw [hab]
        exact (dvd_iff_mod (e + 1) t).1 hd
      have h := c.round_exit a b t Lc R hmod
      rw [hab] at h
      refine ⟨e + 1, Nat.le_refl _, hd, fun i h1 h2 => absurd h1 (by omega), ?_⟩
      have hs : e + 1 + t + 1 - (e + 1) = t + 1 := by omega
      rw [hs]
      exact h
    · have hlt : t % (a + b + 1) < a + b := by
        rw [hab]
        exact mod_lt_of_not_dvd (e + 1) t hd
      have h := c.round_next a b t Lc R hlt
      rw [hab] at h hlt
      obtain ⟨j, hj, hjd, hmax, hrun⟩ :=
        ih (t % (e + 1 + 1)) (e + 1 - t % (e + 1 + 1) - 1) (t + 1) Lc R (by omega)
      have hm : e + (t + 1) + 2 = e + 1 + t + 2 := by omega
      have hs : e + (t + 1) + 1 - j = e + 1 + t + 1 - j := by omega
      rw [hm] at hjd hmax
      rw [hs] at hrun
      refine ⟨j, by omega, hjd, ?_, Run.trans h hrun⟩
      intro i h1 h2
      rcases Nat.lt_or_ge i (e + 1) with h3 | h3
      · exact hmax i h1 (by omega)
      · have hi : i = e + 1 := by omega
        subst hi
        exact hd

/-- The test. From the entry (`D` on the last `1` of a block of `b + 2` ones on cells `1 .. b + 2`,
cells `0` and `-1` holding `0`, a `0` right of the block) the machine reaches state `K` reading a
`0` on cell `j`, where `j + 1` is the largest divisor of `b + 2` below `b + 2`. Cells `0 .. b + 2`
then hold ones except cell `j`; nothing else on the tape has changed. -/
theorem test (b : ℕ) (Lc R : ListBlank (Fin 2)) :
    ∃ j, j ≤ b ∧ (j + 1) ∣ (b + 2) ∧ (∀ i, j < i → i ≤ b → ¬ (i + 1) ∣ (b + 2)) ∧
      Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg j (b + 1 - j) Lc R) := by
  obtain ⟨j, hj, hjd, hmax, hrun⟩ := c.rounds b 0 b 0 Lc R (Nat.zero_add b)
  exact ⟨j, hj, hjd, hmax, hrun⟩

/-- The test on a prime: `K` reads the `0` on cell `0`, left of the block, and the block is
unchanged. -/
theorem test_prime (b : ℕ) (hp : (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg 0 (b + 1) Lc R) := by
  obtain ⟨j, hj, hjd, -, hrun⟩ := c.test b Lc R
  have h1 : j + 1 = 1 ∨ j + 1 = b + 2 := (Nat.dvd_prime hp).1 hjd
  have hj0 : j = 0 := by omega
  subst hj0
  exact hrun

/-- The test on a composite number: `K` reads a `0` inside the block, on cell `j + 1`, with at least
one `1` on its left. The cells `0 .. b + 2` hold ones except that cell (`j + 1` ones left of it,
`s + 1` right of it, `j + s = b`). -/
theorem test_composite (b : ℕ) (hc : ¬ (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    ∃ j s, j + s = b ∧ Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg (j + 1) s Lc R) := by
  obtain ⟨j, hj, hjd, hmax, hrun⟩ := c.test b Lc R
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · exfalso
    apply hc
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun k hk hkd => ?_⟩
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have hk0 : k ≠ 0 := by
        rintro rfl
        have := Nat.eq_zero_of_zero_dvd hkd
        omega
      omega
    · exfalso
      have hk1 : k - 1 + 1 = k := by omega
      exact hmax (k - 1) (by omega) (by omega) (by rw [hk1]; exact hkd)
  · obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
    have hs : b + 1 - (j1 + 1) = b - j1 := by omega
    rw [hs] at hrun
    exact ⟨j1, b - j1, by omega, hrun⟩

end Core

/-!
## Deciding primality without `Classical.choice`

Mathlib's instance `Nat.decidablePrime` depends on `Classical.choice`. `decPrime` decides
`Nat.Prime` by trial division (`Nat.prime_def_lt`) and depends on `propext` only. It is scoped: the
machine files open this namespace, so their case splits on primality, `Nat.find` and `decide` use
it.
-/

/-- Primality by trial division, free of `Classical.choice`. -/
scoped instance (priority := high) decPrime (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff (2 ≤ p ∧ ∀ m, m < p → m ∣ p → m = 1) Nat.prime_def_lt.symm

end ConjectureMachines.Core12
