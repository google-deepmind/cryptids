/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard27

/-!
# Brocard23

The 23-state Turing machine `brocard_23` halts on the blank tape if and only if `n! / 8` is a
triangular number for some `n ≥ 8`, i.e. if and only if Brocard's problem `n! + 1 = m ^ 2` has a
solution with `n > 7`.

## Machine Layout

Everything is in unary. The tape holds, left to right, a block `N`, a separator, the template
`B`, a marker, the copies `C`, a separator `s`, and a counter
`S = 1^u 0 1^v`. Every cell appended to `C` pushes `S` one cell to the right, which moves
the counter state `(u, v)` to `(u - 1, v + 1)` if `u ≥ 1` and to `(v, 1)` if `u = 0`. After
`c` pushes from `(0, 0)`, `u = 0` exactly when `c` is triangular, so the counter tests
the triangularity of the whole block without a separate test loop.

* A round copies the template `|N| + 1` times (cursor `Bp` walking left, `T`, `Cs`, the push
  `Q`/`P1`/`P2`, the return `R1`/`R2`/`R3`/`A`; the hole of `N` is advanced
  by `L2`/`L3`/`L4`/`L5`, and `N` grows by one cell at the end of the first copy).
* At the end of a round `Ea`–`Ed` cross the template counting it modulo `4` and fill the marker;
  residue `0` goes to the test `E2`/`E3` (`E3` reading `0` is the halting cell), the
  others skip it. `E4` and `E5` erase the last cell of `C`, which keeps the block size.
* Residue `1` never occurs from round `5` on; its cell, `Z1` and `E5` reading `0` are used
  only by the start.
-/

@[expose] public section

namespace ConjectureMachines.Brocard23

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches nSteps_add
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Brocard27 (V tri tri_succ IsTri not_tri_between eight_dvd_factorial V_succ V_pos V_mod_four)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- 27-state Brocard reference machine (`brocard_27`). -/
abbrev reference : BundledMachine 2 := Machines.brocard27.bundle

/-- 23-state Brocard candidate machine (`brocard_23`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard23.bundle

/-- The 23-state Brocard machine (`brocard_23`), loaded from `artifacts/brocard_23/machine.txt`
in `Machines.lean`. -/
abbrev brocard23 : Machine 23 2 := Machines.brocard23

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

theorem nSteps_cons {M : Machine 23 2} {n : ℕ} {c c₁ c₂ : Cfg 23 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem stepR {q q' : Fin 23} {a b : Fin 2}
    (h : brocard23.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard23 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 23} {a b : Fin 2}
    (h : brocard23.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard23 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition Table

`0` = Eb, `1` = Ec, `2` = Ed, `3` = Ea, `4` = E2, `5` = E3, `6` = E4, `7` = E5, `8` = Bp,
`9` = T, `10` = Cs, `11` = Q, `12` = P1, `13` = P2, `14` = R1, `15` = R2,
`16` = R3, `17` = A, `18` = L2, `19` = L3, `20` = L4, `21` = L5, `22` = Z1.
-/

theorem sEb_0 (L R) : step brocard23 ⟨0, ⟨0, L, R⟩⟩ = some ⟨22, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sEb_1 (L R) : step brocard23 ⟨0, ⟨1, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEc_0 (L R) : step brocard23 ⟨1, ⟨0, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEc_1 (L R) : step brocard23 ⟨1, ⟨1, L, R⟩⟩ = some ⟨2, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEd_0 (L R) : step brocard23 ⟨2, ⟨0, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEd_1 (L R) : step brocard23 ⟨2, ⟨1, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEa_0 (L R) : step brocard23 ⟨3, ⟨0, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEa_1 (L R) : step brocard23 ⟨3, ⟨1, L, R⟩⟩ = some ⟨0, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE2_0 (L R) : step brocard23 ⟨4, ⟨0, L, R⟩⟩ = some ⟨5, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sE2_1 (L R) : step brocard23 ⟨4, ⟨1, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE3_0 (L R : ListBlank (Fin 2)) : step brocard23 ⟨5, ⟨0, L, R⟩⟩ = none := rfl
theorem sE3_1 (L R) : step brocard23 ⟨5, ⟨1, L, R⟩⟩ = some ⟨6, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sE4_0 (L R) : step brocard23 ⟨6, ⟨0, L, R⟩⟩ = some ⟨7, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sE4_1 (L R) : step brocard23 ⟨6, ⟨1, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE5_0 (L R) : step brocard23 ⟨7, ⟨0, L, R⟩⟩ = some ⟨13, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sE5_1 (L R) : step brocard23 ⟨7, ⟨1, L, R⟩⟩ = some ⟨8, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sBp_0 (L R) : step brocard23 ⟨8, ⟨0, L, R⟩⟩ = some ⟨18, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sBp_1 (L R) : step brocard23 ⟨8, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sT_0 (L R) : step brocard23 ⟨9, ⟨0, L, R⟩⟩ = some ⟨10, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sT_1 (L R) : step brocard23 ⟨9, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sCs_0 (L R) : step brocard23 ⟨10, ⟨0, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sCs_1 (L R) : step brocard23 ⟨10, ⟨1, L, R⟩⟩ = some ⟨10, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sQ_0 (L R) : step brocard23 ⟨11, ⟨0, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sQ_1 (L R) : step brocard23 ⟨11, ⟨1, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sP1_0 (L R) : step brocard23 ⟨12, ⟨0, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sP1_1 (L R) : step brocard23 ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sP2_0 (L R) : step brocard23 ⟨13, ⟨0, L, R⟩⟩ = some ⟨14, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sP2_1 (L R) : step brocard23 ⟨13, ⟨1, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sR1_0 (L R) : step brocard23 ⟨14, ⟨0, L, R⟩⟩ = some ⟨15, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR1_1 (L R) : step brocard23 ⟨14, ⟨1, L, R⟩⟩ = some ⟨14, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR2_0 (L R) : step brocard23 ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR2_1 (L R) : step brocard23 ⟨15, ⟨1, L, R⟩⟩ = some ⟨15, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR3_0 (L R) : step brocard23 ⟨16, ⟨0, L, R⟩⟩ = some ⟨17, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR3_1 (L R) : step brocard23 ⟨16, ⟨1, L, R⟩⟩ = some ⟨16, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sA_0 (L R) : step brocard23 ⟨17, ⟨0, L, R⟩⟩ = some ⟨8, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sA_1 (L R) : step brocard23 ⟨17, ⟨1, L, R⟩⟩ = some ⟨17, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sL2_0 (L R) : step brocard23 ⟨18, ⟨0, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sL2_1 (L R) : step brocard23 ⟨18, ⟨1, L, R⟩⟩ = some ⟨18, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sL3_0 (L R) : step brocard23 ⟨19, ⟨0, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sL3_1 (L R) : step brocard23 ⟨19, ⟨1, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sL4_0 (L R) : step brocard23 ⟨20, ⟨0, L, R⟩⟩ = some ⟨21, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sL4_1 (L R) : step brocard23 ⟨20, ⟨1, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sL5_0 (L R) : step brocard23 ⟨21, ⟨0, L, R⟩⟩ = some ⟨8, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sL5_1 (L R) : step brocard23 ⟨21, ⟨1, L, R⟩⟩ = some ⟨21, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sZ1_0 (L R) : step brocard23 ⟨22, ⟨0, L, R⟩⟩ = some ⟨6, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sZ1_1 (L R) : step brocard23 ⟨22, ⟨1, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R

/-- Runs the machine through a fixed sequence of steps on a concrete tape. -/
local macro "tm_run" : tactic => `(tactic| simp only [nSteps_succ, nSteps_zero, Option.bind_some,
  sEb_0, sEb_1, sEc_0, sEc_1, sEd_0, sEd_1, sEa_0, sEa_1, sE2_0, sE2_1, sE3_1, sE4_0, sE4_1,
  sE5_0, sE5_1, sBp_0, sBp_1, sT_0, sT_1, sCs_0, sCs_1, sQ_0, sQ_1, sP1_0, sP1_1, sP2_0, sP2_1,
  sR1_0, sR1_1, sR2_0, sR2_1, sR3_0, sR3_1, sA_0, sA_1, sL2_0, sL2_1, sL3_0, sL3_1, sL4_0,
  sL4_1, sL5_0, sL5_1, sZ1_0, sZ1_1,
  ErdosTernary15.Tape.mk'_cons, ErdosTernary15.Tape.mkL_cons, ErdosTernary15.Tape.mk'_B0, mkL_B0,
  ListBlank.append, B0_cons_zero])

/-! ## Sweeps over Ones -/

theorem sweepR {q : Fin 23}
    (h : ∀ L R, step brocard23 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard23 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) R = (ones k R).cons 1 from rfl,
      ErdosTernary15.Tape.mk'_cons, h, Option.bind_some, ih, ones_succ']

theorem sweepL {q : Fin 23}
    (h : ∀ L R, step brocard23 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard23 k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) L = (ones k L).cons 1 from rfl,
      ErdosTernary15.Tape.mkL_cons, h, Option.bind_some, ih, ones_succ']

theorem ones_zero (L : ListBlank (Fin 2)) : ones 0 L = L := rfl

theorem ones_zero_B0 : ones 0 B0 = B0 := rfl


/-! ## Tape Encoding and Configurations -/

/-- The counter: `u` ones, its hole, `v` ones. -/
def SR (u v : ℕ) : ListBlank (Fin 2) := ones u ((ones v B0).cons 0)

/-- The `C` copied cells, the separator `s`, the counter. -/
def CR (C u v : ℕ) : ListBlank (Fin 2) := ones C ((SR u v).cons 0)

/-- `b` cells of the template, the marker, then `CR`. -/
def MR (b C u v : ℕ) : ListBlank (Fin 2) := ones b ((CR C u v).cons 0)

/-- Left of the separator of `N`: `y` ones, the hole of `N`, `x` ones. -/
def NH (x y : ℕ) : ListBlank (Fin 2) := ones y ((ones x B0).cons 0)

theorem NH_zero (n : ℕ) : NH 0 n = ones n B0 := by
  rw [NH, ones_zero_B0, B0_cons_zero]

/-- The cursor `Bp` on the `a` -th cell of the template (on the separator of `N` if
`a = 0`), with `b` template cells to its right. -/
def pCfg (x y a b C u v : ℕ) : Cfg 23 2 := ⟨8, mkL (ones a ((NH x y).cons 0)) (MR b C u v)⟩

/-- End of a round: `Ea` on the first cell of the template, `N` has `n` cells. -/
def reCfg (n B C u v : ℕ) : Cfg 23 2 := ⟨3, Tape.mk' ((ones n B0).cons 0) (MR B C u v)⟩

/-! ## The Counter -/

/-- One push of the counter. -/
def push : ℕ × ℕ → ℕ × ℕ
  | (u + 1, v) => (u, v + 1)
  | (0, v) => (v, 1)

/-- The counter after `c` pushes from `(0, 0)`. -/
def sOf (c : ℕ) : ℕ × ℕ := push^[c] (0, 0)

theorem sOf_succ (c : ℕ) : sOf (c + 1) = push (sOf c) := by
  rw [sOf, sOf, Function.iterate_succ_apply']

theorem push_iterate_sOf (c k : ℕ) : push^[k] (sOf c) = sOf (c + k) := by
  rw [sOf, sOf, ← Function.iterate_add_apply, Nat.add_comm]

theorem tri_zero : tri 0 = 0 := rfl

theorem sOf_tri_add_aux (k : ℕ) (h : sOf (tri k) = (0, k)) :
    ∀ j, 1 ≤ j → j ≤ k → sOf (tri k + j) = (k + 1 - j, j) := by
  intro j
  induction j with
  | zero => intro h1; omega
  | succ j ih =>
    intro _ hjk
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [sOf_succ, Nat.add_zero, h]
      simp [push]
    · rw [← Nat.add_assoc, sOf_succ, ih hj (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, k + 1 - j = d + 1 := ⟨k - j, by omega⟩
      rw [hd]
      simp only [push]
      ext <;> (simp; try omega)

theorem sOf_tri (k : ℕ) : sOf (tri k) = (0, k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tri_succ, ← Nat.add_assoc, sOf_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.add_zero, ih]; rfl
    · rw [sOf_tri_add_aux k ih k hk le_rfl]
      obtain ⟨d, hd⟩ : ∃ d, k + 1 - k = d + 1 := ⟨0, by omega⟩
      rw [hd]
      simp only [push]
      ext <;> (simp; try omega)

theorem sOf_tri_add (k j : ℕ) (h1 : 1 ≤ j) (hk : j ≤ k) : sOf (tri k + j) = (k + 1 - j, j) :=
  sOf_tri_add_aux k (sOf_tri k) j h1 hk

theorem exists_tri_decomp (c : ℕ) : ∃ k j, j ≤ k ∧ c = tri k + j := by
  induction c with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ c ih =>
    obtain ⟨k, j, hjk, rfl⟩ := ih
    rcases Nat.lt_or_ge j k with h | h
    · exact ⟨k, j + 1, h, by omega⟩
    · refine ⟨k + 1, 0, Nat.zero_le _, ?_⟩
      rw [tri_succ]; omega

/-- The counter's first block is empty exactly at triangular numbers. -/
theorem sOf_fst_eq_zero_iff (c : ℕ) : (sOf c).1 = 0 ↔ IsTri c := by
  obtain ⟨k, j, hjk, rfl⟩ := exists_tri_decomp c
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.add_zero, sOf_tri]
    exact ⟨fun _ => ⟨k, rfl⟩, fun _ => rfl⟩
  · rw [sOf_tri_add k j hj hjk]
    constructor
    · intro h; simp at h; omega
    · intro h
      exfalso
      refine not_tri_between (k := k) (by omega) ?_ h
      rw [tri_succ]; omega

/-! ## One Copy Step -/

/-- The return trip: `R3` over the copies, `A` over the copied part of the template to the
cursor hole, which it fills; `Bp` is on the next cell to the left. -/
theorem ret (x y a b C u v : ℕ) :
    ∃ s, nSteps brocard23 s
      ⟨16, mkL (ones (C + 1) ((ones b ((ones a ((NH x y).cons 0)).cons 0)).cons 0))
        ((SR u v).cons 0)⟩ = some (pCfg x y a (b + 1) (C + 1) u v) := by
  set W := (NH x y).cons 0 with hW
  set L1 := (ones b ((ones a W).cons 0)).cons 0 with hL1
  have h₁ := sweepL sR3_1 (C + 1) L1 ((SR u v).cons 0)
  have h₂ : step brocard23 ⟨16, mkL L1 (ones (C + 1) ((SR u v).cons 0))⟩ =
      some ⟨17, mkL (ones b ((ones a W).cons 0)) ((CR (C + 1) u v).cons 0)⟩ := by
    rw [hL1, ErdosTernary15.Tape.mkL_cons, sR3_0]; rfl
  have h₃ := sweepL sA_1 b ((ones a W).cons 0) ((CR (C + 1) u v).cons 0)
  have h₄ : step brocard23 ⟨17, mkL ((ones a W).cons 0) (ones b ((CR (C + 1) u v).cons 0))⟩ =
      some (pCfg x y a (b + 1) (C + 1) u v) := by
    rw [ErdosTernary15.Tape.mkL_cons, sA_0]; rfl
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (step_one h₄)))⟩

/-- One copy step: the cursor moves one cell left, `C` gains a cell and the counter is pushed. -/
theorem copy_step (x y a b C u v : ℕ) :
    ∃ s, nSteps brocard23 s (pCfg x y (a + 1) b C u v) =
      some (pCfg x y a (b + 1) (C + 1) (push (u, v)).1 (push (u, v)).2) := by
  set W := (NH x y).cons 0 with hW
  set L1 := (ones b ((ones a W).cons 0)).cons 0 with hL1
  have h₁ : step brocard23 (pCfg x y (a + 1) b C u v) =
      some ⟨9, Tape.mk' ((ones a W).cons 0) (ones b ((CR C u v).cons 0))⟩ := by
    change step brocard23 ⟨8, mkL ((ones a W).cons 1) (MR b C u v)⟩ = _
    rw [ErdosTernary15.Tape.mkL_cons, sBp_1]; rfl
  have h₂ := sweepR sT_1 b ((ones a W).cons 0) ((CR C u v).cons 0)
  have h₃ : step brocard23 ⟨9, Tape.mk' (ones b ((ones a W).cons 0)) ((CR C u v).cons 0)⟩ =
      some ⟨10, Tape.mk' L1 (ones C ((SR u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sT_0]; rfl
  have h₄ := sweepR sCs_1 C L1 ((SR u v).cons 0)
  have h₅ : step brocard23 ⟨10, Tape.mk' (ones C L1) ((SR u v).cons 0)⟩ =
      some ⟨11, Tape.mk' (ones (C + 1) L1) (SR u v)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sCs_0]; rfl
  set L2 := (ones (C + 1) L1).cons 0 with hL2
  cases u with
  | succ u =>
    have h₆ : step brocard23 ⟨11, Tape.mk' (ones (C + 1) L1) (SR (u + 1) v)⟩ =
        some ⟨12, Tape.mk' L2 (ones u ((ones v B0).cons 0))⟩ := by
      change step brocard23 ⟨11, Tape.mk' (ones (C + 1) L1)
        ((ones u ((ones v B0).cons 0)).cons 1)⟩ = _
      rw [ErdosTernary15.Tape.mk'_cons, sQ_1]
    have h₇ := sweepR sP1_1 u L2 ((ones v B0).cons 0)
    have h₈ : step brocard23 ⟨12, Tape.mk' (ones u L2) ((ones v B0).cons 0)⟩ =
        some ⟨13, Tape.mk' ((ones u L2).cons 0) (ones v B0)⟩ := by
      rw [ErdosTernary15.Tape.mk'_cons, sP1_0]
    have h₉ := sweepR sP2_1 v ((ones u L2).cons 0) B0
    have h₁₀ : step brocard23 ⟨13, Tape.mk' (ones v ((ones u L2).cons 0)) B0⟩ =
        some ⟨14, mkL (ones v ((ones u L2).cons 0)) (B0.cons 1)⟩ := by
      rw [ErdosTernary15.Tape.mk'_B0, sP2_0]
    have h₁₁ := sweepL sR1_1 v ((ones u L2).cons 0) (B0.cons 1)
    have h₁₂ : step brocard23 ⟨14, mkL ((ones u L2).cons 0) (ones v (B0.cons 1))⟩ =
        some ⟨15, mkL (ones u L2) ((ones (v + 1) B0).cons 0)⟩ := by
      rw [ErdosTernary15.Tape.mkL_cons, sR1_0, ones_succ']
    have h₁₃ := sweepL sR2_1 u L2 ((ones (v + 1) B0).cons 0)
    have h₁₄ : step brocard23 ⟨15, mkL L2 (ones u ((ones (v + 1) B0).cons 0))⟩ =
        some ⟨16, mkL (ones (C + 1) L1) ((SR u (v + 1)).cons 0)⟩ := by
      rw [hL2, ErdosTernary15.Tape.mkL_cons, sR2_0]; rfl
    obtain ⟨s₁₅, h₁₅⟩ := ret x y a b C u (v + 1)
    exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
      (nSteps_cons h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (nSteps_cons h₈ (nSteps_bind_eq h₉
      (nSteps_cons h₁₀ (nSteps_bind_eq h₁₁ (nSteps_cons h₁₂ (nSteps_bind_eq h₁₃
      (nSteps_cons h₁₄ h₁₅)))))))))))))⟩
  | zero =>
    have h₆ : step brocard23 ⟨11, Tape.mk' (ones (C + 1) L1) (SR 0 v)⟩ =
        some ⟨12, Tape.mk' L2 (ones v B0)⟩ := by
      change step brocard23 ⟨11, Tape.mk' (ones (C + 1) L1) ((ones v B0).cons 0)⟩ = _
      rw [ErdosTernary15.Tape.mk'_cons, sQ_0]
    have h₇ := sweepR sP1_1 v L2 B0
    have h₈ : nSteps brocard23 3 ⟨12, Tape.mk' (ones v L2) B0⟩ =
        some ⟨15, mkL (ones v L2) ((B0.cons 1).cons 0)⟩ := by
      tm_run
    have h₉ := sweepL sR2_1 v L2 ((B0.cons 1).cons 0)
    have h₁₀ : step brocard23 ⟨15, mkL L2 (ones v ((B0.cons 1).cons 0))⟩ =
        some ⟨16, mkL (ones (C + 1) L1) ((SR v 1).cons 0)⟩ := by
      rw [hL2, ErdosTernary15.Tape.mkL_cons, sR2_0]; rfl
    obtain ⟨s₁₁, h₁₁⟩ := ret x y a b C v 1
    exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
      (nSteps_cons h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (nSteps_bind_eq h₈
      (nSteps_bind_eq h₉ (nSteps_cons h₁₀ h₁₁)))))))))⟩

/-- A whole copy of the template. -/
theorem copy_loop (x y : ℕ) : ∀ a b C (S : ℕ × ℕ), ∃ s, nSteps brocard23 s (pCfg x y a b C S.1
    S.2) =
    some (pCfg x y 0 (b + a) (C + a) (push^[a] S).1 (push^[a] S).2) := by
  intro a
  induction a with
  | zero => intro b C S; exact ⟨0, rfl⟩
  | succ a ih =>
    intro b C S
    obtain ⟨s₁, hs₁⟩ := copy_step x y a b C S.1 S.2
    obtain ⟨s₂, hs₂⟩ := ih (b + 1) (C + 1) (push S)
    refine ⟨s₁ + s₂, ?_⟩
    have e : push (S.1, S.2) = push S := rfl
    rw [e] at hs₁
    rw [Function.iterate_succ_apply, show b + (a + 1) = b + 1 + a by omega,
      show C + (a + 1) = C + 1 + a by omega]
    exact nSteps_bind_eq hs₁ hs₂

/-! ## End of a Copy -/

/-- `Bp` on the separator: `L2` fills the hole of `N`, `L3` opens the next one,
`L4`, `L5` return to the last cell of the template. -/
theorem pass_end_succ (x y b C u v : ℕ) :
    ∃ s, nSteps brocard23 s (pCfg x (y + 1) 0 b C u v) = some (pCfg (x + 1) y b 0 C u v) := by
  set H := (ones x B0).cons 0 with hH
  have h₁ : step brocard23 (pCfg x (y + 1) 0 b C u v) =
      some ⟨18, mkL (ones (y + 1) H) ((MR b C u v).cons 0)⟩ := by
    change step brocard23 ⟨8, mkL ((NH x (y + 1)).cons 0) (MR b C u v)⟩ = _
    rw [ErdosTernary15.Tape.mkL_cons, sBp_0]; rfl
  have h₂ := sweepL sL2_1 (y + 1) H ((MR b C u v).cons 0)
  have h₃ : step brocard23 ⟨18, mkL H (ones (y + 1) ((MR b C u v).cons 0))⟩ =
      some ⟨19, Tape.mk' (ones (x + 1) B0) ((ones y ((MR b C u v).cons 0)).cons 1)⟩ := by
    rw [hH, ErdosTernary15.Tape.mkL_cons, sL2_0]; rfl
  have h₄ : step brocard23 ⟨19, Tape.mk' (ones (x + 1) B0) ((ones y ((MR b C u v).cons 0)).cons
      1)⟩ =
      some ⟨20, Tape.mk' ((ones (x + 1) B0).cons 0) (ones y ((MR b C u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sL3_1]
  have h₅ := sweepR sL4_1 y ((ones (x + 1) B0).cons 0) ((MR b C u v).cons 0)
  have h₆ : step brocard23 ⟨20, Tape.mk' (ones y ((ones (x + 1) B0).cons 0)) ((MR b C u v).cons
      0)⟩ =
      some ⟨21, Tape.mk' ((NH (x + 1) y).cons 0) (ones b ((CR C u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sL4_0]; rfl
  have h₇ := sweepR sL5_1 b ((NH (x + 1) y).cons 0) ((CR C u v).cons 0)
  have h₈ : step brocard23 ⟨21, Tape.mk' (ones b ((NH (x + 1) y).cons 0)) ((CR C u v).cons 0)⟩ =
      some (pCfg (x + 1) y b 0 C u v) := by
    rw [ErdosTernary15.Tape.mk'_cons, sL5_0]; rfl
  exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_cons h₄
    (nSteps_bind_eq h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (step_one h₈)))))))⟩

/-- The last copy: `L2` fills the hole next to the separator, `L3` reads the separator and
the end of the round starts. -/
theorem pass_end_zero (x b C u v : ℕ) :
    nSteps brocard23 3 (pCfg x 0 0 b C u v) = some (reCfg (x + 1) b C u v) := by
  change nSteps brocard23 3 ⟨8, mkL (((ones x B0).cons 0).cons 0) (MR b C u v)⟩ =
    some ⟨3, Tape.mk' (((ones x B0).cons 1).cons 0) (MR b C u v)⟩
  tm_run

/-- All copies of a round. -/
theorem pass_loop (T : ℕ) : ∀ y x C (S : ℕ × ℕ), ∃ s, nSteps brocard23 s (pCfg x y T 0 C S.1 S.2) =
    some (reCfg (x + y + 1) T (C + (y + 1) * T) (push^[(y + 1) * T] S).1
      (push^[(y + 1) * T] S).2) := by
  intro y
  induction y with
  | zero =>
    intro x C S
    obtain ⟨s₁, hs₁⟩ := copy_loop x 0 T 0 C S
    have hs₂ := pass_end_zero x (0 + T) (C + T) (push^[T] S).1 (push^[T] S).2
    refine ⟨s₁ + 3, ?_⟩
    rw [show (0 + 1) * T = T by omega, show x + 0 + 1 = x + 1 by omega]
    rw [Nat.zero_add] at hs₂
    rw [Nat.zero_add] at hs₁
    exact nSteps_bind_eq hs₁ hs₂
  | succ y ih =>
    intro x C S
    obtain ⟨s₁, hs₁⟩ := copy_loop x (y + 1) T 0 C S
    rw [Nat.zero_add] at hs₁
    obtain ⟨s₂, hs₂⟩ := pass_end_succ x y T (C + T) (push^[T] S).1 (push^[T] S).2
    obtain ⟨s₃, hs₃⟩ := ih (x + 1) (C + T) (push^[T] S)
    refine ⟨s₁ + s₂ + s₃, ?_⟩
    rw [← Function.iterate_add_apply] at hs₃
    rw [show x + (y + 1) + 1 = x + 1 + y + 1 by omega,
      show C + (y + 1 + 1) * T = C + T + (y + 1) * T by ring,
      show (y + 1 + 1) * T = (y + 1) * T + T by ring]
    exact nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃

/-- A whole round: `N` has `n` cells, the template `T` is copied `n + 1` times. -/
theorem round (n T : ℕ) (S : ℕ × ℕ) :
    ∃ s, nSteps brocard23 s (pCfg 0 n T 0 0 S.1 S.2) =
      some (reCfg (n + 1) T ((n + 1) * T) (push^[(n + 1) * T] S).1 (push^[(n + 1) * T] S).2) := by
  obtain ⟨s, hs⟩ := pass_loop T n 0 0 S
  rw [show 0 + n + 1 = n + 1 by omega, Nat.zero_add] at hs
  exact ⟨s, hs⟩

/-! ## End of a Round: the Gate -/

/-- Four cells of the template bring `Ea` back to `Ea`. -/
theorem gate_four (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard23 4 ⟨3, Tape.mk' L (ones (k + 4) R)⟩ = some ⟨3, Tape.mk' (ones 4 L) (ones k R)⟩
        := by
  change nSteps brocard23 4 ⟨3, Tape.mk' L (((((ones k R).cons 1).cons 1).cons 1).cons 1)⟩ =
    some ⟨3, Tape.mk' ((((L.cons 1).cons 1).cons 1).cons 1) (ones k R)⟩
  tm_run

theorem gate_mult (j : ℕ) : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    nSteps brocard23 (4 * j) ⟨3, Tape.mk' L (ones (4 * j + k) R)⟩ =
      some ⟨3, Tape.mk' (ones (4 * j) L) (ones k R)⟩ := by
  induction j with
  | zero => intro k L R; simp only [Nat.mul_zero, Nat.zero_add, ones_zero]; rfl
  | succ j ih =>
    intro k L R
    have h₁ : nSteps brocard23 4 ⟨3, Tape.mk' L (ones (4 * (j + 1) + k) R)⟩ =
        some ⟨3, Tape.mk' (ones 4 L) (ones (4 * j + k) R)⟩ := by
      rw [show 4 * (j + 1) + k = 4 * j + k + 4 by omega]; exact gate_four _ L R
    have := nSteps_bind_eq h₁ (ih k (ones 4 L) R)
    rwa [← ones_add, show 4 * j + 4 = 4 * (j + 1) by omega,
      show 4 + 4 * j = 4 * (j + 1) by omega] at this

/-- `E4` crosses the copies, `E5` erases their last cell and `Bp` starts the next round on
the last cell of the merged block. -/
theorem merge (n D C u v : ℕ) :
    ∃ s, nSteps brocard23 s ⟨6, Tape.mk' (ones D ((ones n B0).cons 0)) (CR (C + 1) u v)⟩ =
      some (pCfg 0 n (C + D) 0 0 u v) := by
  set Y := ones D ((ones n B0).cons 0) with hY
  have h₁ := sweepR sE4_1 (C + 1) Y ((SR u v).cons 0)
  have h₂ : nSteps brocard23 2 ⟨6, Tape.mk' (ones (C + 1) Y) ((SR u v).cons 0)⟩ =
      some ⟨8, mkL (ones C Y) (((SR u v).cons 0).cons 0)⟩ := by
    change nSteps brocard23 2 ⟨6, Tape.mk' ((ones C Y).cons 1) ((SR u v).cons 0)⟩ = _
    tm_run
  have e : pCfg 0 n (C + D) 0 0 u v = ⟨8, mkL (ones C Y) (((SR u v).cons 0).cons 0)⟩ := by
    rw [pCfg, NH_zero, ones_add]; rfl
  rw [e]
  exact ⟨_, nSteps_bind_eq h₁ h₂⟩

/-- Residue `2`: no test. -/
theorem gate_two (n j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard23 s (reCfg n (4 * j + 2) (C + 1) u v) =
      some (pCfg 0 n (4 * j + 2 + (C + 1)) 0 0 u v) := by
  set NL := (ones n B0).cons 0 with hNL
  have h₁ := gate_mult j 2 NL ((CR (C + 1) u v).cons 0)
  have h₂ : nSteps brocard23 3 ⟨3, Tape.mk' (ones (4 * j) NL) (ones 2 ((CR (C + 1) u v).cons 0))⟩ =
      some ⟨6, Tape.mk' (ones (4 * j + 3) NL) (CR (C + 1) u v)⟩ := by
    change _ = some (⟨6, Tape.mk' ((((ones (4 * j) NL).cons 1).cons 1).cons 1) (CR (C + 1) u v)⟩ :
        Cfg 23 2)
    change nSteps brocard23 3 ⟨3, Tape.mk' (ones (4 * j) NL)
      ((((CR (C + 1) u v).cons 0).cons 1).cons 1)⟩ = _
    tm_run
  obtain ⟨s₃, hs₃⟩ := merge n (4 * j + 3) C u v
  refine ⟨4 * j + 3 + s₃, by omega, ?_⟩
  rw [show 4 * j + 2 + (C + 1) = C + (4 * j + 3) by omega]
  exact nSteps_bind_eq (nSteps_bind_eq h₁ h₂) hs₃

/-- Residue `3`: no test. -/
theorem gate_three (n j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard23 s (reCfg n (4 * j + 3) (C + 1) u v) =
      some (pCfg 0 n (4 * j + 3 + (C + 1)) 0 0 u v) := by
  set NL := (ones n B0).cons 0 with hNL
  have h₁ := gate_mult j 3 NL ((CR (C + 1) u v).cons 0)
  have h₂ : nSteps brocard23 4 ⟨3, Tape.mk' (ones (4 * j) NL) (ones 3 ((CR (C + 1) u v).cons 0))⟩ =
      some ⟨6, Tape.mk' (ones (4 * j + 4) NL) (CR (C + 1) u v)⟩ := by
    change _ = some (⟨6, Tape.mk' (((((ones (4 * j) NL).cons 1).cons 1).cons 1).cons 1)
      (CR (C + 1) u v)⟩ : Cfg 23 2)
    change nSteps brocard23 4 ⟨3, Tape.mk' (ones (4 * j) NL)
      (((((CR (C + 1) u v).cons 0).cons 1).cons 1).cons 1)⟩ = _
    tm_run
  obtain ⟨s₃, hs₃⟩ := merge n (4 * j + 4) C u v
  refine ⟨4 * j + 4 + s₃, by omega, ?_⟩
  rw [show 4 * j + 3 + (C + 1) = C + (4 * j + 4) by omega]
  exact nSteps_bind_eq (nSteps_bind_eq h₁ h₂) hs₃

/-- Residue `0`: `Ea` fills the marker, `E2` crosses the copies, and `E3` reads the
first cell of the counter. -/
theorem gate_zero_test (n j C u v : ℕ) :
    ∃ s, nSteps brocard23 s (reCfg n (4 * j) (C + 1) u v) =
      some ⟨5, Tape.mk' ((ones (C + 1) (ones (4 * j + 1) ((ones n B0).cons 0))).cons 0) (SR u v)⟩
          := by
  set NL := (ones n B0).cons 0 with hNL
  have h₁ := gate_mult j 0 NL ((CR (C + 1) u v).cons 0)
  rw [Nat.add_zero, ones_zero] at h₁
  change ∃ s, nSteps brocard23 s ⟨3, Tape.mk' NL (ones (4 * j) ((CR (C + 1) u v).cons 0))⟩ = _
  have h₂ : step brocard23 ⟨3, Tape.mk' (ones (4 * j) NL) ((CR (C + 1) u v).cons 0)⟩ =
      some ⟨4, Tape.mk' (ones (4 * j + 1) NL) (ones (C + 1) ((SR u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sEa_0]; rfl
  have h₃ := sweepR sE2_1 (C + 1) (ones (4 * j + 1) NL) ((SR u v).cons 0)
  have h₄ : step brocard23 ⟨4, Tape.mk' (ones (C + 1) (ones (4 * j + 1) NL)) ((SR u v).cons 0)⟩ =
      some ⟨5, Tape.mk' ((ones (C + 1) (ones (4 * j + 1) NL)).cons 0) (SR u v)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sE2_0]
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (step_one h₄)))⟩

/-- Residue `0` with a nonempty first block of the counter: no halt. -/
theorem gate_zero_pass (n j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard23 s (reCfg n (4 * j) (C + 1) (u + 1) v) =
      some (pCfg 0 n (4 * j + (C + 1)) 0 0 (u + 1) v) := by
  obtain ⟨s₁, h₁⟩ := gate_zero_test n j C (u + 1) v
  set Z := ones (C + 1) (ones (4 * j + 1) ((ones n B0).cons 0)) with hZ
  have h₂ : nSteps brocard23 3 ⟨5, Tape.mk' (Z.cons 0) (SR (u + 1) v)⟩ =
      some ⟨8, mkL (ones C (ones (4 * j + 1) ((ones n B0).cons 0)))
        (((SR (u + 1) v).cons 0).cons 0)⟩ := by
    change nSteps brocard23 3 ⟨5, Tape.mk' (((ones C (ones (4 * j + 1) ((ones n B0).cons 0))).cons
        1).cons 0)
      ((ones u ((ones v B0).cons 0)).cons 1)⟩ =
      some ⟨8, mkL (ones C (ones (4 * j + 1) ((ones n B0).cons 0)))
        ((((ones u ((ones v B0).cons 0)).cons 1).cons 0).cons 0)⟩
    tm_run
  refine ⟨s₁ + 3, by omega, ?_⟩
  have e : pCfg 0 n (4 * j + (C + 1)) 0 0 (u + 1) v =
      ⟨8, mkL (ones C (ones (4 * j + 1) ((ones n B0).cons 0))) (((SR (u + 1) v).cons 0).cons 0)⟩
          := by
    rw [pCfg, NH_zero, show 4 * j + (C + 1) = C + (4 * j + 1) by omega, ones_add]; rfl
  rw [e]
  exact nSteps_bind_eq h₁ h₂

/-- Residue `0` with an empty first block (a triangular block): `E3` reads `0` and halts. -/
theorem gate_zero_halt (n j C v : ℕ) :
    ∃ s cfg, nSteps brocard23 s (reCfg n (4 * j) (C + 1) 0 v) = some cfg ∧
      step brocard23 cfg = none := by
  obtain ⟨s₁, h₁⟩ := gate_zero_test n j C 0 v
  refine ⟨s₁, _, h₁, ?_⟩
  change step brocard23 ⟨5, Tape.mk' _ ((ones v B0).cons 0)⟩ = none
  rw [ErdosTernary15.Tape.mk'_cons, sE3_0]

/-! ## Start (State `0` on the Blank Tape) -/

theorem init_eq : (init : Cfg 23 2) = ⟨0, Tape.mk' B0 B0⟩ := rfl

theorem start₁ : nSteps brocard23 10 ⟨0, Tape.mk' B0 B0⟩ =
    some ⟨18, Tape.mk' B0 (((((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons
        0).cons 0).cons 1).cons 0).cons 0)⟩ := by
  tm_run

theorem start₂ : nSteps brocard23 10
    ⟨18, Tape.mk' B0 (((((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons 0).cons
        0).cons 1).cons 0).cons 0)⟩ =
    some ⟨13, Tape.mk' ((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 0).cons 1).cons 0).cons 0)
        (((B0.cons 1).cons 0).cons 0)⟩ := by
  tm_run

theorem start₃ : nSteps brocard23 10
    ⟨13, Tape.mk' ((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 0).cons 1).cons 0).cons 0)
        (((B0.cons 1).cons 0).cons 0)⟩ =
    some ⟨0, Tape.mk' ((((B0.cons 1).cons 1).cons 0).cons 1) (((((((B0.cons 1).cons 0).cons
        1).cons 0).cons 0).cons 1).cons 0)⟩ := by
  tm_run

theorem start₄ : nSteps brocard23 10
    ⟨0, Tape.mk' ((((B0.cons 1).cons 1).cons 0).cons 1) (((((((B0.cons 1).cons 0).cons 1).cons
        0).cons 0).cons 1).cons 0)⟩ =
    some ⟨14, Tape.mk' ((((((((((B0.cons 1).cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons
        1).cons 0).cons 0) ((B0.cons 1).cons 1)⟩ := by
  tm_run

theorem start₅ : nSteps brocard23 10
    ⟨14, Tape.mk' ((((((((((B0.cons 1).cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons
        1).cons 0).cons 0) ((B0.cons 1).cons 1)⟩ =
    some (reCfg 3 2 1 0 2) := by
  change _ = some (⟨3, Tape.mk' ((((B0.cons 1).cons 1).cons 1).cons 0) ((((((((B0.cons 1).cons
      1).cons 0).cons 0).cons 1).cons 0).cons 1).cons 1)⟩ : Cfg 23 2)
  tm_run

/-- From the blank tape the machine reaches the end of round `4` in `50` steps: `N` has `3`
cells, the template `2`, the copies `1`, and the counter is `sOf 3 = (0, 2)`. The start uses the
cells that are never used later: `Eb` reading `0` (residue `1` of the gate), `Z1`, and `E5`
reading `0`. -/
theorem start : nSteps brocard23 50 init = some (reCfg 3 2 1 0 2) := by
  rw [init_eq]
  exact nSteps_bind_eq start₁ (nSteps_bind_eq start₂ (nSteps_bind_eq start₃
    (nSteps_bind_eq start₄ start₅)))

/-! ## Stages -/

theorem V_succ' {m : ℕ} (hm : 4 ≤ m) : V (m + 1) = V m + m * V m := by
  rw [V_succ hm]; ring

/-- The template at the end of round `m + 1 ≥ 5` is `V m`; its residue modulo `4` is never `1`,
so the cell of residue `1` (used by the start) is never read again. -/
theorem V_mod_ne_one {m : ℕ} (hm : 4 ≤ m) : V m % 4 ≠ 1 := by
  rcases Nat.lt_or_ge m 8 with h | h
  · obtain rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    all_goals decide
  · rw [V_mod_four h]; omega

theorem V_mod_ne_zero {m : ℕ} (hm : 4 ≤ m) (h : m ≤ 7) : V m % 4 ≠ 0 := by
  obtain rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  all_goals decide

/-- The end of round `m + 1` (`m ≥ 4`): `N` has `m` cells, the template `V m`, the copies
`m · V m`, and the counter has seen `V (m + 1) = (m + 1)! / 8` cells. -/
def stage (m : ℕ) : Cfg 23 2 :=
  reCfg m (V m) (m * V m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2

/-- The gate does not halt: it merges the block and the next round starts. -/
theorem gate_pass {m B C : ℕ} (u v : ℕ) (hB : B % 4 ≠ 1) (h : ¬ (B % 4 = 0 ∧ u = 0)) :
    ∃ s, 1 ≤ s ∧ nSteps brocard23 s (reCfg m B (C + 1) u v) =
      some (pCfg 0 m (B + (C + 1)) 0 0 u v) := by
  have hdm := Nat.div_add_mod B 4
  have hlt : B % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize B / 4 = j at hdm
  generalize hr : B % 4 = r at hdm hlt hB h
  subst hdm
  match r, hlt, hB, h with
  | 0, _, _, h =>
    cases u with
    | zero => exact absurd ⟨rfl, rfl⟩ h
    | succ u' =>
      rw [Nat.add_zero]
      exact gate_zero_pass m j C u' v
  | 1, _, hB, _ => exact absurd rfl hB
  | 2, _, _, _ => exact gate_two m j C u v
  | 3, _, _, _ => exact gate_three m j C u v

theorem stage_next {m : ℕ} (hm : 4 ≤ m) (h : ¬ (V m % 4 = 0 ∧ IsTri (V (m + 1)))) :
    ∃ s, 1 ≤ s ∧ nSteps brocard23 s (stage m) = some (stage (m + 1)) := by
  have hB := V_pos hm
  obtain ⟨C, hC⟩ : ∃ C, m * V m = C + 1 := ⟨m * V m - 1, by
    have : 1 ≤ m * V m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega⟩
  set S := sOf (V (m + 1)) with hS
  have hg : ¬ (V m % 4 = 0 ∧ S.1 = 0) := by
    rintro ⟨h1, h2⟩; exact h ⟨h1, (sOf_fst_eq_zero_iff _).mp h2⟩
  obtain ⟨s₁, hs₁1, hs₁⟩ := gate_pass (m := m) (C := C) S.1 S.2 (V_mod_ne_one hm) hg
  obtain ⟨s₂, hs₂⟩ := round m (V m + (C + 1)) S
  refine ⟨s₁ + s₂, by omega, ?_⟩
  have e1 : V m + (C + 1) = V (m + 1) := by rw [V_succ' hm, hC]
  rw [e1, push_iterate_sOf] at hs₂
  have e2 : V (m + 1) + (m + 1) * V (m + 1) = V (m + 1 + 1) := (V_succ' (by omega)).symm
  rw [e2] at hs₂
  change nSteps brocard23 (s₁ + s₂) (reCfg m (V m) (m * V m) S.1 S.2) =
    some (reCfg (m + 1) (V (m + 1)) ((m + 1) * V (m + 1)) (sOf (V (m + 1 + 1))).1
      (sOf (V (m + 1 + 1))).2)
  rw [hC]
  rw [e1] at hs₁
  exact nSteps_bind_eq hs₁ hs₂

/-- From round `9` on, a triangular block halts the machine. -/
theorem stage_halt {m : ℕ} (hm : 8 ≤ m) (h : IsTri (V (m + 1))) :
    ∃ s cfg, nSteps brocard23 s (stage m) = some cfg ∧ step brocard23 cfg = none := by
  have hB := V_pos (show 4 ≤ m by omega)
  obtain ⟨C, hC⟩ : ∃ C, m * V m = C + 1 := ⟨m * V m - 1, by
    have : 1 ≤ m * V m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega⟩
  have h0 : (sOf (V (m + 1))).1 = 0 := (sOf_fst_eq_zero_iff _).mpr h
  have h4 : V m = 4 * (V m / 4) := by have := V_mod_four hm; omega
  obtain ⟨s, cfg, hs, hnone⟩ := gate_zero_halt m (V m / 4) C (sOf (V (m + 1))).2
  refine ⟨s, cfg, ?_, hnone⟩
  change nSteps brocard23 s (reCfg m (V m) (m * V m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2) = _
  rw [hC, h0, ← h4] at *
  rw [← h4] at hs
  exact hs

/-- The start reaches `stage 4` (the end of round `5`). -/
theorem start_stage : ∃ s, 4 ≤ s ∧ nSteps brocard23 s init = some (stage 4) := by
  obtain ⟨s₂, -, hs₂⟩ := gate_two 3 0 0 0 2
  obtain ⟨s₃, hs₃⟩ := round 3 3 (0, 2)
  refine ⟨50 + s₂ + s₃, by omega, ?_⟩
  have e : stage 4 = reCfg (3 + 1) 3 ((3 + 1) * 3) (push^[(3 + 1) * 3] (0, 2)).1
      (push^[(3 + 1) * 3] (0, 2)).2 := by
    have h3 : ((0, 2) : ℕ × ℕ) = sOf 3 := rfl
    rw [h3, push_iterate_sOf]
    rfl
  rw [e]
  exact nSteps_bind_eq (nSteps_bind_eq start hs₂) hs₃

/-! ## Halting Equivalence -/

theorem not_isTri_V8 : ¬ IsTri (V 8) :=
  not_tri_between (k := 99) (by decide) (by decide)

/-- No counterexample with `9 ≤ m ≤ K`. -/
def Clear (K : ℕ) : Prop := ∀ m, 9 ≤ m → m ≤ K → ¬ IsTri (V m)

theorem clear_or_witness (K : ℕ) : Clear K ∨ ∃ m, 9 ≤ m ∧ m ≤ K ∧ IsTri (V m) := by
  induction K with
  | zero => exact Or.inl fun m h9 h0 => absurd (le_trans h9 h0) (by decide)
  | succ K ih =>
    rcases ih with hc | ⟨m, hm9, hmK, hm⟩
    · by_cases hK : 9 ≤ K + 1
      · by_cases ht : IsTri (V (K + 1))
        · exact Or.inr ⟨K + 1, hK, le_rfl, ht⟩
        · refine Or.inl fun m h9 hK1 => ?_
          rcases Nat.lt_or_ge m (K + 1) with h | h
          · exact hc m h9 (by omega)
          · rw [show m = K + 1 by omega]; exact ht
      · exact Or.inl fun m h9 hK1 => absurd (le_trans h9 hK1) hK
    · exact Or.inr ⟨m, hm9, by omega, hm⟩

/-- Without a counterexample up to `m + 1`, the machine reaches `stage m` in at least `m` steps. -/
theorem reach (m : ℕ) (hm : 4 ≤ m) (hc : Clear (m + 1)) :
    ∃ s, m ≤ s ∧ nSteps brocard23 s init = some (stage m) := by
  induction m, hm using Nat.le_induction with
  | base => exact start_stage
  | succ m hm ih =>
    obtain ⟨s₁, hs₁m, hs₁⟩ := ih fun k h9 hk => hc k h9 (by omega)
    have hcond : ¬ (V m % 4 = 0 ∧ IsTri (V (m + 1))) := by
      rintro ⟨h0, ht⟩
      rcases Nat.lt_or_ge m 8 with h | h
      · exact V_mod_ne_zero hm (by omega) h0
      · exact hc (m + 1) (by omega) (by omega) ht
    obtain ⟨s₂, hs₂1, hs₂⟩ := stage_next hm hcond
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-- The first counterexample halts the machine. -/
theorem halt_of (n : ℕ) (hn : 9 ≤ n) (h : IsTri (V n)) (hc : Clear (n - 1)) :
    ∃ s cfg, nSteps brocard23 s init = some cfg ∧ step brocard23 cfg = none := by
  obtain ⟨s₁, -, hs₁⟩ := reach (n - 2) (by omega) (by
    intro k h9 hk; exact hc k h9 (by omega))
  have hcond : ¬ (V (n - 2) % 4 = 0 ∧ IsTri (V (n - 2 + 1))) := by
    rintro ⟨-, ht⟩
    rcases Nat.lt_or_ge (n - 2 + 1) 9 with h' | h'
    · rw [show n - 2 + 1 = 8 by omega] at ht; exact not_isTri_V8 ht
    · exact hc (n - 2 + 1) h' (by omega) ht
  obtain ⟨s₂, -, hs₂⟩ := stage_next (show 4 ≤ n - 2 by omega) hcond
  obtain ⟨s₃, cfg, hs₃, hnone⟩ := stage_halt (m := n - 1) (by omega)
    (by rw [show n - 1 + 1 = n by omega]; exact h)
  rw [show n - 2 + 1 = n - 1 by omega] at hs₂
  exact ⟨s₁ + s₂ + s₃, cfg, nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃, hnone⟩

/-- The least counterexample has none below it. -/
theorem first_witness (n : ℕ) : 9 ≤ n → IsTri (V n) →
    ∃ m, 9 ≤ m ∧ IsTri (V m) ∧ Clear (m - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h9 hn
  rcases clear_or_witness (n - 1) with hc | ⟨m, hm9, hmn, hm⟩
  · exact ⟨n, h9, hn, hc⟩
  · exact ih m (by omega) hm9 hm

/-- The 23-state machine halts on the blank tape if and only if `n! / 8` is triangular for some
`n ≥ 8`. -/
theorem halts_brocard23_iff_exists_tri :
    ConjectureMachines.Halts brocard23 ↔ ∃ n, 8 ≤ n ∧ IsTri (V n) := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clear_or_witness (k + 9) with hc | ⟨m, hm9, -, hm⟩
    · obtain ⟨s, hks, hs⟩ := reach (k + 8) (by omega) hc
      rw [nSteps_eq_none_of_step_none s hk hnone (by omega)] at hs
      cases hs
    · exact ⟨m, by omega, hm⟩
  · rintro ⟨n, h8, hn⟩
    have h9 : 9 ≤ n := by
      rcases Nat.lt_or_ge n 9 with h | h
      · exact absurd (show n = 8 by omega ▸ hn) not_isTri_V8
      · exact h
    obtain ⟨m, hm9, hm, hc⟩ := first_witness n h9 hn
    obtain ⟨s, cfg, hs, hnone⟩ := halt_of m hm9 hm hc
    rw [Part.dom_iff_mem]
    exact ⟨cfg, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

/-- The 23-state candidate machine halts on the blank tape if and only if the 27-state reference
machine `brocard_27` does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_brocard23_iff_exists_tri.trans Brocard27.halts_brocard27_iff_exists_tri.symm

/-- The candidate has 4 fewer states than the 27-state reference (`23 < 27`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by decide

end ConjectureMachines.Brocard23
