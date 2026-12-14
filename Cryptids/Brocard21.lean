/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard22

/-!
# Brocard21

The 21-state Turing machine `brocard_21` halts on the blank tape if and only if `n! / 8` is a
triangular number for some `n ≥ 8`, i.e. if and only if Brocard's problem `n! + 1 = m ^ 2` has a
solution with `n > 7`.

## One gate walk

This machine keeps the tape layout and the multiplication of `brocard_22`. In `brocard_22` the
gate crosses the template with `Ea`–`Ed`, counting it modulo `4`, and then crosses the copies
with `E2`. Here `Ea`–`Ed` cross both blocks: `Ea` reading the marker fills it and goes on in
`Ed`, and `Ed` reading the separator behind the copies steps into the counter. From round `9`
on (`m ≥ 8`) the template `m! / 8` and the copies `m · m! / 8` are both multiples of `4`, so the
walk ends in `Ed` exactly as needed and `E2` is not used.

Before that the template has residue `2` and no test is made: `Ec` reading the marker fills it,
the new state `Z` and `E3` step back over two cells of the template, and `E4`, `E5` merge the
blocks as in `brocard_22`. The start is new as well, and the state `Z1` that `brocard_22` uses
only in its start is dropped. The machine starts in `Ec`. The start uses `Z` and the entries of
`E5` and `Eb` for `0`, and after `83` steps it is in a copy pass. Two passes and two rounds later
it is in the configuration that `brocard_22` has at the end of its round `7` (`start_stage`).
-/

@[expose] public section

namespace ConjectureMachines.Brocard21

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches nSteps_add
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Brocard27 (V IsTri V_pos V_mod_four)
open Brocard23 (SR CR MR NH NH_zero sOf push sOf_fst_eq_zero_iff push_iterate_sOf
  V_succ' V_mod_ne_one V_mod_ne_zero Clear clear_or_witness first_witness not_isTri_V8
  mkL_B0 ones_zero)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- 22-state Brocard reference machine (`brocard_22`). -/
abbrev reference : BundledMachine 2 := Machines.brocard22.bundle

/-- 21-state Brocard candidate machine (`brocard_21`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard21.bundle

/-- The 21-state Brocard machine (`brocard_21`), loaded from `artifacts/brocard_21/machine.txt`
in `Machines.lean`. -/
abbrev brocard21 : Machine 21 2 := Machines.brocard21

theorem nSteps_cons {M : Machine 21 2} {n : ℕ} {c c₁ c₂ : Cfg 21 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem stepR {q q' : Fin 21} {a b : Fin 2}
    (h : brocard21.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard21 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 21} {a b : Fin 2}
    (h : brocard21.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard21 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition Table

`0` = Ec, `1` = E3, `2` = E5, `3` = Bp, `4` = T, `5` = Cs, `6` = Q, `7` = P1, `8` = P2, `9` =
Look, `10` = R1, `11` = R2, `12` = R3, `13` = A, `14` = L2, `15` = L3, `16` = Ea, `17` = Eb,
`18` = Ed, `19` = E4, `20` = Z.
-/

theorem sEc_0 (L R) : step brocard21 ⟨0, ⟨0, L, R⟩⟩ = some ⟨20, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sEc_1 (L R) : step brocard21 ⟨0, ⟨1, L, R⟩⟩ = some ⟨18, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE3_0 (L R : ListBlank (Fin 2)) : step brocard21 ⟨1, ⟨0, L, R⟩⟩ = none := rfl
theorem sE3_1 (L R) : step brocard21 ⟨1, ⟨1, L, R⟩⟩ = some ⟨19, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sE5_0 (L R) : step brocard21 ⟨2, ⟨0, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sE5_1 (L R) : step brocard21 ⟨2, ⟨1, L, R⟩⟩ = some ⟨3, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sBp_0 (L R) : step brocard21 ⟨3, ⟨0, L, R⟩⟩ = some ⟨14, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sBp_1 (L R) : step brocard21 ⟨3, ⟨1, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sT_0 (L R) : step brocard21 ⟨4, ⟨0, L, R⟩⟩ = some ⟨5, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sT_1 (L R) : step brocard21 ⟨4, ⟨1, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sCs_0 (L R) : step brocard21 ⟨5, ⟨0, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sCs_1 (L R) : step brocard21 ⟨5, ⟨1, L, R⟩⟩ = some ⟨5, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sQ_0 (L R) : step brocard21 ⟨6, ⟨0, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sQ_1 (L R) : step brocard21 ⟨6, ⟨1, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sP1_0 (L R) : step brocard21 ⟨7, ⟨0, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sP1_1 (L R) : step brocard21 ⟨7, ⟨1, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sP2_0 (L R) : step brocard21 ⟨8, ⟨0, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sP2_1 (L R) : step brocard21 ⟨8, ⟨1, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sLook_0 (L R) : step brocard21 ⟨9, ⟨0, L, R⟩⟩ = some ⟨10, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sLook_1 (L R) : step brocard21 ⟨9, ⟨1, L, R⟩⟩ = some ⟨2, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR1_0 (L R) : step brocard21 ⟨10, ⟨0, L, R⟩⟩ = some ⟨11, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR1_1 (L R) : step brocard21 ⟨10, ⟨1, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR2_0 (L R) : step brocard21 ⟨11, ⟨0, L, R⟩⟩ = some ⟨12, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR2_1 (L R) : step brocard21 ⟨11, ⟨1, L, R⟩⟩ = some ⟨11, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR3_0 (L R) : step brocard21 ⟨12, ⟨0, L, R⟩⟩ = some ⟨13, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR3_1 (L R) : step brocard21 ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sA_0 (L R) : step brocard21 ⟨13, ⟨0, L, R⟩⟩ = some ⟨3, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sA_1 (L R) : step brocard21 ⟨13, ⟨1, L, R⟩⟩ = some ⟨13, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sL2_0 (L R) : step brocard21 ⟨14, ⟨0, L, R⟩⟩ = some ⟨15, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sL2_1 (L R) : step brocard21 ⟨14, ⟨1, L, R⟩⟩ = some ⟨14, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sL3_0 (L R) : step brocard21 ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sL3_1 (L R) : step brocard21 ⟨15, ⟨1, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sEa_0 (L R) : step brocard21 ⟨16, ⟨0, L, R⟩⟩ = some ⟨18, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEa_1 (L R) : step brocard21 ⟨16, ⟨1, L, R⟩⟩ = some ⟨17, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEb_0 (L R) : step brocard21 ⟨17, ⟨0, L, R⟩⟩ = some ⟨15, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sEb_1 (L R) : step brocard21 ⟨17, ⟨1, L, R⟩⟩ = some ⟨0, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEd_0 (L R) : step brocard21 ⟨18, ⟨0, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sEd_1 (L R) : step brocard21 ⟨18, ⟨1, L, R⟩⟩ = some ⟨16, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE4_0 (L R) : step brocard21 ⟨19, ⟨0, L, R⟩⟩ = some ⟨2, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sE4_1 (L R) : step brocard21 ⟨19, ⟨1, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sZ_0 (L R) : step brocard21 ⟨20, ⟨0, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sZ_1 (L R) : step brocard21 ⟨20, ⟨1, L, R⟩⟩ = some ⟨1, mkL L (R.cons 1)⟩ := stepL rfl L R

/-- Runs the machine through a fixed sequence of steps on a concrete tape. -/
local macro "tm_run" : tactic => `(tactic| simp only [nSteps_succ, nSteps_zero, Option.bind_some,
  sEc_0, sEc_1, sE3_1, sE5_0, sE5_1, sBp_0, sBp_1, sT_0, sT_1, sCs_0, sCs_1, sQ_0, sQ_1, sP1_0,
  sP1_1, sP2_0, sP2_1, sLook_0, sLook_1, sR1_0, sR1_1, sR2_0, sR2_1, sR3_0, sR3_1, sA_0, sA_1,
  sL2_0, sL2_1, sL3_0, sL3_1, sEa_0, sEa_1, sEb_0, sEb_1, sEd_0, sEd_1, sE4_0, sE4_1, sZ_0, sZ_1,
  ErdosTernary15.Tape.mk'_cons, ErdosTernary15.Tape.mkL_cons, ErdosTernary15.Tape.mk'_B0, mkL_B0,
  ListBlank.append, B0_cons_zero])

/-! ## Sweeps over Ones -/

theorem sweepR {q : Fin 21}
    (h : ∀ L R, step brocard21 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard21 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) R = (ones k R).cons 1 from rfl,
      ErdosTernary15.Tape.mk'_cons, h, Option.bind_some, ih, ones_succ']

theorem sweepL {q : Fin 21}
    (h : ∀ L R, step brocard21 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard21 k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) L = (ones k L).cons 1 from rfl,
      ErdosTernary15.Tape.mkL_cons, h, Option.bind_some, ih, ones_succ']

/-- The cursor `Bp` on the `a` -th cell of the template (on the cell left of it if `a = 0`), with
`b` template cells to its right. `W` is the tape to the left of the template. -/
def pW (W : ListBlank (Fin 2)) (a b C u v : ℕ) : Cfg 21 2 := ⟨3, mkL (ones a W) (MR b C u v)⟩

/-- `Ea` on the first cell of the template; `W` is the tape to its left. -/
def eW (W : ListBlank (Fin 2)) (B C u v : ℕ) : Cfg 21 2 := ⟨16, Tape.mk' W (MR B C u v)⟩

/-- The cursor in a round: left of the template are the separator, `y` cells of `N`, the hole
of `N` and `x` more cells of `N`. -/
def pCfg (x y a b C u v : ℕ) : Cfg 21 2 := pW ((NH x y).cons 0) a b C u v

/-- End of a round: `Ea` on the first cell of the template, `N` has `n` cells. -/
def reCfg (n B C u v : ℕ) : Cfg 21 2 := eW ((ones n B0).cons 0) B C u v

theorem pCfg_zero (n a b C u v : ℕ) :
    pCfg 0 n a b C u v = pW ((ones n B0).cons 0) a b C u v := by
  rw [pCfg, NH_zero]

/-! ## One Copy Step -/

/-- The return trip: `R3` over the copies, `A` over the copied part of the template to the
cursor hole, which it fills; `Bp` is on the next cell to the left. -/
theorem ret (W : ListBlank (Fin 2)) (a b C u v : ℕ) :
    ∃ s, nSteps brocard21 s
      ⟨12, mkL (ones (C + 1) ((ones b ((ones a W).cons 0)).cons 0))
        ((SR u v).cons 0)⟩ = some (pW W a (b + 1) (C + 1) u v) := by
  set L1 := (ones b ((ones a W).cons 0)).cons 0 with hL1
  have h₁ := sweepL sR3_1 (C + 1) L1 ((SR u v).cons 0)
  have h₂ : step brocard21 ⟨12, mkL L1 (ones (C + 1) ((SR u v).cons 0))⟩ =
      some ⟨13, mkL (ones b ((ones a W).cons 0)) ((CR (C + 1) u v).cons 0)⟩ := by
    rw [hL1, ErdosTernary15.Tape.mkL_cons, sR3_0]; rfl
  have h₃ := sweepL sA_1 b ((ones a W).cons 0) ((CR (C + 1) u v).cons 0)
  have h₄ : step brocard21 ⟨13, mkL ((ones a W).cons 0) (ones b ((CR (C + 1) u v).cons 0))⟩ =
      some (pW W a (b + 1) (C + 1) u v) := by
    rw [ErdosTernary15.Tape.mkL_cons, sA_0]; rfl
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (step_one h₄)))⟩

/-- One copy step: the cursor moves one cell left, `C` gains a cell and the counter is pushed. -/
theorem copy_step (W : ListBlank (Fin 2)) (a b C u v : ℕ) :
    ∃ s, nSteps brocard21 s (pW W (a + 1) b C u v) =
      some (pW W a (b + 1) (C + 1) (push (u, v)).1 (push (u, v)).2) := by
  set L1 := (ones b ((ones a W).cons 0)).cons 0 with hL1
  have h₁ : step brocard21 (pW W (a + 1) b C u v) =
      some ⟨4, Tape.mk' ((ones a W).cons 0) (ones b ((CR C u v).cons 0))⟩ := by
    change step brocard21 ⟨3, mkL ((ones a W).cons 1) (MR b C u v)⟩ = _
    rw [ErdosTernary15.Tape.mkL_cons, sBp_1]; rfl
  have h₂ := sweepR sT_1 b ((ones a W).cons 0) ((CR C u v).cons 0)
  have h₃ : step brocard21 ⟨4, Tape.mk' (ones b ((ones a W).cons 0)) ((CR C u v).cons 0)⟩ =
      some ⟨5, Tape.mk' L1 (ones C ((SR u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sT_0]; rfl
  have h₄ := sweepR sCs_1 C L1 ((SR u v).cons 0)
  have h₅ : step brocard21 ⟨5, Tape.mk' (ones C L1) ((SR u v).cons 0)⟩ =
      some ⟨6, Tape.mk' (ones (C + 1) L1) (SR u v)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sCs_0]; rfl
  set L2 := (ones (C + 1) L1).cons 0 with hL2
  cases u with
  | succ u =>
    have h₆ : step brocard21 ⟨6, Tape.mk' (ones (C + 1) L1) (SR (u + 1) v)⟩ =
        some ⟨7, Tape.mk' L2 (ones u ((ones v B0).cons 0))⟩ := by
      change step brocard21 ⟨6, Tape.mk' (ones (C + 1) L1)
        ((ones u ((ones v B0).cons 0)).cons 1)⟩ = _
      rw [ErdosTernary15.Tape.mk'_cons, sQ_1]
    have h₇ := sweepR sP1_1 u L2 ((ones v B0).cons 0)
    have h₈ : step brocard21 ⟨7, Tape.mk' (ones u L2) ((ones v B0).cons 0)⟩ =
        some ⟨8, Tape.mk' ((ones u L2).cons 0) (ones v B0)⟩ := by
      rw [ErdosTernary15.Tape.mk'_cons, sP1_0]
    have h₉ := sweepR sP2_1 v ((ones u L2).cons 0) B0
    have h₁₀ : nSteps brocard21 3 ⟨8, Tape.mk' (ones v ((ones u L2).cons 0)) B0⟩ =
        some ⟨10, mkL (ones v ((ones u L2).cons 0)) (B0.cons 1)⟩ := by
      tm_run
    have h₁₁ := sweepL sR1_1 v ((ones u L2).cons 0) (B0.cons 1)
    have h₁₂ : step brocard21 ⟨10, mkL ((ones u L2).cons 0) (ones v (B0.cons 1))⟩ =
        some ⟨11, mkL (ones u L2) ((ones (v + 1) B0).cons 0)⟩ := by
      rw [ErdosTernary15.Tape.mkL_cons, sR1_0, ones_succ']
    have h₁₃ := sweepL sR2_1 u L2 ((ones (v + 1) B0).cons 0)
    have h₁₄ : step brocard21 ⟨11, mkL L2 (ones u ((ones (v + 1) B0).cons 0))⟩ =
        some ⟨12, mkL (ones (C + 1) L1) ((SR u (v + 1)).cons 0)⟩ := by
      rw [hL2, ErdosTernary15.Tape.mkL_cons, sR2_0]; rfl
    obtain ⟨s₁₅, h₁₅⟩ := ret W a b C u (v + 1)
    exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
      (nSteps_cons h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (nSteps_cons h₈ (nSteps_bind_eq h₉
      (nSteps_bind_eq h₁₀ (nSteps_bind_eq h₁₁ (nSteps_cons h₁₂ (nSteps_bind_eq h₁₃
      (nSteps_cons h₁₄ h₁₅)))))))))))))⟩
  | zero =>
    have h₆ : step brocard21 ⟨6, Tape.mk' (ones (C + 1) L1) (SR 0 v)⟩ =
        some ⟨7, Tape.mk' L2 (ones v B0)⟩ := by
      change step brocard21 ⟨6, Tape.mk' (ones (C + 1) L1) ((ones v B0).cons 0)⟩ = _
      rw [ErdosTernary15.Tape.mk'_cons, sQ_0]
    have h₇ := sweepR sP1_1 v L2 B0
    have h₈ : nSteps brocard21 5 ⟨7, Tape.mk' (ones v L2) B0⟩ =
        some ⟨11, mkL (ones v L2) ((B0.cons 1).cons 0)⟩ := by
      tm_run
    have h₉ := sweepL sR2_1 v L2 ((B0.cons 1).cons 0)
    have h₁₀ : step brocard21 ⟨11, mkL L2 (ones v ((B0.cons 1).cons 0))⟩ =
        some ⟨12, mkL (ones (C + 1) L1) ((SR v 1).cons 0)⟩ := by
      rw [hL2, ErdosTernary15.Tape.mkL_cons, sR2_0]; rfl
    obtain ⟨s₁₁, h₁₁⟩ := ret W a b C v 1
    exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
      (nSteps_cons h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (nSteps_bind_eq h₈
      (nSteps_bind_eq h₉ (nSteps_cons h₁₀ h₁₁)))))))))⟩

/-- A whole copy of the template. -/
theorem copy_loop (W : ListBlank (Fin 2)) : ∀ a b C (S : ℕ × ℕ),
    ∃ s, nSteps brocard21 s (pW W a b C S.1 S.2) =
      some (pW W 0 (b + a) (C + a) (push^[a] S).1 (push^[a] S).2) := by
  intro a
  induction a with
  | zero => intro b C S; exact ⟨0, rfl⟩
  | succ a ih =>
    intro b C S
    obtain ⟨s₁, hs₁⟩ := copy_step W a b C S.1 S.2
    obtain ⟨s₂, hs₂⟩ := ih (b + 1) (C + 1) (push S)
    refine ⟨s₁ + s₂, ?_⟩
    have e : push (S.1, S.2) = push S := rfl
    rw [e] at hs₁
    rw [Function.iterate_succ_apply, show b + (a + 1) = b + 1 + a by omega,
      show C + (a + 1) = C + 1 + a by omega]
    exact nSteps_bind_eq hs₁ hs₂

/-! ## End of a Copy -/

/-- With a copy cell on its right, the shared sweep restores the marker and
moves the head left to the template. -/
theorem restart_at_marker (L R : ListBlank (Fin 2)) :
    nSteps brocard21 3 ⟨8, Tape.mk' L ((R.cons 1).cons 0)⟩ =
      some ⟨3, mkL L ((R.cons 1).cons 0)⟩ := by
  tm_run

/-- `Bp` on the separator: `L2` fills the hole of `N`, `L3` opens the next one,
`P1`, `P2`, and `Look` return to the last cell of the template. `X` is the tape to the left
of the hole. -/
theorem pass_end_succ (X : ListBlank (Fin 2)) (y b C u v : ℕ) (hC : 0 < C) :
    ∃ s, nSteps brocard21 s (pW ((ones (y + 1) (X.cons 0)).cons 0) 0 b C u v) =
      some (pW ((ones y ((X.cons 1).cons 0)).cons 0) b 0 C u v) := by
  set H := X.cons 0 with hH
  set W := (ones y ((X.cons 1).cons 0)).cons 0 with hW
  have h₁ : step brocard21 (pW ((ones (y + 1) H).cons 0) 0 b C u v) =
      some ⟨14, mkL (ones (y + 1) H) ((MR b C u v).cons 0)⟩ := by
    change step brocard21 ⟨3, mkL ((ones (y + 1) H).cons 0) (MR b C u v)⟩ = _
    rw [ErdosTernary15.Tape.mkL_cons, sBp_0]
  have h₂ := sweepL sL2_1 (y + 1) H ((MR b C u v).cons 0)
  have h₃ : step brocard21 ⟨14, mkL H (ones (y + 1) ((MR b C u v).cons 0))⟩ =
      some ⟨15, Tape.mk' (X.cons 1) ((ones y ((MR b C u v).cons 0)).cons 1)⟩ := by
    rw [hH, ErdosTernary15.Tape.mkL_cons, sL2_0]; rfl
  have h₄ : step brocard21 ⟨15, Tape.mk' (X.cons 1) ((ones y ((MR b C u v).cons 0)).cons 1)⟩ =
      some ⟨7, Tape.mk' ((X.cons 1).cons 0) (ones y ((MR b C u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sL3_1]
  have h₅ := sweepR sP1_1 y ((X.cons 1).cons 0) ((MR b C u v).cons 0)
  have h₆ : step brocard21 ⟨7, Tape.mk' (ones y ((X.cons 1).cons 0)) ((MR b C u v).cons 0)⟩ =
      some ⟨8, Tape.mk' W (ones b ((CR C u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sP1_0]; rfl
  have h₇ := sweepR sP2_1 b W ((CR C u v).cons 0)
  have h₈ : nSteps brocard21 3 ⟨8, Tape.mk' (ones b W) ((CR C u v).cons 0)⟩ =
      some (pW W b 0 C u v) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hC)
    exact restart_at_marker _ (ones c ((SR u v).cons 0))
  exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_cons h₄
    (nSteps_bind_eq h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ h₈))))))⟩

/-- The last copy: `L2` fills the hole next to the separator, `L3` reads the separator and
the end of the round starts. -/
theorem pass_end_zero (X : ListBlank (Fin 2)) (b C u v : ℕ) :
    nSteps brocard21 3 (pW ((X.cons 0).cons 0) 0 b C u v) =
      some (eW ((X.cons 1).cons 0) b C u v) := by
  change nSteps brocard21 3 ⟨3, mkL ((X.cons 0).cons 0) (MR b C u v)⟩ =
    some ⟨16, Tape.mk' ((X.cons 1).cons 0) (MR b C u v)⟩
  tm_run

/-- All copies of a round. -/
theorem pass_loop (T : ℕ) (hT : 0 < T) : ∀ y x C (S : ℕ × ℕ),
    ∃ s, nSteps brocard21 s (pCfg x y T 0 C S.1 S.2) =
    some (reCfg (x + y + 1) T (C + (y + 1) * T) (push^[(y + 1) * T] S).1
      (push^[(y + 1) * T] S).2) := by
  intro y
  induction y with
  | zero =>
    intro x C S
    obtain ⟨s₁, hs₁⟩ := copy_loop ((NH x 0).cons 0) T 0 C S
    have hs₂ : nSteps brocard21 3 (pCfg x 0 0 T (C + T) (push^[T] S).1 (push^[T] S).2) =
        some (reCfg (x + 1) T (C + T) (push^[T] S).1 (push^[T] S).2) :=
      pass_end_zero (ones x B0) T (C + T) _ _
    refine ⟨s₁ + 3, ?_⟩
    rw [show (0 + 1) * T = T by omega, show x + 0 + 1 = x + 1 by omega]
    rw [Nat.zero_add] at hs₁
    exact nSteps_bind_eq hs₁ hs₂
  | succ y ih =>
    intro x C S
    obtain ⟨s₁, hs₁⟩ := copy_loop ((NH x (y + 1)).cons 0) T 0 C S
    rw [Nat.zero_add] at hs₁
    obtain ⟨s₂, hs₂⟩ : ∃ s, nSteps brocard21 s
        (pCfg x (y + 1) 0 T (C + T) (push^[T] S).1 (push^[T] S).2) =
        some (pCfg (x + 1) y T 0 (C + T) (push^[T] S).1 (push^[T] S).2) :=
      pass_end_succ (ones x B0) y T (C + T) _ _ (by omega)
    obtain ⟨s₃, hs₃⟩ := ih (x + 1) (C + T) (push^[T] S)
    refine ⟨s₁ + s₂ + s₃, ?_⟩
    rw [← Function.iterate_add_apply] at hs₃
    rw [show x + (y + 1) + 1 = x + 1 + y + 1 by omega,
      show C + (y + 1 + 1) * T = C + T + (y + 1) * T by ring,
      show (y + 1 + 1) * T = (y + 1) * T + T by ring]
    exact nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃

/-- A whole round: `N` has `n` cells, the template `T` is copied `n + 1` times. -/
theorem round (n T : ℕ) (S : ℕ × ℕ) (hT : 0 < T) :
    ∃ s, nSteps brocard21 s (pCfg 0 n T 0 0 S.1 S.2) =
      some (reCfg (n + 1) T ((n + 1) * T) (push^[(n + 1) * T] S).1 (push^[(n + 1) * T] S).2) := by
  obtain ⟨s, hs⟩ := pass_loop T hT n 0 0 S
  rw [show 0 + n + 1 = n + 1 by omega, Nat.zero_add] at hs
  exact ⟨s, hs⟩

/-! ## End of a Round: the Gate

`Ea`, `Eb`, `Ec`, `Ed` take one cell each. From `Ea` they cross the template; `Ea` reading
the marker fills it and goes on in `Ed`, and from `Ed` the same four states cross the copies.
`W` is the tape to the left of the template. -/

/-- Four cells bring `Ea` back to `Ea`. -/
theorem gate_four (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard21 4 ⟨16, Tape.mk' L (ones (k + 4) R)⟩ =
      some ⟨16, Tape.mk' (ones 4 L) (ones k R)⟩ := by
  change nSteps brocard21 4 ⟨16, Tape.mk' L (((((ones k R).cons 1).cons 1).cons 1).cons 1)⟩ =
    some ⟨16, Tape.mk' ((((L.cons 1).cons 1).cons 1).cons 1) (ones k R)⟩
  tm_run

theorem gate_mult (j : ℕ) : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    nSteps brocard21 (4 * j) ⟨16, Tape.mk' L (ones (4 * j + k) R)⟩ =
      some ⟨16, Tape.mk' (ones (4 * j) L) (ones k R)⟩ := by
  induction j with
  | zero => intro k L R; simp only [Nat.mul_zero, Nat.zero_add, ones_zero]; rfl
  | succ j ih =>
    intro k L R
    have h₁ : nSteps brocard21 4 ⟨16, Tape.mk' L (ones (4 * (j + 1) + k) R)⟩ =
        some ⟨16, Tape.mk' (ones 4 L) (ones (4 * j + k) R)⟩ := by
      rw [show 4 * (j + 1) + k = 4 * j + k + 4 by omega]; exact gate_four _ L R
    have := nSteps_bind_eq h₁ (ih k (ones 4 L) R)
    rwa [← ones_add, show 4 * j + 4 = 4 * (j + 1) by omega,
      show 4 + 4 * j = 4 * (j + 1) by omega] at this

/-- Four cells bring `Ed` back to `Ed`. -/
theorem gate_four_copies (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard21 4 ⟨18, Tape.mk' L (ones (k + 4) R)⟩ =
      some ⟨18, Tape.mk' (ones 4 L) (ones k R)⟩ := by
  change nSteps brocard21 4 ⟨18, Tape.mk' L (((((ones k R).cons 1).cons 1).cons 1).cons 1)⟩ =
    some ⟨18, Tape.mk' ((((L.cons 1).cons 1).cons 1).cons 1) (ones k R)⟩
  tm_run

theorem gate_mult_copies (j : ℕ) : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    nSteps brocard21 (4 * j) ⟨18, Tape.mk' L (ones (4 * j + k) R)⟩ =
      some ⟨18, Tape.mk' (ones (4 * j) L) (ones k R)⟩ := by
  induction j with
  | zero => intro k L R; simp only [Nat.mul_zero, Nat.zero_add, ones_zero]; rfl
  | succ j ih =>
    intro k L R
    have h₁ : nSteps brocard21 4 ⟨18, Tape.mk' L (ones (4 * (j + 1) + k) R)⟩ =
        some ⟨18, Tape.mk' (ones 4 L) (ones (4 * j + k) R)⟩ := by
      rw [show 4 * (j + 1) + k = 4 * j + k + 4 by omega]; exact gate_four_copies _ L R
    have := nSteps_bind_eq h₁ (ih k (ones 4 L) R)
    rwa [← ones_add, show 4 * j + 4 = 4 * (j + 1) by omega,
      show 4 + 4 * j = 4 * (j + 1) by omega] at this

/-- `E4` crosses the copies, `E5` erases their last cell and `Bp` starts the next round on
the last cell of the merged block. -/
theorem merge (W : ListBlank (Fin 2)) (D C u v : ℕ) :
    ∃ s, nSteps brocard21 s ⟨19, Tape.mk' (ones D W) (CR (C + 1) u v)⟩ =
      some (pW W (C + D) 0 0 u v) := by
  set Y := ones D W with hY
  have h₁ := sweepR sE4_1 (C + 1) Y ((SR u v).cons 0)
  have h₂ : nSteps brocard21 2 ⟨19, Tape.mk' (ones (C + 1) Y) ((SR u v).cons 0)⟩ =
      some ⟨3, mkL (ones C Y) (((SR u v).cons 0).cons 0)⟩ := by
    change nSteps brocard21 2 ⟨19, Tape.mk' ((ones C Y).cons 1) ((SR u v).cons 0)⟩ = _
    tm_run
  have e : pW W (C + D) 0 0 u v = ⟨3, mkL (ones C Y) (((SR u v).cons 0).cons 0)⟩ := by
    rw [pW, ones_add]; rfl
  rw [e]
  exact ⟨_, nSteps_bind_eq h₁ h₂⟩

/-- Residue `2` (template `4 j + 6`): no test. `Ec` reads the marker and fills it; `Z` and `E3`
step back over two cells of the template, and `E4` reads a third one, turns, and crosses the
merged block. -/
theorem gate_two (W : ListBlank (Fin 2)) (j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard21 s (eW W (4 * j + 6) (C + 1) u v) =
      some (pW W (4 * j + 6 + (C + 1)) 0 0 u v) := by
  have h₁ := gate_mult (j + 1) 2 W ((CR (C + 1) u v).cons 0)
  rw [show 4 * (j + 1) = 4 * j + 4 by omega] at h₁
  have h₂ : nSteps brocard21 6 ⟨16, Tape.mk' (ones (4 * j + 4) W)
      (ones 2 ((CR (C + 1) u v).cons 0))⟩ =
      some ⟨19, Tape.mk' (ones (4 * j + 4) W) (CR (C + 3 + 1) u v)⟩ := by
    change _ = some (⟨19, Tape.mk' ((ones (4 * j + 3) W).cons 1)
      ((((CR (C + 1) u v).cons 1).cons 1).cons 1)⟩ : Cfg 21 2)
    change nSteps brocard21 6 ⟨16, Tape.mk' ((ones (4 * j + 3) W).cons 1)
      ((((CR (C + 1) u v).cons 0).cons 1).cons 1)⟩ = _
    tm_run
  obtain ⟨s₃, hs₃⟩ := merge W (4 * j + 4) (C + 3) u v
  refine ⟨4 * j + 4 + 6 + s₃, by omega, ?_⟩
  rw [show 4 * j + 6 + (C + 1) = C + 3 + (4 * j + 4) by omega]
  exact nSteps_bind_eq (nSteps_bind_eq h₁ h₂) hs₃

/-- Residue `0` with the copies a multiple of `4`: `Ea` fills the marker and goes on in `Ed`,
the four states cross the copies, and `Ed` steps onto the first cell of the counter in `E3`. -/
theorem gate_zero_test (W : ListBlank (Fin 2)) (j k u v : ℕ) :
    ∃ s, nSteps brocard21 s (eW W (4 * j) (4 * k + 3 + 1) u v) =
      some ⟨1, Tape.mk' ((ones (4 * k + 3 + 1) (ones (4 * j + 1) W)).cons 0) (SR u v)⟩ := by
  have h₁ := gate_mult j 0 W ((CR (4 * k + 3 + 1) u v).cons 0)
  rw [Nat.add_zero, ones_zero] at h₁
  change ∃ s, nSteps brocard21 s ⟨16, Tape.mk' W (ones (4 * j) ((CR (4 * k + 3 + 1) u v).cons 0))⟩
    = _
  have h₂ : step brocard21 ⟨16, Tape.mk' (ones (4 * j) W) ((CR (4 * k + 3 + 1) u v).cons 0)⟩ =
      some ⟨18, Tape.mk' (ones (4 * j + 1) W) (ones (4 * k + 3 + 1) ((SR u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sEa_0]; rfl
  have h₃ := gate_mult_copies (k + 1) 0 (ones (4 * j + 1) W) ((SR u v).cons 0)
  rw [Nat.add_zero, ones_zero, show 4 * (k + 1) = 4 * k + 3 + 1 by omega] at h₃
  have h₄ : step brocard21 ⟨18, Tape.mk' (ones (4 * k + 3 + 1) (ones (4 * j + 1) W))
      ((SR u v).cons 0)⟩ =
      some ⟨1, Tape.mk' ((ones (4 * k + 3 + 1) (ones (4 * j + 1) W)).cons 0) (SR u v)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sEd_0]
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (step_one h₄)))⟩

/-- Residue `0` with a nonempty first block of the counter: no halt. `E3`, `E4`, `E5` erase the
last copy and `Bp` starts the next round on the last cell of the merged block. -/
theorem gate_zero_pass (W : ListBlank (Fin 2)) (j k u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard21 s (eW W (4 * j) (4 * k + 3 + 1) (u + 1) v) =
      some (pW W (4 * j + (4 * k + 3 + 1)) 0 0 (u + 1) v) := by
  obtain ⟨s₁, h₁⟩ := gate_zero_test W j k (u + 1) v
  set Y := ones (4 * k + 3) (ones (4 * j + 1) W) with hY
  have h₂ : nSteps brocard21 3 ⟨1, Tape.mk'
      ((ones (4 * k + 3 + 1) (ones (4 * j + 1) W)).cons 0) (SR (u + 1) v)⟩ =
      some ⟨3, mkL Y (((SR (u + 1) v).cons 0).cons 0)⟩ := by
    change nSteps brocard21 3 ⟨1, Tape.mk' ((Y.cons 1).cons 0)
      ((ones u ((ones v B0).cons 0)).cons 1)⟩ =
      some ⟨3, mkL Y ((((ones u ((ones v B0).cons 0)).cons 1).cons 0).cons 0)⟩
    tm_run
  refine ⟨s₁ + 3, by omega, ?_⟩
  have e : pW W (4 * j + (4 * k + 3 + 1)) 0 0 (u + 1) v =
      ⟨3, mkL Y (((SR (u + 1) v).cons 0).cons 0)⟩ := by
    rw [pW, show 4 * j + (4 * k + 3 + 1) = 4 * k + 3 + (4 * j + 1) by omega, ones_add]
    rfl
  rw [e]
  exact nSteps_bind_eq h₁ h₂

/-- Residue `0` with an empty first block (a triangular block): `E3` reads `0` and halts. -/
theorem gate_zero_halt (W : ListBlank (Fin 2)) (j k v : ℕ) :
    ∃ s cfg, nSteps brocard21 s (eW W (4 * j) (4 * k + 3 + 1) 0 v) = some cfg ∧
      step brocard21 cfg = none := by
  obtain ⟨s₁, h₁⟩ := gate_zero_test W j k 0 v
  refine ⟨s₁, _, h₁, ?_⟩
  change step brocard21 ⟨1, Tape.mk' _ ((ones v B0).cons 0)⟩ = none
  rw [ErdosTernary15.Tape.mk'_cons, sE3_0]

/-! ## Start (State `Ec` on the Blank Tape)

In `Tape.mk' L R` the head is on the first cell of `R`; in `mkL L R` it is on the first cell
of `L`. Both lists start with the cell nearest to the head.
-/

theorem init_eq : (init : Cfg 21 2) = ⟨0, Tape.mk' B0 B0⟩ := rfl

theorem start₁ : nSteps brocard21 12
    ⟨0, Tape.mk' B0 B0⟩ =
    some ⟨15, Tape.mk' ((((B0.cons 1).cons 0).cons 1).cons 0) (((B0.cons 1).cons 1).cons 0)⟩ := by
  tm_run

theorem start₂ : nSteps brocard21 12
    ⟨15, Tape.mk' ((((B0.cons 1).cons 0).cons 1).cons 0) (((B0.cons 1).cons 1).cons 0)⟩ =
    some ⟨12, Tape.mk' ((B0.cons 1).cons 0) ((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons
      1)⟩ := by
  tm_run

theorem start₃ : nSteps brocard21 12
    ⟨12, Tape.mk' ((B0.cons 1).cons 0) ((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1)⟩ =
    some ⟨19, Tape.mk' (B0.cons 1) ((((((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons
      1).cons 1).cons 1).cons 0)⟩ := by
  tm_run

theorem start₄ : nSteps brocard21 12
    ⟨19, Tape.mk' (B0.cons 1) ((((((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons
      1).cons 1).cons 1).cons 0)⟩ =
    some ⟨14, Tape.mk' B0 ((((((((((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons
      1).cons 1).cons 1).cons 0).cons 0).cons 0).cons 1).cons 0)⟩ := by
  tm_run

theorem start₅ : nSteps brocard21 12
    ⟨14, Tape.mk' B0 ((((((((((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons 1).cons
      1).cons 1).cons 0).cons 0).cons 0).cons 1).cons 0)⟩ =
    some ⟨14, Tape.mk' B0 ((((((((((((((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons
      1).cons 1).cons 1).cons 0).cons 1).cons 0).cons 0).cons 1).cons 0).cons 1).cons 0).cons
      0)⟩ := by
  tm_run

theorem start₆ : nSteps brocard21 12
    ⟨14, Tape.mk' B0 ((((((((((((((((((B0.cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons
      1).cons 1).cons 1).cons 0).cons 1).cons 0).cons 0).cons 1).cons 0).cons 1).cons 0).cons 0)⟩ =
    some ⟨16, Tape.mk' ((((((B0.cons 1).cons 0).cons 1).cons 0).cons 1).cons 0) ((((((((((((B0.cons
      1).cons 1).cons 1).cons 1).cons 0).cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons
      0)⟩ := by
  tm_run

theorem start₇ : nSteps brocard21 11
    ⟨16, Tape.mk' ((((((B0.cons 1).cons 0).cons 1).cons 0).cons 1).cons 0) ((((((((((((B0.cons
      1).cons 1).cons 1).cons 1).cons 0).cons 1).cons 1).cons 1).cons 1).cons 0).cons 1).cons 0)⟩ =
    some (pW ((ones 1 ((NH 1 1).cons 0)).cons 0) 6 0 0 4 0) := by
  change _ = some (⟨3, mkL ((((((((((((B0.cons 1).cons 0).cons 1).cons 0).cons 1).cons 0).cons
    1).cons 1).cons 1).cons 1).cons 1).cons 1) (((((((B0.cons 0).cons 1).cons 1).cons 1).cons
    1).cons 0).cons 0)⟩ : Cfg 21 2)
  tm_run

/-- From the blank tape the machine reaches, in `83` steps, the start of a copy pass with the
template `6`, the head on its last cell. `N` is `1 0 1 0 1` here, with two holes, and the counter
is `(4, 0)`. Only the start reads `0` in `E5`, `Eb` and `Z`. -/
theorem start :
    nSteps brocard21 83 init = some (pW ((ones 1 ((NH 1 1).cons 0)).cons 0) 6 0 0 4 0) := by
  rw [init_eq]
  exact nSteps_bind_eq start₁ (nSteps_bind_eq start₂ (nSteps_bind_eq start₃ (nSteps_bind_eq start₄
    (nSteps_bind_eq start₅ (nSteps_bind_eq start₆ start₇)))))

/-- Two copy passes and the first gate. The first pass fills the nearer hole and opens a new
one next to the separator; the second pass fills that one, which leaves `N` with `4` cells and
the far hole. The template `6` has residue `2`, so the gate makes no test and merges the
blocks into the template `18`. The counter is `sOf 18 = (3, 3)`. -/
theorem start_round : ∃ s, 83 ≤ s ∧ nSteps brocard21 s init = some (pCfg 1 3 18 0 0 3 3) := by
  obtain ⟨s₁, h₁⟩ : ∃ s, nSteps brocard21 s (pW ((ones 1 ((NH 1 1).cons 0)).cons 0) 6 0 0 4 0) =
      some (pW ((ones 1 ((NH 1 1).cons 0)).cons 0) 0 6 6 3 2) :=
    copy_loop _ 6 0 0 (4, 0)
  obtain ⟨s₂, h₂⟩ : ∃ s, nSteps brocard21 s
      (pW ((ones 1 ((NH 1 1).cons 0)).cons 0) 0 6 6 3 2) =
      some (pW ((((NH 1 1).cons 1).cons 0).cons 0) 6 0 6 3 2) :=
    pass_end_succ (NH 1 1) 0 6 6 3 2 (by decide)
  obtain ⟨s₃, h₃⟩ : ∃ s, nSteps brocard21 s (pW ((((NH 1 1).cons 1).cons 0).cons 0) 6 0 6 3 2) =
      some (pW ((((NH 1 1).cons 1).cons 0).cons 0) 0 6 12 3 3) :=
    copy_loop _ 6 0 6 (3, 2)
  have h₄ : nSteps brocard21 3 (pW ((((NH 1 1).cons 1).cons 0).cons 0) 0 6 12 3 3) =
      some (eW ((NH 1 3).cons 0) 6 12 3 3) :=
    pass_end_zero ((NH 1 1).cons 1) 6 12 3 3
  obtain ⟨s₅, -, h₅⟩ : ∃ s, 1 ≤ s ∧ nSteps brocard21 s (eW ((NH 1 3).cons 0) 6 12 3 3) =
      some (pCfg 1 3 18 0 0 3 3) :=
    gate_two ((NH 1 3).cons 0) 0 11 3 3
  refine ⟨83 + s₁ + s₂ + s₃ + 3 + s₅, by omega, ?_⟩
  exact nSteps_bind_eq (nSteps_bind_eq (nSteps_bind_eq (nSteps_bind_eq
    (nSteps_bind_eq start h₁) h₂) h₃) h₄) h₅

/-! ## Stages -/

/-- The end of round `m + 1` (`m ≥ 6`): `N` has `m` cells, the template `V m`, the copies
`m · V m`, and the counter has seen `V (m + 1) = (m + 1)! / 8` cells. -/
def stage (m : ℕ) : Cfg 21 2 :=
  reCfg m (V m) (m * V m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2

/-- The start reaches `stage 6` (the end of round `7`). The round with the template `18` fills
the far hole of `N`: it ends with `N = 5`, the template `18` and the copies `72`. The next gate
has residue `2` again and the round with the template `90` ends in `stage 6`. -/
theorem start_stage : ∃ s, 6 ≤ s ∧ nSteps brocard21 s init = some (stage 6) := by
  obtain ⟨s₁, hs₁83, hs₁⟩ := start_round
  obtain ⟨s₂, hs₂⟩ : ∃ s, nSteps brocard21 s (pCfg 1 3 18 0 0 3 3) =
      some (reCfg 5 18 72 (sOf 90).1 (sOf 90).2) := by
    obtain ⟨s, hs⟩ := pass_loop 18 (by decide) 3 1 0 (sOf 18)
    rw [push_iterate_sOf] at hs
    exact ⟨s, hs⟩
  obtain ⟨s₃, -, hs₃⟩ : ∃ s, 1 ≤ s ∧ nSteps brocard21 s (reCfg 5 18 72 (sOf 90).1 (sOf 90).2) =
      some (pCfg 0 5 90 0 0 (sOf 90).1 (sOf 90).2) := by
    rw [pCfg_zero]
    exact gate_two ((ones 5 B0).cons 0) 3 71 _ _
  obtain ⟨s₄, hs₄⟩ : ∃ s, nSteps brocard21 s (pCfg 0 5 90 0 0 (sOf 90).1 (sOf 90).2) =
      some (stage 6) := by
    obtain ⟨s, hs⟩ := round 5 90 (sOf 90) (by decide)
    rw [push_iterate_sOf] at hs
    have e : stage 6 = reCfg 6 90 540 (sOf 630).1 (sOf 630).2 := by
      rw [stage, show V 6 = 90 by decide, show V (6 + 1) = 630 by decide]
    rw [e]
    exact ⟨s, hs⟩
  exact ⟨s₁ + s₂ + s₃ + s₄, by omega,
    nSteps_bind_eq (nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃) hs₄⟩

/-- The gate does not halt: it merges the blocks and the next round starts. Either the template
has residue `2`, or the template and the copies are multiples of `4` and the first block of the
counter is not empty. -/
theorem gate_pass {m B C : ℕ} (u v : ℕ)
    (h : B % 4 = 2 ∧ 6 ≤ B ∧ 1 ≤ C ∨ B % 4 = 0 ∧ C % 4 = 0 ∧ 4 ≤ C ∧ u ≠ 0) :
    ∃ s, 1 ≤ s ∧ nSteps brocard21 s (reCfg m B C u v) = some (pCfg 0 m (B + C) 0 0 u v) := by
  rw [pCfg_zero]
  rcases h with ⟨h2, h6, hC⟩ | ⟨h0, hC0, hC4, hu⟩
  · obtain ⟨j, rfl⟩ : ∃ j, B = 4 * j + 6 := ⟨(B - 6) / 4, by omega⟩
    obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
    exact gate_two _ j C' u v
  · obtain ⟨j, rfl⟩ : ∃ j, B = 4 * j := ⟨B / 4, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, C = 4 * k + 3 + 1 := ⟨(C - 4) / 4, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    exact gate_zero_pass _ j k u' v

/-- From round `9` on (`m ≥ 8`) the template `V m` and the copies `m · V m` are multiples of
`4`, and the copies are not empty. -/
theorem blocks_mod_four {m : ℕ} (hm : 8 ≤ m) :
    V m % 4 = 0 ∧ m * V m % 4 = 0 ∧ 4 ≤ m * V m := by
  have h0 := V_mod_four hm
  have hB := V_pos (show 4 ≤ m by omega)
  obtain ⟨t, ht⟩ : ∃ t, V m = 4 * t := ⟨V m / 4, by omega⟩
  have hmul : m * V m = 4 * (m * t) := by rw [ht]; ring
  have hle : V m ≤ m * V m := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨h0, by omega, by omega⟩

theorem stage_next {m : ℕ} (hm : 6 ≤ m) (h : ¬ (V m % 4 = 0 ∧ IsTri (V (m + 1)))) :
    ∃ s, 1 ≤ s ∧ nSteps brocard21 s (stage m) = some (stage (m + 1)) := by
  have hB := V_pos (show 4 ≤ m by omega)
  have hg : V m % 4 = 2 ∧ 6 ≤ V m ∧ 1 ≤ m * V m ∨
      V m % 4 = 0 ∧ m * V m % 4 = 0 ∧ 4 ≤ m * V m ∧ (sOf (V (m + 1))).1 ≠ 0 := by
    rcases Nat.lt_or_ge m 8 with h8 | h8
    · left
      obtain rfl | rfl : m = 6 ∨ m = 7 := by omega
      all_goals decide
    · right
      obtain ⟨h0, hC0, hC4⟩ := blocks_mod_four h8
      exact ⟨h0, hC0, hC4, fun h1 => h ⟨h0, (sOf_fst_eq_zero_iff _).mp h1⟩⟩
  obtain ⟨s₁, hs₁1, hs₁⟩ := gate_pass (m := m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2 hg
  obtain ⟨s₂, hs₂⟩ := round m (V m + m * V m) (sOf (V (m + 1))) (by omega)
  refine ⟨s₁ + s₂, by omega, ?_⟩
  have e1 : V m + m * V m = V (m + 1) := (V_succ' (by omega)).symm
  rw [e1, push_iterate_sOf] at hs₂
  have e2 : V (m + 1) + (m + 1) * V (m + 1) = V (m + 1 + 1) := (V_succ' (by omega)).symm
  rw [e2] at hs₂
  rw [e1] at hs₁
  exact nSteps_bind_eq hs₁ hs₂

/-- From round `9` on, a triangular block halts the machine. -/
theorem stage_halt {m : ℕ} (hm : 8 ≤ m) (h : IsTri (V (m + 1))) :
    ∃ s cfg, nSteps brocard21 s (stage m) = some cfg ∧ step brocard21 cfg = none := by
  have h0 : (sOf (V (m + 1))).1 = 0 := (sOf_fst_eq_zero_iff _).mpr h
  obtain ⟨hB0, hC0, hC4⟩ := blocks_mod_four hm
  obtain ⟨j, hj⟩ : ∃ j, V m = 4 * j := ⟨V m / 4, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, m * V m = 4 * k + 3 + 1 := ⟨(m * V m - 4) / 4, by omega⟩
  obtain ⟨s, cfg, hs, hnone⟩ := gate_zero_halt ((ones m B0).cons 0) j k (sOf (V (m + 1))).2
  refine ⟨s, cfg, ?_, hnone⟩
  change nSteps brocard21 s (reCfg m (V m) (m * V m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2) = _
  rw [hk, hj, h0]
  exact hs

/-! ## Halting Equivalence -/

/-- Without a counterexample up to `m + 1`, the machine reaches `stage m` in at least `m` steps. -/
theorem reach (m : ℕ) (hm : 6 ≤ m) (hc : Clear (m + 1)) :
    ∃ s, m ≤ s ∧ nSteps brocard21 s init = some (stage m) := by
  induction m, hm using Nat.le_induction with
  | base => exact start_stage
  | succ m hm ih =>
    obtain ⟨s₁, hs₁m, hs₁⟩ := ih fun k h9 hk => hc k h9 (by omega)
    have hcond : ¬ (V m % 4 = 0 ∧ IsTri (V (m + 1))) := by
      rintro ⟨h0, ht⟩
      rcases Nat.lt_or_ge m 8 with h | h
      · exact V_mod_ne_zero (by omega) (by omega) h0
      · exact hc (m + 1) (by omega) (by omega) ht
    obtain ⟨s₂, hs₂1, hs₂⟩ := stage_next hm hcond
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-- The first counterexample halts the machine. -/
theorem halt_of (n : ℕ) (hn : 9 ≤ n) (h : IsTri (V n)) (hc : Clear (n - 1)) :
    ∃ s cfg, nSteps brocard21 s init = some cfg ∧ step brocard21 cfg = none := by
  obtain ⟨s₁, -, hs₁⟩ := reach (n - 2) (by omega) (by
    intro k h9 hk; exact hc k h9 (by omega))
  have hcond : ¬ (V (n - 2) % 4 = 0 ∧ IsTri (V (n - 2 + 1))) := by
    rintro ⟨-, ht⟩
    rcases Nat.lt_or_ge (n - 2 + 1) 9 with h' | h'
    · rw [show n - 2 + 1 = 8 by omega] at ht; exact not_isTri_V8 ht
    · exact hc (n - 2 + 1) h' (by omega) ht
  obtain ⟨s₂, -, hs₂⟩ := stage_next (show 6 ≤ n - 2 by omega) hcond
  obtain ⟨s₃, cfg, hs₃, hnone⟩ := stage_halt (m := n - 1) (by omega)
    (by rw [show n - 1 + 1 = n by omega]; exact h)
  rw [show n - 2 + 1 = n - 1 by omega] at hs₂
  exact ⟨s₁ + s₂ + s₃, cfg, nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃, hnone⟩

/-- The 21-state machine halts on the blank tape if and only if `n! / 8` is triangular for some
`n ≥ 8`. -/
theorem halts_brocard21_iff_exists_tri :
    ConjectureMachines.Halts brocard21 ↔ ∃ n, 8 ≤ n ∧ IsTri (V n) := by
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

/-- The 21-state candidate machine halts on the blank tape if and only if the 22-state reference
machine `brocard_22` does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_brocard21_iff_exists_tri.trans Brocard22.halts_brocard22_iff_exists_tri.symm

/-- The candidate has one fewer state than the 22-state reference (`21 < 22`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by decide

end ConjectureMachines.Brocard21
