/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard23

/-!
# Brocard22

The 22-state Turing machine `brocard_22` halts on the blank tape if and only if `n! / 8` is a
triangular number for some `n ≥ 8`, i.e. if and only if Brocard's problem `n! + 1 = m ^ 2` has a
solution with `n > 7`.

## Shared sweeps

This machine keeps the tape layout of `brocard_23`. Both a copy step and a pass restart
cross two unary blocks with states `P1` and `P2`. At the right end `P2` temporarily writes
a one and `Look` inspects its right neighbor. At the end of the counter the neighbor is
blank, so `R1` returns across the new one. At a pass restart the neighbor is the first
cell of the nonempty copy block, so `E5` erases the temporary one and resumes at the last
template cell. The two former pass-restart sweep states are replaced by one lookahead state.
-/

@[expose] public section

namespace ConjectureMachines.Brocard22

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

/-- 23-state Brocard reference machine (`brocard_23`). -/
abbrev reference : BundledMachine 2 := Machines.brocard23.bundle

/-- 22-state Brocard candidate machine (`brocard_22`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard22.bundle

/-- The 22-state Brocard machine (`brocard_22`), loaded from `artifacts/brocard_22/machine.txt`
in `Machines.lean`. -/
abbrev brocard22 : Machine 22 2 := Machines.brocard22

theorem nSteps_cons {M : Machine 22 2} {n : ℕ} {c c₁ c₂ : Cfg 22 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem stepR {q q' : Fin 22} {a b : Fin 2}
    (h : brocard22.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard22 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 22} {a b : Fin 2}
    (h : brocard22.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard22 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition Table

`0` = Eb, `1` = Ec, `2` = Ed, `3` = Ea, `4` = E2, `5` = E3, `6` = E4, `7` = E5, `8` = Bp,
`9` = T, `10` = Cs, `11` = Q, `12` = P1, `13` = P2, `14` = R1, `15` = R2,
`16` = R3, `17` = A, `18` = L2, `19` = L3, `20` = Look, `21` = Z1.
-/

theorem sEb_0 (L R) : step brocard22 ⟨0, ⟨0, L, R⟩⟩ = some ⟨21, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sEb_1 (L R) : step brocard22 ⟨0, ⟨1, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEc_0 (L R) : step brocard22 ⟨1, ⟨0, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEc_1 (L R) : step brocard22 ⟨1, ⟨1, L, R⟩⟩ = some ⟨2, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEd_0 (L R) : step brocard22 ⟨2, ⟨0, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEd_1 (L R) : step brocard22 ⟨2, ⟨1, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEa_0 (L R) : step brocard22 ⟨3, ⟨0, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sEa_1 (L R) : step brocard22 ⟨3, ⟨1, L, R⟩⟩ = some ⟨0, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE2_0 (L R) : step brocard22 ⟨4, ⟨0, L, R⟩⟩ = some ⟨5, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sE2_1 (L R) : step brocard22 ⟨4, ⟨1, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE3_0 (L R : ListBlank (Fin 2)) : step brocard22 ⟨5, ⟨0, L, R⟩⟩ = none := rfl
theorem sE3_1 (L R) : step brocard22 ⟨5, ⟨1, L, R⟩⟩ = some ⟨6, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sE4_0 (L R) : step brocard22 ⟨6, ⟨0, L, R⟩⟩ = some ⟨7, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sE4_1 (L R) : step brocard22 ⟨6, ⟨1, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sE5_0 (L R) : step brocard22 ⟨7, ⟨0, L, R⟩⟩ = some ⟨13, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sE5_1 (L R) : step brocard22 ⟨7, ⟨1, L, R⟩⟩ = some ⟨8, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sBp_0 (L R) : step brocard22 ⟨8, ⟨0, L, R⟩⟩ = some ⟨18, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sBp_1 (L R) : step brocard22 ⟨8, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sT_0 (L R) : step brocard22 ⟨9, ⟨0, L, R⟩⟩ = some ⟨10, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sT_1 (L R) : step brocard22 ⟨9, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sCs_0 (L R) : step brocard22 ⟨10, ⟨0, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sCs_1 (L R) : step brocard22 ⟨10, ⟨1, L, R⟩⟩ = some ⟨10, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sQ_0 (L R) : step brocard22 ⟨11, ⟨0, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sQ_1 (L R) : step brocard22 ⟨11, ⟨1, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sP1_0 (L R) : step brocard22 ⟨12, ⟨0, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sP1_1 (L R) : step brocard22 ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sP2_0 (L R) : step brocard22 ⟨13, ⟨0, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sP2_1 (L R) : step brocard22 ⟨13, ⟨1, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sR1_0 (L R) : step brocard22 ⟨14, ⟨0, L, R⟩⟩ = some ⟨15, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR1_1 (L R) : step brocard22 ⟨14, ⟨1, L, R⟩⟩ = some ⟨14, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR2_0 (L R) : step brocard22 ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR2_1 (L R) : step brocard22 ⟨15, ⟨1, L, R⟩⟩ = some ⟨15, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sR3_0 (L R) : step brocard22 ⟨16, ⟨0, L, R⟩⟩ = some ⟨17, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sR3_1 (L R) : step brocard22 ⟨16, ⟨1, L, R⟩⟩ = some ⟨16, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sA_0 (L R) : step brocard22 ⟨17, ⟨0, L, R⟩⟩ = some ⟨8, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sA_1 (L R) : step brocard22 ⟨17, ⟨1, L, R⟩⟩ = some ⟨17, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sL2_0 (L R) : step brocard22 ⟨18, ⟨0, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 1) R⟩ :=
    stepR rfl L R
theorem sL2_1 (L R) : step brocard22 ⟨18, ⟨1, L, R⟩⟩ = some ⟨18, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem sL3_0 (L R) : step brocard22 ⟨19, ⟨0, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sL3_1 (L R) : step brocard22 ⟨19, ⟨1, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R
theorem sLook_0 (L R) : step brocard22 ⟨20, ⟨0, L, R⟩⟩ = some ⟨14, mkL L (R.cons 0)⟩ :=
    stepL rfl L R
theorem sLook_1 (L R) : step brocard22 ⟨20, ⟨1, L, R⟩⟩ = some ⟨7, mkL L (R.cons 1)⟩ :=
    stepL rfl L R
theorem sZ1_0 (L R) : step brocard22 ⟨21, ⟨0, L, R⟩⟩ = some ⟨6, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem sZ1_1 (L R) : step brocard22 ⟨21, ⟨1, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 0) R⟩ :=
    stepR rfl L R

/-- Runs the machine through a fixed sequence of steps on a concrete tape. -/
local macro "tm_run" : tactic => `(tactic| simp only [nSteps_succ, nSteps_zero, Option.bind_some,
  sEb_0, sEb_1, sEc_0, sEc_1, sEd_0, sEd_1, sEa_0, sEa_1, sE2_0, sE2_1, sE3_1, sE4_0, sE4_1,
  sE5_0, sE5_1, sBp_0, sBp_1, sT_0, sT_1, sCs_0, sCs_1, sQ_0, sQ_1, sP1_0, sP1_1, sP2_0, sP2_1,
  sR1_0, sR1_1, sR2_0, sR2_1, sR3_0, sR3_1, sA_0, sA_1, sL2_0, sL2_1, sL3_0, sL3_1,
  sLook_0, sLook_1, sZ1_0, sZ1_1,
  ErdosTernary15.Tape.mk'_cons, ErdosTernary15.Tape.mkL_cons, ErdosTernary15.Tape.mk'_B0, mkL_B0,
  ListBlank.append, B0_cons_zero])

/-! ## Sweeps over Ones -/

theorem sweepR {q : Fin 22}
    (h : ∀ L R, step brocard22 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard22 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) R = (ones k R).cons 1 from rfl,
      ErdosTernary15.Tape.mk'_cons, h, Option.bind_some, ih, ones_succ']

theorem sweepL {q : Fin 22}
    (h : ∀ L R, step brocard22 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard22 k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) L = (ones k L).cons 1 from rfl,
      ErdosTernary15.Tape.mkL_cons, h, Option.bind_some, ih, ones_succ']

/-- The cursor `Bp` on the `a` -th cell of the template (on the separator of `N` if
`a = 0`), with `b` template cells to its right. -/
def pCfg (x y a b C u v : ℕ) : Cfg 22 2 := ⟨8, mkL (ones a ((NH x y).cons 0)) (MR b C u v)⟩

/-- End of a round: `Ea` on the first cell of the template, `N` has `n` cells. -/
def reCfg (n B C u v : ℕ) : Cfg 22 2 := ⟨3, Tape.mk' ((ones n B0).cons 0) (MR B C u v)⟩

/-! ## One Copy Step -/

/-- The return trip: `R3` over the copies, `A` over the copied part of the template to the
cursor hole, which it fills; `Bp` is on the next cell to the left. -/
theorem ret (x y a b C u v : ℕ) :
    ∃ s, nSteps brocard22 s
      ⟨16, mkL (ones (C + 1) ((ones b ((ones a ((NH x y).cons 0)).cons 0)).cons 0))
        ((SR u v).cons 0)⟩ = some (pCfg x y a (b + 1) (C + 1) u v) := by
  set W := (NH x y).cons 0 with hW
  set L1 := (ones b ((ones a W).cons 0)).cons 0 with hL1
  have h₁ := sweepL sR3_1 (C + 1) L1 ((SR u v).cons 0)
  have h₂ : step brocard22 ⟨16, mkL L1 (ones (C + 1) ((SR u v).cons 0))⟩ =
      some ⟨17, mkL (ones b ((ones a W).cons 0)) ((CR (C + 1) u v).cons 0)⟩ := by
    rw [hL1, ErdosTernary15.Tape.mkL_cons, sR3_0]; rfl
  have h₃ := sweepL sA_1 b ((ones a W).cons 0) ((CR (C + 1) u v).cons 0)
  have h₄ : step brocard22 ⟨17, mkL ((ones a W).cons 0) (ones b ((CR (C + 1) u v).cons 0))⟩ =
      some (pCfg x y a (b + 1) (C + 1) u v) := by
    rw [ErdosTernary15.Tape.mkL_cons, sA_0]; rfl
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (step_one h₄)))⟩

/-- One copy step: the cursor moves one cell left, `C` gains a cell and the counter is pushed. -/
theorem copy_step (x y a b C u v : ℕ) :
    ∃ s, nSteps brocard22 s (pCfg x y (a + 1) b C u v) =
      some (pCfg x y a (b + 1) (C + 1) (push (u, v)).1 (push (u, v)).2) := by
  set W := (NH x y).cons 0 with hW
  set L1 := (ones b ((ones a W).cons 0)).cons 0 with hL1
  have h₁ : step brocard22 (pCfg x y (a + 1) b C u v) =
      some ⟨9, Tape.mk' ((ones a W).cons 0) (ones b ((CR C u v).cons 0))⟩ := by
    change step brocard22 ⟨8, mkL ((ones a W).cons 1) (MR b C u v)⟩ = _
    rw [ErdosTernary15.Tape.mkL_cons, sBp_1]; rfl
  have h₂ := sweepR sT_1 b ((ones a W).cons 0) ((CR C u v).cons 0)
  have h₃ : step brocard22 ⟨9, Tape.mk' (ones b ((ones a W).cons 0)) ((CR C u v).cons 0)⟩ =
      some ⟨10, Tape.mk' L1 (ones C ((SR u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sT_0]; rfl
  have h₄ := sweepR sCs_1 C L1 ((SR u v).cons 0)
  have h₅ : step brocard22 ⟨10, Tape.mk' (ones C L1) ((SR u v).cons 0)⟩ =
      some ⟨11, Tape.mk' (ones (C + 1) L1) (SR u v)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sCs_0]; rfl
  set L2 := (ones (C + 1) L1).cons 0 with hL2
  cases u with
  | succ u =>
    have h₆ : step brocard22 ⟨11, Tape.mk' (ones (C + 1) L1) (SR (u + 1) v)⟩ =
        some ⟨12, Tape.mk' L2 (ones u ((ones v B0).cons 0))⟩ := by
      change step brocard22 ⟨11, Tape.mk' (ones (C + 1) L1)
        ((ones u ((ones v B0).cons 0)).cons 1)⟩ = _
      rw [ErdosTernary15.Tape.mk'_cons, sQ_1]
    have h₇ := sweepR sP1_1 u L2 ((ones v B0).cons 0)
    have h₈ : step brocard22 ⟨12, Tape.mk' (ones u L2) ((ones v B0).cons 0)⟩ =
        some ⟨13, Tape.mk' ((ones u L2).cons 0) (ones v B0)⟩ := by
      rw [ErdosTernary15.Tape.mk'_cons, sP1_0]
    have h₉ := sweepR sP2_1 v ((ones u L2).cons 0) B0
    have h₁₀ : nSteps brocard22 3 ⟨13, Tape.mk' (ones v ((ones u L2).cons 0)) B0⟩ =
        some ⟨14, mkL (ones v ((ones u L2).cons 0)) (B0.cons 1)⟩ := by
      tm_run
    have h₁₁ := sweepL sR1_1 v ((ones u L2).cons 0) (B0.cons 1)
    have h₁₂ : step brocard22 ⟨14, mkL ((ones u L2).cons 0) (ones v (B0.cons 1))⟩ =
        some ⟨15, mkL (ones u L2) ((ones (v + 1) B0).cons 0)⟩ := by
      rw [ErdosTernary15.Tape.mkL_cons, sR1_0, ones_succ']
    have h₁₃ := sweepL sR2_1 u L2 ((ones (v + 1) B0).cons 0)
    have h₁₄ : step brocard22 ⟨15, mkL L2 (ones u ((ones (v + 1) B0).cons 0))⟩ =
        some ⟨16, mkL (ones (C + 1) L1) ((SR u (v + 1)).cons 0)⟩ := by
      rw [hL2, ErdosTernary15.Tape.mkL_cons, sR2_0]; rfl
    obtain ⟨s₁₅, h₁₅⟩ := ret x y a b C u (v + 1)
    exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
      (nSteps_cons h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (nSteps_cons h₈ (nSteps_bind_eq h₉
      (nSteps_bind_eq h₁₀ (nSteps_bind_eq h₁₁ (nSteps_cons h₁₂ (nSteps_bind_eq h₁₃
      (nSteps_cons h₁₄ h₁₅)))))))))))))⟩
  | zero =>
    have h₆ : step brocard22 ⟨11, Tape.mk' (ones (C + 1) L1) (SR 0 v)⟩ =
        some ⟨12, Tape.mk' L2 (ones v B0)⟩ := by
      change step brocard22 ⟨11, Tape.mk' (ones (C + 1) L1) ((ones v B0).cons 0)⟩ = _
      rw [ErdosTernary15.Tape.mk'_cons, sQ_0]
    have h₇ := sweepR sP1_1 v L2 B0
    have h₈ : nSteps brocard22 5 ⟨12, Tape.mk' (ones v L2) B0⟩ =
        some ⟨15, mkL (ones v L2) ((B0.cons 1).cons 0)⟩ := by
      tm_run
    have h₉ := sweepL sR2_1 v L2 ((B0.cons 1).cons 0)
    have h₁₀ : step brocard22 ⟨15, mkL L2 (ones v ((B0.cons 1).cons 0))⟩ =
        some ⟨16, mkL (ones (C + 1) L1) ((SR v 1).cons 0)⟩ := by
      rw [hL2, ErdosTernary15.Tape.mkL_cons, sR2_0]; rfl
    obtain ⟨s₁₁, h₁₁⟩ := ret x y a b C v 1
    exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
      (nSteps_cons h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ (nSteps_bind_eq h₈
      (nSteps_bind_eq h₉ (nSteps_cons h₁₀ h₁₁)))))))))⟩

/-- A whole copy of the template. -/
theorem copy_loop (x y : ℕ) : ∀ a b C (S : ℕ × ℕ), ∃ s, nSteps brocard22 s (pCfg x y a b C S.1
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

/-- With a copy cell on its right, the shared sweep restores the marker and
moves the head left to the template. -/
theorem restart_at_marker (L R : ListBlank (Fin 2)) :
    nSteps brocard22 3 ⟨13, Tape.mk' L ((R.cons 1).cons 0)⟩ =
      some ⟨8, mkL L ((R.cons 1).cons 0)⟩ := by
  tm_run

/-- `Bp` on the separator: `L2` fills the hole of `N`, `L3` opens the next one,
`P1`, `P2`, and `Look` return to the last cell of the template. -/
theorem pass_end_succ (x y b C u v : ℕ) (hC : 0 < C) :
    ∃ s, nSteps brocard22 s (pCfg x (y + 1) 0 b C u v) = some (pCfg (x + 1) y b 0 C u v) := by
  set H := (ones x B0).cons 0 with hH
  have h₁ : step brocard22 (pCfg x (y + 1) 0 b C u v) =
      some ⟨18, mkL (ones (y + 1) H) ((MR b C u v).cons 0)⟩ := by
    change step brocard22 ⟨8, mkL ((NH x (y + 1)).cons 0) (MR b C u v)⟩ = _
    rw [ErdosTernary15.Tape.mkL_cons, sBp_0]; rfl
  have h₂ := sweepL sL2_1 (y + 1) H ((MR b C u v).cons 0)
  have h₃ : step brocard22 ⟨18, mkL H (ones (y + 1) ((MR b C u v).cons 0))⟩ =
      some ⟨19, Tape.mk' (ones (x + 1) B0) ((ones y ((MR b C u v).cons 0)).cons 1)⟩ := by
    rw [hH, ErdosTernary15.Tape.mkL_cons, sL2_0]; rfl
  have h₄ : step brocard22 ⟨19, Tape.mk' (ones (x + 1) B0) ((ones y ((MR b C u v).cons 0)).cons
      1)⟩ =
      some ⟨12, Tape.mk' ((ones (x + 1) B0).cons 0) (ones y ((MR b C u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sL3_1]
  have h₅ := sweepR sP1_1 y ((ones (x + 1) B0).cons 0) ((MR b C u v).cons 0)
  have h₆ : step brocard22 ⟨12, Tape.mk' (ones y ((ones (x + 1) B0).cons 0)) ((MR b C u v).cons
      0)⟩ =
      some ⟨13, Tape.mk' ((NH (x + 1) y).cons 0) (ones b ((CR C u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sP1_0]; rfl
  have h₇ := sweepR sP2_1 b ((NH (x + 1) y).cons 0) ((CR C u v).cons 0)
  have h₈ : nSteps brocard22 3 ⟨13, Tape.mk' (ones b ((NH (x + 1) y).cons 0)) ((CR C u v).cons 0)⟩ =
      some (pCfg (x + 1) y b 0 C u v) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hC)
    exact restart_at_marker _ (ones c ((SR u v).cons 0))
  exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_cons h₄
    (nSteps_bind_eq h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ h₈))))))⟩

/-- The last copy: `L2` fills the hole next to the separator, `L3` reads the separator and
the end of the round starts. -/
theorem pass_end_zero (x b C u v : ℕ) :
    nSteps brocard22 3 (pCfg x 0 0 b C u v) = some (reCfg (x + 1) b C u v) := by
  change nSteps brocard22 3 ⟨8, mkL (((ones x B0).cons 0).cons 0) (MR b C u v)⟩ =
    some ⟨3, Tape.mk' (((ones x B0).cons 1).cons 0) (MR b C u v)⟩
  tm_run

/-- All copies of a round. -/
theorem pass_loop (T : ℕ) (hT : 0 < T) : ∀ y x C (S : ℕ × ℕ),
    ∃ s, nSteps brocard22 s (pCfg x y T 0 C S.1 S.2) =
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
    obtain ⟨s₂, hs₂⟩ := pass_end_succ x y T (C + T) (push^[T] S).1 (push^[T] S).2 (by omega)
    obtain ⟨s₃, hs₃⟩ := ih (x + 1) (C + T) (push^[T] S)
    refine ⟨s₁ + s₂ + s₃, ?_⟩
    rw [← Function.iterate_add_apply] at hs₃
    rw [show x + (y + 1) + 1 = x + 1 + y + 1 by omega,
      show C + (y + 1 + 1) * T = C + T + (y + 1) * T by ring,
      show (y + 1 + 1) * T = (y + 1) * T + T by ring]
    exact nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃

/-- A whole round: `N` has `n` cells, the template `T` is copied `n + 1` times. -/
theorem round (n T : ℕ) (S : ℕ × ℕ) (hT : 0 < T) :
    ∃ s, nSteps brocard22 s (pCfg 0 n T 0 0 S.1 S.2) =
      some (reCfg (n + 1) T ((n + 1) * T) (push^[(n + 1) * T] S).1 (push^[(n + 1) * T] S).2) := by
  obtain ⟨s, hs⟩ := pass_loop T hT n 0 0 S
  rw [show 0 + n + 1 = n + 1 by omega, Nat.zero_add] at hs
  exact ⟨s, hs⟩

/-! ## End of a Round: the Gate -/

/-- Four cells of the template bring `Ea` back to `Ea`. -/
theorem gate_four (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard22 4 ⟨3, Tape.mk' L (ones (k + 4) R)⟩ = some ⟨3, Tape.mk' (ones 4 L) (ones k R)⟩
        := by
  change nSteps brocard22 4 ⟨3, Tape.mk' L (((((ones k R).cons 1).cons 1).cons 1).cons 1)⟩ =
    some ⟨3, Tape.mk' ((((L.cons 1).cons 1).cons 1).cons 1) (ones k R)⟩
  tm_run

theorem gate_mult (j : ℕ) : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    nSteps brocard22 (4 * j) ⟨3, Tape.mk' L (ones (4 * j + k) R)⟩ =
      some ⟨3, Tape.mk' (ones (4 * j) L) (ones k R)⟩ := by
  induction j with
  | zero => intro k L R; simp only [Nat.mul_zero, Nat.zero_add, ones_zero]; rfl
  | succ j ih =>
    intro k L R
    have h₁ : nSteps brocard22 4 ⟨3, Tape.mk' L (ones (4 * (j + 1) + k) R)⟩ =
        some ⟨3, Tape.mk' (ones 4 L) (ones (4 * j + k) R)⟩ := by
      rw [show 4 * (j + 1) + k = 4 * j + k + 4 by omega]; exact gate_four _ L R
    have := nSteps_bind_eq h₁ (ih k (ones 4 L) R)
    rwa [← ones_add, show 4 * j + 4 = 4 * (j + 1) by omega,
      show 4 + 4 * j = 4 * (j + 1) by omega] at this

/-- `E4` crosses the copies, `E5` erases their last cell and `Bp` starts the next round on
the last cell of the merged block. -/
theorem merge (n D C u v : ℕ) :
    ∃ s, nSteps brocard22 s ⟨6, Tape.mk' (ones D ((ones n B0).cons 0)) (CR (C + 1) u v)⟩ =
      some (pCfg 0 n (C + D) 0 0 u v) := by
  set Y := ones D ((ones n B0).cons 0) with hY
  have h₁ := sweepR sE4_1 (C + 1) Y ((SR u v).cons 0)
  have h₂ : nSteps brocard22 2 ⟨6, Tape.mk' (ones (C + 1) Y) ((SR u v).cons 0)⟩ =
      some ⟨8, mkL (ones C Y) (((SR u v).cons 0).cons 0)⟩ := by
    change nSteps brocard22 2 ⟨6, Tape.mk' ((ones C Y).cons 1) ((SR u v).cons 0)⟩ = _
    tm_run
  have e : pCfg 0 n (C + D) 0 0 u v = ⟨8, mkL (ones C Y) (((SR u v).cons 0).cons 0)⟩ := by
    rw [pCfg, NH_zero, ones_add]; rfl
  rw [e]
  exact ⟨_, nSteps_bind_eq h₁ h₂⟩

/-- Residue `2`: no test. -/
theorem gate_two (n j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard22 s (reCfg n (4 * j + 2) (C + 1) u v) =
      some (pCfg 0 n (4 * j + 2 + (C + 1)) 0 0 u v) := by
  set NL := (ones n B0).cons 0 with hNL
  have h₁ := gate_mult j 2 NL ((CR (C + 1) u v).cons 0)
  have h₂ : nSteps brocard22 3 ⟨3, Tape.mk' (ones (4 * j) NL) (ones 2 ((CR (C + 1) u v).cons 0))⟩ =
      some ⟨6, Tape.mk' (ones (4 * j + 3) NL) (CR (C + 1) u v)⟩ := by
    change _ = some (⟨6, Tape.mk' ((((ones (4 * j) NL).cons 1).cons 1).cons 1) (CR (C + 1) u v)⟩ :
        Cfg 22 2)
    change nSteps brocard22 3 ⟨3, Tape.mk' (ones (4 * j) NL)
      ((((CR (C + 1) u v).cons 0).cons 1).cons 1)⟩ = _
    tm_run
  obtain ⟨s₃, hs₃⟩ := merge n (4 * j + 3) C u v
  refine ⟨4 * j + 3 + s₃, by omega, ?_⟩
  rw [show 4 * j + 2 + (C + 1) = C + (4 * j + 3) by omega]
  exact nSteps_bind_eq (nSteps_bind_eq h₁ h₂) hs₃

/-- Residue `3`: no test. -/
theorem gate_three (n j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard22 s (reCfg n (4 * j + 3) (C + 1) u v) =
      some (pCfg 0 n (4 * j + 3 + (C + 1)) 0 0 u v) := by
  set NL := (ones n B0).cons 0 with hNL
  have h₁ := gate_mult j 3 NL ((CR (C + 1) u v).cons 0)
  have h₂ : nSteps brocard22 4 ⟨3, Tape.mk' (ones (4 * j) NL) (ones 3 ((CR (C + 1) u v).cons 0))⟩ =
      some ⟨6, Tape.mk' (ones (4 * j + 4) NL) (CR (C + 1) u v)⟩ := by
    change _ = some (⟨6, Tape.mk' (((((ones (4 * j) NL).cons 1).cons 1).cons 1).cons 1)
      (CR (C + 1) u v)⟩ : Cfg 22 2)
    change nSteps brocard22 4 ⟨3, Tape.mk' (ones (4 * j) NL)
      (((((CR (C + 1) u v).cons 0).cons 1).cons 1).cons 1)⟩ = _
    tm_run
  obtain ⟨s₃, hs₃⟩ := merge n (4 * j + 4) C u v
  refine ⟨4 * j + 4 + s₃, by omega, ?_⟩
  rw [show 4 * j + 3 + (C + 1) = C + (4 * j + 4) by omega]
  exact nSteps_bind_eq (nSteps_bind_eq h₁ h₂) hs₃

/-- Residue `0`: `Ea` fills the marker, `E2` crosses the copies, and `E3` reads the
first cell of the counter. -/
theorem gate_zero_test (n j C u v : ℕ) :
    ∃ s, nSteps brocard22 s (reCfg n (4 * j) (C + 1) u v) =
      some ⟨5, Tape.mk' ((ones (C + 1) (ones (4 * j + 1) ((ones n B0).cons 0))).cons 0) (SR u v)⟩
          := by
  set NL := (ones n B0).cons 0 with hNL
  have h₁ := gate_mult j 0 NL ((CR (C + 1) u v).cons 0)
  rw [Nat.add_zero, ones_zero] at h₁
  change ∃ s, nSteps brocard22 s ⟨3, Tape.mk' NL (ones (4 * j) ((CR (C + 1) u v).cons 0))⟩ = _
  have h₂ : step brocard22 ⟨3, Tape.mk' (ones (4 * j) NL) ((CR (C + 1) u v).cons 0)⟩ =
      some ⟨4, Tape.mk' (ones (4 * j + 1) NL) (ones (C + 1) ((SR u v).cons 0))⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sEa_0]; rfl
  have h₃ := sweepR sE2_1 (C + 1) (ones (4 * j + 1) NL) ((SR u v).cons 0)
  have h₄ : step brocard22 ⟨4, Tape.mk' (ones (C + 1) (ones (4 * j + 1) NL)) ((SR u v).cons 0)⟩ =
      some ⟨5, Tape.mk' ((ones (C + 1) (ones (4 * j + 1) NL)).cons 0) (SR u v)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sE2_0]
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (step_one h₄)))⟩

/-- Residue `0` with a nonempty first block of the counter: no halt. -/
theorem gate_zero_pass (n j C u v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard22 s (reCfg n (4 * j) (C + 1) (u + 1) v) =
      some (pCfg 0 n (4 * j + (C + 1)) 0 0 (u + 1) v) := by
  obtain ⟨s₁, h₁⟩ := gate_zero_test n j C (u + 1) v
  set Z := ones (C + 1) (ones (4 * j + 1) ((ones n B0).cons 0)) with hZ
  have h₂ : nSteps brocard22 3 ⟨5, Tape.mk' (Z.cons 0) (SR (u + 1) v)⟩ =
      some ⟨8, mkL (ones C (ones (4 * j + 1) ((ones n B0).cons 0)))
        (((SR (u + 1) v).cons 0).cons 0)⟩ := by
    change nSteps brocard22 3 ⟨5, Tape.mk' (((ones C (ones (4 * j + 1) ((ones n B0).cons 0))).cons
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
    ∃ s cfg, nSteps brocard22 s (reCfg n (4 * j) (C + 1) 0 v) = some cfg ∧
      step brocard22 cfg = none := by
  obtain ⟨s₁, h₁⟩ := gate_zero_test n j C 0 v
  refine ⟨s₁, _, h₁, ?_⟩
  change step brocard22 ⟨5, Tape.mk' _ ((ones v B0).cons 0)⟩ = none
  rw [ErdosTernary15.Tape.mk'_cons, sE3_0]

/-! ## Start (State `0` on the Blank Tape) -/

theorem init_eq : (init : Cfg 22 2) = ⟨0, Tape.mk' B0 B0⟩ := rfl

theorem start₁ : nSteps brocard22 12 ⟨0, Tape.mk' B0 B0⟩ =
    some ⟨18, Tape.mk' B0 (((((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons
        0).cons 0).cons 1).cons 0).cons 0)⟩ := by
  tm_run

theorem start₂ : nSteps brocard22 10
    ⟨18, Tape.mk' B0 (((((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons 0).cons
        0).cons 1).cons 0).cons 0)⟩ =
    some ⟨13, Tape.mk' ((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 0).cons 1).cons 0).cons 0)
        (((B0.cons 1).cons 0).cons 0)⟩ := by
  tm_run

theorem start₃ : nSteps brocard22 12
    ⟨13, Tape.mk' ((((((((B0.cons 1).cons 0).cons 0).cons 0).cons 0).cons 1).cons 0).cons 0)
        (((B0.cons 1).cons 0).cons 0)⟩ =
    some ⟨0, Tape.mk' ((((B0.cons 1).cons 1).cons 0).cons 1) (((((((B0.cons 1).cons 0).cons
        1).cons 0).cons 0).cons 1).cons 0)⟩ := by
  tm_run

theorem start₄ : nSteps brocard22 12
    ⟨0, Tape.mk' ((((B0.cons 1).cons 1).cons 0).cons 1) (((((((B0.cons 1).cons 0).cons 1).cons
        0).cons 0).cons 1).cons 0)⟩ =
    some ⟨14, Tape.mk' ((((((((((B0.cons 1).cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons
        1).cons 0).cons 0) ((B0.cons 1).cons 1)⟩ := by
  tm_run

theorem start₅ : nSteps brocard22 10
    ⟨14, Tape.mk' ((((((((((B0.cons 1).cons 1).cons 0).cons 0).cons 0).cons 1).cons 0).cons
        1).cons 0).cons 0) ((B0.cons 1).cons 1)⟩ =
    some (reCfg 3 2 1 0 2) := by
  change _ = some (⟨3, Tape.mk' ((((B0.cons 1).cons 1).cons 1).cons 0) ((((((((B0.cons 1).cons
      1).cons 0).cons 0).cons 1).cons 0).cons 1).cons 1)⟩ : Cfg 22 2)
  tm_run

/-- From the blank tape the machine reaches the end of round `4` in `56` steps: `N` has `3`
cells, the template `2`, the copies `1`, and the counter is `sOf 3 = (0, 2)`. The start uses the
cells that are never used later: `Eb` reading `0` (residue `1` of the gate), `Z1`, and `E5`
reading `0`. -/
theorem start : nSteps brocard22 56 init = some (reCfg 3 2 1 0 2) := by
  rw [init_eq]
  exact nSteps_bind_eq start₁ (nSteps_bind_eq start₂ (nSteps_bind_eq start₃
    (nSteps_bind_eq start₄ start₅)))

/-! ## Stages -/

/-- The end of round `m + 1` (`m ≥ 4`): `N` has `m` cells, the template `V m`, the copies
`m · V m`, and the counter has seen `V (m + 1) = (m + 1)! / 8` cells. -/
def stage (m : ℕ) : Cfg 22 2 :=
  reCfg m (V m) (m * V m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2

/-- The gate does not halt: it merges the block and the next round starts. -/
theorem gate_pass {m B C : ℕ} (u v : ℕ) (hB : B % 4 ≠ 1) (h : ¬ (B % 4 = 0 ∧ u = 0)) :
    ∃ s, 1 ≤ s ∧ nSteps brocard22 s (reCfg m B (C + 1) u v) =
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
    ∃ s, 1 ≤ s ∧ nSteps brocard22 s (stage m) = some (stage (m + 1)) := by
  have hB := V_pos hm
  obtain ⟨C, hC⟩ : ∃ C, m * V m = C + 1 := ⟨m * V m - 1, by
    have : 1 ≤ m * V m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega⟩
  set S := sOf (V (m + 1)) with hS
  have hg : ¬ (V m % 4 = 0 ∧ S.1 = 0) := by
    rintro ⟨h1, h2⟩; exact h ⟨h1, (sOf_fst_eq_zero_iff _).mp h2⟩
  obtain ⟨s₁, hs₁1, hs₁⟩ := gate_pass (m := m) (C := C) S.1 S.2 (V_mod_ne_one hm) hg
  obtain ⟨s₂, hs₂⟩ := round m (V m + (C + 1)) S (by omega)
  refine ⟨s₁ + s₂, by omega, ?_⟩
  have e1 : V m + (C + 1) = V (m + 1) := by rw [V_succ' hm, hC]
  rw [e1, push_iterate_sOf] at hs₂
  have e2 : V (m + 1) + (m + 1) * V (m + 1) = V (m + 1 + 1) := (V_succ' (by omega)).symm
  rw [e2] at hs₂
  change nSteps brocard22 (s₁ + s₂) (reCfg m (V m) (m * V m) S.1 S.2) =
    some (reCfg (m + 1) (V (m + 1)) ((m + 1) * V (m + 1)) (sOf (V (m + 1 + 1))).1
      (sOf (V (m + 1 + 1))).2)
  rw [hC]
  rw [e1] at hs₁
  exact nSteps_bind_eq hs₁ hs₂

/-- From round `9` on, a triangular block halts the machine. -/
theorem stage_halt {m : ℕ} (hm : 8 ≤ m) (h : IsTri (V (m + 1))) :
    ∃ s cfg, nSteps brocard22 s (stage m) = some cfg ∧ step brocard22 cfg = none := by
  have hB := V_pos (show 4 ≤ m by omega)
  obtain ⟨C, hC⟩ : ∃ C, m * V m = C + 1 := ⟨m * V m - 1, by
    have : 1 ≤ m * V m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega⟩
  have h0 : (sOf (V (m + 1))).1 = 0 := (sOf_fst_eq_zero_iff _).mpr h
  have h4 : V m = 4 * (V m / 4) := by have := V_mod_four hm; omega
  obtain ⟨s, cfg, hs, hnone⟩ := gate_zero_halt m (V m / 4) C (sOf (V (m + 1))).2
  refine ⟨s, cfg, ?_, hnone⟩
  change nSteps brocard22 s (reCfg m (V m) (m * V m) (sOf (V (m + 1))).1 (sOf (V (m + 1))).2) = _
  rw [hC, h0, ← h4] at *
  rw [← h4] at hs
  exact hs

/-- The start reaches `stage 4` (the end of round `5`). -/
theorem start_stage : ∃ s, 4 ≤ s ∧ nSteps brocard22 s init = some (stage 4) := by
  obtain ⟨s₂, -, hs₂⟩ := gate_two 3 0 0 0 2
  obtain ⟨s₃, hs₃⟩ := round 3 3 (0, 2) (by decide)
  refine ⟨56 + s₂ + s₃, by omega, ?_⟩
  have e : stage 4 = reCfg (3 + 1) 3 ((3 + 1) * 3) (push^[(3 + 1) * 3] (0, 2)).1
      (push^[(3 + 1) * 3] (0, 2)).2 := by
    have h3 : ((0, 2) : ℕ × ℕ) = sOf 3 := rfl
    rw [h3, push_iterate_sOf]
    rfl
  rw [e]
  exact nSteps_bind_eq (nSteps_bind_eq start hs₂) hs₃

/-! ## Halting Equivalence -/

/-- Without a counterexample up to `m + 1`, the machine reaches `stage m` in at least `m` steps. -/
theorem reach (m : ℕ) (hm : 4 ≤ m) (hc : Clear (m + 1)) :
    ∃ s, m ≤ s ∧ nSteps brocard22 s init = some (stage m) := by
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
    ∃ s cfg, nSteps brocard22 s init = some cfg ∧ step brocard22 cfg = none := by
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

/-- The 22-state machine halts on the blank tape if and only if `n! / 8` is triangular for some
`n ≥ 8`. -/
theorem halts_brocard22_iff_exists_tri :
    ConjectureMachines.Halts brocard22 ↔ ∃ n, 8 ≤ n ∧ IsTri (V n) := by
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

/-- The 22-state candidate machine halts on the blank tape if and only if the 23-state reference
machine `brocard_23` does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_brocard22_iff_exists_tri.trans Brocard23.halts_brocard23_iff_exists_tri.symm

/-- The candidate has one fewer state than the 23-state reference (`22 < 23`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states := by decide

end ConjectureMachines.Brocard22
