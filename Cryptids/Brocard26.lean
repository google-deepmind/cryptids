/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard27
public import Cryptids.ErdosTernary14

/-!
# Brocard26 (`brocard_26`)

The 26-state, 2-symbol blank-tape Turing machine `brocard_26` compresses `brocard_27`
(`27 → 26` states, `-1` state / `-3.70%`) while constructively preserving blank-tape halting
equivalence (`candidate_equivalent`, proved without `Classical.choice`): it halts on the blank
tape if and only if Brocard's problem `n! + 1 = m ^ 2` has a solution with `n > 7`.

## Provenance and Attribution

* **26-state blank-tape Brocard machine (`brocard_26`) and Lean 4 formalization (2026)**:
  Discovered and formalized by Raidh Shaaz Waleed, reducing Daniel Veljjanoski's 27-state machine
  `brocard_27` (`27 → 26` states).

## Architecture Overview (`27 → 26` states)

1. **Elimination of `X` (state `10` of `brocard_27` merged into `Bs` via `M1` → `M2`):**
   At the end of multiplication, `EN` reading `0` enters `M1` (`0R22`) instead of a dedicated
   merge state `X`. On the first `1` of the template `B`, `M1` steps left to `M2` on the
   separator, `M2` steps right into `Bs`, and `Bs` walks across `B` and fills the separator
   between the template and the copied block (`Bs(0) = 1L10`), handing directly to `TLs` to
   rewind to `TLx`.
2. **Self-Terminating Suppressed-Success Re-Test (`Bs(0) = 1L10`):**
   When the mod-4 warm-up gate suppresses a triangular success with `M ≡ 2` or `3 (mod 4)`
   (`n = 4, 5, 7`), `Bs` fills `B`'s hole and hands to `TLs` → `TLx` instead of `ER`, re-running
   the triangular chunk loop starting at the strictly larger chunk size `S`. Every re-success
   strictly increases `S`, so the re-test is constructively guaranteed to fail once `S > M` and
   cleanly erase `S` via `ER`/`ER2`/`ER3` to enter the next round `roundCfg n (M - 1)`.
3. **70-Step Zero-Extra-State Blank-Tape Bootstrap (`51/51` Active Cells Visited):**
   Started in state `0` (`TLx`) on the blank tape, `brocard_26` reuses `TLx(0) = 1L2` (`LN1`) and
   the loop-unused cell `M1(0) = 1L3` (`EN`) to pass through `testCfg 2 2` at step `16` and land
   at `testCfg 4 4` (`N = 4`, `B = 4! / 8 + 1 = 4`) in exactly `70` steps, visiting all `51`
   non-halting transitions by step `1,460`.
-/

@[expose] public section

namespace ConjectureMachines.Brocard26

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches nSteps_add
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Brocard27 (pre tri tri_succ tri_strictMono not_tri_between V eight_dvd_factorial V_succ V_pos
  V_mod_four IsTri isTri_V5 not_isTri_V6 isTri_V7 Clear clear_or_witness first_witness
  halts_brocard27_iff_exists_tri)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- 27-state Brocard reference machine (`brocard_27`). -/
abbrev reference : BundledMachine 2 := Machines.brocard27.bundle

/-- 26-state Brocard candidate machine (`brocard_26`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard26.bundle

/-- The 26-state Brocard machine (`brocard_26`), loaded from `artifacts/brocard_26/machine.txt`
in `Machines.lean`. -/
abbrev brocard26 : Machine 26 2 := Machines.brocard26

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

theorem nSteps_cons {M : Machine 26 2} {n : ℕ} {c c₁ c₂ : Cfg 26 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem stepR {q q' : Fin 26} {a b : Fin 2}
    (h : brocard26.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard26 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 26} {a b : Fin 2}
    (h : brocard26.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step brocard26 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition Table

States in file order (`X` removed relative to `brocard_27`):
`0` = TLx, `1` = LN0, `2` = LN1, `3` = EN, `4` = S1, `5` = R0, `6` = R1, `7` = L0, `8` = L1,
`9` = EC, `10` = TLs, `11` = TR0, `12` = TR1, `13` = SB, `14` = SC, `15` = TL0, `16` = TL1,
`17` = TE, `18` = ER, `19` = ER2, `20` = ER3, `21` = M0, `22` = M1, `23` = M2, `24` = M3,
`25` = Bs.
-/

theorem sTLx_0 (L R) : step brocard26 ⟨0, ⟨0, L, R⟩⟩ = some ⟨2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sTLx_1 (L R) : step brocard26 ⟨0, ⟨1, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sLN0_0 (L R) : step brocard26 ⟨1, ⟨0, L, R⟩⟩ = some ⟨2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sLN0_1 (L R) : step brocard26 ⟨1, ⟨1, L, R⟩⟩ = some ⟨1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sLN1_0 (L R) : step brocard26 ⟨2, ⟨0, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sLN1_1 (L R) : step brocard26 ⟨2, ⟨1, L, R⟩⟩ = some ⟨2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sEN_0 (L R) : step brocard26 ⟨3, ⟨0, L, R⟩⟩ = some ⟨22, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sEN_1 (L R) : step brocard26 ⟨3, ⟨1, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS1_0 (L R) : step brocard26 ⟨4, ⟨0, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS1_1 (L R) : step brocard26 ⟨4, ⟨1, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR0_0 (L R) : step brocard26 ⟨5, ⟨0, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR0_1 (L R) : step brocard26 ⟨5, ⟨1, L, R⟩⟩ = some ⟨5, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR1_0 (L R) : step brocard26 ⟨6, ⟨0, L, R⟩⟩ = some ⟨7, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sR1_1 (L R) : step brocard26 ⟨6, ⟨1, L, R⟩⟩ = some ⟨6, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL0_0 (L R) : step brocard26 ⟨7, ⟨0, L, R⟩⟩ = some ⟨8, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL0_1 (L R) : step brocard26 ⟨7, ⟨1, L, R⟩⟩ = some ⟨7, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL1_0 (L R) : step brocard26 ⟨8, ⟨0, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL1_1 (L R) : step brocard26 ⟨8, ⟨1, L, R⟩⟩ = some ⟨8, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sEC_0 (L R) : step brocard26 ⟨9, ⟨0, L, R⟩⟩ = some ⟨1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sEC_1 (L R) : step brocard26 ⟨9, ⟨1, L, R⟩⟩ = some ⟨5, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sTLs_0 (L R) : step brocard26 ⟨10, ⟨0, L, R⟩⟩ = some ⟨0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sTLs_1 (L R) : step brocard26 ⟨10, ⟨1, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sTR0_0 (L R) : step brocard26 ⟨11, ⟨0, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sTR0_1 (L R) : step brocard26 ⟨11, ⟨1, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sTR1_0 (L R) : step brocard26 ⟨12, ⟨0, L, R⟩⟩ = some ⟨13, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sTR1_1 (L R) : step brocard26 ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sSB_0 (L R) : step brocard26 ⟨13, ⟨0, L, R⟩⟩ = some ⟨14, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sSB_1 (L R) : step brocard26 ⟨13, ⟨1, L, R⟩⟩ = some ⟨15, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sSC_0 (L R) : step brocard26 ⟨14, ⟨0, L, R⟩⟩ = some ⟨21, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sSC_1 (L R) : step brocard26 ⟨14, ⟨1, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sTL0_0 (L R) : step brocard26 ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sTL0_1 (L R) : step brocard26 ⟨15, ⟨1, L, R⟩⟩ = some ⟨15, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sTL1_0 (L R) : step brocard26 ⟨16, ⟨0, L, R⟩⟩ = some ⟨17, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sTL1_1 (L R) : step brocard26 ⟨16, ⟨1, L, R⟩⟩ = some ⟨16, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sTE_0 (L R) : step brocard26 ⟨17, ⟨0, L, R⟩⟩ = some ⟨18, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sTE_1 (L R) : step brocard26 ⟨17, ⟨1, L, R⟩⟩ = some ⟨11, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sER_0 (L R) : step brocard26 ⟨18, ⟨0, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sER_1 (L R) : step brocard26 ⟨18, ⟨1, L, R⟩⟩ = some ⟨18, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sER2_0 (L R) : step brocard26 ⟨19, ⟨0, L, R⟩⟩ = some ⟨20, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sER2_1 (L R) : step brocard26 ⟨19, ⟨1, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sER3_0 (L R) : step brocard26 ⟨20, ⟨0, L, R⟩⟩ = some ⟨20, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sER3_1 (L R) : step brocard26 ⟨20, ⟨1, L, R⟩⟩ = some ⟨1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sM0_0 (L R : ListBlank (Fin 2)) : step brocard26 ⟨21, ⟨0, L, R⟩⟩ = none := rfl
theorem sM0_1 (L R) : step brocard26 ⟨21, ⟨1, L, R⟩⟩ = some ⟨22, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sM1_0 (L R) : step brocard26 ⟨22, ⟨0, L, R⟩⟩ = some ⟨3, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sM1_1 (L R) : step brocard26 ⟨22, ⟨1, L, R⟩⟩ = some ⟨23, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sM2_0 (L R) : step brocard26 ⟨23, ⟨0, L, R⟩⟩ = some ⟨25, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM2_1 (L R) : step brocard26 ⟨23, ⟨1, L, R⟩⟩ = some ⟨24, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sM3_0 (L R) : step brocard26 ⟨24, ⟨0, L, R⟩⟩ = some ⟨25, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM3_1 (L R) : step brocard26 ⟨24, ⟨1, L, R⟩⟩ = some ⟨21, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sBs_0 (L R) : step brocard26 ⟨25, ⟨0, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sBs_1 (L R) : step brocard26 ⟨25, ⟨1, L, R⟩⟩ = some ⟨25, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

/-- Runs the machine through a fixed sequence of steps on a concrete tape. -/
local macro "tm_run" : tactic => `(tactic| simp only [nSteps_succ, nSteps_zero, Option.bind_some,
  sTLx_0, sTLx_1, sLN0_0, sLN0_1, sLN1_0, sLN1_1, sEN_0, sEN_1, sS1_0, sS1_1, sR0_0, sR0_1,
  sR1_0, sR1_1, sL0_0, sL0_1, sL1_0, sL1_1, sEC_0, sEC_1, sTLs_0, sTLs_1, sTR0_0,
  sTR0_1, sTR1_0, sTR1_1, sSB_0, sSB_1, sSC_0, sSC_1, sTL0_0, sTL0_1, sTL1_0, sTL1_1, sTE_0,
  sTE_1, sER_0, sER_1, sER2_0, sER2_1, sER3_0, sER3_1, sM0_1, sM1_0, sM1_1, sM2_0, sM2_1,
  sM3_0, sM3_1, sBs_0, sBs_1,
  ErdosTernary15.Tape.mk'_cons, ErdosTernary15.Tape.mkL_cons, ErdosTernary15.Tape.mk'_B0, mkL_B0,
  ListBlank.append, B0_cons_zero])

/-! ## Sweeps over Ones -/

theorem sweepR {q : Fin 26}
    (h : ∀ L R, step brocard26 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard26 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) R = (ones k R).cons 1 from rfl,
      ErdosTernary15.Tape.mk'_cons, h, Option.bind_some, ih, ones_succ']

theorem sweepL {q : Fin 26}
    (h : ∀ L R, step brocard26 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard26 k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) L = (ones k L).cons 1 from rfl,
      ErdosTernary15.Tape.mkL_cons, h, Option.bind_some, ih, ones_succ']

/-! ## Tape Encoding and Configurations -/

/-- The cells left of `B`: the separator, then the `n` cells of `N`. -/
def NL (n : ℕ) : ListBlank (Fin 2) := (ones n B0).cons 0

/-- Start of a round: `LN0` on the last of the `v + 1` cells of `B`, `N` has `n` cells. -/
def roundCfg (n v : ℕ) : Cfg 26 2 := ⟨1, Tape.mk' (ones v (NL n)) (B0.cons 1)⟩

/-- Start of a test: `TLx` on the first of the `M` cells of `B`. -/
def testCfg (n M : ℕ) : Cfg 26 2 := ⟨0, Tape.mk' (NL n) (ones M B0)⟩

/-- Inside the copy loop: `R0` right of the cursor hole; `u` template cells are done and `v`
remain, `M` has `m` cells, and `N`'s hole has `a` cells to its left and `b` to its right. -/
def copyCfg (a b u v m : ℕ) : Cfg 26 2 :=
  ⟨5, Tape.mk' ((ones u ((ones b ((ones a B0).cons 0)).cons 0)).cons 0)
    (ones v ((ones m B0).cons 0))⟩

/-- `EN` on the first of the `b` remaining cells of `N`, `a` cells to its left; the template
has `V` cells and `M` has `m`. -/
def enCfg (a b V m : ℕ) : Cfg 26 2 :=
  ⟨3, Tape.mk' (ones a B0) (ones b ((ones V ((ones m B0).cons 0)).cons 0))⟩

/-- Inside the test: `TR0` on the separator right of `B`; the hole of `B` has `a` cells to its
left and `r` to its right; `S` has `p` cells, a hole, and `q` cells (`q = 0` and the blank
beyond `S` as the hole for a solid `S` of `p` cells). -/
def advCfg (n a r p q : ℕ) : Cfg 26 2 :=
  ⟨11, Tape.mk' (ones r ((ones a (NL n)).cons 0)) ((ones p ((ones q B0).cons 0)).cons 0)⟩

theorem ones_zero (L : ListBlank (Fin 2)) : ones 0 L = L := rfl

theorem ones_zero_B0 : ones 0 B0 = B0 := rfl

theorem advCfg_solid (n a r p : ℕ) :
    advCfg n a r p 0 = ⟨11, Tape.mk' (ones r ((ones a (NL n)).cons 0)) ((ones p B0).cons 0)⟩ := by
  simp only [advCfg, ones_zero_B0, B0_cons_zero]

/-! ## Multiply (States `1`–`9`, Merging via `M1` → `M2` → `Bs`) -/

/-- One copy step: the cursor moves one cell right and `M` gains a cell. -/
theorem copy_step (a b u v m : ℕ) :
    ∃ s, nSteps brocard26 s (copyCfg a b u (v + 1) m) = some (copyCfg a b (u + 1) v (m + 1)) := by
  set W := (ones b ((ones a B0).cons 0)).cons 0 with hW
  set Y := ones u W with hY
  have h₁ := sweepR sR0_1 (v + 1) (Y.cons 0) ((ones m B0).cons 0)
  have h₂ : step brocard26 ⟨5, Tape.mk' (ones (v + 1) (Y.cons 0)) ((ones m B0).cons 0)⟩ =
      some ⟨6, Tape.mk' ((ones (v + 1) (Y.cons 0)).cons 0) (ones m B0)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sR0_0]
  have h₃ := sweepR sR1_1 m ((ones (v + 1) (Y.cons 0)).cons 0) B0
  have h₄ : step brocard26 ⟨6, Tape.mk' (ones m ((ones (v + 1) (Y.cons 0)).cons 0)) B0⟩ =
      some ⟨7, mkL (ones m ((ones (v + 1) (Y.cons 0)).cons 0)) (B0.cons 1)⟩ := by
    rw [ErdosTernary15.Tape.mk'_B0, sR1_0]
  have h₅ := sweepL sL0_1 m ((ones (v + 1) (Y.cons 0)).cons 0) (B0.cons 1)
  have h₆ : step brocard26 ⟨7, mkL ((ones (v + 1) (Y.cons 0)).cons 0) (ones m (B0.cons 1))⟩ =
      some ⟨8, mkL (ones (v + 1) (Y.cons 0)) ((ones (m + 1) B0).cons 0)⟩ := by
    rw [ErdosTernary15.Tape.mkL_cons, sL0_0, ones_succ' m]
  have h₇ := sweepL sL1_1 (v + 1) (Y.cons 0) ((ones (m + 1) B0).cons 0)
  have h₈ : nSteps brocard26 2 ⟨8, mkL (Y.cons 0) (ones (v + 1) ((ones (m + 1) B0).cons 0))⟩ =
      some (copyCfg a b (u + 1) v (m + 1)) := by
    change nSteps brocard26 2 ⟨8, mkL (Y.cons 0) ((ones v ((ones (m + 1) B0).cons 0)).cons 1)⟩ =
      some ⟨5, Tape.mk' ((Y.cons 1).cons 0) (ones v ((ones (m + 1) B0).cons 0))⟩
    tm_run
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (nSteps_cons h₄
    (nSteps_bind_eq h₅ (nSteps_cons h₆ (nSteps_bind_eq h₇ h₈))))))⟩

/-- The last copy step: the cursor leaves the template, `LN0`/`LN1` return to the hole of `N`
and fill it, and `EN` reads the next cell of `N`. -/
theorem copy_done (a b u m : ℕ) :
    ∃ s, nSteps brocard26 s (copyCfg a b u 0 m) = some (enCfg (a + 1) b (u + 1) (m + 1)) := by
  set W := (ones b ((ones a B0).cons 0)).cons 0 with hW
  set Y := ones u W with hY
  have h₂ : step brocard26 (copyCfg a b u 0 m) =
      some ⟨6, Tape.mk' ((Y.cons 0).cons 0) (ones m B0)⟩ := by
    change step brocard26 ⟨5, Tape.mk' (Y.cons 0) ((ones m B0).cons 0)⟩ = _
    rw [ErdosTernary15.Tape.mk'_cons, sR0_0]
  have h₃ := sweepR sR1_1 m ((Y.cons 0).cons 0) B0
  have h₄ : step brocard26 ⟨6, Tape.mk' (ones m ((Y.cons 0).cons 0)) B0⟩ =
      some ⟨7, mkL (ones m ((Y.cons 0).cons 0)) (B0.cons 1)⟩ := by
    rw [ErdosTernary15.Tape.mk'_B0, sR1_0]
  have h₅ := sweepL sL0_1 m ((Y.cons 0).cons 0) (B0.cons 1)
  have h₆ : nSteps brocard26 3 ⟨7, mkL ((Y.cons 0).cons 0) (ones m (B0.cons 1))⟩ =
      some ⟨1, mkL (Y.cons 1) ((ones (m + 1) B0).cons 0)⟩ := by
    rw [ones_succ' m]
    tm_run
  have h₇ := sweepL sLN0_1 (u + 1) W ((ones (m + 1) B0).cons 0)
  have h₈ : step brocard26 ⟨1, mkL W (ones (u + 1) ((ones (m + 1) B0).cons 0))⟩ =
      some ⟨2, mkL (ones b ((ones a B0).cons 0))
        ((ones (u + 1) ((ones (m + 1) B0).cons 0)).cons 0)⟩ := by
    rw [hW, ErdosTernary15.Tape.mkL_cons, sLN0_0]
  have h₉ := sweepL sLN1_1 b ((ones a B0).cons 0)
    ((ones (u + 1) ((ones (m + 1) B0).cons 0)).cons 0)
  have h₁₀ : step brocard26 ⟨2, mkL ((ones a B0).cons 0)
      (ones b ((ones (u + 1) ((ones (m + 1) B0).cons 0)).cons 0))⟩ =
      some (enCfg (a + 1) b (u + 1) (m + 1)) := by
    rw [ErdosTernary15.Tape.mkL_cons, sLN1_0]
    rfl
  have hY1 : Y.cons 1 = ones (u + 1) W := rfl
  rw [hY1] at h₆
  exact ⟨_, nSteps_cons h₂ (nSteps_bind_eq h₃ (nSteps_cons h₄ (nSteps_bind_eq h₅
    (nSteps_bind_eq h₆ (nSteps_bind_eq h₇ (nSteps_cons h₈ (nSteps_bind_eq h₉
    (step_one h₁₀))))))))⟩

/-- A whole copy of the template. -/
theorem copy_loop (a b u : ℕ) : ∀ v m, ∃ s, nSteps brocard26 s (copyCfg a b u v m) =
    some (enCfg (a + 1) b (u + v + 1) (m + v + 1)) := by
  intro v
  induction v generalizing u with
  | zero => intro m; simpa using copy_done a b u m
  | succ v ih =>
    intro m
    obtain ⟨s₁, hs₁⟩ := copy_step a b u v m
    obtain ⟨s₂, hs₂⟩ := ih (u + 1) (m + 1)
    refine ⟨s₁ + s₂, ?_⟩
    rw [show u + (v + 1) + 1 = u + 1 + v + 1 by omega,
      show m + (v + 1) + 1 = m + 1 + v + 1 by omega]
    exact nSteps_bind_eq hs₁ hs₂

/-- `EN` finds a cell of `N`: it becomes the hole, `S1` runs to `B`, and `EC` makes the cursor. -/
theorem en_step (a c w m : ℕ) :
    ∃ s, nSteps brocard26 s (enCfg a (c + 1) (w + 1) m) = some (copyCfg a c 0 w m) := by
  have h₁ : step brocard26 (enCfg a (c + 1) (w + 1) m) =
      some ⟨4, Tape.mk' ((ones a B0).cons 0)
        (ones c ((ones (w + 1) ((ones m B0).cons 0)).cons 0))⟩ := by
    change step brocard26 ⟨3, Tape.mk' (ones a B0)
      ((ones c ((ones (w + 1) ((ones m B0).cons 0)).cons 0)).cons 1)⟩ = _
    rw [ErdosTernary15.Tape.mk'_cons, sEN_1]
  have h₂ := sweepR sS1_1 c ((ones a B0).cons 0) ((ones (w + 1) ((ones m B0).cons 0)).cons 0)
  have h₃ : nSteps brocard26 2 ⟨4, Tape.mk' (ones c ((ones a B0).cons 0))
      ((ones (w + 1) ((ones m B0).cons 0)).cons 0)⟩ = some (copyCfg a c 0 w m) := by
    change nSteps brocard26 2 ⟨4, Tape.mk' (ones c ((ones a B0).cons 0))
      (((ones w ((ones m B0).cons 0)).cons 1).cons 0)⟩ =
      some ⟨5, Tape.mk' (((ones c ((ones a B0).cons 0)).cons 0).cons 0)
        (ones w ((ones m B0).cons 0))⟩
    tm_run
  exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ h₃)⟩

/-- The hole of `N` walks through the `b` remaining cells, one copy of the template each. -/
theorem en_loop (w : ℕ) : ∀ a b m, ∃ s, nSteps brocard26 s (enCfg a b (w + 1) m) =
    some (enCfg (a + b) 0 (w + 1) (m + b * (w + 1))) := by
  intro a b
  induction b generalizing a with
  | zero => intro m; exact ⟨0, by simp [enCfg]⟩
  | succ c ih =>
    intro m
    obtain ⟨s₁, hs₁⟩ := en_step a c w m
    obtain ⟨s₂, hs₂⟩ := copy_loop a c 0 w m
    obtain ⟨s₃, hs₃⟩ := ih (a + 1) (m + w + 1)
    refine ⟨s₁ + s₂ + s₃, ?_⟩
    rw [show a + (c + 1) = a + 1 + c by omega,
      show m + (c + 1) * (w + 1) = m + w + 1 + c * (w + 1) by ring]
    simp only [Nat.zero_add] at hs₂
    exact nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃

/-- `N` exhausted: `EN(0) → M1(1) → M2(0) → Bs` merges the `V + 1`-cell template and `M`, and
`TLs` returns to the start of `B` (eliminating `brocard_27`'s dedicated merge state `X`). -/
theorem en_exit (a V m : ℕ) :
    ∃ s, nSteps brocard26 s (enCfg a 0 (V + 1) m) = some (testCfg a (V + m + 2)) := by
  have h₁ : nSteps brocard26 3 (enCfg a 0 (V + 1) m) =
      some ⟨25, Tape.mk' (NL a) (ones (V + 1) ((ones m B0).cons 0))⟩ := by
    change nSteps brocard26 3 ⟨3, Tape.mk' (ones a B0)
      (((ones V ((ones m B0).cons 0)).cons 1).cons 0)⟩ =
      some ⟨25, Tape.mk' ((ones a B0).cons 0) (((ones V ((ones m B0).cons 0)).cons 1))⟩
    tm_run
  have h₂ := sweepR sBs_1 (V + 1) (NL a) ((ones m B0).cons 0)
  have h₃ : step brocard26 ⟨25, Tape.mk' (ones (V + 1) (NL a)) ((ones m B0).cons 0)⟩ =
      some ⟨10, mkL (ones (V + 1) (NL a)) (ones (m + 1) B0)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sBs_0]
    rfl
  have h₄ := sweepL sTLs_1 (V + 1) (NL a) (ones (m + 1) B0)
  have h₅ : step brocard26 ⟨10, mkL (NL a) (ones (V + 1) (ones (m + 1) B0))⟩ =
      some (testCfg a (V + m + 2)) := by
    rw [NL, ErdosTernary15.Tape.mkL_cons, sTLs_0, ← ones_add]
    rw [show V + 1 + (m + 1) = V + m + 2 by omega]
    rfl
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄
    (step_one h₅))))⟩

/-- `LN1` on the blank left of `N` writes the new cell of `N`, and `EN` reads `N`'s first
cell. -/
theorem ln_exit (n v : ℕ) :
    step brocard26 ⟨2, mkL B0 (ones n ((ones (v + 1) B0).cons 0))⟩ =
      some (enCfg 1 n (v + 1) 0) := by
  rw [mkL_B0, sLN1_0]
  change _ = some (⟨3, Tape.mk' (B0.cons 1)
    (ones n ((ones (v + 1) ((ones 0 B0).cons 0)).cons 0))⟩ : Cfg 26 2)
  rw [ones_zero_B0, B0_cons_zero]

/-- The start of a round: `LN0`/`LN1` write a cell left of `N` and `EN` reads its first cell. -/
theorem round_start (n v : ℕ) :
    ∃ s, nSteps brocard26 s (roundCfg n v) = some (enCfg 1 n (v + 1) 0) := by
  have h₁ : roundCfg n v = ⟨1, mkL (ones (v + 1) (NL n)) B0⟩ := by
    change (⟨1, Tape.mk' (ones v (NL n)) (B0.cons 1)⟩ : Cfg 26 2) =
      ⟨1, mkL ((ones v (NL n)).cons 1) B0⟩
    rw [ErdosTernary15.Tape.mk'_cons, ErdosTernary15.Tape.mkL_cons]
  have h₂ := sweepL sLN0_1 (v + 1) (NL n) B0
  have h₃ : step brocard26 ⟨1, mkL (NL n) (ones (v + 1) B0)⟩ =
      some ⟨2, mkL (ones n B0) ((ones (v + 1) B0).cons 0)⟩ := by
    rw [NL, ErdosTernary15.Tape.mkL_cons, sLN0_0]
  have h₄ := sweepL sLN1_1 n B0 ((ones (v + 1) B0).cons 0)
  rw [h₁]
  exact ⟨_, nSteps_bind_eq h₂ (nSteps_cons h₃ (nSteps_bind_eq h₄ (step_one (ln_exit n v))))⟩

/-- From `EN` on the first cell of `N`: `B` with `v + 1` cells becomes `(n + 1) (v + 1) + 1`
cells and the test starts. -/
theorem multiply_en (n v : ℕ) :
    ∃ s, nSteps brocard26 s (enCfg 1 n (v + 1) 0) =
      some (testCfg (n + 1) ((n + 1) * (v + 1) + 1)) := by
  obtain ⟨s₂, hs₂⟩ := en_loop v 1 n 0
  obtain ⟨s₃, hs₃⟩ := en_exit (1 + n) v (0 + n * (v + 1))
  refine ⟨s₂ + s₃, ?_⟩
  have e : (n + 1) * (v + 1) + 1 = v + (0 + n * (v + 1)) + 2 := by ring
  rw [show n + 1 = 1 + n by omega] at e ⊢
  rw [e]
  exact nSteps_bind_eq hs₂ hs₃

/-- A whole round: `B` with `v + 1` cells becomes `(n + 1) (v + 1) + 1` cells and `N` grows. -/
theorem multiply (n v : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps brocard26 s (roundCfg n v) =
      some (testCfg (n + 1) ((n + 1) * (v + 1) + 1)) := by
  obtain ⟨s₁, hs₁⟩ := round_start n v
  obtain ⟨s₂, hs₂⟩ := multiply_en n v
  refine ⟨s₁ + s₂, ?_, nSteps_bind_eq hs₁ hs₂⟩
  have : 1 ≤ s₁ := by
    rcases Nat.eq_zero_or_pos s₁ with rfl | h
    · simp [roundCfg, enCfg] at hs₁
    · exact h
  omega

/-! ## Test and Fail (States `0`, `10`–`20`) -/

/-- `k` zeros followed by `L`. -/
def zeros (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 0) L

theorem zeros_succ' (k : ℕ) (L : ListBlank (Fin 2)) : zeros (k + 1) L = zeros k (L.cons 0) := by
  rw [zeros, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem zeros_B0 (k : ℕ) : zeros k B0 = B0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros_succ', B0_cons_zero, ih]

/-- A state that erases ones while moving right. -/
theorem sweepR_erase {q : Fin 26}
    (h : ∀ L R, step brocard26 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 0) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard26 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show ones (k + 1) R = (ones k R).cons 1 from rfl,
      ErdosTernary15.Tape.mk'_cons, h, Option.bind_some, ih, zeros_succ']

/-- A state that moves left over zeros. -/
theorem sweepL_zeros {q : Fin 26}
    (h : ∀ L R, step brocard26 ⟨q, ⟨0, L, R⟩⟩ = some ⟨q, mkL L (R.cons 0)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard26 k ⟨q, mkL (zeros k L) R⟩ = some ⟨q, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, show zeros (k + 1) L = (zeros k L).cons 0 from rfl,
      ErdosTernary15.Tape.mkL_cons, h, Option.bind_some, ih, zeros_succ']

/-- `TR0` right after the hole of `B`, with `r` cells of `B` still to pass. -/
def tCfg (n a r p q : ℕ) : Cfg 26 2 :=
  ⟨11, Tape.mk' ((ones a (NL n)).cons 0) (ones r ((ones p ((ones q B0).cons 0)).cons 0))⟩

theorem t_to_adv (n a r p q : ℕ) :
    nSteps brocard26 r (tCfg n a r p q) = some (advCfg n a r p q) :=
  sweepR sTR0_1 r _ _

/-- The test starts: `TLx` erases the first cell of `B`. -/
theorem test_start (n r : ℕ) :
    ∃ s, nSteps brocard26 s (testCfg n (r + 1)) = some (advCfg n 0 r 0 0) := by
  have h₁ : step brocard26 (testCfg n (r + 1)) = some (tCfg n 0 r 0 0) := by
    change step brocard26 ⟨0, Tape.mk' (NL n) ((ones r B0).cons 1)⟩ =
      some ⟨11, Tape.mk' ((NL n).cons 0) (ones r ((ones 0 ((ones 0 B0).cons 0)).cons 0))⟩
    rw [ErdosTernary15.Tape.mk'_cons, sTLx_1, ones_zero_B0, B0_cons_zero, ones_zero_B0,
      B0_cons_zero]
  exact ⟨_, nSteps_cons h₁ (t_to_adv n 0 r 0 0)⟩

/-- One unit: the hole of `S` moves one cell left and the hole of `B` one cell right. -/
theorem adv_step (n a r p q : ℕ) :
    ∃ s, nSteps brocard26 s (advCfg n a (r + 1) (p + 1) q) = some (tCfg n (a + 1) r p (q + 1)) := by
  set H := (ones a (NL n)).cons 0 with hH
  set Lr := ones (r + 1) H with hLr
  have h₁ : step brocard26 (advCfg n a (r + 1) (p + 1) q) =
      some ⟨12, Tape.mk' (Lr.cons 0) (ones (p + 1) ((ones q B0).cons 0))⟩ := by
    change step brocard26 ⟨11, Tape.mk' Lr ((ones (p + 1) ((ones q B0).cons 0)).cons 0)⟩ = _
    rw [ErdosTernary15.Tape.mk'_cons, sTR0_0]
  have h₂ := sweepR sTR1_1 (p + 1) (Lr.cons 0) ((ones q B0).cons 0)
  have h₃ : nSteps brocard26 2 ⟨12, Tape.mk' (ones (p + 1) (Lr.cons 0)) ((ones q B0).cons 0)⟩ =
      some ⟨15, mkL (ones p (Lr.cons 0)) ((ones (q + 1) B0).cons 0)⟩ := by
    change nSteps brocard26 2 ⟨12, Tape.mk' ((ones p (Lr.cons 0)).cons 1) ((ones q B0).cons 0)⟩ =
      some ⟨15, mkL (ones p (Lr.cons 0)) (((ones q B0).cons 1).cons 0)⟩
    tm_run
  have h₄ := sweepL sTL0_1 p (Lr.cons 0) ((ones (q + 1) B0).cons 0)
  have h₅ : step brocard26 ⟨15, mkL (Lr.cons 0) (ones p ((ones (q + 1) B0).cons 0))⟩ =
      some ⟨16, mkL Lr ((ones p ((ones (q + 1) B0).cons 0)).cons 0)⟩ := by
    rw [ErdosTernary15.Tape.mkL_cons, sTL0_0]
  have h₆ := sweepL sTL1_1 (r + 1) H ((ones p ((ones (q + 1) B0).cons 0)).cons 0)
  have h₇ : nSteps brocard26 2
      ⟨16, mkL H (ones (r + 1) ((ones p ((ones (q + 1) B0).cons 0)).cons 0))⟩ =
      some (tCfg n (a + 1) r p (q + 1)) := by
    change nSteps brocard26 2 ⟨16, mkL ((ones a (NL n)).cons 0)
      ((ones r ((ones p ((ones (q + 1) B0).cons 0)).cons 0)).cons 1)⟩ =
      some ⟨11, Tape.mk' (((ones a (NL n)).cons 1).cons 0)
        (ones r ((ones p ((ones (q + 1) B0).cons 0)).cons 0))⟩
    tm_run
  exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_bind_eq h₃ (nSteps_bind_eq h₄
    (nSteps_cons h₅ (nSteps_bind_eq h₆ h₇)))))⟩

/-- `p` units in a row, while `B` has enough cells. -/
theorem adv_many (n : ℕ) : ∀ p a r p' q, ∃ s, nSteps brocard26 s (advCfg n a (r + p) (p + p') q) =
    some (advCfg n (a + p) r p' (q + p)) := by
  intro p
  induction p with
  | zero => intro a r p' q; exact ⟨0, by simp⟩
  | succ p ih =>
    intro a r p' q
    obtain ⟨s₁, hs₁⟩ := adv_step n a (r + p) (p + p') q
    have h₂ := t_to_adv n (a + 1) (r + p) (p + p') (q + 1)
    obtain ⟨s₃, hs₃⟩ := ih (a + 1) r p' (q + 1)
    refine ⟨s₁ + (r + p) + s₃, ?_⟩
    rw [show r + (p + 1) = r + p + 1 by omega, show p + 1 + p' = p + p' + 1 by omega,
      show a + (p + 1) = a + 1 + p by omega, show q + (p + 1) = q + 1 + p by omega]
    exact nSteps_bind_eq (nSteps_bind_eq hs₁ h₂) hs₃

/-- The wrap: the hole of `S` is at its first cell, `B` has cells left; `S` becomes solid with
one more cell and the next chunk starts. -/
theorem adv_wrap (n a r q : ℕ) :
    nSteps brocard26 4 (advCfg n a (r + 1) 0 q) = some (advCfg n a (r + 1) (q + 1) 0) := by
  rw [advCfg_solid]
  change nSteps brocard26 4 ⟨11, Tape.mk' ((ones r ((ones a (NL n)).cons 0)).cons 1)
      (((ones q B0).cons 0).cons 0)⟩ =
    some ⟨11, Tape.mk' ((ones r ((ones a (NL n)).cons 0)).cons 1)
      ((((ones q B0).cons 1).cons 0))⟩
  tm_run

/-- The wrap with `B` exhausted: success, `M0` starts the gate on the last cell of `B`. -/
theorem adv_success (n a q : ℕ) :
    nSteps brocard26 4 (advCfg n a 0 0 q) =
      some ⟨21, mkL (ones a (NL n)) (((ones (q + 1) B0).cons 0).cons 0)⟩ := by
  change nSteps brocard26 4 ⟨11, Tape.mk' ((ones a (NL n)).cons 0) (((ones q B0).cons 0).cons 0)⟩ =
    some ⟨21, mkL (ones a (NL n)) ((((ones q B0).cons 1).cons 0).cons 0)⟩
  tm_run

/-- A unit with `B` exhausted: `TE` finds the separator, `ER`/`ER2` erase `S`, `ER3` returns,
erasing the last cell of `B`, and the next round starts. -/
theorem adv_fail (n a p q : ℕ) :
    ∃ s, nSteps brocard26 s (advCfg n (a + 1) 0 (p + 1) q) = some (roundCfg n a) := by
  set H := (ones (a + 1) (NL n)).cons 0 with hH
  have h₁ : step brocard26 (advCfg n (a + 1) 0 (p + 1) q) =
      some ⟨12, Tape.mk' (H.cons 0) (ones (p + 1) ((ones q B0).cons 0))⟩ := by
    change step brocard26 ⟨11, Tape.mk' H ((ones (p + 1) ((ones q B0).cons 0)).cons 0)⟩ = _
    rw [ErdosTernary15.Tape.mk'_cons, sTR0_0]
  have h₂ := sweepR sTR1_1 (p + 1) (H.cons 0) ((ones q B0).cons 0)
  have h₃ : nSteps brocard26 2 ⟨12, Tape.mk' (ones (p + 1) (H.cons 0)) ((ones q B0).cons 0)⟩ =
      some ⟨15, mkL (ones p (H.cons 0)) ((ones (q + 1) B0).cons 0)⟩ := by
    change nSteps brocard26 2 ⟨12, Tape.mk' ((ones p (H.cons 0)).cons 1) ((ones q B0).cons 0)⟩ =
      some ⟨15, mkL (ones p (H.cons 0)) (((ones q B0).cons 1).cons 0)⟩
    tm_run
  have h₄ := sweepL sTL0_1 p (H.cons 0) ((ones (q + 1) B0).cons 0)
  have h₅ : nSteps brocard26 3 ⟨15, mkL (H.cons 0) (ones p ((ones (q + 1) B0).cons 0))⟩ =
      some ⟨18, Tape.mk' (((ones (a + 1) (NL n)).cons 1).cons 0)
        (ones p ((ones (q + 1) B0).cons 0))⟩ := by
    rw [hH]
    tm_run
  have h₆ := sweepR_erase sER_1 p (((ones (a + 1) (NL n)).cons 1).cons 0) ((ones (q + 1) B0).cons 0)
  set W := ((ones (a + 1) (NL n)).cons 1).cons 0 with hW
  have h₇ : step brocard26 ⟨18, Tape.mk' (zeros p W) ((ones (q + 1) B0).cons 0)⟩ =
      some ⟨19, Tape.mk' ((zeros p W).cons 0) (ones (q + 1) B0)⟩ := by
    rw [ErdosTernary15.Tape.mk'_cons, sER_0]
  have h₈ := sweepR_erase sER2_1 (q + 1) ((zeros p W).cons 0) B0
  have h₉ : step brocard26 ⟨19, Tape.mk' (zeros (q + 1) ((zeros p W).cons 0)) B0⟩ =
      some ⟨20, mkL (zeros (q + 1) ((zeros p W).cons 0)) B0⟩ := by
    rw [ErdosTernary15.Tape.mk'_B0, sER2_0, B0_cons_zero]
  have h₁₀ := sweepL_zeros sER3_0 (q + 1) ((zeros p W).cons 0) B0
  rw [zeros_B0] at h₁₀
  have h₁₁ : step brocard26 ⟨20, mkL ((zeros p W).cons 0) B0⟩ = some ⟨20, mkL (zeros p W) B0⟩ := by
    rw [ErdosTernary15.Tape.mkL_cons, sER3_0, B0_cons_zero]
  have h₁₂ := sweepL_zeros sER3_0 p W B0
  rw [zeros_B0] at h₁₂
  have h₁₃ : nSteps brocard26 2 ⟨20, mkL W B0⟩ = some (roundCfg n a) := by
    rw [hW]
    change nSteps brocard26 2 ⟨20, mkL ((((ones a (NL n)).cons 1).cons 1).cons 0) B0⟩ =
      some ⟨1, Tape.mk' (ones a (NL n)) (B0.cons 1)⟩
    tm_run
  exact ⟨_, nSteps_cons h₁ (nSteps_bind_eq h₂ (nSteps_bind_eq h₃ (nSteps_bind_eq h₄
    (nSteps_bind_eq h₅ (nSteps_bind_eq h₆ (nSteps_cons h₇ (nSteps_bind_eq h₈ (nSteps_cons h₉
    (nSteps_bind_eq h₁₀ (nSteps_cons h₁₁ (nSteps_bind_eq h₁₂ h₁₃)))))))))))⟩

/-! ## Triangular Numbers and the Chunk Loop -/

/-- The success configuration: `M0` on the last cell of `B` (`a` ones, the hole after them),
`S` solid with `S` cells. -/
def succCfg (n a S : ℕ) : Cfg 26 2 :=
  ⟨21, mkL (ones a (NL n)) (((ones S B0).cons 0).cons 0)⟩

/-- From the start of the chunk of size `s ≥ 1` with `r + 1` cells of `B` left: success if the
cells of `B` form a triangular number, otherwise the next round. -/
theorem chunk_loop (n : ℕ) : ∀ r s a, 1 ≤ s → a = pre s →
    (∃ j, a + r + 1 = tri j ∧ ∃ t, nSteps brocard26 t (advCfg n a (r + 1) s 0) =
      some (succCfg n (a + r + 1) (j + 1))) ∨
    ((¬ ∃ j, a + r + 1 = tri j) ∧ ∃ t, nSteps brocard26 t (advCfg n a (r + 1) s 0) =
      some (roundCfg n (a + r))) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro s a hs ha
  rcases Nat.lt_or_ge (r + 1) s with hlt | hge
  · obtain ⟨p', hp'⟩ : ∃ p', s = r + 1 + (p' + 1) := ⟨s - r - 2, by omega⟩
    obtain ⟨t₁, ht₁⟩ := adv_many n (r + 1) a 0 (p' + 1) 0
    rw [Nat.zero_add, ← hp', show a + (r + 1) = a + r + 1 by omega] at ht₁
    obtain ⟨t₂, ht₂⟩ := adv_fail n (a + r) p' (r + 1)
    refine Or.inr ⟨?_, t₁ + t₂, nSteps_bind_eq ht₁ ht₂⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have e1 : tri s' = pre s' + s' := rfl
    have e2 : tri (s' + 1) = pre s' + s' + (s' + 1) := rfl
    have e3 : pre (s' + 1) = pre s' + s' := rfl
    have h1 : tri s' < a + r + 1 := by omega
    have h2 : a + r + 1 < tri (s' + 1) := by omega
    exact not_tri_between h1 h2
  · obtain ⟨r', hr'⟩ : ∃ r', r + 1 = r' + s := ⟨r + 1 - s, by omega⟩
    obtain ⟨t₁, ht₁⟩ := adv_many n s a r' 0 0
    rw [Nat.zero_add, Nat.add_zero, ← hr'] at ht₁
    rcases Nat.eq_zero_or_pos r' with rfl | hr'pos
    · have ht₂ := adv_success n (a + s) s
      refine Or.inl ⟨s, ?_, t₁ + 4, ?_⟩
      · rw [tri, pre, ha]; omega
      · rw [show a + r + 1 = a + s by omega]
        exact nSteps_bind_eq ht₁ ht₂
    · obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
      have ht₂ := adv_wrap n (a + s) r'' s
      obtain ⟨j, hj, t₃, ht₃⟩ | ⟨hj, t₃, ht₃⟩ :=
        ih r'' (by omega) (s + 1) (a + s) (by omega) (by rw [ha]; rfl)
      · refine Or.inl ⟨j, ?_, t₁ + 4 + t₃, ?_⟩
        · rw [← hj]; omega
        · rw [show a + r + 1 = a + s + r'' + 1 by omega]
          exact nSteps_bind_eq (nSteps_bind_eq ht₁ ht₂) ht₃
      · refine Or.inr ⟨?_, t₁ + 4 + t₃, ?_⟩
        · rw [show a + r + 1 = a + s + r'' + 1 by omega]; exact hj
        · rw [show a + r = a + s + r'' by omega]
          exact nSteps_bind_eq (nSteps_bind_eq ht₁ ht₂) ht₃

/-- General chunk loop starting from any chunk size `s ≥ 1` (without assuming `a = pre s`):
either `B` is exhausted on a wrap with strictly larger chunk size `s' ≥ s + 1`, or the test
fails and enters `roundCfg n (a + r)`. Used to prove termination of suppressed-success re-tests. -/
theorem chunk_loop_from (n : ℕ) : ∀ r s a, 1 ≤ s →
    (∃ s', s + 1 ≤ s' ∧ ∃ t, nSteps brocard26 t (advCfg n a (r + 1) s 0) =
      some (succCfg n (a + r + 1) s')) ∨
    (∃ t, nSteps brocard26 t (advCfg n a (r + 1) s 0) =
      some (roundCfg n (a + r))) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro s a hs
  rcases Nat.lt_or_ge (r + 1) s with hlt | hge
  · obtain ⟨p', hp'⟩ : ∃ p', s = r + 1 + (p' + 1) := ⟨s - r - 2, by omega⟩
    obtain ⟨t₁, ht₁⟩ := adv_many n (r + 1) a 0 (p' + 1) 0
    rw [Nat.zero_add, ← hp', show a + (r + 1) = a + r + 1 by omega] at ht₁
    obtain ⟨t₂, ht₂⟩ := adv_fail n (a + r) p' (r + 1)
    exact Or.inr ⟨t₁ + t₂, nSteps_bind_eq ht₁ ht₂⟩
  · obtain ⟨r', hr'⟩ : ∃ r', r + 1 = r' + s := ⟨r + 1 - s, by omega⟩
    obtain ⟨t₁, ht₁⟩ := adv_many n s a r' 0 0
    rw [Nat.zero_add, Nat.add_zero, ← hr'] at ht₁
    rcases Nat.eq_zero_or_pos r' with rfl | hr'pos
    · have ht₂ := adv_success n (a + s) s
      refine Or.inl ⟨s + 1, le_rfl, t₁ + 4, ?_⟩
      rw [show a + r + 1 = a + s by omega]
      exact nSteps_bind_eq ht₁ ht₂
    · obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
      have ht₂ := adv_wrap n (a + s) r'' s
      obtain ⟨s', hs', t₃, ht₃⟩ | ⟨t₃, ht₃⟩ :=
        ih r'' (by omega) (s + 1) (a + s) (by omega)
      · refine Or.inl ⟨s', by omega, t₁ + 4 + t₃, ?_⟩
        rw [show a + r + 1 = a + s + r'' + 1 by omega]
        exact nSteps_bind_eq (nSteps_bind_eq ht₁ ht₂) ht₃
      · refine Or.inr ⟨t₁ + 4 + t₃, ?_⟩
        rw [show a + r = a + s + r'' by omega]
        exact nSteps_bind_eq (nSteps_bind_eq ht₁ ht₂) ht₃

/-- The test of `B` with `M + 1` cells: the first cell is consumed; if `M` is triangular the
machine reaches the success configuration, otherwise the next round with `M` cells. -/
theorem test_run (n M : ℕ) :
    (∃ j, M = tri j ∧ ∃ t, nSteps brocard26 t (testCfg n (M + 1)) =
      some (succCfg n M (j + 1))) ∨
    ((¬ ∃ j, M = tri j) ∧ ∃ t, nSteps brocard26 t (testCfg n (M + 1)) =
      some (roundCfg n (M - 1))) := by
  obtain ⟨t₀, ht₀⟩ := test_start n M
  cases M with
  | zero =>
    exact Or.inl ⟨0, rfl, t₀ + 4, nSteps_bind_eq ht₀ (adv_success n 0 0)⟩
  | succ r =>
    have ht₁ := adv_wrap n 0 r 0
    obtain ⟨j, hj, t, ht⟩ | ⟨hj, t, ht⟩ := chunk_loop n r 1 0 le_rfl rfl
    · simp only [Nat.zero_add] at hj ht
      exact Or.inl ⟨j, hj, t₀ + 4 + t, nSteps_bind_eq (nSteps_bind_eq ht₀ ht₁) ht⟩
    · simp only [Nat.zero_add] at hj ht
      rw [Nat.add_sub_cancel]
      exact Or.inr ⟨hj, t₀ + 4 + t, nSteps_bind_eq (nSteps_bind_eq ht₀ ht₁) ht⟩

/-! ## Gate (States `21`–`25`) -/

/-- `M0`–`M3` count the ones of `B` modulo `4` walking left: four ones return to `M0`. -/
theorem gate_four (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps brocard26 4 ⟨21, mkL (ones (k + 4) L) R⟩ = some ⟨21, mkL (ones k L) (ones 4 R)⟩ := by
  change nSteps brocard26 4 ⟨21, mkL (((((ones k L).cons 1).cons 1).cons 1).cons 1) R⟩ =
    some ⟨21, mkL (ones k L) ((((R.cons 1).cons 1).cons 1).cons 1)⟩
  tm_run

/-- `4 j` ones of `B` bring `M0` back to `M0`. -/
theorem gate_mult (j : ℕ) : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    nSteps brocard26 (4 * j) ⟨21, mkL (ones (4 * j + k) L) R⟩ =
      some ⟨21, mkL (ones k L) (ones (4 * j) R)⟩ := by
  induction j with
  | zero => intro k L R; simp only [Nat.mul_zero, Nat.zero_add, ones_zero]; rfl
  | succ j ih =>
    intro k L R
    have h₁ : nSteps brocard26 4 ⟨21, mkL (ones (4 * (j + 1) + k) L) R⟩ =
        some ⟨21, mkL (ones (4 * j + k) L) (ones 4 R)⟩ := by
      rw [show 4 * (j + 1) + k = 4 * j + k + 4 by omega]; exact gate_four _ L R
    have := nSteps_bind_eq h₁ (ih k L (ones 4 R))
    rwa [← ones_add, show 4 * j + 4 = 4 * (j + 1) by omega,
      show 4 + 4 * j = 4 * (j + 1) by omega] at this

/-- Residue `0`: `M0` reaches the separator and halts (`M0` reading `0` is undefined). -/
theorem gate_halt (n j : ℕ) (Y : ListBlank (Fin 2)) :
    ∃ cfg, nSteps brocard26 (4 * j) ⟨21, mkL (ones (4 * j) (NL n)) Y⟩ = some cfg ∧
      step brocard26 cfg = none := by
  refine ⟨⟨21, mkL (NL n) (ones (4 * j) Y)⟩, ?_, ?_⟩
  · have := gate_mult j 0 (NL n) Y
    rwa [Nat.add_zero, ones_zero] at this
  · rw [NL, ErdosTernary15.Tape.mkL_cons, sM0_0]

/-- Residue `2`: `M2` reads the separator and steps right into `Bs`. -/
theorem gate_two (n j : ℕ) (Y : ListBlank (Fin 2)) :
    nSteps brocard26 (4 * j + 3) ⟨21, mkL (ones (4 * j + 2) (NL n)) Y⟩ =
      some ⟨25, Tape.mk' (NL n) (ones (4 * j + 2) Y)⟩ := by
  have h₁ := gate_mult j 2 (NL n) Y
  have h₂ : nSteps brocard26 3 ⟨21, mkL (ones 2 (NL n)) (ones (4 * j) Y)⟩ =
      some ⟨25, Tape.mk' (NL n) (ones (4 * j + 2) Y)⟩ := by
    change nSteps brocard26 3 ⟨21, mkL ((((ones n B0).cons 0).cons 1).cons 1) (ones (4 * j) Y)⟩ =
      some ⟨25, Tape.mk' ((ones n B0).cons 0) (((ones (4 * j) Y).cons 1).cons 1)⟩
    tm_run
  exact nSteps_bind_eq h₁ h₂

/-- Residue `3`: `M3` reads the separator and steps right into `Bs`. -/
theorem gate_three (n j : ℕ) (Y : ListBlank (Fin 2)) :
    nSteps brocard26 (4 * j + 4) ⟨21, mkL (ones (4 * j + 3) (NL n)) Y⟩ =
      some ⟨25, Tape.mk' (NL n) (ones (4 * j + 3) Y)⟩ := by
  have h₁ := gate_mult j 3 (NL n) Y
  have h₂ : nSteps brocard26 4 ⟨21, mkL (ones 3 (NL n)) (ones (4 * j) Y)⟩ =
      some ⟨25, Tape.mk' (NL n) (ones (4 * j + 3) Y)⟩ := by
    change nSteps brocard26 4
      ⟨21, mkL (((((ones n B0).cons 0).cons 1).cons 1).cons 1) (ones (4 * j) Y)⟩ =
      some ⟨25, Tape.mk' ((ones n B0).cons 0) ((((ones (4 * j) Y).cons 1).cons 1).cons 1)⟩
    tm_run
  exact nSteps_bind_eq h₁ h₂

/-- After `M2` or `M3` redirects to `Bs`, `Bs` fills `B`'s hole, `TLs` rewinds to `TLx`, and
`TLx`/`TR0` re-enter the chunk loop at `advCfg n 0 (a + 1) S 0`. -/
theorem gate_to_adv (n a S : ℕ) :
    ∃ s, nSteps brocard26 s
      ⟨25, Tape.mk' (NL n) (ones (a + 1) (((ones S B0).cons 0).cons 0))⟩ =
      some (advCfg n 0 (a + 1) S 0) := by
  set R := ((ones S B0).cons 0).cons 0 with hR
  have h₁ := sweepR sBs_1 (a + 1) (NL n) R
  have h₂ : step brocard26 ⟨25, Tape.mk' (ones (a + 1) (NL n)) R⟩ =
      some ⟨10, mkL (ones (a + 1) (NL n)) (((ones S B0).cons 0).cons 1)⟩ := by
    rw [hR, ErdosTernary15.Tape.mk'_cons, sBs_0]
  have h₃ := sweepL sTLs_1 (a + 1) (NL n) (((ones S B0).cons 0).cons 1)
  have h₄ : nSteps brocard26 2
      ⟨10, mkL (NL n) (ones (a + 1) (((ones S B0).cons 0).cons 1))⟩ =
      some (tCfg n 0 (a + 1) S 0) := by
    rw [← ones_succ' (a + 1) ((ones S B0).cons 0)]
    change nSteps brocard26 2
      ⟨10, mkL ((ones n B0).cons 0) ((ones (a + 1) ((ones S B0).cons 0)).cons 1)⟩ =
      some ⟨11, Tape.mk' (((ones n B0).cons 0).cons 0)
        (ones (a + 1) ((ones S ((ones 0 B0).cons 0)).cons 0))⟩
    rw [ones_zero_B0, B0_cons_zero]
    tm_run
  have h₅ := t_to_adv n 0 (a + 1) S 0
  exact ⟨_, nSteps_bind_eq h₁ (nSteps_cons h₂ (nSteps_bind_eq h₃ (nSteps_bind_eq h₄ h₅)))⟩

/-- One suppressed-gate bounce: from `succCfg n (a + 1) S` with `(a + 1) % 4 ∈ {2, 3}` back into
`advCfg n 0 (a + 1) S 0`. -/
theorem gate_bounce (n a S : ℕ) (h : (a + 1) % 4 = 2 ∨ (a + 1) % 4 = 3) :
    ∃ s, nSteps brocard26 s (succCfg n (a + 1) S) = some (advCfg n 0 (a + 1) S 0) := by
  obtain ⟨s₃, hs₃⟩ := gate_to_adv n a S
  rcases h with h | h
  · have h₂ := gate_two n ((a + 1) / 4) (((ones S B0).cons 0).cons 0)
    rw [show 4 * ((a + 1) / 4) + 2 = a + 1 by omega] at h₂
    exact ⟨_, nSteps_bind_eq h₂ hs₃⟩
  · have h₂ := gate_three n ((a + 1) / 4) (((ones S B0).cons 0).cons 0)
    rw [show 4 * ((a + 1) / 4) + 3 = a + 1 by omega] at h₂
    exact ⟨_, nSteps_bind_eq h₂ hs₃⟩

/-- Re-testing `B` of size `a + 1` with `(a + 1) % 4 ∈ {2, 3}` from any chunk size `S ≥ 1`
always terminates in `roundCfg n a`, because every re-success strictly increases `S`. -/
theorem retest_loop (n a : ℕ) (h : (a + 1) % 4 = 2 ∨ (a + 1) % 4 = 3) :
    ∀ k S, 1 ≤ S → a + 2 - S ≤ k →
      ∃ t, nSteps brocard26 t (advCfg n 0 (a + 1) S 0) = some (roundCfg n a) := by
  intro k
  induction k with
  | zero =>
    intro S hS hk
    obtain ⟨p', hp'⟩ : ∃ p', S = a + 1 + (p' + 1) := ⟨S - a - 2, by omega⟩
    obtain ⟨t₁, ht₁⟩ := adv_many n (a + 1) 0 0 (p' + 1) 0
    rw [Nat.zero_add, ← hp'] at ht₁
    obtain ⟨t₂, ht₂⟩ := adv_fail n a p' (a + 1)
    exact ⟨t₁ + t₂, nSteps_bind_eq ht₁ ht₂⟩
  | succ k ih =>
    intro S hS hk
    obtain ⟨S', hS', t₁, ht₁⟩ | ⟨t₁, ht₁⟩ := chunk_loop_from n a S 0 hS
    · rw [Nat.zero_add] at ht₁
      obtain ⟨t₂, ht₂⟩ := gate_bounce n a S' h
      obtain ⟨t₃, ht₃⟩ := ih S' (by omega) (by omega)
      exact ⟨t₁ + t₂ + t₃, nSteps_bind_eq (nSteps_bind_eq ht₁ ht₂) ht₃⟩
    · rw [Nat.zero_add] at ht₁
      exact ⟨t₁, ht₁⟩

/-- A success whose `B` has `a + 1 ≡ 2` or `3 (mod 4)` ones is suppressed: the next round
starts. -/
theorem gate_suppressed (n a S : ℕ) (hS : 1 ≤ S) (h : (a + 1) % 4 = 2 ∨ (a + 1) % 4 = 3) :
    ∃ s, nSteps brocard26 s (succCfg n (a + 1) S) = some (roundCfg n a) := by
  obtain ⟨s₁, hs₁⟩ := gate_bounce n a S h
  obtain ⟨s₂, hs₂⟩ := retest_loop n a h (a + 2 - S) S hS le_rfl
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

/-- A success whose `B` has `a + 1 ≡ 0 (mod 4)` ones halts. -/
theorem gate_live (n a S : ℕ) (h : (a + 1) % 4 = 0) :
    ∃ s cfg, nSteps brocard26 s (succCfg n (a + 1) S) = some cfg ∧
      step brocard26 cfg = none := by
  obtain ⟨cfg, h₁, hnone⟩ := gate_halt n ((a + 1) / 4) (((ones S B0).cons 0).cons 0)
  rw [show 4 * ((a + 1) / 4) = a + 1 by omega] at h₁
  exact ⟨_, cfg, h₁, hnone⟩

/-! ## Start (State `0` Reading `0`, `70` Steps to `testCfg 4 4`) -/

theorem init_eq : (init : Cfg 26 2) = ⟨0, Tape.mk' B0 B0⟩ := rfl

/-- Start, steps `1`–`14`: `TLx(0)` writes `1` into `LN1`, building `11 0 11` via `M1(0) = 1L3`
and `M2(0) → Bs` → `TLs`. -/
theorem start₁ : nSteps brocard26 14
    ⟨0, Tape.mk' B0 B0⟩ =
    some ⟨10, Tape.mk' (((B0.cons 1).cons 1).cons 0) ((B0.cons 1).cons 1)⟩ := by
  tm_run

/-- Start, steps `15`–`28`: `TLs` enters `testCfg 2 2` at step `16` and runs the chunk test on
`11 0 11`. -/
theorem start₂ : nSteps brocard26 14
    ⟨10, Tape.mk' (((B0.cons 1).cons 1).cons 0) ((B0.cons 1).cons 1)⟩ =
    some ⟨16, Tape.mk' (((B0.cons 1).cons 1).cons 0)
      (((((B0.cons 1).cons 0).cons 0).cons 1).cons 0)⟩ := by
  tm_run

/-- Start, steps `29`–`42`: the chunk test on `B = 1` succeeds (`1 ≡ 1 (mod 4)`), hitting
`M1(0) = 1L3` to jump back into `EN` and grow `N`. -/
theorem start₃ : nSteps brocard26 14
    ⟨16, Tape.mk' (((B0.cons 1).cons 1).cons 0)
      (((((B0.cons 1).cons 0).cons 0).cons 1).cons 0)⟩ =
    some ⟨2, Tape.mk' (((B0.cons 1).cons 0).cons 1)
      (((((B0.cons 1).cons 1).cons 0).cons 0).cons 1)⟩ := by
  tm_run

/-- Start, steps `43`–`56`: `LN1`/`EN`/`S1`/`EC`/`LN0` advance the hole in `N` twice, growing
`N` toward `4`. -/
theorem start₄ : nSteps brocard26 14
    ⟨2, Tape.mk' (((B0.cons 1).cons 0).cons 1)
      (((((B0.cons 1).cons 1).cons 0).cons 0).cons 1)⟩ =
    some ⟨2, Tape.mk' (((B0.cons 1).cons 1).cons 1)
      (((((B0.cons 1).cons 1).cons 0).cons 0).cons 0)⟩ := by
  tm_run

/-- Start, steps `57`–`70`: `LN1` writes the fourth cell of `N`, `EN` hits `0`, bounces through
`M1(0) → EN → M1(1) → M2(0) → Bs` merging `1111` on `B`, and `TLs` rewinds to `testCfg 4 4`. -/
theorem start₅ : nSteps brocard26 14
    ⟨2, Tape.mk' (((B0.cons 1).cons 1).cons 1)
      (((((B0.cons 1).cons 1).cons 0).cons 0).cons 0)⟩ =
    some (testCfg 4 4) := by
  change _ = some (⟨0,
    Tape.mk' (((((B0.cons 1).cons 1).cons 1).cons 1).cons 0)
      ((((B0.cons 1).cons 1).cons 1).cons 1)⟩ : Cfg 26 2)
  tm_run

/-- From the blank tape the machine reaches the test of round `4` in `70` steps: `N` has `4`
cells, `B` has `4 = 4! / 8 + 1` cells, and `TLx` is on the first cell of `B`. -/
theorem start : nSteps brocard26 70 init = some (testCfg 4 4) := by
  rw [init_eq]
  exact nSteps_bind_eq start₁ (nSteps_bind_eq start₂ (nSteps_bind_eq start₃
    (nSteps_bind_eq start₄ start₅)))

/-! ## Stages -/

/-- The configuration at the start of the round that multiplies by `n + 1`. -/
def stage (n : ℕ) : Cfg 26 2 := roundCfg n (V n - 1)

theorem stage_to_test {n : ℕ} (hn : 4 ≤ n) :
    ∃ s, 1 ≤ s ∧ nSteps brocard26 s (stage n) = some (testCfg (n + 1) (V (n + 1) + 1)) := by
  obtain ⟨s, hs1, hs⟩ := multiply n (V n - 1)
  have := V_pos hn
  rw [show V n - 1 + 1 = V n by omega, ← V_succ hn] at hs
  exact ⟨s, hs1, hs⟩

/-- A round whose test fails. -/
theorem stage_fail {n : ℕ} (hn : 4 ≤ n) (h : ¬ IsTri (V (n + 1))) :
    ∃ s, 1 ≤ s ∧ nSteps brocard26 s (stage n) = some (stage (n + 1)) := by
  obtain ⟨s₁, hs₁1, hs₁⟩ := stage_to_test hn
  rcases test_run (n + 1) (V (n + 1)) with ⟨j, hj, -⟩ | ⟨-, s₂, hs₂⟩
  · exact absurd ⟨j, hj⟩ h
  · exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-- A round whose test succeeds with `n + 1 = 5` (`V 5 = 15 ≡ 3`) or `n + 1 = 7`
(`V 7 = 630 ≡ 2 (mod 4)`): suppressed. -/
theorem stage_suppressed {n : ℕ} (hn : 4 ≤ n) (h : IsTri (V (n + 1)))
    (h57 : n + 1 = 5 ∨ n + 1 = 7) :
    ∃ s, 1 ≤ s ∧ nSteps brocard26 s (stage n) = some (stage (n + 1)) := by
  obtain ⟨s₁, hs₁1, hs₁⟩ := stage_to_test hn
  rcases test_run (n + 1) (V (n + 1)) with ⟨j, -, s₂, hs₂⟩ | ⟨h', -⟩
  · have hV := V_pos (show 4 ≤ n + 1 by omega)
    obtain ⟨a, ha⟩ : ∃ a, V (n + 1) = a + 1 := ⟨V (n + 1) - 1, by omega⟩
    have hres : (a + 1) % 4 = 2 ∨ (a + 1) % 4 = 3 := by
      rw [← ha]
      rcases h57 with h5 | h7
      · right; rw [h5]; decide
      · left; rw [h7]; decide
    rw [ha] at hs₁ hs₂
    obtain ⟨s₃, hs₃⟩ := gate_suppressed (n + 1) a (j + 1) (Nat.succ_pos j) hres
    refine ⟨s₁ + s₂ + s₃, by omega, ?_⟩
    change nSteps brocard26 (s₁ + s₂ + s₃) (stage n) = some (roundCfg (n + 1) (V (n + 1) - 1))
    rw [ha, Nat.add_sub_cancel]
    exact nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃
  · exact absurd h h'

/-- A round whose test succeeds with `n + 1 ≥ 8` halts. -/
theorem stage_halt {n : ℕ} (hn : 7 ≤ n) (h : IsTri (V (n + 1))) :
    ∃ s cfg, nSteps brocard26 s (stage n) = some cfg ∧ step brocard26 cfg = none := by
  obtain ⟨s₁, -, hs₁⟩ := stage_to_test (show 4 ≤ n by omega)
  rcases test_run (n + 1) (V (n + 1)) with ⟨j, -, s₂, hs₂⟩ | ⟨h', -⟩
  · have hV := V_pos (show 4 ≤ n + 1 by omega)
    obtain ⟨a, ha⟩ : ∃ a, V (n + 1) = a + 1 := ⟨V (n + 1) - 1, by omega⟩
    have hres : (a + 1) % 4 = 0 := by rw [← ha]; exact V_mod_four (by omega)
    rw [ha] at hs₁ hs₂
    obtain ⟨s₃, cfg, hs₃, hnone⟩ := gate_live (n + 1) a (j + 1) hres
    exact ⟨s₁ + s₂ + s₃, cfg, nSteps_bind_eq (nSteps_bind_eq hs₁ hs₂) hs₃, hnone⟩
  · exact absurd h h'

/-- The start reaches `stage 4`, the start of the round that multiplies by `5`: `70` steps lead
to the test of round `4` (`start`); the test finds `3 = tri 2` (`4! + 1 = 25` is a square), and
the gate suppresses the success (`3 ≡ 3 (mod 4)`). -/
theorem start_stage : ∃ s, 4 ≤ s ∧ nSteps brocard26 s init = some (stage 4) := by
  rcases test_run 4 3 with ⟨j, -, s₂, hs₂⟩ | ⟨h, -⟩
  · obtain ⟨s₃, hs₃⟩ := gate_suppressed 4 2 (j + 1) (Nat.succ_pos j) (Or.inr rfl)
    refine ⟨70 + s₂ + s₃, by omega, ?_⟩
    have hV : V 4 - 1 = 2 := by decide
    rw [stage, hV]
    exact nSteps_bind_eq (nSteps_bind_eq start hs₂) hs₃
  · exact absurd ⟨2, by decide⟩ h

/-- Without a counterexample up to `n`, the machine reaches the start of round `n` in at least
`n` steps. -/
theorem reach (n : ℕ) (hn : 4 ≤ n) (hc : Clear n) :
    ∃ s, n ≤ s ∧ nSteps brocard26 s init = some (stage n) := by
  induction n, hn using Nat.le_induction with
  | base => exact start_stage
  | succ n hn ih =>
    obtain ⟨s₁, hs₁n, hs₁⟩ := ih fun m h8 hm => hc m h8 (by omega)
    have step : ∃ s, 1 ≤ s ∧ nSteps brocard26 s (stage n) = some (stage (n + 1)) := by
      rcases Nat.lt_or_ge (n + 1) 8 with h | h
      · obtain rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 := by omega
        · exact stage_suppressed (by omega) isTri_V5 (Or.inl rfl)
        · exact stage_fail (by omega) not_isTri_V6
        · exact stage_suppressed (by omega) isTri_V7 (Or.inr rfl)
      · exact stage_fail (by omega) (hc (n + 1) h le_rfl)
    obtain ⟨s₂, hs₂1, hs₂⟩ := step
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-- The first counterexample halts the machine. -/
theorem halt_of (m : ℕ) (hm : 8 ≤ m) (h : IsTri (V m)) (hc : Clear (m - 1)) :
    ∃ s cfg, nSteps brocard26 s init = some cfg ∧ step brocard26 cfg = none := by
  obtain ⟨s₁, -, hs₁⟩ := reach (m - 1) (by omega) hc
  obtain ⟨s₂, cfg, hs₂, hnone⟩ := stage_halt (n := m - 1) (by omega)
    (by rw [show m - 1 + 1 = m by omega]; exact h)
  exact ⟨s₁ + s₂, cfg, nSteps_bind_eq hs₁ hs₂, hnone⟩

/-! ## Halting Equivalence & Certified State Reduction -/

/-- The 26-state machine `brocard26` (`brocard_26`) halts on the blank tape if and only if
`n! / 8` is a triangular number for some `n ≥ 8` (constructive, zero `Classical.choice`). -/
theorem halts_brocard26_iff_exists_tri :
    ConjectureMachines.Halts brocard26 ↔ ∃ n, 8 ≤ n ∧ IsTri (V n) := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clear_or_witness (k + 8) with hc | ⟨m, hm8, -, hm⟩
    · obtain ⟨s, hks, hs⟩ := reach (k + 8) (by omega) hc
      rw [nSteps_eq_none_of_step_none s hk hnone (by omega)] at hs
      cases hs
    · exact ⟨m, hm8, hm⟩
  · rintro ⟨n, h8, hn⟩
    obtain ⟨m, hm8, hm, hc⟩ := first_witness n h8 hn
    obtain ⟨s, cfg, hs, hnone⟩ := halt_of m hm8 hm hc
    rw [Part.dom_iff_mem]
    exact ⟨cfg, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩

/-- The 26-state candidate machine halts on the blank tape if and only if the 27-state reference
machine `brocard_27` does (constructive, zero `Classical.choice`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_brocard26_iff_exists_tri.trans halts_brocard27_iff_exists_tri.symm

/-- The candidate has 1 fewer state than the 27-state reference (`26 < 27`, zero axioms). -/
theorem candidate_fewer_states : candidate.states < reference.states :=
  Nat.lt_succ_self 26

end ConjectureMachines.Brocard26
