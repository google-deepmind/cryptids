/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/ProofSources/ZF192/Machine/RegisterProtocol.lean` in James Chang's
MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.MachineDef
public import ZfThirdParty.FrameLayout
public import ZfThirdParty.TreeData

/-!
# Parametric 7-State Leftward-Shifting Arithmetic Protocol (`ZfThirdParty.RegisterProtocol`)

Parametric generalization of James Chang's `ZF192` register protocol: `LeftShiftArithHW`
hardware state-table specification, decidable chain/core checkers (`checkChains`,
`checkCore`, `checkArithHW`), constructive `zsteps_*` arithmetic backend lemmas, and the
concrete `zf_173` hardware state map (`recordHW`).
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

/-! ## 1. Parametric 7-State Leftward-Shifting Arithmetic Backend Lemmas -/

section LeftShiftArithGadgets

variable {N : ℕ} (M : TM N)

/-- Leftward register-selector chain scan (`chain (pre.length + 1) → chain 0`):
starting at `chain (pre.length + 1)` on the second gate `false` (with `fileN pre []` followed by
`nextCur :: L` to its left), scans left across `0` and all `pre` registers to land in `chain 0`
on `nextCur`. -/
theorem zsteps_chainScan (chain : ℕ → Fin N) (maxJ : ℕ)
    (h0 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) false = Transition.go false .L (chain (j - 1)))
    (h1 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) true = Transition.go true .L (chain j))
    (pre : List ℕ) (hbound : pre.length + 1 ≤ maxJ)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some (chain (pre.length + 1)), head,
        ⟨fileN pre (nextCur :: L), false, R⟩⟩ =
      ⟨some (chain 0), head - 1 - (fileN pre []).length,
        ⟨L, nextCur, (fileN pre []).reverse ++ false :: R⟩⟩ := by
  induction pre generalizing L R nextCur head with
  | nil =>
    have htr := h0 1 (by omega) (by omega)
    refine ⟨1, by omega, ?_⟩
    simp only [List.length_nil, Nat.zero_add, fileN, List.reverse_nil, List.nil_append,
      TM.zsteps_one, TM.zstep, htr, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
      List.headD_cons, List.tail_cons, Dir.delta]
    exact ZConfig.ext rfl (by dsimp only; omega) rfl
  | cons v vs ih =>
    have hj_pos : 1 ≤ vs.length + 2 := by omega
    have hj_le : vs.length + 2 ≤ maxJ := by simpa using hbound
    have htr0 := h0 (vs.length + 2) hj_pos hj_le
    have htr1_prev := h1 (vs.length + 1) (by omega) (by omega)
    -- Step 1: cross the current `false` onto the first `true` of `v` in `chain (vs.length + 1)`
    have hstep1 :
        M.zstep ⟨some (chain (vs.length + 2)), head,
          ⟨List.replicate (v + 1) true ++ false :: fileN vs (nextCur :: L), false, R⟩⟩ =
        ⟨some (chain (vs.length + 1)), head - 1,
          Zipper.withLeftPrefix (false :: R) (List.replicate (v +
            1) true) false (fileN vs (nextCur :: L))⟩ := by
      simp only [List.replicate_succ, List.cons_append, TM.zstep, htr0,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta, Zipper.withLeftPrefix_cons]
      have hsub : vs.length + 2 - 1 = vs.length + 1 := by omega
      rw [hsub]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    -- Step 2: scan left across `v + 1` `true`s in `chain (vs.length + 1)` onto the separator
    -- `false`
    have hscan := TM.zsteps_scanLeft_replicate M (chain (vs.length + 1)) true true (v + 1)
      (false :: R) (fileN vs (nextCur :: L)) false (head - 1) htr1_prev
    -- Step 3: apply IH on `vs`
    rcases ih (by simp only [List.length_cons] at hbound; omega) L
        (List.replicate (v + 1) true ++ false :: R) nextCur
        (head - 1 - ((v + 1 : ℕ) : ℤ)) with ⟨k', _, hk'⟩
    refine ⟨1 + (v + 1) + k', by omega, ?_⟩
    simp only [List.length_cons, fileN_cons]
    have hlen : (List.replicate (v + 1) true ++ false :: fileN vs []).length =
        (v + 1) + 1 + (fileN vs []).length := by
      simp [List.length_replicate]; omega
    have hrev : (List.replicate (v + 1) true ++ false :: fileN vs []).reverse ++ false :: R =
        (fileN vs []).reverse ++ false :: (List.replicate (v + 1) true ++ false :: R) := by
      have hsplit : List.replicate (v + 1) true ++ false :: fileN vs [] =
          (List.replicate (v + 1) true ++ [false]) ++ fileN vs [] := by simp [List.append_assoc]
      rw [hsplit, List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.reverse_singleton]
      simp [List.append_assoc]
    rw [TM.zsteps_add, TM.zsteps_add, TM.zsteps_one, hstep1, hscan, hk']
    exact ZConfig.ext rfl (by dsimp only; rw [hlen]; omega) (Zipper.ext rfl rfl hrev.symm)

/-- **Universal 4-State Leftward-Shift Return Bubble (`retS`, `gateArith`, `copy1`, `delTest`)**:
shared by BOTH `INC` AND `DEC > 0`! Bubbles a single `false` hole rightward across any
`SafeRight xs` segment all the way to the `[false, false]` gate, shifting the entire `[false,
false]`
gate + `xs` 1 cell LEFT and exiting in `readSuccess` at `head + xs.length + 2` on `nextCur :: R`! -/
theorem zsteps_bubbleZeroRight (retS gateArith copy1 delTest readSuccess : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .R gateArith)
    (hretS1 : M.trans retS true = Transition.go true .L retS)
    (hgate0 : M.trans gateArith false = Transition.go true .R readSuccess)
    (hgate1 : M.trans gateArith true = Transition.go true .L copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .R delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .R retS)
    {xs : List Bool} (hsafe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some retS, head,
        Zipper.withRightPrefix (false :: L) xs false (false :: nextCur :: R)⟩ =
      ⟨some readSuccess, head + xs.length + 2,
        ⟨true :: false :: false :: (xs.reverse ++ L), nextCur, R⟩⟩ := by
  induction hsafe generalizing L head with
  | nil =>
    refine ⟨2, by omega, ?_⟩
    simp only [Zipper.withRightPrefix_nil, List.length_nil, List.reverse_nil, List.nil_append,
      TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretS0, hgate0,
      Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
      List.headD_cons, List.tail_cons, Dir.delta]
    exact ZConfig.ext rfl (by dsimp only; omega) rfl
  | @cons_true xs' h' ih =>
    -- 5-step cycle: `retS(1->L)` -> `retS(0->R,gateArith)` -> `gateArith(1->L,copy1)` ->
    -- `copy1(0->1,R,delTest)` -> `delTest(1->0,R,retS)`! Swaps `[0][1]` -> `[1][0]`!
    have h5 :
        M.zsteps 5 ⟨some retS, head,
          Zipper.withRightPrefix (false :: L) (true :: xs') false (false :: nextCur :: R)⟩ =
        ⟨some retS, head + 1,
          Zipper.withRightPrefix (false :: true :: L) xs' false (false :: nextCur :: R)⟩ := by
      cases xs' with
      | nil =>
        simp only [Zipper.withRightPrefix_cons, Zipper.withRightPrefix_nil,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretS1, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      | cons y ys =>
        simp only [Zipper.withRightPrefix_cons,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretS1, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
    rcases ih (true :: L) (head + 1) with ⟨k', _, hk'⟩
    refine ⟨5 + k', by omega, ?_⟩
    rw [TM.zsteps_add, h5, hk']
    exact ZConfig.ext rfl (by dsimp only; simp; omega)
      (Zipper.ext (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)
  | @cons_false_true xs' h' ih =>
    -- 4-step cycle: `retS(0->R,gateArith)` -> `gateArith(1->L,copy1)` ->
    -- `copy1(0->1,R,delTest)` -> `delTest(1->0,R,retS)`! Moves `[0_hole][0][1]` ->
    -- `[0][1][0_hole]`!
    have h4 :
        M.zsteps 4 ⟨some retS, head,
          Zipper.withRightPrefix (false :: L) (false :: true :: xs') false
            (false :: nextCur :: R)⟩ =
        ⟨some retS, head + 2,
          Zipper.withRightPrefix (false :: true :: false :: L) xs' false (false :: nextCur :: R)⟩ :=
            by
      cases xs' with
      | nil =>
        simp only [Zipper.withRightPrefix_cons, Zipper.withRightPrefix_nil,
          List.cons_append, List.nil_append,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      | cons y ys =>
        simp only [Zipper.withRightPrefix_cons, List.cons_append,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
    rcases ih (true :: false :: L) (head + 2) with ⟨k', _, hk'⟩
    refine ⟨4 + k', by omega, ?_⟩
    rw [TM.zsteps_add, h4, hk']
    exact ZConfig.ext rfl (by dsimp only; simp; omega)
      (Zipper.ext (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)

/-- **Leftward Copy-Shift + Return Bubble (`copy0`, `copy1`, `delTest`, `retS`, `gateArith`)**:
used by `INC`! Starting in `copy1` on `fileN post []` (with `true :: xs ++ [false, false] ++ nextCur
:: R`
on the right, `SafeRight xs`), shifts `post` 1 cell left into the blank exterior and bubbles back
to `readSuccess` at `head + xs.length + 4` with `fileN` updated! -/
theorem zsteps_copyShiftAndReturn (copy0 copy1 delTest retS gateArith readSuccess : Fin N)
    (hcopy0_0 : M.trans copy0 false = Transition.go true .L copy1)
    (hcopy0_1 : M.trans copy0 true = Transition.go true .L copy0)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .R delTest)
    (hcopy1_1 : M.trans copy1 true = Transition.go false .L copy0)
    (hdelT1 : M.trans delTest true = Transition.go false .R retS)
    (hretS0 : M.trans retS false = Transition.go false .R gateArith)
    (hretS1 : M.trans retS true = Transition.go true .L retS)
    (hgate0 : M.trans gateArith false = Transition.go true .R readSuccess)
    (hgate1 : M.trans gateArith true = Transition.go true .L copy1)
    (post : List ℕ) {xs : List Bool} (hsafe : SafeRight xs)
    (R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      (M.zsteps k ⟨some copy1, head,
        ⟨(fileN post []).tail, (fileN post []).headD false,
          true :: (xs ++ false :: false :: nextCur :: R)⟩⟩).toConfig =
      (⟨some readSuccess, head + xs.length + 4,
        ⟨true :: false :: false :: (xs.reverse ++ [true, false] ++ fileN post []), nextCur,
          R⟩⟩ : ZConfig N).toConfig := by
  induction post generalizing xs head with
  | nil =>
    -- 2 steps (`copy1(0->1,R,delTest)` -> `delTest(1->0,R,retS)`) + `zsteps_bubbleZeroRight` + 1
    -- left blank!
    have h2 :
        M.zsteps 2 ⟨some copy1, head,
          ⟨[], false, true :: (xs ++ false :: false :: nextCur :: R)⟩⟩ =
        ⟨some retS, head + 2,
          Zipper.withRightPrefix [false, true] xs false (false :: nextCur :: R)⟩ := by
      cases xs with
      | nil =>
        simp only [Zipper.withRightPrefix_nil, List.nil_append,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hcopy1_0, hdelT1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      | cons y ys =>
        simp only [Zipper.withRightPrefix_cons, List.cons_append,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hcopy1_0, hdelT1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
    rcases zsteps_bubbleZeroRight M retS gateArith copy1 delTest readSuccess
        hretS0 hretS1 hgate0 hgate1 hcopy1_0 hdelT1 hsafe [true] R nextCur (head + 2) with
      ⟨kB, _, hB⟩
    refine ⟨2 + kB, by omega, ?_⟩
    simp only [fileN, List.tail_nil, List.headD_nil, List.append_nil]
    rw [TM.zsteps_add, h2, hB]
    have hhd : head + 2 + (xs.length : ℤ) + 2 = head + (xs.length : ℤ) + 4 := by omega
    simp only [ZConfig.toConfig]
    refine Config.ext rfl hhd ?_
    rw [hhd]
    have hleft : true :: false :: false :: (xs.reverse ++ [true, false]) =
        (true :: false :: false :: (xs.reverse ++ [true])) ++ List.replicate 1 false := by
      simp [List.append_assoc]
    rw [hleft]
    simpa using (Zipper.toTape_append_replicate_false
      (true :: false :: false :: (xs.reverse ++ [true])) R nextCur 1 0 (head + xs.length + 4)).symm
  | cons p post' ih =>
    -- Step 1 (`copy1(1->0,L,copy0)`), Step 2 (`copy0` scans left `p` `true`s), Step 3
    -- (`copy0(0->1,L,copy1)`)
    have h1 :
        M.zstep ⟨some copy1, head,
          ⟨List.replicate p true ++ false :: fileN post' [], true,
            true :: (xs ++ false :: false :: nextCur :: R)⟩⟩ =
        ⟨some copy0, head - 1,
          Zipper.withLeftPrefix (false :: true :: (xs ++ false :: false :: nextCur :: R))
            (List.replicate p true) false (fileN post' [])⟩ := by
      cases hp : List.replicate p true with
      | nil =>
        simp only [List.nil_append, TM.zstep, hcopy1_1, Zipper.step, Zipper.write, Zipper.move,
          Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta, Zipper.withLeftPrefix_nil]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      | cons a as =>
        have ha : a = true := by
          have : a ∈ List.replicate p true := by rw [hp]; simp
          exact List.eq_of_mem_replicate this
        subst ha
        simp only [List.cons_append, TM.zstep, hcopy1_1, Zipper.step, Zipper.write, Zipper.move,
          Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta, Zipper.withLeftPrefix_cons]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hscan := TM.zsteps_scanLeft_replicate M copy0 true true p
      (false :: true :: (xs ++ false :: false :: nextCur :: R)) (fileN post' []) false (head -
        1) hcopy0_1
    have h3 :
        M.zstep ⟨some copy0, head - 1 - p,
          ⟨fileN post' [], false,
            List.replicate p true ++ false :: true :: (xs ++ false :: false :: nextCur :: R)⟩⟩ =
        ⟨some copy1, head - 1 - p - 1,
          ⟨(fileN post' []).tail, (fileN post' []).headD false,
            true :: ((List.replicate p true ++ false :: true :: xs) ++
              false :: false :: nextCur :: R)⟩⟩ := by
      simp only [TM.zstep, hcopy0_0, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        Dir.delta, List.append_assoc, List.cons_append]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hsafe' : SafeRight (List.replicate p true ++ false :: true :: xs) :=
      .prepend_replicate_true p (.cons_false_true hsafe)
    rcases ih hsafe' (head - 1 - p - 1) with ⟨k', _, hk'⟩
    refine ⟨1 + p + 1 + k', by omega, ?_⟩
    have hfile_cons : (fileN (p :: post') []).tail = List.replicate p true ++
      false :: fileN post' [] ∧
        (fileN (p :: post') []).headD false = true := by
      simp [fileN, List.replicate_succ]
    rw [hfile_cons.1, hfile_cons.2, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add,
      TM.zsteps_one, TM.zsteps_one, h1, hscan, h3, hk']
    have hhd : head - 1 - (p : ℤ) - 1 + ((List.replicate p true ++
      false :: true :: xs).length : ℤ) + 4 =
        head + (xs.length : ℤ) + 4 := by
      simp [List.length_replicate]; omega
    have hL :
        (List.replicate p true ++ false :: true :: xs).reverse ++ [true, false] ++ fileN post' [] =
          xs.reverse ++ [true, false] ++ fileN (p :: post') [] := by
      rw [fileN_cons, List.replicate_succ']
      simp
    congr 1
    exact ZConfig.ext rfl hhd (Zipper.ext (by rw [hL]) rfl rfl)

/-- **Zero-Branch Rightward Return (`retZ`, `delBegin`, `delTest`)**:
used by `DEC = 0`! Starting in `retZ` on `xs ++ [false, false] ++ nextCur :: R` (`SafeRight xs`)
with any `L`, returns right across `xs` (leaving every cell untouched!) to enter `readZero` at
`head + xs.length + 2` on `nextCur :: R`! -/
theorem zsteps_decZeroReturn (retZ delBegin delTest readZero : Fin N)
    (hretZ0 : M.trans retZ false = Transition.go false .R delBegin)
    (hretZ1 : M.trans retZ true = Transition.go true .R retZ)
    (hdelB0 : M.trans delBegin false = Transition.go false .R readZero)
    (hdelB1 : M.trans delBegin true = Transition.go true .L delTest)
    (hdelT0 : M.trans delTest false = Transition.go false .R retZ)
    {xs : List Bool} (hsafe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some retZ, head,
        Zipper.withRightPrefix L xs false (false :: nextCur :: R)⟩ =
      ⟨some readZero, head + xs.length + 2,
        ⟨false :: false :: (xs.reverse ++ L), nextCur, R⟩⟩ := by
  induction hsafe generalizing L head with
  | nil =>
    refine ⟨2, by omega, ?_⟩
    simp only [Zipper.withRightPrefix_nil, List.length_nil, List.reverse_nil, List.nil_append,
      TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretZ0, hdelB0,
      Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
      List.headD_cons, List.tail_cons, Dir.delta]
    exact ZConfig.ext rfl (by dsimp only; omega) rfl
  | @cons_true xs' h' ih =>
    have h1 :
        M.zstep ⟨some retZ, head,
          Zipper.withRightPrefix L (true :: xs') false (false :: nextCur :: R)⟩ =
        ⟨some retZ, head + 1,
          Zipper.withRightPrefix (true :: L) xs' false (false :: nextCur :: R)⟩ := by
      cases xs' with
      | nil =>
        simp only [Zipper.withRightPrefix_cons, Zipper.withRightPrefix_nil, List.nil_append,
          TM.zstep, hretZ1, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
      | cons y ys =>
        simp only [Zipper.withRightPrefix_cons, List.cons_append,
          TM.zstep, hretZ1, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
    rcases ih (true :: L) (head + 1) with ⟨k', _, hk'⟩
    refine ⟨1 + k', by omega, ?_⟩
    rw [TM.zsteps_add, TM.zsteps_one, h1, hk']
    exact ZConfig.ext rfl (by dsimp only; simp; omega)
      (Zipper.ext (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)
  | @cons_false_true xs' h' ih =>
    have h4 :
        M.zsteps 4 ⟨some retZ, head,
          Zipper.withRightPrefix L (false :: true :: xs') false (false :: nextCur :: R)⟩ =
        ⟨some retZ, head + 2,
          Zipper.withRightPrefix (true :: false :: L) xs' false (false :: nextCur :: R)⟩ := by
      cases xs' with
      | nil =>
        simp only [Zipper.withRightPrefix_cons, Zipper.withRightPrefix_nil,
          List.cons_append, List.nil_append,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretZ0, hdelB1, hdelT0, hretZ1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      | cons y ys =>
        simp only [Zipper.withRightPrefix_cons, List.cons_append,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hretZ0, hdelB1, hdelT0, hretZ1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
    rcases ih (true :: false :: L) (head + 2) with ⟨k', _, hk'⟩
    refine ⟨4 + k', by omega, ?_⟩
    rw [TM.zsteps_add, h4, hk']
    exact ZConfig.ext rfl (by dsimp only; simp; omega)
      (Zipper.ext (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)

end LeftShiftArithGadgets

/-! ## 2. Complete `LeftShiftArithHW` Specification & Constructive Simulation Theorem -/

/-- Parametric hardware state table for the 7-state leftward-shifting arithmetic core and
contextual binary-tree DAG window decoder (`ZF192`-lineage, generalized to any `N`, `R`,
`winWidth`, `homeGuard`, and any closed-partition / SAT state-merged quotient). -/
structure LeftShiftArithHW (N R : ℕ) : Type where
  root : Fin N
  copy0 : Fin N
  copy1 : Fin N
  delBegin : Fin N
  delTest : Fin N
  retS : Fin N
  retZ : Fin N
  gateArith : Fin N
  readSuccess : Fin N
  readZero : Fin N
  chainI : ℕ → Fin N
  chainD : ℕ → Fin N
  winWidth : ℕ
  homeGuard : List Bool

namespace LeftShiftArithHW

/-- Decidable check for the `chainI` / `chainD` selector chains (`j = 1 .. R + 1`). -/
def checkChains {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) : Bool :=
  decide (hw.chainI 0 = hw.copy0) &&
  decide (hw.chainD 0 = hw.delBegin) &&
  ((List.range (R + 1)).all fun i =>
    let j := i + 1
    (M.trans (hw.chainI j) false == Transition.go false .L (hw.chainI (j - 1))) &&
    (M.trans (hw.chainI j) true == Transition.go true .L (hw.chainI j)) &&
    (M.trans (hw.chainD j) false == Transition.go false .L (hw.chainD (j - 1))) &&
    (M.trans (hw.chainD j) true == Transition.go true .L (hw.chainD j)))

/-- Decidable check for the 7-state arithmetic core + 2 return padding scanners. -/
def checkCore {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) : Bool :=
  (M.trans hw.copy0 false == Transition.go true .L hw.copy1) &&
  (M.trans hw.copy0 true == Transition.go true .L hw.copy0) &&
  (M.trans hw.copy1 false == Transition.go true .R hw.delTest) &&
  (M.trans hw.copy1 true == Transition.go false .L hw.copy0) &&
  (M.trans hw.delBegin false == Transition.go false .R hw.readZero) &&
  (M.trans hw.delBegin true == Transition.go true .L hw.delTest) &&
  (M.trans hw.delTest false == Transition.go false .R hw.retZ) &&
  (M.trans hw.delTest true == Transition.go false .R hw.retS) &&
  (M.trans hw.gateArith false == Transition.go true .R hw.readSuccess) &&
  (M.trans hw.gateArith true == Transition.go true .L hw.copy1) &&
  (M.trans hw.retS false == Transition.go false .R hw.gateArith) &&
  (M.trans hw.retS true == Transition.go true .L hw.retS) &&
  (M.trans hw.retZ false == Transition.go false .R hw.delBegin) &&
  (M.trans hw.retZ true == Transition.go true .R hw.retZ) &&
  (M.trans hw.readSuccess true == Transition.go true .R hw.readSuccess) &&
  (M.trans hw.readZero true == Transition.go true .R hw.readZero)

/-- Complete decidable backend check (never checks `DONT_CARE`s, never assumes state distinctness!).
-/
def checkArithHW {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) : Bool :=
  hw.checkChains M && hw.checkCore M

end LeftShiftArithHW

def recordHW : LeftShiftArithHW recordNumStates recordNumRegs where
  root := ⟨106, by decide⟩
  copy0 := ⟨44, by decide⟩
  copy1 := ⟨1, by decide⟩
  delBegin := ⟨2, by decide⟩
  delTest := ⟨3, by decide⟩
  retS := ⟨5, by decide⟩
  retZ := ⟨6, by decide⟩
  gateArith := ⟨4, by decide⟩
  readSuccess := ⟨27, by decide⟩
  readZero := ⟨28, by decide⟩
  chainI := fun j => match j with
    | 0 => ⟨44, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨9, by decide⟩
    | 4 => ⟨10, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨12, by decide⟩
    | 7 => ⟨13, by decide⟩
    | 8 => ⟨14, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨16, by decide⟩
    | _ => ⟨44, by decide⟩
  chainD := fun j => match j with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨17, by decide⟩
    | 2 => ⟨18, by decide⟩
    | 3 => ⟨19, by decide⟩
    | 4 => ⟨20, by decide⟩
    | 5 => ⟨21, by decide⟩
    | 6 => ⟨22, by decide⟩
    | 7 => ⟨23, by decide⟩
    | 8 => ⟨24, by decide⟩
    | 9 => ⟨25, by decide⟩
    | 10 => ⟨26, by decide⟩
    | _ => ⟨2, by decide⟩
  winWidth := 39
  homeGuard := [false, true, true, true, true, true, true, false]

end ZfcIndependentTm.VMCorrectness
