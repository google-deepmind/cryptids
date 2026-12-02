/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/ProofSources/ZF192/Machine/Decoder/Window.lean` in James Chang's
MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.TuringMachine

/-!
# Parametric Contextual-Decoder Program Window (`ZfThirdParty.Window`)

Parametric generalization of James Chang's `ZF192` fixed program window (`treeWinL`,
`treeWinR`, `twStep`, `twRun`, `twRun1`, `twRunHalt`) and outer-tape soundness lemmas.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

/-! ## 1. Parametric Contextual-Decoder Program Window & Padding-Skipping Accelerators -/

/-- Left side of the program window of width `W` for complemented tree path `p` (nearest-to-root
first). -/
def treeWinL (W : ℕ) (p : List Bool) : List Bool :=
  ((p.drop 1).take W).map (!·) ++ List.replicate (W - (p.drop 1).length) true

/-- Right side of the program window (root cell + `homeGuard`). -/
def treeWinR (guard p : List Bool) : List Bool :=
  (!(p.headD false)) :: guard

theorem treeWinL_length (W : ℕ) (p : List Bool) : (treeWinL W p).length = W := by
  simp only [treeWinL, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

/-- Single step inside a finite program window `(wl, wr)` (returns `none` if the head leaves the
window). -/
def twStep {N : ℕ} (M : TM N) (q : Fin N) (wl wr : List Bool) :
    Option (Option (Fin N) × List Bool × List Bool) :=
  match wr with
  | [] => none
  | c :: rs =>
    let tr := M.trans q c
    match tr.dir with
    | .R => some (tr.next, tr.write :: wl, rs)
    | .L =>
      match wl with
      | [] => none
      | a :: ls => some (tr.next, ls, a :: tr.write :: rs)

/-- Run inside the program window until `stop q wl` holds (checked before each step). -/
def twRun {N : ℕ} (M : TM N) (stop : Fin N → List Bool → Bool) :
    ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool)
  | 0, _, _, _ => none
  | f + 1, q, wl, wr =>
    if stop q wl then some (q, wl, wr)
    else match twStep M q wl wr with
      | some (some q', wl', wr') => twRun M stop f q' wl' wr'
      | _ => none

/-- Force one step inside the program window, then run `twRun`. -/
def twRun1 {N : ℕ} (M : TM N) (stop : Fin N → List Bool → Bool) (f : ℕ)
    (q : Fin N) (wl wr : List Bool) : Option (Fin N × List Bool × List Bool) :=
  match twStep M q wl wr with
  | some (some q', wl', wr') => twRun M stop f q' wl' wr'
  | _ => none

/-- Decidable check that `M` halts inside the program window within `fuel` steps. -/
def twRunHalt {N : ℕ} (M : TM N) : ℕ → Fin N → List Bool → List Bool → Bool
  | 0, _, _, _ => false
  | f + 1, q, wl, wr =>
    match twStep M q wl wr with
    | some (none, _, _) => true
    | some (some q', wl', wr') => twRunHalt M f q' wl' wr'
    | none => false

/-- Soundness of a single `twStep` lifted to arbitrary outer tapes `(L, R)`. -/
theorem twStep_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    {q : Fin N} {wl c_rs : List Bool} {q' : Option (Fin N)} {wl' wr' : List Bool}
    (hstep : twStep M q wl c_rs = some (q', wl', wr')) :
    ∃ c rs, c_rs = c :: rs ∧
      match q', wr' with
      | none, _ =>
        (M.zstep ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩).IsHalted
      | some qn, c' :: rs' =>
        M.zstep ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩ =
          ⟨some qn, base + (wl'.length : ℤ) - (W : ℤ), ⟨wl' ++ L, c', rs' ++ R⟩⟩
      | some _, [] => True := by
  cases c_rs with
  | nil => simp [twStep] at hstep
  | cons c rs =>
    refine ⟨c, rs, rfl, ?_⟩
    unfold twStep at hstep
    dsimp only at hstep
    cases htr : M.trans q c with
    | mk w d nxt =>
      rw [htr] at hstep
      cases d with
      | R =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        cases nxt with
        | none =>
          simp [TM.zstep, htr, ZConfig.IsHalted]
        | some qn =>
          cases rs with
          | nil => trivial
          | cons c' rs' =>
            simp only [TM.zstep, htr, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
              List.cons_append, List.headD_cons, List.tail_cons, Dir.delta]
            exact ZConfig.ext rfl (by dsimp only; simp; omega) rfl
      | L =>
        cases wl with
        | nil => simp at hstep
        | cons a ls =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          cases nxt with
          | none =>
            simp [TM.zstep, htr, ZConfig.IsHalted]
          | some qn =>
            simp only [TM.zstep, htr, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
              List.cons_append, List.headD_cons, List.tail_cons, Dir.delta]
            exact ZConfig.ext rfl (by dsimp only; simp; omega) rfl

/-- Soundness of `twRun` lifted to arbitrary outer tapes `(L, R)`. -/
theorem twRun_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ∃ k : ℕ,
      M.zsteps k ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩ =
        ⟨some q', base + (wl'.length : ℤ) - (W : ℤ), ⟨wl' ++ L, c', rs' ++ R⟩⟩ := by
  induction f generalizing q wl c rs with
  | zero => simp [twRun] at hrun
  | succ f ih =>
    unfold twRun at hrun
    split at hrun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, hwr⟩
      injection hwr with hc hrs
      subst hc; subst hrs
      exact ⟨0, rfl⟩
    · cases hst : twStep M q wl (c :: rs) with
      | none => simp [hst] at hrun
      | some res =>
        rcases res with ⟨optQ, wl1, wr1⟩
        cases optQ with
        | none => simp [hst] at hrun
        | some q1 =>
          simp only [hst] at hrun
          cases wr1 with
          | nil =>
            -- Notice `twRun` could only stop immediately if `stop q1 wl1` held, which would give
            -- `wr' = []`,
            -- contradicting `wr' = c' :: rs'`!
            cases f with
            | zero => simp [twRun] at hrun
            | succ f' =>
              unfold twRun at hrun
              split at hrun
              · simp at hrun
              · simp [twStep] at hrun
          | cons c1 rs1 =>
            rcases twStep_sound M W base L R hst with ⟨_, _, hcr, hzs⟩
            injection hcr with h1 h2; subst h1; subst h2
            rcases ih hrun with ⟨k', hk'⟩
            exact ⟨1 + k', by rw [TM.zsteps_add, TM.zsteps_one, hzs, hk']⟩

/-- Soundness of `twRun1` (strictly positive step count `0 < k`!). -/
theorem twRun1_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩ =
        ⟨some q', base + (wl'.length : ℤ) - (W : ℤ), ⟨wl' ++ L, c', rs' ++ R⟩⟩ := by
  unfold twRun1 at hrun
  cases hst : twStep M q wl (c :: rs) with
  | none => simp [hst] at hrun
  | some res =>
    rcases res with ⟨optQ, wl1, wr1⟩
    cases optQ with
    | none => simp [hst] at hrun
    | some q1 =>
      simp only [hst] at hrun
      cases wr1 with
      | nil =>
        cases f with
        | zero => simp [twRun] at hrun
        | succ f' =>
          unfold twRun at hrun
          split at hrun
          · simp at hrun
          · simp [twStep] at hrun
      | cons c1 rs1 =>
        rcases twStep_sound M W base L R hst with ⟨_, _, hcr, hzs⟩
        injection hcr with h1 h2; subst h1; subst h2
        rcases twRun_sound M W base L R stop f hrun with ⟨k', hk'⟩
        exact ⟨1 + k', by omega, by rw [TM.zsteps_add, TM.zsteps_one, hzs, hk']⟩

/-- Soundness of `twRunHalt` lifted to arbitrary outer tapes `(L, R)`. -/
theorem twRunHalt_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    (f : ℕ) {q : Fin N} {wl : List Bool} {c : Bool} {rs : List Bool}
    (hh : twRunHalt M f q wl (c :: rs) = true) :
    ∃ k : ℕ,
      (M.zsteps k ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩).IsHalted := by
  induction f generalizing q wl c rs with
  | zero => simp [twRunHalt] at hh
  | succ f ih =>
    unfold twRunHalt at hh
    cases hst : twStep M q wl (c :: rs) with
    | none => simp [hst] at hh
    | some res =>
      rcases res with ⟨optQ, wl1, wr1⟩
      cases optQ with
      | none =>
        rcases twStep_sound M W base L R hst with ⟨_, _, hcr, hzs⟩
        injection hcr with h1 h2; subst h1; subst h2
        exact ⟨1, by rw [TM.zsteps_one]; exact hzs⟩
      | some q1 =>
        simp only [hst] at hh
        cases wr1 with
        | nil =>
          cases f with
          | zero => simp [twRunHalt] at hh
          | succ _ => simp [twRunHalt, twStep] at hh
        | cons c1 rs1 =>
          rcases twStep_sound M W base L R hst with ⟨_, _, hcr, hzs⟩
          injection hcr with h1 h2; subst h1; subst h2
          rcases ih hh with ⟨k', hk'⟩
          exact ⟨1 + k', by rw [TM.zsteps_add, TM.zsteps_one, hzs]; exact hk'⟩

end ZfcIndependentTm.VMCorrectness
