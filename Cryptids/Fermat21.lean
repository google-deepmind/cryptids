/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Cryptids.ErdosTernary14
public import Cryptids.ErdosTernary15
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Correctness of `fermat_21`

Constructive (`propext` and `Quot.sound` only) proof that the 21-state, 2-symbol Turing machine
`ConjectureMachines.Machines.fermat21` (`artifacts/fermat_21/machine.txt`) halts on the blank tape
if and only if there exists an even `n > 65536` such that no odd divisor `d` with `3 ≤ d < n`
divides `n` or `n + 1`:
```lean
theorem halts_fermat21_iff :
    ConjectureMachines.Halts fermat21 ↔
      ∃ n : ℕ, 65536 < n ∧ FermatCandidate n
```
-/

@[expose] public section

namespace ConjectureMachines.Fermat21

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none Tape.mkL Tape.mkL_cons)
open ErdosTernary14 (ones ones_succ' ones_add)

/-- 21-state Fermat prime machine (`fermat_21`, 375612+Gemini). -/
abbrev fermat21 : Machine 21 2 := ConjectureMachines.Machines.fermat21

abbrev M : Machine 21 2 := fermat21

/-! ## Tape and step helpers -/

private def zeros : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, X => X
  | k + 1, X => (zeros k X).cons 0

private theorem zeros_zero (X : ListBlank (Fin 2)) : zeros 0 X = X := rfl
private theorem zeros_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = (zeros k X).cons 0 := rfl

private theorem zeros_add (a b : ℕ) (X : ListBlank (Fin 2)) :
    zeros (a + b) X = zeros a (zeros b X) := by
  induction a with
  | zero => simp [zeros]
  | succ k ih => rw [Nat.succ_add, zeros_succ, zeros_succ, ih]

private theorem zeros_succ' (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = zeros k (X.cons 0) := by
  rw [zeros_add]; rfl

private theorem ones_zero (X : ListBlank (Fin 2)) : ones 0 X = X := rfl
private theorem ones_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    ones (k + 1) X = (ones k X).cons 1 := rfl

private theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

private theorem mk'_B0 (L : ListBlank (Fin 2)) :
    Tape.mk' L B0 = ⟨0, L, B0⟩ := by
  rw [← B0_cons_zero, mk'_cons, B0_cons_zero]

private theorem mkL_B0 (R : ListBlank (Fin 2)) :
    Tape.mkL B0 R = ⟨0, B0, R⟩ := by
  rw [← B0_cons_zero, Tape.mkL_cons, B0_cons_zero]

private theorem step_R {q q' : Fin 21} {a w : Fin 2} {L R : ListBlank (Fin 2)}
    (ht : M.transition q a = some (w, Dir.right, q')) :
    step M ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons w) R⟩ := by
  rw [mk'_cons]
  simp only [step, ht, Option.map_some]
  rfl

private theorem step_R_B0 {q q' : Fin 21} {w : Fin 2} {L : ListBlank (Fin 2)}
    (ht : M.transition q 0 = some (w, Dir.right, q')) :
    step M ⟨q, Tape.mk' L B0⟩ = some ⟨q', Tape.mk' (L.cons w) B0⟩ := by
  have h := step_R (L := L) (R := B0) ht
  rwa [B0_cons_zero] at h

private theorem step_L_mkL {q q' : Fin 21} {a w : Fin 2} {L R : ListBlank (Fin 2)}
    (ht : M.transition q a = some (w, Dir.left, q')) :
    step M ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons w)⟩ := by
  rw [mk'_cons]
  simp only [step, ht, Option.map_some]
  rfl

private theorem step_L {q q' : Fin 21} {a w b : Fin 2} {L R : ListBlank (Fin 2)}
    (ht : M.transition q a = some (w, Dir.left, q')) :
    step M ⟨q, Tape.mk' (L.cons b) (R.cons a)⟩ = some ⟨q', Tape.mk' L ((R.cons w).cons b)⟩ := by
  rw [step_L_mkL ht, Tape.mkL_cons, mk'_cons]

private theorem step_L_B0 {q q' : Fin 21} {a w : Fin 2} {R : ListBlank (Fin 2)}
    (ht : M.transition q a = some (w, Dir.left, q')) :
    step M ⟨q, Tape.mk' B0 (R.cons a)⟩ = some ⟨q', Tape.mk' B0 ((R.cons w).cons 0)⟩ := by
  have h := step_L (L := B0) (b := 0) (R := R) ht
  rwa [B0_cons_zero] at h

private theorem step_L0_B0 {q q' : Fin 21} {w b : Fin 2} {L : ListBlank (Fin 2)}
    (ht : M.transition q 0 = some (w, Dir.left, q')) :
    step M ⟨q, Tape.mk' (L.cons b) B0⟩ = some ⟨q', Tape.mk' L ((B0.cons w).cons b)⟩ := by
  have h := step_L (L := L) (b := b) (R := B0) ht
  rwa [B0_cons_zero] at h

private theorem step_halt {q : Fin 21} {a : Fin 2} {L R : ListBlank (Fin 2)}
    (ht : M.transition q a = none) :
    step M ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  rw [mk'_cons]
  simp only [step, ht, Option.map_none]

private def Reach (c₁ c₂ : Cfg 21 2) : Prop :=
  ∃ s : ℕ, nSteps M s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 21 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps M s c₁ = some c₂

private theorem Reach.refl (c : Cfg 21 2) : Reach c c := ⟨0, rfl⟩

private theorem Reach.one {c₁ c₂ : Cfg 21 2} (h : step M c₁ = some c₂) : Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem ReachPos.one {c₁ c₂ : Cfg 21 2} (h : step M c₁ = some c₂) : ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem Reach.trans {c₁ c₂ c₃ : Cfg 21 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem ReachPos.toReach {c₁ c₂ : Cfg 21 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h; exact ⟨s, hs⟩

private theorem ReachPos.trans_reach {c₁ c₂ c₃ : Cfg 21 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, Nat.le_trans hs₁p (Nat.le_add_right s₁ s₂), nSteps_bind_eq hs₁ hs₂⟩

private theorem Reach.trans_pos {c₁ c₂ c₃ : Cfg 21 2}
    (h₁ : Reach c₁ c₂) (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂p, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, Nat.le_trans hs₂p (Nat.le_add_left s₂ s₁), nSteps_bind_eq hs₁ hs₂⟩

private theorem Reach.eval_dom {c₁ c₂ : Cfg 21 2} (h : Reach c₁ c₂) :
    (eval (step M) c₁).Dom ↔ (eval (step M) c₂).Dom := by
  obtain ⟨s, hs⟩ := h
  rw [reaches_eval' (nSteps_reaches hs)]

/-! ### Transition facts -/

private theorem tr0_0 : M.transition 0 0 = some (1, Dir.right, 1) := by decide
private theorem tr0_1 : M.transition 0 1 = some (1, Dir.left, 2) := by decide
private theorem tr1_0 : M.transition 1 0 = some (1, Dir.right, 2) := by decide
private theorem tr1_1 : M.transition 1 1 = some (1, Dir.left, 3) := by decide
private theorem tr2_0 : M.transition 2 0 = some (1, Dir.left, 0) := by decide
private theorem tr2_1 : M.transition 2 1 = some (0, Dir.left, 1) := by decide

private theorem tr3_0 : M.transition 3 0 = some (1, Dir.right, 4) := by decide
private theorem tr3_1 : M.transition 3 1 = some (0, Dir.left, 5) := by decide
private theorem tr4_0 : M.transition 4 0 = some (1, Dir.right, 6) := by decide
private theorem tr4_1 : M.transition 4 1 = some (0, Dir.left, 7) := by decide
private theorem tr5_0 : M.transition 5 0 = some (1, Dir.left, 4) := by decide
private theorem tr5_1 : M.transition 5 1 = some (1, Dir.left, 5) := by decide

private theorem tr6_0 : M.transition 6 0 = some (1, Dir.left, 8) := by decide
private theorem tr6_1 : M.transition 6 1 = some (1, Dir.left, 6) := by decide
private theorem tr7_0 : M.transition 7 0 = some (0, Dir.left, 9) := by decide
private theorem tr7_1 : M.transition 7 1 = some (0, Dir.left, 7) := by decide
private theorem tr8_0 : M.transition 8 0 = some (1, Dir.right, 8) := by decide
private theorem tr8_1 : M.transition 8 1 = some (1, Dir.right, 10) := by decide

private theorem tr9_0 : M.transition 9 0 = some (0, Dir.right, 4) := by decide
private theorem tr9_1 : M.transition 9 1 = some (1, Dir.right, 8) := by decide
private theorem tr10_0 : M.transition 10 0 = some (0, Dir.right, 11) := by decide
private theorem tr10_1 : M.transition 10 1 = some (0, Dir.right, 12) := by decide
private theorem tr11_0 : M.transition 11 0 = some (0, Dir.right, 11) := by decide
private theorem tr11_1 : M.transition 11 1 = some (0, Dir.right, 13) := by decide

private theorem tr12_0 : M.transition 12 0 = some (0, Dir.left, 3) := by decide
private theorem tr12_1 : M.transition 12 1 = some (0, Dir.left, 14) := by decide
private theorem tr13_0 : M.transition 13 0 = none := by decide
private theorem tr13_1 : M.transition 13 1 = some (1, Dir.left, 15) := by decide
private theorem tr14_0 : M.transition 14 0 = some (0, Dir.left, 16) := by decide
private theorem tr14_1 : M.transition 14 1 = some (1, Dir.left, 14) := by decide

private theorem tr15_0 : M.transition 15 0 = some (0, Dir.left, 15) := by decide
private theorem tr15_1 : M.transition 15 1 = some (1, Dir.left, 6) := by decide
private theorem tr16_0 : M.transition 16 0 = some (1, Dir.right, 17) := by decide
private theorem tr16_1 : M.transition 16 1 = some (1, Dir.left, 16) := by decide
private theorem tr17_0 : M.transition 17 0 = some (0, Dir.left, 18) := by decide
private theorem tr17_1 : M.transition 17 1 = some (0, Dir.right, 19) := by decide

private theorem tr18_0 : M.transition 18 0 = some (0, Dir.right, 17) := by decide
private theorem tr18_1 : M.transition 18 1 = some (1, Dir.left, 18) := by decide
private theorem tr19_0 : M.transition 19 0 = some (0, Dir.right, 20) := by decide
private theorem tr19_1 : M.transition 19 1 = some (1, Dir.right, 19) := by decide
private theorem tr20_0 : M.transition 20 0 = some (1, Dir.right, 12) := by decide
private theorem tr20_1 : M.transition 20 1 = some (1, Dir.right, 20) := by decide

/-! ### Generic scan lemmas -/

private theorem scanL_1_keep_all {q : Fin 21}
    (ht : M.transition q 1 = some (1, Dir.left, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' (ones k L) (R.cons 1)⟩ ⟨q, Tape.mkL L (ones (k + 1) R)⟩ := by
  intro k; induction k with
  | zero =>
    intro L R
    simpa [ones_zero, ones_succ] using Reach.one (step_L_mkL ht)
  | succ k ih =>
    intro L R; rw [ones_succ]
    refine (Reach.one (step_L ht)).trans ?_
    simpa [ones_succ'] using ih L (R.cons 1)

private theorem scanL_1_erase_all {q : Fin 21}
    (ht : M.transition q 1 = some (0, Dir.left, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' (ones k L) (R.cons 1)⟩ ⟨q, Tape.mkL L (zeros (k + 1) R)⟩ := by
  intro k; induction k with
  | zero =>
    intro L R
    simpa [ones_zero, zeros_succ, zeros_zero] using Reach.one (step_L_mkL ht)
  | succ k ih =>
    intro L R; rw [ones_succ]
    refine (Reach.one (step_L ht)).trans ?_
    simpa [zeros_succ'] using ih L (R.cons 0)

private theorem scanL_1_erase_mkL {q : Fin 21}
    (ht : M.transition q 1 = some (0, Dir.left, q)) (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, Tape.mkL (ones k L) R⟩ ⟨q, Tape.mkL L (zeros k R)⟩ := by
  cases k with
  | zero => exact Reach.refl _
  | succ k' =>
    rw [ones_succ, Tape.mkL_cons, ← mk'_cons]
    exact scanL_1_erase_all ht k' L R

private theorem scanL_0_keep_all {q : Fin 21}
    (ht : M.transition q 0 = some (0, Dir.left, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' (zeros k L) (R.cons 0)⟩ ⟨q, Tape.mkL L (zeros (k + 1) R)⟩ := by
  intro k; induction k with
  | zero =>
    intro L R
    simpa [zeros_zero, zeros_succ] using Reach.one (step_L_mkL ht)
  | succ k ih =>
    intro L R; rw [zeros_succ]
    refine (Reach.one (step_L ht)).trans ?_
    simpa [zeros_succ'] using ih L (R.cons 0)

private theorem scanR_1_keep {q : Fin 21}
    (ht : M.transition q 1 = some (1, Dir.right, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' L (ones k R)⟩ ⟨q, Tape.mk' (ones k L) R⟩ := by
  intro k; induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R; rw [ones_succ]
    refine (Reach.one (step_R ht)).trans ?_
    simpa [ones_succ'] using ih (L.cons 1) R

private theorem scanR_0_keep {q : Fin 21}
    (ht : M.transition q 0 = some (0, Dir.right, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' L (zeros k R)⟩ ⟨q, Tape.mk' (zeros k L) R⟩ := by
  intro k; induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R; rw [zeros_succ]
    refine (Reach.one (step_R ht)).trans ?_
    simpa [zeros_succ'] using ih (L.cons 0) R

private theorem scanR_0_fill {q : Fin 21}
    (ht : M.transition q 0 = some (1, Dir.right, q)) :
    ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
      Reach ⟨q, Tape.mk' L (zeros k R)⟩ ⟨q, Tape.mk' (ones k L) R⟩ := by
  intro k; induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R; rw [zeros_succ]
    refine (Reach.one (step_R ht)).trans ?_
    simpa [ones_succ'] using ih (L.cons 1) R

/-! ### Machine configurations -/

/-- `invCfg m g r`: state `6` (`G`) reading `0` on `0^∞ [0] 1^m 0^g 1^r 0^∞`. -/
private def invCfg (m g r : ℕ) : Cfg 21 2 :=
  ⟨6, Tape.mk' B0 ((ones m (zeros g (ones r B0))).cons 0)⟩

/-- `outerCfg d n g r`: state `10` (`K`) reading `1` on `0^∞ 1^(d-1) [1] 1^(n-d) 0^g 1^r 0^∞`. -/
private def outerCfg (d n g r : ℕ) : Cfg 21 2 :=
  ⟨10, Tape.mk' (ones (d - 1) B0) (ones (n - d + 1) (zeros g (ones r B0)))⟩

/-- `doneCfg n g r`: state `10` (`K`) reading `0` on `0^∞ 1^n [0] 0^g 1^r 0^∞`. -/
private def doneCfg (n g r : ℕ) : Cfg 21 2 :=
  ⟨10, Tape.mk' (ones n B0) (zeros (g + 1) (ones r B0))⟩

/-- `tCfg u v x y T`: state `19` (`T`) reading `0` on `0^∞ 1^u 0 1^v [0] 1^x 0 1^y T`. -/
private def tCfg (u v x y : ℕ) (T : ListBlank (Fin 2)) : Cfg 21 2 :=
  ⟨19, Tape.mk' (ones v ((ones u B0).cons 0)) ((ones x ((ones y T).cons 0)).cons 0)⟩

/-- `tZeroCfg k x y T`: state `19` (`T`) reading `0` on `0^∞ 1^k [0] 1^x 0 1^y T`. -/
private def tZeroCfg (k x y : ℕ) (T : ListBlank (Fin 2)) : Cfg 21 2 :=
  ⟨19, Tape.mk' (ones k B0) ((ones x ((ones y T).cons 0)).cons 0)⟩

/-! ### Boot: blank tape → `invCfg 2 1 5` in 16 steps -/

private theorem boot_16 : Reach ⟨0, default⟩ (invCfg 2 1 5) := by
  have hdef : (⟨0, default⟩ : Cfg 21 2) = ⟨0, Tape.mk' B0 B0⟩ := by rfl
  rw [hdef]
  refine (Reach.one (step_R_B0 tr0_0)).trans ?_   --  0: q0[0] -> q1
  refine (Reach.one (step_R_B0 tr1_0)).trans ?_   --  1: q1[0] -> q2
  refine (Reach.one (step_L0_B0 tr2_0)).trans ?_  --  2: q2[0] -> q0
  refine (Reach.one (step_L tr0_1)).trans ?_      --  3: q0[1] -> q2
  refine (Reach.one (step_L_B0 tr2_1)).trans ?_   --  4: q2[1] -> q1
  refine (Reach.one (step_R tr1_0)).trans ?_      --  5: q1[0] -> q2
  refine (Reach.one (step_L tr2_0)).trans ?_      --  6: q2[0] -> q0
  refine (Reach.one (step_L_B0 tr0_1)).trans ?_   --  7: q0[1] -> q2
  refine (Reach.one (step_L_B0 tr2_0)).trans ?_   --  8: q2[0] -> q0
  refine (Reach.one (step_R tr0_0)).trans ?_      --  9: q0[0] -> q1
  refine (Reach.one (step_L tr1_1)).trans ?_      -- 10: q1[1] -> q3
  refine (Reach.one (step_L_B0 tr3_1)).trans ?_   -- 11: q3[1] -> q5
  refine (Reach.one (step_L_B0 tr5_0)).trans ?_   -- 12: q5[0] -> q4
  refine (Reach.one (step_R tr4_0)).trans ?_      -- 13: q4[0] -> q6
  refine (Reach.one (step_L tr6_1)).trans ?_      -- 14: q6[1] -> q6
  refine (Reach.one (step_L_B0 tr6_1)).trans ?_   -- 15: q6[1] -> q6
  simp only [invCfg, ones_succ, ones_zero, zeros_succ, zeros_zero]
  exact Reach.refl _

/-! ### Rewind, entry, and done handlers -/

private theorem q6_rewind_mkL (k : ℕ) (R : ListBlank (Fin 2)) :
    Reach ⟨6, Tape.mkL (ones k B0) R⟩ ⟨6, Tape.mk' B0 ((ones k R).cons 0)⟩ := by
  cases k with
  | zero =>
    rw [ones_zero, mkL_B0, mk'_cons]
    exact Reach.refl _
  | succ k' =>
    rw [ones_succ, Tape.mkL_cons, ← mk'_cons]
    refine (scanL_1_keep_all tr6_1 k' B0 R).trans ?_
    rw [mkL_B0, mk'_cons]
    exact Reach.refl _

private theorem inv_to_outer3 {m g r : ℕ} (hm : 2 ≤ m) :
    ReachPos (invCfg m g r) (outerCfg 3 (m + 2) g r) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  dsimp [invCfg, outerCfg]
  have h2 : m' + 2 + 2 - 3 + 1 = m' + 2 := by omega
  rw [h2, ones_succ, ones_succ]
  refine (ReachPos.one (step_L_B0 tr6_0)).trans_reach ?_
  refine (Reach.one (step_R tr8_0)).trans ?_
  refine (Reach.one (step_R tr8_1)).trans ?_
  simp only [ones_succ, ones_zero]
  exact Reach.refl _

private theorem done_halt {n g : ℕ} :
    ∃ c, Reach (doneCfg n g 1) c ∧ step M c = none := by
  refine ⟨⟨13, Tape.mk' ((zeros (g + 1) (ones n B0)).cons 0) B0⟩, ?_, ?_⟩
  · dsimp [doneCfg]; rw [zeros_succ]
    refine (Reach.one (step_R tr10_0)).trans ?_
    refine (scanR_0_keep tr11_0 g ((ones n B0).cons 0) (ones 1 B0)).trans ?_
    rw [ones_succ, ones_zero]
    refine (Reach.one (step_R tr11_1)).trans ?_
    rw [mk'_B0, zeros_succ']
    exact Reach.refl _
  · rw [← B0_cons_zero]
    exact step_halt tr13_0

private theorem done_advance {n g r : ℕ} (hn : 1 ≤ n) :
    Reach (doneCfg n g (r + 2)) (invCfg n (g + 2) (r + 1)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  dsimp [doneCfg, invCfg]; rw [zeros_succ]
  refine (Reach.one (step_R tr10_0)).trans ?_
  refine (scanR_0_keep tr11_0 g ((ones (n' + 1) B0).cons 0) (ones (r + 2) B0)).trans ?_
  rw [ones_succ (r + 1)]
  refine (Reach.one (step_R tr11_1)).trans ?_
  rw [ones_succ r]
  refine (Reach.one (step_L tr13_1)).trans ?_
  have h15 : Reach
      ⟨15, Tape.mk' (zeros (g + 1) (ones (n' + 1) B0))
        (((ones r B0).cons 1).cons 0)⟩
      ⟨15, Tape.mkL (ones (n' + 1) B0) (zeros (g + 2) ((ones r B0).cons 1))⟩ :=
    scanL_0_keep_all tr15_0 (g + 1) (ones (n' + 1) B0) ((ones r B0).cons 1)
  rw [zeros_succ'] at h15
  refine h15.trans ?_
  rw [ones_succ n', Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_L_mkL tr15_1)).trans ?_
  refine (q6_rewind_mkL n' ((zeros (g + 2) ((ones r B0).cons 1)).cons 1)).trans ?_
  simp only [zeros_succ', ← ones_succ', ones_succ]
  exact Reach.refl _

/-! ### Inner trial-division loop (`q10`, `q12`, `q14`, `q16..q20`) -/

private theorem trial_enter {d c : ℕ} (hd : 3 ≤ d) (hc : 1 ≤ c) (T : ListBlank (Fin 2)) :
    Reach ⟨10, Tape.mk' (ones (d - 1) B0) (ones (c + 1) T)⟩
      (tCfg 1 (d - 2) 0 (c - 1) T) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have h2 : k + 3 - 2 = k + 1 := by omega
  dsimp [tCfg]; rw [h2]
  rw [ones_succ (k + 1) B0, ones_succ (c' + 1) T, ones_succ c' T]
  refine (Reach.one (step_R tr10_1)).trans ?_
  refine (Reach.one (step_L tr12_1)).trans ?_
  refine (Reach.one (step_L tr14_0)).trans ?_
  refine (scanL_1_keep_all tr16_1 (k + 1) B0 (((ones c' T).cons 0).cons 0)).trans ?_
  rw [mkL_B0, ← mk'_cons]
  refine (Reach.one (step_R tr16_0)).trans ?_
  rw [ones_succ (k + 1)]
  refine (Reach.one (step_R tr17_1)).trans ?_
  refine (scanR_1_keep tr19_1 (k + 1) ((B0.cons 1).cons 0) (((ones c' T).cons 0).cons 0)).trans ?_
  simp only [ones_zero, ones_succ]
  exact Reach.refl _

private theorem inner_step {u v x y : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y) (T : ListBlank (Fin 2)) :
    Reach (tCfg u v x y T) (tCfg (u + 1) (v - 1) (x + 1) (y - 1) T) := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  dsimp [tCfg]
  refine (Reach.one (step_R tr19_0)).trans ?_
  refine (scanR_1_keep tr20_1 x _ _).trans ?_
  rw [ones_succ y']
  refine (Reach.one (step_R tr20_0)).trans ?_
  refine (Reach.one (step_L tr12_1)).trans ?_
  refine (scanL_1_keep_all tr14_1 x _ _).trans ?_
  rw [Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_L_mkL tr14_0)).trans ?_
  rw [ones_succ v', Tape.mkL_cons, ← mk'_cons]
  refine (scanL_1_keep_all tr16_1 v' _ _).trans ?_
  rw [Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_R tr16_0)).trans ?_
  rw [ones_succ v']
  refine (Reach.one (step_R tr17_1)).trans ?_
  refine (scanR_1_keep tr19_1 v' _ _).trans ?_
  simp only [ones_succ]
  exact Reach.refl _

private theorem inner_wrap {u x y : ℕ} (hu : 1 ≤ u) (hy : 1 ≤ y) (T : ListBlank (Fin 2)) :
    Reach (tCfg u 0 x y T) (tZeroCfg u (x + 1) (y - 1) T) := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  dsimp [tCfg, tZeroCfg]; simp only [ones_zero]
  refine (Reach.one (step_R tr19_0)).trans ?_
  refine (scanR_1_keep tr20_1 x _ _).trans ?_
  rw [ones_succ y']
  refine (Reach.one (step_R tr20_0)).trans ?_
  refine (Reach.one (step_L tr12_1)).trans ?_
  refine (scanL_1_keep_all tr14_1 x _ _).trans ?_
  rw [Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_L_mkL tr14_0)).trans ?_
  rw [ones_succ u', Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_R tr16_0)).trans ?_
  refine (Reach.one (step_L tr17_0)).trans ?_
  refine (scanL_1_keep_all tr18_1 (u' + 1) B0 _).trans ?_
  rw [mkL_B0, ← mk'_cons]
  refine (Reach.one (step_R tr18_0)).trans ?_
  rw [ones_succ (u' + 1)]
  refine (Reach.one (step_R tr17_1)).trans ?_
  refine (scanR_1_keep tr19_1 (u' + 1) ((B0.cons 0).cons 0) _).trans ?_
  have hB : ((B0.cons 0).cons 0) = B0 := by simp [B0_cons_zero]
  rw [hB, ones_succ u']
  exact Reach.refl _

private theorem inner_restart {d x y : ℕ} (hd : 3 ≤ d) (hy : 1 ≤ y) (T : ListBlank (Fin 2)) :
    Reach (tZeroCfg (d - 1) x y T) (tCfg 1 (d - 2) (x + 1) (y - 1) T) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  have h2 : k + 3 - 2 = k + 1 := by omega
  dsimp [tZeroCfg, tCfg]; rw [h2]
  refine (Reach.one (step_R tr19_0)).trans ?_
  refine (scanR_1_keep tr20_1 x _ _).trans ?_
  rw [ones_succ y']
  refine (Reach.one (step_R tr20_0)).trans ?_
  refine (Reach.one (step_L tr12_1)).trans ?_
  refine (scanL_1_keep_all tr14_1 x _ _).trans ?_
  rw [ones_succ (k + 1) B0, Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_L_mkL tr14_0)).trans ?_
  rw [Tape.mkL_cons, ← mk'_cons]
  refine (scanL_1_keep_all tr16_1 (k + 1) B0 _).trans ?_
  rw [mkL_B0, ← mk'_cons]
  refine (Reach.one (step_R tr16_0)).trans ?_
  rw [ones_succ (k + 1)]
  refine (Reach.one (step_R tr17_1)).trans ?_
  refine (scanR_1_keep tr19_1 (k + 1) ((B0.cons 1).cons 0) _).trans ?_
  simp only [ones_succ, ones_zero]
  exact Reach.refl _

private theorem inner_exit_split {u v x : ℕ} (T : ListBlank (Fin 2)) :
    Reach (tCfg u v x 0 T)
      ⟨12, Tape.mk' (ones (x + 1) ((ones v ((ones u B0).cons 0)).cons 0)) T⟩ := by
  dsimp [tCfg]; simp only [ones_zero]
  refine (Reach.one (step_R tr19_0)).trans ?_
  refine (scanR_1_keep tr20_1 x _ _).trans ?_
  refine (Reach.one (step_R tr20_0)).trans ?_
  rw [← ones_succ]
  exact Reach.refl _

private theorem inner_exit_zero {k x : ℕ} (T : ListBlank (Fin 2)) :
    Reach (tZeroCfg k x 0 T)
      ⟨12, Tape.mk' (ones (x + 1) ((ones k B0).cons 0)) T⟩ := by
  dsimp [tZeroCfg]; simp only [ones_zero]
  refine (Reach.one (step_R tr19_0)).trans ?_
  refine (scanR_1_keep tr20_1 x _ _).trans ?_
  refine (Reach.one (step_R tr20_0)).trans ?_
  rw [← ones_succ]
  exact Reach.refl _

private theorem inner_run {d : ℕ} (hd : 3 ≤ d) (T : ListBlank (Fin 2)) :
    ∀ y x u, 1 ≤ u → u ≤ d - 1 →
      Reach (tCfg u (d - 1 - u) x y T)
        (let r := (u + y) % d
         if r = 0 then
           ⟨12, Tape.mk' (ones (x + y + 1) ((ones (d - 1) B0).cons 0)) T⟩
         else
           ⟨12, Tape.mk' (ones (x + y + 1)
             ((ones (d - 1 - r) ((ones r B0).cons 0)).cons 0)) T⟩) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x u hu hle
    cases y with
    | zero =>
      dsimp only
      simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : u < d), show u ≠ 0 by omega, ↓reduceIte]
      exact inner_exit_split T
    | succ y =>
      by_cases hv : u < d - 1
      · have h1 := inner_step (u := u) (v := d - 1 - u) (x := x) (y := y + 1)
          (by omega) (by omega) T
        have hsub1 : d - 1 - u - 1 = d - 1 - (u + 1) := by omega
        rw [hsub1, Nat.add_sub_cancel] at h1
        have h2 := ih y (by omega) (x + 1) (u + 1) (by omega) (by omega)
        dsimp only at h2 ⊢
        have heq1 : u + 1 + y = u + (y + 1) := by omega
        have heq2 : x + 1 + y + 1 = x + (y + 1) + 1 := by omega
        rw [heq1, heq2] at h2
        exact h1.trans h2
      · have hu_eq : u = d - 1 := by omega
        subst hu_eq; rw [Nat.sub_self]
        have hw := inner_wrap (u := d - 1) (x := x) (y := y + 1) (by omega) (by omega) T
        rw [Nat.add_sub_cancel] at hw
        cases y with
        | zero =>
          dsimp only
          have he := inner_exit_zero (k := d - 1) (x := x + 1) T
          have hmod : (d - 1 + 1) % d = 0 := by
            have : d - 1 + 1 = d := by omega
            rw [this, Nat.mod_self]
          simp only [hmod, ↓reduceIte]
          have hx : x + 1 + 1 = x + (0 + 1) + 1 := by omega
          rw [hx] at he
          exact hw.trans he
        | succ y' =>
          have hr := inner_restart (d := d) (x := x + 1) (y := y' + 1) hd (by omega) T
          rw [Nat.add_sub_cancel] at hr
          have hsub : d - 2 = d - 1 - 1 := by omega
          rw [hsub] at hr
          have h2 := ih y' (by omega) (x + 1 + 1) 1 (by omega) (by omega)
          dsimp only at h2 ⊢
          have hmod : (d - 1 + (y' + 1 + 1)) % d = (1 + y') % d := by
            have : d - 1 + (y' + 1 + 1) = d + (1 + y') := by omega
            rw [this, Nat.add_mod_left]
          have hx : x + 1 + 1 + y' + 1 = x + (y' + 1 + 1) + 1 := by omega
          simp only [hmod, hx] at h2 ⊢
          exact hw.trans (hr.trans h2)

/-! ### Exit handlers from `q12[0]` -/

private theorem fill2_loop {c g r : ℕ} (hc : 1 ≤ c) :
    ∀ j p, 1 ≤ p →
      Reach ⟨6, Tape.mk' (ones p B0) (zeros (2 * j + 2) (ones c (zeros (g + 1) (ones r B0))))⟩
        (invCfg (p + 2 * j + c + 2) (g + 1) r) := by
  intro j; induction j with
  | zero =>
    intro p hp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    dsimp [invCfg]
    rw [zeros_succ, zeros_succ, zeros_zero, ones_succ p' B0, ones_succ c']
    refine (Reach.one (step_L tr6_0)).trans ?_
    refine (Reach.one (step_R tr8_1)).trans ?_
    refine (Reach.one (step_R tr10_1)).trans ?_
    refine (Reach.one (step_L tr12_0)).trans ?_
    refine (Reach.one (step_R tr3_0)).trans ?_
    refine (Reach.one (step_R tr4_0)).trans ?_
    refine (Reach.one (step_L_mkL tr6_1)).trans ?_
    have hrew := q6_rewind_mkL (p' + 3) ((ones c' (zeros (g + 1) (ones r B0))).cons 1)
    have hlen : p' + 3 + (c' + 1) = p' + 1 + 2 * 0 + (c' + 1) + 2 := by omega
    have hR : ones (p' + 3) ((ones c' (zeros (g + 1) (ones r B0))).cons 1) =
        ones (p' + 1 + 2 * 0 + (c' + 1) + 2) (zeros (g + 1) (ones r B0)) := by
      change ones (p' + 3) (ones (c' + 1) (zeros (g + 1) (ones r B0))) = _
      rw [← ones_add, hlen]
    rw [hR] at hrew
    exact hrew
  | succ j ih =>
    intro p hp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hz : 2 * (j + 1) + 2 = 2 * j + 2 + 2 := by omega
    rw [hz, zeros_succ, zeros_succ, ones_succ p' B0]
    refine (Reach.one (step_L tr6_0)).trans ?_
    refine (Reach.one (step_R tr8_1)).trans ?_
    refine (Reach.one (step_R tr10_1)).trans ?_
    refine (Reach.one (step_L tr12_0)).trans ?_
    refine (Reach.one (step_R tr3_0)).trans ?_
    refine (Reach.one (step_R tr4_0)).trans ?_
    have hnext := ih (p' + 3) (by omega)
    have hlen : p' + 3 + 2 * j + c + 2 = p' + 1 + 2 * (j + 1) + c + 2 := by omega
    rw [hlen] at hnext
    simpa [ones_succ] using hnext

private theorem q12_back_to_q4 {L R : ListBlank (Fin 2)} {c : ℕ} (hc : 1 ≤ c) :
    Reach ⟨12, Tape.mk' (ones c (L.cons 0)) (R.cons 0)⟩
      ⟨4, Tape.mkL L (ones c ((R.cons 0).cons 0))⟩ := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [ones_succ c']
  refine (Reach.one (step_L tr12_0)).trans ?_
  cases c' with
  | zero =>
    rw [ones_zero]
    refine (Reach.one (step_L tr3_1)).trans ?_
    refine (Reach.one (step_L_mkL tr5_0)).trans ?_
    simp only [ones_succ, ones_zero]
    exact Reach.refl _
  | succ c'' =>
    rw [ones_succ c'']
    refine (Reach.one (step_L tr3_1)).trans ?_
    refine (scanL_1_keep_all tr5_1 c'' (L.cons 0) ((R.cons 0).cons 0)).trans ?_
    rw [Tape.mkL_cons, ← mk'_cons]
    refine (Reach.one (step_L_mkL tr5_0)).trans ?_
    simp only [ones_succ]
    exact Reach.refl _

private theorem exit_div_n {d c g r : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hc : 1 ≤ c) :
    Reach ⟨12, Tape.mk' (ones c ((ones (d - 1) B0).cons 0)) (zeros (g + 1) (ones r B0))⟩
      (invCfg (d + c) (g + 2) r) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 3 := by rcases hodd with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
  have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
  rw [hsub, zeros_succ g]
  refine (q12_back_to_q4 hc).trans ?_
  rw [ones_succ (2 * k + 1) B0, Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_L tr4_1)).trans ?_
  refine (scanL_1_erase_all tr7_1 (2 * k) B0 _).trans ?_
  rw [mkL_B0, ← mk'_cons]
  refine (Reach.one (step_L_B0 tr7_0)).trans ?_
  refine (Reach.one (step_R tr9_0)).trans ?_
  refine (Reach.one (step_R tr4_0)).trans ?_
  have hfill := fill2_loop (c := c) (g := g + 1) (r := r) hc k 1 (by omega)
  have hlen : 1 + 2 * k + c + 2 = 2 * k + 3 + c := by omega
  rw [hlen] at hfill
  have hz : zeros (2 * k + 2) (ones c (zeros (g + 2) (ones r B0))) =
      ((zeros (2 * k) ((ones c (zeros (g + 2) (ones r B0))).cons 0)).cons 0) := by
    rw [zeros_succ, zeros_succ']
  rw [hz] at hfill
  simpa [zeros_succ, ones_succ, ones_zero, B0_cons_zero] using hfill

private theorem exit_div_n1 {d c g r : ℕ} (hd : 3 ≤ d) (hc : 1 ≤ c) :
    Reach ⟨12, Tape.mk' (ones c (((ones (d - 1) B0).cons 0).cons 0)) (zeros (g + 1) (ones r B0))⟩
      (invCfg (d + c) (g + 2) r) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hsub, zeros_succ g]
  refine (q12_back_to_q4 hc).trans ?_
  rw [Tape.mkL_cons, ← mk'_cons]
  refine (Reach.one (step_R tr4_0)).trans ?_
  rw [ones_succ c']
  refine (Reach.one (step_L_mkL tr6_1)).trans ?_
  have hrew := q6_rewind_mkL (k + 3) ((ones c' (zeros (g + 2) (ones r B0))).cons 1)
  have hR : ones (k + 3) ((ones c' (zeros (g + 2) (ones r B0))).cons 1) =
      ones (k + 3 + (c' + 1)) (zeros (g + 2) (ones r B0)) := by
    change ones (k + 3) (ones (c' + 1) (zeros (g + 2) (ones r B0))) = _
    rw [← ones_add]
  rw [hR] at hrew
  simpa [invCfg, mk'_cons, ones_succ, zeros_succ] using hrew

private theorem exit_advance_base {d u c g r : ℕ} (hd : 3 ≤ d) (hu : 1 ≤ u) (hult : u < d - 1)
    (hc : 1 ≤ c) :
    Reach
      ⟨12, Tape.mk' (ones c ((ones (d - 1 - u) ((ones u B0).cons 0)).cons 0))
        (zeros (g + 1) (ones r B0))⟩
      ⟨10, Tape.mk' (ones (d + 1) B0) (ones (c - 1) (zeros (g + 2) (ones r B0)))⟩ := by
  obtain ⟨v', hv'⟩ : ∃ v', d - 1 - u = v' + 1 := ⟨d - 2 - u, by omega⟩
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [hv', zeros_succ g]
  refine (q12_back_to_q4 hc).trans ?_
  rw [ones_succ v', Tape.mkL_cons, ← mk'_cons, ones_succ c']
  refine (Reach.one (step_L_mkL tr4_1)).trans ?_
  refine (scanL_1_erase_mkL tr7_1 v' ((ones (u' + 1) B0).cons 0) _).trans ?_
  rw [Tape.mkL_cons, ← mk'_cons, ones_succ u' B0]
  refine (Reach.one (step_L tr7_0)).trans ?_
  refine (Reach.one (step_R tr9_1)).trans ?_
  have hfill := scanR_0_fill tr8_0 (v' + 2) (ones (u' + 1) B0)
    (ones (c' + 1) (zeros (g + 2) (ones r B0)))
  have hL_eq : ones (v' + 2) (ones (u' + 1) B0) = ones d B0 := by
    rw [← ones_add, show v' + 2 + (u' + 1) = d by omega]
  rw [hL_eq] at hfill
  have hfin : Reach
      ⟨8, Tape.mk' (ones (u' + 1) B0)
        (zeros (v' + 2) (ones (c' + 1) (zeros (g + 2) (ones r B0))))⟩
      ⟨10, Tape.mk' (ones (d + 1) B0) (ones c' (zeros (g + 2) (ones r B0)))⟩ := by
    refine hfill.trans ?_
    rw [ones_succ c']
    simpa [ones_succ] using Reach.one (step_R tr8_1)
  have hz : zeros (v' + 2) (ones (c' + 1) (zeros (g + 2) (ones r B0))) =
      ((zeros v' ((ones (c' + 1) (zeros (g + 2) (ones r B0))).cons 0)).cons 0) := by
    rw [zeros_succ, zeros_succ']
  rw [hz] at hfin
  simpa [zeros_succ, ones_succ] using hfin

private theorem exit_advance_done {d u g r : ℕ} (hd : 3 ≤ d) (hu : 1 ≤ u) (hult : u < d - 1) :
    Reach
      ⟨12, Tape.mk' (ones 1 ((ones (d - 1 - u) ((ones u B0).cons 0)).cons 0))
        (zeros (g + 1) (ones r B0))⟩
      (doneCfg (d + 1) (g + 1) r) := by
  simpa [doneCfg, ones_zero] using exit_advance_base hd hu hult (c := 1) (by omega)

private theorem exit_advance_next {d u c g r : ℕ} (hd : 3 ≤ d) (hu : 1 ≤ u) (hult : u < d - 1)
    (hc2 : 2 ≤ c) :
    Reach
      ⟨12, Tape.mk' (ones c ((ones (d - 1 - u) ((ones u B0).cons 0)).cons 0))
        (zeros (g + 1) (ones r B0))⟩
      (outerCfg (d + 2) (d + c) (g + 2) r) := by
  have h := exit_advance_base (g := g) (r := r) hd hu hult (c := c) (by omega)
  dsimp only [outerCfg]
  have hs1 : d + 2 - 1 = d + 1 := by omega
  have hs2 : d + c - (d + 2) + 1 = c - 1 := by omega
  rw [hs1, hs2]; exact h

/-! ### Predicate, outer loop, and main equivalence -/

/-- No odd divisor `d` with `3 ≤ d < limit` divides `x`. -/
def NoOddFactorBelow (limit x : ℕ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → Odd d → d < limit → ¬ d ∣ x

/-- Even `n ≥ 4` passing the machine's odd-divisor filter on both `n` and `n + 1`. -/
def FermatCandidate (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ NoOddFactorBelow n n ∧ NoOddFactorBelow n (n + 1)

private theorem dvd_or_succ_iff_mod {d n : ℕ} (hd : 3 ≤ d) :
    (n % d = 0 ∨ n % d = d - 1) ↔ (d ∣ n ∨ d ∣ n + 1) := by
  constructor
  · rintro (h0 | hm1)
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
    · right; apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hm1, Nat.mod_eq_of_lt (by omega : 1 < d)]
      have : d - 1 + 1 = d := by omega
      rw [this, Nat.mod_self]
  · rintro (h0 | h1)
    · exact Or.inl (Nat.mod_eq_zero_of_dvd h0)
    · right
      have hadd := Nat.mod_eq_zero_of_dvd h1
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at hadd
      have hlt := Nat.mod_lt n (by omega : 0 < d)
      by_cases hz : n % d = 0
      · rw [hz, zero_add, Nat.mod_eq_of_lt (by omega : 1 < d)] at hadd; omega
      · by_cases heq : n % d + 1 = d
        · omega
        · rw [Nat.mod_eq_of_lt (by omega : n % d + 1 < d)] at hadd; omega

private theorem outer_step {d n g r : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hlt : d < n)
    (heven : Even n) (hg : 1 ≤ g) :
    ((n % d = 0 ∨ n % d = d - 1) → Reach (outerCfg d n g r) (invCfg n (g + 1) r)) ∧
    (¬ (n % d = 0 ∨ n % d = d - 1) → d + 2 = n + 1 →
      Reach (outerCfg d n g r) (doneCfg n g r)) ∧
    (¬ (n % d = 0 ∨ n % d = d - 1) → d + 2 ≠ n + 1 →
      Reach (outerCfg d n g r) (outerCfg (d + 2) n (g + 1) r)) := by
  obtain ⟨g0, rfl⟩ : ∃ g0, g = g0 + 1 := ⟨g - 1, by omega⟩
  have hc : 1 ≤ n - d := by omega
  have henter := trial_enter (d := d) (c := n - d) hd hc (zeros (g0 + 1) (ones r B0))
  have hrun := inner_run hd (zeros (g0 + 1) (ones r B0)) (n - d - 1) 0 1 (by omega) (by omega)
  have hmod_eq : (1 + (n - d - 1)) % d = n % d := by
    have : 1 + (n - d - 1) = n - d := by omega
    rw [this]; conv_rhs => rw [show n = d + (n - d) by omega, Nat.add_mod_left]
  have hxy : 0 + (n - d - 1) + 1 = n - d := by omega
  have hstart : Reach (outerCfg d n (g0 + 1) r)
      (if n % d = 0 then
         ⟨12, Tape.mk' (ones (n - d) ((ones (d - 1) B0).cons 0)) (zeros (g0 + 1) (ones r B0))⟩
       else
         ⟨12, Tape.mk' (ones (n - d) ((ones (d - 1 - n % d) ((ones (n % d) B0).cons 0)).cons 0))
           (zeros (g0 + 1) (ones r B0))⟩) := by
    dsimp [outerCfg]
    have hsub : d - 2 = d - 1 - 1 := by omega
    rw [hsub] at henter
    simp only [hmod_eq, hxy] at hrun
    exact henter.trans hrun
  refine ⟨?_, ?_, ?_⟩
  · intro hhit
    rcases hhit with h0 | hm1
    · simp only [h0, ↓reduceIte] at hstart
      have hex := exit_div_n (d := d) (c := n - d) (g := g0) (r := r) hd hodd hc
      rw [show d + (n - d) = n by omega] at hex
      exact hstart.trans hex
    · cases Nat.decEq (n % d) 0 with
      | isTrue h0 =>
        simp only [h0, ↓reduceIte] at hstart
        have hex := exit_div_n (d := d) (c := n - d) (g := g0) (r := r) hd hodd hc
        rw [show d + (n - d) = n by omega] at hex
        exact hstart.trans hex
      | isFalse h0 =>
        simp only [h0, ↓reduceIte] at hstart
        rw [hm1, show d - 1 - (d - 1) = 0 by omega, ones_zero] at hstart
        have hex := exit_div_n1 (d := d) (c := n - d) (g := g0) (r := r) hd hc
        rw [show d + (n - d) = n by omega] at hex
        exact hstart.trans hex
  · intro hno hend
    have h0 : n % d ≠ 0 := fun h => hno (Or.inl h)
    have hm1 : n % d ≠ d - 1 := fun h => hno (Or.inr h)
    have hult : n % d < d - 1 := by have := Nat.mod_lt n (by omega : 0 < d); omega
    have hpos : 1 ≤ n % d := by omega
    simp only [h0, ↓reduceIte] at hstart
    have hc1 : n - d = 1 := by omega
    rw [hc1] at hstart
    have hex := exit_advance_done (d := d) (u := n % d) (g := g0) (r := r) hd hpos hult
    rw [show d + 1 = n by omega] at hex
    exact hstart.trans hex
  · intro hno hne
    have h0 : n % d ≠ 0 := fun h => hno (Or.inl h)
    have hm1 : n % d ≠ d - 1 := fun h => hno (Or.inr h)
    have hult : n % d < d - 1 := by have := Nat.mod_lt n (by omega : 0 < d); omega
    have hpos : 1 ≤ n % d := by omega
    simp only [h0, ↓reduceIte] at hstart
    have hc2 : 2 ≤ n - d := by rcases hodd with ⟨j, rfl⟩; rcases heven with ⟨t, rfl⟩; omega
    have hex := exit_advance_next (d := d) (u := n % d) (c := n - d) (g := g0) (r := r)
      hd hpos hult hc2
    rw [show d + (n - d) = n by omega] at hex
    exact hstart.trans hex

private theorem outer_loop {n r : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    ∀ (fuel d g : ℕ), 3 ≤ d → Odd d → d < n → 1 ≤ g → n - d ≤ fuel →
      ∃ g', 1 ≤ g' ∧
        ((∃ d', d ≤ d' ∧ Odd d' ∧ d' < n ∧ (d' ∣ n ∨ d' ∣ n + 1)) →
          Reach (outerCfg d n g r) (invCfg n g' r)) ∧
        ((¬ ∃ d', d ≤ d' ∧ Odd d' ∧ d' < n ∧ (d' ∣ n ∨ d' ∣ n + 1)) →
          Reach (outerCfg d n g r) (doneCfg n g' r)) := by
  intro fuel; induction fuel with
  | zero =>
    intro d g _ _ hlt _ hle
    exact absurd (Nat.sub_pos_of_lt hlt)
      (by rw [Nat.eq_zero_of_le_zero hle]; exact Nat.not_lt_zero 0)
  | succ fuel ih =>
    intro d g hd hodd hlt hg hle
    obtain ⟨hstep_hit, hstep_done, hstep_next⟩ :=
      outer_step (d := d) (n := n) (g := g) (r := r) hd hodd hlt heven hg
    have hhit_or : (n % d = 0 ∨ n % d = d - 1) ∨ ¬ (n % d = 0 ∨ n % d = d - 1) := by
      cases Nat.decEq (n % d) 0 with
      | isTrue h0 => exact Or.inl (Or.inl h0)
      | isFalse h0 =>
        cases Nat.decEq (n % d) (d - 1) with
        | isTrue hm1 => exact Or.inl (Or.inr hm1)
        | isFalse hm1 => exact Or.inr (fun h => h.elim h0 hm1)
    rcases hhit_or with hhit | hhit
    · have hex : ∃ d', d ≤ d' ∧ Odd d' ∧ d' < n ∧ (d' ∣ n ∨ d' ∣ n + 1) :=
        ⟨d, Nat.le_refl d, hodd, hlt, (dvd_or_succ_iff_mod hd).mp hhit⟩
      exact ⟨g + 1, Nat.succ_le_succ (Nat.zero_le g),
        fun _ => hstep_hit hhit, fun hno => absurd hex hno⟩
    · have hndvd : ¬ (d ∣ n ∨ d ∣ n + 1) := fun h => hhit ((dvd_or_succ_iff_mod hd).mpr h)
      cases Nat.decEq (d + 2) (n + 1) with
      | isTrue hend =>
        have hno : ¬ ∃ d', d ≤ d' ∧ Odd d' ∧ d' < n ∧ (d' ∣ n ∨ d' ∣ n + 1) := by
          rintro ⟨d', hge, hdo, hdlt, hdvd⟩
          have hd_eq : d' = d := by
            rcases hodd with ⟨j, rfl⟩
            rcases hdo with ⟨t, rfl⟩
            rcases Nat.eq_or_lt_of_le hge with heq | hlt'
            · exact heq.symm
            · have : 2 * j + 1 + 2 ≤ 2 * t + 1 := by
                have hjt : j < t := by
                  cases Nat.lt_or_ge j t with
                  | inl h => exact h
                  | inr h =>
                    have := Nat.mul_le_mul_left 2 h
                    exact absurd (Nat.lt_of_lt_of_le hlt' (Nat.add_le_add_right this 1))
                      (Nat.lt_irrefl _)
                exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hjt) 1
              have : n + 1 ≤ 2 * t + 1 := by
                rw [← hend]; exact this
              exact absurd (Nat.lt_of_lt_of_le hdlt (Nat.le_of_succ_le this)) (Nat.lt_irrefl _)
          subst hd_eq; exact hndvd hdvd
        exact ⟨g, hg, fun hex => absurd hex hno, fun _ => hstep_done hhit hend⟩
      | isFalse hend =>
        have hlt2 : d + 2 < n := by
          rcases hodd with ⟨j, rfl⟩
          rcases heven with ⟨t, rfl⟩
          have hjt : j < t := by
            cases Nat.lt_or_ge j t with
            | inl h => exact h
            | inr h =>
              have h1 : t + t ≤ j + j := Nat.add_le_add h h
              have h2 : j + j < 2 * j + 1 := by omega
              exact absurd (Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 hlt)) (Nat.lt_irrefl _)
          have hne_jt : j + 1 ≠ t := fun h => hend (by rw [← h]; omega)
          have hlt_jt : j + 1 < t := Nat.lt_of_le_of_ne hjt hne_jt
          have h1 : 2 * (j + 1) + 1 < t + t := by
            have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt_jt)
            omega
          exact h1
        have hodd2 : Odd (d + 2) := by rcases hodd with ⟨j, rfl⟩; exact ⟨j + 1, by omega⟩
        have hd2_ge3 : 3 ≤ d + 2 := Nat.le_trans hd (Nat.le_add_right d 2)
        have hg1 : 1 ≤ g + 1 := Nat.succ_le_succ (Nat.zero_le g)
        have hfuel : n - (d + 2) ≤ fuel := by
          have hsub : n - (d + 2) < n - d :=
            Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right (by decide))
          exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsub hle)
        obtain ⟨g', hg', hrec_yes, hrec_no⟩ :=
          ih (d + 2) (g + 1) hd2_ge3 hodd2 hlt2 hg1 hfuel
        have hstep' := hstep_next hhit hend
        have hiff : (∃ d', d ≤ d' ∧ Odd d' ∧ d' < n ∧ (d' ∣ n ∨ d' ∣ n + 1)) ↔
            (∃ d', d + 2 ≤ d' ∧ Odd d' ∧ d' < n ∧ (d' ∣ n ∨ d' ∣ n + 1)) := by
          constructor
          · rintro ⟨d', hge, hdo, hdlt, hdvd⟩
            have hne : d' ≠ d := fun heq => hndvd (heq ▸ hdvd)
            refine ⟨d', ?_, hdo, hdlt, hdvd⟩
            rcases hodd with ⟨j, rfl⟩; rcases hdo with ⟨t, rfl⟩
            have hlt' : 2 * j + 1 < 2 * t + 1 := Nat.lt_of_le_of_ne hge (Ne.symm hne)
            have hjt : j < t := by
              cases Nat.lt_or_ge j t with
              | inl h => exact h
              | inr h =>
                have := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1
                exact absurd (Nat.lt_of_lt_of_le hlt' this) (Nat.lt_irrefl _)
            exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hjt) 1
          · rintro ⟨d', hge, hdo, hdlt, hdvd⟩
            exact ⟨d', Nat.le_trans (Nat.le_add_right d 2) hge, hdo, hdlt, hdvd⟩
        exact ⟨g', hg',
          fun hex => hstep'.trans (hrec_yes (hiff.mp hex)),
          fun hno => hstep'.trans (hrec_no (fun h => hno (hiff.mpr h)))⟩

private theorem inv_round_not_fermat {m g r : ℕ} (hm : 2 ≤ m) (heven : Even m) (hg : 1 ≤ g)
    (_hr : 1 ≤ r)
    (hf : ∃ d', 3 ≤ d' ∧ Odd d' ∧ d' < m + 2 ∧ (d' ∣ m + 2 ∨ d' ∣ m + 2 + 1)) :
    ∃ g', 1 ≤ g' ∧ ReachPos (invCfg m g r) (invCfg (m + 2) g' r) := by
  have h1 := inv_to_outer3 (m := m) (g := g) (r := r) hm
  have hev_n : Even (m + 2) := by
    rcases heven with ⟨t, rfl⟩
    exact ⟨t + 1, by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]⟩
  have h4 : 4 ≤ m + 2 := Nat.add_le_add_right hm 2
  have h3lt : 3 < m + 2 := Nat.lt_of_lt_of_le (by decide : 3 < 4) h4
  obtain ⟨g', hg', hloop_yes, _⟩ := outer_loop (n := m + 2) (r := r) hev_n h4
    (m + 2) 3 g (Nat.le_refl 3) ⟨1, rfl⟩ h3lt hg (Nat.sub_le (m + 2) 3)
  exact ⟨g', hg', h1.trans_reach (hloop_yes hf)⟩

private theorem inv_round_fermat_step {m g r : ℕ} (hm : 2 ≤ m) (heven : Even m) (hg : 1 ≤ g)
    (hf : FermatCandidate (m + 2)) :
    ∃ g', 1 ≤ g' ∧ Reach (invCfg m g (r + 2)) (invCfg (m + 2) g' (r + 1)) := by
  have h1 := (inv_to_outer3 (m := m) (g := g) (r := r + 2) hm).toReach
  have hev_n : Even (m + 2) := by rcases heven with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
  obtain ⟨g', hg', _, hloop_no⟩ := outer_loop (n := m + 2) (r := r + 2) hev_n (by omega)
    (m + 2) 3 g (by omega) ⟨1, by omega⟩ (by omega) hg (by omega)
  have hno : ¬ ∃ d', 3 ≤ d' ∧ Odd d' ∧ d' < m + 2 ∧ (d' ∣ m + 2 ∨ d' ∣ m + 2 + 1) := by
    rintro ⟨d', hd3, hdo, hdlt, h0 | h1⟩
    · exact hf.2.2.1 d' hd3 hdo hdlt h0
    · exact hf.2.2.2 d' hd3 hdo hdlt h1
  exact ⟨g' + 2, by omega, h1.trans ((hloop_no hno).trans (done_advance (by omega)))⟩

private theorem inv_round_fermat_halt {m g : ℕ} (hm : 2 ≤ m) (heven : Even m) (hg : 1 ≤ g)
    (hf : FermatCandidate (m + 2)) :
    ∃ c, Reach (invCfg m g 1) c ∧ step M c = none := by
  have h1 := (inv_to_outer3 (m := m) (g := g) (r := 1) hm).toReach
  have hev_n : Even (m + 2) := by rcases heven with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
  obtain ⟨g', _, _, hloop_no⟩ := outer_loop (n := m + 2) (r := 1) hev_n (by omega)
    (m + 2) 3 g (by omega) ⟨1, by omega⟩ (by omega) hg (by omega)
  have hno : ¬ ∃ d', 3 ≤ d' ∧ Odd d' ∧ d' < m + 2 ∧ (d' ∣ m + 2 ∨ d' ∣ m + 2 + 1) := by
    rintro ⟨d', hd3, hdo, hdlt, h0 | h1⟩
    · exact hf.2.2.1 d' hd3 hdo hdlt h0
    · exact hf.2.2.2 d' hd3 hdo hdlt h1
  obtain ⟨c, hdh, hnone⟩ := done_halt (n := m + 2) (g := g')
  exact ⟨c, h1.trans ((hloop_no hno).trans hdh), hnone⟩

/-! ### Constructive skipping of `4, 16, 256, 65536` -/

private def hasBadOddDiv (n : ℕ) : Bool :=
  (List.range ((n - 2) / 2)).any fun k =>
    let d := 2 * k + 3
    n % d == 0 || (n + 1) % d == 0

private theorem hasBadOddDiv_iff {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    hasBadOddDiv n = true ↔ ∃ d, 3 ≤ d ∧ Odd d ∧ d < n ∧ (d ∣ n ∨ d ∣ n + 1) := by
  constructor
  · intro h; unfold hasBadOddDiv at h; rw [List.any_eq_true] at h
    obtain ⟨k, hk, hb⟩ := h; rw [List.mem_range] at hk
    refine ⟨2 * k + 3, by omega, ⟨k + 1, by omega⟩, by rcases heven with ⟨t, rfl⟩; omega, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with h0 | h1
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h1)
  · rintro ⟨d, hd3, hodd, hdlt, hdvd⟩
    unfold hasBadOddDiv; rw [List.any_eq_true]
    rcases hodd with ⟨j, rfl⟩
    refine ⟨j - 1, List.mem_range.mpr (by rcases heven with ⟨t, rfl⟩; omega), ?_⟩
    rw [show 2 * (j - 1) + 3 = 2 * j + 1 by omega]
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hdvd with h0 | h1
    · exact Or.inl (Nat.mod_eq_zero_of_dvd h0)
    · exact Or.inr (Nat.mod_eq_zero_of_dvd h1)

private theorem fermatCandidate_of_false {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (hf : hasBadOddDiv n = false) : FermatCandidate n := by
  refine ⟨hn, heven, ?_, ?_⟩
  · intro d hd3 hodd hdlt h0
    have := (hasBadOddDiv_iff hn heven).mpr ⟨d, hd3, hodd, hdlt, Or.inl h0⟩; simp_all
  · intro d hd3 hodd hdlt h1
    have := (hasBadOddDiv_iff hn heven).mpr ⟨d, hd3, hodd, hdlt, Or.inr h1⟩; simp_all

private theorem fermat_4 : FermatCandidate 4 :=
  fermatCandidate_of_false (by omega) ⟨2, by omega⟩ (by decide)

private theorem fermat_16 : FermatCandidate 16 :=
  fermatCandidate_of_false (by omega) ⟨8, by omega⟩ (by decide)

private theorem odd_dvd_of_dvd_two_mul {d x : ℕ} (hodd : Odd d) (hdvd : d ∣ 2 * x) : d ∣ x := by
  rcases hodd with ⟨j, rfl⟩
  rcases hdvd with ⟨q, hq⟩
  have hq_even : q % 2 = 0 := by
    have hmul : ((2 * j + 1) * q) % 2 = 0 := by rw [← hq]; omega
    rw [Nat.mul_mod, show (2 * j + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod] at hmul
    exact hmul
  refine ⟨q / 2, ?_⟩
  have hq2 : q = 2 * (q / 2) := by omega
  have h2 : 2 * x = 2 * ((2 * j + 1) * (q / 2)) := by
    calc 2 * x = (2 * j + 1) * q := hq
      _ = (2 * j + 1) * (2 * (q / 2)) := by conv_lhs => rw [hq2]
      _ = 2 * ((2 * j + 1) * (q / 2)) := Nat.mul_left_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2

theorem no_odd_dvd_two_pow : ∀ k d : ℕ, 3 ≤ d → Odd d → ¬ d ∣ 2 ^ k := by
  intro k; induction k with
  | zero =>
    intro d hd _ ⟨s, hs⟩
    cases s with
    | zero => simp at hs
    | succ s' => rw [Nat.pow_zero, Nat.mul_succ] at hs; omega
  | succ k ih =>
    intro d hd hodd hdvd
    rw [Nat.pow_succ, mul_comm] at hdvd
    exact ih d hd hodd (odd_dvd_of_dvd_two_mul hodd hdvd)

private def hasSmallOddFactor (n bound : ℕ) : Bool :=
  (List.range bound).any fun k => n % (2 * k + 3) == 0

private theorem no_odd_dvd_of_small {n bound d : ℕ} (_hn : 1 ≤ n)
    (hsq : n < (2 * bound + 3) * (2 * bound + 3)) (hodd_n : n % 2 = 1)
    (hchk : hasSmallOddFactor n bound = false)
    (hd3 : 3 ≤ d) (hodd : Odd d) (hdlt : d < n) : ¬ d ∣ n := by
  rintro ⟨q, hq⟩
  have hq3 : 3 ≤ q := by
    match q with
    | 0 => simp at hq; omega
    | 1 => simp at hq; omega
    | 2 =>
      have : n % 2 = 0 := by rw [hq, Nat.mul_mod_left]
      omega
    | q' + 3 => omega
  have hq_odd : Odd q := by
    refine ⟨q / 2, ?_⟩
    cases Nat.mod_two_eq_zero_or_one q with
    | inl he =>
      have : n % 2 = 0 := by rw [hq, Nat.mul_mod, he]; simp
      omega
    | inr ho => omega
  have hmin : (d < 2 * bound + 3) ∨ (q < 2 * bound + 3) := by
    cases Nat.lt_or_ge d (2 * bound + 3) with
    | inl h => exact Or.inl h
    | inr hdge =>
      cases Nat.lt_or_ge q (2 * bound + 3) with
      | inl h => exact Or.inr h
      | inr hqge =>
        have : (2 * bound + 3) * (2 * bound + 3) ≤ d * q := Nat.mul_le_mul hdge hqge
        omega
  have hcheck : ∀ m, 3 ≤ m → Odd m → m < 2 * bound + 3 → m ∣ n → False := by
    intro m hm3 ⟨j, hmj⟩ hmlt hmdvd
    have hk : j - 1 < bound := by omega
    have hm_eq : 2 * (j - 1) + 3 = m := by omega
    have hmem : hasSmallOddFactor n bound = true := by
      unfold hasSmallOddFactor
      rw [List.any_eq_true]
      exact ⟨j - 1, List.mem_range.mpr hk, by
        rw [hm_eq]; exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hmdvd)⟩
    rw [hchk] at hmem; cases hmem
  rcases hmin with hd_sm | hq_sm
  · exact hcheck d hd3 hodd hd_sm ⟨q, hq⟩
  · exact hcheck q hq3 hq_odd hq_sm ⟨d, by rw [hq, mul_comm]⟩

private theorem fermat_256 : FermatCandidate 256 :=
  ⟨by omega, ⟨128, by omega⟩,
    fun d hd3 hodd _ => no_odd_dvd_two_pow 8 d hd3 hodd,
    fun d hd3 hodd hdlt =>
      no_odd_dvd_of_small (n := 257) (bound := 7) (by omega) (by omega) (by omega)
        (by decide) hd3 hodd (by omega)⟩

private theorem fermat_65536 : FermatCandidate 65536 :=
  ⟨by omega, ⟨32768, by omega⟩,
    fun d hd3 hodd _ => no_odd_dvd_two_pow 16 d hd3 hodd,
    fun d hd3 hodd hdlt =>
      no_odd_dvd_of_small (n := 65537) (bound := 127) (by omega) (by omega) (by omega)
        (by decide) hd3 hodd (by omega)⟩

theorem exists_eq_two_pow_mul_odd_c :
    ∀ n, 1 ≤ n → ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases Nat.mod_two_eq_zero_or_one n with
    | inl hev =>
      obtain ⟨k, m, ho, hm⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, m, ho, ?_⟩
      have hdiv : n = 2 * (n / 2) := by omega
      rw [hdiv, hm, Nat.pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    | inr hodd =>
      exact ⟨0, n, ⟨n / 2, by omega⟩, by simp⟩

private theorem has_bad_odd_of_between {n : ℕ} (heven : Even n)
    (hno4 : n ≠ 4) (hno16 : n ≠ 16) (hno256 : n ≠ 256) (hno65536 : n ≠ 65536)
    (hlo : 4 ≤ n) (hhi : n ≤ 65536) :
    ∃ d, 3 ≤ d ∧ Odd d ∧ d < n ∧ (d ∣ n ∨ d ∣ n + 1) := by
  obtain ⟨k, m, hm_odd, hkm⟩ := exists_eq_two_pow_mul_odd_c n (by omega)
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero =>
      rw [Nat.pow_zero, one_mul] at hkm; rw [hkm] at heven
      rcases heven with ⟨q, hq⟩; rcases hm_odd with ⟨j, hj⟩; omega
    | succ k' => omega
  cases Nat.decEq m 1 with
  | isTrue hm1 =>
    have hnk : n = 2 ^ k := by rw [hkm, hm1, mul_one]
    have hk_ge2 : 2 ≤ k := by
      match k with
      | 0 => omega
      | 1 => rw [show 2 ^ 1 = 2 by rfl] at hnk; omega
      | k' + 2 => omega
    have hk_le16 : k ≤ 16 := by
      cases Nat.lt_or_ge k 17 with
      | inl h => omega
      | inr h =>
        have hpow : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h
        have h17 : 2 ^ 17 = 131072 := rfl
        omega
    have hk_ne2 : k ≠ 2 := fun h => by subst h; exact hno4 (by simpa using hnk)
    have hk_ne4 : k ≠ 4 := fun h => by subst h; exact hno16 (by simpa using hnk)
    have hk_ne8 : k ≠ 8 := fun h => by subst h; exact hno256 (by simpa using hnk)
    have hk_ne16 : k ≠ 16 := fun h => by subst h; exact hno65536 (by simpa using hnk)
    have hk_cases : k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
        k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨3, by rw [hnk]; rfl⟩⟩
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨11, by rw [hnk]; rfl⟩⟩
    · exact ⟨5, by omega, ⟨2, by omega⟩, by omega, Or.inr ⟨13, by rw [hnk]; rfl⟩⟩
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨43, by rw [hnk]; rfl⟩⟩
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨171, by rw [hnk]; rfl⟩⟩
    · exact ⟨5, by omega, ⟨2, by omega⟩, by omega, Or.inr ⟨205, by rw [hnk]; rfl⟩⟩
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨683, by rw [hnk]; rfl⟩⟩
    · exact ⟨17, by omega, ⟨8, by omega⟩, by omega, Or.inr ⟨241, by rw [hnk]; rfl⟩⟩
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨2731, by rw [hnk]; rfl⟩⟩
    · exact ⟨5, by omega, ⟨2, by omega⟩, by omega, Or.inr ⟨3277, by rw [hnk]; rfl⟩⟩
    · exact ⟨3, by omega, ⟨1, by omega⟩, by omega, Or.inr ⟨10923, by rw [hnk]; rfl⟩⟩
  | isFalse hm1 =>
    have hm3 : 3 ≤ m := by rcases hm_odd with ⟨j, rfl⟩; omega
    have hlt : m < n := by
      rw [hkm]
      have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
      exact calc m = 1 * m := (one_mul m).symm
        _ < 2 ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact ⟨m, hm3, hm_odd, hlt, Or.inl ⟨2 ^ k, by rw [hkm, mul_comm]⟩⟩

private theorem skip_range_prop {r : ℕ} (hr : 1 ≤ r) :
    ∀ steps a g, 1 ≤ a → 1 ≤ g →
      (∀ i < steps, ∃ d, 3 ≤ d ∧ Odd d ∧ d < 2 * (a + i) + 2 ∧
        (d ∣ 2 * (a + i) + 2 ∨ d ∣ 2 * (a + i) + 2 + 1)) →
      ∃ g', 1 ≤ g' ∧ Reach (invCfg (2 * a) g r) (invCfg (2 * (a + steps)) g' r) := by
  intro steps; induction steps with
  | zero => intro a g _ hg _; exact ⟨g, hg, by simpa using Reach.refl _⟩
  | succ steps ih =>
    intro a g ha hg hall
    have h2a : 2 ≤ 2 * a := Nat.mul_le_mul_left 2 ha
    obtain ⟨g1, hg1, h1⟩ := inv_round_not_fermat (m := 2 * a) (g := g) (r := r)
      h2a ⟨a, Nat.two_mul a⟩ hg hr (hall 0 (Nat.zero_lt_succ steps))
    have hrec_all : ∀ i < steps, ∃ d, 3 ≤ d ∧ Odd d ∧ d < 2 * (a + 1 + i) + 2 ∧
        (d ∣ 2 * (a + 1 + i) + 2 ∨ d ∣ 2 * (a + 1 + i) + 2 + 1) := fun i hi => by
      have h := hall (i + 1) (Nat.succ_lt_succ hi)
      have heq : 2 * (a + 1 + i) + 2 = 2 * (a + (i + 1)) + 2 := by
        rw [Nat.add_assoc a 1 i, Nat.add_comm 1 i]
      rwa [heq]
    obtain ⟨g2, hg2, h2⟩ := ih (a + 1) g1 (Nat.le_trans ha (Nat.le_add_right a 1)) hg1 hrec_all
    have heq2 : 2 * (a + 1 + steps) = 2 * (a + (steps + 1)) := by
      rw [Nat.add_assoc a 1 steps, Nat.add_comm 1 steps]
    rw [heq2] at h2
    exact ⟨g2, hg2, h1.toReach.trans h2⟩

private theorem reach_65536 : ∃ g, 1 ≤ g ∧ Reach ⟨0, default⟩ (invCfg 65536 g 1) := by
  obtain ⟨g1, hg1, h1⟩ := inv_round_fermat_step (m := 2) (g := 1) (r := 3)
    (by omega) ⟨1, by omega⟩ (by omega) fermat_4
  obtain ⟨g2, hg2, h2⟩ := skip_range_prop (r := 4) (by omega) 5 2 g1 (by omega) hg1
    (fun i hi => has_bad_odd_of_between ⟨2 + i + 1, by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨g3, hg3, h3⟩ := inv_round_fermat_step (m := 14) (g := g2) (r := 2)
    (by omega) ⟨7, by omega⟩ hg2 fermat_16
  obtain ⟨g4, hg4, h4⟩ := skip_range_prop (r := 3) (by omega) 119 8 g3 (by omega) hg3
    (fun i hi => has_bad_odd_of_between ⟨8 + i + 1, by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨g5, hg5, h5⟩ := inv_round_fermat_step (m := 254) (g := g4) (r := 1)
    (by omega) ⟨127, by omega⟩ hg4 fermat_256
  obtain ⟨g6, hg6, h6⟩ := skip_range_prop (r := 2) (by omega) 32639 128 g5 (by omega) hg5
    (fun i hi => has_bad_odd_of_between ⟨128 + i + 1, by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨g7, hg7, h7⟩ := inv_round_fermat_step (m := 65534) (g := g6) (r := 0)
    (by omega) ⟨32767, by omega⟩ hg6 fermat_65536
  exact ⟨g7, hg7,
    boot_16.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))))⟩

private theorem nSteps_det_sub {a b c : Cfg 21 2} {s t : ℕ}
    (hs : nSteps M s a = some c) (hc : step M c = none) (ht : nSteps M t a = some b) :
    t ≤ s ∧ nSteps M (s - t) b = some c := by
  by_cases hle : t ≤ s
  · refine ⟨hle, ?_⟩
    rw [show s = t + (s - t) by omega, ErdosTernary15.nSteps_add, ht] at hs
    exact hs
  · exfalso
    rw [show t = s + (t - s) by omega, ErdosTernary15.nSteps_add, hs] at ht
    obtain ⟨k, hk⟩ : ∃ k, t - s = k + 1 := ⟨t - s - 1, by omega⟩
    rw [hk] at ht
    dsimp only [Option.bind] at ht
    rw [nSteps_succ, hc] at ht; cases ht

private theorem inv_r1_halts_iff :
    ∀ m g, 2 ≤ m → Even m → 1 ≤ g →
      ((eval (step M) (invCfg m g 1)).Dom ↔ ∃ k : ℕ, FermatCandidate (m + 2 + 2 * k)) := by
  intro m g hm heven hg
  constructor
  · intro hdom
    let c := (eval (step M) (invCfg m g 1)).get hdom
    have hmem : c ∈ eval (step M) (invCfg m g 1) := Part.get_mem hdom
    obtain ⟨hreach, hhalt⟩ := mem_eval'.mp hmem
    obtain ⟨s, hs⟩ := reaches_imp_nSteps hreach
    have aux : ∀ s, ∀ m g c, 2 ≤ m → Even m → 1 ≤ g →
        nSteps M s (invCfg m g 1) = some c → step M c = none →
        ∃ k : ℕ, FermatCandidate (m + 2 + 2 * k) := by
      intro s; induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro m g c hm hev hg hs hc
        have hm4 : 4 ≤ m + 2 := Nat.add_le_add_right hm 2
        have hm2' : 2 ≤ m + 2 := Nat.le_trans hm (Nat.le_add_right m 2)
        have hev_n : Even (m + 2) := by
          rcases hev with ⟨t, rfl⟩
          exact ⟨t + 1, by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]⟩
        cases hb : hasBadOddDiv (m + 2) with
        | false =>
          exact ⟨0, by simpa using fermatCandidate_of_false hm4 hev_n hb⟩
        | true =>
          have hbad := (hasBadOddDiv_iff hm4 hev_n).mp hb
          obtain ⟨g', hg', t, ht_pos, ht⟩ :=
            inv_round_not_fermat (r := 1) hm hev hg (Nat.le_refl 1) hbad
          obtain ⟨hle, hrem⟩ := nSteps_det_sub hs hc ht
          have hs_pos : 0 < s := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one ht_pos) hle
          have hlt_s : s - t < s := Nat.sub_lt hs_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one ht_pos)
          obtain ⟨k, hk⟩ := ih (s - t) hlt_s (m + 2) g' c hm2' hev_n hg' hrem hc
          have heq : m + 2 + 2 + 2 * k = m + 2 + 2 * (k + 1) := by
            rw [Nat.mul_succ, Nat.add_assoc (m + 2) 2 (2 * k), Nat.add_comm 2 (2 * k),
              ← Nat.add_assoc (m + 2)]
          exact ⟨k + 1, by rwa [heq] at hk⟩
    exact aux s m g c hm heven hg hs hhalt
  · rintro ⟨k, hk⟩
    induction k generalizing m g with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hk
      obtain ⟨c, hreach, hhalt⟩ := inv_round_fermat_halt hm heven hg hk
      have hdom_c : (eval (step M) c).Dom :=
        Part.dom_iff_mem.mpr ⟨c, mem_eval'.mpr ⟨Relation.ReflTransGen.refl, hhalt⟩⟩
      exact hreach.eval_dom.mpr hdom_c
    | succ k ih =>
      have hm4 : 4 ≤ m + 2 := Nat.add_le_add_right hm 2
      have hm2' : 2 ≤ m + 2 := Nat.le_trans hm (Nat.le_add_right m 2)
      have hev_n : Even (m + 2) := by
        rcases heven with ⟨t, rfl⟩
        exact ⟨t + 1, by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]⟩
      cases hb : hasBadOddDiv (m + 2) with
      | false =>
        have hf := fermatCandidate_of_false hm4 hev_n hb
        obtain ⟨c, hreach, hhalt⟩ := inv_round_fermat_halt hm heven hg hf
        have hdom_c : (eval (step M) c).Dom :=
          Part.dom_iff_mem.mpr ⟨c, mem_eval'.mpr ⟨Relation.ReflTransGen.refl, hhalt⟩⟩
        exact hreach.eval_dom.mpr hdom_c
      | true =>
        have hbad := (hasBadOddDiv_iff hm4 hev_n).mp hb
        obtain ⟨g', hg', h1⟩ :=
          inv_round_not_fermat (r := 1) hm heven hg (Nat.le_refl 1) hbad
        have heq : m + 2 + 2 + 2 * k = m + 2 + 2 * (k + 1) := by
          rw [Nat.mul_succ, Nat.add_assoc (m + 2) 2 (2 * k), Nat.add_comm 2 (2 * k),
            ← Nat.add_assoc (m + 2)]
        have h2 := ih (m + 2) g' hm2' hev_n hg' (by rwa [heq])
        exact h1.toReach.eval_dom.mpr h2

theorem halts_fermat21_iff :
    ConjectureMachines.Halts M ↔ ∃ n : ℕ, 65536 < n ∧ FermatCandidate n := by
  obtain ⟨g, hg, h65536⟩ := reach_65536
  change (eval (step M) ⟨0, default⟩).Dom ↔ _
  rw [h65536.eval_dom, inv_r1_halts_iff 65536 g (by omega) ⟨32768, by omega⟩ hg]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨65536 + 2 + 2 * k, by omega, hk⟩
  · rintro ⟨n, hn, hf⟩
    rcases hf.2.1 with ⟨t, rfl⟩
    refine ⟨t - 32769, ?_⟩
    rwa [show 65536 + 2 + 2 * (t - 32769) = t + t by omega]

end ConjectureMachines.Fermat21
