/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Reach

/-!
# The loops of the register program inside a model of PA

Transfers, the pairing walk, the triangular accumulation, the multiplication by four and the
comparison, each by an induction inside the model on the driving register.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N)

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M

/-! ## Pairing in the model, in the convention of the machine -/

/-- `C a b = tri (a + b) + b`. -/
noncomputable def CA (a b : PAM M) : PAM M := mPair b a

noncomputable def UA (z : PAM M) : PAM M × PAM M := ((mUnpair z).2, (mUnpair z).1)

noncomputable def triA (n : PAM M) : PAM M := mPair 0 n

theorem UA_CA (a b : PAM M) : UA (CA a b) = (a, b) := by
  unfold UA CA
  rw [mUnpair_mPair]

theorem CA_UA (z : PAM M) : CA (UA z).1 (UA z).2 = z := mPair_mUnpair z

theorem two_mul_CA (a b : PAM M) : 2 * CA a b = 2 * b + (a + b) * (a + b + 1) := by
  unfold CA
  rw [two_mul_mPair]
  ring

theorem two_mul_triA (n : PAM M) : 2 * triA n = n * (n + 1) := by
  unfold triA
  rw [two_mul_mPair]
  ring

theorem triA_zero : triA (0 : PAM M) = 0 := mPair_zero_zero

theorem triA_succ (n : PAM M) : triA (n + 1) = triA n + n + 1 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_triA, show 2 * (triA n + n + 1) = 2 * triA n + 2 * n + 2 by ring, two_mul_triA]
  ring

theorem CA_eq (a b : PAM M) : CA a b = triA (a + b) + b := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_CA, show 2 * (triA (a + b) + b) = 2 * triA (a + b) + 2 * b by ring, two_mul_triA]
  ring

theorem CA_succ_pos (x y : PAM M) : CA (x + 1) y + 1 = CA x (y + 1) := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [mul_add, two_mul_CA, two_mul_CA]
  ring

theorem CA_zero_succ (y : PAM M) : CA 0 y + 1 = CA (y + 1) 0 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [mul_add, two_mul_CA, two_mul_CA]
  ring

theorem CA_zero_zero : CA (0 : PAM M) 0 = 0 := mPair_zero_zero

theorem paFun_CA {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => CA (f xs) (g xs)) := paFun_mPair hg hf

theorem paFun_UA1 {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => (UA (f xs)).1) := paFun_mUnpair_snd hf

theorem paFun_UA2 {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => (UA (f xs)).2) := paFun_mUnpair_fst hf

theorem paFun_triA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => triA (f xs)) := paFun_mPair (paFun_const 0) hf

/-! ## Tactics -/

/-- Equality of register files built from updates. -/
macro "regeq" : tactic =>
  `(tactic|
    (funext k
     simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
     split_ifs <;>
       (first
         | rfl
         | ring1
         | (exfalso; simp_all; done)
         | (simp_all; done)
         | (simp_all; ring1))))

/-- Equality of explicit register files. -/
macro "mk8eq" : tactic =>
  `(tactic| (funext k; cases k <;> simp [mk8, Function.update_apply] <;> (try ring1)))

/-- Definability of an arithmetic expression in the arguments. -/
macro "pafun" : tactic =>
  `(tactic| repeat
      (first
        | exact paFun_proj _
        | exact paFun_const _
        | apply paFun_CA
        | apply paFun_UA1
        | apply paFun_UA2
        | apply paFun_triA
        | apply paFun_add
        | apply paFun_mul))

/-- Definability of a register file built from updates. -/
macro "regfun" : tactic =>
  `(tactic| (intro r; simp only [Function.update_apply]; split_ifs <;> pafun))

omit [PAModel M] in
theorem R.from {t : ℕ × (Reg → PAM M)} {n : ℕ} {ρ ρ' : Reg → PAM M} (h : R (n, ρ') t)
    (e : ρ = ρ') : R (n, ρ) t := e ▸ h

/-! ## Clearing and transfers -/

/-- `a: dec r z a` clears `r`. -/
theorem clear {a z : ℕ} {r : Reg} (h : z157N a = .dec r z a) (ρ : Reg → PAM M) :
    R (a, ρ) (z, Function.update ρ r 0) := by
  have key : ∀ v : PAM M, R (a, Function.update ρ r v) (z, Function.update ρ r 0) := by
    refine ind1 (P := fun v => R (a, Function.update ρ r v) (z, Function.update ρ r 0)) ?_ ?_ ?_
    · exact paDef_R a z (f := fun r' xs => Function.update ρ r (xs 0) r')
        (g := fun r' _ => Function.update ρ r 0 r') (by regfun) (by regfun)
    · exact R.of_step (step_dec_zero h (by simp))
    · intro v ih
      have s1 := step_dec_succ h (ρ := Function.update ρ r (v + 1)) (v := v) (by simp)
      rw [Function.update_idem] at s1
      exact (R.of_step s1).trans ih
  have := key (ρ r)
  rwa [Function.update_eq_self] at this

/-- `a: dec r1 z b; b: inc r2 a` moves `r1` into `r2`. -/
theorem xferV {a b z : ℕ} {r1 r2 : Reg} (ha : z157N a = .dec r1 z b)
    (hb : z157N b = .inc r2 a) (hne : r1 ≠ r2) (ρ : Reg → PAM M) :
    ∀ v c : PAM M, R (a, Function.update (Function.update ρ r1 v) r2 c)
      (z, Function.update (Function.update ρ r1 0) r2 (c + v)) := by
  refine ind1 (P := fun v => ∀ c, R (a, Function.update (Function.update ρ r1 v) r2 c)
    (z, Function.update (Function.update ρ r1 0) r2 (c + v))) ?_ ?_ ?_
  · refine paDef1_all ?_
    exact paDef_R a z
      (f := fun r xs => Function.update (Function.update ρ r1 (xs 0)) r2 (xs 1) r)
      (g := fun r xs => Function.update (Function.update ρ r1 0) r2 (xs 1 + xs 0) r)
      (by regfun) (by regfun)
  · intro c
    have s := step_dec_zero ha (ρ := Function.update (Function.update ρ r1 0) r2 c)
      (by simp [hne])
    exact (R.of_step s).to (by rw [add_zero])
  · intro v ih c
    have s1 := step_dec_succ ha (ρ := Function.update (Function.update ρ r1 (v + 1)) r2 c)
      (v := v) (by simp [hne])
    have s2 := step_inc hb
      (Function.update (Function.update (Function.update ρ r1 (v + 1)) r2 c) r1 v)
    refine ((R.of_step s1).trans ((R.of_step s2).trans ((ih (c + 1)).from ?_))).to ?_
    · regeq
    · regeq

theorem xfer {a b z : ℕ} {r1 r2 : Reg} (ha : z157N a = .dec r1 z b)
    (hb : z157N b = .inc r2 a) (hne : r1 ≠ r2) {ρ : Reg → PAM M} {v c : PAM M}
    (h1 : ρ r1 = v) (h2 : ρ r2 = c) :
    R (a, ρ) (z, Function.update (Function.update ρ r1 0) r2 (c + v)) := by
  refine (xferV ha hb hne ρ v c).from ?_
  subst h1 h2
  regeq

/-- Two targets. -/
theorem xfer2V {a b c z : ℕ} {r1 r2 r3 : Reg} (ha : z157N a = .dec r1 z b)
    (hb : z157N b = .inc r2 c) (hc : z157N c = .inc r3 a) (h12 : r1 ≠ r2) (h13 : r1 ≠ r3)
    (h23 : r2 ≠ r3) (ρ : Reg → PAM M) :
    ∀ v c2 c3 : PAM M,
      R (a, Function.update (Function.update (Function.update ρ r1 v) r2 c2) r3 c3)
        (z, Function.update (Function.update (Function.update ρ r1 0) r2 (c2 + v)) r3
          (c3 + v)) := by
  refine ind1 (P := fun v => ∀ c2 c3,
    R (a, Function.update (Function.update (Function.update ρ r1 v) r2 c2) r3 c3)
      (z, Function.update (Function.update (Function.update ρ r1 0) r2 (c2 + v)) r3
        (c3 + v))) ?_ ?_ ?_
  · refine paDef1_all2 ?_
    exact paDef_R a z
      (f := fun r xs => Function.update (Function.update (Function.update ρ r1 (xs 0)) r2
        (xs 1)) r3 (xs 2) r)
      (g := fun r xs => Function.update (Function.update (Function.update ρ r1 0) r2
        (xs 1 + xs 0)) r3 (xs 2 + xs 0) r)
      (by regfun) (by regfun)
  · intro c2 c3
    have s := step_dec_zero ha
      (ρ := Function.update (Function.update (Function.update ρ r1 0) r2 c2) r3 c3)
      (by simp [h12, h13])
    exact (R.of_step s).to (by rw [add_zero, add_zero])
  · intro v ih c2 c3
    have s1 := step_dec_succ ha
      (ρ := Function.update (Function.update (Function.update ρ r1 (v + 1)) r2 c2) r3 c3)
      (v := v) (by simp [h12, h13])
    have s2 := step_inc hb (Function.update (Function.update (Function.update
      (Function.update ρ r1 (v + 1)) r2 c2) r3 c3) r1 v)
    have s3 := step_inc hc (Function.update (Function.update (Function.update (Function.update
      (Function.update ρ r1 (v + 1)) r2 c2) r3 c3) r1 v) r2 (c2 + 1))
    refine ((R.of_step s1).trans (((R.of_step s2).to ?_).trans
      ((R.of_step s3).trans ((ih (c2 + 1) (c3 + 1)).from ?_)))).to ?_
    · regeq
    · regeq
    · regeq

theorem xfer2 {a b c z : ℕ} {r1 r2 r3 : Reg} (ha : z157N a = .dec r1 z b)
    (hb : z157N b = .inc r2 c) (hc : z157N c = .inc r3 a) (h12 : r1 ≠ r2) (h13 : r1 ≠ r3)
    (h23 : r2 ≠ r3) {ρ : Reg → PAM M} {v c2 c3 : PAM M} (h1 : ρ r1 = v) (h2 : ρ r2 = c2)
    (h3 : ρ r3 = c3) :
    R (a, ρ) (z, Function.update (Function.update (Function.update ρ r1 0) r2 (c2 + v)) r3
      (c3 + v)) := by
  refine (xfer2V ha hb hc h12 h13 h23 ρ v c2 c3).from ?_
  subst h1 h2 h3
  regeq

/-- Three targets. -/
theorem xfer3V {a b c e z : ℕ} {r1 r2 r3 r4 : Reg} (ha : z157N a = .dec r1 z b)
    (hb : z157N b = .inc r2 c) (hc : z157N c = .inc r3 e) (he : z157N e = .inc r4 a)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h23 : r2 ≠ r3) (h24 : r2 ≠ r4)
    (h34 : r3 ≠ r4) (ρ : Reg → PAM M) :
    ∀ v c2 c3 c4 : PAM M,
      R (a, Function.update (Function.update (Function.update (Function.update ρ r1 v) r2 c2)
          r3 c3) r4 c4)
        (z, Function.update (Function.update (Function.update (Function.update ρ r1 0) r2
          (c2 + v)) r3 (c3 + v)) r4 (c4 + v)) := by
  refine ind1 (P := fun v => ∀ c2 c3 c4,
    R (a, Function.update (Function.update (Function.update (Function.update ρ r1 v) r2 c2)
        r3 c3) r4 c4)
      (z, Function.update (Function.update (Function.update (Function.update ρ r1 0) r2
        (c2 + v)) r3 (c3 + v)) r4 (c4 + v))) ?_ ?_ ?_
  · refine paDef1_all3 ?_
    exact paDef_R a z
      (f := fun r xs => Function.update (Function.update (Function.update (Function.update ρ r1
        (xs 0)) r2 (xs 1)) r3 (xs 2)) r4 (xs 3) r)
      (g := fun r xs => Function.update (Function.update (Function.update (Function.update ρ r1
        0) r2 (xs 1 + xs 0)) r3 (xs 2 + xs 0)) r4 (xs 3 + xs 0) r)
      (by regfun) (by regfun)
  · intro c2 c3 c4
    have s := step_dec_zero ha
      (ρ := Function.update (Function.update (Function.update (Function.update ρ r1 0) r2 c2)
        r3 c3) r4 c4)
      (by simp [h12, h13, h14])
    exact (R.of_step s).to (by rw [add_zero, add_zero, add_zero])
  · intro v ih c2 c3 c4
    have s1 := step_dec_succ ha
      (ρ := Function.update (Function.update (Function.update (Function.update ρ r1 (v + 1)) r2
        c2) r3 c3) r4 c4)
      (v := v) (by simp [h12, h13, h14])
    have s2 := step_inc hb (Function.update (Function.update (Function.update (Function.update
      (Function.update ρ r1 (v + 1)) r2 c2) r3 c3) r4 c4) r1 v)
    have s3 := step_inc hc (Function.update (Function.update (Function.update (Function.update
      (Function.update ρ r1 v) r2 (c2 + 1)) r3 c3) r4 c4) r1 v)
    have s4 := step_inc he (Function.update (Function.update (Function.update (Function.update
      (Function.update ρ r1 v) r2 (c2 + 1)) r3 (c3 + 1)) r4 c4) r1 v)
    refine ((R.of_step s1).trans (((R.of_step s2).to ?_).trans (((R.of_step s3).to ?_).trans
      ((R.of_step s4).trans ((ih (c2 + 1) (c3 + 1) (c4 + 1)).from ?_))))).to ?_
    · regeq
    · regeq
    · regeq
    · regeq

theorem xfer3 {a b c e z : ℕ} {r1 r2 r3 r4 : Reg} (ha : z157N a = .dec r1 z b)
    (hb : z157N b = .inc r2 c) (hc : z157N c = .inc r3 e) (he : z157N e = .inc r4 a)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h23 : r2 ≠ r3) (h24 : r2 ≠ r4)
    (h34 : r3 ≠ r4) {ρ : Reg → PAM M} {v c2 c3 c4 : PAM M} (h1 : ρ r1 = v) (h2 : ρ r2 = c2)
    (h3 : ρ r3 = c3) (h4 : ρ r4 = c4) :
    R (a, ρ) (z, Function.update (Function.update (Function.update (Function.update ρ r1 0) r2
      (c2 + v)) r3 (c3 + v)) r4 (c4 + v)) := by
  refine (xfer3V ha hb hc he h12 h13 h14 h23 h24 h34 ρ v c2 c3 c4).from ?_
  subst h1 h2 h3 h4
  regeq

/-! ## The pairing walk -/

/-- The six-site pairing walk driven by register `s`: the pair `(X, Y)` advances `s` places. -/
theorem walkV {a a1 a2 a3 a4 a5 e : ℕ} {s : Reg}
    (h0 : z157N a = .dec s e a1) (h1 : z157N a1 = .dec .X a3 a2) (h2 : z157N a2 = .inc .Y a)
    (h3 : z157N a3 = .dec .Y a5 a4) (h4 : z157N a4 = .inc .X a3) (h5 : z157N a5 = .inc .X a)
    (hsX : s ≠ .X) (hsY : s ≠ .Y) (ρ : Reg → PAM M) :
    ∀ n i j : PAM M,
      R (a, Function.update (Function.update (Function.update ρ s n) .X i) .Y j)
        (e, Function.update (Function.update (Function.update ρ s 0) .X (UA (CA i j + n)).1) .Y
          (UA (CA i j + n)).2) := by
  refine ind1 (P := fun n => ∀ i j,
    R (a, Function.update (Function.update (Function.update ρ s n) .X i) .Y j)
      (e, Function.update (Function.update (Function.update ρ s 0) .X (UA (CA i j + n)).1) .Y
        (UA (CA i j + n)).2)) ?_ ?_ ?_
  · refine paDef1_all2 ?_
    exact paDef_R a e
      (f := fun r xs => Function.update (Function.update (Function.update ρ s (xs 0)) .X (xs 1))
        .Y (xs 2) r)
      (g := fun r xs => Function.update (Function.update (Function.update ρ s 0) .X
        (UA (CA (xs 1) (xs 2) + xs 0)).1) .Y (UA (CA (xs 1) (xs 2) + xs 0)).2 r)
      (by regfun) (by regfun)
  · intro i j
    have s0 := step_dec_zero h0
      (ρ := Function.update (Function.update (Function.update ρ s 0) .X i) .Y j)
      (by simp [hsX, hsY])
    refine (R.of_step s0).to ?_
    rw [add_zero, UA_CA]
  · intro n ih i j
    have s0 := step_dec_succ h0
      (ρ := Function.update (Function.update (Function.update ρ s (n + 1)) .X i) .Y j)
      (v := n) (by simp [hsX, hsY])
    rcases eq_zero_or_exists_succ i with rfl | ⟨i', rfl⟩
    · have s1 := step_dec_zero h1
        (ρ := Function.update (Function.update (Function.update (Function.update ρ s (n + 1)) .X
          0) .Y j) s n)
        (by simp [hsX.symm])
      have s2 := xfer h3 h4 (by decide : Reg.Y ≠ Reg.X)
        (ρ := Function.update (Function.update (Function.update (Function.update ρ s (n + 1)) .X
          0) .Y j) s n) (v := j) (c := 0)
        (by simp [hsY.symm])
        (by simp [hsX.symm])
      have s3 := step_inc h5 (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update ρ s (n + 1)) .X 0) .Y j) s n) .Y 0) .X (0 + j))
      have e : CA 0 j + (n + 1) = CA (j + 1) 0 + n := by
        rw [← CA_zero_succ]
        ring
      rw [e]
      refine (R.of_step s0).trans ((R.of_step s1).trans (s2.trans ((R.of_step s3).trans
        ((ih (j + 1) 0).from ?_))))
      regeq
    · have s1 := step_dec_succ h1
        (ρ := Function.update (Function.update (Function.update (Function.update ρ s (n + 1)) .X
          (i' + 1)) .Y j) s n) (v := i')
        (by simp [hsX.symm])
      have s2 := step_inc h2 (Function.update (Function.update (Function.update (Function.update
        (Function.update ρ s (n + 1)) .X (i' + 1)) .Y j) s n) .X i')
      have e : CA (i' + 1) j + (n + 1) = CA i' (j + 1) + n := by
        rw [← CA_succ_pos]
        ring
      rw [e]
      refine (R.of_step s0).trans ((R.of_step s1).trans ((R.of_step s2).trans
        ((ih i' (j + 1)).from ?_)))
      regeq

theorem walk {a a1 a2 a3 a4 a5 e : ℕ} {s : Reg}
    (h0 : z157N a = .dec s e a1) (h1 : z157N a1 = .dec .X a3 a2) (h2 : z157N a2 = .inc .Y a)
    (h3 : z157N a3 = .dec .Y a5 a4) (h4 : z157N a4 = .inc .X a3) (h5 : z157N a5 = .inc .X a)
    (hsX : s ≠ .X) (hsY : s ≠ .Y) {ρ : Reg → PAM M} {n i j : PAM M} (hs : ρ s = n)
    (hx : ρ .X = i) (hy : ρ .Y = j) :
    R (a, ρ) (e, Function.update (Function.update (Function.update ρ s 0) .X
      (UA (CA i j + n)).1) .Y (UA (CA i j + n)).2) := by
  refine (walkV h0 h1 h2 h3 h4 h5 hsX hsY ρ n i j).from ?_
  subst hs hx hy
  regeq

/-! ## Triangular accumulation -/

/-- From the test of `X` with `T = 0`: `c += tri X`, clearing `X`. -/
theorem triQ1 {q0 q1 q2 q3 q4 q5 e : ℕ} {c : Reg}
    (h0 : z157N q0 = .inc .T q1) (h1 : z157N q1 = .dec .X q3 q2) (h2 : z157N q2 = .inc c q0)
    (h3 : z157N q3 = .dec .T q5 q4) (h4 : z157N q4 = .inc .X q3) (h5 : z157N q5 = .dec .X e q1)
    (hcT : c ≠ .T) (hcX : c ≠ .X) (ρ : Reg → PAM M) :
    ∀ m v : PAM M,
      R (q1, Function.update (Function.update (Function.update ρ .T 0) .X m) c v)
        (e, Function.update (Function.update (Function.update ρ .T 0) .X 0) c (v + triA m)) := by
  have pre : ∀ m v : PAM M,
      R (q1, Function.update (Function.update (Function.update ρ .T 0) .X m) c v)
        (q5, Function.update (Function.update (Function.update ρ .T 0) .X m) c (v + m)) := by
    intro m v
    have s1 := xfer2 h1 h2 h0 hcX.symm (by decide : Reg.X ≠ Reg.T) hcT
      (ρ := Function.update (Function.update (Function.update ρ .T 0) .X m) c v)
      (v := m) (c2 := v) (c3 := 0)
      (by simp [hcX.symm])
      (by simp)
      (by simp [hcT.symm])
    have s2 := xfer h3 h4 (by decide : Reg.T ≠ Reg.X)
      (ρ := Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update ρ .T 0) .X m) c v) .X 0) c (v + m)) .T (0 + m))
      (v := 0 + m) (c := 0)
      (by simp)
      (by simp [hcX.symm])
    refine s1.trans (s2.to ?_)
    regeq
  refine ind1 (P := fun m => ∀ v,
    R (q1, Function.update (Function.update (Function.update ρ .T 0) .X m) c v)
      (e, Function.update (Function.update (Function.update ρ .T 0) .X 0) c (v + triA m)))
    ?_ ?_ ?_
  · refine paDef1_all ?_
    exact paDef_R q1 e
      (f := fun r xs => Function.update (Function.update (Function.update ρ .T 0) .X (xs 0)) c
        (xs 1) r)
      (g := fun r xs => Function.update (Function.update (Function.update ρ .T 0) .X 0) c
        (xs 1 + triA (xs 0)) r)
      (by regfun) (by regfun)
  · intro v
    have s := step_dec_zero h5
      (ρ := Function.update (Function.update (Function.update ρ .T 0) .X 0) c (v + 0))
      (by simp [hcX.symm])
    refine (pre 0 v).trans ((R.of_step s).to ?_)
    rw [triA_zero]
  · intro m ih v
    have s := step_dec_succ h5
      (ρ := Function.update (Function.update (Function.update ρ .T 0) .X (m + 1)) c
        (v + (m + 1))) (v := m)
      (by simp [hcX.symm])
    refine ((pre (m + 1) v).trans ((R.of_step s).trans ((ih (v + (m + 1))).from ?_))).to ?_
    · regeq
    · rw [triA_succ]
      regeq

/-- Triangular accumulation: `c += X + tri (T + X)`, clearing `T` and `X`. -/
theorem triLoop {q0 q1 q2 q3 q4 q5 e : ℕ} {c : Reg}
    (h0 : z157N q0 = .inc .T q1) (h1 : z157N q1 = .dec .X q3 q2) (h2 : z157N q2 = .inc c q0)
    (h3 : z157N q3 = .dec .T q5 q4) (h4 : z157N q4 = .inc .X q3) (h5 : z157N q5 = .dec .X e q1)
    (hcT : c ≠ .T) (hcX : c ≠ .X) {ρ : Reg → PAM M} {t x v : PAM M} (hT : ρ .T = t)
    (hX : ρ .X = x) (hc : ρ c = v) :
    R (q0, ρ) (e, Function.update (Function.update (Function.update ρ .T 0) .X 0) c
      (v + x + triA (t + x))) := by
  have s0 := step_inc h0 ρ
  have s1 := xfer2 h1 h2 h0 hcX.symm (by decide : Reg.X ≠ Reg.T) hcT
    (ρ := Function.update ρ .T (ρ .T + 1)) (v := x) (c2 := v) (c3 := t + 1)
    (by simp [hX])
    (by simp [hcT, hc])
    (by simp [hT])
  have s2 := xfer h3 h4 (by decide : Reg.T ≠ Reg.X)
    (ρ := Function.update (Function.update (Function.update (Function.update ρ .T (ρ .T + 1)) .X
      0) c (v + x)) .T (t + 1 + x)) (v := t + 1 + x) (c := 0)
    (by simp)
    (by simp [hcX.symm])
  have s3 := step_dec_succ h5
    (ρ := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update ρ .T (ρ .T + 1)) .X 0) c (v + x)) .T (t + 1 + x)) .T 0) .X
      (0 + (t + 1 + x))) (v := t + x)
    (by simp; ring)
  have s4 := triQ1 h0 h1 h2 h3 h4 h5 hcT hcX ρ (t + x) (v + x)
  refine (R.of_step s0).trans (s1.trans (s2.trans ((R.of_step s3).trans (s4.from ?_))))
  regeq

/-! ## Multiplication by four -/

/-- `T += 4 * (Y + 1)`, clearing `Y`. -/
theorem mul4V {m0 m1 m2 m3 m4 e : ℕ}
    (h0 : z157N m0 = .inc .T m1) (h1 : z157N m1 = .inc .T m2) (h2 : z157N m2 = .inc .T m3)
    (h3 : z157N m3 = .inc .T m4) (h4 : z157N m4 = .dec .Y e m0) (ρ : Reg → PAM M) :
    ∀ y t : PAM M, R (m0, Function.update (Function.update ρ .Y y) .T t)
      (e, Function.update (Function.update ρ .Y 0) .T (t + 4 * (y + 1))) := by
  have four : ∀ y t : PAM M, R (m0, Function.update (Function.update ρ .Y y) .T t)
      (m4, Function.update (Function.update ρ .Y y) .T (t + 4)) := by
    intro y t
    have a0 := step_inc h0 (Function.update (Function.update ρ .Y y) .T t)
    have a1 := step_inc h1 (Function.update (Function.update ρ .Y y) .T (t + 1))
    have a2 := step_inc h2 (Function.update (Function.update ρ .Y y) .T (t + 1 + 1))
    have a3 := step_inc h3 (Function.update (Function.update ρ .Y y) .T (t + 1 + 1 + 1))
    refine ((R.of_step a0).to ?_).trans (((R.of_step a1).to ?_).trans (((R.of_step a2).to ?_).trans
      ((R.of_step a3).to ?_)))
    · regeq
    · regeq
    · regeq
    · regeq
  refine ind1 (P := fun y => ∀ t, R (m0, Function.update (Function.update ρ .Y y) .T t)
    (e, Function.update (Function.update ρ .Y 0) .T (t + 4 * (y + 1)))) ?_ ?_ ?_
  · refine paDef1_all ?_
    exact paDef_R m0 e
      (f := fun r xs => Function.update (Function.update ρ .Y (xs 0)) .T (xs 1) r)
      (g := fun r xs => Function.update (Function.update ρ .Y 0) .T (xs 1 + 4 * (xs 0 + 1)) r)
      (by regfun) (by regfun)
  · intro t
    have s := step_dec_zero h4 (ρ := Function.update (Function.update ρ .Y 0) .T (t + 4))
      (by simp)
    refine (four 0 t).trans ((R.of_step s).to ?_)
    regeq
  · intro y ih t
    have s := step_dec_succ h4 (ρ := Function.update (Function.update ρ .Y (y + 1)) .T (t + 4))
      (v := y) (by simp)
    refine ((four (y + 1) t).trans ((R.of_step s).trans ((ih (t + 4)).from ?_))).to ?_
    · regeq
    · regeq

theorem mul4 {m0 m1 m2 m3 m4 e : ℕ}
    (h0 : z157N m0 = .inc .T m1) (h1 : z157N m1 = .inc .T m2) (h2 : z157N m2 = .inc .T m3)
    (h3 : z157N m3 = .inc .T m4) (h4 : z157N m4 = .dec .Y e m0) {ρ : Reg → PAM M} {t y : PAM M}
    (hT : ρ .T = t) (hY : ρ .Y = y) :
    R (m0, ρ) (e, Function.update (Function.update ρ .Y 0) .T (t + 4 * (y + 1))) := by
  refine (mul4V h0 h1 h2 h3 h4 ρ y t).from ?_
  subst hT hY
  regeq

/-! ## Comparison -/

/-- Tail of a failed comparison: clear `X` and `H`. -/
theorem cmpTail {c4 dX c5 c6 ne off : ℕ}
    (h4 : z157N c4 = .jmp dX) (hd : z157N dX = .dec .X c5 dX) (h5 : z157N c5 = .dec .H c6 c5)
    (h6 : z157N c6 = .dec .H ne off) (ρ : Reg → PAM M) :
    R (c4, ρ) (ne, Function.update (Function.update ρ .H 0) .X 0) := by
  have s1 := clear hd ρ
  have s2 := clear h5 (Function.update ρ .X 0)
  have s3 := step_dec_zero h6 (ρ := Function.update (Function.update ρ .X 0) .H 0)
    (by simp)
  refine (R.of_step (step_jmp h4 ρ)).trans (s1.trans (s2.trans ((R.of_step s3).to ?_)))
  regeq

/-- Comparison of `H` and `X`, clearing both. -/
theorem cmpV {c1 c2 c3 c4 dX c5 c6 eq ne off : ℕ}
    (h3 : z157N c3 = .dec .H c2 c1) (h1 : z157N c1 = .dec .X c4 c3)
    (h2 : z157N c2 = .dec .X eq c4) (h4 : z157N c4 = .jmp dX)
    (hd : z157N dX = .dec .X c5 dX) (h5 : z157N c5 = .dec .H c6 c5)
    (h6 : z157N c6 = .dec .H ne off) (ρ : Reg → PAM M) :
    ∀ h x : PAM M, R (c3, Function.update (Function.update ρ .H h) .X x)
      (if h = x then eq else ne, Function.update (Function.update ρ .H 0) .X 0) := by
  refine ind1 (P := fun h => ∀ x, R (c3, Function.update (Function.update ρ .H h) .X x)
    (if h = x then eq else ne, Function.update (Function.update ρ .H 0) .X 0)) ?_ ?_ ?_
  · refine paDef1_all ?_
    have hf : ∀ r, PAFunN 2 (fun xs : Fin 2 → PAM M =>
        Function.update (Function.update ρ .H (xs 0)) .X (xs 1) r) := by regfun
    have hg : ∀ r, PAFunN 2 (fun _ : Fin 2 → PAM M =>
        Function.update (Function.update ρ .H 0) .X 0 r) := by regfun
    have he : PADefN 2 (fun xs : Fin 2 → PAM M => xs 0 = xs 1) :=
      paDef_eq (paFun_proj 0) (paFun_proj 1)
    refine paDefN_congr (fun xs => ?_)
      (paDef_or (paDef_and he (paDef_R c3 eq hf hg))
        (paDef_and (paDef_not he) (paDef_R c3 ne hf hg)))
    by_cases hxy : xs 0 = xs 1
    · rw [ite_eq_left hxy]
      exact ⟨fun h => h.elim (fun a => a.2) (fun a => absurd hxy a.1), fun h => Or.inl ⟨hxy, h⟩⟩
    · rw [ite_eq_right hxy]
      exact ⟨fun h => h.elim (fun a => absurd a.1 hxy) (fun a => a.2), fun h => Or.inr ⟨hxy, h⟩⟩
  · intro x
    have s0 := step_dec_zero h3 (ρ := Function.update (Function.update ρ .H 0) .X x)
      (by simp)
    rcases eq_zero_or_exists_succ x with rfl | ⟨x', rfl⟩
    · rw [ite_eq_left rfl]
      have s1 := step_dec_zero h2 (ρ := Function.update (Function.update ρ .H 0) .X 0)
        (by simp)
      exact (R.of_step s0).trans (R.of_step s1)
    · rw [ite_eq_right (fun e => add_one_ne_zero x' e.symm)]
      have s1 := step_dec_succ h2 (ρ := Function.update (Function.update ρ .H 0) .X (x' + 1))
        (v := x') (by simp)
      refine (R.of_step s0).trans ((R.of_step s1).trans ((cmpTail h4 hd h5 h6 _).to ?_))
      regeq
  · intro h ih x
    have s0 := step_dec_succ h3 (ρ := Function.update (Function.update ρ .H (h + 1)) .X x)
      (v := h) (by simp)
    rcases eq_zero_or_exists_succ x with rfl | ⟨x', rfl⟩
    · rw [ite_eq_right (add_one_ne_zero h)]
      have s1 := step_dec_zero h1
        (ρ := Function.update (Function.update (Function.update ρ .H (h + 1)) .X 0) .H h)
        (by simp)
      refine (R.of_step s0).trans ((R.of_step s1).trans ((cmpTail h4 hd h5 h6 _).to ?_))
      regeq
    · have s1 := step_dec_succ h1
        (ρ := Function.update (Function.update (Function.update ρ .H (h + 1)) .X (x' + 1)) .H h)
        (v := x') (by simp)
      have hc : (h + 1 = x' + 1) ↔ (h = x') := by
        constructor
        · intro e
          exact (add_right_inj_pam 1).mp e
        · intro e
          rw [e]
      have e : (if h + 1 = x' + 1 then eq else ne) = (if h = x' then eq else ne) := by
        by_cases hx : h = x'
        · rw [ite_eq_left hx, ite_eq_left (hc.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right (fun e => hx (hc.mp e))]
      rw [e]
      refine (R.of_step s0).trans ((R.of_step s1).trans ((ih x').from ?_))
      regeq

theorem cmp {c1 c2 c3 c4 dX c5 c6 eq ne off : ℕ}
    (h3 : z157N c3 = .dec .H c2 c1) (h1 : z157N c1 = .dec .X c4 c3)
    (h2 : z157N c2 = .dec .X eq c4) (h4 : z157N c4 = .jmp dX)
    (hd : z157N dX = .dec .X c5 dX) (h5 : z157N c5 = .dec .H c6 c5)
    (h6 : z157N c6 = .dec .H ne off) {ρ : Reg → PAM M} {h x : PAM M} (hH : ρ .H = h)
    (hX : ρ .X = x) :
    R (c3, ρ) (if h = x then eq else ne, Function.update (Function.update ρ .H 0) .X 0) := by
  refine (cmpV h3 h1 h2 h4 hd h5 h6 ρ h x).from ?_
  subst hH hX
  regeq

end ConjectureMachines.Zf157.Arith
