/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines

/-!
# Tape Combinators and Transition Lemmas for `beal_102` (`Cryptids.Beal102.Step`)

Provides tape helpers (`B0`, `mkL`, `ones`, `zeros`, `nSteps`, `Run`, `Run1`,
`sweepR`, `sweepL`, `eraseR`, `eraseL`, `skipZeroL`), named state aliases, and
one-step transition lemmas for the 102-state Beal's conjecture machine `beal102`.
-/

@[expose] public section

namespace ConjectureMachines.Beal102

open Turing (Dir)
open StateTransition

/-- The 102-state Beal's conjecture machine (`beal_102`), loaded from
`artifacts/beal_102/machine.txt` in `Cryptids.Machines`. -/
abbrev beal102 : Machine 102 2 := Machines.beal102

/-! ## Tape and Step Combinators -/

def B0 : ListBlank (Fin 2) := ListBlank.mk []

theorem B0_cons_zero : B0.cons 0 = B0 := ListBlank.cons_head_tail B0

def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

def nSteps (M : Machine 102 2) (n : ℕ) : Cfg 102 2 → Option (Cfg 102 2) :=
  Nat.rec (motive := fun _ => Cfg 102 2 → Option (Cfg 102 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    n

@[simp] theorem nSteps_zero (M : Machine 102 2) (c : Cfg 102 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine 102 2) (n : ℕ) (c : Cfg 102 2) :
    nSteps M (n + 1) c = (step M c).bind (nSteps M n) := rfl

theorem nSteps_reaches {M : Machine 102 2} {n : ℕ} {c c' : Cfg 102 2}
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

theorem nSteps_add {M : Machine 102 2} (m n : ℕ) (c : Cfg 102 2) :
    nSteps M (m + n) c = (nSteps M m c).bind (nSteps M n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine 102 2} {m n : ℕ} {c c₁ c₂ : Cfg 102 2}
    (h₁ : nSteps M m c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (m + n) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine 102 2} {c c₁ : Cfg 102 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine 102 2} {a b : Cfg 102 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine 102 2} {k : ℕ} (s : ℕ) {a b : Cfg 102 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

theorem stepR {q q' : Fin 102} {a b : Fin 2}
    (h : beal102.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 102} {a b : Fin 2}
    (h : beal102.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Unary Blocks and Sweeps -/

def ones (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 1) L

theorem ones_zero (L : ListBlank (Fin 2)) : ones 0 L = L := rfl

theorem ones_succ (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = (ones k L).cons 1 := rfl

theorem ones_succ' (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = ones k (L.cons 1) := by
  rw [ones, List.replicate_succ', ListBlank.append_assoc]; rfl

theorem ones_add (j k : ℕ) (L : ListBlank (Fin 2)) : ones (j + k) L = ones j (ones k L) := by
  rw [ones, List.replicate_add, ListBlank.append_assoc]; rfl

def zeros (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 0) L

theorem zeros_zero (L : ListBlank (Fin 2)) : zeros 0 L = L := rfl

theorem zeros_succ (k : ℕ) (L : ListBlank (Fin 2)) : zeros (k + 1) L = (zeros k L).cons 0 := rfl

theorem zeros_succ' (k : ℕ) (L : ListBlank (Fin 2)) : zeros (k + 1) L = zeros k (L.cons 0) := by
  rw [zeros, List.replicate_succ', ListBlank.append_assoc]; rfl

theorem zeros_B0 (k : ℕ) : zeros k B0 = B0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros_succ, ih, B0_cons_zero]

theorem sweepR {q : Fin 102}
    (h : ∀ L R, step beal102 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps beal102 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mk'_cons, h, Option.bind_some, ih, ones_succ']

theorem sweepL {q : Fin 102}
    (h : ∀ L R, step beal102 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps beal102 k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mkL_cons, h, Option.bind_some, ih, ones_succ']

theorem eraseR {q : Fin 102}
    (h : ∀ L R, step beal102 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 0) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps beal102 k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mk'_cons, h, Option.bind_some, ih, zeros_succ']

theorem eraseL_B0 {q : Fin 102}
    (h : ∀ L R, step beal102 ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 0)⟩)
    (k : ℕ) (L : ListBlank (Fin 2)) :
    nSteps beal102 k ⟨q, mkL (ones k L) B0⟩ = some ⟨q, mkL L B0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mkL_cons, h, Option.bind_some, B0_cons_zero, ih]

theorem skipZeroL_B0 {q : Fin 102}
    (h : ∀ L R, step beal102 ⟨q, ⟨0, L, R⟩⟩ = some ⟨q, mkL L (R.cons 0)⟩)
    (k : ℕ) (L : ListBlank (Fin 2)) :
    nSteps beal102 k ⟨q, mkL (zeros k L) B0⟩ = some ⟨q, mkL L B0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, zeros_succ, mkL_cons, h, Option.bind_some, B0_cons_zero, ih]

/-! ## Run and Run1 Combinators -/

def Run (c c' : Cfg 102 2) : Prop := ∃ k, nSteps beal102 k c = some c'

def Run1 (c c' : Cfg 102 2) : Prop := ∃ k, 0 < k ∧ nSteps beal102 k c = some c'

theorem Run.refl (c : Cfg 102 2) : Run c c := ⟨0, rfl⟩

theorem Run.trans {c c₁ c₂ : Cfg 102 2} (h₁ : Run c c₁) (h₂ : Run c₁ c₂) : Run c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂; exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {c c₁ c₂ : Cfg 102 2} (h₁ : step beal102 c = some c₁) (h₂ : Run c₁ c₂) :
    Run c c₂ := Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {k : ℕ} {c c₁ c₂ : Cfg 102 2} (h₁ : nSteps beal102 k c = some c₁)
    (h₂ : Run c₁ c₂) : Run c c₂ := Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {c c₁ : Cfg 102 2} (h : c = c₁) : Run c c₁ := h ▸ Run.refl c

theorem Run1.toRun {c c' : Cfg 102 2} (h : Run1 c c') : Run c c' := by
  obtain ⟨k, _, hk⟩ := h; exact ⟨k, hk⟩

theorem Run1.step {c c₁ c₂ : Cfg 102 2} (h₁ : step beal102 c = some c₁) (h₂ : Run c₁ c₂) :
    Run1 c c₂ := by
  obtain ⟨k, hk⟩ := h₂; exact ⟨1 + k, by omega, nSteps_bind_eq (step_one h₁) hk⟩

theorem Run1.trans_run {c c₁ c₂ : Cfg 102 2} (h₁ : Run1 c c₁) (h₂ : Run c₁ c₂) : Run1 c c₂ := by
  obtain ⟨k₁, hk₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run.trans_run1 {c c₁ c₂ : Cfg 102 2} (h₁ : Run c c₁) (h₂ : Run1 c₁ c₂) : Run1 c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, hk₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run1.trans {c c₁ c₂ : Cfg 102 2} (h₁ : Run1 c c₁) (h₂ : Run1 c₁ c₂) : Run1 c c₂ :=
  h₁.trans_run h₂.toRun

/-! ## Named State Abbreviations -/

abbrev q_AS_bk : Fin 102 := 0
abbrev q_INC_S : Fin 102 := 1
abbrev q_P_n1 : Fin 102 := 2
abbrev q_PT_p0 : Fin 102 := 3
abbrev q_PI_rn : Fin 102 := 4
abbrev q_P0T_s0 : Fin 102 := 5
abbrev q_CP_r1 : Fin 102 := 6
abbrev q_PI_z1 : Fin 102 := 7
abbrev q_P0T_rs : Fin 102 := 8
abbrev q_CP_r2 : Fin 102 := 9
abbrev q_PI_b1 : Fin 102 := 10
abbrev q_P0T_b2 : Fin 102 := 12
abbrev q_CP_r3 : Fin 102 := 13
abbrev q_PI_b2 : Fin 102 := 14
abbrev q_CP_l3 : Fin 102 := 17
abbrev q_OV_lb : Fin 102 := 18
abbrev q_CP_l2 : Fin 102 := 22
abbrev q_OV_z1 : Fin 102 := 23
abbrev q_CP_l1 : Fin 102 := 27
abbrev q_OV_ln : Fin 102 := 28
abbrev q_CP_chk : Fin 102 := 33
abbrev q_OV_sh_n0 : Fin 102 := 34
abbrev q_CP_phase : Fin 102 := 42
abbrev q_CP_fill : Fin 102 := 43
abbrev q_OV_sh_nr : Fin 102 := 45
abbrev q_CP_p1_s : Fin 102 := 28
abbrev q_CP_p2_s : Fin 102 := 53
abbrev q_OV_sh_b_s : Fin 102 := 35
abbrev q_CP_p1_f : Fin 102 := 34
abbrev q_CP_p2_f : Fin 102 := 62
abbrev q_OV_sh_b0 : Fin 102 := 46
abbrev q_R_end1 : Fin 102 := 44
abbrev q_CP_p2_r1 : Fin 102 := 40
abbrev q_OV_sh_br : Fin 102 := 45
abbrev q_R_end0 : Fin 102 := 54
abbrev q_CP_p2_r2 : Fin 102 := 50
abbrev q_PI_w5 : Fin 102 := 35
abbrev q_R_end_bk : Fin 102 := 63
abbrev q_G_z0 : Fin 102 := 59
abbrev q_PI_w6 : Fin 102 := 46
abbrev q_G_ry : Fin 102 := 68
abbrev q_PI_w7 : Fin 102 := 55
abbrev q_G_bk0 : Fin 102 := 60
abbrev q_PI_w8 : Fin 102 := 64
abbrev q_G_eb : Fin 102 := 69
abbrev q_MV0_lp : Fin 102 := 15
abbrev q_G_sb : Fin 102 := 16
abbrev q_MP_le : Fin 102 := 20
abbrev q_G_sm : Fin 102 := 21
abbrev q_MP_lb : Fin 102 := 25
abbrev q_G_da : Fin 102 := 26
abbrev q_MUL_U : Fin 102 := 30
abbrev q_G_ca : Fin 102 := 32
abbrev q_MV0_fh : Fin 102 := 37
abbrev q_MU_fill : Fin 102 := 38
abbrev q_G_a0_s : Fin 102 := 40
abbrev q_G_a1_s : Fin 102 := 41
abbrev q_MV0_lb : Fin 102 := 36
abbrev q_MU_lu : Fin 102 := 48
abbrev q_G_a0_rm : Fin 102 := 50
abbrev q_G_a1_rm : Fin 102 := 51
abbrev q_MV0_z0 : Fin 102 := 47
abbrev q_MU_chk_r : Fin 102 := 58
abbrev q_G_a0_cb : Fin 102 := 59
abbrev q_G_a1_cb : Fin 102 := 60
abbrev q_MV0_rb : Fin 102 := 57
abbrev q_OV_s0 : Fin 102 := 67
abbrev q_MU_lr : Fin 102 := 10
abbrev q_G_end0 : Fin 102 := 54
abbrev q_G_lm0 : Fin 102 := 69
abbrev q_G_rb : Fin 102 := 60
abbrev q_MV0_re : Fin 102 := 66
abbrev q_OV_ru : Fin 102 := 74
abbrev q_MU_dec_r : Fin 102 := 14
abbrev q_G_end1 : Fin 102 := 63
abbrev q_G_lm : Fin 102 := 76
abbrev q_MV0_rp : Fin 102 := 73
abbrev q_OV_rv : Fin 102 := 81
abbrev q_MU_rr : Fin 102 := 19
abbrev q_G_halt_chk : Fin 102 := 71
abbrev q_MV0_dp : Fin 102 := 7
abbrev q_OV_re : Fin 102 := 86
abbrev q_MU_ru : Fin 102 := 24
abbrev q_G_eclean : Fin 102 := 79
abbrev q_MV0_cp : Fin 102 := 11
abbrev q_OV_ep : Fin 102 := 90
abbrev q_P2F_lv0 : Fin 102 := 84
abbrev q_MR_p0 : Fin 102 := 5
abbrev q_OV_lp : Fin 102 := 93
abbrev q_AS_lv : Fin 102 := 89
abbrev q_MR_p1 : Fin 102 := 8
abbrev q_OV_e1 : Fin 102 := 61
abbrev q_AS_du : Fin 102 := 41
abbrev q_MR_s0 : Fin 102 := 12
abbrev q_OV_e2 : Fin 102 := 70
abbrev q_AS_cu : Fin 102 := 52
abbrev q_MR_le : Fin 102 := 16
abbrev q_OV_eb_f2 : Fin 102 := 77
abbrev q_OV_e3 : Fin 102 := 78
abbrev q_PF_to_inc : Fin 102 := 61
abbrev q_MR_lb : Fin 102 := 21
abbrev q_OV_fn : Fin 102 := 82
abbrev q_MR_z1 : Fin 102 := 26
abbrev q_PF_ln : Fin 102 := 87
abbrev q_MR_chk_r : Fin 102 := 31
abbrev q_PF_p01 : Fin 102 := 91
abbrev q_EX_s0 : Fin 102 := 39
abbrev q_NR_init_lr : Fin 102 := 18
abbrev q_PF_lprev : Fin 102 := 94
abbrev q_EX_rb : Fin 102 := 49
abbrev q_NR_init_ds : Fin 102 := 23
abbrev q_PF_p12 : Fin 102 := 96
abbrev q_EX_re : Fin 102 := 53
abbrev q_NR_cs : Fin 102 := 29
abbrev q_AS_s0 : Fin 102 := 97
abbrev q_P2F_ru1 : Fin 102 := 98
abbrev q_EX_ep1 : Fin 102 := 62
abbrev q_NR_dn1 : Fin 102 := 35
abbrev q_NR_f1 : Fin 102 := 36
abbrev q_AS_ru : Fin 102 := 99
abbrev q_P2F_rv : Fin 102 := 100
abbrev q_EX_ep0 : Fin 102 := 65
abbrev q_NR_dn2 : Fin 102 := 46
abbrev q_NR_f2 : Fin 102 := 47
abbrev q_P2F_eu : Fin 102 := 101
abbrev q_EX_de_plus : Fin 102 := 72
abbrev q_NR_dnr : Fin 102 := 55
abbrev q_NR_r1 : Fin 102 := 56
abbrev q_EX_d1 : Fin 102 := 67
abbrev q_NR_dnb : Fin 102 := 64
abbrev q_NR_r0 : Fin 102 := 65
abbrev q_EX_e1 : Fin 102 := 75
abbrev q_NR_app : Fin 102 := 72
abbrev q_EX_e2 : Fin 102 := 83
abbrev q_NR_l1 : Fin 102 := 80
abbrev q_EX_e3 : Fin 102 := 88
abbrev q_NR_l0 : Fin 102 := 85
abbrev q_EX_tn : Fin 102 := 92
abbrev q_PT_ln : Fin 102 := 95

/-! ## Named Transition Lemmas -/

theorem tr_AS_bk_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_bk, ⟨0, L, R⟩⟩ =
      some ⟨q_INC_S, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_AS_bk_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_bk, ⟨1, L, R⟩⟩ =
      some ⟨q_P_n1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_INC_S_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_INC_S, ⟨0, L, R⟩⟩ =
      some ⟨q_P_n1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_INC_S_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_INC_S, ⟨1, L, R⟩⟩ =
      some ⟨q_INC_S, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_P_n1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P_n1, ⟨0, L, R⟩⟩ =
      some ⟨q_PT_p0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_P_n1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P_n1, ⟨1, L, R⟩⟩ =
      some ⟨q_PI_rn, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_PT_p0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PT_p0, ⟨0, L, R⟩⟩ =
      some ⟨q_P0T_s0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_PT_p0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PT_p0, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_r1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_PI_rn_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_rn, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_z1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_PI_rn_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_rn, ⟨1, L, R⟩⟩ =
      some ⟨q_PI_rn, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_P0T_s0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P0T_s0, ⟨0, L, R⟩⟩ =
      some ⟨q_P0T_rs, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_r1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_r1, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_r2, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_r1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_r1, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_PI_z1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_z1, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_b1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_P0T_rs_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P0T_rs, ⟨0, L, R⟩⟩ =
      some ⟨q_P0T_b2, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_P0T_rs_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P0T_rs, ⟨1, L, R⟩⟩ =
      some ⟨q_P0T_rs, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_CP_r2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_r2, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_r3, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_r2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_r2, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_r2, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_PI_b1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_b1, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_b2, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_P0T_b2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P0T_b2, ⟨1, L, R⟩⟩ =
      some ⟨q_AS_bk, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_r3_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_r3, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_l3, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_CP_r3_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_r3, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_r3, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_PI_b2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_b2, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_lb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_CP_l3_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_l3, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_l2, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_CP_l3_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_l3, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_l3, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_lb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_lb, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_z1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_lb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_lb, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_lb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_CP_l2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_l2, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_l1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_CP_l2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_l2, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_l2, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_z1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_z1, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_ln, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_CP_l1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_l1, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_chk, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_CP_l1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_l1, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_l1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_ln_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_ln, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_sh_n0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_OV_ln_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_ln, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_ln, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_CP_chk_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_chk, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_phase, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_CP_chk_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_chk, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_fill, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_OV_sh_n0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_n0, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_sh_nr, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_phase_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_phase, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_p1_s, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_phase_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_phase, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_p2_s, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_CP_fill_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_fill, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_sh_nr_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_nr, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_sh_b_s, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_sh_nr_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_nr, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_sh_nr, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_CP_p1_s_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p1_s, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_p1_f, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_p2_s_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p2_s, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_p2_f, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_OV_sh_b_s_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_b_s, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_sh_b0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_p1_f_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p1_f, ⟨0, L, R⟩⟩ =
      some ⟨q_R_end1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_CP_p2_f_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p2_f, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_p2_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_sh_b0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_b0, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_sh_br, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_R_end1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_R_end1, ⟨0, L, R⟩⟩ =
      some ⟨q_R_end0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_R_end1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_R_end1, ⟨1, L, R⟩⟩ =
      some ⟨q_R_end1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_CP_p2_r1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p2_r1, ⟨0, L, R⟩⟩ =
      some ⟨q_CP_p2_r2, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_p2_r1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p2_r1, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_p2_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_sh_br_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_br, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_w5, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_sh_br_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_sh_br, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_sh_br, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_R_end0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_R_end0, ⟨0, L, R⟩⟩ =
      some ⟨q_R_end_bk, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_R_end0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_R_end0, ⟨1, L, R⟩⟩ =
      some ⟨q_R_end1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_CP_p2_r2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p2_r2, ⟨0, L, R⟩⟩ =
      some ⟨q_G_z0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_CP_p2_r2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_CP_p2_r2, ⟨1, L, R⟩⟩ =
      some ⟨q_CP_p2_r2, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_PI_w5_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_w5, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_w6, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_R_end_bk_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_R_end_bk, ⟨0, L, R⟩⟩ =
      some ⟨q_AS_bk, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_z0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_z0, ⟨1, L, R⟩⟩ =
      some ⟨q_G_ry, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_PI_w6_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_w6, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_w7, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_G_ry_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_ry, ⟨0, L, R⟩⟩ =
      some ⟨q_G_bk0, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_G_ry_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_ry, ⟨1, L, R⟩⟩ =
      some ⟨q_G_ry, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_PI_w7_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_w7, ⟨0, L, R⟩⟩ =
      some ⟨q_PI_w8, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_bk0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_bk0, ⟨0, L, R⟩⟩ =
      some ⟨q_G_eb, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PI_w8_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PI_w8, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_lp, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_eb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_eb, ⟨1, L, R⟩⟩ =
      some ⟨q_G_sb, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MV0_lp_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_lp, ⟨0, L, R⟩⟩ =
      some ⟨q_MP_le, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MV0_lp_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_lp, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_lp, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_sb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_sb, ⟨0, L, R⟩⟩ =
      some ⟨q_G_sm, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_sb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_sb, ⟨1, L, R⟩⟩ =
      some ⟨q_G_sb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MP_le_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MP_le, ⟨0, L, R⟩⟩ =
      some ⟨q_MP_lb, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MP_le_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MP_le, ⟨1, L, R⟩⟩ =
      some ⟨q_MP_le, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_sm_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_sm, ⟨0, L, R⟩⟩ =
      some ⟨q_G_da, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_sm_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_sm, ⟨1, L, R⟩⟩ =
      some ⟨q_G_sm, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MP_lb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MP_lb, ⟨0, L, R⟩⟩ =
      some ⟨q_MUL_U, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MP_lb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MP_lb, ⟨1, L, R⟩⟩ =
      some ⟨q_MP_lb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_da_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_da, ⟨1, L, R⟩⟩ =
      some ⟨q_G_ca, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MUL_U_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MUL_U, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_fh, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MUL_U_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MUL_U, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_fill, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_ca_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_ca, ⟨0, L, R⟩⟩ =
      some ⟨q_G_a0_s, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_ca_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_ca, ⟨1, L, R⟩⟩ =
      some ⟨q_G_a1_s, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MV0_fh_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_fh, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_lb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MU_fill_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_fill, ⟨0, L, R⟩⟩ =
      some ⟨q_MU_lu, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_a0_s_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a0_s, ⟨0, L, R⟩⟩ =
      some ⟨q_G_a0_rm, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_a1_s_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a1_s, ⟨0, L, R⟩⟩ =
      some ⟨q_G_a1_rm, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MV0_lb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_lb, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_z0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MV0_lb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_lb, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_lb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MU_lu_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_lu, ⟨0, L, R⟩⟩ =
      some ⟨q_MU_chk_r, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MU_lu_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_lu, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_lu, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_a0_rm_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a0_rm, ⟨0, L, R⟩⟩ =
      some ⟨q_G_a0_cb, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_a0_rm_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a0_rm, ⟨1, L, R⟩⟩ =
      some ⟨q_G_a0_rm, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_G_a1_rm_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a1_rm, ⟨0, L, R⟩⟩ =
      some ⟨q_G_a1_cb, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_a1_rm_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a1_rm, ⟨1, L, R⟩⟩ =
      some ⟨q_G_a1_rm, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MV0_z0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_z0, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_rb, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MU_chk_r_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_chk_r, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_s0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MU_chk_r_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_chk_r, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_lr, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_a0_cb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a0_cb, ⟨0, L, R⟩⟩ =
      some ⟨q_G_end0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_a0_cb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a0_cb, ⟨1, L, R⟩⟩ =
      some ⟨q_G_ry, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_a1_cb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a1_cb, ⟨0, L, R⟩⟩ =
      some ⟨q_G_lm0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_a1_cb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_a1_cb, ⟨1, L, R⟩⟩ =
      some ⟨q_G_rb, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MV0_rb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_rb, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_re, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MV0_rb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_rb, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_rb, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_s0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_s0, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_ru, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MU_lr_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_lr, ⟨0, L, R⟩⟩ =
      some ⟨q_MU_dec_r, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MU_lr_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_lr, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_lr, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_G_end0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_end0, ⟨0, L, R⟩⟩ =
      some ⟨q_G_end1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_lm0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_lm0, ⟨0, L, R⟩⟩ =
      some ⟨q_G_lm, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_rb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_rb, ⟨0, L, R⟩⟩ =
      some ⟨q_G_eb, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_rb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_rb, ⟨1, L, R⟩⟩ =
      some ⟨q_G_rb, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MV0_re_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_re, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_rp, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MV0_re_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_re, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_re, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_ru_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_ru, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_rv, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_ru_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_ru, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_ru, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MU_dec_r_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_dec_r, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_rr, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_end1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_end1, ⟨1, L, R⟩⟩ =
      some ⟨q_G_halt_chk, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_lm_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_lm, ⟨0, L, R⟩⟩ =
      some ⟨q_G_z0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_G_lm_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_lm, ⟨1, L, R⟩⟩ =
      some ⟨q_G_lm, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MV0_rp_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_rp, ⟨0, L, R⟩⟩ =
      some ⟨q_MV0_dp, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MV0_rp_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_rp, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_rp, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_OV_rv_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_rv, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_re, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_OV_rv_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_rv, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_rv, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MU_rr_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_rr, ⟨0, L, R⟩⟩ =
      some ⟨q_MU_ru, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MU_rr_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_rr, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_rr, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_G_halt_chk_0_none (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_halt_chk, ⟨0, L, R⟩⟩ = none := rfl
theorem tr_G_halt_chk_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_halt_chk, ⟨1, L, R⟩⟩ =
      some ⟨q_G_eclean, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MV0_dp_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_dp, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_cp, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_re_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_re, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_ep, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_OV_re_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_re, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_re, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MU_ru_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_ru, ⟨0, L, R⟩⟩ =
      some ⟨q_MUL_U, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MU_ru_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MU_ru, ⟨1, L, R⟩⟩ =
      some ⟨q_MU_ru, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_G_eclean_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_eclean, ⟨0, L, R⟩⟩ =
      some ⟨q_P2F_lv0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_G_eclean_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_G_eclean, ⟨1, L, R⟩⟩ =
      some ⟨q_G_eclean, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MV0_cp_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_cp, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_p0, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MV0_cp_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MV0_cp, ⟨1, L, R⟩⟩ =
      some ⟨q_MV0_lp, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_ep_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_ep, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_lp, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_ep_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_ep, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_ep, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_P2F_lv0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_lv0, ⟨0, L, R⟩⟩ =
      some ⟨q_P2F_lv0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_P2F_lv0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_lv0, ⟨1, L, R⟩⟩ =
      some ⟨q_AS_lv, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MR_p0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_p0, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_p1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_OV_lp_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_lp, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_lp, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_lp_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_lp, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_e1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_AS_lv_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_lv, ⟨0, L, R⟩⟩ =
      some ⟨q_AS_du, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_AS_lv_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_lv, ⟨1, L, R⟩⟩ =
      some ⟨q_AS_lv, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MR_p1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_p1, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_s0, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_e1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_e1, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_e2, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_AS_du_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_du, ⟨1, L, R⟩⟩ =
      some ⟨q_AS_cu, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MR_s0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_s0, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_le, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_e2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_e2, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_eb_f2, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_e2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_e2, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_e3, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_AS_cu_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_cu, ⟨0, L, R⟩⟩ =
      some ⟨q_PF_to_inc, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_AS_cu_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_cu, ⟨1, L, R⟩⟩ =
      some ⟨q_R_end1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_MR_le_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_le, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_lb, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_MR_le_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_le, ⟨1, L, R⟩⟩ =
      some ⟨q_MR_le, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_eb_f2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_eb_f2, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_fn, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_eb_f2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_eb_f2, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_eb_f2, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_e3_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_e3, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_lb, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_e3_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_e3, ⟨1, L, R⟩⟩ =
      some ⟨q_OV_e3, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PF_to_inc_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_to_inc, ⟨0, L, R⟩⟩ =
      some ⟨q_INC_S, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MR_lb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_lb, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_z1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MR_lb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_lb, ⟨1, L, R⟩⟩ =
      some ⟨q_MR_lb, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_OV_fn_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_fn, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_fn, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_OV_fn_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_OV_fn, ⟨1, L, R⟩⟩ =
      some ⟨q_PF_ln, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MR_z1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_z1, ⟨0, L, R⟩⟩ =
      some ⟨q_MR_chk_r, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PF_ln_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_ln, ⟨0, L, R⟩⟩ =
      some ⟨q_PF_p01, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PF_ln_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_ln, ⟨1, L, R⟩⟩ =
      some ⟨q_PF_ln, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_MR_chk_r_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_chk_r, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_s0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_MR_chk_r_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_MR_chk_r, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_init_lr, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_PF_p01_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_p01, ⟨0, L, R⟩⟩ =
      some ⟨q_PF_to_inc, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_PF_p01_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_p01, ⟨1, L, R⟩⟩ =
      some ⟨q_PF_lprev, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_EX_s0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_s0, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_rb, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_init_lr_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_init_lr, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_init_ds, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_init_lr_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_init_lr, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_init_lr, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_PF_lprev_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_lprev, ⟨0, L, R⟩⟩ =
      some ⟨q_PF_p12, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PF_lprev_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_lprev, ⟨1, L, R⟩⟩ =
      some ⟨q_PF_lprev, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_EX_rb_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_rb, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_re, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_EX_rb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_rb, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_rb, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_init_ds_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_init_ds, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_cs, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PF_p12_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_p12, ⟨0, L, R⟩⟩ =
      some ⟨q_AS_s0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_PF_p12_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PF_p12, ⟨1, L, R⟩⟩ =
      some ⟨q_P2F_ru1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_EX_re_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_re, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_ep1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_EX_re_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_re, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_re, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_NR_cs_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_cs, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_dn1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_cs_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_cs, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_f1, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_AS_s0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_s0, ⟨0, L, R⟩⟩ =
      some ⟨q_AS_ru, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_P2F_ru1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_ru1, ⟨0, L, R⟩⟩ =
      some ⟨q_P2F_rv, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_EX_ep1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_ep1, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_ep0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_dn1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_dn1, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_dn2, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_f1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_f1, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_f2, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_AS_ru_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_ru, ⟨0, L, R⟩⟩ =
      some ⟨q_AS_du, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_AS_ru_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_AS_ru, ⟨1, L, R⟩⟩ =
      some ⟨q_AS_ru, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_P2F_rv_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_rv, ⟨0, L, R⟩⟩ =
      some ⟨q_P2F_eu, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_P2F_rv_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_rv, ⟨1, L, R⟩⟩ =
      some ⟨q_P2F_rv, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_EX_ep0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_ep0, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_de_plus, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_dn2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_dn2, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_dnr, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_NR_f2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_f2, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_P2F_eu_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_eu, ⟨0, L, R⟩⟩ =
      some ⟨q_P2F_lv0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_P2F_eu_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_P2F_eu, ⟨1, L, R⟩⟩ =
      some ⟨q_P2F_eu, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_EX_de_plus_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_de_plus, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_d1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_dnr_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_dnr, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_dnb, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_dnr_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_dnr, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_dnr, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_NR_r1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_r1, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_r0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_r1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_r1, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_EX_d1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_d1, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_e1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_dnb_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_dnb, ⟨1, L, R⟩⟩ =
      some ⟨q_MUL_U, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem tr_NR_r0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_r0, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_app, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_r0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_r0, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_r1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem tr_EX_e1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_e1, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_fn, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_EX_e1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_e1, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_e2, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_app_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_app, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_l1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_EX_e2_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_e2, ⟨0, L, R⟩⟩ =
      some ⟨q_OV_fn, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_EX_e2_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_e2, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_e3, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_l1_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_l1, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_l0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_l1_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_l1, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_l1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_EX_e3_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_e3, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_tn, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_EX_e3_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_e3, ⟨1, L, R⟩⟩ =
      some ⟨q_EX_e3, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_l0_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_l0, ⟨0, L, R⟩⟩ =
      some ⟨q_NR_cs, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_NR_l0_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_NR_l0, ⟨1, L, R⟩⟩ =
      some ⟨q_NR_l1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_EX_tn_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_tn, ⟨0, L, R⟩⟩ =
      some ⟨q_EX_tn, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_EX_tn_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_EX_tn, ⟨1, L, R⟩⟩ =
      some ⟨q_PT_ln, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem tr_PT_ln_0 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PT_ln, ⟨0, L, R⟩⟩ =
      some ⟨q_PT_p0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem tr_PT_ln_1 (L R : ListBlank (Fin 2)) :
    step beal102 ⟨q_PT_ln, ⟨1, L, R⟩⟩ =
      some ⟨q_PT_ln, mkL L (R.cons 1)⟩ := stepL rfl L R

end ConjectureMachines.Beal102
