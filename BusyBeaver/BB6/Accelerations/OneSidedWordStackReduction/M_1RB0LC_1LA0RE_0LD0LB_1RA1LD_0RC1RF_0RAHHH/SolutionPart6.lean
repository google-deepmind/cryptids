/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.SolutionPart0

/-!
# `E1-143` Transport (`#735 → #339`, `f = false`) & `#339` Blank-Tape Orbit Witnesses (`SolutionPart6`)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH

private lemma fin6_elim {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ x : Fin 6, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5

private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma iter_add {S : Type*} (f : S → Option S) : ∀ (a b : ℕ) (s : S),
    iterGuardedStack f (a + b) s = (iterGuardedStack f a s).bind (iterGuardedStack f b)
  | 0, b, s => by simp [iterGuardedStack]
  | a + 1, b, s => by
      rw [Nat.succ_add]
      simp only [iterGuardedStack]
      cases f s with
      | none => rfl
      | some s1 => exact iter_add f a b s1

def tm339 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => none

def permQ339 : Fin 6 → Fin 6
  | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 5

lemma permQ339_inj : Function.Injective permQ339 := by
  intro a b h; rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | cases h

def permCfg339 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map permQ339, c.tape⟩

lemma permCfg339_inj : Function.Injective permCfg339 := by
  intro ⟨q1, t1⟩ ⟨q2, t2⟩ h
  simp only [permCfg339, Cfg.mk.injEq] at h
  rcases h with ⟨hq, ht⟩; subst ht
  cases q1 <;> cases q2 <;> simp at hq
  · rfl
  · exact congrArg (fun q => Cfg.mk (some q) t1) (permQ339_inj hq)

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  permCfg339 (evalStackCfg735 s)

private lemma tm339_iso : ∀ (s : Fin 6) (b : Fin 2),
    tm339 (permQ339 s) b = (tm735 s b).map fun p => (p.1.map permQ339, p.2)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ => rfl

lemma step_perm339 (c : Cfg (Fin 2) (Fin 6)) :
    step tm339 (permCfg339 c) = (step tm735 c).map permCfg339 := by
  rcases c with ⟨q, t⟩
  cases q with
  | none => rfl
  | some s =>
      simp only [step, permCfg339, Option.map_some, tm339_iso]
      cases tm735 s t.head with
      | none => rfl
      | some p => rcases p with ⟨q', stmt⟩; cases stmt; rfl

lemma multiStep_perm339 : ∀ (n : ℕ) (c c' : Cfg (Fin 2) (Fin 6)),
    multiStep tm735 c n = some c' →
    multiStep tm339 (permCfg339 c) n = some (permCfg339 c')
  | 0, c, c', h => by
      simp only [multiStep_zero, Option.some.injEq] at h; subst h; exact multiStep_zero tm339 _
  | n + 1, c, c', h => by
      rw [multiStep_succ] at h ⊢
      rw [step_perm339]
      cases hst : step tm735 c with
      | none => rw [hst] at h; simp at h
      | some c1 =>
          rw [hst, Option.bind_some] at h
          simp only [Option.map_some, Option.bind_some]
          exact multiStep_perm339 n c1 c' h

lemma step_isNone_perm339 {c : Cfg (Fin 2) (Fin 6)} (h : (step tm735 c).isNone) :
    (step tm339 (permCfg339 c)).isNone := by
  rw [step_perm339]
  cases hst : step tm735 c with
  | none => rfl
  | some _ => rw [hst] at h; simp at h

lemma gsStepMoveDir_perm339 (c : Cfg (Fin 2) (Fin 6)) :
    gsStepMoveDir tm339 (permCfg339 c) = gsStepMoveDir tm735 c := by
  rcases c with ⟨q, t⟩
  cases q with
  | none => rfl
  | some s =>
      simp only [gsStepMoveDir, permCfg339, Option.map_some, tm339_iso]
      cases tm735 s t.head with
      | none => rfl
      | some p => rcases p with ⟨q', stmt⟩; cases stmt; rfl

lemma finalStepDir_perm339 {c : Cfg (Fin 2) (Fin 6)} {n : ℕ} {d : Dir}
    (h : GSFinalStepDir tm735 c n d) :
    GSFinalStepDir tm339 (permCfg339 c) n d := by
  rcases h with ⟨c_prev, hms, hdir⟩
  refine ⟨permCfg339 c_prev, multiStep_perm339 (n - 1) c c_prev hms, ?_⟩
  rw [gsStepMoveDir_perm339, hdir]

theorem audit_valid_modes_339 :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m; cases m with
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBL => exact ⟨1, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mDL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mER => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

theorem audit_state_eliminated_339 :
    ∃ q_elim : Fin 6, ∀ s : GuardedStackState StackMode TokL TokR, (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> simp [evalStackCfg, permCfg339, evalStackCfg735, permQ339]

def s339_0 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [], [(.R0, 0), (.R1, 0)]⟩
def s339_1 : GuardedStackState StackMode TokL TokR := ⟨.mDL, [], [(.R001, 0)]⟩
def s339_2 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.L1, 0)], [(.R001, 0)]⟩
def s339_4 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [], [(.R001, 0), (.R1, 0)]⟩
def s339_5 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 0)], [(.R001, 0), (.R1, 0)]⟩
def s339_21 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 0)], [(.R0, 1), (.R001, 1), (.R0, 0), (.R1, 0)]⟩
def s339_26 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [], [(.R0, 0), (.R1, 0), (.R001, 0), (.R0, 0), (.R1, 0), (.R001, 0), (.R0, 0), (.R1, 0)]⟩
def s339_46 : GuardedStackState StackMode TokL TokR := ⟨.mER, [], [(.R001, 3), (.R1, 0), (.R0, 0), (.R1, 0)]⟩
def s339_47 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L011, 3)], [(.R1, 0), (.R0, 0), (.R1, 0)]⟩
def s339_71 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [], [(.R001, 5)]⟩
def s339_77 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.L011, 5), (.L01, 0)], [(.R001, 0)]⟩
def s339_78 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.L01, 0)], [(.R001, 6)]⟩
def s339_80 : GuardedStackState StackMode TokL TokR := ⟨.mDL, [], [(.R001, 7)]⟩

theorem orb_s339_1 : iterGuardedStack stepStack 1 s339_0 = some s339_1 := rfl
theorem orb_s339_2 : iterGuardedStack stepStack 2 s339_0 = some s339_2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iter_add, orb_s339_1, Option.bind_some]; rfl
theorem orb_s339_4 : iterGuardedStack stepStack 4 s339_0 = some s339_4 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, iter_add, orb_s339_2, Option.bind_some]; rfl
theorem orb_s339_5 : iterGuardedStack stepStack 5 s339_0 = some s339_5 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, iter_add, orb_s339_4, Option.bind_some]; rfl
theorem orb_s339_21 : iterGuardedStack stepStack 21 s339_0 = some s339_21 := by
  rw [show (21 : ℕ) = 5 + 16 by rfl, iter_add, orb_s339_5, Option.bind_some]; rfl
theorem orb_s339_26 : iterGuardedStack stepStack 26 s339_0 = some s339_26 := by
  rw [show (26 : ℕ) = 21 + 5 by rfl, iter_add, orb_s339_21, Option.bind_some]; rfl
theorem orb_s339_46 : iterGuardedStack stepStack 46 s339_0 = some s339_46 := by
  rw [show (46 : ℕ) = 26 + 20 by rfl, iter_add, orb_s339_26, Option.bind_some]; rfl
theorem orb_s339_47 : iterGuardedStack stepStack 47 s339_0 = some s339_47 := by
  rw [show (47 : ℕ) = 46 + 1 by rfl, iter_add, orb_s339_46, Option.bind_some]; rfl
theorem orb_s339_71 : iterGuardedStack stepStack 71 s339_0 = some s339_71 := by
  rw [show (71 : ℕ) = 47 + 24 by rfl, iter_add, orb_s339_47, Option.bind_some]; rfl
theorem orb_s339_77 : iterGuardedStack stepStack 77 s339_0 = some s339_77 := by
  rw [show (77 : ℕ) = 71 + 6 by rfl, iter_add, orb_s339_71, Option.bind_some]; rfl
theorem orb_s339_78 : iterGuardedStack stepStack 78 s339_0 = some s339_78 := by
  rw [show (78 : ℕ) = 77 + 1 by rfl, iter_add, orb_s339_77, Option.bind_some]; rfl
theorem orb_s339_80 : iterGuardedStack stepStack 80 s339_0 = some s339_80 := by
  rw [show (80 : ℕ) = 78 + 2 by rfl, iter_add, orb_s339_78, Option.bind_some]; rfl

theorem init_valid_339 : evalOneSidedValid guardSpec s339_0 = true := by decide
theorem init_compact_339 : s339_0.L.length + s339_0.R.length ≤ 6 := by decide

theorem init_reaches_339 :
    (init []) [tm339]⊢⁺ evalStackCfg s339_0 := by
  refine ⟨3, by decide, ?_⟩
  have h1 : step tm339 (init []) = some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
    change step tm339 ((default : zB) <{{0}} (default : zB)) = _
    have hst : step tm339 (((0 : Fin 2) >> (default : zB)) <{{0}} (default : zB)) =
        some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
      simp [step, tm339, Tape.write, Tape.move]
    rwa [zero_cons_default_lb] at hst
  have h2 : step tm339 (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) =
      some (((1 : Fin 2) >> (default : zB)) <{{0}} ((1 : Fin 2) >> (default : zB))) := by
    have hst : step tm339 (((1 : Fin 2) >> (default : zB)) {{1}}> ((0 : Fin 2) >> (default : zB))) =
        some (((1 : Fin 2) >> (default : zB)) <{{0}} ((1 : Fin 2) >> (default : zB))) := by
      simp [step, tm339, Tape.write, Tape.move]
    rwa [zero_cons_default_lb] at hst
  have h3 : step tm339 (((1 : Fin 2) >> (default : zB)) <{{0}} ((1 : Fin 2) >> (default : zB))) =
      some ((default : zB) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
    simp [step, tm339, Tape.write, Tape.move]
  have htot : multiStep tm339 (init []) 3 =
      some ((default : zB) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
    rw [multiStep_succ, h1, Option.bind_some,
        multiStep_succ, h2, Option.bind_some,
        multiStep_succ, h3, Option.bind_some]
    exact multiStep_zero tm339 _
  simpa [s339_0, evalStackCfg, permCfg339, evalStackCfg735, permQ339,
    encGuardedHalf, specL, specR, list_pow_one_lb, ListBlank.append] using htot

theorem orbit_modes_visited_339 :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s339_0 = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mCL => exact ⟨0, s339_0, by decide, rfl, rfl⟩
  | mDL => exact ⟨1, s339_1, by decide, orb_s339_1, rfl⟩
  | mAR => exact ⟨2, s339_2, by decide, orb_s339_2, rfl⟩
  | mBL => exact ⟨4, s339_4, by decide, orb_s339_4, rfl⟩
  | mER => exact ⟨5, s339_5, by decide, orb_s339_5, rfl⟩

theorem orbit_growth_witness_339 :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s339_0 = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s339_0 = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨21, 80, s339_21, s339_80, by decide, by decide, by decide,
    orb_s339_21, orb_s339_80, by decide, by decide, by decide⟩

theorem orbit_nd_growth_witness_339 :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s339_0 = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s339_0 = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide =>
           2 ≤ s_nd1.L.length ∧
           12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide =>
           2 ≤ s_nd1.R.length ∧
           12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨26, 80, s339_26, s339_80, by decide, by decide, by decide,
    orb_s339_26, orb_s339_80, by decide, by decide, by decide⟩

theorem orbit_word_sweep_L_witness_339 :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s339_0 = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L011, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨77, s339_77, s339_78, by decide, orb_s339_77, rfl,
    5, [(.L01, 0)], rfl, by decide, ⟨(.L011, 5), rfl⟩⟩

theorem orbit_word_sweep_R_witness_339 :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s339_0 = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨46, s339_46, s339_47, by decide, orb_s339_46, rfl,
    3, [(.R1, 0), (.R0, 0), (.R1, 0)], rfl, by decide, ⟨(.R001, 3), rfl⟩⟩

theorem assemble_339
    (h_wordL_inj : Function.Injective specL.word)
    (h_wordR_inj : Function.Injective specR.word)
    (h_modes : ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes)
    (h_toks : ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)))
    (h_inj : ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg735 s₁ = evalStackCfg735 s₂ → s₁ = s₂)
    (h_frames : ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R)
    (h_nd : IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specR s.R))
    (h_coalL : ∀ s, evalOneSidedValid guardSpec s = true → GuardedCoalescedWord specL .L011 s.L)
    (h_coalR : ∀ s, evalOneSidedValid guardSpec s = true → GuardedCoalescedWord specR .R001 s.R)
    (h_step : ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' →
      evalOneSidedValid guardSpec s' = true ∧ ∃ n,
        UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
          (gsEffCushionLen specL (modePfxL s.mode) s.L)
          (gsEffCushionLen specR (modePfxR s.mode) s.R)
          (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
          (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
          s.L s'.L s.R s'.R n ∧
        (modeIsRight s.mode = true → modeIsRight s'.mode = false →
          GSFinalStepDir tm735 (evalStackCfg735 s) n Dir.left) ∧
        (modeIsRight s.mode = false → modeIsRight s'.mode = true →
          GSFinalStepDir tm735 (evalStackCfg735 s) n Dir.right) ∧
        ((evalStackCfg735 s) [tm735]⊢^{n} evalStackCfg735 s'))
    (h_halt : ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone)
    (h_depth : ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length)
    (h_sweep : ∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_sweep D) = true ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir tm735 (evalStackCfg735 (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir tm735 (evalStackCfg735 (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg735 (s_sweep D)) [tm735]⊢^{n} evalStackCfg735 s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))) :
    HasOneSidedWordStackReduction tm339 := by
  refine ⟨StackMode, TokL, TokR, 47, specL, specR, guardSpec, evalStackCfg, stepStack,
    fun cfg => ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s,
    modeIsRight, modePfxL, modePfxR, .L011, .R001,
    by decide, by decide, by decide, h_wordL_inj, h_wordR_inj, h_modes, h_toks,
    audit_valid_modes_339, ?_, fun _ => Iff.rfl, h_frames, h_nd,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, h_coalL⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, h_coalR⟩,
    ?_, ?_, ?_, h_depth, ?_,
    ⟨s339_0, init_valid_339, init_compact_339, init_reaches_339,
      orbit_growth_witness_339, orbit_nd_growth_witness_339,
      orbit_word_sweep_L_witness_339, orbit_word_sweep_R_witness_339,
      orbit_modes_visited_339⟩⟩
  · intro s₁ s₂ h1 h2 heq
    exact h_inj s₁ s₂ h1 h2 (permCfg339_inj heq)
  · obtain ⟨q_elim, hq⟩ := audit_state_eliminated_339
    exact ⟨q_elim, fun s _ => hq s⟩
  · intro s s' hs hst
    obtain ⟨hs', n, huj, hdirRL, hdirLR, hms⟩ := h_step s s' hs hst
    exact ⟨hs', n, huj,
      fun h1 h2 => finalStepDir_perm339 (hdirRL h1 h2),
      fun h1 h2 => finalStepDir_perm339 (hdirLR h1 h2),
      multiStep_perm339 n _ _ hms⟩
  · intro s hs hnone
    obtain ⟨nh, ch, hle, hms, hstop⟩ := h_halt s hs hnone
    exact ⟨nh, permCfg339 ch, hle, multiStep_perm339 nh _ _ hms, step_isNone_perm339 hstop⟩
  · obtain ⟨s_sweep, hsw⟩ := h_sweep
    refine ⟨s_sweep, fun D => ?_⟩
    obtain ⟨hv, s', n, hst, hge, huj, hdirRL, hdirLR, hms, hpop⟩ := hsw D
    exact ⟨hv, s', n, hst, hge, huj,
      fun h1 h2 => finalStepDir_perm339 (hdirRL h1 h2),
      fun h1 h2 => finalStepDir_perm339 (hdirLR h1 h2),
      multiStep_perm339 n _ _ hms, hpop⟩

end BusyBeaver.M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH
