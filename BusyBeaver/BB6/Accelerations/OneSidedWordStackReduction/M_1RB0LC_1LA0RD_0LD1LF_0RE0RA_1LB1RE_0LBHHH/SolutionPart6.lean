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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart0

/-!
# `E1-143` L/R Mirror Transport (`#735 → #587`, `f = true`) & `#587` Orbit Witnesses (`SolutionPart6`)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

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

def tm587 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => none

def permQ587 : Fin 6 → Fin 6
  | 0 => 4 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 2 | 5 => 5

lemma permQ587_inj : Function.Injective permQ587 := by
  intro a b h; rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | cases h

def flipDir : Dir → Dir
  | Dir.left => Dir.right
  | Dir.right => Dir.left

def flipTape (t : Turing.Tape (Fin 2)) : Turing.Tape (Fin 2) :=
  ⟨t.head, t.right, t.left⟩

def flipCfg587 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map permQ587, flipTape c.tape⟩

lemma flipCfg587_inj : Function.Injective flipCfg587 := by
  intro ⟨q1, ⟨h1, l1, r1⟩⟩ ⟨q2, ⟨h2, l2, r2⟩⟩ h
  simp only [flipCfg587, flipTape, Cfg.mk.injEq, Turing.Tape.mk.injEq] at h
  rcases h with ⟨hq, hh, hr, hl⟩
  subst hh; subst hr; subst hl
  cases q1 <;> cases q2 <;> simp at hq
  · rfl
  · exact congrArg (fun q => Cfg.mk (some q) ⟨h1, l1, r1⟩) (permQ587_inj hq)

def swapLR (s : GuardedStackState StackMode TokL TokR) : GuardedStackState StackMode TokR TokL :=
  ⟨s.mode, s.R, s.L⟩

def unswapLR (s : GuardedStackState StackMode TokR TokL) : GuardedStackState StackMode TokL TokR :=
  ⟨s.mode, s.R, s.L⟩

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 47 where
  headOkL := guardSpec735.headOkR
  headOkR := guardSpec735.headOkL
  winOkL := guardSpec735.winOkR
  winOkR := guardSpec735.winOkL
  tailOkL := guardSpec735.tailOkR
  tailOkR := guardSpec735.tailOkL
  dfa := .leftSide dfaSpecR

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (stepStack735 (swapLR s)).map unswapLR

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  flipCfg587 (evalStackCfg735 (swapLR s))

def modeIsRight587 (m : StackMode) : Bool := !modeIsRight m

lemma evalOneSidedValid_587 (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = evalOneSidedValid guardSpec735 (swapLR s) := by
  rcases s with ⟨m, R, L⟩
  simp only [evalOneSidedValid, guardSpec, guardSpec735, swapLR]
  cases headOkR m ((R.take 2).map fun f => (f.1, tagWordStackCount f.2)) <;>
  cases headOkL m ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) <;>
  cases checkWordStackWindows winOkR R <;>
  cases checkWordStackWindows winOkL L <;>
  cases checkWordStackTail tailOkR R <;>
  cases checkWordStackTail tailOkL L <;>
  cases evalOneSidedDfa dfaSpecR m R L <;> rfl

private def flipStmt : Stmt (Fin 2) → Stmt (Fin 2)
  | Stmt.write b d => Stmt.write b (flipDir d)

private lemma tm587_iso : ∀ (s : Fin 6) (b : Fin 2),
    tm587 (permQ587 s) b = (tm735 s b).map fun p => (p.1.map permQ587, flipStmt p.2)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ => rfl

lemma step_flip587 (c : Cfg (Fin 2) (Fin 6)) :
    step tm587 (flipCfg587 c) = (step tm735 c).map flipCfg587 := by
  rcases c with ⟨q, ⟨hd, l, r⟩⟩
  cases q with
  | none => rfl
  | some s =>
      simp only [step, flipCfg587, flipTape, Option.map_some, tm587_iso]
      cases tm735 s hd with
      | none => rfl
      | some p =>
          rcases p with ⟨q', stmt⟩
          cases stmt with
          | write b d => cases d <;> rfl

lemma multiStep_flip587 : ∀ (n : ℕ) (c c' : Cfg (Fin 2) (Fin 6)),
    multiStep tm735 c n = some c' →
    multiStep tm587 (flipCfg587 c) n = some (flipCfg587 c')
  | 0, c, c', h => by
      simp only [multiStep_zero, Option.some.injEq] at h; subst h; exact multiStep_zero tm587 _
  | n + 1, c, c', h => by
      rw [multiStep_succ] at h ⊢
      rw [step_flip587]
      cases hst : step tm735 c with
      | none => rw [hst] at h; simp at h
      | some c1 =>
          rw [hst, Option.bind_some] at h
          simp only [Option.map_some, Option.bind_some]
          exact multiStep_flip587 n c1 c' h

lemma step_isNone_flip587 {c : Cfg (Fin 2) (Fin 6)} (h : (step tm735 c).isNone) :
    (step tm587 (flipCfg587 c)).isNone := by
  rw [step_flip587]
  cases hst : step tm735 c with
  | none => rfl
  | some _ => rw [hst] at h; simp at h

lemma gsStepMoveDir_flip587 (c : Cfg (Fin 2) (Fin 6)) :
    gsStepMoveDir tm587 (flipCfg587 c) = (gsStepMoveDir tm735 c).map flipDir := by
  rcases c with ⟨q, ⟨hd, l, r⟩⟩
  cases q with
  | none => rfl
  | some s =>
      simp only [gsStepMoveDir, flipCfg587, flipTape, Option.map_some, tm587_iso]
      cases tm735 s hd with
      | none => rfl
      | some p =>
          rcases p with ⟨q', stmt⟩
          cases stmt with
          | write b d => cases d <;> rfl

lemma finalStepDir_flip587 {c : Cfg (Fin 2) (Fin 6)} {n : ℕ} {d : Dir}
    (h : GSFinalStepDir tm735 c n d) :
    GSFinalStepDir tm587 (flipCfg587 c) n (flipDir d) := by
  rcases h with ⟨c_prev, hms, hdir⟩
  refine ⟨flipCfg587 c_prev, multiStep_flip587 (n - 1) c c_prev hms, ?_⟩
  rw [gsStepMoveDir_flip587, hdir]; rfl

theorem unifiedJBLU_flip {Γ TokR' TokL' : Type*}
    {sL : GuardedStackSpec Γ TokR'} {sR : GuardedStackSpec Γ TokL'}
    {isRight isRight' : Bool} {cL cR cL' cR' : ℕ}
    {L L' : List (TokR' × ℕ)} {R R' : List (TokL' × ℕ)} {n : ℕ}
    (h : UnifiedJBLU sL sR isRight isRight' cL cR cL' cR' L L' R R' n) :
    UnifiedJBLU sR sL (!isRight) (!isRight') cR cL cR' cL' R R' L L' n := by
  rcases h with ⟨hn, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr, hnot, hsame, hpL, hpR⟩
  refine ⟨hn, rdR, wrR, rdL, wrL, peelR, peelL, huR, huL, by omega, by omega,
    fun ⟨a, b⟩ => hnot ⟨b, a⟩, ?_, ?_, ?_⟩
  · intro heq
    have heq' : isRight = isRight' := by cases isRight <;> cases isRight' <;> simp at heq ⊢
    have hs := hsame heq'
    cases isRight <;> simpa using hs
  · intro hp
    rcases hpR hp with h1 | ⟨hr1, hr2, hle⟩
    · exact Or.inl h1
    · exact Or.inr ⟨by simp [hr1], by simp [hr2], by omega⟩
  · intro hp
    rcases hpL hp with h1 | ⟨hr1, hr2, hle⟩
    · exact Or.inl h1
    · exact Or.inr ⟨by simp [hr1], by simp [hr2], by omega⟩

lemma iterGuardedStack_unswapLR : ∀ (n : ℕ) (s s' : GuardedStackState StackMode TokR TokL),
    iterGuardedStack stepStack735 n s = some s' →
    iterGuardedStack stepStack n (unswapLR s) = some (unswapLR s')
  | 0, s, s', h => by
      rw [GuardedStack.iterGuardedStack_zero, Option.some.injEq] at h; subst h; rfl
  | n + 1, s, s', h => by
      rw [GuardedStack.iterGuardedStack_succ] at h ⊢
      cases hs : stepStack735 s with
      | none => rw [hs] at h; simp at h
      | some s1 =>
          rw [hs] at h; simp only [Option.bind_some] at h
          have hs5 : stepStack (unswapLR s) = some (unswapLR s1) := by
            simp [stepStack, swapLR, unswapLR, hs]
          rw [hs5]; simp only [Option.bind_some]
          exact iterGuardedStack_unswapLR n s1 s' h

theorem audit_valid_modes_587 :
    IsValidGuardedStackModes specR specL modeIsRight587 modePfxR modePfxL evalStackCfg := by
  intro m; cases m with
  | mAR => exact ⟨1, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mBL => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mCL => exact ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mDL => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mER => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

theorem audit_state_eliminated_587 :
    ∃ q_elim : Fin 6, ∀ s : GuardedStackState StackMode TokL TokR, (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> simp [evalStackCfg, flipCfg587, evalStackCfg735, permQ587, swapLR]

def s587_0 : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L01, 0)], []⟩
def s587_1 : GuardedStackState StackMode TokR TokL := ⟨.mDL, [(.L0, 0), (.L01, 0)], []⟩
def s587_2 : GuardedStackState StackMode TokR TokL := ⟨.mAR, [(.L1, 0), (.L01, 0)], []⟩
def s587_3 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L1, 0), (.L01, 0)], [(.R0, 0), (.R1, 0)]⟩
def s587_4 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L01, 0)], [(.R001, 0)]⟩
def s587_15 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L1, 0), (.L01, 1), (.L011, 0), (.L01, 0)], [(.R0, 0), (.R1, 0)]⟩
def s587_25 : GuardedStackState StackMode TokR TokL := ⟨.mDL, [], [(.R1, 0), (.R001, 1), (.R0, 0), (.R1, 0), (.R001, 0)]⟩
def s587_49 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L011, 0), (.L01, 0)], [(.R0, 0), (.R1, 0), (.R001, 1), (.R1, 0), (.R0, 0), (.R1, 0), (.R001, 0)]⟩
def s587_54 : GuardedStackState StackMode TokR TokL := ⟨.mER, [], [(.R001, 3), (.R1, 0), (.R0, 0), (.R1, 0), (.R001, 0)]⟩
def s587_55 : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L011, 3)], [(.R1, 0), (.R0, 0), (.R1, 0), (.R001, 0)]⟩
def s587_79 : GuardedStackState StackMode TokR TokL := ⟨.mAR, [(.L1, 0)], [(.R1, 1), (.R001, 4), (.R1, 0)]⟩
def s587_85 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L01, 0), (.L011, 5), (.L01, 0)], [(.R0, 0), (.R1, 0)]⟩
def s587_109 : GuardedStackState StackMode TokR TokL := ⟨.mAR, [(.L1, 0), (.L011, 1), (.L0, 0), (.L011, 1), (.L01, 0), (.L011, 2), (.L01, 0)], []⟩
def s587_118 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L011, 3), (.L1, 0), (.L011, 0), (.L01, 0), (.L011, 2), (.L01, 0)], [(.R001, 0)]⟩
def s587_119 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L1, 0), (.L011, 0), (.L01, 0), (.L011, 2), (.L01, 0)], [(.R001, 4)]⟩
def s587_133 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L1, 0), (.L01, 0), (.L011, 2), (.L01, 0)], [(.R001, 7)]⟩

theorem orb_s587_1 : iterGuardedStack stepStack735 1 s587_0 = some s587_1 := rfl
theorem orb_s587_2 : iterGuardedStack stepStack735 2 s587_0 = some s587_2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iter_add, orb_s587_1, Option.bind_some]; rfl
theorem orb_s587_3 : iterGuardedStack stepStack735 3 s587_0 = some s587_3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iter_add, orb_s587_2, Option.bind_some]; rfl
theorem orb_s587_4 : iterGuardedStack stepStack735 4 s587_0 = some s587_4 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, iter_add, orb_s587_3, Option.bind_some]; rfl
theorem orb_s587_15 : iterGuardedStack stepStack735 15 s587_0 = some s587_15 := by
  rw [show (15 : ℕ) = 4 + 11 by rfl, iter_add, orb_s587_4, Option.bind_some]; rfl
theorem orb_s587_25 : iterGuardedStack stepStack735 25 s587_0 = some s587_25 := by
  rw [show (25 : ℕ) = 15 + 10 by rfl, iter_add, orb_s587_15, Option.bind_some]; rfl
theorem orb_s587_49 : iterGuardedStack stepStack735 49 s587_0 = some s587_49 := by
  rw [show (49 : ℕ) = 25 + 24 by rfl, iter_add, orb_s587_25, Option.bind_some]; rfl
theorem orb_s587_54 : iterGuardedStack stepStack735 54 s587_0 = some s587_54 := by
  rw [show (54 : ℕ) = 49 + 5 by rfl, iter_add, orb_s587_49, Option.bind_some]; rfl
theorem orb_s587_55 : iterGuardedStack stepStack735 55 s587_0 = some s587_55 := by
  rw [show (55 : ℕ) = 54 + 1 by rfl, iter_add, orb_s587_54, Option.bind_some]; rfl
theorem orb_s587_79 : iterGuardedStack stepStack735 79 s587_0 = some s587_79 := by
  rw [show (79 : ℕ) = 55 + 24 by rfl, iter_add, orb_s587_55, Option.bind_some]; rfl
theorem orb_s587_85 : iterGuardedStack stepStack735 85 s587_0 = some s587_85 := by
  rw [show (85 : ℕ) = 79 + 6 by rfl, iter_add, orb_s587_79, Option.bind_some]; rfl
theorem orb_s587_109 : iterGuardedStack stepStack735 109 s587_0 = some s587_109 := by
  rw [show (109 : ℕ) = 85 + 24 by rfl, iter_add, orb_s587_85, Option.bind_some]; rfl
theorem orb_s587_118 : iterGuardedStack stepStack735 118 s587_0 = some s587_118 := by
  rw [show (118 : ℕ) = 109 + 9 by rfl, iter_add, orb_s587_109, Option.bind_some]; rfl
theorem orb_s587_119 : iterGuardedStack stepStack735 119 s587_0 = some s587_119 := by
  rw [show (119 : ℕ) = 118 + 1 by rfl, iter_add, orb_s587_118, Option.bind_some]; rfl
theorem orb_s587_133 : iterGuardedStack stepStack735 133 s587_0 = some s587_133 := by
  rw [show (133 : ℕ) = 119 + 14 by rfl, iter_add, orb_s587_119, Option.bind_some]; rfl

def s₀_587 : GuardedStackState StackMode TokL TokR := unswapLR s587_0

theorem init_valid_587 : evalOneSidedValid guardSpec s₀_587 = true := by decide
theorem init_compact_587 : s₀_587.L.length + s₀_587.R.length ≤ 6 := by decide

theorem init_reaches_587 :
    (init []) [tm587]⊢⁺ evalStackCfg s₀_587 := by
  refine ⟨3, by decide, ?_⟩
  have h1 : step tm587 (init []) = some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
    change step tm587 ((default : zB) <{{0}} (default : zB)) = _
    have hst : step tm587 (((0 : Fin 2) >> (default : zB)) <{{0}} (default : zB)) =
        some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
      simp [step, tm587, Tape.write, Tape.move]
    rwa [zero_cons_default_lb] at hst
  have h2 : step tm587 (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) =
      some (((1 : Fin 2) >> (default : zB)) <{{0}} ((1 : Fin 2) >> (default : zB))) := by
    have hst : step tm587 (((1 : Fin 2) >> (default : zB)) {{1}}> ((0 : Fin 2) >> (default : zB))) =
        some (((1 : Fin 2) >> (default : zB)) <{{0}} ((1 : Fin 2) >> (default : zB))) := by
      simp [step, tm587, Tape.write, Tape.move]
    rwa [zero_cons_default_lb] at hst
  have h3 : step tm587 (((1 : Fin 2) >> (default : zB)) <{{0}} ((1 : Fin 2) >> (default : zB))) =
      some ((default : zB) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
    simp [step, tm587, Tape.write, Tape.move]
  have htot : multiStep tm587 (init []) 3 =
      some ((default : zB) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : zB))) := by
    rw [multiStep_succ, h1, Option.bind_some,
        multiStep_succ, h2, Option.bind_some,
        multiStep_succ, h3, Option.bind_some]
    exact multiStep_zero tm587 _
  simpa [s₀_587, s587_0, unswapLR, evalStackCfg, flipCfg587, flipTape, swapLR, evalStackCfg735, permQ587,
    encGuardedHalf, specL, specR, list_pow_one_lb, ListBlank.append] using htot

theorem orbit_modes_visited_587 :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀_587 = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mER => exact ⟨0, unswapLR s587_0, by decide, rfl, rfl⟩
  | mDL => exact ⟨1, unswapLR s587_1, by decide, iterGuardedStack_unswapLR 1 _ _ orb_s587_1, rfl⟩
  | mAR => exact ⟨2, unswapLR s587_2, by decide, iterGuardedStack_unswapLR 2 _ _ orb_s587_2, rfl⟩
  | mCL => exact ⟨3, unswapLR s587_3, by decide, iterGuardedStack_unswapLR 3 _ _ orb_s587_3, rfl⟩
  | mBL => exact ⟨4, unswapLR s587_4, by decide, iterGuardedStack_unswapLR 4 _ _ orb_s587_4, rfl⟩

theorem orbit_growth_witness_587 :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀_587 = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀_587 = some s_g2 ∧
      12 ≤ guardedTotalBitLen specR specL s_g1 ∧
      guardedTotalBitLen specR specL s_g1 + 12 ≤ guardedTotalBitLen specR specL s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨15, 85, unswapLR s587_15, unswapLR s587_85, by decide, by decide, by decide,
    iterGuardedStack_unswapLR 15 _ _ orb_s587_15,
    iterGuardedStack_unswapLR 85 _ _ orb_s587_85,
    by decide, by decide, by decide⟩

theorem orbit_nd_growth_witness_587 :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀_587 = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀_587 = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide =>
           2 ≤ s_nd1.L.length ∧
           12 ≤ guardedStackBitLen specR s_nd1.L ∧
           guardedStackBitLen specR s_nd1.L + 12 ≤ guardedStackBitLen specR s_nd2.L
       | .rightSide =>
           2 ≤ s_nd1.R.length ∧
           12 ≤ guardedStackBitLen specL s_nd1.R ∧
           guardedStackBitLen specL s_nd1.R + 12 ≤ guardedStackBitLen specL s_nd2.R) :=
  ⟨25, 133, unswapLR s587_25, unswapLR s587_133, by decide, by decide, by decide,
    iterGuardedStack_unswapLR 25 _ _ orb_s587_25,
    iterGuardedStack_unswapLR 133 _ _ orb_s587_133,
    by decide, by decide, by decide⟩

theorem orbit_word_sweep_L_witness_587 :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀_587 = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.R001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨54, unswapLR s587_54, unswapLR s587_55, by decide,
    iterGuardedStack_unswapLR 54 _ _ orb_s587_54, rfl,
    3, [(.R1, 0), (.R0, 0), (.R1, 0), (.R001, 0)], rfl, by decide, ⟨(.R001, 3), rfl⟩⟩

theorem orbit_word_sweep_R_witness_587 :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀_587 = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.L011, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨118, unswapLR s587_118, unswapLR s587_119, by decide,
    iterGuardedStack_unswapLR 118 _ _ orb_s587_118, rfl,
    3, [(.L1, 0), (.L011, 0), (.L01, 0), (.L011, 2), (.L01, 0)], rfl, by decide, ⟨(.L011, 3), rfl⟩⟩

theorem assemble_587
    (h_wordL_inj : Function.Injective specL.word)
    (h_wordR_inj : Function.Injective specR.word)
    (h_modes : ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes)
    (h_toks : ∃ (toksL : List TokR) (toksR : List TokL),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokR, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokL, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)))
    (h_inj : ∀ s₁ s₂, evalOneSidedValid guardSpec735 s₁ = true → evalOneSidedValid guardSpec735 s₂ = true →
      evalStackCfg735 s₁ = evalStackCfg735 s₂ → s₁ = s₂)
    (h_frames : ∀ s, evalOneSidedValid guardSpec735 s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R)
    (h_nd : IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec735 s = true)
      (fun s => encGuardedHalf specR s.R))
    (h_coalL : ∀ s, evalOneSidedValid guardSpec735 s = true → GuardedCoalescedWord specL .L011 s.L)
    (h_coalR : ∀ s, evalOneSidedValid guardSpec735 s = true → GuardedCoalescedWord specR .R001 s.R)
    (h_step : ∀ s s', evalOneSidedValid guardSpec735 s = true → stepStack735 s = some s' →
      evalOneSidedValid guardSpec735 s' = true ∧ ∃ n,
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
    (h_halt : ∀ s, evalOneSidedValid guardSpec735 s = true → stepStack735 s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone)
    (h_depth : ∃ s_depth : ℕ → GuardedStackState StackMode TokR TokL,
      ∀ D : ℕ, evalOneSidedValid guardSpec735 (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length)
    (h_sweep : ∃ s_sweep : ℕ → GuardedStackState StackMode TokR TokL,
      ∀ D : ℕ, evalOneSidedValid guardSpec735 (s_sweep D) = true ∧
        ∃ s' n,
          stepStack735 (s_sweep D) = some s' ∧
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
    HasOneSidedWordStackReduction tm587 := by
  refine ⟨StackMode, TokL, TokR, 47, specR, specL, guardSpec, evalStackCfg, stepStack,
    fun cfg => ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s,
    modeIsRight587, modePfxR, modePfxL, .R001, .L011,
    by decide, by decide, by decide, h_wordR_inj, h_wordL_inj, h_modes, ?_,
    audit_valid_modes_587, ?_, fun _ => Iff.rfl, ?_, ?_,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => h_coalR (swapLR s) (by rwa [← evalOneSidedValid_587])⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => h_coalL (swapLR s) (by rwa [← evalOneSidedValid_587])⟩,
    ?_, ?_, ?_, ?_, ?_,
    ⟨s₀_587, init_valid_587, init_compact_587, init_reaches_587,
      orbit_growth_witness_587, orbit_nd_growth_witness_587,
      orbit_word_sweep_L_witness_587, orbit_word_sweep_R_witness_587,
      orbit_modes_visited_587⟩⟩
  · obtain ⟨tL, tR, ndL, ndR, lL1, lL5, lR1, lR5, lsum, htL, htR⟩ := h_toks
    exact ⟨tR, tL, ndR, ndL, lR1, lR5, lL1, lL5, by omega, htR, htL⟩
  · intro s₁ s₂ h1 h2 heq
    have hsw := h_inj (swapLR s₁) (swapLR s₂)
      (by rwa [← evalOneSidedValid_587]) (by rwa [← evalOneSidedValid_587]) (flipCfg587_inj heq)
    rcases s₁ with ⟨m1, r1, l1⟩; rcases s₂ with ⟨m2, r2, l2⟩
    simp only [swapLR, GuardedStackState.mk.injEq] at hsw
    rcases hsw with ⟨rfl, rfl, rfl⟩; rfl
  · intro s hs
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
      h_frames (swapLR s) (by rwa [← evalOneSidedValid_587])
    exact ⟨a2, a1, a4, a3, a6, a5, a8, a7, a10, a9, a12, a11⟩
  · intro s hs n
    have hs_sw : evalOneSidedValid guardSpec735 (swapLR s) = true := by
      rw [← evalOneSidedValid_587]; exact hs
    obtain ⟨ext, hne, hforb⟩ := h_nd (swapLR s) hs_sw n
    refine ⟨ext, hne, fun s' hs' hmatch => ?_⟩
    have hs'_sw : evalOneSidedValid guardSpec735 (swapLR s') = true := by
      rw [← evalOneSidedValid_587]; exact hs'
    exact hforb (swapLR s') hs'_sw hmatch
  · obtain ⟨q_elim, hq⟩ := audit_state_eliminated_587
    exact ⟨q_elim, fun s _ => hq s⟩
  · intro s s' hs hst
    simp only [stepStack, Option.map_eq_some_iff] at hst
    rcases hst with ⟨c', hc', rfl⟩
    obtain ⟨hc'_val, n, huj, hdirRL, hdirLR, hms⟩ :=
      h_step (swapLR s) c' (by rwa [← evalOneSidedValid_587]) hc'
    refine ⟨by simpa [evalOneSidedValid_587, swapLR, unswapLR] using hc'_val, n,
      unifiedJBLU_flip huj, ?_, ?_, multiStep_flip587 n _ _ hms⟩
    · intro h1 h2
      have hb1 : modeIsRight (swapLR s).mode = false := by
        simpa [modeIsRight587, swapLR] using h1
      have hb2 : modeIsRight c'.mode = true := by
        simpa [modeIsRight587, unswapLR] using h2
      exact finalStepDir_flip587 (hdirLR hb1 hb2)
    · intro h1 h2
      have hb1 : modeIsRight (swapLR s).mode = true := by
        simpa [modeIsRight587, swapLR] using h1
      have hb2 : modeIsRight c'.mode = false := by
        simpa [modeIsRight587, unswapLR] using h2
      exact finalStepDir_flip587 (hdirRL hb1 hb2)
  · intro s hs hnone
    have hnone' : stepStack735 (swapLR s) = none := by
      simp only [stepStack, Option.map_eq_none_iff] at hnone; exact hnone
    obtain ⟨nh, ch, hle, hms, hstop⟩ := h_halt (swapLR s) (by rwa [← evalOneSidedValid_587]) hnone'
    exact ⟨nh, flipCfg587 ch, hle, multiStep_flip587 nh _ _ hms, step_isNone_flip587 hstop⟩
  · obtain ⟨s_depth, hdp⟩ := h_depth
    refine ⟨fun D => unswapLR (s_depth D), fun D => ?_⟩
    obtain ⟨hv, hlen⟩ := hdp D
    exact ⟨by simpa [evalOneSidedValid_587, swapLR, unswapLR] using hv, by simp [unswapLR]; omega⟩
  · obtain ⟨s_sweep, hsw⟩ := h_sweep
    refine ⟨fun D => unswapLR (s_sweep D), fun D => ?_⟩
    obtain ⟨hv, s', n, hst, hge, huj, hdirRL, hdirLR, hms, hpop⟩ := hsw D
    refine ⟨by simpa [evalOneSidedValid_587, swapLR, unswapLR] using hv,
      unswapLR s', n, by simp [stepStack, swapLR, unswapLR, hst], hge,
      unifiedJBLU_flip huj, ?_, ?_, multiStep_flip587 n _ _ hms, ?_⟩
    · intro h1 h2
      have hb1 : modeIsRight (s_sweep D).mode = false := by
        simpa [modeIsRight587, unswapLR] using h1
      have hb2 : modeIsRight s'.mode = true := by
        simpa [modeIsRight587, unswapLR] using h2
      exact finalStepDir_flip587 (hdirLR hb1 hb2)
    · intro h1 h2
      have hb1 : modeIsRight (s_sweep D).mode = true := by
        simpa [modeIsRight587, unswapLR] using h1
      have hb2 : modeIsRight s'.mode = false := by
        simpa [modeIsRight587, unswapLR] using h2
      exact finalStepDir_flip587 (hdirRL hb1 hb2)
    · rcases hpop with hL | hR
      · exact Or.inr hL
      · exact Or.inl hR

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
