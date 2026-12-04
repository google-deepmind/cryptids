/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => none
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

def permQ : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 4
  | 4 => 2
  | 5 => 5

def invQ : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 2
  | 4 => 3
  | 5 => 5

private theorem invQ_permQ (q : Fin 6) : invQ (permQ q) = q := by match q with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
private theorem permQ_invQ (q : Fin 6) : permQ (invQ q) = q := by match q with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private def flipTape (t : Tape (Fin 2)) : Tape (Fin 2) :=
  { head := t.head, left := t.right, right := t.left }

private def flipCfg (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  { q := c.q.map permQ, tape := flipTape c.tape }

private def unflipCfg (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  { q := c.q.map invQ, tape := flipTape c.tape }

private theorem unflip_flip (c : Cfg (Fin 2) (Fin 6)) : unflipCfg (flipCfg c) = c := by
  rcases c with ⟨q, ⟨hd, L, R⟩⟩
  cases q with
  | none => rfl
  | some q' => simp [flipCfg, unflipCfg, flipTape, invQ_permQ]

private theorem flipCfg_inj {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : flipCfg c₁ = flipCfg c₂) : c₁ = c₂ := by
  have := congrArg unflipCfg h
  simpa [unflip_flip] using this

namespace Inner509

/-- Exact mirror of `target_tm` (this machine: `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB`). -/
def tm509 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => none
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

private theorem tm509_eq_00 : tm509 0 0 = some (some 1, Stmt.write 1 Dir.right) := rfl
private theorem tm509_eq_01 : tm509 0 1 = some (some 2, Stmt.write 1 Dir.left) := rfl
private theorem tm509_eq_10 : tm509 1 0 = some (some 0, Stmt.write 1 Dir.left) := rfl
private theorem tm509_eq_11 : tm509 1 1 = some (some 4, Stmt.write 0 Dir.right) := rfl
private theorem tm509_eq_20 : tm509 2 0 = some (some 3, Stmt.write 0 Dir.left) := rfl
private theorem tm509_eq_21 : tm509 2 1 = none := rfl
private theorem tm509_eq_30 : tm509 3 0 = some (some 1, Stmt.write 1 Dir.left) := rfl
private theorem tm509_eq_31 : tm509 3 1 = some (some 3, Stmt.write 1 Dir.left) := rfl
private theorem tm509_eq_40 : tm509 4 0 = some (some 1, Stmt.write 1 Dir.right) := rfl
private theorem tm509_eq_41 : tm509 4 1 = some (some 5, Stmt.write 1 Dir.right) := rfl
private theorem tm509_eq_50 : tm509 5 0 = some (some 0, Stmt.write 0 Dir.left) := rfl
private theorem tm509_eq_51 : tm509 5 1 = some (some 1, Stmt.write 0 Dir.right) := rfl

inductive IStackMode where
  | mAL
  | mBR
  | mDL
  | mER
  deriving DecidableEq, Repr

inductive ITokL where
  | L0
  | L1
  | L01
  | L001
  deriving DecidableEq, Repr

inductive ITokR where
  | R0
  | R1
  | R01
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) ITokL where
  word | .L0 => [0] | .L1 => [1] | .L01 => [0, 1] | .L001 => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) ITokR where
  word | .R0 => [0] | .R1 => [1] | .R01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : IStackMode → Bool | .mAL => false | .mBR => true | .mDL => false | .mER => true
def modePfxL : IStackMode → List (Fin 2) := fun _ => []
def modePfxR : IStackMode → List (Fin 2) := fun _ => []

def dfaSpecR : OneSidedWordStackDfa IStackMode ITokR ITokL 1 where
  topDown := true
  seed := fun _ _ _ => 0
  step := fun _ _ => 0
  acc := fun _ _ => true

def guardSpec : OneSidedWordStackGuard IStackMode ITokL ITokR 1 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.L0, _), (.L1, (d₂, _)), _ => decide (1 ≤ d₂.val)
    | (.L0, _), (.L01, (d₂, _)), f3? =>
        decide (d₂.val = 1) && (match f3? with | some (.L1, _) => true | _ => false)
    | (.L0, _), (.L001, _), _ => true
    | (.L0, _), (.L0, _), _ => false
    | (.L1, _), (t₂, _), _ => t₂ != .L1
    | (.L01, (d₁, _)), (.L1, _), _ => decide (1 ≤ d₁.val)
    | (.L01, _), (.L01, _), _ => false
    | (.L01, _), (.L0, (d₂, _)), f3? =>
        !(decide (d₂.val = 0) && (match f3? with | some (.L1, _) => true | _ => false))
    | (.L01, _), (.L001, _), _ => true
    | (.L001, _), (.L001, _), _ => false
    | (.L001, _), (.L1, _), _ => false
    | (.L001, _), (.L01, _), _ => true
    | (.L001, _), (.L0, (d₂, _)), f3? =>
        !(decide (d₂.val = 0) && (match f3? with | some (.L1, _) => true | _ => false))
  winOkR
    | (.R0, (d₁, _)), (.R1, (d₂, _)), _ => decide (d₁.val = 0 ∧ 1 ≤ d₂.val)
    | (.R0, _), _, _ => false
    | (.R01, _), (.R0, _), _ => true
    | (.R01, _), _, _ => false
    | (.R1, _), (.R0, _), _ => true
    | (.R1, _), (.R01, _), _ => true
    | (.R1, _), (.R1, _), _ => false
  tailOkL | (.L0, _) => false | _ => true
  tailOkR | (.R0, _) => false | _ => true
  dfa := .rightSide dfaSpecR

def pushLOne : List (ITokL × ℕ) → List (ITokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + 1) :: rest
  | L => (.L1, 0) :: L

def pushLZero : List (ITokL × ℕ) → List (ITokL × ℕ)
  | [] => []
  | (.L0, d) :: r => (.L0, d + 1) :: r
  | (.L1, 0) :: (.L01, dr) :: r => (.L01, dr + 1) :: r
  | (.L1, 0) :: (.L0, 0) :: (.L1, d2) :: r2 => (.L01, 1) :: (.L1, d2 - 1) :: r2
  | (.L1, 0) :: r => (.L01, 0) :: r
  | (.L1, d + 1) :: r => (.L0, 0) :: (.L1, d + 1) :: r
  | (.L01, 0) :: (.L001, dr) :: r => (.L001, dr + 1) :: r
  | (.L01, 0) :: r => (.L001, 0) :: r
  | (.L01, 1) :: (.L1, d2) :: r2 => (.L0, 0) :: (.L01, 1) :: (.L1, d2) :: r2
  | (.L01, d + 1) :: r => (.L001, 0) :: (.L01, d) :: r
  | (.L001, d) :: r => (.L0, 0) :: (.L001, d) :: r

def pushL01 (k : ℕ) : List (ITokL × ℕ) → List (ITokL × ℕ)
  | [] => [(.L01, k)]
  | (.L01, d) :: r => (.L01, d + k + 1) :: r
  | (.L1, d) :: r =>
      match k with
      | 0 => (.L0, 0) :: (.L1, d + 1) :: r
      | k' + 1 => (.L01, k' + 1) :: (.L1, d) :: r
  | (.L0, 0) :: (.L1, d2) :: r2 => (.L01, k + 1) :: (.L1, d2 - 1) :: r2
  | L => (.L01, k) :: L

def pushL001 (k : ℕ) : List (ITokL × ℕ) → List (ITokL × ℕ)
  | [] => [(.L001, k)]
  | (.L001, d) :: r => (.L001, d + k + 1) :: r
  | (.L1, d) :: r =>
      match k with
      | 0 => (.L0, 1) :: (.L1, d + 1) :: r
      | k' + 1 => (.L001, k') :: (.L0, 1) :: (.L1, d + 1) :: r
  | (.L0, 0) :: (.L1, d2) :: r2 =>
      match k with
      | 0 => (.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2
      | k' + 1 => (.L001, k') :: (.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2
  | L => (.L001, k) :: L

def pushL001m : ℕ → List (ITokL × ℕ) → List (ITokL × ℕ)
  | 0, L => L
  | m + 1, L => pushL001 m L

def pushL010m : ℕ → List (ITokL × ℕ) → List (ITokL × ℕ)
  | 0, L => L
  | 1, L => pushLZero (pushLOne (pushLZero L))
  | m + 2, L => pushL01 0 (pushL001 m (pushLZero L))

def popLBit : List (ITokL × ℕ) → List (ITokL × ℕ)
  | [] => []
  | (.L0, 0) :: r => r
  | (.L0, d + 1) :: r => (.L0, d) :: r
  | (.L1, 0) :: r => r
  | (.L1, d + 1) :: r => (.L1, d) :: r
  | (.L01, 0) :: r => pushLOne r
  | (.L01, d + 1) :: r => pushLOne (pushL01 d r)
  | (.L001, 0) :: r => pushL01 0 r
  | (.L001, d + 1) :: r => pushL01 0 ((.L001, d) :: r)

def pushROnesSucc (k : ℕ) : List (ITokR × ℕ) → List (ITokR × ℕ)
  | (.R1, d) :: r => (.R1, d + k + 1) :: r
  | R => (.R1, k) :: R

def pushROne (R : List (ITokR × ℕ)) : List (ITokR × ℕ) := pushROnesSucc 0 R

def pushRZero : List (ITokR × ℕ) → List (ITokR × ℕ)
  | [] => []
  | (.R1, 0) :: (.R01, dr) :: r => (.R01, dr + 1) :: r
  | (.R1, 0) :: r => (.R01, 0) :: r
  | (.R1, d + 1) :: r => (.R0, 0) :: (.R1, d + 1) :: r
  | R => (.R0, 0) :: R

def pushR01 (k : ℕ) : List (ITokR × ℕ) → List (ITokR × ℕ)
  | [] => [(.R01, k)]
  | (.R01, d) :: r => (.R01, d + k + 1) :: r
  | (.R1, d) :: r =>
      match k with
      | 0 => (.R0, 0) :: (.R1, d + 1) :: r
      | k' + 1 => (.R01, k') :: (.R0, 0) :: (.R1, d + 1) :: r
  | R => (.R01, k) :: R

def pushR6b1 (R : List (ITokR × ℕ)) : List (ITokR × ℕ) :=
  (.R01, 0) :: (.R0, 0) :: pushROnesSucc 2 R

def pushR6bm : ℕ → List (ITokR × ℕ) → List (ITokR × ℕ)
  | 0, R => R
  | k + 1, R => pushR6b1 (pushR6bm k R)

def isR1Head : List (ITokR × ℕ) → Bool
  | (.R1, _) :: _ => true
  | _ => false

def finishC : List (ITokL × ℕ) → List (ITokR × ℕ) → GuardedStackState IStackMode ITokL ITokR
  | [], Rc => ⟨.mDL, [], pushRZero Rc⟩
  | (.L0, 0) :: tail, Rc => ⟨.mDL, tail, pushRZero Rc⟩
  | (.L0, 1) :: tail, Rc => ⟨.mDL, pushLZero tail, pushRZero Rc⟩
  | (.L0, 2) :: tail, Rc => ⟨.mAL, tail, pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, 3) :: tail, Rc => ⟨.mBR, pushLOne tail, pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, 4) :: tail, Rc => ⟨.mBR, pushLOne (pushLZero tail), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, 5) :: tail, Rc => ⟨.mBR, pushLOne (pushLZero (pushLZero tail)), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, d + 6) :: tail, Rc => ⟨.mBR, pushLOne ((.L0, d + 2) :: tail), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L01, 0) :: tail, Rc => ⟨.mDL, tail, pushROne (pushRZero Rc)⟩
  | (.L01, 1) :: tail, Rc => ⟨.mER, pushLZero tail, pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L01, d + 2) :: tail, Rc => ⟨.mER, pushLZero (pushL01 d tail), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L001, d) :: tail, Rc =>
      let r1 := pushR01 0 (pushRZero Rc)
      let r2 := pushR6bm (d / 2) r1
      if d % 2 == 0 then ⟨.mDL, tail, r2⟩
      else finishC tail (pushROnesSucc 2 r2)
  | (.L1, _) :: tail, Rc => ⟨.mDL, tail, pushRZero Rc⟩

def transBR1 (L : List (ITokL × ℕ)) (rd : ℕ) (rrest : List (ITokR × ℕ)) :
    GuardedStackState IStackMode ITokL ITokR :=
  let lb := pushL010m ((rd + 1) / 3) L
  match (rd + 1) % 3 with
  | 0 => ⟨.mBR, lb, rrest⟩
  | 1 => ⟨.mER, pushLZero lb, rrest⟩
  | _ => ⟨.mDL, lb, pushR01 0 rrest⟩

def evalStackCfg (s : GuardedStackState IStackMode ITokL ITokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAL => (encGuardedHalf specL s.L) <{{0}} (encGuardedHalf specR s.R)
  | .mBR => (encGuardedHalf specL s.L) {{1}}> (encGuardedHalf specR s.R)
  | .mDL => (encGuardedHalf specL s.L) <{{3}} (encGuardedHalf specR s.R)
  | .mER => (encGuardedHalf specL s.L) {{4}}> (encGuardedHalf specR s.R)

def stepStack (s : GuardedStackState IStackMode ITokL ITokR) :
    Option (GuardedStackState IStackMode ITokL ITokR) :=
  match s.mode with
  | .mAL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], s.R⟩
      | (.L1, 0) :: rest => some (finishC rest (pushROne s.R))
      | (.L1, _ + 1) :: _ => none
      | L => some ⟨.mBR, pushLOne (popLBit L), s.R⟩
  | .mBR =>
      match s.R with
      | [] => some ⟨.mAL, s.L, [(.R1, 0)]⟩
      | (.R0, _) :: rest => some ⟨.mAL, s.L, pushROne rest⟩
      | (.R01, 0) :: rest => some ⟨.mAL, s.L, pushROnesSucc 1 rest⟩
      | (.R01, d + 1) :: rest => some ⟨.mAL, s.L, (.R1, 1) :: (.R01, d) :: rest⟩
      | (.R1, d) :: rest => some (transBR1 s.L d rest)
  | .mER =>
      match s.R with
      | [] => some ⟨.mBR, pushLOne s.L, []⟩
      | (.R01, d) :: rest => some ⟨.mER, pushL01 d s.L, rest⟩
      | (.R0, _) :: (.R1, rd) :: rrest => some (transBR1 (pushLOne s.L) rd rrest)
      | (.R0, _) :: _ => none
      | (.R1, d) :: rest =>
          let q3 := (d + 1) / 3
          let lb := pushL001m q3 s.L
          match (d + 1) % 3 with
          | 0 => some ⟨.mER, lb, rest⟩
          | 1 =>
              if q3 ≥ 1 then some ⟨.mDL, popLBit lb, pushR01 0 rest⟩
              else
                match s.L with
                | [] => some ⟨.mDL, [], pushR01 0 rest⟩
                | (.L1, _) :: _ => none
                | (tl, ld) :: lrest =>
                    if ld ≤ 1 then some ⟨.mDL, popLBit ((tl, ld) :: lrest), pushR01 0 rest⟩
                    else some ⟨.mAL, pushLOne ((tl, ld) :: lrest), rest⟩
          | _ =>
              match rest with
              | (.R0, 0) :: (.R1, rd) :: rrest =>
                  some (transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest)
              | _ => some ⟨.mBR, pushLZero (pushLOne lb), rest⟩
  | .mDL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], pushROnesSucc 1 s.R⟩
      | (.L0, 0) :: (.L1, ld) :: r2 => some ⟨.mER, pushLZero (popLBit ((.L1, ld) :: r2)), pushROne s.R⟩
      | (.L0, 0) :: (.L01, 0) :: r2 => some (finishC r2 (pushROnesSucc 2 s.R))
      | (.L0, 0) :: (.L01, ld + 1) :: r2 => some (finishC (pushL01 ld r2) (pushROnesSucc 2 s.R))
      | (.L0, 0) :: (.L001, 0) :: r2 => some ⟨.mBR, pushLOne (pushLOne r2), pushROnesSucc 1 s.R⟩
      | (.L0, 0) :: (.L001, ld + 1) :: r2 => some ⟨.mBR, pushLOne (pushLOne ((.L001, ld) :: r2)), pushROnesSucc 1 s.R⟩
      | (.L0, 0) :: _ => none
      | (.L0, 1) :: rest => some ⟨.mAL, rest, pushROnesSucc 1 s.R⟩
      | (.L0, 2) :: rest => some ⟨.mBR, pushLOne rest, pushROnesSucc 1 s.R⟩
      | (.L0, 3) :: rest => some ⟨.mBR, pushLOne (pushLZero rest), pushROnesSucc 1 s.R⟩
      | (.L0, 4) :: rest => some ⟨.mBR, pushLOne (pushLZero (pushLZero rest)), pushROnesSucc 1 s.R⟩
      | (.L0, d + 5) :: rest => some ⟨.mBR, pushLOne ((.L0, d + 2) :: rest), pushROnesSucc 1 s.R⟩
      | (.L01, d) :: rest =>
          if !isR1Head s.R then some ⟨.mDL, rest, pushR01 d s.R⟩
          else
            match d with
            | 0 => some ⟨.mER, pushLZero rest, pushROne s.R⟩
            | d' + 1 => some ⟨.mER, pushLZero (pushL01 d' rest), pushROne s.R⟩
      | (.L001, d) :: rest =>
          let rm := pushR6bm ((d + 1) / 2) s.R
          if (d + 1) % 2 == 0 then some ⟨.mDL, rest, rm⟩
          else some (finishC rest (pushROnesSucc 2 rm))
      | (.L1, d) :: rest => some ⟨.mDL, rest, pushROnesSucc d s.R⟩

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s : GuardedStackState IStackMode ITokL ITokR, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState IStackMode ITokL ITokR := ⟨.mBR, [(.L1, 0)], []⟩

-- Section 2: Encodings, Validity Preservation, Injectivity & Nowhere-Dense

private theorem pow_zero_l {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
theorem pow_one_l {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
theorem pow_succ_l {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ (l ^ n) := rfl

private theorem pow_add_l {α : Type*} (l : List α) (m n : ℕ) : l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => simp [pow_zero_l]
  | succ m ih => rw [Nat.succ_add, pow_succ_l, pow_succ_l, ih, List.append_assoc]

private theorem pow_succ_right_l {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = (l ^ n) ++ l := by
  simpa [pow_one_l] using pow_add_l l n 1

private theorem pow_len {α : Type*} (l : List α) (n : ℕ) : (l ^ n).length = l.length * n := by
  induction n with
  | zero => simp [pow_zero_l]
  | succ n ih => rw [pow_succ_l, List.length_append, ih, Nat.mul_succ]; omega

private theorem pow_replicate {α : Type*} (a : α) : ∀ n : ℕ, ([a] : List α) ^ n = List.replicate n a
  | 0 => rfl
  | n + 1 => by rw [pow_succ_l, pow_replicate a n, List.replicate_succ]; rfl

theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep tm509 cfg (n + 1) = (multiStep tm509 cfg n).bind (step tm509) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep tm509 cfg 0 = some cfg := rfl

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep tm509 c₁ m = some c₂) (h2 : multiStep tm509 c₂ n = some c₃) :
    multiStep tm509 c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans tm509 c₁ c₂ c₃ m n h1 h2

theorem checkOrbitAt_exists {S : Type*} (stepF : S → Option S) (s₀ : S) {n : ℕ} {pred : S → Bool}
    (h : (match iterGuardedStack stepF n s₀ with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepF n s₀ = some s ∧ pred s = true := by
  cases hi : iterGuardedStack stepF n s₀ with
  | none => rw [hi] at h; cases h
  | some s => rw [hi] at h; exact ⟨s, rfl, h⟩

@[simp] private lemma tag_eq0_iff (d : ℕ) : (tagWordStackCount d).1.val = 0 ↔ d = 0 := by
  rcases d with _ | _ | d <;> simp [tagWordStackCount]

@[simp] private lemma tag_eq1_iff (d : ℕ) : (tagWordStackCount d).1.val = 1 ↔ d = 1 := by
  rcases d with _ | _ | d <;> (simp [tagWordStackCount]; try omega)

@[simp] private lemma tag_ge1_iff (d : ℕ) : 1 ≤ (tagWordStackCount d).1.val ↔ 1 ≤ d := by
  rcases d with _ | _ | d <;> simp [tagWordStackCount]

@[simp] private lemma tag_0_val : (tagWordStackCount 0).1 = (0 : Fin 5) := rfl
@[simp] private lemma tag_0_nat : (tagWordStackCount 0).1.val = 0 := rfl
@[simp] private lemma tag_succ_ge1 (n : ℕ) : 1 ≤ (tagWordStackCount (n + 1)).1.val := by
  rcases n with _ | _ | _ <;> simp [tagWordStackCount]
@[simp] private lemma tag_succ_ne0 (n : ℕ) : (tagWordStackCount (n + 1)).1 ≠ 0 := by
  intro h; have h1 := tag_succ_ge1 n; rw [h] at h1; exact absurd h1 (by decide)

private theorem win_cons_iff {Tok : Type*}
    (winOk : Tok × WordStackCountTag → Tok × WordStackCountTag → Option (Tok × WordStackCountTag) → Bool)
    (t₁ : Tok) (d₁ : ℕ) (t₂ : Tok) (d₂ : ℕ) (rs : List (Tok × ℕ)) :
    checkWordStackWindows winOk ((t₁, d₁) :: (t₂, d₂) :: rs) = true ↔
      (winOk (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (rs.head?.map fun x => (x.1, tagWordStackCount x.2)) = true ∧
       checkWordStackWindows winOk ((t₂, d₂) :: rs) = true) := by
  cases rs <;> simp [checkWordStackWindows]

theorem winL_tail {L : List (ITokL × ℕ)} (hw : checkWordStackWindows guardSpec.winOkL L = true) :
    checkWordStackWindows guardSpec.winOkL L.tail = true := by
  cases L with | nil => rfl | cons _ _ => exact OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hw

theorem winR_tail {R : List (ITokR × ℕ)} (hw : checkWordStackWindows guardSpec.winOkR R = true) :
    checkWordStackWindows guardSpec.winOkR R.tail = true := by
  cases R with | nil => rfl | cons _ _ => exact OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hw

private theorem tailL_tail {x : ITokL × ℕ} {rs : List (ITokL × ℕ)} (hne : rs ≠ [])
    (ht : checkWordStackTail guardSpec.tailOkL (x :: rs) = true) :
    checkWordStackTail guardSpec.tailOkL rs = true :=
  OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL hne ht

private theorem tailR_tail {x : ITokR × ℕ} {rs : List (ITokR × ℕ)} (hne : rs ≠ [])
    (ht : checkWordStackTail guardSpec.tailOkR (x :: rs) = true) :
    checkWordStackTail guardSpec.tailOkR rs = true :=
  OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR hne ht

private theorem tailL_tail_all (x : ITokL × ℕ) (rs : List (ITokL × ℕ))
    (ht : checkWordStackTail guardSpec.tailOkL (x :: rs) = true) :
    checkWordStackTail guardSpec.tailOkL rs = true := by
  cases rs with | nil => rfl | cons _ _ => exact tailL_tail (by simp) ht

private theorem tailR_tail_all (x : ITokR × ℕ) (rs : List (ITokR × ℕ))
    (ht : checkWordStackTail guardSpec.tailOkR (x :: rs) = true) :
    checkWordStackTail guardSpec.tailOkR rs = true := by
  cases rs with | nil => rfl | cons _ _ => exact tailR_tail (by simp) ht

private theorem tailL_change_head (t : ITokL) (hne : t ≠ .L0) (d₁ d₂ : ℕ) (rs : List (ITokL × ℕ))
    (ht : checkWordStackTail guardSpec.tailOkL ((t, d₁) :: rs) = true) :
    checkWordStackTail guardSpec.tailOkL ((t, d₂) :: rs) = true := by
  cases rs with
  | nil => cases t with | L0 => exact absurd rfl hne | L1 | L01 | L001 => rfl
  | cons _ _ => exact ht

private theorem tailR_change_head (t : ITokR) (hne : t ≠ .R0) (d₁ d₂ : ℕ) (rs : List (ITokR × ℕ))
    (ht : checkWordStackTail guardSpec.tailOkR ((t, d₁) :: rs) = true) :
    checkWordStackTail guardSpec.tailOkR ((t, d₂) :: rs) = true := by
  cases rs with
  | nil => cases t with | R0 => exact absurd rfl hne | R1 | R01 => rfl
  | cons _ _ => exact ht

private theorem tailL_head_replace (a b y : ITokL × ℕ) (rs : List (ITokL × ℕ))
    (ht : checkWordStackTail guardSpec.tailOkL (a :: y :: rs) = true) :
    checkWordStackTail guardSpec.tailOkL (b :: y :: rs) = true := ht

private theorem tailR_head_replace (a b y : ITokR × ℕ) (rs : List (ITokR × ℕ))
    (ht : checkWordStackTail guardSpec.tailOkR (a :: y :: rs) = true) :
    checkWordStackTail guardSpec.tailOkR (b :: y :: rs) = true := ht

theorem valid_implies_parts {s : GuardedStackState IStackMode ITokL ITokR}
    (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackWindows guardSpec.winOkL s.L = true ∧
    checkWordStackWindows guardSpec.winOkR s.R = true ∧
    checkWordStackTail guardSpec.tailOkL s.L = true ∧
    checkWordStackTail guardSpec.tailOkR s.R = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts] at hv
  exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩

theorem valid_mk {m : IStackMode} {L : List (ITokL × ℕ)} {R : List (ITokR × ℕ)}
    (hwL : checkWordStackWindows guardSpec.winOkL L = true)
    (hwR : checkWordStackWindows guardSpec.winOkR R = true)
    (htL : checkWordStackTail guardSpec.tailOkL L = true)
    (htR : checkWordStackTail guardSpec.tailOkR R = true) :
    evalOneSidedValid guardSpec ⟨m, L, R⟩ = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  exact ⟨rfl, rfl, hwL, hwR, htL, htR, by simp [evalOneSidedDfa, guardSpec, dfaSpecR]⟩

private theorem default_head_lb : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_lb : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem eq_zero_cons_tail {t : ListBlank (Fin 2)} (hr : t.head = 0) :
    t = (0 : Fin 2) >> t.tail := by
  apply ListBlank.ext; intro i; cases i with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons, hr]
  | succ k => simp [ListBlank.nth_succ, ListBlank.tail_cons]

theorem encL_nil : encGuardedHalf specL [] = default := rfl
theorem encR_nil : encGuardedHalf specR [] = default := rfl
private theorem encL_L0 (d : ℕ) (Ls : List (ITokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: Ls) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
theorem encL_L1 (d : ℕ) (Ls : List (ITokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: Ls) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
theorem encL_L01 (d : ℕ) (Ls : List (ITokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: Ls) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
private theorem encL_L001 (d : ℕ) (Ls : List (ITokL × ℕ)) :
    encGuardedHalf specL ((.L001, d) :: Ls) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
private theorem encR_R0 (d : ℕ) (Rs : List (ITokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: Rs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]
theorem encR_R1 (d : ℕ) (Rs : List (ITokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: Rs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]
theorem encR_R01 (d : ℕ) (Rs : List (ITokR × ℕ)) :
    encGuardedHalf specR ((.R01, d) :: Rs) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]

private theorem validL_L0_inv {d : ℕ} {rest : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL ((.L0, d) :: rest) = true)
    (ht : checkWordStackTail guardSpec.tailOkL ((.L0, d) :: rest) = true) :
    (∃ d2 r2, rest = (.L1, d2) :: r2 ∧ 1 ≤ d2) ∨
    (∃ d3 r3, rest = (.L01, 1) :: (.L1, d3) :: r3) ∨
    (∃ d2 r2, rest = (.L001, d2) :: r2) := by
  cases rest with
  | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
  | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩
      rw [win_cons_iff] at hw
      cases t2 with
      | L0 => simp [guardSpec] at hw
      | L1 =>
          have hd : 1 ≤ d2 := by simpa [guardSpec] using hw.1
          exact Or.inl ⟨d2, r2, rfl, hd⟩
      | L01 =>
          have h1 := hw.1
          simp only [guardSpec, Bool.and_eq_true, decide_eq_true_eq, tag_eq1_iff] at h1
          cases r2 with
          | nil => simp at h1
          | cons f3 r3 =>
              rcases f3 with ⟨t3, d3⟩
              cases t3 <;> simp at h1
              subst h1; exact Or.inr (Or.inl ⟨d3, r3, rfl⟩)
      | L001 => exact Or.inr (Or.inr ⟨d2, r2, rfl⟩)

private theorem validR_R0_inv {d : ℕ} {rest : List (ITokR × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkR ((.R0, d) :: rest) = true)
    (ht : checkWordStackTail guardSpec.tailOkR ((.R0, d) :: rest) = true) :
    d = 0 ∧ ∃ d2 r2, rest = (.R1, d2) :: r2 ∧ 1 ≤ d2 ∧
      checkWordStackWindows guardSpec.winOkR ((.R1, d2) :: r2) = true ∧
      checkWordStackTail guardSpec.tailOkR ((.R1, d2) :: r2) = true := by
  cases rest with
  | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
  | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩
      rw [win_cons_iff] at hw
      have ht2 := tailR_tail (by simp) ht
      cases t2 with
      | R0 | R01 => simp [guardSpec] at hw
      | R1 =>
          have h1 := hw.1
          simp only [guardSpec, decide_eq_true_eq, tag_eq0_iff, tag_ge1_iff] at h1
          exact ⟨h1.1, d2, r2, rfl, h1.2, hw.2, ht2⟩

private theorem isR1Head_of_validR_not_R1_after {t : ITokR} {d : ℕ} {rs : List (ITokR × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkR ((t, d) :: rs) = true)
    (ht_ne : t = .R1 ∨ t = .R01) : isR1Head rs = false := by
  cases rs with
  | nil => rfl
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      rw [win_cons_iff] at hw
      rcases ht_ne with rfl | rfl <;> cases tg <;> simp [guardSpec] at hw <;> rfl

private theorem encR_head_zero_of_not_isR1Head : ∀ {R : List (ITokR × ℕ)},
    isR1Head R = false → (encGuardedHalf specR R).head = 0
  | [], _ => rfl
  | (.R1, _) :: _, h => by simp [isR1Head] at h
  | (.R0, _) :: rs, _ => by rw [encR_R0, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]
  | (.R01, _) :: rs, _ => by rw [encR_R01, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]

private theorem encL_pushLOne (L : List (ITokL × ℕ)) :
    encGuardedHalf specL (pushLOne L) = (1 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => simp [pushLOne, encL_L1, encL_nil, pow_one_l, ListBlank.append]
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | L1 => simp only [pushLOne, encL_L1, pow_succ_l, append_assoc_lb]; rfl
    | L0 | L01 | L001 => simp [pushLOne, encL_L1, pow_one_l, ListBlank.append]

private theorem validL_pushLOne {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (pushLOne L) = true ∧
    checkWordStackTail guardSpec.tailOkL (pushLOne L) = true := by
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          have hwt : checkWordStackWindows guardSpec.winOkL ((.L1, d + 1) :: rs) = true := by
            cases rs with
            | nil => rfl
            | cons f2 r2 =>
                rcases f2 with ⟨t2, d2⟩
                rw [win_cons_iff] at hw ⊢
                refine ⟨?_, hw.2⟩
                have h1 := hw.1
                cases t2 <;> simp [guardSpec] at h1 ⊢
          have htt : checkWordStackTail guardSpec.tailOkL ((.L1, d + 1) :: rs) = true :=
            tailL_change_head .L1 (by decide) d (d + 1) rs ht
          exact ⟨hwt, htt⟩
      | L0 =>
          refine ⟨?_, ht⟩
          change checkWordStackWindows guardSpec.winOkL ((.L1, 0) :: (.L0, d) :: rs) = true
          rw [win_cons_iff]; exact ⟨rfl, hw⟩
      | L01 =>
          refine ⟨?_, ht⟩
          change checkWordStackWindows guardSpec.winOkL ((.L1, 0) :: (.L01, d) :: rs) = true
          rw [win_cons_iff]; exact ⟨rfl, hw⟩
      | L001 =>
          refine ⟨?_, ht⟩
          change checkWordStackWindows guardSpec.winOkL ((.L1, 0) :: (.L001, d) :: rs) = true
          rw [win_cons_iff]; exact ⟨rfl, hw⟩

private theorem winL_head_L01_lift {d d' : ℕ} {rs : List (ITokL × ℕ)} (hle : 1 ≤ d → 1 ≤ d')
    (hw : checkWordStackWindows guardSpec.winOkL ((.L01, d) :: rs) = true) :
    checkWordStackWindows guardSpec.winOkL ((.L01, d') :: rs) = true := by
  cases rs with
  | nil => rfl
  | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩
      have h1 := hw.1
      cases t2 with
      | L1 => simp [guardSpec] at h1 ⊢; exact hle h1
      | L01 => simp [guardSpec] at h1
      | L001 => simp [guardSpec]
      | L0 => exact h1

private theorem encL_pushLZero {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    encGuardedHalf specL (pushLZero L) = (0 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => rw [pushLZero, encL_nil, zero_cons_default_lb]
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | L0 => simp only [pushLZero, encL_L0, pow_succ_l, append_assoc_lb]; rfl
      | L001 => simp only [pushLZero, encL_L0, encL_L001]; rfl
      | L1 =>
          cases d1 with
          | zero =>
              cases r1 with
              | nil => simp [pushLZero, encL_L01, encL_L1, pow_one_l, ListBlank.append]
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
                  | L01 => simp only [pushLZero, encL_L01, encL_L1, pow_succ_l, append_assoc_lb, ListBlank.append]; rfl
                  | L001 => simp only [pushLZero, encL_L01, encL_L1, encL_L001]; rfl
                  | L0 =>
                      cases d2 with
                      | succ d2' => simp [pushLZero, encL_L01, encL_L1, encL_L0, pow_one_l, ListBlank.append]
                      | zero =>
                          cases r2 with
                          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
                          | cons f3 r3 =>
                              rcases f3 with ⟨t3, d3⟩
                              cases t3 with
                              | L1 =>
                                  have hw1 := winL_tail hw; have ht1 := tailL_tail (by simp) ht
                                  obtain ⟨d3', r3', heq, hd3⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw1 ht1
                                  · injection heq with hf _; injection hf with _ hd; subst hd
                                    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
                                    simp only [pushLZero, encL_L01, encL_L1, encL_L0, Nat.add_sub_cancel]
                                    rw [show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl,
                                      pow_one_l, pow_one_l, pow_succ_l ([1] : List (Fin 2)) k,
                                      pow_succ_l ([1] : List (Fin 2)) (k + 1), pow_succ_l ([1] : List (Fin 2)) k]
                                    simp [ListBlank.append]
                                  all_goals cases heq
                              | L0 | L01 | L001 =>
                                  simp [pushLZero, encL_L01, encL_L1, encL_L0, pow_one_l, ListBlank.append]
          | succ d1' => simp only [pushLZero, encL_L0, encL_L1]; rfl
      | L01 =>
          cases d1 with
          | zero =>
              cases r1 with
              | nil => simp only [pushLZero, encL_L001, encL_L01]; rfl
              | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                | L001 =>
                    simp only [pushLZero, encL_L001, encL_L01]
                    rw [pow_succ_l ([0, 0, 1] : List (Fin 2)) (d2 + 1), pow_one_l, append_assoc_lb]
                    simp [ListBlank.append]
                | L0 | L1 | L01 => simp only [pushLZero, encL_L001, encL_L01]; rfl
          | succ d1' =>
              cases d1' with
              | zero =>
                  cases r1 with
                  | nil =>
                      simp only [pushLZero, encL_L001, encL_L01]
                      rw [show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl]; rfl
                  | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                    | L1 => simp only [pushLZero, encL_L0, encL_L01]; rfl
                    | L0 | L01 | L001 =>
                        simp only [pushLZero, encL_L001, encL_L01]
                        rw [show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl]; rfl
              | succ d1'' => simp only [pushLZero, encL_L001, encL_L01, pow_succ_l, append_assoc_lb, ListBlank.append]; rfl

private theorem validL_pushLZero {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (pushLZero L) = true ∧
    checkWordStackTail guardSpec.tailOkL (pushLZero L) = true := by
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      have hw1 := winL_tail hw; have ht1 := tailL_tail_all (t1, d1) r1 ht
      dsimp only [List.tail_cons] at hw1
      cases t1 with
      | L0 =>
          refine ⟨?_, ?_⟩
          · obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hw ht
            · change checkWordStackWindows guardSpec.winOkL ((.L0, d1 + 1) :: (.L1, d2) :: r2) = true
              rw [win_cons_iff]; exact ⟨by simp [guardSpec, hd2], hw1⟩
            · change checkWordStackWindows guardSpec.winOkL ((.L0, d1 + 1) :: (.L01, 1) :: (.L1, d3) :: r3) = true
              rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw1⟩
            · change checkWordStackWindows guardSpec.winOkL ((.L0, d1 + 1) :: (.L001, d2) :: r2) = true
              rw [win_cons_iff]; exact ⟨rfl, hw1⟩
          · cases r1 with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht | cons _ _ => exact ht1
      | L001 =>
          change checkWordStackWindows guardSpec.winOkL ((.L0, 0) :: (.L001, d1) :: r1) = true ∧
            checkWordStackTail guardSpec.tailOkL ((.L0, 0) :: (.L001, d1) :: r1) = true
          refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
      | L1 =>
          cases d1 with
          | zero =>
              cases r1 with
              | nil => exact ⟨rfl, rfl⟩
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, d2⟩
                  have hw2 := winL_tail hw1; have ht2 := tailL_tail_all (t2, d2) r2 ht1
                  dsimp only [List.tail_cons] at hw2
                  cases t2 with
                  | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
                  | L01 =>
                      change checkWordStackWindows guardSpec.winOkL ((.L01, d2 + 1) :: r2) = true ∧
                        checkWordStackTail guardSpec.tailOkL ((.L01, d2 + 1) :: r2) = true
                      exact ⟨winL_head_L01_lift (fun _ => by omega) hw1, tailL_change_head .L01 (by decide) d2 (d2 + 1) r2 ht1⟩
                  | L001 =>
                      change checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: (.L001, d2) :: r2) = true ∧
                        checkWordStackTail guardSpec.tailOkL ((.L01, 0) :: (.L001, d2) :: r2) = true
                      refine ⟨?_, ht1⟩; rw [win_cons_iff]; exact ⟨rfl, hw1⟩
                  | L0 =>
                      cases d2 with
                      | succ d2' =>
                          change checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: (.L0, d2' + 1) :: r2) = true ∧
                            checkWordStackTail guardSpec.tailOkL ((.L01, 0) :: (.L0, d2' + 1) :: r2) = true
                          refine ⟨?_, ht1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw1⟩
                      | zero =>
                          cases r2 with
                          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
                          | cons f3 r3 =>
                              rcases f3 with ⟨t3, d3⟩
                              cases t3 with
                              | L1 =>
                                  have hL1 : checkWordStackWindows guardSpec.winOkL ((.L1, d3 - 1) :: r3) = true := by
                                    cases r3 with
                                    | nil => rfl
                                    | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw2 ⊢; refine ⟨?_, hw2.2⟩; cases tg <;> simp [guardSpec] at hw2 ⊢
                                  have htail1 : checkWordStackTail guardSpec.tailOkL ((.L1, d3 - 1) :: r3) = true :=
                                    tailL_change_head .L1 (by decide) d3 (d3 - 1) r3 ht2
                                  change checkWordStackWindows guardSpec.winOkL ((.L01, 1) :: (.L1, d3 - 1) :: r3) = true ∧
                                    checkWordStackTail guardSpec.tailOkL ((.L01, 1) :: (.L1, d3 - 1) :: r3) = true
                                  refine ⟨?_, htail1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hL1⟩
                              | L0 =>
                                  change checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: (.L0, 0) :: (.L0, d3) :: r3) = true ∧
                                    checkWordStackTail guardSpec.tailOkL ((.L01, 0) :: (.L0, 0) :: (.L0, d3) :: r3) = true
                                  refine ⟨?_, ht1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw1⟩
                              | L01 =>
                                  change checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: (.L0, 0) :: (.L01, d3) :: r3) = true ∧
                                    checkWordStackTail guardSpec.tailOkL ((.L01, 0) :: (.L0, 0) :: (.L01, d3) :: r3) = true
                                  refine ⟨?_, ht1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw1⟩
                              | L001 =>
                                  change checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: (.L0, 0) :: (.L001, d3) :: r3) = true ∧
                                    checkWordStackTail guardSpec.tailOkL ((.L01, 0) :: (.L0, 0) :: (.L001, d3) :: r3) = true
                                  refine ⟨?_, ht1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw1⟩
          | succ d1' =>
              change checkWordStackWindows guardSpec.winOkL ((.L0, 0) :: (.L1, d1' + 1) :: r1) = true ∧
                checkWordStackTail guardSpec.tailOkL ((.L0, 0) :: (.L1, d1' + 1) :: r1) = true
              refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw⟩
      | L01 =>
          cases d1 with
          | zero =>
              cases r1 with
              | nil => exact ⟨rfl, rfl⟩
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, d2⟩
                  cases t2 with
                  | L01 | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
                  | L001 =>
                      have hnew : checkWordStackWindows guardSpec.winOkL ((.L001, d2 + 1) :: r2) = true := by
                        cases r2 with
                        | nil => rfl
                        | cons g gs => rcases g with ⟨tg, dg⟩; rw [win_cons_iff] at hw1 ⊢; refine ⟨?_, hw1.2⟩; cases tg <;> simp [guardSpec] at hw1 ⊢; exact hw1.1
                      change checkWordStackWindows guardSpec.winOkL ((.L001, d2 + 1) :: r2) = true ∧
                        checkWordStackTail guardSpec.tailOkL ((.L001, d2 + 1) :: r2) = true
                      exact ⟨hnew, tailL_change_head .L001 (by decide) d2 (d2 + 1) r2 ht1⟩
                  | L0 =>
                      change checkWordStackWindows guardSpec.winOkL ((.L001, 0) :: (.L0, d2) :: r2) = true ∧
                        checkWordStackTail guardSpec.tailOkL ((.L001, 0) :: (.L0, d2) :: r2) = true
                      refine ⟨?_, ht1⟩; rw [win_cons_iff]; refine ⟨?_, hw1⟩
                      cases r2 with
                      | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht1
                      | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                        | L1 => cases d2 with | zero => rw [win_cons_iff] at hw; simp [guardSpec] at hw | succ _ => simp [guardSpec]
                        | L0 | L01 | L001 => simp [guardSpec]
          | succ d1' =>
              cases d1' with
              | zero =>
                  cases r1 with
                  | nil => exact ⟨rfl, rfl⟩
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 =>
                          change checkWordStackWindows guardSpec.winOkL ((.L0, 0) :: (.L01, 1) :: (.L1, d2) :: r2) = true ∧
                            checkWordStackTail guardSpec.tailOkL ((.L0, 0) :: (.L01, 1) :: (.L1, d2) :: r2) = true
                          exact ⟨by rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw⟩, ht⟩
                      | L01 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
                      | L001 =>
                          have hw0 : checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: (.L001, d2) :: r2) = true := by
                            rw [win_cons_iff]; exact ⟨rfl, hw1⟩
                          change checkWordStackWindows guardSpec.winOkL ((.L001, 0) :: (.L01, 0) :: (.L001, d2) :: r2) = true ∧
                            checkWordStackTail guardSpec.tailOkL ((.L001, 0) :: (.L01, 0) :: (.L001, d2) :: r2) = true
                          refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw0⟩
                      | L0 =>
                          change checkWordStackWindows guardSpec.winOkL ((.L001, 0) :: (.L01, 0) :: (.L0, d2) :: r2) = true ∧
                            checkWordStackTail guardSpec.tailOkL ((.L001, 0) :: (.L01, 0) :: (.L0, d2) :: r2) = true
                          refine ⟨?_, ht⟩; rw [win_cons_iff]; refine ⟨rfl, ?_⟩
                          rw [win_cons_iff]; refine ⟨?_, hw1⟩
                          cases r2 with
                          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht1
                          | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                            | L1 => cases d2 with | zero => rw [win_cons_iff] at hw; simp [guardSpec] at hw | succ _ => simp [guardSpec]
                            | L0 | L01 | L001 => simp [guardSpec]
              | succ d1'' =>
                  change checkWordStackWindows guardSpec.winOkL ((.L001, 0) :: (.L01, d1'' + 1) :: r1) = true ∧
                    checkWordStackTail guardSpec.tailOkL ((.L001, 0) :: (.L01, d1'' + 1) :: r1) = true
                  exact ⟨by rw [win_cons_iff]; exact ⟨rfl, winL_head_L01_lift (fun _ => by omega) hw⟩,
                    tailL_change_head .L01 (by decide) (d1'' + 2) (d1'' + 1) r1 ht⟩

private theorem encL_pushL01 (k : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    encGuardedHalf specL (pushL01 k L) = (([0, 1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL L := by
  cases L with
  | nil => simp [pushL01, encL_L01, encL_nil]
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | L01 => simp only [pushL01, encL_L01]; rw [show d1 + k + 1 + 1 = (k + 1) + (d1 + 1) by omega, pow_add_l, append_assoc_lb]
      | L1 => cases k with
        | zero => simp only [pushL01, encL_L0, encL_L1, pow_succ_l, append_assoc_lb, ListBlank.append]; rfl
        | succ k' => simp only [pushL01, encL_L01, encL_L1, pow_succ_l, append_assoc_lb]
      | L0 => cases d1 with
        | succ d1' => simp [pushL01, encL_L01, encL_L0]
        | zero => cases r1 with
          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L0 | L01 | L001 => simp [pushL01, encL_L01, encL_L0]
            | L1 =>
                obtain ⟨_, _, heq, hd2⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw ht
                · injection heq with hf _; injection hf with _ hd; subst hd
                  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                  simp only [pushL01, encL_L01, encL_L0, encL_L1, Nat.add_sub_cancel]
                  rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_add_l, pow_one_l,
                    show ([0] : List (Fin 2)) ^ (0 + 1) = [0] by rfl,
                    pow_succ_l ([1] : List (Fin 2)) (m + 1), append_assoc_lb, append_assoc_lb]
                  rw [← append_assoc_lb ([0] : List (Fin 2)) [1] _]; rfl
                all_goals cases heq
      | L001 => simp [pushL01, encL_L01]

private theorem validL_pushL01 (k : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (pushL01 k L) = true ∧
    checkWordStackTail guardSpec.tailOkL (pushL01 k L) = true := by
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      have hw1 := winL_tail hw; have ht1 := tailL_tail_all (t1, d1) r1 ht
      dsimp only [List.tail_cons] at hw1
      cases t1 with
      | L01 => exact ⟨winL_head_L01_lift (fun _ => by omega) hw, tailL_change_head .L01 (by decide) d1 (d1 + k + 1) r1 ht⟩
      | L1 =>
          have ht' : checkWordStackTail guardSpec.tailOkL ((.L1, d1 + 1) :: r1) = true :=
            tailL_change_head .L1 (by decide) d1 (d1 + 1) r1 ht
          have hw' : checkWordStackWindows guardSpec.winOkL ((.L1, d1 + 1) :: r1) = true := by
            cases r1 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢
          cases k with
          | zero =>
              change checkWordStackWindows guardSpec.winOkL ((.L0, 0) :: (.L1, d1 + 1) :: r1) = true ∧
                checkWordStackTail guardSpec.tailOkL ((.L0, 0) :: (.L1, d1 + 1) :: r1) = true
              refine ⟨?_, ht'⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw'⟩
          | succ k' =>
              change checkWordStackWindows guardSpec.winOkL ((.L01, k' + 1) :: (.L1, d1) :: r1) = true ∧
                checkWordStackTail guardSpec.tailOkL ((.L01, k' + 1) :: (.L1, d1) :: r1) = true
              refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw⟩
      | L0 => cases d1 with
        | succ d1' =>
            change checkWordStackWindows guardSpec.winOkL ((.L01, k) :: (.L0, d1' + 1) :: r1) = true ∧
              checkWordStackTail guardSpec.tailOkL ((.L01, k) :: (.L0, d1' + 1) :: r1) = true
            refine ⟨?_, ht⟩; rw [win_cons_iff]; refine ⟨?_, hw⟩
            cases r1 with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [guardSpec]
        | zero => cases r1 with
          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L01 =>
                change checkWordStackWindows guardSpec.winOkL ((.L01, k) :: (.L0, 0) :: (.L01, d2) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L01, k) :: (.L0, 0) :: (.L01, d2) :: r2) = true
                refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
            | L0 =>
                change checkWordStackWindows guardSpec.winOkL ((.L01, k) :: (.L0, 0) :: (.L0, d2) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L01, k) :: (.L0, 0) :: (.L0, d2) :: r2) = true
                refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
            | L001 =>
                change checkWordStackWindows guardSpec.winOkL ((.L01, k) :: (.L0, 0) :: (.L001, d2) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L01, k) :: (.L0, 0) :: (.L001, d2) :: r2) = true
                refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
            | L1 =>
                have hL1 : checkWordStackWindows guardSpec.winOkL ((.L1, d2 - 1) :: r2) = true := by
                  cases r2 with | nil => rfl | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw1 ⊢; refine ⟨?_, hw1.2⟩; cases tg <;> simp [guardSpec] at hw1 ⊢
                have htail1 : checkWordStackTail guardSpec.tailOkL ((.L1, d2 - 1) :: r2) = true :=
                  tailL_change_head .L1 (by decide) d2 (d2 - 1) r2 (tailL_tail (by simp) ht)
                change checkWordStackWindows guardSpec.winOkL ((.L01, k + 1) :: (.L1, d2 - 1) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L01, k + 1) :: (.L1, d2 - 1) :: r2) = true
                refine ⟨?_, htail1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hL1⟩
      | L001 =>
          change checkWordStackWindows guardSpec.winOkL ((.L01, k) :: (.L001, d1) :: r1) = true ∧
            checkWordStackTail guardSpec.tailOkL ((.L01, k) :: (.L001, d1) :: r1) = true
          refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩

private theorem encL_pushL001 (k : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    encGuardedHalf specL (pushL001 k L) = (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL L := by
  cases L with
  | nil => simp [pushL001, encL_L001, encL_nil]
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | L001 => simp only [pushL001, encL_L001]; rw [show d1 + k + 1 + 1 = (k + 1) + (d1 + 1) by omega, pow_add_l, append_assoc_lb]
      | L1 => cases k with
        | zero => simp only [pushL001, encL_L0, encL_L1, pow_succ_l, append_assoc_lb, ListBlank.append]; rfl
        | succ k' =>
            simp only [pushL001, encL_L001, encL_L0, encL_L1]
            rw [pow_succ_right_l ([0, 0, 1] : List (Fin 2)) (k' + 1),
              show ([0] : List (Fin 2)) ^ 2 = [0, 0] by rfl,
              pow_succ_l ([1] : List (Fin 2)) (d1 + 1)]
            simp [append_assoc_lb, ListBlank.append]
      | L0 => cases d1 with
        | succ d1' => simp [pushL001, encL_L001, encL_L0]
        | zero => cases r1 with
          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L0 | L01 | L001 => simp [pushL001, encL_L001, encL_L0]
            | L1 =>
                obtain ⟨_, _, heq, hd2⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw ht
                · injection heq with hf _; injection hf with _ hd; subst hd
                  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                  cases k with
                  | zero =>
                      simp only [pushL001, encL_L0, encL_L01, encL_L1, Nat.add_sub_cancel]
                      rw [show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl,
                        show ([0] : List (Fin 2)) ^ 1 = [0] by rfl,
                        show ([0, 0, 1] : List (Fin 2)) ^ (0 + 1) = [0, 0, 1] by rfl,
                        pow_succ_l ([1] : List (Fin 2)) (m + 1), append_assoc_lb]
                      simp [ListBlank.append]
                  | succ k' =>
                      simp only [pushL001, encL_L001, encL_L0, encL_L01, encL_L1, Nat.add_sub_cancel]
                      rw [pow_succ_right_l ([0, 0, 1] : List (Fin 2)) (k' + 1),
                        show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl,
                        show ([0] : List (Fin 2)) ^ 1 = [0] by rfl,
                        pow_succ_l ([1] : List (Fin 2)) (m + 1), append_assoc_lb, append_assoc_lb]
                      simp [ListBlank.append]
                all_goals cases heq
      | L01 => simp [pushL001, encL_L001]

private theorem validL_pushL001 (k : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (pushL001 k L) = true ∧
    checkWordStackTail guardSpec.tailOkL (pushL001 k L) = true := by
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      have hw1 := winL_tail hw; have ht1 := tailL_tail_all (t1, d1) r1 ht
      dsimp only [List.tail_cons] at hw1
      cases t1 with
      | L001 =>
          refine ⟨?_, tailL_change_head .L001 (by decide) d1 (d1 + k + 1) r1 ht⟩
          change checkWordStackWindows guardSpec.winOkL ((.L001, d1 + k + 1) :: r1) = true
          cases r1 with
          | nil => rfl
          | cons g gs => rcases g with ⟨tg, dg⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢; exact hw.1
      | L1 =>
          have hL1 : checkWordStackWindows guardSpec.winOkL ((.L0, 1) :: (.L1, d1 + 1) :: r1) = true := by
            rw [win_cons_iff]; refine ⟨by simp [guardSpec], ?_⟩
            cases r1 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢
          have htail1 : checkWordStackTail guardSpec.tailOkL ((.L0, 1) :: (.L1, d1 + 1) :: r1) = true :=
            tailL_change_head .L1 (by decide) d1 (d1 + 1) r1 ht
          cases k with
          | zero => exact ⟨hL1, htail1⟩
          | succ k' =>
              change checkWordStackWindows guardSpec.winOkL ((.L001, k') :: (.L0, 1) :: (.L1, d1 + 1) :: r1) = true ∧
                checkWordStackTail guardSpec.tailOkL ((.L001, k') :: (.L0, 1) :: (.L1, d1 + 1) :: r1) = true
              exact ⟨by rw [win_cons_iff]; exact ⟨rfl, hL1⟩, htail1⟩
      | L0 => cases d1 with
        | succ d1' =>
            change checkWordStackWindows guardSpec.winOkL ((.L001, k) :: (.L0, d1' + 1) :: r1) = true ∧
              checkWordStackTail guardSpec.tailOkL ((.L001, k) :: (.L0, d1' + 1) :: r1) = true
            refine ⟨?_, ht⟩; rw [win_cons_iff]; refine ⟨?_, hw⟩
            cases r1 with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [guardSpec]
        | zero => cases r1 with
          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L0 =>
                change checkWordStackWindows guardSpec.winOkL ((.L001, k) :: (.L0, 0) :: (.L0, d2) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L001, k) :: (.L0, 0) :: (.L0, d2) :: r2) = true
                refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
            | L01 =>
                change checkWordStackWindows guardSpec.winOkL ((.L001, k) :: (.L0, 0) :: (.L01, d2) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L001, k) :: (.L0, 0) :: (.L01, d2) :: r2) = true
                refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
            | L001 =>
                change checkWordStackWindows guardSpec.winOkL ((.L001, k) :: (.L0, 0) :: (.L001, d2) :: r2) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L001, k) :: (.L0, 0) :: (.L001, d2) :: r2) = true
                refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
            | L1 =>
                have hL1 : checkWordStackWindows guardSpec.winOkL ((.L1, d2 - 1) :: r2) = true := by
                  cases r2 with | nil => rfl | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw1 ⊢; refine ⟨?_, hw1.2⟩; cases tg <;> simp [guardSpec] at hw1 ⊢
                have htail1 : checkWordStackTail guardSpec.tailOkL ((.L1, d2 - 1) :: r2) = true :=
                  tailL_change_head .L1 (by decide) d2 (d2 - 1) r2 ht1
                have hmain : checkWordStackWindows guardSpec.winOkL ((.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2) = true := by
                  rw [win_cons_iff]; refine ⟨by simp [guardSpec], ?_⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hL1⟩
                cases k with
                | zero => exact ⟨hmain, htail1⟩
                | succ k' =>
                    change checkWordStackWindows guardSpec.winOkL ((.L001, k') :: (.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2) = true ∧
                      checkWordStackTail guardSpec.tailOkL ((.L001, k') :: (.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2) = true
                    exact ⟨by rw [win_cons_iff]; exact ⟨rfl, hmain⟩, htail1⟩
      | L01 =>
          change checkWordStackWindows guardSpec.winOkL ((.L001, k) :: (.L01, d1) :: r1) = true ∧
            checkWordStackTail guardSpec.tailOkL ((.L001, k) :: (.L01, d1) :: r1) = true
          refine ⟨?_, ht⟩; rw [win_cons_iff]; refine ⟨?_, hw⟩
          cases r1 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [guardSpec]

private theorem encL_popLBit {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    encGuardedHalf specL (popLBit L) = (encGuardedHalf specL L).tail := by
  cases L with
  | nil => simp [popLBit, encL_nil, default_tail_lb]
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      have hw1 := winL_tail hw; have ht1 := tailL_tail_all (t1, d1) r1 ht
      dsimp only [List.tail_cons] at hw1
      cases t1 with
      | L0 => cases d1 with
        | zero => simp [popLBit, encL_L0, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d1' => simp [popLBit, encL_L0, pow_succ_l, ListBlank.append, ListBlank.tail_cons]
      | L1 => cases d1 with
        | zero => simp [popLBit, encL_L1, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d1' => simp [popLBit, encL_L1, pow_succ_l, ListBlank.append, ListBlank.tail_cons]
      | L01 => cases d1 with
        | zero => simp [popLBit, encL_pushLOne, encL_L01, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d1' =>
            rw [popLBit, encL_pushLOne, encL_pushL01 d1' hw1 ht1, encL_L01,
              pow_succ_l ([0, 1] : List (Fin 2)) (d1' + 1), append_assoc_lb]
            simp [ListBlank.append, ListBlank.tail_cons]
      | L001 => cases d1 with
        | zero =>
            rw [popLBit, encL_pushL01 0 hw1 ht1, encL_L001,
              show ([0, 0, 1] : List (Fin 2)) ^ (0 + 1) = [0, 0, 1] by rfl, pow_one_l]
            simp [ListBlank.append]
        | succ d1' =>
            have hwt : checkWordStackWindows guardSpec.winOkL ((.L001, d1') :: r1) = true := by
              cases r1 with | nil => rfl | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢; exact hw.1
            have htt : checkWordStackTail guardSpec.tailOkL ((.L001, d1') :: r1) = true :=
              tailL_change_head .L001 (by decide) (d1' + 1) d1' r1 ht
            rw [popLBit, encL_pushL01 0 hwt htt, encL_L001, encL_L001,
              pow_succ_l ([0, 0, 1] : List (Fin 2)) (d1' + 1), append_assoc_lb]
            simp [pow_one_l, ListBlank.append, ListBlank.tail_cons]

private theorem validL_popLBit {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (popLBit L) = true ∧
    checkWordStackTail guardSpec.tailOkL (popLBit L) = true := by
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      have hw1 := winL_tail hw; have ht1 := tailL_tail_all (t1, d1) r1 ht
      dsimp only [List.tail_cons] at hw1
      cases t1 with
      | L0 => cases d1 with
        | zero => exact ⟨hw1, ht1⟩
        | succ d1' =>
            cases r1 with
            | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
            | cons g gs =>
                change checkWordStackWindows guardSpec.winOkL ((.L0, d1') :: g :: gs) = true ∧
                  checkWordStackTail guardSpec.tailOkL ((.L0, d1') :: g :: gs) = true
                refine ⟨?_, ht⟩
                rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩
                cases tg with
                | L0 => simp [guardSpec] at hw
                | L1 => exact hw.1
                | L01 => exact hw.1
                | L001 => simp [guardSpec]
      | L1 => cases d1 with
        | zero => exact ⟨hw1, ht1⟩
        | succ d1' =>
            change checkWordStackWindows guardSpec.winOkL ((.L1, d1') :: r1) = true ∧
              checkWordStackTail guardSpec.tailOkL ((.L1, d1') :: r1) = true
            refine ⟨?_, tailL_change_head .L1 (by decide) (d1' + 1) d1' r1 ht⟩
            cases r1 with | nil => rfl | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢
      | L01 => cases d1 with
        | zero => exact validL_pushLOne hw1 ht1
        | succ d1' => have ⟨hw0, ht0⟩ := validL_pushL01 d1' hw1 ht1; exact validL_pushLOne hw0 ht0
      | L001 => cases d1 with
        | zero => exact validL_pushL01 0 hw1 ht1
        | succ d1' =>
            have hwt : checkWordStackWindows guardSpec.winOkL ((.L001, d1') :: r1) = true := by
              cases r1 with | nil => rfl | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢; exact hw.1
            have htt : checkWordStackTail guardSpec.tailOkL ((.L001, d1') :: r1) = true :=
              tailL_change_head .L001 (by decide) (d1' + 1) d1' r1 ht
            exact validL_pushL01 0 hwt htt

private theorem encL_popLBit_zero {t : ITokL} {d : ℕ} {rest : List (ITokL × ℕ)} (ht : t ≠ .L1)
    (hw : checkWordStackWindows guardSpec.winOkL ((t, d) :: rest) = true)
    (htail : checkWordStackTail guardSpec.tailOkL ((t, d) :: rest) = true) :
    encGuardedHalf specL ((t, d) :: rest) = (0 : Fin 2) >> encGuardedHalf specL (popLBit ((t, d) :: rest)) := by
  rw [encL_popLBit hw htail]
  cases t with
  | L1 => exact absurd rfl ht
  | L0 => rw [encL_L0, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.tail_cons]
  | L01 => rw [encL_L01, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.tail_cons]
  | L001 => rw [encL_L001, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.tail_cons]

private theorem encL_pushL001m (m : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    encGuardedHalf specL (pushL001m m L) = (([0, 0, 1] : List (Fin 2)) ^ m) +> encGuardedHalf specL L := by
  cases m with | zero => rfl | succ m' => rw [pushL001m, encL_pushL001 m' hw ht]

private theorem validL_pushL001m (m : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (pushL001m m L) = true ∧
    checkWordStackTail guardSpec.tailOkL (pushL001m m L) = true := by
  cases m with | zero => exact ⟨hw, ht⟩ | succ m' => exact validL_pushL001 m' hw ht

private theorem encL_pushL010m (m : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    encGuardedHalf specL (pushL010m m L) = (([0, 1, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specL L := by
  match m with
  | 0 => rfl
  | 1 =>
      have ⟨hw0, ht0⟩ := validL_pushLZero hw ht
      have ⟨hw1, ht1⟩ := validL_pushLOne hw0 ht0
      rw [pushL010m, encL_pushLZero hw1 ht1, encL_pushLOne, encL_pushLZero hw ht, pow_one_l]; rfl
  | m' + 2 =>
      have ⟨hw0, ht0⟩ := validL_pushLZero hw ht
      have ⟨hw1, ht1⟩ := validL_pushL001 m' hw0 ht0
      have h0cons : ∀ t : ListBlank (Fin 2), (0 : Fin 2) >> t = ([0] : List (Fin 2)) +> t := fun _ => rfl
      rw [pushL010m, encL_pushL01 0 hw1 ht1, encL_pushL001 m' hw0 ht0, encL_pushLZero hw ht,
        pow_one_l, h0cons, ← append_assoc_lb, ← append_assoc_lb]
      have hrep : [0, 1] ++ ([0, 0, 1] : List (Fin 2)) ^ (m' + 1) ++ [0] = ([0, 1, 0] : List (Fin 2)) ^ (m' + 2) := by
        clear hw ht hw0 ht0 hw1 ht1 h0cons
        induction m' with
        | zero => rfl
        | succ k ih =>
            have h1 : ([0, 0, 1] : List (Fin 2)) ^ (k + 2) = [0, 0, 1] ++ ([0, 0, 1] ^ (k + 1)) := rfl
            have h2 : ([0, 1, 0] : List (Fin 2)) ^ (k + 3) = [0, 1, 0] ++ ([0, 1, 0] ^ (k + 2)) := rfl
            rw [h1, h2, ← ih]; simp only [List.append_assoc]; rfl
      rw [hrep]

private theorem validL_pushL010m (m : ℕ) {L : List (ITokL × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    checkWordStackWindows guardSpec.winOkL (pushL010m m L) = true ∧
    checkWordStackTail guardSpec.tailOkL (pushL010m m L) = true := by
  match m with
  | 0 => exact ⟨hw, ht⟩
  | 1 =>
      have ⟨hw0, ht0⟩ := validL_pushLZero hw ht
      have ⟨hw1, ht1⟩ := validL_pushLOne hw0 ht0
      exact validL_pushLZero hw1 ht1
  | m' + 2 =>
      have ⟨hw0, ht0⟩ := validL_pushLZero hw ht
      have ⟨hw1, ht1⟩ := validL_pushL001 m' hw0 ht0
      exact validL_pushL01 0 hw1 ht1

theorem encR_pushROnesSucc (k : ℕ) (R : List (ITokR × ℕ)) :
    encGuardedHalf specR (pushROnesSucc k R) = (([1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specR R := by
  cases R with | nil => simp [pushROnesSucc, encR_R1, encR_nil] | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | R1 => simp only [pushROnesSucc, encR_R1]; rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_l, append_assoc_lb]
    | R0 | R01 => simp [pushROnesSucc, encR_R1]

private theorem encR_pushROne (R : List (ITokR × ℕ)) :
    encGuardedHalf specR (pushROne R) = (1 : Fin 2) >> encGuardedHalf specR R := by
  simpa [pushROne, pow_one_l, ListBlank.append] using encR_pushROnesSucc 0 R

private theorem winR_change_R01 (d₁ d₂ : ℕ) (rs : List (ITokR × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkR ((.R01, d₁) :: rs) = true) :
    checkWordStackWindows guardSpec.winOkR ((.R01, d₂) :: rs) = true := by
  cases rs with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢

private theorem validR_pushROnesSucc (k : ℕ) {R : List (ITokR × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkR R = true) (ht : checkWordStackTail guardSpec.tailOkR R = true) :
    checkWordStackWindows guardSpec.winOkR (pushROnesSucc k R) = true ∧ checkWordStackTail guardSpec.tailOkR (pushROnesSucc k R) = true := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | R1 =>
        have ht1 : checkWordStackTail guardSpec.tailOkR ((.R1, d + k + 1) :: rs) = true :=
          tailR_change_head .R1 (by decide) d (d + k + 1) rs ht
        change checkWordStackWindows guardSpec.winOkR ((.R1, d + k + 1) :: rs) = true ∧
          checkWordStackTail guardSpec.tailOkR ((.R1, d + k + 1) :: rs) = true
        refine ⟨?_, ht1⟩
        cases rs with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢
    | R0 =>
        change checkWordStackWindows guardSpec.winOkR ((.R1, k) :: (.R0, d) :: rs) = true ∧
          checkWordStackTail guardSpec.tailOkR ((.R1, k) :: (.R0, d) :: rs) = true
        refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩
    | R01 =>
        change checkWordStackWindows guardSpec.winOkR ((.R1, k) :: (.R01, d) :: rs) = true ∧
          checkWordStackTail guardSpec.tailOkR ((.R1, k) :: (.R01, d) :: rs) = true
        refine ⟨?_, ht⟩; rw [win_cons_iff]; exact ⟨rfl, hw⟩

private theorem encR_pushRZero (R : List (ITokR × ℕ)) :
    encGuardedHalf specR (pushRZero R) = (0 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil => rw [pushRZero, encR_nil, zero_cons_default_lb]
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | R1 => cases d with
      | zero => cases rs with
        | nil => simp [pushRZero, encR_R01, encR_R1, pow_one_l, ListBlank.append]
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | R01 => simp only [pushRZero, encR_R01, encR_R1, pow_succ_l, pow_zero_l, append_assoc_lb, ListBlank.append]
          | R0 | R1 => simp only [pushRZero, encR_R01, encR_R1]; rfl
      | succ d' => simp [pushRZero, encR_R0, encR_R1, pow_one_l, ListBlank.append]
    | R0 | R01 => simp [pushRZero, encR_R0, pow_one_l, ListBlank.append]

private theorem validR_pushRZero_of_R1_or_nil {R : List (ITokR × ℕ)} (hpre : R = [] ∨ ∃ d r, R = (.R1, d) :: r)
    (hw : checkWordStackWindows guardSpec.winOkR R = true) (ht : checkWordStackTail guardSpec.tailOkR R = true) :
    checkWordStackWindows guardSpec.winOkR (pushRZero R) = true ∧ checkWordStackTail guardSpec.tailOkR (pushRZero R) = true := by
  rcases hpre with rfl | ⟨d, rs, rfl⟩
  · exact ⟨rfl, rfl⟩
  · cases d with
    | zero => cases rs with
      | nil => exact ⟨rfl, rfl⟩
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          have hw1 := winR_tail hw; have ht1 := tailR_tail (by simp) ht
          dsimp only [List.tail_cons] at hw1
          cases tg with
          | R1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
          | R01 =>
              change checkWordStackWindows guardSpec.winOkR ((.R01, dg + 1) :: gs) = true ∧
                checkWordStackTail guardSpec.tailOkR ((.R01, dg + 1) :: gs) = true
              exact ⟨winR_change_R01 dg (dg + 1) gs hw1, tailR_change_head .R01 (by decide) dg (dg + 1) gs ht1⟩
          | R0 =>
              change checkWordStackWindows guardSpec.winOkR ((.R01, 0) :: (.R0, dg) :: gs) = true ∧
                checkWordStackTail guardSpec.tailOkR ((.R01, 0) :: (.R0, dg) :: gs) = true
              rw [win_cons_iff]; exact ⟨⟨rfl, hw1⟩, ht1⟩
    | succ d' =>
        have ht1 : checkWordStackTail guardSpec.tailOkR ((.R1, d' + 1) :: rs) = true := ht
        change checkWordStackWindows guardSpec.winOkR ((.R0, 0) :: (.R1, d' + 1) :: rs) = true ∧
          checkWordStackTail guardSpec.tailOkR ((.R0, 0) :: (.R1, d' + 1) :: rs) = true
        refine ⟨?_, ht1⟩; rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw⟩

private theorem encR_pushR01 (k : ℕ) (R : List (ITokR × ℕ)) :
    encGuardedHalf specR (pushR01 k R) = (([0, 1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specR R := by
  cases R with
  | nil => simp [pushR01, encR_R01, encR_nil]
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | R01 => simp only [pushR01, encR_R01]; rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_l, append_assoc_lb]
    | R1 => cases k with
      | zero =>
          simp only [pushR01, encR_R0, encR_R1]
          rw [pow_succ_l ([1] : List (Fin 2)) (d + 1), pow_one_l, pow_one_l, append_assoc_lb]
          simp [ListBlank.append]
      | succ k' =>
          simp only [pushR01, encR_R01, encR_R0, encR_R1]
          rw [pow_succ_right_l ([0, 1] : List (Fin 2)) (k' + 1), show ([0] : List (Fin 2)) ^ 1 = [0] by rfl,
            pow_succ_l ([1] : List (Fin 2)) (d + 1), append_assoc_lb, append_assoc_lb]; rw [← append_assoc_lb ([0] : List (Fin 2)) [1] _]; rfl
    | R0 => simp [pushR01, encR_R01]

private theorem validR_pushR01 (k : ℕ) {R : List (ITokR × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkR R = true) (ht : checkWordStackTail guardSpec.tailOkR R = true) :
    checkWordStackWindows guardSpec.winOkR (pushR01 k R) = true ∧ checkWordStackTail guardSpec.tailOkR (pushR01 k R) = true := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | R01 => exact ⟨winR_change_R01 d (d + k + 1) rs hw, tailR_change_head .R01 (by decide) d (d + k + 1) rs ht⟩
    | R1 =>
        have ht_succ : checkWordStackTail guardSpec.tailOkR ((.R1, d + 1) :: rs) = true :=
          tailR_change_head .R1 (by decide) d (d + 1) rs ht
        have hw_succ : checkWordStackWindows guardSpec.winOkR ((.R1, d + 1) :: rs) = true := by
          cases rs with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢
        have hw0 : checkWordStackWindows guardSpec.winOkR ((.R0, 0) :: (.R1, d + 1) :: rs) = true := by
          rw [win_cons_iff]; exact ⟨by simp [guardSpec], hw_succ⟩
        cases k with
        | zero => exact ⟨hw0, ht_succ⟩
        | succ k' =>
            change checkWordStackWindows guardSpec.winOkR ((.R01, k') :: (.R0, 0) :: (.R1, d + 1) :: rs) = true ∧
              checkWordStackTail guardSpec.tailOkR ((.R01, k') :: (.R0, 0) :: (.R1, d + 1) :: rs) = true
            rw [win_cons_iff]; exact ⟨⟨rfl, hw0⟩, ht_succ⟩
    | R0 =>
        change checkWordStackWindows guardSpec.winOkR ((.R01, k) :: (.R0, d) :: rs) = true ∧
          checkWordStackTail guardSpec.tailOkR ((.R01, k) :: (.R0, d) :: rs) = true
        rw [win_cons_iff]; exact ⟨⟨rfl, hw⟩, ht⟩

private theorem encR_pushR6b1 (R : List (ITokR × ℕ)) :
    encGuardedHalf specR (pushR6b1 R) = ([0, 1, 0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specR R := by
  rw [pushR6b1, encR_R01, encR_R0, encR_pushROnesSucc, pow_one_l, pow_one_l, ← append_assoc_lb, ← append_assoc_lb]; rfl

private theorem encR_pushR6bm (k : ℕ) (R : List (ITokR × ℕ)) :
    encGuardedHalf specR (pushR6bm k R) = (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  induction k with | zero => rfl | succ k ih => rw [pushR6bm, encR_pushR6b1, ih, pow_succ_l, append_assoc_lb]

private theorem validR_pushR6bm (k : ℕ) {R : List (ITokR × ℕ)}
    (hw : checkWordStackWindows guardSpec.winOkR R = true) (ht : checkWordStackTail guardSpec.tailOkR R = true) :
    checkWordStackWindows guardSpec.winOkR (pushR6bm k R) = true ∧ checkWordStackTail guardSpec.tailOkR (pushR6bm k R) = true := by
  induction k with
  | zero => exact ⟨hw, ht⟩
  | succ k ih =>
      obtain ⟨hwk, htk⟩ := ih
      have ⟨hw1, ht1⟩ := validR_pushROnesSucc 2 hwk htk
      have hm : ∃ d2 rs2, pushROnesSucc 2 (pushR6bm k R) = (.R1, d2) :: rs2 ∧ 2 ≤ d2 := by
        cases pushR6bm k R with | nil => exact ⟨2, [], rfl, le_rfl⟩ | cons f rs => rcases f with ⟨t, d⟩; cases t <;> [exact ⟨2, _, rfl, le_rfl⟩; exact ⟨d + 3, rs, rfl, by omega⟩; exact ⟨2, _, rfl, le_rfl⟩]
      rcases hm with ⟨d2, rs2, heq, hd2⟩
      rw [pushR6bm, pushR6b1, heq]
      have ht2 : checkWordStackTail guardSpec.tailOkR ((.R1, d2) :: rs2) = true := by rw [← heq]; exact ht1
      refine ⟨?_, ht2⟩; rw [win_cons_iff]; refine ⟨rfl, ?_⟩; rw [win_cons_iff]; refine ⟨by simp [guardSpec, tag_ge1_iff]; omega, ?_⟩; rw [← heq]; exact hw1

-- Injectivity (`encL_inj_aux`, `encR_inj_aux`, `audit_eval_inj`):
private theorem encL_ne_default : ∀ (L : List (ITokL × ℕ)),
    checkWordStackWindows guardSpec.winOkL L = true → checkWordStackTail guardSpec.tailOkL L = true →
    L ≠ [] → encGuardedHalf specL L ≠ default
  | [], _, _, hne => absurd rfl hne
  | (.L1, d) :: _, _, _, _ => by
      intro h; rw [encL_L1, pow_succ_l, append_assoc_lb] at h
      have h0 := congrArg ListBlank.head h; simp [ListBlank.append, ListBlank.head_cons, default_head_lb] at h0
  | (.L01, d) :: _, _, _, _ => by
      intro h; rw [encL_L01, pow_succ_l, append_assoc_lb] at h
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [ListBlank.append, default_head_lb, default_tail_lb] at h1
  | (.L001, d) :: _, _, _, _ => by
      intro h; rw [encL_L001, pow_succ_l, append_assoc_lb] at h
      have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [ListBlank.append, default_head_lb, default_tail_lb] at h2
  | (.L0, d) :: ls, hw, ht, _ => by
      have hne : ls ≠ [] := by intro hnil; subst hnil; simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
      have ih := encL_ne_default ls (winL_tail hw) (tailL_tail hne ht) hne
      intro heq; apply ih
      have h0p : ∀ (m : ℕ) (t : ListBlank (Fin 2)), (([0] : List (Fin 2)) ^ m) +> t = default → t = default := by
        intro m; induction m with | zero => exact fun _ h => h | succ m ih2 => exact fun _ h => ih2 _ (by rw [pow_succ_l, append_assoc_lb] at h; simpa [ListBlank.append, ListBlank.tail_cons, default_tail_lb] using congrArg ListBlank.tail h)
      rw [encL_L0] at heq; exact h0p (d + 1) _ heq

private theorem encR_ne_default : ∀ (R : List (ITokR × ℕ)),
    checkWordStackWindows guardSpec.winOkR R = true → checkWordStackTail guardSpec.tailOkR R = true →
    R ≠ [] → encGuardedHalf specR R ≠ default
  | [], _, _, hne => absurd rfl hne
  | (.R1, d) :: _, _, _, _ => by
      intro h; rw [encR_R1, pow_succ_l, append_assoc_lb] at h
      have h0 := congrArg ListBlank.head h; simp [ListBlank.append, ListBlank.head_cons, default_head_lb] at h0
  | (.R01, d) :: _, _, _, _ => by
      intro h; rw [encR_R01, pow_succ_l, append_assoc_lb] at h
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [ListBlank.append, default_head_lb, default_tail_lb] at h1
  | (.R0, d) :: rs, hw, ht, _ => by
      have hne : rs ≠ [] := by intro hnil; subst hnil; simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
      have ih := encR_ne_default rs (winR_tail hw) (tailR_tail hne ht) hne
      intro heq; apply ih
      have h0p : ∀ (m : ℕ) (t : ListBlank (Fin 2)), (([0] : List (Fin 2)) ^ m) +> t = default → t = default := by
        intro m; induction m with | zero => exact fun _ h => h | succ m ih2 => exact fun _ h => ih2 _ (by rw [pow_succ_l, append_assoc_lb] at h; simpa [ListBlank.append, ListBlank.tail_cons, default_tail_lb] using congrArg ListBlank.tail h)
      rw [encR_R0] at heq; exact h0p (d + 1) _ heq

private theorem drop_ones_eq_lb : ∀ (m : ℕ) (a b : ListBlank (Fin 2)),
    (([1] : List (Fin 2)) ^ m) +> a = (([1] : List (Fin 2)) ^ m) +> b → a = b
  | 0, _, _, h => h
  | m + 1, a, b, h => drop_ones_eq_lb m a b (by simpa [pow_succ_l, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using congrArg ListBlank.tail h)

private theorem encL_head_zero_of_0_head {t : ITokL} {d : ℕ} {rs : List (ITokL × ℕ)} (ht : t ≠ .L1) :
    (encGuardedHalf specL ((t, d) :: rs)).head = 0 := by
  cases t with
  | L1 => exact absurd rfl ht
  | L0 => rw [encL_L0, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]
  | L01 => rw [encL_L01, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]
  | L001 => rw [encL_L001, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]

private theorem winL_change_L0 (d₁ d₂ : ℕ) (rs : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL ((.L0, d₁) :: rs) = true) :
    checkWordStackWindows guardSpec.winOkL ((.L0, d₂) :: rs) = true := by
  cases rs with | nil => rfl | cons g gs => rcases g with ⟨tg, dg⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg with
    | L01 => exact hw.1
    | L0 => exact hw.1
    | L001 => exact hw.1
    | L1 => exact hw.1

private theorem winL_change_L001 (d₁ d₂ : ℕ) (rs : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL ((.L001, d₁) :: rs) = true) :
    checkWordStackWindows guardSpec.winOkL ((.L001, d₂) :: rs) = true := by
  cases rs with | nil => rfl | cons g gs => rcases g with ⟨tg, dg⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg with
    | L0 => exact hw.1
    | L1 | L01 | L001 => exact hw.1

theorem encL_L1_ne_diff {d₁ d₂ : ℕ} {rs₁ rs₂ : List (ITokL × ℕ)} (h : d₁ < d₂) :
    encGuardedHalf specL ((.L1, d₁) :: rs₁) = encGuardedHalf specL ((.L1, d₂) :: rs₂) →
    checkWordStackWindows guardSpec.winOkL ((.L1, d₁) :: rs₁) = true → False := by
  intro heq hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d₁ + 1 ≤ d₂ by omega)
  have hrem : encGuardedHalf specL rs₁ = ([1] : List (Fin 2)) ^ (k + 1) +> encGuardedHalf specL rs₂ :=
    drop_ones_eq_lb (d₁ + 1) _ _ (by simpa [encL_L1, pow_add_l, append_assoc_lb, show d₁ + 1 + k + 1 = (d₁ + 1) + (k + 1) by omega] using heq)
  have h0 := congrArg ListBlank.head hrem
  cases rs₁ with
  | nil => simp [encL_nil, pow_succ_l, ListBlank.append, default_head_lb] at h0
  | cons g tl => rcases g with ⟨tg, dg⟩; cases tg with
    | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
    | L0 => have hh := encL_head_zero_of_0_head (t := .L0) (d := dg) (rs := tl) (by decide); rw [hrem, pow_succ_l, append_assoc_lb] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh
    | L01 => have hh := encL_head_zero_of_0_head (t := .L01) (d := dg) (rs := tl) (by decide); rw [hrem, pow_succ_l, append_assoc_lb] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh
    | L001 => have hh := encL_head_zero_of_0_head (t := .L001) (d := dg) (rs := tl) (by decide); rw [hrem, pow_succ_l, append_assoc_lb] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh

theorem encR_R1_ne_diff {d₁ d₂ : ℕ} {rs₁ rs₂ : List (ITokR × ℕ)} (h : d₁ < d₂) :
    encGuardedHalf specR ((.R1, d₁) :: rs₁) = encGuardedHalf specR ((.R1, d₂) :: rs₂) →
    checkWordStackWindows guardSpec.winOkR ((.R1, d₁) :: rs₁) = true → False := by
  intro heq hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d₁ + 1 ≤ d₂ by omega)
  have hrem : encGuardedHalf specR rs₁ = ([1] : List (Fin 2)) ^ (k + 1) +> encGuardedHalf specR rs₂ :=
    drop_ones_eq_lb (d₁ + 1) _ _ (by simpa [encR_R1, pow_add_l, append_assoc_lb, show d₁ + 1 + k + 1 = (d₁ + 1) + (k + 1) by omega] using heq)
  have h0 := congrArg ListBlank.head hrem
  cases rs₁ with
  | nil => simp [encR_nil, pow_succ_l, ListBlank.append, default_head_lb] at h0
  | cons g tl => rcases g with ⟨tg, dg⟩; cases tg with
    | R1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
    | R0 =>
        have hh := encR_head_zero_of_not_isR1Head (R := (.R0, dg) :: tl) rfl
        rw [hrem, pow_succ_l, append_assoc_lb] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh
    | R01 =>
        have hh := encR_head_zero_of_not_isR1Head (R := (.R01, dg) :: tl) rfl
        rw [hrem, pow_succ_l, append_assoc_lb] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh

private theorem encL_L0_ne_L01 {d₁ d₂ : ℕ} {rs₁ rs₂ : List (ITokL × ℕ)}
    (hw1 : checkWordStackWindows guardSpec.winOkL ((.L0, d₁) :: rs₁) = true)
    (hw2 : checkWordStackWindows guardSpec.winOkL ((.L01, d₂) :: rs₂) = true)
    (ht1 : checkWordStackTail guardSpec.tailOkL ((.L0, d₁) :: rs₁) = true) :
    encGuardedHalf specL ((.L0, d₁) :: rs₁) ≠ encGuardedHalf specL ((.L01, d₂) :: rs₂) := by
  intro h
  cases d₁ with
  | succ _ => have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [encL_L0, encL_L01, pow_succ_l, ListBlank.append] at h1
  | zero =>
      obtain ⟨d3, r3, rfl, hd3⟩ | ⟨_, r3, rfl⟩ | ⟨d3, r3, rfl⟩ := validL_L0_inv hw1 ht1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
        have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h
        cases d₂ with
        | succ d₂' => simp [encL_L0, encL_L1, encL_L01, pow_zero_l, pow_succ_l, ListBlank.append] at h2
        | zero => cases rs₂ with
          | nil => simp [encL_nil, encL_L0, encL_L1, encL_L01, pow_zero_l, pow_succ_l, ListBlank.append, default_head_lb] at h2
          | cons g2 _ => rcases g2 with ⟨tg2, dg2⟩; cases tg2 with
            | L01 | L1 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
            | L0 | L001 => simp [encL_L0, encL_L1, encL_L01, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h2
      · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [encL_L0, encL_L01, pow_zero_l, pow_succ_l, ListBlank.append] at h1
      · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [encL_L0, encL_L001, encL_L01, pow_zero_l, pow_succ_l, ListBlank.append] at h1

private theorem encL_L0_ne_L001 {d₁ d₂ : ℕ} {rs₁ rs₂ : List (ITokL × ℕ)}
    (hw1 : checkWordStackWindows guardSpec.winOkL ((.L0, d₁) :: rs₁) = true)
    (hw2 : checkWordStackWindows guardSpec.winOkL ((.L001, d₂) :: rs₂) = true)
    (ht1 : checkWordStackTail guardSpec.tailOkL ((.L0, d₁) :: rs₁) = true)
    (ht2 : checkWordStackTail guardSpec.tailOkL ((.L001, d₂) :: rs₂) = true) :
    encGuardedHalf specL ((.L0, d₁) :: rs₁) ≠ encGuardedHalf specL ((.L001, d₂) :: rs₂) := by
  intro h
  cases d₁ with
  | zero =>
      obtain ⟨d3, r3, rfl, _⟩ | ⟨d4, r4, rfl⟩ | ⟨d3, r3, rfl⟩ := validL_L0_inv hw1 ht1
      · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [encL_L0, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h1
      · have h4 := congrArg (fun x : ListBlank (Fin 2) => x.nth 4) h
        have h5 := congrArg (fun x : ListBlank (Fin 2) => x.nth 5) h
        cases d₂ with
        | succ _ => simp [encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h4
        | zero => cases rs₂ with
          | nil => simp [encL_nil, encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append, default_tail_lb, default_head_lb] at h4
          | cons g2 gs2 => rcases g2 with ⟨tg2, dg2⟩; cases tg2 with
            | L001 | L1 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
            | L01 => cases dg2 with
              | succ _ => simp [encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h5
              | zero => cases gs2 with
                | nil => simp [encL_nil, encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append, default_head_lb] at h5
                | cons g3 _ => rcases g3 with ⟨tg3, dg3⟩; cases tg3 with
                  | L01 | L1 => have hwt := winL_tail hw2; dsimp only [List.tail_cons] at hwt; rw [win_cons_iff] at hwt; simp [guardSpec] at hwt
                  | L0 | L001 => simp [encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h5
            | L0 => cases dg2 with
              | succ _ => simp [encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h4
              | zero => cases gs2 with
                | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht2
                | cons g3 _ => rcases g3 with ⟨tg3, dg3⟩; cases tg3 with
                  | L1 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
                  | L0 => have hwt := winL_tail hw2; dsimp only [List.tail_cons] at hwt; rw [win_cons_iff] at hwt; simp [guardSpec] at hwt
                  | L01 | L001 => simp [encL_L0, encL_L01, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h4
      · have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [encL_L0, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h2
  | succ d₁' => cases d₁' with
    | succ _ => have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [encL_L0, encL_L001, pow_succ_l, ListBlank.append] at h2
    | zero =>
        obtain ⟨d3, r3, rfl, hd3⟩ | ⟨_, r3, rfl⟩ | ⟨d3, r3, rfl⟩ := validL_L0_inv hw1 ht1
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
          have h3 := congrArg (fun x : ListBlank (Fin 2) => x.nth 3) h
          cases d₂ with
          | succ _ => simp [encL_L0, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h3
          | zero => cases rs₂ with
            | nil => simp [encL_nil, encL_L0, encL_L1, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append, default_head_lb] at h3
            | cons g2 _ => rcases g2 with ⟨tg2, dg2⟩; cases tg2 with
              | L001 | L1 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
              | L0 | L01 => simp [encL_L0, encL_L1, encL_L001, encL_L01, pow_zero_l, pow_succ_l, ListBlank.append] at h3
        · have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [encL_L0, encL_L01, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h2
        · have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [encL_L0, encL_L001, pow_zero_l, pow_succ_l, ListBlank.append] at h2

private def stepL0Tail (d : ℕ) (rs : List (ITokL × ℕ)) : List (ITokL × ℕ) :=
  match d with | 0 => rs | d' + 1 => (.L0, d') :: rs

private def stepL001Tail (d : ℕ) (rs : List (ITokL × ℕ)) : List (ITokL × ℕ) :=
  match d with | 0 => rs | d' + 1 => (.L001, d') :: rs

private theorem encL_inj_aux : ∀ (n : ℕ) (L₁ L₂ : List (ITokL × ℕ)),
    guardedStackBitLen specL L₁ ≤ n →
    checkWordStackWindows guardSpec.winOkL L₁ = true → checkWordStackWindows guardSpec.winOkL L₂ = true →
    checkWordStackTail guardSpec.tailOkL L₁ = true → checkWordStackTail guardSpec.tailOkL L₂ = true →
    encGuardedHalf specL L₁ = encGuardedHalf specL L₂ → L₁ = L₂
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], l :: ls, _, _, hw2, _, ht2, h => absurd h.symm (encL_ne_default (l :: ls) hw2 ht2 (by simp))
  | _, l :: ls, [], _, hw1, _, ht1, _, h => absurd h (encL_ne_default (l :: ls) hw1 ht1 (by simp))
  | 0, (t, d) :: _, _ :: _, hlen, _, _, _, _, _ => by
      exfalso; cases t <;> (rw [guardedStackBitLen_cons] at hlen; simp [guardedFrameBitLen, specL] at hlen)
  | _ + 1, (.L1, _) :: _, (.L0, _) :: _, _, _, _, _, _, h | _ + 1, (.L1, _) :: _, (.L01, _) :: _, _, _, _, _, _, h | _ + 1, (.L1, _) :: _, (.L001, _) :: _, _, _, _, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_L1, pow_succ_l, append_assoc_lb] at h0; simp [encL_L0, encL_L01, encL_L001, pow_succ_l, ListBlank.append, ListBlank.head_cons] at h0
  | _ + 1, (.L0, _) :: _, (.L1, _) :: _, _, _, _, _, _, h | _ + 1, (.L01, _) :: _, (.L1, _) :: _, _, _, _, _, _, h | _ + 1, (.L001, _) :: _, (.L1, _) :: _, _, _, _, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_L1, pow_succ_l, append_assoc_lb] at h0; simp [encL_L0, encL_L01, encL_L001, pow_succ_l, ListBlank.append, ListBlank.head_cons] at h0
  | _ + 1, (.L01, _) :: _, (.L001, _) :: _, _, _, _, _, _, h => by
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [encL_L01, encL_L001, pow_succ_l, ListBlank.append] at h1
  | _ + 1, (.L001, _) :: _, (.L01, _) :: _, _, _, _, _, _, h => by
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [encL_L01, encL_L001, pow_succ_l, ListBlank.append] at h1
  | _ + 1, (.L0, _) :: _, (.L01, _) :: _, _, hw1, hw2, ht1, _, h => absurd h (encL_L0_ne_L01 hw1 hw2 ht1)
  | _ + 1, (.L01, _) :: _, (.L0, _) :: _, _, hw1, hw2, _, ht2, h => absurd h.symm (encL_L0_ne_L01 hw2 hw1 ht2)
  | _ + 1, (.L0, _) :: _, (.L001, _) :: _, _, hw1, hw2, ht1, ht2, h => absurd h (encL_L0_ne_L001 hw1 hw2 ht1 ht2)
  | _ + 1, (.L001, _) :: _, (.L0, _) :: _, _, hw1, hw2, ht1, ht2, h => absurd h.symm (encL_L0_ne_L001 hw2 hw1 ht2 ht1)
  | n + 1, (.L1, d₁) :: rs₁, (.L1, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      by_cases hd : d₁ = d₂
      · subst hd
        have htl := drop_ones_eq_lb (d₁ + 1) _ _ (by simpa [encL_L1] using h)
        have hlen' : guardedStackBitLen specL rs₁ ≤ n := by
          have hge : 1 ≤ guardedFrameBitLen specL (.L1, d₁) := by simp [guardedFrameBitLen, specL]
          rw [guardedStackBitLen_cons] at hlen; omega
        rw [encL_inj_aux n rs₁ rs₂ hlen' (winL_tail hw1) (winL_tail hw2) (tailL_tail_all (.L1, d₁) rs₁ ht1) (tailL_tail_all (.L1, d₁) rs₂ ht2) htl]
      · exfalso; rcases lt_or_gt_of_ne hd with hlt | hlt
        · exact encL_L1_ne_diff hlt h hw1
        · exact encL_L1_ne_diff hlt h.symm hw2
  | n + 1, (.L0, d₁) :: rs₁, (.L0, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      have hs1 : encGuardedHalf specL (stepL0Tail d₁ rs₁) = (encGuardedHalf specL ((.L0, d₁) :: rs₁)).tail := by
        cases d₁ with
        | zero => simp [stepL0Tail, encL_L0, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d₁' => simp [stepL0Tail, encL_L0, pow_succ_l, ListBlank.append, ListBlank.tail_cons]
      have hs2 : encGuardedHalf specL (stepL0Tail d₂ rs₂) = (encGuardedHalf specL ((.L0, d₂) :: rs₂)).tail := by
        cases d₂ with
        | zero => simp [stepL0Tail, encL_L0, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d₂' => simp [stepL0Tail, encL_L0, pow_succ_l, ListBlank.append, ListBlank.tail_cons]
      have htl : encGuardedHalf specL (stepL0Tail d₁ rs₁) = encGuardedHalf specL (stepL0Tail d₂ rs₂) := by
        rw [hs1, hs2, h]
      have hne1 : rs₁ ≠ [] := by intro hnil; subst hnil; simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht1
      have hne2 : rs₂ ≠ [] := by intro hnil; subst hnil; simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht2
      have hwt1 : checkWordStackWindows guardSpec.winOkL (stepL0Tail d₁ rs₁) = true := by
        cases d₁ with | zero => exact winL_tail hw1 | succ d₁' => exact winL_change_L0 (d₁' + 1) d₁' rs₁ hw1
      have hwt2 : checkWordStackWindows guardSpec.winOkL (stepL0Tail d₂ rs₂) = true := by
        cases d₂ with | zero => exact winL_tail hw2 | succ d₂' => exact winL_change_L0 (d₂' + 1) d₂' rs₂ hw2
      have htt1 : checkWordStackTail guardSpec.tailOkL (stepL0Tail d₁ rs₁) = true := by
        cases d₁ with | zero => exact tailL_tail hne1 ht1 | succ d₁' => cases rs₁ with | nil => exact absurd rfl hne1 | cons _ _ => exact ht1
      have htt2 : checkWordStackTail guardSpec.tailOkL (stepL0Tail d₂ rs₂) = true := by
        cases d₂ with | zero => exact tailL_tail hne2 ht2 | succ d₂' => cases rs₂ with | nil => exact absurd rfl hne2 | cons _ _ => exact ht2
      have hlen' : guardedStackBitLen specL (stepL0Tail d₁ rs₁) ≤ n := by
        cases d₁ with
        | zero =>
            dsimp only [stepL0Tail]
            have hge : 1 ≤ guardedFrameBitLen specL (.L0, 0) := by decide
            rw [guardedStackBitLen_cons] at hlen; omega
        | succ d₁' =>
            dsimp only [stepL0Tail]
            have hge : 1 + guardedFrameBitLen specL (.L0, d₁') ≤ guardedFrameBitLen specL (.L0, d₁' + 1) := by simp [guardedFrameBitLen, specL]; omega
            rw [guardedStackBitLen_cons] at hlen ⊢; exact Nat.le_of_lt_succ (by omega)
      have hrec := encL_inj_aux n _ _ hlen' hwt1 hwt2 htt1 htt2 htl
      cases d₁ with
      | zero => cases d₂ with
        | zero => dsimp only [stepL0Tail] at hrec; rw [hrec]
        | succ d₂' => dsimp only [stepL0Tail] at hrec; rw [hrec] at hw1; rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
      | succ d₁' => cases d₂ with
        | zero => dsimp only [stepL0Tail] at hrec; rw [← hrec] at hw2; rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
        | succ d₂' => dsimp only [stepL0Tail] at hrec; injection hrec with hf hr; injection hf with _ hd; subst hd; subst hr; rfl
  | n + 1, (.L001, d₁) :: rs₁, (.L001, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      have hs1 : encGuardedHalf specL (stepL001Tail d₁ rs₁) =
          (encGuardedHalf specL ((.L001, d₁) :: rs₁)).tail.tail.tail := by
        cases d₁ with
        | zero => simp [stepL001Tail, encL_L001, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d₁' => simp [stepL001Tail, encL_L001, pow_succ_l, ListBlank.append, ListBlank.tail_cons]
      have hs2 : encGuardedHalf specL (stepL001Tail d₂ rs₂) =
          (encGuardedHalf specL ((.L001, d₂) :: rs₂)).tail.tail.tail := by
        cases d₂ with
        | zero => simp [stepL001Tail, encL_L001, pow_one_l, ListBlank.append, ListBlank.tail_cons]
        | succ d₂' => simp [stepL001Tail, encL_L001, pow_succ_l, ListBlank.append, ListBlank.tail_cons]
      have htl : encGuardedHalf specL (stepL001Tail d₁ rs₁) = encGuardedHalf specL (stepL001Tail d₂ rs₂) := by rw [hs1, hs2, h]
      have hwt1 : checkWordStackWindows guardSpec.winOkL (stepL001Tail d₁ rs₁) = true := by
        cases d₁ with | zero => exact winL_tail hw1 | succ d₁' => exact winL_change_L001 (d₁' + 1) d₁' rs₁ hw1
      have hwt2 : checkWordStackWindows guardSpec.winOkL (stepL001Tail d₂ rs₂) = true := by
        cases d₂ with | zero => exact winL_tail hw2 | succ d₂' => exact winL_change_L001 (d₂' + 1) d₂' rs₂ hw2
      have htt1 : checkWordStackTail guardSpec.tailOkL (stepL001Tail d₁ rs₁) = true := by
        cases d₁ with | zero => exact tailL_tail_all (.L001, 0) rs₁ ht1 | succ d₁' => cases rs₁ with | nil => rfl | cons _ _ => exact ht1
      have htt2 : checkWordStackTail guardSpec.tailOkL (stepL001Tail d₂ rs₂) = true := by
        cases d₂ with | zero => exact tailL_tail_all (.L001, 0) rs₂ ht2 | succ d₂' => cases rs₂ with | nil => rfl | cons _ _ => exact ht2
      have hlen' : guardedStackBitLen specL (stepL001Tail d₁ rs₁) ≤ n := by
        cases d₁ with
        | zero =>
            dsimp only [stepL001Tail]
            have hge : 1 ≤ guardedFrameBitLen specL (.L001, 0) := by decide
            rw [guardedStackBitLen_cons] at hlen; exact Nat.le_of_lt_succ (by omega)
        | succ d₁' =>
            dsimp only [stepL001Tail]
            have hge : 1 + guardedFrameBitLen specL (.L001, d₁') ≤ guardedFrameBitLen specL (.L001, d₁' + 1) := by simp [guardedFrameBitLen, specL]; omega
            rw [guardedStackBitLen_cons] at hlen ⊢; exact Nat.le_of_lt_succ (by omega)
      have hrec := encL_inj_aux n _ _ hlen' hwt1 hwt2 htt1 htt2 htl
      cases d₁ with
      | zero => cases d₂ with
        | zero => dsimp only [stepL001Tail] at hrec; rw [hrec]
        | succ d₂' => dsimp only [stepL001Tail] at hrec; rw [hrec] at hw1; rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
      | succ d₁' => cases d₂ with
        | zero => dsimp only [stepL001Tail] at hrec; rw [← hrec] at hw2; rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
        | succ d₂' => dsimp only [stepL001Tail] at hrec; injection hrec with hf hr; injection hf with _ hd; subst hd; subst hr; rfl
  | n + 1, (.L01, d₁) :: rs₁, (.L01, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      -- Symmetric edge case when one count is `0` and the other is `1` with `.L1` tail:
      have h0_ne_1L1 : ∀ (xs ys : List (ITokL × ℕ)) (d₃ : ℕ) (zs : List (ITokL × ℕ)),
          checkWordStackWindows guardSpec.winOkL ((.L01, 0) :: xs) = true →
          ys = (.L1, d₃) :: zs →
          encGuardedHalf specL ((.L01, 0) :: xs) = encGuardedHalf specL ((.L01, 1) :: ys) → False := by
        intro xs ys d₃ zs hwx hy heq; subst hy
        have htl := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail) heq
        simp only [encL_L01, show (0 : ℕ) + 1 = 1 by rfl, pow_one_l, ListBlank.append, ListBlank.tail_cons,
          show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl] at htl
        have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) htl
        cases xs with
        | nil => simp [encL_nil, default_tail_lb, default_head_lb] at h1
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | L01 | L1 => rw [win_cons_iff] at hwx; simp [guardSpec] at hwx
          | L001 => simp [encL_L001, pow_succ_l, ListBlank.append] at h1
          | L0 => cases dg with
            | succ _ => simp [encL_L0, pow_succ_l, ListBlank.append] at h1
            | zero => cases gs with
              | nil => simp [encL_L0, encL_nil, pow_one_l, ListBlank.append, default_head_lb] at h1
              | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 with
                | L1 => rw [win_cons_iff] at hwx; simp [guardSpec] at hwx
                | L0 => have hwxt := winL_tail hwx; dsimp only [List.tail] at hwxt; rw [win_cons_iff] at hwxt; simp [guardSpec] at hwxt
                | L01 => simp [encL_L0, encL_L01, pow_succ_l, pow_zero_l, ListBlank.append] at h1
                | L001 => simp [encL_L0, encL_L001, pow_succ_l, pow_zero_l, ListBlank.append] at h1
      have htl : (encGuardedHalf specL ((.L01, d₁) :: rs₁)).tail.tail = (encGuardedHalf specL ((.L01, d₂) :: rs₂)).tail.tail := by rw [h]
      cases d₁ with
      | zero => cases d₂ with
        | zero =>
            simp only [encL_L01, pow_succ_l, pow_zero_l, List.append_nil, ListBlank.append, ListBlank.tail_cons] at htl
            have hlen' : guardedStackBitLen specL rs₁ ≤ n := by
              have hge : 1 ≤ guardedFrameBitLen specL (.L01, 0) := by decide
              rw [guardedStackBitLen_cons] at hlen; omega
            rw [encL_inj_aux n rs₁ rs₂ hlen' (winL_tail hw1) (winL_tail hw2) (tailL_tail_all (.L01, 0) rs₁ ht1) (tailL_tail_all (.L01, 0) rs₂ ht2) htl]
        | succ d₂' =>
            by_cases hbad : d₂' = 0 ∧ ∃ d₃ r₃, rs₂ = (.L1, d₃) :: r₃
            · rcases hbad with ⟨rfl, d₃, r₃, rfl⟩; exact absurd h (h0_ne_1L1 rs₁ _ d₃ r₃ hw1 rfl)
            · have hw2' : checkWordStackWindows guardSpec.winOkL ((.L01, d₂') :: rs₂) = true := by
                cases d₂' with
                | succ _ => exact winL_head_L01_lift (fun _ => by omega) hw2
                | zero => cases rs₂ with | nil => rfl | cons g _ => rcases g with ⟨tg, dg⟩; cases tg with
                  | L1 => exact absurd ⟨rfl, dg, _, rfl⟩ hbad
                  | L01 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
                  | L0 | L001 => rw [win_cons_iff] at hw2 ⊢; exact hw2
              have ht2' : checkWordStackTail guardSpec.tailOkL ((.L01, d₂') :: rs₂) = true := by
                cases rs₂ with | nil => rfl | cons _ _ => exact ht2
              simp only [encL_L01, show (0 : ℕ) + 1 = 1 by rfl, pow_one_l, ListBlank.append, ListBlank.tail_cons] at htl
              have htl' : encGuardedHalf specL rs₁ = encGuardedHalf specL ((.L01, d₂') :: rs₂) := by
                simpa [encL_L01, pow_succ_l, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
              have hlen' : guardedStackBitLen specL rs₁ ≤ n := by
                have hge : 1 ≤ guardedFrameBitLen specL (.L01, 0) := by decide
                rw [guardedStackBitLen_cons] at hlen; omega
              have hrec := encL_inj_aux n rs₁ ((.L01, d₂') :: rs₂) hlen' (winL_tail hw1) hw2' (tailL_tail_all (.L01, 0) rs₁ ht1) ht2' htl'
              rw [hrec] at hw1; rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
      | succ d₁' => cases d₂ with
        | zero =>
            by_cases hbad : d₁' = 0 ∧ ∃ d₃ r₃, rs₁ = (.L1, d₃) :: r₃
            · rcases hbad with ⟨rfl, d₃, r₃, rfl⟩; exact absurd h.symm (h0_ne_1L1 rs₂ _ d₃ r₃ hw2 rfl)
            · have hw1' : checkWordStackWindows guardSpec.winOkL ((.L01, d₁') :: rs₁) = true := by
                cases d₁' with
                | succ _ => exact winL_head_L01_lift (fun _ => by omega) hw1
                | zero => cases rs₁ with | nil => rfl | cons g _ => rcases g with ⟨tg, dg⟩; cases tg with
                  | L1 => exact absurd ⟨rfl, dg, _, rfl⟩ hbad
                  | L01 => rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
                  | L0 | L001 => rw [win_cons_iff] at hw1 ⊢; exact hw1
              have ht1' : checkWordStackTail guardSpec.tailOkL ((.L01, d₁') :: rs₁) = true := by
                cases rs₁ with | nil => rfl | cons _ _ => exact ht1
              simp only [encL_L01, show (0 : ℕ) + 1 = 1 by rfl, pow_one_l, ListBlank.append, ListBlank.tail_cons] at htl
              have htl' : encGuardedHalf specL ((.L01, d₁') :: rs₁) = encGuardedHalf specL rs₂ := by
                simpa [encL_L01, pow_succ_l, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
              have hlen' : guardedStackBitLen specL ((.L01, d₁') :: rs₁) ≤ n := by
                have hge : 1 + guardedFrameBitLen specL (.L01, d₁') ≤ guardedFrameBitLen specL (.L01, d₁' + 1) := by simp [guardedFrameBitLen, specL]; omega
                rw [guardedStackBitLen_cons] at hlen ⊢; omega
              have hrec := encL_inj_aux n ((.L01, d₁') :: rs₁) rs₂ hlen' hw1' (winL_tail hw2) ht1' (tailL_tail_all (.L01, 0) rs₂ ht2) htl'
              rw [← hrec] at hw2; rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
        | succ d₂' =>
            by_cases hcase1 : (d₁' = 0 ∧ ∃ a b, rs₁ = (.L1, a) :: b) ∨ (d₂' = 0 ∧ ∃ a b, rs₂ = (.L1, a) :: b)
            · have heq2 : encGuardedHalf specL ((.L01, d₁') :: rs₁) = encGuardedHalf specL ((.L01, d₂') :: rs₂) := by
                simpa [encL_L01, pow_succ_l, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
              rcases hcase1 with ⟨rfl, a, b, rfl⟩ | ⟨rfl, a, b, rfl⟩
              · cases d₂' with
                | zero =>
                    have h2t := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail) heq2
                    simp only [encL_L01, pow_succ_l, pow_zero_l, List.append_nil, ListBlank.append, ListBlank.tail_cons] at h2t
                    have h0 := congrArg ListBlank.head h2t
                    cases rs₂ with
                    | nil => simp [encL_L1, encL_nil, pow_succ_l, ListBlank.append, default_head_lb] at h0
                    | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                      | L1 =>
                          have htl1 := tailL_tail (by simp) ht1; have htl2' := tailL_tail (by simp) ht2
                          have hlen'' : guardedStackBitLen specL ((.L1, a) :: b) ≤ n := by
                            have hge : 2 ≤ guardedFrameBitLen specL (.L01, 0 + 1) := by decide
                            rw [guardedStackBitLen_cons] at hlen; omega
                          have hw1a := winL_tail hw1; have hw2a := winL_tail hw2
                          have hrec := encL_inj_aux n ((.L1, a) :: b) ((.L1, _) :: _) hlen'' hw1a hw2a htl1 htl2' h2t
                          exact congrArg ((.L01, 1) :: ·) hrec
                      | L01 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
                      | L0 | L001 => simp [encL_L1, encL_L0, encL_L001, pow_succ_l, ListBlank.append] at h0
                | succ d₂'' =>
                    have h2t := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail) heq2
                    simp only [encL_L01, pow_succ_l, pow_zero_l, List.append_nil, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] at h2t
                    have h0 := congrArg ListBlank.head h2t
                    simp [encL_L1, pow_succ_l, ListBlank.append, ListBlank.head_cons] at h0
              · cases d₁' with
                | zero =>
                    have h2t := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail) heq2
                    simp only [encL_L01, pow_succ_l, pow_zero_l, List.append_nil, ListBlank.append, ListBlank.tail_cons] at h2t
                    have h0 := congrArg ListBlank.head h2t
                    cases rs₁ with
                    | nil => simp [encL_L1, encL_nil, pow_succ_l, ListBlank.append, default_head_lb] at h0
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
                      | L1 =>
                          have htl1 := tailL_tail (by simp) ht1; have htl2' := tailL_tail (by simp) ht2
                          have hlen'' : guardedStackBitLen specL ((.L1, dg) :: gs) ≤ n := by
                            have hge : 2 ≤ guardedFrameBitLen specL (.L01, 0 + 1) := by decide
                            rw [guardedStackBitLen_cons] at hlen; omega
                          have hrec := encL_inj_aux n ((.L1, dg) :: gs) ((.L1, a) :: b) hlen'' (winL_tail hw1) (winL_tail hw2) htl1 htl2' h2t
                          exact congrArg ((.L01, 1) :: ·) hrec
                      | L01 => rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
                      | L0 | L001 => simp [encL_L1, encL_L0, encL_L001, pow_succ_l, ListBlank.append] at h0
                | succ d₁'' =>
                    have h2t := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail) heq2
                    simp only [encL_L01, pow_succ_l, pow_zero_l, List.append_nil, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] at h2t
                    have h0 := congrArg ListBlank.head h2t
                    simp [encL_L1, pow_succ_l, ListBlank.append, ListBlank.head_cons] at h0
            · have hw1' : checkWordStackWindows guardSpec.winOkL ((.L01, d₁') :: rs₁) = true := by
                cases d₁' with
                | succ _ => exact winL_head_L01_lift (fun _ => by omega) hw1
                | zero =>
                    cases rs₁ with
                    | nil => rfl
                    | cons g _ =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | L1 => exact absurd (Or.inl ⟨rfl, dg, _, rfl⟩) hcase1
                        | L01 => rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
                        | L0 | L001 => rw [win_cons_iff] at hw1 ⊢; exact hw1
              have hw2' : checkWordStackWindows guardSpec.winOkL ((.L01, d₂') :: rs₂) = true := by
                cases d₂' with
                | succ _ => exact winL_head_L01_lift (fun _ => by omega) hw2
                | zero =>
                    cases rs₂ with
                    | nil => rfl
                    | cons g _ =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | L1 => exact absurd (Or.inr ⟨rfl, dg, _, rfl⟩) hcase1
                        | L01 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
                        | L0 | L001 => rw [win_cons_iff] at hw2 ⊢; exact hw2
              have ht1' : checkWordStackTail guardSpec.tailOkL ((.L01, d₁') :: rs₁) = true := by cases rs₁ with | nil => rfl | cons _ _ => exact ht1
              have ht2' : checkWordStackTail guardSpec.tailOkL ((.L01, d₂') :: rs₂) = true := by cases rs₂ with | nil => rfl | cons _ _ => exact ht2
              have heq2 : encGuardedHalf specL ((.L01, d₁') :: rs₁) = encGuardedHalf specL ((.L01, d₂') :: rs₂) := by
                simpa [encL_L01, pow_succ_l, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
              have hlen' : guardedStackBitLen specL ((.L01, d₁') :: rs₁) ≤ n := by
                have hge : 1 + guardedFrameBitLen specL (.L01, d₁') ≤ guardedFrameBitLen specL (.L01, d₁' + 1) := by simp [guardedFrameBitLen, specL]; omega
                rw [guardedStackBitLen_cons] at hlen ⊢; omega
              have hrec := encL_inj_aux n ((.L01, d₁') :: rs₁) ((.L01, d₂') :: rs₂) hlen' hw1' hw2' ht1' ht2' heq2
              injection hrec with hf hr; injection hf with _ hd; subst hd; subst hr; rfl
private theorem encR_R0_ne_R01 {d₁ d₂ : ℕ} {rs₁ rs₂ : List (ITokR × ℕ)}
    (hw1 : checkWordStackWindows guardSpec.winOkR ((.R0, d₁) :: rs₁) = true)
    (hw2 : checkWordStackWindows guardSpec.winOkR ((.R01, d₂) :: rs₂) = true)
    (ht1 : checkWordStackTail guardSpec.tailOkR ((.R0, d₁) :: rs₁) = true) :
    encGuardedHalf specR ((.R0, d₁) :: rs₁) ≠ encGuardedHalf specR ((.R01, d₂) :: rs₂) := by
  intro h
  obtain ⟨rfl, d₃, r₃, rfl, hd₃, _, _⟩ := validR_R0_inv hw1 ht1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd₃
  have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h
  cases d₂ with
  | succ _ => simp [encR_R0, encR_R1, encR_R01, pow_zero_l, pow_succ_l, ListBlank.append] at h2
  | zero => cases rs₂ with
    | nil => simp [encR_nil, encR_R0, encR_R1, encR_R01, pow_zero_l, pow_succ_l, ListBlank.append, default_head_lb] at h2
    | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 with
      | R01 | R1 => rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
      | R0 => simp [encR_R0, encR_R1, encR_R01, pow_zero_l, pow_succ_l, ListBlank.append] at h2

private theorem encR_inj_aux : ∀ (n : ℕ) (R₁ R₂ : List (ITokR × ℕ)),
    guardedStackBitLen specR R₁ ≤ n →
    checkWordStackWindows guardSpec.winOkR R₁ = true → checkWordStackWindows guardSpec.winOkR R₂ = true →
    checkWordStackTail guardSpec.tailOkR R₁ = true → checkWordStackTail guardSpec.tailOkR R₂ = true →
    encGuardedHalf specR R₁ = encGuardedHalf specR R₂ → R₁ = R₂
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], r :: rs, _, _, hw2, _, ht2, h => absurd h.symm (encR_ne_default (r :: rs) hw2 ht2 (by simp))
  | _, r :: rs, [], _, hw1, _, ht1, _, h => absurd h (encR_ne_default (r :: rs) hw1 ht1 (by simp))
  | 0, (t, d) :: _, _ :: _, hlen, _, _, _, _, _ => by
      exfalso; cases t <;> (rw [guardedStackBitLen_cons] at hlen; simp [guardedFrameBitLen, specR] at hlen)
  | _ + 1, (.R1, _) :: _, (.R0, _) :: _, _, _, _, _, _, h | _ + 1, (.R1, _) :: _, (.R01, _) :: _, _, _, _, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_R1, pow_succ_l, append_assoc_lb] at h0; simp [encR_R0, encR_R01, pow_succ_l, ListBlank.append, ListBlank.head_cons] at h0
  | _ + 1, (.R0, _) :: _, (.R1, _) :: _, _, _, _, _, _, h | _ + 1, (.R01, _) :: _, (.R1, _) :: _, _, _, _, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_R1, pow_succ_l, append_assoc_lb] at h0; simp [encR_R0, encR_R01, pow_succ_l, ListBlank.append, ListBlank.head_cons] at h0
  | _ + 1, (.R0, _) :: _, (.R01, _) :: _, _, hw1, hw2, ht1, _, h => absurd h (encR_R0_ne_R01 hw1 hw2 ht1)
  | _ + 1, (.R01, _) :: _, (.R0, _) :: _, _, hw1, hw2, _, ht2, h => absurd h.symm (encR_R0_ne_R01 hw2 hw1 ht2)
  | n + 1, (.R0, d₁) :: rs₁, (.R0, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      obtain ⟨rfl, d₃, r₃, rfl, _, hw1', ht1'⟩ := validR_R0_inv hw1 ht1
      obtain ⟨rfl, d₄, r₄, rfl, _, hw2', ht2'⟩ := validR_R0_inv hw2 ht2
      have htl := congrArg ListBlank.tail h
      simp only [encR_R0, pow_succ_l, pow_zero_l, List.append_nil, ListBlank.append, ListBlank.tail_cons] at htl
      have hlen' : guardedStackBitLen specR ((.R1, d₃) :: r₃) ≤ n := by
        have hge : 1 ≤ guardedFrameBitLen specR (.R0, 0) := by decide
        rw [guardedStackBitLen_cons] at hlen; omega
      have hrec := encR_inj_aux n ((.R1, d₃) :: r₃) ((.R1, d₄) :: r₄) hlen' hw1' hw2' ht1' ht2' htl
      exact congrArg ((.R0, 0) :: ·) hrec
  | n + 1, (.R1, d₁) :: rs₁, (.R1, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      by_cases hd : d₁ = d₂
      · subst hd
        have htl := drop_ones_eq_lb (d₁ + 1) _ _ (by simpa [encR_R1] using h)
        have hlen' : guardedStackBitLen specR rs₁ ≤ n := by
          have hge : 1 ≤ guardedFrameBitLen specR (.R1, d₁) := by simp [guardedFrameBitLen, specR]
          rw [guardedStackBitLen_cons] at hlen; omega
        rw [encR_inj_aux n rs₁ rs₂ hlen' (winR_tail hw1) (winR_tail hw2) (tailR_tail_all (.R1, d₁) rs₁ ht1) (tailR_tail_all (.R1, d₁) rs₂ ht2) htl]
      · exfalso; rcases lt_or_gt_of_ne hd with hlt | hlt
        · exact encR_R1_ne_diff hlt h hw1
        · exact encR_R1_ne_diff hlt h.symm hw2
  | n + 1, (.R01, d₁) :: rs₁, (.R01, d₂) :: rs₂, hlen, hw1, hw2, ht1, ht2, h => by
      have htl : (encGuardedHalf specR ((.R01, d₁) :: rs₁)).tail.tail = (encGuardedHalf specR ((.R01, d₂) :: rs₂)).tail.tail := by rw [h]
      cases d₁ with
      | zero => cases d₂ with
        | zero =>
            simp only [encR_R01, pow_succ_l, pow_zero_l, List.append_nil, ListBlank.append, ListBlank.tail_cons] at htl
            have hlen' : guardedStackBitLen specR rs₁ ≤ n := by
              have hge : 1 ≤ guardedFrameBitLen specR (.R01, 0) := by decide
              rw [guardedStackBitLen_cons] at hlen; omega
            rw [encR_inj_aux n rs₁ rs₂ hlen' (winR_tail hw1) (winR_tail hw2) (tailR_tail_all (.R01, 0) rs₁ ht1) (tailR_tail_all (.R01, 0) rs₂ ht2) htl]
        | succ d₂' =>
            have htl' : encGuardedHalf specR rs₁ = encGuardedHalf specR ((.R01, d₂') :: rs₂) := by
              simpa [encR_R01, pow_succ_l, pow_zero_l, List.append_nil, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
            have hlen' : guardedStackBitLen specR rs₁ ≤ n := by
              have hge : 1 ≤ guardedFrameBitLen specR (.R01, 0) := by decide
              rw [guardedStackBitLen_cons] at hlen; omega
            have ht2' : checkWordStackTail guardSpec.tailOkR ((.R01, d₂') :: rs₂) = true :=
              tailR_change_head .R01 (by decide) (d₂' + 1) d₂' rs₂ ht2
            have hrec := encR_inj_aux n rs₁ ((.R01, d₂') :: rs₂) hlen' (winR_tail hw1) (winR_change_R01 (d₂' + 1) d₂' rs₂ hw2) (tailR_tail_all (.R01, 0) rs₁ ht1) ht2' htl'
            rw [hrec] at hw1; rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
      | succ d₁' => cases d₂ with
        | zero =>
            have htl' : encGuardedHalf specR ((.R01, d₁') :: rs₁) = encGuardedHalf specR rs₂ := by
              simpa [encR_R01, pow_succ_l, pow_zero_l, List.append_nil, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
            have hlen' : guardedStackBitLen specR ((.R01, d₁') :: rs₁) ≤ n := by
              have hge : 1 + guardedFrameBitLen specR (.R01, d₁') ≤ guardedFrameBitLen specR (.R01, d₁' + 1) := by simp [guardedFrameBitLen, specR]; omega
              rw [guardedStackBitLen_cons] at hlen ⊢; omega
            have ht1' : checkWordStackTail guardSpec.tailOkR ((.R01, d₁') :: rs₁) = true :=
              tailR_change_head .R01 (by decide) (d₁' + 1) d₁' rs₁ ht1
            have hrec := encR_inj_aux n ((.R01, d₁') :: rs₁) rs₂ hlen' (winR_change_R01 (d₁' + 1) d₁' rs₁ hw1) (winR_tail hw2) ht1' (tailR_tail_all (.R01, 0) rs₂ ht2) htl'
            rw [← hrec] at hw2; rw [win_cons_iff] at hw2; simp [guardSpec] at hw2
        | succ d₂' =>
            have heq2 : encGuardedHalf specR ((.R01, d₁') :: rs₁) = encGuardedHalf specR ((.R01, d₂') :: rs₂) := by
              simpa [encR_R01, pow_succ_l, append_assoc_lb, ListBlank.append, ListBlank.tail_cons] using htl
            have ht1' : checkWordStackTail guardSpec.tailOkR ((.R01, d₁') :: rs₁) = true := tailR_change_head .R01 (by decide) (d₁' + 1) d₁' rs₁ ht1
            have ht2' : checkWordStackTail guardSpec.tailOkR ((.R01, d₂') :: rs₂) = true := tailR_change_head .R01 (by decide) (d₂' + 1) d₂' rs₂ ht2
            have hlen' : guardedStackBitLen specR ((.R01, d₁') :: rs₁) ≤ n := by
              have hge : 1 + guardedFrameBitLen specR (.R01, d₁') ≤ guardedFrameBitLen specR (.R01, d₁' + 1) := by simp [guardedFrameBitLen, specR]; omega
              rw [guardedStackBitLen_cons] at hlen ⊢; omega
            have hrec := encR_inj_aux n ((.R01, d₁') :: rs₁) ((.R01, d₂') :: rs₂) hlen' (winR_change_R01 (d₁' + 1) d₁' rs₁ hw1) (winR_change_R01 (d₂' + 1) d₂' rs₂ hw2) ht1' ht2' heq2
            injection hrec with hf hr; injection hf with _ hd; subst hd; subst hr; rfl

theorem audit_eval_inj (s₁ s₂ : GuardedStackState IStackMode ITokL ITokR)
    (hv₁ : evalOneSidedValid guardSpec s₁ = true) (hv₂ : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  have ⟨hwL1, hwR1, htL1, htR1⟩ := valid_implies_parts hv₁
  have ⟨hwL2, hwR2, htL2, htR2⟩ := valid_implies_parts hv₂
  rcases s₁ with ⟨m₁, L₁, R₁⟩; rcases s₂ with ⟨m₂, L₂, R₂⟩
  dsimp only at hwL1 hwR1 htL1 htR1 hwL2 hwR2 htL2 htR2
  have hq := congrArg Cfg.q heq
  have htape := congrArg Cfg.tape heq
  cases m₁ <;> cases m₂ <;> simp [evalStackCfg] at hq
  · have hr : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by simpa [evalStackCfg] using congrArg Tape.right htape
    have hl : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by
      apply ListBlank.ext; intro i; cases i with
      | zero => simpa [evalStackCfg, ListBlank.nth_zero] using congrArg Tape.head htape
      | succ k => have hlt : (encGuardedHalf specL L₁).tail = (encGuardedHalf specL L₂).tail := by simpa [evalStackCfg] using congrArg Tape.left htape
                  simpa [ListBlank.nth_succ] using congrArg (fun x => x.nth k) hlt
    rw [encL_inj_aux (guardedStackBitLen specL L₁) L₁ L₂ (le_refl _) hwL1 hwL2 htL1 htL2 hl,
        encR_inj_aux (guardedStackBitLen specR R₁) R₁ R₂ (le_refl _) hwR1 hwR2 htR1 htR2 hr]
  · have hl : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by simpa [evalStackCfg] using congrArg Tape.left htape
    have hr : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
      apply ListBlank.ext; intro i; cases i with
      | zero => simpa [evalStackCfg, ListBlank.nth_zero] using congrArg Tape.head htape
      | succ k => have hrt : (encGuardedHalf specR R₁).tail = (encGuardedHalf specR R₂).tail := by simpa [evalStackCfg] using congrArg Tape.right htape
                  simpa [ListBlank.nth_succ] using congrArg (fun x => x.nth k) hrt
    rw [encL_inj_aux (guardedStackBitLen specL L₁) L₁ L₂ (le_refl _) hwL1 hwL2 htL1 htL2 hl,
        encR_inj_aux (guardedStackBitLen specR R₁) R₁ R₂ (le_refl _) hwR1 hwR2 htR1 htR2 hr]
  · have hr : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by simpa [evalStackCfg] using congrArg Tape.right htape
    have hl : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by
      apply ListBlank.ext; intro i; cases i with
      | zero => simpa [evalStackCfg, ListBlank.nth_zero] using congrArg Tape.head htape
      | succ k => have hlt : (encGuardedHalf specL L₁).tail = (encGuardedHalf specL L₂).tail := by simpa [evalStackCfg] using congrArg Tape.left htape
                  simpa [ListBlank.nth_succ] using congrArg (fun x => x.nth k) hlt
    rw [encL_inj_aux (guardedStackBitLen specL L₁) L₁ L₂ (le_refl _) hwL1 hwL2 htL1 htL2 hl,
        encR_inj_aux (guardedStackBitLen specR R₁) R₁ R₂ (le_refl _) hwR1 hwR2 htR1 htR2 hr]
  · have hl : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by simpa [evalStackCfg] using congrArg Tape.left htape
    have hr : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
      apply ListBlank.ext; intro i; cases i with
      | zero => simpa [evalStackCfg, ListBlank.nth_zero] using congrArg Tape.head htape
      | succ k => have hrt : (encGuardedHalf specR R₁).tail = (encGuardedHalf specR R₂).tail := by simpa [evalStackCfg] using congrArg Tape.right htape
                  simpa [ListBlank.nth_succ] using congrArg (fun x => x.nth k) hrt
    rw [encL_inj_aux (guardedStackBitLen specL L₁) L₁ L₂ (le_refl _) hwL1 hwL2 htL1 htL2 hl,
        encR_inj_aux (guardedStackBitLen specR R₁) R₁ R₂ (le_refl _) hwR1 hwR2 htR1 htR2 hr]

private theorem no001_cons01 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> (1 : Fin 2) >> t).nth pos = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩; match pos with
  | 0 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | 1 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h0
  | p + 2 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 2 + 1 = (p + 1) + 2 by omega, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 2 + 2 = (p + 2) + 2 by omega, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_pow01 (d : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth pos = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 1) = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 2) = 1) := by
  induction d with
  | zero => simpa [pow_one_l, ListBlank.append] using no001_cons01 ht
  | succ d ih =>
      rw [pow_succ_l ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      simpa [ListBlank.append] using no001_cons01 ih

private theorem no001_pow1 (d : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth pos = 0 ∧
      ((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 1) = 0 ∧
      ((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 2) = 1) := by
  induction d with
  | zero =>
      intro pos ⟨h0, h1, h2⟩; cases pos with
      | zero => simp [pow_one_l, ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons] at h0
      | succ p =>
          rw [pow_one_l, ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons] at h0 h1 h2
          exact ht p ⟨h0, h1, h2⟩
  | succ d ih =>
      intro pos ⟨h0, h1, h2⟩; rw [pow_succ_l ([1] : List (Fin 2)) (d + 1), append_assoc_lb] at h0 h1 h2
      cases pos with
      | zero => simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons] at h0
      | succ p =>
          rw [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons] at h0 h1 h2
          exact ih p ⟨h0, h1, h2⟩

private theorem no001_encR : ∀ (R : List (ITokR × ℕ)),
    checkWordStackWindows guardSpec.winOkR R = true → checkWordStackTail guardSpec.tailOkR R = true →
    ∀ pos : ℕ, ¬((encGuardedHalf specR R).nth pos = 0 ∧
      (encGuardedHalf specR R).nth (pos + 1) = 0 ∧
      (encGuardedHalf specR R).nth (pos + 2) = 1)
  | [], _, _, pos => by
      intro ⟨_, _, h2⟩
      have hd : (default : ListBlank (Fin 2)).nth (pos + 2) = 0 := rfl
      rw [encR_nil, hd] at h2; cases h2
  | (.R1, d) :: rs, hw, ht, pos => by
      rw [encR_R1]
      exact no001_pow1 d (no001_encR rs (winR_tail hw) (tailR_tail_all (.R1, d) rs ht)) pos
  | (.R01, d) :: rs, hw, ht, pos => by
      rw [encR_R01]
      exact no001_pow01 d (no001_encR rs (winR_tail hw) (tailR_tail_all (.R01, d) rs ht)) pos
  | (.R0, d) :: rs, hw, ht, pos => by
      obtain ⟨rfl, d₂, r₂, rfl, _, hw', ht'⟩ := validR_R0_inv hw ht
      have hih := no001_encR ((.R1, d₂) :: r₂) hw' ht'
      have hh1 : (encGuardedHalf specR ((.R1, d₂) :: r₂)).head = 1 := by
        rw [encR_R1, pow_succ_l, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]
      have hred : encGuardedHalf specR ((.R0, 0) :: (.R1, d₂) :: r₂) = (0 : Fin 2) >> encGuardedHalf specR ((.R1, d₂) :: r₂) := by
        simp only [encR_R0, pow_succ_l, pow_zero_l, List.append_nil, ListBlank.append]
      rw [hred]
      intro ⟨h0, h1, h2⟩
      cases pos with
      | zero => simp only [Nat.zero_add, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons] at h1; rw [hh1] at h1; cases h1
      | succ p =>
          rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0 h1 h2
          exact hih p ⟨h0, h1, h2⟩

theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L)
    | .rightSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s hv pos hmatch
  have ⟨_, hwR, _, htR⟩ := valid_implies_parts hv
  have h0 := hmatch 0 (by decide); have h1 := hmatch 1 (by decide); have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encR s.R hwR htR pos ⟨h0, h1, h2⟩

-- Section 3: Frame Hygiene & Coalesced Word Discipline

private theorem proper_power_witness {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p ≤ w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  by_cases hlen2 : w.length < 2
  · simp [hlen2] at h
  · simp only [hlen2, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨i, _, hmod, hrot⟩
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> omega
    refine ⟨i + 1, by omega, ?_, hmod, hrot⟩
    rw [hq, Nat.mul_comm 2 (i + 1)]; exact Nat.mul_le_mul_left (i + 1) hq2

private theorem rot_eq_period_lt' {α : Type*} {w : List α} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : i + p < w.length) :
    w[i]? = w[i + p]? := by
  have h := congrArg (fun l => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop, Nat.add_comm p i] at h
  exact h.symm

private theorem rot_eq_period_tail' {α : Type*} {w : List α} {p j : ℕ}
    (_hp : p ≤ w.length) (hj : j < p) (hrot : w.drop p ++ w.take p = w) :
    w[w.length - p + j]? = w[j]? := by
  have h := congrArg (fun l => l[w.length - p + j]?) hrot
  rw [List.getElem?_append_right (by rw [List.length_drop]; omega),
    List.length_drop, Nat.add_sub_cancel_left, List.getElem?_take_of_lt hj] at h
  exact h.symm

private theorem get?_left {α : Type*} {a b : List α} {i : ℕ} (hi : i < a.length) :
    (a ++ b)[i]? = a[i]? := List.getElem?_append_left hi

private theorem get?_right {α : Type*} {a b : List α} {i : ℕ} (ha : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? := List.getElem?_append_right ha

private theorem list_pow_getElem?_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; simp; exact hi)]; simp [pow_replicate]

private theorem list_pow_getElem_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 2 = 0 then (0 : Fin 2) else 1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | i
      · rfl
      · rfl
      · have hi' : i < 2 * m := by omega
        change (([0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') = if (i + 2) % 2 = 0 then (0 : Fin 2) else 1
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_01 m i hi]

private theorem list_pow_getElem_001 (m i : ℕ) (hi : i < 3 * m) :
    (([0, 0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 3 = 2 then (1 : Fin 2) else 0 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · have hi' : i < 3 * m := by omega
        change (([0, 0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') = if (i + 3) % 3 = 2 then (1 : Fin 2) else 0
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_001 (m i : ℕ) (hi : i < 3 * m) :
    (([0, 0, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 3 = 2 then (1 : Fin 2) else 0) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_001 m i hi]

private theorem not_pp_bit_bit {x y : Fin 2} (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = a + b := by rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have hL : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[a - p]? = some x := by rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (a - p) (by omega)]
    have hR : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[a]? = some y := by rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_bit y b 0 (by omega)]
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _); rw [Nat.sub_add_cancel (by omega), hL, hR] at heq; exact hne (Option.some.inj heq)
  · have hL : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[0]? = some x := by rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 0 (by omega)]
    have hR : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[p]? = some y := by rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b (p - a) (by rw [hlen] at hp2; omega)]
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _); rw [Nat.zero_add, hL, hR] at heq; exact hne (Option.some.inj heq)

private theorem not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([1] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b := by rw [List.length_append, hlenA, hlenB]
  by_cases hpa : 2 * a ≤ p
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 1 b _ (by rw [hlen] at hp2; omega)] at heq; cases heq
  · by_cases hpodd : p % 2 = 1
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a p (by omega)] at heq; simp [hpodd] at heq
    · have hpeven : p % 2 = 0 := by omega
      rcases eq_or_lt_of_le hb with rfl | _
      · have : (2 * a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hpeven) (Nat.dvd_of_mod_eq_zero (by rw [hlen] at hmod; exact hmod))); omega
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 1 b _ (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 2) (by omega)] at heq
        have hp2e : (p - 2) % 2 = 0 := by omega
        simp [hp2e] at heq

private theorem not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([1] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := pow_len _ _
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + 2 * b - 2 + p < _)
    rw [hp1', get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b _ (by omega), list_pow_getElem?_01 b _ (by omega)] at heq
    have h1 : (a + 2 * b - 2 - a) % 2 = 0 := by omega
    have h2 : (a + 2 * b - 2 + 1 - a) % 2 = 1 := by omega
    simp [h1, h2] at heq
  · rcases eq_or_lt_of_le ha with ha_eq | _
    · by_cases hpeven : p % 2 = 0
      · have : (1 + 2 * b) % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hpeven) (Nat.dvd_of_mod_eq_zero (by simpa [hlen, ha_eq] using hmod))); omega
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (p - a) (by rw [hlen] at hp2; omega)] at heq
        have hpe : (p - a) % 2 = 0 := by omega
        simp [hpe] at heq
    · by_cases hpa : p < a
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b _ (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a (p - 2) (by omega)] at heq
        have hpe : (a + 2 * b - p + (p - 2) - a) % 2 = 0 := by omega
        simp [hpe] at heq
      · by_cases hpe : (p - a) % 2 = 0
        · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
          rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (p - a) (by rw [hlen] at hp2; omega)] at heq; simp [hpe] at heq
        · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
          rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (1 + p - a) (by rw [hlen] at hp2; omega)] at heq
          have h1e : (1 + p - a) % 2 = 0 := by omega
          simp [h1e] at heq

private theorem not_pp_0_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := pow_len _ _
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + 2 * b - 2 + p < _)
    rw [hp1', get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b _ (by omega), list_pow_getElem?_01 b _ (by omega)] at heq
    have h1 : (a + 2 * b - 2 - a) % 2 = 0 := by omega
    have h2 : (a + 2 * b - 2 + 1 - a) % 2 = 1 := by omega
    simp [h1, h2] at heq
  · by_cases hpa : p < a
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b _ (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) (by omega)] at heq
      have hpo : (a + 2 * b - p + (p - 1) - a) % 2 = 1 := by omega
      simp [hpo] at heq
    · by_cases hpo : (p - a) % 2 = 1
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (p - a) (by rw [hlen] at hp2; omega)] at heq; simp [hpo] at heq
      · rcases eq_or_lt_of_le ha with ha_eq | _
        · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
          rw [get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (2 - a) (by omega), list_pow_getElem?_01 b (2 + p - a) (by rw [hlen] at hp2; omega)] at heq
          have h1 : (2 - a) % 2 = 1 := by omega
          have h2 : (2 + p - a) % 2 = 0 := by omega
          simp [h1, h2] at heq
        · rcases eq_or_lt_of_le (Nat.le_of_not_lt hpa) with _ | _
          · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
            rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b _ (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) (by omega)] at heq
            have hpo1 : (a + 2 * b - p + (p - 1) - a) % 2 = 1 := by omega
            simp [hpo1] at heq
          · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
            rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (1 + p - a) (by rw [hlen] at hp2; omega)] at heq
            have h1o : (1 + p - a) % 2 = 1 := by omega
            simp [h1o] at heq

private theorem not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([0] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 2 * a + b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, hp1', get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a 1 (by omega)] at heq; cases heq
  · by_cases hpa : 2 * a ≤ p
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 0 b (1 + p - 2 * a) (by rw [hlen] at hp2; omega)] at heq; cases heq
    · by_cases hpodd : p % 2 = 1
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a p (by omega)] at heq; simp [hpodd] at heq
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 0 b _ (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 1) (by omega)] at heq
        have hp1o : (p - 1) % 2 = 1 := by omega
        simp [hp1o] at heq

private theorem not_pp_01_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([0, 0, 1] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)).length = 2 * a + 3 * b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, hp1', get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a 1 (by omega)] at heq; cases heq
  · by_cases hpa : 2 * a ≤ p
    · have heqt := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, show 2 * a + 3 * b - p + (p - 1) - 2 * a = 3 * b - 1 by omega, list_pow_getElem?_001 b (3 * b - 1) (by omega)] at heqt
      have h3m : (3 * b - 1) % 3 = 2 := by omega
      by_cases hlt : p - 1 < 2 * a
      · have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (1 + p - 2 * a) (by rw [hlen] at hp2; omega)] at hp1'
        have hm1 : (1 + p - 2 * a) % 3 = 2 := by by_contra hm; rw [if_neg hm] at hp1'; cases hp1'
        omega
      · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (p - 1 - 2 * a) (by rw [hlen] at hp2; omega)] at heqt
        have hm2 : (p - 1 - 2 * a) % 3 = 2 := by by_contra hm; rw [if_neg hm, if_pos h3m] at heqt; cases heqt
        have hp0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (p - 2 * a) (by rw [hlen] at hp2; omega)] at hp0
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (1 + p - 2 * a) (by rw [hlen] at hp2; omega)] at hp1'
        have hm0 : (p - 2 * a) % 3 ≠ 2 := by intro hm; rw [if_pos hm] at hp0; cases hp0
        have hm1 : (1 + p - 2 * a) % 3 = 2 := by by_contra hm; rw [if_neg hm] at hp1'; cases hp1'
        omega
    · by_cases hpodd : p % 2 = 1
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a p (by omega)] at heq; simp [hpodd] at heq
      · rcases Nat.lt_or_ge p 4 with hp4 | hp4
        · have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 * a + p < _)
          rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, get?_right (by rw [hlenA]; omega), hlenA, show 2 * a + p - 2 * a = p by omega, list_pow_getElem?_001 b 0 (by omega), list_pow_getElem?_001 b p (by rw [hlen] at hp2; omega)] at heq2
          have hp2v : p % 3 ≠ 2 := by intro hm; rw [if_pos hm] at heq2; cases heq2
          omega
        · have heq3 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 3 < p by omega) hrot
          rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, show 2 * a + 3 * b - p + (p - 3) - 2 * a = 3 * b - 3 by omega,
            list_pow_getElem?_001 b (3 * b - 3) (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 3) (by omega)] at heq3
          have h30 : (3 * b - 3) % 3 = 0 := by omega
          have hp3o : (p - 3) % 2 = 1 := by omega
          simp [h30, hp3o] at heq3

private theorem not_pp_001_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 0, 1] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := pow_len _ _
  have hlen : ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = 3 * a + 2 * b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
    rw [hp1', get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 1 (by omega), list_pow_getElem?_001 a 2 (by omega)] at heq; cases heq
  · by_cases hpa : p < 3 * a
    · have hpm : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hpm with hm0 | hm1 | hm2
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - p + 1) + p < _)
        rw [show 3 * a - p + 1 + p = 3 * a + 1 by omega, get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a (3 * a - p + 1) (by omega),
          get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 1 - 3 * a = 1 by omega, list_pow_getElem?_01 b 1 (by omega)] at heq
        have hm1' : (3 * a - p + 1) % 3 = 1 := by omega
        simp [hm1'] at heq
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - p) + p < _)
        rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a (3 * a - p) (by omega),
          get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_01 b 0 (by omega)] at heq
        have hm2' : (3 * a - p) % 3 = 2 := by omega
        simp [hm2'] at heq
      · by_cases hlt : p + 2 < 3 * a
        · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
          rw [get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 2 (by omega), list_pow_getElem?_001 a (2 + p) (by omega)] at heq
          have hm1' : (2 + p) % 3 = 1 := by omega
          simp [hm1'] at heq
        · have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
          rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 0 (by omega), list_pow_getElem?_001 a p (by omega)] at heq0
          have hm2' : p % 3 = 2 := by omega
          simp [hm2'] at heq0
    · have hp0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (p - 3 * a) (by rw [hlen] at hp2; omega)] at hp0
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (1 + p - 3 * a) (by rw [hlen] at hp2; omega)] at hp1'
      have hm0 : (p - 3 * a) % 2 = 0 := by by_contra hm; rw [if_neg hm] at hp0; cases hp0
      have hm1 : (1 + p - 3 * a) % 2 = 0 := by by_contra hm; rw [if_neg hm] at hp1'; cases hp1'
      omega

private theorem not_pp_1_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([1] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 0, 1] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)).length = a + 3 * b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a - 1 + p < _)
    rw [hp1', get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a (a - 1) (by omega), get?_right (by rw [hlenA]; omega), hlenA,
      show a - 1 + 1 - a = 0 by omega, list_pow_getElem?_001 b 0 (by omega)] at heq; cases heq
  · by_cases hpa : p ≤ a
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, show a + 3 * b - p + (p - 2) - a = 3 * b - 2 by omega,
        list_pow_getElem?_001 b (3 * b - 2) (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a (p - 2) (by omega)] at heq
      have hm : (3 * b - 2) % 3 = 1 := by omega
      simp [hm] at heq
    · have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (p - a) (by rw [hlen] at hp2; omega)] at heq0
      have hm2 : (p - a) % 3 = 2 := by by_contra hm; rw [if_neg hm] at heq0; cases heq0
      rcases eq_or_lt_of_le ha with ha_eq | _
      · have h3p : p % 3 = 0 := by omega
        have : (1 + 3 * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3p) (Nat.dvd_of_mod_eq_zero (by simpa [hlen, ha_eq] using hmod)))
        omega
      · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 1 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (1 + p - a) (by rw [hlen] at hp2; omega)] at heq1
        have hm0 : (1 + p - a) % 3 = 0 := by omega
        simp [hm0] at heq1

private theorem not_pp_0_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 0, 1] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)).length = a + 3 * b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + 1 + p < _)
    rw [hp1', get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA,
      show a + 1 - a = 1 by omega, show a + 1 + 1 - a = 2 by omega,
      list_pow_getElem?_001 b 1 (by omega), list_pow_getElem?_001 b 2 (by omega)] at heq; cases heq
  · by_cases hpa : p ≤ a
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, show a + 3 * b - p + (p - 1) - a = 3 * b - 1 by omega,
        list_pow_getElem?_001 b (3 * b - 1) (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) (by omega)] at heq
      have hm : (3 * b - 1) % 3 = 2 := by omega
      simp [hm] at heq
    · have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a 0 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (p - a) (by rw [hlen] at hp2; omega)] at heq0
      have hm2 : (p - a) % 3 ≠ 2 := by intro hm; rw [if_pos hm] at heq0; cases heq0
      have heqt := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, show a + 3 * b - p + (p - 1) - a = 3 * b - 1 by omega,
        list_pow_getElem?_001 b (3 * b - 1) (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (p - 1 - a) (by rw [hlen] at hp2; omega)] at heqt
      have hmt : (3 * b - 1) % 3 = 2 := by omega
      have hmt2 : (p - 1 - a) % 3 = 2 := by by_contra hm; simp [hmt, hm] at heqt
      have hdiv : (p - a) % 3 = 0 := by omega
      have hpge : a + 3 ≤ p := by omega
      have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
      have hw2 : ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b))[2]? = some 0 := by
        by_cases h2a : 2 < a
        · rw [get?_left (by rw [hlenA]; exact h2a), list_pow_getElem?_bit 0 a 2 h2a]
        · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (2 - a) (by omega), if_neg (by omega)]
      rw [hw2, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_001 b (2 + p - a) (by rw [hlen] at hp2; omega)] at heq2
      have h2m : (2 + p - a) % 3 = 2 := by omega
      simp [h2m] at heq2

private theorem not_pp_001_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 0, 1] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([0] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 3 * a + b := by rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | _
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
    rw [hp1', get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 1 (by omega), list_pow_getElem?_001 a 2 (by omega)] at heq; cases heq
  · by_cases hpa : 3 * a ≤ p
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 2 (by omega), get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 0 b (2 + p - 3 * a) (by rw [hlen] at hp2; omega)] at heq; cases heq
    · have hp_m : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hp_m with hm0 | hm1 | hm2
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + b - p + (p - 1) - 3 * a = b - 1 by omega,
          list_pow_getElem?_bit 0 b (b - 1) (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a (p - 1) (by omega)] at heq
        have hp13 : (p - 1) % 3 = 2 := by omega
        simp [hp13] at heq
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 1 (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a (1 + p) (by omega)] at heq
        have hp13 : (1 + p) % 3 = 2 := by omega
        simp [hp13] at heq
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_001 a 0 (by omega), list_pow_getElem?_001 a p (by omega)] at heq
        simp [hm2] at heq

theorem valid_framesL : ∀ L : List (ITokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true → checkWordStackTail guardSpec.tailOkL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | L0 => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | L1 | L01 | L001 => exact ⟨by simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hwint := winL_tail hwin
      have htailt := tailL_tail (by simp) htail
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesL ((t₂, d₂) :: rest) hwint htailt
      have hne : t₁ ≠ t₂ := by
        cases rest with
        | nil => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
        | cons _ _ => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specL] at hne ⊢
      refine ⟨⟨by simp [specL], fun _ => hne, hm⟩, ⟨by simp [specL], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest with | nil => trivial | cons _ _ => exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂ <;> simp only [specL, Nat.one_mul] at hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_0_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_0_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_1_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_01_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_001_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [win_cons_iff] at hwin; simp [guardSpec] at hwin
        · rw [not_pp_001_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with | nil => trivial | cons r₃ _ =>
          rcases r₃ with ⟨t₃, _⟩; refine ⟨fun ⟨hl1, hl2, hl3, h12, h23, h13, _⟩ => ?_, hn3⟩
          cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specL] at hl1 hl2 hl3 h12 h23 h13

theorem valid_framesR : ∀ R : List (ITokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true → checkWordStackTail guardSpec.tailOkR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | R0 => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | R1 | R01 => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hwint := winR_tail hwin
      have htailt := tailR_tail (by simp) htail
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesR ((t₂, d₂) :: rest) hwint htailt
      have hne : t₁ ≠ t₂ := by
        cases rest with
        | nil => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
        | cons _ _ => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specR.word t₁ ++ specR.word t₂ ≠ specR.word t₂ ++ specR.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specR] at hne ⊢
      refine ⟨⟨by simp [specR], fun _ => hne, hm⟩, ⟨by simp [specR], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest with | nil => trivial | cons _ _ => exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂ <;> simp only [specR, Nat.one_mul] at hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_0_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with | nil => trivial | cons r₃ _ =>
          rcases r₃ with ⟨t₃, _⟩; refine ⟨fun ⟨hl1, hl2, hl3, h12, h23, h13, _⟩ => ?_, hn3⟩
          cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specR] at hl1 hl2 hl3 h12 h23 h13

-- Coalesced-word helpers (`GuardedCoalescedWord`):
private def evalNonTw {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) : List (Tok × ℕ) → List Γ
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word tw then (spec.word t ^ (spec.stride t * d + spec.offset t)) ++ evalNonTw spec tw rest
      else []

private theorem takeNonTw_stop_zero {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by cases xs <;> rfl

private theorem takeNonTw_stop {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) :
    (xs : List (Tok × ℕ)) → (k : ℕ) →
    (match xs with | [] => True | (t, _) :: _ => spec.word t = spec.word tw) →
    takeNonTwPrefix spec tw xs k = []
  | [], 0, _ => rfl | [], _ + 1, _ => rfl | (_, _) :: _, 0, _ => rfl
  | (t, _) :: _, _ + 1, h => by change (if spec.word t ≠ spec.word tw then _ else []) = []; simp [h]

private theorem takeNonTw_step {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) (k : ℕ)
    (hne : spec.word t ≠ spec.word tw) :
    takeNonTwPrefix spec tw ((t, d) :: rest) (k + 1) =
      ((spec.word t) ^ (spec.stride t * d + spec.offset t)).take (k + 1) ++
        takeNonTwPrefix spec tw rest (k + 1 - (((spec.word t) ^ (spec.stride t * d + spec.offset t)).take (k + 1)).length) := by
  change (if spec.word t ≠ spec.word tw then _ else []) = _; simp [hne]

private theorem takeNonTwPrefix_prefix {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) :
    ∀ (k : ℕ) (xs : List (Tok × ℕ)), takeNonTwPrefix spec tw xs k <+: evalNonTw spec tw xs
  | 0, [] => ⟨[], rfl⟩ | 0, _ :: _ => ⟨_, rfl⟩ | _ + 1, [] => ⟨[], rfl⟩
  | k + 1, (t, d) :: rest => by
      by_cases h : spec.word t ≠ spec.word tw
      · rw [takeNonTw_step spec tw t d rest k h]; simp only [evalNonTw, if_pos h]
        set w := spec.word t ^ (spec.stride t * d + spec.offset t)
        have ih := takeNonTwPrefix_prefix spec tw (k + 1 - (w.take (k + 1)).length) rest
        rcases Nat.le_or_ge (k + 1) w.length with hle | hge
        · rw [List.length_take_of_le hle, Nat.sub_self, takeNonTw_stop_zero, List.append_nil]
          exact ⟨w.drop (k + 1) ++ evalNonTw spec tw rest, by rw [← List.append_assoc, List.take_append_drop]⟩
        · rw [List.take_of_length_le hge] at ih ⊢; rcases ih with ⟨suf, hsuf⟩; exact ⟨suf, by rw [List.append_assoc, hsuf]⟩
      · rw [takeNonTw_stop spec tw ((t, d) :: rest) (k + 1) (not_not.mp h)]; simp only [evalNonTw, if_neg h]; exact ⟨[], rfl⟩

private theorem not_infix_prefix {α : Type*} {w a b : List α} (hp : a <+: b) (hnb : ¬ w <:+: b) : ¬ w <:+: a :=
  fun hi => hnb (hi.trans hp.isInfix)

private theorem not_infix_0101_prepend_0s {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (0 : Fin 2)) (hnb : ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: b)
    (hnb101 : ¬ ([1, 0, 1] : List (Fin 2)) <+: b) :
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([0, 1, 0, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · by_cases hgap : p.length + 1 < a.length
    · have hg := congrArg (fun l => l[p.length + 1]?) heq'
      rw [List.getElem?_append_left hgap, List.getElem?_eq_getElem hgap, ha _ (List.getElem_mem hgap),
        List.getElem?_append_right (le_of_lt (by omega : p.length < p.length + 1)), show p.length + 1 - p.length = 1 by omega] at hg; cases hg
    · have hpl : p.length + 1 = a.length := by omega
      have hsub := congrArg (List.drop a.length) heq'
      have htake : ([0, 1, 0, 1] ++ s).drop (a.length - p.length) = [1, 0, 1] ++ s := by
        rw [← hpl, Nat.add_sub_cancel_left]; rfl
      rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, htake] at hsub
      exact hnb101 ⟨s, hsub.symm⟩
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length hp_ge, ← List.append_assoc] at hdrop; exact hdrop.symm

private theorem not_infix_0101_prepend_1s {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (1 : Fin 2)) (hnb : ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: b) :
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([0, 1, 0, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hg := congrArg (fun l => l[p.length]?) heq'
    rw [List.getElem?_append_left hp_lt, List.getElem?_eq_getElem hp_lt, ha _ (List.getElem_mem hp_lt),
      List.getElem?_append_right (le_refl _), Nat.sub_self] at hg; cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length hp_ge, ← List.append_assoc] at hdrop; exact hdrop.symm

private theorem not_infix_0101_of_001_tail {m : ℕ} {b : List (Fin 2)}
    (hnb : ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: b)
    (hno01 : ¬ ([0, 1] : List (Fin 2)) <+: b)
    (hb0 : b[0]? ≠ some 1) :
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: ((([0, 0, 1] : List (Fin 2)) ^ m) ++ b) := by
  induction m with
  | zero => simpa [pow_zero_l] using hnb
  | succ m ih =>
      intro ⟨p, s, heq⟩
      have heq' : [0, 0, 1] ++ ((([0, 0, 1] : List (Fin 2)) ^ m) ++ b) = p ++ ([0, 1, 0, 1] ++ s) := by
        simpa [pow_succ_l, List.append_assoc] using heq.symm
      rcases Nat.lt_or_ge p.length 3 with hp_lt | hp_ge
      · cases hpl : p.length with
        | zero =>
            have hpnil : p = [] := List.eq_nil_of_length_eq_zero hpl; subst hpnil
            have h2 := congrArg (fun l => l[2]?) heq'; simp at h2
        | succ p' => cases p' with
          | zero =>
              have h3 : (([0, 0, 1] : List (Fin 2)) ^ m ++ b)[0]? = some 0 := by
                have hg := congrArg (fun l => l[3]?) heq'
                have hr : (p ++ ([0, 1, 0, 1] ++ s))[3]? = some 0 := by
                  rw [List.getElem?_append_right (by omega), show 3 - p.length = 2 by omega]; rfl
                simpa [List.getElem?_append_right (by decide : ([0, 0, 1] : List (Fin 2)).length ≤ 3)] using hg.trans hr
              have h4 : (([0, 0, 1] : List (Fin 2)) ^ m ++ b)[1]? = some 1 := by
                have hg := congrArg (fun l => l[4]?) heq'
                have hr : (p ++ ([0, 1, 0, 1] ++ s))[4]? = some 1 := by
                  rw [List.getElem?_append_right (by omega), show 4 - p.length = 3 by omega]; rfl
                simpa [List.getElem?_append_right (by decide : ([0, 0, 1] : List (Fin 2)).length ≤ 4)] using hg.trans hr
              cases m with
              | zero => simp only [pow_zero_l, List.nil_append] at h3 h4
                        have hpre : ([0, 1] : List (Fin 2)) <+: b := by
                          cases b with | nil => cases h3 | cons x bs => cases bs with | nil => cases h4 | cons y bs2 => simp at h3 h4; subst h3; subst h4; exact ⟨bs2, rfl⟩
                        exact hno01 hpre
              | succ m' => rw [pow_succ_l, List.append_assoc] at h4; simp at h4
          | succ p'' => cases p'' with
            | zero =>
                have h3 := congrArg (fun l => l[3]?) heq'
                have hr : (p ++ ([0, 1, 0, 1] ++ s))[3]? = some 1 := by
                  rw [List.getElem?_append_right (by omega), show 3 - p.length = 1 by omega]; rfl
                rw [hr, List.getElem?_append_right (by decide : ([0, 0, 1] : List (Fin 2)).length ≤ 3)] at h3
                have h1s : (([0, 0, 1] : List (Fin 2)) ^ m ++ b)[0]? = some 1 := by simpa using h3
                cases m with
                | zero => simp only [pow_zero_l, List.nil_append] at h1s; exact hb0 h1s
                | succ m' => rw [pow_succ_l, List.append_assoc] at h1s; simp at h1s
            | succ _ => omega
      · refine ih ⟨p.drop 3, s, ?_⟩
        have hdrop := congrArg (List.drop 3) heq'
        have hl3 : ([0, 0, 1] : List (Fin 2)).length = 3 := rfl
        rw [← hl3, List.drop_left, hl3, List.drop_append_of_le_length hp_ge, ← List.append_assoc] at hdrop; exact hdrop.symm

private theorem evalNonTwL_not_infix : ∀ (L : List (ITokL × ℕ)),
    checkWordStackWindows guardSpec.winOkL L = true →
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: evalNonTw specL .L01 L
  | [], _ => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw] at this
  | (.L01, _) :: _, _ => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw, specL] at this
  | (.L1, d) :: rest, hw => by
      have ih := evalNonTwL_not_infix rest (winL_tail hw)
      have heval : evalNonTw specL .L01 ((.L1, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) ++ evalNonTw specL .L01 rest := by simp [evalNonTw, specL]
      rw [heval]; exact not_infix_0101_prepend_1s (fun z hz => by rw [pow_replicate] at hz; exact List.eq_of_mem_replicate hz) ih
  | (.L0, d) :: rest, hw => by
      have ih := evalNonTwL_not_infix rest (winL_tail hw)
      have heval : evalNonTw specL .L01 ((.L0, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) ++ evalNonTw specL .L01 rest := by simp [evalNonTw, specL]
      have hno101 : ¬ ([1, 0, 1] : List (Fin 2)) <+: evalNonTw specL .L01 rest := by
        cases rest with
        | nil => intro ⟨s, h⟩; cases h
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | L0 => simp [evalNonTw, specL, pow_succ_l]
          | L001 => simp [evalNonTw, specL, pow_succ_l]
          | L01 => simp [evalNonTw, specL]
          | L1 =>
              rw [win_cons_iff] at hw; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by simpa [guardSpec] using hw.1)
              have hev : evalNonTw specL .L01 ((.L1, k + 1) :: gs) = (([1] : List (Fin 2)) ^ (k + 1 + 1)) ++ evalNonTw specL .L01 gs := by simp [evalNonTw, specL]
              rw [hev, pow_succ_l, pow_succ_l]; simp
      rw [heval]; exact not_infix_0101_prepend_0s (fun z hz => by rw [pow_replicate] at hz; exact List.eq_of_mem_replicate hz) ih hno101
  | (.L001, d) :: rest, hw => by
      have ih := evalNonTwL_not_infix rest (winL_tail hw)
      have heval : evalNonTw specL .L01 ((.L001, d) :: rest) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) ++ evalNonTw specL .L01 rest := by simp [evalNonTw, specL]
      have hb0 : (evalNonTw specL .L01 rest)[0]? ≠ some 1 := by
        cases rest with
        | nil => simp [evalNonTw]
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
          | L01 => simp [evalNonTw, specL]
          | L0 => simp [evalNonTw, specL, pow_succ_l]
          | L001 => simp [evalNonTw, specL, pow_succ_l]
      have hno01 : ¬ ([0, 1] : List (Fin 2)) <+: evalNonTw specL .L01 rest := by
        cases rest with
        | nil => intro ⟨s, h⟩; cases h
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
          | L01 => simp [evalNonTw, specL]
          | L001 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
          | L0 => cases dg with
            | succ dg' => simp [evalNonTw, specL, pow_succ_l]
            | zero => cases gs with
              | nil => simp [evalNonTw, specL, pow_succ_l, pow_zero_l]
              | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 with
                | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
                | L01 => simp [evalNonTw, specL, pow_succ_l, pow_zero_l]
                | L0 => simp [evalNonTw, specL, pow_succ_l, pow_zero_l]
                | L001 => simp [evalNonTw, specL, pow_succ_l, pow_zero_l]
      rw [heval]; exact not_infix_0101_of_001_tail ih hno01 hb0

theorem coalesced_L_of_winL : ∀ L : List (ITokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true → GuardedCoalescedWord specL .L01 L
  | [], _ => trivial
  | f :: rest, hwin => by
      have ih := coalesced_L_of_winL rest (winL_tail hwin)
      refine ⟨?_, ih⟩
      have hw : 3 * (specL.word .L01).length = 6 := rfl
      have h012 : (specL.word .L01) ^ 2 = [0, 1, 0, 1] := rfl
      rw [hw, h012]
      exact not_infix_prefix (takeNonTwPrefix_prefix specL .L01 6 (f :: rest)) (evalNonTwL_not_infix (f :: rest) hwin)

private theorem evalNonTwR_not_infix : ∀ (R : List (ITokR × ℕ)),
    checkWordStackWindows guardSpec.winOkR R = true → checkWordStackTail guardSpec.tailOkR R = true →
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: evalNonTw specR .R01 R
  | [], _, _ => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw] at this
  | (.R01, _) :: _, _, _ => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw, specR] at this
  | (.R1, d) :: rest, hw, ht => by
      have ih := evalNonTwR_not_infix rest (winR_tail hw) (tailR_tail_all (.R1, d) rest ht)
      have heval : evalNonTw specR .R01 ((.R1, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) ++ evalNonTw specR .R01 rest := by simp [evalNonTw, specR]
      rw [heval]; exact not_infix_0101_prepend_1s (fun z hz => by rw [pow_replicate] at hz; exact List.eq_of_mem_replicate hz) ih
  | (.R0, d) :: rest, hw, ht => by
      obtain ⟨rfl, d₂, r₂, rfl, hd₂, hw', ht'⟩ := validR_R0_inv hw ht
      have ih := evalNonTwR_not_infix ((.R1, d₂) :: r₂) hw' ht'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
      have heval : evalNonTw specR .R01 ((.R0, 0) :: (.R1, k + 1) :: r₂) = [0] ++ evalNonTw specR .R01 ((.R1, k + 1) :: r₂) := by
        simp [evalNonTw, specR, pow_one_l]
      have hno101 : ¬ ([1, 0, 1] : List (Fin 2)) <+: evalNonTw specR .R01 ((.R1, k + 1) :: r₂) := by
        have hev : evalNonTw specR .R01 ((.R1, k + 1) :: r₂) = (([1] : List (Fin 2)) ^ (k + 1 + 1)) ++ evalNonTw specR .R01 r₂ := by simp [evalNonTw, specR]
        rw [hev, pow_succ_l, pow_succ_l]; simp
      rw [heval]; exact not_infix_0101_prepend_0s (fun z hz => by simp at hz; exact hz) ih hno101

theorem coalesced_R_of_winR : ∀ R : List (ITokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true → checkWordStackTail guardSpec.tailOkR R = true →
    GuardedCoalescedWord specR .R01 R
  | [], _, _ => trivial
  | f :: rest, hwin, htail => by
      have ih := coalesced_R_of_winR rest (winR_tail hwin) (tailR_tail_all f rest htail)
      refine ⟨?_, ih⟩
      have hw : 3 * (specR.word .R01).length = 6 := rfl
      have h012 : (specR.word .R01) ^ 2 = [0, 1, 0, 1] := rfl
      rw [hw, h012]
      exact not_infix_prefix (takeNonTwPrefix_prefix specR .R01 6 (f :: rest)) (evalNonTwR_not_infix (f :: rest) hwin htail)
-- Section 4: Raw TM Sweeps, HalfUpdate & Soundness

private def MSDir (c c' : Cfg (Fin 2) (Fin 6)) (k : ℕ) (d : Dir) : Prop :=
  1 ≤ k ∧ multiStep tm509 c k = some c' ∧ GSFinalStepDir tm509 c k d

private theorem msDir_single {c c' : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (hs : step tm509 c = some c') (hd : gsStepMoveDir tm509 c = some d) :
    MSDir c c' 1 d :=
  ⟨le_rfl, hs, ⟨c, rfl, hd⟩⟩

private theorem msDir_prepend {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (h1 : multiStep tm509 c₁ m = some c₂) (h2 : MSDir c₂ c₃ n d) :
    MSDir c₁ c₃ (m + n) d := by
  rcases h2 with ⟨hn, hm2, ⟨cprev, hprev, hdir⟩⟩
  refine ⟨by omega, ms_add h1 hm2, ⟨cprev, ?_, hdir⟩⟩
  have heq : m + n - 1 = m + (n - 1) := by omega
  rw [heq]; exact ms_add h1 hprev

abbrev lb0 (x : ListBlank (Fin 2)) : ListBlank (Fin 2) := ListBlank.cons (0 : Fin 2) x
private abbrev lb1 (x : ListBlank (Fin 2)) : ListBlank (Fin 2) := ListBlank.cons (1 : Fin 2) x

private theorem cfg_left_eq_raw (q : Fin 6) (b : Fin 2) (L R : ListBlank (Fin 2)) :
    ((ListBlank.cons b L) <{{q}} R) = (⟨some q, Tape.mk b L R⟩ : Cfg (Fin 2) (Fin 6)) := by
  simp [ListBlank.head_cons, ListBlank.tail_cons]

private theorem cfg_right_eq_raw (q : Fin 6) (b : Fin 2) (L R : ListBlank (Fin 2)) :
    (L {{q}}> (ListBlank.cons b R)) = (⟨some q, Tape.mk b L R⟩ : Cfg (Fin 2) (Fin 6)) := by
  simp [ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_step_0_0 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 0, Tape.mk 0 L R⟩ : Cfg (Fin 2) (Fin 6)) ((lb1 L) {{1}}> R) 1 Dir.right :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_0_1 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 0, Tape.mk 1 L R⟩ : Cfg (Fin 2) (Fin 6)) (L <{{2}} (lb1 R)) 1 Dir.left :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_1_0 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 1, Tape.mk 0 L R⟩ : Cfg (Fin 2) (Fin 6)) (L <{{0}} (lb1 R)) 1 Dir.left :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_1_1 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 1, Tape.mk 1 L R⟩ : Cfg (Fin 2) (Fin 6)) ((lb0 L) {{4}}> R) 1 Dir.right :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_2_0 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 2, Tape.mk 0 L R⟩ : Cfg (Fin 2) (Fin 6)) (L <{{3}} (lb0 R)) 1 Dir.left :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_halt_2_1 (L R : ListBlank (Fin 2)) :
    (step tm509 (⟨some 2, Tape.mk 1 L R⟩ : Cfg (Fin 2) (Fin 6))).isNone = true := rfl

private theorem raw_step_3_0 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 3, Tape.mk 0 L R⟩ : Cfg (Fin 2) (Fin 6)) (L <{{1}} (lb1 R)) 1 Dir.left :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_3_1 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 3, Tape.mk 1 L R⟩ : Cfg (Fin 2) (Fin 6)) (L <{{3}} (lb1 R)) 1 Dir.left :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_4_0 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 4, Tape.mk 0 L R⟩ : Cfg (Fin 2) (Fin 6)) ((lb1 L) {{1}}> R) 1 Dir.right :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_4_1 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 4, Tape.mk 1 L R⟩ : Cfg (Fin 2) (Fin 6)) ((lb1 L) {{5}}> R) 1 Dir.right :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_5_0 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 5, Tape.mk 0 L R⟩ : Cfg (Fin 2) (Fin 6)) (L <{{0}} (lb0 R)) 1 Dir.left :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem raw_step_5_1 (L R : ListBlank (Fin 2)) :
    MSDir (⟨some 5, Tape.mk 1 L R⟩ : Cfg (Fin 2) (Fin 6)) ((lb0 L) {{1}}> R) 1 Dir.right :=
  msDir_single (by simp [step, tm509, Tape.write, Tape.move, ListBlank.cons]) rfl

private theorem step_mAL_0_dir (L R : ListBlank (Fin 2)) :
    MSDir ((lb0 L) <{{0}} R) ((lb1 L) {{1}}> R) 1 Dir.right := by
  rw [cfg_left_eq_raw]; exact raw_step_0_0 L R

private theorem step_mAL_1 (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb1 L) <{{0}} R) 1 = some (L <{{2}} (lb1 R)) := by
  rw [cfg_left_eq_raw]; exact (raw_step_0_1 L R).2.1

private theorem step_mAL_halt (L R : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep tm509 (lb1 (lb1 L) <{{0}} R) 1 = some cfg_h ∧
      (step tm509 cfg_h).isNone = true :=
  ⟨lb1 L <{{2}} (lb1 R), step_mAL_1 (lb1 L) R, by rw [cfg_left_eq_raw]; exact raw_halt_2_1 L (lb1 R)⟩

private theorem step_mBR_0_dir (L R : ListBlank (Fin 2)) :
    MSDir (L {{1}}> (lb0 R)) (L <{{0}} (lb1 R)) 1 Dir.left := by
  rw [cfg_right_eq_raw]; exact raw_step_1_0 L R

private theorem step_B_111 (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{1}}> (lb1 (lb1 (lb1 R)))) 3 = some ((lb0 (lb1 (lb0 L))) {{1}}> R) := by
  have h1 := (raw_step_1_1 L (lb1 (lb1 R))).2.1
  have h2 := (raw_step_4_1 (lb0 L) (lb1 R)).2.1
  have h3 := (raw_step_5_1 (lb1 (lb0 L)) R).2.1
  rw [← cfg_right_eq_raw] at h1 h2 h3
  exact ms_add (ms_add h1 h2) h3

private theorem ms_B_ones3 (n : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{1}}> ((([1] : List (Fin 2)) ^ (3 * n)) +> R)) (3 * n) =
      some (((([0, 1, 0] : List (Fin 2)) ^ n) +> L) {{1}}> R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
      have hp : ([1] : List (Fin 2)) ^ (3 * (n + 1)) = [1, 1, 1] ++ (([1] : List (Fin 2)) ^ (3 * n)) := by
        rw [show 3 * (n + 1) = 3 + 3 * n by omega, pow_add_l]; rfl
      rw [hp, append_assoc_lb]
      have h1 := step_B_111 L ((([1] : List (Fin 2)) ^ (3 * n)) +> R)
      have h2 := ih (lb0 (lb1 (lb0 L)))
      have hL : (([0, 1, 0] : List (Fin 2)) ^ n) +> (lb0 (lb1 (lb0 L))) = (([0, 1, 0] : List (Fin 2)) ^ (n + 1)) +> L := by
        rw [pow_succ_right_l ([0, 1, 0] : List (Fin 2)) n, append_assoc_lb]; rfl
      rw [hL] at h2; rw [show 3 * (n + 1) = 3 + 3 * n by omega]; exact ms_add h1 h2

private theorem step_B_1_done_dir (L R : ListBlank (Fin 2)) :
    MSDir (L {{1}}> (lb1 R)) ((lb0 L) {{4}}> R) 1 Dir.right := by
  rw [cfg_right_eq_raw]; exact raw_step_1_1 L R

private theorem step_B_11_0_dir (L R : ListBlank (Fin 2)) :
    MSDir (L {{1}}> (lb1 (lb1 (lb0 R)))) (L <{{3}} (lb0 (lb1 (lb0 R)))) 5 Dir.left := by
  have h1 := (raw_step_1_1 L (lb1 (lb0 R))).2.1
  have h2 := (raw_step_4_1 (lb0 L) (lb0 R)).2.1
  have h3 := (raw_step_5_0 (lb1 (lb0 L)) R).2.1
  have h4 := (raw_step_0_1 (lb0 L) (lb0 R)).2.1
  have h5 := raw_step_2_0 L (lb1 (lb0 R))
  rw [← cfg_right_eq_raw] at h1 h2 h3
  rw [← cfg_left_eq_raw] at h4 h5
  exact msDir_prepend (ms_add (ms_add (ms_add h1 h2) h3) h4) h5

private theorem step_E_01 (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{4}}> (lb0 (lb1 R))) 2 = some ((lb0 (lb1 L)) {{4}}> R) := by
  have h1 := (raw_step_4_0 L (lb1 R)).2.1
  have h2 := (raw_step_1_1 (lb1 L) R).2.1
  rw [← cfg_right_eq_raw] at h1 h2
  exact ms_add h1 h2

private theorem ms_E_R01 (n : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{4}}> ((([0, 1] : List (Fin 2)) ^ n) +> R)) (2 * n) =
      some (((([0, 1] : List (Fin 2)) ^ n) +> L) {{4}}> R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ_l, append_assoc_lb]
      have h1 := step_E_01 L ((([0, 1] : List (Fin 2)) ^ n) +> R)
      have h2 := ih (lb0 (lb1 L))
      have hL : (([0, 1] : List (Fin 2)) ^ n) +> (lb0 (lb1 L)) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> L := by
        rw [pow_succ_right_l ([0, 1] : List (Fin 2)) n, append_assoc_lb]; rfl
      rw [hL] at h2; rw [show 2 * (n + 1) = 2 + 2 * n by omega]; exact ms_add h1 h2

private theorem step_E_111 (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{4}}> (lb1 (lb1 (lb1 R)))) 3 = some ((lb0 (lb0 (lb1 L))) {{4}}> R) := by
  have h1 := (raw_step_4_1 L (lb1 (lb1 R))).2.1
  have h2 := (raw_step_5_1 (lb1 L) (lb1 R)).2.1
  have h3 := (raw_step_1_1 (lb0 (lb1 L)) R).2.1
  rw [← cfg_right_eq_raw] at h1 h2 h3
  exact ms_add (ms_add h1 h2) h3

private theorem ms_E_ones3 (n : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{4}}> ((([1] : List (Fin 2)) ^ (3 * n)) +> R)) (3 * n) =
      some (((([0, 0, 1] : List (Fin 2)) ^ n) +> L) {{4}}> R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
      have hp : ([1] : List (Fin 2)) ^ (3 * (n + 1)) = [1, 1, 1] ++ (([1] : List (Fin 2)) ^ (3 * n)) := by
        rw [show 3 * (n + 1) = 3 + 3 * n by omega, pow_add_l]; rfl
      rw [hp, append_assoc_lb]
      have h1 := step_E_111 L ((([1] : List (Fin 2)) ^ (3 * n)) +> R)
      have h2 := ih (lb0 (lb0 (lb1 L)))
      have hL : (([0, 0, 1] : List (Fin 2)) ^ n) +> (lb0 (lb0 (lb1 L))) = (([0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> L := by
        rw [pow_succ_right_l ([0, 0, 1] : List (Fin 2)) n, append_assoc_lb]; rfl
      rw [hL] at h2; rw [show 3 * (n + 1) = 3 + 3 * n by omega]; exact ms_add h1 h2

private theorem step_E_1_0_A_dir (L R : ListBlank (Fin 2)) :
    MSDir (L {{4}}> (lb1 (lb0 R))) ((lb1 L) <{{0}} (lb0 R)) 2 Dir.left := by
  have h1 := (raw_step_4_1 L (lb0 R)).2.1
  have h2 := raw_step_5_0 (lb1 L) R
  rw [← cfg_right_eq_raw] at h1 h2
  exact msDir_prepend h1 h2

private theorem step_E_1_0_0_D_dir (L R : ListBlank (Fin 2)) :
    MSDir ((lb0 L) {{4}}> (lb1 (lb0 R))) (L <{{3}} (lb0 (lb1 (lb0 R)))) 4 Dir.left := by
  have h1 := (step_E_1_0_A_dir (lb0 L) R).2.1
  have h2 := (raw_step_0_1 (lb0 L) (lb0 R)).2.1
  have h3 := raw_step_2_0 L (lb1 (lb0 R))
  rw [← cfg_left_eq_raw] at h2 h3
  exact msDir_prepend (ms_add h1 h2) h3

private theorem step_E_1_0_halt (L R : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep tm509 ((lb1 L) {{4}}> (lb1 (lb0 R))) 3 = some cfg_h ∧
      (step tm509 cfg_h).isNone = true := by
  have h1 := (step_E_1_0_A_dir (lb1 L) R).2.1
  have h2 := (raw_step_0_1 (lb1 L) (lb0 R)).2.1
  rw [← cfg_left_eq_raw] at h2
  refine ⟨(lb1 L) <{{2}} (lb1 (lb0 R)), ms_add h1 h2, ?_⟩
  rw [cfg_left_eq_raw]; exact raw_halt_2_1 L (lb1 (lb0 R))

private theorem step_E_11_B_other (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{4}}> (lb1 (lb1 R))) 2 = some ((lb0 (lb1 L)) {{1}}> R) := by
  have h1 := (raw_step_4_1 L (lb1 R)).2.1
  have h2 := (raw_step_5_1 (lb1 L) R).2.1
  rw [← cfg_right_eq_raw] at h1 h2
  exact ms_add h1 h2

private theorem step_E_11_0_R1 (L R : ListBlank (Fin 2)) :
    multiStep tm509 (L {{4}}> (lb1 (lb1 (lb0 R)))) 4 = some ((lb1 (lb1 L)) {{1}}> (lb1 R)) := by
  have h1 := step_E_11_B_other L (lb0 R)
  have h2 := (raw_step_1_0 (lb0 (lb1 L)) R).2.1
  have h3 := (raw_step_0_0 (lb1 L) (lb1 R)).2.1
  rw [← cfg_right_eq_raw] at h2
  rw [← cfg_left_eq_raw] at h3
  exact ms_add (ms_add h1 h2) h3

private theorem step_E_00_halt (L R : ListBlank (Fin 2)) :
    False → ∃ cfg_h, multiStep tm509 (L {{4}}> (lb0 (lb0 R))) 1 = some cfg_h ∧ (step tm509 cfg_h).isNone = true :=
  fun h => h.elim

private theorem step_D_01_R1_dir (L R : ListBlank (Fin 2)) :
    MSDir ((lb0 (lb1 L)) <{{3}} R) ((lb0 L) {{4}}> (lb1 R)) 2 Dir.right := by
  have h1 := (raw_step_3_0 (lb1 L) R).2.1
  have h2 := raw_step_1_1 L (lb1 R)
  rw [← cfg_left_eq_raw] at h1 h2
  exact msDir_prepend h1 h2

private theorem step_D_01_R0 (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 (lb1 L)) <{{3}} (lb0 R)) 6 = some (L <{{3}} (lb0 (lb1 (lb0 R)))) :=
  ms_add (step_D_01_R1_dir L (lb0 R)).2.1 (step_E_1_0_0_D_dir L R).2.1

theorem ms_D_L01 (n : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep tm509 (((([0, 1] : List (Fin 2)) ^ n) +> L) <{{3}} (lb0 R)) (6 * n) =
      some (L <{{3}} ((([0, 1] : List (Fin 2)) ^ n) +> (lb0 R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ_l, append_assoc_lb]
      have h1 := step_D_01_R0 ((([0, 1] : List (Fin 2)) ^ n) +> L) R
      have h2 := ih (lb1 (lb0 R))
      have hR : (([0, 1] : List (Fin 2)) ^ n) +> (lb0 (lb1 (lb0 R))) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> (lb0 R) := by
        rw [pow_succ_right_l ([0, 1] : List (Fin 2)) n, append_assoc_lb]; rfl
      rw [hR] at h2; rw [show 6 * (n + 1) = 6 + 6 * n by omega]; exact ms_add h1 h2

private theorem ms_D_ones (n : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep tm509 (((([1] : List (Fin 2)) ^ n) +> L) <{{3}} R) n =
      some (L <{{3}} ((([1] : List (Fin 2)) ^ n) +> R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ_l, append_assoc_lb]
      have h1 := (raw_step_3_1 ((([1] : List (Fin 2)) ^ n) +> L) R).2.1
      rw [← cfg_left_eq_raw] at h1
      have h2 := ih (lb1 R)
      have hR : (([1] : List (Fin 2)) ^ n) +> (lb1 R) = (([1] : List (Fin 2)) ^ (n + 1)) +> R := by
        rw [pow_succ_right_l ([1] : List (Fin 2)) n, append_assoc_lb]; rfl
      rw [hR] at h2; rw [show n + 1 = 1 + n by omega]; exact ms_add h1 h2

private theorem step_D_001_C (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 (lb0 (lb1 L))) <{{3}} R) 3 = some (L <{{2}} (lb1 (lb1 (lb1 R)))) := by
  have h1 := (raw_step_3_0 (lb0 (lb1 L)) R).2.1
  have h2 := (raw_step_1_0 (lb1 L) (lb1 R)).2.1
  have h3 := (raw_step_0_1 L (lb1 (lb1 R))).2.1
  rw [← cfg_left_eq_raw] at h1 h2 h3
  exact ms_add (ms_add h1 h2) h3

private theorem step_C_001_D (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 (lb0 (lb1 L))) <{{2}} R) 7 = some (L <{{3}} (lb0 (lb1 (lb0 R)))) := by
  have h1 := (raw_step_2_0 (lb0 (lb1 L)) R).2.1
  rw [← cfg_left_eq_raw] at h1
  exact ms_add h1 (step_D_01_R0 L R)

private theorem ms_D_001_pairs (q : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep tm509 (((([0, 0, 1] : List (Fin 2)) ^ (2 * q)) +> L) <{{3}} R) (10 * q) =
      some (L <{{3}} ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => rfl
  | succ q ih =>
      have hp : ([0, 0, 1] : List (Fin 2)) ^ (2 * (q + 1)) = [0, 0, 1, 0, 0, 1] ++ (([0, 0, 1] : List (Fin 2)) ^ (2 * q)) := by
        rw [show 2 * (q + 1) = 2 + 2 * q by omega, pow_add_l]; rfl
      rw [hp, append_assoc_lb]
      have h1 := ms_add (step_D_001_C (lb0 (lb0 (lb1 ((([0, 0, 1] : List (Fin 2)) ^ (2 * q)) +> L)))) R)
        (step_C_001_D ((([0, 0, 1] : List (Fin 2)) ^ (2 * q)) +> L) (lb1 (lb1 (lb1 R))))
      have h2 := ih (([0, 1, 0, 1, 1, 1] : List (Fin 2)) +> R)
      have hR : (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ q) +> (([0, 1, 0, 1, 1, 1] : List (Fin 2)) +> R) =
          (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (q + 1)) +> R := by
        rw [pow_succ_right_l ([0, 1, 0, 1, 1, 1] : List (Fin 2)) q, append_assoc_lb]
      rw [hR] at h2; rw [show 10 * (q + 1) = 10 + 10 * q by omega]; exact ms_add h1 h2

private theorem step_D_00 (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 (lb0 L)) <{{3}} R) 2 = some (L <{{0}} (lb1 (lb1 R))) := by
  have h1 := (raw_step_3_0 (lb0 L) R).2.1
  have h2 := (raw_step_1_0 L (lb1 R)).2.1
  rw [← cfg_left_eq_raw] at h1 h2
  exact ms_add h1 h2

private theorem step_D_000_dir (L R : ListBlank (Fin 2)) :
    MSDir ((lb0 (lb0 (lb0 L))) <{{3}} R) ((lb1 L) {{1}}> (lb1 (lb1 R))) 3 Dir.right := by
  have h1 := step_D_00 (lb0 L) R
  have h2 := raw_step_0_0 L (lb1 (lb1 R))
  rw [← cfg_left_eq_raw] at h2
  exact msDir_prepend h1 h2

private theorem step_C_0 (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 L) <{{2}} R) 1 = some (L <{{3}} (lb0 R)) := by
  rw [cfg_left_eq_raw]; exact (raw_step_2_0 L R).2.1

private theorem step_C_000 (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 (lb0 (lb0 L))) <{{2}} R) 3 = some (L <{{0}} (lb1 (lb1 (lb0 R)))) :=
  ms_add (step_C_0 (lb0 (lb0 L)) R) (step_D_00 L (lb0 R))

private theorem step_C_0000_dir (L R : ListBlank (Fin 2)) :
    MSDir ((lb0 (lb0 (lb0 (lb0 L)))) <{{2}} R) ((lb1 L) {{1}}> (lb1 (lb1 (lb0 R)))) 4 Dir.right := by
  have h1 := step_C_000 (lb0 L) R
  have h2 := raw_step_0_0 L (lb1 (lb1 (lb0 R)))
  rw [← cfg_left_eq_raw] at h2
  exact msDir_prepend h1 h2

private theorem step_C_01 (L R : ListBlank (Fin 2)) :
    multiStep tm509 ((lb0 (lb1 L)) <{{2}} R) 2 = some (L <{{3}} (lb1 (lb0 R))) := by
  have h1 := (raw_step_2_0 (lb1 L) R).2.1
  have h2 := (raw_step_3_1 L (lb0 R)).2.1
  rw [← cfg_left_eq_raw] at h1 h2
  exact ms_add h1 h2

private theorem step_C_0101_dir (L R : ListBlank (Fin 2)) :
    MSDir ((lb0 (lb1 (lb0 (lb1 L)))) <{{2}} R) ((lb0 L) {{4}}> (lb1 (lb1 (lb0 R)))) 4 Dir.right :=
  msDir_prepend (step_C_01 (lb0 (lb1 L)) R) (step_D_01_R1_dir L (lb1 (lb0 R)))

-- HalfUpdate helpers for `R` (`IsPrependOrGrowHead`) and `L`:
private def IsPrependOrGrowHead {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (X Y : List (Tok × ℕ)) : Prop :=
  (∃ v, Y = v ++ X) ∨
  (∃ v t d k rest, X = (t, d) :: rest ∧ Y = v ++ (t, d + k) :: rest ∧ 1 ≤ spec.stride t)

private theorem push_or_grow_refl {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (X : List (Tok × ℕ)) :
    IsPrependOrGrowHead spec X X := Or.inl ⟨[], rfl⟩

private theorem push_or_grow_cons {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (f : Tok × ℕ) {X Y : List (Tok × ℕ)} (h : IsPrependOrGrowHead spec X Y) :
    IsPrependOrGrowHead spec X (f :: Y) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, t, d, k, rest, hX, rfl, hs⟩
  · exact Or.inl ⟨f :: v, rfl⟩
  · exact Or.inr ⟨f :: v, t, d, k, rest, hX, rfl, hs⟩

private theorem bitlen_append {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons] | cons _ _ ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih]; omega

private theorem push_or_grow_bitlen {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {X Y : List (Tok × ℕ)} (h : IsPrependOrGrowHead spec X Y) :
    guardedStackBitLen spec X ≤ guardedStackBitLen spec Y := by
  rcases h with ⟨v, rfl⟩ | ⟨v, t, d, k, rest, rfl, rfl, _⟩
  · rw [bitlen_append]; omega
  · rw [bitlen_append]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen]
    have hm : spec.stride t * d + spec.offset t ≤ spec.stride t * (d + k) + spec.offset t := by
      have := Nat.mul_le_mul_left (spec.stride t) (Nat.le_add_right d k); omega
    have := Nat.mul_le_mul_left (spec.word t).length hm; omega

private theorem halfUpdate_of_prepend_or_grow {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {X Y : List (Tok × ℕ)} (h : IsPrependOrGrowHead spec X Y) :
    ∃ wr, HalfUpdate spec X Y 0 wr false ∧
      wr = guardedStackBitLen spec Y - guardedStackBitLen spec X ∧
      guardedStackBitLen spec X ≤ guardedStackBitLen spec Y := by
  have hle := push_or_grow_bitlen spec h
  rcases h with ⟨v, rfl⟩ | ⟨v, t, d, k, rest, rfl, rfl, hs⟩
  · refine ⟨guardedStackBitLen spec v, Or.inl ⟨[], v, X, rfl, rfl, rfl, rfl, rfl⟩, ?_, hle⟩
    rw [bitlen_append]; omega
  · refine ⟨guardedStackBitLen spec v + k * spec.stride t * (spec.word t).length,
      Or.inr ⟨[], v, t, d, d + k, rest, rfl, rfl, hs, ?_, ?_, by simp [show ¬(d + k < d) by omega]⟩, ?_, hle⟩
    · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, show d - (d + k) = 0 by omega]
    · rw [show d + k - d = k by omega]
    · rw [bitlen_append]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen]
      have hm1 : (spec.word t).length * (spec.stride t * (d + k) + spec.offset t) =
          (spec.word t).length * (spec.stride t * d) + (spec.word t).length * (spec.stride t * k) +
            (spec.word t).length * spec.offset t := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hm2 : (spec.word t).length * (spec.stride t * d + spec.offset t) =
          (spec.word t).length * (spec.stride t * d) + (spec.word t).length * spec.offset t := by rw [Nat.mul_add]
      have hcomm : k * spec.stride t * (spec.word t).length = (spec.word t).length * (spec.stride t * k) := by
        rw [Nat.mul_comm (k * spec.stride t), Nat.mul_comm k (spec.stride t)]
      rw [hm1, hm2, ← hcomm]; omega

theorem half_pop_one {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    HalfUpdate spec (f :: rest) rest (guardedFrameBitLen spec f) 0 false :=
  Or.inl ⟨[f], [], rest, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], rfl, rfl⟩

private theorem half_cons_left_s {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {X Y : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (f : Tok × ℕ) (h : HalfUpdate spec X Y rd wr p) :
    HalfUpdate spec (f :: X) Y (rd + guardedFrameBitLen spec f) wr p := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hs, hrd, hwr, hp⟩
  · exact Or.inl ⟨f :: u, v, rest, by simp [h1], h2, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hrd]; omega, hwr, hp⟩
  · exact Or.inr ⟨f :: u, v, t, d, d', rest, by simp [h1], h2, hs, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hrd]; omega, hwr, hp⟩

private theorem half_cons_right_s {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {X Y : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (f : Tok × ℕ) (h : HalfUpdate spec X Y rd wr p) :
    HalfUpdate spec X (f :: Y) rd (wr + guardedFrameBitLen spec f) p := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hs, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, f :: v, rest, h1, by simp [h2], hrd, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hwr]; omega, hp⟩
  · exact Or.inr ⟨u, f :: v, t, d, d', rest, h1, by simp [h2], hs, hrd, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hwr]; omega, hp⟩

private theorem half_refl_s {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (X : List (Tok × ℕ)) :
    HalfUpdate spec X X 0 0 false := Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private theorem half_append_left_s {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {X Y : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (u : List (Tok × ℕ)) (h : HalfUpdate spec X Y rd wr p) :
    HalfUpdate spec (u ++ X) Y (rd + guardedStackBitLen spec u) wr p := by
  induction u with
  | nil => simpa [guardedStackBitLen_nil, guardedStackBitLen_cons] using h
  | cons a as ih =>
      simp only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons]
      rw [show rd + (guardedFrameBitLen spec a + guardedStackBitLen spec as) =
          (rd + guardedStackBitLen spec as) + guardedFrameBitLen spec a by omega]
      exact half_cons_left_s spec a ih

private theorem half_append_right_s {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {X Y : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (v : List (Tok × ℕ)) (h : HalfUpdate spec X Y rd wr p) :
    HalfUpdate spec X (v ++ Y) rd (wr + guardedStackBitLen spec v) p := by
  induction v with
  | nil => simpa [guardedStackBitLen_nil, guardedStackBitLen_cons] using h
  | cons a as ih =>
      simp only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons]
      rw [show wr + (guardedFrameBitLen spec a + guardedStackBitLen spec as) =
          (wr + guardedStackBitLen spec as) + guardedFrameBitLen spec a by omega]
      exact half_cons_right_s spec a ih

private theorem pg_pushROnesSucc (k : ℕ) {X Y : List (ITokR × ℕ)} (h : IsPrependOrGrowHead specR X Y) :
    IsPrependOrGrowHead specR X (pushROnesSucc k Y) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, t, d, dk, rest, hX, rfl, hs⟩
  · cases v with
    | nil => cases X with
      | nil => exact Or.inl ⟨[(.R1, k)], rfl⟩
      | cons f rs => rcases f with ⟨tf, df⟩; cases tf with
        | R1 => exact Or.inr ⟨[], .R1, df, k + 1, rs, rfl, by simp [pushROnesSucc, Nat.add_assoc], by decide⟩
        | R0 | R01 => exact Or.inl ⟨[(.R1, k)], rfl⟩
    | cons g vs => cases htg : g.1 with
      | R1 => exact Or.inl ⟨(.R1, g.2 + k + 1) :: vs, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl⟩
      | R0 | R01 => exact Or.inl ⟨(.R1, k) :: g :: vs, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl⟩
  · cases v with
    | nil => cases t with
      | R1 => exact Or.inr ⟨[], .R1, d, dk + k + 1, rest, hX, by simp [pushROnesSucc, Nat.add_assoc], hs⟩
      | R0 => exact Or.inr ⟨[(.R1, k)], .R0, d, dk, rest, hX, rfl, hs⟩
      | R01 => exact Or.inr ⟨[(.R1, k)], .R01, d, dk, rest, hX, rfl, hs⟩
    | cons g vs => cases htg : g.1 with
      | R1 => exact Or.inr ⟨(.R1, g.2 + k + 1) :: vs, t, d, dk, rest, hX, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl, hs⟩
      | R0 | R01 => exact Or.inr ⟨(.R1, k) :: g :: vs, t, d, dk, rest, hX, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl, hs⟩

private theorem pg_pushROne {X Y : List (ITokR × ℕ)} (h : IsPrependOrGrowHead specR X Y) :
    IsPrependOrGrowHead specR X (pushROne Y) := pg_pushROnesSucc 0 h

private theorem pg_pushR01 (k : ℕ) {X Y : List (ITokR × ℕ)} (h : IsPrependOrGrowHead specR X Y) :
    IsPrependOrGrowHead specR X (pushR01 k Y) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, t, d, dk, rest, hX, rfl, hs⟩
  · cases v with
    | nil => cases X with
      | nil => exact Or.inl ⟨[(.R01, k)], rfl⟩
      | cons f rs => rcases f with ⟨tf, df⟩; cases tf with
        | R01 => exact Or.inr ⟨[], .R01, df, k + 1, rs, rfl, by simp [pushR01, Nat.add_assoc], by decide⟩
        | R1 => cases k with
          | zero => exact Or.inr ⟨[(.R0, 0)], .R1, df, 1, rs, rfl, rfl, by decide⟩
          | succ k' => exact Or.inr ⟨[(.R01, k'), (.R0, 0)], .R1, df, 1, rs, rfl, rfl, by decide⟩
        | R0 => exact Or.inl ⟨[(.R01, k)], rfl⟩
    | cons g vs => cases htg : g.1 with
      | R01 => exact Or.inl ⟨(.R01, g.2 + k + 1) :: vs, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl⟩
      | R1 => cases k with
        | zero => exact Or.inl ⟨(.R0, 0) :: (.R1, g.2 + 1) :: vs, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl⟩
        | succ k' => exact Or.inl ⟨(.R01, k') :: (.R0, 0) :: (.R1, g.2 + 1) :: vs, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl⟩
      | R0 => exact Or.inl ⟨(.R01, k) :: g :: vs, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl⟩
  · cases v with
    | nil => cases t with
      | R01 => exact Or.inr ⟨[], .R01, d, dk + k + 1, rest, hX, by simp [pushR01, Nat.add_assoc], hs⟩
      | R1 => cases k with
        | zero => exact Or.inr ⟨[(.R0, 0)], .R1, d, dk + 1, rest, hX, by simp [pushR01, Nat.add_assoc], hs⟩
        | succ k' => exact Or.inr ⟨[(.R01, k'), (.R0, 0)], .R1, d, dk + 1, rest, hX, by simp [pushR01, Nat.add_assoc], hs⟩
      | R0 => exact Or.inr ⟨[(.R01, k)], .R0, d, dk, rest, hX, rfl, hs⟩
    | cons g vs => cases htg : g.1 with
      | R01 => exact Or.inr ⟨(.R01, g.2 + k + 1) :: vs, t, d, dk, rest, hX, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl, hs⟩
      | R1 => cases k with
        | zero => exact Or.inr ⟨(.R0, 0) :: (.R1, g.2 + 1) :: vs, t, d, dk, rest, hX, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl, hs⟩
        | succ k' => exact Or.inr ⟨(.R01, k') :: (.R0, 0) :: (.R1, g.2 + 1) :: vs, t, d, dk, rest, hX, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl, hs⟩
      | R0 => exact Or.inr ⟨(.R01, k) :: g :: vs, t, d, dk, rest, hX, by rcases g with ⟨tg, dg⟩; simp only at htg; subst htg; rfl, hs⟩

private theorem pg_pushR6bm : ∀ (k : ℕ) {X Y : List (ITokR × ℕ)},
    IsPrependOrGrowHead specR X Y → IsPrependOrGrowHead specR X (pushR6bm k Y)
  | 0, _, _, h => h
  | k + 1, _, _, h => push_or_grow_cons specR (.R01, 0) (push_or_grow_cons specR (.R0, 0) (pg_pushROnesSucc 2 (pg_pushR6bm k h)))

private theorem pg_pushRZero_of_R1_ge1 {X : List (ITokR × ℕ)} {d : ℕ} {r : List (ITokR × ℕ)} (hd : 1 ≤ d)
    (h : IsPrependOrGrowHead specR X ((.R1, d) :: r)) :
    IsPrependOrGrowHead specR X (pushRZero ((.R1, d) :: r)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact push_or_grow_cons specR (.R0, 0) h

private theorem pg_pushRZero_pushROne (R : List (ITokR × ℕ)) :
    IsPrependOrGrowHead specR R (pushRZero (pushROne R)) := by
  cases R with
  | nil => exact Or.inl ⟨[(.R01, 0)], rfl⟩
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | R1 => exact Or.inr ⟨[(.R0, 0)], .R1, d, 1, rs, rfl, rfl, by decide⟩
    | R01 => exact Or.inr ⟨[], .R01, d, 1, rs, rfl, rfl, by decide⟩
    | R0 => exact Or.inl ⟨[(.R01, 0)], rfl⟩

private theorem pg_pushRZero_of_R1_head {R₀ Rc : List (ITokR × ℕ)}
    (hpre : Rc = pushROne R₀ ∨ ∃ d2 rm, Rc = (.R1, d2) :: rm ∧ 1 ≤ d2 ∧ IsPrependOrGrowHead specR R₀ Rc) :
    IsPrependOrGrowHead specR R₀ (pushRZero Rc) := by
  rcases hpre with rfl | ⟨d2, rm, rfl, hd2, hpg⟩
  · exact pg_pushRZero_pushROne R₀
  · exact pg_pushRZero_of_R1_ge1 hd2 hpg

theorem bitlen_pushROnesSucc (k : ℕ) (R : List (ITokR × ℕ)) :
    guardedStackBitLen specR (pushROnesSucc k R) = guardedStackBitLen specR R + (k + 1) := by
  cases R with
  | nil => simp [pushROnesSucc, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
  | cons f _ => rcases f with ⟨t, d⟩; cases t <;> simp [pushROnesSucc, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] <;> omega

private theorem bitlen_pushR01 (k : ℕ) (R : List (ITokR × ℕ)) :
    guardedStackBitLen specR (pushR01 k R) = guardedStackBitLen specR R + 2 * (k + 1) := by
  cases R with
  | nil => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
  | cons f _ => rcases f with ⟨t, d⟩; cases t with
    | R01 => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
    | R1 => cases k <;> simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] <;> omega
    | R0 => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private theorem bitlen_pushRZero_of_R1 (d : ℕ) (r : List (ITokR × ℕ)) :
    guardedStackBitLen specR (pushRZero ((.R1, d) :: r)) = guardedStackBitLen specR ((.R1, d) :: r) + 1 := by
  cases d with
  | zero =>
      cases r with
      | nil => simp [pushRZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [pushRZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] <;> omega
  | succ d' => simp [pushRZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private theorem bitlen_pushR6bm (k : ℕ) (R : List (ITokR × ℕ)) :
    guardedStackBitLen specR (pushR6bm k R) = guardedStackBitLen specR R + 6 * k := by
  induction k with | zero => simp [pushR6bm] | succ k ih => rw [pushR6bm, pushR6b1, guardedStackBitLen_cons, guardedStackBitLen_cons, bitlen_pushROnesSucc, ih]; simp [guardedFrameBitLen, specR]; omega

private theorem hu_pushLOne (L : List (ITokL × ℕ)) :
    HalfUpdate specL L (pushLOne L) 0 1 false := by
  cases L with
  | nil => exact Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
  | cons f rs => rcases f with ⟨t, d⟩; cases t with
    | L1 => exact Or.inr ⟨[], [], .L1, d, d + 1, rs, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d + 1 < d) by omega]⟩
    | L0 => exact Or.inl ⟨[], [(.L1, 0)], (.L0, d) :: rs, rfl, rfl, rfl, rfl, rfl⟩
    | L01 => exact Or.inl ⟨[], [(.L1, 0)], (.L01, d) :: rs, rfl, rfl, rfl, rfl, rfl⟩
    | L001 => exact Or.inl ⟨[], [(.L1, 0)], (.L001, d) :: rs, rfl, rfl, rfl, rfl, rfl⟩

private theorem bitlen_pushLOne (L : List (ITokL × ℕ)) :
    guardedStackBitLen specL (pushLOne L) = guardedStackBitLen specL L + 1 := by
  cases L with | nil => rfl | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] <;> omega

private theorem hu_pushLZero (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushLZero L) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 4 ∧
      (L = [] → rd = 0 ∧ wr = 0 ∧ p = false) ∧
      (L ≠ [] → guardedStackBitLen specL (pushLZero L) = guardedStackBitLen specL L + 1) := by
  cases L with
  | nil => exact ⟨0, 0, false, half_refl_s specL [], by decide, by decide, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      have hw1 := winL_tail hw; have ht1 := tailL_tail_all (t1, d1) r1 ht
      cases t1 with
      | L0 => exact ⟨0, 1, false, Or.inr ⟨[], [], .L0, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
      | L001 => exact ⟨0, 1, false, half_cons_right_s specL (.L0, 0) (half_refl_s specL _), by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
      | L1 => cases d1 with
        | zero => cases r1 with
          | nil => exact ⟨1, 2, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; rfl⟩
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
            | L01 => exact ⟨1, 2, false, Or.inr ⟨[(.L1, 0)], [], .L01, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
            | L001 => exact ⟨1, 2, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0)], (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
            | L0 => cases d2 with
              | succ d2' => exact ⟨1, 2, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0)], (.L0, d2' + 1) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              | zero => cases r2 with
                | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
                | cons f3 r3 => rcases f3 with ⟨t3, d3⟩; cases t3 with
                  | L1 =>
                      obtain ⟨d3', r3', heq, hd3⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw1 ht1
                      · injection heq with hf hr2; injection hf with _ hd; subst hd; subst hr2
                        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
                        refine ⟨3, 4, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L01, 1)], .L1, k + 1, k, r3, rfl, by simp [pushLZero], by decide, ?_, ?_, rfl⟩, by decide, by decide, by simp, ?_⟩
                        · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                        · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                        · intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                      all_goals cases heq
                  | L0 =>
                      exact ⟨1, 2, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0)], (.L0, 0) :: (.L0, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  | L01 =>
                      exact ⟨1, 2, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0)], (.L0, 0) :: (.L01, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  | L001 =>
                      exact ⟨1, 2, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0)], (.L0, 0) :: (.L001, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
        | succ d1' => exact ⟨0, 1, false, half_cons_right_s specL (.L0, 0) (half_refl_s specL _), by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
      | L01 => cases d1 with
        | zero => cases r1 with
          | nil => exact ⟨2, 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; rfl⟩
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L001 => exact ⟨2, 3, false, Or.inr ⟨[(.L01, 0)], [], .L001, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
            | L0 => exact ⟨2, 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, 0)], (.L0, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
            | L1 => exact ⟨2, 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, 0)], (.L1, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
            | L01 => exact ⟨2, 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, 0)], (.L01, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
        | succ d1' => cases d1' with
          | zero => cases r1 with
            | nil => exact ⟨2, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 1, 0, [], rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, by simp, by intro _; rfl⟩
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
              | L1 => exact ⟨0, 1, false, half_cons_right_s specL (.L0, 0) (half_refl_s specL _), by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              | L0 => exact ⟨2, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 1, 0, (.L0, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              | L01 => exact ⟨2, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 1, 0, (.L01, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              | L001 => exact ⟨2, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 1, 0, (.L001, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
          | succ d1'' => exact ⟨2, 3, true, Or.inr ⟨[], [(.L001, 0)], .L01, d1'' + 2, d1'' + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, by simp, by intro _; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩

private theorem pushLZero_after_L0_eq {L : List (ITokL × ℕ)}
    (hpre : (∃ d2 r2, L = (.L1, d2) :: r2 ∧ 1 ≤ d2) ∨ (∃ d3 r3, L = (.L01, 1) :: (.L1, d3) :: r3) ∨ (∃ d2 r2, L = (.L001, d2) :: r2)) :
    pushLZero L = (.L0, 0) :: L ∧ pushLZero (pushLZero L) = (.L0, 1) :: L := by
  rcases hpre with ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem hu_pushLZero_pushLOne (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushLOne (pushLZero L)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 5 ∧
      (L = [] → guardedStackBitLen specL (pushLOne (pushLZero L)) = 1 ∧ p = false) ∧
      (L ≠ [] → guardedStackBitLen specL (pushLOne (pushLZero L)) = guardedStackBitLen specL L + 2) := by
  obtain ⟨rd, wr, p, hu, hrd, hwr, hnil, hne⟩ := hu_pushLZero L hw ht
  have h1 : pushLOne (pushLZero L) = (.L1, 0) :: pushLZero L := by
    cases L with
    | nil => rfl
    | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
      | L0 | L001 => rfl
      | L1 => cases d1 with
        | zero => cases r1 with | nil => rfl | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
          | L01 | L001 | L1 => rfl
          | L0 => cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons f3 _ => rcases f3 with ⟨t3, _⟩; cases t3 <;> rfl
        | succ _ => rfl
      | L01 => cases d1 with
        | zero => cases r1 with | nil => rfl | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> rfl
        | succ d1' => cases d1' with
          | zero => cases r1 with | nil => rfl | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> rfl
          | succ _ => rfl
  rw [h1]
  refine ⟨rd, wr + 1, p, half_cons_right_s specL (.L1, 0) hu, hrd, by omega, ?_, ?_⟩
  · intro h; subst h; simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, (hnil rfl).2.2]
  · intro h; rw [guardedStackBitLen_cons, hne h]; simp [guardedFrameBitLen, specL]; omega

private theorem hu_pushL01 (k : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushL01 k L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 2 * (k + 1) + 2 ∧
      guardedStackBitLen specL (pushL01 k L) = guardedStackBitLen specL L + 2 * (k + 1) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushL01 k L)) := by
  cases L with
  | nil => refine ⟨0, 2 * (k + 1), false, Or.inl ⟨[], [(.L01, k)], [], rfl, rfl, rfl, ?_, rfl⟩, by decide, by omega, ?_, by simp⟩ <;> (simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
  | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L01 => exact ⟨0, 2 * (k + 1), false, Or.inr ⟨[], [], .L01, d1, d1 + k + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, show d1 - (d1 + k + 1) = 0 by omega], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [show ¬(d1 + k + 1 < d1) by omega]⟩, by decide, by omega, by simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
    | L1 => cases k with
      | zero => exact ⟨0, 2, false, Or.inr ⟨[], [(.L0, 0)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, by simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
      | succ k' => exact ⟨0, 2 * (k' + 1 + 1), false, Or.inl ⟨[], [(.L01, k' + 1)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
    | L0 => cases d1 with
      | succ d1' => exact ⟨0, 2 * (k + 1), false, Or.inl ⟨[], [(.L01, k)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
      | zero => cases r1 with
        | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
          | L1 =>
              obtain ⟨_, _, heq, hd2⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw ht
              · injection heq with hf hr2; injection hf with _ hd; subst hd; subst hr2
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                refine ⟨2, 2 * (k + 1) + 2, decide (m < m + 1 ∧ 2 ≤ m + 1),
                  Or.inr ⟨[(.L0, 0)], [(.L01, k + 1)], .L1, m + 1, m, r2, rfl, by simp [pushL01], by decide, ?_, ?_, rfl⟩, by decide, by omega, ?_, ?_⟩
                · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                · simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                · intro _; simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              all_goals cases heq
          | L0 | L01 | L001 => exact ⟨0, 2 * (k + 1), false, Or.inl ⟨[], [(.L01, k)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
    | L001 => exact ⟨0, 2 * (k + 1), false, Or.inl ⟨[], [(.L01, k)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩

private theorem hu_pushLZero_pushL01 (d : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushLZero (pushL01 d L)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 2 * (d + 1) + 3 ∧
      guardedStackBitLen specL (pushLZero (pushL01 d L)) = guardedStackBitLen specL L + 2 * (d + 1) + 1 := by
  have ⟨hw0, ht0⟩ := validL_pushL01 d hw ht
  have ⟨_, _, _, _, _, _, hbl1, _⟩ := hu_pushL01 d L hw ht
  have ⟨_, _, _, _, _, _, _, hbl2⟩ := hu_pushLZero (pushL01 d L) hw0 ht0
  have hne : pushL01 d L ≠ [] := by
    cases L with | nil => simp [pushL01] | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
      | L01 => simp [pushL01] | L1 => cases d <;> simp [pushL01]
      | L0 => cases d1 with | succ _ => simp [pushL01] | zero => cases r1 with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> simp [pushL01]
      | L001 => simp [pushL01]
  have hbl_tot : guardedStackBitLen specL (pushLZero (pushL01 d L)) = guardedStackBitLen specL L + 2 * (d + 1) + 1 := by
    rw [hbl2 hne, hbl1]
  cases L with
  | nil =>
      cases d with
      | zero => exact ⟨0, 3, false, Or.inl ⟨[], [(.L001, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_tot⟩
      | succ d' => cases d' with
        | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
        | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
  | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L01 => cases d1 with
      | zero => cases d with
        | zero =>
            cases r1 with
            | nil => exact ⟨0, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 0, 0, [], rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, hbl_tot⟩
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
              | L1 => exact ⟨0, 3, false, half_cons_right_s specL (.L0, 0) (Or.inr ⟨[], [], .L01, 0, 1, (.L1, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by decide⟩), by decide, by decide, hbl_tot⟩
              | L0 => exact ⟨0, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 0, 0, (.L0, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, hbl_tot⟩
              | L01 => exact ⟨0, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 0, 0, (.L01, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, hbl_tot⟩
              | L001 => exact ⟨0, 3, false, Or.inr ⟨[], [(.L001, 0)], .L01, 0, 0, (.L001, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide, hbl_tot⟩
        | succ d' => exact ⟨0, 2 * (d' + 1 + 1) + 1, false, Or.inr ⟨[], [(.L001, 0)], .L01, 0, d' + 1, r1, rfl, by simp [pushL01, pushLZero], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d' + 1 < 0) by omega]⟩, by decide, by omega, hbl_tot⟩
      | succ d1' => exact ⟨0, 2 * (d + 1) + 1, false, Or.inr ⟨[], [(.L001, 0)], .L01, d1' + 1, d1' + d + 1, r1, rfl, by simp only [pushL01]; rw [show d1' + 1 + d + 1 = (d1' + d + 1) + 1 by omega]; rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, show (d1' + 1) - (d1' + d + 1) = 0 by omega], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1' + d + 1 < d1' + 1) by omega]⟩, by decide, by omega, hbl_tot⟩
    | L1 => cases d with
      | zero => exact ⟨0, 3, false, Or.inr ⟨[], [(.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl_tot⟩
      | succ d' => cases d' with
        | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L0, 0), (.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
        | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
    | L001 => cases d with
      | zero => exact ⟨0, 3, false, Or.inr ⟨[], [], .L001, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl_tot⟩
      | succ d' => cases d' with
        | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
        | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], (.L001, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
    | L0 => cases d1 with
      | succ d1' => cases d with
        | zero => exact ⟨0, 3, false, Or.inl ⟨[], [(.L001, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_tot⟩
        | succ d' => cases d' with
          | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
          | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
      | zero => cases r1 with
        | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
          | L1 =>
              obtain ⟨_, _, heq, hd2⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw ht
              · injection heq with hf hr2; injection hf with _ hd; subst hd; subst hr2
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                cases d with
                | zero => refine ⟨2, 5, decide (m < m + 1 ∧ 2 ≤ m + 1), Or.inr ⟨[(.L0, 0)], [(.L0, 0), (.L01, 1)], .L1, m + 1, m, r2, rfl, by simp [pushL01, pushLZero], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl_tot⟩
                | succ d' => refine ⟨2, 2 * (d' + 1 + 1) + 3, decide (m < m + 1 ∧ 2 ≤ m + 1), Or.inr ⟨[(.L0, 0)], [(.L001, 0), (.L01, d' + 1)], .L1, m + 1, m, r2, rfl, by simp [pushL01, pushLZero], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
              all_goals cases heq
          | L0 => cases d with
            | zero => exact ⟨0, 3, false, Or.inl ⟨[], [(.L001, 0)], (.L0, 0) :: (.L0, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_tot⟩
            | succ d' => cases d' with
              | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L0, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
              | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], (.L0, 0) :: (.L0, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
          | L01 => cases d with
            | zero => exact ⟨0, 3, false, Or.inl ⟨[], [(.L001, 0)], (.L0, 0) :: (.L01, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_tot⟩
            | succ d' => cases d' with
              | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L01, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
              | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], (.L0, 0) :: (.L01, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩
          | L001 => cases d with
            | zero => exact ⟨0, 3, false, Or.inl ⟨[], [(.L001, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_tot⟩
            | succ d' => cases d' with
              | zero => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_tot⟩
              | succ d'' => exact ⟨0, 2 * (d'' + 2 + 1) + 1, false, Or.inl ⟨[], [(.L001, 0), (.L01, d'' + 1)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_tot⟩

private theorem hu_pushL001 (k : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushL001 k L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 * (k + 1) + 2 ∧
      guardedStackBitLen specL (pushL001 k L) = guardedStackBitLen specL L + 3 * (k + 1) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushL001 k L)) := by
  cases L with
  | nil => refine ⟨0, 3 * (k + 1), false, Or.inl ⟨[], [(.L001, k)], [], rfl, rfl, rfl, ?_, rfl⟩, by decide, by omega, ?_, by simp⟩ <;> (simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
  | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L001 => exact ⟨0, 3 * (k + 1), false, Or.inr ⟨[], [], .L001, d1, d1 + k + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, show d1 - (d1 + k + 1) = 0 by omega], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [show ¬(d1 + k + 1 < d1) by omega]⟩, by decide, by omega, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
    | L1 => cases k with
      | zero => exact ⟨0, 3, false, Or.inr ⟨[], [(.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
      | succ k' => exact ⟨0, 3 * (k' + 1 + 1), false, Or.inr ⟨[], [(.L001, k'), (.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
    | L01 => exact ⟨0, 3 * (k + 1), false, Or.inl ⟨[], [(.L001, k)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
    | L0 => cases d1 with
      | succ d1' => exact ⟨0, 3 * (k + 1), false, Or.inl ⟨[], [(.L001, k)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩
      | zero => cases r1 with
        | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
          | L1 =>
              obtain ⟨_, _, heq, hd2⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw ht
              · injection heq with hf hr2; injection hf with _ hd; subst hd; subst hr2
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                cases k with
                | zero => exact ⟨2, 5, decide (m < m + 1 ∧ 2 ≤ m + 1),
                    Or.inr ⟨[(.L0, 0)], [(.L0, 0), (.L01, 1)], .L1, m + 1, m, r2, rfl, by simp [pushL001], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, fun _ => by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                | succ k' => exact ⟨2, 3 * (k' + 1 + 1) + 2, decide (m < m + 1 ∧ 2 ≤ m + 1),
                    Or.inr ⟨[(.L0, 0)], [(.L001, k'), (.L0, 0), (.L01, 1)], .L1, m + 1, m, r2, rfl, by simp [pushL001], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, fun _ => by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              all_goals cases heq
          | L0 | L01 | L001 => exact ⟨0, 3 * (k + 1), false, Or.inl ⟨[], [(.L001, k)], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, by simp [pushL001, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp⟩

private theorem hu_pushL001m (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushL001m m L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 * m + 2 ∧
      guardedStackBitLen specL (pushL001m m L) = guardedStackBitLen specL L + 3 * m ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushL001m m L)) := by
  cases m with
  | zero => exact ⟨0, 0, false, half_refl_s specL L, by decide, by decide, rfl, by simp⟩
  | succ m' => simpa [pushL001m] using hu_pushL001 m' L hw ht

private theorem bitlen_popLBit {L : List (ITokL × ℕ)} (hne : L ≠ [])
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    guardedStackBitLen specL (popLBit L) + 1 = guardedStackBitLen specL L := by
  cases L with | nil => exact absurd rfl hne | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L0 => cases d1 <;> simp [popLBit, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] <;> omega
    | L1 => cases d1 <;> simp [popLBit, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] <;> omega
    | L01 => cases d1 with
      | zero => rw [popLBit, bitlen_pushLOne]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | succ d1' => have ⟨_, _, _, _, _, _, hbl, _⟩ := hu_pushL01 d1' r1 (winL_tail hw) (tailL_tail_all (.L01, d1' + 1) r1 ht)
                    rw [popLBit, bitlen_pushLOne, hbl]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
    | L001 => cases d1 with
      | zero => have ⟨_, _, _, _, _, _, hbl, _⟩ := hu_pushL01 0 r1 (winL_tail hw) (tailL_tail_all (.L001, 0) r1 ht)
                rw [popLBit, hbl]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | succ d1' => have hwt : checkWordStackWindows guardSpec.winOkL ((.L001, d1') :: r1) = true := by
                      cases r1 with | nil => rfl | cons g gs => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hw ⊢; refine ⟨?_, hw.2⟩; cases tg <;> simp [guardSpec] at hw ⊢; exact hw.1
                    have htt : checkWordStackTail guardSpec.tailOkL ((.L001, d1') :: r1) = true := by
                      cases r1 with | nil => rfl | cons _ _ => exact ht
                    have ⟨_, _, _, _, _, _, hbl, _⟩ := hu_pushL01 0 ((.L001, d1') :: r1) hwt htt
                    rw [popLBit, hbl]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private theorem hu_popLBit_pushL001_succ (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (popLBit (pushL001 m L)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 * m + 4 ∧
      guardedStackBitLen specL (popLBit (pushL001 m L)) = guardedStackBitLen specL L + 3 * m + 2 ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (popLBit (pushL001 m L))) := by
  have ⟨hw0, ht0⟩ := validL_pushL001 m hw ht
  have ⟨_, _, _, _, _, _, hbl1, _⟩ := hu_pushL001 m L hw ht
  have hne : pushL001 m L ≠ [] := by
    cases L with | nil => simp [pushL001] | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
      | L001 => simp [pushL001] | L1 => cases m <;> simp [pushL001] | L01 => simp [pushL001]
      | L0 => cases d1 with | succ _ => simp [pushL001] | zero => cases r1 with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 with
        | L1 => cases m <;> simp [pushL001] | L0 | L01 | L001 => simp [pushL001]
  have hbl : guardedStackBitLen specL (popLBit (pushL001 m L)) = guardedStackBitLen specL L + 3 * m + 2 := by
    have := bitlen_popLBit hne hw0 ht0; omega
  cases L with
  | nil => cases m with
    | zero => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl, by simp⟩
    | succ m' => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl, by simp⟩
  | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L001 => exact ⟨0, 3 * m + 2, false, Or.inr ⟨[], [(.L01, 0)], .L001, d1, d1 + m, r1, rfl, by cases m <;> simp [pushL001, popLBit, pushL01, Nat.add_assoc], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + m < d1) by omega]⟩, by decide, by omega, hbl, by simp⟩
    | L1 => cases m with
      | zero => exact ⟨0, 2, false, Or.inr ⟨[], [(.L0, 0)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl, by simp⟩
      | succ m' => cases m' with
        | zero => exact ⟨0, 5, false, Or.inr ⟨[], [(.L01, 0), (.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl, by simp⟩
        | succ m'' => exact ⟨0, 3 * (m'' + 2) + 2, false, Or.inr ⟨[], [(.L01, 0), (.L001, m''), (.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, hbl, by simp⟩
    | L01 => cases m with
      | zero => exact ⟨0, 2, false, Or.inr ⟨[], [], .L01, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl, by simp⟩
      | succ m' => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], (.L01, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl, by simp⟩
    | L0 => cases d1 with
      | succ d1' => cases m with
        | zero => exact ⟨0, 2, false, half_cons_right_s specL (.L01, 0) (half_refl_s specL _), by decide, by decide, hbl, by simp⟩
        | succ m' => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl, by simp⟩
      | zero => cases r1 with
        | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
          | L1 =>
              obtain ⟨_, _, heq, hd2⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw ht
              · injection heq with hf hr2; injection hf with _ hd; subst hd; subst hr2
                obtain ⟨m2, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                cases m with
                | zero => refine ⟨2, 4, decide (m2 < m2 + 1 ∧ 2 ≤ m2 + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 1)], .L1, m2 + 1, m2, r2, rfl, by simp [pushL001, popLBit], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl, ?_⟩; intro _; omega
                | succ m' => cases m' with
                  | zero => exact ⟨2, 7, decide (m2 < m2 + 1 ∧ 2 ≤ m2 + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 0), (.L0, 0), (.L01, 1)], .L1, m2 + 1, m2, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl, fun _ => by rw [hbl]; omega⟩
                  | succ m'' => exact ⟨2, 3 * (m'' + 2) + 4, decide (m2 < m2 + 1 ∧ 2 ≤ m2 + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1)], .L1, m2 + 1, m2, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl⟩, by decide, by omega, hbl, fun _ => by rw [hbl]; omega⟩
              all_goals cases heq
          | L0 | L01 | L001 => cases m with
            | zero => exact ⟨0, 2, false, half_cons_right_s specL (.L01, 0) (half_refl_s specL _), by decide, by decide, hbl, by simp⟩
            | succ m' => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], _, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl, by simp⟩

private theorem hu_pushL010m_1_and_zero (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    (∃ rd wr p, HalfUpdate specL L (pushL010m 1 L) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 7 ∧
      (L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushL010m 1 L)) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushL010m 1 L))) ∧
    (∃ rd wr p, HalfUpdate specL L (pushLZero (pushL010m 1 L)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 8 ∧
      (L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushLZero (pushL010m 1 L))) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushL010m 1 L)))) := by
  have ⟨hw0, ht0⟩ := validL_pushLZero hw ht
  have ⟨hw1, ht1⟩ := validL_pushLOne hw0 ht0
  have ⟨hw2, ht2⟩ := validL_pushLZero hw1 ht1
  have hle_nz : L ≠ [] → guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushL010m 1 L) ∧
      guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushLZero (pushL010m 1 L)) := by
    intro hne
    obtain ⟨_, _, _, _, _, _, _, h1fn⟩ := hu_pushLZero L hw ht; have h1 := h1fn hne
    have hne1 : pushLZero L ≠ [] := by
      cases L with | nil => exact absurd rfl hne | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
        | L0 | L001 => simp [pushLZero]
        | L1 => cases d1 with
          | succ _ => simp [pushLZero]
          | zero => cases r1 with | nil => simp [pushLZero] | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L01 | L001 | L1 => simp [pushLZero]
            | L0 => cases d2 with | succ _ => simp [pushLZero] | zero => cases r2 with | nil => simp [pushLZero] | cons f3 _ => rcases f3 with ⟨t3, _⟩; cases t3 <;> simp [pushLZero]
        | L01 => cases d1 with
          | zero => cases r1 with | nil => simp [pushLZero] | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> simp [pushLZero]
          | succ d1' => cases d1' with
            | zero => cases r1 with | nil => simp [pushLZero] | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> simp [pushLZero]
            | succ _ => simp [pushLZero]
    have h2 : pushLOne (pushLZero L) ≠ [] := by cases h : pushLZero L with | nil => exact absurd h hne1 | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushLOne]
    obtain ⟨_, _, _, _, _, _, _, h3fn⟩ := hu_pushLZero (pushLOne (pushLZero L)) hw1 ht1; have h3 := h3fn h2
    have hne2 : pushL010m 1 L ≠ [] := by rw [pushL010m]; cases h : pushLZero (pushLOne (pushLZero L)) with
      | nil => have hsz : guardedStackBitLen specL (pushLZero (pushLOne (pushLZero L))) = 0 := by rw [h]; rfl
               rw [h3, bitlen_pushLOne, h1] at hsz; omega
      | cons _ _ => simp
    obtain ⟨_, _, _, _, _, _, _, h4fn⟩ := hu_pushLZero (pushL010m 1 L) hw2 ht2; have h4 := h4fn hne2
    change guardedStackBitLen specL (pushLZero (pushLOne (pushLZero L))) = _ at h3
    rw [bitlen_pushLOne, h1] at h3
    simp only [pushL010m] at h4 ⊢; omega
  cases L with
  | nil => exact ⟨⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inl rfl, by simp⟩,
                  ⟨0, 3, false, Or.inl ⟨[], [(.L001, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inl rfl, by simp⟩⟩
  | cons f1 r1 =>
      have ⟨hle1, hle2⟩ := hle_nz (by simp)
      rcases f1 with ⟨t1, d1⟩; have hw' := winL_tail hw; have ht' := tailL_tail_all (t1, d1) r1 ht; cases t1 with
      | L0 => exact ⟨⟨0, 3, false, Or.inr ⟨[], [(.L01, 0)], .L0, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                     ⟨0, 4, false, Or.inr ⟨[], [(.L001, 0)], .L0, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
      | L001 => exact ⟨⟨0, 3, false, half_cons_right_s specL (.L01, 0) (half_cons_right_s specL (.L0, 0) (half_refl_s specL _)), by decide, by decide, Or.inr hle1, by simp⟩,
                       ⟨0, 4, false, half_cons_right_s specL (.L001, 0) (half_cons_right_s specL (.L0, 0) (half_refl_s specL _)), by decide, by decide, Or.inr hle2, by simp⟩⟩
      | L1 => cases d1 with
        | succ d1' => exact ⟨⟨1, 4, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), Or.inr ⟨[], [(.L01, 1)], .L1, d1' + 1, d1', r1, rfl, by simp [pushL010m, pushLZero, pushLOne], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                             ⟨1, 5, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), Or.inr ⟨[], [(.L0, 0), (.L01, 1)], .L1, d1' + 1, d1', r1, rfl, by simp [pushL010m, pushLZero, pushLOne], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩
        | zero => cases r1 with
          | nil => exact ⟨⟨1, 4, false, Or.inl ⟨[(.L1, 0)], [(.L01, 1)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                          ⟨1, 5, false, Or.inl ⟨[(.L1, 0)], [(.L001, 0), (.L01, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
            | L01 => exact ⟨⟨1, 4, false, Or.inr ⟨[(.L1, 0)], [], .L01, d2, d2 + 2, r2, rfl, by simp [pushL010m, pushLZero, pushLOne, Nat.add_assoc], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 2 < d2) by omega]⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                            ⟨1, 5, false, Or.inr ⟨[(.L1, 0)], [(.L001, 0)], .L01, d2, d2 + 1, r2, rfl, by simp [pushL010m, pushLZero, pushLOne], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
            | L001 => exact ⟨⟨1, 4, false, Or.inl ⟨[(.L1, 0)], [(.L01, 1)], (.L001, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨1, 5, false, Or.inl ⟨[(.L1, 0)], [(.L001, 0), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
            | L0 => cases d2 with
              | succ d2' => exact ⟨⟨1, 4, false, Or.inl ⟨[(.L1, 0)], [(.L01, 1)], (.L0, d2' + 1) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                                   ⟨1, 5, false, Or.inl ⟨[(.L1, 0)], [(.L001, 0), (.L01, 0)], (.L0, d2' + 1) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
              | zero => cases r2 with
                | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
                | cons f3 r3 => rcases f3 with ⟨t3, d3⟩; cases t3 with
                  | L1 =>
                      obtain ⟨d3', r3', heq, hd3⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw' ht'
                      · injection heq with hf hr3; injection hf with _ hd; subst hd; subst hr3
                        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
                        refine ⟨⟨3, 6, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L01, 2)], .L1, k + 1, k, r3, rfl, by simp [pushL010m, pushLZero, pushLOne], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                                ⟨3, 7, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L001, 0), (.L01, 1)], .L1, k + 1, k, r3, rfl, by simp [pushL010m, pushLZero, pushLOne], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩
                      all_goals cases heq
                  | L0 =>
                      exact ⟨⟨1, 4, false, Or.inl ⟨[(.L1, 0)], [(.L01, 1)], (.L0, 0) :: (.L0, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨1, 5, false, Or.inl ⟨[(.L1, 0)], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L0, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
                  | L01 =>
                      exact ⟨⟨1, 4, false, Or.inl ⟨[(.L1, 0)], [(.L01, 1)], (.L0, 0) :: (.L01, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨1, 5, false, Or.inl ⟨[(.L1, 0)], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L01, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
                  | L001 =>
                      exact ⟨⟨1, 4, false, Or.inl ⟨[(.L1, 0)], [(.L01, 1)], (.L0, 0) :: (.L001, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨1, 5, false, Or.inl ⟨[(.L1, 0)], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L001, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
      | L01 => cases d1 with
        | zero => cases r1 with
          | nil => exact ⟨⟨2, 5, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                          ⟨2, 6, false, Or.inl ⟨[(.L01, 0)], [(.L001, 1)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L001 => exact ⟨⟨2, 5, false, Or.inr ⟨[(.L01, 0)], [(.L01, 0)], .L001, d2, d2 + 1, r2, rfl, by simp [pushL010m, pushLZero, pushLOne], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨2, 6, false, Or.inr ⟨[(.L01, 0)], [], .L001, d2, d2 + 2, r2, rfl, by simp [pushL010m, pushLZero, pushLOne, Nat.add_assoc], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 2 < d2) by omega]⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
            | L0 => exact ⟨⟨2, 5, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, 0)], (.L0, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                           ⟨2, 6, false, Or.inl ⟨[(.L01, 0)], [(.L001, 1)], (.L0, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
            | L1 => exact ⟨⟨2, 5, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, 0)], (.L1, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                           ⟨2, 6, false, Or.inl ⟨[(.L01, 0)], [(.L001, 1)], (.L1, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
            | L01 => exact ⟨⟨2, 5, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, 0)], (.L01, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                            ⟨2, 6, false, Or.inl ⟨[(.L01, 0)], [(.L001, 1)], (.L01, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
        | succ d1' => cases d1' with
          | zero => cases r1 with
            | nil => exact ⟨⟨4, 7, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, 0), (.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                            ⟨4, 8, false, Or.inl ⟨[(.L01, 1)], [(.L001, 1), (.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
              | L1 => exact ⟨⟨0, 3, false, half_cons_right_s specL (.L01, 0) (half_cons_right_s specL (.L0, 0) (half_refl_s specL _)), by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨0, 4, false, half_cons_right_s specL (.L001, 0) (half_cons_right_s specL (.L0, 0) (half_refl_s specL _)), by decide, by decide, Or.inr hle2, by simp⟩⟩
              | L0 => exact ⟨⟨4, 7, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, 0), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                             ⟨4, 8, false, Or.inl ⟨[(.L01, 1)], [(.L001, 1), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
              | L01 => exact ⟨⟨4, 7, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, 0), (.L01, 0)], (.L01, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                              ⟨4, 8, false, Or.inl ⟨[(.L01, 1)], [(.L001, 1), (.L01, 0)], (.L01, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
              | L001 => exact ⟨⟨4, 7, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, 0), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle1, by simp⟩,
                               ⟨4, 8, false, Or.inl ⟨[(.L01, 1)], [(.L001, 1), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, Or.inr hle2, by simp⟩⟩
          | succ d1'' => refine ⟨⟨2, 5, true, Or.inr ⟨[], [(.L01, 0), (.L001, 0)], .L01, d1'' + 2, d1'' + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                                 ⟨2, 6, true, Or.inr ⟨[], [(.L001, 1)], .L01, d1'' + 2, d1'' + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩

private theorem hu_pushL010m_succ2_and_zero (m' : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    (∃ rd wr p, HalfUpdate specL L (pushL010m (m' + 2) L) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 3 * (m' + 2) + 4 ∧
      (L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushL010m (m' + 2) L)) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushL010m (m' + 2) L))) ∧
    (∃ rd wr p, HalfUpdate specL L (pushLZero (pushL010m (m' + 2) L)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 3 * (m' + 2) + 5 ∧
      (L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushLZero (pushL010m (m' + 2) L))) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushL010m (m' + 2) L)))) := by
  have ⟨hw0, ht0⟩ := validL_pushLZero hw ht
  have ⟨hw1, ht1⟩ := validL_pushL001 m' hw0 ht0
  have ⟨_, _, _, _, _, _, hblZ, _⟩ := hu_pushL001 m' (pushLZero L) hw0 ht0
  have hY_ne_L1 : ∀ x xs, pushLZero L = x :: xs → x.1 ≠ .L1 := by
    cases L with | nil => simp [pushLZero] | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
      | L0 | L001 => simp [pushLZero]
      | L1 => cases d1 with
        | succ _ => simp [pushLZero]
        | zero => cases r1 with | nil => simp [pushLZero] | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
          | L01 | L001 | L1 => simp [pushLZero]
          | L0 => cases d2 with | succ _ => simp [pushLZero] | zero => cases r2 with | nil => simp [pushLZero] | cons f3 _ => rcases f3 with ⟨t3, _⟩; cases t3 <;> simp [pushLZero]
      | L01 => cases d1 with
        | zero => cases r1 with | nil => simp [pushLZero] | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> simp [pushLZero]
        | succ d1' => cases d1' with
          | zero => cases r1 with | nil => simp [pushLZero] | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 <;> simp [pushLZero]
          | succ _ => simp [pushLZero]
  have hpush01 : pushL010m (m' + 2) L = (.L01, 0) :: pushL001 m' (pushLZero L) := by
    rw [pushL010m]
    cases hY : pushLZero L with
    | nil => simp [pushL001, pushL01]
    | cons x xs =>
        have hx : x.1 ≠ .L1 := hY_ne_L1 x xs hY
        rcases x with ⟨tx, dx⟩; cases tx with
        | L1 => exact absurd rfl hx
        | L001 | L01 => simp [pushL001, pushL01]
        | L0 => cases dx with
          | succ _ => simp [pushL001, pushL01]
          | zero => cases xs with | nil => simp [pushL001, pushL01] | cons y _ => rcases y with ⟨ty, _⟩; cases ty with
            | L1 => cases m' <;> simp [pushL001, pushL01]
            | L0 | L01 | L001 => simp [pushL001, pushL01]
  have ⟨hw2, ht2⟩ := validL_pushL01 0 hw1 ht1
  have hle_nz : L ≠ [] → guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushL010m (m' + 2) L) ∧
      guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushLZero (pushL010m (m' + 2) L)) := by
    intro hne
    obtain ⟨_, _, _, _, _, _, _, h1fn⟩ := hu_pushLZero L hw ht; have h1 := h1fn hne
    have hA : guardedStackBitLen specL (pushL010m (m' + 2) L) = guardedStackBitLen specL L + 3 * (m' + 1) + 3 := by
      rw [hpush01, guardedStackBitLen_cons, hblZ, h1]; simp [guardedFrameBitLen, specL]; omega
    obtain ⟨_, _, _, _, _, _, _, h2fn⟩ := hu_pushLZero (pushL010m (m' + 2) L) hw2 ht2; have h2 := h2fn (by rw [hpush01]; simp)
    change guardedStackBitLen specL (pushLZero (pushL010m (m' + 2) L)) = _ at h2
    omega
  cases L with
  | nil => exact ⟨⟨0, 3 * (m' + 2) - 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inl rfl, by simp⟩,
                  ⟨0, 3 * (m' + 2), false, Or.inl ⟨[], [(.L001, m' + 1)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inl rfl, by simp⟩⟩
  | cons f1 r1 =>
      have ⟨hle1, hle2⟩ := hle_nz (by simp)
      rcases f1 with ⟨t1, d1⟩; have hw' := winL_tail hw; have ht' := tailL_tail_all (t1, d1) r1 ht; cases t1 with
      | L0 => exact ⟨⟨0, 3 * (m' + 2), false, Or.inr ⟨[], [(.L01, 0), (.L001, m')], .L0, d1, d1 + 1, r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                     ⟨0, 3 * (m' + 2) + 1, false, Or.inr ⟨[], [(.L001, m' + 1)], .L0, d1, d1 + 1, r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
      | L001 => exact ⟨⟨0, 3 * (m' + 2), false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L0, 0)], (.L001, d1) :: r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                       ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L001, m' + 1), (.L0, 0)], (.L001, d1) :: r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
      | L1 => cases d1 with
        | succ d1' => cases m' with
          | zero => exact ⟨⟨1, 3 * 2 + 1, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), Or.inr ⟨[], [(.L01, 0), (.L0, 0), (.L01, 1)], .L1, d1' + 1, d1', r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                           ⟨1, 3 * 2 + 2, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), Or.inr ⟨[], [(.L001, 0), (.L0, 0), (.L01, 1)], .L1, d1' + 1, d1', r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩
          | succ m'' => exact ⟨⟨1, 3 * (m'' + 3) + 1, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), Or.inr ⟨[], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1)], .L1, d1' + 1, d1', r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                               ⟨1, 3 * (m'' + 3) + 2, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), Or.inr ⟨[], [(.L001, m'' + 1), (.L0, 0), (.L01, 1)], .L1, d1' + 1, d1', r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩
        | zero => cases r1 with
          | nil => exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0), (.L001, m'), (.L01, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                          ⟨1, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L1, 0)], [(.L001, m' + 1), (.L01, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L1 => rw [win_cons_iff] at hw; simp [guardSpec] at hw
            | L01 => exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inr ⟨[(.L1, 0)], [(.L01, 0), (.L001, m')], .L01, d2, d2 + 1, r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                            ⟨1, 3 * (m' + 2) + 2, false, Or.inr ⟨[(.L1, 0)], [(.L001, m' + 1)], .L01, d2, d2 + 1, r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
            | L001 => exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨1, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L1, 0)], [(.L001, m' + 1), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
            | L0 => cases d2 with
              | succ d2' => exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, d2' + 1) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                                   ⟨1, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L1, 0)], [(.L001, m' + 1), (.L01, 0)], (.L0, d2' + 1) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
              | zero => cases r2 with
                | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht
                | cons f3 r3 => rcases f3 with ⟨t3, d3⟩; cases t3 with
                  | L1 =>
                      obtain ⟨d3', r3', heq, hd3⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw' ht'
                      · injection heq with hf hr3; injection hf with _ hd; subst hd; subst hr3
                        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
                        refine ⟨⟨3, 3 * (m' + 2) + 3, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L01, 0), (.L001, m'), (.L01, 1)], .L1, k + 1, k, r3, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                                ⟨3, 3 * (m' + 2) + 4, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L001, m' + 1), (.L01, 1)], .L1, k + 1, k, r3, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩
                      all_goals cases heq
                  | L0 =>
                      exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, 0) :: (.L0, d3) :: r3, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨1, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L1, 0)], [(.L001, m' + 1), (.L01, 0)], (.L0, 0) :: (.L0, d3) :: r3, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
                  | L01 =>
                      exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, 0) :: (.L01, d3) :: r3, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨1, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L1, 0)], [(.L001, m' + 1), (.L01, 0)], (.L0, 0) :: (.L01, d3) :: r3, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
                  | L001 =>
                      exact ⟨⟨1, 3 * (m' + 2) + 1, false, Or.inl ⟨[(.L1, 0)], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, 0) :: (.L001, d3) :: r3, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨1, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L1, 0)], [(.L001, m' + 1), (.L01, 0)], (.L0, 0) :: (.L001, d3) :: r3, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
      | L01 => cases d1 with
        | zero => cases r1 with
          | nil => exact ⟨⟨2, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, m' + 1)], [], rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                          ⟨2, 3 * (m' + 2) + 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, m' + 2)], [], rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
            | L001 => exact ⟨⟨2, 3 * (m' + 2) + 2, false, Or.inr ⟨[(.L01, 0)], [(.L01, 0)], .L001, d2, d2 + m' + 2, r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; omega, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, show d2 - (d2 + m' + 2) = 0 by omega], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d2 + m' + 2 < d2) by omega]⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨2, 3 * (m' + 2) + 3, false, Or.inr ⟨[(.L01, 0)], [], .L001, d2, d2 + m' + 3, r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; omega, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, show d2 - (d2 + m' + 3) = 0 by omega], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [show ¬(d2 + m' + 3 < d2) by omega]⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
            | L0 => exact ⟨⟨2, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, m' + 1)], (.L0, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                           ⟨2, 3 * (m' + 2) + 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, m' + 2)], (.L0, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
            | L1 => exact ⟨⟨2, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, m' + 1)], (.L1, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                           ⟨2, 3 * (m' + 2) + 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, m' + 2)], (.L1, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
            | L01 => exact ⟨⟨2, 3 * (m' + 2) + 2, false, Or.inl ⟨[(.L01, 0)], [(.L01, 0), (.L001, m' + 1)], (.L01, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                            ⟨2, 3 * (m' + 2) + 3, false, Or.inl ⟨[(.L01, 0)], [(.L001, m' + 2)], (.L01, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
        | succ d1' => cases d1' with
          | zero => cases r1 with
            | nil => exact ⟨⟨4, 3 * (m' + 2) + 4, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, m' + 1), (.L01, 0)], [], rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                            ⟨4, 3 * (m' + 2) + 5, false, Or.inl ⟨[(.L01, 1)], [(.L001, m' + 2), (.L01, 0)], [], rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
              | L1 => exact ⟨⟨0, 3 * (m' + 2), false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L0, 0)], (.L01, 0 + 1) :: (.L1, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L001, m' + 1), (.L0, 0)], (.L01, 0 + 1) :: (.L1, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
              | L0 => exact ⟨⟨4, 3 * (m' + 2) + 4, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, m' + 1), (.L01, 0)], (.L0, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                             ⟨4, 3 * (m' + 2) + 5, false, Or.inl ⟨[(.L01, 1)], [(.L001, m' + 2), (.L01, 0)], (.L0, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
              | L01 => exact ⟨⟨4, 3 * (m' + 2) + 4, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, m' + 1), (.L01, 0)], (.L01, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                              ⟨4, 3 * (m' + 2) + 5, false, Or.inl ⟨[(.L01, 1)], [(.L001, m' + 2), (.L01, 0)], (.L01, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
              | L001 => exact ⟨⟨4, 3 * (m' + 2) + 4, false, Or.inl ⟨[(.L01, 1)], [(.L01, 0), (.L001, m' + 1), (.L01, 0)], (.L001, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle1, by simp⟩,
                               ⟨4, 3 * (m' + 2) + 5, false, Or.inl ⟨[(.L01, 1)], [(.L001, m' + 2), (.L01, 0)], (.L001, d2) :: r2, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01]; try omega, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, Or.inr hle2, by simp⟩⟩
          | succ d1'' => exact ⟨⟨2, 3 * (m' + 2) + 2, true, Or.inr ⟨[], [(.L01, 0), (.L001, m' + 1)], .L01, d1'' + 2, d1'' + 1, r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by omega, Or.inr hle1, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩,
                                ⟨2, 3 * (m' + 2) + 3, true, Or.inr ⟨[], [(.L001, m' + 2)], .L01, d1'' + 2, d1'' + 1, r1, rfl, by simp [pushL010m, pushLZero, pushL001, pushL01], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by omega, Or.inr hle2, fun _ => by simp [pushL010m, pushLZero, pushL001, pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩

private theorem hu_pushL010m (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushL010m m L) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 3 * m + 4 ∧
      (L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushL010m m L)) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushL010m m L)) := by
  match m with
  | 0 => exact ⟨0, 0, false, half_refl_s specL L, by decide, by decide, Or.inr (le_refl _), by simp⟩
  | 1 => obtain ⟨rd, wr, p, hu, hrd, hwr, hle, hp⟩ := (hu_pushL010m_1_and_zero L hw ht).1; exact ⟨rd, wr, p, hu, hrd, by omega, hle, hp⟩
  | m' + 2 => exact (hu_pushL010m_succ2_and_zero m' L hw ht).1

private theorem hu_pushLZero_pushL010m (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushLZero (pushL010m m L)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 3 * m + 5 ∧
      (L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushLZero (pushL010m m L))) ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushL010m m L))) := by
  match m with
  | 0 => obtain ⟨rd, wr, p, hu, hrd, hwr, hnil, hne⟩ := hu_pushLZero L hw ht
         refine ⟨rd, wr, p, hu, by omega, by omega, ?_, ?_⟩
         · cases L with | nil => exact Or.inl rfl | cons _ _ => exact Or.inr (by simp only [pushL010m]; have := hne (by simp); omega)
         · intro hp; cases L with | nil => simp [(hnil rfl).2.2] at hp | cons _ _ => simp only [pushL010m]; have := hne (by simp); omega
  | 1 => obtain ⟨rd, wr, p, hu, hrd, hwr, hle, hp⟩ := (hu_pushL010m_1_and_zero L hw ht).2; exact ⟨rd, wr, p, hu, hrd, by omega, hle, hp⟩
  | m' + 2 => exact (hu_pushL010m_succ2_and_zero m' L hw ht).2

private theorem transBR1_sound (L : List (ITokL × ℕ)) (rd : ℕ) (rrest : List (ITokR × ℕ))
    (hwL : checkWordStackWindows guardSpec.winOkL L = true) (htL : checkWordStackTail guardSpec.tailOkL L = true)
    (hwR : checkWordStackWindows guardSpec.winOkR ((.R1, rd) :: rrest) = true)
    (htR : checkWordStackTail guardSpec.tailOkR ((.R1, rd) :: rrest) = true) :
    let s' := transBR1 L rd rrest
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        0 0 0 0 L s'.L ((.R1, rd) :: rrest) s'.R n ∧
      (modeIsRight s'.mode = false → GSFinalStepDir tm509 (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) n Dir.left) ∧
      ((encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) [tm509]⊢^{n} evalStackCfg s') := by
  intro s'
  have h1 := validR_pushR01 0 (winR_tail hwR) (tailR_tail_all (.R1, rd) rrest htR)
  set q := (rd + 1) / 3
  have ⟨hw0, ht0⟩ := validL_pushL010m q hwL htL
  have hnot1 : isR1Head rrest = false := isR1Head_of_validR_not_R1_after hwR (Or.inl rfl)
  have hrhead : (encGuardedHalf specR rrest).head = 0 := encR_head_zero_of_not_isR1Head hnot1
  have hr_eq := eq_zero_cons_tail hrhead
  have hr_split : (rd + 1) % 3 = 0 ∨ (rd + 1) % 3 = 1 ∨ (rd + 1) % 3 = 2 := by omega
  rcases hr_split with hm0 | hm1 | hm2
  · have hd : rd + 1 = 3 * q := by omega
    have hs' : s' = ⟨.mBR, pushL010m q L, rrest⟩ := by simp [s', transBR1, q, hm0]
    have hq1 : 1 ≤ q := by omega
    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hleL, hpL⟩ := hu_pushL010m q L hwL htL
    rw [hs']; refine ⟨valid_mk hw0 (winR_tail hwR) ht0 (tailR_tail_all (.R1, rd) rrest htR), 3 * q, ?_, (fun h => by cases h), ?_⟩
    · unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
      exact ⟨by omega, rdL, wrL, rd + 1, 0, pL, false, huL, by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, rd) rrest,
        by omega, by omega, by simp, fun _ => ⟨Or.inr (by rcases hleL with rfl | h; exact Nat.zero_le _; exact h), rfl⟩, fun h => Or.inl (hpL h), by simp⟩
    · simp only [evalStackCfg, encR_R1, hd, encL_pushL010m q hwL htL]; exact ms_B_ones3 q _ _
  · have hd : rd + 1 = 3 * q + 1 := by omega
    have hs' : s' = ⟨.mER, pushLZero (pushL010m q L), rrest⟩ := by simp [s', transBR1, q, hm1]
    have ⟨hw1, ht1⟩ := validL_pushLZero hw0 ht0
    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hleL, hpL⟩ := hu_pushLZero_pushL010m q L hwL htL
    rw [hs']; refine ⟨valid_mk hw1 (winR_tail hwR) ht1 (tailR_tail_all (.R1, rd) rrest htR), 3 * q + 1, ?_, (fun h => by cases h), ?_⟩
    · unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
      exact ⟨by omega, rdL, wrL, rd + 1, 0, pL, false, huL, by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, rd) rrest,
        by omega, by omega, by simp, fun _ => ⟨Or.inr (by rcases hleL with rfl | h; exact Nat.zero_le _; exact h), rfl⟩, fun h => Or.inl (hpL h), by simp⟩
    · simp only [evalStackCfg, encR_R1, hd, pow_add_l, pow_one_l, append_assoc_lb, ListBlank.append, encL_pushLZero hw0 ht0, encL_pushL010m q hwL htL]
      exact ms_add (ms_B_ones3 q _ _) (step_B_1_done_dir _ _).2.1
  · have hd : rd + 1 = 3 * q + 2 := by omega
    have hs' : s' = ⟨.mDL, pushL010m q L, pushR01 0 rrest⟩ := by simp [s', transBR1, q, hm2]
    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hleL, hpL⟩ := hu_pushL010m q L hwL htL
    obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 0 (push_or_grow_refl specR rrest))
    rw [bitlen_pushR01] at hwrR
    have huR' := half_cons_left_s specR (.R1, rd) huR
    have hrun : MSDir (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest))
        (encGuardedHalf specL (pushL010m q L) <{{3}} encGuardedHalf specR (pushR01 0 rrest)) (3 * q + 5) Dir.left := by
      have hpow : ([1] : List (Fin 2)) ^ (rd + 1) = ([1] : List (Fin 2)) ^ (3 * q) ++ [1, 1] := by rw [hd, pow_add_l]; rfl
      rw [encR_R1, hpow, append_assoc_lb, hr_eq, ListBlank.append, ListBlank.append]
      have hmid := msDir_prepend (ms_B_ones3 q (encGuardedHalf specL L) (lb1 (lb1 (lb0 (encGuardedHalf specR rrest).tail))))
        (step_B_11_0_dir (([0, 1, 0] : List (Fin 2)) ^ q +> encGuardedHalf specL L) (encGuardedHalf specR rrest).tail)
      have hr2 : lb0 (lb1 (lb0 (encGuardedHalf specR rrest).tail)) = encGuardedHalf specR (pushR01 0 rrest) := by
        rw [encR_pushR01 0 rrest, pow_one_l]; simp only [ListBlank.append]; exact congrArg (fun x => lb0 (lb1 x)) hr_eq.symm
      rwa [hr2, ← encL_pushL010m q hwL htL] at hmid
    rw [hs']; refine ⟨valid_mk hw0 h1.1 ht0 h1.2, 3 * q + 5, ?_, fun _ => hrun.2.2, hrun.2.1⟩
    unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
    have huR'' : HalfUpdate specR ((.R1, rd) :: rrest) (pushR01 0 rrest) (rd + 1) 2 false := by
      simpa [guardedFrameBitLen, specR, hwrR] using huR'
    exact ⟨by omega, rdL, wrL, rd + 1, 2, pL, false, huL, huR'',
      by omega, by omega, by simp, by simp, fun h => Or.inl (hpL h), by simp⟩
private theorem finishC_sound : ∀ (L : List (ITokL × ℕ)) (Rc R₀ : List (ITokR × ℕ)),
    checkWordStackWindows guardSpec.winOkL L = true →
    checkWordStackTail guardSpec.tailOkL L = true →
    (∀ d r, L ≠ (.L1, d) :: r) →
    checkWordStackWindows guardSpec.winOkR Rc = true →
    checkWordStackTail guardSpec.tailOkR Rc = true →
    (Rc = pushROne R₀ ∨ ∃ d2 rm, Rc = (.R1, d2) :: rm ∧ 1 ≤ d2 ∧ IsPrependOrGrowHead specR R₀ Rc) →
    let s' := finishC L Rc
    evalOneSidedValid guardSpec s' = true ∧ ∃ n rdL wrL peelL,
      1 ≤ n ∧
      HalfUpdate specL L s'.L rdL wrL peelL ∧
      IsPrependOrGrowHead specR R₀ s'.R ∧
      rdL ≤ n + 5 ∧ wrL ≤ 5 ∧
      guardedStackBitLen specR s'.R ≤ guardedStackBitLen specR Rc + n + 4 ∧
      (peelL = true → modeIsRight s'.mode = true ∧
        guardedStackBitLen specL L + guardedStackBitLen specR Rc ≤
          guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R) ∧
      (modeIsRight s'.mode = false → (encGuardedHalf specL L <{{2}} encGuardedHalf specR Rc) [tm509]⊢^{n} evalStackCfg s') ∧
      (modeIsRight s'.mode = true → MSDir (encGuardedHalf specL L <{{2}} encGuardedHalf specR Rc) (evalStackCfg s') n Dir.right)
  | [], Rc, R₀, _, _, _, hwR, htR, hRc => by
      have hR1 : Rc = [] ∨ ∃ d r, Rc = (.R1, d) :: r := by
        rcases hRc with rfl | ⟨d2, rm, rfl, _, _⟩
        · cases R₀ with | nil => exact Or.inr ⟨0, [], rfl⟩ | cons f _ => rcases f with ⟨t, d⟩; cases t <;> [exact Or.inr ⟨0, _, rfl⟩; exact Or.inr ⟨d + 1, _, rfl⟩; exact Or.inr ⟨0, _, rfl⟩]
        · exact Or.inr ⟨d2, rm, rfl⟩
      have ⟨hwz, htz⟩ := validR_pushRZero_of_R1_or_nil hR1 hwR htR
      have hpg0 := pg_pushRZero_of_R1_head hRc
      rcases hR1 with rfl | ⟨dr, rr, hRc_eq⟩
      · cases hRc with
        | inl heq => cases R₀ with | nil => cases heq | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushROne, pushROnesSucc] at heq
        | inr h => rcases h with ⟨_, _, h, _⟩; cases h
      · have hbl : guardedStackBitLen specR (pushRZero Rc) = guardedStackBitLen specR Rc + 1 := by rw [hRc_eq, bitlen_pushRZero_of_R1]
        refine ⟨valid_mk rfl hwz rfl htz, 1, 0, 0, false, by decide, half_refl_s specL [], hpg0, by decide, by decide, by dsimp only [finishC]; rw [hbl]; omega, by simp, ?_, fun h => by cases h⟩
        intro _; dsimp only [finishC]; simp only [evalStackCfg, encL_nil, encR_pushRZero]; rw [← zero_cons_default_lb]; exact step_C_0 default (encGuardedHalf specR Rc)
  | (.L1, d) :: r, _, _, _, _, hno1, _, _, _ => absurd rfl (hno1 d r)
  | (.L0, d) :: tail, Rc, R₀, hwL, htL, _, hwR, htR, hRc => by
      have hR1 : ∃ dr rr, Rc = (.R1, dr) :: rr := by
        rcases hRc with rfl | ⟨d2, rm, rfl, _, _⟩
        · cases R₀ with | nil => exact ⟨0, [], rfl⟩ | cons f _ => rcases f with ⟨t, _⟩; cases t <;> [exact ⟨0, _, rfl⟩; exact ⟨_ + 1, _, rfl⟩; exact ⟨0, _, rfl⟩]
        · exact ⟨d2, rm, rfl⟩
      rcases hR1 with ⟨dr, rr, hRc_eq⟩
      have hw1 : checkWordStackWindows guardSpec.winOkL tail = true := winL_tail hwL; have ht1 := tailL_tail (by intro hnil; subst hnil; simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htL) htL
      have hpgR0 := pg_pushRZero_of_R1_head hRc
      have hblZ : guardedStackBitLen specR (pushRZero Rc) = guardedStackBitLen specR Rc + 1 := by rw [hRc_eq, bitlen_pushRZero_of_R1]
      have ⟨hwz, htz⟩ := validR_pushRZero_of_R1_or_nil (Or.inr ⟨dr, rr, hRc_eq⟩) hwR htR
      have ⟨hw2r, ht2r⟩ := validR_pushROnesSucc 1 hwz htz
      match d with
      | 0 =>
          dsimp only [finishC]; refine ⟨valid_mk hw1 hwz ht1 htz, 1, 1, 0, false, by decide, half_pop_one specL (.L0, 0) tail, hpgR0, by decide, by decide, by omega, by simp, ?_, fun h => by cases h⟩
          intro _; simp only [evalStackCfg, encL_L0, encR_pushRZero]; exact step_C_0 (encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | 1 =>
          obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
            have ⟨hwZ, htZ⟩ := validL_pushLZero hw1 ht1
            dsimp only [finishC]; refine ⟨valid_mk hwZ hwz htZ htz, 1, 2, 1, false, by decide,
              Or.inl ⟨[(.L0, 1)], [(.L0, 0)], (.L1, k + 1) :: r2, rfl, rfl, rfl, rfl, rfl⟩,
              hpgR0, by decide, by decide, by omega, by simp, ?_, fun h => by cases h⟩
            intro _; simp only [evalStackCfg, show pushLZero ((.L1, k + 1) :: r2) = (.L0, 0) :: (.L1, k + 1) :: r2 from rfl,
              encL_L0, encR_pushRZero, show (1 : ℕ) + 1 = 2 by rfl, pow_succ_l, pow_zero_l, append_assoc_lb, ListBlank.append]
            exact step_C_0 (lb0 (encGuardedHalf specL ((.L1, k + 1) :: r2))) (encGuardedHalf specR Rc)
          · have ⟨hwZ, htZ⟩ := validL_pushLZero hw1 ht1
            dsimp only [finishC]; refine ⟨valid_mk hwZ hwz htZ htz, 1, 2, 1, false, by decide,
              Or.inl ⟨[(.L0, 1)], [(.L0, 0)], (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩,
              hpgR0, by decide, by decide, by omega, by simp, ?_, fun h => by cases h⟩
            intro _; simp only [evalStackCfg, show pushLZero ((.L01, 1) :: (.L1, d3) :: r3) = (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3 from rfl,
              encL_L0, encR_pushRZero, show (1 : ℕ) + 1 = 2 by rfl, pow_succ_l, pow_zero_l, append_assoc_lb, ListBlank.append]
            exact step_C_0 (lb0 (encGuardedHalf specL ((.L01, 1) :: (.L1, d3) :: r3))) (encGuardedHalf specR Rc)
          · have ⟨hwZ, htZ⟩ := validL_pushLZero hw1 ht1
            dsimp only [finishC]; refine ⟨valid_mk hwZ hwz htZ htz, 1, 2, 1, false, by decide,
              Or.inl ⟨[(.L0, 1)], [(.L0, 0)], (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩,
              hpgR0, by decide, by decide, by omega, by simp, ?_, fun h => by cases h⟩
            intro _; simp only [evalStackCfg, show pushLZero ((.L001, d2) :: r2) = (.L0, 0) :: (.L001, d2) :: r2 from rfl,
              encL_L0, encR_pushRZero, show (1 : ℕ) + 1 = 2 by rfl, pow_succ_l, pow_zero_l, append_assoc_lb, ListBlank.append]
            exact step_C_0 (lb0 (encGuardedHalf specL ((.L001, d2) :: r2))) (encGuardedHalf specR Rc)
      | 2 =>
          dsimp only [finishC]; refine ⟨valid_mk hw1 hw2r ht1 ht2r, 3, 3, 0, false, by decide, half_pop_one specL (.L0, 2) tail,
            pg_pushROnesSucc 1 hpgR0, by decide, by decide,
            by rw [bitlen_pushROnesSucc, hblZ]; omega, by simp, ?_, fun h => by cases h⟩
          intro _; simp only [evalStackCfg, encL_L0, encR_pushROnesSucc, encR_pushRZero]
          simpa [show ([0] : List (Fin 2)) ^ (2 + 1) = [0, 0, 0] by rfl,
            show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
            step_C_000 (encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | 3 =>
          have ⟨hwL1, htL1⟩ := validL_pushLOne hw1 ht1
          have huL : HalfUpdate specL ((.L0, 3) :: tail) (pushLOne tail) 4 1 false := by
            obtain ⟨d2, r2, rfl, _⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
            · exact Or.inr ⟨[(.L0, 3)], [], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩
            · exact Or.inl ⟨[(.L0, 3)], [(.L1, 0)], (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, by decide, rfl, rfl⟩
            · exact Or.inl ⟨[(.L0, 3)], [(.L1, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, rfl, rfl⟩
          dsimp only [finishC]; refine ⟨valid_mk hwL1 hw2r htL1 ht2r, 4, 4, 1, false, by decide, huL,
            pg_pushROnesSucc 1 hpgR0, by decide, by decide,
            by rw [bitlen_pushROnesSucc, hblZ]; omega, by simp, (fun h => by cases h), ?_⟩
          intro _; simp only [evalStackCfg, encL_L0, encL_pushLOne, encR_pushROnesSucc, encR_pushRZero]
          simpa [show ([0] : List (Fin 2)) ^ (3 + 1) = [0, 0, 0, 0] by rfl,
            show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
            step_C_0000_dir (encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | 4 =>
          have ⟨hwZ, htZ⟩ := validL_pushLZero hw1 ht1
          have ⟨hwL1, htL1⟩ := validL_pushLOne hwZ htZ
          have hL_eq : pushLOne (pushLZero tail) = [(.L1, 0), (.L0, 0)] ++ tail := by
            obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
            · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2; rfl
            · rfl
            · rfl
          dsimp only [finishC]; refine ⟨valid_mk hwL1 hw2r htL1 ht2r, 4, 5, 2, false, by decide,
            by rw [hL_eq]; exact Or.inl ⟨[(.L0, 4)], [(.L1, 0), (.L0, 0)], tail, rfl, rfl, rfl, rfl, rfl⟩,
            pg_pushROnesSucc 1 hpgR0, by decide, by decide,
            by rw [bitlen_pushROnesSucc, hblZ]; omega, by simp, (fun h => by cases h), ?_⟩
          intro _; simp only [evalStackCfg, encL_L0, encL_pushLOne, encL_pushLZero hw1 ht1, encR_pushROnesSucc, encR_pushRZero]
          simpa [show ([0] : List (Fin 2)) ^ (4 + 1) = [0, 0, 0, 0, 0] by rfl,
            show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
            step_C_0000_dir ((0 : Fin 2) >> encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | 5 =>
          have ⟨hwZ1, htZ1⟩ := validL_pushLZero hw1 ht1
          have ⟨hwZ2, htZ2⟩ := validL_pushLZero hwZ1 htZ1
          have ⟨hwL1, htL1⟩ := validL_pushLOne hwZ2 htZ2
          have hL_eq : pushLOne (pushLZero (pushLZero tail)) = [(.L1, 0), (.L0, 1)] ++ tail := by
            obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
            · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2; rfl
            · rfl
            · rfl
          dsimp only [finishC]; refine ⟨valid_mk hwL1 hw2r htL1 ht2r, 4, 6, 3, false, by decide,
            by rw [hL_eq]; exact Or.inl ⟨[(.L0, 5)], [(.L1, 0), (.L0, 1)], tail, rfl, rfl, rfl, rfl, rfl⟩,
            pg_pushROnesSucc 1 hpgR0, by decide, by decide,
            by rw [bitlen_pushROnesSucc, hblZ]; omega, by simp, (fun h => by cases h), ?_⟩
          intro _; simp only [evalStackCfg, encL_L0, encL_pushLOne, encL_pushLZero hwZ1 htZ1, encL_pushLZero hw1 ht1, encR_pushROnesSucc, encR_pushRZero]
          simpa [show ([0] : List (Fin 2)) ^ (5 + 1) = [0, 0, 0, 0, 0, 0] by rfl,
            show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
            step_C_0000_dir ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | d' + 6 =>
          have hwc : checkWordStackWindows guardSpec.winOkL ((.L0, d' + 2) :: tail) = true := winL_change_L0 (d' + 6) (d' + 2) tail hwL
          have htc : checkWordStackTail guardSpec.tailOkL ((.L0, d' + 2) :: tail) = true := by
            cases tail with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htL | cons _ _ => exact htL
          have ⟨hwL1, htL1⟩ := validL_pushLOne hwc htc
          have huL : HalfUpdate specL ((.L0, d' + 6) :: tail) (pushLOne ((.L0, d' + 2) :: tail)) 4 1 true :=
            Or.inr ⟨[], [(.L1, 0)], .L0, d' + 6, d' + 2, tail, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩
          dsimp only [finishC]; refine ⟨valid_mk hwL1 hw2r htL1 ht2r, 4, 4, 1, true, by decide, huL, pg_pushROnesSucc 1 hpgR0,
            by decide, by decide, by rw [bitlen_pushROnesSucc, hblZ]; omega, ?_, (fun h => by cases h), ?_⟩
          · intro _; refine ⟨rfl, ?_⟩
            rw [bitlen_pushROnesSucc, hblZ]; simp [pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          · intro _; simp only [evalStackCfg, encL_L0, encL_pushLOne, encR_pushROnesSucc, encR_pushRZero]
            rw [show d' + 6 + 1 = 4 + (d' + 2 + 1) by omega, pow_add_l, append_assoc_lb]
            simpa [show ([0] : List (Fin 2)) ^ 4 = [0, 0, 0, 0] by rfl,
              show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
              step_C_0000_dir ((([0] : List (Fin 2)) ^ (d' + 2 + 1)) +> encGuardedHalf specL tail) (encGuardedHalf specR Rc)
  | (.L01, d) :: tail, Rc, R₀, hwL, htL, _, hwR, htR, hRc => by
      have hR1 : ∃ dr rr, Rc = (.R1, dr) :: rr := by
        rcases hRc with rfl | ⟨d2, rm, rfl, _, _⟩
        · cases R₀ with | nil => exact ⟨0, [], rfl⟩ | cons f _ => rcases f with ⟨t, _⟩; cases t <;> [exact ⟨0, _, rfl⟩; exact ⟨_ + 1, _, rfl⟩; exact ⟨0, _, rfl⟩]
        · exact ⟨d2, rm, rfl⟩
      rcases hR1 with ⟨dr, rr, hRc_eq⟩
      have hw1 : checkWordStackWindows guardSpec.winOkL tail = true := winL_tail hwL; have ht1 := tailL_tail_all (.L01, d) tail htL
      have hpgR0 := pg_pushRZero_of_R1_head hRc
      have hblZ : guardedStackBitLen specR (pushRZero Rc) = guardedStackBitLen specR Rc + 1 := by rw [hRc_eq, bitlen_pushRZero_of_R1]
      have ⟨hwz, htz⟩ := validR_pushRZero_of_R1_or_nil (Or.inr ⟨dr, rr, hRc_eq⟩) hwR htR
      have ⟨hw1r, ht1r⟩ := validR_pushROnesSucc 0 hwz htz
      have ⟨hw2r, ht2r⟩ := validR_pushROnesSucc 1 hwz htz
      match d with
      | 0 =>
          dsimp only [finishC]; refine ⟨valid_mk hw1 hw1r ht1 ht1r, 2, 2, 0, false, by decide, half_pop_one specL (.L01, 0) tail,
            pg_pushROne hpgR0, by decide, by decide, by rw [pushROne, bitlen_pushROnesSucc, hblZ]; omega,
            by simp, ?_, fun h => by cases h⟩
          intro _; simp only [evalStackCfg, encL_L01, encR_pushROne, encR_pushRZero]
          exact step_C_01 (encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | 1 =>
          have ⟨hwL0, htL0⟩ := validL_pushLZero hw1 ht1
          obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL, hnil, hne⟩ := hu_pushLZero tail hw1 ht1
          dsimp only [finishC]; refine ⟨valid_mk hwL0 hw2r htL0 ht2r, 4, rdL + 4, wrL, pL, by decide,
            by simpa [guardedFrameBitLen, specL] using half_cons_left_s specL (.L01, 1) hupL, pg_pushROnesSucc 1 hpgR0,
            by omega, by omega, by rw [bitlen_pushROnesSucc, hblZ]; omega, ?_, (fun h => by cases h), ?_⟩
          · intro hp; refine ⟨rfl, ?_⟩
            cases tail with
            | nil => have := (hnil rfl).2.2; rw [this] at hp; cases hp
            | cons _ _ => have hbl := hne (by simp); rw [bitlen_pushROnesSucc, hblZ]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hbl ⊢; omega
          · intro _; simp only [evalStackCfg, encL_L01, encL_pushLZero hw1 ht1, encR_pushROnesSucc, encR_pushRZero]
            simpa [show ([0, 1] : List (Fin 2)) ^ (1 + 1) = [0, 1, 0, 1] by rfl,
              show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
              step_C_0101_dir (encGuardedHalf specL tail) (encGuardedHalf specR Rc)
      | d' + 2 =>
          have ⟨hwL01, htL01⟩ := validL_pushL01 d' hw1 ht1
          have ⟨hwL0, htL0⟩ := validL_pushLZero hwL01 htL01
          have hhu : ∃ rdL wrL pL, HalfUpdate specL ((.L01, d' + 2) :: tail) (pushLZero (pushL01 d' tail)) rdL wrL pL ∧
              rdL ≤ 8 ∧ wrL ≤ 5 ∧
              (pL = true → guardedStackBitLen specL ((.L01, d' + 2) :: tail) + guardedStackBitLen specR Rc ≤
                guardedStackBitLen specL (pushLZero (pushL01 d' tail)) + guardedStackBitLen specR (pushROnesSucc 1 (pushRZero Rc))) := by
            cases tail with
            | nil => cases d' with
              | zero => exact ⟨6, 3, false, Or.inl ⟨[(.L01, 2)], [(.L001, 0)], [], rfl, rfl, by decide, rfl, rfl⟩, by decide, by decide, by simp⟩
              | succ d'' => cases d'' with
                | zero => exact ⟨8, 5, false, Or.inl ⟨[(.L01, 3)], [(.L001, 0), (.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                | succ d3 =>
                  refine ⟨6, 3, true, Or.inr ⟨[], [(.L001, 0)], .L01, d3 + 4, d3 + 1, [], rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, ?_⟩
                  intro _; rw [bitlen_pushROnesSucc, hblZ]; simp [pushL01, pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
              | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
              | L1 =>
                  cases d' with
                  | zero => exact ⟨6, 3, false, Or.inr ⟨[(.L01, 2)], [(.L0, 1)], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, by simp⟩
                  | succ d'' => cases d'' with
                    | zero => exact ⟨8, 5, false, Or.inl ⟨[(.L01, 3)], [(.L0, 0), (.L01, 1)], (.L1, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                    | succ d3 =>
                      refine ⟨6, 3, true, Or.inr ⟨[], [(.L001, 0)], .L01, d3 + 4, d3 + 1, (.L1, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, ?_⟩
                      intro _; rw [bitlen_pushROnesSucc, hblZ]; simp [pushL01, pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              | L001 => cases d' with
                | zero => exact ⟨6, 3, false, Or.inr ⟨[(.L01, 2)], [], .L001, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, by simp⟩
                | succ d'' => cases d'' with
                  | zero => exact ⟨8, 5, false, Or.inl ⟨[(.L01, 3)], [(.L001, 0), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                  | succ d3 =>
                    refine ⟨6, 3, true, Or.inr ⟨[], [(.L001, 0)], .L01, d3 + 4, d3 + 1, (.L001, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, ?_⟩
                    intro _; rw [bitlen_pushROnesSucc, hblZ]; simp [pushL01, pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              | L0 =>
                  have hnot_0L1 : ¬ (d2 = 0 ∧ ∃ d3 r3, r2 = (.L1, d3) :: r3) := by
                    intro ⟨hd0, d3, r3, hr2⟩; subst hd0; subst hr2
                    rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                  have h01 : pushL01 d' ((.L0, d2) :: r2) = (.L01, d') :: (.L0, d2) :: r2 := by
                    cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                      | L1 => exact absurd ⟨rfl, _, _, rfl⟩ hnot_0L1 | L0 | L01 | L001 => rfl
                  rw [h01]; cases d' with
                  | zero => exact ⟨6, 3, false, Or.inl ⟨[(.L01, 2)], [(.L001, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, rfl, rfl⟩, by decide, by decide, by simp⟩
                  | succ d'' => cases d'' with
                    | zero =>
                        have hz : pushLZero ((.L01, 1) :: (.L0, d2) :: r2) = (.L001, 0) :: (.L01, 0) :: (.L0, d2) :: r2 := rfl
                        rw [hz]; exact ⟨8, 5, false, Or.inl ⟨[(.L01, 3)], [(.L001, 0), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                    | succ d3 =>
                        have hz : pushLZero ((.L01, d3 + 2) :: (.L0, d2) :: r2) = (.L001, 0) :: (.L01, d3 + 1) :: (.L0, d2) :: r2 := rfl
                        rw [hz]; refine ⟨6, 3, true, Or.inr ⟨[], [(.L001, 0)], .L01, d3 + 4, d3 + 1, (.L0, d2) :: r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, ?_⟩
                        intro _; rw [bitlen_pushROnesSucc, hblZ]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hhu
          dsimp only [finishC]; refine ⟨valid_mk hwL0 hw2r htL0 ht2r, 4, rdL, wrL, pL, by decide, huL, pg_pushROnesSucc 1 hpgR0,
            by omega, hwrL, by rw [bitlen_pushROnesSucc, hblZ]; omega, (fun hp => ⟨rfl, hpL hp⟩), (fun h => by cases h), ?_⟩
          intro _; simp only [evalStackCfg, encL_L01, encL_pushLZero hwL01 htL01, encL_pushL01 d' hw1 ht1, encR_pushROnesSucc, encR_pushRZero]
          rw [show d' + 2 + 1 = 2 + (d' + 1) by omega, pow_add_l, append_assoc_lb]
          simpa [show ([0, 1] : List (Fin 2)) ^ 2 = [0, 1, 0, 1] by rfl,
            show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
            step_C_0101_dir ((([0, 1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL tail) (encGuardedHalf specR Rc)
  | (.L001, d) :: tail, Rc, R₀, hwL, htL, _, hwR, htR, hRc => by
      have hR1 : ∃ dr rr, Rc = (.R1, dr) :: rr := by
        rcases hRc with rfl | ⟨d2, rm, rfl, _, _⟩
        · cases R₀ with | nil => exact ⟨0, [], rfl⟩ | cons f _ => rcases f with ⟨t, _⟩; cases t <;> [exact ⟨0, _, rfl⟩; exact ⟨_ + 1, _, rfl⟩; exact ⟨0, _, rfl⟩]
        · exact ⟨d2, rm, rfl⟩
      rcases hR1 with ⟨dr, rr, hRc_eq⟩
      have hw1 : checkWordStackWindows guardSpec.winOkL tail = true := winL_tail hwL; have ht1 := tailL_tail_all (.L001, d) tail htL
      have hpgR0 := pg_pushRZero_of_R1_head hRc
      have hblZ : guardedStackBitLen specR (pushRZero Rc) = guardedStackBitLen specR Rc + 1 := by rw [hRc_eq, bitlen_pushRZero_of_R1]
      have ⟨hwz, htz⟩ := validR_pushRZero_of_R1_or_nil (Or.inr ⟨dr, rr, hRc_eq⟩) hwR htR
      have ⟨hwr1, htr1⟩ := validR_pushR01 0 hwz htz
      have ⟨hwr2, htr2⟩ := validR_pushR6bm (d / 2) hwr1 htr1
      set q := d / 2
      have hpg_r2_R0 : IsPrependOrGrowHead specR R₀ (pushR6bm q (pushR01 0 (pushRZero Rc))) :=
        pg_pushR6bm q (pg_pushR01 0 hpgR0)
      have hbl_r2 : guardedStackBitLen specR (pushR6bm q (pushR01 0 (pushRZero Rc))) = guardedStackBitLen specR Rc + 6 * q + 3 := by
        rw [bitlen_pushR6bm, bitlen_pushR01, hblZ]; omega
      have h7q : multiStep tm509 (encGuardedHalf specL ((.L001, d) :: tail) <{{2}} encGuardedHalf specR Rc) (7 + 10 * q) =
          some (((([0, 0, 1] : List (Fin 2)) ^ (d - 2 * q)) +> encGuardedHalf specL tail) <{{3}} encGuardedHalf specR (pushR6bm q (pushR01 0 (pushRZero Rc)))) := by
        have hp : d + 1 = 1 + 2 * q + (d - 2 * q) := by omega
        rw [encL_L001, hp, pow_add_l, pow_add_l, pow_one_l, append_assoc_lb, append_assoc_lb]
        have h1 := step_C_001_D ((([0, 0, 1] : List (Fin 2)) ^ (2 * q)) +> ((([0, 0, 1] : List (Fin 2)) ^ (d - 2 * q)) +> encGuardedHalf specL tail)) (encGuardedHalf specR Rc)
        have h2 := ms_D_001_pairs q ((([0, 0, 1] : List (Fin 2)) ^ (d - 2 * q)) +> encGuardedHalf specL tail) (lb0 (lb1 (lb0 (encGuardedHalf specR Rc))))
        have heR : ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ q +> lb0 (lb1 (lb0 (encGuardedHalf specR Rc))) =
            encGuardedHalf specR (pushR6bm q (pushR01 0 (pushRZero Rc))) := by
          rw [encR_pushR6bm q, encR_pushR01 0, encR_pushRZero]; rfl
        rw [heR] at h2
        simpa [pow_one_l, ListBlank.append] using ms_add h1 h2
      by_cases heven : d % 2 = 0
      · have hd : d = 2 * q := by omega
        have hmod : (d % 2 == 0) = true := by simp [heven]
        simp only [finishC, hmod, ↓reduceIte]
        refine ⟨valid_mk hw1 hwr2 ht1 htr2, 7 + 10 * q, 3 * (d + 1), 0, false, by omega, by simpa [guardedFrameBitLen, specL] using half_pop_one specL (.L001, d) tail,
          hpg_r2_R0, by omega, by decide, by rw [hbl_r2]; omega, by simp, ?_, fun h => by cases h⟩
        intro _; have hzero : d - 2 * q = 0 := by omega
        rw [hzero, pow_zero_l, ListBlank.append] at h7q; simpa [evalStackCfg] using h7q
      · have hd : d = 2 * q + 1 := by omega
        have hmod : (d % 2 == 0) = false := by simp [heven]
        have hno_L1 : ∀ dt rt, tail ≠ (.L1, dt) :: rt := by
          intro dt rt htail; subst htail; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
        have ⟨hwr3, htr3⟩ := validR_pushROnesSucc 2 hwr2 htr2
        have hR1_next : ∃ d2 rm, pushROnesSucc 2 (pushR6bm q (pushR01 0 (pushRZero Rc))) = (.R1, d2) :: rm ∧ 1 ≤ d2 ∧
            IsPrependOrGrowHead specR R₀ (pushROnesSucc 2 (pushR6bm q (pushR01 0 (pushRZero Rc)))) := by
          cases hrv : pushR6bm q (pushR01 0 (pushRZero Rc)) with
          | nil => exact ⟨2, [], rfl, by decide, by simpa [hrv] using pg_pushROnesSucc 2 hpg_r2_R0⟩
          | cons f rs => rcases f with ⟨t, df⟩; cases t with
            | R1 => exact ⟨df + 3, rs, rfl, by omega, by simpa [hrv] using pg_pushROnesSucc 2 hpg_r2_R0⟩
            | R0 => exact ⟨2, (.R0, df) :: rs, rfl, by decide, by simpa [hrv] using pg_pushROnesSucc 2 hpg_r2_R0⟩
            | R01 => exact ⟨2, (.R01, df) :: rs, rfl, by decide, by simpa [hrv] using pg_pushROnesSucc 2 hpg_r2_R0⟩
        have ih := finishC_sound tail (pushROnesSucc 2 (pushR6bm q (pushR01 0 (pushRZero Rc)))) R₀ hw1 ht1 hno_L1 hwr3 htr3 (Or.inr hR1_next)
        rcases ih with ⟨hv', n', rdL', wrL', pL', hn', huL', hpgR0', hrdL', hwrL', hbl', hpeel', hf', ht'⟩
        have hpre : multiStep tm509 (encGuardedHalf specL ((.L001, d) :: tail) <{{2}} encGuardedHalf specR Rc) (10 + 10 * q) =
            some (encGuardedHalf specL tail <{{2}} encGuardedHalf specR (pushROnesSucc 2 (pushR6bm q (pushR01 0 (pushRZero Rc))))) := by
          have hone : d - 2 * q = 1 := by omega
          rw [hone, pow_one_l] at h7q
          have h3 := step_D_001_C (encGuardedHalf specL tail) (encGuardedHalf specR (pushR6bm q (pushR01 0 (pushRZero Rc))))
          rw [← show ([1] : List (Fin 2)) ^ (2 + 1) +> encGuardedHalf specR _ = lb1 (lb1 (lb1 (encGuardedHalf specR _))) from rfl, ← encR_pushROnesSucc 2] at h3
          simpa [show (7 + 10 * q) + 3 = 10 + 10 * q by omega, ListBlank.append] using ms_add h7q h3
        have hf_fin : finishC ((.L001, d) :: tail) Rc = finishC tail (pushROnesSucc 2 (pushR6bm q (pushR01 0 (pushRZero Rc)))) := by
          simp [finishC, hmod, q]
        rw [hf_fin]
        have hbl_next : guardedStackBitLen specR (pushROnesSucc 2 (pushR6bm q (pushR01 0 (pushRZero Rc)))) = guardedStackBitLen specR Rc + 6 * q + 6 := by
          rw [bitlen_pushROnesSucc, hbl_r2]
        refine ⟨hv', 10 + 10 * q + n', rdL' + 3 * (d + 1), wrL', pL', by omega,
          by simpa [guardedFrameBitLen, specL] using half_cons_left_s specL (.L001, d) huL',
          hpgR0', by omega, hwrL', by omega, ?_, ?_, ?_⟩
        · intro hp; obtain ⟨hmr, hcons⟩ := hpeel' hp
          refine ⟨hmr, ?_⟩
          have hLbit : guardedStackBitLen specL ((.L001, d) :: tail) = 6 * q + 6 + guardedStackBitLen specL tail := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          omega
        · intro hnr; exact ms_add hpre (hf' hnr)
        · intro hmr; exact msDir_prepend hpre (ht' hmr)
private theorem hu_pushL010m_of_pushLOne (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushL010m m (pushLOne L)) rd wr p ∧ rd ≤ 2 ∧ wr ≤ 3 * m + 4 ∧
      guardedStackBitLen specL L < guardedStackBitLen specL (pushL010m m (pushLOne L)) := by
  have hne1 : pushLOne L ≠ [] := by
    cases L with | nil => simp [pushLOne] | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushLOne]
  have ⟨_, _, _, _, _, _, hle1, _⟩ := hu_pushL010m m (pushLOne L) (validL_pushLOne hw ht).1 (validL_pushLOne hw ht).2
  have hbl : guardedStackBitLen specL L < guardedStackBitLen specL (pushL010m m (pushLOne L)) := by
    rcases hle1 with hnil | hge
    · exact absurd hnil hne1
    · rw [bitlen_pushLOne] at hge; omega
  cases L with
  | nil => match m with
    | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
    | 1 => exact ⟨0, 4, false, Or.inl ⟨[], [(.L01, 1)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
    | m' + 2 => exact ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L01, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
  | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L1 => match m with
      | 0 => exact ⟨0, 1, false, Or.inr ⟨[], [], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
      | 1 => exact ⟨0, 4, false, Or.inl ⟨[], [(.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
      | m' + 2 => cases m' with
        | zero => exact ⟨0, 7, false, Or.inl ⟨[], [(.L01, 0), (.L0, 0), (.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
        | succ m'' => exact ⟨0, 3 * (m'' + 3) + 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
    | L01 => match m with
      | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], (.L01, d1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
      | 1 => exact ⟨0, 4, false, Or.inr ⟨[], [], .L01, d1, d1 + 2, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega, by simp [show ¬(d1 + 2 < d1) by omega]⟩, by decide, by decide, hbl⟩
      | m' + 2 => exact ⟨0, 3 * (m' + 2) + 1, false, Or.inr ⟨[], [(.L01, 0), (.L001, m')], .L01, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, hbl⟩
    | L001 => match m with
      | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
      | 1 => exact ⟨0, 4, false, Or.inl ⟨[], [(.L01, 1)], (.L001, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
      | m' + 2 => exact ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
    | L0 => cases d1 with
      | succ d1' => match m with
        | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
        | 1 => exact ⟨0, 4, false, Or.inl ⟨[], [(.L01, 1)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
        | m' + 2 => exact ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
      | zero =>
          obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hw ht
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
            match m with
            | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], (.L0, 0) :: (.L1, k + 1) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
            | 1 => exact ⟨2, 6, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 2)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl⟩
            | m' + 2 => exact ⟨2, 3 * (m' + 2) + 3, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 0), (.L001, m'), (.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
          · match m with
            | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
            | 1 => exact ⟨0, 4, false, Or.inl ⟨[], [(.L01, 1)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
            | m' + 2 => exact ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
          · match m with
            | 0 => exact ⟨0, 1, false, Or.inl ⟨[], [(.L1, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
            | 1 => exact ⟨0, 4, false, Or.inl ⟨[], [(.L01, 1)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
            | m' + 2 => exact ⟨0, 3 * (m' + 2) + 1, false, Or.inl ⟨[], [(.L01, 0), (.L001, m'), (.L01, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩

private theorem hu_pushLZero_pushL010m_of_pushLOne (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushLZero (pushL010m m (pushLOne L))) rd wr p ∧ rd ≤ 2 ∧ wr ≤ 3 * m + 5 ∧
      guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushL010m m (pushLOne L))) := by
  have hne1 : pushLOne L ≠ [] := by
    cases L with | nil => simp [pushLOne] | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushLOne]
  have ⟨_, _, _, _, _, _, hle1, _⟩ := hu_pushLZero_pushL010m m (pushLOne L) (validL_pushLOne hw ht).1 (validL_pushLOne hw ht).2
  have hbl : guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushL010m m (pushLOne L))) := by
    rcases hle1 with hnil | hge
    · exact absurd hnil hne1
    · rw [bitlen_pushLOne] at hge; omega
  cases L with
  | nil => match m with
    | 0 => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
    | 1 => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
    | m' + 2 => exact ⟨0, 3 * (m' + 2) + 2, false, Or.inl ⟨[], [(.L001, m' + 1), (.L01, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
  | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
    | L1 => match m with
      | 0 => exact ⟨0, 2, false, Or.inr ⟨[], [(.L0, 0)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
      | 1 => exact ⟨0, 5, false, Or.inl ⟨[], [(.L0, 0), (.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
      | m' + 2 => cases m' with
        | zero => exact ⟨0, 8, false, Or.inl ⟨[], [(.L001, 0), (.L0, 0), (.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
        | succ m'' => exact ⟨0, 3 * (m'' + 3) + 2, false, Or.inl ⟨[], [(.L001, m'' + 1), (.L0, 0), (.L01, 1)], (.L1, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
    | L01 => match m with
      | 0 => exact ⟨0, 2, false, Or.inr ⟨[], [], .L01, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
      | 1 => exact ⟨0, 5, false, Or.inr ⟨[], [(.L001, 0)], .L01, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
      | m' + 2 => exact ⟨0, 3 * (m' + 2) + 2, false, Or.inr ⟨[], [(.L001, m' + 1)], .L01, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, hbl⟩
    | L001 => match m with
      | 0 => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
      | 1 => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
      | m' + 2 => exact ⟨0, 3 * (m' + 2) + 2, false, Or.inl ⟨[], [(.L001, m' + 1), (.L01, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
    | L0 => cases d1 with
      | succ d1' => match m with
        | 0 => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
        | 1 => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
        | m' + 2 => exact ⟨0, 3 * (m' + 2) + 2, false, Or.inl ⟨[], [(.L001, m' + 1), (.L01, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
      | zero =>
          obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hw ht
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
            match m with
            | 0 => exact ⟨2, 4, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl⟩
            | 1 => exact ⟨2, 7, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L001, 0), (.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl⟩
            | m' + 2 => exact ⟨2, 3 * (m' + 2) + 4, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L001, m' + 1), (.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
          · match m with
            | 0 => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
            | 1 => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
            | m' + 2 => exact ⟨0, 3 * (m' + 2) + 2, false, Or.inl ⟨[], [(.L001, m' + 1), (.L01, 0)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
          · match m with
            | 0 => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
            | 1 => exact ⟨0, 5, false, Or.inl ⟨[], [(.L001, 0), (.L01, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl⟩
            | m' + 2 => exact ⟨0, 3 * (m' + 2) + 2, false, Or.inl ⟨[], [(.L001, m' + 1), (.L01, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩

private theorem transBR1_after_pushLOne_sound (L : List (ITokL × ℕ)) (rd : ℕ) (rrest : List (ITokR × ℕ))
    (hwL : checkWordStackWindows guardSpec.winOkL L = true) (htL : checkWordStackTail guardSpec.tailOkL L = true)
    (hwR : checkWordStackWindows guardSpec.winOkR ((.R1, rd) :: rrest) = true)
    (htR : checkWordStackTail guardSpec.tailOkR ((.R1, rd) :: rrest) = true) :
    let s' := transBR1 (pushLOne L) rd rrest
    evalOneSidedValid guardSpec s' = true ∧ ∃ n rdL wrL pL,
      1 ≤ n ∧
      HalfUpdate specL L s'.L rdL wrL pL ∧
      (∃ wrR, HalfUpdate specR ((.R1, rd) :: rrest) s'.R (rd + 1) wrR false ∧
        rdL + (rd + 1) ≤ n + 10 ∧ wrL + wrR ≤ n + 10) ∧
      guardedStackBitLen specL L < guardedStackBitLen specL s'.L ∧
      (modeIsRight s'.mode = false → GSFinalStepDir tm509 (encGuardedHalf specL (pushLOne L) {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) n Dir.left) ∧
      ((encGuardedHalf specL (pushLOne L) {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) [tm509]⊢^{n} evalStackCfg s') := by
  intro s'
  have ⟨hw1L, ht1L⟩ := validL_pushLOne hwL htL
  have h1 := validR_pushR01 0 (winR_tail hwR) (tailR_tail_all (.R1, rd) rrest htR)
  set q := (rd + 1) / 3
  have ⟨hw0, ht0⟩ := validL_pushL010m q hw1L ht1L
  have hnot1 : isR1Head rrest = false := isR1Head_of_validR_not_R1_after hwR (Or.inl rfl)
  have hrhead : (encGuardedHalf specR rrest).head = 0 := encR_head_zero_of_not_isR1Head hnot1
  have hr_eq := eq_zero_cons_tail hrhead
  have hr_split : (rd + 1) % 3 = 0 ∨ (rd + 1) % 3 = 1 ∨ (rd + 1) % 3 = 2 := by omega
  rcases hr_split with hm0 | hm1 | hm2
  · have hd : rd + 1 = 3 * q := by omega
    have hs' : s' = ⟨.mBR, pushL010m q (pushLOne L), rrest⟩ := by simp [s', transBR1, q, hm0]
    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hltL⟩ := hu_pushL010m_of_pushLOne q L hwL htL
    rw [hs']; refine ⟨valid_mk hw0 (winR_tail hwR) ht0 (tailR_tail_all (.R1, rd) rrest htR), 3 * q, rdL, wrL, pL, by omega, huL,
      ⟨0, by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, rd) rrest, by omega, by omega⟩, hltL, (fun h => by cases h), ?_⟩
    simp only [evalStackCfg, encR_R1, hd, encL_pushL010m q hw1L ht1L]; exact ms_B_ones3 q _ _
  · have hd : rd + 1 = 3 * q + 1 := by omega
    have hs' : s' = ⟨.mER, pushLZero (pushL010m q (pushLOne L)), rrest⟩ := by simp [s', transBR1, q, hm1]
    have ⟨hw2, ht2⟩ := validL_pushLZero hw0 ht0
    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hltL⟩ := hu_pushLZero_pushL010m_of_pushLOne q L hwL htL
    rw [hs']; refine ⟨valid_mk hw2 (winR_tail hwR) ht2 (tailR_tail_all (.R1, rd) rrest htR), 3 * q + 1, rdL, wrL, pL, by omega, huL,
      ⟨0, by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, rd) rrest, by omega, by omega⟩, hltL, (fun h => by cases h), ?_⟩
    simp only [evalStackCfg, encR_R1, hd, pow_add_l, pow_one_l, append_assoc_lb, ListBlank.append, encL_pushLZero hw0 ht0, encL_pushL010m q hw1L ht1L]
    exact ms_add (ms_B_ones3 q _ _) (step_B_1_done_dir _ _).2.1
  · have hd : rd + 1 = 3 * q + 2 := by omega
    have hs' : s' = ⟨.mDL, pushL010m q (pushLOne L), pushR01 0 rrest⟩ := by simp [s', transBR1, q, hm2]
    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hltL⟩ := hu_pushL010m_of_pushLOne q L hwL htL
    obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 0 (push_or_grow_refl specR rrest))
    rw [bitlen_pushR01] at hwrR
    have huR' := half_cons_left_s specR (.R1, rd) huR
    have hrun : MSDir (encGuardedHalf specL (pushLOne L) {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest))
        (encGuardedHalf specL (pushL010m q (pushLOne L)) <{{3}} encGuardedHalf specR (pushR01 0 rrest)) (3 * q + 5) Dir.left := by
      have hpow : ([1] : List (Fin 2)) ^ (rd + 1) = ([1] : List (Fin 2)) ^ (3 * q) ++ [1, 1] := by rw [hd, pow_add_l]; rfl
      rw [encR_R1, hpow, append_assoc_lb, hr_eq, ListBlank.append, ListBlank.append]
      have hmid := msDir_prepend (ms_B_ones3 q (encGuardedHalf specL (pushLOne L)) (lb1 (lb1 (lb0 (encGuardedHalf specR rrest).tail))))
        (step_B_11_0_dir (([0, 1, 0] : List (Fin 2)) ^ q +> encGuardedHalf specL (pushLOne L)) (encGuardedHalf specR rrest).tail)
      have hr2 : lb0 (lb1 (lb0 (encGuardedHalf specR rrest).tail)) = encGuardedHalf specR (pushR01 0 rrest) := by
        rw [encR_pushR01 0 rrest, pow_one_l]; simp only [ListBlank.append]; exact congrArg (fun x => lb0 (lb1 x)) hr_eq.symm
      rwa [hr2, ← encL_pushL010m q hw1L ht1L] at hmid
    rw [hs']; refine ⟨valid_mk hw0 h1.1 ht0 h1.2, 3 * q + 5, rdL, wrL, pL, by omega, huL,
      ⟨2, by simpa [guardedFrameBitLen, specR, hwrR] using huR', by omega, by omega⟩,
      hltL, (fun _ => hrun.2.2), hrun.2.1⟩

private theorem hu_pushLZero_pushLOne_pushL001m (m : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    ∃ rd wr p, HalfUpdate specL L (pushLZero (pushLOne (pushL001m m L))) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 * m + 5 ∧
      guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushLOne (pushL001m m L))) := by
  have ⟨hw0, ht0⟩ := validL_pushL001m m hw ht
  have ⟨hw1, ht1⟩ := validL_pushLOne hw0 ht0
  have hne1 : pushLOne (pushL001m m L) ≠ [] := by
    cases pushL001m m L with | nil => simp [pushLOne] | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushLOne]
  have hbl : guardedStackBitLen specL L < guardedStackBitLen specL (pushLZero (pushLOne (pushL001m m L))) := by
    obtain ⟨_, _, _, _, _, _, _, h1fn⟩ := hu_pushLZero (pushLOne (pushL001m m L)) hw1 ht1; have h1 := h1fn hne1
    have h2 : guardedStackBitLen specL (pushL001m m L) = guardedStackBitLen specL L + 3 * m := by cases m with | zero => simp [pushL001m] | succ m' => obtain ⟨_, _, _, _, _, _, hbl, _⟩ := hu_pushL001 m' L hw ht; exact hbl
    rw [bitlen_pushLOne] at h1; omega
  match m with
  | 0 =>
      rw [pushL001m]
      cases L with
      | nil => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
      | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
        | L1 => exact ⟨0, 2, false, Or.inr ⟨[], [(.L0, 0)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
        | L01 => exact ⟨0, 2, false, Or.inr ⟨[], [], .L01, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
        | L001 => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L001, d1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
        | L0 => cases d1 with
          | succ d1' => exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
          | zero =>
              obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hw ht
              · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                exact ⟨2, 4, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl⟩
              · exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
              · exact ⟨0, 2, false, Or.inl ⟨[], [(.L01, 0)], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl⟩
  | m' + 1 =>
      rw [pushL001m]
      cases L with
      | nil => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
      | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
        | L001 => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inr ⟨[], [(.L01, 0)], .L001, d1, d1 + m' + 1, r1, rfl, by simp [pushL001, pushLOne, pushLZero, Nat.add_assoc], by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, show d1 - (d1 + m' + 1) = 0 by omega], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + m' + 1 < d1) by omega]⟩, by decide, by omega, hbl⟩
        | L01 => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], (.L01, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
        | L1 => cases m' with
          | zero => exact ⟨0, 5, false, Or.inr ⟨[], [(.L01, 0), (.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl⟩
          | succ m'' => exact ⟨0, 3 * (m'' + 2) + 2, false, Or.inr ⟨[], [(.L01, 0), (.L001, m''), (.L0, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, hbl⟩
        | L0 => cases d1 with
          | succ d1' => exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], (.L0, d1' + 1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
          | zero =>
              obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hw ht
              · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                cases m' with
                | zero => exact ⟨2, 7, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 0), (.L0, 0), (.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide, hbl⟩
                | succ m'' => exact ⟨2, 3 * (m'' + 2) + 4, decide (k < k + 1 ∧ 2 ≤ k + 1), Or.inr ⟨[(.L0, 0)], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1)], .L1, k + 1, k, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
              · exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩
              · exact ⟨0, 3 * (m' + 1) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m')], (.L0, 0) :: (.L001, d2) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl⟩

private theorem hu_trans_pushLOne2_pushL001m (mB rem q3 : ℕ) (L : List (ITokL × ℕ))
    (hw : checkWordStackWindows guardSpec.winOkL L = true) (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    let out := if rem % 3 == 1 then pushLZero (pushL010m mB (pushLOne (pushLOne (pushL001m q3 L))))
               else pushL010m mB (pushLOne (pushLOne (pushL001m q3 L)))
    ∃ rd wr p, HalfUpdate specL L out rd wr p ∧ rd ≤ 2 ∧ wr ≤ 3 * mB + 3 * q3 + 7 ∧
      guardedStackBitLen specL L < guardedStackBitLen specL out := by
  intro out
  have ⟨hw0, ht0⟩ := validL_pushL001m q3 hw ht
  have ⟨hw1, ht1⟩ := validL_pushLOne hw0 ht0
  have ⟨hw2, ht2⟩ := validL_pushLOne hw1 ht1
  have hne2 : pushLOne (pushLOne (pushL001m q3 L)) ≠ [] := by
    cases pushLOne (pushL001m q3 L) with | nil => simp [pushLOne] | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushLOne]
  have hbl_lt : guardedStackBitLen specL L < guardedStackBitLen specL out := by
    have hq : guardedStackBitLen specL (pushL001m q3 L) = guardedStackBitLen specL L + 3 * q3 := by cases q3 with | zero => simp [pushL001m] | succ q' => obtain ⟨_, _, _, _, _, _, hbl, _⟩ := hu_pushL001 q' L hw ht; exact hbl
    have hp2 : guardedStackBitLen specL (pushLOne (pushLOne (pushL001m q3 L))) = guardedStackBitLen specL (pushL001m q3 L) + 2 := by
      rw [bitlen_pushLOne, bitlen_pushLOne]
    have hB1 : guardedStackBitLen specL (pushLOne (pushLOne (pushL001m q3 L))) ≤
        guardedStackBitLen specL (pushL010m mB (pushLOne (pushLOne (pushL001m q3 L)))) := by
      obtain ⟨_, _, _, _, _, _, hdisj, _⟩ := hu_pushL010m mB (pushLOne (pushLOne (pushL001m q3 L))) hw2 ht2
      rcases hdisj with hnil | hle
      · exact absurd hnil hne2
      · exact hle
    have hB2 : guardedStackBitLen specL (pushLOne (pushLOne (pushL001m q3 L))) ≤
        guardedStackBitLen specL (pushLZero (pushL010m mB (pushLOne (pushLOne (pushL001m q3 L))))) := by
      obtain ⟨_, _, _, _, _, _, hdisj, _⟩ := hu_pushLZero_pushL010m mB (pushLOne (pushLOne (pushL001m q3 L))) hw2 ht2
      rcases hdisj with hnil | hle
      · exact absurd hnil hne2
      · exact hle
    by_cases hrem : (rem % 3 == 1) = true <;> simp only [out, hrem, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hpair : ∀ (isZ : Bool) (k : ℕ) (X : List (ITokL × ℕ)),
      (let Y := if isZ then pushLZero (pushL010m mB ((.L1, k + 1) :: X)) else pushL010m mB ((.L1, k + 1) :: X)
       (Y = (match mB, isZ with
         | 0, false => [] | 0, true => [(.L0, 0)]
         | 1, false => [(.L01, 1)] | 1, true => [(.L0, 0), (.L01, 1)]
         | 2, false => [(.L01, 0), (.L0, 0), (.L01, 1)] | 2, true => [(.L001, 0), (.L0, 0), (.L01, 1)]
         | m'' + 3, false => [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1)]
         | m'' + 3, true => [(.L001, m'' + 1), (.L0, 0), (.L01, 1)]) ++
         ((if mB = 0 then (.L1, k + 1) else (.L1, k)) :: X))) := by
    intro isZ k X; cases mB with | zero => cases isZ <;> rfl | succ m1 => cases m1 with | zero => cases isZ <;> rfl | succ m' => cases m' with | zero => cases isZ <;> rfl | succ m'' => cases isZ <;> rfl
  set isZ : Bool := (rem % 3 == 1)
  cases q3 with
  | zero =>
      cases L with
      | nil =>
          have hpp := hpair isZ 0 []
          dsimp only at hpp
          have hout : out = if isZ = true then pushLZero (pushL010m mB [(.L1, 1)]) else pushL010m mB [(.L1, 1)] := rfl
          rw [hout, hpp] at hbl_lt ⊢
          match mB, isZ with
          | 0, false => exact ⟨0, 2, false, Or.inl ⟨[], [(.L1, 1)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_lt⟩
          | 0, true => exact ⟨0, 3, false, Or.inl ⟨[], [(.L0, 0), (.L1, 1)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
          | 1, false => exact ⟨0, 5, false, Or.inl ⟨[], [(.L01, 1), (.L1, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
          | 1, true => exact ⟨0, 6, false, Or.inl ⟨[], [(.L0, 0), (.L01, 1), (.L1, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
          | 2, false => exact ⟨0, 8, false, Or.inl ⟨[], [(.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
          | 2, true => exact ⟨0, 9, false, Or.inl ⟨[], [(.L001, 0), (.L0, 0), (.L01, 1), (.L1, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
          | m'' + 3, false => exact ⟨0, 3 * (m'' + 3) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1), (.L1, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_lt⟩
          | m'' + 3, true => exact ⟨0, 3 * (m'' + 3) + 3, false, Or.inl ⟨[], [(.L001, m'' + 1), (.L0, 0), (.L01, 1), (.L1, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_lt⟩
      | cons f1 r1 =>
          rcases f1 with ⟨t1, d1⟩; by_cases ht1_L1 : t1 = .L1
          · subst ht1_L1
            have hpp := hpair isZ (d1 + 1) r1
            dsimp only at hpp
            have hout : out = if isZ = true then pushLZero (pushL010m mB ((.L1, d1 + 2) :: r1)) else pushL010m mB ((.L1, d1 + 2) :: r1) := rfl
            rw [hout, hpp] at hbl_lt ⊢
            match mB, isZ with
            | 0, false => exact ⟨0, 2, false, Or.inr ⟨[], [], .L1, d1, d1 + 2, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega, by simp [show ¬(d1 + 2 < d1) by omega]⟩, by decide, by decide, hbl_lt⟩
            | 0, true => exact ⟨0, 3, false, Or.inr ⟨[], [(.L0, 0)], .L1, d1, d1 + 2, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 2 < d1) by omega]⟩, by decide, by decide, hbl_lt⟩
            | 1, false => exact ⟨0, 5, false, Or.inr ⟨[], [(.L01, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl_lt⟩
            | 1, true => exact ⟨0, 6, false, Or.inr ⟨[], [(.L0, 0), (.L01, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl_lt⟩
            | 2, false => exact ⟨0, 8, false, Or.inr ⟨[], [(.L01, 0), (.L0, 0), (.L01, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl_lt⟩
            | 2, true => exact ⟨0, 9, false, Or.inr ⟨[], [(.L001, 0), (.L0, 0), (.L01, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by decide, hbl_lt⟩
            | m'' + 3, false => exact ⟨0, 3 * (m'' + 3) + 2, false, Or.inr ⟨[], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, hbl_lt⟩
            | m'' + 3, true => exact ⟨0, 3 * (m'' + 3) + 3, false, Or.inr ⟨[], [(.L001, m'' + 1), (.L0, 0), (.L01, 1)], .L1, d1, d1 + 1, r1, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, by simp [show ¬(d1 + 1 < d1) by omega]⟩, by decide, by omega, hbl_lt⟩
          · have hp2 : pushLOne (pushLOne ((t1, d1) :: r1)) = (.L1, 1) :: (t1, d1) :: r1 := by cases t1 with | L1 => exact absurd rfl ht1_L1 | L0 => rfl | L01 => rfl | L001 => rfl
            have hpp := hpair isZ 0 ((t1, d1) :: r1)
            dsimp only at hpp
            have hout : out = if isZ = true then pushLZero (pushL010m mB ((.L1, 1) :: (t1, d1) :: r1)) else pushL010m mB ((.L1, 1) :: (t1, d1) :: r1) := by
              dsimp only [out, pushL001m]; rw [hp2]
            rw [hout, hpp] at hbl_lt ⊢
            match mB, isZ with
            | 0, false => exact ⟨0, 2, false, Or.inl ⟨[], [(.L1, 1)], (t1, d1) :: r1, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, hbl_lt⟩
            | 0, true => exact ⟨0, 3, false, Or.inl ⟨[], [(.L0, 0), (.L1, 1)], (t1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
            | 1, false => exact ⟨0, 5, false, Or.inl ⟨[], [(.L01, 1), (.L1, 0)], (t1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
            | 1, true => exact ⟨0, 6, false, Or.inl ⟨[], [(.L0, 0), (.L01, 1), (.L1, 0)], (t1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
            | 2, false => exact ⟨0, 8, false, Or.inl ⟨[], [(.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0)], (t1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
            | 2, true => exact ⟨0, 9, false, Or.inl ⟨[], [(.L001, 0), (.L0, 0), (.L01, 1), (.L1, 0)], (t1, d1) :: r1, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide, hbl_lt⟩
            | m'' + 3, false => exact ⟨0, 3 * (m'' + 3) + 2, false, Or.inl ⟨[], [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1), (.L1, 0)], (t1, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_lt⟩
            | m'' + 3, true => exact ⟨0, 3 * (m'' + 3) + 3, false, Or.inl ⟨[], [(.L001, m'' + 1), (.L0, 0), (.L01, 1), (.L1, 0)], (t1, d1) :: r1, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩, by decide, by omega, hbl_lt⟩
  | succ q' =>
      have hnotL1 : ∀ h hx, pushL001 q' L = h :: hx → h.1 ≠ .L1 := by
        cases L with | nil => simp [pushL001] | cons f1 r1 => rcases f1 with ⟨t1, d1⟩; cases t1 with
            | L001 | L01 => simp [pushL001]
            | L1 => cases q' <;> simp [pushL001]
            | L0 => cases d1 with | succ _ => simp [pushL001] | zero => cases r1 with | nil => simp [pushL001] | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t2 with
            | L1 => cases q' <;> simp [pushL001]
            | L0 | L01 | L001 => simp [pushL001]
      have hp2 : pushLOne (pushLOne (pushL001 q' L)) = (.L1, 1) :: pushL001 q' L := by
        cases hq : pushL001 q' L with
        | nil => rfl
        | cons h hx => have hne := hnotL1 h hx hq; cases ht1 : h.1 with
            | L1 => exact absurd ht1 hne
            | L0 | L01 | L001 => rcases h with ⟨th, dh⟩; simp only at ht1; subst ht1; rfl
      have hpp := hpair isZ 0 (pushL001 q' L)
      dsimp only at hpp
      have hout : out = if isZ = true then pushLZero (pushL010m mB ((.L1, 1) :: pushL001 q' L)) else pushL010m mB ((.L1, 1) :: pushL001 q' L) := by simp [out, pushL001m, hp2, isZ]
      obtain ⟨rd, wr, p, hu, hrd, hwr, _, _⟩ := hu_pushL001 q' L hw ht
      rw [hout, hpp] at hbl_lt ⊢
      match mB, isZ with
      | 0, false => exact ⟨rd, wr + 2, p, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using half_append_right_s specL [(.L1, 1)] hu, hrd, by omega, hbl_lt⟩
      | 0, true => exact ⟨rd, wr + 3, p, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using half_append_right_s specL [(.L0, 0), (.L1, 1)] hu, hrd, by omega, hbl_lt⟩
      | 1, false => exact ⟨rd, wr + 5, p, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using half_append_right_s specL [(.L01, 1), (.L1, 0)] hu, hrd, by omega, hbl_lt⟩
      | 1, true => exact ⟨rd, wr + 6, p, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using half_append_right_s specL [(.L0, 0), (.L01, 1), (.L1, 0)] hu, hrd, by omega, hbl_lt⟩
      | 2, false => exact ⟨rd, wr + 8, p, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using half_append_right_s specL [(.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0)] hu, hrd, by omega, hbl_lt⟩
      | 2, true => exact ⟨rd, wr + 9, p, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using half_append_right_s specL [(.L001, 0), (.L0, 0), (.L01, 1), (.L1, 0)] hu, hrd, by omega, hbl_lt⟩
      | m'' + 3, false => refine ⟨rd, wr + (3 * (m'' + 3) + 2), p, by
          have h := half_append_right_s specL [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1), (.L1, 0)] hu
          have hbl : guardedStackBitLen specL [(.L01, 0), (.L001, m''), (.L0, 0), (.L01, 1), (.L1, 0)] = 3 * (m'' + 3) + 2 := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          rw [hbl] at h; simpa [Nat.add_comm] using h, hrd, by omega, hbl_lt⟩
      | m'' + 3, true => refine ⟨rd, wr + (3 * (m'' + 3) + 3), p, by
          have h := half_append_right_s specL [(.L001, m'' + 1), (.L0, 0), (.L01, 1), (.L1, 0)] hu
          have hbl : guardedStackBitLen specL [(.L001, m'' + 1), (.L0, 0), (.L01, 1), (.L1, 0)] = 3 * (m'' + 3) + 3 := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          rw [hbl] at h; simpa [Nat.add_comm] using h, hrd, by omega, hbl_lt⟩

private theorem transBR1_R_sound (L : List (ITokL × ℕ)) (rd : ℕ) (rrest : List (ITokR × ℕ))
    (hwL : checkWordStackWindows guardSpec.winOkL L = true) (htL : checkWordStackTail guardSpec.tailOkL L = true)
    (hwR : checkWordStackWindows guardSpec.winOkR ((.R1, rd) :: rrest) = true)
    (htR : checkWordStackTail guardSpec.tailOkR ((.R1, rd) :: rrest) = true) :
    let s' := transBR1 L rd rrest
    let qB := (rd + 1) / 3
    let n := if (rd + 1) % 3 = 0 then 3 * qB else if (rd + 1) % 3 = 1 then 3 * qB + 1 else 3 * qB + 5
    evalOneSidedValid guardSpec s' = true ∧ 1 ≤ n ∧
      (∃ wrR, HalfUpdate specR ((.R1, rd) :: rrest) s'.R (rd + 1) wrR false ∧
        wrR ≤ 2 ∧ 3 * qB ≤ rd + 1 ∧ rd + 1 ≤ n) ∧
      (modeIsRight s'.mode = false → GSFinalStepDir tm509 (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) n Dir.left) ∧
      ((encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) [tm509]⊢^{n} evalStackCfg s') := by
  intro s' qB n
  have h1 := validR_pushR01 0 (winR_tail hwR) (tailR_tail_all (.R1, rd) rrest htR)
  have ⟨hw0, ht0⟩ := validL_pushL010m qB hwL htL
  have hnot1 : isR1Head rrest = false := isR1Head_of_validR_not_R1_after hwR (Or.inl rfl)
  have hrhead : (encGuardedHalf specR rrest).head = 0 := encR_head_zero_of_not_isR1Head hnot1
  have hr_eq := eq_zero_cons_tail hrhead
  have hr_split : (rd + 1) % 3 = 0 ∨ (rd + 1) % 3 = 1 ∨ (rd + 1) % 3 = 2 := by omega
  rcases hr_split with hm0 | hm1 | hm2
  · have hn : n = 3 * qB := by simp [n, hm0]
    have hs' : s' = ⟨.mBR, pushL010m qB L, rrest⟩ := by simp [s', transBR1, qB, hm0]
    have hd : rd + 1 = 3 * qB := by omega
    rw [hs', hn]
    refine ⟨valid_mk hw0 (winR_tail hwR) ht0 (tailR_tail_all (.R1, rd) rrest htR), by omega,
      ⟨0, by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, rd) rrest, by decide, by omega, by omega⟩,
      (fun h => by cases h), ?_⟩
    simp only [evalStackCfg, encR_R1, hd, encL_pushL010m qB hwL htL]; exact ms_B_ones3 qB _ _
  · have hn : n = 3 * qB + 1 := by simp [n, hm1]
    have hs' : s' = ⟨.mER, pushLZero (pushL010m qB L), rrest⟩ := by simp [s', transBR1, qB, hm1]
    have ⟨hw1, ht1⟩ := validL_pushLZero hw0 ht0
    have hd : rd + 1 = 3 * qB + 1 := by omega
    rw [hs', hn]
    refine ⟨valid_mk hw1 (winR_tail hwR) ht1 (tailR_tail_all (.R1, rd) rrest htR), by omega,
      ⟨0, by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, rd) rrest, by decide, by omega, by omega⟩,
      (fun h => by cases h), ?_⟩
    simp only [evalStackCfg, encR_R1, hd, pow_add_l, pow_one_l, append_assoc_lb, ListBlank.append, encL_pushLZero hw0 ht0, encL_pushL010m qB hwL htL]
    exact ms_add (ms_B_ones3 qB _ _) (step_B_1_done_dir _ _).2.1
  · have hn : n = 3 * qB + 5 := by simp [n, hm2]
    have hs' : s' = ⟨.mDL, pushL010m qB L, pushR01 0 rrest⟩ := by simp [s', transBR1, qB, hm2]
    have hd : rd + 1 = 3 * qB + 2 := by omega
    obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 0 (push_or_grow_refl specR rrest))
    rw [bitlen_pushR01] at hwrR
    have hrun : MSDir (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest))
        (encGuardedHalf specL (pushL010m qB L) <{{3}} encGuardedHalf specR (pushR01 0 rrest)) (3 * qB + 5) Dir.left := by
      have hpow : ([1] : List (Fin 2)) ^ (rd + 1) = ([1] : List (Fin 2)) ^ (3 * qB) ++ [1, 1] := by rw [hd, pow_add_l]; rfl
      rw [encR_R1, hpow, append_assoc_lb, hr_eq, ListBlank.append, ListBlank.append]
      have hmid := msDir_prepend (ms_B_ones3 qB (encGuardedHalf specL L) (lb1 (lb1 (lb0 (encGuardedHalf specR rrest).tail))))
        (step_B_11_0_dir (([0, 1, 0] : List (Fin 2)) ^ qB +> encGuardedHalf specL L) (encGuardedHalf specR rrest).tail)
      have hr2 : lb0 (lb1 (lb0 (encGuardedHalf specR rrest).tail)) = encGuardedHalf specR (pushR01 0 rrest) := by
        rw [encR_pushR01 0 rrest, pow_one_l]; simp only [ListBlank.append]; exact congrArg (fun x => lb0 (lb1 x)) hr_eq.symm
      rwa [hr2, ← encL_pushL010m qB hwL htL] at hmid
    rw [hs', hn]
    refine ⟨valid_mk hw0 h1.1 ht0 h1.2, by omega,
      ⟨2, by simpa [guardedFrameBitLen, specR, hwrR] using half_cons_left_s specR (.R1, rd) huR, by decide, by omega, by omega⟩,
      (fun _ => hrun.2.2), hrun.2.1⟩
theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState IStackMode ITokL ITokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm509 (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm509 (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [tm509]⊢^{n} evalStackCfg s') := by
  have ⟨hwL, hwR, htL, htR⟩ := valid_implies_parts hv
  rcases s with ⟨m, L, R⟩; dsimp only at hwL hwR htL htR
  have hc0 : ∀ m0 X Y, gsEffCushionLen specL (modePfxL m0) X = 0 ∧ gsEffCushionLen specR (modePfxR m0) Y = 0 := by
    intro m0 _ _; cases m0 <;> simp [specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL, modePfxR]
  have hcL : ∀ m0 X, gsEffCushionLen specL (modePfxL m0) X = 0 := fun m0 X => (hc0 m0 X []).1
  have hcR : ∀ m0 Y, gsEffCushionLen specR (modePfxR m0) Y = 0 := fun m0 Y => (hc0 m0 [] Y).2
  cases m with
  | mAL =>
      cases L with
      | nil =>
            simp only [stepStack, Option.some.injEq] at hs; subst hs
            refine ⟨valid_mk rfl hwR rfl htR, 1, ?_, (fun h => by cases h), (fun _ _ => ?_), ?_⟩
            · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
              exact ⟨by decide, 0, 1, 0, 0, false, false, Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, half_refl_s specR R, by decide, by decide, by simp, by simp, by simp, by simp⟩
            · simp only [evalStackCfg, encL_nil]; rw [← zero_cons_default_lb]; exact (step_mAL_0_dir default (encGuardedHalf specR R)).2.2
            · simpa [evalStackCfg, encL_nil, encL_L1, pow_one_l, ListBlank.append, zero_cons_default_lb] using (step_mAL_0_dir default (encGuardedHalf specR R)).2.1
      | cons f rest =>
            rcases f with ⟨t, d⟩; by_cases ht_L1 : t = .L1
            · subst ht_L1
              cases d with
              | succ _ => simp [stepStack] at hs
              | zero =>
                simp only [stepStack, Option.some.injEq] at hs; subst hs
                have ⟨hwRc, htRc⟩ := validR_pushROnesSucc 0 hwR htR
                have hno1 : ∀ d2 r2, rest ≠ (.L1, d2) :: r2 := by
                  intro d2 r2 hr; subst hr; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                have hfc := finishC_sound rest (pushROne R) R (winL_tail hwL) (tailL_tail_all (.L1, 0) rest htL) hno1 hwRc htRc (Or.inl rfl)
                rcases hfc with ⟨hv', n', rdL', wrL', pL', hn', huL', hpgR', hrdL', hwrL', hbl', hpeel', hf', ht'⟩
                obtain ⟨wrR', huR', hwrR', hleR'⟩ := halfUpdate_of_prepend_or_grow specR hpgR'
                have hbl_r1 : guardedStackBitLen specR (pushROne R) = guardedStackBitLen specR R + 1 := by rw [pushROne, bitlen_pushROnesSucc]
                have hbl_R_diff : wrR' ≤ n' + 5 := by rw [hbl_r1] at hbl'; rw [hwrR']; omega
                have h1L : multiStep tm509 (encGuardedHalf specL ((.L1, 0) :: rest) <{{0}} encGuardedHalf specR R) 1 =
                    some (encGuardedHalf specL rest <{{2}} encGuardedHalf specR (pushROne R)) := by
                  simpa [encL_L1, pow_one_l, ListBlank.append, encR_pushROne] using step_mAL_1 (encGuardedHalf specL rest) (encGuardedHalf specR R)
                refine ⟨hv', 1 + n', ?_, (fun h => by cases h), (fun _ hmr => ?_), ?_⟩
                · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add]
                  refine ⟨by omega, rdL' + 1, wrL', 0, wrR', pL', false,
                    by simpa [guardedFrameBitLen, specL] using half_cons_left_s specL (.L1, 0) huL', huR',
                    by omega, by omega, by simp, ?_, ?_, by simp⟩
                  · intro heq
                    cases hmr : modeIsRight (finishC rest (pushROne R)).mode
                    · refine ⟨Or.inr hleR', ?_⟩
                      cases hp : pL'
                      · rfl
                      · have hmr' := (hpeel' hp).1; rw [hmr'] at hmr; cases hmr
                    · rw [hmr] at heq; simp [modeIsRight] at heq
                  · intro hp; obtain ⟨hmr, hcons⟩ := hpeel' hp
                    right; refine ⟨rfl, hmr, ?_⟩
                    rw [hbl_r1] at hcons
                    have hf1 : guardedStackBitLen specL ((.L1, 0) :: rest) = 1 + guardedStackBitLen specL rest := by
                      rw [guardedStackBitLen_cons]; rfl
                    omega
                · simpa [evalStackCfg] using (msDir_prepend h1L (ht' hmr)).2.2
                · cases hmr : modeIsRight (finishC rest (pushROne R)).mode
                  · exact ms_add h1L (hf' hmr)
                  · exact ms_add h1L (ht' hmr).2.1
            · have hneL1 : t ≠ .L1 := ht_L1
              have hstep : stepStack ⟨.mAL, (t, d) :: rest, R⟩ = some ⟨.mBR, pushLOne (popLBit ((t, d) :: rest)), R⟩ := by
                cases t with | L1 => exact absurd rfl hneL1 | L0 | L01 | L001 => simp [stepStack]
              rw [hstep, Option.some.injEq] at hs; subst hs
              have hw1 := winL_tail hwL; have ht1 := tailL_tail_all (t, d) rest htL
              have ⟨hwP, htP⟩ := validL_popLBit hwL htL
              have ⟨hwOne, htOne⟩ := validL_pushLOne hwP htP
              have hbl_eq : guardedStackBitLen specL (pushLOne (popLBit ((t, d) :: rest))) = guardedStackBitLen specL ((t, d) :: rest) := by
                rw [bitlen_pushLOne, bitlen_popLBit (by simp) hwL htL]
              have huL : ∃ rdL wrL pL, HalfUpdate specL ((t, d) :: rest) (pushLOne (popLBit ((t, d) :: rest))) rdL wrL pL ∧ rdL ≤ 4 ∧ wrL ≤ 4 := by
                cases t with
              | L1 => exact absurd rfl hneL1
              | L0 => cases d with
                | zero => cases rest with
                  | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htL
                  | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                    | L1 => exact ⟨1, 1, false, Or.inr ⟨[(.L0, 0)], [], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide⟩
                    | L0 => exact ⟨1, 1, false, Or.inl ⟨[(.L0, 0)], [(.L1, 0)], (.L0, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
                    | L01 => exact ⟨1, 1, false, Or.inl ⟨[(.L0, 0)], [(.L1, 0)], (.L01, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
                    | L001 => exact ⟨1, 1, false, Or.inl ⟨[(.L0, 0)], [(.L1, 0)], (.L001, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
                | succ d' => exact ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), Or.inr ⟨[], [(.L1, 0)], .L0, d' + 1, d', rest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide⟩
              | L01 => cases d with
                | zero => cases rest with
                  | nil => exact ⟨2, 2, false, Or.inl ⟨[(.L01, 0)], [(.L1, 1)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide⟩
                  | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                    | L1 => exact ⟨2, 2, false, Or.inr ⟨[(.L01, 0)], [], .L1, d2, d2 + 2, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 2 < d2) by omega]⟩, by decide, by decide⟩
                    | L0 => exact ⟨2, 2, false, Or.inl ⟨[(.L01, 0)], [(.L1, 1)], (.L0, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide⟩
                    | L01 => exact ⟨2, 2, false, Or.inl ⟨[(.L01, 0)], [(.L1, 1)], (.L01, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide⟩
                    | L001 => exact ⟨2, 2, false, Or.inl ⟨[(.L01, 0)], [(.L1, 1)], (.L001, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide⟩
                | succ d' => cases d' with
                  | zero => cases rest with
                    | nil => exact ⟨4, 4, false, Or.inl ⟨[(.L01, 1)], [(.L1, 1), (.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                    | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                      | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                      | L1 => exact ⟨4, 4, false, Or.inr ⟨[(.L01, 1)], [(.L1, 1), (.L0, 0)], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide⟩
                      | L001 => exact ⟨4, 4, false, Or.inl ⟨[(.L01, 1)], [(.L1, 1), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                      | L0 =>
                          have hnot : ¬ (d2 = 0 ∧ ∃ d3 r3, r2 = (.L1, d3) :: r3) := by
                            intro ⟨hd0, d3, r3, hr2⟩; subst hd0; subst hr2; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                          have h01 : pushL01 0 ((.L0, d2) :: r2) = (.L01, 0) :: (.L0, d2) :: r2 := by
                            cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                              | L1 => exact absurd ⟨rfl, _, _, rfl⟩ hnot | L0 | L01 | L001 => rfl
                          simp only [popLBit, h01, pushLOne]
                          exact ⟨4, 4, false, Or.inl ⟨[(.L01, 1)], [(.L1, 1), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                  | succ d'' =>
                      have hpop : pushLOne (popLBit ((.L01, d'' + 2) :: rest)) = (.L1, 1) :: (.L01, d'' + 1) :: rest := by
                        cases rest with | nil => rfl | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                          | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                          | L1 | L001 => rfl
                          | L0 =>
                              have hnot : ¬ (d2 = 0 ∧ ∃ d3 r3, r2 = (.L1, d3) :: r3) := by
                                intro ⟨hd0, d3, r3, hr2⟩; subst hd0; subst hr2; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                              have h01 : pushL01 (d'' + 1) ((.L0, d2) :: r2) = (.L01, d'' + 1) :: (.L0, d2) :: r2 := by
                                cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                                  | L1 => exact absurd ⟨rfl, _, _, rfl⟩ hnot | L0 | L01 | L001 => rfl
                              simp only [popLBit, h01, pushLOne]
                      rw [hpop]
                      exact ⟨2, 2, true, Or.inr ⟨[], [(.L1, 1)], .L01, d'' + 2, d'' + 1, rest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide⟩
              | L001 => cases d with
                | zero => cases rest with
                  | nil => exact ⟨3, 3, false, Or.inl ⟨[(.L001, 0)], [(.L1, 0), (.L01, 0)], [], rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide⟩
                  | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                    | L1 | L001 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                    | L01 => exact ⟨3, 3, false, Or.inr ⟨[(.L001, 0)], [(.L1, 0)], .L01, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide⟩
                    | L0 =>
                        have hnot : ¬ (d2 = 0 ∧ ∃ d3 r3, r2 = (.L1, d3) :: r3) := by
                          intro ⟨hd0, d3, r3, hr2⟩; subst hd0; subst hr2; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                        have h01 : pushL01 0 ((.L0, d2) :: r2) = (.L01, 0) :: (.L0, d2) :: r2 := by
                          cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                            | L1 => exact absurd ⟨rfl, _, _, rfl⟩ hnot | L0 | L01 | L001 => rfl
                        simp only [popLBit, h01, pushLOne]
                        exact ⟨3, 3, false, Or.inl ⟨[(.L001, 0)], [(.L1, 0), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, rfl, by decide, rfl⟩, by decide, by decide⟩
                | succ d' => exact ⟨3, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), Or.inr ⟨[], [(.L1, 0), (.L01, 0)], .L001, d' + 1, d', rest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide⟩
              obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL⟩ := huL
              have hstep_run : MSDir (evalStackCfg ⟨.mAL, (t, d) :: rest, R⟩) (evalStackCfg ⟨.mBR, pushLOne (popLBit ((t, d) :: rest)), R⟩) 1 Dir.right := by
                simp only [evalStackCfg, encL_popLBit_zero hneL1 hwL htL, encL_pushLOne]
                exact step_mAL_0_dir (encGuardedHalf specL (popLBit ((t, d) :: rest))) (encGuardedHalf specR R)
              refine ⟨valid_mk hwOne hwR htOne htR, 1, ?_, (fun h => by cases h), (fun _ _ => hstep_run.2.2), hstep_run.2.1⟩
              rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
              exact ⟨le_rfl, rdL, wrL, 0, 0, pL, false, hupL, half_refl_s specR R, by omega, by omega, by simp, by simp,
              (fun _ => Or.inr ⟨trivial, trivial, by omega⟩), by simp⟩
  | mBR =>
      cases R with
      | nil =>
            simp only [stepStack, Option.some.injEq] at hs; subst hs
            refine ⟨valid_mk hwL rfl htL rfl, 1, ?_, (fun _ _ => ?_), (fun h => by cases h), ?_⟩
            · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
              exact ⟨le_rfl, 0, 0, 0, 1, false, false, half_refl_s specL L, Or.inl ⟨[], [(.R1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩,
                by decide, by decide, by simp, by simp, by simp, by simp⟩
            · simp only [evalStackCfg, encR_nil]; rw [← zero_cons_default_lb]; exact (step_mBR_0_dir (encGuardedHalf specL L) default).2.2
            · simpa [evalStackCfg, encR_nil, encR_R1, pow_one_l, ListBlank.append, zero_cons_default_lb] using (step_mBR_0_dir (encGuardedHalf specL L) default).2.1
      | cons f rest =>
            rcases f with ⟨t, d⟩; cases t with
            | R0 =>
              obtain ⟨rfl, d2, r2, rfl, hd2, hwR', htR'⟩ := validR_R0_inv hwR htR
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have ⟨hw1, ht1⟩ := validR_pushROnesSucc 0 hwR' htR'
              have hstep : MSDir (evalStackCfg ⟨.mBR, L, (.R0, 0) :: (.R1, d2) :: r2⟩)
                  (evalStackCfg ⟨.mAL, L, pushROne ((.R1, d2) :: r2)⟩) 1 Dir.left := by
                simp only [evalStackCfg, encR_R0, encR_pushROne]
                exact step_mBR_0_dir (encGuardedHalf specL L) (encGuardedHalf specR ((.R1, d2) :: r2))
              refine ⟨valid_mk hwL hw1 htL ht1, 1, ?_, (fun _ _ => hstep.2.2), (fun h => by cases h), hstep.2.1⟩
              rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
              exact ⟨le_rfl, 0, 0, 1, 1, false, false, half_refl_s specL L,
                Or.inr ⟨[(.R0, 0)], [], .R1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR], by simp [show ¬(d2 + 1 < d2) by omega]⟩,
                by decide, by decide, by simp, by simp, by simp, by simp⟩
            | R01 =>
              have hw1 := winR_tail hwR; have ht1 := tailR_tail_all (.R01, d) rest htR
              cases d with
              | zero =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have ⟨hw2, ht2⟩ := validR_pushROnesSucc 1 hw1 ht1
                  have hnot1 : isR1Head rest = false := isR1Head_of_validR_not_R1_after hwR (Or.inr rfl)
                  have hstep : MSDir (evalStackCfg ⟨.mBR, L, (.R01, 0) :: rest⟩)
                      (evalStackCfg ⟨.mAL, L, pushROnesSucc 1 rest⟩) 1 Dir.left := by
                    simp only [evalStackCfg, encR_R01, encR_pushROnesSucc]
                    simpa [show ([0, 1] : List (Fin 2)) ^ (0 + 1) = [0, 1] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
                      step_mBR_0_dir (encGuardedHalf specL L) (lb1 (encGuardedHalf specR rest))
                  obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR rest))
                  rw [bitlen_pushROnesSucc] at hwrR
                  refine ⟨valid_mk hwL hw2 htL ht2, 1, ?_, (fun _ _ => hstep.2.2), (fun h => by cases h), hstep.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by decide, 0, 0, 2, wrR, false, false, half_refl_s specL L,
                    by simpa [guardedFrameBitLen, specR] using half_cons_left_s specR (.R01, 0) huR,
                    by decide, by omega, by simp, by simp, by simp, by simp⟩
              | succ d' =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have hw2 : checkWordStackWindows guardSpec.winOkR ((.R1, 1) :: (.R01, d') :: rest) = true := by
                    have hwc := winR_change_R01 (d' + 1) d' rest hwR
                    rw [win_cons_iff]; exact ⟨by simp [guardSpec], hwc⟩
                  have ht2 : checkWordStackTail guardSpec.tailOkR ((.R1, 1) :: (.R01, d') :: rest) = true := by
                    cases rest with | nil => rfl | cons _ _ => exact htR
                  have hstep : MSDir (evalStackCfg ⟨.mBR, L, (.R01, d' + 1) :: rest⟩)
                      (evalStackCfg ⟨.mAL, L, (.R1, 1) :: (.R01, d') :: rest⟩) 1 Dir.left := by
                    simp only [evalStackCfg, encR_R01, encR_R1]
                    rw [pow_succ_l, append_assoc_lb]
                    simpa [show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using
                      step_mBR_0_dir (encGuardedHalf specL L) (lb1 (([0, 1] : List (Fin 2)) ^ (d' + 1) +> encGuardedHalf specR rest))
                  refine ⟨valid_mk hwL hw2 htL ht2, 1, ?_, (fun _ _ => hstep.2.2), (fun h => by cases h), hstep.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by decide, 0, 0, 2, 2, false, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    half_refl_s specL L,
                    Or.inr ⟨[], [(.R1, 1)], .R01, d' + 1, d', rest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩,
                    by decide, by decide, by simp, by simp, by simp,
                    (fun _ => Or.inr ⟨trivial, trivial, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩)⟩
            | R1 =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have htr := transBR1_sound L d rest hwL htL hwR htR
              rcases htr with ⟨hv', n', hj', hf', hm'⟩
              refine ⟨hv', n', ?_, (fun _ hnl => hf' hnl), (fun h => by cases h), hm'⟩
              rw [hcL, hcR, hcL, hcR]; exact hj'
  | mER =>
      cases R with
      | nil =>
            simp only [stepStack, Option.some.injEq] at hs; subst hs
            have ⟨hw1, ht1⟩ := validL_pushLOne hwL htL
            refine ⟨valid_mk hw1 rfl ht1 rfl, 1, ?_, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
            · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
              exact ⟨le_rfl, 0, 1, 0, 0, false, false, hu_pushLOne L, half_refl_s specR [], by decide, by decide,
                by simp, by simp [bitlen_pushLOne], by simp, by simp⟩
            · have h0 := (raw_step_4_0 (encGuardedHalf specL L) default).2.1; rw [← cfg_right_eq_raw, zero_cons_default_lb] at h0; simpa [evalStackCfg, encR_nil, encL_pushLOne] using h0
      | cons f rest =>
            rcases f with ⟨t, d⟩; cases t with
            | R01 =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have ⟨hwL', htL'⟩ := validL_pushL01 d hwL htL
              obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hblL, hpL⟩ := hu_pushL01 d L hwL htL
              refine ⟨valid_mk hwL' (winR_tail hwR) htL' (tailR_tail_all (.R01, d) rest htR), 2 * (d + 1), ?_, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
              · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                exact ⟨by omega, rdL, wrL, 2 * (d + 1), 0, pL, false, huL,
                  by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R01, d) rest,
                  by omega, by omega, by simp, by simp; omega, (fun h => Or.inl (hpL h)), by simp⟩
              · simp only [evalStackCfg, encR_R01, encL_pushL01 d hwL htL]; exact ms_E_R01 (d + 1) _ _
            | R0 =>
              obtain ⟨rfl, rd, rrest, rfl, _, hw1, ht1⟩ := validR_R0_inv hwR htR
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have htr := transBR1_after_pushLOne_sound L rd rrest hwL htL hw1 ht1
              rcases htr with ⟨hv', n', rdL, wrL, pL, hn', huL, ⟨wrR, huR, hrd, hwr⟩, hltL, hf', hm'⟩
              have h1R : multiStep tm509 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, rd) :: rrest⟩) 1 =
                  some (encGuardedHalf specL (pushLOne L) {{1}}> encGuardedHalf specR ((.R1, rd) :: rrest)) := by
                simpa [evalStackCfg, encR_R0, pow_one_l, ListBlank.append, encL_pushLOne] using
                  (raw_step_4_0 (encGuardedHalf specL L) (encGuardedHalf specR ((.R1, rd) :: rrest))).2.1
              refine ⟨hv', 1 + n', ?_, (fun _ hnl => (msDir_prepend h1R (⟨hn', hm', hf' hnl⟩)).2.2), (fun h => by cases h), ms_add h1R hm'⟩
              rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add]
              refine ⟨by omega, rdL, wrL, 1 + (rd + 1), wrR, pL, false, huL,
                by simpa [guardedFrameBitLen, specR, Nat.add_comm] using half_cons_left_s specR (.R0, 0) huR,
                by omega, by omega, by simp, ?_, (fun _ => Or.inl hltL), by simp⟩
              · intro heq; cases hmr : modeIsRight (transBR1 (pushLOne L) rd rrest).mode
                · rw [hmr] at heq; cases heq
                · exact ⟨Or.inr (le_of_lt hltL), rfl⟩
            | R1 =>
              set q3 := (d + 1) / 3
              set lb := pushL001m q3 L
              have ⟨hw1, ht1⟩ := validL_pushL001m q3 hwL htL
              have hwR1 := winR_tail hwR; have htR1 := tailR_tail_all (.R1, d) rest htR
              have hnot1 : isR1Head rest = false := isR1Head_of_validR_not_R1_after hwR (Or.inl rfl)
              have hrhead : (encGuardedHalf specR rest).head = 0 := encR_head_zero_of_not_isR1Head hnot1
              have hr_eq := eq_zero_cons_tail hrhead
              have hr_split : (d + 1) % 3 = 0 ∨ (d + 1) % 3 = 1 ∨ (d + 1) % 3 = 2 := by omega
              rcases hr_split with hm0 | hm1 | hm2
              · have hs' : s' = ⟨.mER, lb, rest⟩ := by
                  have hstep : stepStack ⟨.mER, L, (.R1, d) :: rest⟩ = some ⟨.mER, lb, rest⟩ := by simp [stepStack, q3, lb, hm0]
                  rw [hstep, Option.some.injEq] at hs; exact hs.symm
                rw [hs']
                have hd : d + 1 = 3 * q3 := by omega
                have hq1 : 1 ≤ q3 := by omega
                obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hblL, hpL⟩ := hu_pushL001m q3 L hwL htL
                refine ⟨valid_mk hw1 hwR1 ht1 htR1, 3 * q3, ?_, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
                · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by omega, rdL, wrL, d + 1, 0, pL, false, huL,
                    by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, d) rest,
                    by omega, by omega, by simp, (by simp [lb, hblL]), (fun h => Or.inl (hpL h)), by simp⟩
                · simp only [evalStackCfg, lb, encR_R1, hd, encL_pushL001m q3 hwL htL]; exact ms_E_ones3 q3 _ _
              · have hd : d + 1 = 3 * q3 + 1 := by omega
                by_cases hq : q3 ≥ 1
                · have hs' : s' = ⟨.mDL, popLBit lb, pushR01 0 rest⟩ := by
                    have hstep : stepStack ⟨.mER, L, (.R1, d) :: rest⟩ = some ⟨.mDL, popLBit lb, pushR01 0 rest⟩ := by
                      simp [stepStack, q3, lb, hm1, hq]
                    rw [hstep, Option.some.injEq] at hs; exact hs.symm
                  rw [hs']
                  obtain ⟨q', hq_eq⟩ := Nat.exists_eq_add_of_le' hq
                  have hlb_def : lb = pushL001 q' L := by simp only [lb, hq_eq, pushL001m]
                  have hw1q : checkWordStackWindows guardSpec.winOkL (pushL001 q' L) = true := by rw [← hlb_def]; exact hw1
                  have ht1q : checkWordStackTail guardSpec.tailOkL (pushL001 q' L) = true := by rw [← hlb_def]; exact ht1
                  have ⟨hwP, htP⟩ := validL_popLBit hw1q ht1q
                  have ⟨hw2, ht2⟩ := validR_pushR01 0 hwR1 htR1
                  obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hblL, hpL⟩ := hu_popLBit_pushL001_succ q' L hwL htL
                  obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 0 (push_or_grow_refl specR rest))
                  rw [bitlen_pushR01] at hwrR
                  have hrun : MSDir (evalStackCfg ⟨.mER, L, (.R1, d) :: rest⟩)
                      (evalStackCfg ⟨.mDL, popLBit (pushL001 q' L), pushR01 0 rest⟩) (3 * (q' + 1) + 4) Dir.left := by
                    have hpow : ([1] : List (Fin 2)) ^ (d + 1) = ([1] : List (Fin 2)) ^ (3 * (q' + 1)) ++ [1] := by
                      rw [show d + 1 = 3 * (q' + 1) + 1 by omega, pow_add_l]; rfl
                    have hpre := ms_E_ones3 (q' + 1) (encGuardedHalf specL L) (lb1 (lb0 (encGuardedHalf specR rest).tail))
                    have hlb_eq : encGuardedHalf specL (pushL001 q' L) = lb0 (encGuardedHalf specL (popLBit (pushL001 q' L))) := by
                      rw [encL_popLBit hw1q ht1q, encL_pushL001 q' hwL htL, pow_succ_l, append_assoc_lb]
                      simp only [ListBlank.append, ListBlank.tail_cons]
                    have htail := step_E_1_0_0_D_dir (encGuardedHalf specL (popLBit (pushL001 q' L))) (encGuardedHalf specR rest).tail
                    rw [← encL_pushL001 q' hwL htL] at hpre
                    rw [hlb_eq] at hpre
                    have hm_tot := msDir_prepend hpre htail
                    have hr2 : lb0 (lb1 (lb0 (encGuardedHalf specR rest).tail)) = encGuardedHalf specR (pushR01 0 rest) := by
                      rw [encR_pushR01 0 rest, pow_one_l]; simp only [ListBlank.append]; exact congrArg (fun x => lb0 (lb1 x)) hr_eq.symm
                    rw [hr2] at hm_tot
                    simp only [evalStackCfg, encR_R1, hpow, append_assoc_lb, ListBlank.append]
                    rw [hr_eq]; exact hm_tot
                  rw [hlb_def]
                  refine ⟨valid_mk hwP hw2 htP ht2, 3 * (q' + 1) + 4, ?_, (fun _ _ => hrun.2.2), (fun h => by cases h), hrun.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  have hfr : guardedFrameBitLen specR (.R1, d) = d + 1 := by simp [guardedFrameBitLen, specR]
                  exact ⟨by omega, rdL, wrL, d + 1, wrR, pL, false, huL,
                    by have h0 := half_cons_left_s specR (.R1, d) huR; rw [hfr, Nat.zero_add] at h0; exact h0,
                    by omega, by omega, by simp, by simp, (fun h => Or.inl (hpL h)), by simp⟩
                · have hq0 : q3 = 0 := by omega
                  have hd0 : d = 0 := by omega
                  subst hd0
                  cases L with
                  | nil =>
                      have hs' : s' = ⟨.mDL, [], pushR01 0 rest⟩ := by simp [stepStack, q3, hq0] at hs; exact hs.symm
                      rw [hs']
                      have ⟨hw2, ht2⟩ := validR_pushR01 0 hwR1 htR1
                      obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 0 (push_or_grow_refl specR rest))
                      rw [bitlen_pushR01] at hwrR
                      have hrun : MSDir (evalStackCfg ⟨.mER, [], (.R1, 0) :: rest⟩) (evalStackCfg ⟨.mDL, [], pushR01 0 rest⟩) 4 Dir.left := by
                        have htail := step_E_1_0_0_D_dir default (encGuardedHalf specR rest).tail
                        have hr2 : lb0 (lb1 (lb0 (encGuardedHalf specR rest).tail)) = encGuardedHalf specR (pushR01 0 rest) := by
                          rw [encR_pushR01 0 rest, pow_one_l]; simp only [ListBlank.append]; exact congrArg (fun x => lb0 (lb1 x)) hr_eq.symm
                        rw [hr2] at htail
                        simpa [evalStackCfg, encL_nil, encR_R1, pow_one_l, ListBlank.append, zero_cons_default_lb, ← hr_eq] using htail
                      refine ⟨valid_mk rfl hw2 rfl ht2, 4, ?_, (fun _ _ => hrun.2.2), (fun h => by cases h), hrun.2.1⟩
                      rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                      exact ⟨by decide, 0, 0, 1, 2, false, false, half_refl_s specL [],
                        by simpa [guardedFrameBitLen, specR, hwrR] using half_cons_left_s specR (.R1, 0) huR,
                        by decide, by decide, by simp, by simp, by simp, by simp⟩
                  | cons fl lrest =>
                      rcases fl with ⟨tl, ld⟩
                      by_cases htl_L1 : tl = .L1
                      · subst htl_L1; simp [stepStack, q3, hq0] at hs
                      · have hneL1 : tl ≠ .L1 := htl_L1
                        by_cases hld : ld ≤ 1
                        · have hs' : s' = ⟨.mDL, popLBit ((tl, ld) :: lrest), pushR01 0 rest⟩ := by
                            have hstep : stepStack ⟨.mER, (tl, ld) :: lrest, (.R1, 0) :: rest⟩ =
                                some ⟨.mDL, popLBit ((tl, ld) :: lrest), pushR01 0 rest⟩ := by
                              cases tl with | L1 => exact absurd rfl hneL1 | L0 | L01 | L001 => simp [stepStack, hld]
                            rw [hstep, Option.some.injEq] at hs; exact hs.symm
                          rw [hs']
                          have ⟨hwP, htP⟩ := validL_popLBit hwL htL
                          have ⟨hw2, ht2⟩ := validR_pushR01 0 hwR1 htR1
                          obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 0 (push_or_grow_refl specR rest))
                          rw [bitlen_pushR01] at hwrR
                          have huL : ∃ rdL wrL, HalfUpdate specL ((tl, ld) :: lrest) (popLBit ((tl, ld) :: lrest)) rdL wrL false ∧ rdL ≤ 4 ∧ wrL ≤ 3 := by
                            cases tl with
                            | L1 => exact absurd rfl hneL1
                            | L0 => have h01 : ld = 0 ∨ ld = 1 := by omega
                                    rcases h01 with rfl | rfl
                                    · exact ⟨1, 0, half_pop_one specL (.L0, 0) lrest, by decide, by decide⟩
                                    · exact ⟨2, 1, Or.inl ⟨[(.L0, 1)], [(.L0, 0)], lrest, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
                            | L01 => have h01 : ld = 0 ∨ ld = 1 := by omega
                                     rcases h01 with rfl | rfl
                                     · exact ⟨2, 1, by simpa [popLBit, guardedFrameBitLen, specL] using half_cons_left_s specL (.L01, 0) (hu_pushLOne lrest), by decide, by decide⟩
                                     · cases lrest with
                                       | nil => exact ⟨4, 3, Or.inl ⟨[(.L01, 1)], [(.L1, 0), (.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                                       | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                                         | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                                         | L1 => exact ⟨4, 3, Or.inr ⟨[(.L01, 1)], [(.L1, 0), (.L0, 0)], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide⟩
                                         | L001 => exact ⟨4, 3, Or.inl ⟨[(.L01, 1)], [(.L1, 0), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                                         | L0 =>
                                             have hnot : ¬ (d2 = 0 ∧ ∃ d3 r3, r2 = (.L1, d3) :: r3) := by
                                               intro ⟨hd0, d3, r3, hr2⟩; subst hd0; subst hr2; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                                             have h01' : pushL01 0 ((.L0, d2) :: r2) = (.L01, 0) :: (.L0, d2) :: r2 := by
                                               cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                                                 | L1 => exact absurd ⟨rfl, _, _, rfl⟩ hnot | L0 | L01 | L001 => rfl
                                             simp only [popLBit, h01', pushLOne]
                                             exact ⟨4, 3, Or.inl ⟨[(.L01, 1)], [(.L1, 0), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                            | L001 => have h01 : ld = 0 ∨ ld = 1 := by omega
                                      rcases h01 with rfl | rfl
                                      · cases lrest with
                                        | nil => exact ⟨3, 2, Or.inl ⟨[(.L001, 0)], [(.L01, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
                                        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                                          | L1 | L001 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                                          | L01 => exact ⟨3, 2, Or.inr ⟨[(.L001, 0)], [], .L01, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide⟩
                                          | L0 =>
                                              have hnot : ¬ (d2 = 0 ∧ ∃ d3 r3, r2 = (.L1, d3) :: r3) := by
                                                intro ⟨hd0, d3, r3, hr2⟩; subst hd0; subst hr2; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                                              have h01' : pushL01 0 ((.L0, d2) :: r2) = (.L01, 0) :: (.L0, d2) :: r2 := by
                                                cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                                                  | L1 => exact absurd ⟨rfl, _, _, rfl⟩ hnot | L0 | L01 | L001 => rfl
                                              simp only [popLBit, h01']
                                              exact ⟨3, 2, Or.inl ⟨[(.L001, 0)], [(.L01, 0)], (.L0, d2) :: r2, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
                                      · exact ⟨3, 2, Or.inr ⟨[], [(.L01, 0)], .L001, 1, 0, lrest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by decide⟩, by decide, by decide⟩
                          obtain ⟨rdL, wrL, huL', hrdL, hwrL⟩ := huL
                          have hrun : MSDir (evalStackCfg ⟨.mER, (tl, ld) :: lrest, (.R1, 0) :: rest⟩)
                              (evalStackCfg ⟨.mDL, popLBit ((tl, ld) :: lrest), pushR01 0 rest⟩) 4 Dir.left := by
                            have hL0 := encL_popLBit_zero hneL1 hwL htL
                            have htail := step_E_1_0_0_D_dir (encGuardedHalf specL (popLBit ((tl, ld) :: lrest))) (encGuardedHalf specR rest).tail
                            have hr2 : lb0 (lb1 (lb0 (encGuardedHalf specR rest).tail)) = encGuardedHalf specR (pushR01 0 rest) := by
                              rw [encR_pushR01 0 rest, pow_one_l]; simp only [ListBlank.append]; exact congrArg (fun x => lb0 (lb1 x)) hr_eq.symm
                            rw [hr2] at htail
                            simp only [evalStackCfg, encR_R1]
                            rw [show ([1] : List (Fin 2)) ^ (0 + 1) = [1] by rfl, ListBlank.append, hL0, hr_eq]; exact htail
                          refine ⟨valid_mk hwP hw2 htP ht2, 4, ?_, (fun _ _ => hrun.2.2), (fun h => by cases h), hrun.2.1⟩
                          rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                          exact ⟨by decide, rdL, wrL, 1, 2, false, false, huL',
                            by simpa [guardedFrameBitLen, specR, hwrR] using half_cons_left_s specR (.R1, 0) huR,
                            by omega, by omega, by simp, by simp, by simp, by simp⟩
                        · have hs' : s' = ⟨.mAL, pushLOne ((tl, ld) :: lrest), rest⟩ := by
                            have hstep : stepStack ⟨.mER, (tl, ld) :: lrest, (.R1, 0) :: rest⟩ =
                                some ⟨.mAL, pushLOne ((tl, ld) :: lrest), rest⟩ := by
                              cases tl with | L1 => exact absurd rfl hneL1 | L0 | L01 | L001 => simp [stepStack, hld]
                            rw [hstep, Option.some.injEq] at hs; exact hs.symm
                          rw [hs']
                          have ⟨hwL1, htL1⟩ := validL_pushLOne hwL htL
                          have hrun : MSDir (evalStackCfg ⟨.mER, (tl, ld) :: lrest, (.R1, 0) :: rest⟩)
                              (evalStackCfg ⟨.mAL, pushLOne ((tl, ld) :: lrest), rest⟩) 2 Dir.left := by
                            simp only [evalStackCfg, encR_R1, encL_pushLOne]
                            have htail := step_E_1_0_A_dir (encGuardedHalf specL ((tl, ld) :: lrest)) (encGuardedHalf specR rest).tail
                            simpa [show ([1] : List (Fin 2)) ^ (0 + 1) = [1] by rfl, ListBlank.append, ← hr_eq] using htail
                          refine ⟨valid_mk hwL1 hwR1 htL1 htR1, 2, ?_, (fun _ _ => hrun.2.2), (fun h => by cases h), hrun.2.1⟩
                          rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                          exact ⟨by decide, 0, 1, 1, 0, false, false, hu_pushLOne ((tl, ld) :: lrest),
                            by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, 0) rest,
                            by decide, by decide, by simp, by simp, by simp, by simp⟩
              · have hd : d + 1 = 3 * q3 + 2 := by omega
                have hpow : ([1] : List (Fin 2)) ^ (d + 1) = ([1] : List (Fin 2)) ^ (3 * q3) ++ [1, 1] := by rw [hd, pow_add_l]; rfl
                by_cases hR0 : ∃ rd rrest, rest = (.R0, 0) :: (.R1, rd) :: rrest
                · rcases hR0 with ⟨rd, rrest, rfl⟩
                  have hs' : s' = transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest := by
                    have hstep : stepStack ⟨.mER, L, (.R1, d) :: (.R0, 0) :: (.R1, rd) :: rrest⟩ =
                        some (transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest) := by
                      simp [stepStack, q3, lb, hm2]
                    rw [hstep, Option.some.injEq] at hs; exact hs.symm
                  rw [hs']
                  have ⟨hw1L, ht1L⟩ := validL_pushLOne hw1 ht1
                  have ⟨hw2L, ht2L⟩ := validL_pushLOne hw1L ht1L
                  have hwR_tail : checkWordStackWindows guardSpec.winOkR ((.R1, rd) :: rrest) = true := winR_tail (winR_tail hwR)
                  have htR_tail := tailR_tail_all (.R0, 0) ((.R1, rd) :: rrest) htR1
                  have hwR_s : checkWordStackWindows guardSpec.winOkR ((.R1, rd + 1) :: rrest) = true := by
                    cases rrest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; rw [win_cons_iff] at hwR_tail ⊢; refine ⟨?_, hwR_tail.2⟩; cases tg <;> simp [guardSpec] at hwR_tail ⊢
                  have htR_s : checkWordStackTail guardSpec.tailOkR ((.R1, rd + 1) :: rrest) = true := by
                    cases rrest with | nil => rfl | cons _ _ => exact htR_tail
                  have htr := transBR1_R_sound (pushLOne (pushLOne lb)) (rd + 1) rrest hw2L ht2L hwR_s htR_s
                  rcases htr with ⟨hv', hn_tr, ⟨wrR_tr, huR_tr, hwr_tr, hqB_le, hrd_le⟩, hf_tr, hm_tr⟩
                  have hpre_ms : multiStep tm509 (evalStackCfg ⟨.mER, L, (.R1, d) :: (.R0, 0) :: (.R1, rd) :: rrest⟩) (3 * q3 + 4) =
                      some (encGuardedHalf specL (pushLOne (pushLOne lb)) {{1}}> encGuardedHalf specR ((.R1, rd + 1) :: rrest)) := by
                    have h1 := ms_E_ones3 q3 (encGuardedHalf specL L) (lb1 (lb1 (lb0 (encGuardedHalf specR ((.R1, rd) :: rrest)))))
                    have h2 := step_E_11_0_R1 ((([0, 0, 1] : List (Fin 2)) ^ q3) +> encGuardedHalf specL L) (encGuardedHalf specR ((.R1, rd) :: rrest))
                    have hr1s : lb1 (encGuardedHalf specR ((.R1, rd) :: rrest)) = encGuardedHalf specR ((.R1, rd + 1) :: rrest) := by
                      rw [encR_R1, encR_R1, pow_succ_l]; rfl
                    have h12 := ms_add h1 h2
                    have hlp : lb1 (lb1 (([0, 0, 1] : List (Fin 2)) ^ q3 +> encGuardedHalf specL L)) =
                        encGuardedHalf specL (pushLOne (pushLOne lb)) := by
                      rw [encL_pushLOne, encL_pushLOne, show lb = pushL001m q3 L from rfl, encL_pushL001m q3 hwL htL]
                    rw [hr1s, hlp] at h12
                    simpa [evalStackCfg, encR_R1, hpow, append_assoc_lb, encR_R0, pow_one_l, ListBlank.append] using h12
                  set mB := (rd + 1 + 1) / 3
                  have hhu_L := hu_trans_pushLOne2_pushL001m mB (rd + 1 + 1) q3 L hwL htL
                  have htr_L_eq : (transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest).L =
                      if (rd + 1 + 1) % 3 == 1 then pushLZero (pushL010m mB (pushLOne (pushLOne lb)))
                      else pushL010m mB (pushLOne (pushLOne lb)) := by
                    dsimp only [transBR1]; by_cases h0 : (rd + 1 + 1) % 3 = 0
                    · simp [h0, mB]
                    · by_cases h1 : (rd + 1 + 1) % 3 = 1
                      · simp [h1, mB]
                      · simp [h1, mB]
                  rcases hhu_L with ⟨rdL, wrL, pL, huL, hrdL, hwrL, hltL⟩
                  rw [← htr_L_eq] at huL hltL
                  set n_tr := if (rd + 1 + 1) % 3 = 0 then 3 * ((rd + 1 + 1) / 3) else if (rd + 1 + 1) % 3 = 1 then 3 * ((rd + 1 + 1) / 3) + 1 else 3 * ((rd + 1 + 1) / 3) + 5
                  have huR_tr' : HalfUpdate specR ((.R1, rd) :: rrest) (transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest).R (rd + 1) wrR_tr false := by
                    obtain ⟨u, v, rest', hu_eq, hv_eq, hlen_u, hlen_v, hp_eq⟩ | ⟨u, v, t, d₁, d₂, rest', hu_eq, hv_eq, hlen_u, hdiff, hlen_v, hp_eq⟩ := huR_tr
                    · cases u with
                      | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hlen_u
                      | cons f u' =>
                        injection hu_eq with hf hu'; subst hf
                        have hu'0 : u' = [] := by
                          cases u' with
                          | nil => rfl
                          | cons x xs =>
                            have hpos : 0 < guardedStackBitLen specR (x :: xs) := by
                              rcases x with ⟨tx, dx⟩; cases tx <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                            have hl2 : guardedStackBitLen specR ((.R1, rd + 1) :: x :: xs) = rd + 2 + guardedStackBitLen specR (x :: xs) := by
                              rw [guardedStackBitLen_cons]; simp [guardedFrameBitLen, specR]
                            rw [hl2] at hlen_u; omega
                        subst hu'0
                        exact Or.inl ⟨[(.R1, rd)], v, rest', by simp [hu'], hv_eq, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], hlen_v, hp_eq⟩
                    · cases u with
                      | nil =>
                        injection hu_eq with hf hrest'; cases hf
                        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] at hdiff; omega
                      | cons f u' =>
                        injection hu_eq with hf hu'; subst hf
                        have hu'0 : u' = [] := by
                          cases u' with
                          | nil => rfl
                          | cons x xs =>
                            have hpos : 0 < guardedStackBitLen specR (x :: xs) := by
                              rcases x with ⟨tx, dx⟩; cases tx <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                            have hl2 : guardedStackBitLen specR ((.R1, rd + 1) :: x :: xs) = rd + 2 + guardedStackBitLen specR (x :: xs) := by
                              rw [guardedStackBitLen_cons]; simp [guardedFrameBitLen, specR]
                            rw [hl2] at hdiff; omega
                        subst hu'0
                        exact Or.inr ⟨[(.R1, rd)], v, t, d₁, d₂, rest', by simp [hu'], hv_eq, hlen_u,
                          by have : guardedStackBitLen specR [(.R1, rd + 1)] = rd + 2 := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                             have : guardedStackBitLen specR [(.R1, rd)] = rd + 1 := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                             omega, hlen_v, hp_eq⟩
                  have huR_full := half_cons_left_s specR (.R1, d) (half_cons_left_s specR (.R0, 0) huR_tr')
                  refine ⟨hv', 3 * q3 + 4 + n_tr, ?_, (fun _ hnl => (msDir_prepend hpre_ms ⟨hn_tr, hm_tr, hf_tr hnl⟩).2.2), (fun h => by cases h), ms_add hpre_ms hm_tr⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add]
                  have hrdR_eq : (rd + 1) + guardedFrameBitLen specR (.R0, 0) + guardedFrameBitLen specR (.R1, d) = 3 * q3 + rd + 4 := by
                    simp [guardedFrameBitLen, specR]; omega
                  refine ⟨by omega, rdL, wrL, 3 * q3 + rd + 4, wrR_tr, pL, false, huL,
                    by simpa [hrdR_eq] using huR_full,
                    by omega, by omega, by simp, ?_, (fun _ => Or.inl hltL), by simp⟩
                  · intro heq; cases hmr : modeIsRight (transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest).mode
                    · rw [hmr] at heq; cases heq
                    · exact ⟨Or.inr (le_of_lt hltL), rfl⟩
                · have hnoR0 : ∀ rd rrest, rest ≠ (.R0, 0) :: (.R1, rd) :: rrest := fun rd rrest hr => hR0 ⟨rd, rrest, hr⟩
                  have hstep : stepStack ⟨.mER, L, (.R1, d) :: rest⟩ = some ⟨.mBR, pushLZero (pushLOne lb), rest⟩ := by
                    cases rest with | nil => simp [stepStack, q3, lb, hm2] | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
                      | R1 | R01 => simp [stepStack, q3, lb, hm2]
                      | R0 => cases gs with
                        | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htR
                        | cons h hs2 => rcases h with ⟨th, dh⟩; cases th with
                          | R0 | R01 => dsimp only [List.tail] at hwR1; rw [win_cons_iff] at hwR1; simp [guardSpec] at hwR1
                          | R1 => have h0d : dg = 0 := (validR_R0_inv hwR1 htR1).1; subst h0d; exact absurd rfl (hnoR0 dh hs2)
                  rw [hstep, Option.some.injEq] at hs; subst hs
                  have ⟨hw1L, ht1L⟩ := validL_pushLOne hw1 ht1
                  have ⟨hwZ, htZ⟩ := validL_pushLZero hw1L ht1L
                  obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hblL⟩ := hu_pushLZero_pushLOne_pushL001m q3 L hwL htL
                  refine ⟨valid_mk hwZ hwR1 htZ htR1, 3 * q3 + 2, ?_, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
                  · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                    exact ⟨by omega, rdL, wrL, d + 1, 0, pL, false, huL,
                      by simpa [guardedFrameBitLen, specR] using half_pop_one specR (.R1, d) rest,
                      by omega, by omega, by simp, (by dsimp only [lb]; exact fun _ => ⟨Or.inr (le_of_lt hblL), rfl⟩), (fun _ => Or.inl hblL), by simp⟩
                  · simp only [evalStackCfg, encR_R1, hpow, append_assoc_lb, ListBlank.append]; dsimp only [lb]; rw [encL_pushLZero hw1L ht1L, encL_pushLOne, encL_pushL001m q3 hwL htL]
                    exact ms_add (ms_E_ones3 q3 (encGuardedHalf specL L) (lb1 (lb1 (encGuardedHalf specR rest)))) (step_E_11_B_other ((([0, 0, 1] : List (Fin 2)) ^ q3) +> encGuardedHalf specL L) (encGuardedHalf specR rest))
  | mDL =>
      cases L with
      | nil =>
            simp only [stepStack, Option.some.injEq] at hs; subst hs
            have ⟨hw1, ht1⟩ := validR_pushROnesSucc 1 hwR htR
            obtain ⟨wrR, huR, hwrR, hleR⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
            rw [bitlen_pushROnesSucc] at hwrR
            have hrun : MSDir (evalStackCfg ⟨.mDL, [], R⟩) (evalStackCfg ⟨.mBR, [(.L1, 0)], pushROnesSucc 1 R⟩) 3 Dir.right := by
              simp only [evalStackCfg, encL_nil, encL_L1, encR_pushROnesSucc]
              have hz3 := step_D_000_dir default (encGuardedHalf specR R)
              simpa [pow_one_l, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, zero_cons_default_lb, ListBlank.append] using hz3
            refine ⟨valid_mk rfl hw1 rfl ht1, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
            rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
            exact ⟨by decide, 0, 1, 0, wrR, false, false, Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, huR,
            by decide, by omega, by simp, by simp, by simp, by simp⟩
      | cons f rest =>
            rcases f with ⟨t, d⟩; cases t with
            | L1 =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have hw1 := winL_tail hwL; have ht1 := tailL_tail_all (.L1, d) rest htL
              have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc d hwR htR
              obtain ⟨wrR, huR, hwrR, hleR⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc d (push_or_grow_refl specR R))
              rw [bitlen_pushROnesSucc] at hwrR
              refine ⟨valid_mk hw1 hw1R ht1 ht1R, d + 1, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_⟩
              · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                exact ⟨by omega, d + 1, 0, 0, wrR, false, false,
                  by simpa [guardedFrameBitLen, specL] using half_pop_one specL (.L1, d) rest, huR,
                  by omega, by omega, by simp, by simp [hleR], by simp, by simp⟩
              · simp only [evalStackCfg, encL_L1, encR_pushROnesSucc]; exact ms_D_ones (d + 1) _ _
            | L0 =>
              have hw1 : checkWordStackWindows guardSpec.winOkL rest = true := winL_tail hwL; have ht1 := tailL_tail (by intro hnil; subst hnil; simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htL) htL
              match d with
              | 0 =>
                  obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
                  · simp only [stepStack, Option.some.injEq] at hs; subst hs
                    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
                    have hw2 : checkWordStackWindows guardSpec.winOkL r2 = true := winL_tail hw1; have ht2 := tailL_tail_all (.L1, k + 1) r2 ht1
                    have ⟨hwP, htP⟩ := validL_popLBit hw1 ht1
                    have ⟨hwZ, htZ⟩ := validL_pushLZero hwP htP
                    have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 0 hwR htR
                    have hblZ : guardedStackBitLen specL (pushLZero (popLBit ((.L1, k + 1) :: r2))) + 1 = guardedStackBitLen specL ((.L0, 0) :: (.L1, k + 1) :: r2) := by
                      have ⟨_, _, _, _, _, _, _, hne⟩ := hu_pushLZero (popLBit ((.L1, k + 1) :: r2)) hwP htP
                      have h1 := hne (by simp [popLBit])
                      simp [popLBit, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at h1 ⊢; omega
                    have hhu : ∃ rdL wrL pL, HalfUpdate specL ((.L0, 0) :: (.L1, k + 1) :: r2) (pushLZero (popLBit ((.L1, k + 1) :: r2))) rdL wrL pL ∧ rdL ≤ 5 ∧ wrL ≤ 4 := by
                      cases k with
                      | succ k' =>
                          exact ⟨2, 1, true, Or.inr ⟨[(.L0, 0)], [(.L0, 0)], .L1, k' + 2, k' + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide⟩
                      | zero =>
                          cases r2 with
                          | nil => exact ⟨3, 2, false, Or.inl ⟨[(.L0, 0), (.L1, 1)], [(.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                          | cons f3 r3 => rcases f3 with ⟨t3, d3⟩; cases t3 with
                            | L1 => rw [win_cons_iff] at hw1; simp [guardSpec] at hw1
                            | L01 => exact ⟨3, 2, false, Or.inr ⟨[(.L0, 0), (.L1, 1)], [], .L01, d3, d3 + 1, r3, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d3 + 1 < d3) by omega]⟩, by decide, by decide⟩
                            | L001 => exact ⟨3, 2, false, Or.inl ⟨[(.L0, 0), (.L1, 1)], [(.L01, 0)], (.L001, d3) :: r3, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                            | L0 => cases d3 with
                              | succ d3' => exact ⟨3, 2, false, Or.inl ⟨[(.L0, 0), (.L1, 1)], [(.L01, 0)], (.L0, d3' + 1) :: r3, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                              | zero => cases r3 with
                                | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht2
                                | cons f4 r4 => rcases f4 with ⟨t4, d4⟩; cases t4 with
                                  | L1 =>
                                      obtain ⟨_, r4', heq, hd4⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ := validL_L0_inv hw2 ht2
                                      · injection heq with hf hr4; injection hf with _ hd; subst hd; subst hr4
                                        obtain ⟨m4, rfl⟩ := Nat.exists_eq_add_of_le' hd4
                                        exact ⟨5, 4, decide (m4 < m4 + 1 ∧ 2 ≤ m4 + 1), Or.inr ⟨[(.L0, 0), (.L1, 1), (.L0, 0)], [(.L01, 1)], .L1, m4 + 1, m4, r4, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, by decide, by decide⟩
                                      all_goals cases heq
                                  | L0 => exact ⟨3, 2, false, Or.inl ⟨[(.L0, 0), (.L1, 1)], [(.L01, 0)], (.L0, 0) :: (.L0, d4) :: r4, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                                  | L01 => exact ⟨3, 2, false, Or.inl ⟨[(.L0, 0), (.L1, 1)], [(.L01, 0)], (.L0, 0) :: (.L01, d4) :: r4, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                                  | L001 => exact ⟨3, 2, false, Or.inl ⟨[(.L0, 0), (.L1, 1)], [(.L01, 0)], (.L0, 0) :: (.L001, d4) :: r4, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide⟩
                    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hhu
                    obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROne (push_or_grow_refl specR R))
                    rw [pushROne, bitlen_pushROnesSucc] at hwrR
                    have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, 0) :: (.L1, k + 1) :: r2, R⟩)
                        (evalStackCfg ⟨.mER, pushLZero (popLBit ((.L1, k + 1) :: r2)), pushROne R⟩) 2 Dir.right := by
                      have hpop : encGuardedHalf specL (popLBit ((.L1, k + 1) :: r2)) = (([1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL r2 := by
                        rw [encL_popLBit hw1 ht1, encL_L1, pow_succ_l, append_assoc_lb]; simp only [ListBlank.append, ListBlank.tail_cons]
                      simp only [evalStackCfg, encL_L0, encR_pushROne, encL_pushLZero hwP htP, hpop, encL_L1]
                      rw [show ([1] : List (Fin 2)) ^ (k + 1 + 1) = [1] ++ ([1] : List (Fin 2)) ^ (k + 1) from pow_succ_l _ _, append_assoc_lb]
                      simpa [show ([0] : List (Fin 2)) ^ (0 + 1) = [0] by rfl, ListBlank.append] using
                        step_D_01_R1_dir ((([1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL r2) (encGuardedHalf specR R)
                    refine ⟨valid_mk hwZ hw1R htZ ht1R, 2, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                    rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                    exact ⟨by decide, rdL, wrL, 0, wrR, pL, false, huL, huR, by omega, by omega, by simp, by simp,
                      (fun _ => Or.inr ⟨trivial, trivial, by rw [pushROne, bitlen_pushROnesSucc]; omega⟩), by simp⟩
                  · simp only [stepStack, Option.some.injEq] at hs; subst hs
                    have hw2 : checkWordStackWindows guardSpec.winOkL ((.L1, d3) :: r3) = true := winL_tail hw1; have ht2 := tailL_tail_all (.L01, 1) ((.L1, d3) :: r3) ht1
                    have ⟨hw2r, ht2r⟩ := validR_pushROnesSucc 2 hwR htR
                    have ⟨hwzr, htzr⟩ := validR_pushRZero_of_R1_or_nil (by cases R with | nil => exact Or.inr ⟨2, [], rfl⟩ | cons f _ => rcases f with ⟨tf, df⟩; cases tf <;> [exact Or.inr ⟨2, _, rfl⟩; exact Or.inr ⟨df + 3, _, rfl⟩; exact Or.inr ⟨2, _, rfl⟩]) hw2r ht2r
                    have hR_eq : pushRZero (pushROnesSucc 2 R) = (.R0, 0) :: pushROnesSucc 2 R := by
                      cases R with | nil => rfl | cons f _ => rcases f with ⟨tf, df⟩; cases tf <;> rfl
                    have hR_enc : encGuardedHalf specR (pushRZero (pushROnesSucc 2 R)) = lb0 (lb1 (lb1 (lb1 (encGuardedHalf specR R)))) := by
                      rw [hR_eq, encR_R0, pow_one_l, ListBlank.append, encR_pushROnesSucc]; rfl
                    have hpg_r : IsPrependOrGrowHead specR R (pushRZero (pushROnesSucc 2 R)) := by
                      rw [hR_eq]; exact push_or_grow_cons specR (.R0, 0) (pg_pushROnesSucc 2 (push_or_grow_refl specR R))
                    obtain ⟨wrR, huR, hwrR, hleR⟩ := halfUpdate_of_prepend_or_grow specR hpg_r
                    have hbl_r : guardedStackBitLen specR (pushRZero (pushROnesSucc 2 R)) = guardedStackBitLen specR R + 4 := by
                      rw [hR_eq, guardedStackBitLen_cons, bitlen_pushROnesSucc]; simp [guardedFrameBitLen, specR]; omega
                    rw [hbl_r] at hwrR
                    have hrun : (evalStackCfg ⟨.mDL, (.L0, 0) :: (.L01, 1) :: (.L1, d3) :: r3, R⟩) [tm509]⊢^{4}
                        evalStackCfg ⟨.mDL, (.L1, d3 + 1) :: r3, pushRZero (pushROnesSucc 2 R)⟩ := by
                      simp only [evalStackCfg, encL_L0, encL_L01, encL_L1, hR_enc, show ([0, 1] : List (Fin 2)) ^ (1 + 1) = [0, 1, 0, 1] by rfl, ListBlank.append]
                      have h1 := step_D_00 (lb1 (lb0 (lb1 ((([1] : List (Fin 2)) ^ (d3 + 1)) +> encGuardedHalf specL r3)))) (encGuardedHalf specR R)
                      have h2 := step_mAL_1 (lb0 (lb1 ((([1] : List (Fin 2)) ^ (d3 + 1)) +> encGuardedHalf specL r3))) (lb1 (lb1 (encGuardedHalf specR R)))
                      have h3 := step_C_0 (lb1 ((([1] : List (Fin 2)) ^ (d3 + 1)) +> encGuardedHalf specL r3)) (lb1 (lb1 (lb1 (encGuardedHalf specR R))))
                      simpa [show ([0] : List (Fin 2)) ^ (0 + 1) = [0] by rfl, pow_succ_l, append_assoc_lb, ListBlank.append] using ms_add (ms_add h1 h2) h3
                    refine ⟨valid_mk (by cases r3 with | nil => rfl | cons _ _ => rw [win_cons_iff] at hw2 ⊢; exact ⟨by simp [guardSpec] at *; exact hw2.1, hw2.2⟩) hwzr (by cases r3 with | nil => rfl | cons _ _ => exact ht2) htzr, 4, ?_, (fun h => by cases h), (fun _ h => by cases h), by simpa [pushL01, finishC] using hrun⟩
                    rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight, pushL01, finishC]
                    exact ⟨by decide, 5, 1, 0, wrR, false, false,
                      Or.inr ⟨[(.L0, 0), (.L01, 1)], [], .L1, d3, d3 + 1, r3, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d3 + 1 < d3) by omega]⟩,
                      huR, by decide, by omega, by simp, (by simp [hleR]), by simp, by simp⟩
                  · cases d2 with
                    | zero =>
                        simp only [stepStack, Option.some.injEq] at hs; subst hs
                        have hw2 : checkWordStackWindows guardSpec.winOkL r2 = true := winL_tail hw1; have ht2 := tailL_tail_all (.L001, 0) r2 ht1
                        have ⟨hw1L, ht1L⟩ := validL_pushLOne hw2 ht2
                        have ⟨hw2L, ht2L⟩ := validL_pushLOne hw1L ht1L
                        have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                        obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                        rw [bitlen_pushROnesSucc] at hwrR
                        have hnotL1 : ∀ x xs, r2 = x :: xs → x.1 ≠ .L1 := by
                          rintro ⟨tx, dx⟩ xs rfl; cases tx with | L1 => rw [win_cons_iff] at hw1; simp [guardSpec] at hw1 | L0 | L01 | L001 => simp
                        have huL : HalfUpdate specL ((.L0, 0) :: (.L001, 0) :: r2) (pushLOne (pushLOne r2)) 4 2 false := by
                          cases r2 with
                          | nil => exact Or.inl ⟨[(.L0, 0), (.L001, 0)], [(.L1, 1)], [], rfl, rfl, by decide, rfl, rfl⟩
                          | cons x xs => have hne := hnotL1 x xs rfl; rcases x with ⟨tx, dx⟩; cases tx with
                              | L1 => exact absurd rfl hne
                              | L0 => exact Or.inl ⟨[(.L0, 0), (.L001, 0)], [(.L1, 1)], (.L0, dx) :: xs, rfl, rfl, by decide, rfl, rfl⟩
                              | L01 => exact Or.inl ⟨[(.L0, 0), (.L001, 0)], [(.L1, 1)], (.L01, dx) :: xs, rfl, rfl, by decide, rfl, rfl⟩
                              | L001 => exact Or.inl ⟨[(.L0, 0), (.L001, 0)], [(.L1, 1)], (.L001, dx) :: xs, rfl, rfl, by decide, rfl, rfl⟩
                        have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, 0) :: (.L001, 0) :: r2, R⟩)
                            (evalStackCfg ⟨.mBR, pushLOne (pushLOne r2), pushROnesSucc 1 R⟩) 3 Dir.right := by
                          simp only [evalStackCfg, encL_L0, encL_L001, encL_pushLOne, encR_pushROnesSucc]
                          simpa [show ([0] : List (Fin 2)) ^ (0 + 1) = [0] by rfl, show ([0, 0, 1] : List (Fin 2)) ^ (0 + 1) = [0, 0, 1] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_000_dir (lb1 (encGuardedHalf specL r2)) (encGuardedHalf specR R)
                        refine ⟨valid_mk hw2L hw1R ht2L ht1R, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                        rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                        exact ⟨by decide, 4, 2, 0, wrR, false, false, huL, huR, by decide, by omega, by simp, by simp, by simp, by simp⟩
                    | succ ld =>
                        simp only [stepStack, Option.some.injEq] at hs; subst hs
                        have hw2 : checkWordStackWindows guardSpec.winOkL ((.L001, ld) :: r2) = true := winL_change_L001 (ld + 1) ld r2 hw1
                        have ht2 : checkWordStackTail guardSpec.tailOkL ((.L001, ld) :: r2) = true := by cases r2 with | nil => rfl | cons _ _ => exact ht1
                        have ⟨hw1L, ht1L⟩ := validL_pushLOne hw2 ht2
                        have ⟨hw2L, ht2L⟩ := validL_pushLOne hw1L ht1L
                        have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                        obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                        rw [bitlen_pushROnesSucc] at hwrR
                        have huL : HalfUpdate specL ((.L0, 0) :: (.L001, ld + 1) :: r2) (pushLOne (pushLOne ((.L001, ld) :: r2))) 4 2 (decide (ld < ld + 1 ∧ 2 ≤ ld + 1)) :=
                          Or.inr ⟨[(.L0, 0)], [(.L1, 1)], .L001, ld + 1, ld, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                        have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, 0) :: (.L001, ld + 1) :: r2, R⟩)
                            (evalStackCfg ⟨.mBR, pushLOne (pushLOne ((.L001, ld) :: r2)), pushROnesSucc 1 R⟩) 3 Dir.right := by
                          simp only [evalStackCfg, encL_L0, encL_L001, encL_pushLOne, encR_pushROnesSucc]
                          rw [show ([0, 0, 1] : List (Fin 2)) ^ (ld + 1 + 1) = [0, 0, 1] ++ ([0, 0, 1] : List (Fin 2)) ^ (ld + 1) from pow_succ_l _ _, append_assoc_lb]
                          simpa [show ([0] : List (Fin 2)) ^ (0 + 1) = [0] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_000_dir (lb1 (([0, 0, 1] : List (Fin 2)) ^ (ld + 1) +> encGuardedHalf specL r2)) (encGuardedHalf specR R)
                        refine ⟨valid_mk hw2L hw1R ht2L ht1R, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                        rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                        refine ⟨by decide, 4, 2, 0, wrR, decide (ld < ld + 1 ∧ 2 ≤ ld + 1), false, huL, huR, by decide, by omega, by simp, by simp, ?_, by simp⟩
                        intro _; right; refine ⟨trivial, trivial, ?_⟩
                        rw [bitlen_pushROnesSucc]; simp [pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              | 1 =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                  obtain ⟨wrR, huR, hwrR, hleR⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                  rw [bitlen_pushROnesSucc] at hwrR
                  refine ⟨valid_mk hw1 hw1R ht1 ht1R, 2, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_⟩
                  · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                    exact ⟨by decide, 2, 0, 0, wrR, false, false,
                      by simpa [guardedFrameBitLen, specL] using half_pop_one specL (.L0, 1) rest, huR,
                      by decide, by omega, by simp, (by simp [hleR]), by simp, by simp⟩
                  · simp only [evalStackCfg, encL_L0, encR_pushROnesSucc]
                    simpa [show ([0] : List (Fin 2)) ^ (1 + 1) = [0, 0] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_00 (encGuardedHalf specL rest) (encGuardedHalf specR R)
              | 2 =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have ⟨hw1L, ht1L⟩ := validL_pushLOne hw1 ht1
                  have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                  obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                  rw [bitlen_pushROnesSucc] at hwrR
                  have huL : HalfUpdate specL ((.L0, 2) :: rest) (pushLOne rest) 3 1 false := by
                    obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
                    · exact Or.inr ⟨[(.L0, 2)], [], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩
                    · exact Or.inl ⟨[(.L0, 2)], [(.L1, 0)], (.L01, 1) :: (.L1, d3) :: r3, rfl, rfl, by decide, rfl, rfl⟩
                    · exact Or.inl ⟨[(.L0, 2)], [(.L1, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, rfl, rfl⟩
                  have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, 2) :: rest, R⟩) (evalStackCfg ⟨.mBR, pushLOne rest, pushROnesSucc 1 R⟩) 3 Dir.right := by
                    simp only [evalStackCfg, encL_L0, encL_pushLOne, encR_pushROnesSucc]
                    simpa [show ([0] : List (Fin 2)) ^ (2 + 1) = [0, 0, 0] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_000_dir (encGuardedHalf specL rest) (encGuardedHalf specR R)
                  refine ⟨valid_mk hw1L hw1R ht1L ht1R, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by decide, 3, 1, 0, wrR, false, false, huL, huR, by decide, by omega, by simp, by simp, by simp, by simp⟩
              | 3 =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have ⟨hwZ, htZ⟩ := validL_pushLZero hw1 ht1
                  have ⟨hw1L, ht1L⟩ := validL_pushLOne hwZ htZ
                  have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                  obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                  rw [bitlen_pushROnesSucc] at hwrR
                  have hL_eq : pushLOne (pushLZero rest) = [(.L1, 0), (.L0, 0)] ++ rest := by
                    obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
                    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2; rfl
                    · rfl
                    · rfl
                  have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, 3) :: rest, R⟩) (evalStackCfg ⟨.mBR, pushLOne (pushLZero rest), pushROnesSucc 1 R⟩) 3 Dir.right := by
                    simp only [evalStackCfg, encL_L0, encL_pushLOne, encL_pushLZero hw1 ht1, encR_pushROnesSucc]
                    simpa [show ([0] : List (Fin 2)) ^ (3 + 1) = [0, 0, 0, 0] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_000_dir ((0 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)
                  refine ⟨valid_mk hw1L hw1R ht1L ht1R, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by decide, 4, 2, 0, wrR, false, false,
                    by rw [hL_eq]; exact Or.inl ⟨[(.L0, 3)], [(.L1, 0), (.L0, 0)], rest, rfl, rfl, by decide, by decide, rfl⟩,
                    huR, by decide, by omega, by simp, by simp, by simp, by simp⟩
              | 4 =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have ⟨hwZ1, htZ1⟩ := validL_pushLZero hw1 ht1
                  have ⟨hwZ2, htZ2⟩ := validL_pushLZero hwZ1 htZ1
                  have ⟨hw1L, ht1L⟩ := validL_pushLOne hwZ2 htZ2
                  have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                  obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                  rw [bitlen_pushROnesSucc] at hwrR
                  have hL_eq : pushLOne (pushLZero (pushLZero rest)) = [(.L1, 0), (.L0, 1)] ++ rest := by
                    obtain ⟨d2, r2, rfl, hd2⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
                    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2; rfl
                    · rfl
                    · rfl
                  have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, 4) :: rest, R⟩) (evalStackCfg ⟨.mBR, pushLOne (pushLZero (pushLZero rest)), pushROnesSucc 1 R⟩) 3 Dir.right := by
                    simp only [evalStackCfg, encL_L0, encL_pushLOne, encL_pushLZero hwZ1 htZ1, encL_pushLZero hw1 ht1, encR_pushROnesSucc]
                    simpa [show ([0] : List (Fin 2)) ^ (4 + 1) = [0, 0, 0, 0, 0] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_000_dir ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)
                  refine ⟨valid_mk hw1L hw1R ht1L ht1R, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by decide, 5, 3, 0, wrR, false, false,
                    by rw [hL_eq]; exact Or.inl ⟨[(.L0, 4)], [(.L1, 0), (.L0, 1)], rest, rfl, rfl, by decide, by decide, rfl⟩,
                    huR, by decide, by omega, by simp, by simp, by simp, by simp⟩
              | d' + 5 =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have hwc : checkWordStackWindows guardSpec.winOkL ((.L0, d' + 2) :: rest) = true := winL_change_L0 (d' + 5) (d' + 2) rest hwL
                  have htc : checkWordStackTail guardSpec.tailOkL ((.L0, d' + 2) :: rest) = true := by cases rest with | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htL | cons _ _ => exact htL
                  have ⟨hw1L, ht1L⟩ := validL_pushLOne hwc htc
                  have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 1 hwR htR
                  obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROnesSucc 1 (push_or_grow_refl specR R))
                  rw [bitlen_pushROnesSucc] at hwrR
                  have hrun : MSDir (evalStackCfg ⟨.mDL, (.L0, d' + 5) :: rest, R⟩) (evalStackCfg ⟨.mBR, pushLOne ((.L0, d' + 2) :: rest), pushROnesSucc 1 R⟩) 3 Dir.right := by
                    simp only [evalStackCfg, encL_L0, encL_pushLOne, encR_pushROnesSucc]
                    rw [show d' + 5 + 1 = 3 + (d' + 2 + 1) by omega, pow_add_l, append_assoc_lb]
                    simpa [show ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] by rfl, show ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] by rfl, ListBlank.append] using step_D_000_dir ((([0] : List (Fin 2)) ^ (d' + 2 + 1)) +> encGuardedHalf specL rest) (encGuardedHalf specR R)
                  refine ⟨valid_mk hw1L hw1R ht1L ht1R, 3, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                  rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  refine ⟨by decide, 3, 1, 0, wrR, true, false,
                    Or.inr ⟨[], [(.L1, 0)], .L0, d' + 5, d' + 2, rest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩,
                    huR, by decide, by omega, by simp, by simp, ?_, by simp⟩
                  intro _; right; refine ⟨trivial, trivial, ?_⟩
                  rw [bitlen_pushROnesSucc]; simp [pushLOne, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            | L01 =>
              have hw1 : checkWordStackWindows guardSpec.winOkL rest = true := winL_tail hwL; have ht1 := tailL_tail_all (.L01, d) rest htL
              by_cases hR1 : isR1Head R = true
              · have hstepR1 : ∃ dr rrest, R = (.R1, dr) :: rrest := by
                  cases R with | nil => simp [isR1Head] at hR1 | cons g rs => rcases g with ⟨tg, dg⟩; cases tg with
                    | R1 => exact ⟨dg, rs, rfl⟩ | R0 | R01 => simp [isR1Head] at hR1
                have ⟨hw1R, ht1R⟩ := validR_pushROnesSucc 0 hwR htR
                obtain ⟨wrR, huR, hwrR, _⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushROne (push_or_grow_refl specR R))
                rw [pushROne, bitlen_pushROnesSucc] at hwrR
                match d with
                | 0 =>
                    simp only [stepStack, hR1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                    have ⟨hwZ, htZ⟩ := validL_pushLZero hw1 ht1
                    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hnil, hne⟩ := hu_pushLZero rest hw1 ht1
                    have hblL : guardedStackBitLen specL (pushLZero rest) ≤ guardedStackBitLen specL rest + 1 := by
                      cases rest with | nil => simp [pushLZero, guardedStackBitLen_nil, guardedStackBitLen_cons] | cons _ _ => rw [hne (by simp)]
                    have hrun : MSDir (evalStackCfg ⟨.mDL, (.L01, 0) :: rest, R⟩) (evalStackCfg ⟨.mER, pushLZero rest, pushROne R⟩) 2 Dir.right := by
                      simp only [evalStackCfg, encL_L01, encL_pushLZero hw1 ht1, encR_pushROne]
                      exact step_D_01_R1_dir (encGuardedHalf specL rest) (encGuardedHalf specR R)
                    refine ⟨valid_mk hwZ hw1R htZ ht1R, 2, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                    rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                    refine ⟨by decide, rdL + 2, wrL, 0, wrR, pL, false,
                      by simpa [guardedFrameBitLen, specL] using half_cons_left_s specL (.L01, 0) huL,
                      huR, by omega, by omega, by simp, by simp, ?_, by simp⟩
                    intro hp; right; refine ⟨trivial, trivial, ?_⟩
                    have hr1 : guardedStackBitLen specR (pushROne R) = guardedStackBitLen specR R + 1 := by rw [pushROne, bitlen_pushROnesSucc]
                    have hl1 : guardedStackBitLen specL ((.L01, 0) :: rest) = 2 + guardedStackBitLen specL rest := by rw [guardedStackBitLen_cons]; rfl
                    cases rest with
                    | nil => have := (hnil rfl).2.2; rw [this] at hp; cases hp
                    | cons _ _ => have he := hne (by simp); omega
                | d' + 1 =>
                    simp only [stepStack, hR1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                    have ⟨hw01, ht01⟩ := validL_pushL01 d' hw1 ht1
                    have ⟨hwZ, htZ⟩ := validL_pushLZero hw01 ht01
                    have hnot_0L1 : ∀ d3 r3, rest ≠ (.L0, 0) :: (.L1, d3) :: r3 := by
                      intro d3 r3 hr; subst hr; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                    have hhu : ∃ rdL wrL pL, HalfUpdate specL ((.L01, d' + 1) :: rest) (pushLZero (pushL01 d' rest)) rdL wrL pL ∧ rdL ≤ 6 ∧ wrL ≤ 5 ∧
                        (pL = true → guardedStackBitLen specL ((.L01, d' + 1) :: rest) ≤ guardedStackBitLen specL (pushLZero (pushL01 d' rest)) + 1) := by
                      match d' with
                      | 0 => cases rest with
                        | nil => exact ⟨4, 3, false, Or.inl ⟨[(.L01, 1)], [(.L001, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                          | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                          | L1 => exact ⟨4, 3, false, Or.inr ⟨[(.L01, 1)], [(.L0, 1)], .L1, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, by simp⟩
                          | L001 => exact ⟨4, 3, false, Or.inr ⟨[(.L01, 1)], [], .L001, d2, d2 + 1, r2, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [show ¬(d2 + 1 < d2) by omega]⟩, by decide, by decide, by simp⟩
                          | L0 =>
                              have h01 : pushL01 0 ((.L0, d2) :: r2) = (.L01, 0) :: (.L0, d2) :: r2 := by
                                cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                                  | L1 => exact absurd rfl (hnot_0L1 _ _) | L0 | L01 | L001 => rfl
                              have hz : pushLZero ((.L01, 0) :: (.L0, d2) :: r2) = (.L001, 0) :: (.L0, d2) :: r2 := rfl
                              rw [h01, hz]; exact ⟨4, 3, false, Or.inl ⟨[(.L01, 1)], [(.L001, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                      | 1 => cases rest with
                        | nil => exact ⟨6, 5, false, Or.inl ⟨[(.L01, 2)], [(.L001, 0), (.L01, 0)], [], rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                        | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                          | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                          | L1 => exact ⟨6, 5, false, Or.inl ⟨[(.L01, 2)], [(.L0, 0), (.L01, 1)], (.L1, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                          | L001 => exact ⟨6, 5, false, Or.inl ⟨[(.L01, 2)], [(.L001, 0), (.L01, 0)], (.L001, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                          | L0 =>
                              have h01 : pushL01 1 ((.L0, d2) :: r2) = (.L01, 1) :: (.L0, d2) :: r2 := by
                                cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                                  | L1 => exact absurd rfl (hnot_0L1 _ _) | L0 | L01 | L001 => rfl
                              have hz : pushLZero ((.L01, 1) :: (.L0, d2) :: r2) = (.L001, 0) :: (.L01, 0) :: (.L0, d2) :: r2 := rfl
                              rw [h01, hz]; exact ⟨6, 5, false, Or.inl ⟨[(.L01, 2)], [(.L001, 0), (.L01, 0)], (.L0, d2) :: r2, rfl, rfl, by decide, by decide, rfl⟩, by decide, by decide, by simp⟩
                      | d'' + 2 =>
                          have hpop : pushLZero (pushL01 (d'' + 2) rest) = (.L001, 0) :: (.L01, d'' + 1) :: rest := by
                            cases rest with | nil => rfl | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 with
                              | L01 => rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                              | L1 | L001 => rfl
                              | L0 =>
                                  have h01 : pushL01 (d'' + 2) ((.L0, d2) :: r2) = (.L01, d'' + 2) :: (.L0, d2) :: r2 := by
                                    cases d2 with | succ _ => rfl | zero => cases r2 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with
                                      | L1 => exact absurd rfl (hnot_0L1 _ _) | L0 | L01 | L001 => rfl
                                  rw [h01]; rfl
                          rw [hpop]
                          refine ⟨4, 3, true, Or.inr ⟨[], [(.L001, 0)], .L01, d'' + 3, d'' + 1, rest, rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], (decide_eq_true_iff.mpr ⟨by omega, by omega⟩).symm⟩, by decide, by decide, ?_⟩
                          intro _; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                    obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hcons⟩ := hhu
                    have hrun : MSDir (evalStackCfg ⟨.mDL, (.L01, d' + 1) :: rest, R⟩) (evalStackCfg ⟨.mER, pushLZero (pushL01 d' rest), pushROne R⟩) 2 Dir.right := by
                      simp only [evalStackCfg, encL_L01, encL_pushLZero hw01 ht01, encL_pushL01 d' hw1 ht1, encR_pushROne]
                      rw [pow_succ_l, append_assoc_lb]; simp only [ListBlank.append]
                      exact step_D_01_R1_dir ((([0, 1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL rest) (encGuardedHalf specR R)
                    refine ⟨valid_mk hwZ hw1R htZ ht1R, 2, ?_, (fun h => by cases h), (fun _ _ => hrun.2.2), hrun.2.1⟩
                    rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                    refine ⟨by decide, rdL, wrL, 0, wrR, pL, false, huL, huR, by omega, by omega, by simp, by simp, ?_, by simp⟩
                    intro hp; right; refine ⟨trivial, trivial, ?_⟩
                    have hc := hcons hp; rw [pushROne, bitlen_pushROnesSucc]; omega
              · have hnot1 : isR1Head R = false := by cases hR : isR1Head R <;> [rfl; exact absurd hR hR1]
                have hstep : stepStack ⟨.mDL, (.L01, d) :: rest, R⟩ = some ⟨.mDL, rest, pushR01 d R⟩ := by simp [stepStack, hnot1]
                rw [hstep, Option.some.injEq] at hs; subst hs
                have ⟨hw1R, ht1R⟩ := validR_pushR01 d hwR htR
                obtain ⟨wrR, huR, hwrR, hleR⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR01 d (push_or_grow_refl specR R))
                rw [bitlen_pushR01] at hwrR
                refine ⟨valid_mk hw1 hw1R ht1 ht1R, 6 * (d + 1), ?_, (fun h => by cases h), (fun _ h => by cases h), ?_⟩
                · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by omega, 2 * (d + 1), 0, 0, wrR, false, false,
                    by simpa [guardedFrameBitLen, specL] using half_pop_one specL (.L01, d) rest, huR,
                    by omega, by omega, by simp, (by simp [hleR]), by simp, by simp⟩
                · simp only [evalStackCfg, encL_L01, encR_pushR01 d R]
                  have hr_eq := eq_zero_cons_tail (encR_head_zero_of_not_isR1Head hnot1)
                  simpa [← hr_eq] using ms_D_L01 (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R).tail
            | L001 =>
              have hw1 : checkWordStackWindows guardSpec.winOkL rest = true := winL_tail hwL; have ht1 := tailL_tail_all (.L001, d) rest htL
              set q := (d + 1) / 2
              set rm := pushR6bm q R
              have ⟨hw1R, ht1R⟩ := validR_pushR6bm q hwR htR
              have hbl_rm : guardedStackBitLen specR rm = guardedStackBitLen specR R + 6 * q := bitlen_pushR6bm q R
              by_cases heven : (d + 1) % 2 = 0
              · have hs' : s' = ⟨.mDL, rest, rm⟩ := by
                  have hstep : stepStack ⟨.mDL, (.L001, d) :: rest, R⟩ = some ⟨.mDL, rest, rm⟩ := by
                    simp [stepStack, q, rm, heven]
                  rw [hstep, Option.some.injEq] at hs; exact hs.symm
                rw [hs']
                have hd : d + 1 = 2 * q := by omega
                have hq1 : 1 ≤ q := by omega
                obtain ⟨wrR, huR, hwrR, hleR⟩ := halfUpdate_of_prepend_or_grow specR (pg_pushR6bm q (push_or_grow_refl specR R))
                rw [hbl_rm] at hwrR
                refine ⟨valid_mk hw1 hw1R ht1 ht1R, 10 * q, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_⟩
                · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
                  exact ⟨by omega, 3 * (d + 1), 0, 0, wrR, false, false,
                    by simpa [guardedFrameBitLen, specL] using half_pop_one specL (.L001, d) rest, huR,
                    by omega, by omega, by simp, (fun _ => ⟨Or.inr hleR, rfl⟩), by simp, by simp⟩
                · simp only [evalStackCfg, encL_L001, hd]; dsimp only [rm]; rw [encR_pushR6bm q R]; exact ms_D_001_pairs q _ _
              · have hd : d = 2 * q := by omega
                have hs' : s' = finishC rest (pushROnesSucc 2 rm) := by
                  have hmod : ((d + 1) % 2 == 0) = false := by simp [heven]
                  have hstep : stepStack ⟨.mDL, (.L001, d) :: rest, R⟩ = some (finishC rest (pushROnesSucc 2 rm)) := by
                    simp [stepStack, q, rm, hmod]
                  rw [hstep, Option.some.injEq] at hs; exact hs.symm
                rw [hs']
                have hno1 : ∀ d2 r2, rest ≠ (.L1, d2) :: r2 := by
                  intro d2 r2 hr; subst hr; rw [win_cons_iff] at hwL; simp [guardSpec] at hwL
                have ⟨hw2r, ht2r⟩ := validR_pushROnesSucc 2 hw1R ht1R
                have hR1_rm : ∃ d2 r2, pushROnesSucc 2 rm = (.R1, d2) :: r2 ∧ 1 ≤ d2 ∧ IsPrependOrGrowHead specR R (pushROnesSucc 2 rm) := by
                  have hpg := pg_pushROnesSucc 2 (pg_pushR6bm q (push_or_grow_refl specR R))
                  cases hr : rm with
                  | nil => exact ⟨2, [], rfl, by decide, by rw [← hr]; exact hpg⟩
                  | cons f rs => rcases f with ⟨tf, df⟩; cases tf with
                      | R1 => exact ⟨df + 3, rs, rfl, by omega, by rw [← hr]; exact hpg⟩
                      | R0 => exact ⟨2, (.R0, df) :: rs, rfl, by decide, by rw [← hr]; exact hpg⟩
                      | R01 => exact ⟨2, (.R01, df) :: rs, rfl, by decide, by rw [← hr]; exact hpg⟩
                have hfc := finishC_sound rest (pushROnesSucc 2 rm) R hw1 ht1 hno1 hw2r ht2r (Or.inr hR1_rm)
                rcases hfc with ⟨hv', n', rdL', wrL', pL', hn', huL', hpgR', hrdL', hwrL', hbl', hpeel', hf', ht'⟩
                obtain ⟨wrR', huR', hwrR', hleR'⟩ := halfUpdate_of_prepend_or_grow specR hpgR'
                have hbl_next : guardedStackBitLen specR (pushROnesSucc 2 rm) = guardedStackBitLen specR R + 6 * q + 3 := by
                  rw [bitlen_pushROnesSucc, hbl_rm]
                have hpre : multiStep tm509 (encGuardedHalf specL ((.L001, d) :: rest) <{{3}} encGuardedHalf specR R) (10 * q + 3) =
                    some (encGuardedHalf specL rest <{{2}} encGuardedHalf specR (pushROnesSucc 2 rm)) := by
                  have hp : d + 1 = 2 * q + 1 := by omega
                  rw [encL_L001, hp, pow_add_l, pow_one_l, append_assoc_lb]
                  have h1 := ms_D_001_pairs q (lb0 (lb0 (lb1 (encGuardedHalf specL rest)))) (encGuardedHalf specR R)
                  rw [← encR_pushR6bm q R] at h1
                  have h2 := step_D_001_C (encGuardedHalf specL rest) (encGuardedHalf specR rm)
                  rw [← show ([1] : List (Fin 2)) ^ (2 + 1) +> encGuardedHalf specR rm = lb1 (lb1 (lb1 (encGuardedHalf specR rm))) from rfl, ← encR_pushROnesSucc 2 rm] at h2
                  simpa [ListBlank.append] using ms_add h1 h2
                refine ⟨hv', 10 * q + 3 + n', ?_, (fun h => by cases h), (fun _ hmr => ?_), ?_⟩
                · rw [hcL, hcR, hcL, hcR]; unfold UnifiedJBLU; simp only [Nat.zero_add]
                  have hwr_tot : wrL' + wrR' ≤ 10 * q + 3 + n' + 16 := by rw [hbl_next] at hbl'; rw [hwrR']; omega
                  have hrd_tot : rdL' + 3 * (d + 1) + 0 ≤ 10 * q + 3 + n' + 16 := by omega
                  refine ⟨by omega, rdL' + 3 * (d + 1), wrL', 0, wrR', pL', false,
                    by simpa [guardedFrameBitLen, specL] using half_cons_left_s specL (.L001, d) huL', huR',
                    hrd_tot, hwr_tot, by simp, ?_, ?_, by simp⟩
                  · intro heq
                    cases hmr : modeIsRight (finishC rest (pushROnesSucc 2 rm)).mode
                    · refine ⟨Or.inr hleR', ?_⟩
                      cases hp : pL'
                      · rfl
                      · have hmr' := (hpeel' hp).1; rw [hmr'] at hmr; cases hmr
                    · rw [hmr] at heq; simp [modeIsRight] at heq
                  · intro hp; obtain ⟨hmr, hcons⟩ := hpeel' hp
                    right; refine ⟨rfl, hmr, ?_⟩
                    rw [hbl_next] at hcons
                    have hl1 : guardedStackBitLen specL ((.L001, d) :: rest) = 3 * (d + 1) + guardedStackBitLen specL rest := by
                      rw [guardedStackBitLen_cons]; simp [guardedFrameBitLen, specL]
                    omega
                · simpa [evalStackCfg] using (msDir_prepend hpre (ht' hmr)).2.2
                · cases hmr : modeIsRight (finishC rest (pushROnesSucc 2 rm)).mode
                  · exact ms_add hpre (hf' hmr)
                  · exact ms_add hpre (ht' hmr).2.1

theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState IStackMode ITokL ITokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [tm509]⊢^{n_h} cfg_h) ∧ (step tm509 cfg_h).isNone := by
  have ⟨hwL, hwR, htL, htR⟩ := valid_implies_parts hv
  rcases s with ⟨m, L, R⟩; dsimp only at hwL hwR htL htR
  cases m with
  | mAL => cases L with | nil => simp [stepStack] at hs | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L0 => simp [stepStack] at hs
      | L01 => simp [stepStack] at hs
      | L001 => simp [stepStack] at hs
      | L1 => cases d with | zero => simp [stepStack] at hs | succ d' =>
            obtain ⟨cfg_h, hm, hh⟩ := step_mAL_halt ((([1] : List (Fin 2)) ^ d') +> encGuardedHalf specL rest) (encGuardedHalf specR R)
            refine ⟨1, cfg_h, by decide, ?_, hh⟩
            simpa [evalStackCfg, encL_L1, pow_succ_l, append_assoc_lb, ListBlank.append] using hm
  | mBR => cases R with | nil => simp [stepStack] at hs | cons f rest => rcases f with ⟨t, d⟩; cases t with
      | R0 | R1 => simp [stepStack] at hs
      | R01 => cases d <;> simp [stepStack] at hs
  | mER => cases R with | nil => simp [stepStack] at hs | cons f rest => rcases f with ⟨t, d⟩; cases t with
      | R01 => simp [stepStack] at hs
      | R0 => obtain ⟨rfl, rd, rrest, rfl, _, _, _⟩ := validR_R0_inv hwR htR; simp [stepStack] at hs
      | R1 =>
            have hnot1 : isR1Head rest = false := isR1Head_of_validR_not_R1_after hwR (Or.inl rfl)
            have hr_eq := eq_zero_cons_tail (encR_head_zero_of_not_isR1Head hnot1)
            have hrem : (d + 1) % 3 = 1 ∧ (d + 1) / 3 = 0 := by
              by_cases h1 : (d + 1) % 3 = 0
              · simp [stepStack, h1] at hs
              · by_cases h2 : (d + 1) % 3 = 1
                · refine ⟨h2, ?_⟩
                  by_cases hq : (d + 1) / 3 ≥ 1
                  · simp [stepStack, h2, hq] at hs
                  · omega
                · have h3 : (d + 1) % 3 = 2 := by omega
                  have hno : ¬ ∃ rd rrest, rest = (.R0, 0) :: (.R1, rd) :: rrest := by
                    intro ⟨rd, rrest, hre⟩; subst hre; simp [stepStack, h3] at hs
                  cases rest with | nil => simp [stepStack, h3] at hs | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
                    | R1 | R01 => simp [stepStack, h3] at hs
                    | R0 => cases gs with
                      | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htR
                      | cons h hs2 => rcases h with ⟨th, dh⟩; cases th with
                        | R0 => have hwt : checkWordStackWindows guardSpec.winOkR ((.R0, dg) :: (.R0, dh) :: hs2) = true := winR_tail hwR; rw [win_cons_iff] at hwt; simp [guardSpec] at hwt
                        | R01 => have hwt : checkWordStackWindows guardSpec.winOkR ((.R0, dg) :: (.R01, dh) :: hs2) = true := winR_tail hwR; rw [win_cons_iff] at hwt; simp [guardSpec] at hwt
                        | R1 => have h0 : dg = 0 := (validR_R0_inv (winR_tail hwR) (tailR_tail (by simp) htR)).1; subst h0; exact absurd ⟨dh, hs2, rfl⟩ hno
            have hd0 : d = 0 := by omega
            subst hd0
            cases L with | nil => simp [stepStack] at hs | cons fl lrest =>
            rcases fl with ⟨tl, ld⟩; cases tl with
            | L0 => by_cases hld : ld ≤ 1 <;> simp [stepStack, hld] at hs
            | L01 => by_cases hld : ld ≤ 1 <;> simp [stepStack, hld] at hs
            | L001 => by_cases hld : ld ≤ 1 <;> simp [stepStack, hld] at hs
            | L1 =>
                obtain ⟨cfg_h, hm, hh⟩ := step_E_1_0_halt ((([1] : List (Fin 2)) ^ ld) +> encGuardedHalf specL lrest) (encGuardedHalf specR rest).tail
                refine ⟨3, cfg_h, by decide, ?_, hh⟩
                simp only [evalStackCfg, encL_L1, encR_R1, pow_succ_l, append_assoc_lb, ListBlank.append]; rw [hr_eq]; exact hm
  | mDL => cases L with | nil => simp [stepStack] at hs | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L1 => simp [stepStack] at hs
      | L01 => by_cases hR1 : isR1Head R = true <;> [cases d <;> simp [stepStack, hR1] at hs; simp [stepStack, hR1] at hs]
      | L001 => by_cases hm : (d + 1) % 2 = 0 <;> simp [stepStack, hm] at hs
      | L0 => cases d with
        | succ d' => cases d' with | zero => simp [stepStack] at hs | succ d'' => cases d'' with
            | zero => simp [stepStack] at hs | succ d3 => cases d3 with
            | zero => simp [stepStack] at hs | succ d4 => cases d4 with
              | zero => simp [stepStack] at hs | succ d5 => simp [stepStack] at hs
        | zero =>
            obtain ⟨d2, r2, rfl, _⟩ | ⟨d3, r3, rfl⟩ | ⟨d2, r2, rfl⟩ := validL_L0_inv hwL htL
            · simp [stepStack] at hs
            · simp [stepStack] at hs
            · cases d2 <;> simp [stepStack] at hs

-- Section 5: Unbounded Families (`s_depth`, `s_sweep`), Init & Orbit Witnesses

def altL : ℕ → List (ITokL × ℕ)
  | 0 => []
  | d + 1 => (.L0, 1) :: (.L1, 1) :: altL d

theorem altL_len (d : ℕ) : (altL d).length = 2 * d := by
  induction d with | zero => rfl | succ d ih => simp [altL, ih]; omega

theorem valid_altL (d : ℕ) :
    checkWordStackWindows guardSpec.winOkL (altL d) = true ∧ checkWordStackTail guardSpec.tailOkL (altL d) = true := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
      have hw1 : checkWordStackWindows guardSpec.winOkL ((.L1, 1) :: altL d) = true := by
        cases d with | zero => rfl | succ d' => exact Bool.and_eq_true _ _ |>.mpr ⟨rfl, ih.1⟩
      have hw2 : checkWordStackWindows guardSpec.winOkL ((.L0, 1) :: (.L1, 1) :: altL d) = true := by
        cases d with | zero => rfl | succ d' => exact Bool.and_eq_true _ _ |>.mpr ⟨rfl, hw1⟩
      have ht2 : checkWordStackTail guardSpec.tailOkL ((.L0, 1) :: (.L1, 1) :: altL d) = true := by
        cases d with | zero => rfl | succ d' => exact ih.2
      exact ⟨hw2, ht2⟩

private def s_depth (D : ℕ) : GuardedStackState IStackMode ITokL ITokR := ⟨.mDL, altL D, []⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  have ⟨hw, ht⟩ := valid_altL D
  refine ⟨valid_mk hw rfl ht rfl, ?_⟩
  simp [s_depth, altL_len]; omega

private def s_sweep (D : ℕ) : GuardedStackState IStackMode ITokL ITokR := ⟨.mDL, [(.L01, D)], []⟩

private theorem s_sweep_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_sweep D) = true ∧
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
        GSFinalStepDir tm509 (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm509 (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [tm509]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest, (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
            D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest, (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
            D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  have hv : evalOneSidedValid guardSpec (s_sweep D) = true := rfl
  have hs : stepStack (s_sweep D) = some ⟨.mDL, [], [(.R01, D)]⟩ := rfl
  refine ⟨hv, ⟨.mDL, [], [(.R01, D)]⟩, 6 * (D + 1), hs, by omega, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
  · simp [s_sweep, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL, modePfxR]
    unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
    refine ⟨by omega, 2 * (D + 1), 0, 0, 2 * (D + 1), false, false,
      by simpa [guardedFrameBitLen, specL] using half_pop_one specL (.L01, D) [],
      Or.inl ⟨[], [(.R01, D)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen], rfl⟩,
      by omega, by omega, by simp, (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]), by simp, by simp⟩
  · simp only [s_sweep, evalStackCfg, encL_L01, encL_nil, encR_nil, encR_R01]
    simpa [zero_cons_default_lb] using ms_D_L01 (D + 1) default default
  · exact Or.inl ⟨[(.L01, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩

theorem valid_implies_winL {s : GuardedStackState IStackMode ITokL ITokR} (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackWindows guardSpec.winOkL s.L = true := (valid_implies_parts hv).1
theorem valid_implies_winR {s : GuardedStackState IStackMode ITokL ITokR} (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackWindows guardSpec.winOkR s.R = true := (valid_implies_parts hv).2.1
theorem valid_implies_tailR {s : GuardedStackState IStackMode ITokL ITokR} (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackTail guardSpec.tailOkR s.R = true := (valid_implies_parts hv).2.2.2



end Inner509

private theorem step_flip (c : Cfg (Fin 2) (Fin 6)) :
    step target_tm (flipCfg c) = (step Inner509.tm509 c).map flipCfg := by
  rcases c with ⟨q, ⟨hd, L, R⟩⟩
  cases q with
  | none => rfl
  | some q' =>
      match q', hd with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
      | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem multiStep_flip {c c' : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h : multiStep Inner509.tm509 c n = some c') :
    multiStep target_tm (flipCfg c) n = some (flipCfg c') := by
  induction n generalizing c with
  | zero =>
      change some c = some c' at h
      cases h; rfl
  | succ k ih =>
      change (fun x => x.bind (step Inner509.tm509))^[k] (step Inner509.tm509 c) = some c' at h
      cases hs : step Inner509.tm509 c with
      | none =>
          rw [hs] at h
          have hnone : ∀ m, (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step Inner509.tm509))^[m] none = none := by
            intro m; induction m with | zero => rfl | succ j ij => rw [Function.iterate_succ_apply', ij]; rfl
          rw [hnone k] at h; cases h
      | some c₁ =>
          rw [hs] at h
          have h1 : step target_tm (flipCfg c) = some (flipCfg c₁) := by rw [step_flip, hs]; rfl
          change (fun x => x.bind (step target_tm))^[k] (step target_tm (flipCfg c)) = some (flipCfg c')
          rw [h1]; exact ih h

private theorem step_isNone_flip {c : Cfg (Fin 2) (Fin 6)}
    (h : (step Inner509.tm509 c).isNone) : (step target_tm (flipCfg c)).isNone := by
  rw [step_flip]; cases h0 : step Inner509.tm509 c <;> simp [h0] at h ⊢

private theorem gsStepMoveDir_flip {c : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (h : gsStepMoveDir Inner509.tm509 c = some d) :
    gsStepMoveDir target_tm (flipCfg c) = some (flipDir d) := by
  rcases c with ⟨q, ⟨hd, L, R⟩⟩
  cases q with
  | none => cases h
  | some q' =>
      match q', hd with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0
      | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => cases h; rfl
      | 2, 1 => cases h

private theorem finalStepDir_flip {c : Cfg (Fin 2) (Fin 6)} {n : ℕ} {d : Dir}
    (h : GSFinalStepDir Inner509.tm509 c n d) :
    GSFinalStepDir target_tm (flipCfg c) n (flipDir d) := by
  obtain ⟨cp, hcp, hdir⟩ := h
  exact ⟨flipCfg cp, multiStep_flip hcp, gsStepMoveDir_flip hdir⟩

-- Exposed this machine data-driven one-sided word-stack types (exact L ↔ R mirror of this machine)
inductive StackMode
  | mAR
  | mBL
  | mDR
  | mEL
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | L01
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | R01
  | R001
  deriving DecidableEq, Repr

def toMode509 : StackMode → Inner509.IStackMode
  | .mAR => .mAL
  | .mBL => .mBR
  | .mDR => .mDL
  | .mEL => .mER

def ofMode509 : Inner509.IStackMode → StackMode
  | .mAL => .mAR
  | .mBR => .mBL
  | .mDL => .mDR
  | .mER => .mEL

def toTokR509 : TokL → Inner509.ITokR
  | .L0 => .R0
  | .L1 => .R1
  | .L01 => .R01

def ofTokR509 : Inner509.ITokR → TokL
  | .R0 => .L0
  | .R1 => .L1
  | .R01 => .L01

def toTokL509 : TokR → Inner509.ITokL
  | .R0 => .L0
  | .R1 => .L1
  | .R01 => .L01
  | .R001 => .L001

def ofTokL509 : Inner509.ITokL → TokR
  | .L0 => .R0
  | .L1 => .R1
  | .L01 => .R01
  | .L001 => .R001

def toR509 (L : List (TokL × ℕ)) : List (Inner509.ITokR × ℕ) :=
  L.map fun p => (toTokR509 p.1, p.2)

def ofR509 (R : List (Inner509.ITokR × ℕ)) : List (TokL × ℕ) :=
  R.map fun p => (ofTokR509 p.1, p.2)

def toL509 (R : List (TokR × ℕ)) : List (Inner509.ITokL × ℕ) :=
  R.map fun p => (toTokL509 p.1, p.2)

def ofL509 (L : List (Inner509.ITokL × ℕ)) : List (TokR × ℕ) :=
  L.map fun p => (ofTokL509 p.1, p.2)

def to509 (s : GuardedStackState StackMode TokL TokR) :
    GuardedStackState Inner509.IStackMode Inner509.ITokL Inner509.ITokR :=
  ⟨toMode509 s.mode, toL509 s.R, toR509 s.L⟩

def of509 (s : GuardedStackState Inner509.IStackMode Inner509.ITokL Inner509.ITokR) :
    GuardedStackState StackMode TokL TokR :=
  ⟨ofMode509 s.mode, ofR509 s.R, ofL509 s.L⟩

private theorem of_toR509 (L : List (TokL × ℕ)) : ofR509 (toR509 L) = L := by
  induction L with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨t, d⟩; cases t <;> simp [toR509, ofR509, toTokR509, ofTokR509] at * <;> exact ih

private theorem to_ofR509 (R : List (Inner509.ITokR × ℕ)) : toR509 (ofR509 R) = R := by
  induction R with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨t, d⟩; cases t <;> simp [toR509, ofR509, toTokR509, ofTokR509] at * <;> exact ih

private theorem of_toL509 (R : List (TokR × ℕ)) : ofL509 (toL509 R) = R := by
  induction R with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨t, d⟩; cases t <;> simp [toL509, ofL509, toTokL509, ofTokL509] at * <;> exact ih

private theorem to_ofL509 (L : List (Inner509.ITokL × ℕ)) : toL509 (ofL509 L) = L := by
  induction L with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨t, d⟩; cases t <;> simp [toL509, ofL509, toTokL509, ofTokL509] at * <;> exact ih

private theorem of_to509 (s : GuardedStackState StackMode TokL TokR) : of509 (to509 s) = s := by
  rcases s with ⟨m, L, R⟩; cases m <;> simp [to509, of509, toMode509, ofMode509, of_toR509, of_toL509]

private theorem to_of509 (s : GuardedStackState Inner509.IStackMode Inner509.ITokL Inner509.ITokR) : to509 (of509 s) = s := by
  rcases s with ⟨m, L, R⟩; cases m <;> simp [to509, of509, toMode509, ofMode509, to_ofR509, to_ofL509]

def specL : GuardedStackSpec (Fin 2) TokL where
  word | .L0 => [0] | .L1 => [1] | .L01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word | .R0 => [0] | .R1 => [1] | .R01 => [0, 1] | .R001 => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true
  | .mBL => false
  | .mDR => true
  | .mEL => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 1 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.L0, (d₁, _)), (.L1, (d₂, _)), _ => decide (d₁.val = 0 ∧ 1 ≤ d₂.val)
    | (.L0, _), _, _ => false
    | (.L01, _), (.L0, _), _ => true
    | (.L01, _), _, _ => false
    | (.L1, _), (.L0, _), _ => true
    | (.L1, _), (.L01, _), _ => true
    | (.L1, _), (.L1, _), _ => false
  winOkR
    | (.R0, _), (.R1, (d₂, _)), _ => decide (1 ≤ d₂.val)
    | (.R0, _), (.R01, (d₂, _)), f3? =>
        decide (d₂.val = 1) &&
          (match f3? with | some (.R1, _) => true | _ => false)
    | (.R0, _), (.R001, _), _ => true
    | (.R0, _), (.R0, _), _ => false
    | (.R1, _), (t₂, _), _ => t₂ != .R1
    | (.R01, (d₁, _)), (.R1, _), _ => decide (1 ≤ d₁.val)
    | (.R01, _), (.R01, _), _ => false
    | (.R01, _), (.R0, (d₂, _)), f3? =>
        !(decide (d₂.val = 0) && (match f3? with | some (.R1, _) => true | _ => false))
    | (.R01, _), (.R001, _), _ => true
    | (.R001, _), (.R001, _), _ => false
    | (.R001, _), (.R1, _), _ => false
    | (.R001, _), (.R01, _), _ => true
    | (.R001, _), (.R0, (d₂, _)), f3? =>
        !(decide (d₂.val = 0) && (match f3? with | some (.R1, _) => true | _ => false))
  tailOkL
    | (.L0, _) => false
    | (.L1, _) => true
    | (.L01, _) => true
  tailOkR
    | (.R0, _) => false
    | (.R1, _) => true
    | (.R01, _) => true
    | (.R001, _) => true
  dfa := .leftSide {
    topDown := true
    seed := fun _ _ _ => 0
    step := fun _ _ => 0
    acc := fun _ _ => true
  }

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let encL := encGuardedHalf specL s.L
  let encR := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => encL {{1}}> encR
  | .mBL => encL <{{0}} encR
  | .mDR => encL {{4}}> encR
  | .mEL => encL <{{2}} encR

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (Inner509.stepStack (to509 s)).map of509

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s : GuardedStackState StackMode TokL TokR,
    evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.L1, 0)], []⟩

private theorem encL_eq (L : List (TokL × ℕ)) :
    encGuardedHalf specL L = encGuardedHalf Inner509.specR (toR509 L) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨t, d⟩
      change (specL.word t ^ (specL.stride t * d + specL.offset t)) +> encGuardedHalf specL ps =
        (Inner509.specR.word (toTokR509 t) ^ (Inner509.specR.stride (toTokR509 t) * d + Inner509.specR.offset (toTokR509 t))) +>
          encGuardedHalf Inner509.specR (toR509 ps)
      rw [ih]; cases t <;> rfl

private theorem encR_eq (R : List (TokR × ℕ)) :
    encGuardedHalf specR R = encGuardedHalf Inner509.specL (toL509 R) := by
  induction R with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨t, d⟩
      change (specR.word t ^ (specR.stride t * d + specR.offset t)) +> encGuardedHalf specR ps =
        (Inner509.specL.word (toTokL509 t) ^ (Inner509.specL.stride (toTokL509 t) * d + Inner509.specL.offset (toTokL509 t))) +>
          encGuardedHalf Inner509.specL (toL509 ps)
      rw [ih]; cases t <;> rfl

private theorem evalCfg_eq_flip (s : GuardedStackState StackMode TokL TokR) :
    evalStackCfg s = flipCfg (Inner509.evalStackCfg (to509 s)) := by
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalStackCfg, Inner509.evalStackCfg, to509, toMode509, flipCfg, flipTape, permQ, encL_eq, encR_eq]

private theorem bitlenL_eq (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L = guardedStackBitLen Inner509.specR (toR509 L) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨t, d⟩
      change guardedFrameBitLen specL (t, d) + guardedStackBitLen specL ps =
        guardedFrameBitLen Inner509.specR (toTokR509 t, d) + guardedStackBitLen Inner509.specR (toR509 ps)
      rw [ih]; cases t <;> rfl

private theorem bitlenR_eq (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R = guardedStackBitLen Inner509.specL (toL509 R) := by
  induction R with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨t, d⟩
      change guardedFrameBitLen specR (t, d) + guardedStackBitLen specR ps =
        guardedFrameBitLen Inner509.specL (toTokL509 t, d) + guardedStackBitLen Inner509.specL (toL509 ps)
      rw [ih]; cases t <;> rfl

private theorem winL_eq (L : List (TokL × ℕ)) :
    checkWordStackWindows guardSpec.winOkL L =
      checkWordStackWindows Inner509.guardSpec.winOkR (toR509 L) := by
  match L with
  | [] => rfl
  | [_] => rfl
  | [(t₁, d₁), (t₂, d₂)] =>
      cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      have ih := winL_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      have hhd : guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (t₃, tagWordStackCount d₃)) =
          Inner509.guardSpec.winOkR (toTokR509 t₁, tagWordStackCount d₁) (toTokR509 t₂, tagWordStackCount d₂) (some (toTokR509 t₃, tagWordStackCount d₃)) := by
        cases t₁ <;> cases t₂ <;> cases t₃ <;> rfl
      simp only [toR509, List.map_cons, checkWordStackWindows] at ih ⊢
      rw [hhd, ih]

private theorem winR_eq (R : List (TokR × ℕ)) :
    checkWordStackWindows guardSpec.winOkR R =
      checkWordStackWindows Inner509.guardSpec.winOkL (toL509 R) := by
  match R with
  | [] => rfl
  | [_] => rfl
  | [(t₁, d₁), (t₂, d₂)] =>
      cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      have ih := winR_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      have hhd : guardSpec.winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (t₃, tagWordStackCount d₃)) =
          Inner509.guardSpec.winOkL (toTokL509 t₁, tagWordStackCount d₁) (toTokL509 t₂, tagWordStackCount d₂) (some (toTokL509 t₃, tagWordStackCount d₃)) := by
        cases t₁ <;> cases t₂ <;> cases t₃ <;> rfl
      simp only [toL509, List.map_cons, checkWordStackWindows] at ih ⊢
      rw [hhd, ih]

private theorem tailL_eq (L : List (TokL × ℕ)) :
    checkWordStackTail guardSpec.tailOkL L =
      checkWordStackTail Inner509.guardSpec.tailOkR (toR509 L) := by
  match L with
  | [] => rfl
  | [(t, d)] => cases t <;> rfl
  | _ :: p :: ps => exact tailL_eq (p :: ps)

private theorem tailR_eq (R : List (TokR × ℕ)) :
    checkWordStackTail guardSpec.tailOkR R =
      checkWordStackTail Inner509.guardSpec.tailOkL (toL509 R) := by
  match R with
  | [] => rfl
  | [(t, d)] => cases t <;> rfl
  | _ :: p :: ps => exact tailR_eq (p :: ps)

private theorem valid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = evalOneSidedValid Inner509.guardSpec (to509 s) := by
  rcases s with ⟨m, L, R⟩
  have h1 : evalOneSidedValid guardSpec ⟨m, L, R⟩ =
      (checkWordStackWindows guardSpec.winOkL L &&
       checkWordStackWindows guardSpec.winOkR R &&
       checkWordStackTail guardSpec.tailOkL L &&
       checkWordStackTail guardSpec.tailOkR R) := by
    change (true && true &&
      checkWordStackWindows guardSpec.winOkL L &&
      checkWordStackWindows guardSpec.winOkR R &&
      checkWordStackTail guardSpec.tailOkL L &&
      checkWordStackTail guardSpec.tailOkR R && true) = _
    simp only [Bool.true_and, Bool.and_true]
  have h2 : evalOneSidedValid Inner509.guardSpec (to509 ⟨m, L, R⟩) =
      (checkWordStackWindows Inner509.guardSpec.winOkL (toL509 R) &&
       checkWordStackWindows Inner509.guardSpec.winOkR (toR509 L) &&
       checkWordStackTail Inner509.guardSpec.tailOkL (toL509 R) &&
       checkWordStackTail Inner509.guardSpec.tailOkR (toR509 L)) := by
    change (true && true &&
      checkWordStackWindows Inner509.guardSpec.winOkL (toL509 R) &&
      checkWordStackWindows Inner509.guardSpec.winOkR (toR509 L) &&
      checkWordStackTail Inner509.guardSpec.tailOkL (toL509 R) &&
      checkWordStackTail Inner509.guardSpec.tailOkR (toR509 L) && true) = _
    simp only [Bool.true_and, Bool.and_true]
  rw [h1, h2, winL_eq, winR_eq, tailL_eq, tailR_eq]
  cases (checkWordStackWindows Inner509.guardSpec.winOkR (toR509 L)) <;>
    cases (checkWordStackWindows Inner509.guardSpec.winOkL (toL509 R)) <;>
    cases (checkWordStackTail Inner509.guardSpec.tailOkR (toR509 L)) <;>
    cases (checkWordStackTail Inner509.guardSpec.tailOkL (toL509 R)) <;> rfl

private theorem halfUpdateL_of_R509 {L L' : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate Inner509.specR (toR509 L) (toR509 L') rd wr p) :
    HalfUpdate specL L L' rd wr p := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ | ⟨u, v, t, d₁, d₂, rest, hu, hv, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofR509 u, ofR509 v, ofR509 rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofR509 hu; rw [of_toR509] at h1; simpa [ofR509, List.map_append] using h1
    · have h1 := congrArg ofR509 hv; rw [of_toR509] at h1; simpa [ofR509, List.map_append] using h1
    · rw [bitlenL_eq, to_ofR509]; exact hlu
    · rw [bitlenL_eq, to_ofR509]; exact hlv
  · refine Or.inr ⟨ofR509 u, ofR509 v, ofTokR509 t, d₁, d₂, ofR509 rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofR509 hu; rw [of_toR509] at h1; simpa [ofR509, List.map_append] using h1
    · have h1 := congrArg ofR509 hv; rw [of_toR509] at h1; simpa [ofR509, List.map_append] using h1
    · cases t <;> simp [ofTokR509, specL] at hst ⊢
    · rw [bitlenL_eq, to_ofR509]; cases t <;> simpa [ofTokR509, specL, Inner509.specR] using hlu
    · rw [bitlenL_eq, to_ofR509]; cases t <;> simpa [ofTokR509, specL, Inner509.specR] using hlv

private theorem halfUpdateR_of_L509 {R R' : List (TokR × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate Inner509.specL (toL509 R) (toL509 R') rd wr p) :
    HalfUpdate specR R R' rd wr p := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ | ⟨u, v, t, d₁, d₂, rest, hu, hv, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofL509 u, ofL509 v, ofL509 rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofL509 hu; rw [of_toL509] at h1; simpa [ofL509, List.map_append] using h1
    · have h1 := congrArg ofL509 hv; rw [of_toL509] at h1; simpa [ofL509, List.map_append] using h1
    · rw [bitlenR_eq, to_ofL509]; exact hlu
    · rw [bitlenR_eq, to_ofL509]; exact hlv
  · refine Or.inr ⟨ofL509 u, ofL509 v, ofTokL509 t, d₁, d₂, ofL509 rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofL509 hu; rw [of_toL509] at h1; simpa [ofL509, List.map_append] using h1
    · have h1 := congrArg ofL509 hv; rw [of_toL509] at h1; simpa [ofL509, List.map_append] using h1
    · cases t <;> simp [ofTokL509, specR] at hst ⊢
    · rw [bitlenR_eq, to_ofL509]; cases t <;> simpa [ofTokL509, specR, Inner509.specL] using hlu
    · rw [bitlenR_eq, to_ofL509]; cases t <;> simpa [ofTokL509, specR, Inner509.specL] using hlv

private theorem direct_step_D_1 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{4}}> ((1 : Fin 2) >> R)) 1 = some (((1 : Fin 2) >> L) {{4}}> R) := by
  simp only [multiStep, Function.iterate_one, Option.bind_some, step, target_tm,
    ListBlank.head_cons, ListBlank.tail_cons, Tape.write, Tape.move]; rfl

private theorem direct_ms_D_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{4}}> ([1] ^ k +> R)) k = some (([1] ^ k +> L) {{4}}> R) := by
  induction k generalizing L with
  | zero => rfl
  | succ m ih =>
      have h1 : ([1] : List (Fin 2)) ^ (m + 1) +> R = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ m +> R) := rfl
      rw [h1]
      have hs := direct_step_D_1 L (([1] : List (Fin 2)) ^ m +> R)
      have hm := ih ((1 : Fin 2) >> L)
      have hcomb := Counter.multiStep_trans target_tm _ _ _ 1 m hs hm
      rw [show 1 + m = m + 1 by omega] at hcomb
      have hl : ([1] : List (Fin 2)) ^ m +> ((1 : Fin 2) >> L) = ([1] : List (Fin 2)) ^ (m + 1) +> L := by
        clear h1 hs hm hcomb ih
        induction m with
        | zero => rfl
        | succ j ij => exact congrArg (fun x => (1 : Fin 2) >> x) ij
      rwa [hl] at hcomb

private theorem step_sound_bridge
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have hv5 : evalOneSidedValid Inner509.guardSpec (to509 s) = true := by rw [← valid_eq]; exact hv
  have hs5 : Inner509.stepStack (to509 s) = some (to509 s') := by
    unfold stepStack at hs
    cases h : Inner509.stepStack (to509 s) with
    | none => rw [h] at hs; cases hs
    | some g => rw [h] at hs; simp only [Option.map_some, Option.some.injEq] at hs; rw [← hs, to_of509]
  obtain ⟨hv5', n, hj, hdL, hdR, hms⟩ := Inner509.one_sided_word_stack_step_sound (to509 s) (to509 s') hv5 hs5
  have hm_eq : ∀ m, modeIsRight m = !Inner509.modeIsRight (toMode509 m) := fun m => by cases m <;> rfl
  have hcL : ∀ m X, gsEffCushionLen specL (modePfxL m) X = 0 := fun m _ => by cases m <;> simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
  have hcR : ∀ m Y, gsEffCushionLen specR (modePfxR m) Y = 0 := fun m _ => by cases m <;> simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
  have hcL5 : ∀ m X, gsEffCushionLen Inner509.specL (Inner509.modePfxL m) X = 0 := fun m _ => by cases m <;> simp [Inner509.specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, Inner509.modePfxL]
  have hcR5 : ∀ m Y, gsEffCushionLen Inner509.specR (Inner509.modePfxR m) Y = 0 := fun m _ => by cases m <;> simp [Inner509.specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, Inner509.modePfxR]
  refine ⟨by rw [valid_eq]; exact hv5', n, ?_, ?_, ?_, ?_⟩
  · rcases hj with ⟨hn, rdR, wrR, rdL, wrL, peelR, peelL, huR, huL, hrd, hwr, hnot, hsame, hpR, hpL⟩
    rw [hcL, hcR, hcL, hcR]
    simp only [to509, hcL5, hcR5, Nat.zero_add] at huR huL hrd hwr hnot hsame hpR hpL ⊢
    refine ⟨hn, rdL, wrL, rdR, wrR, peelL, peelR, halfUpdateL_of_R509 huL, halfUpdateR_of_L509 huR,
      by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨hpl, hll⟩, ⟨hpr, hrr⟩⟩
      exact hnot ⟨⟨hpr, by simpa [bitlenR_eq, Nat.zero_add] using hrr⟩,
        ⟨hpl, by simpa [bitlenL_eq, Nat.zero_add] using hll⟩⟩
    · intro heqm
      have h0 := hsame (by
        have ha := hm_eq s.mode; have hb := hm_eq s'.mode
        cases h1 : Inner509.modeIsRight (toMode509 s.mode) <;>
          cases h2 : Inner509.modeIsRight (toMode509 s'.mode) <;>
          simp_all)
      cases hr : Inner509.modeIsRight (toMode509 s.mode)
      · have : modeIsRight s.mode = true := by rw [hm_eq, hr]; rfl
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at h0
        simp only [this, ↓reduceIte, bitlenL_eq]
        simpa [toR509, List.map_eq_nil_iff] using h0
      · have : modeIsRight s.mode = false := by rw [hm_eq, hr]; rfl
        simp only [hr, ↓reduceIte] at h0
        simp only [this, Bool.false_eq_true, ↓reduceIte, bitlenR_eq]
        simpa [toL509, List.map_eq_nil_iff] using h0
    · intro hp
      rcases hpL hp with hlt | ⟨h1, h2, hle⟩
      · exact Or.inl (by simpa [bitlenL_eq] using hlt)
      · exact Or.inr ⟨by rw [hm_eq, h1]; rfl, by rw [hm_eq, h2]; rfl, by rw [bitlenL_eq, bitlenR_eq, bitlenL_eq, bitlenR_eq]; omega⟩
    · intro hp
      rcases hpR hp with hlt | ⟨h1, h2, hle⟩
      · exact Or.inl (by simpa [bitlenR_eq] using hlt)
      · exact Or.inr ⟨by rw [hm_eq, h1]; rfl, by rw [hm_eq, h2]; rfl, by rw [bitlenL_eq, bitlenR_eq, bitlenL_eq, bitlenR_eq]; omega⟩
  · intro h1 h2
    have h1' : Inner509.modeIsRight (to509 s).mode = false := by
      rcases s with ⟨m, _, _⟩; cases m <;> cases h1 <;> rfl
    have h2' : Inner509.modeIsRight (to509 s').mode = true := by
      rcases s' with ⟨m, _, _⟩; cases m <;> cases h2 <;> rfl
    have g := hdR h1' h2'
    simpa [evalCfg_eq_flip, flipDir] using finalStepDir_flip g
  · intro h1 h2
    have h1' : Inner509.modeIsRight (to509 s).mode = true := by
      rcases s with ⟨m, _, _⟩; cases m <;> cases h1 <;> rfl
    have h2' : Inner509.modeIsRight (to509 s').mode = false := by
      rcases s' with ⟨m, _, _⟩; cases m <;> cases h2 <;> rfl
    have g := hdL h1' h2'
    simpa [evalCfg_eq_flip, flipDir] using finalStepDir_flip g
  · rw [evalCfg_eq_flip, evalCfg_eq_flip]; exact multiStep_flip hms

theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have ⟨hv', n, hj, hdL, hdR, hms⟩ := step_sound_bridge s s' hv hs
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR | mBL | mEL => exact ⟨hv', n, hj, hdL, hdR, hms⟩
  | mDR =>
      cases R with
      | nil => exact ⟨hv', n, hj, hdL, hdR, hms⟩
      | cons f Rs =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 | R01 | R001 => exact ⟨hv', n, hj, hdL, hdR, hms⟩
          | R1 =>
              have hs' : s' = ⟨.mDR, ofR509 (Inner509.pushROnesSucc d (toR509 L)), Rs⟩ := by
                change some ⟨.mDR, ofR509 (Inner509.pushROnesSucc d (toR509 L)), ofL509 (toL509 Rs)⟩ = some s' at hs
                rw [of_toL509] at hs; injection hs with h; exact h.symm
              subst hs'
              have hms_dir : (evalStackCfg ⟨.mDR, L, (.R1, d) :: Rs⟩) [target_tm]⊢^{d + 1}
                  evalStackCfg ⟨.mDR, ofR509 (Inner509.pushROnesSucc d (toR509 L)), Rs⟩ := by
                have hpush : encGuardedHalf specL (ofR509 (Inner509.pushROnesSucc d (toR509 L))) =
                    ([1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specL L := by
                  rw [encL_eq, to_ofR509, Inner509.encR_pushROnesSucc, encL_eq]
                have hR1 : encGuardedHalf specR ((.R1, d) :: Rs) =
                    ([1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specR Rs := by
                  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]
                simpa [evalStackCfg, hpush, hR1] using direct_ms_D_ones (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR Rs)
              have hj' : UnifiedJBLU specL specR true true 0 0 0 0 L (ofR509 (Inner509.pushROnesSucc d (toR509 L))) ((.R1, d) :: Rs) Rs (d + 1) := by
                have hbl : guardedStackBitLen specL (ofR509 (Inner509.pushROnesSucc d (toR509 L))) = guardedStackBitLen specL L + (d + 1) := by
                  rw [bitlenL_eq, to_ofR509, Inner509.bitlen_pushROnesSucc, bitlenL_eq]
                refine ⟨by omega, 0, d + 1, d + 1, 0, false, false, ?_, ?_, by omega, by omega, by simp, ?_, by simp, by simp⟩
                · cases L with
                  | nil => exact Or.inl ⟨[], [(.L1, d)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                  | cons g Ls => rcases g with ⟨tg, dg⟩; cases tg with
                    | L1 =>
                        have hsub : ofR509 (Inner509.pushROnesSucc d (toR509 ((.L1, dg) :: Ls))) = (.L1, dg + d + 1) :: Ls := by
                          change (.L1, dg + d + 1) :: ofR509 (toR509 Ls) = _; rw [of_toR509]
                        rw [hsub]
                        exact Or.inr ⟨[], [], .L1, dg, dg + d + 1, Ls, rfl, rfl, by decide,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                          by simp [show ¬(dg + d + 1 < dg) by omega]⟩
                    | L0 =>
                        have hsub : ofR509 (Inner509.pushROnesSucc d (toR509 ((.L0, dg) :: Ls))) = (.L1, d) :: (.L0, dg) :: Ls := by
                          change (.L1, d) :: (.L0, dg) :: ofR509 (toR509 Ls) = _; rw [of_toR509]
                        rw [hsub]; exact Or.inl ⟨[], [(.L1, d)], (.L0, dg) :: Ls, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                    | L01 =>
                        have hsub : ofR509 (Inner509.pushROnesSucc d (toR509 ((.L01, dg) :: Ls))) = (.L1, d) :: (.L01, dg) :: Ls := by
                          change (.L1, d) :: (.L01, dg) :: ofR509 (toR509 Ls) = _; rw [of_toR509]
                        rw [hsub]; exact Or.inl ⟨[], [(.L1, d)], (.L01, dg) :: Ls, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                · exact Or.inl ⟨[(.R1, d)], [], Rs, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
                · intro _; exact ⟨Or.inr (by omega), rfl⟩
              exact ⟨hv', d + 1, by simpa [modeIsRight, modePfxL, modePfxR, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons] using hj',
                (fun _ h => by cases h), (fun h => by cases h), hms_dir⟩

theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hv5 : evalOneSidedValid Inner509.guardSpec (to509 s) = true := by rw [← valid_eq]; exact hv
  have hs5 : Inner509.stepStack (to509 s) = none := by
    unfold stepStack at hs; cases h : Inner509.stepStack (to509 s) with | none => rfl | some _ => simp [h] at hs
  obtain ⟨nh, ch, hle, hms, hnone⟩ := Inner509.one_sided_word_stack_halt_sound (to509 s) hv5 hs5
  exact ⟨nh, flipCfg ch, hle, by rw [evalCfg_eq_flip]; exact multiStep_flip hms, step_isNone_flip hnone⟩

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [], ofL509 (Inner509.altL D)⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  have hv := Inner509.valid_altL D
  refine ⟨?_, ?_⟩
  · rw [valid_eq]; simp only [s_depth, to509, toMode509, toR509, List.map_nil, to_ofL509]
    exact Inner509.valid_mk hv.1 rfl hv.2 rfl
  · simp [s_depth, ofL509, Inner509.altL_len]; omega

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [], [(.R01, D)]⟩

private theorem s_sweep_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_sweep D) = true ∧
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
        GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [target_tm]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest, (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
          D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest, (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
          D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  have hv : evalOneSidedValid guardSpec (s_sweep D) = true := rfl
  have hs : stepStack (s_sweep D) = some ⟨.mDR, [(.L01, D)], []⟩ := rfl
  obtain ⟨_, n, hj, hdL, hdR, hms⟩ := step_sound_bridge (s_sweep D) ⟨.mDR, [(.L01, D)], []⟩ hv hs
  have hrun : (evalStackCfg (s_sweep D)) [target_tm]⊢^{6 * (D + 1)} evalStackCfg ⟨.mDR, [(.L01, D)], []⟩ := by
    rw [evalCfg_eq_flip, evalCfg_eq_flip]
    apply multiStep_flip
    have h0 := Inner509.ms_D_L01 (D + 1) default default
    have hlb0 : Inner509.lb0 (default : ListBlank (Fin 2)) = default := Inner509.zero_cons_default_lb
    rw [hlb0] at h0
    simpa [s_sweep, to509, toMode509, toL509, toR509, toTokL509, toTokR509, Inner509.evalStackCfg,
      Inner509.encL_L01, Inner509.encL_nil, Inner509.encR_R01, Inner509.encR_nil] using h0
  refine ⟨hv, ⟨.mDR, [(.L01, D)], []⟩, 6 * (D + 1), hs, by omega, ?_, (fun _ h => by cases h), (fun h => by cases h), hrun,
    Or.inr ⟨[(.R01, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩⟩
  simp only [s_sweep, modePfxL, modePfxR, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]
  unfold UnifiedJBLU; simp only [Nat.zero_add, modeIsRight]
  exact ⟨by omega, 0, 2 * (D + 1), 2 * (D + 1), 0, false, false,
    Or.inl ⟨[], [(.L01, D)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen], rfl⟩,
    Or.inl ⟨[(.R01, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen], rfl, rfl⟩,
    by omega, by omega, by simp, (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]), by simp, by simp⟩

private theorem init_reaches_one_sided_word_stack_system : (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, le_refl 1, ?_⟩
  have h1 : multiStep target_tm (init ([] : List (Fin 2))) 1 =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) := rfl
  have h2 : evalStackCfg s₀ =
      ((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2)) := rfl
  rw [h2]; exact h1

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  obtain ⟨s1, hs1, hp1⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 26) (pred := fun s =>
    decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 12 ∧ 2 ≤ s.L.length + s.R.length)) (by decide)
  obtain ⟨s2, hs2, hp2⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 70) (pred := fun s =>
    decide (24 ≤ guardedTotalBitLen specL specR s)) (by decide)
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨26, 70, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, by omega, hp1.2.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide => 2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide => 2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  obtain ⟨s1, hs1, hp1⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 51) (pred := fun s =>
    decide (2 ≤ s.L.length ∧ 12 ≤ guardedStackBitLen specL s.L ∧ guardedStackBitLen specL s.L ≤ 13)) (by decide)
  obtain ⟨s2, hs2, hp2⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 98) (pred := fun s =>
    decide (25 ≤ guardedStackBitLen specL s.L)) (by decide)
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨51, 98, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, hp1.2.1, by omega⟩

private def checkWordSweepL (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.L, stepStack s with
  | (.L01, d) :: rest, some s' => decide (3 ≤ d ∧ s'.L == rest)
  | _, _ => false

private def checkWordSweepR (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.R, stepStack s with
  | (.R01, d) :: rest, some s' => decide (3 ≤ d ∧ s'.R == rest)
  | _, _ => false

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧ ∃ d rest, s_orbL.L = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  obtain ⟨s, hs, hchk⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 33) (pred := checkWordSweepL) (by decide)
  cases hL : s.L with | nil => simp [checkWordSweepL, hL] at hchk | cons f rest =>
    rcases f with ⟨t, d⟩; cases t with
    | L0 | L1 => simp [checkWordSweepL, hL] at hchk
    | L01 => cases hst : stepStack s with | none => simp [checkWordSweepL, hL, hst] at hchk | some s' =>
        simp only [checkWordSweepL, hL, hst, decide_eq_true_eq, beq_iff_eq] at hchk
        exact ⟨33, s, s', by decide, hs, hst, d, rest, hL, hchk.1, (.L01, d), by rw [hL, hchk.2]⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧ ∃ d rest, s_orbR.R = (.R01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  obtain ⟨s, hs, hchk⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 192) (pred := checkWordSweepR) (by decide)
  cases hR : s.R with | nil => simp [checkWordSweepR, hR] at hchk | cons f rest =>
    rcases f with ⟨t, d⟩; cases t with
    | R0 | R1 | R001 => simp [checkWordSweepR, hR] at hchk
    | R01 => cases hst : stepStack s with | none => simp [checkWordSweepR, hR, hst] at hchk | some s' =>
        simp only [checkWordSweepR, hR, hst, decide_eq_true_eq, beq_iff_eq] at hchk
        exact ⟨192, s, s', by decide, hs, hst, d, rest, hR, hchk.1, (.R01, d), by rw [hR, hchk.2]⟩

private theorem modes_visited_witness :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m; cases m with
  | mAR => obtain ⟨s, hs, h⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 0) (pred := fun s => decide (s.mode = .mAR)) (by decide); exact ⟨0, s, by decide, hs, of_decide_eq_true h⟩
  | mBL => obtain ⟨s, hs, h⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 1) (pred := fun s => decide (s.mode = .mBL)) (by decide); exact ⟨1, s, by decide, hs, of_decide_eq_true h⟩
  | mEL => obtain ⟨s, hs, h⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 2) (pred := fun s => decide (s.mode = .mEL)) (by decide); exact ⟨2, s, by decide, hs, of_decide_eq_true h⟩
  | mDR => obtain ⟨s, hs, h⟩ := Inner509.checkOrbitAt_exists stepStack s₀ (n := 5) (pred := fun s => decide (s.mode = .mDR)) (by decide); exact ⟨5, s, by decide, hs, of_decide_eq_true h⟩

private theorem audit_modes :
    ∃ modes : List StackMode, modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mAR, .mBL, .mDR, .mEL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧ 1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧ 1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧ 2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧ (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧ (2 ≤ (specL.word t).length → ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧ (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧ (2 ≤ (specR.word t).length → ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) :=
  ⟨[.L0, .L1, .L01], [.R0, .R1, .R01, .R001], by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide, fun t => by cases t <;> decide⟩

private theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m; cases m with
  | mAR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBL => exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mDR => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mEL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_eval_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hv₁ : evalOneSidedValid guardSpec s₁ = true) (hv₂ : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  rw [evalCfg_eq_flip, evalCfg_eq_flip] at heq
  have h5 := Inner509.audit_eval_inj (to509 s₁) (to509 s₂)
    (by rw [← valid_eq]; exact hv₁) (by rw [← valid_eq]; exact hv₂) (flipCfg_inj heq)
  have h := congrArg of509 h5
  simpa [of_to509] using h

private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L)
    | .rightSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  intro s hs n
  have h5 : evalOneSidedValid Inner509.guardSpec (to509 s) = true := by rw [← valid_eq]; exact hs
  obtain ⟨ext, hne, hforb⟩ := Inner509.audit_nowhere_dense (to509 s) h5 n
  refine ⟨ext, hne, fun s' hs' hcyl => ?_⟩
  have h5' : evalOneSidedValid Inner509.guardSpec (to509 s') = true := by rw [← valid_eq]; exact hs'
  exact hforb (to509 s') h5' (by simpa [to509, encL_eq] using hcyl)

private theorem takeNonTw_eq_L (L : List (TokL × ℕ)) (cap : ℕ) :
    takeNonTwPrefix specL .L01 L cap = takeNonTwPrefix Inner509.specR .R01 (toR509 L) cap := by
  induction L generalizing cap with
  | nil => cases cap <;> rfl
  | cons p ps ih =>
      cases cap with
      | zero => rfl
      | succ k =>
          rcases p with ⟨t, d⟩
          cases t with
          | L01 => rfl
          | L0 =>
              simp only [toR509, List.map_cons, toTokR509, takeNonTwPrefix]
              have hne1 : specL.word .L0 ≠ specL.word .L01 := by decide
              have hne2 : Inner509.specR.word .R0 ≠ Inner509.specR.word .R01 := by decide
              rw [if_pos hne1, if_pos hne2]
              exact congrArg (_ ++ ·) (ih _)
          | L1 =>
              simp only [toR509, List.map_cons, toTokR509, takeNonTwPrefix]
              have hne1 : specL.word .L1 ≠ specL.word .L01 := by decide
              have hne2 : Inner509.specR.word .R1 ≠ Inner509.specR.word .R01 := by decide
              rw [if_pos hne1, if_pos hne2]
              exact congrArg (_ ++ ·) (ih _)

private theorem takeNonTw_eq_R (R : List (TokR × ℕ)) (cap : ℕ) :
    takeNonTwPrefix specR .R01 R cap = takeNonTwPrefix Inner509.specL .L01 (toL509 R) cap := by
  induction R generalizing cap with
  | nil => cases cap <;> rfl
  | cons p ps ih =>
      cases cap with
      | zero => rfl
      | succ k =>
          rcases p with ⟨t, d⟩
          cases t with
          | R01 => rfl
          | R0 =>
              simp only [toL509, List.map_cons, toTokL509, takeNonTwPrefix]
              have hne1 : specR.word .R0 ≠ specR.word .R01 := by decide
              have hne2 : Inner509.specL.word .L0 ≠ Inner509.specL.word .L01 := by decide
              rw [if_pos hne1, if_pos hne2]
              exact congrArg (_ ++ ·) (ih _)
          | R1 =>
              simp only [toL509, List.map_cons, toTokL509, takeNonTwPrefix]
              have hne1 : specR.word .R1 ≠ specR.word .R01 := by decide
              have hne2 : Inner509.specL.word .L1 ≠ Inner509.specL.word .L01 := by decide
              rw [if_pos hne1, if_pos hne2]
              exact congrArg (_ ++ ·) (ih _)
          | R001 =>
              simp only [toL509, List.map_cons, toTokL509, takeNonTwPrefix]
              have hne1 : specR.word .R001 ≠ specR.word .R01 := by decide
              have hne2 : Inner509.specL.word .L001 ≠ Inner509.specL.word .L01 := by decide
              rw [if_pos hne1, if_pos hne2]
              exact congrArg (_ ++ ·) (ih _)

private theorem coalescedL_of_R509 {L : List (TokL × ℕ)} (h : GuardedCoalescedWord Inner509.specR .R01 (toR509 L)) :
    GuardedCoalescedWord specL .L01 L := by
  induction L with
  | nil => trivial
  | cons p ps ih =>
      rcases h with ⟨h1, h2⟩
      refine ⟨?_, ih h2⟩
      rw [takeNonTw_eq_L (p :: ps) (3 * (specL.word .L01).length)]
      exact h1

private theorem coalescedR_of_L509 {R : List (TokR × ℕ)} (h : GuardedCoalescedWord Inner509.specL .L01 (toL509 R)) :
    GuardedCoalescedWord specR .R01 R := by
  induction R with
  | nil => trivial
  | cons p ps ih =>
      rcases h with ⟨h1, h2⟩
      refine ⟨?_, ih h2⟩
      rw [takeNonTw_eq_R (p :: ps) (3 * (specR.word .R01).length)]
      exact h1

private theorem map_frames_transport {Tok₁ Tok₂ : Type*}
    {spec₁ : GuardedStackSpec (Fin 2) Tok₁} {spec₂ : GuardedStackSpec (Fin 2) Tok₂}
    (f : Tok₁ → Tok₂) (hinj : Function.Injective f)
    (hword : ∀ t, spec₂.word (f t) = spec₁.word t)
    (hstride : ∀ t, spec₂.stride (f t) = spec₁.stride t)
    (hoff : ∀ t, spec₂.offset (f t) = spec₁.offset t)
    (hbase : spec₂.base = spec₁.base) :
    ∀ xs : List (Tok₁ × ℕ),
      (GuardedMergedFrames spec₂ (xs.map fun p => (f p.1, p.2)) ∧
       NoAdjStride0 spec₂ (xs.map fun p => (f p.1, p.2)) ∧
       NoTripleCommute spec₂ (xs.map fun p => (f p.1, p.2)) ∧
       NoAdjNonPrimRawNonComm spec₂ (xs.map fun p => (f p.1, p.2)) ∧
       No3DistinctNonPrimGe2 spec₂ (xs.map fun p => (f p.1, p.2)) ∧
       GuardedAnchoredFrames spec₂ (xs.map fun p => (f p.1, p.2))) →
      (GuardedMergedFrames spec₁ xs ∧ NoAdjStride0 spec₁ xs ∧ NoTripleCommute spec₁ xs ∧
       NoAdjNonPrimRawNonComm spec₁ xs ∧ No3DistinctNonPrimGe2 spec₁ xs ∧ GuardedAnchoredFrames spec₁ xs)
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], ⟨hm, _, _, _, _, ha⟩ => by
      change (spec₂.stride (f t) = 0 → d = 0) at hm
      change ((∃ x ∈ spec₂.word (f t), x ≠ 0) ∨ (∃ x ∈ spec₂.base, x ≠ 0)) at ha
      refine ⟨fun h => hm (by rw [hstride]; exact h), trivial, trivial, trivial, trivial, ?_⟩
      rwa [hword, hbase] at ha
  | (t₁, d₁) :: (t₂, d₂) :: rest, ⟨hm, hs0, htc, hnp, hn3, ha⟩ => by
      have hm' : (spec₂.stride (f t₁) = 0 → d₁ = 0) ∧ (1 ≤ spec₂.stride (f t₁) → f t₁ ≠ f t₂) ∧
          GuardedMergedFrames spec₂ (((t₂, d₂) :: rest).map fun p => (f p.1, p.2)) := hm
      have hs0' : (spec₂.stride (f t₁) = 0 → spec₂.stride (f t₂) ≠ 0) ∧
          NoAdjStride0 spec₂ (((t₂, d₂) :: rest).map fun p => (f p.1, p.2)) := hs0
      have hnp' : ¬ (spec₂.word (f t₁) ++ spec₂.word (f t₂) ≠ spec₂.word (f t₂) ++ spec₂.word (f t₁) ∧
          gsIsProperPower
            (((spec₂.word (f t₁)) ^ (spec₂.stride (f t₁) * d₁ + spec₂.offset (f t₁))) ++
             ((spec₂.word (f t₂)) ^ (spec₂.stride (f t₂) * d₂ + spec₂.offset (f t₂)))) = true) ∧
          NoAdjNonPrimRawNonComm spec₂ (((t₂, d₂) :: rest).map fun p => (f p.1, p.2)) := hnp
      have ih := map_frames_transport f hinj hword hstride hoff hbase ((t₂, d₂) :: rest)
        ⟨hm'.2.2, hs0'.2,
          (by cases rest with | nil => trivial | cons _ _ => exact htc.2),
          hnp'.2,
          (by cases rest with | nil => trivial | cons _ _ => exact hn3.2),
          ha⟩
      refine ⟨⟨fun h => hm'.1 (by rw [hstride]; exact h),
          fun h heq => hm'.2.1 (by rw [hstride]; exact h) (congrArg f heq), ih.1⟩,
        ⟨fun h => by rw [← hstride t₂]; exact hs0'.1 (by rw [hstride]; exact h), ih.2.1⟩,
        ?_, ?_, ?_, ih.2.2.2.2.2⟩
      · cases rest with
        | nil => trivial
        | cons r₃ rest' =>
            rcases r₃ with ⟨t₃, d₃⟩
            exact ⟨fun h => htc.1 (by simpa [hword] using h), ih.2.2.1⟩
      · exact ⟨fun h => hnp'.1 (by simpa [hword, hstride, hoff] using h), ih.2.2.2.1⟩
      · cases rest with
        | nil => trivial
        | cons r₃ rest' =>
            rcases r₃ with ⟨t₃, d₃⟩
            refine ⟨fun ⟨h1, h2, h3, hne12, hne23, hne13, hpp⟩ => hn3.1 ?_, ih.2.2.2.2.1⟩
            refine ⟨?_, ?_, ?_, hinj.ne hne12, hinj.ne hne23, hinj.ne hne13, ?_⟩
            · simpa [hword] using h1
            · simpa [hword] using h2
            · simpa [hword] using h3
            · simpa [hword] using hpp

private theorem framesL_of_winL (L : List (TokL × ℕ)) (hw : checkWordStackWindows guardSpec.winOkL L = true)
    (ht : checkWordStackTail guardSpec.tailOkL L = true) :
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L :=
  map_frames_transport toTokR509 (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)
    (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl) rfl L
    (Inner509.valid_framesR (toR509 L) (by rw [← winL_eq]; exact hw) (by rw [← tailL_eq]; exact ht))

private theorem framesR_of_winR (R : List (TokR × ℕ)) (hw : checkWordStackWindows guardSpec.winOkR R = true)
    (ht : checkWordStackTail guardSpec.tailOkR R = true) :
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R :=
  map_frames_transport toTokL509 (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)
    (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl) rfl R
    (Inner509.valid_framesL (toL509 R) (by rw [← winR_eq]; exact hw) (by rw [← tailR_eq]; exact ht))

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨3, fun s _ => ?_⟩; rcases s with ⟨m, _, _⟩; cases m <;> simp [evalStackCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 1, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L01, .R01,
    by decide, by decide, by decide,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specL] at h ⊢,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specR] at h ⊢,
    audit_modes, audit_toks, audit_valid_modes, audit_eval_inj, fun _ => Iff.rfl,
    fun s hv =>
      have hv5 : evalOneSidedValid Inner509.guardSpec (to509 s) = true := by rw [← valid_eq]; exact hv
      have hp5 := Inner509.valid_implies_parts hv5
      have hl := framesL_of_winL s.L (by rw [winL_eq]; exact hp5.2.1) (by rw [tailL_eq]; exact hp5.2.2.2)
      have hr := framesR_of_winR s.R (by rw [winR_eq]; exact hp5.1) (by rw [tailR_eq]; exact hp5.2.2.1)
      ⟨hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2.1, hr.2.2.1,
        hl.2.2.2.1, hr.2.2.2.1, hl.2.2.2.2.1, hr.2.2.2.2.1, hl.2.2.2.2.2, hr.2.2.2.2.2⟩,
    audit_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hv =>
        have hv5 : evalOneSidedValid Inner509.guardSpec (to509 s) = true := by rw [← valid_eq]; exact hv
        have hp5 := Inner509.valid_implies_parts hv5
        coalescedL_of_R509 (Inner509.coalesced_R_of_winR (toR509 s.L) hp5.2.1 hp5.2.2.2)⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hv =>
        have hv5 : evalOneSidedValid Inner509.guardSpec (to509 s) = true := by rw [← valid_eq]; exact hv
        have hp5 := Inner509.valid_implies_parts hv5
        coalescedR_of_L509 (Inner509.coalesced_L_of_winL (toL509 s.R) hp5.1)⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L_witness, orbit_word_sweep_R_witness, modes_visited_witness⟩⟩

end BusyBeaver.M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA
