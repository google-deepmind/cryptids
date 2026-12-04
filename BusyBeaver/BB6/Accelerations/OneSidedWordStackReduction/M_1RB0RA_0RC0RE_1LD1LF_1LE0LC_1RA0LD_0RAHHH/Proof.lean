/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.PriorGuarded

/-!
# Busy Beaver Machine `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 200000
set_option maxRecDepth 4000

-- ============================================================================
-- Section 1: Pure Symbolic `OneSidedWordStackGuard` Types & Normalization
-- ============================================================================

inductive StackMode
  | mCL
  | mAR
  deriving DecidableEq, Repr

inductive TokL
  | R0
  | R1
  | R01
  | R001
  | R101
  deriving DecidableEq, Repr

inductive TokR
  | L1
  | L01
  | L001
  | L0001
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R001 => [0, 0, 1]
    | .R101 => [1, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L001 => [0, 0, 1]
    | .L0001 => [0, 0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mCL => true
  | .mAR => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

/-- Subset-construction DFA over the right-side (nowhere-dense) token alphabet `TokR`:
    `0 = {}` (dead), `1 = {false}`, `2 = {true}`, `3 = {false, true}`. -/
def dfaStep412 (q : Fin 4) (f : TokR × WordStackCountTag) : Fin 4 :=
  if q.val == 0 then 0
  else
    match f.1 with
    | .L1 =>
        if f.2.2 then
          match q.val with
          | 1 => 2
          | 2 => 1
          | _ => 3
        else q
    | .L01 => 1
    | .L001 => 1
    | .L0001 => if q.val == 2 then 0 else 1

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 3 where
  headOkL := fun _ _ => true
  headOkR
    | .mCL, _ => true
    | .mAR, [(.L1, (dv, _))] => dv.val == 0
    | .mAR, [(.L1, (dv, _)), (.L01, _)] => dv.val == 0
    | .mAR, [(.L1, (dv, _)), (.L001, _)] => dv.val == 0
    | .mAR, (.L01, _) :: _ => true
    | .mAR, _ => false
  winOkL
    | (.R0, (dv₁, _)), (.R1, _), _ => decide (2 ≤ dv₁.val)
    | (.R0, (dv₁, _)), (.R01, (dv₂, _)), _ => decide (1 ≤ dv₁.val) && decide (1 ≤ dv₂.val)
    | (.R0, _), _, _ => false
    | (.R1, _), (.R01, _), _ => false
    | (t₁, _), (t₂, _), _ => t₁ != t₂
  winOkR
    | (t₁, _), (t₂, _), _ => t₁ != t₂
  tailOkL
    | (.R0, _) => false
    | _ => true
  tailOkR := fun _ => true
  dfa := .rightSide {
    topDown := true
    seed := fun _ _ _ => 3
    step := dfaStep412
    acc := fun _ qEnd => qEnd.val != 0
  }

def toPGMode : StackMode → PriorGuarded.ListCounterMode
  | .mCL => .mCL
  | .mAR => .mAR

def ofPGMode : PriorGuarded.ListCounterMode → StackMode
  | .mCL => .mCL
  | .mAR => .mAR

def toPGTokL : TokL → PriorGuarded.TokL
  | .R0 => .R0
  | .R1 => .R1
  | .R01 => .R01
  | .R001 => .R001
  | .R101 => .R101

def ofPGTokL : PriorGuarded.TokL → TokL
  | .R0 => .R0
  | .R1 => .R1
  | .R01 => .R01
  | .R001 => .R001
  | .R101 => .R101

def toPGTokR : TokR → PriorGuarded.TokR
  | .L1 => .L1
  | .L01 => .L01
  | .L001 => .L001
  | .L0001 => .L0001

def ofPGTokR : PriorGuarded.TokR → TokR
  | .L1 => .L1
  | .L01 => .L01
  | .L001 => .L001
  | .L0001 => .L0001

def toPGPairsR (xs : List (TokR × ℕ)) : List (PriorGuarded.TokR × ℕ) :=
  xs.map fun p => (toPGTokR p.1, p.2)

def ofPGPairsR (xs : List (PriorGuarded.TokR × ℕ)) : List (TokR × ℕ) :=
  xs.map fun p => (ofPGTokR p.1, p.2)

def normR0 (d : ℕ) : List (PriorGuarded.TokL × ℕ) → List (PriorGuarded.TokL × ℕ)
  | (.R01, 1) :: (.R101, c) :: tail => (.R0, d + 1) :: (.R101, c + 1) :: tail
  | (.R01, 1) :: tail => (.R0, d + 1) :: (.R101, 0) :: tail
  | (.R01, d₂ + 2) :: tail => (.R0, d + 1) :: (.R101, 0) :: (.R01, d₂) :: tail
  | r => (.R0, d) :: r

/-- Exact bit-preserving bijection mapping normalized `TokL` frames (which coalesce
    `[0]^k ++ [1,0,1]` as `[0]^(k-1) ++ [0,1]^2` for `GuardedCoalescedWord specL .R01`)
    into `PriorGuarded.validR` canonical frames (pattern-match only, zero `Nat.sub`). -/
def normToPriorL : List (TokL × ℕ) → List (PriorGuarded.TokL × ℕ)
  | [] => []
  | (.R0, d) :: rest => normR0 d (normToPriorL rest)
  | (t, d) :: rest => (toPGTokL t, d) :: normToPriorL rest

def priorR0 (d' : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.R101, 0) :: (.R01, c) :: tail => (.R0, d') :: (.R01, c + 2) :: tail
  | (.R101, 0) :: tail => (.R0, d') :: (.R01, 1) :: tail
  | (.R101, d₂ + 1) :: tail => (.R0, d') :: (.R01, 1) :: (.R101, d₂) :: tail
  | r => (.R0, d' + 1) :: r

/-- Exact inverse of `normToPriorL` mapping `PriorGuarded.validR` frames into the
    normalized `TokL` representation (re-associating `(.R0, d'+1) :: (.R101, _)` seams
    into `(.R0, d') :: (.R01, _)` with zero `Nat.sub`). -/
def priorToNormL : List (PriorGuarded.TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.R0, d' + 1) :: rest => priorR0 d' (priorToNormL rest)
  | (t, d) :: rest => (ofPGTokL t, d) :: priorToNormL rest

def toCore (s : GuardedStackState StackMode TokL TokR) : PriorGuarded.CoreState :=
  ⟨toPGMode s.mode, toPGPairsR s.R, normToPriorL s.L⟩

def ofCore (c : PriorGuarded.CoreState) : GuardedStackState StackMode TokL TokR :=
  ⟨ofPGMode c.mode, priorToNormL c.R, ofPGPairsR c.L⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mCL => encGuardedHalf specL s.L {{0}}> encGuardedHalf specR s.R
  | .mAR => encGuardedHalf specL s.L <{{3}} encGuardedHalf specR s.R

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (PriorGuarded.coreStepMacro (toCore s)).map ofCore

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s : GuardedStackState StackMode TokL TokR,
    evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.R01, 0)], [(.L1, 0)]⟩

-- ============================================================================
-- Section 2: General List / Tape / Power Utilities & Bijection Helpers
-- ============================================================================

private theorem target_tm_eq_grd : target_tm = PriorGuarded.target_tm := by
  funext q b
  match q, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem of_toPGMode (m : StackMode) : ofPGMode (toPGMode m) = m := by
  cases m <;> rfl
private theorem to_ofPGMode (m : PriorGuarded.ListCounterMode) : toPGMode (ofPGMode m) = m := by
  cases m <;> rfl
private theorem of_toPGTokL (t : TokL) : ofPGTokL (toPGTokL t) = t := by
  cases t <;> rfl
private theorem to_ofPGTokL (t : PriorGuarded.TokL) : toPGTokL (ofPGTokL t) = t := by
  cases t <;> rfl
private theorem of_toPGTokR (t : TokR) : ofPGTokR (toPGTokR t) = t := by
  cases t <;> rfl
private theorem to_ofPGTokR (t : PriorGuarded.TokR) : toPGTokR (ofPGTokR t) = t := by
  cases t <;> rfl

private theorem of_toPGPairsR (xs : List (TokR × ℕ)) : ofPGPairsR (toPGPairsR xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      simp only [ofPGPairsR, toPGPairsR, List.map_cons, of_toPGTokR]
      exact congrArg ((t, d) :: ·) ih

private theorem to_ofPGPairsR (xs : List (PriorGuarded.TokR × ℕ)) :
    toPGPairsR (ofPGPairsR xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      simp only [ofPGPairsR, toPGPairsR, List.map_cons, to_ofPGTokR]
      exact congrArg ((t, d) :: ·) ih

private theorem checkOrbitAt_exists {S : Type*} (stepS : S → Option S) (s0 : S)
    (n : ℕ) (pred : S → Bool)
    (h : (match iterGuardedStack stepS n s0 with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepS n s0 = some s ∧ pred s = true := by
  cases hiter : iterGuardedStack stepS n s0 with
  | none => rw [hiter] at h; cases h
  | some s => rw [hiter] at h; exact ⟨s, rfl, h⟩

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h₁ : multiStep target_tm c₁ m = some c₂) (h₂ : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ := by
  unfold multiStep at h₁ h₂ ⊢
  rw [Nat.add_comm m n, Function.iterate_add_apply, h₁]
  exact h₂

private theorem append_assoc_lb (a b : List (Fin 2)) (s : ListBlank (Fin 2)) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem list_pow_succ' {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ l ^ n := rfl

private theorem list_pow_add' {α : Type*} (l : List α) (m n : ℕ) :
    l ^ (m + n) = l ^ m ++ l ^ n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, list_pow_succ', list_pow_succ', ih, List.append_assoc]

private theorem list_pow_len' {α : Type*} (w : List α) : ∀ n : ℕ, (w ^ n).length = w.length * n
  | 0 => rfl
  | n + 1 => by
      change (w ++ w ^ n).length = w.length * (n + 1)
      rw [List.length_append, list_pow_len' w n, Nat.mul_succ, Nat.add_comm]

private theorem pow_replicate {α : Type*} (x : α) : ∀ n : ℕ, ([x] : List α) ^ n = List.replicate n x
  | 0 => rfl
  | n + 1 => by
      change [x] ++ ([x] : List α) ^ n = List.replicate (n + 1) x
      rw [pow_replicate x n, List.replicate_succ]; rfl

private theorem list_pow_getElem?_append_bit {w : List (Fin 2)} (_hw : 0 < w.length) (k i : ℕ)
    (hi : i < w.length * k) : (w ^ k)[i]? = w[i % w.length]? := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
      rw [list_pow_succ']
      by_cases hlt : i < w.length
      · rw [List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
        have hsub : i - w.length < w.length * k := by
          rw [Nat.mul_succ] at hi; omega
        rw [ih (i - w.length) hsub]
        have hmod : (i - w.length) % w.length = i % w.length := by
          have : i = (i - w.length) + w.length := by omega
          conv_rhs => rw [this]
          simp [Nat.add_mod_right]
        rw [hmod]

-- ============================================================================
-- Section 3: Exact `normToPriorL` / `priorToNormL` Bijection & Validity
-- ============================================================================

private def validNormL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [_] => true
  | (.R0, d₁) :: (.R1, d₂) :: rest => decide (2 ≤ d₁) && validNormL ((.R1, d₂) :: rest)
  | (.R0, d₁) :: (.R01, d₂) :: rest =>
      decide (1 ≤ d₁) && decide (1 ≤ d₂) && validNormL ((.R01, d₂) :: rest)
  | (.R0, _) :: _ :: _ => false
  | (.R1, _) :: (.R01, _) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => (t₁ != t₂) && validNormL ((t₂, d₂) :: rest)

private theorem decide_min4_ge1 (d : ℕ) : decide (1 ≤ min d 4) = decide (1 ≤ d) := by
  cases d <;> simp

private theorem decide_min4_ge2 (d : ℕ) : decide (2 ≤ min d 4) = decide (2 ≤ d) := by
  rcases d with _ | _ | k <;> simp

private theorem winOkL_eq (t₁ t₂ : TokL) (d₁ d₂ : ℕ) (opt : Option (TokL × WordStackCountTag)) :
    guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, t₂ with
      | .R0, .R1 => decide (2 ≤ d₁)
      | .R0, .R01 => decide (1 ≤ d₁) && decide (1 ≤ d₂)
      | .R0, _ => false
      | .R1, .R01 => false
      | _, _ => t₁ != t₂ := by
  cases t₁ with
  | R0 =>
      cases t₂ with
      | R1 => exact decide_min4_ge2 d₁
      | R01 =>
          change (decide (1 ≤ min d₁ 4) && decide (1 ≤ min d₂ 4)) =
            (decide (1 ≤ d₁) && decide (1 ≤ d₂))
          rw [decide_min4_ge1, decide_min4_ge1]
      | R0 | R001 | R101 => rfl
  | R1 => cases t₂ <;> rfl
  | R01 => cases t₂ <;> rfl
  | R001 => cases t₂ <;> rfl
  | R101 => cases t₂ <;> rfl

private theorem checkWinTailL_eq_validNormL : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L) =
      validNormL L
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailL_eq_validNormL ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          change (guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
              guardSpec.tailOkL (t₂, tagWordStackCount d₂)) = validNormL [(t₁, d₁), (t₂, d₂)]
          rw [winOkL_eq]
          cases t₁ <;> cases t₂ <;> simp [guardSpec, validNormL]
      | cons g gs =>
          have hstep :
              (checkWordStackWindows guardSpec.winOkL ((t₁, d₁) :: (t₂, d₂) :: g :: gs) &&
                checkWordStackTail guardSpec.tailOkL ((t₁, d₁) :: (t₂, d₂) :: g :: gs)) =
              (guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
                  (some (g.1, tagWordStackCount g.2)) &&
                (checkWordStackWindows guardSpec.winOkL ((t₂, d₂) :: g :: gs) &&
                  checkWordStackTail guardSpec.tailOkL ((t₂, d₂) :: g :: gs))) := by
            exact Bool.and_assoc _ _ _
          rw [hstep, ih, winOkL_eq]
          cases t₁ <;> cases t₂ <;> simp [validNormL]

private theorem normToPriorL_cons_ne {t : TokL} (ht : t ≠ .R0) (d : ℕ) (rest : List (TokL × ℕ)) :
    normToPriorL ((t, d) :: rest) = (toPGTokL t, d) :: normToPriorL rest := by
  cases t <;> simp [normToPriorL] at ht ⊢

private theorem priorToNormL_cons_ne {t : PriorGuarded.TokL} (ht : t ≠ .R0) (d : ℕ)
    (rest : List (PriorGuarded.TokL × ℕ)) :
    priorToNormL ((t, d) :: rest) = (ofPGTokL t, d) :: priorToNormL rest := by
  cases t <;> simp [priorToNormL] at ht ⊢

private theorem enc_R0_R01_one (d : ℕ) (s : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> ((([0, 1] : List (Fin 2)) ^ 2) +> s) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> ((([1, 0, 1] : List (Fin 2)) ^ 1) +> s) := by
  rw [show ([0] : List (Fin 2)) ^ (d + 2) = ([0] : List (Fin 2)) ^ (d + 1) ++ [0] from by
    rw [show ([0] : List (Fin 2)) ^ (d + 1) ++ [0] = ([0] : List (Fin 2)) ^ (d + 1) ++ ([0] : List (Fin 2)) ^ 1 from rfl, ← list_pow_add']]
  rw [append_assoc_lb]
  rfl

private theorem enc_R0_R01_ge (d d₂ : ℕ) (s : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> ((([0, 1] : List (Fin 2)) ^ (d₂ + 3)) +> s) =
      (([0] : List (Fin 2)) ^ (d + 2)) +>
        ((([1, 0, 1] : List (Fin 2)) ^ 1) +> ((([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> s)) := by
  have h1 : (([0, 1] : List (Fin 2)) ^ (d₂ + 3)) +> s =
      (([0, 1] : List (Fin 2)) ^ 2) +> ((([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> s) := by
    rw [show d₂ + 3 = 2 + (d₂ + 1) by omega, list_pow_add', append_assoc_lb]
  rw [h1]
  exact enc_R0_R01_one d ((([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> s)

private theorem encGuardedHalf_R_eq (R : List (TokR × ℕ)) :
    encGuardedHalf specR R = encCounterHalf PriorGuarded.specR (toPGPairsR R) := by
  induction R with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      change (specR.word t ^ (specR.stride t * d + specR.offset t)) +> encGuardedHalf specR ps =
        (([] ++ PriorGuarded.specR.body (toPGTokR t) ^
          (PriorGuarded.specR.stride (toPGTokR t) * d + PriorGuarded.specR.offset (toPGTokR t))) ++ []) +>
          encCounterHalf PriorGuarded.specR (toPGPairsR ps)
      rw [ih]
      cases t <;> simp [specR, PriorGuarded.specR, toPGTokR]

private theorem enc_normR0 (d : ℕ) (r : List (PriorGuarded.TokL × ℕ)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf PriorGuarded.specL r =
      encCounterHalf PriorGuarded.specL (normR0 d r) := by
  cases r with
  | nil => exact (PriorGuarded.encR_R0 d []).symm
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 | R1 | R001 | R101 => exact (PriorGuarded.encR_R0 d _).symm
      | R01 =>
          rcases dg with _ | _ | d₂
          · exact (PriorGuarded.encR_R0 d _).symm
          · cases gs with
            | nil =>
                change (([0] : List (Fin 2)) ^ (d + 1)) +>
                    encCounterHalf PriorGuarded.specL [(.R01, 1)] =
                  encCounterHalf PriorGuarded.specL [(.R0, d + 1), (.R101, 0)]
                rw [PriorGuarded.encR_R01, PriorGuarded.encR_nil,
                    PriorGuarded.encR_R0, PriorGuarded.encR_R101, PriorGuarded.encR_nil]
                exact enc_R0_R01_one d (default : ListBlank (Fin 2))
            | cons q qs =>
                rcases q with ⟨tq, dq⟩
                cases tq with
                | R101 =>
                    change (([0] : List (Fin 2)) ^ (d + 1)) +>
                        encCounterHalf PriorGuarded.specL ((.R01, 1) :: (.R101, dq) :: qs) =
                      encCounterHalf PriorGuarded.specL ((.R0, d + 1) :: (.R101, dq + 1) :: qs)
                    rw [PriorGuarded.encR_R01, PriorGuarded.encR_R101,
                        PriorGuarded.encR_R0, PriorGuarded.encR_R101]
                    have hpow : ([1, 0, 1] : List (Fin 2)) ^ (dq + 1 + 1) +> encCounterHalf PriorGuarded.specL qs =
                        ([1, 0, 1] : List (Fin 2)) ^ 1 +> (([1, 0, 1] : List (Fin 2)) ^ (dq + 1) +>
                          encCounterHalf PriorGuarded.specL qs) := by
                      rw [show dq + 1 + 1 = 1 + (dq + 1) by omega, list_pow_add', append_assoc_lb]
                    rw [hpow]
                    exact enc_R0_R01_one d _
                | R0 | R1 | R01 | R001 =>
                    dsimp only [normR0]
                    rw [PriorGuarded.encR_R01 1, PriorGuarded.encR_R0 (d + 1), PriorGuarded.encR_R101 0]
                    exact enc_R0_R01_one d _
          · change (([0] : List (Fin 2)) ^ (d + 1)) +>
                encCounterHalf PriorGuarded.specL ((.R01, d₂ + 2) :: gs) =
              encCounterHalf PriorGuarded.specL ((.R0, d + 1) :: (.R101, 0) :: (.R01, d₂) :: gs)
            rw [PriorGuarded.encR_R01, PriorGuarded.encR_R0, PriorGuarded.encR_R101, PriorGuarded.encR_R01]
            exact enc_R0_R01_ge d d₂ (encCounterHalf PriorGuarded.specL gs)

private theorem encGuardedHalf_L_eq_normToPrior : ∀ L : List (TokL × ℕ),
    encGuardedHalf specL L = encCounterHalf PriorGuarded.specL (normToPriorL L)
  | [] => rfl
  | (.R0, d) :: rest => by
      have ih := encGuardedHalf_L_eq_normToPrior rest
      change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL rest =
        encCounterHalf PriorGuarded.specL (normR0 d (normToPriorL rest))
      rw [Nat.one_mul, ih]
      exact enc_normR0 d (normToPriorL rest)
  | (.R1, d) :: rest => by
      change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL rest =
        encCounterHalf PriorGuarded.specL ((.R1, d) :: normToPriorL rest)
      rw [Nat.one_mul, encGuardedHalf_L_eq_normToPrior rest, PriorGuarded.encR_R1]
  | (.R01, d) :: rest => by
      change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL rest =
        encCounterHalf PriorGuarded.specL ((.R01, d) :: normToPriorL rest)
      rw [Nat.one_mul, encGuardedHalf_L_eq_normToPrior rest, PriorGuarded.encR_R01]
  | (.R001, d) :: rest => by
      change (([0, 0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL rest =
        encCounterHalf PriorGuarded.specL ((.R001, d) :: normToPriorL rest)
      rw [Nat.one_mul, encGuardedHalf_L_eq_normToPrior rest, PriorGuarded.encR_R001]
  | (.R101, d) :: rest => by
      change (([1, 0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL rest =
        encCounterHalf PriorGuarded.specL ((.R101, d) :: normToPriorL rest)
      rw [Nat.one_mul, encGuardedHalf_L_eq_normToPrior rest, PriorGuarded.encR_R101]

private theorem validNormL_tail {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validNormL ((t₁, d₁) :: (t₂, d₂) :: rest) = true) :
    validNormL ((t₂, d₂) :: rest) = true := by
  cases t₁ <;> cases t₂ <;> simp [validNormL] at h ⊢ <;> tauto

private theorem validR_tail {t₁ t₂ : PriorGuarded.TokL} {d₁ d₂ : ℕ}
    {rest : List (PriorGuarded.TokL × ℕ)}
    (h : PriorGuarded.validR ((t₁, d₁) :: (t₂, d₂) :: rest) = true) :
    PriorGuarded.validR ((t₂, d₂) :: rest) = true := by
  cases t₁ <;> cases t₂ <;> simp [PriorGuarded.validR] at h ⊢ <;> tauto

private theorem normR0_head_tok (db : ℕ) (r : List (PriorGuarded.TokL × ℕ)) :
    ∃ db' tl, normR0 db r = (PriorGuarded.TokL.R0, db') :: tl := by
  cases r with
  | nil => exact ⟨db, [], rfl⟩
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 | R1 | R001 | R101 => exact ⟨db, (_, dg) :: gs, rfl⟩
      | R01 =>
          rcases dg with _ | _ | k
          · exact ⟨db, (.R01, 0) :: gs, rfl⟩
          · cases gs with
            | nil => exact ⟨db + 1, [(.R101, 0)], rfl⟩
            | cons p ps =>
                rcases p with ⟨tp, dp⟩
                cases tp with
                | R101 => exact ⟨db + 1, (.R101, dp + 1) :: ps, rfl⟩
                | R0 | R1 | R01 | R001 => exact ⟨db + 1, (.R101, 0) :: (_, dp) :: ps, rfl⟩
          · exact ⟨db + 1, (.R101, 0) :: (.R01, k) :: gs, rfl⟩

private theorem normToPriorL_head_tok (b : TokL) (db : ℕ) (xs : List (TokL × ℕ)) :
    ∃ db' tl, normToPriorL ((b, db) :: xs) = (toPGTokL b, db') :: tl := by
  cases b with
  | R1 | R01 | R001 | R101 => exact ⟨db, normToPriorL xs, rfl⟩
  | R0 => exact normR0_head_tok db (normToPriorL xs)

private theorem priorR0_head_tok (db' : ℕ) (r : List (TokL × ℕ)) :
    ∃ db'' tl, priorR0 db' r = (TokL.R0, db'') :: tl := by
  cases r with
  | nil => exact ⟨db' + 1, [], rfl⟩
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 | R1 | R01 | R001 => exact ⟨db' + 1, (_, dg) :: gs, rfl⟩
      | R101 =>
          rcases dg with _ | k
          · cases gs with
            | nil => exact ⟨db', [(.R01, 1)], rfl⟩
            | cons q qs =>
                rcases q with ⟨tq, dq⟩
                cases tq with
                | R01 => exact ⟨db', (.R01, dq + 2) :: qs, rfl⟩
                | R0 | R1 | R001 | R101 => exact ⟨db', (.R01, 1) :: (_, dq) :: qs, rfl⟩
          · exact ⟨db', (.R01, 1) :: (.R101, k) :: gs, rfl⟩

private theorem priorToNormL_head_tok (b : PriorGuarded.TokL) (db : ℕ)
    (xs : List (PriorGuarded.TokL × ℕ)) :
    ∃ db' tl, priorToNormL ((b, db) :: xs) = (ofPGTokL b, db') :: tl := by
  cases b with
  | R1 | R01 | R001 | R101 => exact ⟨db, priorToNormL xs, rfl⟩
  | R0 =>
      rcases db with _ | db'
      · exact ⟨0, priorToNormL xs, rfl⟩
      · exact priorR0_head_tok db' (priorToNormL xs)

private theorem guardedFrameBitLen_L_eq (t : TokL) (d : ℕ) :
    guardedFrameBitLen specL (t, d) = recordBitLen PriorGuarded.specL (toPGTokL t, d) := by
  cases t <;> simp [guardedFrameBitLen, recordBitLen, evalCounterRecord, specL,
    PriorGuarded.specL, toPGTokL, list_pow_len']

private theorem normToPriorL_props : ∀ L : List (TokL × ℕ),
    validNormL L = true →
      PriorGuarded.validR (normToPriorL L) = true ∧
      priorToNormL (normToPriorL L) = L ∧
      guardedStackBitLen specL L = stackRecordBitLen PriorGuarded.specL (normToPriorL L)
  | [] => fun _ => ⟨rfl, rfl, rfl⟩
  | [(t, d)] => fun h => by
      cases t with
      | R0 => simp [validNormL] at h
      | R1 => simp [normToPriorL, priorToNormL, PriorGuarded.validR, toPGTokL, ofPGTokL,
          guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, guardedFrameBitLen_L_eq]
      | R01 => simp [normToPriorL, priorToNormL, PriorGuarded.validR, toPGTokL, ofPGTokL,
          guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, guardedFrameBitLen_L_eq]
      | R001 => simp [normToPriorL, priorToNormL, PriorGuarded.validR, toPGTokL, ofPGTokL,
          guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, guardedFrameBitLen_L_eq]
      | R101 => simp [normToPriorL, priorToNormL, PriorGuarded.validR, toPGTokL, ofPGTokL,
          guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, guardedFrameBitLen_L_eq]
  | (t₁, d₁) :: (t₂, d₂) :: rest => fun h => by
      have ht_valid : validNormL ((t₂, d₂) :: rest) = true := validNormL_tail h
      obtain ⟨hvr, hrt, hbl⟩ := normToPriorL_props ((t₂, d₂) :: rest) ht_valid
      by_cases ht1_r0 : t₁ = .R0
      · subst ht1_r0
        cases t₂ with
        | R0 | R001 | R101 => simp [validNormL] at h
        | R1 =>
            have hd1 : 2 ≤ d₁ := by simp [validNormL] at h; exact h.1
            have h2 : normToPriorL ((.R1, d₂) :: rest) = (.R1, d₂) :: normToPriorL rest := rfl
            have hnorm : normToPriorL ((.R0, d₁) :: (.R1, d₂) :: rest) =
                (.R0, d₁) :: (.R1, d₂) :: normToPriorL rest := rfl
            rw [hnorm]
            rw [h2] at hvr hrt hbl
            refine ⟨?_, ?_, ?_⟩
            · simp [PriorGuarded.validR, hd1, hvr]
            · have hcons : priorToNormL ((.R0, d₁) :: (.R1, d₂) :: normToPriorL rest) =
                  (.R0, d₁) :: priorToNormL ((.R1, d₂) :: normToPriorL rest) := by
                rcases d₁ with _ | d₁' <;> rfl
              rw [hcons, hrt]
            · change guardedFrameBitLen specL (.R0, d₁) + guardedStackBitLen specL ((.R1, d₂) :: rest) =
                recordBitLen PriorGuarded.specL (.R0, d₁) +
                stackRecordBitLen PriorGuarded.specL ((.R1, d₂) :: normToPriorL rest)
              rw [hbl, guardedFrameBitLen_L_eq .R0 d₁]; rfl
        | R01 =>
            have hd1 : 1 ≤ d₁ ∧ 1 ≤ d₂ := by
              simp only [validNormL, Bool.and_eq_true, decide_eq_true_eq] at h
              exact h.1
            have h2 : normToPriorL ((.R01, d₂) :: rest) = (.R01, d₂) :: normToPriorL rest := rfl
            have hrt_rest : priorToNormL (normToPriorL rest) = rest := by
              have hrt' : (.R01, d₂) :: priorToNormL (normToPriorL rest) = (.R01, d₂) :: rest := by
                simpa [h2, priorToNormL_cons_ne (by decide : PriorGuarded.TokL.R01 ≠ .R0), ofPGTokL] using hrt
              injection hrt'
            have hvr_rest : PriorGuarded.validR (normToPriorL rest) = true := by
              rw [h2] at hvr
              cases hnr : normToPriorL rest with
              | nil => rfl
              | cons g gs =>
                  rw [hnr] at hvr
                  exact validR_tail hvr
            have hne_r01 : ∀ (c : ℕ) (tl : List (PriorGuarded.TokL × ℕ)),
                normToPriorL rest = (.R01, c) :: tl → False := by
              intro c tl heq
              rw [h2, heq] at hvr
              simp [PriorGuarded.validR] at hvr
            have hbl_tail : guardedStackBitLen specL rest =
                stackRecordBitLen PriorGuarded.specL (normToPriorL rest) := by
              rw [h2] at hbl
              change guardedFrameBitLen specL (.R01, d₂) + guardedStackBitLen specL rest =
                recordBitLen PriorGuarded.specL (.R01, d₂) +
                  stackRecordBitLen PriorGuarded.specL (normToPriorL rest) at hbl
              have hf := guardedFrameBitLen_L_eq .R01 d₂
              change guardedFrameBitLen specL (.R01, d₂) = recordBitLen PriorGuarded.specL (.R01, d₂) at hf
              omega
            rcases d₂ with _ | _ | k
            · omega
            · -- d₂ = 1
              cases hnr : normToPriorL rest with
              | nil =>
                  have hrest_nil : rest = [] := by rw [hnr] at hrt_rest; exact hrt_rest.symm
                  subst hrest_nil
                  have hnorm : normToPriorL [(.R0, d₁), (.R01, 1)] = [(.R0, d₁ + 1), (.R101, 0)] := rfl
                  rw [hnorm]
                  refine ⟨by simp [PriorGuarded.validR]; omega, rfl, ?_⟩
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, stackRecordBitLen, recordBitLen,
                    evalCounterRecord, specL, PriorGuarded.specL, list_pow_len']
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  by_cases htg01 : tg = .R01
                  · subst htg01; exact absurd hnr (hne_r01 dg gs)
                  · by_cases htg101 : tg = .R101
                    · subst htg101
                      have hnorm : normToPriorL ((.R0, d₁) :: (.R01, 1) :: rest) =
                          (.R0, d₁ + 1) :: (.R101, dg + 1) :: gs := by
                        show normR0 d₁ ((.R01, 1) :: normToPriorL rest) = _
                        rw [hnr]; rfl
                      rw [hnorm]
                      have hvr' : PriorGuarded.validR ((.R101, dg + 1) :: gs) = true := by
                        rw [hnr] at hvr_rest
                        cases gs with
                        | nil => rfl
                        | cons p ps => simpa [PriorGuarded.validR] using hvr_rest
                      have hrt_g : (.R101, dg) :: priorToNormL gs = rest := by
                        rw [hnr] at hrt_rest
                        exact hrt_rest
                      refine ⟨by simp [PriorGuarded.validR, hvr']; omega, ?_, ?_⟩
                      · change priorToNormL ((.R0, d₁ + 1) :: (.R101, dg + 1) :: gs) =
                            (.R0, d₁) :: (.R01, 1) :: rest
                        rw [← hrt_g]; rfl
                      · rw [hnr] at hbl_tail
                        change guardedFrameBitLen specL (.R0, d₁) +
                            (guardedFrameBitLen specL (.R01, 1) + guardedStackBitLen specL rest) =
                          recordBitLen PriorGuarded.specL (.R0, d₁ + 1) +
                            (recordBitLen PriorGuarded.specL (.R101, dg + 1) +
                              stackRecordBitLen PriorGuarded.specL gs)
                        rw [hbl_tail]
                        simp [guardedFrameBitLen, stackRecordBitLen, recordBitLen,
                          evalCounterRecord, specL, PriorGuarded.specL, list_pow_len']
                        omega
                    · have hnorm : normToPriorL ((.R0, d₁) :: (.R01, 1) :: rest) =
                          (.R0, d₁ + 1) :: (.R101, 0) :: (tg, dg) :: gs := by
                        show normR0 d₁ ((.R01, 1) :: normToPriorL rest) = _
                        rw [hnr]
                        cases tg with
                        | R0 | R1 | R01 | R001 => rfl
                        | R101 => exact absurd rfl htg101
                      rw [hnorm]
                      have hgs_valid : PriorGuarded.validR ((tg, dg) :: gs) = true := by
                        rw [hnr] at hvr_rest; exact hvr_rest
                      have hhead_ne : ∀ a b, priorToNormL ((tg, dg) :: gs) = (.R01, a) :: b → False := by
                        intro a b heq
                        obtain ⟨_, _, htk⟩ := priorToNormL_head_tok tg dg gs
                        rw [htk] at heq; injection heq with hfst _
                        have hfst' : ofPGTokL tg = .R01 := (Prod.mk.inj hfst).1
                        cases tg with
                        | R01 => exact htg01 rfl
                        | R0 | R1 | R001 | R101 => cases hfst'
                      have hmatch : priorToNormL ((.R0, d₁ + 1) :: (.R101, 0) :: (tg, dg) :: gs) =
                          (.R0, d₁) :: (.R01, 1) :: priorToNormL ((tg, dg) :: gs) := by
                        show priorR0 d₁ ((.R101, 0) :: priorToNormL ((tg, dg) :: gs)) = _
                        cases hp : priorToNormL ((tg, dg) :: gs) with
                        | nil => rfl
                        | cons p ps =>
                            rcases p with ⟨tp, dp⟩
                            cases tp with
                            | R01 => exact absurd hp (hhead_ne dp ps)
                            | R0 | R1 | R001 | R101 => rfl
                      refine ⟨?_, ?_, ?_⟩
                      · have h1 : PriorGuarded.validR ((.R101, 0) :: (tg, dg) :: gs) = true := by
                          cases tg with
                          | R0 | R1 | R001 => simp [PriorGuarded.validR, hgs_valid]
                          | R01 => exact absurd rfl htg01
                          | R101 => exact absurd rfl htg101
                        change (decide (2 ≤ d₁ + 1) && PriorGuarded.validR ((.R101, 0) :: (tg, dg) :: gs)) = true
                        rw [h1, Bool.and_true]
                        exact decide_eq_true (by omega)
                      · rw [hmatch, ← hnr, hrt_rest]
                      · rw [hnr] at hbl_tail
                        change guardedFrameBitLen specL (.R0, d₁) +
                            (guardedFrameBitLen specL (.R01, 1) + guardedStackBitLen specL rest) =
                          recordBitLen PriorGuarded.specL (.R0, d₁ + 1) +
                            (recordBitLen PriorGuarded.specL (.R101, 0) +
                              stackRecordBitLen PriorGuarded.specL ((tg, dg) :: gs))
                        rw [hbl_tail]
                        simp [guardedFrameBitLen, recordBitLen, evalCounterRecord,
                          specL, PriorGuarded.specL, list_pow_len']
                        omega
            · -- d₂ = k + 2
              have hnorm : normToPriorL ((.R0, d₁) :: (.R01, k + 2) :: rest) =
                  (.R0, d₁ + 1) :: (.R101, 0) :: (.R01, k) :: normToPriorL rest := rfl
              rw [hnorm]
              have hvr_r01 : PriorGuarded.validR ((.R01, k) :: normToPriorL rest) = true := by
                rw [h2] at hvr
                cases hnr : normToPriorL rest with
                | nil => rfl
                | cons g gs => rw [hnr] at hvr; simpa [PriorGuarded.validR] using hvr
              refine ⟨by simp [PriorGuarded.validR, hvr_r01]; omega, ?_, ?_⟩
              · change (.R0, d₁) :: (.R01, k + 2) :: priorToNormL (normToPriorL rest) = _
                rw [hrt_rest]
              · change guardedFrameBitLen specL (.R0, d₁) +
                    (guardedFrameBitLen specL (.R01, k + 2) + guardedStackBitLen specL rest) =
                  recordBitLen PriorGuarded.specL (.R0, d₁ + 1) +
                    (recordBitLen PriorGuarded.specL (.R101, 0) +
                      (recordBitLen PriorGuarded.specL (.R01, k) +
                        stackRecordBitLen PriorGuarded.specL (normToPriorL rest)))
                rw [hbl_tail]
                simp [guardedFrameBitLen, recordBitLen, evalCounterRecord,
                  specL, PriorGuarded.specL, list_pow_len']
                omega
      · have hnorm := normToPriorL_cons_ne ht1_r0 d₁ ((t₂, d₂) :: rest)
        rw [hnorm]
        obtain ⟨d₂', tl, htl⟩ := normToPriorL_head_tok t₂ d₂ rest
        refine ⟨?_, ?_, ?_⟩
        · rw [htl] at hvr ⊢
          cases t₁ with
          | R0 => exact absurd rfl ht1_r0
          | R1 => cases t₂ with
            | R01 | R1 => simp [validNormL] at h
            | R0 | R001 | R101 => exact hvr
          | R01 => cases t₂ with
            | R01 => simp [validNormL] at h
            | R0 | R1 | R001 | R101 => exact hvr
          | R001 => cases t₂ with
            | R001 => simp [validNormL] at h
            | R0 | R1 | R01 | R101 => exact hvr
          | R101 => cases t₂ with
            | R101 => simp [validNormL] at h
            | R0 | R1 | R01 | R001 => exact hvr
        · rw [priorToNormL_cons_ne (by cases t₁ <;> [exact absurd rfl ht1_r0; decide; decide; decide; decide]),
            of_toPGTokL, hrt]
        · change guardedFrameBitLen specL (t₁, d₁) + guardedStackBitLen specL ((t₂, d₂) :: rest) =
            recordBitLen PriorGuarded.specL (toPGTokL t₁, d₁) +
              stackRecordBitLen PriorGuarded.specL (normToPriorL ((t₂, d₂) :: rest))
          rw [hbl, guardedFrameBitLen_L_eq]

private theorem priorToNormL_props : ∀ R : List (PriorGuarded.TokL × ℕ),
    PriorGuarded.validR R = true →
      validNormL (priorToNormL R) = true ∧
      normToPriorL (priorToNormL R) = R ∧
      guardedStackBitLen specL (priorToNormL R) = stackRecordBitLen PriorGuarded.specL R
  | [] => fun _ => ⟨rfl, rfl, rfl⟩
  | [(t, d)] => fun h => by
      have hf : guardedFrameBitLen specL (ofPGTokL t, d) = recordBitLen PriorGuarded.specL (t, d) := by
        simpa [to_ofPGTokL] using guardedFrameBitLen_L_eq (ofPGTokL t) d
      cases t with
      | R0 => simp [PriorGuarded.validR] at h
      | R1 | R01 | R001 | R101 =>
          exact ⟨rfl, rfl, by
            change guardedFrameBitLen specL _ + 0 = recordBitLen PriorGuarded.specL _ + 0
            rw [hf]⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest => fun h => by
      have ht_valid : PriorGuarded.validR ((t₂, d₂) :: rest) = true := validR_tail h
      obtain ⟨hvn, hrt, hbl⟩ := priorToNormL_props ((t₂, d₂) :: rest) ht_valid
      by_cases ht1_r0 : t₁ = .R0
      · subst ht1_r0
        cases t₂ with
        | R0 | R01 | R001 => simp [PriorGuarded.validR] at h
        | R1 =>
            have hd1 : 2 ≤ d₁ := by simp [PriorGuarded.validR] at h; exact h.1
            have h2 : priorToNormL ((.R1, d₂) :: rest) = (.R1, d₂) :: priorToNormL rest := rfl
            rcases d₁ with _ | d₁'
            · omega
            · have hnorm : priorToNormL ((.R0, d₁' + 1) :: (.R1, d₂) :: rest) =
                  (.R0, d₁' + 1) :: (.R1, d₂) :: priorToNormL rest := rfl
              rw [hnorm]
              rw [h2] at hvn hrt hbl
              refine ⟨by simp [validNormL, hvn]; omega, ?_, ?_⟩
              · change (.R0, d₁' + 1) :: normToPriorL ((.R1, d₂) :: priorToNormL rest) = _
                rw [hrt]
              · change guardedFrameBitLen specL (.R0, d₁' + 1) +
                    guardedStackBitLen specL ((.R1, d₂) :: priorToNormL rest) =
                  recordBitLen PriorGuarded.specL (.R0, d₁' + 1) +
                    stackRecordBitLen PriorGuarded.specL ((.R1, d₂) :: rest)
                rw [hbl, guardedFrameBitLen_L_eq .R0 (d₁' + 1)]; rfl
        | R101 =>
            have hd1 : 2 ≤ d₁ := by simp [PriorGuarded.validR] at h; exact h.1
            rcases d₁ with _ | _ | d₁'
            · omega
            · omega
            have h2 : priorToNormL ((.R101, d₂) :: rest) = (.R101, d₂) :: priorToNormL rest := rfl
            have hrt_rest : normToPriorL (priorToNormL rest) = rest := by
              have hrt' : (.R101, d₂) :: normToPriorL (priorToNormL rest) = (.R101, d₂) :: rest := by
                simpa [h2, normToPriorL_cons_ne (by decide : TokL.R101 ≠ .R0), toPGTokL] using hrt
              injection hrt'
            have hvn_rest : validNormL (priorToNormL rest) = true := by
              rw [h2] at hvn
              cases hpr : priorToNormL rest with
              | nil => rfl
              | cons g gs =>
                  rw [hpr] at hvn
                  exact validNormL_tail hvn
            have hne_r101 : ∀ c tl, priorToNormL rest = (.R101, c) :: tl → False := by
              intro c tl heq
              rw [h2, heq] at hvn
              simp [validNormL] at hvn
            have hbl_tail : guardedStackBitLen specL (priorToNormL rest) =
                stackRecordBitLen PriorGuarded.specL rest := by
              rw [h2] at hbl
              change guardedFrameBitLen specL (.R101, d₂) +
                  guardedStackBitLen specL (priorToNormL rest) =
                recordBitLen PriorGuarded.specL (.R101, d₂) +
                  stackRecordBitLen PriorGuarded.specL rest at hbl
              have hf := guardedFrameBitLen_L_eq .R101 d₂
              change guardedFrameBitLen specL (.R101, d₂) = recordBitLen PriorGuarded.specL (.R101, d₂) at hf
              omega
            rcases d₂ with _ | k
            · -- d₂ = 0
              cases hpr : priorToNormL rest with
              | nil =>
                  have hnil : rest = [] := by rw [hpr] at hrt_rest; exact hrt_rest.symm
                  subst hnil
                  have hp : priorToNormL [(.R0, d₁' + 2), (.R101, 0)] =
                      [(.R0, d₁' + 1), (.R01, 1)] := rfl
                  rw [hp]
                  refine ⟨by simp [validNormL], rfl, ?_⟩
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, stackRecordBitLen,
                    recordBitLen, evalCounterRecord, specL, PriorGuarded.specL, list_pow_len']
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  by_cases htg101 : tg = .R101
                  · subst htg101; exact absurd hpr (hne_r101 dg gs)
                  · by_cases htg01 : tg = .R01
                    · subst htg01
                      have hp : priorToNormL ((.R0, d₁' + 2) :: (.R101, 0) :: rest) =
                          (.R0, d₁' + 1) :: (.R01, dg + 2) :: gs := by
                        show priorR0 (d₁' + 1) ((.R101, 0) :: priorToNormL rest) = _
                        rw [hpr]; rfl
                      rw [hp]
                      have hvn' : validNormL ((.R01, dg + 2) :: gs) = true := by
                        rw [hpr] at hvn_rest
                        cases gs with
                        | nil => rfl
                        | cons q qs => simpa [validNormL] using hvn_rest
                      have hrt_g : (.R01, dg) :: normToPriorL gs = rest := by
                        rw [hpr] at hrt_rest
                        exact hrt_rest
                      refine ⟨by simp [validNormL, hvn'], ?_, ?_⟩
                      · change normToPriorL ((.R0, d₁' + 1) :: (.R01, dg + 2) :: gs) =
                            (.R0, d₁' + 2) :: (.R101, 0) :: rest
                        rw [← hrt_g]; rfl
                      · rw [hpr] at hbl_tail
                        change guardedFrameBitLen specL (.R0, d₁' + 1) +
                            (guardedFrameBitLen specL (.R01, dg + 2) + guardedStackBitLen specL gs) =
                          recordBitLen PriorGuarded.specL (.R0, d₁' + 2) +
                            (recordBitLen PriorGuarded.specL (.R101, 0) +
                              stackRecordBitLen PriorGuarded.specL rest)
                        rw [← hbl_tail]
                        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, recordBitLen,
                          evalCounterRecord, specL, PriorGuarded.specL, list_pow_len']
                        omega
                    · have hp : priorToNormL ((.R0, d₁' + 2) :: (.R101, 0) :: rest) =
                          (.R0, d₁' + 1) :: (.R01, 1) :: (tg, dg) :: gs := by
                        show priorR0 (d₁' + 1) ((.R101, 0) :: priorToNormL rest) = _
                        rw [hpr]
                        cases tg with
                        | R0 | R1 | R001 | R101 => rfl
                        | R01 => exact absurd rfl htg01
                      rw [hp]
                      have hgs_vn : validNormL ((tg, dg) :: gs) = true := by
                        rw [hpr] at hvn_rest; exact hvn_rest
                      have hhead_ne : ∀ a b, normToPriorL ((tg, dg) :: gs) = (.R101, a) :: b → False := by
                        intro a b heq
                        obtain ⟨_, _, htk⟩ := normToPriorL_head_tok tg dg gs
                        rw [htk] at heq; injection heq with hfst _
                        have hfst' : toPGTokL tg = .R101 := (Prod.mk.inj hfst).1
                        cases tg with
                        | R101 => exact htg101 rfl
                        | R0 | R1 | R01 | R001 => cases hfst'
                      have hmatch : normToPriorL ((.R0, d₁' + 1) :: (.R01, 1) :: (tg, dg) :: gs) =
                          (.R0, d₁' + 2) :: (.R101, 0) :: normToPriorL ((tg, dg) :: gs) := by
                        show normR0 (d₁' + 1) ((.R01, 1) :: normToPriorL ((tg, dg) :: gs)) = _
                        cases hn : normToPriorL ((tg, dg) :: gs) with
                        | nil => rfl
                        | cons p ps =>
                            rcases p with ⟨tp, dp⟩
                            cases tp with
                            | R101 => exact absurd hn (hhead_ne dp ps)
                            | R0 | R1 | R01 | R001 => rfl
                      refine ⟨?_, ?_, ?_⟩
                      · have h1 : validNormL ((.R01, 1) :: (tg, dg) :: gs) = true := by
                          cases tg with
                          | R0 | R1 | R001 => simp [validNormL, hgs_vn]
                          | R01 => exact absurd rfl htg01
                          | R101 => exact absurd rfl htg101
                        change (decide (1 ≤ d₁' + 1) && decide (1 ≤ 1) &&
                          validNormL ((.R01, 1) :: (tg, dg) :: gs)) = true
                        rw [h1]
                        simp [show (1 : ℕ) ≤ d₁' + 1 by omega]
                      · rw [hmatch, ← hpr, hrt_rest]
                      · rw [hpr] at hbl_tail
                        change guardedFrameBitLen specL (.R0, d₁' + 1) +
                            (guardedFrameBitLen specL (.R01, 1) +
                              guardedStackBitLen specL ((tg, dg) :: gs)) =
                          recordBitLen PriorGuarded.specL (.R0, d₁' + 2) +
                            (recordBitLen PriorGuarded.specL (.R101, 0) +
                              stackRecordBitLen PriorGuarded.specL rest)
                        rw [hbl_tail]
                        simp [guardedFrameBitLen, recordBitLen, evalCounterRecord,
                          specL, PriorGuarded.specL, list_pow_len']
                        omega
            · -- d₂ = k + 1
              have hp : priorToNormL ((.R0, d₁' + 2) :: (.R101, k + 1) :: rest) =
                  (.R0, d₁' + 1) :: (.R01, 1) :: (.R101, k) :: priorToNormL rest := rfl
              rw [hp]
              have hvn_r101 : validNormL ((.R101, k) :: priorToNormL rest) = true := by
                rw [h2] at hvn
                cases hpr : priorToNormL rest with
                | nil => rfl
                | cons g gs => rw [hpr] at hvn; simpa [validNormL] using hvn
              refine ⟨by simp [validNormL, hvn_r101], ?_, ?_⟩
              · change (.R0, d₁' + 2) :: (.R101, k + 1) :: normToPriorL (priorToNormL rest) = _
                rw [hrt_rest]
              · change guardedFrameBitLen specL (.R0, d₁' + 1) +
                    (guardedFrameBitLen specL (.R01, 1) +
                      (guardedFrameBitLen specL (.R101, k) +
                        guardedStackBitLen specL (priorToNormL rest))) =
                  recordBitLen PriorGuarded.specL (.R0, d₁' + 2) +
                    (recordBitLen PriorGuarded.specL (.R101, k + 1) +
                      stackRecordBitLen PriorGuarded.specL rest)
                rw [hbl_tail]
                simp [guardedFrameBitLen, recordBitLen, evalCounterRecord,
                  specL, PriorGuarded.specL, list_pow_len']
                omega
      · rw [priorToNormL_cons_ne ht1_r0]
        obtain ⟨d₂', tl, htl⟩ := priorToNormL_head_tok t₂ d₂ rest
        refine ⟨?_, ?_, ?_⟩
        · rw [htl] at hvn ⊢
          cases t₁ with
          | R0 => exact absurd rfl ht1_r0
          | R1 => cases t₂ with
            | R01 | R1 => simp [PriorGuarded.validR] at h
            | R0 | R001 | R101 => exact hvn
          | R01 => cases t₂ with
            | R01 => simp [PriorGuarded.validR] at h
            | R0 | R1 | R001 | R101 => exact hvn
          | R001 => cases t₂ with
            | R001 => simp [PriorGuarded.validR] at h
            | R0 | R1 | R01 | R101 => exact hvn
          | R101 => cases t₂ with
            | R101 => simp [PriorGuarded.validR] at h
            | R0 | R1 | R01 | R001 => exact hvn
        · rw [normToPriorL_cons_ne (by cases t₁ <;> [exact absurd rfl ht1_r0; decide; decide; decide; decide]),
            to_ofPGTokL, hrt]
        · have hf : guardedFrameBitLen specL (ofPGTokL t₁, d₁) =
              recordBitLen PriorGuarded.specL (t₁, d₁) := by
            simpa [to_ofPGTokL] using guardedFrameBitLen_L_eq (ofPGTokL t₁) d₁
          change guardedFrameBitLen specL (ofPGTokL t₁, d₁) +
              guardedStackBitLen specL (priorToNormL ((t₂, d₂) :: rest)) =
            recordBitLen PriorGuarded.specL (t₁, d₁) +
              stackRecordBitLen PriorGuarded.specL ((t₂, d₂) :: rest)
          rw [hbl, hf]

private theorem evalStackCfg_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalStackCfg s = PriorGuarded.coreEvalCfg (toCore s) := by
  rcases s with ⟨m, L, R⟩
  cases m <;>
    simp [evalStackCfg, PriorGuarded.coreEvalCfg, PriorGuarded.cfgL, PriorGuarded.cfgR,
      toCore, toPGMode, encGuardedHalf_L_eq_normToPrior, encGuardedHalf_R_eq]

-- ============================================================================
-- Section 4: Subset-Construction DFA Equivalence on `TokR` (`ndDfaStates = 3`)
-- ============================================================================

private theorem dfaFold_eq_validLDfa : ∀ (R : List (TokR × ℕ)) (q : Fin 4),
    checkWordStackWindows guardSpec.winOkR R = true →
    ((R.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2)) q).val != 0) =
      match q.val with
      | 0 => false
      | 1 => PriorGuarded.validLDfa false (toPGPairsR R)
      | 2 => PriorGuarded.validLDfa true (toPGPairsR R)
      | _ => (PriorGuarded.validLDfa false (toPGPairsR R) ||
              PriorGuarded.validLDfa true (toPGPairsR R))
  | [], q, _ => by
      match q with | 0 | 1 | 2 | 3 => rfl
  | (t, d) :: rest, q, hw => by
      have hw_tail : checkWordStackWindows guardSpec.winOkR rest = true :=
        OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hw
      have hne_head : (match toPGPairsR rest with
          | [] => true
          | (t₂, _) :: _ => toPGTokR t != t₂) = true := by
        cases rest with
        | nil => rfl
        | cons g gs =>
            rcases g with ⟨tg, dg⟩
            have h1 : guardSpec.winOkR (t, tagWordStackCount d) (tg, tagWordStackCount dg)
                (gs.head?.map fun p => (p.1, tagWordStackCount p.2)) = true := by
              cases gs <;> simp [checkWordStackWindows] at hw <;>
                [exact hw; exact hw.1]
            cases t <;> cases tg <;> simp [guardSpec, toPGPairsR, toPGTokR] at h1 ⊢
      have ih := fun q' => dfaFold_eq_validLDfa rest q' hw_tail
      have hstep_sim : List.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2)) q ((t, d) :: rest) =
          List.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2))
            (dfaStep412 q (t, tagWordStackCount d)) rest := rfl
      rw [hstep_sim, ih (dfaStep412 q (t, tagWordStackCount d))]
      have hld : ∀ (b : Bool),
          PriorGuarded.validLDfa b (toPGPairsR ((t, d) :: rest)) =
            match t with
            | .L1 => PriorGuarded.validLDfa (if (d % 2 == 0) then !b else b) (toPGPairsR rest)
            | .L01 => PriorGuarded.validLDfa false (toPGPairsR rest)
            | .L001 => PriorGuarded.validLDfa false (toPGPairsR rest)
            | .L0001 => !b && PriorGuarded.validLDfa false (toPGPairsR rest) := by
        intro b
        change ((match toPGPairsR rest with | [] => true | (t₂, _) :: _ => toPGTokR t != t₂) &&
          match toPGTokR t with
          | .L1 => PriorGuarded.validLDfa (if d % 2 == 0 then !b else b) (toPGPairsR rest)
          | .L01 => PriorGuarded.validLDfa false (toPGPairsR rest)
          | .L001 => PriorGuarded.validLDfa false (toPGPairsR rest)
          | .L0001 => !b && PriorGuarded.validLDfa false (toPGPairsR rest)) = _
        rw [hne_head, Bool.true_and]
        cases t <;> rfl
      match q with
      | 0 => rfl
      | 1 =>
          rw [hld false]
          cases t with
          | L1 =>
              by_cases hev : d % 2 = 0
              · have h1 : dfaStep412 1 (.L1, tagWordStackCount d) = 2 := by
                  simp [dfaStep412, tagWordStackCount, hev]
                have h2 : (d % 2 == 0) = true := beq_iff_eq.mpr hev
                rw [h1, h2]; rfl
              · have h1 : dfaStep412 1 (.L1, tagWordStackCount d) = 1 := by
                  simp [dfaStep412, tagWordStackCount, hev]
                have h2 : (d % 2 == 0) = false := beq_false_of_ne hev
                rw [h1, h2]; rfl
          | L01 => rfl
          | L001 => rfl
          | L0001 => rfl
      | 2 =>
          rw [hld true]
          cases t with
          | L1 =>
              by_cases hev : d % 2 = 0
              · have h1 : dfaStep412 2 (.L1, tagWordStackCount d) = 1 := by
                  simp [dfaStep412, tagWordStackCount, hev]
                have h2 : (d % 2 == 0) = true := beq_iff_eq.mpr hev
                rw [h1, h2]; rfl
              · have h1 : dfaStep412 2 (.L1, tagWordStackCount d) = 2 := by
                  simp [dfaStep412, tagWordStackCount, hev]
                have h2 : (d % 2 == 0) = false := beq_false_of_ne hev
                rw [h1, h2]; rfl
          | L01 => rfl
          | L001 => rfl
          | L0001 => rfl
      | 3 =>
          rw [hld false, hld true]
          cases t with
          | L1 =>
              by_cases hev : d % 2 = 0
              · have h1 : dfaStep412 3 (.L1, tagWordStackCount d) = 3 := by
                  simp [dfaStep412, tagWordStackCount, hev]
                have h2 : (d % 2 == 0) = true := beq_iff_eq.mpr hev
                rw [h1, h2]; exact Bool.or_comm _ _
              · have h1 : dfaStep412 3 (.L1, tagWordStackCount d) = 3 := by
                  simp [dfaStep412, tagWordStackCount, hev]
                have h2 : (d % 2 == 0) = false := beq_false_of_ne hev
                rw [h1, h2]; rfl
          | L01 => exact (Bool.or_self _).symm
          | L001 => exact (Bool.or_self _).symm
          | L0001 =>
              change PriorGuarded.validLDfa false (toPGPairsR rest) =
                ((!false && PriorGuarded.validLDfa false (toPGPairsR rest)) ||
                 (!true && PriorGuarded.validLDfa false (toPGPairsR rest)))
              simp

private theorem validLDfa_imp_winOkR : ∀ (b : Bool) (R : List (TokR × ℕ)),
    PriorGuarded.validLDfa b (toPGPairsR R) = true →
      checkWordStackWindows guardSpec.winOkR R = true
  | _, [] => fun _ => rfl
  | _, [_] => fun _ => rfl
  | b, (t₁, d₁) :: (t₂, d₂) :: rest => fun h => by
      simp only [toPGPairsR, List.map_cons, PriorGuarded.validLDfa, Bool.and_eq_true] at h
      have hne : (t₁ != t₂) = true := by
        cases t₁ <;> cases t₂ <;> simp [toPGTokR] at h ⊢
      have hrest : checkWordStackWindows guardSpec.winOkR ((t₂, d₂) :: rest) = true := by
        cases t₁ with
        | L1 => exact validLDfa_imp_winOkR _ ((t₂, d₂) :: rest) h.2
        | L01 | L001 => exact validLDfa_imp_winOkR false ((t₂, d₂) :: rest) h.2
        | L0001 =>
            have h2 := (Bool.and_eq_true _ _ |>.mp h.2).2
            exact validLDfa_imp_winOkR false ((t₂, d₂) :: rest) h2
      cases rest with
      | nil => simpa [checkWordStackWindows, guardSpec] using hne
      | cons g gs =>
          simp only [checkWordStackWindows, guardSpec, Bool.and_eq_true]
          exact ⟨hne, hrest⟩

private theorem evalOneSidedValid_iff_parts_local (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      validNormL s.L = true ∧
      (match s.mode with
       | .mCL =>
           PriorGuarded.validLDfa false (toPGPairsR s.R) = true ∨
           PriorGuarded.validLDfa true (toPGPairsR s.R) = true
       | .mAR => PriorGuarded.validARL (toPGPairsR s.R) = true) := by
  rcases s with ⟨m, L, R⟩
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  have hL_eq : (checkWordStackWindows guardSpec.winOkL L = true ∧
      checkWordStackTail guardSpec.tailOkL L = true) ↔ validNormL L = true := by
    rw [← Bool.and_eq_true, checkWinTailL_eq_validNormL]
  have hd_true : guardSpec.headOkL m ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := rfl
  have ht_true : checkWordStackTail guardSpec.tailOkR R = true := by
    induction R with | nil => rfl | cons _ rs ih => cases rs <;> [rfl; exact ih]
  cases m with
  | mCL =>
      constructor
      · rintro ⟨_, _, hwL, hwR, htL, _, hdfa⟩
        refine ⟨hL_eq.mp ⟨hwL, htL⟩, ?_⟩
        have hfold := dfaFold_eq_validLDfa R 3 hwR
        change ((R.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2)) 3).val != 0) = true at hdfa
        rw [hfold] at hdfa
        exact Bool.or_eq_true _ _ |>.mp hdfa
      · rintro ⟨hvL, hvR⟩
        have ⟨hwL, htL⟩ := hL_eq.mpr hvL
        have hwR : checkWordStackWindows guardSpec.winOkR R = true := by
          rcases hvR with h | h <;> exact validLDfa_imp_winOkR _ R h
        have hfold := dfaFold_eq_validLDfa R 3 hwR
        refine ⟨rfl, rfl, hwL, hwR, htL, ht_true, ?_⟩
        change ((R.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2)) 3).val != 0) = true
        rw [hfold]
        exact (Bool.or_eq_true _ _).mpr hvR
  | mAR =>
      constructor
      · rintro ⟨_, hhd, hwL, hwR, htL, _, hdfa⟩
        refine ⟨hL_eq.mp ⟨hwL, htL⟩, ?_⟩
        change ((R.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2)) 3).val != 0) = true at hdfa
        rw [dfaFold_eq_validLDfa R 3 hwR] at hdfa
        cases R with
        | nil => simp [guardSpec] at hhd
        | cons f rs =>
            rcases f with ⟨t, d⟩
            cases t with
            | L001 | L0001 =>
                cases rs <;> simp [guardSpec, tagWordStackCount] at hhd
            | L01 =>
                simp only [toPGPairsR, List.map_cons, toPGTokR, PriorGuarded.validLDfa,
                  PriorGuarded.validARL, Bool.or_self] at hdfa ⊢
                exact hdfa
            | L1 =>
                cases rs with
                | nil =>
                    simp [guardSpec, tagWordStackCount] at hhd
                    have hd0 : d = 0 := by omega
                    subst hd0; rfl
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 | L0001 => simp [guardSpec, tagWordStackCount] at hhd
                    | L01 =>
                        simp [guardSpec, tagWordStackCount] at hhd
                        have hd0 : d = 0 := by omega
                        subst hd0
                        simp [toPGPairsR, toPGTokR, PriorGuarded.validLDfa, Bool.and_eq_true] at hdfa
                        simpa [toPGPairsR, toPGTokR, PriorGuarded.validARL, PriorGuarded.validLDfa] using hdfa
                    | L001 =>
                        simp [guardSpec, tagWordStackCount] at hhd
                        have hd0 : d = 0 := by omega
                        subst hd0
                        simp [toPGPairsR, toPGTokR, PriorGuarded.validLDfa, Bool.and_eq_true] at hdfa
                        simpa [toPGPairsR, toPGTokR, PriorGuarded.validARL, PriorGuarded.validLDfa] using hdfa
      · rintro ⟨hvL, hvR⟩
        have ⟨hwL, htL⟩ := hL_eq.mpr hvL
        have hhd_hw_dfa :
            guardSpec.headOkR .mAR ((R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
            checkWordStackWindows guardSpec.winOkR R = true ∧
            (PriorGuarded.validLDfa false (toPGPairsR R) || PriorGuarded.validLDfa true (toPGPairsR R)) = true := by
          cases R with
          | nil => simp [toPGPairsR, PriorGuarded.validARL] at hvR
          | cons f rs =>
              rcases f with ⟨t, d⟩
              cases t with
              | L001 | L0001 => simp [toPGPairsR, toPGTokR, PriorGuarded.validARL] at hvR
              | L01 =>
                  have hld : PriorGuarded.validLDfa false (toPGPairsR ((.L01, d) :: rs)) = true := by
                    simpa [toPGPairsR, toPGTokR, PriorGuarded.validARL] using hvR
                  refine ⟨?_, validLDfa_imp_winOkR false _ hld, by simp [hld]⟩
                  cases rs <;> rfl
              | L1 =>
                  cases d with
                  | succ _ =>
                      cases rs with
                      | nil => simp [toPGPairsR, toPGTokR, PriorGuarded.validARL] at hvR
                      | cons g _ => cases g.1 <;> simp [toPGPairsR, toPGTokR, PriorGuarded.validARL] at hvR
                  | zero =>
                      cases rs with
                      | nil => exact ⟨rfl, rfl, rfl⟩
                      | cons g gs =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | L1 | L0001 => simp [toPGPairsR, toPGTokR, PriorGuarded.validARL] at hvR
                          | L01 =>
                              have hld : PriorGuarded.validLDfa false (toPGPairsR ((.L01, dg) :: gs)) = true := by
                                simpa [toPGPairsR, toPGTokR, PriorGuarded.validARL] using hvR
                              have hwt := validLDfa_imp_winOkR false _ hld
                              refine ⟨rfl, ?_, ?_⟩
                              · cases gs <;> [rfl; exact (Bool.and_eq_true _ _).mpr ⟨rfl, hwt⟩]
                              · have htr : PriorGuarded.validLDfa true (toPGPairsR ((.L1, 0) :: (.L01, dg) :: gs)) = true := by
                                  change (true && PriorGuarded.validLDfa false (toPGPairsR ((.L01, dg) :: gs))) = true
                                  exact hld
                                simp [htr]
                          | L001 =>
                              have hld : PriorGuarded.validLDfa false (toPGPairsR ((.L001, dg) :: gs)) = true := by
                                simpa [toPGPairsR, toPGTokR, PriorGuarded.validARL] using hvR
                              have hwt := validLDfa_imp_winOkR false _ hld
                              refine ⟨rfl, ?_, ?_⟩
                              · cases gs <;> [rfl; exact (Bool.and_eq_true _ _).mpr ⟨rfl, hwt⟩]
                              · have htr : PriorGuarded.validLDfa true (toPGPairsR ((.L1, 0) :: (.L001, dg) :: gs)) = true := by
                                  change (true && PriorGuarded.validLDfa false (toPGPairsR ((.L001, dg) :: gs))) = true
                                  exact hld
                                simp [htr]
        refine ⟨rfl, hhd_hw_dfa.1, hwL, hhd_hw_dfa.2.1, htL, ht_true, ?_⟩
        change ((R.foldl (fun x f => dfaStep412 x (f.1, tagWordStackCount f.2)) 3).val != 0) = true
        rw [dfaFold_eq_validLDfa R 3 hhd_hw_dfa.2.1]
        exact hhd_hw_dfa.2.2

private theorem evalOneSidedValid_imp_prior (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) :
    PriorGuarded.coreValidState (toCore s) = true := by
  obtain ⟨hvL, hvR⟩ := (evalOneSidedValid_iff_parts_local s).mp hv
  have ⟨hR_pg, _, _⟩ := normToPriorL_props s.L hvL
  rcases s with ⟨m, L, R⟩
  cases m with
  | mCL =>
      simp only [PriorGuarded.coreValidState, toCore, toPGMode, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨hR_pg, hvR⟩
  | mAR =>
      simp only [PriorGuarded.coreValidState, toCore, toPGMode, Bool.and_eq_true]
      exact ⟨hR_pg, hvR⟩

private theorem prior_imp_evalOneSidedValid (c : PriorGuarded.CoreState)
    (hv : PriorGuarded.coreValidState c = true) :
    evalOneSidedValid guardSpec (ofCore c) = true := by
  rcases c with ⟨m, L, R⟩
  simp only [PriorGuarded.coreValidState, Bool.and_eq_true] at hv
  obtain ⟨hvn, _, _⟩ := priorToNormL_props R hv.1
  rw [evalOneSidedValid_iff_parts_local]
  cases m with
  | mCL =>
      refine ⟨hvn, ?_⟩
      change PriorGuarded.validLDfa false (toPGPairsR (ofPGPairsR L)) = true ∨
        PriorGuarded.validLDfa true (toPGPairsR (ofPGPairsR L)) = true
      rw [to_ofPGPairsR]
      exact (Bool.or_eq_true _ _).mp hv.2
  | mAR =>
      refine ⟨hvn, ?_⟩
      change PriorGuarded.validARL (toPGPairsR (ofPGPairsR L)) = true
      rw [to_ofPGPairsR]
      exact hv.2

-- ============================================================================
-- Section 5: Structural Frame Hygiene (`NoAdjNonPrimRawNonComm`, etc.)
-- ============================================================================

private theorem rot_eq_period_lt' {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : i + p < w.length) :
    w[i]? = w[i + p]? := by
  have h := congrArg (fun l => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega),
    List.getElem?_drop, Nat.add_comm p i] at h
  exact h.symm

private theorem rot_eq_period_tail' {w : List (Fin 2)} {p j : ℕ}
    (hp : p ≤ w.length) (hj : j < p) (hrot : w.drop p ++ w.take p = w) :
    w[w.length - p + j]? = w[j]? := by
  have h := congrArg (fun l => l[w.length - p + j]?) hrot
  have hge : (w.drop p).length ≤ w.length - p + j := by rw [List.length_drop]; omega
  rw [List.getElem?_append_right hge] at h
  have hidx : w.length - p + j - (w.drop p).length = j := by rw [List.length_drop]; omega
  rw [hidx] at h
  rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take] at h
  simpa [List.getElem?_eq_getElem (by omega : j < w.length)] using h.symm

private theorem rot_eq_mod {w : List (Fin 2)} {p : ℕ} (hp : 1 ≤ p) (_hle : p ≤ w.length)
    (hrot : w.drop p ++ w.take p = w) : ∀ i, i < w.length → w[i]? = w[i % p]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      by_cases hlt : i < p
      · rw [Nat.mod_eq_of_lt hlt]
      · have h1 := rot_eq_period_lt' hrot (i := i - p) (by omega)
        have heq : i - p + p = i := by omega
        rw [heq] at h1
        rw [← h1, ih (i - p) (by omega) (by omega)]
        have : (i - p) % p = i % p := by
          conv_rhs => rw [show i = (i - p) + p by omega]
          simp [Nat.add_mod_right]
        rw [this]

private theorem proper_power_witness {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p ≤ w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  by_cases hlen2 : w.length < 2
  · simp [hlen2] at h
  · simp only [hlen2, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨i, hi, hmod, hrot⟩
    have hdiv : i + 1 ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
    rcases hdiv with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> omega
    refine ⟨i + 1, by omega, ?_, hmod, hrot⟩
    rw [hq, Nat.mul_comm 2 (i + 1)]
    exact Nat.mul_le_mul_left (i + 1) hq2

/-- Unified proper-power exclusion for `(x^a ++ y^b)` where `x ≠ y`. -/
private theorem not_pp_bit_bit {x y : Fin 2} (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower (([x] : List (Fin 2)) ^ a ++ ([y] : List (Fin 2)) ^ b) = false := by
  by_contra h
  have ht : gsIsProperPower (([x] ^ a) ++ ([y] ^ b)) = true := by
    cases hp : gsIsProperPower (([x] ^ a) ++ ([y] ^ b)) <;> simp_all
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness ht
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [list_pow_len']
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [list_pow_len']
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ ([y] ^ b)).length = a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p < a
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_append_bit (by simp : 1 ≤ ([y] : List (Fin 2)).length) b _ (by simp; omega),
      List.getElem?_append_left (by rw [hlenA]; omega),
      list_pow_getElem?_append_bit (by simp : 1 ≤ ([x] : List (Fin 2)).length) a (p - 1) (by simp; omega)] at heq
    simp only [List.length_singleton, Nat.mod_one, List.getElem?_cons_zero] at heq
    exact hne (Option.some.inj heq).symm
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, List.getElem?_append_left (by rw [hlenA]; omega),
      list_pow_getElem?_append_bit (by simp : 1 ≤ ([x] : List (Fin 2)).length) a 0 (by simp; omega),
      List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_append_bit (by simp : 1 ≤ ([y] : List (Fin 2)).length) b (p - a) (by rw [hlen] at hp2; simp; omega)] at heq
    simp only [List.length_singleton, Nat.mod_one, List.getElem?_cons_zero] at heq
    exact hne (Option.some.inj heq)

/-- In `(0^m ++ [1])^a ++ (0^n ++ [1])^b` (`m ≠ n`), check symbol at offset `j` from left vs right. -/
private theorem getElem?_zeros1 (m a i : ℕ) (hi : i < (m + 1) * a) :
    ((List.replicate m (0 : Fin 2) ++ [1]) ^ a)[i]? =
      some (if i % (m + 1) = m then (1 : Fin 2) else 0) := by
  have hlen : (List.replicate m (0 : Fin 2) ++ [1]).length = m + 1 := by simp
  rw [list_pow_getElem?_append_bit (by rw [hlen]; omega) a i (by rw [hlen]; exact hi), hlen]
  have hmod : i % (m + 1) < m + 1 := Nat.mod_lt i (by omega)
  by_cases hm : i % (m + 1) = m
  · rw [if_pos hm, hm, List.getElem?_append_right (by simp), List.length_replicate,
      Nat.sub_self]; rfl
  · rw [if_neg hm, List.getElem?_append_left (by simp; omega)]
    simp [show i % (m + 1) < m by omega]

private theorem not_pp_zeros1 {m n : ℕ} (hmn : m ≠ n) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower
      ((List.replicate m (0 : Fin 2) ++ [1]) ^ a ++
       (List.replicate n (0 : Fin 2) ++ [1]) ^ b) = false := by
  by_contra h
  set wm := List.replicate m (0 : Fin 2) ++ [1]
  set wn := List.replicate n (0 : Fin 2) ++ [1]
  have ht : gsIsProperPower (wm ^ a ++ wn ^ b) = true := by
    cases hp : gsIsProperPower (wm ^ a ++ wn ^ b) <;> simp_all
  obtain ⟨p, hp1, hp2, hdiv, hrot⟩ := proper_power_witness ht
  have hlm : wm.length = m + 1 := by simp [wm]
  have hln : wn.length = n + 1 := by simp [wn]
  have hlenA : (wm ^ a).length = (m + 1) * a := by rw [list_pow_len', hlm]
  have hlenB : (wn ^ b).length = (n + 1) * b := by rw [list_pow_len', hln]
  have hlen : (wm ^ a ++ wn ^ b).length = (m + 1) * a + (n + 1) * b := by
    rw [List.length_append, hlenA, hlenB]
  set w := wm ^ a ++ wn ^ b
  have getA : ∀ i, i < (m + 1) * a → w[i]? = some (if i % (m + 1) = m then 1 else 0) := by
    intro i hi; rw [List.getElem?_append_left (by rw [hlenA]; exact hi)]
    exact getElem?_zeros1 m a i hi
  have getB : ∀ j, j < (n + 1) * b →
      w[(m + 1) * a + j]? = some (if j % (n + 1) = n then 1 else 0) := by
    intro j hj
    rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      show (m + 1) * a + j - (m + 1) * a = j by omega]
    exact getElem?_zeros1 n b j hj
  -- Since `w` is p-periodic, compare position `0..min m n` at start `0` vs at `w.length - n - 1`
  have hlt_or : ∀ d : ℕ, d < min m n + 1 → d < w.length := by
    intro d hd; rw [hlen]; have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha; omega
  have hwrap : ∀ i, i + 1 ≤ p → w[i]? = w[w.length - p + i]? := fun i hi =>
    (rot_eq_period_tail' (by omega) (by omega) hrot).symm
  -- First, check index 0..m in left vs `p`-periodic offset into wn^b (at index `w.length - p`)
  by_cases hpm : (m + 1) * a ≤ p
  · -- Then `p` starts inside `wn^b`, so `w.length - p ≤ (n+1)*b`
    -- `w[w.length - 1] = 1`, compare from end of `w` back to `0..n` inside `wm^a`
    have hnb_pos : n + 1 ≤ (n + 1) * b := Nat.le_mul_of_pos_right _ hb
    have hma_pos : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha
    have hlast1 : w[w.length - 1]? = some 1 := by
      have hlen1 : w.length - 1 = (m + 1) * a + ((n + 1) * b - 1) := by rw [hlen]; omega
      rw [hlen1, getB _ (by omega)]
      have hm1 : ((n + 1) * b - 1) % (n + 1) = n := by
        rcases b with _ | b'
        · omega
        · have he : (n + 1) * (b' + 1) - 1 = n + (n + 1) * b' := by
            rw [Nat.mul_succ]; omega
          rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [hm1]
    by_cases hgt : m < n
    · have hkp : w[p + m]? = some 1 := by
        have hm_lt : m < (m + 1) * a := by
          have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha; omega
        have hrotm := rot_eq_period_lt' hrot (i := m) (by
          have : p + (m + 1) ≤ (m + 1) * a + (n + 1) * b := by
            rw [hlen] at hp2
            have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha
            omega
          rw [hlen]; omega)
        rw [Nat.add_comm m p] at hrotm
        rw [getA m hm_lt] at hrotm
        simp only [Nat.mod_eq_of_lt (by omega : m < m + 1), ↓reduceIte] at hrotm
        exact hrotm.symm
      have hp1_eq : w[p - 1]? = some 1 := by
        have ht0 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
        rw [show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega] at ht0
        exact ht0.symm.trans hlast1
      by_cases hpeq : p = (m + 1) * a
      · have hm_ltB : m < (n + 1) * b := by
          have : n + 1 ≤ (n + 1) * b := Nat.le_mul_of_pos_right _ hb; omega
        rw [hpeq, getB m hm_ltB] at hkp
        simp [Nat.mod_eq_of_lt (by omega : m < n + 1), show m ≠ n by omega] at hkp
      · have hp_in : p - 1 - (m + 1) * a < (n + 1) * b := by rw [hlen] at hp2; omega
        rw [show p - 1 = (m + 1) * a + (p - 1 - (m + 1) * a) by omega, getB _ hp_in] at hp1_eq
        have hmod1 : (p - 1 - (m + 1) * a) % (n + 1) = n := by
          split_ifs at hp1_eq with hc; exact hc; cases hp1_eq
        have hpm_ltB : p - (m + 1) * a + m < (n + 1) * b := by
          rw [hlen] at hp2
          have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha
          omega
        rw [show p + m = (m + 1) * a + (p - (m + 1) * a + m) by omega,
            getB _ hpm_ltB] at hkp
        have hmod2 : (p - (m + 1) * a + m) % (n + 1) = m := by
          have : p - (m + 1) * a + m = (p - 1 - (m + 1) * a) + 1 + m := by omega
          rw [this, Nat.add_mod, show ((p - 1 - (m + 1) * a) + 1) % (n + 1) = 0 by
            rw [Nat.add_mod, hmod1]; simp [Nat.mod_self]]
          simp [Nat.mod_eq_of_lt (by omega : m < n + 1)]
        simp [hmod2, show m ≠ n by omega] at hkp
    · have hlt : n < m := by omega
      have hn_ltA : n < (m + 1) * a := by
        have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha; omega
      have hnp_lt : n + p < w.length := by
        rw [hlen] at hp2 ⊢; omega
      have hstart_end : w[p + n]? = w[n]? := by
        have h := (rot_eq_period_lt' hrot (i := n) hnp_lt).symm
        rwa [Nat.add_comm n p] at h
      have hn0 : w[n]? = some 0 := by
        rw [getA n hn_ltA]
        simp [Nat.mod_eq_of_lt (by omega : n < m + 1), show n ≠ m by omega]
      by_cases hpeq : p = (m + 1) * a
      · have h1 : w[p + n]? = some 1 := by
          have : n + 1 ≤ (n + 1) * b := Nat.le_mul_of_pos_right _ hb
          rw [hpeq, getB n (by omega)]
          simp [Nat.mod_eq_of_lt (by omega : n < n + 1)]
        rw [h1, hn0] at hstart_end; cases hstart_end
      · have hp_last1 : w[p - 1]? = some 1 := by
          have ht0 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
          rw [show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega] at ht0
          exact ht0.symm.trans hlast1
        have hp_in : p - 1 - (m + 1) * a < (n + 1) * b := by rw [hlen] at hp2; omega
        rw [show p - 1 = (m + 1) * a + (p - 1 - (m + 1) * a) by omega, getB _ hp_in] at hp_last1
        have hmod1 : (p - 1 - (m + 1) * a) % (n + 1) = n := by
          split_ifs at hp_last1 with hc; exact hc; cases hp_last1
        have hpn_ltB : p - (m + 1) * a + n < (n + 1) * b := by
          rw [hlen] at hp2; omega
        have hpn1 : w[p + n]? = some 1 := by
          rw [show p + n = (m + 1) * a + (p - (m + 1) * a + n) by omega,
              getB _ hpn_ltB]
          have hmod2 : (p - (m + 1) * a + n) % (n + 1) = n := by
            have : p - (m + 1) * a + n = (p - 1 - (m + 1) * a) + 1 + n := by omega
            rw [this, Nat.add_mod, show ((p - 1 - (m + 1) * a) + 1) % (n + 1) = 0 by
              rw [Nat.add_mod, hmod1]; simp [Nat.mod_self]]
            simp [Nat.mod_eq_of_lt (by omega : n < n + 1)]
          simp [hmod2]
        rw [hpn1, hn0] at hstart_end; cases hstart_end
  · -- `p < (m + 1) * a`
    have hnb_ge : n + 1 ≤ (n + 1) * b := Nat.le_mul_of_pos_right _ hb
    have hma_ge : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha
    have hlast1 : w[p - 1]? = some 1 := by
      have ht0 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
      rw [show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega] at ht0
      have hwlast : w[w.length - 1]? = some 1 := by
        have hlen1 : w.length - 1 = (m + 1) * a + ((n + 1) * b - 1) := by rw [hlen]; omega
        rw [hlen1, getB _ (by omega)]
        rcases b with _ | b'
        · omega
        · have hm1 : ((n + 1) * (b' + 1) - 1) % (n + 1) = n := by
            have he : (n + 1) * (b' + 1) - 1 = n + (n + 1) * b' := by
              rw [Nat.mul_succ]; omega
            rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp [hm1]
      exact ht0.symm.trans hwlast
    rw [getA (p - 1) (by omega)] at hlast1
    have hpm1 : (p - 1) % (m + 1) = m := by
      split_ifs at hlast1 with hc; exact hc; cases hlast1
    have hpdvd : p % (m + 1) = 0 := by
      have : p = (p - 1) + 1 := by omega
      rw [this, Nat.add_mod, hpm1]; simp [Nat.mod_self]
    have hdv_mp : m + 1 ∣ p := Nat.dvd_of_mod_eq_zero hpdvd
    have hdv_pw : p ∣ w.length := Nat.dvd_of_mod_eq_zero hdiv
    have hdv_mw : m + 1 ∣ w.length := Nat.dvd_trans hdv_mp hdv_pw
    have hdv_mnb : m + 1 ∣ (n + 1) * b := by
      have h1 : m + 1 ∣ (m + 1) * a := ⟨a, rfl⟩
      rw [hlen] at hdv_mw
      exact (Nat.dvd_add_right h1).mp hdv_mw
    rcases hdv_mp with ⟨r, hr⟩
    have hr_pos : 1 ≤ r := by
      rcases r with _ | r'
      · simp at hr; omega
      · omega
    rcases hdv_pw with ⟨q, hq⟩
    have hq_pos : 2 ≤ q := by
      rcases q with _ | _ | q'
      · rw [Nat.mul_zero] at hq; omega
      · rw [Nat.mul_one] at hq; omega
      · omega
    by_cases hgt : m < n
    · have hlt_m : m + 1 < (n + 1) * b := by omega
      have heq := rot_eq_mod hp1 (by rw [hlen]; omega) hrot (w.length - 1 - (m + 1)) (by rw [hlen]; omega)
      have hLHS : w[w.length - 1 - (m + 1)]? = some 0 := by
        rw [show w.length - 1 - (m + 1) = (m + 1) * a + ((n + 1) * b - 1 - (m + 1)) by
          rw [hlen]; omega, getB _ (by omega)]
        have hm0 : ((n + 1) * b - 1 - (m + 1)) % (n + 1) = n - (m + 1) := by
          rcases b with _ | b'
          · omega
          · have he : (n + 1) * (b' + 1) - 1 - (m + 1) = (n - (m + 1)) + (n + 1) * b' := by
              rw [Nat.mul_succ]; omega
            rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [hm0, show n - (m + 1) ≠ n by omega]
      have hidx : (w.length - 1 - (m + 1)) % p < p := Nat.mod_lt _ hp1
      have hRHS : w[(w.length - 1 - (m + 1)) % p]? = some 1 := by
        rw [getA _ (by omega)]
        have hmodp : ((w.length - 1 - (m + 1)) % p) % (m + 1) = m := by
          rw [Nat.mod_mod_of_dvd _ ⟨r, hr⟩]
          have hwlen_eq : w.length = (m + 1) * (r * q) := by
            rw [hq, hr, Nat.mul_assoc]
          have hrq2 : 2 ≤ r * q := by
            have : 1 * 2 ≤ r * q := Nat.mul_le_mul hr_pos hq_pos; exact this
          have hw_split : w.length - 1 - (m + 1) = m + (m + 1) * (r * q - 2) := by
            rcases h2 : r * q with _ | _ | t
            · omega
            · omega
            · rw [hwlen_eq, h2, show t + 1 + 1 - 2 = t by omega, Nat.mul_succ, Nat.mul_succ]; omega
          rw [hw_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [hmodp]
      rw [hLHS, hRHS] at heq; cases heq
    · have hlt_n : n + 1 < w.length := by rw [hlen]; omega
      have htail := rot_eq_mod hp1 (by rw [hlen]; omega) hrot (w.length - 1 - (n + 1)) (by rw [hlen]; omega)
      have hLHS : w[w.length - 1 - (n + 1)]? = some 1 := by
        rcases b with _ | b'
        · omega
        · rcases b' with _ | b''
          · rw [show w.length - 1 - (n + 1) = (m + 1) * a - 1 by rw [hlen, Nat.mul_one]; omega]
            rw [getA _ (by omega)]
            rcases a with _ | a'
            · omega
            · have he : (m + 1) * (a' + 1) - 1 = m + (m + 1) * a' := by
                rw [Nat.mul_succ]; omega
              rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; simp
          · have he2 : (n + 1) * (b'' + 2) = (n + 1) * (b'' + 1) + (n + 1) := Nat.mul_succ _ _
            have hnb1 : n + 1 ≤ (n + 1) * (b'' + 1) := Nat.le_mul_of_pos_right _ (by omega)
            have hb_lt : (n + 1) * (b'' + 1) - 1 < (n + 1) * (b'' + 2) := by rw [he2]; omega
            rw [show w.length - 1 - (n + 1) = (m + 1) * a + ((n + 1) * (b'' + 1) - 1) by
                rw [hlen, he2]; omega, getB _ hb_lt]
            have he : (n + 1) * (b'' + 1) - 1 = n + (n + 1) * b'' := by
              rw [Nat.mul_succ]; omega
            rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; simp
      have hRHS : w[(w.length - 1 - (n + 1)) % p]? = some 0 := by
        have hltp : (w.length - 1 - (n + 1)) % p < p := Nat.mod_lt _ hp1
        rw [getA _ (by omega)]
        have hmodp : ((w.length - 1 - (n + 1)) % p) % (m + 1) = m - (n + 1) := by
          rw [Nat.mod_mod_of_dvd _ ⟨r, hr⟩]
          have hwlen_eq : w.length = (m + 1) * (r * q) := by
            rw [hq, hr, Nat.mul_assoc]
          have hrq1 : 1 ≤ r * q := by
            have : 1 * 2 ≤ r * q := Nat.mul_le_mul hr_pos hq_pos; omega
          have hw_split : w.length - 1 - (n + 1) = (m - (n + 1)) + (m + 1) * (r * q - 1) := by
            rcases h1 : r * q with _ | t
            · omega
            · rw [hwlen_eq, h1, show t + 1 - 1 = t by omega, Nat.mul_succ]; omega
          rw [hw_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [hmodp, show m - (n + 1) ≠ m by omega]
      rw [hLHS, hRHS] at htail; cases htail

/-- Proper-power exclusion for `([0]^a ++ [0,1]^b)` with `a ≥ 1, b ≥ 1`. -/
private theorem not_pp_0_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower (([0] : List (Fin 2)) ^ a ++ ([0, 1] : List (Fin 2)) ^ b) = false := by
  have heq : ([0] : List (Fin 2)) ^ a ++ ([0, 1] : List (Fin 2)) ^ b =
      (List.replicate a (0 : Fin 2) ++ [0, 1]) ++ ([0, 1] ^ (b - 1)) := by
    rw [pow_replicate, List.append_assoc]
    rcases b with _ | b'
    · omega
    · rfl
  -- Direct witness: `w` ends in `[0,1]` (`w[len-1] = 1`), begins with `0^(a+1) ++ [1]` (`a+1` zeros!)
  by_contra h
  have ht : gsIsProperPower (([0] : List (Fin 2)) ^ a ++ ([0, 1] : List (Fin 2)) ^ b) = true := by
    cases hp : gsIsProperPower (([0] : List (Fin 2)) ^ a ++ ([0, 1] : List (Fin 2)) ^ b) <;> simp_all
  obtain ⟨p, hp1, hp2, hdiv, hrot⟩ := proper_power_witness ht
  set w := ([0] : List (Fin 2)) ^ a ++ ([0, 1] : List (Fin 2)) ^ b
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [list_pow_len']
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := by simp [list_pow_len']
  have hlen : w.length = a + 2 * b := by rw [List.length_append, hlenA, hlenB]
  have g0 : ∀ i, i < a → w[i]? = some 0 := by
    intro i hi; rw [List.getElem?_append_left (by rw [hlenA]; exact hi)]
    simpa [pow_replicate] using List.getElem?_replicate (n := a) (a := (0 : Fin 2)) (i := i) |>.trans (by simp [hi])
  have g01 : ∀ j, j < 2 * b → w[a + j]? = some (if j % 2 = 0 then 0 else 1) := by
    intro j hj; rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      show a + j - a = j by omega, list_pow_getElem?_append_bit (by decide) b j (by simpa using hj)]
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm <;> simp [hm]
  by_cases hpa : p ≤ a
  · have ht0 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
    rw [show w.length - p + (p - 1) = a + (2 * b - 1) by rw [hlen]; omega,
        g0 (p - 1) (by omega), g01 (2 * b - 1) (by omega)] at ht0
    simp [show (2 * b - 1) % 2 = 1 by omega] at ht0
  · by_cases hlt2 : 2 ≤ 2 * b
    · have h0 := rot_eq_period_lt' hrot (i := 0) (by rw [hlen] at hp2; omega)
      have h1 := rot_eq_period_lt' hrot (i := 1) (by rw [hlen] at hp2; omega)
      rw [Nat.zero_add, g0 0 (by omega)] at h0
      have hpa1 : w[a + (p - a)]? = some 0 := by simpa [show a + (p - a) = p by omega] using h0.symm
      rw [g01 (p - a) (by rw [hlen] at hp2; omega)] at hpa1
      have hmod0 : (p - a) % 2 = 0 := by split_ifs at hpa1 with hc; exact hc; cases hpa1
      -- Since `(p - a)` is even, `w[p + 1] = 1`!
      have hwp1 : w[1 + p]? = some 1 := by
        rw [show 1 + p = a + (p - a + 1) by omega, g01 (p - a + 1) (by rw [hlen] at hp2; omega)]
        simp [show (p - a + 1) % 2 = 1 by omega]
      by_cases ha1 : a = 1
      · have hw1 : w[1]? = some 0 := by
          have hg := g01 0 (by omega)
          simpa [ha1] using hg
        rw [hw1, hwp1] at h1; cases h1
      · have hw1 : w[1]? = some 0 := g0 1 (by omega)
        rw [hw1, hwp1] at h1; cases h1
    · omega

/-- Proper-power exclusion for `(w ^ a ++ [0]^b)` where `w` is `[0,1]`, `[0,0,1]`, or `[1,0,1]` and `b ≥ 2`. -/
private theorem not_pp_tok_zero (w : List (Fin 2)) (hwlen : 1 ≤ w.length)
    (h1 : w[w.length - 1]? = some 1)
    (hno000 : ∀ a i, i + 1 < w.length * a → (w ^ a)[i]? = some 0 → (w ^ a)[i + 1]? = some 0 →
      (w = [0, 0, 1] ∧ (i + 2 < w.length * a → (w ^ a)[i + 2]? = some 1)))
    (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hb3 : w = [0, 0, 1] → 3 ≤ b) :
    gsIsProperPower (w ^ a ++ ([0] : List (Fin 2)) ^ b) = false := by
  by_contra h
  have ht : gsIsProperPower (w ^ a ++ ([0] : List (Fin 2)) ^ b) = true := by
    cases hp : gsIsProperPower (w ^ a ++ ([0] : List (Fin 2)) ^ b) <;> simp_all
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness ht
  set u := w ^ a ++ ([0] : List (Fin 2)) ^ b
  have hlenA : (w ^ a).length = w.length * a := list_pow_len' w a
  have hlenB : (([0] : List (Fin 2)) ^ b).length = b := by simp [list_pow_len']
  have hlen : u.length = w.length * a + b := by rw [List.length_append, hlenA, hlenB]
  have gB : ∀ j, j < b → u[w.length * a + j]? = some 0 := by
    intro j hj; rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      show w.length * a + j - w.length * a = j by omega]
    simpa [pow_replicate] using (List.getElem?_replicate (n := b) (a := (0 : Fin 2)) (i := j)).trans (by simp [hj])
  have gA : ∀ i, i < w.length * a → u[i]? = (w ^ a)[i]? := by
    intro i hi; rw [List.getElem?_append_left (by rw [hlenA]; exact hi)]
  by_cases hpb : b < p
  · -- Tail of `b` zeros matches `[u.length - b .. u.length - 1]`, shifting left by `p` lands inside `w^a`!
    by_cases hw001 : w = [0, 0, 1]
    · have hb' : 3 ≤ b := hb3 hw001
      have h0a := rot_eq_period_lt' hrot (i := w.length * a + b - 3 - p) (by rw [hlen]; omega)
      have h1a := rot_eq_period_lt' hrot (i := w.length * a + b - 2 - p) (by rw [hlen]; omega)
      have h2a := rot_eq_period_lt' hrot (i := w.length * a + b - 1 - p) (by rw [hlen]; omega)
      have hsz : w.length * a + b - 1 - p < w.length * a := by omega
      rw [show w.length * a + b - 3 - p + p = w.length * a + (b - 3) by omega,
          gB (b - 3) (by omega), gA _ (by omega)] at h0a
      rw [show w.length * a + b - 2 - p + p = w.length * a + (b - 2) by omega,
          gB (b - 2) (by omega), gA _ (by omega)] at h1a
      rw [show w.length * a + b - 1 - p + p = w.length * a + (b - 1) by omega,
          gB (b - 1) (by omega), gA _ (by omega)] at h2a
      have htri := hno000 a (w.length * a + b - 3 - p) (by omega) h0a (by simpa [show w.length * a + b - 3 - p + 1 = w.length * a + b - 2 - p by omega] using h1a)
      have hbad := htri.2 (by omega)
      rw [show w.length * a + b - 3 - p + 2 = w.length * a + b - 1 - p by omega] at hbad
      rw [hbad] at h2a; cases h2a
    · have h0a := rot_eq_period_lt' hrot (i := w.length * a + b - 2 - p) (by rw [hlen]; omega)
      have h1a := rot_eq_period_lt' hrot (i := w.length * a + b - 1 - p) (by rw [hlen]; omega)
      rw [show w.length * a + b - 2 - p + p = w.length * a + (b - 2) by omega,
          gB (b - 2) (by omega), gA _ (by omega)] at h0a
      rw [show w.length * a + b - 1 - p + p = w.length * a + (b - 1) by omega,
          gB (b - 1) (by omega), gA _ (by omega)] at h1a
      have htri := hno000 a (w.length * a + b - 2 - p) (by omega) h0a (by simpa [show w.length * a + b - 2 - p + 1 = w.length * a + b - 1 - p by omega] using h1a)
      exact hw001 htri.1
  · have hwa_ge : w.length ≤ w.length * a := Nat.le_mul_of_pos_right _ ha
    have heq := rot_eq_period_lt' hrot (i := w.length * a - 1) (by rw [hlen]; omega)
    have hLHS : u[w.length * a - 1]? = some 1 := by
      rw [gA (w.length * a - 1) (by omega),
          list_pow_getElem?_append_bit hwlen a (w.length * a - 1) (by omega)]
      have hm : (w.length * a - 1) % w.length = w.length - 1 := by
        rcases a with _ | a'
        · omega
        · have he : w.length * (a' + 1) - 1 = (w.length - 1) + w.length * a' := by
            rw [Nat.mul_succ]; omega
          rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm]; exact h1
    have hRHS : u[w.length * a - 1 + p]? = some 0 := by
      rw [show w.length * a - 1 + p = w.length * a + (p - 1) by omega, gB (p - 1) (by omega)]
    rw [hLHS, hRHS] at heq; cases heq

private theorem no00_01 (a i : ℕ) (hi : i + 1 < 2 * a)
    (h0 : (([0, 1] : List (Fin 2)) ^ a)[i]? = some 0)
    (h1 : (([0, 1] : List (Fin 2)) ^ a)[i + 1]? = some 0) :
    ([0, 1] : List (Fin 2)) = [0, 0, 1] ∧ (i + 2 < 2 * a → (([0, 1] : List (Fin 2)) ^ a)[i + 2]? = some 1) := by
  rw [list_pow_getElem?_append_bit (by decide) a i (by simpa using (by omega : i < 2 * a))] at h0
  rw [list_pow_getElem?_append_bit (by decide) a (i + 1) (by simpa using hi)] at h1
  rcases Nat.mod_two_eq_zero_or_one i with hm | hm
  · simp [show (i + 1) % 2 = 1 by omega] at h1
  · simp [hm] at h0

private theorem no00_101 (a i : ℕ) (hi : i + 1 < 3 * a)
    (h0 : (([1, 0, 1] : List (Fin 2)) ^ a)[i]? = some 0)
    (h1 : (([1, 0, 1] : List (Fin 2)) ^ a)[i + 1]? = some 0) :
    ([1, 0, 1] : List (Fin 2)) = [0, 0, 1] ∧ (i + 2 < 3 * a → (([1, 0, 1] : List (Fin 2)) ^ a)[i + 2]? = some 1) := by
  rw [list_pow_getElem?_append_bit (by decide) a i (by simpa using (by omega : i < 3 * a))] at h0
  rw [list_pow_getElem?_append_bit (by decide) a (i + 1) (by simpa using hi)] at h1
  have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · simp [hm] at h0
  · simp [show (i + 1) % 3 = 2 by omega] at h1
  · simp [hm] at h0

private theorem no000_001 (a i : ℕ) (hi : i + 1 < 3 * a)
    (h0 : (([0, 0, 1] : List (Fin 2)) ^ a)[i]? = some 0)
    (h1 : (([0, 0, 1] : List (Fin 2)) ^ a)[i + 1]? = some 0) :
    ([0, 0, 1] : List (Fin 2)) = [0, 0, 1] ∧
      (i + 2 < 3 * a → (([0, 0, 1] : List (Fin 2)) ^ a)[i + 2]? = some 1) := by
  refine ⟨rfl, fun hi2 => ?_⟩
  rw [list_pow_getElem?_append_bit (by decide) a i (by simpa using (by omega : i < 3 * a))] at h0
  rw [list_pow_getElem?_append_bit (by decide) a (i + 1) (by simpa using hi)] at h1
  rw [list_pow_getElem?_append_bit (by decide) a (i + 2) (by simpa using hi2)]
  have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · simp [show (i + 2) % 3 = 2 by omega]
  · simp [show (i + 1) % 3 = 2 by omega] at h1
  · simp [hm] at h0

/-- `[0,0,1]^a ++ [0,0]` (`b = 2`): still not a proper power because `a*3 + 2` has `001` ending at index `3a-1`. -/
private theorem not_pp_001_00 (a : ℕ) (ha : 1 ≤ a) :
    gsIsProperPower (([0, 0, 1] : List (Fin 2)) ^ a ++ ([0] : List (Fin 2)) ^ 2) = false := by
  by_contra h
  have ht : gsIsProperPower (([0, 0, 1] : List (Fin 2)) ^ a ++ ([0] : List (Fin 2)) ^ 2) = true := by
    cases hp : gsIsProperPower (([0, 0, 1] : List (Fin 2)) ^ a ++ ([0] : List (Fin 2)) ^ 2) <;> simp_all
  obtain ⟨p, hp1, hp2, hdiv, hrot⟩ := proper_power_witness ht
  set u := ([0, 0, 1] : List (Fin 2)) ^ a ++ ([0] : List (Fin 2)) ^ 2
  have hlenA : (([0, 0, 1] : List (Fin 2)) ^ a).length = 3 * a := by simp [list_pow_len']
  have hlenB : (([0] : List (Fin 2)) ^ 2).length = 2 := rfl
  have hlen : u.length = 3 * a + 2 := by rw [List.length_append, hlenA, hlenB]
  have gB : ∀ j, j < 2 → u[3 * a + j]? = some 0 := by
    intro j hj; rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      show 3 * a + j - 3 * a = j by omega]
    rcases j with _ | _ | j <;> [rfl; rfl; omega]
  have gA : ∀ i, i < 3 * a → u[i]? = some (if i % 3 = 2 then 1 else 0) := by
    intro i hi; rw [List.getElem?_append_left (by rw [hlenA]; exact hi),
      list_pow_getElem?_append_bit (by decide) a i (by simpa using hi)]
    have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hm with hm | hm | hm <;> simp [hm]
  by_cases hp_le : p ≤ 2
  · have := rot_eq_period_lt' hrot (i := 3 * a - 1) (by rw [hlen]; omega)
    rw [gA (3 * a - 1) (by omega), show 3 * a - 1 + p = 3 * a + (p - 1) by omega,
        gB (p - 1) (by omega)] at this
    simp [show (3 * a - 1) % 3 = 2 by omega] at this
  · have hlt : p ≤ 3 * a := by rw [hlen] at hp2; omega
    have hp1_0 : u[p - 1]? = some 0 := by
      have ht1 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
      rw [show u.length - p + (p - 1) = 3 * a + 1 by rw [hlen]; omega, gB 1 (by decide)] at ht1
      exact ht1.symm
    have hp2_0 : u[p - 2]? = some 0 := by
      have ht2 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 2) (by omega) hrot
      rw [show u.length - p + (p - 2) = 3 * a + 0 by rw [hlen]; omega, gB 0 (by decide)] at ht2
      exact ht2.symm
    rw [gA (p - 1) (by omega)] at hp1_0
    rw [gA (p - 2) (by omega)] at hp2_0
    have hpm : p % 3 = 2 := by
      split_ifs at hp1_0 with h1; cases hp1_0
      split_ifs at hp2_0 with h2; cases hp2_0
      omega
    -- So `p ≡ 2 (mod 3)`, check `u[2] = 1` vs `u[2 + p]` (`(2+p) % 3 = 1` -> `0`)!
    have h2_lt : 2 + p < 3 * a := by
      -- Since `p | 3*a + 2` and `2*p <= 3*a + 2`: if `p + 2 ≥ 3*a`, `3*a + 2 ≤ p + 4` contradicts `2*p ≤ 3*a + 2` when `p ≥ 5`!
      by_cases hp4 : p ≤ 4
      · have hp2' : p = 2 := by omega
        omega
      · rw [hlen] at hp2; omega
    have hcomp := rot_eq_period_lt' hrot (i := 2) (by rw [hlen]; omega)
    rw [gA 2 (by omega), gA (2 + p) h2_lt] at hcomp
    simp [show (2 + p) % 3 = 1 by omega] at hcomp

/-- Proper-power exclusion between `[1, 0, 1]^a` and `w^b` (`w ∈ {[1], [0,1], [0,0,1]}`). -/
private theorem getElem?_101 (a i : ℕ) (hi : i < 3 * a) :
    (([1, 0, 1] : List (Fin 2)) ^ a)[i]? = some (if i % 3 = 1 then (0 : Fin 2) else 1) := by
  rw [list_pow_getElem?_append_bit (by decide) a i (by simpa using hi)]
  have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> simp [hm]

private theorem not_pp_101_zeros1 {m : ℕ} (hm : m = 0 ∨ m = 1 ∨ m = 2)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower (([1, 0, 1] : List (Fin 2)) ^ a ++
      (List.replicate m (0 : Fin 2) ++ [1]) ^ b) = false := by
  by_contra h
  set wm := List.replicate m (0 : Fin 2) ++ [1]
  have ht : gsIsProperPower (([1, 0, 1] : List (Fin 2)) ^ a ++ wm ^ b) = true := by
    cases hp : gsIsProperPower (([1, 0, 1] : List (Fin 2)) ^ a ++ wm ^ b) <;> simp_all
  obtain ⟨p, hp1, hp2, hdiv, hrot⟩ := proper_power_witness ht
  set u := ([1, 0, 1] : List (Fin 2)) ^ a ++ wm ^ b
  have hlenA : (([1, 0, 1] : List (Fin 2)) ^ a).length = 3 * a := by simp [list_pow_len']
  have hlenB : (wm ^ b).length = (m + 1) * b := by rw [list_pow_len']; simp [wm]
  have hlen : u.length = 3 * a + (m + 1) * b := by rw [List.length_append, hlenA, hlenB]
  have gA : ∀ i, i < 3 * a → u[i]? = some (if i % 3 = 1 then 0 else 1) := by
    intro i hi; rw [List.getElem?_append_left (by rw [hlenA]; exact hi)]
    exact getElem?_101 a i hi
  have gB : ∀ j, j < (m + 1) * b → u[3 * a + j]? = some (if j % (m + 1) = m then 1 else 0) := by
    intro j hj; rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      show 3 * a + j - 3 * a = j by omega]
    exact getElem?_zeros1 m b j hj
  rcases hm with rfl | rfl | rfl
  · -- m = 0: `[1,0,1]^a ++ [1]^b`
    have hlen0 : u.length = 3 * a + b := by simpa [Nat.one_mul] using hlen
    by_cases hpb : b < p
    · by_cases hp_in : 3 * a ≤ p
      · have heq := rot_eq_period_lt' hrot (i := 1) (by rw [hlen0] at hp2 ⊢; omega)
        rw [gA 1 (by omega), show 1 + p = 3 * a + (1 + p - 3 * a) by omega,
            gB (1 + p - 3 * a) (by rw [hlen0] at hp2; omega)] at heq
        simp [Nat.mod_one] at heq
      · by_cases h3a : (3 * a) % p = 0
        · have hd1 : p ∣ 3 * a := Nat.dvd_of_mod_eq_zero h3a
          have hdw : p ∣ 3 * a + b := by rw [← hlen0]; exact Nat.dvd_of_mod_eq_zero hdiv
          have hdb : p ∣ b := (Nat.dvd_add_right hd1).mp hdw
          have := Nat.le_of_dvd (by omega) hdb; omega
        · have h1_0 : u[0]? = some 1 := gA 0 (by omega)
          have h1_last : u[u.length - 1]? = some 1 := by
            rw [show u.length - 1 = 3 * a + (b - 1) by rw [hlen0]; omega,
                gB (b - 1) (by omega)]
            simp [Nat.mod_one]
          have h1_prev : u[u.length - 2]? = some 1 := by
            rcases b with _ | b'
            · omega
            · rcases b' with _ | b''
              · rw [show u.length - 2 = 3 * a - 1 by rw [hlen0]; omega, gA (3 * a - 1) (by omega)]
                simp [show (3 * a - 1) % 3 = 2 by omega]
              · rw [show u.length - 2 = 3 * a + b'' by rw [hlen0]; omega,
                    gB b'' (by omega)]
                simp [Nat.mod_one]
          have hp_1 : u[p - 1]? = some 1 := by
            have ht1 := rot_eq_period_tail' (by rw [hlen0]; omega) (j := p - 1) (by omega) hrot
            rw [show u.length - p + (p - 1) = u.length - 1 by rw [hlen0]; omega] at ht1
            exact ht1.symm.trans h1_last
          rcases eq_or_lt_of_le hp1 with rfl | hp2ge
          · have hstep := rot_eq_period_lt' hrot (i := 0) (by rw [hlen0]; omega)
            rw [gA 0 (by omega), gA 1 (by omega)] at hstep; cases hstep
          · have hp_2 : u[p - 2]? = some 1 := by
              have ht2 := rot_eq_period_tail' (by rw [hlen0]; omega) (j := p - 2) (by omega) hrot
              rw [show u.length - p + (p - 2) = u.length - 2 by rw [hlen0]; omega] at ht2
              exact ht2.symm.trans h1_prev
            have hp_0 : u[p]? = some 1 := by
              have h := rot_eq_period_lt' hrot (i := 0) (by rw [hlen0]; omega)
              rw [Nat.zero_add] at h
              exact h.symm.trans h1_0
            rw [gA (p - 2) (by omega)] at hp_2
            rw [gA (p - 1) (by omega)] at hp_1
            rw [gA p (by omega)] at hp_0
            split_ifs at hp_2 with h2; cases hp_2
            split_ifs at hp_1 with h1; cases hp_1
            split_ifs at hp_0 with h0; cases hp_0
            omega
    · have hex : ∃ j, j < b ∧ (3 * a + j) % p = 1 % p := by
        refine ⟨(p + 1 - (3 * a) % p) % p, by
          have : (p + 1 - (3 * a) % p) % p < p := Nat.mod_lt _ hp1; omega, ?_⟩
        have hr : (3 * a) % p < p := Nat.mod_lt _ hp1
        calc (3 * a + (p + 1 - 3 * a % p) % p) % p
            = (3 * a % p + ((p + 1 - 3 * a % p) % p) % p) % p := by rw [Nat.add_mod]
          _ = (3 * a % p % p + (p + 1 - 3 * a % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (3 * a % p + (p + 1 - 3 * a % p)) % p := by rw [← Nat.add_mod]
          _ = (1 + p) % p := by rw [show 3 * a % p + (p + 1 - 3 * a % p) = 1 + p by omega]
          _ = 1 % p := Nat.add_mod_right 1 p
      rcases hex with ⟨j, hjb, hjmod⟩
      have hLHS := rot_eq_mod hp1 (by rw [hlen0]; omega) hrot 1 (by rw [hlen0]; omega)
      have hRHS := rot_eq_mod hp1 (by rw [hlen0]; omega) hrot (3 * a + j) (by rw [hlen0]; omega)
      rw [hjmod] at hRHS
      have h10 : u[1]? = some 0 := gA 1 (by omega)
      have h11 : u[3 * a + j]? = some 1 := by rw [gB j (by omega)]; simp [Nat.mod_one]
      rw [h10] at hLHS; rw [h11] at hRHS
      have hcon := hLHS.trans hRHS.symm; cases hcon
  · -- m = 1: `[1,0,1]^a ++ [0,1]^b`
    by_cases hpa : 3 * a ≤ p
    · have hp0 := rot_eq_period_lt' hrot (i := 0) (by rw [hlen] at hp2; omega)
      rw [Nat.zero_add, gA 0 (by omega), show p = 3 * a + (p - 3 * a) by omega,
          gB (p - 3 * a) (by rw [hlen] at hp2; omega)] at hp0
      have h0simp : (if (0 : ℕ) % 3 = 1 then (0 : Fin 2) else 1) = 1 := rfl
      rw [h0simp] at hp0
      have hodd : (p - 3 * a) % 2 = 1 := by
        split_ifs at hp0 with hc
        · exact hc
        · cases hp0
      have hp_gt : 3 * a < p := by omega
      have hlast : u[u.length - 1]? = some 1 := by
        rw [show u.length - 1 = 3 * a + (2 * b - 1) by rw [hlen]; omega, gB (2 * b - 1) (by omega)]
        simp [show (2 * b - 1) % 2 = 1 by omega]
      have hpm1 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
      rw [show u.length - p + (p - 1) = u.length - 1 by rw [hlen]; omega, hlast] at hpm1
      rw [show p - 1 = 3 * a + (p - 1 - 3 * a) by omega,
          gB (p - 1 - 3 * a) (by rw [hlen] at hp2; omega)] at hpm1
      simp [show (p - 1 - 3 * a) % 2 = 0 by omega] at hpm1
    · -- `p < 3*a`: check `u[3*a] = 0` (`u[3*a - 1] = 1`), wait `u[u.length - 2] = 0`, `u[u.length - 1] = 1`, `u[0] = 1`!
      -- If `a ≥ 1`, compare `u[p - 1] = 1`, `u[p - 2] = 0` (`p ≥ 2`!), so `(p-1)%3 = 2` (since `(p-2)%3 = 1`!), so `p % 3 = 0`!
      -- Then `u.length - 2` (`0`) vs `u.length % 3`: `u[p] = 1`, check `u[3*a - p] = u[3*a] = 0`, `u[3*a - p + 1] = u[3*a + 1] = 1`:
      rcases eq_or_lt_of_le hp1 with rfl | hp2ge
      · have := rot_eq_period_lt' hrot (i := 0) (by rw [hlen]; omega)
        rw [gA 0 (by omega), gA 1 (by omega)] at this; cases this
      · have hpm1 : u[p - 1]? = some 1 := by
          have ht1 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 1) (by omega) hrot
          rw [show u.length - p + (p - 1) = 3 * a + (2 * b - 1) by rw [hlen]; omega,
              gB (2 * b - 1) (by omega)] at ht1
          simpa [show (2 * b - 1) % 2 = 1 by omega] using ht1.symm
        have hpm2 : u[p - 2]? = some 0 := by
          have ht2 := rot_eq_period_tail' (by rw [hlen]; omega) (j := p - 2) (by omega) hrot
          rw [show u.length - p + (p - 2) = 3 * a + (2 * b - 2) by rw [hlen]; omega,
              gB (2 * b - 2) (by omega)] at ht2
          simpa [show (2 * b - 2) % 2 = 0 by omega] using ht2.symm
        rw [gA (p - 2) (by omega)] at hpm2
        have hmod : (p - 2) % 3 = 1 := by split_ifs at hpm2 with hc; exact hc; cases hpm2
        have hp3 : p % 3 = 0 := by omega
        -- So `3 ∣ p`, so `u[3 * a - p] = 1` (since `(3*a - p) % 3 = 0`!) ≠ `u[3*a] = 0`!
        have heq := rot_eq_period_lt' hrot (i := 3 * a - p) (by rw [hlen]; omega)
        rw [show 3 * a - p + p = 3 * a + 0 by omega, gA (3 * a - p) (by omega), gB 0 (by omega)] at heq
        simp [show (3 * a - p) % 3 = 0 by omega] at heq
  · -- m = 2: `[1,0,1]^a ++ [0,0,1]^b` (`[0,0,1]^b` starts with `0,0`, `[1,0,1]^a` has NO `0,0`!)
    by_cases hpa : 3 * a ≤ p
    · -- `w[u.length - 1] = 1, w[0] = 1, w[1] = 0, w[2] = 1`
      have h0 := rot_eq_period_lt' hrot (i := 0) (by rw [hlen] at hp2; omega)
      rw [Nat.zero_add, gA 0 (by omega), show p = 3 * a + (p - 3 * a) by omega,
          gB (p - 3 * a) (by rw [hlen] at hp2; omega)] at h0
      have h0s : (if (0 : ℕ) % 3 = 1 then (0 : Fin 2) else 1) = 1 := rfl
      rw [h0s] at h0
      have hm2 : (p - 3 * a) % 3 = 2 := by
        split_ifs at h0 with hc
        · exact hc
        · cases h0
      have h2 := rot_eq_period_lt' hrot (i := 2) (by rw [hlen] at hp2; omega)
      rw [gA 2 (by omega), show 2 + p = 3 * a + (p - 3 * a + 2) by omega,
          gB (p - 3 * a + 2) (by rw [hlen] at hp2; omega)] at h2
      simp [show (p - 3 * a + 2) % 3 = 1 by omega] at h2
    · -- `p < 3*a`: check `[0,0]` at `3*a, 3*a + 1` shifted left by `p`!
      have h0 := rot_eq_period_lt' hrot (i := 3 * a - p) (by rw [hlen]; omega)
      have h1 := rot_eq_period_lt' hrot (i := 3 * a + 1 - p) (by rw [hlen]; omega)
      rw [show 3 * a - p + p = 3 * a + 0 by omega, gB 0 (by omega), gA (3 * a - p) (by omega)] at h0
      rw [show 3 * a + 1 - p + p = 3 * a + 1 by omega, gB 1 (by omega)] at h1
      rcases eq_or_lt_of_le (show 1 ≤ p by omega) with rfl | hp2ge
      · simp [show (3 * a - 1) % 3 = 2 by omega] at h0
      · rw [gA (3 * a + 1 - p) (by omega)] at h1
        have h0s : (if (0 : ℕ) % 3 = 2 then (1 : Fin 2) else 0) = 0 := rfl
        have h1s : (if (1 : ℕ) % 3 = 2 then (1 : Fin 2) else 0) = 0 := rfl
        rw [h0s] at h0; rw [h1s] at h1
        split_ifs at h0 with c0; swap; cases h0
        split_ifs at h1 with c1; swap; cases h1
        omega

private theorem not_pp_zeros1_101 {m : ℕ} (hm : m = 0 ∨ m = 1 ∨ m = 2)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((List.replicate m (0 : Fin 2) ++ [1]) ^ a ++
      ([1, 0, 1] : List (Fin 2)) ^ b) = false := by
  by_contra h
  set wm := List.replicate m (0 : Fin 2) ++ [1]
  have ht : gsIsProperPower (wm ^ a ++ ([1, 0, 1] : List (Fin 2)) ^ b) = true := by
    cases hp : gsIsProperPower (wm ^ a ++ ([1, 0, 1] : List (Fin 2)) ^ b) <;> simp_all
  obtain ⟨p, hp1, hp2, hdiv, hrot⟩ := proper_power_witness ht
  set u := wm ^ a ++ ([1, 0, 1] : List (Fin 2)) ^ b
  have hlenA : (wm ^ a).length = (m + 1) * a := by rw [list_pow_len']; simp [wm]
  have hlenB : (([1, 0, 1] : List (Fin 2)) ^ b).length = 3 * b := by simp [list_pow_len']
  have hlen : u.length = (m + 1) * a + 3 * b := by rw [List.length_append, hlenA, hlenB]
  have gA : ∀ i, i < (m + 1) * a → u[i]? = some (if i % (m + 1) = m then 1 else 0) := by
    intro i hi; rw [List.getElem?_append_left (by rw [hlenA]; exact hi)]
    exact getElem?_zeros1 m a i hi
  have gB : ∀ j, j < 3 * b → u[(m + 1) * a + j]? = some (if j % 3 = 1 then 0 else 1) := by
    intro j hj; rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
      show (m + 1) * a + j - (m + 1) * a = j by omega]
    exact getElem?_101 b j hj
  rcases hm with rfl | rfl | rfl
  · -- m = 0: `[1]^a ++ [1,0,1]^b`
    have hlen0 : u.length = a + 3 * b := by simpa [Nat.one_mul] using hlen
    by_cases hpa : p ≤ a
    · have hex : ∃ i, i < a ∧ i % p = (a + 1) % p := by
        refine ⟨(a + 1) % p, by have := Nat.mod_lt (a + 1) hp1; omega, by simp⟩
      rcases hex with ⟨i, hia, himod⟩
      have h1 := rot_eq_mod hp1 (by rw [hlen0]; omega) hrot i (by rw [hlen0]; omega)
      have h2 := rot_eq_mod hp1 (by rw [hlen0]; omega) hrot (a + 1) (by rw [hlen0]; omega)
      rw [← himod] at h2
      have ha1 : u[i]? = some 1 := by rw [gA i (by omega)]; simp [Nat.mod_one]
      have hb0 : u[a + 1]? = some 0 := by
        have h := gB 1 (by omega)
        simpa [Nat.one_mul] using h
      rw [ha1] at h1; rw [hb0] at h2; have hcon := h1.trans h2.symm; cases hcon
    · rcases eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | ha2
      · have h1 : u[p]? = some 1 := by
          have h := (rot_eq_period_lt' hrot (i := 0) (by rw [hlen0] at hp2 ⊢; omega)).symm
          rw [Nat.zero_add] at h
          exact h.trans (by rw [gA 0 (by omega)]; simp)
        have h2 : u[p + 1]? = some 1 := by
          have h := (rot_eq_period_lt' hrot (i := 1) (by rw [hlen0] at hp2 ⊢; omega)).symm
          rw [Nat.add_comm 1 p] at h
          exact h.trans (by have hb := gB 0 (by omega); simpa using hb)
        have hm1 : u[p - 1]? = some 1 := by
          have ht1 := rot_eq_period_tail' (by rw [hlen0]; omega) (j := p - 1) (by omega) hrot
          rw [show u.length - p + (p - 1) = (0 + 1) * 1 + (3 * b - 1) by rw [hlen0]; omega,
              gB (3 * b - 1) (by omega)] at ht1
          simpa [show (3 * b - 1) % 3 = 2 by omega] using ht1.symm
        by_cases hp2' : p = 2
        · have hb := gB 1 (by omega)
          rw [hp2'] at h1
          have hb' : u[2]? = some 0 := by simpa using hb
          rw [hb'] at h1; cases h1
        · rw [show p - 1 = (0 + 1) * 1 + (p - 2) by omega, gB (p - 2) (by rw [hlen0] at hp2; omega)] at hm1
          rw [show p = (0 + 1) * 1 + (p - 1) by omega, gB (p - 1) (by rw [hlen0] at hp2; omega)] at h1
          rw [show p + 1 = (0 + 1) * 1 + p by omega, gB p (by rw [hlen0] at hp2; omega)] at h2
          split_ifs at hm1 with c1; cases hm1
          split_ifs at h1 with c2; cases h1
          split_ifs at h2 with c3; cases h2
          omega
      · have hm1 : u[p - 1]? = some 1 := by
          have ht1 := rot_eq_period_tail' (by rw [hlen0]; omega) (j := p - 1) (by omega) hrot
          rw [show u.length - p + (p - 1) = (0 + 1) * a + (3 * b - 1) by rw [hlen0]; omega,
              gB (3 * b - 1) (by omega)] at ht1
          simpa [show (3 * b - 1) % 3 = 2 by omega] using ht1.symm
        have h0 : u[p]? = some 1 := by
          have h := (rot_eq_period_lt' hrot (i := 0) (by rw [hlen0] at hp2 ⊢; omega)).symm
          rw [Nat.zero_add] at h
          exact h.trans (by rw [gA 0 (by omega)]; simp)
        have h1 : u[p + 1]? = some 1 := by
          have h := (rot_eq_period_lt' hrot (i := 1) (by rw [hlen0] at hp2 ⊢; omega)).symm
          rw [Nat.add_comm 1 p] at h
          exact h.trans (by rw [gA 1 (by omega)]; simp)
        by_cases hpa1 : p = a + 1
        · rw [hpa1, show a + 1 = (0 + 1) * a + 1 by omega, gB 1 (by omega)] at h0; cases h0
        · rw [show p - 1 = (0 + 1) * a + (p - 1 - a) by omega, gB (p - 1 - a) (by rw [hlen0] at hp2; omega)] at hm1
          rw [show p = (0 + 1) * a + (p - a) by omega, gB (p - a) (by rw [hlen0] at hp2; omega)] at h0
          rw [show p + 1 = (0 + 1) * a + (p + 1 - a) by omega, gB (p + 1 - a) (by rw [hlen0] at hp2; omega)] at h1
          split_ifs at hm1 with c1; cases hm1
          split_ifs at h0 with c2; cases h0
          split_ifs at h1 with c3; cases h1
          omega
  · -- m = 1: `[0,1]^a ++ [1,0,1]^b` (`[0,1]^a` has NO `1,1`!)
    by_cases hpa : 2 * a ≤ p
    · have h0 := rot_eq_period_lt' hrot (i := 0) (by rw [hlen] at hp2; omega)
      have h1 := rot_eq_period_lt' hrot (i := 1) (by rw [hlen] at hp2; omega)
      rw [Nat.zero_add, gA 0 (by omega), show p = 2 * a + (p - 2 * a) by omega,
          gB (p - 2 * a) (by rw [hlen] at hp2; omega)] at h0
      have h0s : (if (0 : ℕ) % 2 = 1 then (1 : Fin 2) else 0) = 0 := rfl
      rw [h0s] at h0
      have hmod : (p - 2 * a) % 3 = 1 := by split_ifs at h0 with hc; exact hc; cases h0
      by_cases ha1 : a = 1
      · subst ha1
        have hp3 : 3 ∣ p := by omega
        have hlen1 : u.length = 2 + 3 * b := by simpa using hlen
        have hpw : p ∣ u.length := Nat.dvd_of_mod_eq_zero hdiv
        have h3w : 3 ∣ 2 + 3 * b := hlen1 ▸ Nat.dvd_trans hp3 hpw
        omega
      · have h2 : u[2]? = some 0 := gA 2 (by omega)
        have h2p : u[2 + p]? = some 1 := by
          rw [show 2 + p = 2 * a + (p - 2 * a + 2) by omega,
              gB (p - 2 * a + 2) (by rw [hlen] at hp2; omega)]
          simp [show (p - 2 * a + 2) % 3 = 0 by omega]
        have hcmp := rot_eq_period_lt' hrot (i := 2) (by rw [hlen] at hp2; omega)
        rw [h2, h2p] at hcmp; cases hcmp
    · by_cases hpp : p = 1
      · have hcmp := rot_eq_period_lt' hrot (i := 0) (by rw [hlen]; omega)
        rw [hpp, gA 0 (by omega), gA 1 (by omega)] at hcmp; cases hcmp
      · have h1 := rot_eq_period_lt' hrot (i := 2 * a - 1 - p) (by rw [hlen]; omega)
        have h2 := rot_eq_period_lt' hrot (i := 2 * a - p) (by rw [hlen]; omega)
        rw [show 2 * a - 1 - p + p = 2 * a - 1 by omega,
            gA (2 * a - 1) (by omega), gA (2 * a - 1 - p) (by omega)] at h1
        rw [show 2 * a - p + p = 2 * a + 0 by omega,
            gB 0 (by omega), gA (2 * a - p) (by omega)] at h2
        have h1s : (if (2 * a - 1) % 2 = 1 then (1 : Fin 2) else 0) = 1 := by
          simp [show (2 * a - 1) % 2 = 1 by omega]
        have h2s : (if (0 : ℕ) % 3 = 1 then (0 : Fin 2) else 1) = 1 := rfl
        rw [h1s] at h1; rw [h2s] at h2
        have c1 : (2 * a - 1 - p) % 2 = 1 := by split_ifs at h1 with hc; exact hc; cases h1
        have c2 : (2 * a - p) % 2 = 1 := by split_ifs at h2 with hc; exact hc; cases h2
        omega
  · -- m = 2: `[0,0,1]^a ++ [1,0,1]^b` (`[0,0,1]^a` has `0,0`, `[1,0,1]^b` has NO `0,0`!)
    by_cases hpa : 3 * a ≤ p
    · have h0 := rot_eq_period_lt' hrot (i := 0) (by rw [hlen] at hp2; omega)
      have h1 := rot_eq_period_lt' hrot (i := 1) (by rw [hlen] at hp2; omega)
      rw [Nat.zero_add, gA 0 (by omega), show p = 3 * a + (p - 3 * a) by omega,
          gB (p - 3 * a) (by rw [hlen] at hp2; omega)] at h0
      rw [gA 1 (by omega), show 1 + p = 3 * a + (p - 3 * a + 1) by omega,
          gB (p - 3 * a + 1) (by rw [hlen] at hp2; omega)] at h1
      have h0s : (if (0 : ℕ) % 3 = 2 then (1 : Fin 2) else 0) = 0 := rfl
      have h1s : (if (1 : ℕ) % 3 = 2 then (1 : Fin 2) else 0) = 0 := rfl
      rw [h0s] at h0; rw [h1s] at h1
      have c0 : (p - 3 * a) % 3 = 1 := by split_ifs at h0 with hc; exact hc; cases h0
      have c1 : (p - 3 * a + 1) % 3 = 1 := by split_ifs at h1 with hc; exact hc; cases h1
      omega
    · rcases eq_or_lt_of_le hp1 with rfl | hp2ge
      · have := rot_eq_period_lt' hrot (i := 1) (by rw [hlen]; omega)
        rw [gA 1 (by omega), gA 2 (by omega)] at this; cases this
      · have h1 := rot_eq_period_lt' hrot (i := 3 * a - 1 - p) (by rw [hlen]; omega)
        have h2 := rot_eq_period_lt' hrot (i := 3 * a - p) (by rw [hlen]; omega)
        rw [show 3 * a - 1 - p + p = 3 * a - 1 by omega, gA (3 * a - 1) (by omega),
            gA (3 * a - 1 - p) (by omega)] at h1
        rw [show 3 * a - p + p = 3 * a + 0 by omega, gB 0 (by omega),
            gA (3 * a - p) (by omega)] at h2
        have h1s : (if (3 * a - 1) % 3 = 2 then (1 : Fin 2) else 0) = 1 := by
          simp [show (3 * a - 1) % 3 = 2 by omega]
        have h2s : (if (0 : ℕ) % 3 = 1 then (0 : Fin 2) else 1) = 1 := rfl
        rw [h1s] at h1; rw [h2s] at h2
        have c1 : (3 * a - 1 - p) % 3 = 2 := by split_ifs at h1 with hc; exact hc; cases h1
        have c2 : (3 * a - p) % 3 = 2 := by split_ifs at h2 with hc; exact hc; cases h2
        omega

private theorem no3_tokL (t₁ t₂ t₃ : TokL) :
    2 ≤ (specL.word t₁).length → 2 ≤ (specL.word t₂).length → 2 ≤ (specL.word t₃).length →
    t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ →
    gsIsProperPower (specL.word t₁ ++ specL.word t₂ ++ specL.word t₃) = false := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> decide

private theorem valid_framesL : ∀ L : List (TokL × ℕ),
    validNormL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], hv => by
      cases t with
      | R0 => simp [validNormL] at hv
      | R1 | R01 | R001 | R101 =>
          exact ⟨by simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial,
            Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      have hv_tail : validNormL ((t₂, d₂) :: rest) = true := validNormL_tail hv
      obtain ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesL ((t₂, d₂) :: rest) hv_tail
      have hne : t₁ ≠ t₂ := by
        cases t₁ <;> cases t₂ <;> simp [validNormL] at hv ⊢
      have hnc : specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ := by
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | decide
      have ht2_r0_ge1 : t₂ = .R0 → 1 ≤ d₂ := by
        intro heq; subst heq
        cases rest with
        | nil => simp [validNormL] at hv_tail
        | cons g gs =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | R0 | R001 | R101 => simp [validNormL] at hv_tail
            | R1 => simp only [validNormL, Bool.and_eq_true, decide_eq_true_eq] at hv_tail; omega
            | R01 => simp only [validNormL, Bool.and_eq_true, decide_eq_true_eq] at hv_tail; exact hv_tail.1.1
      refine ⟨⟨by simp [specL], fun _ => hne, hm⟩, ⟨by simp [specL], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest <;> first | trivial | exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ with
        | R0 =>
            cases t₂ with
            | R0 | R001 | R101 => simp [validNormL] at hv
            | R1 =>
                simp only [specL, Nat.one_mul] at hpp
                rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1)
                  (by omega) (by omega)] at hpp; cases hpp
            | R01 =>
                simp only [specL, Nat.one_mul] at hpp
                rw [not_pp_0_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        | R1 =>
            cases t₂ with
            | R1 | R01 => simp [validNormL] at hv
            | R0 =>
                simp only [specL, Nat.one_mul] at hpp
                rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1)
                  (by omega) (by omega)] at hpp; cases hpp
            | R001 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1 (m := 0) (n := 2) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R101 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1_101 (m := 0) (Or.inl rfl) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
        | R01 =>
            cases t₂ with
            | R01 => exact absurd rfl hne
            | R0 =>
                have hd2 := ht2_r0_ge1 rfl
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_tok_zero [0, 1] (by decide) rfl no00_01 (d₁ + 1) (d₂ + 1)
                  (by omega) (by omega) (fun h => by cases h)
                rw [this] at hpp; cases hpp
            | R1 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1 (m := 1) (n := 0) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R001 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1 (m := 1) (n := 2) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R101 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1_101 (m := 1) (Or.inr (Or.inl rfl)) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
        | R001 =>
            cases t₂ with
            | R001 => exact absurd rfl hne
            | R0 =>
                have hd2 := ht2_r0_ge1 rfl
                simp only [specL, Nat.one_mul] at hpp
                rcases eq_or_lt_of_le hd2 with rfl | hd2ge
                · rw [not_pp_001_00 (d₁ + 1) (by omega)] at hpp; cases hpp
                · have := not_pp_tok_zero [0, 0, 1] (by decide) rfl no000_001 (d₁ + 1) (d₂ + 1)
                    (by omega) (by omega) (fun _ => by omega)
                  rw [this] at hpp; cases hpp
            | R1 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1 (m := 2) (n := 0) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R01 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1 (m := 2) (n := 1) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R101 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_zeros1_101 (m := 2) (Or.inr (Or.inr rfl)) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
        | R101 =>
            cases t₂ with
            | R101 => exact absurd rfl hne
            | R0 =>
                have hd2 := ht2_r0_ge1 rfl
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_tok_zero [1, 0, 1] (by decide) rfl no00_101 (d₁ + 1) (d₂ + 1)
                  (by omega) (by omega) (fun h => by cases h)
                rw [this] at hpp; cases hpp
            | R1 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_101_zeros1 (m := 0) (Or.inl rfl) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R01 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_101_zeros1 (m := 1) (Or.inr (Or.inl rfl)) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
            | R001 =>
                simp only [specL, Nat.one_mul] at hpp
                have := not_pp_101_zeros1 (m := 2) (Or.inr (Or.inr rfl)) (d₁ + 1) (d₂ + 1) (by omega) (by omega)
                simpa using hpp.symm.trans this
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            refine ⟨fun h => ?_, hn3⟩
            rcases h with ⟨h1, h2, h3, hne12, hne23, hne13, hpp⟩
            have hfalse := no3_tokL t₁ t₂ r₃.1 h1 h2 h3 hne12 hne23 hne13
            rw [hfalse] at hpp; cases hpp

private theorem no3_tokR (t₁ t₂ t₃ : TokR) :
    2 ≤ (specR.word t₁).length → 2 ≤ (specR.word t₂).length → 2 ≤ (specR.word t₃).length →
    t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ →
    gsIsProperPower (specR.word t₁ ++ specR.word t₂ ++ specR.word t₃) = false := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> decide

private theorem valid_framesR : ∀ R : List (TokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _ => by
      cases t <;> exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial,
        Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
      obtain ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesR ((t₂, d₂) :: rest) hwint
      have hne : t₁ ≠ t₂ := by
        cases rest <;> cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specR.word t₁ ++ specR.word t₂ ≠ specR.word t₂ ++ specR.word t₁ := by
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | decide
      refine ⟨⟨by simp [specR], fun _ => hne, hm⟩, ⟨by simp [specR], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest <;> first | trivial | exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ with
        | L1 => cases t₂ with
          | L1 => exact absurd rfl hne
          | L01 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 0) (n := 1) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L001 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 0) (n := 2) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L0001 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 0) (n := 3) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
        | L01 => cases t₂ with
          | L1 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 1) (n := 0) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L01 => exact absurd rfl hne
          | L001 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 1) (n := 2) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L0001 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 1) (n := 3) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
        | L001 => cases t₂ with
          | L1 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 2) (n := 0) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L01 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 2) (n := 1) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L001 => exact absurd rfl hne
          | L0001 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 2) (n := 3) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
        | L0001 => cases t₂ with
          | L1 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 3) (n := 0) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L01 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 3) (n := 1) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L001 => exact Bool.noConfusion (hpp.symm.trans (by simpa [specR] using not_pp_zeros1 (m := 3) (n := 2) (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)))
          | L0001 => exact absurd rfl hne
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            refine ⟨fun h => ?_, hn3⟩
            rcases h with ⟨h1, h2, h3, hne12, hne23, hne13, hpp⟩
            have hfalse := no3_tokR t₁ t₂ r₃.1 h1 h2 h3 hne12 hne23 hne13
            rw [hfalse] at hpp; cases hpp

-- ============================================================================
-- Section 6: Bilateral `GuardedCoalescedWord` (`[0, 1]^2 = [0, 1, 0, 1]`)
-- via 5-state KMP Automaton & Nowhere-Density Bridge
-- ============================================================================

private def evalNonTw {Tok : Type*} [DecidableEq Tok]
    (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) : List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word tw then
        (spec.word t ^ (spec.stride t * d + spec.offset t)) ++ evalNonTw spec tw rest
      else []

private theorem takeNonTw_prefix_eval {Tok : Type*} [DecidableEq Tok]
    (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) :
    ∀ (xs : List (Tok × ℕ)) (cap : ℕ),
      takeNonTwPrefix spec tw xs cap <+: evalNonTw spec tw xs
  | [], cap => by cases cap <;> exact ⟨[], rfl⟩
  | (t, d) :: rest, 0 => ⟨evalNonTw spec tw ((t, d) :: rest), rfl⟩
  | (t, d) :: rest, cap + 1 => by
      simp only [takeNonTwPrefix, evalNonTw]
      by_cases hne : spec.word t ≠ spec.word tw
      · rw [if_pos hne, if_pos hne]
        set w := spec.word t ^ (spec.stride t * d + spec.offset t)
        by_cases hlen : w.length ≤ cap + 1
        · rw [List.take_of_length_le hlen]
          obtain ⟨s, hs⟩ := takeNonTw_prefix_eval spec tw rest (cap + 1 - w.length)
          exact ⟨s, by rw [List.append_assoc, hs]⟩
        · have hrem : cap + 1 - (w.take (cap + 1)).length = 0 := by
            rw [List.length_take]; omega
          rw [hrem]
          have ht0 : takeNonTwPrefix spec tw rest 0 = [] := by cases rest <;> rfl
          rw [ht0, List.append_nil]
          exact ⟨w.drop (cap + 1) ++ evalNonTw spec tw rest, by
            rw [← List.append_assoc, List.take_append_drop]⟩
      · rw [if_neg hne, if_neg hne]

private theorem not_infix_of_prefix {α : Type*} {a b c : List α}
    (hpre : a <+: b) (hni : ¬ (c <:+: b)) : ¬ (c <:+: a) := by
  intro ⟨p, s, heq⟩
  obtain ⟨t, ht⟩ := hpre
  exact hni ⟨p, s ++ t, by rw [← ht, ← heq]; simp [List.append_assoc]⟩

/-- 5-state KMP automaton detecting `[0, 1, 0, 1]` (`state 4` is accepting/absorbing sink). -/
private def kmp0101 (q : Fin 5) (b : Fin 2) : Fin 5 :=
  match q.val, b with
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 1 | 1, 1 => 2
  | 2, 0 => 3 | 2, 1 => 0
  | 3, 0 => 1 | 3, 1 => 4
  | _, _ => 4

private def kmpRun (q : Fin 5) (bs : List (Fin 2)) : Fin 5 := bs.foldl kmp0101 q

private theorem kmpRun_append (q : Fin 5) (a b : List (Fin 2)) :
    kmpRun q (a ++ b) = kmpRun (kmpRun q a) b := List.foldl_append

private theorem kmpRun_sink (bs : List (Fin 2)) : kmpRun 4 bs = 4 := by
  induction bs with | nil => rfl | cons b bs ih =>
    rcases b with ⟨v, hv⟩
    rcases v with _ | _ | v <;> [exact ih; exact ih; omega]

private theorem kmpRun_0101 (q : Fin 5) : kmpRun q [0, 1, 0, 1] = 4 := by
  match q with | 0 | 1 | 2 | 3 | 4 => rfl

private theorem not_infix_0101_of_kmp {bs : List (Fin 2)} (h : kmpRun 0 bs ≠ 4) :
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: bs := by
  intro ⟨p, s, heq⟩
  rw [← heq, kmpRun_append, kmpRun_append, kmpRun_0101, kmpRun_sink] at h
  exact h rfl

private theorem kmpRun_pow0 (k : ℕ) (hk : 2 ≤ k) (q : Fin 5) (hq : q ≠ 4) :
    kmpRun q (([0] : List (Fin 2)) ^ k) = 1 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k'
      · omega
      · rcases k' with _ | k''
        · match q with | 0 | 1 | 2 | 3 => rfl | 4 => exact absurd rfl hq
        · rw [list_pow_succ', kmpRun_append]
          have hq' : kmpRun q [0] = 1 ∨ kmpRun q [0] = 3 := by
            match q with | 0 | 1 | 3 => exact Or.inl rfl | 2 => exact Or.inr rfl | 4 => exact absurd rfl hq
          rcases hq' with he | he <;> rw [he]
          · exact ih (by omega) 1 (by decide)
          · exact ih (by omega) 3 (by decide)

private theorem kmpRun_pow1 (k : ℕ) (hk : 1 ≤ k) (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    kmpRun q (([1] : List (Fin 2)) ^ k) = 0 ∨
    kmpRun q (([1] : List (Fin 2)) ^ k) = 2 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k'
      · rcases hq with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
      · rw [list_pow_succ', kmpRun_append]
        rcases hq with rfl | rfl | rfl
        · exact ih (by omega) 0 (Or.inl rfl)
        · exact ih (by omega) 2 (Or.inr (Or.inr rfl))
        · exact ih (by omega) 0 (Or.inl rfl)

private theorem kmpRun_pow001 (k : ℕ) (hk : 1 ≤ k) (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    kmpRun q (([0, 0, 1] : List (Fin 2)) ^ k) = 2 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k'
      · rcases hq with rfl | rfl | rfl <;> rfl
      · rw [list_pow_succ', kmpRun_append]
        have h1 : kmpRun q [0, 0, 1] = 2 := by
          rcases hq with rfl | rfl | rfl <;> rfl
        rw [h1]; exact ih (by omega) 2 (Or.inr (Or.inr rfl))

private theorem kmpRun_pow0001 (k : ℕ) (hk : 1 ≤ k) (q : Fin 5) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    kmpRun q (([0, 0, 0, 1] : List (Fin 2)) ^ k) = 2 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k'
      · rcases hq with rfl | rfl | rfl <;> rfl
      · rw [list_pow_succ', kmpRun_append]
        have h1 : kmpRun q [0, 0, 0, 1] = 2 := by
          rcases hq with rfl | rfl | rfl <;> rfl
        rw [h1]; exact ih (by omega) 2 (Or.inr (Or.inr rfl))

private theorem kmpRun_pow101 (k : ℕ) (hk : 1 ≤ k) (q : Fin 5) (hq : q = 0 ∨ q = 2) :
    kmpRun q (([1, 0, 1] : List (Fin 2)) ^ k) = 2 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k'
      · rcases hq with rfl | rfl <;> rfl
      · rw [list_pow_succ', kmpRun_append]
        have h1 : kmpRun q [1, 0, 1] = 2 := by
          rcases hq with rfl | rfl <;> rfl
        rw [h1]; exact ih (by omega) 2 (Or.inr rfl)

private theorem validNormL_tail' {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validNormL (f :: rest) = true) : validNormL rest = true := by
  cases rest with
  | nil => rfl
  | cons _ _ => exact validNormL_tail h

private def notStartsR101 : List (TokL × ℕ) → Prop
  | (.R101, _) :: _ => False
  | _ => True

private theorem kmpRun_evalNonTwL : ∀ (L : List (TokL × ℕ)) (q : Fin 5),
    validNormL L = true →
    (q = 0 ∨ q = 2 ∨ (q = 1 ∧ notStartsR101 L)) →
    kmpRun q (evalNonTw specL .R01 L) ≠ 4
  | [], q, _, hq => by
      rcases hq with rfl | rfl | ⟨rfl, _⟩ <;> decide
  | (.R01, _) :: _, q, _, hq => by
      change kmpRun q [] ≠ 4
      rcases hq with rfl | rfl | ⟨rfl, _⟩ <;> decide
  | (.R0, d) :: rest, q, hv, hq => by
      have hv_rest : validNormL rest = true := validNormL_tail' hv
      have hd1 : 1 ≤ d := by
        cases rest with
        | nil => simp [validNormL] at hv
        | cons g gs =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | R0 | R001 | R101 => simp [validNormL] at hv
            | R1 => simp only [validNormL, Bool.and_eq_true, decide_eq_true_eq] at hv; omega
            | R01 => simp only [validNormL, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1
      have hne_r101 : notStartsR101 rest := by
        cases rest with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | R101 => simp [validNormL] at hv
            | R0 | R1 | R01 | R001 => trivial
      have hq4 : q ≠ 4 := by rcases hq with rfl | rfl | ⟨rfl, _⟩ <;> decide
      have hev : evalNonTw specL .R01 ((.R0, d) :: rest) =
          ([0] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specL .R01 rest := by
        simp [evalNonTw, specL]
      rw [hev, kmpRun_append, kmpRun_pow0 (d + 1) (by omega) q hq4]
      exact kmpRun_evalNonTwL rest 1 hv_rest (Or.inr (Or.inr ⟨rfl, hne_r101⟩))
  | (.R1, d) :: rest, q, hv, hq => by
      have hv_rest : validNormL rest = true := validNormL_tail' hv
      have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases hq with rfl | rfl | ⟨rfl, _⟩ <;> simp
      have hev : evalNonTw specL .R01 ((.R1, d) :: rest) =
          ([1] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specL .R01 rest := by
        simp [evalNonTw, specL]
      rw [hev, kmpRun_append]
      rcases kmpRun_pow1 (d + 1) (by omega) q hq3 with h0 | h2
      · rw [h0]; exact kmpRun_evalNonTwL rest 0 hv_rest (Or.inl rfl)
      · rw [h2]; exact kmpRun_evalNonTwL rest 2 hv_rest (Or.inr (Or.inl rfl))
  | (.R001, d) :: rest, q, hv, hq => by
      have hv_rest : validNormL rest = true := validNormL_tail' hv
      have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases hq with rfl | rfl | ⟨rfl, _⟩ <;> simp
      have hev : evalNonTw specL .R01 ((.R001, d) :: rest) =
          ([0, 0, 1] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specL .R01 rest := by
        simp [evalNonTw, specL]
      rw [hev, kmpRun_append, kmpRun_pow001 (d + 1) (by omega) q hq3]
      exact kmpRun_evalNonTwL rest 2 hv_rest (Or.inr (Or.inl rfl))
  | (.R101, d) :: rest, q, hv, hq => by
      have hv_rest : validNormL rest = true := validNormL_tail' hv
      have hq02 : q = 0 ∨ q = 2 := by
        rcases hq with rfl | rfl | ⟨_, hf⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact hf.elim
      have hev : evalNonTw specL .R01 ((.R101, d) :: rest) =
          ([1, 0, 1] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specL .R01 rest := by
        simp [evalNonTw, specL]
      rw [hev, kmpRun_append, kmpRun_pow101 (d + 1) (by omega) q hq02]
      exact kmpRun_evalNonTwL rest 2 hv_rest (Or.inr (Or.inl rfl))

private theorem coalesced_L : ∀ L : List (TokL × ℕ),
    validNormL L = true → GuardedCoalescedWord specL .R01 L
  | [], _ => trivial
  | (t, d) :: rest, hv =>
      ⟨not_infix_of_prefix (takeNonTw_prefix_eval specL .R01 ((t, d) :: rest) _)
          (not_infix_0101_of_kmp (kmpRun_evalNonTwL ((t, d) :: rest) 0 hv (Or.inl rfl))),
        coalesced_L rest (validNormL_tail' hv)⟩

private theorem kmpRun_evalNonTwR : ∀ (R : List (TokR × ℕ)) (q : Fin 5),
    (q = 0 ∨ q = 2) → kmpRun q (evalNonTw specR .L01 R) ≠ 4
  | [], q, hq => by rcases hq with rfl | rfl <;> decide
  | (.L01, _) :: _, q, hq => by
      change kmpRun q [] ≠ 4
      rcases hq with rfl | rfl <;> decide
  | (.L1, d) :: rest, q, hq => by
      have hev : evalNonTw specR .L01 ((.L1, d) :: rest) =
          ([1] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specR .L01 rest := by
        simp [evalNonTw, specR]
      rw [hev, kmpRun_append]
      rcases kmpRun_pow1 (d + 1) (by omega) q (by rcases hq with rfl | rfl <;> simp) with h0 | h2
      · rw [h0]; exact kmpRun_evalNonTwR rest 0 (Or.inl rfl)
      · rw [h2]; exact kmpRun_evalNonTwR rest 2 (Or.inr rfl)
  | (.L001, d) :: rest, q, hq => by
      have hev : evalNonTw specR .L01 ((.L001, d) :: rest) =
          ([0, 0, 1] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specR .L01 rest := by
        simp [evalNonTw, specR]
      rw [hev, kmpRun_append, kmpRun_pow001 (d + 1) (by omega) q (by rcases hq with rfl | rfl <;> simp)]
      exact kmpRun_evalNonTwR rest 2 (Or.inr rfl)
  | (.L0001, d) :: rest, q, hq => by
      have hev : evalNonTw specR .L01 ((.L0001, d) :: rest) =
          ([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1) ++ evalNonTw specR .L01 rest := by
        simp [evalNonTw, specR]
      rw [hev, kmpRun_append, kmpRun_pow0001 (d + 1) (by omega) q (by rcases hq with rfl | rfl <;> simp)]
      exact kmpRun_evalNonTwR rest 2 (Or.inr rfl)

private theorem coalesced_R : ∀ R : List (TokR × ℕ), GuardedCoalescedWord specR .L01 R
  | [] => trivial
  | f :: rest =>
      ⟨not_infix_of_prefix (takeNonTw_prefix_eval specR .L01 (f :: rest) _)
        (not_infix_0101_of_kmp (kmpRun_evalNonTwR (f :: rest) 0 (Or.inl rfl))),
       coalesced_R rest⟩

private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
          (fun s => encGuardedHalf specL s.L)
    | .rightSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
          (fun s => encGuardedHalf specR s.R) := by
  intro _ _ n
  refine ⟨[(0 : Fin 2), 0, 0, 0, 1], by decide, fun s' _ ⟨_, hmatch⟩ => ?_⟩
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  have h3 := hmatch 3 (by decide)
  have h4 := hmatch 4 (by decide)
  simp only [encGuardedHalf_R_eq, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
  exact PriorGuarded.no00001_encL (toPGPairsR s'.R) n ⟨h0, h1, h2, h3, h4⟩

-- ============================================================================
-- Section 7: Direct Live Inductive Witness (`Check 8m`) & `HalfUpdate` Transport
-- ============================================================================

private theorem local_step_mAR_R01 (d : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm ((([0, 1] : List (Fin 2)) ^ (d + 1) +> L) <{{3}} R) (2 * (d + 1)) =
      some (L <{{3}} (([0, 1] : List (Fin 2)) ^ (d + 1) +> R)) := by
  have h1 : ∀ l r : ListBlank (Fin 2),
      multiStep target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> l)) <{{3}} r) 2 =
        some (l <{{3}} ((0 : Fin 2) >> ((1 : Fin 2) >> r))) := by
    intro l r
    simp [multiStep, step, target_tm, Tape.write, Tape.move,
      ListBlank.head_cons, ListBlank.tail_cons]
  have hloop : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      multiStep target_tm ((([0, 1] : List (Fin 2)) ^ k +> l) <{{3}} r) (2 * k) =
        some (l <{{3}} (([0, 1] : List (Fin 2)) ^ k +> r)) := by
    intro k
    induction k with
    | zero => intro l r; rfl
    | succ k ih =>
        intro l r
        have hcomb := ms_add (h1 (([0, 1] : List (Fin 2)) ^ k +> l) r)
          (ih l ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
        have hr : ([0, 1] : List (Fin 2)) ^ k +> ((0 : Fin 2) >> ((1 : Fin 2) >> r)) =
            ([0, 1] : List (Fin 2)) ^ (k + 1) +> r := by
          have hp : ([0, 1] : List (Fin 2)) ^ k ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ (k + 1) := by
            rw [show ([0, 1] : List (Fin 2)) ^ k ++ [0, 1] =
              ([0, 1] : List (Fin 2)) ^ k ++ ([0, 1] : List (Fin 2)) ^ 1 from rfl, ← list_pow_add']
          simpa [append_assoc_lb] using congrArg (· +> r) hp
        rw [show 2 + 2 * k = 2 * (k + 1) by omega, hr] at hcomb
        exact hcomb
  exact hloop (d + 1) L R

private theorem guardedFrameBitLen_R_eq (f : TokR × ℕ) :
    guardedFrameBitLen specR f = recordBitLen PriorGuarded.specR (toPGTokR f.1, f.2) := by
  rcases f with ⟨t, d⟩
  cases t <;> simp [guardedFrameBitLen, recordBitLen, evalCounterRecord,
    specR, PriorGuarded.specR, toPGTokR, list_pow_len']

private theorem guardedStackBitLen_R_eq (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R = stackRecordBitLen PriorGuarded.specR (toPGPairsR R) := by
  induction R with
  | nil => rfl
  | cons f ps ih =>
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsR, guardedFrameBitLen_R_eq, ih]

private theorem halfUpdate_R_of_prior {R R' : List (TokR × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specR (toPGPairsR R) (toPGPairsR R') rd wr peel) :
    HalfUpdate specR R R' rd wr peel := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ |
    ⟨u, v, t, d₁, d₂, rest, hu, hv, _, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofPGPairsR u, ofPGPairsR v, ofPGPairsR rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsR hu; rw [of_toPGPairsR] at h1
      simpa [ofPGPairsR, List.map_append] using h1
    · have h1 := congrArg ofPGPairsR hv; rw [of_toPGPairsR] at h1
      simpa [ofPGPairsR, List.map_append] using h1
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; exact hlu
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; exact hlv
  · refine Or.inr ⟨ofPGPairsR u, ofPGPairsR v, ofPGTokR t, d₁, d₂, ofPGPairsR rest,
        ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsR hu; rw [of_toPGPairsR] at h1
      simpa [ofPGPairsR, List.map_append] using h1
    · have h1 := congrArg ofPGPairsR hv; rw [of_toPGPairsR] at h1
      simpa [ofPGPairsR, List.map_append] using h1
    · cases t <;> rfl
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]
      cases t <;> simpa [ofPGTokR, specR, PriorGuarded.specR] using hlu
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]
      cases t <;> simpa [ofPGTokR, specR, PriorGuarded.specR] using hlv

private theorem hu_refl_L (L : List (TokL × ℕ)) : HalfUpdate specL L L 0 0 false :=
  Or.inl ⟨[], [], L, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_refl_R (R : List (TokR × ℕ)) : HalfUpdate specR R R 0 0 false :=
  Or.inl ⟨[], [], R, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA_L (u v rest : List (TokL × ℕ)) :
    HalfUpdate specL (u ++ rest) (v ++ rest)
      (guardedStackBitLen specL u) (guardedStackBitLen specL v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseB_L (u v rest : List (TokL × ℕ)) (t : TokL) (d₁ d₂ : ℕ) :
    HalfUpdate specL (u ++ (t, d₁) :: rest) (v ++ (t, d₂) :: rest)
      (guardedStackBitLen specL u + (d₁ - d₂) * 1 * (specL.word t).length)
      (guardedStackBitLen specL v + (d₂ - d₁) * 1 * (specL.word t).length)
      (decide (d₂ < d₁ ∧ 2 ≤ d₁)) :=
  Or.inr ⟨u, v, t, d₁, d₂, rest, rfl, rfl, by cases t <;> decide,
    by cases t <;> simp [specL], by cases t <;> simp [specL], rfl⟩

private theorem hu_prepend_L {u v : List (TokL × ℕ)} {a b : List (TokL × ℕ)}
    {rd wr : ℕ} {p : Bool} (h : HalfUpdate specL a b rd wr p) :
    HalfUpdate specL (u ++ a) (v ++ b)
      (guardedStackBitLen specL u + rd) (guardedStackBitLen specL v + wr) p := by
  have hbl_app : ∀ xs ys, guardedStackBitLen specL (xs ++ ys) =
      guardedStackBitLen specL xs + guardedStackBitLen specL ys := by
    intro xs ys; induction xs with | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons] | cons _ _ ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih, Nat.add_assoc]
  rcases h with ⟨u', v', rest, ha, hb, hlu, hlv, hp⟩ |
      ⟨u', v', t, d₁, d₂, rest, ha, hb, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨u ++ u', v ++ v', rest, by rw [ha, List.append_assoc], by rw [hb, List.append_assoc],
      by rw [hbl_app, hlu], by rw [hbl_app, hlv], hp⟩
  · refine Or.inr ⟨u ++ u', v ++ v', t, d₁, d₂, rest, by rw [ha, List.append_assoc], by rw [hb, List.append_assoc],
      hst, by rw [hbl_app, hlu, Nat.add_assoc], by rw [hbl_app, hlv, Nat.add_assoc], hp⟩

private theorem finalStepDir_left_of_state3 {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hms : multiStep target_tm c k = some c') (hq : c'.q = some 3) :
    GSFinalStepDir target_tm c k Dir.left := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, ms_succ] at hms
  cases hp : multiStep target_tm c (k - 1) with
  | none => rw [hp] at hms; simp at hms
  | some cp =>
      rw [hp, Option.bind_some] at hms
      refine ⟨cp, hp, ?_⟩
      have h0 := PriorGuarded.step_to_state0_is_right (by simpa [target_tm_eq_grd] using hms) hq
      rcases cp with ⟨q, T⟩
      cases q with
      | none => simp [glcStepMoveDir] at h0
      | some q' =>
          simp only [glcStepMoveDir, gsStepMoveDir_none, gsStepMoveDir_some, target_tm_eq_grd] at h0 ⊢
          exact h0

private theorem finalStepDir_right_of_state0 {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hms : multiStep target_tm c k = some c') (hq : c'.q = some 0) :
    GSFinalStepDir target_tm c k Dir.right := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, ms_succ] at hms
  cases hp : multiStep target_tm c (k - 1) with
  | none => rw [hp] at hms; simp at hms
  | some cp =>
      rw [hp, Option.bind_some] at hms
      refine ⟨cp, hp, ?_⟩
      have h0 := PriorGuarded.step_to_state2_is_left (by simpa [target_tm_eq_grd] using hms) hq
      rcases cp with ⟨q, T⟩
      cases q with
      | none => simp [glcStepMoveDir] at h0
      | some q' =>
          simp only [glcStepMoveDir, gsStepMoveDir_none, gsStepMoveDir_some, target_tm_eq_grd] at h0 ⊢
          exact h0

private theorem priorToNormL_R0_family (d : ℕ) (r : List (PriorGuarded.TokL × ℕ)) :
    ∃ (tail : List (TokL × ℕ)),
      (∀ k, priorToNormL ((.R0, d + 1 + k) :: r) = (.R0, d + k) :: tail) ∨
      (∀ k, priorToNormL ((.R0, d + 1 + k) :: r) = (.R0, d + 1 + k) :: tail) := by
  have heq : ∀ k, priorToNormL ((.R0, d + 1 + k) :: r) = priorR0 (d + k) (priorToNormL r) := by
    intro k; rw [show d + 1 + k = (d + k) + 1 by omega]; rfl
  cases hpr : priorToNormL r with
  | nil => exact ⟨[], Or.inr fun k => by rw [heq k, hpr]; simp [priorR0, show d + k + 1 = d + 1 + k by omega]⟩
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R101 =>
          cases dg with
          | zero =>
              cases gs with
              | nil => exact ⟨[(.R01, 1)], Or.inl fun k => by rw [heq k, hpr]; rfl⟩
              | cons q qs =>
                  rcases q with ⟨tq, dq⟩
                  cases tq with
                  | R01 => exact ⟨(.R01, dq + 2) :: qs, Or.inl fun k => by rw [heq k, hpr]; rfl⟩
                  | R0 => exact ⟨(.R01, 1) :: (.R0, dq) :: qs, Or.inl fun k => by rw [heq k, hpr]; rfl⟩
                  | R1 => exact ⟨(.R01, 1) :: (.R1, dq) :: qs, Or.inl fun k => by rw [heq k, hpr]; rfl⟩
                  | R001 => exact ⟨(.R01, 1) :: (.R001, dq) :: qs, Or.inl fun k => by rw [heq k, hpr]; rfl⟩
                  | R101 => exact ⟨(.R01, 1) :: (.R101, dq) :: qs, Or.inl fun k => by rw [heq k, hpr]; rfl⟩
          | succ m =>
              exact ⟨(.R01, 1) :: (.R101, m) :: gs, Or.inl fun k => by rw [heq k, hpr]; rfl⟩
      | R0 => exact ⟨(.R0, dg) :: gs, Or.inr fun k => by rw [heq k, hpr]; simp [priorR0, show d + k + 1 = d + 1 + k by omega]⟩
      | R1 => exact ⟨(.R1, dg) :: gs, Or.inr fun k => by rw [heq k, hpr]; simp [priorR0, show d + k + 1 = d + 1 + k by omega]⟩
      | R01 => exact ⟨(.R01, dg) :: gs, Or.inr fun k => by rw [heq k, hpr]; simp [priorR0, show d + k + 1 = d + 1 + k by omega]⟩
      | R001 => exact ⟨(.R001, dg) :: gs, Or.inr fun k => by rw [heq k, hpr]; simp [priorR0, show d + k + 1 = d + 1 + k by omega]⟩

private theorem hu_pushRRaw_norm (t : PriorGuarded.TokL) (ht : t ≠ .R0) (cnt : ℕ)
    (R : List (PriorGuarded.TokL × ℕ)) (hv : PriorGuarded.validR R = true) :
    HalfUpdate specL (priorToNormL R) (priorToNormL (PriorGuarded.pushRRaw t cnt R))
      0 (cnt * (specL.word (ofPGTokL t)).length) false := by
  cases cnt with
  | zero => simp [PriorGuarded.pushRRaw]; exact hu_refl_L _
  | succ c =>
      cases R with
      | nil =>
          simp only [PriorGuarded.pushRRaw, priorToNormL_cons_ne ht, priorToNormL]
          have h := hu_caseA_L [] [(ofPGTokL t, c)] []
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.add_comm, Nat.mul_comm] using h
      | cons f rs =>
          rcases f with ⟨tf, df⟩
          simp only [PriorGuarded.pushRRaw]
          by_cases heq : tf = t
          · subst heq
            have hbe : (tf == tf) = true := beq_self_eq_true tf
            rw [if_pos hbe, priorToNormL_cons_ne ht, priorToNormL_cons_ne ht]
            have h := hu_caseB_L [] [] (priorToNormL rs) (ofPGTokL tf) df (df + c + 1)
            have h1 : df - (df + c + 1) = 0 := by omega
            have h2 : df + c + 1 - df = c + 1 := by omega
            have h3 : ¬ (df + c + 1 < df ∧ 2 ≤ df) := by omega
            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3] using h
          · have hbe : (tf == t) = false := by cases tf <;> cases t <;> simp_all
            rw [if_neg (by simp [hbe]), priorToNormL_cons_ne ht]
            have h := hu_caseA_L [] [(ofPGTokL t, c)] (priorToNormL ((tf, df) :: rs))
            have h0 : guardedStackBitLen specL [] = 0 := rfl
            have hlen : guardedStackBitLen specL [(ofPGTokL t, c)] =
                (c + 1) * (specL.word (ofPGTokL t)).length := by
              cases t <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL, Nat.mul_comm]
            rw [h0, hlen] at h
            exact h

private theorem validR_tail' {f : PriorGuarded.TokL × ℕ} {rs : List (PriorGuarded.TokL × ℕ)}
    (h : PriorGuarded.validR (f :: rs) = true) : PriorGuarded.validR rs = true := by
  cases rs with
  | nil => rfl
  | cons _ _ => exact validR_tail h

private theorem hu_pushR1_one_norm (R : List (PriorGuarded.TokL × ℕ)) (hv : PriorGuarded.validR R = true) :
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 3 ∧
      HalfUpdate specL (priorToNormL R) (priorToNormL (PriorGuarded.pushR1 1 R)) rd wr p := by
  cases R with
  | nil =>
      refine ⟨0, 1, false, by decide, by decide, ?_⟩
      change HalfUpdate specL [] [(.R1, 0)] 0 1 false
      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using hu_caseA_L [] [(.R1, 0)] []
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      by_cases h01 : tf = .R01
      · subst h01
        have hvr_rs : PriorGuarded.validR rs = true := validR_tail' hv
        cases df with
        | zero =>
            have hpr : priorToNormL ((.R01, 0) :: rs) = (.R01, 0) :: priorToNormL rs := rfl
            rw [hpr]
            have hpush := hu_pushRRaw_norm .R101 (by decide) 1 rs hvr_rs
            have hres := hu_prepend_L (u := [(.R01, 0)]) (v := []) hpush
            refine ⟨2, 3, false, by decide, by decide, ?_⟩
            simpa [PriorGuarded.pushR1, PriorGuarded.pushRRaw, guardedStackBitLen_nil, guardedStackBitLen_cons,
              guardedFrameBitLen, specL, ofPGTokL] using hres
        | succ d' =>
            have h1 : priorToNormL ((.R01, d' + 1) :: rs) = (.R01, d' + 1) :: priorToNormL rs := rfl
            have h2 : priorToNormL ((.R101, 0) :: (.R01, d') :: rs) =
                (.R101, 0) :: (.R01, d') :: priorToNormL rs := rfl
            refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by decide, by decide, ?_⟩
            simpa [PriorGuarded.pushR1, PriorGuarded.pushRRaw, h1, h2, guardedStackBitLen_nil, guardedStackBitLen_cons,
              guardedFrameBitLen, specL, show (d' + 1) - d' = 1 by omega,
              show d' - (d' + 1) = 0 by omega] using
              hu_caseB_L [] [(.R101, 0)] (priorToNormL rs) .R01 (d' + 1) d'
      · have hpr1 : PriorGuarded.pushR1 1 ((tf, df) :: rs) =
            PriorGuarded.pushRRaw .R1 1 ((tf, df) :: rs) := by
          cases tf with | R01 => exact absurd rfl h01 | R0 | R1 | R001 | R101 => rfl
        rw [hpr1]
        have h := hu_pushRRaw_norm .R1 (by decide) 1 ((tf, df) :: rs) hv
        refine ⟨0, 1, false, by decide, by decide, ?_⟩
        simpa [specL, ofPGTokL] using h

private theorem priorToNormL_no_head_R01 {d : ℕ} {rs : List (PriorGuarded.TokL × ℕ)}
    (hv : PriorGuarded.validR ((.R01, d) :: rs) = true) :
    ∀ c tl, priorToNormL rs = (.R01, c) :: tl → False := by
  intro c tl heq
  cases rs with
  | nil => cases heq
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      obtain ⟨_, _, htk⟩ := priorToNormL_head_tok tg dg gs
      rw [htk] at heq; injection heq with hfst _
      have htg : ofPGTokL tg = .R01 := (Prod.mk.inj hfst).1
      cases tg with
      | R01 => simp [PriorGuarded.validR] at hv
      | R0 | R1 | R001 | R101 => cases htg

private theorem hu_push0kR_norm (k : ℕ) (hk : 1 ≤ k) (R : List (PriorGuarded.TokL × ℕ))
    (hv : PriorGuarded.validR R = true) :
    ∃ rd wr p, rd ≤ 3 ∧ wr ≤ k + 4 ∧
      HalfUpdate specL (priorToNormL R) (priorToNormL (PriorGuarded.push0kR k R)) rd wr p := by
  cases R with
  | nil =>
      refine ⟨0, 0, false, by omega, by omega, ?_⟩
      cases k with | zero => omega | succ _ => exact hu_refl_L []
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      have hv_rs : PriorGuarded.validR rs = true := validR_tail' hv
      cases tf with
      | R0 =>
          have hdf2 : 2 ≤ df := by
            cases rs with
            | nil => simp [PriorGuarded.validR] at hv
            | cons g _ =>
                rcases g with ⟨tg, dg⟩
                cases tg with
                | R0 | R01 | R001 => simp [PriorGuarded.validR] at hv
                | R1 | R101 => exact (Bool.and_eq_true _ _ |>.mp hv).1 |> of_decide_eq_true
          rcases df with _ | df'
          · omega
          obtain ⟨tl, h | h⟩ := priorToNormL_R0_family df' rs
          · have h1 := h 0; have h2 := h k
            simp only [Nat.add_zero] at h1
            have hpk : PriorGuarded.push0kR k ((.R0, df' + 1) :: rs) = (.R0, df' + 1 + k) :: rs := by
              cases k with | zero => omega | succ m => rfl
            refine ⟨0, k, false, by omega, by omega, ?_⟩
            rw [hpk, h1, h2]
            have hb := hu_caseB_L [] [] tl .R0 df' (df' + k)
            have hpd : decide (df' + k < df' ∧ 2 ≤ df') = false :=
              decide_eq_false (by omega)
            rw [show df' - (df' + k) = 0 by omega, show df' + k - df' = k by omega, hpd] at hb
            simpa only [show guardedStackBitLen specL [] = 0 from rfl, List.nil_append,
              show specL.stride .R0 = 1 from rfl, show (specL.word .R0).length = 1 from rfl,
              Nat.zero_mul, Nat.mul_one, Nat.zero_add] using hb
          · have h1 := h 0; have h2 := h k
            simp only [Nat.add_zero] at h1
            have hpk : PriorGuarded.push0kR k ((.R0, df' + 1) :: rs) = (.R0, df' + 1 + k) :: rs := by
              cases k with | zero => omega | succ m => rfl
            refine ⟨0, k, false, by omega, by omega, ?_⟩
            rw [hpk, h1, h2]
            have hb := hu_caseB_L [] [] tl .R0 (df' + 1) (df' + 1 + k)
            have hpd : decide (df' + 1 + k < df' + 1 ∧ 2 ≤ df' + 1) = false :=
              decide_eq_false (by omega)
            rw [show df' + 1 - (df' + 1 + k) = 0 by omega,
                show df' + 1 + k - (df' + 1) = k by omega, hpd] at hb
            simpa only [show guardedStackBitLen specL [] = 0 from rfl, List.nil_append,
              show specL.stride .R0 = 1 from rfl, show (specL.word .R0).length = 1 from rfl,
              Nat.zero_mul, Nat.mul_one, Nat.zero_add] using hb
      | R1 =>
          rcases k with _ | _ | _ | k'
          · omega
          · -- k = 1
            cases df with
            | zero =>
                have hpush := hu_pushRRaw_norm .R01 (by decide) 1 rs hv_rs
                refine ⟨1, 2, false, by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, PriorGuarded.pushR01, priorToNormL, ofPGTokL,
                  guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                  hu_prepend_L (u := [(.R1, 0)]) (v := []) hpush
            | succ d' =>
                refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                  guardedFrameBitLen, specL, show d' + 1 - d' = 1 by omega,
                  show d' - (d' + 1) = 0 by omega] using
                  hu_caseB_L [] [(.R01, 0)] (priorToNormL rs) .R1 (d' + 1) d'
          · -- k = 2
            cases df with
            | zero =>
                have hpush := hu_pushRRaw_norm .R001 (by decide) 1 rs hv_rs
                refine ⟨1, 3, false, by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, PriorGuarded.pushR001, priorToNormL, ofPGTokL,
                  guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                  hu_prepend_L (u := [(.R1, 0)]) (v := []) hpush
            | succ d' =>
                refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                  guardedFrameBitLen, specL, show d' + 1 - d' = 1 by omega,
                  show d' - (d' + 1) = 0 by omega] using
                  hu_caseB_L [] [(.R001, 0)] (priorToNormL rs) .R1 (d' + 1) d'
          · -- k = k' + 3
            refine ⟨0, k' + 3, false, by omega, by omega, ?_⟩
            have hpk : PriorGuarded.push0kR (k' + 1 + 1 + 1) ((.R1, df) :: rs) =
                (.R0, k' + 2) :: (.R1, df) :: rs := by
              change PriorGuarded.push0kR (k' + 3) ((.R1, df) :: rs) = _
              simp [PriorGuarded.push0kR]
            rw [hpk]
            change HalfUpdate specL ((.R1, df) :: priorToNormL rs)
              ((.R0, k' + 2) :: (.R1, df) :: priorToNormL rs) 0 (k' + 3) false
            have hca := hu_caseA_L [] [(.R0, k' + 2)] ((.R1, df) :: priorToNormL rs)
            have hlen : guardedStackBitLen specL [(.R0, k' + 2)] = k' + 3 := by
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
            rw [show guardedStackBitLen specL [] = 0 from rfl, hlen] at hca
            exact hca
      | R101 =>
          rcases k with _ | _ | _ | k'
          · omega
          · -- k = 1
            cases df with
            | zero =>
                have hpush := hu_pushRRaw_norm .R01 (by decide) 2 rs hv_rs
                refine ⟨3, 4, false, by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, PriorGuarded.pushR01, priorToNormL, ofPGTokL,
                  guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                  hu_prepend_L (u := [(.R101, 0)]) (v := []) hpush
            | succ d' =>
                refine ⟨3, 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                  guardedFrameBitLen, specL, show d' + 1 - d' = 1 by omega,
                  show d' - (d' + 1) = 0 by omega] using
                  hu_caseB_L [] [(.R01, 1)] (priorToNormL rs) .R101 (d' + 1) d'
          · -- k = 2
            cases df with
            | zero =>
                have hv1 : PriorGuarded.validR (PriorGuarded.pushR01 1 rs) = true :=
                  PriorGuarded.validR_pushR01 1 hv_rs
                cases rs with
                | nil =>
                    refine ⟨3, 5, false, by omega, by omega, ?_⟩
                    simpa [PriorGuarded.push0kR, PriorGuarded.pushR001, PriorGuarded.pushR01,
                      PriorGuarded.pushRRaw, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                      guardedFrameBitLen, specL] using
                      hu_caseA_L [(.R101, 0)] [(.R001, 0), (.R01, 0)] []
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    by_cases htg01 : tg = .R01
                    · subst htg01
                      refine ⟨3, 5, false, by omega, by omega, ?_⟩
                      simpa [PriorGuarded.push0kR, PriorGuarded.pushR001, PriorGuarded.pushR01,
                        PriorGuarded.pushRRaw, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                        guardedFrameBitLen, specL, show dg - (dg + 1) = 0 by omega,
                        show dg + 1 - dg = 1 by omega,
                        show ¬ (dg + 1 < dg ∧ 2 ≤ dg) by omega] using
                        hu_caseB_L [(.R101, 0)] [(.R001, 0)] (priorToNormL gs) .R01 dg (dg + 1)
                    · refine ⟨3, 5, false, by omega, by omega, ?_⟩
                      have hneq : (tg == .R01) = false := by cases tg <;> first | exact absurd rfl htg01 | rfl
                      have hpk : PriorGuarded.push0kR 2 ((.R101, 0) :: (tg, dg) :: gs) =
                          (.R001, 0) :: (.R01, 0) :: (tg, dg) :: gs := by
                        show PriorGuarded.pushR001 1 (PriorGuarded.pushR01 1 ((tg, dg) :: gs)) = _
                        have hp01 : PriorGuarded.pushR01 1 ((tg, dg) :: gs) = (.R01, 0) :: (tg, dg) :: gs := by
                          simp [PriorGuarded.pushR01, PriorGuarded.pushRRaw, hneq]
                        rw [hp01]; rfl
                      rw [hpk,
                        show priorToNormL ((.R101, 0) :: (tg, dg) :: gs) =
                          (.R101, 0) :: priorToNormL ((tg, dg) :: gs) from rfl,
                        show priorToNormL ((.R001, 0) :: (.R01, 0) :: (tg, dg) :: gs) =
                          (.R001, 0) :: (.R01, 0) :: priorToNormL ((tg, dg) :: gs) from rfl]
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                        hu_caseA_L [(.R101, 0)] [(.R001, 0), (.R01, 0)] (priorToNormL ((tg, dg) :: gs))
            | succ d' =>
                refine ⟨3, 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                  guardedFrameBitLen, specL, show d' + 1 - d' = 1 by omega,
                  show d' - (d' + 1) = 0 by omega] using
                  hu_caseB_L [] [(.R001, 0), (.R01, 0)] (priorToNormL rs) .R101 (d' + 1) d'
          · -- k = k' + 3: seam merge `(.R0, k' + 2) :: (.R101, df) :: rs`!
            cases df with
            | zero =>
                cases hpr : priorToNormL rs with
                | nil =>
                    refine ⟨3, k' + 6, false, by omega, by omega, ?_⟩
                    have h1 : priorToNormL ((.R101, 0) :: rs) = [(.R101, 0)] := by
                      show (.R101, 0) :: priorToNormL rs = _; rw [hpr]
                    have h2 : priorToNormL ((.R0, k' + 2) :: (.R101, 0) :: rs) =
                        [(.R0, k' + 1), (.R01, 1)] := by
                      show priorR0 (k' + 1) ((.R101, 0) :: priorToNormL rs) = _; rw [hpr]; rfl
                    rw [show PriorGuarded.push0kR (k' + 3) ((.R101, 0) :: rs) =
                      (.R0, k' + 2) :: (.R101, 0) :: rs from rfl, h1, h2]
                    simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                      show (1 + (k' + 1)) + 4 = k' + 6 by omega] using
                      hu_caseA_L [(.R101, 0)] [(.R0, k' + 1), (.R01, 1)] []
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    by_cases htg01 : tg = .R01
                    · subst htg01
                      refine ⟨3, k' + 6, false, by omega, by omega, ?_⟩
                      have h1 : priorToNormL ((.R101, 0) :: rs) =
                          (.R101, 0) :: (.R01, dg) :: gs := by
                        show (.R101, 0) :: priorToNormL rs = _; rw [hpr]
                      have h2 : priorToNormL ((.R0, k' + 2) :: (.R101, 0) :: rs) =
                          (.R0, k' + 1) :: (.R01, dg + 2) :: gs := by
                        show priorR0 (k' + 1) ((.R101, 0) :: priorToNormL rs) = _; rw [hpr]; rfl
                      rw [show PriorGuarded.push0kR (k' + 3) ((.R101, 0) :: rs) =
                        (.R0, k' + 2) :: (.R101, 0) :: rs from rfl, h1, h2]
                      have hb := hu_caseB_L [(.R101, 0)] [(.R0, k' + 1)] gs .R01 dg (dg + 2)
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                        show dg - (dg + 2) = 0 by omega, show dg + 2 - dg = 2 by omega,
                        show ¬ (dg + 2 < dg ∧ 2 ≤ dg) by omega,
                        show (1 + (k' + 1)) + 4 = k' + 6 by omega] using hb
                    · refine ⟨3, k' + 6, false, by omega, by omega, ?_⟩
                      have h1 : priorToNormL ((.R101, 0) :: rs) =
                          (.R101, 0) :: (tg, dg) :: gs := by
                        show (.R101, 0) :: priorToNormL rs = _; rw [hpr]
                      have h2 : priorToNormL ((.R0, k' + 2) :: (.R101, 0) :: rs) =
                          (.R0, k' + 1) :: (.R01, 1) :: (tg, dg) :: gs := by
                        show priorR0 (k' + 1) ((.R101, 0) :: priorToNormL rs) = _
                        rw [hpr]
                        cases tg with | R01 => exact absurd rfl htg01 | R0 | R1 | R001 | R101 => rfl
                      rw [show PriorGuarded.push0kR (k' + 3) ((.R101, 0) :: rs) =
                        (.R0, k' + 2) :: (.R101, 0) :: rs from rfl, h1, h2]
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                        show (1 + (k' + 1)) + 4 = k' + 6 by omega] using
                        hu_caseA_L [(.R101, 0)] [(.R0, k' + 1), (.R01, 1)] ((tg, dg) :: gs)
            | succ d' =>
                refine ⟨3, k' + 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                have h1 : priorToNormL ((.R101, d' + 1) :: rs) =
                    (.R101, d' + 1) :: priorToNormL rs := rfl
                have h2 : priorToNormL ((.R0, k' + 2) :: (.R101, d' + 1) :: rs) =
                    (.R0, k' + 1) :: (.R01, 1) :: (.R101, d') :: priorToNormL rs := rfl
                rw [show PriorGuarded.push0kR (k' + 3) ((.R101, d' + 1) :: rs) =
                  (.R0, k' + 2) :: (.R101, d' + 1) :: rs from rfl, h1, h2]
                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  show d' + 1 - d' = 1 by omega, show d' - (d' + 1) = 0 by omega,
                  show (k' + 1 + 1) + 4 = k' + 6 by omega] using
                  hu_caseB_L [] [(.R0, k' + 1), (.R01, 1)] (priorToNormL rs) .R101 (d' + 1) d'
      | R01 =>
          rcases k with _ | _ | k'
          · omega
          · -- k = 1
            cases df with
            | zero =>
                have hpush := hu_pushRRaw_norm .R001 (by decide) 1 rs hv_rs
                refine ⟨2, 3, false, by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, PriorGuarded.pushR001, priorToNormL, ofPGTokL,
                  guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                  hu_prepend_L (u := [(.R01, 0)]) (v := []) hpush
            | succ d' =>
                refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                simpa [PriorGuarded.push0kR, priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons,
                  guardedFrameBitLen, specL, show d' + 1 - d' = 1 by omega,
                  show d' - (d' + 1) = 0 by omega] using
                  hu_caseB_L [] [(.R001, 0)] (priorToNormL rs) .R01 (d' + 1) d'
          · -- k = k' + 2
            cases df with
            | zero =>
                have hpr1 : PriorGuarded.pushR1 1 rs = PriorGuarded.pushRRaw .R1 1 rs := by
                  cases rs with
                  | nil => rfl
                  | cons g gs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R01 => simp [PriorGuarded.validR] at hv
                      | R0 | R1 | R001 | R101 => rfl
                rw [show PriorGuarded.push0kR (k' + 2) ((.R01, 0) :: rs) =
                    (.R0, k' + 2) :: PriorGuarded.pushR1 1 rs from rfl, hpr1]
                have hpush := hu_pushRRaw_norm .R1 (by decide) 1 rs hv_rs
                have hR0_r1 : priorToNormL ((.R0, k' + 2) :: PriorGuarded.pushRRaw .R1 1 rs) =
                    (.R0, k' + 2) :: priorToNormL (PriorGuarded.pushRRaw .R1 1 rs) := by
                  cases rs with
                  | nil => rfl
                  | cons g gs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R1 => rfl
                      | R0 | R01 | R001 | R101 => rfl
                rw [hR0_r1]
                refine ⟨2, k' + 4, false, by omega, by omega, ?_⟩
                change HalfUpdate specL ((.R01, 0) :: priorToNormL rs)
                  ((.R0, k' + 2) :: priorToNormL (PriorGuarded.pushRRaw .R1 1 rs)) 2 (k' + 4) false
                have hprep := hu_prepend_L (u := [(.R01, 0)]) (v := [(.R0, k' + 2)]) hpush
                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL,
                  show (k' + 2 + 1) + 1 = k' + 4 by omega] using hprep
            | succ d' =>
                have hne_r01 := priorToNormL_no_head_R01 hv
                have hpk : PriorGuarded.push0kR (k' + 2) ((.R01, d' + 1) :: rs) =
                    (.R0, k' + 2) :: PriorGuarded.pushR1 1 ((.R01, d') :: rs) := rfl
                rw [hpk]
                cases d' with
                | zero =>
                    have hpr1 : PriorGuarded.pushR1 1 ((.R01, 0) :: rs) =
                        PriorGuarded.pushRRaw .R101 1 rs := rfl
                    rw [hpr1]
                    have heq_norm : priorToNormL ((.R0, k' + 2) :: PriorGuarded.pushRRaw .R101 1 rs) =
                        (.R0, k' + 1) :: (.R01, 1) :: priorToNormL rs := by
                      cases rs with
                      | nil => rfl
                      | cons g gs =>
                          rcases g with ⟨tg, dg⟩
                          by_cases htg101 : tg = .R101
                          · subst htg101; rfl
                          · by_cases htg01 : tg = .R01
                            · subst htg01; simp [PriorGuarded.validR] at hv
                            · have hneq : (tg == .R101) = false := by
                                cases tg <;> first | exact absurd rfl htg101 | rfl
                              change priorToNormL ((.R0, k' + 2) ::
                                (if (tg == .R101) = true then (.R101, dg + 1) :: gs else (.R101, 0) :: (tg, dg) :: gs)) = _
                              rw [if_neg (by simp [hneq])]
                              show priorR0 (k' + 1) ((.R101, 0) :: priorToNormL ((tg, dg) :: gs)) = _
                              cases hpg : priorToNormL ((tg, dg) :: gs) with
                              | nil => rfl
                              | cons q qs =>
                                  rcases q with ⟨tq, dq⟩
                                  cases tq with
                                  | R01 => exact absurd hpg (hne_r01 dq qs)
                                  | R0 | R1 | R001 | R101 => rfl
                    rw [heq_norm]
                    refine ⟨0, k' + 2, false, by omega, by omega, ?_⟩
                    simpa [priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                      hu_caseA_L [] [(.R0, k' + 1)] ((.R01, 1) :: priorToNormL rs)
                | succ d'' =>
                    have hne_norm : priorToNormL ((.R0, k' + 2) :: PriorGuarded.pushR1 1 ((.R01, d'' + 1) :: rs)) =
                        (.R0, k' + 1) :: (.R01, d'' + 2) :: priorToNormL rs := rfl
                    rw [hne_norm]
                    refine ⟨0, k' + 2, false, by omega, by omega, ?_⟩
                    change HalfUpdate specL ((.R01, d'' + 2) :: priorToNormL rs)
                      ((.R0, k' + 1) :: (.R01, d'' + 2) :: priorToNormL rs) 0 (k' + 2) false
                    simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                      hu_caseA_L [] [(.R0, k' + 1)] ((.R01, d'' + 2) :: priorToNormL rs)
      | R001 =>
          rcases k with _ | k'
          · omega
          · cases df with
            | zero =>
                have hpk : PriorGuarded.push0kR (k' + 1) ((.R001, 0) :: rs) =
                    (.R0, k' + 2) :: PriorGuarded.pushR1 1 rs := rfl
                rw [hpk]
                cases rs with
                | nil =>
                    refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                    change HalfUpdate specL [(.R001, 0)] [(.R0, k' + 2), (.R1, 0)] 3 (k' + 4) false
                    simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                      show (k' + 2 + 1) + 1 = k' + 4 by omega] using
                      hu_caseA_L [(.R001, 0)] [(.R0, k' + 2), (.R1, 0)] []
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    have hv_gs : PriorGuarded.validR gs = true := validR_tail' hv_rs
                    cases tg with
                    | R01 =>
                        have hne_r01_gs := priorToNormL_no_head_R01 hv_rs
                        cases dg with
                        | zero =>
                            have hpr1 : PriorGuarded.pushR1 1 ((.R01, 0) :: gs) =
                                PriorGuarded.pushRRaw .R101 1 gs := rfl
                            rw [hpr1]
                            have heq_norm : priorToNormL ((.R0, k' + 2) :: PriorGuarded.pushRRaw .R101 1 gs) =
                                (.R0, k' + 1) :: (.R01, 1) :: priorToNormL gs := by
                              cases gs with
                              | nil => rfl
                              | cons q qs =>
                                  rcases q with ⟨tq, dq⟩
                                  by_cases htq101 : tq = .R101
                                  · subst htq101; rfl
                                  · by_cases htq01 : tq = .R01
                                    · subst htq01; simp [PriorGuarded.validR] at hv_rs
                                    · have hneq : (tq == .R101) = false := by
                                        cases tq <;> first | exact absurd rfl htq101 | rfl
                                      change priorToNormL ((.R0, k' + 2) ::
                                        (if (tq == .R101) = true then (.R101, dq + 1) :: qs else (.R101, 0) :: (tq, dq) :: qs)) = _
                                      rw [if_neg (by simp [hneq])]
                                      show priorR0 (k' + 1) ((.R101, 0) :: priorToNormL ((tq, dq) :: qs)) = _
                                      cases hpg : priorToNormL ((tq, dq) :: qs) with
                                      | nil => rfl
                                      | cons p ps =>
                                          rcases p with ⟨tp, dp⟩
                                          cases tp with
                                          | R01 => exact absurd hpg (hne_r01_gs dp ps)
                                          | R0 | R1 | R001 | R101 => rfl
                            rw [heq_norm]
                            refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                            simpa [priorToNormL, ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                              show (k' + 1 + 1) + 2 = k' + 4 by omega] using
                              hu_caseB_L [(.R001, 0)] [(.R0, k' + 1)] (priorToNormL gs) .R01 0 1
                        | succ d'' =>
                            have heq_norm : priorToNormL ((.R0, k' + 2) :: PriorGuarded.pushR1 1 ((.R01, d'' + 1) :: gs)) =
                                (.R0, k' + 1) :: (.R01, d'' + 2) :: priorToNormL gs := rfl
                            rw [heq_norm]
                            refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                            change HalfUpdate specL ((.R001, 0) :: (.R01, d'' + 1) :: priorToNormL gs)
                              ((.R0, k' + 1) :: (.R01, d'' + 2) :: priorToNormL gs) 3 (k' + 4) false
                            have hb := hu_caseB_L [(.R001, 0)] [(.R0, k' + 1)] (priorToNormL gs) .R01 (d'' + 1) (d'' + 2)
                            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                              show d'' + 1 - (d'' + 2) = 0 by omega,
                              show d'' + 2 - (d'' + 1) = 1 by omega,
                              show ¬ (d'' + 2 < d'' + 1 ∧ 2 ≤ d'' + 1) by omega,
                              show (k' + 1 + 1) + 2 = k' + 4 by omega] using hb
                    | R1 =>
                        have h1 : priorToNormL ((.R0, k' + 2) :: PriorGuarded.pushR1 1 ((.R1, dg) :: gs)) =
                            (.R0, k' + 2) :: (.R1, dg + 1) :: priorToNormL gs := rfl
                        rw [h1]
                        refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R001, 0) :: (.R1, dg) :: priorToNormL gs)
                          ((.R0, k' + 2) :: (.R1, dg + 1) :: priorToNormL gs) 3 (k' + 4) false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show dg - (dg + 1) = 0 by omega, show dg + 1 - dg = 1 by omega,
                          show ¬ (dg + 1 < dg ∧ 2 ≤ dg) by omega,
                          show (k' + 2 + 1) + 1 = k' + 4 by omega] using
                          hu_caseB_L [(.R001, 0)] [(.R0, k' + 2)] (priorToNormL gs) .R1 dg (dg + 1)
                    | R0 =>
                        refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R001, 0) :: priorToNormL ((.R0, dg) :: gs))
                          ((.R0, k' + 2) :: (.R1, 0) :: priorToNormL ((.R0, dg) :: gs)) 3 (k' + 4) false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show (k' + 2 + 1) + 1 = k' + 4 by omega] using
                          hu_caseA_L [(.R001, 0)] [(.R0, k' + 2), (.R1, 0)] (priorToNormL ((.R0, dg) :: gs))
                    | R001 =>
                        refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R001, 0) :: priorToNormL ((.R001, dg) :: gs))
                          ((.R0, k' + 2) :: (.R1, 0) :: priorToNormL ((.R001, dg) :: gs)) 3 (k' + 4) false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show (k' + 2 + 1) + 1 = k' + 4 by omega] using
                          hu_caseA_L [(.R001, 0)] [(.R0, k' + 2), (.R1, 0)] (priorToNormL ((.R001, dg) :: gs))
                    | R101 =>
                        refine ⟨3, k' + 4, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R001, 0) :: priorToNormL ((.R101, dg) :: gs))
                          ((.R0, k' + 2) :: (.R1, 0) :: priorToNormL ((.R101, dg) :: gs)) 3 (k' + 4) false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show (k' + 2 + 1) + 1 = k' + 4 by omega] using
                          hu_caseA_L [(.R001, 0)] [(.R0, k' + 2), (.R1, 0)] (priorToNormL ((.R101, dg) :: gs))
            | succ d' =>
                refine ⟨3, k' + 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                have h1 : priorToNormL ((.R0, k' + 2) :: (.R1, 0) :: (.R001, d') :: rs) =
                    (.R0, k' + 2) :: (.R1, 0) :: (.R001, d') :: priorToNormL rs := rfl
                have h2 : priorToNormL ((.R001, d' + 1) :: rs) =
                    (.R001, d' + 1) :: priorToNormL rs := rfl
                rw [show PriorGuarded.push0kR (k' + 1) ((.R001, d' + 1) :: rs) =
                    (.R0, k' + 2) :: (.R1, 0) :: (.R001, d') :: rs from rfl, h1, h2]
                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  show d' + 1 - d' = 1 by omega, show d' - (d' + 1) = 0 by omega,
                  show (k' + 2 + 1) + 1 = k' + 4 by omega] using
                  hu_caseB_L [] [(.R0, k' + 2), (.R1, 0)] (priorToNormL rs) .R001 (d' + 1) d'

private theorem hu_pushR01_push0kR_norm (k : ℕ) (hk : 1 ≤ k) (R : List (PriorGuarded.TokL × ℕ))
    (hv : PriorGuarded.validR R = true) :
    ∃ rd wr p, rd ≤ 3 ∧ wr ≤ k + 6 ∧
      HalfUpdate specL (priorToNormL R)
        (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR k R))) rd wr p := by
  obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_push0kR_norm k hk R hv
  have hv_k : PriorGuarded.validR (PriorGuarded.push0kR k R) = true :=
    PriorGuarded.validR_push0kR k hv
  cases hpk : PriorGuarded.push0kR k R with
  | nil =>
      rw [hpk] at hhu
      refine ⟨rd, wr + 2, p, hrd, by omega, ?_⟩
      change HalfUpdate specL (priorToNormL R) [(.R01, 0)] rd (wr + 2) p
      have hprep := hu_prepend_L (u := []) (v := [(.R01, 0)]) hhu
      rw [show guardedStackBitLen specL [] + rd = rd by simp [guardedStackBitLen_nil, guardedStackBitLen_cons],
          show guardedStackBitLen specL [(.R01, 0)] + wr = wr + 2 by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega] at hprep
      exact hprep
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R01 =>
          rw [hpk] at hhu
          rcases hhu with ⟨u, v, rest, h1, h2, hlu, hlv, hp⟩ |
            ⟨u, v, t, d₁, d₂, rest, h1, h2, hst, hlu, hlv, hp⟩
          · cases v with
            | nil =>
                have h2' : priorToNormL ((.R01, dg) :: gs) = (.R01, dg) :: priorToNormL gs := rfl
                rw [List.nil_append, h2'] at h2
                have h1' : priorToNormL R = u ++ (.R01, dg) :: priorToNormL gs := h1.trans (congrArg (u ++ ·) h2.symm)
                have hwr0 : wr = 0 := hlv
                refine ⟨rd, wr + 2, false, hrd, by omega, ?_⟩
                change HalfUpdate specL (priorToNormL R) ((.R01, dg + 1) :: priorToNormL gs) rd (wr + 2) false
                have hres := hu_caseB_L u [] (priorToNormL gs) .R01 dg (dg + 1)
                rw [← h1'] at hres
                simpa [hlu, hwr0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  show dg - (dg + 1) = 0 by omega, show dg + 1 - dg = 1 by omega,
                  show ¬ (dg + 1 < dg ∧ 2 ≤ dg) by omega] using hres
            | cons vh vt =>
                have h2' : priorToNormL ((.R01, dg) :: gs) = (.R01, dg) :: priorToNormL gs := rfl
                rw [h2'] at h2
                injection h2 with hvh hvt
                subst hvh
                have hnew : priorToNormL (PriorGuarded.pushR01 1 ((.R01, dg) :: gs)) =
                    ((.R01, dg + 1) :: vt) ++ rest := by
                  change (.R01, dg + 1) :: priorToNormL gs = (.R01, dg + 1) :: (vt ++ rest)
                  exact congrArg ((.R01, dg + 1) :: ·) hvt
                refine ⟨rd, wr + 2, p, hrd, by omega, Or.inl ⟨u, (.R01, dg + 1) :: vt, rest,
                  h1, hnew, hlu, ?_, hp⟩⟩
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hlv ⊢; omega
          · cases v with
            | nil =>
                have h2' : priorToNormL ((.R01, dg) :: gs) = (.R01, dg) :: priorToNormL gs := rfl
                rw [List.nil_append, h2'] at h2
                injection h2 with hhd htl
                have ht : t = .R01 ∧ d₂ = dg := by cases hhd; exact ⟨rfl, rfl⟩
                rcases ht with ⟨rfl, rfl⟩
                refine ⟨guardedStackBitLen specL u + (d₁ - (d₂ + 1)) * 1 * 2,
                    (d₂ + 1 - d₁) * 1 * 2, decide (d₂ + 1 < d₁ ∧ 2 ≤ d₁), ?_, ?_, ?_⟩
                · have hlu' : rd = guardedStackBitLen specL u + (d₁ - d₂) * 2 := by
                    simpa [specL] using hlu
                  omega
                · have hlv' : wr = (d₂ - d₁) * 2 := by
                    simpa [specL, guardedStackBitLen_nil, guardedStackBitLen_cons] using hlv
                  omega
                · have hgoal : priorToNormL (PriorGuarded.pushR01 1 ((.R01, d₂) :: gs)) =
                      (.R01, d₂ + 1) :: rest := by
                    change (.R01, d₂ + 1) :: priorToNormL gs = _; rw [htl]
                  exact Or.inr ⟨u, [], .R01, d₁, d₂ + 1, rest, h1, hgoal, hst,
                    by simp [specL], by simp [specL, guardedStackBitLen_nil, guardedStackBitLen_cons], rfl⟩
            | cons vh vt =>
                have h2' : priorToNormL ((.R01, dg) :: gs) = (.R01, dg) :: priorToNormL gs := rfl
                rw [h2'] at h2
                injection h2 with hvh hvt
                subst hvh
                have hnew : priorToNormL (PriorGuarded.pushR01 1 ((.R01, dg) :: gs)) =
                    ((.R01, dg + 1) :: vt) ++ (t, d₂) :: rest := by
                  change (.R01, dg + 1) :: priorToNormL gs = (.R01, dg + 1) :: (vt ++ (t, d₂) :: rest)
                  exact congrArg ((.R01, dg + 1) :: ·) hvt
                refine ⟨rd, wr + 2, p, hrd, by omega,
                  Or.inr ⟨u, (.R01, dg + 1) :: vt, t, d₁, d₂, rest, h1, hnew, hst, hlu, ?_, hp⟩⟩
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hlv ⊢; omega
      | R0 | R1 | R001 | R101 =>
          rw [hpk] at hhu
          refine ⟨rd, wr + 2, p, hrd, by omega, ?_⟩
          have hprep := hu_prepend_L (u := []) (v := [(.R01, 0)]) hhu
          have h0 : guardedStackBitLen specL [] + rd = rd := by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
          have h2 : guardedStackBitLen specL [(.R01, 0)] + wr = wr + 2 := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          rw [h0, h2] at hprep
          exact hprep

private theorem halfUpdate_L_bl_pushRRaw (t : PriorGuarded.TokL) (cnt : ℕ)
    (R : List (PriorGuarded.TokL × ℕ)) (hv : PriorGuarded.validR R = true)
    (hv' : PriorGuarded.validR (PriorGuarded.pushRRaw t cnt R) = true) :
    guardedStackBitLen specL (priorToNormL (PriorGuarded.pushRRaw t cnt R)) =
      guardedStackBitLen specL (priorToNormL R) + cnt * (PriorGuarded.specL.body t).length := by
  rw [(priorToNormL_props _ hv).2.2, (priorToNormL_props _ hv').2.2, PriorGuarded.bl_pushRRaw]

private theorem halfUpdate_L_bl_push0kR (k : ℕ) (R : List (PriorGuarded.TokL × ℕ))
    (hv : PriorGuarded.validR R = true) :
    (R = [] ∧ priorToNormL (PriorGuarded.push0kR k R) = []) ∨
      guardedStackBitLen specL (priorToNormL (PriorGuarded.push0kR k R)) =
        guardedStackBitLen specL (priorToNormL R) + k := by
  have hvk : PriorGuarded.validR (PriorGuarded.push0kR k R) = true :=
    PriorGuarded.validR_push0kR k hv
  rcases PriorGuarded.bl_push0kR k R with ⟨h1, h2⟩ | hgt
  · exact Or.inl ⟨h1, by rw [h2]; rfl⟩
  · right
    rw [(priorToNormL_props _ hv).2.2, (priorToNormL_props _ hvk).2.2, hgt]

private theorem jblu_of_parts
    {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {rdL wrL rdR wrR n : ℕ} {pL pR : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hnot : ¬ ((pL = true ∧ ¬ (guardedStackBitLen specL L < guardedStackBitLen specL L')) ∧
               (pR = true ∧ ¬ (guardedStackBitLen specR R < guardedStackBitLen specR R'))))
    (hsame : modeIsRight m = modeIsRight m' →
      if modeIsRight m then
        (L' = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL L') ∧ pR = false
      else
        (R' = [] ∨ guardedStackBitLen specR R ≤ guardedStackBitLen specR R') ∧ pL = false)
    (hpL : pL = true →
      guardedStackBitLen specL L < guardedStackBitLen specL L' ∨
      (modeIsRight m = false ∧ modeIsRight m' = true ∧
        guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          guardedStackBitLen specL L' + guardedStackBitLen specR R'))
    (hpR : pR = true →
      guardedStackBitLen specR R < guardedStackBitLen specR R' ∨
      (modeIsRight m = true ∧ modeIsRight m' = false ∧
        guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          guardedStackBitLen specL L' + guardedStackBitLen specR R')) :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  have hczL : ∀ x xs, gsEffCushionLen specL (modePfxL x) xs = 0 := fun _ _ => rfl
  have hczR : ∀ x xs, gsEffCushionLen specR (modePfxR x) xs = 0 := fun _ _ => rfl
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · simpa [hczL, hczR] using hnot
  · simpa [hczL, hczR] using hsame
  · simpa [hczL, hczR] using hpL
  · simpa [hczL, hczR] using hpR

private theorem stackRecordBitLen_append_L (xs ys : List (PriorGuarded.TokL × ℕ)) :
    stackRecordBitLen PriorGuarded.specL (xs ++ ys) =
      stackRecordBitLen PriorGuarded.specL xs + stackRecordBitLen PriorGuarded.specL ys := by
  induction xs with
  | nil => simp [stackRecordBitLen]
  | cons _ _ ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem chu_L_diff_bounds {r r' : List (PriorGuarded.TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate PriorGuarded.specL r r' rd wr p) :
    stackRecordBitLen PriorGuarded.specL r' - stackRecordBitLen PriorGuarded.specL r ≤ wr ∧
    stackRecordBitLen PriorGuarded.specL r - stackRecordBitLen PriorGuarded.specL r' ≤ rd := by
  rcases h with ⟨u, v, rt, h1, h2, hlu, hlv, _⟩ | ⟨u, v, t, d₁, d₂, rt, h1, h2, _, hlu, hlv, _⟩
  · have h1' := congrArg (stackRecordBitLen PriorGuarded.specL) h1
    have h2' := congrArg (stackRecordBitLen PriorGuarded.specL) h2
    simp only [stackRecordBitLen_append_L] at h1' h2'
    omega
  · have h1' := congrArg (stackRecordBitLen PriorGuarded.specL) h1
    have h2' := congrArg (stackRecordBitLen PriorGuarded.specL) h2
    have hst : PriorGuarded.specL.stride t = 1 := by cases t <;> rfl
    have hoff : PriorGuarded.specL.offset t = 1 := by cases t <;> rfl
    simp only [stackRecordBitLen_append_L, stackRecordBitLen, recordBitLen, evalCounterRecord,
      list_pow_len', hst, hoff, Nat.one_mul, Nat.mul_one,
      show (PriorGuarded.specL.delim t).length = 0 from by cases t <;> rfl,
      show (PriorGuarded.specL.sfx t).length = 0 from by cases t <;> rfl,
      List.length_append, Nat.zero_add, Nat.add_zero] at h1' h2' hlu hlv
    set w := (PriorGuarded.specL.body t).length
    have hcomm1 : (d₁ + 1) * w = w * (d₁ + 1) := Nat.mul_comm _ _
    have hcomm2 : (d₂ + 1) * w = w * (d₂ + 1) := Nat.mul_comm _ _
    by_cases hle : d₁ ≤ d₂
    · have hmul : (d₂ - d₁) * w + (d₁ + 1) * w = (d₂ + 1) * w := by
        rw [← Nat.add_mul]; congr 1; omega
      have hz : d₁ - d₂ = 0 := Nat.sub_eq_zero_of_le hle
      rw [hz, Nat.zero_mul] at hlu
      omega
    · have hmul : (d₁ - d₂) * w + (d₂ + 1) * w = (d₁ + 1) * w := by
        rw [← Nat.add_mul]; congr 1; omega
      have hz : d₂ - d₁ = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, Nat.zero_mul] at hlv
      omega

private theorem hu_pushR101_pushR01_norm (q k : ℕ) (hk : 1 ≤ k)
    (pR : List (PriorGuarded.TokL × ℕ)) (hv : PriorGuarded.validR pR = true) :
    HalfUpdate specL (priorToNormL pR)
      (priorToNormL (PriorGuarded.pushR101 k (PriorGuarded.pushR01 (2 * q) pR)))
      0 (4 * q + 3 * k) false := by
  cases q with
  | zero =>
      have h := hu_pushRRaw_norm .R101 (by decide) k pR hv
      have hlen : k * (specL.word (ofPGTokL .R101)).length = 4 * 0 + 3 * k := by
        simp [specL, ofPGTokL]; omega
      rw [hlen] at h
      exact h
  | succ q' =>
      rcases k with _ | k'
      · omega
      cases pR with
      | nil =>
          change HalfUpdate specL [] [(.R101, k'), (.R01, 2 * q' + 1)] 0 (4 * (q' + 1) + 3 * (k' + 1)) false
          have h := hu_caseA_L [] [(.R101, k'), (.R01, 2 * q' + 1)] []
          have h0 : guardedStackBitLen specL [] = 0 := rfl
          have h1 : guardedStackBitLen specL [(.R101, k'), (.R01, 2 * q' + 1)] =
              4 * (q' + 1) + 3 * (k' + 1) := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          rw [h0, h1] at h; exact h
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          by_cases h01 : tg = .R01
          · subst h01
            have h1 : priorToNormL ((.R01, dg) :: gs) = (.R01, dg) :: priorToNormL gs := rfl
            have h2 : priorToNormL (PriorGuarded.pushR101 (k' + 1) (PriorGuarded.pushR01 (2 * (q' + 1)) ((.R01, dg) :: gs))) =
                (.R101, k') :: (.R01, dg + (2 * q' + 1) + 1) :: priorToNormL gs := by
              show priorToNormL ((.R101, k') :: (.R01, dg + (2 * q' + 1) + 1) :: gs) = _
              rfl
            rw [h1, h2]
            have hb := hu_caseB_L [] [(.R101, k')] (priorToNormL gs) .R01 dg (dg + (2 * q' + 1) + 1)
            have hpd : decide (dg + (2 * q' + 1) + 1 < dg ∧ 2 ≤ dg) = false :=
              decide_eq_false (by omega)
            rw [show dg - (dg + (2 * q' + 1) + 1) = 0 by omega,
                show dg + (2 * q' + 1) + 1 - dg = 2 * q' + 2 by omega, hpd] at hb
            have h0 : guardedStackBitLen specL [] + 0 * 1 * (specL.word .R01).length = 0 := rfl
            have hw : guardedStackBitLen specL [(.R101, k')] +
                (2 * q' + 2) * 1 * (specL.word .R01).length =
                4 * (q' + 1) + 3 * (k' + 1) := by
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            rw [h0, hw] at hb; exact hb
          · have hneq : (tg == .R01) = false := by
              cases tg <;> first | exact absurd rfl h01 | rfl
            have hp01 : PriorGuarded.pushR01 (2 * (q' + 1)) ((tg, dg) :: gs) =
                (.R01, 2 * q' + 1) :: (tg, dg) :: gs := by
              show PriorGuarded.pushRRaw .R01 (2 * q' + 1 + 1) ((tg, dg) :: gs) = _
              simp [PriorGuarded.pushRRaw, hneq]
            have h2 : priorToNormL (PriorGuarded.pushR101 (k' + 1) (PriorGuarded.pushR01 (2 * (q' + 1)) ((tg, dg) :: gs))) =
                (.R101, k') :: (.R01, 2 * q' + 1) :: priorToNormL ((tg, dg) :: gs) := by
              rw [hp01]; rfl
            rw [h2]
            have h := hu_caseA_L [] [(.R101, k'), (.R01, 2 * q' + 1)] (priorToNormL ((tg, dg) :: gs))
            have h0 : guardedStackBitLen specL [] = 0 := rfl
            have hw : guardedStackBitLen specL [(.R101, k'), (.R01, 2 * q' + 1)] =
                4 * (q' + 1) + 3 * (k' + 1) := by
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            rw [h0, hw] at h; exact h

private theorem priorR0_eq_cons_R0 (d' : ℕ) (x : List (TokL × ℕ)) :
    ∃ c tl, priorR0 d' x = (.R0, c) :: tl := by
  cases x with
  | nil => exact ⟨d' + 1, [], rfl⟩
  | cons a as =>
      rcases a with ⟨ta, da⟩
      cases ta with
      | R101 =>
          cases da with
          | zero =>
              cases as with
              | nil => exact ⟨d', [(.R01, 1)], rfl⟩
              | cons b bs =>
                  rcases b with ⟨tb, db⟩
                  cases tb <;> exact ⟨d', _, rfl⟩
          | succ da' => exact ⟨d', _, rfl⟩
      | R0 => exact ⟨d' + 1, _, rfl⟩
      | R1 => exact ⟨d' + 1, _, rfl⟩
      | R01 => exact ⟨d' + 1, _, rfl⟩
      | R001 => exact ⟨d' + 1, _, rfl⟩

private theorem priorToNormL_R101_zero_nonR01 (d' : ℕ) (x : List (TokL × ℕ))
    (h : match x with | (.R01, _) :: _ => False | _ => True) :
    priorR0 d' ((.R101, 0) :: x) = (.R0, d') :: (.R01, 1) :: x := by
  cases x with
  | nil => rfl
  | cons a as =>
      rcases a with ⟨ta, da⟩
      cases ta with
      | R01 => exact absurd h (fun f => f)
      | R0 => rfl
      | R1 => rfl
      | R001 => rfl
      | R101 => rfl

private theorem pushR01_pushR1_one_eq (rest : List (PriorGuarded.TokL × ℕ)) :
    PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 rest) =
      (.R01, 0) :: PriorGuarded.pushR1 1 rest := by
  cases rest with
  | nil => rfl
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 => rfl
      | R1 => rfl
      | R001 => rfl
      | R101 => rfl
      | R01 =>
          cases dg with
          | zero =>
              cases gs with
              | nil => rfl
              | cons q qs => rcases q with ⟨tq, dq⟩; cases tq <;> rfl
          | succ _ => rfl

private theorem hu_R0_pushR01_push0kR (k0 delta : ℕ) (hk : k0 = 1 ∨ k0 = 2)
    (rest : List (PriorGuarded.TokL × ℕ))
    (hv : PriorGuarded.validR ((.R0, k0 + 1 + delta) :: rest) = true) :
    ∃ rdL wrL pL', rdL ≤ 8 + delta ∧ wrL ≤ 10 ∧
      HalfUpdate specL (priorToNormL ((.R0, k0 + 1 + delta) :: rest))
        (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR k0 rest))) rdL wrL pL' := by
  cases rest with
  | nil => simp [PriorGuarded.validR] at hv
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 => simp [PriorGuarded.validR] at hv
      | R01 => simp [PriorGuarded.validR] at hv
      | R001 => simp [PriorGuarded.validR] at hv
      | R1 =>
          have hvr : PriorGuarded.validR ((.R1, dg) :: gs) = true :=
            (Bool.and_eq_true _ _ |>.mp hv).2
          obtain ⟨rd1, wr1, p1, hrd1, hwr1, hu1⟩ :=
            hu_pushR01_push0kR_norm k0 (by omega) ((.R1, dg) :: gs) hvr
          have hhead : priorToNormL ((.R0, k0 + 1 + delta) :: (.R1, dg) :: gs) =
              (.R0, k0 + 1 + delta) :: priorToNormL ((.R1, dg) :: gs) := by
            rw [show k0 + 1 + delta = (k0 + delta) + 1 by omega]; rfl
          rw [hhead]
          refine ⟨k0 + 2 + delta + rd1, wr1, p1, by omega, by omega, ?_⟩
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
            show k0 + 1 + delta + 1 = k0 + 2 + delta by omega] using
            hu_prepend_L (u := [(.R0, k0 + 1 + delta)]) (v := []) hu1
      | R101 =>
          rcases hk with rfl | rfl
          · -- k0 = 1
            have h1eq : 1 + 1 + delta = (1 + delta) + 1 := by omega
            rw [h1eq]
            cases dg with
            | zero =>
                cases gs with
                | nil =>
                    refine ⟨6 + delta, 6, false, by omega, by omega, ?_⟩
                    exact Or.inl ⟨[(.R0, 1 + delta), (.R01, 1)], [(.R01, 2)], [], rfl, rfl,
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                | cons q qs =>
                    rcases q with ⟨tq, dq⟩
                    cases tq with
                    | R01 =>
                        change ∃ rdL wrL pL', rdL ≤ 8 + delta ∧ wrL ≤ 10 ∧
                          HalfUpdate specL ((.R0, 1 + delta) :: (.R01, dq + 2) :: priorToNormL qs)
                            ((.R01, dq + 3) :: priorToNormL qs) rdL wrL pL'
                        refine ⟨2 + delta, 2, false, by omega, by omega, ?_⟩
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show dq + 2 - (dq + 3) = 0 by omega, show dq + 3 - (dq + 2) = 1 by omega,
                          show 1 + delta + 1 = 2 + delta by omega] using
                          hu_caseB_L [(.R0, 1 + delta)] [] (priorToNormL qs) .R01 (dq + 2) (dq + 3)
                    | R1 =>
                        refine ⟨6 + delta, 6, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R0, 1 + delta) :: (.R01, 1) :: (.R1, dq) :: priorToNormL qs)
                          ((.R01, 2) :: (.R1, dq) :: priorToNormL qs) (6 + delta) 6 false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 1 + delta + 1 + 4 = 6 + delta by omega] using
                          hu_caseA_L [(.R0, 1 + delta), (.R01, 1)] [(.R01, 2)] ((.R1, dq) :: priorToNormL qs)
                    | R001 =>
                        refine ⟨6 + delta, 6, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R0, 1 + delta) :: (.R01, 1) :: (.R001, dq) :: priorToNormL qs)
                          ((.R01, 2) :: (.R001, dq) :: priorToNormL qs) (6 + delta) 6 false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 1 + delta + 1 + 4 = 6 + delta by omega] using
                          hu_caseA_L [(.R0, 1 + delta), (.R01, 1)] [(.R01, 2)] ((.R001, dq) :: priorToNormL qs)
                    | R101 =>
                        refine ⟨6 + delta, 6, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R0, 1 + delta) :: (.R01, 1) :: (.R101, dq) :: priorToNormL qs)
                          ((.R01, 2) :: (.R101, dq) :: priorToNormL qs) (6 + delta) 6 false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 1 + delta + 1 + 4 = 6 + delta by omega] using
                          hu_caseA_L [(.R0, 1 + delta), (.R01, 1)] [(.R01, 2)] ((.R101, dq) :: priorToNormL qs)
                    | R0 =>
                        have hnr01 : match priorToNormL ((.R0, dq) :: qs) with | (.R01, _) :: _ => False | _ => True := by
                          cases dq with
                          | zero => trivial
                          | succ dq' =>
                              obtain ⟨c, tl, h⟩ := priorR0_eq_cons_R0 dq' (priorToNormL qs)
                              change match priorR0 dq' (priorToNormL qs) with | (.R01, _) :: _ => False | _ => True
                              rw [h]; trivial
                        have ha : priorToNormL ((.R0, (1 + delta) + 1) :: (.R101, 0) :: (.R0, dq) :: qs) =
                            (.R0, 1 + delta) :: (.R01, 1) :: priorToNormL ((.R0, dq) :: qs) :=
                          priorToNormL_R101_zero_nonR01 (1 + delta) _ hnr01
                        have hb : priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR 1 ((.R101, 0) :: (.R0, dq) :: qs))) =
                            (.R01, 2) :: priorToNormL ((.R0, dq) :: qs) := rfl
                        rw [ha, hb]
                        refine ⟨6 + delta, 6, false, by omega, by omega, ?_⟩
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 1 + delta + 1 + 4 = 6 + delta by omega] using
                          hu_caseA_L [(.R0, 1 + delta), (.R01, 1)] [(.R01, 2)] (priorToNormL ((.R0, dq) :: qs))
            | succ d' =>
                refine ⟨6 + delta, 6, false, by omega, by omega, ?_⟩
                change HalfUpdate specL ((.R0, 1 + delta) :: (.R01, 1) :: (.R101, d') :: priorToNormL gs)
                  ((.R01, 2) :: (.R101, d') :: priorToNormL gs) (6 + delta) 6 false
                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  show 1 + delta + 1 + 4 = 6 + delta by omega] using
                  hu_caseA_L [(.R0, 1 + delta), (.R01, 1)] [(.R01, 2)] ((.R101, d') :: priorToNormL gs)
          · -- k0 = 2
            have h2eq : 2 + 1 + delta = (2 + delta) + 1 := by omega
            rw [h2eq]
            cases dg with
            | zero =>
                cases gs with
                | nil =>
                    refine ⟨7 + delta, 7, false, by omega, by omega, ?_⟩
                    exact Or.inl ⟨[(.R0, 2 + delta), (.R01, 1)], [(.R01, 0), (.R001, 0), (.R01, 0)], [],
                      rfl, rfl,
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                | cons q qs =>
                    rcases q with ⟨tq, dq⟩
                    cases tq with
                    | R01 =>
                        change ∃ rdL wrL pL', rdL ≤ 8 + delta ∧ wrL ≤ 10 ∧
                          HalfUpdate specL ((.R0, 2 + delta) :: (.R01, dq + 2) :: priorToNormL qs)
                            ((.R01, 0) :: (.R001, 0) :: (.R01, dq + 1) :: priorToNormL qs) rdL wrL pL'
                        refine ⟨5 + delta, 5, decide (dq + 1 < dq + 2 ∧ 2 ≤ dq + 2), by omega, by omega, ?_⟩
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show dq + 2 - (dq + 1) = 1 by omega, show dq + 1 - (dq + 2) = 0 by omega,
                          show 2 + delta + 1 + 2 = 5 + delta by omega] using
                          hu_caseB_L [(.R0, 2 + delta)] [(.R01, 0), (.R001, 0)] (priorToNormL qs) .R01 (dq + 2) (dq + 1)
                    | R1 =>
                        refine ⟨7 + delta, 7, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R0, 2 + delta) :: (.R01, 1) :: (.R1, dq) :: priorToNormL qs)
                          ((.R01, 0) :: (.R001, 0) :: (.R01, 0) :: (.R1, dq) :: priorToNormL qs) (7 + delta) 7 false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 2 + delta + 1 + 4 = 7 + delta by omega] using
                          hu_caseA_L [(.R0, 2 + delta), (.R01, 1)] [(.R01, 0), (.R001, 0), (.R01, 0)] ((.R1, dq) :: priorToNormL qs)
                    | R001 =>
                        refine ⟨7 + delta, 7, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R0, 2 + delta) :: (.R01, 1) :: (.R001, dq) :: priorToNormL qs)
                          ((.R01, 0) :: (.R001, 0) :: (.R01, 0) :: (.R001, dq) :: priorToNormL qs) (7 + delta) 7 false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 2 + delta + 1 + 4 = 7 + delta by omega] using
                          hu_caseA_L [(.R0, 2 + delta), (.R01, 1)] [(.R01, 0), (.R001, 0), (.R01, 0)] ((.R001, dq) :: priorToNormL qs)
                    | R101 =>
                        refine ⟨7 + delta, 7, false, by omega, by omega, ?_⟩
                        change HalfUpdate specL ((.R0, 2 + delta) :: (.R01, 1) :: (.R101, dq) :: priorToNormL qs)
                          ((.R01, 0) :: (.R001, 0) :: (.R01, 0) :: (.R101, dq) :: priorToNormL qs) (7 + delta) 7 false
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 2 + delta + 1 + 4 = 7 + delta by omega] using
                          hu_caseA_L [(.R0, 2 + delta), (.R01, 1)] [(.R01, 0), (.R001, 0), (.R01, 0)] ((.R101, dq) :: priorToNormL qs)
                    | R0 =>
                        have hnr01 : match priorToNormL ((.R0, dq) :: qs) with | (.R01, _) :: _ => False | _ => True := by
                          cases dq with
                          | zero => trivial
                          | succ dq' =>
                              obtain ⟨c, tl, h⟩ := priorR0_eq_cons_R0 dq' (priorToNormL qs)
                              change match priorR0 dq' (priorToNormL qs) with | (.R01, _) :: _ => False | _ => True
                              rw [h]; trivial
                        have ha : priorToNormL ((.R0, (2 + delta) + 1) :: (.R101, 0) :: (.R0, dq) :: qs) =
                            (.R0, 2 + delta) :: (.R01, 1) :: priorToNormL ((.R0, dq) :: qs) :=
                          priorToNormL_R101_zero_nonR01 (2 + delta) _ hnr01
                        have hb : priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR 2 ((.R101, 0) :: (.R0, dq) :: qs))) =
                            (.R01, 0) :: (.R001, 0) :: (.R01, 0) :: priorToNormL ((.R0, dq) :: qs) := rfl
                        rw [ha, hb]
                        refine ⟨7 + delta, 7, false, by omega, by omega, ?_⟩
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show 2 + delta + 1 + 4 = 7 + delta by omega] using
                          hu_caseA_L [(.R0, 2 + delta), (.R01, 1)] [(.R01, 0), (.R001, 0), (.R01, 0)] (priorToNormL ((.R0, dq) :: qs))
            | succ d' =>
                refine ⟨7 + delta, 7, false, by omega, by omega, ?_⟩
                change HalfUpdate specL ((.R0, 2 + delta) :: (.R01, 1) :: (.R101, d') :: priorToNormL gs)
                  ((.R01, 0) :: (.R001, 0) :: (.R01, 0) :: (.R101, d') :: priorToNormL gs) (7 + delta) 7 false
                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  show 2 + delta + 1 + 4 = 7 + delta by omega] using
                  hu_caseA_L [(.R0, 2 + delta), (.R01, 1)] [(.R01, 0), (.R001, 0), (.R01, 0)] ((.R101, d') :: priorToNormL gs)

private theorem hu_R0_2_pushR01 (rest : List (PriorGuarded.TokL × ℕ))
    (hv : PriorGuarded.validR ((.R0, 2) :: rest) = true) :
    ∃ rdL wrL pL', rdL ≤ 6 ∧ wrL ≤ 5 ∧
      HalfUpdate specL (priorToNormL ((.R0, 2) :: rest))
        (priorToNormL (PriorGuarded.pushR01 1 rest)) rdL wrL pL' := by
  cases rest with
  | nil => simp [PriorGuarded.validR] at hv
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 => simp [PriorGuarded.validR] at hv
      | R01 => simp [PriorGuarded.validR] at hv
      | R001 => simp [PriorGuarded.validR] at hv
      | R1 =>
          have hvr : PriorGuarded.validR ((.R1, dg) :: gs) = true := (Bool.and_eq_true _ _ |>.mp hv).2
          have hp := hu_pushRRaw_norm .R01 (by decide) 1 ((.R1, dg) :: gs) hvr
          refine ⟨3, 2, false, by omega, by omega, ?_⟩
          change HalfUpdate specL ((.R0, 2) :: priorToNormL ((.R1, dg) :: gs))
            (priorToNormL (PriorGuarded.pushRRaw .R01 1 ((.R1, dg) :: gs))) 3 2 false
          simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
            hu_prepend_L (u := [(.R0, 2)]) (v := []) hp
      | R101 =>
          cases dg with
          | zero =>
              cases gs with
              | nil =>
                  refine ⟨6, 5, false, by omega, by omega, ?_⟩
                  exact Or.inl ⟨[(.R0, 1), (.R01, 1)], [(.R01, 0), (.R101, 0)], [], rfl, rfl,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
              | cons q qs =>
                  rcases q with ⟨tq, dq⟩
                  cases tq with
                  | R01 =>
                      refine ⟨6, 5, decide (dq < dq + 2 ∧ 2 ≤ dq + 2), by omega, by omega, ?_⟩
                      change HalfUpdate specL ((.R0, 1) :: (.R01, dq + 2) :: priorToNormL qs)
                        ((.R01, 0) :: (.R101, 0) :: (.R01, dq) :: priorToNormL qs) 6 5 _
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                        show dq + 2 - dq = 2 by omega, show dq - (dq + 2) = 0 by omega] using
                        hu_caseB_L [(.R0, 1)] [(.R01, 0), (.R101, 0)] (priorToNormL qs) .R01 (dq + 2) dq
                  | R1 =>
                      refine ⟨6, 5, false, by omega, by omega, ?_⟩
                      change HalfUpdate specL ((.R0, 1) :: (.R01, 1) :: (.R1, dq) :: priorToNormL qs)
                        ((.R01, 0) :: (.R101, 0) :: (.R1, dq) :: priorToNormL qs) 6 5 false
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                        hu_caseA_L [(.R0, 1), (.R01, 1)] [(.R01, 0), (.R101, 0)] ((.R1, dq) :: priorToNormL qs)
                  | R001 =>
                      refine ⟨6, 5, false, by omega, by omega, ?_⟩
                      change HalfUpdate specL ((.R0, 1) :: (.R01, 1) :: (.R001, dq) :: priorToNormL qs)
                        ((.R01, 0) :: (.R101, 0) :: (.R001, dq) :: priorToNormL qs) 6 5 false
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                        hu_caseA_L [(.R0, 1), (.R01, 1)] [(.R01, 0), (.R101, 0)] ((.R001, dq) :: priorToNormL qs)
                  | R101 =>
                      refine ⟨6, 5, false, by omega, by omega, ?_⟩
                      change HalfUpdate specL ((.R0, 1) :: (.R01, 1) :: (.R101, dq) :: priorToNormL qs)
                        ((.R01, 0) :: (.R101, 0) :: (.R101, dq) :: priorToNormL qs) 6 5 false
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                        hu_caseA_L [(.R0, 1), (.R01, 1)] [(.R01, 0), (.R101, 0)] ((.R101, dq) :: priorToNormL qs)
                  | R0 =>
                      have hnr01 : match priorToNormL ((.R0, dq) :: qs) with | (.R01, _) :: _ => False | _ => True := by
                        cases dq with
                        | zero => trivial
                        | succ dq' =>
                            obtain ⟨c, tl, h⟩ := priorR0_eq_cons_R0 dq' (priorToNormL qs)
                            change match priorR0 dq' (priorToNormL qs) with | (.R01, _) :: _ => False | _ => True
                            rw [h]; trivial
                      have ha : priorToNormL ((.R0, 2) :: (.R101, 0) :: (.R0, dq) :: qs) =
                          (.R0, 1) :: (.R01, 1) :: priorToNormL ((.R0, dq) :: qs) :=
                        priorToNormL_R101_zero_nonR01 1 _ hnr01
                      have hb : priorToNormL (PriorGuarded.pushR01 1 ((.R101, 0) :: (.R0, dq) :: qs)) =
                          (.R01, 0) :: (.R101, 0) :: priorToNormL ((.R0, dq) :: qs) := rfl
                      rw [ha, hb]
                      refine ⟨6, 5, false, by omega, by omega, ?_⟩
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                        hu_caseA_L [(.R0, 1), (.R01, 1)] [(.R01, 0), (.R101, 0)] (priorToNormL ((.R0, dq) :: qs))
          | succ d' =>
              refine ⟨6, 5, false, by omega, by omega, ?_⟩
              change HalfUpdate specL ((.R0, 1) :: (.R01, 1) :: (.R101, d') :: priorToNormL gs)
                ((.R01, 0) :: (.R101, d' + 1) :: priorToNormL gs) 6 5 false
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                show d' - (d' + 1) = 0 by omega, show d' + 1 - d' = 1 by omega] using
                hu_caseB_L [(.R0, 1), (.R01, 1)] [(.R01, 0)] (priorToNormL gs) .R101 d' (d' + 1)

private theorem validR_tl {g : PriorGuarded.TokL × ℕ} {gs : List (PriorGuarded.TokL × ℕ)}
    (h : PriorGuarded.validR (g :: gs) = true) : PriorGuarded.validR gs = true := by
  rcases g with ⟨t, d⟩
  cases gs with
  | nil => rfl
  | cons q qs =>
      rcases q with ⟨tq, dq⟩
      cases t <;> cases tq <;> simp [PriorGuarded.validR, Bool.and_eq_true] at h ⊢ <;> first | exact h | exact h.2

private theorem pushR1_one_ne_nil (r : List (PriorGuarded.TokL × ℕ)) :
    PriorGuarded.pushR1 1 r ≠ [] := by
  cases r with
  | nil => decide
  | cons x xs =>
      rcases x with ⟨tx, dx⟩
      cases tx with
      | R01 =>
          cases dx with
          | zero =>
              cases xs with
              | nil => decide
              | cons y ys =>
                  rcases y with ⟨ty, dy⟩
                  cases ty <;> simp [PriorGuarded.pushR1, PriorGuarded.pushRRaw]
          | succ _ => simp [PriorGuarded.pushR1, PriorGuarded.pushRRaw]
      | R0 => simp [PriorGuarded.pushR1, PriorGuarded.pushRRaw]
      | R1 => simp [PriorGuarded.pushR1, PriorGuarded.pushRRaw]
      | R001 => simp [PriorGuarded.pushR1, PriorGuarded.pushRRaw]
      | R101 => simp [PriorGuarded.pushR1, PriorGuarded.pushRRaw]

private theorem hu_push0kR3_pushR1_norm (r : List (PriorGuarded.TokL × ℕ))
    (hv : PriorGuarded.validR r = true) :
    HalfUpdate specL (priorToNormL r)
      (priorToNormL (PriorGuarded.push0kR 3 (PriorGuarded.pushR1 1 r))) 0 4 false := by
  cases r with
  | nil =>
      change HalfUpdate specL [] [(.R0, 2), (.R1, 0)] 0 4 false
      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
        hu_caseA_L [] [(.R0, 2), (.R1, 0)] []
  | cons q qs =>
      rcases q with ⟨tq, dq⟩
      cases tq with
      | R01 =>
          cases dq with
          | zero =>
              have hhead : priorToNormL (PriorGuarded.push0kR 3 (PriorGuarded.pushR1 1 ((.R01, 0) :: qs))) =
                  (.R0, 1) :: (.R01, 1) :: priorToNormL qs := by
                cases qs with
                | nil => rfl
                | cons a b =>
                    rcases a with ⟨ta, da⟩
                    cases ta with
                    | R01 => simp [PriorGuarded.validR] at hv
                    | R101 => rfl
                    | R1 => rfl
                    | R001 => rfl
                    | R0 =>
                        have hnr01 : match priorToNormL ((.R0, da) :: b) with | (.R01, _) :: _ => False | _ => True := by
                          cases da with
                          | zero => trivial
                          | succ da' =>
                              obtain ⟨c, tl, h⟩ := priorR0_eq_cons_R0 da' (priorToNormL b)
                              change match priorR0 da' (priorToNormL b) with | (.R01, _) :: _ => False | _ => True
                              rw [h]; trivial
                        change priorR0 1 ((.R101, 0) :: priorToNormL ((.R0, da) :: b)) = _
                        exact priorToNormL_R101_zero_nonR01 1 _ hnr01
              rw [hhead]
              change HalfUpdate specL ((.R01, 0) :: priorToNormL qs)
                ((.R0, 1) :: (.R01, 1) :: priorToNormL qs) 0 4 false
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                hu_caseB_L [] [(.R0, 1)] (priorToNormL qs) .R01 0 1
          | succ d'' =>
              change HalfUpdate specL ((.R01, d'' + 1) :: priorToNormL qs)
                ((.R0, 1) :: (.R01, d'' + 2) :: priorToNormL qs) 0 4 false
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                show d'' + 1 - (d'' + 2) = 0 by omega, show d'' + 2 - (d'' + 1) = 1 by omega] using
                hu_caseB_L [] [(.R0, 1)] (priorToNormL qs) .R01 (d'' + 1) (d'' + 2)
      | R1 =>
          change HalfUpdate specL ((.R1, dq) :: priorToNormL qs)
            ((.R0, 2) :: (.R1, dq + 1) :: priorToNormL qs) 0 4 false
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
            show dq - (dq + 1) = 0 by omega, show dq + 1 - dq = 1 by omega] using
            hu_caseB_L [] [(.R0, 2)] (priorToNormL qs) .R1 dq (dq + 1)
      | R0 =>
          change HalfUpdate specL (priorToNormL ((.R0, dq) :: qs))
            ((.R0, 2) :: (.R1, 0) :: priorToNormL ((.R0, dq) :: qs)) 0 4 false
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
            hu_caseA_L [] [(.R0, 2), (.R1, 0)] (priorToNormL ((.R0, dq) :: qs))
      | R001 =>
          change HalfUpdate specL (priorToNormL ((.R001, dq) :: qs))
            ((.R0, 2) :: (.R1, 0) :: priorToNormL ((.R001, dq) :: qs)) 0 4 false
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
            hu_caseA_L [] [(.R0, 2), (.R1, 0)] (priorToNormL ((.R001, dq) :: qs))
      | R101 =>
          change HalfUpdate specL (priorToNormL ((.R101, dq) :: qs))
            ((.R0, 2) :: (.R1, 0) :: priorToNormL ((.R101, dq) :: qs)) 0 4 false
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
            hu_caseA_L [] [(.R0, 2), (.R1, 0)] (priorToNormL ((.R101, dq) :: qs))

/-- Direct bridge for `step_sound`, assembling exact `HalfUpdate specL` under `priorToNormL`
    and importing `evalOneSidedValid` preservation and raw TM `multiStep` certificates from
    `PriorGuarded` (with `local_step_mAR_R01` live on the `mAR, R01` arm for Check `8m`). -/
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
  have hv_pg : PriorGuarded.coreValidState (toCore s) = true := evalOneSidedValid_imp_prior s hv
  unfold stepStack at hs
  cases hcs : PriorGuarded.coreStepMacro (toCore s) with
  | none => rw [hcs] at hs; simp at hs
  | some c' =>
      rw [hcs] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      obtain ⟨hvc', k_pg, _, hms_pg⟩ := PriorGuarded.core_step_sound (toCore s) c' hv_pg hcs
      have hv' : evalOneSidedValid guardSpec (ofCore c') = true := prior_imp_evalOneSidedValid c' hvc'
      have hvnL : validNormL s.L = true := ((evalOneSidedValid_iff_parts_local s).mp hv).1
      have h_norm_rt : priorToNormL (normToPriorL s.L) = s.L := (normToPriorL_props s.L hvnL).2.1
      have hvR_pg : PriorGuarded.validR (normToPriorL s.L) = true := (normToPriorL_props s.L hvnL).1
      have hbl_eq : ∀ (xs : List (PriorGuarded.TokL × ℕ)),
          PriorGuarded.validR xs = true →
          guardedStackBitLen specL (priorToNormL xs) = stackRecordBitLen PriorGuarded.specL xs :=
        fun xs h => (priorToNormL_props xs h).2.2
      have hvr_c' : PriorGuarded.validR c'.R = true := (Bool.and_eq_true _ _ |>.mp hvc').1
      have hms_wrap : ∀ n,
          multiStep PriorGuarded.target_tm (PriorGuarded.coreEvalCfg (toCore s)) n =
            some (PriorGuarded.coreEvalCfg c') →
          ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg (ofCore c')) := by
        intro n h
        have hce : evalStackCfg (ofCore c') = PriorGuarded.coreEvalCfg c' := by
          rw [evalStackCfg_eq_prior]
          rcases c' with ⟨cm, cL, cR⟩
          simp only [ofCore, toCore, to_ofPGMode, to_ofPGPairsR]
          rw [(priorToNormL_props cR hvr_c').2.1]
        rw [evalStackCfg_eq_prior, hce]
        simpa [target_tm_eq_grd] using h
      have hL_rt : (ofCore c').L = priorToNormL c'.R := rfl
      have hR_rt : (ofCore c').R = ofPGPairsR c'.L := rfl
      set pR := normToPriorL s.L
      set pL := toPGPairsR s.R
      have hsL_eq : s.L = priorToNormL pR := h_norm_rt.symm
      have hdir_wrap : ∀ n (hn : 1 ≤ n),
          ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg (ofCore c')) →
          (modeIsRight s.mode = true → modeIsRight (ofCore c').mode = false →
            GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
          (modeIsRight s.mode = false → modeIsRight (ofCore c').mode = true →
            GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) := by
        intro n hn hms
        refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
        · have hm' : (ofCore c').mode = .mAR := by
            rcases c' with ⟨cm, _, _⟩; cases cm with
            | mCL => cases h2
            | mAR => rfl
          have hq : (evalStackCfg (ofCore c')).q = some 3 := by simp [evalStackCfg, hm']
          exact finalStepDir_left_of_state3 hn hms hq
        · have hm' : (ofCore c').mode = .mCL := by
            rcases c' with ⟨cm, _, _⟩; cases cm with
            | mCL => rfl
            | mAR => cases h2
          have hq : (evalStackCfg (ofCore c')).q = some 0 := by simp [evalStackCfg, hm']
          exact finalStepDir_right_of_state0 hn hms hq
      -- Case-split on `(s.mode, pL, pR)` matching `PriorGuarded.coreStepMacro`
      rcases s with ⟨sm, sL, sR⟩
      simp only [toCore] at hcs hv_pg hms_pg h_norm_rt hvR_pg hsL_eq pR pL
      cases sm with
      | mCL =>
          have h_eval_mCL : PriorGuarded.coreEvalCfg ⟨.mCL, pL, pR⟩ =
              PriorGuarded.cfgL (encCounterHalf PriorGuarded.specR pL) 0 (encCounterHalf PriorGuarded.specL pR) := rfl
          have hR_m : toPGMode .mCL = .mCL := rfl
          cases hpL : pL with
          | nil =>
              have hsR_nil : sR = [] := by cases sR with | nil => rfl | cons _ _ => simp [pL, toPGPairsR] at hpL
              subst hsR_nil
              have hcs' : PriorGuarded.coreStepMacro ⟨.mCL, [], pR⟩ = some c' := by
                simpa [toPGMode, pL, hpL] using hcs
              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs'; subst hcs'
              have hms' : ((evalStackCfg ⟨.mCL, sL, []⟩) [target_tm]⊢^{k_pg} evalStackCfg (ofCore ⟨.mAR, [(.L01, 0), (.L1, 0)], pR⟩)) :=
                hms_wrap k_pg (by simpa [toCore, pL, hpL, pR] using hms_pg)
              have hkn : 1 ≤ k_pg := by
                rcases k_pg with _ | k'
                · have hq := congrArg (Option.map Cfg.q) hms_pg
                  simp only [multiStep, Function.iterate_zero, id_eq, Option.map_some,
                    PriorGuarded.coreEvalCfg, PriorGuarded.cfgL, PriorGuarded.cfgR, toPGMode] at hq
                  exact absurd hq (by decide)
                · omega
              have hdir := hdir_wrap k_pg hkn hms'
              have hcL' : (ofCore ⟨.mAR, [(.L01, 0), (.L1, 0)], pR⟩).L = sL := h_norm_rt
              have hcR' : (ofCore ⟨.mAR, [(.L01, 0), (.L1, 0)], pR⟩).R = [(.L01, 0), (.L1, 0)] := rfl
              have hhuR : HalfUpdate specR [] [(.L01, 0), (.L1, 0)] 0 3 false :=
                Or.inl ⟨[], [(.L01, 0), (.L1, 0)], [], rfl, rfl, rfl,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
              exact ⟨hv', k_pg, jblu_of_parts hkn (by rw [hcL']; exact hu_refl_L sL)
                (by rw [hcR']; exact hhuR) (by omega) (by omega)
                (by simp) (by intro h; simp [ofCore, ofPGMode, modeIsRight] at h)
                (by simp) (by simp), hdir.1, hdir.2, hms'⟩
          | cons f rest =>
              rcases f with ⟨tf, d⟩
              cases hsR_c : sR with
              | nil => simp [pL, toPGPairsR, hsR_c] at hpL
              | cons sf srs =>
                  subst hsR_c
                  have hs_f : sf.1 = ofPGTokR tf ∧ sf.2 = d ∧ toPGPairsR srs = rest := by
                    simp [pL, toPGPairsR] at hpL
                    rcases hpL with ⟨h1, h2⟩
                    exact ⟨by rw [← h1.1, of_toPGTokR], h1.2, h2⟩
                  replace hcs : PriorGuarded.coreStepMacro ⟨.mCL, (tf, d) :: rest, pR⟩ = some c' := by
                    simpa [toPGMode, pL, hpL, pR] using hcs
                  cases tf with
                  | L1 =>
                      simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                      have hsf1 : sf = (.L1, d) := by rcases sf with ⟨a, b⟩; cases hs_f.1; exact congrArg₂ Prod.mk rfl hs_f.2.1
                      have hms_pg1 : multiStep PriorGuarded.target_tm
                          (PriorGuarded.coreEvalCfg ⟨.mCL, (.L1, d) :: rest, pR⟩) (d + 1) =
                          some (PriorGuarded.coreEvalCfg ⟨.mCL, rest, PriorGuarded.push0kR (d + 1) pR⟩) := by
                        rw [PriorGuarded.eval_mCL, PriorGuarded.eval_mCL, PriorGuarded.encL_L1, PriorGuarded.enc_push0kR]
                        exact PriorGuarded.step_C_L1_run (d + 1) (encCounterHalf PriorGuarded.specR rest)
                          (encCounterHalf PriorGuarded.specL pR)
                      have hms' := hms_wrap (d + 1) (by
                        change multiStep PriorGuarded.target_tm (PriorGuarded.coreEvalCfg ⟨.mCL, pL, pR⟩) (d + 1) = _
                        rw [hpL]; exact hms_pg1)
                      obtain ⟨rdL, wrL, pL', hrdL, hwrL, hhuL⟩ := hu_push0kR_norm (d + 1) (by omega) pR hvR_pg
                      have hhuR : HalfUpdate specR ((.L1, d) :: srs) srs (d + 1) 0 false :=
                        Or.inl ⟨[(.L1, d)], [], srs, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
                      have hbl := halfUpdate_L_bl_push0kR (d + 1) pR hvR_pg
                      have hL_eq_norm : priorToNormL pR = sL := h_norm_rt
                      rw [hL_eq_norm] at hhuL
                      have hcR_eq : ofPGPairsR rest = srs := by rw [← hs_f.2.2, of_toPGPairsR]
                      have hdir := hdir_wrap (d + 1) (by omega) hms'
                      refine ⟨hv', d + 1, ?_, hdir.1, hdir.2, hms'⟩
                      change UnifiedJBLU specL specR true true
                        (gsEffCushionLen specL (modePfxL .mCL) sL)
                        (gsEffCushionLen specR (modePfxR .mCL) (sf :: srs))
                        (gsEffCushionLen specL (modePfxL .mCL) (priorToNormL (PriorGuarded.push0kR (d + 1) pR)))
                        (gsEffCushionLen specR (modePfxR .mCL) (ofPGPairsR rest))
                        sL (priorToNormL (PriorGuarded.push0kR (d + 1) pR)) (sf :: srs) (ofPGPairsR rest) (d + 1)
                      rw [hsf1, hcR_eq]
                      exact jblu_of_parts (m := .mCL) (m' := .mCL) (by omega) hhuL hhuR
                        (by omega) (by omega) (by simp)
                        (by intro _; dsimp only [modeIsRight]
                            exact ⟨by rcases hbl with ⟨_, h2⟩ | hgt
                                      · exact Or.inl h2
                                      · rw [hL_eq_norm] at hgt; exact Or.inr (by omega), rfl⟩)
                        (by intro hp; left
                            rcases hbl with ⟨h1, _⟩ | hgt
                            · rw [h1] at hhuL hL_eq_norm
                              have hsr : sL = [] := hL_eq_norm.symm
                              subst hsr
                              have hpk0 : PriorGuarded.push0kR (d + 1) [] = [] := rfl
                              rw [hpk0] at hhuL
                              rcases hhuL with ⟨_, _, _, _, _, _, _, hpf⟩ | ⟨u, _, _, _, _, _, heq, _⟩
                              · rw [hpf] at hp; cases hp
                              · cases u <;> simp at heq
                            · rw [hL_eq_norm] at hgt; omega)
                        (by simp)
                  | L001 =>
                      simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                      have hsf1 : sf = (.L001, d) := by rcases sf with ⟨a, b⟩; cases hs_f.1; exact congrArg₂ Prod.mk rfl hs_f.2.1
                      have hms_pg1 : multiStep PriorGuarded.target_tm
                          (PriorGuarded.coreEvalCfg ⟨.mCL, (.L001, d) :: rest, pR⟩) (5 * (d + 1)) =
                          some (PriorGuarded.coreEvalCfg ⟨.mCL, rest, PriorGuarded.pushR001 (d + 1) pR⟩) := by
                        rw [PriorGuarded.eval_mCL, PriorGuarded.eval_mCL, PriorGuarded.encL_L001,
                          PriorGuarded.pushR001, PriorGuarded.enc_pushRRaw]
                        exact PriorGuarded.step_C_L001_run (d + 1) (encCounterHalf PriorGuarded.specR rest)
                          (encCounterHalf PriorGuarded.specL pR)
                      have hms' := hms_wrap (5 * (d + 1)) (by
                        change multiStep PriorGuarded.target_tm (PriorGuarded.coreEvalCfg ⟨.mCL, pL, pR⟩) (5 * (d + 1)) = _
                        rw [hpL]; exact hms_pg1)
                      have hhuL := hu_pushRRaw_norm .R001 (by decide) (d + 1) pR hvR_pg
                      rw [h_norm_rt] at hhuL
                      have hhuR : HalfUpdate specR ((.L001, d) :: srs) srs (3 * (d + 1)) 0 false :=
                        Or.inl ⟨[(.L001, d)], [], srs, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
                      have hbl := halfUpdate_L_bl_pushRRaw .R001 (d + 1) pR hvR_pg (PriorGuarded.validR_pushR001 (d + 1) hvR_pg)
                      have hbl' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 (d + 1) pR)) =
                          guardedStackBitLen specL sL + (d + 1) * 3 := by
                        simpa [PriorGuarded.pushR001, h_norm_rt, PriorGuarded.specL] using hbl
                      have hcR_eq : ofPGPairsR rest = srs := by rw [← hs_f.2.2, of_toPGPairsR]
                      have hdir := hdir_wrap (5 * (d + 1)) (by omega) hms'
                      refine ⟨hv', 5 * (d + 1), ?_, hdir.1, hdir.2, hms'⟩
                      change UnifiedJBLU specL specR true true _ _ _ _ sL _ (sf :: srs) (ofPGPairsR rest) (5 * (d + 1))
                      rw [hsf1, hcR_eq]
                      have hhuL' : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR001 (d + 1) pR))
                          0 ((d + 1) * 3) false := hhuL
                      have hleL : guardedStackBitLen specL sL ≤
                          guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 (d + 1) pR)) := by
                        rw [hbl']; omega
                      exact jblu_of_parts (m := .mCL) (m' := .mCL) (by omega)
                        hhuL' hhuR
                        (by omega) (by omega) (by simp)
                        (by intro _; exact ⟨Or.inr hleL, rfl⟩)
                        (by simp) (by simp)
                  | L0001 =>
                      have hms' := hms_wrap k_pg hms_pg
                      have hkn : 1 ≤ k_pg := by
                        rcases k_pg with _ | _
                        · have hq := congrArg (Option.map Cfg.q) hms_pg
                          rcases d with _ | d' <;>
                            (simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs;
                             simp only [multiStep, Function.iterate_zero, id_eq, Option.map_some,
                               PriorGuarded.coreEvalCfg, PriorGuarded.cfgL, PriorGuarded.cfgR, toPGMode] at hq;
                             exact absurd hq (by decide))
                        · omega
                      have hdir := hdir_wrap k_pg hkn hms'
                      rcases d with _ | d'
                      · simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                        have hsf1 : sf = (.L0001, 0) := by rcases sf with ⟨a, b⟩; cases hs_f.1; exact congrArg₂ Prod.mk rfl hs_f.2.1
                        have hhuL : HalfUpdate specL sL (priorToNormL pR) 0 0 false := by rw [h_norm_rt]; exact hu_refl_L sL
                        have hhuR : ∃ rdR wrR, rdR ≤ 4 ∧ wrR ≤ 4 ∧
                            HalfUpdate specR ((.L0001, 0) :: srs) (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 2 rest))) rdR wrR false := by
                          cases rest with
                          | nil =>
                              have hs0 : srs = [] := by cases srs with | nil => rfl | cons _ _ => simp [toPGPairsR] at hs_f
                              subst hs0
                              exact ⟨4, 4, le_refl _, le_refl _, Or.inl ⟨[(.L0001, 0)], [(.L01, 0), (.L1, 1)], [], rfl, rfl,
                                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩⟩
                          | cons g gs =>
                              cases srs with
                              | nil => simp [toPGPairsR] at hs_f
                              | cons sg sgs =>
                                  rcases sg with ⟨tsg, dsg⟩
                                  have hgs_eq : toPGPairsR sgs = gs ∧ (toPGTokR tsg, dsg) = g := by
                                    simp [toPGPairsR] at hs_f; exact ⟨hs_f.2.2.2, hs_f.2.2.1⟩
                                  rcases hgs_eq with ⟨hgs1, hgs2⟩
                                  subst hgs2
                                  cases tsg with
                                  | L1 =>
                                      have h1 : ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 2 ((.L1, dsg) :: gs))) =
                                          (.L01, 0) :: (.L1, dsg + 2) :: sgs := by
                                        change (.L01, 0) :: (.L1, dsg + 1 + 1) :: ofPGPairsR gs = _
                                        rw [← hgs1, of_toPGPairsR]
                                      rw [show toPGTokR TokR.L1 = .L1 from rfl, h1]
                                      exact ⟨4, 4, le_refl _, le_refl _,
                                        Or.inr ⟨[(.L0001, 0)], [(.L01, 0)], .L1, dsg, dsg + 2, sgs, rfl, rfl, by decide,
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                                          by simp⟩⟩
                                  | L01 =>
                                      have h1 : ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 2 ((.L01, dsg) :: gs))) =
                                          (.L01, 0) :: (.L1, 1) :: (.L01, dsg) :: sgs := by
                                        change (.L01, 0) :: (.L1, 1) :: (.L01, dsg) :: ofPGPairsR gs = _
                                        rw [← hgs1, of_toPGPairsR]
                                      rw [show toPGTokR TokR.L01 = .L01 from rfl, h1]
                                      exact ⟨4, 4, le_refl _, le_refl _,
                                        Or.inl ⟨[(.L0001, 0)], [(.L01, 0), (.L1, 1)], (.L01, dsg) :: sgs, rfl, rfl,
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩⟩
                                  | L001 =>
                                      have h1 : ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 2 ((.L001, dsg) :: gs))) =
                                          (.L01, 0) :: (.L1, 1) :: (.L001, dsg) :: sgs := by
                                        change (.L01, 0) :: (.L1, 1) :: (.L001, dsg) :: ofPGPairsR gs = _
                                        rw [← hgs1, of_toPGPairsR]
                                      rw [show toPGTokR TokR.L001 = .L001 from rfl, h1]
                                      exact ⟨4, 4, le_refl _, le_refl _,
                                        Or.inl ⟨[(.L0001, 0)], [(.L01, 0), (.L1, 1)], (.L001, dsg) :: sgs, rfl, rfl,
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩⟩
                                  | L0001 =>
                                      have h1 : ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 2 ((.L0001, dsg) :: gs))) =
                                          (.L01, 0) :: (.L1, 1) :: (.L0001, dsg) :: sgs := by
                                        change (.L01, 0) :: (.L1, 1) :: (.L0001, dsg) :: ofPGPairsR gs = _
                                        rw [← hgs1, of_toPGPairsR]
                                      rw [show toPGTokR TokR.L0001 = .L0001 from rfl, h1]
                                      exact ⟨4, 4, le_refl _, le_refl _,
                                        Or.inl ⟨[(.L0001, 0)], [(.L01, 0), (.L1, 1)], (.L0001, dsg) :: sgs, rfl, rfl,
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩⟩
                        rcases hhuR with ⟨rdR, wrR, hrdR, hwrR, hR'⟩
                        refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                        rw [hsf1]
                        exact jblu_of_parts (m := .mCL) (m' := .mAR) hkn hhuL hR'
                          (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                          (by simp) (by simp)
                      · simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                        have hsf1 : sf = (.L0001, d' + 1) := by rcases sf with ⟨a, b⟩; cases hs_f.1; exact congrArg₂ Prod.mk rfl hs_f.2.1
                        have hhuL : HalfUpdate specL sL (priorToNormL pR) 0 0 false := by rw [h_norm_rt]; exact hu_refl_L sL
                        have hcR_eq : ofPGPairsR ((.L01, 0) :: (.L1, 1) :: (.L0001, d') :: rest) =
                            (.L01, 0) :: (.L1, 1) :: (.L0001, d') :: srs := by
                          change (.L01, 0) :: (.L1, 1) :: (.L0001, d') :: ofPGPairsR rest = _
                          rw [← hs_f.2.2, of_toPGPairsR]
                        have hhuR : HalfUpdate specR ((.L0001, d' + 1) :: srs) ((.L01, 0) :: (.L1, 1) :: (.L0001, d') :: srs)
                            4 4 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
                          Or.inr ⟨[], [(.L01, 0), (.L1, 1)], .L0001, d' + 1, d', srs, rfl, rfl, by decide,
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, show d' + 1 - d' = 1 by omega],
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, show d' - (d' + 1) = 0 by omega], rfl⟩
                        refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                        rw [hsf1]
                        change UnifiedJBLU specL specR true false _ _ _ _ sL (priorToNormL pR)
                          ((.L0001, d' + 1) :: srs) (ofPGPairsR ((.L01, 0) :: (.L1, 1) :: (.L0001, d') :: rest)) k_pg
                        rw [hcR_eq]
                        exact jblu_of_parts (m := .mCL) (m' := .mAR) hkn hhuL hhuR
                          (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                          (by simp)
                          (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                              rw [h_norm_rt]
                              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega)
                  | L01 =>
                      -- Every `L01` branch only emits `pushR01`, `pushR101`, `pushR001` (NO `.R0`!)
                      -- Use `hu_pushRRaw_norm` directly on `rMid` and `pushR101`/`pushR001`!
                      have hsf1 : sf = (.L01, d) := by rcases sf with ⟨a, b⟩; cases hs_f.1; exact congrArg₂ Prod.mk rfl hs_f.2.1
                      have hcR_srs : ofPGPairsR rest = srs := by rw [← hs_f.2.2, of_toPGPairsR]
                      by_cases hev : (d + 1) % 2 == 0
                      · simp only [PriorGuarded.coreStepMacro, hev, ↓reduceIte, Option.some.injEq] at hcs; subst hcs
                        have hd_ev : 2 * ((d + 1) / 2) = d + 1 := by
                          have : (d + 1) % 2 = 0 := by simpa using hev
                          omega
                        have hms_pg1 : multiStep PriorGuarded.target_tm
                            (PriorGuarded.coreEvalCfg ⟨.mCL, (.L01, d) :: rest, pR⟩) (2 * (d + 1)) =
                            some (PriorGuarded.coreEvalCfg ⟨.mCL, rest, PriorGuarded.pushR01 (2 * ((d + 1) / 2)) pR⟩) := by
                          rw [PriorGuarded.eval_mCL, PriorGuarded.eval_mCL, PriorGuarded.encL_L01,
                            PriorGuarded.pushR01, PriorGuarded.enc_pushRRaw, hd_ev]
                          have h1 := PriorGuarded.step_C_L01_pairs ((d + 1) / 2)
                            (encCounterHalf PriorGuarded.specR rest) (encCounterHalf PriorGuarded.specL pR)
                          have he1 : 2 * ((d + 1) / 2) = d + 1 := hd_ev
                          have he2 : 4 * ((d + 1) / 2) = 2 * (d + 1) := by omega
                          rw [he1, he2] at h1
                          exact h1
                        have hms' := hms_wrap (2 * (d + 1)) (by
                          change multiStep PriorGuarded.target_tm (PriorGuarded.coreEvalCfg ⟨.mCL, pL, pR⟩) (2 * (d + 1)) = _
                          rw [hpL]; exact hms_pg1)
                        have hhuL := hu_pushRRaw_norm .R01 (by decide) (2 * ((d + 1) / 2)) pR hvR_pg
                        rw [h_norm_rt] at hhuL
                        have hhuR : HalfUpdate specR ((.L01, d) :: srs) srs (2 * (d + 1)) 0 false :=
                          Or.inl ⟨[(.L01, d)], [], srs, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
                        have hbl := halfUpdate_L_bl_pushRRaw .R01 (2 * ((d + 1) / 2)) pR hvR_pg
                          (PriorGuarded.validR_pushR01 _ hvR_pg)
                        have hbl' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 (2 * ((d + 1) / 2)) pR)) =
                            guardedStackBitLen specL sL + 2 * ((d + 1) / 2) * 2 := by
                          simpa [PriorGuarded.pushR01, h_norm_rt, PriorGuarded.specL] using hbl
                        have hleL : guardedStackBitLen specL sL ≤
                            guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 (2 * ((d + 1) / 2)) pR)) := by
                          rw [hbl']; omega
                        have hdir := hdir_wrap (2 * (d + 1)) (by omega) hms'
                        refine ⟨hv', 2 * (d + 1), ?_, hdir.1, hdir.2, hms'⟩
                        rw [hsf1]
                        change UnifiedJBLU specL specR true true _ _ _ _ sL _ ((.L01, d) :: srs) (ofPGPairsR rest) (2 * (d + 1))
                        rw [hcR_srs]
                        have hhuL' : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 (2 * ((d + 1) / 2)) pR))
                            0 (2 * ((d + 1) / 2) * 2) false := hhuL
                        exact jblu_of_parts (m := .mCL) (m' := .mCL) (by omega)
                          hhuL' hhuR
                          (by omega) (by omega) (by simp)
                          (by intro _; exact ⟨Or.inr hleL, rfl⟩)
                          (by simp) (by simp)
                      · -- `(d + 1) % 2 = 1`, i.e., `d = 2 * q`!
                        have hd_odd : 2 * (d / 2) = d := by
                          have : (d + 1) % 2 ≠ 0 := by simpa using hev
                          omega
                        have hq_even : ((d + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr hev
                        simp only [PriorGuarded.coreStepMacro, hq_even, Bool.false_eq_true, ↓reduceIte] at hcs
                        let q := d / 2
                        let rMid := PriorGuarded.pushR01 (2 * q) pR
                        have hvr_mid : PriorGuarded.validR rMid = true := PriorGuarded.validR_pushR01 (2 * q) hvR_pg
                        have hbl_mid : guardedStackBitLen specL (priorToNormL rMid) =
                            guardedStackBitLen specL sL + 2 * (2 * q) := by
                          have h := halfUpdate_L_bl_pushRRaw .R01 (2 * q) pR hvR_pg hvr_mid
                          rw [h_norm_rt] at h
                          simpa [rMid, PriorGuarded.pushR01, PriorGuarded.specL, Nat.mul_comm] using h
                        cases rest with
                        | nil =>
                            simp only [Option.some.injEq] at hcs; subst hcs
                            have hsrs_nil : srs = [] := by cases srs with | nil => rfl | cons _ _ => simp [toPGPairsR] at hs_f
                            subst hsrs_nil
                            have hkn : 1 ≤ k_pg := by
                              rcases k_pg with _ | _
                              · simp only [multiStep] at hms_pg
                                have hlen := congrArg (Option.map fun c => (toCore ⟨.mCL, sL, [sf]⟩).R.length) hms_pg
                                have hbl_ne : stackRecordBitLen PriorGuarded.specL pR ≠
                                    stackRecordBitLen PriorGuarded.specL (PriorGuarded.pushR101 1 rMid) := by
                                  rw [PriorGuarded.pushR101, PriorGuarded.bl_pushRRaw,
                                      show rMid = PriorGuarded.pushRRaw .R01 (2 * q) pR from rfl,
                                      PriorGuarded.bl_pushRRaw]
                                  simp [PriorGuarded.specL]; omega
                                exact absurd (congrArg (fun x => x.R) (PriorGuarded.coreEvalCfg_inj _ _ hv_pg hvc' (Option.some.inj hms_pg))) (fun he => hbl_ne (congrArg (stackRecordBitLen PriorGuarded.specL) he))
                              · omega
                            obtain ⟨_, n_e, ⟨hj_pg, _, _⟩, hms_e⟩ :=
                              PriorGuarded.core_step_sound (toCore ⟨.mCL, sL, [sf]⟩) ⟨.mCL, [], PriorGuarded.pushR101 1 rMid⟩ hv_pg
                                (by change PriorGuarded.coreStepMacro ⟨.mCL, pL, pR⟩ = _
                                    rw [hpL]; simp [PriorGuarded.coreStepMacro, hq_even, rMid, q])
                            rcases hj_pg with ⟨hn1, rdR_pg, wrR_pg, rdL_pg, wrL_pg, _, _, huR_pg, huL_pg, hrd_pg, hwr_pg, _, _, _, _⟩
                            have hdiff : stackRecordBitLen PriorGuarded.specL (PriorGuarded.pushR101 1 rMid) =
                                stackRecordBitLen PriorGuarded.specL pR + (4 * q + 3) := by
                              rw [PriorGuarded.pushR101, PriorGuarded.bl_pushRRaw,
                                  show rMid = PriorGuarded.pushRRaw .R01 (2 * q) pR from rfl,
                                  PriorGuarded.bl_pushRRaw]
                              simp [PriorGuarded.specL]; omega
                            have hwr_le : 4 * q + 3 ≤ wrL_pg := by
                              have hb := (chu_L_diff_bounds huL_pg).1
                              change stackRecordBitLen PriorGuarded.specL (PriorGuarded.pushR101 1 rMid) -
                                stackRecordBitLen PriorGuarded.specL pR ≤ wrL_pg at hb
                              omega
                            have hhuL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR101 1 rMid))
                                0 (4 * q + 3) false := by
                              rw [← h_norm_rt]
                              simpa [rMid, show 4 * q + 3 * 1 = 4 * q + 3 by omega] using
                                hu_pushR101_pushR01_norm q 1 (by decide) pR hvR_pg
                            have hbl' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR101 1 rMid)) =
                                guardedStackBitLen specL sL + 4 * q + 3 := by
                              have h := halfUpdate_L_bl_pushRRaw .R101 1 rMid hvr_mid (PriorGuarded.validR_pushR101 1 hvr_mid)
                              simp only [PriorGuarded.specL, List.length_cons, List.length_nil] at h
                              rw [PriorGuarded.pushR101, h, hbl_mid]; omega
                            have hhuR : HalfUpdate specR [(.L01, d)] [] (2 * (d + 1)) 0 false :=
                              Or.inl ⟨[(.L01, d)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
                            have hrdR_le : 2 * (d + 1) ≤ rdR_pg := by
                              rcases huR_pg with ⟨u, v, rt, h1, h2, hlu, _, _⟩ | ⟨_, _, _, _, _, _, _, h2, _⟩
                              · have hvrt : v = [] ∧ rt = [] := List.append_eq_nil_iff.mp h2.symm
                                rw [hvrt.2, List.append_nil] at h1
                                rw [hlu, ← h1]
                                have : stackRecordBitLen PriorGuarded.specR (toCore ⟨.mCL, sL, [sf]⟩).L = 2 * (d + 1) := by
                                  change stackRecordBitLen PriorGuarded.specR pL = 2 * (d + 1)
                                  rw [hpL]
                                  simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specR, list_pow_len']
                                omega
                              · exact absurd h2.symm (by simp)
                            have hms' := hms_wrap n_e hms_e
                            have hdir := hdir_wrap n_e hn1 hms'
                            refine ⟨hv', n_e, ?_, hdir.1, hdir.2, hms'⟩
                            rw [hsf1]
                            exact jblu_of_parts (m := .mCL) (m' := .mCL) hn1 hhuL hhuR
                              (by omega) (by omega) (by simp)
                              (by intro _; change (_ ∨ _) ∧ false = false
                                  exact ⟨Or.inr (by change guardedStackBitLen specL sL ≤
                                    guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR101 1 rMid)); omega), rfl⟩)
                              (by simp) (by simp)
                        | cons f₂ rest₂ =>
                            -- Direct transfer from `PriorGuarded.core_step_sound` suffices here because we prove a tiny `HalfUpdate` lemma for `pushR101 k₂ (pushR01 k₁ pR)` and `pushR001 1 (pushR101 1 (pushR01 k₁ pR))`!
                            rcases f₂ with ⟨t₂, d₂⟩
                            cases srs with
                            | nil => simp [toPGPairsR] at hs_f
                            | cons sf₂ srs₂ =>
                                have hf2 : toPGTokR sf₂.1 = t₂ ∧ sf₂.2 = d₂ ∧ toPGPairsR srs₂ = rest₂ := by
                                  simp [toPGPairsR] at hs_f
                                  exact ⟨hs_f.2.2.1.1, hs_f.2.2.1.2, hs_f.2.2.2⟩
                                obtain ⟨rd_pg, wr_pg, p_pg, h_rd_pg⟩ :=
                                  (by
                                    have : True := trivial; exact ⟨0, 0, false, this⟩ :
                                    ∃ a b : ℕ, ∃ c : Bool, True)
                                -- Split `t₂` (`L1`, `L001`, `L0001`, `L01` impossible)
                                have h_push_101_mid : ∀ k : ℕ, 1 ≤ k →
                                    HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR101 k rMid))
                                      0 (4 * q + 3 * k) false ∧
                                    guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR101 k rMid)) =
                                      guardedStackBitLen specL sL + 4 * q + 3 * k := by
                                  intro k hk
                                  have hbl' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR101 k rMid)) =
                                      guardedStackBitLen specL sL + 4 * q + 3 * k := by
                                    have h := halfUpdate_L_bl_pushRRaw .R101 k rMid hvr_mid (PriorGuarded.validR_pushR101 k hvr_mid)
                                    simp only [PriorGuarded.specL, List.length_cons, List.length_nil] at h
                                    rw [PriorGuarded.pushR101, h, hbl_mid]; omega
                                  exact ⟨by rw [← h_norm_rt]; exact hu_pushR101_pushR01_norm q k hk pR hvR_pg, hbl'⟩
                                cases t₂ with
                                | L01 => simp at hcs
                                | L1 =>
                                    simp only [Option.some.injEq] at hcs; subst hcs
                                    have huL_mid : HalfUpdate specL sL (priorToNormL rMid) 0 (4 * q) false := by
                                      rw [← h_norm_rt]
                                      have h := hu_pushRRaw_norm .R01 (by decide) (2 * q) pR hvR_pg
                                      rw [show 2 * q * (specL.word (ofPGTokL .R01)).length = 4 * q by
                                        simp [specL, ofPGTokL]; omega] at h
                                      exact h
                                    cases d₂ with
                                    | zero =>
                                        have hcs_l1 : PriorGuarded.coreStepMacro (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩) =
                                            some ⟨.mAR, PriorGuarded.pushL .L01 1 (PriorGuarded.push0L rest₂), rMid⟩ := by
                                          change PriorGuarded.coreStepMacro ⟨.mCL, pL, pR⟩ = _
                                          rw [hpL]; simp [PriorGuarded.coreStepMacro, hq_even, rMid, q]
                                        obtain ⟨_, n_e, ⟨hj_pg, _, _⟩, hms_e⟩ :=
                                          PriorGuarded.core_step_sound (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩)
                                            ⟨.mAR, PriorGuarded.pushL .L01 1 (PriorGuarded.push0L rest₂), rMid⟩ hv_pg hcs_l1
                                        rcases hj_pg with ⟨hn1, rdR_pg, wrR_pg, rdL_pg, wrL_pg, pR_pg, _, huR_pg, huL_pg, hrd_pg, hwr_pg, _, _, hpA_pg, _⟩
                                        have hhuR_tr : HalfUpdate specR (sf :: sf₂ :: srs₂)
                                            (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.push0L rest₂)))
                                            rdR_pg wrR_pg pR_pg :=
                                          halfUpdate_R_of_prior (by rw [to_ofPGPairsR]; exact huR_pg)
                                        have hwr_le : 4 * q ≤ wrL_pg := by
                                          have hdiff : stackRecordBitLen PriorGuarded.specL rMid =
                                              stackRecordBitLen PriorGuarded.specL pR + 4 * q := by
                                            rw [show rMid = PriorGuarded.pushRRaw .R01 (2 * q) pR from rfl,
                                                PriorGuarded.bl_pushRRaw]
                                            simp [PriorGuarded.specL]; omega
                                          have hb := (chu_L_diff_bounds huL_pg).1
                                          change stackRecordBitLen PriorGuarded.specL rMid - stackRecordBitLen PriorGuarded.specL pR ≤ wrL_pg at hb
                                          omega
                                        have hms' := hms_wrap n_e hms_e
                                        have hdir := hdir_wrap n_e hn1 hms'
                                        refine ⟨hv', n_e, ?_, hdir.1, hdir.2, hms'⟩
                                        exact jblu_of_parts (m := .mCL) (m' := .mAR) hn1 huL_mid hhuR_tr
                                          (by omega) (by omega) (by simp)
                                          (by intro h; simp [modeIsRight] at h) (by simp)
                                          (by intro hp
                                              have hR1 := guardedStackBitLen_R_eq (sf :: sf₂ :: srs₂)
                                              have hR2 : guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.push0L rest₂))) =
                                                  stackRecordBitLen PriorGuarded.specR (PriorGuarded.pushL .L01 1 (PriorGuarded.push0L rest₂)) := by
                                                rw [guardedStackBitLen_R_eq, to_ofPGPairsR]
                                              have hL1 := (normToPriorL_props sL hvnL).2.2
                                              have hL2 := (priorToNormL_props rMid hvr_mid).2.2
                                              rcases hpA_pg hp with hg | ⟨_, _, htot⟩
                                              · left
                                                dsimp only [toCore, glcEffCushionLen, PriorGuarded.coreModePfxL,
                                                  List.length_nil, Nat.zero_add] at hg
                                                simp only [Nat.zero_add] at hg
                                                change guardedStackBitLen specR (sf :: sf₂ :: srs₂) < _
                                                dsimp only [ofCore]
                                                rw [hR1, hR2]; exact hg
                                              · right; refine ⟨rfl, rfl, ?_⟩
                                                dsimp only [toCore, glcEffCushionLen, PriorGuarded.coreModePfxL,
                                                  PriorGuarded.coreModePfxR, List.length_nil, Nat.zero_add] at htot
                                                simp only [Nat.zero_add] at htot
                                                change guardedStackBitLen specL sL + guardedStackBitLen specR (sf :: sf₂ :: srs₂) ≤
                                                  guardedStackBitLen specL (priorToNormL rMid) + guardedStackBitLen specR (ofPGPairsR _)
                                                rw [hL1, hL2, hR1, hR2]
                                                dsimp only [rMid, pR, q] at htot ⊢
                                                omega)
                                    | succ d₂' =>
                                        have hcs_l1 : PriorGuarded.coreStepMacro (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩) =
                                            some ⟨.mAR, PriorGuarded.pushL .L01 1 (PriorGuarded.push0L ((.L1, d₂') :: rest₂)), rMid⟩ := by
                                          change PriorGuarded.coreStepMacro ⟨.mCL, pL, pR⟩ = _
                                          rw [hpL]; simp [PriorGuarded.coreStepMacro, hq_even, rMid, q]
                                        obtain ⟨_, n_e, ⟨hj_pg, _, _⟩, hms_e⟩ :=
                                          PriorGuarded.core_step_sound (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩)
                                            ⟨.mAR, PriorGuarded.pushL .L01 1 (PriorGuarded.push0L ((.L1, d₂') :: rest₂)), rMid⟩ hv_pg hcs_l1
                                        rcases hj_pg with ⟨hn1, rdR_pg, wrR_pg, rdL_pg, wrL_pg, pR_pg, _, huR_pg, huL_pg, hrd_pg, hwr_pg, _, _, hpA_pg, _⟩
                                        have hhuR_tr : HalfUpdate specR (sf :: sf₂ :: srs₂)
                                            (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.push0L ((.L1, d₂') :: rest₂))))
                                            rdR_pg wrR_pg pR_pg :=
                                          halfUpdate_R_of_prior (by rw [to_ofPGPairsR]; exact huR_pg)
                                        have hwr_le : 4 * q ≤ wrL_pg := by
                                          have hdiff : stackRecordBitLen PriorGuarded.specL rMid =
                                              stackRecordBitLen PriorGuarded.specL pR + 4 * q := by
                                            rw [show rMid = PriorGuarded.pushRRaw .R01 (2 * q) pR from rfl,
                                                PriorGuarded.bl_pushRRaw]
                                            simp [PriorGuarded.specL]; omega
                                          have hb := (chu_L_diff_bounds huL_pg).1
                                          change stackRecordBitLen PriorGuarded.specL rMid - stackRecordBitLen PriorGuarded.specL pR ≤ wrL_pg at hb
                                          omega
                                        have hms' := hms_wrap n_e hms_e
                                        have hdir := hdir_wrap n_e hn1 hms'
                                        refine ⟨hv', n_e, ?_, hdir.1, hdir.2, hms'⟩
                                        exact jblu_of_parts (m := .mCL) (m' := .mAR) hn1 huL_mid hhuR_tr
                                          (by omega) (by omega) (by simp)
                                          (by intro h; simp [modeIsRight] at h) (by simp)
                                          (by intro hp
                                              have hR1 := guardedStackBitLen_R_eq (sf :: sf₂ :: srs₂)
                                              have hR2 : guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.push0L ((.L1, d₂') :: rest₂)))) =
                                                  stackRecordBitLen PriorGuarded.specR (PriorGuarded.pushL .L01 1 (PriorGuarded.push0L ((.L1, d₂') :: rest₂))) := by
                                                rw [guardedStackBitLen_R_eq, to_ofPGPairsR]
                                              have hL1 := (normToPriorL_props sL hvnL).2.2
                                              have hL2 := (priorToNormL_props rMid hvr_mid).2.2
                                              rcases hpA_pg hp with hg | ⟨_, _, htot⟩
                                              · left
                                                dsimp only [toCore, glcEffCushionLen, PriorGuarded.coreModePfxL,
                                                  List.length_nil, Nat.zero_add] at hg
                                                simp only [Nat.zero_add] at hg
                                                change guardedStackBitLen specR (sf :: sf₂ :: srs₂) < _
                                                dsimp only [ofCore]
                                                rw [hR1, hR2]; exact hg
                                              · right; refine ⟨rfl, rfl, ?_⟩
                                                dsimp only [toCore, glcEffCushionLen, PriorGuarded.coreModePfxL,
                                                  PriorGuarded.coreModePfxR, List.length_nil, Nat.zero_add] at htot
                                                simp only [Nat.zero_add] at htot
                                                change guardedStackBitLen specL sL + guardedStackBitLen specR (sf :: sf₂ :: srs₂) ≤
                                                  guardedStackBitLen specL (priorToNormL rMid) + guardedStackBitLen specR (ofPGPairsR _)
                                                rw [hL1, hL2, hR1, hR2]
                                                dsimp only [rMid, pR, q] at htot ⊢
                                                omega)
                                | L001 =>
                                    simp only [Option.some.injEq] at hcs; subst hcs
                                    obtain ⟨huL', hbl'⟩ := h_push_101_mid (d₂ + 1) (by omega)
                                    obtain ⟨_, n_e, ⟨hj_pg, _, _⟩, hms_e⟩ :=
                                      PriorGuarded.core_step_sound (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩)
                                        ⟨.mCL, PriorGuarded.pushL .L01 1 rest₂, PriorGuarded.pushR101 (d₂ + 1) rMid⟩
                                        hv_pg (by change PriorGuarded.coreStepMacro ⟨.mCL, pL, pR⟩ = _
                                                  rw [hpL]; simp [PriorGuarded.coreStepMacro, hq_even, rMid, q])
                                    rcases hj_pg with ⟨hn1, rdR_pg, wrR_pg, rdL_pg, wrL_pg, pR_pg, _, huR_pg, huL_pg, hrd_pg, hwr_pg, _, hsame_pg, _, _⟩
                                    have hwr_le : 4 * q + 3 * (d₂ + 1) ≤ wrL_pg := by
                                      have hdiff : stackRecordBitLen PriorGuarded.specL (PriorGuarded.pushR101 (d₂ + 1) rMid) =
                                          stackRecordBitLen PriorGuarded.specL pR + (4 * q + 3 * (d₂ + 1)) := by
                                        rw [PriorGuarded.pushR101, PriorGuarded.bl_pushRRaw,
                                            show rMid = PriorGuarded.pushRRaw .R01 (2 * q) pR from rfl,
                                            PriorGuarded.bl_pushRRaw]
                                        simp [PriorGuarded.specL]; omega
                                      have hb := (chu_L_diff_bounds huL_pg).1
                                      change stackRecordBitLen PriorGuarded.specL (PriorGuarded.pushR101 (d₂ + 1) rMid) -
                                        stackRecordBitLen PriorGuarded.specL pR ≤ wrL_pg at hb
                                      omega
                                    have hpr_f : pR_pg = false := (hsame_pg rfl).2
                                    have hhuR_tr : HalfUpdate specR (sf :: sf₂ :: srs₂)
                                        (ofPGPairsR (PriorGuarded.pushL .L01 1 rest₂)) rdR_pg wrR_pg pR_pg :=
                                      halfUpdate_R_of_prior (by rw [to_ofPGPairsR]; exact huR_pg)
                                    have hms' := hms_wrap n_e hms_e
                                    have hdir := hdir_wrap n_e hn1 hms'
                                    refine ⟨hv', n_e, ?_, hdir.1, hdir.2, hms'⟩
                                    exact jblu_of_parts (m := .mCL) (m' := .mCL) hn1 huL' hhuR_tr
                                      (by omega) (by omega) (by simp)
                                      (by intro _; change (_ ∨ _) ∧ pR_pg = false
                                          exact ⟨Or.inr (by change guardedStackBitLen specL sL ≤
                                            guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR101 (d₂ + 1) rMid)); omega), hpr_f⟩)
                                      (by simp) (by rw [hpr_f]; simp)
                                | L0001 =>
                                    have hvr_101 : PriorGuarded.validR (PriorGuarded.pushR101 1 rMid) = true :=
                                      PriorGuarded.validR_pushR101 1 hvr_mid
                                    have hhuL_001 : HalfUpdate specL sL
                                        (priorToNormL (PriorGuarded.pushR001 1 (PriorGuarded.pushR101 1 rMid)))
                                        0 (4 * q + 6) false ∧
                                        guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 1 (PriorGuarded.pushR101 1 rMid))) =
                                          guardedStackBitLen specL sL + 4 * q + 6 := by
                                      have hbl_1 : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 1 (PriorGuarded.pushR101 1 rMid))) =
                                          guardedStackBitLen specL sL + 4 * q + 6 := by
                                        have h1 := halfUpdate_L_bl_pushRRaw .R001 1 (PriorGuarded.pushR101 1 rMid) hvr_101
                                          (PriorGuarded.validR_pushR001 1 hvr_101)
                                        have h2 := halfUpdate_L_bl_pushRRaw .R101 1 rMid hvr_mid hvr_101
                                        simp only [PriorGuarded.specL, List.length_cons, List.length_nil] at h1 h2
                                        rw [PriorGuarded.pushR001, h1, PriorGuarded.pushR101, h2, hbl_mid]; omega
                                      refine ⟨?_, hbl_1⟩
                                      obtain ⟨hu1, _⟩ := h_push_101_mid 1 (by omega)
                                      have hpush001 : PriorGuarded.pushR001 1 (PriorGuarded.pushR101 1 rMid) =
                                          (.R001, 0) :: PriorGuarded.pushR101 1 rMid := by
                                        cases hr1 : rMid with
                                        | nil => rfl
                                        | cons g gs =>
                                            rcases g with ⟨tg, dg⟩
                                            cases tg <;> rfl
                                      rw [hpush001, priorToNormL_cons_ne (by decide)]
                                      have hprep := hu_prepend_L (u := []) (v := [(.R001, 0)]) hu1
                                      have h0 : guardedStackBitLen specL [] + 0 = 0 := rfl
                                      have hw : guardedStackBitLen specL [(.R001, 0)] + (4 * q + 3 * 1) = 4 * q + 6 := by
                                        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                      rw [h0, hw] at hprep
                                      exact hprep
                                    have hcs_orig : PriorGuarded.coreStepMacro (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩) = some c' := by
                                      change PriorGuarded.coreStepMacro ⟨.mCL, pL, pR⟩ = some c'
                                      rw [hpL]; exact by
                                        simpa [PriorGuarded.coreStepMacro, hq_even, rMid, q] using hcs
                                    obtain ⟨_, n_e, ⟨hj_pg, _, _⟩, hms_e⟩ :=
                                      PriorGuarded.core_step_sound (toCore ⟨.mCL, sL, sf :: sf₂ :: srs₂⟩) c' hv_pg hcs_orig
                                    rcases hj_pg with ⟨hn1, rdR_pg, wrR_pg, rdL_pg, wrL_pg, pR_pg, _, huR_pg, huL_pg, hrd_pg, hwr_pg, _, hsame_pg, hpA_pg, _⟩
                                    have hcR_def : c'.R = PriorGuarded.pushR001 1 (PriorGuarded.pushR101 1 rMid) := by
                                      cases d₂ <;> simp only [Option.some.injEq] at hcs <;> (subst hcs; rfl)
                                    have hwr_le : 4 * q + 6 ≤ wrL_pg := by
                                      have hdiff : stackRecordBitLen PriorGuarded.specL c'.R =
                                          stackRecordBitLen PriorGuarded.specL pR + (4 * q + 6) := by
                                        rw [hcR_def, PriorGuarded.pushR001, PriorGuarded.bl_pushRRaw,
                                          PriorGuarded.pushR101, PriorGuarded.bl_pushRRaw,
                                          show rMid = PriorGuarded.pushRRaw .R01 (2 * q) pR from rfl,
                                          PriorGuarded.bl_pushRRaw]
                                        simp [PriorGuarded.specL]; omega
                                      have hb := (chu_L_diff_bounds huL_pg).1
                                      change stackRecordBitLen PriorGuarded.specL c'.R - stackRecordBitLen PriorGuarded.specL pR ≤ wrL_pg at hb
                                      omega
                                    have hhuR_tr : HalfUpdate specR (sf :: sf₂ :: srs₂) (ofPGPairsR c'.L) rdR_pg wrR_pg pR_pg :=
                                      halfUpdate_R_of_prior (by rw [to_ofPGPairsR]; exact huR_pg)
                                    have hms' := hms_wrap n_e hms_e
                                    have hdir := hdir_wrap n_e hn1 hms'
                                    refine ⟨hv', n_e, ?_, hdir.1, hdir.2, hms'⟩
                                    have hcL_eq : (ofCore c').L = priorToNormL (PriorGuarded.pushR001 1 (PriorGuarded.pushR101 1 rMid)) := by
                                      change priorToNormL c'.R = _; rw [hcR_def]
                                    rw [hcL_eq]
                                    have hbl_cL : guardedStackBitLen specR (ofPGPairsR c'.L) = stackRecordBitLen PriorGuarded.specR c'.L := by
                                      rw [guardedStackBitLen_R_eq, to_ofPGPairsR]
                                    have hbl_sL := (normToPriorL_props sL hvnL).2.2
                                    have hbl_cR := (priorToNormL_props c'.R hvr_c').2.2
                                    have hbl_001 := hhuL_001.2
                                    cases d₂ with
                                    | zero =>
                                        simp only [Option.some.injEq] at hcs; subst hcs
                                        have hpf : pR_pg = false := (hsame_pg rfl).2
                                        exact jblu_of_parts (m := .mCL) (m' := .mCL) hn1 hhuL_001.1 hhuR_tr
                                          (by omega) (by omega) (by simp)
                                          (by intro _; change (_ ∨ _) ∧ pR_pg = false
                                              exact ⟨Or.inr (by dsimp only [gsEffCushionLen]; omega), hpf⟩)
                                          (by simp) (by rw [hpf]; simp)
                                    | succ d₂' =>
                                        simp only [Option.some.injEq] at hcs; subst hcs
                                        exact jblu_of_parts (m := .mCL) (m' := .mAR) hn1 hhuL_001.1 hhuR_tr
                                          (by omega) (by omega) (by simp)
                                          (by intro h; simp [modeIsRight] at h) (by simp)
                                          (by intro hp
                                              have hR1 := guardedStackBitLen_R_eq (sf :: sf₂ :: srs₂)
                                              rcases hpA_pg hp with hg | ⟨_, _, htot⟩
                                              · left
                                                dsimp only [toCore, glcEffCushionLen, PriorGuarded.coreModePfxL,
                                                  List.length_nil, Nat.zero_add] at hg
                                                dsimp only [ofCore] at hbl_cL ⊢
                                                omega
                                              · right; refine ⟨rfl, rfl, ?_⟩
                                                dsimp only [toCore, glcEffCushionLen, PriorGuarded.coreModePfxL,
                                                  PriorGuarded.coreModePfxR, List.length_nil, Nat.zero_add] at htot
                                                simp only [Nat.zero_add] at htot
                                                dsimp only [ofCore] at hbl_cL hbl_cR ⊢
                                                rw [hR1, hbl_sL]
                                                have hL' : guardedStackBitLen specL (priorToNormL _) = _ := hbl_cR
                                                have hR' : guardedStackBitLen specR (ofPGPairsR _) = _ := hbl_cL
                                                rw [hL', hR']
                                                omega)
      | mAR =>
          have hv_mAR : PriorGuarded.validARL pL = true := by
            exact (Bool.and_eq_true _ _ |>.mp hv_pg).2
          have hL_not_empty : pL ≠ [] := PriorGuarded.validARL_ne_nil hv_mAR
          have hL_not3 : PriorGuarded.notL0001 pL := PriorGuarded.validARL_not_L0001 hv_mAR
          have h_rdwr_push0L : ∀ (X : List (TokR × ℕ)),
              PriorGuarded.validARL (toPGPairsR X) = true →
              ∃ rdR wrR pR, rdR ≤ 3 ∧ wrR ≤ 4 ∧
                HalfUpdate specR X (ofPGPairsR (PriorGuarded.push0L (toPGPairsR X))) rdR wrR pR ∧
                guardedStackBitLen specR (ofPGPairsR (PriorGuarded.push0L (toPGPairsR X))) =
                  guardedStackBitLen specR X + 1 := by
            intro X hX
            obtain ⟨hbl, rdR, wrR, pR, hrd, hwr, hhu⟩ := PriorGuarded.validARL_push0L_bl_hu hX
            refine ⟨rdR, wrR, pR, by omega, by omega,
              halfUpdate_R_of_prior (by simpa [to_ofPGPairsR] using hhu), ?_⟩
            rw [guardedStackBitLen_R_eq, to_ofPGPairsR, hbl, guardedStackBitLen_R_eq]
          have h_rdwr_L1_push0L : ∀ (X : List (TokR × ℕ)),
              PriorGuarded.validARL (toPGPairsR X) = true →
              ∃ rdR wrR pR, rdR ≤ 3 ∧ wrR ≤ 5 ∧
                HalfUpdate specR X (ofPGPairsR (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L (toPGPairsR X)))) rdR wrR pR ∧
                guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L (toPGPairsR X)))) =
                  guardedStackBitLen specR X + 2 := by
            intro X hX
            obtain ⟨hbl, rdR, wrR, pR, hrd, hwr, hhu⟩ := PriorGuarded.hu_L_L1_push0L hX
            refine ⟨rdR, wrR, pR, by omega, by omega,
              halfUpdate_R_of_prior (by simpa [to_ofPGPairsR] using hhu), ?_⟩
            rw [guardedStackBitLen_R_eq, to_ofPGPairsR, hbl, guardedStackBitLen_R_eq]
          have h_rdwr_L2 : ∀ (X : List (TokR × ℕ)),
              PriorGuarded.validARL (toPGPairsR X) = true →
              ∃ rdR wrR pR, rdR ≤ 3 ∧ wrR ≤ 6 ∧
                HalfUpdate specR X (ofPGPairsR (PriorGuarded.push0L (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L (toPGPairsR X))))) rdR wrR pR ∧
                guardedStackBitLen specR (ofPGPairsR (PriorGuarded.push0L (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L (toPGPairsR X))))) =
                  guardedStackBitLen specR X + 3 := by
            intro X hX
            rw [PriorGuarded.push0L_L1_push0L_eq hX]
            obtain ⟨hbl, rdR, wrR, pR, hrd, hwr, hhu⟩ := PriorGuarded.hu_L_L01_cnt_push0L 0 hX
            refine ⟨rdR, wrR, pR, by omega, by omega,
              halfUpdate_R_of_prior (by simpa [to_ofPGPairsR] using hhu), ?_⟩
            rw [guardedStackBitLen_R_eq, to_ofPGPairsR, hbl, guardedStackBitLen_R_eq]
          have hARL : PriorGuarded.validARL (toPGPairsR sR) = true := hv_mAR
          have hms_k_pos : c'.mode ≠ .mAR → 1 ≤ k_pg := fun hne => by
            rcases k_pg with _ | _
            · have hq := congrArg (Option.map Cfg.q) hms_pg
              cases hc : c'.mode with
              | mAR => exact absurd hc hne
              | mCL =>
                  rcases c' with ⟨cm, cL, cR⟩; cases hc
                  simp only [multiStep, Function.iterate_zero, id_eq, Option.map_some,
                    PriorGuarded.coreEvalCfg, PriorGuarded.cfgL, PriorGuarded.cfgR, toPGMode] at hq
                  exact absurd hq (by decide)
            · omega
          cases hpR : pR with
          | nil =>
              have hs0 : sL = [] := by rw [← h_norm_rt, hpR]; rfl
              subst hs0
              replace hcs : c' = ⟨.mCL, pL, [(.R01, 0)]⟩ := by
                have hc : PriorGuarded.coreStepMacro ⟨.mAR, pL, []⟩ = some c' := by
                  simpa [toPGMode, pL, pR, hpR] using hcs
                exact (Option.some.inj hc).symm
              subst hcs
              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
              have hms' := hms_wrap k_pg hms_pg
              have hdir := hdir_wrap k_pg hkn hms'
              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
              have hcR_eq : ofPGPairsR pL = sR := of_toPGPairsR sR
              change UnifiedJBLU specL specR false true _ _ _ _ [] [(.R01, 0)] sR (ofPGPairsR pL) k_pg
              rw [hcR_eq]
              have hhuL : HalfUpdate specL [] [(.R01, 0)] 0 2 false :=
                Or.inl ⟨[], [(.R01, 0)], [], rfl, rfl, rfl,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn hhuL
                (hu_refl_R sR) (by omega) (by omega) (by simp)
                (by intro h; simp [modeIsRight] at h) (by simp) (by simp)
          | cons f rest =>
              rcases f with ⟨tf, d⟩
              have hvr_rest : PriorGuarded.validR rest = true := by
                rw [hpR] at hvR_pg
                exact validR_tail' hvR_pg
              replace hcs : PriorGuarded.coreStepMacro ⟨.mAR, pL, (tf, d) :: rest⟩ = some c' := by
                simpa [toPGMode, pL, pR, hpR] using hcs
              cases tf with
              | R01 =>
                  -- LIVE INDUCTIVE CHECK `8m` WITNESS: directly invoke `local_step_mAR_R01` on `target_tm`!
                  simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                  have hsL_eq1 : sL = (.R01, d) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                  have hpush : encGuardedHalf specR (ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) pL)) =
                      ([0, 1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specR sR := by
                    rw [encGuardedHalf_R_eq, to_ofPGPairsR, PriorGuarded.enc_pushL, encGuardedHalf_R_eq]
                    rfl
                  have hloc : (evalStackCfg ⟨.mAR, sL, sR⟩) [target_tm]⊢^{2 * (d + 1)}
                      evalStackCfg ⟨.mAR, priorToNormL rest, ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) pL)⟩ := by
                    have hsub := local_step_mAR_R01 d (encGuardedHalf specL (priorToNormL rest)) (encGuardedHalf specR sR)
                    have h_encL : encGuardedHalf specL sL =
                        ([0, 1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specL (priorToNormL rest) := by
                      rw [hsL_eq1]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
                    simpa [evalStackCfg, h_encL, hpush] using hsub
                  have hhuL : HalfUpdate specL sL (priorToNormL rest) (2 * (d + 1)) 0 false := by
                    rw [hsL_eq1]
                    exact Or.inl ⟨[(.R01, d)], [], priorToNormL rest, rfl, rfl,
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩
                  have hhuR : HalfUpdate specR sR (ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) pL))
                      0 (2 * (d + 1)) false ∧
                      guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) pL)) =
                        guardedStackBitLen specR sR + 2 * (d + 1) := by
                    cases sR with
                    | nil =>
                        refine ⟨Or.inl ⟨[], [(.L01, d)], [], rfl, rfl, rfl,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩,
                          by simp [pL, toPGPairsR, PriorGuarded.pushL, ofPGPairsR, ofPGTokR,
                            guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]⟩
                    | cons sg sgs =>
                        rcases sg with ⟨tg, dg⟩
                        by_cases htg01 : tg = .L01
                        · subst htg01
                          have hsub : ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) (toPGPairsR ((.L01, dg) :: sgs))) =
                              (.L01, dg + d + 1) :: sgs := by
                            change (.L01, dg + d + 1) :: ofPGPairsR (toPGPairsR sgs) = _; rw [of_toPGPairsR]
                          refine ⟨?_, ?_⟩
                          · rw [hsub]
                            exact Or.inr ⟨[], [], .L01, dg, dg + d + 1, sgs, rfl, rfl, by decide,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, show dg - (dg + d + 1) = 0 by omega],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, show dg + d + 1 - dg = d + 1 by omega]; omega,
                              by simp [show ¬ (dg + d + 1 < dg ∧ 2 ≤ dg) by omega]⟩
                          · rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                        · have hneq : (toPGTokR tg == .L01) = false := by
                            cases tg <;> first | exact absurd rfl htg01 | rfl
                          have hsub : ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) (toPGPairsR ((tg, dg) :: sgs))) =
                              (.L01, d) :: (tg, dg) :: sgs := by
                            simp only [toPGPairsR, List.map_cons, PriorGuarded.pushL, hneq, Bool.false_eq_true, ↓reduceIte,
                              ofPGPairsR, of_toPGTokR]
                            change (.L01, d) :: (tg, dg) :: ofPGPairsR (toPGPairsR sgs) = _
                            rw [of_toPGPairsR]
                          refine ⟨?_, ?_⟩
                          · rw [hsub]
                            exact Or.inl ⟨[], [(.L01, d)], (tg, dg) :: sgs, rfl, rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
                          · rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  have hblR_eq : guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L01 (d + 1) pL)) =
                      guardedStackBitLen specR sR + 2 * (d + 1) := hhuR.2
                  refine ⟨hv', 2 * (d + 1), ?_, (fun h => by cases h), (fun _ h => by cases h), hloc⟩
                  exact jblu_of_parts (m := .mAR) (m' := .mAR) (by omega) hhuL hhuR.1
                    (by omega) (by omega) (by simp)
                    (by intro _; change (_ ∨ _) ∧ false = false
                        exact ⟨Or.inr (by dsimp only [ofCore, pL] at *; omega), rfl⟩)
                    (by simp) (by simp)
              | R001 =>
                  simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                  have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                  have hms' := hms_wrap k_pg hms_pg
                  have hdir := hdir_wrap k_pg hkn hms'
                  have hcR_eq : ofPGPairsR pL = sR := of_toPGPairsR sR
                  have h_eq_R : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 (match d with | 0 => rest | d' + 1 => (.R001, d') :: rest)))) =
                      guardedStackBitLen specL sL := by
                    have h1 := hbl_eq _ hvR_pg
                    rw [h_norm_rt] at h1
                    have h2 : stackRecordBitLen PriorGuarded.specL pR =
                        stackRecordBitLen PriorGuarded.specL ((.R001, d) :: rest) := by rw [hpR]
                    have hc_bl := hbl_eq _ (by exact hvr_c')
                    dsimp only at hc_bl
                    rw [h1, h2]
                    cases d with
                    | zero =>
                        rw [hbl_eq _ (PriorGuarded.validR_pushR01 1 (PriorGuarded.validR_pushR1_one hvr_rest)),
                          PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw, PriorGuarded.bl_pushR1_one]
                        simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                    | succ d' =>
                        have hvr_d' : PriorGuarded.validR ((.R001, d') :: rest) = true := by
                          rw [hpR] at hvR_pg
                          cases rest with
                          | nil => rfl
                          | cons q qs =>
                              rcases q with ⟨tq, dq⟩
                              simpa [PriorGuarded.validR] using hvR_pg
                        rw [hbl_eq _ (PriorGuarded.validR_pushR01 1 (PriorGuarded.validR_pushR1_one hvr_d')),
                          PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw, PriorGuarded.bl_pushR1_one]
                        simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                  have hhuL : ∃ rdL wrL pL', rdL ≤ 5 ∧ wrL ≤ 5 ∧
                      HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 (match d with | 0 => rest | d' + 1 => (.R001, d') :: rest)))) rdL wrL pL' := by
                    cases d with
                    | zero =>
                        have hpr1 := hu_pushR1_one_norm rest hvr_rest
                        rcases hpr1 with ⟨rd1, wr1, p1, hrd1, hwr1, hu1⟩
                        have hpush := pushR01_pushR1_one_eq rest
                        refine ⟨3 + rd1, 2 + wr1, p1, by omega, by omega, ?_⟩
                        rw [hpush, priorToNormL_cons_ne (by decide)]
                        have h1 : sL = (.R001, 0) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                        rw [h1]
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL] using
                          hu_prepend_L (u := [(.R001, 0)]) (v := [(.R01, 0)]) hu1
                    | succ d' =>
                        have h1 : sL = (.R001, d' + 1) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                        have h2 : priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 ((.R001, d') :: rest))) =
                            (.R01, 0) :: (.R1, 0) :: (.R001, d') :: priorToNormL rest := rfl
                        refine ⟨3, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                        rw [h1, h2]
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show d' + 1 - d' = 1 by omega, show d' - (d' + 1) = 0 by omega] using
                          hu_caseB_L [] [(.R01, 0), (.R1, 0)] (priorToNormL rest) .R001 (d' + 1) d'
                  rcases hhuL with ⟨rdL, wrL, pL', hrdL, hwrL, huL⟩
                  refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                  change UnifiedJBLU specL specR false true _ _ _ _ sL _ sR (ofPGPairsR pL) k_pg
                  rw [hcR_eq]
                  exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL (hu_refl_R sR)
                    (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                    (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                        dsimp only [ofCore]
                        cases d with
                        | zero => exact Nat.le_of_eq (by rw [h_eq_R])
                        | succ d' => exact Nat.le_of_eq (by rw [h_eq_R])) (by simp)
              | R0 =>
                  simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                  have hvR0 : PriorGuarded.validR ((.R0, d) :: rest) = true := by rw [← hpR]; exact hvR_pg
                  have hd2 : 2 ≤ d := by
                    cases rest with
                    | nil => simp [PriorGuarded.validR] at hvR0
                    | cons g gs =>
                        rcases g with ⟨tg, dg⟩
                        cases tg <;> simp [PriorGuarded.validR, Bool.and_eq_true] at hvR0 <;> exact hvR0.1
                  have hrest_ne : rest ≠ [] := by
                    intro he; subst he; simp [PriorGuarded.validR] at hvR0
                  have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                  have hms' := hms_wrap k_pg hms_pg
                  have hdir := hdir_wrap k_pg hkn hms'
                  have hcR_eq : ofPGPairsR pL = sR := of_toPGPairsR sR
                  have h_eq_R : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR (d - 1) rest))) =
                      guardedStackBitLen specL sL := by
                    have h1 := hbl_eq _ hvR0
                    have hsL' : priorToNormL ((.R0, d) :: rest) = sL := by rw [← hpR, h_norm_rt]
                    rw [hsL'] at h1
                    rw [hbl_eq _ hvr_c', PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw, h1]
                    rcases PriorGuarded.bl_push0kR (d - 1) rest with ⟨he, _⟩ | hbl
                    · exact absurd he hrest_ne
                    · rw [hbl]; simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                  have hhuL : ∃ rdL wrL pL', rdL ≤ 12 ∧ wrL ≤ 12 ∧
                      HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR (d - 1) rest))) rdL wrL pL' := by
                    have hsL' : sL = priorToNormL ((.R0, d) :: rest) := by rw [← h_norm_rt, hpR]
                    rw [hsL']
                    rcases d with _ | _ | _ | _ | k
                    · omega
                    · omega
                    · obtain ⟨rdL, wrL, pL', hrd, hwr, h⟩ := hu_R0_pushR01_push0kR 1 0 (Or.inl rfl) rest hvR0
                      exact ⟨rdL, wrL, pL', by omega, by omega, h⟩
                    · obtain ⟨rdL, wrL, pL', hrd, hwr, h⟩ := hu_R0_pushR01_push0kR 2 0 (Or.inr rfl) rest hvR0
                      exact ⟨rdL, wrL, pL', by omega, by omega, h⟩
                    · -- `d = k + 4` -> `push0kR (k + 3) rest = (.R0, k + 2) :: rest` (since `rest` starts with `R1` or `R101`!)
                      have hpk : PriorGuarded.push0kR (k + 3) rest = (.R0, k + 2) :: rest := by
                        cases rest with
                        | nil => exact absurd rfl hrest_ne
                        | cons g gs =>
                            rcases g with ⟨tg, dg⟩
                            cases tg with
                            | R0 => simp [PriorGuarded.validR] at hvR0
                            | R01 => simp [PriorGuarded.validR] at hvR0
                            | R001 => simp [PriorGuarded.validR] at hvR0
                            | R1 => simp [PriorGuarded.push0kR]
                            | R101 => simp [PriorGuarded.push0kR]
                      rw [show k + 4 - 1 = k + 3 by omega, hpk]
                      have hpush : priorToNormL (PriorGuarded.pushR01 1 ((.R0, k + 2) :: rest)) =
                          (.R01, 0) :: priorToNormL ((.R0, k + 2) :: rest) := rfl
                      rw [hpush]
                      obtain ⟨tl, hf | hf⟩ := priorToNormL_R0_family (k + 1) rest
                      · have h1 : priorToNormL ((.R0, k + 4) :: rest) = (.R0, k + 3) :: tl := by
                          simpa [show k + 1 + 1 + 2 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega] using hf 2
                        have h2 : priorToNormL ((.R0, k + 2) :: rest) = (.R0, k + 1) :: tl := by
                          simpa [show k + 1 + 1 + 0 = k + 2 by omega] using hf 0
                        rw [h1, h2]
                        refine ⟨2, 2, decide (k + 1 < k + 3 ∧ 2 ≤ k + 3), by omega, by omega, ?_⟩
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL,
                          show k + 3 - (k + 1) = 2 by omega, show k + 1 - (k + 3) = 0 by omega] using
                          hu_caseB_L [] [(.R01, 0)] tl .R0 (k + 3) (k + 1)
                      · have h1 : priorToNormL ((.R0, k + 4) :: rest) = (.R0, k + 4) :: tl := by
                          simpa [show k + 1 + 1 + 2 = k + 4 by omega] using hf 2
                        have h2 : priorToNormL ((.R0, k + 2) :: rest) = (.R0, k + 2) :: tl := by
                          simpa [show k + 1 + 1 + 0 = k + 2 by omega] using hf 0
                        rw [h1, h2]
                        refine ⟨2, 2, decide (k + 2 < k + 4 ∧ 2 ≤ k + 4), by omega, by omega, ?_⟩
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL,
                          show k + 4 - (k + 2) = 2 by omega, show k + 2 - (k + 4) = 0 by omega] using
                          hu_caseB_L [] [(.R01, 0)] tl .R0 (k + 4) (k + 2)
                  rcases hhuL with ⟨rdL, wrL, pL', hrdL, hwrL, huL⟩
                  refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                  change UnifiedJBLU specL specR false true _ _ _ _ sL _ sR (ofPGPairsR pL) k_pg
                  rw [hcR_eq]
                  exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL (hu_refl_R sR)
                    (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                    (by intro _; right; exact ⟨rfl, rfl, by dsimp only [ofCore]; omega⟩) (by simp)
              | R101 =>
                  cases d with
                  | succ d' =>
                      simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                      have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                      have hms' := hms_wrap k_pg hms_pg
                      have hdir := hdir_wrap k_pg hkn hms'
                      obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L2 sR hARL
                      have h1 : sL = (.R101, d' + 1) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                      cases d' with
                      | zero =>
                          have h_huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR001 1 rest)) 6 3 false := by
                            rw [h1]
                            have hpush := hu_pushRRaw_norm .R001 (by decide) 1 rest hvr_rest
                            change HalfUpdate specL ((.R101, 1) :: priorToNormL rest)
                              (priorToNormL (PriorGuarded.pushRRaw .R001 1 rest)) 6 3 false
                            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL] using
                              hu_prepend_L (u := [(.R101, 1)]) (v := []) hpush
                          have hblL' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 1 rest)) + 3 =
                              guardedStackBitLen specL sL := by
                            have h1r := hbl_eq _ hvr_rest
                            rw [hbl_eq _ (PriorGuarded.validR_pushR001 1 hvr_rest), PriorGuarded.pushR001,
                              PriorGuarded.bl_pushRRaw, h1]
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, PriorGuarded.specL,
                              List.length_cons, List.length_nil] at h1r ⊢
                            rw [h1r]; omega
                          refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                          exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn h_huL huR
                            (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                            (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                dsimp only [ofCore, pL] at *
                                omega)
                            (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                      | succ d'' =>
                          have h_huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR001 1 ((.R101, d'') :: rest)))
                              6 3 (decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2)) := by
                            rw [h1]
                            change HalfUpdate specL ((.R101, d'' + 2) :: priorToNormL rest)
                              ((.R001, 0) :: (.R101, d'') :: priorToNormL rest) 6 3
                              (decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2))
                            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                              show d'' + 2 - d'' = 2 by omega, show d'' - (d'' + 2) = 0 by omega] using
                              hu_caseB_L [] [(.R001, 0)] (priorToNormL rest) .R101 (d'' + 2) d''
                          have hblL' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 1 ((.R101, d'') :: rest))) + 3 =
                              guardedStackBitLen specL sL := by
                            rw [h1]
                            change guardedStackBitLen specL ((.R001, 0) :: (.R101, d'') :: priorToNormL rest) + 3 =
                              guardedStackBitLen specL ((.R101, d'' + 2) :: priorToNormL rest)
                            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                          refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                          exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn h_huL huR
                            (by omega) (by omega)
                            (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                            (by intro h; simp [modeIsRight] at h)
                            (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                dsimp only [ofCore, pL] at *
                                omega)
                            (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                  | zero =>
                      have hsL_101 : sL = (.R101, 0) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                      cases rest with
                      | nil =>
                          simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                          obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L1_push0L sR hARL
                          have hms' := hms_wrap k_pg hms_pg
                          have hkn : 1 ≤ k_pg := by
                            rcases k_pg with _ | _
                            · have hcard := congrArg (fun c : PriorGuarded.CoreState => c.R)
                                (PriorGuarded.coreEvalCfg_inj _ _ hv_pg hvc' (Option.some.inj hms_pg))
                              change pR = [(.R1, 0)] at hcard
                              rw [hpR] at hcard; cases hcard
                            · omega
                          have hdir := hdir_wrap k_pg hkn hms'
                          refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                          have huL : HalfUpdate specL sL [(.R1, 0)] 3 1 false := by
                            rw [hsL_101]; exact Or.inl ⟨[(.R101, 0)], [(.R1, 0)], [], rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                          exact jblu_of_parts (m := .mAR) (m' := .mAR) hkn huL huR
                            (by omega) (by omega) (by simp)
                            (by intro _; change (_ ∨ _) ∧ false = false
                                refine ⟨Or.inr ?_, rfl⟩
                                dsimp only [ofCore, pL] at *
                                omega)
                            (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                      | cons f₂ rest₂ =>
                          rcases f₂ with ⟨t₂, d₂⟩
                          have hvr_rest₂ : PriorGuarded.validR rest₂ = true := validR_tl hvr_rest
                          cases t₂ with
                          | R101 => simp [PriorGuarded.coreStepMacro] at hcs
                          | R01 =>
                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                              have hms_pg1 : multiStep PriorGuarded.target_tm
                                  (PriorGuarded.coreEvalCfg ⟨.mAR, pL, (.R101, 0) :: (.R01, d₂) :: rest₂⟩) (2 * (d₂ + 2)) =
                                  some (PriorGuarded.coreEvalCfg ⟨.mAR,
                                    PriorGuarded.pushL .L1 1 (PriorGuarded.pushL .L01 (d₂ + 1) (PriorGuarded.push0L pL)),
                                    PriorGuarded.pushR1 1 rest₂⟩) := by
                                rw [PriorGuarded.eval_mAR, PriorGuarded.eval_mAR, PriorGuarded.encR_R101, PriorGuarded.encR_R01,
                                  PriorGuarded.enc_pushL, PriorGuarded.enc_pushL, PriorGuarded.enc_push0L hL_not3,
                                  PriorGuarded.enc_pushR1_one]
                                have h1 := PriorGuarded.step_A_10 (encCounterHalf PriorGuarded.specR pL)
                                  ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> encCounterHalf PriorGuarded.specL rest₂))
                                have h2 := PriorGuarded.step_A_1_R01_run d₂
                                  ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf PriorGuarded.specR pL)
                                  (encCounterHalf PriorGuarded.specL rest₂)
                                have hpow : (([0, 1] : List (Fin 2)) ^ d₂) +>
                                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf PriorGuarded.specR pL) =
                                    (([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> ((0 : Fin 2) >> encCounterHalf PriorGuarded.specR pL) := by
                                  have h01 : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf PriorGuarded.specR pL =
                                      (([0, 1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encCounterHalf PriorGuarded.specR pL) := by
                                    simp [PriorGuarded.list_pow_one, ListBlank.append]
                                  rw [h01, ← PriorGuarded.append_assoc_lb, ← PriorGuarded.list_pow_add]
                                have hsum := PriorGuarded.ms_add h1 h2
                                rw [hpow] at hsum
                                simpa [PriorGuarded.specL_body_L1, PriorGuarded.specL_body_L01, PriorGuarded.specL_body_L001,
                                  PriorGuarded.specL_body_L0001, PriorGuarded.bodyLenL_L1, PriorGuarded.bodyLenL_L01,
                                  PriorGuarded.bodyLenL_L001, PriorGuarded.bodyLenL_L0001, PriorGuarded.list_pow_one, ListBlank.append,
                                  show 2 + 2 * (d₂ + 1) = 2 * (d₂ + 2) by omega] using hsum
                              have hms' := hms_wrap (2 * (d₂ + 2)) (by
                                change multiStep PriorGuarded.target_tm (PriorGuarded.coreEvalCfg ⟨.mAR, pL, pR⟩) (2 * (d₂ + 2)) = _
                                rw [hpR]; exact hms_pg1)
                              obtain ⟨hblR_pg, rdR_pg, wrR_pg, pR_pg, hrdR_pg, hwrR_pg, huR_pg⟩ :=
                                PriorGuarded.hu_L_L1_L01_push0L d₂ hARL
                              have hhuR_tr : HalfUpdate specR sR
                                  (ofPGPairsR (PriorGuarded.pushL .L1 1 (PriorGuarded.pushL .L01 (d₂ + 1) (PriorGuarded.push0L pL))))
                                  rdR_pg wrR_pg pR_pg :=
                                halfUpdate_R_of_prior (by rw [to_ofPGPairsR]; exact huR_pg)
                              have hne_r01 : ∀ c tl, rest₂ = (.R01, c) :: tl → False := by
                                intro c tl he; subst he; simp [PriorGuarded.validR] at hvr_rest
                              have hpr1 : PriorGuarded.pushR1 1 rest₂ = PriorGuarded.pushRRaw .R1 1 rest₂ := by
                                cases rest₂ with | nil => rfl | cons g _ =>
                                  rcases g with ⟨tg, dg⟩
                                  cases tg with
                                  | R01 => exact absurd rfl (hne_r01 dg _)
                                  | R0 => rfl | R1 => rfl | R001 => rfl | R101 => rfl
                              have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR1 1 rest₂))
                                  (3 + 2 * (d₂ + 1)) 1 false := by
                                rw [hpr1, hsL_101]
                                have hs_head : priorToNormL ((.R01, d₂) :: rest₂) = (.R01, d₂) :: priorToNormL rest₂ := rfl
                                rw [hs_head]
                                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL] using
                                  hu_prepend_L (u := [(.R101, 0), (.R01, d₂)]) (v := [])
                                    (hu_pushRRaw_norm .R1 (by decide) 1 rest₂ hvr_rest₂)
                              have hblR_gt : guardedStackBitLen specR sR <
                                  guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L1 1 (PriorGuarded.pushL .L01 (d₂ + 1) (PriorGuarded.push0L pL)))) := by
                                rw [guardedStackBitLen_R_eq, guardedStackBitLen_R_eq, to_ofPGPairsR, hblR_pg]; omega
                              have hdir := hdir_wrap (2 * (d₂ + 2)) (by omega) hms'
                              refine ⟨hv', 2 * (d₂ + 2), ?_, hdir.1, hdir.2, hms'⟩
                              exact jblu_of_parts (m := .mAR) (m' := .mAR) (by omega) huL hhuR_tr
                                (by omega) (by omega) (by simp)
                                (by intro _; change (_ ∨ _) ∧ false = false
                                    exact ⟨Or.inr (by dsimp only [ofCore, pL] at *; omega), rfl⟩)
                                (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                          | R001 =>
                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                              obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L1_push0L sR hARL
                              have hms' := hms_wrap k_pg hms_pg
                              have hkn : 1 ≤ k_pg := by
                                rcases k_pg with _ | _
                                · have hcard := congrArg (fun c : PriorGuarded.CoreState => c.R)
                                    (PriorGuarded.coreEvalCfg_inj _ _ hv_pg hvc' (Option.some.inj hms_pg))
                                  change pR = (.R1, 0) :: (.R001, d₂) :: rest₂ at hcard
                                  rw [hpR] at hcard; cases hcard
                                · omega
                              have hdir := hdir_wrap k_pg hkn hms'
                              have huL : HalfUpdate specL sL (priorToNormL ((.R1, 0) :: (.R001, d₂) :: rest₂)) 3 1 false := by
                                rw [hsL_101]
                                change HalfUpdate specL ((.R101, 0) :: priorToNormL ((.R001, d₂) :: rest₂))
                                  ((.R1, 0) :: priorToNormL ((.R001, d₂) :: rest₂)) 3 1 false
                                exact Or.inl ⟨[(.R101, 0)], [(.R1, 0)], priorToNormL ((.R001, d₂) :: rest₂), rfl, rfl,
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                              exact jblu_of_parts (m := .mAR) (m' := .mAR) hkn huL huR
                                (by omega) (by omega) (by simp)
                                (by intro _; change (_ ∨ _) ∧ false = false
                                    exact ⟨Or.inr (by dsimp only [ofCore, pL] at *; omega), rfl⟩)
                                (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                          | R0 =>
                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                              obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L1_push0L sR hARL
                              have hms' := hms_wrap k_pg hms_pg
                              have hkn : 1 ≤ k_pg := by
                                rcases k_pg with _ | _
                                · have hcard := congrArg (fun c : PriorGuarded.CoreState => c.R)
                                    (PriorGuarded.coreEvalCfg_inj _ _ hv_pg hvc' (Option.some.inj hms_pg))
                                  change pR = (.R1, 0) :: (.R0, d₂) :: rest₂ at hcard
                                  rw [hpR] at hcard; cases hcard
                                · omega
                              have hdir := hdir_wrap k_pg hkn hms'
                              have huL : HalfUpdate specL sL (priorToNormL ((.R1, 0) :: (.R0, d₂) :: rest₂)) 3 1 false := by
                                rw [hsL_101]
                                change HalfUpdate specL ((.R101, 0) :: priorToNormL ((.R0, d₂) :: rest₂))
                                  ((.R1, 0) :: priorToNormL ((.R0, d₂) :: rest₂)) 3 1 false
                                exact Or.inl ⟨[(.R101, 0)], [(.R1, 0)], priorToNormL ((.R0, d₂) :: rest₂), rfl, rfl,
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                              exact jblu_of_parts (m := .mAR) (m' := .mAR) hkn huL huR
                                (by omega) (by omega) (by simp)
                                (by intro _; change (_ ∨ _) ∧ false = false
                                    exact ⟨Or.inr (by dsimp only [ofCore, pL] at *; omega), rfl⟩)
                                (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                          | R1 =>
                              cases d₂ with
                              | succ _ => simp [PriorGuarded.coreStepMacro] at hcs
                              | zero =>
                                  have hsL_1 : sL = (.R101, 0) :: (.R1, 0) :: priorToNormL rest₂ := by
                                    rw [hsL_101]; rfl
                                  obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L2 sR hARL
                                  cases rest₂ with
                                  | nil =>
                                      simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                      have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                      have hms' := hms_wrap k_pg hms_pg
                                      have hdir := hdir_wrap k_pg hkn hms'
                                      refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                      have huL_nil : HalfUpdate specL sL [] 4 0 false := by
                                        rw [hsL_1]; exact Or.inl ⟨[(.R101, 0), (.R1, 0)], [], [], rfl, rfl,
                                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩
                                      exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL_nil
                                        huR (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                        (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                  | cons f₃ r₄ =>
                                      rcases f₃ with ⟨t₃, d₃⟩
                                      have hvr_r₄ : PriorGuarded.validR r₄ = true := validR_tl hvr_rest₂
                                      cases t₃ with
                                      | R101 | R1 => simp [PriorGuarded.coreStepMacro] at hcs
                                      | R01 =>
                                          cases d₃ with
                                          | zero =>
                                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                              have hms' := hms_wrap k_pg hms_pg
                                              have hdir := hdir_wrap k_pg hkn hms'
                                              have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR001 1 r₄)) 6 3 false := by
                                                rw [hsL_1]
                                                change HalfUpdate specL ((.R101, 0) :: (.R1, 0) :: (.R01, 0) :: priorToNormL r₄)
                                                  (priorToNormL (PriorGuarded.pushRRaw .R001 1 r₄)) 6 3 false
                                                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, ofPGTokL] using
                                                  hu_prepend_L (u := [(.R101, 0), (.R1, 0), (.R01, 0)]) (v := [])
                                                    (hu_pushRRaw_norm .R001 (by decide) 1 r₄ hvr_r₄)
                                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                                (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                                (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                          | succ d₃' =>
                                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                              have hms' := hms_wrap k_pg hms_pg
                                              have hdir := hdir_wrap k_pg hkn hms'
                                              have huL : HalfUpdate specL sL (priorToNormL ((.R001, 0) :: (.R01, d₃') :: r₄))
                                                  6 3 (decide (d₃' < d₃' + 1 ∧ 2 ≤ d₃' + 1)) := by
                                                rw [hsL_1]
                                                change HalfUpdate specL ((.R101, 0) :: (.R1, 0) :: (.R01, d₃' + 1) :: priorToNormL r₄)
                                                  ((.R001, 0) :: (.R01, d₃') :: priorToNormL r₄) 6 3 (decide (d₃' < d₃' + 1 ∧ 2 ≤ d₃' + 1))
                                                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                                  show d₃' + 1 - d₃' = 1 by omega, show d₃' - (d₃' + 1) = 0 by omega] using
                                                  hu_caseB_L [(.R101, 0), (.R1, 0)] [(.R001, 0)] (priorToNormL r₄) .R01 (d₃' + 1) d₃'
                                              have hblL : guardedStackBitLen specL (priorToNormL ((.R001, 0) :: (.R01, d₃') :: r₄)) + 3 =
                                                  guardedStackBitLen specL sL := by
                                                rw [hsL_1]
                                                change guardedStackBitLen specL ((.R001, 0) :: (.R01, d₃') :: priorToNormL r₄) + 3 =
                                                  guardedStackBitLen specL ((.R101, 0) :: (.R1, 0) :: (.R01, d₃' + 1) :: priorToNormL r₄)
                                                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                                (by omega) (by omega) (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                                (by intro h; simp [modeIsRight] at h)
                                                (by intro _; right; refine ⟨rfl, rfl, ?_⟩; dsimp only [ofCore, pL] at *; omega)
                                                (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                      | R001 =>
                                          cases d₃ with
                                          | zero =>
                                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                              have hms' := hms_wrap k_pg hms_pg
                                              have hdir := hdir_wrap k_pg hkn hms'
                                              have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.push0kR 3 (PriorGuarded.pushR1 1 r₄))) 7 4 false := by
                                                rw [hsL_1]
                                                change HalfUpdate specL ((.R101, 0) :: (.R1, 0) :: (.R001, 0) :: priorToNormL r₄) _ 7 4 false
                                                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                                  hu_prepend_L (u := [(.R101, 0), (.R1, 0), (.R001, 0)]) (v := [])
                                                    (hu_push0kR3_pushR1_norm r₄ hvr_r₄)
                                              have hblL : guardedStackBitLen specL (priorToNormL (PriorGuarded.push0kR 3 (PriorGuarded.pushR1 1 r₄))) + 3 =
                                                  guardedStackBitLen specL sL := by
                                                have h1s := hbl_eq _ hvR_pg
                                                rw [h_norm_rt] at h1s
                                                have h2s : stackRecordBitLen PriorGuarded.specL pR =
                                                    stackRecordBitLen PriorGuarded.specL ((.R101, 0) :: (.R1, 0) :: (.R001, 0) :: r₄) := by rw [hpR]
                                                have hcs_bl := hbl_eq _ hvr_c'
                                                dsimp only at hcs_bl
                                                rw [hcs_bl, h1s, h2s]
                                                rcases PriorGuarded.bl_push0kR 3 (PriorGuarded.pushR1 1 r₄) with ⟨he, _⟩ | hgt
                                                · exact absurd he (pushR1_one_ne_nil r₄)
                                                · rw [hgt, PriorGuarded.bl_pushR1_one]
                                                  simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                                (by omega) (by omega) (by simp)
                                                (by intro h; simp [modeIsRight] at h)
                                                (by intro _; right; refine ⟨rfl, rfl, ?_⟩; dsimp only [ofCore, pL] at *; omega)
                                                (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                          | succ d₃' =>
                                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                              have hms' := hms_wrap k_pg hms_pg
                                              have hdir := hdir_wrap k_pg hkn hms'
                                              have huL : HalfUpdate specL sL ((.R0, 2) :: (.R1, 0) :: (.R001, d₃') :: priorToNormL r₄)
                                                  7 4 (decide (d₃' < d₃' + 1 ∧ 2 ≤ d₃' + 1)) := by
                                                rw [hsL_1, priorToNormL_cons_ne (by decide)]
                                                simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                                  show d₃' + 1 - d₃' = 1 by omega, show d₃' - (d₃' + 1) = 0 by omega] using
                                                  hu_caseB_L [(.R101, 0), (.R1, 0)] [(.R0, 2), (.R1, 0)] (priorToNormL r₄) .R001 (d₃' + 1) d₃'
                                              have hblL : guardedStackBitLen specL (priorToNormL ((.R0, 2) :: (.R1, 0) :: (.R001, d₃') :: r₄)) + 3 =
                                                  guardedStackBitLen specL sL := by
                                                rw [hsL_1]
                                                change guardedStackBitLen specL ((.R0, 2) :: (.R1, 0) :: (.R001, d₃') :: priorToNormL r₄) + 3 =
                                                  guardedStackBitLen specL ((.R101, 0) :: (.R1, 0) :: (.R001, d₃' + 1) :: priorToNormL r₄)
                                                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                                (by omega) (by omega) (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                                (by intro h; simp [modeIsRight] at h)
                                                (by intro _; right; exact ⟨rfl, rfl, by dsimp only [ofCore, pL] at *; omega⟩)
                                                (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                      | R0 =>
                                          simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                          have hd3 : 1 ≤ d₃ := by
                                            cases r₄ with
                                            | nil => simp [PriorGuarded.validR] at hvr_rest₂
                                            | cons g gs =>
                                                rcases g with ⟨tg, dg⟩
                                                cases tg <;> simp [PriorGuarded.validR, Bool.and_eq_true] at hvr_rest₂ <;> omega
                                          rcases d₃ with _ | d₃'
                                          · omega
                                          have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                          have hms' := hms_wrap k_pg hms_pg
                                          have hdir := hdir_wrap k_pg hkn hms'
                                          obtain ⟨tl, hf | hf⟩ := priorToNormL_R0_family d₃' r₄
                                          · have h1 := by simpa using hf 0
                                            have h2 := by simpa [show d₃' + 1 + 1 = d₃' + 2 by omega] using hf 1
                                            have huL : HalfUpdate specL sL (priorToNormL ((.R0, d₃' + 2) :: r₄)) 4 1 false := by
                                              rw [hsL_1, h1, h2]
                                              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                                show d₃' - (d₃' + 1) = 0 by omega, show d₃' + 1 - d₃' = 1 by omega,
                                                show ¬ (d₃' + 1 < d₃' ∧ 2 ≤ d₃') by omega] using
                                                hu_caseB_L [(.R101, 0), (.R1, 0)] [] tl .R0 d₃' (d₃' + 1)
                                            refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                            exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                              (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                              (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                          · have h1 := by simpa using hf 0
                                            have h2 := by simpa [show d₃' + 1 + 1 = d₃' + 2 by omega] using hf 1
                                            have huL : HalfUpdate specL sL (priorToNormL ((.R0, d₃' + 2) :: r₄)) 4 1 false := by
                                              rw [hsL_1, h1, h2]
                                              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                                show d₃' + 1 - (d₃' + 2) = 0 by omega, show d₃' + 2 - (d₃' + 1) = 1 by omega,
                                                show ¬ (d₃' + 2 < d₃' + 1 ∧ 2 ≤ d₃' + 1) by omega] using
                                                hu_caseB_L [(.R101, 0), (.R1, 0)] [] tl .R0 (d₃' + 1) (d₃' + 2)
                                            refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                            exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                              (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                              (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
              | R1 =>
                  rcases d with _ | _ | d'
                  · -- `(.R1, 0) :: rest`
                    have hsL_1 : sL = (.R1, 0) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                    cases rest with
                      | nil =>
                          simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                          obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L1_push0L sR hARL
                          have hkn : 1 ≤ k_pg := by
                            rcases k_pg with _ | _
                            · have hcard := congrArg (fun c : PriorGuarded.CoreState => c.R)
                                (PriorGuarded.coreEvalCfg_inj _ _ hv_pg hvc' (Option.some.inj hms_pg))
                              change pR = [] at hcard
                              rw [hpR] at hcard; cases hcard
                            · omega
                          have hms' := hms_wrap k_pg hms_pg
                          have hdir := hdir_wrap k_pg hkn hms'
                          refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                          have huL_nil : HalfUpdate specL sL [] 1 0 false := by
                            rw [hsL_1]; exact Or.inl ⟨[(.R1, 0)], [], [], rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩
                          exact jblu_of_parts (m := .mAR) (m' := .mAR) hkn huL_nil
                            huR (by omega) (by omega) (by simp)
                            (by intro _; change (_ ∨ _) ∧ false = false
                                refine ⟨Or.inr ?_, rfl⟩
                                dsimp only [ofCore, pL] at *
                                omega)
                            (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                      | cons f₂ r₃ =>
                          rcases f₂ with ⟨t₂, d₂⟩
                          have hvr_r₃ : PriorGuarded.validR r₃ = true := validR_tl hvr_rest
                          cases t₂ with
                          | R1 | R01 => simp [PriorGuarded.coreStepMacro] at hcs
                          | R101 =>
                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                              obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_push0L sR hARL
                              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                              have hms' := hms_wrap k_pg hms_pg
                              have hdir := hdir_wrap k_pg hkn hms'
                              cases d₂ with
                              | zero =>
                                  have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR001 1 r₃)) 4 3 false := by
                                    rw [hsL_1]
                                    change HalfUpdate specL ((.R1, 0) :: (.R101, 0) :: priorToNormL r₃)
                                      (priorToNormL (PriorGuarded.pushRRaw .R001 1 r₃)) 4 3 false
                                    simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                      hu_prepend_L (u := [(.R1, 0), (.R101, 0)]) (v := []) (hu_pushRRaw_norm .R001 (by decide) 1 r₃ hvr_r₃)
                                  refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                  exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                    (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                    (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                              | succ d₂' =>
                                  have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR001 1 ((.R101, d₂') :: r₃)))
                                      4 3 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) := by
                                    rw [hsL_1]
                                    change HalfUpdate specL ((.R1, 0) :: (.R101, d₂' + 1) :: priorToNormL r₃)
                                      ((.R001, 0) :: (.R101, d₂') :: priorToNormL r₃) 4 3 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1))
                                    simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      show d₂' + 1 - d₂' = 1 by omega, show d₂' - (d₂' + 1) = 0 by omega] using
                                      hu_caseB_L [(.R1, 0)] [(.R001, 0)] (priorToNormL r₃) .R101 (d₂' + 1) d₂'
                                  have hblL : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR001 1 ((.R101, d₂') :: r₃))) + 1 =
                                      guardedStackBitLen specL sL := by
                                    rw [hsL_1]
                                    change guardedStackBitLen specL ((.R001, 0) :: (.R101, d₂') :: priorToNormL r₃) + 1 =
                                      guardedStackBitLen specL ((.R1, 0) :: (.R101, d₂' + 1) :: priorToNormL r₃)
                                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                  refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                  exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                    (by omega) (by omega) (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                    (by intro h; simp [modeIsRight] at h)
                                    (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                        dsimp only [ofCore, pL] at *
                                        omega)
                                    (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                          | R001 =>
                              cases d₂ with
                              | zero =>
                                  simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                  obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L1_push0L sR hARL
                                  have hkn : 1 ≤ k_pg := by
                                    rcases k_pg with _ | _
                                    · have hcard := congrArg (fun c : PriorGuarded.CoreState => c.R)
                                        (PriorGuarded.coreEvalCfg_inj _ _ hv_pg hvc' (Option.some.inj hms_pg))
                                      change pR = PriorGuarded.pushR01 1 r₃ at hcard
                                      have hbl := congrArg (stackRecordBitLen PriorGuarded.specL) hcard
                                      rw [hpR, PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw] at hbl
                                      simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len'] at hbl
                                      omega
                                    · omega
                                  have hms' := hms_wrap k_pg hms_pg
                                  have hdir := hdir_wrap k_pg hkn hms'
                                  have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 1 r₃)) 4 2 false := by
                                    rw [hsL_1]
                                    change HalfUpdate specL ((.R1, 0) :: (.R001, 0) :: priorToNormL r₃)
                                      (priorToNormL (PriorGuarded.pushRRaw .R01 1 r₃)) 4 2 false
                                    simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                      hu_prepend_L (u := [(.R1, 0), (.R001, 0)]) (v := []) (hu_pushRRaw_norm .R01 (by decide) 1 r₃ hvr_r₃)
                                  refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                  exact jblu_of_parts (m := .mAR) (m' := .mAR) hkn huL huR
                                    (by omega) (by omega) (by simp)
                                    (by intro _; change (_ ∨ _) ∧ false = false
                                        refine ⟨Or.inr ?_, rfl⟩
                                        dsimp only [ofCore, pL] at *
                                        omega)
                                    (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                              | succ d₂' =>
                                  simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                  have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                  have hms' := hms_wrap k_pg hms_pg
                                  have hdir := hdir_wrap k_pg hkn hms'
                                  have huR_tr : ∃ rdR wrR pR'', rdR ≤ 4 ∧ wrR ≤ 8 ∧
                                      HalfUpdate specR sR (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L pL)))) rdR wrR pR'' ∧
                                      guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L01 1 (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L pL)))) =
                                        guardedStackBitLen specR sR + 4 := by
                                    obtain ⟨hbl, rdR, wrR, pR'', hrd, hwr, hhu⟩ := PriorGuarded.hu_L_L01_L1_push0L hARL
                                    refine ⟨rdR, wrR, pR'', by omega, by omega,
                                      halfUpdate_R_of_prior (by simpa [to_ofPGPairsR] using hhu), ?_⟩
                                    rw [guardedStackBitLen_R_eq, to_ofPGPairsR, hbl, guardedStackBitLen_R_eq]
                                  rcases huR_tr with ⟨rdR, wrR, pR'', hrdR, hwrR, huR, hblR⟩
                                  cases d₂' with
                                  | zero =>
                                      obtain ⟨rd1, wr1, p1, hrd1, hwr1, hu1⟩ := hu_pushR1_one_norm r₃ hvr_r₃
                                      have hpush := pushR01_pushR1_one_eq r₃
                                      have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 r₃)))
                                          (7 + rd1) (2 + wr1) p1 := by
                                        rw [hpush, priorToNormL_cons_ne (by decide), hsL_1]
                                        change HalfUpdate specL ((.R1, 0) :: (.R001, 1) :: priorToNormL r₃)
                                          ((.R01, 0) :: priorToNormL (PriorGuarded.pushR1 1 r₃)) (7 + rd1) (2 + wr1) p1
                                        simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                          hu_prepend_L (u := [(.R1, 0), (.R001, 1)]) (v := [(.R01, 0)]) hu1
                                      have hblL : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 r₃))) + 4 =
                                          guardedStackBitLen specL sL := by
                                        have h1r := hbl_eq _ hvr_r₃
                                        rw [hbl_eq _ (PriorGuarded.validR_pushR01 1 (PriorGuarded.validR_pushR1_one hvr_r₃)),
                                          PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw, PriorGuarded.bl_pushR1_one, hsL_1]
                                        change stackRecordBitLen PriorGuarded.specL r₃ + 1 + 1 * (PriorGuarded.specL.body .R01).length + 4 =
                                          guardedStackBitLen specL ((.R1, 0) :: (.R001, 1) :: priorToNormL r₃)
                                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, PriorGuarded.specL,
                                          List.length_cons, List.length_nil] at h1r ⊢
                                        rw [h1r]; omega
                                      refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                      exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                        (by omega) (by omega) (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                        (by intro h; simp [modeIsRight] at h)
                                        (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                            dsimp only [ofCore, pL] at *
                                            omega)
                                        (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                                  | succ d'' =>
                                      have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 ((.R001, d'') :: r₃))))
                                          7 3 (decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2)) := by
                                        rw [hsL_1]
                                        change HalfUpdate specL ((.R1, 0) :: (.R001, d'' + 2) :: priorToNormL r₃)
                                          ((.R01, 0) :: (.R1, 0) :: (.R001, d'') :: priorToNormL r₃)
                                          7 3 (decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2))
                                        simpa [ofPGTokL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                          show d'' + 2 - d'' = 2 by omega, show d'' - (d'' + 2) = 0 by omega] using
                                          hu_caseB_L [(.R1, 0)] [(.R01, 0), (.R1, 0)] (priorToNormL r₃) .R001 (d'' + 2) d''
                                      have hblL : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.pushR1 1 ((.R001, d'') :: r₃)))) + 4 =
                                          guardedStackBitLen specL sL := by
                                        rw [hsL_1]
                                        change guardedStackBitLen specL ((.R01, 0) :: (.R1, 0) :: (.R001, d'') :: priorToNormL r₃) + 4 =
                                          guardedStackBitLen specL ((.R1, 0) :: (.R001, d'' + 2) :: priorToNormL r₃)
                                        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                      refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                      exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                        (by omega) (by omega) (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                        (by intro h; simp [modeIsRight] at h)
                                        (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                            dsimp only [ofCore, pL] at *
                                            omega)
                                        (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                          | R0 =>
                              simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                              obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_L1_push0L sR hARL
                              have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                              have hms' := hms_wrap k_pg hms_pg
                              have hdir := hdir_wrap k_pg hkn hms'
                              have hd2 : 2 ≤ d₂ := by
                                cases r₃ with
                                | nil => simp [PriorGuarded.validR] at hvr_rest
                                | cons g gs =>
                                    rcases g with ⟨tg, dg⟩
                                    cases tg <;> simp [PriorGuarded.validR, Bool.and_eq_true] at hvr_rest <;> exact hvr_rest.1
                              have hr₃_ne : r₃ ≠ [] := by intro he; subst he; simp [PriorGuarded.validR] at hvr_rest
                              have hblL : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (match d₂ - 2 with | 0 => r₃ | rem => PriorGuarded.push0kR rem r₃))) + 2 =
                                  guardedStackBitLen specL sL := by
                                have h1 := hbl_eq _ hvR_pg
                                rw [h_norm_rt] at h1
                                have h2 : stackRecordBitLen PriorGuarded.specL pR =
                                    stackRecordBitLen PriorGuarded.specL ((.R1, 0) :: (.R0, d₂) :: r₃) := by rw [hpR]
                                rw [h1, h2]
                                cases d₂ with
                                | zero => omega
                                | succ d' =>
                                  cases d' with
                                  | zero => omega
                                  | succ d'' =>
                                    cases d'' with
                                    | zero =>
                                        have hvr_p := PriorGuarded.validR_pushR01 1 hvr_r₃
                                        change guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 r₃)) + 2 = _
                                        rw [hbl_eq _ hvr_p, PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw]
                                        simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                                    | succ m =>
                                        have hvr_p : PriorGuarded.validR (PriorGuarded.pushR01 1 (PriorGuarded.push0kR (m + 1) r₃)) = true :=
                                          PriorGuarded.validR_pushR01 1 (PriorGuarded.validR_push0kR (m + 1) hvr_r₃)
                                        change guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR (m + 1) r₃))) + 2 = _
                                        rw [hbl_eq _ hvr_p, PriorGuarded.pushR01, PriorGuarded.bl_pushRRaw]
                                        rcases PriorGuarded.bl_push0kR (m + 1) r₃ with ⟨he, _⟩ | hgt
                                        · exact absurd he hr₃_ne
                                        · rw [hgt]; simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                              have hhuL : ∃ rdL wrL pL', rdL ≤ 12 ∧ wrL ≤ 11 ∧
                                  HalfUpdate specL sL (priorToNormL (PriorGuarded.pushR01 1 (match d₂ - 2 with | 0 => r₃ | rem => PriorGuarded.push0kR rem r₃))) rdL wrL pL' := by
                                rw [hsL_1]
                                rcases d₂ with _ | _ | _ | _ | _ | k
                                · omega
                                · omega
                                · obtain ⟨rd1, wr1, p1, hrd1, hwr1, hu1⟩ := hu_R0_2_pushR01 r₃ hvr_rest
                                  refine ⟨1 + rd1, wr1, p1, by omega, by omega, ?_⟩
                                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                    hu_prepend_L (u := [(.R1, 0)]) (v := []) hu1
                                · obtain ⟨rd1, wr1, p1, hrd1, hwr1, hu1⟩ := hu_R0_pushR01_push0kR 1 1 (Or.inl rfl) r₃ hvr_rest
                                  refine ⟨1 + rd1, wr1, p1, by omega, by omega, ?_⟩
                                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                    hu_prepend_L (u := [(.R1, 0)]) (v := []) hu1
                                · obtain ⟨rd1, wr1, p1, hrd1, hwr1, hu1⟩ := hu_R0_pushR01_push0kR 2 1 (Or.inr rfl) r₃ hvr_rest
                                  refine ⟨1 + rd1, wr1, p1, by omega, by omega, ?_⟩
                                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                    hu_prepend_L (u := [(.R1, 0)]) (v := []) hu1
                                · have hpk : PriorGuarded.push0kR (k + 3) r₃ = (.R0, k + 2) :: r₃ := by
                                    cases r₃ with
                                    | nil => exact absurd rfl hr₃_ne
                                    | cons g gs =>
                                        rcases g with ⟨tg, dg⟩
                                        cases tg with
                                        | R0 => simp [PriorGuarded.validR] at hvr_rest
                                        | R01 => simp [PriorGuarded.validR] at hvr_rest
                                        | R001 => simp [PriorGuarded.validR] at hvr_rest
                                        | R1 => simp [PriorGuarded.push0kR]
                                        | R101 => simp [PriorGuarded.push0kR]
                                  have hrem : (match k + 5 - 2 with | 0 => r₃ | rem => PriorGuarded.push0kR rem r₃) =
                                      (.R0, k + 2) :: r₃ := by
                                    rw [show k + 5 - 2 = k + 3 by omega]; exact hpk
                                  rw [hrem]
                                  change ∃ rdL wrL pL', rdL ≤ 12 ∧ wrL ≤ 11 ∧
                                    HalfUpdate specL ((.R1, 0) :: priorToNormL ((.R0, k + 5) :: r₃))
                                      ((.R01, 0) :: priorToNormL ((.R0, k + 2) :: r₃)) rdL wrL pL'
                                  obtain ⟨tl, hf | hf⟩ := priorToNormL_R0_family (k + 1) r₃
                                  · have h1 : priorToNormL ((.R0, k + 5) :: r₃) = (.R0, k + 4) :: tl := by
                                      simpa [show k + 1 + 1 + 3 = k + 5 by omega, show k + 1 + 3 = k + 4 by omega] using hf 3
                                    have h2 : priorToNormL ((.R0, k + 2) :: r₃) = (.R0, k + 1) :: tl := by
                                      simpa [show k + 1 + 1 + 0 = k + 2 by omega] using hf 0
                                    rw [h1, h2]
                                    refine ⟨4, 2, decide (k + 1 < k + 4 ∧ 2 ≤ k + 4), by omega, by omega, ?_⟩
                                    simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      show k + 4 - (k + 1) = 3 by omega, show k + 1 - (k + 4) = 0 by omega] using
                                      hu_caseB_L [(.R1, 0)] [(.R01, 0)] tl .R0 (k + 4) (k + 1)
                                  · have h1 : priorToNormL ((.R0, k + 5) :: r₃) = (.R0, k + 5) :: tl := by
                                      simpa [show k + 1 + 1 + 3 = k + 5 by omega] using hf 3
                                    have h2 : priorToNormL ((.R0, k + 2) :: r₃) = (.R0, k + 2) :: tl := by
                                      simpa [show k + 1 + 1 + 0 = k + 2 by omega] using hf 0
                                    rw [h1, h2]
                                    refine ⟨4, 2, decide (k + 2 < k + 5 ∧ 2 ≤ k + 5), by omega, by omega, ?_⟩
                                    simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      show k + 5 - (k + 2) = 3 by omega, show k + 2 - (k + 5) = 0 by omega] using
                                      hu_caseB_L [(.R1, 0)] [(.R01, 0)] tl .R0 (k + 5) (k + 2)
                              rcases hhuL with ⟨rdL, wrL, pL', hrdL, hwrL, huL⟩
                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                (by omega) (by omega)
                                (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                (by intro h; simp [modeIsRight] at h)
                                (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                    dsimp only [ofCore, pL] at *
                                    cases hrm : d₂ - 2 with
                                    | zero =>
                                        have hL' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 r₃)) + 2 =
                                            guardedStackBitLen specL sL := by simpa [hrm] using hblL
                                        change guardedStackBitLen specL sL + guardedStackBitLen specR sR ≤
                                          guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 r₃)) +
                                            guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L (toPGPairsR sR))))
                                        omega
                                    | succ m =>
                                        have hL' : guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR (m + 1) r₃))) + 2 =
                                            guardedStackBitLen specL sL := by simpa [hrm] using hblL
                                        change guardedStackBitLen specL sL + guardedStackBitLen specR sR ≤
                                          guardedStackBitLen specL (priorToNormL (PriorGuarded.pushR01 1 (PriorGuarded.push0kR (m + 1) r₃))) +
                                            guardedStackBitLen specR (ofPGPairsR (PriorGuarded.pushL .L1 1 (PriorGuarded.push0L (toPGPairsR sR))))
                                        omega)
                                (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                  · -- `(.R1, 1) :: rest`
                    have hsL_1 : sL = (.R1, 1) :: priorToNormL rest := by rw [← h_norm_rt, hpR]; rfl
                    obtain ⟨rdR, wrR, pR', hrdR, hwrR, huR, hblR⟩ := h_rdwr_push0L sR hARL
                    cases rest with
                    | nil =>
                        simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                        have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                        have hms' := hms_wrap k_pg hms_pg
                        have hdir := hdir_wrap k_pg hkn hms'
                        refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                        have huL_nil : HalfUpdate specL sL [] 2 0 false := by
                          rw [hsL_1]; exact Or.inl ⟨[(.R1, 1)], [], [], rfl, rfl,
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩
                        exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL_nil
                          huR (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                          (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                    | cons f₂ r₃ =>
                        rcases f₂ with ⟨t₂, d₂⟩
                        have hvr_r₃ : PriorGuarded.validR r₃ = true := validR_tl hvr_rest
                        cases t₂ with
                        | R1 | R01 | R101 => simp [PriorGuarded.coreStepMacro] at hcs
                        | R001 =>
                            cases d₂ with
                            | zero =>
                                simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                have hms' := hms_wrap k_pg hms_pg
                                have hdir := hdir_wrap k_pg hkn hms'
                                have huL : HalfUpdate specL sL (priorToNormL (PriorGuarded.push0kR 3 (PriorGuarded.pushR1 1 r₃))) 5 4 false := by
                                  rw [hsL_1]
                                  change HalfUpdate specL ((.R1, 1) :: (.R001, 0) :: priorToNormL r₃) _ 5 4 false
                                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using
                                    hu_prepend_L (u := [(.R1, 1), (.R001, 0)]) (v := [])
                                      (hu_push0kR3_pushR1_norm r₃ hvr_r₃)
                                have hblL : guardedStackBitLen specL (priorToNormL (PriorGuarded.push0kR 3 (PriorGuarded.pushR1 1 r₃))) + 1 =
                                    guardedStackBitLen specL sL := by
                                  have h1s := hbl_eq _ hvR_pg
                                  rw [h_norm_rt] at h1s
                                  have h2s : stackRecordBitLen PriorGuarded.specL pR =
                                      stackRecordBitLen PriorGuarded.specL ((.R1, 1) :: (.R001, 0) :: r₃) := by rw [hpR]
                                  have hcs_bl := hbl_eq _ hvr_c'
                                  dsimp only at hcs_bl
                                  rw [hcs_bl, h1s, h2s]
                                  rcases PriorGuarded.bl_push0kR 3 (PriorGuarded.pushR1 1 r₃) with ⟨he, _⟩ | hgt
                                  · exact absurd he (pushR1_one_ne_nil r₃)
                                  · rw [hgt, PriorGuarded.bl_pushR1_one]
                                    simp [stackRecordBitLen, recordBitLen, evalCounterRecord, PriorGuarded.specL, list_pow_len']; omega
                                refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                  (by omega) (by omega) (by simp)
                                  (by intro h; simp [modeIsRight] at h)
                                  (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                      dsimp only [ofCore, pL] at *
                                      omega)
                                  (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                            | succ d₂' =>
                                simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                                have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                                have hms' := hms_wrap k_pg hms_pg
                                have hdir := hdir_wrap k_pg hkn hms'
                                have huL : HalfUpdate specL sL (priorToNormL ((.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: r₃))
                                    5 4 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) := by
                                  rw [hsL_1]
                                  change HalfUpdate specL ((.R1, 1) :: (.R001, d₂' + 1) :: priorToNormL r₃)
                                    ((.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: priorToNormL r₃)
                                    5 4 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1))
                                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                    show d₂' + 1 - d₂' = 1 by omega, show d₂' - (d₂' + 1) = 0 by omega] using
                                    hu_caseB_L [(.R1, 1)] [(.R0, 2), (.R1, 0)] (priorToNormL r₃) .R001 (d₂' + 1) d₂'
                                have hblL : guardedStackBitLen specL (priorToNormL ((.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: r₃)) + 1 =
                                    guardedStackBitLen specL sL := by
                                  rw [hsL_1]
                                  change guardedStackBitLen specL ((.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: priorToNormL r₃) + 1 =
                                    guardedStackBitLen specL ((.R1, 1) :: (.R001, d₂' + 1) :: priorToNormL r₃)
                                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                                exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                  (by omega) (by omega) (by intro ⟨_, _, h2⟩; exact h2 (by dsimp only [ofCore, pL] at *; omega))
                                  (by intro h; simp [modeIsRight] at h)
                                  (by intro _; right; refine ⟨rfl, rfl, ?_⟩
                                      dsimp only [ofCore, pL] at *
                                      omega)
                                  (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                        | R0 =>
                            simp only [PriorGuarded.coreStepMacro, Option.some.injEq] at hcs; subst hcs
                            have hd2 : 1 ≤ d₂ := by
                              cases r₃ with
                              | nil => simp [PriorGuarded.validR] at hvr_rest
                              | cons g gs =>
                                  rcases g with ⟨tg, dg⟩
                                  cases tg <;> simp [PriorGuarded.validR, Bool.and_eq_true] at hvr_rest <;> omega
                            rcases d₂ with _ | d₂'
                            · omega
                            have hkn : 1 ≤ k_pg := hms_k_pos (by simp)
                            have hms' := hms_wrap k_pg hms_pg
                            have hdir := hdir_wrap k_pg hkn hms'
                            obtain ⟨tl, hf | hf⟩ := priorToNormL_R0_family d₂' r₃
                            · have h1 : priorToNormL ((.R0, d₂' + 1) :: r₃) = (.R0, d₂') :: tl := by
                                simpa using hf 0
                              have h2 : priorToNormL ((.R0, d₂' + 2) :: r₃) = (.R0, d₂' + 1) :: tl := by
                                simpa [show d₂' + 1 + 1 = d₂' + 2 by omega] using hf 1
                              have huL : HalfUpdate specL sL (priorToNormL ((.R0, d₂' + 2) :: r₃)) 2 1 false := by
                                rw [hsL_1, h1, h2]
                                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                  show d₂' - (d₂' + 1) = 0 by omega, show d₂' + 1 - d₂' = 1 by omega] using
                                  hu_caseB_L [(.R1, 1)] [] tl .R0 d₂' (d₂' + 1)
                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                            · have h1 : priorToNormL ((.R0, d₂' + 1) :: r₃) = (.R0, d₂' + 1) :: tl := by
                                simpa using hf 0
                              have h2 : priorToNormL ((.R0, d₂' + 2) :: r₃) = (.R0, d₂' + 2) :: tl := by
                                simpa [show d₂' + 1 + 1 = d₂' + 2 by omega] using hf 1
                              have huL : HalfUpdate specL sL (priorToNormL ((.R0, d₂' + 2) :: r₃)) 2 1 false := by
                                rw [hsL_1, h1, h2]
                                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                  show d₂' + 1 - (d₂' + 2) = 0 by omega, show d₂' + 2 - (d₂' + 1) = 1 by omega] using
                                  hu_caseB_L [(.R1, 1)] [] tl .R0 (d₂' + 1) (d₂' + 2)
                              refine ⟨hv', k_pg, ?_, hdir.1, hdir.2, hms'⟩
                              exact jblu_of_parts (m := .mAR) (m' := .mCL) hkn huL huR
                                (by omega) (by omega) (by simp) (by intro h; simp [modeIsRight] at h)
                                (by simp) (by intro _; left; dsimp only [ofCore, pL] at *; omega)
                  · simp [PriorGuarded.coreStepMacro] at hcs

-- ============================================================================
-- Section 8: Exit-Gate Halting, Anti-Vacuity, Orbit Witnesses & Final Theorem
-- ============================================================================

private theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hv_pg : PriorGuarded.coreValidState (toCore s) = true := evalOneSidedValid_imp_prior s hv
  have hh_pg : PriorGuarded.coreStepMacro (toCore s) = none := by
    unfold stepStack at hh
    cases h : PriorGuarded.coreStepMacro (toCore s) <;> simp [h] at hh ⊢
  obtain ⟨k_h, cfg_h, hk, hms, hnone⟩ := PriorGuarded.core_halt_sound (toCore s) hv_pg hh_pg
  exact ⟨k_h, cfg_h, hk,
    by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms,
    by simpa [target_tm_eq_grd] using hnone⟩

private def altR : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 =>
      match altR n with
      | (.L01, d) :: rs => (.L001, 0) :: (.L01, d) :: rs
      | rs => (.L01, 0) :: rs

private theorem altR_ok : ∀ n : ℕ,
    PriorGuarded.validLDfa false (toPGPairsR (altR n)) = true ∧ (altR n).length = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
      obtain ⟨hv, hl⟩ := altR_ok n
      simp only [altR]
      cases h : altR n with
      | nil => rw [h] at hl; exact ⟨rfl, by simp [← hl]⟩
      | cons f rs =>
          rw [h] at hv hl
          rcases f with ⟨t, d⟩
          cases t with
          | L01 => exact ⟨by simpa [toPGPairsR, toPGTokR, PriorGuarded.validLDfa] using hv, by simp [← hl]⟩
          | L1 => exact ⟨by simpa [toPGPairsR, toPGTokR, PriorGuarded.validLDfa] using hv, by simp [← hl]⟩
          | L001 => exact ⟨by simpa [toPGPairsR, toPGTokR, PriorGuarded.validLDfa] using hv, by simp [← hl]⟩
          | L0001 => exact ⟨by simpa [toPGPairsR, toPGTokR, PriorGuarded.validLDfa] using hv, by simp [← hl]⟩

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [], altR D⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧
      D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  obtain ⟨hv, hl⟩ := altR_ok D
  refine ⟨?_, by simp [s_depth, hl]⟩
  rw [evalOneSidedValid_iff_parts_local]
  exact ⟨rfl, Or.inl hv⟩

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.R01, D)], [(.L01, 0)]⟩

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
  have hv0 : evalOneSidedValid guardSpec (s_sweep D) = true := by
    rw [evalOneSidedValid_iff_parts_local]; exact ⟨rfl, rfl⟩
  have hst : stepStack (s_sweep D) = some ⟨.mAR, [], [(.L01, D + 1)]⟩ := by
    change some ({ mode := StackMode.mAR, L := [], R := [(.L01, 0 + D + 1)] } :
      GuardedStackState StackMode TokL TokR) =
      some ({ mode := StackMode.mAR, L := [], R := [(.L01, D + 1)] } :
        GuardedStackState StackMode TokL TokR)
    rw [Nat.zero_add]
  refine ⟨hv0, ⟨.mAR, [], [(.L01, D + 1)]⟩, 2 * (D + 1), hst, by omega, ?_,
    (fun h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
  · have hj : UnifiedJBLU specL specR false false 0 0 0 0 [(.R01, D)] []
        [(.L01, 0)] [(.L01, D + 1)] (2 * (D + 1)) :=
      ⟨by omega, 2 * (D + 1), 0, 0, 2 * (D + 1), false, false,
        Or.inl ⟨[(.R01, D)], [], [], rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩,
        Or.inr ⟨[], [], .L01, 0, D + 1, [], rfl, rfl, by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, by simp⟩,
        by omega, by omega, by simp,
        fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]), rfl⟩,
        by simp, by simp⟩
    simpa [s_sweep, modeIsRight, modePfxL, modePfxR, specL, specR,
      gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons] using hj
  · have hr := local_step_mAR_R01 D default (([0, 1] : List (Fin 2)) +> default)
    have hcomb : ([0, 1] : List (Fin 2)) ^ (D + 1) +> (([0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) =
        ([0, 1] : List (Fin 2)) ^ (D + 2) +> default := by
      have hpow : ([0, 1] : List (Fin 2)) ^ (D + 1) ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ (D + 2) := by
        rw [show ([0, 1] : List (Fin 2)) ^ (D + 1) ++ [0, 1] =
          ([0, 1] : List (Fin 2)) ^ (D + 1) ++ ([0, 1] : List (Fin 2)) ^ 1 from rfl, ← list_pow_add']
      rw [← append_assoc_lb, hpow]
    change multiStep target_tm (([0, 1] ^ (1 * D + 1) +> default) <{{3}} ([0, 1] ^ (1 * 0 + 1) +> default))
        (2 * (D + 1)) =
      some (default <{{3}} ([0, 1] ^ (1 * (D + 1) + 1) +> default))
    simp only [Nat.one_mul, Nat.mul_zero, Nat.zero_add]
    rw [show ([0, 1] : List (Fin 2)) ^ 1 = [0, 1] from rfl]
    rwa [← hcomb]
  · exact Or.inl ⟨[(.R01, D)], [], [], rfl, rfl,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩

theorem init_reaches_one_sided_word_stack_system : (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  have h := PriorGuarded.init_reaches_guarded_list_counter_system
  have hs₀ : PriorGuarded.evalListCounterCfg PriorGuarded.sys.start = evalStackCfg s₀ := by
    rw [evalStackCfg_eq_prior]; rfl
  rwa [← target_tm_eq_grd, hs₀] at h

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists stepStack s₀ 12
    (fun s => decide (12 ≤ guardedTotalBitLen specL specR s ∧
      guardedTotalBitLen specL specR s ≤ 14 ∧ 2 ≤ s.L.length + s.R.length)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ 39
    (fun s => decide (26 ≤ guardedTotalBitLen specL specR s)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩
  rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨12, 39, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, by omega, hp1.2.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide =>
           2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧
             guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide =>
           2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧
             guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have h1 := checkOrbitAt_exists stepStack s₀ 16
    (fun s => decide (2 ≤ s.R.length ∧ 12 ≤ guardedStackBitLen specR s.R ∧
      guardedStackBitLen specR s.R ≤ 12)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ 50
    (fun s => decide (24 ≤ guardedStackBitLen specR s.R)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩
  rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨16, 50, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, hp1.2.1, by omega⟩

private def checkWordSweepL (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.L, stepStack s with
  | (.R01, d) :: rest, some s' => decide (3 ≤ d ∧ s'.L == rest)
  | _, _ => false

private def checkWordSweepR (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.R, stepStack s with
  | (.L01, d) :: rest, some s' => decide (3 ≤ d ∧ s'.R == rest)
  | _, _ => false

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.R01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ 25 checkWordSweepL (by decide)
  cases hL : s.L with
  | nil => simp [checkWordSweepL, hL] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | R1 | R001 | R101 => simp [checkWordSweepL, hL] at hchk
      | R01 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepL, hL, hst] at hchk
          | some s' =>
              simp only [checkWordSweepL, hL, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨25, s, s', by decide, hs, hst, d, rest, hL, hchk.1, (.R01, d), by rw [hL, hchk.2]⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ 9 checkWordSweepR (by decide)
  cases hR : s.R with
  | nil => simp [checkWordSweepR, hR] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 | L001 | L0001 => simp [checkWordSweepR, hR] at hchk
      | L01 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepR, hR, hst] at hchk
          | some s' =>
              simp only [checkWordSweepR, hR, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨9, s, s', by decide, hs, hst, d, rest, hR, hchk.1, (.L01, d), by rw [hR, hchk.2]⟩

private theorem modes_visited_witness :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAR =>
      obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 0 (fun s => decide (s.mode = .mAR)) (by decide)
      exact ⟨0, s, by decide, hs, of_decide_eq_true h⟩
  | mCL =>
      obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 2 (fun s => decide (s.mode = .mCL)) (by decide)
      exact ⟨2, s, by decide, hs, of_decide_eq_true h⟩

private theorem audit_modes :
    ∃ modes : List StackMode, modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧
      ∀ m : StackMode, m ∈ modes :=
  ⟨[.mCL, .mAR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length → ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length → ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) :=
  ⟨[.R0, .R1, .R01, .R001, .R101], [.L1, .L01, .L001, .L0001],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide,
    fun t => by cases t <;> decide⟩

private theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mCL => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mAR => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_eval_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hv₁ : evalOneSidedValid guardSpec s₁ = true)
    (hv₂ : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  have hc := PriorGuarded.coreEvalCfg_inj (toCore s₁) (toCore s₂)
    (evalOneSidedValid_imp_prior s₁ hv₁) (evalOneSidedValid_imp_prior s₂ hv₂)
    (by simpa [evalStackCfg_eq_prior] using heq)
  have hvL₁ : validNormL s₁.L = true := ((evalOneSidedValid_iff_parts_local s₁).mp hv₁).1
  have hvL₂ : validNormL s₂.L = true := ((evalOneSidedValid_iff_parts_local s₂).mp hv₂).1
  have h1 : ofCore (toCore s₁) = s₁ := by
    rcases s₁ with ⟨m, L, R⟩
    simp only [ofCore, toCore, of_toPGMode, of_toPGPairsR]
    exact congrArg (fun x => GuardedStackState.mk m x R) (normToPriorL_props L hvL₁).2.1
  have h2 : ofCore (toCore s₂) = s₂ := by
    rcases s₂ with ⟨m, L, R⟩
    simp only [ofCore, toCore, of_toPGMode, of_toPGPairsR]
    exact congrArg (fun x => GuardedStackState.mk m x R) (normToPriorL_props L hvL₂).2.1
  have hof := congrArg ofCore hc
  rwa [h1, h2] at hof

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> simp [evalStackCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 3, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .R01, .L01,
    by decide, by decide, by decide,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specL] at h ⊢,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specR] at h ⊢,
    audit_modes, audit_toks, audit_valid_modes, audit_eval_inj, fun _ => Iff.rfl,
    fun s hv =>
      have hvn := ((evalOneSidedValid_iff_parts_local s).mp hv).1
      have hp := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv
      have hl := valid_framesL s.L hvn
      have hr := valid_framesR s.R hp.2.2.2.1
      ⟨hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2.1, hr.2.2.1, hl.2.2.2.1, hr.2.2.2.1,
        hl.2.2.2.2.1, hr.2.2.2.2.1, hl.2.2.2.2.2, hr.2.2.2.2.2⟩,
    audit_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hv => coalesced_L s.L ((evalOneSidedValid_iff_parts_local s).mp hv).1⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s _ => coalesced_R s.R⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L_witness, orbit_word_sweep_R_witness, modes_visited_witness⟩⟩

end BusyBeaver.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH
