/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.PriorGuarded

/-!
# Busy Beaver Machine `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

-- Section 1: Explicit Data-Driven `OneSidedWordStack` System
inductive StackMode
  | mCR
  | mAL
  | mDR
  deriving DecidableEq, Repr

inductive TokL
  | L101
  | L1
  | L001
  | L01
  deriving DecidableEq, Repr

inductive TokR
  | R100
  | Z
  | O
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L101 => [1, 0, 1]
    | .L1   => [1]
    | .L001 => [0, 0, 1]
    | .L01  => [0, 1]
  stride
    | .L101 => 1
    | .L1   => 1
    | .L001 => 1
    | .L01  => 0
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R100 => [1, 0, 0]
    | .Z    => [0]
    | .O    => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mCR => true
  | .mAL => false
  | .mDR => true

def modePfxL : StackMode → List (Fin 2)
  | .mCR => []
  | .mAL => []
  | .mDR => [1]

def modePfxR : StackMode → List (Fin 2) := fun _ => []

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.L101, _), (.L101, _), _ => false
    | (.L1, _), (.L1, _), _ => false
    | (.L1, _), (.L01, _), _ => false
    | (.L001, _), (.L001, _), _ => false
    | (.L01, _), (.L01, _), _ => false
    | (.L01, (d₁, _)), _, _ => decide (d₁.val = 0)
    | _, _, _ => true
  winOkR
    | (.R100, _), (.R100, _), _ => false
    | (.Z, _), (.Z, _), _ => false
    | (.O, _), (.O, _), _ => false
    | (.O, _), (.Z, (d₂, _)), _ => decide (d₂.val = 0)
    | _, _, _ => true
  tailOkL
    | (.L01, (d, _)) => decide (d.val = 0)
    | _ => true
  tailOkR
    | (.O, _) => true
    | _ => false
  dfa := .leftSide {
    topDown := true
    seed := fun _ _ _ => 0
    step := fun _ _ => 0
    acc := fun _ _ => true
  }

def toPGMode : StackMode → PriorGuarded.ListCounterMode
  | .mCR => .mCR
  | .mAL => .mAL
  | .mDR => .mDR

def ofPGMode : PriorGuarded.ListCounterMode → StackMode
  | .mCR => .mCR
  | .mAL => .mAL
  | .mDR => .mDR

def toPGTokL : TokL → PriorGuarded.TokL
  | .L101 => .L101
  | .L1   => .L1
  | .L001 => .L001
  | .L01  => .L01

def ofPGTokL : PriorGuarded.TokL → TokL
  | .L101 => .L101
  | .L1   => .L1
  | .L001 => .L001
  | .L01  => .L01

def toPGTokR : TokR → PriorGuarded.TokR
  | .R100 => .R100
  | .Z    => .Z
  | .O    => .O

def ofPGTokR : PriorGuarded.TokR → TokR
  | .R100 => .R100
  | .Z    => .Z
  | .O    => .O

def toPGPairsL (xs : List (TokL × ℕ)) : List (PriorGuarded.TokL × ℕ) :=
  xs.map (fun p => (toPGTokL p.1, p.2))

def ofPGPairsL (xs : List (PriorGuarded.TokL × ℕ)) : List (TokL × ℕ) :=
  xs.map (fun p => (ofPGTokL p.1, p.2))

def toPGPairsR (xs : List (TokR × ℕ)) : List (PriorGuarded.TokR × ℕ) :=
  xs.map (fun p => (toPGTokR p.1, p.2))

def ofPGPairsR (xs : List (PriorGuarded.TokR × ℕ)) : List (TokR × ℕ) :=
  xs.map (fun p => (ofPGTokR p.1, p.2))

def toGLC (s : GuardedStackState StackMode TokL TokR) :
    GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR :=
  ⟨toPGMode s.mode, toPGPairsL s.L, toPGPairsR s.R⟩

def ofGLC (s : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    GuardedStackState StackMode TokL TokR :=
  ⟨ofPGMode s.mode, ofPGPairsL s.L, ofPGPairsR s.R⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mCR => (encGuardedHalf specL s.L) {{1}}> (encGuardedHalf specR s.R)
  | .mAL => (encGuardedHalf specL s.L) <{{2}} (encGuardedHalf specR s.R)
  | .mDR => ((1 : Fin 2) >> encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (PriorGuarded.stepMacro (toGLC s)).map ofGLC

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s : GuardedStackState StackMode TokL TokR,
    evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0)], []⟩

-- Section 2: Bridge & Conversion Lemmas
private theorem of_toPGMode (m : StackMode) : ofPGMode (toPGMode m) = m := by cases m <;> rfl
private theorem to_ofPGMode (m : PriorGuarded.ListCounterMode) : toPGMode (ofPGMode m) = m := by cases m <;> rfl
private theorem of_toPGTokL (t : TokL) : ofPGTokL (toPGTokL t) = t := by cases t <;> rfl
private theorem to_ofPGTokL (t : PriorGuarded.TokL) : toPGTokL (ofPGTokL t) = t := by cases t <;> rfl
private theorem of_toPGTokR (t : TokR) : ofPGTokR (toPGTokR t) = t := by cases t <;> rfl
private theorem to_ofPGTokR (t : PriorGuarded.TokR) : toPGTokR (ofPGTokR t) = t := by cases t <;> rfl

private theorem of_toPGPairsL (xs : List (TokL × ℕ)) : ofPGPairsL (toPGPairsL xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsL, toPGPairsL, List.map_cons, of_toPGTokL]; exact congrArg ((t, d) :: ·) ih

private theorem to_ofPGPairsL (xs : List (PriorGuarded.TokL × ℕ)) : toPGPairsL (ofPGPairsL xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsL, toPGPairsL, List.map_cons, to_ofPGTokL]; exact congrArg ((t, d) :: ·) ih

private theorem of_toPGPairsR (xs : List (TokR × ℕ)) : ofPGPairsR (toPGPairsR xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsR, toPGPairsR, List.map_cons, of_toPGTokR]; exact congrArg ((t, d) :: ·) ih

private theorem to_ofPGPairsR (xs : List (PriorGuarded.TokR × ℕ)) : toPGPairsR (ofPGPairsR xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsR, toPGPairsR, List.map_cons, to_ofPGTokR]; exact congrArg ((t, d) :: ·) ih

private theorem of_toGLC (s : GuardedStackState StackMode TokL TokR) : ofGLC (toGLC s) = s := by
  rcases s with ⟨m, L, R⟩; simp [ofGLC, toGLC, of_toPGMode, of_toPGPairsL, of_toPGPairsR]

private theorem to_ofGLC (s : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    toGLC (ofGLC s) = s := by
  rcases s with ⟨m, L, R⟩; simp [ofGLC, toGLC, to_ofPGMode, to_ofPGPairsL, to_ofPGPairsR]

private theorem target_tm_eq_grd : target_tm = PriorGuarded.target_tm := by
  funext q b; rcases q with ⟨⟨_|_|_|_|_|_|_⟩, hq⟩ <;> rcases b with ⟨⟨_|_|_⟩, hb⟩ <;> rfl

private theorem pow_zero_l {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
private theorem pow_one_l {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
private theorem pow_succ_l {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ (l ^ n) := rfl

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

private theorem pow_reverse_l {α : Type*} (l : List α) : ∀ n : ℕ, (l ^ n).reverse = (l.reverse) ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ_l, List.reverse_append, pow_reverse_l l n, pow_succ_right_l]

private theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem halfUpdate_of_prior {Tok Tok' : Type*}
    {spec : GuardedStackSpec (Fin 2) Tok} {specPG : CounterRecordSpec (Fin 2) Tok'}
    (conv : Tok' → Tok)
    (hl : ∀ t : Tok', spec.word (conv t) = specPG.body t ∧
      spec.stride (conv t) = specPG.stride t ∧ spec.offset (conv t) = specPG.offset t ∧
      specPG.delim t = [] ∧ specPG.sfx t = [])
    {xs xs' : List (Tok' × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate specPG xs xs' rd wr p) :
    HalfUpdate spec (xs.map fun f => (conv f.1, f.2)) (xs'.map fun f => (conv f.1, f.2)) rd wr p := by
  have hbit : ∀ us : List (Tok' × ℕ),
      guardedStackBitLen spec (us.map fun f => (conv f.1, f.2)) = stackRecordBitLen specPG us := by
    intro us; induction us with
    | nil => rfl
    | cons a us ih =>
        rcases a with ⟨t, d⟩
        obtain ⟨hw, hs, ho, hdlm, hsfx⟩ := hl t
        simp only [List.map_cons, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen,
          stackRecordBitLen, recordBitLen, evalCounterRecord, hdlm, hsfx,
          List.nil_append, List.append_nil, pow_len, hw, hs, ho, ih]
  rcases h with ⟨u, v, rest, h1, h2, h3, h4, h5⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, h3, h4, h5⟩
  · refine Or.inl ⟨u.map fun f => (conv f.1, f.2), v.map fun f => (conv f.1, f.2),
      rest.map fun f => (conv f.1, f.2), ?_, ?_, ?_, ?_, h5⟩
    · simp [h1, List.map_append]
    · simp [h2, List.map_append]
    · rw [h3, hbit]
    · rw [h4, hbit]
  · obtain ⟨hw, hs, ho, _, _⟩ := hl t
    refine Or.inr ⟨u.map fun f => (conv f.1, f.2), v.map fun f => (conv f.1, f.2),
      conv t, d, d', rest.map fun f => (conv f.1, f.2), ?_, ?_, ?_, ?_, ?_, h5⟩
    · simp [h1, List.map_append]
    · simp [h2, List.map_append]
    · rwa [hs]
    · simp [h3, hbit, hw, hs]
    · simp [h4, hbit, hw, hs]

private theorem beq0_eq_decide (d : ℕ) : (d == 0) = decide (d = 0) := by
  cases d <;> rfl

private theorem checkOrbitAt_exists {S : Type*} (stepF : S → Option S) (s₀ : S) {n : ℕ} {pred : S → Bool}
    (h : (match iterGuardedStack stepF n s₀ with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepF n s₀ = some s ∧ pred s = true := by
  cases hi : iterGuardedStack stepF n s₀ with
  | none => rw [hi] at h; cases h
  | some s => rw [hi] at h; exact ⟨s, rfl, h⟩

private theorem decide_tag_eq0 : ∀ d : ℕ, decide ((tagWordStackCount d).1.val = 0) = decide (d = 0)
  | 0 => rfl
  | _ + 1 => by simp [tagWordStackCount]

private theorem decide_tag_le1 : ∀ d : ℕ, decide ((tagWordStackCount d).1.val ≤ 1) = decide (d ≤ 1)
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => by simp [tagWordStackCount]

private theorem decide_tag_le2 : ∀ d : ℕ, decide ((tagWordStackCount d).1.val ≤ 2) = decide (d ≤ 2)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => (decide_eq_false (by unfold tagWordStackCount; dsimp; omega)).trans (decide_eq_false (by omega)).symm

private theorem takeNonTw_stop {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) :
    (xs : List (Tok × ℕ)) → (k : ℕ) →
    (match xs with | [] => True | (t, _) :: _ => spec.word t = spec.word tw) →
    takeNonTwPrefix spec tw xs k = []
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | (_, _) :: _, 0, _ => rfl
  | (t, _) :: _, _ + 1, h => by
      change (if spec.word t ≠ spec.word tw then _ else []) = []
      simp [h]

private theorem takeNonTw_stop_zero {Γ Tok : Type*} [DecidableEq Γ] (spec : GuardedStackSpec Γ Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private theorem takeNonTw_step {Γ Tok : Type*} [DecidableEq Γ] (spec : GuardedStackSpec Γ Tok)
    (tw t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) (k : ℕ)
    (hne : spec.word t ≠ spec.word tw) :
    takeNonTwPrefix spec tw ((t, d) :: rest) (k + 1) =
      ((spec.word t ^ (spec.stride t * d + spec.offset t)).take (k + 1)) ++
        takeNonTwPrefix spec tw rest (k + 1 - ((spec.word t ^ (spec.stride t * d + spec.offset t)).take (k + 1)).length) := by
  simp only [takeNonTwPrefix]
  rw [if_pos hne]

private theorem takeNonTw_nil {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) (k : ℕ) :
    takeNonTwPrefix spec tw [] k = [] := by
  cases k <;> rfl

private theorem encGuardedHalf_L_eq (L : List (TokL × ℕ)) :
    encGuardedHalf specL L = encCounterHalf PriorGuarded.specL (toPGPairsL L) := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      simp only [encGuardedHalf_nil, encGuardedHalf_cons, toPGPairsL, List.map_cons, encCounterHalf, ih]
      refine congrArg (· +> _) ?_
      cases t <;> simp [specL, evalCounterRecord, PriorGuarded.specL, toPGTokL]

private theorem encGuardedHalf_R_eq (R : List (TokR × ℕ)) :
    encGuardedHalf specR R = encCounterHalf PriorGuarded.specR (toPGPairsR R) := by
  induction R with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      simp only [encGuardedHalf_nil, encGuardedHalf_cons, toPGPairsR, List.map_cons, encCounterHalf, ih]
      refine congrArg (· +> _) ?_
      cases t <;> simp [specR, evalCounterRecord, PriorGuarded.specR, toPGTokR]

private theorem evalStackCfg_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalStackCfg s = PriorGuarded.evalListCounterCfg (toGLC s) := by
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalStackCfg, PriorGuarded.evalListCounterCfg, toGLC, toPGMode,
    encGuardedHalf_L_eq, encGuardedHalf_R_eq]

private theorem checkWinTailL_eq : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L) =
      PriorGuarded.validL (toPGPairsL L)
  | [] => rfl
  | [(t, d)] => by
      cases t <;>
        simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsL, toPGTokL,
          List.map, PriorGuarded.validL, decide_tag_eq0, beq0_eq_decide] <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;>
            simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsL, toPGTokL,
              List.map, PriorGuarded.validL, decide_tag_eq0, beq0_eq_decide] <;> rfl
      | cons f₃ rest₃ =>
          rcases f₃ with ⟨t₃, d₃⟩
          have htail : checkWordStackTail guardSpec.tailOkL ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest₃) =
              checkWordStackTail guardSpec.tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest₃) := rfl
          cases t₁ <;> cases t₂
          · rfl
          · exact ih
          · exact ih
          · exact ih
          · exact ih
          · rfl
          · exact ih
          · rfl
          · exact ih
          · exact ih
          · rfl
          · exact ih
          · have hw : checkWordStackWindows guardSpec.winOkL ((.L01, d₁) :: (.L101, d₂) :: (t₃, d₃) :: rest₃) =
                (decide ((tagWordStackCount d₁).1.val = 0) && checkWordStackWindows guardSpec.winOkL ((.L101, d₂) :: (t₃, d₃) :: rest₃)) := rfl
            rw [hw, htail, Bool.and_assoc, ih, decide_tag_eq0, ← beq0_eq_decide]; rfl
          · have hw : checkWordStackWindows guardSpec.winOkL ((.L01, d₁) :: (.L1, d₂) :: (t₃, d₃) :: rest₃) =
                (decide ((tagWordStackCount d₁).1.val = 0) && checkWordStackWindows guardSpec.winOkL ((.L1, d₂) :: (t₃, d₃) :: rest₃)) := rfl
            rw [hw, htail, Bool.and_assoc, ih, decide_tag_eq0, ← beq0_eq_decide]; rfl
          · have hw : checkWordStackWindows guardSpec.winOkL ((.L01, d₁) :: (.L001, d₂) :: (t₃, d₃) :: rest₃) =
                (decide ((tagWordStackCount d₁).1.val = 0) && checkWordStackWindows guardSpec.winOkL ((.L001, d₂) :: (t₃, d₃) :: rest₃)) := rfl
            rw [hw, htail, Bool.and_assoc, ih, decide_tag_eq0, ← beq0_eq_decide]; rfl
          · rfl

private theorem checkWinTailR_eq : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows guardSpec.winOkR R && checkWordStackTail guardSpec.tailOkR R) =
      PriorGuarded.validR (toPGPairsR R)
  | [] => rfl
  | [(t, d)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;>
            dsimp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsR, toPGTokR,
              List.map, PriorGuarded.validR] <;>
            first | rfl | (cases d₂ <;> simp [PriorGuarded.validR])
      | cons f₃ rest₃ =>
          rcases f₃ with ⟨t₃, d₃⟩
          have htail : checkWordStackTail guardSpec.tailOkR ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest₃) =
              checkWordStackTail guardSpec.tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest₃) := rfl
          cases t₁ <;> cases t₂
          · rfl
          · exact ih
          · exact ih
          · exact ih
          · rfl
          · exact ih
          · exact ih
          · have hw : checkWordStackWindows guardSpec.winOkR ((.O, d₁) :: (.Z, d₂) :: (t₃, d₃) :: rest₃) =
                (decide ((tagWordStackCount d₂).1.val = 0) && checkWordStackWindows guardSpec.winOkR ((.Z, d₂) :: (t₃, d₃) :: rest₃)) := rfl
            rw [hw, htail, Bool.and_assoc, ih, decide_tag_eq0]; cases d₂ <;> rfl
          · rfl

private theorem evalOneSidedValid_iff_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ PriorGuarded.validState (toGLC s) = true := by
  have h1 := OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s
  have hL := checkWinTailL_eq s.L
  have hR := checkWinTailR_eq s.R
  rw [h1]
  simp only [PriorGuarded.validState, toGLC, ← hL, ← hR, guardSpec, evalOneSidedDfa, Bool.and_eq_true]
  constructor
  · rintro ⟨_, _, hwinL, hwinR, htailL, htailR, _⟩
    exact ⟨⟨hwinL, htailL⟩, ⟨hwinR, htailR⟩⟩
  · rintro ⟨⟨hwinL, htailL⟩, ⟨hwinR, htailR⟩⟩
    exact ⟨trivial, trivial, hwinL, hwinR, htailL, htailR, rfl⟩

private theorem valid_implies_winL {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) : checkWordStackWindows guardSpec.winOkL s.L = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.1

private theorem valid_implies_winR {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) : checkWordStackWindows guardSpec.winOkR s.R = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.2.1

private theorem valid_implies_tailL {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) : checkWordStackTail guardSpec.tailOkL s.L = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.2.2.1

private theorem valid_implies_tailR {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) : checkWordStackTail guardSpec.tailOkR s.R = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.2.2.2.1

-- Section 3: Hygiene & Coalescing Proofs

private theorem proper_power_witness {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p ≤ w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  by_cases hlt : w.length < 2
  · simp [hlt] at h
  · rw [if_neg hlt, List.any_eq_true] at h
    rcases h with ⟨i, hi, hp⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    rcases Nat.dvd_of_mod_eq_zero hp.1 with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · have hq0 : w.length = 0 := by simpa using hq
        omega
      · have hq1 : w.length = i + 1 := by simpa using hq
        omega
      · omega
    refine ⟨i + 1, by omega, ?_, hp.1, hp.2⟩
    rw [hq, Nat.mul_comm 2 (i + 1)]
    exact Nat.mul_le_mul_left (i + 1) hq2

private theorem proper_power_of_pow {u : List (Fin 2)} {m : ℕ}
    (hu : 1 ≤ u.length) (hm : 2 ≤ m) :
    gsIsProperPower (u ^ m) = true := by
  unfold gsIsProperPower
  have hlen : (u ^ m).length = u.length * m := pow_len u m
  have hmul : u.length * 2 ≤ u.length * m := Nat.mul_le_mul_left u.length hm
  have hge2 : ¬ (u ^ m).length < 2 := by rw [hlen]; omega
  rw [if_neg hge2, List.any_eq_true]
  refine ⟨u.length - 1, List.mem_range.mpr (by rw [hlen]; omega), ?_⟩
  have hp : u.length - 1 + 1 = u.length := by omega
  rw [hp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hlen, Nat.mul_comm]; exact Nat.mul_mod_left m u.length
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have heq1 : (u ^ (m' + 2)).take u.length = u := by
      rw [pow_succ_l, List.take_append_of_le_length (le_refl _)]
      exact List.take_length
    have heq2 : (u ^ (m' + 2)).drop u.length = u ^ (m' + 1) := by
      rw [pow_succ_l, List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
    rw [heq1, heq2]; exact (pow_succ_right_l u (m' + 1)).symm

private theorem count_pow_eq {α : Type*} [DecidableEq α] (x : α) (u : List α) (m : ℕ) :
    (u ^ m).count x = m * u.count x := by
  induction m with
  | zero => simp [pow_zero_l]
  | succ m ih => rw [pow_succ_l, List.count_append, ih, Nat.succ_mul]; omega

private theorem list_eq_pow_of_rot {α : Type*} {p m : ℕ} (_hp : 1 ≤ p) :
    ∀ (w : List α), w.length = m * p → w.drop p ++ w.take p = w → w = (w.take p) ^ m := by
  induction m with
  | zero =>
      intro w hlen _
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hw; rfl
  | succ m ih =>
      intro w hlen hrot
      have hp_le : p ≤ w.length := by rw [hlen, Nat.succ_mul]; omega
      let u := w.take p
      let v := w.drop p
      have hw_split : w = u ++ v := (List.take_append_drop p w).symm
      have hv_len : v.length = m * p := by simp [v, List.length_drop, hlen, Nat.succ_mul]
      have huv_eq : v ++ u = u ++ v := by rw [← hw_split]; exact hrot
      cases m with
      | zero =>
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_len)
          rw [pow_one_l]; exact hw_split.trans (by rw [hv0, List.append_nil])
      | succ m' =>
          have hp_v : p ≤ v.length := by rw [hv_len, Nat.succ_mul]; omega
          have hu_len : u.length = p := List.length_take_of_le hp_le
          have hup : u.take p = u := List.take_of_length_le hu_len.le
          have hdu : u.drop p = [] := List.drop_eq_nil_of_le hu_len.le
          have hu_eq_vt : v.take p = u := by
            have ht := congrArg (List.take p) huv_eq
            rw [List.take_append_of_le_length hp_v,
              List.take_append_of_le_length hu_len.ge, hup] at ht
            exact ht
          have hv_rot : v.drop p ++ v.take p = v := by
            have hd := congrArg (List.drop p) huv_eq
            rw [List.drop_append_of_le_length hp_v,
              List.drop_append_of_le_length hu_len.ge, hdu, List.nil_append] at hd
            rw [hu_eq_vt]; exact hd
          have hv_pow := ih v hv_len hv_rot
          rw [hu_eq_vt] at hv_pow
          rw [pow_succ_l]; conv_lhs => rw [hw_split]
          exact congrArg (u ++ ·) hv_pow

private theorem proper_power_reverse {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    gsIsProperPower w.reverse = true := by
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m'
    · rw [Nat.mul_zero] at hm; omega
    · rw [Nat.mul_one] at hm; omega
    · omega
  have hpow := list_eq_pow_of_rot hp1 w (by rw [hm, Nat.mul_comm]) hrot
  have hrev : w.reverse = ((w.take p).reverse) ^ m := by
    conv_lhs => rw [hpow, pow_reverse_l]
  rw [hrev]
  apply proper_power_of_pow _ hm2
  simp [List.length_reverse, List.length_take]; omega

private theorem not_pp_reverse {w : List (Fin 2)} (h : gsIsProperPower w.reverse = false) :
    gsIsProperPower w = false := by
  by_contra hb
  have ht : gsIsProperPower w = true := by cases hpp : gsIsProperPower w <;> [exact absurd hpp hb; rfl]
  have hr := proper_power_reverse ht
  rw [hr] at h; cases h

private theorem proper_power_count_dvd {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ c : Fin 2, m ∣ w.count c := by
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hmlt : 2 ≤ m := by
    rcases m with _ | _ | m'
    · rw [Nat.mul_zero] at hm; omega
    · rw [Nat.mul_one] at hm; omega
    · omega
  have hpow := list_eq_pow_of_rot hp1 w (by rw [hm, Nat.mul_comm]) hrot
  refine ⟨m, hmlt, fun c => ⟨(w.take p).count c, ?_⟩⟩
  conv_lhs => rw [hpow, count_pow_eq]

private theorem list_pow_getElem_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; simp; exact hi) = x := by
  simp [pow_replicate]

private theorem list_pow_getElem?_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; simp; exact hi), list_pow_getElem_bit x m i hi]

private theorem get?_left {α : Type*} {a b : List α} {i : ℕ} (hi : i < a.length) :
    (a ++ b)[i]? = a[i]? := List.getElem?_append_left hi

private theorem get?_right {α : Type*} {a b : List α} {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? := List.getElem?_append_right hi

private theorem rot_eq_period_lt' {α : Type*} {w : List α} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : i + p < w.length) :
    w[i]? = w[i + p]? := by
  have h1 : (w.drop p ++ w.take p)[i]? = w[i]? := by rw [hrot]
  have hlt : i < (w.drop p).length := by simp [List.length_drop]; omega
  rw [List.getElem?_append_left hlt, List.getElem?_drop] at h1
  simpa [Nat.add_comm] using h1.symm

private theorem rot_eq_period_tail' {α : Type*} {w : List α} {p i : ℕ}
    (_hp : p ≤ w.length) (hi : i < p) (hrot : w.drop p ++ w.take p = w) :
    w[w.length - p + i]? = w[i]? := by
  have h1 : (w.drop p ++ w.take p)[w.length - p + i]? = w[w.length - p + i]? := by rw [hrot]
  have hge : (w.drop p).length ≤ w.length - p + i := by simp [List.length_drop]
  rw [List.getElem?_append_right hge, List.length_drop, Nat.add_sub_cancel_left,
    List.getElem?_take_of_lt hi] at h1
  exact h1.symm

private theorem not_pp_bit_bit {x y : Fin 2} (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have hL : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[a - p]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (a - p) (by omega)]
    have hR : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[a]? = some y := by
      rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_bit y b 0 (by omega)]
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), hL, hR] at heq; exact hne (Option.some.inj heq)
  · have hL : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[0]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 0 (by omega)]
    have hR : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[p]? = some y := by
      rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b (p - a) (by rw [hlen] at hp2; omega)]
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, hL, hR] at heq; exact hne (Option.some.inj heq)

private theorem list_pow_getElem_xxy (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([x, x, y] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 3 = 2 then y else x := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · have hi' : i < 3 * m := by omega
        change (([x, x, y] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 3) % 3 = 2 then y else x
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_xxy (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([x, x, y] : List (Fin 2)) ^ m)[i]? = some (if i % 3 = 2 then y else x) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_xxy x y m i hi]

private theorem list_pow_getElem_xyx (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([x, y, x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 3 = 1 then y else x := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · have hi' : i < 3 * m := by omega
        change (([x, y, x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 3) % 3 = 1 then y else x
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_xyx (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([x, y, x] : List (Fin 2)) ^ m)[i]? = some (if i % 3 = 1 then y else x) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_xyx x y m i hi]

private theorem not_pp_xxy_x (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, y] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([x] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).length = 3 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpb : p ≤ b
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - 1) + p < _)
    rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (3 * a - 1) (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit x b _ (by omega),
      if_pos (by omega : (3 * a - 1) % 3 = 2)] at heq
    exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - 1 - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_xxy x y a (3 * a - 1 - p) (by omega),
      list_pow_getElem?_xxy x y a (3 * a - 1) (by omega),
      if_pos (by omega : (3 * a - 1) % 3 = 2)] at heq1
    have hp3 : p % 3 = 0 := by
      by_contra hmod; rw [if_neg (by omega : (3 * a - 1 - p) % 3 ≠ 2)] at heq1; exact hne (Option.some.inj heq1)
    have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit x b _ (by omega),
      get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (p - 1) (by omega),
      if_pos (by omega : (p - 1) % 3 = 2)] at heq2
    exact hne (Option.some.inj heq2)

private theorem not_pp_y_xxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([y] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([x, x, y] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)).length = a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit y a (a - p) (by omega),
      get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_xxy x y b 0 (by omega),
      if_neg (by omega : 0 % 3 ≠ 2)] at heq
    exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit y a 0 (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - a) (by rw [hlen] at hp2; omega)] at heq1
    have hpa2 : (p - a) % 3 = 2 := by
      by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - a) (by omega),
      if_pos (by omega : (a + 3 * b - p + (p - 1) - a) % 3 = 2),
      if_neg (by omega : (p - 1 - a) % 3 ≠ 2)] at heq2
    exact hne (Option.some.inj heq2).symm

private theorem not_pp_x_xxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([x, x, y] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)).length = a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a + 2
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      if_pos (by omega : (a + 3 * b - p + (p - 1) - a) % 3 = 2)] at heq
    by_cases hplt : p - 1 < a
    · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (p - 1) hplt] at heq; exact hne (Option.some.inj heq).symm
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - a) (by omega),
        if_neg (by omega : (p - 1 - a) % 3 ≠ 2)] at heq
      exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - a) (by omega),
      if_pos (by omega : (a + 3 * b - p + (p - 1) - a) % 3 = 2)] at heq1
    have hpa3 : (p - 1 - a) % 3 = 2 := by
      by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    have heq2_r : (([x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[2 + p]? = some y := by
      rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (2 + p - a) (by rw [hlen] at hp2; omega),
        if_pos (by omega : (2 + p - a) % 3 = 2)]
    have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
    rw [heq2_r] at heq2
    by_cases h2a : 2 < a
    · rw [get?_left (by rw [hlenA]; exact h2a), list_pow_getElem?_bit x a 2 h2a] at heq2; exact hne (Option.some.inj heq2)
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (2 - a) (by omega),
        if_neg (by omega : (2 - a) % 3 ≠ 2)] at heq2
      exact hne (Option.some.inj heq2)

private theorem not_pp_xxy_y (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, y] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = 3 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hp1le : p ≤ 1
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (2 - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_xxy x y a (2 - p) (by omega), list_pow_getElem?_xxy x y a 2 (by omega),
      if_neg (by omega : (2 - p) % 3 ≠ 2), if_pos rfl] at heq
    exact hne (Option.some.inj heq)
  · by_cases hpa : 3 * a ≤ p
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 0 (by omega),
        get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b _ (by rw [hlen] at hp2; omega),
        if_neg (by omega : 0 % 3 ≠ 2)] at heq
      exact hne (Option.some.inj heq)
    · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b _ (by omega),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (p - 1) (by omega)] at heq1
      have hp3 : p % 3 = 0 := by
        by_contra hnm; rw [if_neg (by omega : (p - 1) % 3 ≠ 2)] at heq1; exact hne (Option.some.inj heq1).symm
      have hb3 : b % 3 = 0 := by
        have hdvd : p ∣ 3 * a + b := Nat.dvd_of_mod_eq_zero (by rw [hlen] at hmod; exact hmod)
        have h3div : 3 ∣ 3 * a + b := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp3) hdvd
        omega
      have hbge3 : 3 ≤ b := by omega
      have hL : (([x, x, y] ^ a ++ [y] ^ b) : List (Fin 2))[3 * a + 1 - p]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (3 * a + 1 - p) (by omega),
          if_neg (by omega : (3 * a + 1 - p) % 3 ≠ 2)]
      have hR : (([x, x, y] ^ a ++ [y] ^ b) : List (Fin 2))[3 * a + 1]? = some y := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 1 - 3 * a = 1 by omega,
          list_pow_getElem?_bit y b 1 (by omega)]
      have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a + 1 - p) + p < _)
      rw [Nat.sub_add_cancel (by omega), hL, hR] at heq2; exact hne (Option.some.inj heq2)

private theorem not_pp_yxx_x (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, x, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y, x, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).reverse) =
      (([x] : List (Fin 2)) ^ b) ++ (([x, x, y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_x_xxy x y hne b a hb ha

private theorem not_pp_yxx_y (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, x, x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y, x, x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).reverse) =
      (([y] : List (Fin 2)) ^ b) ++ (([x, x, y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_y_xxy x y hne b a hb ha

private theorem not_pp_x_yxx (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([x] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)).reverse) =
      (([x, x, y] : List (Fin 2)) ^ b) ++ (([x] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_xxy_x x y hne b a hb ha

private theorem not_pp_y_yxx (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)).reverse) =
      (([x, x, y] : List (Fin 2)) ^ b) ++ (([y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_xxy_y x y hne b a hb ha

private theorem not_pp_x_xyx (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) = false := by
  by_cases ha1 : a = 1
  · subst ha1
    by_contra h
    have htrue : gsIsProperPower (([x] : List (Fin 2)) ^ 1 ++ ([x, y, x] : List (Fin 2)) ^ b) = true := by
      cases hpp : gsIsProperPower (([x] : List (Fin 2)) ^ 1 ++ ([x, y, x] : List (Fin 2)) ^ b) <;> [exact absurd hpp h; rfl]
    obtain ⟨m, hm2, hdvd⟩ := proper_power_count_dvd htrue
    have hcx : (([x] : List (Fin 2)) ^ 1 ++ ([x, y, x] : List (Fin 2)) ^ b).count x = 2 * b + 1 := by
      rw [List.count_append, count_pow_eq, count_pow_eq]
      have h1 : ([x] : List (Fin 2)).count x = 1 := by simp
      have h2 : ([x, y, x] : List (Fin 2)).count x = 2 := by
        simp [Ne.symm hne]
      rw [h1, h2]; omega
    have hcy : (([x] : List (Fin 2)) ^ 1 ++ ([x, y, x] : List (Fin 2)) ^ b).count y = b := by
      rw [List.count_append, count_pow_eq, count_pow_eq]
      have h1 : ([x] : List (Fin 2)).count y = 0 := by simp [hne]
      have h2 : ([x, y, x] : List (Fin 2)).count y = 1 := by
        simp [hne]
      rw [h1, h2]; omega
    have hdx := hdvd x; have hdy := hdvd y
    rw [hcx] at hdx; rw [hcy] at hdy
    have h1d : m ∣ 1 := by
      have hsub := Nat.dvd_sub hdx (Nat.dvd_mul_left_of_dvd hdy 2)
      simpa using hsub
    have hle := Nat.le_of_dvd (by decide) h1d
    omega
  · by_contra h
    have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) = true := by
      cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
    obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
    have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
    have hlenB : (([x, y, x] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
    have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)).length = a + 3 * b := by
      rw [List.length_append, hlenA, hlenB]
    have ha2 : 2 ≤ a := by omega
    by_cases hpa : p ≤ a + 1
    · by_cases hp1 : p = 1
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + p < _)
        have hL : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[a]? = some x := by
          rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_xyx x y b 0 (by omega)]; rfl
        have hR : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[a + 1]? = some y := by
          rw [get?_right (by rw [hlenA]; omega), hlenA, show a + 1 - a = 1 by omega, list_pow_getElem?_xyx x y b 1 (by omega)]; rfl
        rw [hp1, hL, hR] at heq; exact hne (Option.some.inj heq)
      · have hR : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[a + 1]? = some y := by
          rw [get?_right (by rw [hlenA]; omega), hlenA, show a + 1 - a = 1 by omega,
            list_pow_getElem?_xyx x y b 1 (by omega)]; rfl
        have hL : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[a + 1 - p]? = some x := by
          rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (a + 1 - p) (by omega)]
        have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a + 1 - p) + p < _)
        rw [Nat.sub_add_cancel (by omega), hL, hR] at heq; exact hne (Option.some.inj heq)
    · have hp_gt : a + 2 ≤ p := by omega
      have h2p : 2 * p ≤ a + 3 * b := by rw [← hlen]; exact hp2
      have h0 : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[0]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 0 (by omega)]
      have h1 : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[1]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 1 (by omega)]
      have h2 : (([x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[2]? = some x := by
        by_cases ha3 : 3 ≤ a
        · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 2 (by omega)]
        · rw [get?_right (by rw [hlenA]; omega), hlenA, show 2 - a = 0 by omega,
            list_pow_getElem?_xyx x y b 0 (by omega)]; rfl
      have hp0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      have hp2' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
      rw [Nat.zero_add, h0, get?_right (by rw [hlenA]; omega), hlenA,
        list_pow_getElem?_xyx x y b (p - a) (by omega)] at hp0
      rw [h1, get?_right (by rw [hlenA]; omega), hlenA,
        list_pow_getElem?_xyx x y b (1 + p - a) (by omega)] at hp1'
      rw [h2, get?_right (by rw [hlenA]; omega), hlenA,
        list_pow_getElem?_xyx x y b (2 + p - a) (by omega)] at hp2'
      have hm0 : (p - a) % 3 ≠ 1 := by intro h0m; rw [if_pos h0m] at hp0; exact hne (Option.some.inj hp0)
      have hm1 : (1 + p - a) % 3 ≠ 1 := by intro h1m; rw [if_pos h1m] at hp1'; exact hne (Option.some.inj hp1')
      have hm2 : (2 + p - a) % 3 ≠ 1 := by intro h2m; rw [if_pos h2m] at hp2'; exact hne (Option.some.inj hp2')
      omega

private theorem not_pp_xyx_x (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([x, y, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).reverse) =
      (([x] : List (Fin 2)) ^ b) ++ (([x, y, x] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_x_xyx x y hne b a hb ha

private theorem not_pp_xyx_xxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, y, x] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([x, x, y] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([x, y, x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)).length = 3 * a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p < 3 * a
  · by_cases hp1_eq : p = 1
    · have h0' : (([x, y, x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[0]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a 0 (by omega)]; rfl
      have h1' : (([x, y, x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[1]? = some y := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a 1 (by omega)]; rfl
      have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, hp1_eq, h0', h1'] at heq; exact hne (Option.some.inj heq)
    · have h3a0 : (([x, y, x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[3 * a]? = some x := by
        rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_xxy x y b 0 (by omega)]; rfl
      have h3a1 : (([x, y, x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[3 * a + 1]? = some x := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 1 - 3 * a = 1 by omega,
          list_pow_getElem?_xxy x y b 1 (by omega)]; rfl
      have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - p) + p < _)
      have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a + 1 - p) + p < _)
      rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), h3a0,
        list_pow_getElem?_xyx x y a (3 * a - p) (by omega)] at heq0
      rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), h3a1,
        list_pow_getElem?_xyx x y a (3 * a + 1 - p) (by omega)] at heq1
      have hm0 : (3 * a - p) % 3 ≠ 1 := by intro hm; rw [if_pos hm] at heq0; exact hne (Option.some.inj heq0).symm
      have hm1 : (3 * a + 1 - p) % 3 ≠ 1 := by intro hm; rw [if_pos hm] at heq1; exact hne (Option.some.inj heq1).symm
      have h0' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
        list_pow_getElem?_xyx x y a 0 (by omega), list_pow_getElem?_xyx x y a p hpa] at h0'
      have hm2 : p % 3 ≠ 1 := by intro hm; rw [if_pos hm, if_neg (by omega : 0 % 3 ≠ 1)] at h0'; exact hne (Option.some.inj h0')
      omega
  · have h2p : 2 * p ≤ 3 * a + 3 * b := by rw [← hlen]; exact hp2
    have h0 : (([x, y, x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[0]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a 0 (by omega)]; rfl
    have h1 : (([x, y, x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[1]? = some y := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a 1 (by omega)]; rfl
    have hp0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
    rw [Nat.zero_add, h0, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_xxy x y b (p - 3 * a) (by omega)] at hp0
    rw [h1, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_xxy x y b (1 + p - 3 * a) (by omega)] at hp1'
    have hm1' : (1 + p - 3 * a) % 3 = 2 := by
      by_contra hm; rw [if_neg hm] at hp1'; exact hne (Option.some.inj hp1').symm
    have hgt3a : 3 * a + 1 ≤ p := by omega
    have heqt := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - 3 * a) (by omega),
      if_pos (by omega : (3 * a + 3 * b - p + (p - 1) - 3 * a) % 3 = 2),
      if_neg (by omega : (p - 1 - 3 * a) % 3 ≠ 2)] at heqt
    exact hne (Option.some.inj heqt).symm

private theorem not_pp_xxy_xyx (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, y] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([x, y, x] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)).length = 3 * a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p < 3 * a
  · by_cases hp1_eq : p = 1
    · have h1' : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[1]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 1 (by omega)]; rfl
      have h2' : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[2]? = some y := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 2 (by omega)]; rfl
      have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      rw [hp1_eq, h1', h2'] at heq; exact hne (Option.some.inj heq)
    · have h0 : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[0]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 0 (by omega)]; rfl
      have h1 : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[1]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 1 (by omega)]; rfl
      have hp0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      rw [Nat.zero_add, h0, get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a p hpa] at hp0
      have hm0 : p % 3 ≠ 2 := by intro hm; rw [if_pos hm] at hp0; exact hne (Option.some.inj hp0)
      have h3a1 : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[3 * a + 1]? = some y := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 1 - 3 * a = 1 by omega,
          list_pow_getElem?_xyx x y b 1 (by omega)]; rfl
      have hp1l := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a + 1 - p) + p < _)
      rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega),
        list_pow_getElem?_xxy x y a (3 * a + 1 - p) (by omega), h3a1] at hp1l
      have hm3 : (3 * a + 1 - p) % 3 = 2 := by
        by_contra hm; rw [if_neg hm] at hp1l; exact hne (Option.some.inj hp1l)
      have hpmod : p % 3 = 2 := by omega
      omega
  · have h2p : 2 * p ≤ 3 * a + 3 * b := by rw [← hlen]; exact hp2
    have h0 : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[0]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 0 (by omega)]; rfl
    have h1 : (([x, x, y] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[1]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 1 (by omega)]; rfl
    have hp0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    have hp1' := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
    rw [Nat.zero_add, h0, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_xyx x y b (p - 3 * a) (by omega)] at hp0
    rw [h1, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_xyx x y b (1 + p - 3 * a) (by omega)] at hp1'
    have hm0 : (p - 3 * a) % 3 ≠ 1 := by intro hm; rw [if_pos hm] at hp0; exact hne (Option.some.inj hp0)
    have hm1 : (1 + p - 3 * a) % 3 ≠ 1 := by intro hm; rw [if_pos hm] at hp1'; exact hne (Option.some.inj hp1')
    have hgt3a : 3 * a + 2 ≤ p := by omega
    have heqt := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xyx x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xyx x y b (p - 1 - 3 * a) (by omega),
      if_neg (by omega : (3 * a + 3 * b - p + (p - 1) - 3 * a) % 3 ≠ 1),
      if_pos (by omega : (p - 1 - 3 * a) % 3 = 1)] at heqt
    exact hne (Option.some.inj heqt)

private theorem list_pow_getElem_yyx (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([y, y, x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 3 = 2 then x else y := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · have hi' : i < 3 * m := by omega
        change (([y, y, x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 3) % 3 = 2 then x else y
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_yyx (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([y, y, x] : List (Fin 2)) ^ m)[i]? = some (if i % 3 = 2 then x else y) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_yyx x y m i hi]

private theorem not_pp_xyx_yyx (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([y, y, x] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([y, y, x] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, y, x] : List (Fin 2)) ^ a) ++ (([y, y, x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, y, x] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([y, y, x] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([x, y, x] : List (Fin 2)) ^ a) ++ (([y, y, x] : List (Fin 2)) ^ b)).length = 3 * a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  have h2p : 2 * p ≤ 3 * a + 3 * b := by rw [← hlen]; exact hp2
  by_cases hpa : p < 3 * a
  · by_cases hp1_eq : p = 1
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - 1) + p < _)
      rw [hp1_eq, get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a (3 * a - 1) (by omega),
        get?_right (by rw [hlenA]; omega), hlenA, show 3 * a - 1 + 1 - 3 * a = 0 by omega,
        list_pow_getElem?_yyx x y b 0 (by omega), if_neg (by omega : (3 * a - 1) % 3 ≠ 1),
        if_neg (by omega : 0 % 3 ≠ 2)] at heq
      exact hne (Option.some.inj heq)
    · have hp2' : 2 ≤ p := by omega
      have h3a0 : (([x, y, x] ^ a ++ [y, y, x] ^ b) : List (Fin 2))[3 * a]? = some y := by
        rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_yyx x y b 0 (by omega)]; rfl
      have h3a1 : (([x, y, x] ^ a ++ [y, y, x] ^ b) : List (Fin 2))[3 * a + 1]? = some y := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 1 - 3 * a = 1 by omega,
          list_pow_getElem?_yyx x y b 1 (by omega)]; rfl
      have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - p) + p < _)
      have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a + 1 - p) + p < _)
      rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), h3a0,
        list_pow_getElem?_xyx x y a (3 * a - p) (by omega)] at heq0
      rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), h3a1,
        list_pow_getElem?_xyx x y a (3 * a + 1 - p) (by omega)] at heq1
      have hm0 : (3 * a - p) % 3 = 1 := by by_contra hm; rw [if_neg hm] at heq0; exact hne (Option.some.inj heq0)
      have hm1 : (3 * a + 1 - p) % 3 = 1 := by by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1)
      omega
  · have hge : 3 * a ≤ p := by omega
    have hlt2 : 2 + p < 3 * a + 3 * b := by omega
    have h0 : (([x, y, x] ^ a ++ [y, y, x] ^ b) : List (Fin 2))[0]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a 0 (by omega)]; rfl
    have h2 : (([x, y, x] ^ a ++ [y, y, x] ^ b) : List (Fin 2))[2]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xyx x y a 2 (by omega)]; rfl
    have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; exact hlt2)
    rw [Nat.zero_add, h0, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_yyx x y b (p - 3 * a) (by omega)] at heq0
    rw [h2, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_yyx x y b (2 + p - 3 * a) (by omega)] at heq2
    have hm0 : (p - 3 * a) % 3 = 2 := by by_contra hm; rw [if_neg hm] at heq0; exact hne (Option.some.inj heq0)
    have hm2 : (2 + p - 3 * a) % 3 = 2 := by by_contra hm; rw [if_neg hm] at heq2; exact hne (Option.some.inj heq2)
    omega

private theorem not_pp_yyx_xyx (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, y, x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([y, y, x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([y, y, x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([y, y, x] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([x, y, x] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([y, y, x] : List (Fin 2)) ^ a) ++ (([x, y, x] : List (Fin 2)) ^ b)).length = 3 * a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  have h2p : 2 * p ≤ 3 * a + 3 * b := by rw [← hlen]; exact hp2
  by_cases hpa : p < 3 * a
  · by_cases hp1_eq : p = 1
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      rw [hp1_eq, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
        list_pow_getElem?_yyx x y a 1 (by omega), list_pow_getElem?_yyx x y a 2 (by omega),
        if_neg (by omega : 1 % 3 ≠ 2), if_pos rfl] at heq
      exact hne (Option.some.inj heq).symm
    · by_cases hp2_eq : p = 2
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - 2) + p < _)
        rw [hp2_eq, get?_left (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA,
          show 3 * a - 2 + 2 - 3 * a = 0 by omega,
          list_pow_getElem?_yyx x y a (3 * a - 2) (by omega),
          list_pow_getElem?_xyx x y b 0 (by omega),
          if_neg (by omega : (3 * a - 2) % 3 ≠ 2), if_neg (by omega : 0 % 3 ≠ 1)] at heq
        exact hne (Option.some.inj heq).symm
      · have hp3' : 3 ≤ p := by omega
        have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - p) + p < _)
        have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a + 2 - p) + p < _)
        rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega),
          get?_right (by rw [hlenA]), hlenA, Nat.sub_self,
          list_pow_getElem?_yyx x y a (3 * a - p) (by omega),
          list_pow_getElem?_xyx x y b 0 (by omega), if_neg (by omega : 0 % 3 ≠ 1)] at heq0
        rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega),
          get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 2 - 3 * a = 2 by omega,
          list_pow_getElem?_yyx x y a (3 * a + 2 - p) (by omega),
          list_pow_getElem?_xyx x y b 2 (by omega), if_neg (by omega : 2 % 3 ≠ 1)] at heq2
        have hm0 : (3 * a - p) % 3 = 2 := by by_contra hm; rw [if_neg hm] at heq0; exact hne (Option.some.inj heq0).symm
        have hm2 : (3 * a + 2 - p) % 3 = 2 := by by_contra hm; rw [if_neg hm] at heq2; exact hne (Option.some.inj heq2).symm
        omega
  · have hge : 3 * a ≤ p := by omega
    have hlt1 : 1 + p < 3 * a + 3 * b := by omega
    have h0 : (([y, y, x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[0]? = some y := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_yyx x y a 0 (by omega)]; rfl
    have h1 : (([y, y, x] ^ a ++ [x, y, x] ^ b) : List (Fin 2))[1]? = some y := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_yyx x y a 1 (by omega)]; rfl
    have heq0 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; exact hlt1)
    rw [Nat.zero_add, h0, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_xyx x y b (p - 3 * a) (by omega)] at heq0
    rw [h1, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_xyx x y b (1 + p - 3 * a) (by omega)] at heq1
    have hm0 : (p - 3 * a) % 3 = 1 := by by_contra hm; rw [if_neg hm] at heq0; exact hne (Option.some.inj heq0).symm
    have hm1 : (1 + p - 3 * a) % 3 = 1 := by by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    omega

private theorem not_infix_append_of_le2 {x y : Fin 2} (hne : x ≠ y)
    {a b : List (Fin 2)} (hlen : a.length ≤ 2) (_hax : ∀ z ∈ a, z = x)
    (hbhead : b = [] ∨ ∃ b', b = y :: b')
    (hnb : ¬ ([x, x, x, y] : List (Fin 2)) <:+: b) :
    ¬ ([x, x, x, y] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([x, x, x, y] ++ s) := by simpa [List.append_assoc] using heq.symm
  have hlen_ge : p.length + 4 ≤ (a ++ b).length := by
    have := congrArg List.length heq'; simp at this ⊢; omega
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · rcases hbhead with rfl | ⟨b', hb_eq⟩
    · simp at hlen_ge; omega
    · have hpos : a.length = p.length + (a.length - p.length) := by omega
      have hget : (a ++ b)[a.length]? = some y := by simp [hb_eq]
      have hm : (a ++ b)[p.length + (a.length - p.length)]? = some x := by
        rw [heq', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp; omega)]
        rcases (by omega : a.length - p.length = 1 ∨ a.length - p.length = 2) with hd1 | hd2
        · rw [hd1]; rfl
        · rw [hd2]; rfl
      rw [← hpos, hget] at hm; exact hne (Option.some.inj hm).symm
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem not_infix_append_all_neq {x y : Fin 2} (hne : x ≠ y)
    {a b : List (Fin 2)} (has : ∀ z ∈ a, z = y)
    (hnb : ¬ ([x, x, x, y] : List (Fin 2)) <:+: b) :
    ¬ ([x, x, x, y] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([x, x, x, y] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hg := congrArg (fun l => l[p.length]?) heq'
    rw [List.getElem?_append_left hp_lt, List.getElem?_eq_getElem hp_lt] at hg
    have hay : a[p.length] = y := has _ (List.getElem_mem hp_lt)
    rw [hay, List.getElem?_append_right (le_refl p.length), Nat.sub_self] at hg
    exact hne (Option.some.inj hg).symm
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem valid_framesL : ∀ L : List (TokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true →
    checkWordStackTail guardSpec.tailOkL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], _, htail => by
      have hm : GuardedMergedFrames specL [(t, d)] := by
        cases t with
        | L01 =>
            have hd0 : d = 0 := decide_eq_true_eq.mp (by rw [← decide_tag_eq0]; exact htail)
            simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons, hd0]
        | L101 | L1 | L001 => simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons]
      refine ⟨hm, trivial, trivial, trivial, trivial, Or.inl ⟨1, by cases t <;> simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin
      have htailt := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesL ((t₂, d₂) :: rest) hwint htailt
      have hne : t₁ ≠ t₂ := by
        cases rest <;> cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specL] at hne ⊢
      have hd1_0 : t₁ = .L01 → d₁ = 0 := by
        intro ht1; subst ht1
        have hb : decide ((tagWordStackCount d₁).1.val = 0) = true := by
          cases t₂ <;> cases rest <;>
            first | exact hwin | exact ((Bool.and_eq_true _ _).mp hwin).1 |
              exact False.elim (Bool.false_ne_true hwin)
        exact decide_eq_true_eq.mp (by rw [← decide_tag_eq0]; exact hb)
      have hd2_0 : t₂ = .L01 → d₂ = 0 := by
        intro ht2; subst ht2
        cases rest with
        | nil =>
            simp only [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
            exact decide_eq_true_eq.mp (by rw [← decide_tag_eq0]; exact htail)
        | cons f₃ r₃ =>
            rcases f₃ with ⟨t₃, d₃⟩
            have hb : decide ((tagWordStackCount d₂).1.val = 0) = true := by
              cases r₃ with
              | nil =>
                  cases t₃ <;> dsimp only [checkWordStackWindows, guardSpec, List.head?, Option.map] at hwint <;>
                    first | exact hwint | exact False.elim (Bool.false_ne_true hwint)
              | cons _ _ =>
                  cases t₃ <;> dsimp only [checkWordStackWindows, guardSpec, List.head?, Option.map] at hwint <;>
                    first | exact ((Bool.and_eq_true _ _).mp hwint).1 | exact False.elim (Bool.false_ne_true ((Bool.and_eq_true _ _).mp hwint).1)
            exact decide_eq_true_eq.mp (by rw [← decide_tag_eq0]; exact hb)
      refine ⟨⟨fun hs => by cases t₁ with | L01 => exact hd1_0 rfl | _ => simp [specL] at hs, fun _ => hne, hm⟩,
        ⟨fun h1 h2 => by cases t₁ <;> cases t₂ <;> simp [specL] at h1 h2; exact absurd rfl hne, hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest <;> first | trivial | exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂
        · exact absurd rfl hne
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_xyx_x 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_xyx_yyx 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · have hd2 := hd2_0 rfl
          simp only [specL, hd2, Nat.mul_zero, Nat.zero_add, Nat.one_mul, pow_one_l] at hpp
          obtain ⟨m, hm2, hmdiv⟩ := proper_power_count_dvd hpp
          have h0 : ((([1, 0, 1] : List (Fin 2)) ^ (d₁ + 1)) ++ ([0, 1] : List (Fin 2))).count 0 = d₁ + 2 := by
            simp [count_pow_eq]
          have h1 : ((([1, 0, 1] : List (Fin 2)) ^ (d₁ + 1)) ++ ([0, 1] : List (Fin 2))).count 1 = 2 * d₁ + 3 := by
            simp [count_pow_eq]; omega
          have hd0 := hmdiv 0; rw [h0] at hd0; have hd1' := hmdiv 1; rw [h1] at hd1'
          have hdiv1 : m ∣ 1 := by
            have := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hd0 2) hd1'
            simpa [show 2 * (d₁ + 2) - (2 * d₁ + 3) = 1 by omega] using this
          exact absurd (Nat.le_of_dvd (by omega) hdiv1) (by omega)
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_x_xyx 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_y_xxy 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · cases rest <;> simp [checkWordStackWindows, guardSpec] at hwin
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_yyx_xyx 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_xxy_y 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · have hd2 := hd2_0 rfl
          simp only [specL, hd2, Nat.mul_zero, Nat.zero_add, Nat.one_mul, pow_one_l] at hpp
          obtain ⟨m, hm2, hmdiv⟩ := proper_power_count_dvd hpp
          have h0 : ((([0, 0, 1] : List (Fin 2)) ^ (d₁ + 1)) ++ ([0, 1] : List (Fin 2))).count 0 = 2 * d₁ + 3 := by
            simp [count_pow_eq]; omega
          have h1 : ((([0, 0, 1] : List (Fin 2)) ^ (d₁ + 1)) ++ ([0, 1] : List (Fin 2))).count 1 = d₁ + 2 := by
            simp [count_pow_eq]
          have hd0 := hmdiv 0; rw [h0] at hd0; have hd1' := hmdiv 1; rw [h1] at hd1'
          have hdiv1 : m ∣ 1 := by
            have := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hd1' 2) hd0
            simpa [show 2 * (d₁ + 2) - (2 * d₁ + 3) = 1 by omega] using this
          exact absurd (Nat.le_of_dvd (by omega) hdiv1) (by omega)
        · have hd1 := hd1_0 rfl
          simp only [specL, hd1, Nat.mul_zero, Nat.zero_add, Nat.one_mul, pow_one_l] at hpp
          obtain ⟨m, hm2, hmdiv⟩ := proper_power_count_dvd hpp
          have h0 : (([0, 1] : List (Fin 2)) ++ (([1, 0, 1] : List (Fin 2)) ^ (d₂ + 1))).count 0 = d₂ + 2 := by
            simp [count_pow_eq]
          have h1 : (([0, 1] : List (Fin 2)) ++ (([1, 0, 1] : List (Fin 2)) ^ (d₂ + 1))).count 1 = 2 * d₂ + 3 := by
            simp [count_pow_eq]; omega
          have hd0 := hmdiv 0; rw [h0] at hd0; have hd1' := hmdiv 1; rw [h1] at hd1'
          have hdiv1 : m ∣ 1 := by
            have := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hd0 2) hd1'
            simpa [show 2 * (d₂ + 2) - (2 * d₂ + 3) = 1 by omega] using this
          exact absurd (Nat.le_of_dvd (by omega) hdiv1) (by omega)
        · have hd1 := hd1_0 rfl
          simp only [specL, hd1, Nat.mul_zero, Nat.zero_add, Nat.one_mul, pow_one_l] at hpp
          obtain ⟨m, hm2, hmdiv⟩ := proper_power_count_dvd hpp
          have h0 : (([0, 1] : List (Fin 2)) ++ (([1] : List (Fin 2)) ^ (d₂ + 1))).count 0 = 1 := by
            simp [count_pow_eq]
          have hd0 := hmdiv 0; rw [h0] at hd0
          exact absurd (Nat.le_of_dvd (by omega) hd0) (by omega)
        · have hd1 := hd1_0 rfl
          simp only [specL, hd1, Nat.mul_zero, Nat.zero_add, Nat.one_mul, pow_one_l] at hpp
          obtain ⟨m, hm2, hmdiv⟩ := proper_power_count_dvd hpp
          have h0 : (([0, 1] : List (Fin 2)) ++ (([0, 0, 1] : List (Fin 2)) ^ (d₂ + 1))).count 0 = 2 * d₂ + 3 := by
            simp [count_pow_eq]; omega
          have h1 : (([0, 1] : List (Fin 2)) ++ (([0, 0, 1] : List (Fin 2)) ^ (d₂ + 1))).count 1 = d₂ + 2 := by
            simp [count_pow_eq]
          have hd0 := hmdiv 0; rw [h0] at hd0; have hd1' := hmdiv 1; rw [h1] at hd1'
          have hdiv1 : m ∣ 1 := by
            have := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hd1' 2) hd0
            simpa [show 2 * (d₂ + 2) - (2 * d₂ + 3) = 1 by omega] using this
          exact absurd (Nat.le_of_dvd (by omega) hdiv1) (by omega)
        · exact absurd rfl hne
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            refine ⟨fun h => ?_, hn3⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> exact absurd h (by decide)

private theorem valid_framesR : ∀ R : List (TokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | R100 | Z => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | O => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
      have htailt := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesR ((t₂, d₂) :: rest) hwint htailt
      have hne : t₁ ≠ t₂ := by
        cases rest <;> cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specR.word t₁ ++ specR.word t₂ ≠ specR.word t₂ ++ specR.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specR] at hne ⊢
      refine ⟨⟨by simp [specR], fun _ => hne, hm⟩, ⟨by simp [specR], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest <;> first | trivial | exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂ <;> simp only [specR, Nat.one_mul] at hpp
        · exact absurd rfl hne
        · rw [not_pp_yxx_x 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_yxx_y 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_x_yxx 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_y_yxx 1 0 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            refine ⟨fun h => ?_, hn3⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specR] at h

private theorem takeNonTwL_not_prefix_101 : ∀ (L : List (TokL × ℕ)),
    checkWordStackWindows guardSpec.winOkL L = true →
    ∀ k : ℕ, ¬ ([1, 0, 1] : List (Fin 2)) <+: takeNonTwPrefix specL .L101 L k
  | [], _, k => by rw [takeNonTw_nil]; intro ⟨_, h⟩; have := congrArg List.length h; simp at this
  | (t, d) :: rest, hwin, k => by
      cases k with
      | zero => rw [takeNonTw_stop_zero]; intro ⟨_, h⟩; have := congrArg List.length h; simp at this
      | succ k =>
          cases t with
          | L101 => rw [takeNonTw_stop specL .L101 ((.L101, d) :: rest) _ rfl]; intro ⟨_, h⟩; have := congrArg List.length h; simp at this
          | L001 =>
              rw [takeNonTw_step specL .L101 .L001 d rest k (by decide)]
              intro ⟨s, h⟩
              have hg := congrArg (fun l => l[0]?) h
              have hlt : 0 < ((specL.word .L001 ^ (specL.stride .L001 * d + specL.offset .L001)).take (k + 1)).length := by
                simp [specL, pow_len, List.length_take]
              rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt (by omega)] at hg
              simp only [specL, Nat.one_mul, pow_succ_l] at hg
              cases hg
          | L01 =>
              rw [takeNonTw_step specL .L101 .L01 d rest k (by decide)]
              intro ⟨s, h⟩
              have hg := congrArg (fun l => l[0]?) h
              have htake : (specL.word .L01 ^ (specL.stride .L01 * d + specL.offset .L01)).take (k + 1) =
                  if k = 0 then [0] else [0, 1] := by cases k <;> simp [specL, pow_one_l]
              rw [htake] at hg; cases k <;> simp at hg
          | L1 =>
              rw [takeNonTw_step specL .L101 .L1 d rest k (by decide)]
              have hs1 : (specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (k + 1) =
                  List.replicate (min (k + 1) (d + 1)) (1 : Fin 2) := by
                simp [specL, pow_replicate, List.take_replicate]
              rw [hs1]
              by_cases h1 : d + 1 ≥ 2
              · intro ⟨s, h⟩
                have hmin : min (k + 1) (d + 1) ≥ 2 := by
                  have hge : 3 ≤ min (k + 1) (d + 1) +
                      (takeNonTwPrefix specL .L101 rest (k + 1 - min (k + 1) (d + 1))).length := by
                    have hl := congrArg List.length h
                    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hl
                    omega
                  cases rest with
                  | nil => rw [takeNonTw_nil, List.length_nil] at hge; omega
                  | cons f2 r2 =>
                      cases k with
                      | zero => rw [show 0 + 1 - min (0 + 1) (d + 1) = 0 by omega, takeNonTw_stop_zero, List.length_nil] at hge; omega
                      | succ k' => simp only [Nat.min_def] at hge; split at hge <;> omega
                have hlen1 : 1 < (List.replicate (min (k + 1) (d + 1)) (1 : Fin 2)).length := by simp; omega
                have hg := congrArg (fun l => l[1]?) h
                rw [List.getElem?_append_left hlen1, List.getElem?_eq_getElem hlen1, List.getElem_replicate] at hg
                cases hg
              · have hd0 : d = 0 := by omega
                subst hd0
                rw [show min (k + 1) (0 + 1) = 1 by omega,
                  List.replicate_one, List.length_singleton,
                  show k + 1 - 1 = k by omega, List.singleton_append]
                intro ⟨s, h⟩
                cases rest with
                | nil => rw [takeNonTw_nil] at h; have := congrArg List.length h; simp at this
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | L101 => rw [takeNonTw_stop specL .L101 ((.L101, d2) :: r2) _ rfl] at h; have := congrArg List.length h; simp at this
                    | L1 | L01 => cases r2 <;> simp [checkWordStackWindows, guardSpec] at hwin
                    | L001 =>
                        cases k with
                        | zero => rw [takeNonTw_stop_zero] at h; have := congrArg List.length h; simp at this
                        | succ k' =>
                            cases k' with
                            | zero =>
                                rw [takeNonTw_step specL .L101 .L001 d2 r2 0 (by decide)] at h
                                simp [specL, pow_succ_l, List.take_succ_cons, List.take_zero, takeNonTw_stop_zero] at h
                            | succ k'' =>
                                rw [takeNonTw_step specL .L101 .L001 d2 r2 (k'' + 1) (by decide)] at h
                                have he := congrArg (fun l => l[2]?) h
                                have hlt : 1 < ((specL.word .L001 ^ (specL.stride .L001 * d2 + specL.offset .L001)).take (k'' + 1 + 1)).length := by
                                  simp [specL, pow_len, List.length_take]; omega
                                rw [List.getElem?_cons_succ, List.getElem?_append_left hlt,
                                  List.getElem?_take_of_lt (by omega)] at he
                                have h001 : (specL.word .L001 ^ (specL.stride .L001 * d2 + specL.offset .L001))[1]? = some 0 := by
                                  simp [specL, pow_succ_l]
                                rw [h001] at he; cases he

private theorem not_infix_1101_step {a b : List (Fin 2)}
    (ha_no11 : ∀ i, i + 1 < a.length → a[i]? = some 1 → a[i + 1]? ≠ some 1)
    (hb_np : ¬ ([1, 0, 1] : List (Fin 2)) <+: b)
    (hnb : ¬ ([1, 1, 0, 1] : List (Fin 2)) <:+: b) :
    ¬ ([1, 1, 0, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([1, 1, 0, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have h0 : (a ++ b)[p.length]? = some 1 := by
      rw [heq', List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [List.getElem?_append_left hp_lt] at h0
    by_cases hp1 : p.length + 1 < a.length
    · have h1 : (a ++ b)[p.length + 1]? = some 1 := by
        rw [heq', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
      rw [List.getElem?_append_left hp1] at h1
      exact ha_no11 p.length hp1 h0 h1
    · have hp_end : p.length + 1 = a.length := by omega
      have hdrop := congrArg (List.drop a.length) heq'
      rw [List.drop_left, List.drop_append, List.drop_of_length_le hp_lt.le, List.nil_append,
        show a.length - p.length = 1 by omega] at hdrop
      exact hb_np ⟨s, hdrop.symm⟩
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem not_infix_1101_of_1s_tail {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (1 : Fin 2))
    (hb : b = [] ∨ b = [0] ∨ ∃ b', b = 0 :: 0 :: b')
    (hnb : ¬ ([1, 1, 0, 1] : List (Fin 2)) <:+: b) :
    ¬ ([1, 1, 0, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([1, 1, 0, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hlen_ge : p.length + 4 ≤ (a ++ b).length := by have := congrArg List.length heq'; simp at this ⊢; omega
    by_cases hp2 : p.length + 2 < a.length
    · have hg := congrArg (fun l => l[p.length + 2]?) heq'
      rw [List.getElem?_append_left hp2, List.getElem?_eq_getElem hp2, ha _ (List.getElem_mem hp2),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
      cases hg
    · have hgap : a.length - p.length = 1 ∨ a.length - p.length = 2 := by omega
      rcases hb with rfl | rfl | ⟨b', rfl⟩
      · simp at hlen_ge; omega
      · simp at hlen_ge
        have hg := congrArg (fun l => l[a.length]?) heq'
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hg
        rw [List.getElem?_append_right (by omega)] at hg
        have : a.length - p.length = 1 := by omega
        rw [this] at hg; cases hg
      · rcases hgap with hg1 | hg2
        · have hg := congrArg (fun l => l[a.length]?) heq'
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_append_right (by omega), hg1] at hg
          cases hg
        · have hg := congrArg (fun l => l[a.length + 1]?) heq'
          rw [List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega,
            List.getElem?_append_right (by omega), show a.length + 1 - p.length = 3 by omega] at hg
          cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem takeNonTw_not_infix_wL : ∀ (L : List (TokL × ℕ)),
    checkWordStackWindows guardSpec.winOkL L = true →
    checkWordStackTail guardSpec.tailOkL L = true →
    ∀ k : ℕ, ¬ ([1, 1, 0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specL .L101 L k
  | [], _, _, k => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
  | (t, d) :: rest, hwin, htail, k => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin
      have ih : ∀ m : ℕ, ¬ ([1, 1, 0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specL .L101 rest m :=
        match rest with
        | [] => fun _ => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
        | f2 :: r2 => takeNonTw_not_infix_wL (f2 :: r2) hwint (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail)
      cases k with
      | zero => rw [takeNonTw_stop_zero]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
      | succ k =>
          cases t with
          | L101 => rw [takeNonTw_stop specL .L101 ((.L101, d) :: rest) _ rfl]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
          | L001 =>
              rw [takeNonTw_step specL .L101 .L001 d rest k (by decide)]
              apply not_infix_1101_step _ (takeNonTwL_not_prefix_101 rest hwint _) (ih _)
              intro i hi h0 h1
              have hspec : specL.word .L001 ^ (specL.stride .L001 * d + specL.offset .L001) = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) := by
                simp [specL]
              rw [hspec] at hi h0 h1
              simp only [List.length_take, pow_len, List.length_cons, List.length_nil] at hi
              rw [List.getElem?_take_of_lt (by omega)] at h0
              rw [List.getElem?_take_of_lt (by omega)] at h1
              rw [list_pow_getElem?_yyx 1 0 (d + 1) i (by omega)] at h0
              rw [list_pow_getElem?_yyx 1 0 (d + 1) (i + 1) (by omega)] at h1
              by_cases hm : i % 3 = 2
              · rw [if_neg (by omega : (i + 1) % 3 ≠ 2)] at h1; cases h1
              · rw [if_neg hm] at h0; cases h0
          | L01 =>
              have hd0 : d = 0 := by
                cases rest with
                | nil =>
                    simp only [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
                    exact decide_eq_true_eq.mp (by rw [← decide_tag_eq0]; exact htail)
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, d2⟩
                    have hb : decide ((tagWordStackCount d).1.val = 0) = true := by
                      cases r2 <;> cases t2 <;>
                        first | exact hwin | exact ((Bool.and_eq_true _ _).mp hwin).1 |
                          exact False.elim (Bool.false_ne_true hwin)
                    exact decide_eq_true_eq.mp (by rw [← decide_tag_eq0]; exact hb)
              subst hd0
              rw [takeNonTw_step specL .L101 .L01 0 rest k (by decide)]
              apply not_infix_1101_step _ (takeNonTwL_not_prefix_101 rest hwint _) (ih _)
              intro i hi h0 h1
              have hlen : ((specL.word .L01 ^ (specL.stride .L01 * 0 + specL.offset .L01)).take (k + 1)).length ≤ 2 := by
                simp [specL, pow_one_l, List.length_take]
              rcases (by omega : i = 0) with rfl
              simp only [specL, Nat.mul_zero, Nat.zero_add, pow_one_l] at h0
              rw [List.getElem?_take_of_lt (by omega)] at h0; cases h0
          | L1 =>
              rw [takeNonTw_step specL .L101 .L1 d rest k (by decide)]
              set ch := (specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (k + 1)
              have hch : ∀ z ∈ ch, z = (1 : Fin 2) := by
                intro z hz; have hzm := List.mem_of_mem_take hz
                rw [show specL.word .L1 = [1] from rfl, pow_replicate] at hzm
                exact (List.mem_replicate.mp hzm).2
              apply not_infix_1101_of_1s_tail hch _ (ih _)
              cases hrem : k + 1 - ch.length with
              | zero => exact Or.inl (takeNonTw_stop_zero _ _ _)
              | succ r =>
                  cases rest with
                  | nil => exact Or.inl (takeNonTw_nil _ _ _)
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L101 => exact Or.inl (takeNonTw_stop specL .L101 ((.L101, d2) :: r2) _ rfl)
                      | L1 | L01 => cases r2 <;> simp [checkWordStackWindows, guardSpec] at hwin
                      | L001 =>
                          cases r with
                          | zero =>
                              right; left
                              rw [takeNonTw_step specL .L101 .L001 d2 r2 0 (by decide)]
                              simp only [specL, Nat.one_mul, pow_succ_l, List.cons_append, List.nil_append,
                                List.take_succ_cons, List.take_zero, List.length_singleton, Nat.sub_self, takeNonTw_stop_zero]
                          | succ r' =>
                              right; right
                              rw [takeNonTw_step specL .L101 .L001 d2 r2 (r' + 1) (by decide)]
                              have htk : (specL.word .L001 ^ (specL.stride .L001 * d2 + specL.offset .L001)).take (r' + 1 + 1) =
                                  0 :: 0 :: (1 :: ([0, 0, 1] : List (Fin 2)) ^ d2).take r' := by
                                simp [specL, pow_succ_l, List.take_succ_cons]
                              rw [htk]
                              exact ⟨(1 :: ([0, 0, 1] ^ d2)).take r' ++ takeNonTwPrefix specL .L101 r2 (r' + 1 + 1 - (0 :: 0 :: (1 :: ([0, 0, 1] ^ d2)).take r').length), rfl⟩

private theorem not_infix_100_of_0s {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (0 : Fin 2)) (hnb : ¬ ([1, 0, 0] : List (Fin 2)) <:+: b) :
    ¬ ([1, 0, 0] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([1, 0, 0] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hg := congrArg (fun l => l[p.length]?) heq'
    rw [List.getElem?_append_left hp_lt, List.getElem?_eq_getElem hp_lt, ha _ (List.getElem_mem hp_lt),
      List.getElem?_append_right (le_refl _), Nat.sub_self] at hg
    cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem not_infix_100_of_1s_tail {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (1 : Fin 2))
    (hb : b = [] ∨ b = [0] ∨ ∃ b', b = 0 :: 1 :: b')
    (hnb : ¬ ([1, 0, 0] : List (Fin 2)) <:+: b) :
    ¬ ([1, 0, 0] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([1, 0, 0] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hlen_ge : p.length + 3 ≤ (a ++ b).length := by have := congrArg List.length heq'; simp at this ⊢; omega
    by_cases hp1 : p.length + 1 < a.length
    · have hg := congrArg (fun l => l[p.length + 1]?) heq'
      rw [List.getElem?_append_left hp1, List.getElem?_eq_getElem hp1, ha _ (List.getElem_mem hp1),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
      cases hg
    · have hp_end : p.length + 1 = a.length := by omega
      rcases hb with rfl | rfl | ⟨b', rfl⟩
      · simp at hlen_ge; omega
      · simp at hlen_ge; omega
      · have hg := congrArg (fun l => l[a.length + 1]?) heq'
        rw [List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega,
          List.getElem?_append_right (by omega), show a.length + 1 - p.length = 2 by omega] at hg
        cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem takeNonTw_not_infix_wR : ∀ (R : List (TokR × ℕ)),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    ∀ k : ℕ, ¬ ([1, 0, 0] : List (Fin 2)) <:+: takeNonTwPrefix specR .R100 R k
  | [], _, _, k => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
  | (t, d) :: rest, hwin, htail, k => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
      cases k with
      | zero => rw [takeNonTw_stop_zero]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
      | succ k =>
          cases t with
          | R100 => rw [takeNonTw_stop specR .R100 ((.R100, d) :: rest) _ rfl]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
          | Z =>
              rw [takeNonTw_step specR .R100 .Z d rest k (by decide)]
              apply not_infix_100_of_0s
              · intro z hz; have hzm := List.mem_of_mem_take hz
                rw [show specR.word .Z = [0] from rfl, pow_replicate] at hzm
                exact (List.mem_replicate.mp hzm).2
              · cases rest with
                | nil => rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
                | cons f2 r2 => exact takeNonTw_not_infix_wR (f2 :: r2) hwint (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail) _
          | O =>
              rw [takeNonTw_step specR .R100 .O d rest k (by decide)]
              set ch := (specR.word .O ^ (specR.stride .O * d + specR.offset .O)).take (k + 1)
              have hch : ∀ z ∈ ch, z = (1 : Fin 2) := by
                intro z hz; have hzm := List.mem_of_mem_take hz
                rw [show specR.word .O = [1] from rfl, pow_replicate] at hzm
                exact (List.mem_replicate.mp hzm).2
              have hnb : ¬ ([1, 0, 0] : List (Fin 2)) <:+: takeNonTwPrefix specR .R100 rest (k + 1 - ch.length) :=
                match rest with
                | [] => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
                | f2 :: r2 => takeNonTw_not_infix_wR (f2 :: r2) hwint (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail) _
              apply not_infix_100_of_1s_tail hch _ hnb
              cases hrem : k + 1 - ch.length with
              | zero => exact Or.inl (takeNonTw_stop_zero _ _ _)
              | succ r =>
                  cases rest with
                  | nil => exact Or.inl (takeNonTw_nil _ _ _)
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      have hwint2 := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
                      have htailt2 := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail
                      cases t2 with
                      | R100 => exact Or.inl (takeNonTw_stop specR .R100 ((.R100, d2) :: r2) _ rfl)
                      | O => cases r2 <;> simp [checkWordStackWindows, guardSpec] at hwin
                      | Z =>
                          have hd2_dec : decide ((tagWordStackCount d2).1.val = 0) = true := by
                            cases r2 with | nil => exact hwin | cons _ _ => exact ((Bool.and_eq_true _ _).mp hwin).1
                          have hd2 : d2 = 0 := decide_eq_true_eq.mp (by rw [← decide_tag_eq0 d2]; exact hd2_dec)
                          subst hd2
                          rw [takeNonTw_step specR .R100 .Z 0 r2 r (by decide)]
                          have hhd : (specR.word .Z ^ (specR.stride .Z * 0 + specR.offset .Z)).take (r + 1) = [0] := by
                            simp [specR, pow_one_l, List.take_succ_cons, List.take_nil]
                          rw [hhd]
                          have hsub : r + 1 - ([0] : List (Fin 2)).length = r := by simp
                          rw [hsub]
                          cases r with
                          | zero => right; left; simp [takeNonTw_stop_zero]
                          | succ r' =>
                              cases r2 with
                              | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htailt2
                              | cons f3 r3 =>
                                  rcases f3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | Z => cases r3 <;> simp [checkWordStackWindows, guardSpec] at hwint2
                                  | R100 => right; left; rw [takeNonTw_stop specR .R100 ((.R100, d3) :: r3) _ rfl]; simp
                                  | O =>
                                      right; right
                                      rw [takeNonTw_step specR .R100 .O d3 r3 r' (by decide)]
                                      have htk : (specR.word .O ^ (specR.stride .O * d3 + specR.offset .O)).take (r' + 1) =
                                          1 :: (([1] : List (Fin 2)) ^ d3).take r' := by
                                        simp [specR, pow_succ_l, List.take_succ_cons]
                                      rw [htk]
                                      exact ⟨(([1] : List (Fin 2)) ^ d3).take r' ++ takeNonTwPrefix specR .R100 r3 (r' + 1 - (1 :: (([1] : List (Fin 2)) ^ d3).take r').length), rfl⟩

private theorem coalesced_L_of_winL (L : List (TokL × ℕ))
    (hwin : checkWordStackWindows guardSpec.winOkL L = true)
    (htail : checkWordStackTail guardSpec.tailOkL L = true) :
    GuardedCoalescedWord specL .L101 L := by
  induction L with
  | nil => trivial
  | cons f rest ih =>
      have hcur : ¬ (specL.word .L101 ^ 2) <:+: takeNonTwPrefix specL .L101 (f :: rest) (3 * (specL.word .L101).length) := by
        intro ⟨p, s, heq⟩
        have hsq : specL.word .L101 ^ 2 = [1, 0] ++ ([1, 1, 0, 1] : List (Fin 2)) := rfl
        rw [hsq] at heq
        have heq' : (p ++ [1, 0]) ++ [1, 1, 0, 1] ++ s = takeNonTwPrefix specL .L101 (f :: rest) (3 * (specL.word .L101).length) := by
          simpa [List.append_assoc] using heq
        exact takeNonTw_not_infix_wL (f :: rest) hwin htail _ ⟨p ++ [1, 0], s, heq'⟩
      cases rest with
      | nil => exact ⟨hcur, trivial⟩
      | cons f2 r2 =>
          exact ⟨hcur, ih (OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin)
            (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail)⟩

private theorem coalesced_R_of_winR (R : List (TokR × ℕ))
    (hwin : checkWordStackWindows guardSpec.winOkR R = true)
    (htail : checkWordStackTail guardSpec.tailOkR R = true) :
    GuardedCoalescedWord specR .R100 R := by
  induction R with
  | nil => trivial
  | cons f rest ih =>
      have hcur : ¬ (specR.word .R100 ^ 2) <:+: takeNonTwPrefix specR .R100 (f :: rest) (3 * (specR.word .R100).length) := by
        intro ⟨p, s, heq⟩
        have hsq : specR.word .R100 ^ 2 = [1, 0, 0] ++ [1, 0, 0] := rfl
        rw [hsq] at heq
        have heq' : p ++ [1, 0, 0] ++ ([1, 0, 0] ++ s) = takeNonTwPrefix specR .R100 (f :: rest) (3 * (specR.word .R100).length) := by
          simpa [List.append_assoc] using heq
        exact takeNonTw_not_infix_wR (f :: rest) hwin htail _ ⟨p, [1, 0, 0] ++ s, heq'⟩
      cases rest with
      | nil => exact ⟨hcur, trivial⟩
      | cons f2 r2 =>
          exact ⟨hcur, ih (OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin)
            (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail)⟩

-- Section 4: Soundness Bridge & Sweep Family
private theorem guardedFrameBitLen_L_eq (f : TokL × ℕ) :
    guardedFrameBitLen specL f = recordBitLen PriorGuarded.specL (toPGTokL f.1, f.2) := by
  rcases f with ⟨t, d⟩; cases t <;> simp [guardedFrameBitLen, specL, recordBitLen, evalCounterRecord, PriorGuarded.specL, toPGTokL, pow_len]

private theorem guardedFrameBitLen_R_eq (f : TokR × ℕ) :
    guardedFrameBitLen specR f = recordBitLen PriorGuarded.specR (toPGTokR f.1, f.2) := by
  rcases f with ⟨t, d⟩; cases t <;> simp [guardedFrameBitLen, specR, recordBitLen, evalCounterRecord, PriorGuarded.specR, toPGTokR, pow_len]

private theorem guardedStackBitLen_L_eq (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L = stackRecordBitLen PriorGuarded.specL (toPGPairsL L) := by
  induction L with
  | nil => rfl
  | cons f rest ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsL, guardedFrameBitLen_L_eq, ih]

private theorem guardedStackBitLen_R_eq (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R = stackRecordBitLen PriorGuarded.specR (toPGPairsR R) := by
  induction R with
  | nil => rfl
  | cons f rest ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsR, guardedFrameBitLen_R_eq, ih]

private theorem toPGPairsL_append (u v : List (TokL × ℕ)) : toPGPairsL (u ++ v) = toPGPairsL u ++ toPGPairsL v := List.map_append
private theorem toPGPairsR_append (u v : List (TokR × ℕ)) : toPGPairsR (u ++ v) = toPGPairsR u ++ toPGPairsR v := List.map_append
private theorem toPGPairsL_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) : toPGPairsL ((t, d) :: rest) = (toPGTokL t, d) :: toPGPairsL rest := rfl
private theorem toPGPairsR_cons (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) : toPGPairsR ((t, d) :: rest) = (toPGTokR t, d) :: toPGPairsR rest := rfl

private theorem toPGPairsL_inj {u v : List (TokL × ℕ)} (h : toPGPairsL u = toPGPairsL v) : u = v := by
  have := congrArg ofPGPairsL h; simpa [of_toPGPairsL] using this

private theorem toPGPairsR_inj {u v : List (TokR × ℕ)} (h : toPGPairsR u = toPGPairsR v) : u = v := by
  have := congrArg ofPGPairsR h; simpa [of_toPGPairsR] using this

private theorem halfUpdate_L_of_prior {L L' : List (TokL × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specL (toPGPairsL L) (toPGPairsL L') rd wr peel) :
    HalfUpdate specL L L' rd wr peel := by
  rcases h with ⟨u, v, rest, hxs, hxs', hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hxs, hxs', hst, hrd, hwr, hp⟩
  · refine Or.inl ⟨ofPGPairsL u, ofPGPairsL v, ofPGPairsL rest, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, to_ofPGPairsL] using hxs
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, to_ofPGPairsL] using hxs'
    · simpa [guardedStackBitLen_L_eq, to_ofPGPairsL] using hrd
    · simpa [guardedStackBitLen_L_eq, to_ofPGPairsL] using hwr
  · refine Or.inr ⟨ofPGPairsL u, ofPGPairsL v, ofPGTokL t, d, d', ofPGPairsL rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, toPGPairsL_cons, to_ofPGPairsL, to_ofPGTokL] using hxs
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, toPGPairsL_cons, to_ofPGPairsL, to_ofPGTokL] using hxs'
    · have hs : specL.stride (ofPGTokL t) = PriorGuarded.specL.stride t := by cases t <;> rfl
      rwa [hs]
    · have hl : (specL.word (ofPGTokL t)).length = (PriorGuarded.specL.body t).length := by cases t <;> rfl
      have hs : specL.stride (ofPGTokL t) = PriorGuarded.specL.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_L_eq, to_ofPGPairsL, hl, hs] using hrd
    · have hl : (specL.word (ofPGTokL t)).length = (PriorGuarded.specL.body t).length := by cases t <;> rfl
      have hs : specL.stride (ofPGTokL t) = PriorGuarded.specL.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_L_eq, to_ofPGPairsL, hl, hs] using hwr

private theorem halfUpdate_R_of_prior {R R' : List (TokR × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specR (toPGPairsR R) (toPGPairsR R') rd wr peel) :
    HalfUpdate specR R R' rd wr peel := by
  rcases h with ⟨u, v, rest, hxs, hxs', hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hxs, hxs', hst, hrd, hwr, hp⟩
  · refine Or.inl ⟨ofPGPairsR u, ofPGPairsR v, ofPGPairsR rest, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, to_ofPGPairsR] using hxs
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, to_ofPGPairsR] using hxs'
    · simpa [guardedStackBitLen_R_eq, to_ofPGPairsR] using hrd
    · simpa [guardedStackBitLen_R_eq, to_ofPGPairsR] using hwr
  · refine Or.inr ⟨ofPGPairsR u, ofPGPairsR v, ofPGTokR t, d, d', ofPGPairsR rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, toPGPairsR_cons, to_ofPGPairsR, to_ofPGTokR] using hxs
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, toPGPairsR_cons, to_ofPGPairsR, to_ofPGTokR] using hxs'
    · have hs : specR.stride (ofPGTokR t) = PriorGuarded.specR.stride t := by cases t <;> rfl
      rwa [hs]
    · have hl : (specR.word (ofPGTokR t)).length = (PriorGuarded.specR.body t).length := by cases t <;> rfl
      have hs : specR.stride (ofPGTokR t) = PriorGuarded.specR.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_R_eq, to_ofPGPairsR, hl, hs] using hrd
    · have hl : (specR.word (ofPGTokR t)).length = (PriorGuarded.specR.body t).length := by cases t <;> rfl
      have hs : specR.stride (ofPGTokR t) = PriorGuarded.specR.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_R_eq, to_ofPGPairsR, hl, hs] using hwr

private theorem gsEffCushionL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = glcEffCushionLen (PriorGuarded.modePfxL (toPGMode m)) (toPGPairsL L) := by
  cases m <;> cases L <;> rfl

private theorem gsEffCushionR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = glcEffCushionLen (PriorGuarded.modePfxR (toPGMode m)) (toPGPairsR R) := by
  cases m <;> cases R <;> rfl

private theorem zero_pow_default_lb' : ∀ k : ℕ, (([0] : List (Fin 2)) ^ k) +> (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ_l, append_assoc_lb]
      simp only [ListBlank.append, zero_pow_default_lb' k, zero_cons_default_lb]

private theorem local_step_mAL_1 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{2}} r) 1 =
      some (l <{{2}} ((0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem local_step_mAL_L1 (d : ℕ) (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((([1] : List (Fin 2)) ^ (d + 1)) +> l) <{{2}} r) (d + 1) =
      some (l <{{2}} ((([0] : List (Fin 2)) ^ (d + 1)) +> r)) := by
  induction d generalizing r with
  | zero =>
      simp only [pow_one_l, Nat.zero_add, ListBlank.append]
      exact local_step_mAL_1 r l
  | succ d ih =>
      rw [pow_succ_l ([1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 := local_step_mAL_1 r ((([1] : List (Fin 2)) ^ (d + 1)) +> l)
      have h2 := ih ((0 : Fin 2) >> r)
      have hpow : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> r) =
          (([0] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [show (0 : Fin 2) >> r = [0] +> r from rfl, ← append_assoc_lb, ← pow_succ_right_l]
      rw [hpow] at h2
      have hm := ms_add h1 h2
      rwa [show 1 + (d + 1) = d + 1 + 1 by omega] at hm

private theorem step_sound_bridge
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true)
    (hs : stepStack s = some s') :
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
  have hv_pg : PriorGuarded.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hs_pg : PriorGuarded.stepMacro (toGLC s) = some (toGLC s') := by
    unfold stepStack at hs
    cases h : PriorGuarded.stepMacro (toGLC s) with
    | none => rw [h] at hs; simp at hs
    | some g => rw [h] at hs; simp only [Option.map_some, Option.some.injEq] at hs; rw [← hs, to_ofGLC]
  obtain ⟨hv'_pg, n, hscp, hms⟩ := PriorGuarded.guarded_list_counter_step_sound (toGLC s) (toGLC s') hv_pg hs_pg
  have hm_eq : ∀ m, PriorGuarded.isRightMode (toPGMode m) = modeIsRight m := fun m => by cases m <;> rfl
  refine ⟨(evalOneSidedValid_iff_prior s').mpr hv'_pg, n, ?_, ?_, ?_, ?_⟩
  · rcases hscp.1 with ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr, hnot, hsame, hpL, hpR⟩
    rw [gsEffCushionL_eq, gsEffCushionR_eq, gsEffCushionL_eq, gsEffCushionR_eq]
    simp only [PriorGuarded.sys, toGLC, hm_eq] at huL huR hnot hsame hpL hpR
    refine ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR,
      halfUpdate_L_of_prior huL, halfUpdate_R_of_prior huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hnot
    · intro heqm
      have hs0 := hsame heqm
      cases hr : modeIsRight s.mode
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hs0 ⊢
        simpa [toPGPairsR, List.map_eq_nil_iff, guardedStackBitLen_R_eq] using hs0
      · simp only [hr, ↓reduceIte] at hs0 ⊢
        simpa [toPGPairsL, List.map_eq_nil_iff, guardedStackBitLen_L_eq] using hs0
    · intro hp; simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hpL hp
    · intro hp; simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hpR hp
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.1 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩; cases q with
    | none => cases hmv
    | some q' => simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢; cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.2 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩; cases q with
    | none => cases hmv
    | some q' => simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢; cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms

theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true)
    (hs : stepStack s = some s') :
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
  have ⟨hv', n, hjblu, hdirL, hdirR, hms⟩ := step_sound_bridge s s' hv hs
  rcases s with ⟨m, L, R⟩
  cases m with
  | mCR | mDR => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
  | mAL =>
      cases L with
      | nil => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
      | cons f Lt =>
          rcases f with ⟨t, d⟩
          cases t with
          | L101 | L001 | L01 => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
          | L1 =>
              cases R with
              | cons _ _ => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
              | nil =>
                  have hs_rfl : s' = ⟨.mAL, Lt, []⟩ := by
                    have hstep : stepStack ⟨.mAL, (.L1, d) :: Lt, []⟩ = some ⟨.mAL, Lt, []⟩ := by
                      unfold stepStack
                      have hsm : PriorGuarded.stepMacro (toGLC ⟨.mAL, (.L1, d) :: Lt, []⟩) =
                          some ⟨.mAL, toPGPairsL Lt, []⟩ := rfl
                      rw [hsm]
                      change some (ofGLC ⟨.mAL, toPGPairsL Lt, []⟩) = some ⟨.mAL, Lt, []⟩
                      dsimp only [ofGLC, ofPGMode, ofPGPairsR, List.map_nil]
                      rw [of_toPGPairsL]; rfl
                    rw [hstep] at hs; exact (Option.some.inj hs).symm
                  subst hs_rfl
                  have hms_local := local_step_mAL_L1 d default (encGuardedHalf specL Lt)
                  have hlocal : (evalStackCfg ⟨.mAL, (.L1, d) :: Lt, []⟩) [target_tm]⊢^{d + 1}
                      evalStackCfg ⟨.mAL, Lt, []⟩ := by
                    simpa [evalStackCfg, encGuardedHalf_nil, encGuardedHalf_cons, specL, specR, zero_pow_default_lb'] using hms_local
                  have huL : HalfUpdate specL ((.L1, d) :: Lt) Lt (d + 1) 0 false := by
                    refine Or.inl ⟨[(.L1, d)], [], Lt, rfl, rfl, ?_, rfl, rfl⟩
                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                  have huR : HalfUpdate specR [] [] 0 0 false := Or.inl ⟨[], [], [], rfl, rfl, rfl, rfl, rfl⟩
                  have hc0L1 : gsEffCushionLen specL (modePfxL .mAL) ((.L1, d) :: Lt) = 0 := by
                    simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
                  have hc0L2 : gsEffCushionLen specL (modePfxL .mAL) Lt = 0 := by
                    simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
                  have hc0R1 : gsEffCushionLen specR (modePfxR .mAL) [] = 0 := by
                    simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
                  refine ⟨hv', d + 1, ?_, (fun h => by cases h), (fun _ h => by cases h), hlocal⟩
                  rw [hc0L1, hc0L2, hc0R1]
                  exact ⟨by omega, d + 1, 0, 0, 0, false, false, huL, huR,
                    by omega, by omega, by simp, (fun _ => ⟨Or.inr (le_refl _), rfl⟩),
                    (fun h => by cases h), (fun h => by cases h)⟩

private theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hv_pg : PriorGuarded.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hh_pg : PriorGuarded.stepMacro (toGLC s) = none := by
    unfold stepStack at hh; cases h : PriorGuarded.stepMacro (toGLC s) <;> simp [h] at hh ⊢
  obtain ⟨k_h, cfg_h, hk, hms, hnone⟩ := PriorGuarded.guarded_list_counter_halt_sound (toGLC s) hv_pg hh_pg
  exact ⟨k_h, cfg_h, hk, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms, by simpa [target_tm_eq_grd] using hnone⟩

-- Section 5: Depth, Sweep & Orbit Witnesses
private def altL : Bool → ℕ → List (TokL × ℕ)
  | _, 0 => []
  | false, n + 1 => (.L1, 0) :: altL true n
  | true, n + 1 => (.L001, 0) :: altL false n

private theorem altL_len (b : Bool) (n : ℕ) : (altL b n).length = n := by
  induction n generalizing b with | zero => rfl | succ n ih => cases b <;> simp [altL, ih]

private theorem winTailL_altL : ∀ (b : Bool) (n : ℕ),
    checkWordStackWindows guardSpec.winOkL (altL b n) = true ∧
    checkWordStackTail guardSpec.tailOkL (altL b n) = true
  | _, 0 => ⟨rfl, rfl⟩
  | b, n + 1 => by
      cases n with
      | zero => cases b <;> exact ⟨rfl, rfl⟩
      | succ m =>
          have ⟨hw, ht⟩ := winTailL_altL (!b) (m + 1)
          cases m with
          | zero => cases b <;> exact ⟨rfl, rfl⟩
          | succ k =>
              cases b <;>
                simp only [altL, Bool.not_false, Bool.not_true, checkWordStackWindows,
                  checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, Bool.true_and] at hw ht ⊢ <;>
                exact ⟨hw, ht⟩

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mAL, altL false D, []⟩
private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mAL, [(.L101, D)], []⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨(OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec (s_depth D)).mpr
    ⟨rfl, rfl, (winTailL_altL false D).1, rfl, (winTailL_altL false D).2, rfl, rfl⟩,
    by simp [s_depth, altL_len]⟩

private theorem encR_pushR100_nil (D : ℕ) :
    encGuardedHalf specR (ofPGPairsR (PriorGuarded.pushR100 D [])) =
      (([1, 0, 0] : List (Fin 2)) ^ (D + 1)) +> default := by
  cases D with
  | zero =>
      simp only [PriorGuarded.pushR100, ofPGPairsR, List.map_cons, List.map_nil, ofPGTokR,
        encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.mul_zero, Nat.zero_add, pow_one_l, ListBlank.append]
      rw [zero_cons_default_lb, zero_cons_default_lb]
  | succ k =>
      have heq : ofPGPairsR (PriorGuarded.pushR100 (k + 1) []) = [(.R100, k), (.O, 0)] := rfl
      rw [heq]
      simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.one_mul, Nat.mul_zero, Nat.zero_add, pow_one_l, ListBlank.append]
      have ho : ((1 : Fin 2) >> (default : ListBlank (Fin 2))) = ([1, 0, 0] : List (Fin 2)) +> default := by
        simp only [ListBlank.append, zero_cons_default_lb]
      rw [ho, ← append_assoc_lb, ← pow_succ_right_l]

private theorem s_sweep_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_sweep D) = true ∧
    ∃ s' n,
      stepStack (s_sweep D) = some s' ∧ D + 1 ≤ n ∧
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
      ((∃ u pfx rest, (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧ D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest, (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧ D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  let R' := ofPGPairsR (PriorGuarded.pushR100 D [])
  have hv : evalOneSidedValid guardSpec (s_sweep D) = true := by
    simp [evalOneSidedValid, guardSpec, s_sweep, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, evalOneSidedDfa]
  have hbitR : guardedStackBitLen specR R' = 3 * D + 1 := by
    cases D with
    | zero => rfl
    | succ k => dsimp [R']; simp [PriorGuarded.pushR100, ofPGPairsR, ofPGTokR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
  refine ⟨hv, ⟨.mAL, [], R'⟩, 5 * (D + 1), rfl, by omega, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
  · have hc0L : ∀ X : List (TokL × ℕ), gsEffCushionLen specL (modePfxL .mAL) X = 0 := fun _ => by simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
    have hc0R : ∀ X : List (TokR × ℕ), gsEffCushionLen specR (modePfxR .mAL) X = 0 := fun _ => by simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
    simp only [s_sweep, hc0L, hc0R, modeIsRight]
    refine ⟨by omega, 3 * (D + 1), 0, 0, 3 * D + 1, false, false, ?_, ?_,
      by omega, by omega, by simp, (fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]), rfl⟩),
      (fun h => by cases h), (fun h => by cases h)⟩
    · refine Or.inl ⟨[(.L101, D)], [], [], rfl, rfl, ?_, rfl, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    · exact Or.inl ⟨[], R', [], rfl, by simp, rfl, hbitR.symm, rfl⟩
  · have hms := PriorGuarded.step_mAL_L101 D default default
    rw [← target_tm_eq_grd] at hms
    rw [s_sweep, evalStackCfg, evalStackCfg]
    simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul, ListBlank.append_nil]
    rw [encR_pushR100_nil D]
    have hL : (([1, 0, 1] : List (Fin 2)) ^ (D + 1)) +> (default : ListBlank (Fin 2)) =
        (([1, 0, 1] : List (Fin 2)) ^ (D + 1)) +> (([1, 0, 1] : List (Fin 2)) ^ 0 +> default) := rfl
    simpa [encGuardedHalf_nil, encGuardedHalf_cons, specL, specR] using hms
  · refine Or.inl ⟨[(.L101, D)], [], [], rfl, rfl, ?_⟩
    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  have h := PriorGuarded.init_reaches_guarded_list_counter_system
  have hs₀ : PriorGuarded.evalListCounterCfg PriorGuarded.sys.start = evalStackCfg s₀ := by
    simp [evalStackCfg_eq_prior, s₀, toGLC, toPGMode, toPGPairsL, toPGPairsR, toPGTokL, toPGTokR]; rfl
  rwa [← target_tm_eq_grd, hs₀] at h

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists stepStack s₀ (n := 15) (pred := fun s =>
    decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 12 ∧ 2 ≤ s.L.length + s.R.length)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ (n := 52) (pred := fun s =>
    decide (24 ≤ guardedTotalBitLen specL specR s)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨15, 52, s1, s2, by decide, by decide, by decide, hs1, hs2, by omega, by omega, hp1.2.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide => 2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧ guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide => 2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧ guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have h1 := checkOrbitAt_exists stepStack s₀ (n := 26) (pred := fun s =>
    decide (2 ≤ s.L.length ∧ 14 ≤ guardedStackBitLen specL s.L ∧ guardedStackBitLen specL s.L ≤ 14)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ (n := 74) (pred := fun s =>
    decide (28 ≤ guardedStackBitLen specL s.L)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨26, 74, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, by omega, by omega⟩

private def checkWordSweepL (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.L, stepStack s with | (.L101, d) :: rest, some s' => decide (3 ≤ d ∧ s'.L == rest) | _, _ => false

private def checkWordSweepR (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.R, stepStack s with | (.R100, d) :: rest, some s' => decide (3 ≤ d ∧ s'.R == rest) | _, _ => false

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧ ∃ d rest, s_orbL.L = (.L101, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 166) (pred := checkWordSweepL) (by decide)
  cases hL : s.L with
  | nil => simp [checkWordSweepL, hL] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L1 | L001 | L01 => simp [checkWordSweepL, hL] at hchk
      | L101 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepL, hL, hst] at hchk
          | some s' =>
              simp only [checkWordSweepL, hL, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨166, s, s', by decide, hs, hst, d, rest, hL, hchk.1, (.L101, d), by rw [hL, hchk.2]⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧ ∃ d rest, s_orbR.R = (.R100, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 164) (pred := checkWordSweepR) (by decide)
  cases hR : s.R with
  | nil => simp [checkWordSweepR, hR] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | Z | O => simp [checkWordSweepR, hR] at hchk
      | R100 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepR, hR, hst] at hchk
          | some s' =>
              simp only [checkWordSweepR, hR, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨164, s, s', by decide, hs, hst, d, rest, hR, hchk.1, (.R100, d), by rw [hR, hchk.2]⟩

private theorem modes_visited_witness :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m; cases m with
  | mCR => obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 0) (pred := fun s => decide (s.mode = .mCR)) (by decide); exact ⟨0, s, by decide, hs, of_decide_eq_true hchk⟩
  | mAL => obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 1) (pred := fun s => decide (s.mode = .mAL)) (by decide); exact ⟨1, s, by decide, hs, of_decide_eq_true hchk⟩
  | mDR => obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 3) (pred := fun s => decide (s.mode = .mDR)) (by decide); exact ⟨3, s, by decide, hs, of_decide_eq_true hchk⟩

-- Section 6: Audits & Goal
private theorem audit_modes :
    ∃ modes : List StackMode, modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mCR, .mAL, .mDR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧ 1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧ 1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧ 2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧ 1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧ (specL.stride t = 0 → specL.offset t = 1) ∧ ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧ (2 ≤ (specL.word t).length → ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧ 1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧ (specR.stride t = 0 → specR.offset t = 1) ∧ ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧ (2 ≤ (specR.word t).length → ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) :=
  ⟨[.L101, .L1, .L001, .L01], [.R100, .Z, .O], by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by cases t <;> decide, fun t => by cases t <;> decide⟩

private theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m; cases m with
  | mCR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mAL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mDR => exact ⟨3, [1], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

private theorem audit_eval_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hv₁ : evalOneSidedValid guardSpec s₁ = true) (hv₂ : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  have heq_pg : PriorGuarded.evalListCounterCfg (toGLC s₁) = PriorGuarded.evalListCounterCfg (toGLC s₂) := by
    simpa [evalStackCfg_eq_prior] using heq
  have hglc := PriorGuarded.evalListCounterCfg_inj (toGLC s₁) (toGLC s₂)
    ((evalOneSidedValid_iff_prior s₁).mp hv₁) ((evalOneSidedValid_iff_prior s₂).mp hv₂) heq_pg
  have h := congrArg ofGLC hglc; simpa [of_toGLC] using h

private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L)
    | .rightSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  intro s hs n
  obtain ⟨ext, hne, hforb⟩ := PriorGuarded.left_truly_nowhere_dense (toGLC s) ((evalOneSidedValid_iff_prior s).mp hs) n
  exact ⟨ext, hne, fun s' hs' hcyl => hforb (toGLC s') ((evalOneSidedValid_iff_prior s').mp hs') (by simpa [encGuardedHalf_L_eq, toGLC, PriorGuarded.sys] using hcyl)⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ => ?_⟩; rcases s with ⟨m, _, _⟩; cases m <;> simp [evalStackCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L101, .R100,
    by decide, by decide, by decide,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specL] at h ⊢,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specR] at h ⊢,
    audit_modes, audit_toks, audit_valid_modes, audit_eval_inj, fun _ => Iff.rfl,
    fun s hv =>
      have hl := valid_framesL s.L (valid_implies_winL hv) (valid_implies_tailL hv)
      have hr := valid_framesR s.R (valid_implies_winR hv) (valid_implies_tailR hv)
      ⟨hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2.1, hr.2.2.1, hl.2.2.2.1, hr.2.2.2.1, hl.2.2.2.2.1, hr.2.2.2.2.1, hl.2.2.2.2.2, hr.2.2.2.2.2⟩,
    audit_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s hv => coalesced_L_of_winL s.L (valid_implies_winL hv) (valid_implies_tailL hv)⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s hv => coalesced_R_of_winR s.R (valid_implies_winR hv) (valid_implies_tailR hv)⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L_witness, orbit_word_sweep_R_witness, modes_visited_witness⟩⟩

end BusyBeaver.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH
