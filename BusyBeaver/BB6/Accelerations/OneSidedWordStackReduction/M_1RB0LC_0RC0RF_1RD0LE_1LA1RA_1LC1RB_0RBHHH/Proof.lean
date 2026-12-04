/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.PriorGuarded

/-!
# Busy Beaver Machine `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

-- Section 1: Explicit Data-Driven `OneSidedWordStack` System
inductive StackMode
  | mBR
  | mCR
  | mEL
  deriving DecidableEq, Repr

inductive TokL
  | L0111
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R0001
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0111 => [0, 1, 1, 1]
    | .L0    => [0]
    | .L1    => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0001 => [0, 0, 0, 1]
    | .R0    => [0]
    | .R1    => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mBR => true
  | .mCR => true
  | .mEL => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

def dfaSpecL : OneSidedWordStackDfa StackMode TokL TokR 4 where
  topDown := true
  seed := fun m _ _ => match m with | .mBR => 0 | _ => 1
  step := fun q (t, (_, ev)) =>
    match q with
    | ⟨0, _⟩ => match t with | .L0 => if ev then 3 else 2 | .L1 => 1 | .L0111 => 4
    | ⟨1, _⟩ => match t with | .L0 => if ev then 2 else 3 | _ => 1
    | ⟨2, _⟩ => match t with | .L1 => 1 | _ => 4
    | ⟨3, _⟩ => match t with | .L0111 => 1 | _ => 4
    | ⟨4, _⟩ => 4
  acc := fun _ qEnd => decide (qEnd = 1)

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 4 where
  headOkL
    | .mBR, [] => false
    | .mBR, (.L0111, _) :: _ => false
    | .mBR, (.L0, _) :: rest => !rest.isEmpty
    | .mCR, [] => false
    | .mCR, (.L1, _) :: _ => false
    | .mEL, (.L1, (d₁, _)) :: _ => decide (d₁.val ≤ 1)
    | _, _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.L1, (d₁, _)), (t₂, _), _ => decide (d₁.val ≤ 2) && (t₂ != .L1)
    | (.L0111, _), (t₂, _), _ => t₂ == .L0
    | (.L0, _), (.L1, (d₂, _)), _ => decide (d₂.val ≤ 1)
    | (.L0, _), (.L0111, _), _ => true
    | _, _, _ => false
  winOkR
    | (.R0, (d₁, _)), (.R1, _), _ => decide (d₁.val ≤ 1)
    | (t₁, _), (t₂, _), _ => t₁ != t₂
  tailOkL
    | (.L0, _) => false
    | (.L1, (d, _)) => decide (d.val ≤ 2)
    | (.L0111, _) => true
  tailOkR
    | (.R0, _) => false
    | _ => true
  dfa := .leftSide dfaSpecL

def toPGMode : StackMode → PriorGuarded.ListCounterMode
  | .mBR => .mBR
  | .mCR => .mCR
  | .mEL => .mEL

def ofPGMode : PriorGuarded.ListCounterMode → StackMode
  | .mBR => .mBR
  | .mCR => .mCR
  | .mEL => .mEL

def toPGTokL : TokL → PriorGuarded.TokL
  | .L0111 => .L0111
  | .L0    => .L0
  | .L1    => .L1

def ofPGTokL : PriorGuarded.TokL → TokL
  | .L0111 => .L0111
  | .L0    => .L0
  | .L1    => .L1

def toPGTokR : TokR → PriorGuarded.TokR
  | .R0001 => .R0001
  | .R0    => .R0
  | .R1    => .R1

def ofPGTokR : PriorGuarded.TokR → TokR
  | .R0001 => .R0001
  | .R0    => .R0
  | .R1    => .R1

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
  | .mBR => (encGuardedHalf specL s.L) {{1}}> (encGuardedHalf specR s.R)
  | .mCR => (encGuardedHalf specL s.L) {{2}}> (encGuardedHalf specR s.R)
  | .mEL => (encGuardedHalf specL s.L) <{{4}} (encGuardedHalf specR s.R)

def isFusePair (s : GuardedStackState StackMode TokL TokR)
    (g₁ : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) : Bool :=
  s.mode == .mBR &&
  (match s.R with | [(.R0001, _)] => true | _ => false) &&
  g₁.mode == .mCR &&
  (g₁.R == [(.R0, 0), (.R1, 0)])

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match PriorGuarded.stepMacro (toGLC s) with
  | none => none
  | some s₁ =>
      if isFusePair s s₁ then (PriorGuarded.stepMacro s₁).map ofGLC else some (ofGLC s₁)

private theorem isFusePair_spec {s : GuardedStackState StackMode TokL TokR}
    {g₁ : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR}
    (h : isFusePair s g₁ = true) :
    s.mode = .mBR ∧ (∃ d, s.R = [(.R0001, d)]) ∧ g₁.mode = .mCR ∧ g₁.R = [(.R0, 0), (.R1, 0)] := by
  simp only [isFusePair, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hm, hR⟩, hg1m⟩, hg1R⟩
  refine ⟨hm, ?_, hg1m, hg1R⟩
  cases hsR : s.R with
  | nil => simp [hsR] at hR
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> cases rest <;> simp [hsR] at hR ⊢

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s : GuardedStackState StackMode TokL TokR,
    evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], []⟩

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

private theorem list_pow_zero' {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
private theorem list_pow_one' {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
private theorem list_pow_succ' {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ (l ^ n) := rfl
private theorem list_pow_add' {α : Type*} (l : List α) (m n : ℕ) : l ^ (m + n) = (l ^ m) ++ (l ^ n) := pow_add_l l m n

private theorem not_infix_0111_of_0s_tail {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (0 : Fin 2))
    (hb : b = [] ∨ b = [1] ∨ b = [1, 1] ∨ (∃ b', b = 1 :: 0 :: b') ∨ (∃ b', b = 1 :: 1 :: 0 :: b'))
    (hnb : ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: b) :
    ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([0, 1, 1, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hlen_ge : p.length + 4 ≤ (a ++ b).length := by have := congrArg List.length heq'; simp at this ⊢; omega
    by_cases hp1 : p.length + 1 < a.length
    · have hg := congrArg (fun l => l[p.length + 1]?) heq'
      rw [List.getElem?_append_left hp1, List.getElem?_eq_getElem hp1, ha _ (List.getElem_mem hp1),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
      cases hg
    · have hgap : p.length + 1 = a.length := by omega
      rcases hb with rfl | rfl | rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
      · simp at hlen_ge; omega
      · simp at hlen_ge; omega
      · simp at hlen_ge; omega
      · have hg := congrArg (fun l => l[a.length + 1]?) heq'
        rw [List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega,
          List.getElem?_append_right (by omega), show a.length + 1 - p.length = 2 by omega] at hg
        cases hg
      · have hg := congrArg (fun l => l[a.length + 2]?) heq'
        rw [List.getElem?_append_right (by omega), show a.length + 2 - a.length = 2 by omega,
          List.getElem?_append_right (by omega), show a.length + 2 - p.length = 3 by omega] at hg
        cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem not_infix_0111_of_1s {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (1 : Fin 2)) (hnb : ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: b) :
    ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([0, 1, 1, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hg := congrArg (fun l => l[p.length]?) heq'
    rw [List.getElem?_append_left hp_lt, List.getElem?_eq_getElem hp_lt, ha _ (List.getElem_mem hp_lt),
      List.getElem?_append_right (le_refl _), Nat.sub_self] at hg
    cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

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

private theorem checkWinTailR_eq : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows guardSpec.winOkR R && checkWordStackTail guardSpec.tailOkR R) =
      PriorGuarded.validB (toPGPairsR R)
  | [] => rfl
  | [(t, d)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;>
            simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsR, toPGTokR,
              List.map, PriorGuarded.validB, decide_tag_le1] <;> rfl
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
          · have hw : checkWordStackWindows guardSpec.winOkR ((.R0, d₁) :: (.R1, d₂) :: (t₃, d₃) :: rest₃) =
                (decide ((tagWordStackCount d₁).1.val ≤ 1) && checkWordStackWindows guardSpec.winOkR ((.R1, d₂) :: (t₃, d₃) :: rest₃)) := rfl
            rw [hw, htail, Bool.and_assoc, ih, decide_tag_le1]; rfl
          · exact ih
          · exact ih
          · rfl

private def dfaStepL (q : Fin 5) (f : TokL × ℕ) : Fin 5 :=
  let (t, d) := f
  let ev := (tagWordStackCount d).2
  match q with
  | ⟨0, _⟩ => match t with | .L0 => if ev then 3 else 2 | .L1 => 1 | .L0111 => 4
  | ⟨1, _⟩ => match t with | .L0 => if ev then 2 else 3 | _ => 1
  | ⟨2, _⟩ => match t with | .L1 => 1 | _ => 4
  | ⟨3, _⟩ => match t with | .L0111 => 1 | _ => 4
  | ⟨4, _⟩ => 4

private theorem foldl_dfaStepL_4 : ∀ L : List (TokL × ℕ), L.foldl dfaStepL 4 = 4
  | [] => rfl
  | f :: rest => by simp only [List.foldl_cons]; exact foldl_dfaStepL_4 rest

private theorem foldl_dfaStepL_23 : ∀ (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)),
    ((t, d) :: rest).foldl dfaStepL 2 = (if t == .L1 then rest.foldl dfaStepL 1 else 4) ∧
    ((t, d) :: rest).foldl dfaStepL 3 = (if t == .L0111 then rest.foldl dfaStepL 1 else 4)
  | .L1, _, rest => ⟨rfl, foldl_dfaStepL_4 rest⟩
  | .L0111, _, rest => ⟨foldl_dfaStepL_4 rest, rfl⟩
  | .L0, _, rest => ⟨foldl_dfaStepL_4 rest, foldl_dfaStepL_4 rest⟩

private theorem priorValidA_tail_step (t₁ t₂ : PriorGuarded.TokL) (d₁ d₂ : ℕ) (rest : List (PriorGuarded.TokL × ℕ)) :
    PriorGuarded.validA_tail ((t₁, d₁) :: (t₂, d₂) :: rest) =
      match t₁, t₂ with
      | .L0111, .L0 => PriorGuarded.validA_tail ((.L0, d₂) :: rest)
      | .L0, .L0111 => decide (d₁ % 2 = 1) && PriorGuarded.validA_tail ((.L0111, d₂) :: rest)
      | .L0, .L1 => (decide (d₂ ≤ 1) && decide (d₁ % 2 = 0)) && PriorGuarded.validA_tail ((.L1, d₂) :: rest)
      | .L1, .L0111 => decide (d₁ ≤ 2) && PriorGuarded.validA_tail ((.L0111, d₂) :: rest)
      | .L1, .L0 => decide (d₁ ≤ 2) && PriorGuarded.validA_tail ((.L0, d₂) :: rest)
      | _, _ => false := by
  cases t₁ <;> cases t₂ <;> simp [PriorGuarded.validA_tail]

private theorem dfa_tailL_eq : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L &&
      decide (L.foldl dfaStepL 1 = 1)) = PriorGuarded.validA_tail (toPGPairsL L)
  | [] => rfl
  | [(t, d)] => by
      cases t with
      | L0 => simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsL, toPGTokL, PriorGuarded.validA_tail, dfaStepL]
      | L1 =>
          simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsL, toPGTokL, List.map,
            PriorGuarded.validA_tail, dfaStepL, List.foldl_cons, List.foldl_nil, decide_true, Bool.true_and, Bool.and_true]
          exact decide_tag_le2 d
      | L0111 => rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := dfa_tailL_eq ((t₂, d₂) :: rest)
      have ⟨h2, h3⟩ := foldl_dfaStepL_23 t₂ d₂ rest
      have htail : checkWordStackTail guardSpec.tailOkL ((t₁, d₁) :: (t₂, d₂) :: rest) =
          checkWordStackTail guardSpec.tailOkL ((t₂, d₂) :: rest) := rfl
      have hwin_c : ∀ a b, checkWordStackWindows guardSpec.winOkL ((a, d₁) :: (b, d₂) :: rest) =
          (guardSpec.winOkL (a, tagWordStackCount d₁) (b, tagWordStackCount d₂) (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) &&
           checkWordStackWindows guardSpec.winOkL ((b, d₂) :: rest)) := by
        intro a b; cases rest <;> cases a <;> cases b <;> simp [checkWordStackWindows, List.head?]
      cases t₁
      · -- L0111
        rw [show toPGPairsL ((.L0111, d₁) :: (t₂, d₂) :: rest) = (.L0111, d₁) :: (toPGTokL t₂, d₂) :: toPGPairsL rest from rfl]
        cases t₂ <;> (dsimp only [toPGTokL]; rw [priorValidA_tail_step]; dsimp only)
        · rw [hwin_c .L0111 .L0111]; cases rest <;> simp [guardSpec]
        · rw [hwin_c .L0111 .L0]
          have hw : guardSpec.winOkL (.L0111, tagWordStackCount d₁) (.L0, tagWordStackCount d₂) (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = true := by cases rest <;> rfl
          rw [hw, Bool.true_and, htail]
          have hfl : ((.L0111, d₁) :: (.L0, d₂) :: rest).foldl dfaStepL 1 = ((.L0, d₂) :: rest).foldl dfaStepL 1 := rfl
          rw [hfl]; simpa [toPGPairsL, toPGTokL] using ih
        · rw [hwin_c .L0111 .L1]; cases rest <;> simp [guardSpec]
      · -- L0
        rw [show toPGPairsL ((.L0, d₁) :: (t₂, d₂) :: rest) = (.L0, d₁) :: (toPGTokL t₂, d₂) :: toPGPairsL rest from rfl]
        cases t₂ <;> (dsimp only [toPGTokL]; rw [priorValidA_tail_step]; dsimp only)
        · rw [hwin_c .L0 .L0111]
          have hw : guardSpec.winOkL (.L0, tagWordStackCount d₁) (.L0111, tagWordStackCount d₂) (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = true := by cases rest <;> rfl
          rw [hw, Bool.true_and, htail]
          have hev : (tagWordStackCount d₁).2 = decide (d₁ % 2 = 0) := rfl
          by_cases hm : d₁ % 2 = 0
          · have hmf : decide (d₁ % 2 = 1) = false := decide_eq_false (by omega)
            have hmt : decide (d₁ % 2 = 0) = true := decide_eq_true hm
            simp only [hmf, Bool.false_and]
            have hf : ((.L0, d₁) :: (.L0111, d₂) :: rest).foldl dfaStepL 1 = ((.L0111, d₂) :: rest).foldl dfaStepL 2 := by
              simp [List.foldl_cons, dfaStepL, hev, hmt]
            rw [hf, h2]; simp
          · have hm1 : d₁ % 2 = 1 := by omega
            have hmt : decide (d₁ % 2 = 1) = true := decide_eq_true hm1
            have hmf : decide (d₁ % 2 = 0) = false := decide_eq_false hm
            simp only [hmt, Bool.true_and]
            have hf : ((.L0, d₁) :: (.L0111, d₂) :: rest).foldl dfaStepL 1 = ((.L0111, d₂) :: rest).foldl dfaStepL 3 := by
              simp [List.foldl_cons, dfaStepL, hev, hmf]
            rw [hf, h3]; simp only [beq_self_eq_true, ↓reduceIte]
            have h1step : ((.L0111, d₂) :: rest).foldl dfaStepL 1 = rest.foldl dfaStepL 1 := rfl
            rw [← h1step]; simpa [toPGPairsL, toPGTokL] using ih
        · rw [hwin_c .L0 .L0]; cases rest <;> simp [guardSpec]
        · rw [hwin_c .L0 .L1]
          have hw : guardSpec.winOkL (.L0, tagWordStackCount d₁) (.L1, tagWordStackCount d₂) (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = decide ((tagWordStackCount d₂).1.val ≤ 1) := by cases rest <;> rfl
          rw [hw, decide_tag_le1, htail]
          have hev : (tagWordStackCount d₁).2 = decide (d₁ % 2 = 0) := rfl
          by_cases hm : d₁ % 2 = 0
          · have hm_t : decide (d₁ % 2 = 0) = true := decide_eq_true hm
            have hf : ((.L0, d₁) :: (.L1, d₂) :: rest).foldl dfaStepL 1 = ((.L1, d₂) :: rest).foldl dfaStepL 2 := by
              simp [List.foldl_cons, dfaStepL, hev, hm_t]
            rw [hf, h2]; simp only [beq_self_eq_true, ↓reduceIte]
            have h1step : ((.L1, d₂) :: rest).foldl dfaStepL 1 = rest.foldl dfaStepL 1 := rfl
            rw [← h1step]
            have ih' : (checkWordStackWindows guardSpec.winOkL ((.L1, d₂) :: rest) && checkWordStackTail guardSpec.tailOkL ((.L1, d₂) :: rest) && decide (((.L1, d₂) :: rest).foldl dfaStepL 1 = 1)) = PriorGuarded.validA_tail ((.L1, d₂) :: toPGPairsL rest) := by
              simpa [toPGPairsL, toPGTokL] using ih
            rw [← ih']; simp only [Bool.and_assoc, hm_t, Bool.and_true]
          · have hm_f : decide (d₁ % 2 = 0) = false := decide_eq_false hm
            have hf : ((.L0, d₁) :: (.L1, d₂) :: rest).foldl dfaStepL 1 = ((.L1, d₂) :: rest).foldl dfaStepL 3 := by
              simp [List.foldl_cons, dfaStepL, hev, hm_f]
            rw [hf, h3]; simp [hm_f]
      · -- L1
        rw [show toPGPairsL ((.L1, d₁) :: (t₂, d₂) :: rest) = (.L1, d₁) :: (toPGTokL t₂, d₂) :: toPGPairsL rest from rfl]
        cases t₂ <;> (dsimp only [toPGTokL]; rw [priorValidA_tail_step]; dsimp only)
        · rw [hwin_c .L1 .L0111]
          have hw : guardSpec.winOkL (.L1, tagWordStackCount d₁) (.L0111, tagWordStackCount d₂) (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = decide ((tagWordStackCount d₁).1.val ≤ 2) := by cases rest <;> simp [guardSpec]
          rw [hw, decide_tag_le2, htail]
          have hfl : ((.L1, d₁) :: (.L0111, d₂) :: rest).foldl dfaStepL 1 = ((.L0111, d₂) :: rest).foldl dfaStepL 1 := rfl
          rw [hfl]
          have ih' : (checkWordStackWindows guardSpec.winOkL ((.L0111, d₂) :: rest) && checkWordStackTail guardSpec.tailOkL ((.L0111, d₂) :: rest) && decide (((.L0111, d₂) :: rest).foldl dfaStepL 1 = 1)) = PriorGuarded.validA_tail ((.L0111, d₂) :: toPGPairsL rest) := by
            simpa [toPGPairsL, toPGTokL] using ih
          rw [← ih']; simp [Bool.and_assoc]
        · rw [hwin_c .L1 .L0]
          have hw : guardSpec.winOkL (.L1, tagWordStackCount d₁) (.L0, tagWordStackCount d₂) (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = decide ((tagWordStackCount d₁).1.val ≤ 2) := by cases rest <;> simp [guardSpec]
          rw [hw, decide_tag_le2, htail]
          have hfl : ((.L1, d₁) :: (.L0, d₂) :: rest).foldl dfaStepL 1 = ((.L0, d₂) :: rest).foldl dfaStepL 1 := rfl
          rw [hfl]
          have ih' : (checkWordStackWindows guardSpec.winOkL ((.L0, d₂) :: rest) && checkWordStackTail guardSpec.tailOkL ((.L0, d₂) :: rest) && decide (((.L0, d₂) :: rest).foldl dfaStepL 1 = 1)) = PriorGuarded.validA_tail ((.L0, d₂) :: toPGPairsL rest) := by
            simpa [toPGPairsL, toPGTokL] using ih
          rw [← ih']; simp [Bool.and_assoc]
        · rw [hwin_c .L1 .L1]; cases rest <;> simp [guardSpec]

private theorem dfa_evalL_eq (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (guardSpec.headOkL m ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) &&
     checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L &&
     evalOneSidedDfa dfaSpecL m L R) =
    PriorGuarded.validA_mode (toPGMode m) (toPGPairsL L) := by
  have hdf : ∀ q (xs : List (TokL × ℕ)),
      xs.foldl (fun q f => dfaSpecL.step q (f.1, tagWordStackCount f.2)) q =
      xs.foldl dfaStepL q := by
    intro q xs; induction xs generalizing q with
    | nil => rfl
    | cons f rs ih =>
        rcases f with ⟨t, d⟩; simp only [List.foldl_cons]
        have h1 : dfaSpecL.step q (t, tagWordStackCount d) = dfaStepL q (t, d) := by
          rcases q with ⟨⟨_|_|_|_|_|_⟩, hq⟩ <;> rfl
        rw [h1]; exact ih _
  have heval : evalOneSidedDfa dfaSpecL m L R =
      decide (L.foldl dfaStepL (match m with | .mBR => 0 | _ => 1) = 1) := by
    unfold evalOneSidedDfa; dsimp only; rw [hdf]; rfl
  rw [heval]
  cases m with
  | mCR =>
      dsimp only
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => rfl
          | L0111 =>
              have hh : guardSpec.headOkL .mCR (((.L0111, d) :: rest).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = true := by
                cases rest <;> rfl
              rw [hh, Bool.true_and]
              change (_ && _ && decide (((.L0111, d) :: rest).foldl dfaStepL 1 = 1)) = _
              rw [dfa_tailL_eq ((.L0111, d) :: rest)]; rfl
          | L0 =>
              have hh : guardSpec.headOkL .mCR (((.L0, d) :: rest).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = true := by
                cases rest <;> rfl
              rw [hh, Bool.true_and]
              change (_ && _ && decide (((.L0, d) :: rest).foldl dfaStepL 1 = 1)) = _
              rw [dfa_tailL_eq ((.L0, d) :: rest)]; rfl
  | mEL =>
      dsimp only
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0111 =>
              have hh : guardSpec.headOkL .mEL (((.L0111, d) :: rest).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = true := by
                cases rest <;> rfl
              rw [hh, Bool.true_and]
              change (_ && _ && decide (((.L0111, d) :: rest).foldl dfaStepL 1 = 1)) = _
              rw [dfa_tailL_eq ((.L0111, d) :: rest)]; rfl
          | L0 =>
              have hh : guardSpec.headOkL .mEL (((.L0, d) :: rest).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = true := by
                cases rest <;> rfl
              rw [hh, Bool.true_and]
              change (_ && _ && decide (((.L0, d) :: rest).foldl dfaStepL 1 = 1)) = _
              rw [dfa_tailL_eq ((.L0, d) :: rest)]; rfl
          | L1 =>
              have hh : guardSpec.headOkL .mEL (((.L1, d) :: rest).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = decide (d ≤ 1) := by
                cases rest <;> simp [guardSpec, decide_tag_le1]
              rw [hh]
              have hdt := dfa_tailL_eq ((.L1, d) :: rest)
              change (decide (d ≤ 1) && checkWordStackWindows guardSpec.winOkL ((.L1, d) :: rest) &&
                checkWordStackTail guardSpec.tailOkL ((.L1, d) :: rest) &&
                decide (((.L1, d) :: rest).foldl dfaStepL 1 = 1)) = _
              simp only [Bool.and_assoc] at hdt ⊢
              rw [hdt]; rfl
  | mBR =>
      dsimp only
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0111 => rfl
          | L1 =>
              have hh : guardSpec.headOkL .mBR (((.L1, d) :: rest).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = true := by
                cases rest <;> rfl
              have hf0 : ((.L1, d) :: rest).foldl dfaStepL 0 = ((.L1, d) :: rest).foldl dfaStepL 1 := rfl
              rw [hh, Bool.true_and, hf0]
              rw [dfa_tailL_eq ((.L1, d) :: rest)]; rfl
          | L0 =>
              cases rest with
              | nil => rfl
              | cons f₂ r₂ =>
                  rcases f₂ with ⟨t₂, d₂⟩
                  have ⟨h2, h3⟩ := foldl_dfaStepL_23 t₂ d₂ r₂
                  have hev : (tagWordStackCount d).2 = decide (d % 2 = 0) := rfl
                  have hh : guardSpec.headOkL .mBR (((.L0, d) :: (t₂, d₂) :: r₂).take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = true := by
                    cases r₂ <;> rfl
                  have htail : checkWordStackTail guardSpec.tailOkL ((.L0, d) :: (t₂, d₂) :: r₂) =
                      checkWordStackTail guardSpec.tailOkL ((t₂, d₂) :: r₂) := rfl
                  have hwin : checkWordStackWindows guardSpec.winOkL ((.L0, d) :: (t₂, d₂) :: r₂) =
                      (guardSpec.winOkL (.L0, tagWordStackCount d) (t₂, tagWordStackCount d₂) (r₂.head?.map fun f => (f.1, tagWordStackCount f.2)) &&
                       checkWordStackWindows guardSpec.winOkL ((t₂, d₂) :: r₂)) := by cases r₂ <;> simp [checkWordStackWindows, List.head?]
                  rw [hh, Bool.true_and, hwin, htail]
                  cases t₂ with
                  | L0 =>
                      have : guardSpec.winOkL (.L0, tagWordStackCount d) (.L0, tagWordStackCount d₂) (r₂.head?.map fun f => (f.1, tagWordStackCount f.2)) = false := by cases r₂ <;> rfl
                      rw [this]; rfl
                  | L1 =>
                      have hw : guardSpec.winOkL (.L0, tagWordStackCount d) (.L1, tagWordStackCount d₂) (r₂.head?.map fun f => (f.1, tagWordStackCount f.2)) = decide (d₂ ≤ 1) := by
                        cases r₂ <;> simp [guardSpec, decide_tag_le1]
                      rw [hw]
                      by_cases hm : d % 2 = 0
                      · have hmt : decide (d % 2 = 0) = true := decide_eq_true hm
                        have hmf : decide (d % 2 = 1) = false := decide_eq_false (by omega)
                        have hfl : ((.L0, d) :: (.L1, d₂) :: r₂).foldl dfaStepL 0 = ((.L1, d₂) :: r₂).foldl dfaStepL 3 := by
                          simp [List.foldl_cons, dfaStepL, hev, hmt]
                        rw [hfl, h3]; dsimp only [toPGMode, toPGPairsL, toPGTokL, List.map, PriorGuarded.validA_mode]; simp [hmf]
                      · have hmf : decide (d % 2 = 0) = false := decide_eq_false hm
                        have hmt : decide (d % 2 = 1) = true := decide_eq_true (by omega)
                        have hfl : ((.L0, d) :: (.L1, d₂) :: r₂).foldl dfaStepL 0 = ((.L1, d₂) :: r₂).foldl dfaStepL 2 := by
                          simp [List.foldl_cons, dfaStepL, hev, hmf]
                        rw [hfl, h2]
                        have h1s : ((.L1, d₂) :: r₂).foldl dfaStepL 1 = r₂.foldl dfaStepL 1 := rfl
                        have ih' := dfa_tailL_eq ((.L1, d₂) :: r₂)
                        simp only [toPGPairsL, toPGTokL, List.map] at ih'
                        simp only [beq_self_eq_true, ↓reduceIte]; rw [← h1s]
                        simp only [Bool.and_assoc] at ih' ⊢
                        rw [ih']; dsimp only [toPGMode, toPGPairsL, toPGTokL, List.map, PriorGuarded.validA_mode]; rw [hmt]; simp only [Bool.and_true]
                  | L0111 =>
                      have hw : guardSpec.winOkL (.L0, tagWordStackCount d) (.L0111, tagWordStackCount d₂) (r₂.head?.map fun f => (f.1, tagWordStackCount f.2)) = true := by cases r₂ <;> rfl
                      rw [hw, Bool.true_and]
                      by_cases hm : d % 2 = 0
                      · have hmt : decide (d % 2 = 0) = true := decide_eq_true hm
                        have hfl : ((.L0, d) :: (.L0111, d₂) :: r₂).foldl dfaStepL 0 = ((.L0111, d₂) :: r₂).foldl dfaStepL 3 := by
                          simp [List.foldl_cons, dfaStepL, hev, hmt]
                        rw [hfl, h3]
                        have h1s : ((.L0111, d₂) :: r₂).foldl dfaStepL 1 = r₂.foldl dfaStepL 1 := rfl
                        have ih' := dfa_tailL_eq ((.L0111, d₂) :: r₂)
                        simp only [toPGPairsL, toPGTokL, List.map] at ih'
                        simp only [beq_self_eq_true, ↓reduceIte]; rw [← h1s]
                        simp only [Bool.and_assoc] at ih' ⊢
                        rw [ih']; dsimp only [toPGMode, toPGPairsL, toPGTokL, List.map, PriorGuarded.validA_mode]; rw [hmt]; simp only [Bool.true_and]
                      · have hmf : decide (d % 2 = 0) = false := decide_eq_false hm
                        have hfl : ((.L0, d) :: (.L0111, d₂) :: r₂).foldl dfaStepL 0 = ((.L0111, d₂) :: r₂).foldl dfaStepL 2 := by
                          simp [List.foldl_cons, dfaStepL, hev, hmf]
                        rw [hfl, h2]; dsimp only [toPGMode, toPGPairsL, toPGTokL, List.map, PriorGuarded.validA_mode]; simp [hmf]

private theorem headOkR_true (m : StackMode) (h : List (TokR × WordStackCountTag)) :
    guardSpec.headOkR m h = true := rfl

private theorem evalOneSidedValid_iff_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ PriorGuarded.validState (toGLC s) = true := by
  have h1 := OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s
  have hL := dfa_evalL_eq s.mode s.L s.R
  have hR := checkWinTailR_eq s.R
  have hhR := headOkR_true s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2))
  rw [h1, hhR]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ evalOneSidedDfa dfaSpecL s.mode s.L s.R = true) ↔ _
  simp only [PriorGuarded.validState, toGLC]
  rw [← hL, ← hR]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hhL, _, hwinL, hwinR, htailL, htailR, hdfa⟩
    exact ⟨⟨⟨⟨hhL, hwinL⟩, htailL⟩, hdfa⟩, ⟨hwinR, htailR⟩⟩
  · rintro ⟨⟨⟨⟨hhL, hwinL⟩, htailL⟩, hdfa⟩, ⟨hwinR, htailR⟩⟩
    exact ⟨hhL, trivial, hwinL, hwinR, htailL, htailR, hdfa⟩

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

private theorem list_pow_getElem_xxxy (x y : Fin 2) (m i : ℕ) (hi : i < 4 * m) :
    (([x, x, x, y] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 4 = 3 then y else x := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · have hi' : i < 4 * m := by omega
        change (([x, x, x, y] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 4) % 4 = 3 then y else x
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_xxxy (x y : Fin 2) (m i : ℕ) (hi : i < 4 * m) :
    (([x, x, x, y] : List (Fin 2)) ^ m)[i]? = some (if i % 4 = 3 then y else x) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_xxxy x y m i hi]

private theorem not_pp_xxxy_x (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, x, y] : List (Fin 2)) ^ a).length = 4 * a := pow_len _ _
  have hlenB : (([x] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).length = 4 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpb : p ≤ b
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (4 * a - 1) + p < _)
    rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxxy x y a (4 * a - 1) (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit x b _ (by omega),
      if_pos (by omega : (4 * a - 1) % 4 = 3)] at heq
    exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (4 * a - 1 - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_xxxy x y a (4 * a - 1 - p) (by omega),
      list_pow_getElem?_xxxy x y a (4 * a - 1) (by omega),
      if_pos (by omega : (4 * a - 1) % 4 = 3)] at heq1
    have hp4 : p % 4 = 0 := by
      by_contra hmod; rw [if_neg (by omega : (4 * a - 1 - p) % 4 ≠ 3)] at heq1; exact hne (Option.some.inj heq1)
    have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit x b _ (by omega),
      get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxxy x y a (p - 1) (by omega),
      if_pos (by omega : (p - 1) % 4 = 3)] at heq2
    exact hne (Option.some.inj heq2)

private theorem not_pp_xxxy_y (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, x, y] : List (Fin 2)) ^ a).length = 4 * a := pow_len _ _
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x, x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = 4 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hp2le : p ≤ 2
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_xxxy x y a (3 - p) (by omega),
      list_pow_getElem?_xxxy x y a 3 (by omega),
      if_neg (by omega : (3 - p) % 4 ≠ 3), if_pos rfl] at heq
    exact hne (Option.some.inj heq)
  · by_cases hpa : 4 * a ≤ p
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxxy x y a 0 (by omega),
        get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b _ (by rw [hlen] at hp2; omega),
        if_neg (by omega : 0 % 4 ≠ 3)] at heq
      exact hne (Option.some.inj heq)
    · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b _ (by omega),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxxy x y a (p - 1) (by omega)] at heq1
      have hp4 : p % 4 = 0 := by
        by_contra hnm; rw [if_neg (by omega : (p - 1) % 4 ≠ 3)] at heq1; exact hne (Option.some.inj heq1).symm
      have hb4 : b % 4 = 0 := by
        have hdvd : p ∣ 4 * a + b := Nat.dvd_of_mod_eq_zero (by rw [hlen] at hmod; exact hmod)
        have h4div : 4 ∣ 4 * a + b := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp4) hdvd
        omega
      have hbge4 : 4 ≤ b := by omega
      have hL : (([x, x, x, y] ^ a ++ [y] ^ b) : List (Fin 2))[4 * a + 1 - p]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxxy x y a (4 * a + 1 - p) (by omega),
          if_neg (by omega : (4 * a + 1 - p) % 4 ≠ 3)]
      have hR : (([x, x, x, y] ^ a ++ [y] ^ b) : List (Fin 2))[4 * a + 1]? = some y := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, show 4 * a + 1 - 4 * a = 1 by omega,
          list_pow_getElem?_bit y b 1 (by omega)]
      have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (4 * a + 1 - p) + p < _)
      rw [Nat.sub_add_cancel (by omega), hL, hR] at heq2; exact hne (Option.some.inj heq2)

private theorem not_pp_x_xxxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([x, x, x, y] : List (Fin 2)) ^ b).length = 4 * b := pow_len _ _
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)).length = a + 4 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a + 3
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b _ (by omega),
      if_pos (by omega : (a + 4 * b - p + (p - 1) - a) % 4 = 3)] at heq
    by_cases hplt : p - 1 < a
    · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (p - 1) hplt] at heq; exact hne (Option.some.inj heq).symm
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b (p - 1 - a) (by omega),
        if_neg (by omega : (p - 1 - a) % 4 ≠ 3)] at heq
      exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b (p - 1 - a) (by omega),
      if_pos (by omega : (a + 4 * b - p + (p - 1) - a) % 4 = 3)] at heq1
    have hpa4 : (p - 1 - a) % 4 = 3 := by
      by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    have heq2_r : (([x] ^ a ++ [x, x, x, y] ^ b) : List (Fin 2))[3 + p]? = some y := by
      rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b (3 + p - a) (by rw [hlen] at hp2; omega),
        if_pos (by omega : (3 + p - a) % 4 = 3)]
    have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 3 + p < _)
    rw [heq2_r] at heq2
    by_cases h3a : 3 < a
    · rw [get?_left (by rw [hlenA]; exact h3a), list_pow_getElem?_bit x a 3 h3a] at heq2; exact hne (Option.some.inj heq2)
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b (3 - a) (by omega),
        if_neg (by omega : (3 - a) % 4 ≠ 3)] at heq2
      exact hne (Option.some.inj heq2)

private theorem not_pp_y_xxxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([y] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([x, x, x, y] : List (Fin 2)) ^ b).length = 4 * b := pow_len _ _
  have hlen : ((([y] : List (Fin 2)) ^ a) ++ (([x, x, x, y] : List (Fin 2)) ^ b)).length = a + 4 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have hL : (([y] ^ a ++ [x, x, x, y] ^ b) : List (Fin 2))[a - p]? = some y := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit y a (a - p) (by omega)]
    have hR : (([y] ^ a ++ [x, x, x, y] ^ b) : List (Fin 2))[a]? = some x := by
      rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_xxxy x y b 0 (by omega)]; simp
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), hL, hR] at heq; exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit y a 0 (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b (p - a) (by rw [hlen] at hp2; omega)] at heq1
    have hpa3 : (p - a) % 4 = 3 := by
      by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxxy x y b (p - 1 - a) (by omega),
      if_pos (by omega : (a + 4 * b - p + (p - 1) - a) % 4 = 3),
      if_neg (by omega : (p - 1 - a) % 4 ≠ 3)] at heq2
    exact hne (Option.some.inj heq2).symm

private theorem not_pp_yxxx_x (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, x, x, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y, x, x, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).reverse) =
      (([x] : List (Fin 2)) ^ b) ++ (([x, x, x, y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_x_xxxy x y hne b a hb ha

private theorem not_pp_yxxx_y (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, x, x, x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y, x, x, x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).reverse) =
      (([y] : List (Fin 2)) ^ b) ++ (([x, x, x, y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_y_xxxy x y hne b a hb ha

private theorem not_pp_x_yxxx (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y, x, x, x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([x] : List (Fin 2)) ^ a) ++ (([y, x, x, x] : List (Fin 2)) ^ b)).reverse) =
      (([x, x, x, y] : List (Fin 2)) ^ b) ++ (([x] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_xxxy_x x y hne b a hb ha

private theorem not_pp_y_yxxx (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([y, x, x, x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y] : List (Fin 2)) ^ a) ++ (([y, x, x, x] : List (Fin 2)) ^ b)).reverse) =
      (([x, x, x, y] : List (Fin 2)) ^ b) ++ (([y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_xxxy_y x y hne b a hb ha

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
  | [(t, _)], _, htail => by
      cases t with
      | L0 => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | L0111 | L1 => exact ⟨by simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin
      have htailt := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesL ((t₂, d₂) :: rest) hwint htailt
      have hne : t₁ ≠ t₂ := by
        cases rest <;> cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specL] at hne ⊢
      refine ⟨⟨by simp [specL], fun _ => hne, hm⟩, ⟨by simp [specL], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest <;> first | trivial | exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂ <;> simp only [specL, Nat.one_mul] at hpp
        · exact absurd rfl hne
        · rw [not_pp_yxxx_y 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · cases rest <;> simp [checkWordStackWindows, guardSpec] at hwin
        · rw [not_pp_y_yxxx 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_x_yxxx 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            refine ⟨fun h => ?_, hn3⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specL] at h

private theorem valid_framesR : ∀ R : List (TokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | R0 => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | R0001 | R1 => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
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
        · rw [not_pp_xxxy_x 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_xxxy_y 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_x_xxxy 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_y_xxxy 0 1 (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            refine ⟨fun h => ?_, hn3⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specR] at h

private theorem not_infix_0111_prepend_0s {a b : List (Fin 2)}
    (ha : ∀ z ∈ a, z = (0 : Fin 2))
    (hb : b = [] ∨ b = [1] ∨ b = [1, 1] ∨ (∃ b', b = 1 :: 0 :: b') ∨ (∃ b', b = 1 :: 1 :: 0 :: b'))
    (hnb : ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: b) :
    ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: (a ++ b) := by
  intro ⟨p, s, heq⟩
  have heq' : a ++ b = p ++ ([0, 1, 1, 1] ++ s) := by simpa [List.append_assoc] using heq.symm
  rcases Nat.lt_or_ge p.length a.length with hp_lt | hp_ge
  · have hlen_ge : p.length + 4 ≤ (a ++ b).length := by have := congrArg List.length heq'; simp at this ⊢; omega
    by_cases hp1 : p.length + 1 < a.length
    · have hg := congrArg (fun l => l[p.length + 1]?) heq'
      rw [List.getElem?_append_left hp1, List.getElem?_eq_getElem hp1, ha _ (List.getElem_mem hp1),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
      cases hg
    · have hgap : p.length + 1 = a.length := by omega
      rcases hb with rfl | rfl | rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
      · simp at hlen_ge; omega
      · simp at hlen_ge; omega
      · simp at hlen_ge; omega
      · have hg := congrArg (fun l => l[a.length + 1]?) heq'
        rw [List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega,
          List.getElem?_append_right (by omega), show a.length + 1 - p.length = 2 by omega] at hg
        cases hg
      · have hg := congrArg (fun l => l[a.length + 2]?) heq'
        rw [List.getElem?_append_right (by omega), show a.length + 2 - a.length = 2 by omega,
          List.getElem?_append_right (by omega), show a.length + 2 - p.length = 3 by omega] at hg
        cases hg
  · refine hnb ⟨p.drop a.length, s, ?_⟩
    have hdrop := congrArg (List.drop a.length) heq'
    rw [List.drop_left, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
    exact hdrop.symm

private theorem takeNonTw_not_infix_wL : ∀ (L : List (TokL × ℕ)),
    checkWordStackWindows guardSpec.winOkL L = true →
    checkWordStackTail guardSpec.tailOkL L = true →
    ∀ k : ℕ, ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: takeNonTwPrefix specL .L0111 L k
  | [], _, _, k => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
  | (t, d) :: rest, hwin, htail, k => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin
      cases k with
      | zero => rw [takeNonTw_stop_zero]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
      | succ k =>
          cases t with
          | L0111 => rw [takeNonTw_stop specL .L0111 ((.L0111, d) :: rest) _ rfl]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
          | L1 =>
              rw [takeNonTw_step specL .L0111 .L1 d rest k (by decide)]
              apply not_infix_0111_of_1s
              · intro z hz; have hzm := List.mem_of_mem_take hz
                rw [show specL.word .L1 = [1] from rfl, pow_replicate] at hzm
                exact (List.mem_replicate.mp hzm).2
              · cases rest with
                | nil => rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
                | cons f2 r2 => exact takeNonTw_not_infix_wL (f2 :: r2) hwint (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail) _
          | L0 =>
              rw [takeNonTw_step specL .L0111 .L0 d rest k (by decide)]
              set ch := (specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (k + 1)
              have hch : ∀ z ∈ ch, z = (0 : Fin 2) := by
                intro z hz; have hzm := List.mem_of_mem_take hz
                rw [show specL.word .L0 = [0] from rfl, pow_replicate] at hzm
                exact (List.mem_replicate.mp hzm).2
              have hnb : ¬ ([0, 1, 1, 1] : List (Fin 2)) <:+: takeNonTwPrefix specL .L0111 rest (k + 1 - ch.length) :=
                match rest with
                | [] => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
                | f2 :: r2 => takeNonTw_not_infix_wL (f2 :: r2) hwint (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail) _
              apply not_infix_0111_prepend_0s hch _ hnb
              cases hrem : k + 1 - ch.length with
              | zero => exact Or.inl (takeNonTw_stop_zero _ _ _)
              | succ r =>
                  cases rest with
                  | nil => exact Or.inl (takeNonTw_nil _ _ _)
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      have hwint2 := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin
                      cases t2 with
                      | L0111 => exact Or.inl (takeNonTw_stop specL .L0111 ((.L0111, d2) :: r2) _ rfl)
                      | L0 => cases r2 <;> simp [checkWordStackWindows, guardSpec] at hwin
                      | L1 =>
                          have hd2_dec : decide ((tagWordStackCount d2).1.val ≤ 1) = true := by
                            cases r2 with | nil => exact hwin | cons _ _ => exact ((Bool.and_eq_true _ _).mp hwin).1
                          have hd2 : d2 ≤ 1 := decide_eq_true_eq.mp (by rw [← decide_tag_le1 d2]; exact hd2_dec)
                          rw [takeNonTw_step specL .L0111 .L1 d2 r2 r (by decide)]
                          have htk : (specL.word .L1 ^ (specL.stride .L1 * d2 + specL.offset .L1)).take (r + 1) =
                              List.replicate (min (r + 1) (d2 + 1)) (1 : Fin 2) := by
                            simp [specL, pow_replicate, List.take_replicate]
                          rw [htk]
                          have hmin : min (r + 1) (d2 + 1) = 1 ∨ min (r + 1) (d2 + 1) = 2 := by omega
                          rcases hmin with hm1 | hm2
                          · rw [hm1, List.replicate_one, List.length_singleton]
                            cases hr_rem : r + 1 - 1 with
                            | zero => right; left; simp [takeNonTw_stop_zero]
                            | succ r' =>
                                cases r2 with
                                | nil => right; left; rw [takeNonTw_nil]; simp
                                | cons f3 r3 =>
                                    rcases f3 with ⟨t3, d3⟩
                                    cases t3 with
                                    | L1 => cases r3 <;> simp [checkWordStackWindows, guardSpec] at hwint2
                                    | L0111 => right; left; rw [takeNonTw_stop specL .L0111 ((.L0111, d3) :: r3) _ rfl]; simp
                                    | L0 =>
                                        right; right; right; left
                                        rw [takeNonTw_step specL .L0111 .L0 d3 r3 r' (by decide)]
                                        have htk0 : (specL.word .L0 ^ (specL.stride .L0 * d3 + specL.offset .L0)).take (r' + 1) =
                                            0 :: (([0] : List (Fin 2)) ^ d3).take r' := by
                                          simp [specL, pow_succ_l, List.take_succ_cons]
                                        rw [htk0]
                                        exact ⟨(([0] : List (Fin 2)) ^ d3).take r' ++ takeNonTwPrefix specL .L0111 r3 (r' + 1 - (0 :: (([0] : List (Fin 2)) ^ d3).take r').length), rfl⟩
                          · rw [hm2, show List.replicate 2 (1 : Fin 2) = [1, 1] from rfl, show ([1, 1] : List (Fin 2)).length = 2 by rfl]
                            cases hr_rem : r + 1 - 2 with
                            | zero => right; right; left; simp [takeNonTw_stop_zero]
                            | succ r' =>
                                cases r2 with
                                | nil => right; right; left; rw [takeNonTw_nil]; simp
                                | cons f3 r3 =>
                                    rcases f3 with ⟨t3, d3⟩
                                    cases t3 with
                                    | L1 => cases r3 <;> simp [checkWordStackWindows, guardSpec] at hwint2
                                    | L0111 => right; right; left; rw [takeNonTw_stop specL .L0111 ((.L0111, d3) :: r3) _ rfl]; simp
                                    | L0 =>
                                        right; right; right; right
                                        rw [takeNonTw_step specL .L0111 .L0 d3 r3 r' (by decide)]
                                        have htk0 : (specL.word .L0 ^ (specL.stride .L0 * d3 + specL.offset .L0)).take (r' + 1) =
                                            0 :: (([0] : List (Fin 2)) ^ d3).take r' := by
                                          simp [specL, pow_succ_l, List.take_succ_cons]
                                        rw [htk0]
                                        exact ⟨(([0] : List (Fin 2)) ^ d3).take r' ++ takeNonTwPrefix specL .L0111 r3 (r' + 1 - (0 :: (([0] : List (Fin 2)) ^ d3).take r').length), rfl⟩

private theorem takeNonTw_not_infix_wR : ∀ (R : List (TokR × ℕ)),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    ∀ k : ℕ, ¬ ([0, 0, 0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specR .R0001 R k
  | [], _, _, k => by rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
  | (t, d) :: rest, hwin, htail, k => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
      cases k with
      | zero => rw [takeNonTw_stop_zero]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
      | succ k =>
          cases t with
          | R0001 => rw [takeNonTw_stop specR .R0001 ((.R0001, d) :: rest) _ rfl]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
          | R1 =>
              rw [takeNonTw_step specR .R0001 .R1 d rest k (by decide)]
              apply not_infix_append_all_neq (by decide : (0 : Fin 2) ≠ 1)
              · intro z hz; have hzm := List.mem_of_mem_take hz
                rw [show specR.word .R1 = [1] from rfl, pow_replicate] at hzm
                exact (List.mem_replicate.mp hzm).2
              · cases rest with
                | nil => rw [takeNonTw_nil]; intro ⟨_, _, h⟩; have := congrArg List.length h; simp at this
                | cons f2 r2 => exact takeNonTw_not_infix_wR (f2 :: r2) hwint (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail) _
          | R0 =>
              rw [takeNonTw_step specR .R0001 .R0 d rest k (by decide)]
              cases rest with
              | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
              | cons f2 r2 =>
                  have htailt := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail
                  have ih := takeNonTw_not_infix_wR (f2 :: r2) hwint htailt
                  rcases f2 with ⟨t2, d2⟩
                  cases t2 with
                  | R0001 =>
                      rw [takeNonTw_stop specR .R0001 ((.R0001, d2) :: r2) _ rfl, List.append_nil]
                      intro ⟨p, s, h⟩
                      have hm : (1 : Fin 2) ∈ (specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (k + 1) := by
                        rw [← h]; simp
                      have hm2 := List.mem_of_mem_take hm
                      rw [show specR.word .R0 = [0] from rfl, show specR.stride .R0 * d + specR.offset .R0 = d + 1 by simp [specR], pow_replicate] at hm2
                      exact absurd (List.mem_replicate.mp hm2).2 (by decide)
                  | R0 => cases r2 <;> simp [checkWordStackWindows, guardSpec] at hwin
                  | R1 =>
                      have hd_dec : decide ((tagWordStackCount d).1.val ≤ 1) = true := by
                        cases r2 with | nil => exact hwin | cons _ _ => exact ((Bool.and_eq_true _ _).mp hwin).1
                      have hd : d ≤ 1 := decide_eq_true_eq.mp (by rw [← decide_tag_le1 d]; exact hd_dec)
                      set ch := (specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (k + 1)
                      have hch_len : ch.length ≤ 2 := by simp [ch, specR, pow_replicate, List.take_replicate]; omega
                      have hch_0 : ∀ z ∈ ch, z = (0 : Fin 2) := by
                        intro z hz; have hzm := List.mem_of_mem_take hz
                        rw [show specR.word .R0 = [0] from rfl, pow_replicate] at hzm
                        exact (List.mem_replicate.mp hzm).2
                      apply not_infix_append_of_le2 (by decide : (0 : Fin 2) ≠ 1) hch_len hch_0 _ (ih _)
                      cases hrem : k + 1 - ch.length with
                      | zero => exact Or.inl (takeNonTw_stop_zero _ _ _)
                      | succ r =>
                          right
                          rw [takeNonTw_step specR .R0001 .R1 d2 r2 r (by decide)]
                          have hne1 : specR.stride .R1 * d2 + specR.offset .R1 = d2 + 1 := by simp [specR]
                          rw [show specR.word .R1 = [1] from rfl, hne1, pow_replicate, List.take_replicate]
                          refine ⟨List.replicate (min (r + 1) (d2 + 1) - 1) 1 ++ takeNonTwPrefix specR .R0001 r2 (r + 1 - (d2 + 1)), ?_⟩
                          rw [show min (r + 1) (d2 + 1) = (min (r + 1) (d2 + 1) - 1) + 1 by omega, List.replicate_succ, List.cons_append]
                          congr 1; congr 1
                          rw [List.length_cons, List.length_replicate]
                          by_cases hle : r + 1 ≤ d2 + 1
                          · have h1 : r + 1 - (min (r + 1) (d2 + 1) - 1 + 1) = 0 := by omega
                            have h2 : r + 1 - (d2 + 1) = 0 := by omega
                            rw [h1, h2]
                          · rw [show min (r + 1) (d2 + 1) - 1 + 1 = d2 + 1 by omega]

private theorem coalesced_L_of_winL (L : List (TokL × ℕ))
    (hwin : checkWordStackWindows guardSpec.winOkL L = true)
    (htail : checkWordStackTail guardSpec.tailOkL L = true) :
    GuardedCoalescedWord specL .L0111 L := by
  induction L with
  | nil => trivial
  | cons f rest ih =>
      have hcur : ¬ (specL.word .L0111 ^ 2) <:+: takeNonTwPrefix specL .L0111 (f :: rest) (3 * (specL.word .L0111).length) := by
        intro ⟨p, s, heq⟩
        have hsq : specL.word .L0111 ^ 2 = [0, 1, 1, 1] ++ [0, 1, 1, 1] := rfl
        rw [hsq] at heq
        have heq' : p ++ [0, 1, 1, 1] ++ ([0, 1, 1, 1] ++ s) = takeNonTwPrefix specL .L0111 (f :: rest) (3 * (specL.word .L0111).length) := by
          simpa [List.append_assoc] using heq
        exact takeNonTw_not_infix_wL (f :: rest) hwin htail _ ⟨p, [0, 1, 1, 1] ++ s, heq'⟩
      cases rest with
      | nil => exact ⟨hcur, trivial⟩
      | cons f2 r2 =>
          exact ⟨hcur, ih (OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin)
            (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkL (by simp) htail)⟩

private theorem coalesced_R_of_winR (R : List (TokR × ℕ))
    (hwin : checkWordStackWindows guardSpec.winOkR R = true)
    (htail : checkWordStackTail guardSpec.tailOkR R = true) :
    GuardedCoalescedWord specR .R0001 R := by
  induction R with
  | nil => trivial
  | cons f rest ih =>
      have hcur : ¬ (specR.word .R0001 ^ 2) <:+: takeNonTwPrefix specR .R0001 (f :: rest) (3 * (specR.word .R0001).length) := by
        intro ⟨p, s, heq⟩
        have hsq : specR.word .R0001 ^ 2 = [0, 0, 0, 1] ++ [0, 0, 0, 1] := rfl
        rw [hsq] at heq
        have heq' : p ++ [0, 0, 0, 1] ++ ([0, 0, 0, 1] ++ s) = takeNonTwPrefix specR .R0001 (f :: rest) (3 * (specR.word .R0001).length) := by
          simpa [List.append_assoc] using heq
        exact takeNonTw_not_infix_wR (f :: rest) hwin htail _ ⟨p, [0, 0, 0, 1] ++ s, heq'⟩
      cases rest with
      | nil => exact ⟨hcur, trivial⟩
      | cons f2 r2 =>
          exact ⟨hcur, ih (OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin)
            (OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail)⟩

-- Section 4: Fused Transition Soundness & Sweep Family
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
  rcases h with ⟨u, v, rest, hxs, hxs', hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hxs, hxs', _, hrd, hwr, hp⟩
  · refine Or.inl ⟨ofPGPairsL u, ofPGPairsL v, ofPGPairsL rest, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, to_ofPGPairsL] using hxs
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, to_ofPGPairsL] using hxs'
    · simpa [guardedStackBitLen_L_eq, to_ofPGPairsL] using hrd
    · simpa [guardedStackBitLen_L_eq, to_ofPGPairsL] using hwr
  · refine Or.inr ⟨ofPGPairsL u, ofPGPairsL v, ofPGTokL t, d, d', ofPGPairsL rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, toPGPairsL_cons, to_ofPGPairsL, to_ofPGTokL] using hxs
    · apply toPGPairsL_inj; simpa [toPGPairsL_append, toPGPairsL_cons, to_ofPGPairsL, to_ofPGTokL] using hxs'
    · simp [specL]
    · have hl : (specL.word (ofPGTokL t)).length = (PriorGuarded.specL.body t).length := by cases t <;> rfl
      have hs : specL.stride (ofPGTokL t) = PriorGuarded.specL.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_L_eq, to_ofPGPairsL, hl, hs] using hrd
    · have hl : (specL.word (ofPGTokL t)).length = (PriorGuarded.specL.body t).length := by cases t <;> rfl
      have hs : specL.stride (ofPGTokL t) = PriorGuarded.specL.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_L_eq, to_ofPGPairsL, hl, hs] using hwr

private theorem halfUpdate_R_of_prior {R R' : List (TokR × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specR (toPGPairsR R) (toPGPairsR R') rd wr peel) :
    HalfUpdate specR R R' rd wr peel := by
  rcases h with ⟨u, v, rest, hxs, hxs', hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hxs, hxs', _, hrd, hwr, hp⟩
  · refine Or.inl ⟨ofPGPairsR u, ofPGPairsR v, ofPGPairsR rest, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, to_ofPGPairsR] using hxs
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, to_ofPGPairsR] using hxs'
    · simpa [guardedStackBitLen_R_eq, to_ofPGPairsR] using hrd
    · simpa [guardedStackBitLen_R_eq, to_ofPGPairsR] using hwr
  · refine Or.inr ⟨ofPGPairsR u, ofPGPairsR v, ofPGTokR t, d, d', ofPGPairsR rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, toPGPairsR_cons, to_ofPGPairsR, to_ofPGTokR] using hxs
    · apply toPGPairsR_inj; simpa [toPGPairsR_append, toPGPairsR_cons, to_ofPGPairsR, to_ofPGTokR] using hxs'
    · simp [specR]
    · have hl : (specR.word (ofPGTokR t)).length = (PriorGuarded.specR.body t).length := by cases t <;> rfl
      have hs : specR.stride (ofPGTokR t) = PriorGuarded.specR.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_R_eq, to_ofPGPairsR, hl, hs] using hrd
    · have hl : (specR.word (ofPGTokR t)).length = (PriorGuarded.specR.body t).length := by cases t <;> rfl
      have hs : specR.stride (ofPGTokR t) = PriorGuarded.specR.stride t := by cases t <;> rfl
      simpa [guardedStackBitLen_R_eq, to_ofPGPairsR, hl, hs] using hwr

private theorem step_sound_raw
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true)
    (hs : PriorGuarded.stepMacro (toGLC s) = some (toGLC s')) :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        0 0 0 0 s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have hv_pg : PriorGuarded.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  obtain ⟨hv'_pg, n, hscp, hms⟩ := PriorGuarded.guarded_list_counter_step_sound (toGLC s) (toGLC s') hv_pg hs
  have hm_eq : ∀ m, PriorGuarded.modeIsRight (toPGMode m) = modeIsRight m := fun m => by cases m <;> rfl
  have hcL_pg : ∀ m (L : List (PriorGuarded.TokL × ℕ)), glcEffCushionLen (PriorGuarded.modePfxL m) L = 0 :=
    fun m _ => by cases m <;> rfl
  have hcR_pg : ∀ m (R : List (PriorGuarded.TokR × ℕ)), glcEffCushionLen (PriorGuarded.modePfxR m) R = 0 :=
    fun m _ => by cases m <;> rfl
  refine ⟨(evalOneSidedValid_iff_prior s').mpr hv'_pg, n, ?_, ?_, ?_, ?_⟩
  · rcases hscp.1 with ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr, hnot, hsame, hpL, hpR⟩
    simp only [PriorGuarded.sys, toGLC, hm_eq, hcL_pg, hcR_pg] at huL huR hnot hsame hpL hpR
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

private def pushL0111_1 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L0111, k) :: rest => (.L0111, k + 1) :: rest
  | L => (.L0111, 0) :: L

private theorem ofPG_pushA0111_1 (L : List (TokL × ℕ)) :
    ofPGPairsL (PriorGuarded.pushA0111 1 (toPGPairsL L)) = pushL0111_1 L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp [toPGPairsL, toPGTokL, PriorGuarded.pushA0111, pushL0111_1, ofPGPairsL, ofPGTokL]
        exact congrArg (_ :: ·) (of_toPGPairsL rest)
      · dsimp [toPGPairsL, toPGTokL, PriorGuarded.pushA0111, pushL0111_1, ofPGPairsL, ofPGTokL]
        exact congrArg (_ :: ·) (of_toPGPairsL ((.L0, d) :: rest))
      · dsimp [toPGPairsL, toPGTokL, PriorGuarded.pushA0111, pushL0111_1, ofPGPairsL, ofPGTokL]
        exact congrArg (_ :: ·) (of_toPGPairsL ((.L1, d) :: rest))

private theorem bitLen_pushL0111_1 (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL0111_1 L) = guardedStackBitLen specL L + 4 := by
  cases L with
  | nil => simp [pushL0111_1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushL0111_1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] <;> omega

private theorem step_mCR_01_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) 4 =
      some (((([0, 1, 1, 1] : List (Fin 2)) +> l) {{2}}> (default : ListBlank (Fin 2)))) := by
  have hhd : (default : ListBlank (Fin 2)).head = 0 := rfl
  have htl : (default : ListBlank (Fin 2)).tail = default := by
    have := congrArg ListBlank.tail zero_cons_default_lb
    simpa [ListBlank.tail_cons] using this.symm
  have s1 : step target_tm (l {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
    simp only [step, target_tm, Tape.write, Tape.move]; rfl
  have s2 : step target_tm (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> l) {{0}}> (default : ListBlank (Fin 2))) := by
    simp only [step, target_tm, Tape.write, Tape.move]; rfl
  have s3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> l) {{0}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{1}}> (default : ListBlank (Fin 2))) := by
    simp only [step, target_tm, Tape.write, Tape.move, hhd, htl]; rfl
  have s4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{1}}> (default : ListBlank (Fin 2))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> (default : ListBlank (Fin 2))) := by
    simp only [step, target_tm, Tape.write, Tape.move, hhd, htl]; rfl
  simp only [ms_succ, ms_zero, Option.bind_some, s1, s2, s3, s4]; rfl

private theorem encL_pushL0111_1 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL0111_1 L) = ([0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | L1 => rfl
      | L0111 =>
          simp only [pushL0111_1, encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul, pow_succ_l, append_assoc_lb]

private theorem halfUpdate_pushL0111_1 {L L₁ : List (TokL × ℕ)} {rd wr : ℕ} {peel : Bool}
    (hu : HalfUpdate specL L L₁ rd wr peel) :
    ∃ rd' wr' peel', HalfUpdate specL L (pushL0111_1 L₁) rd' wr' peel' ∧
      rd' ≤ rd ∧ wr' ≤ wr + 4 ∧ (peel' = true → peel = true) := by
  rcases hu with ⟨u, v, rest, hL, hL₁, hrd, hwr, rfl⟩ | ⟨u, v, t, d, d', rest, hL, hL₁, hst, hrd, hwr, rfl⟩
  · cases v with
    | nil =>
        rw [List.nil_append] at hL₁
        cases rest with
        | nil =>
            exact ⟨rd, wr + 4, false, Or.inl ⟨u, [(.L0111, 0)], [], hL, by simp [hL₁, pushL0111_1], hrd,
              by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, le_refl _, le_refl _, fun h => by cases h⟩
        | cons f2 r2 =>
            rcases f2 with ⟨t2, d2⟩
            cases t2 with
            | L0111 =>
                exact ⟨rd, 4, false, Or.inr ⟨u, [], .L0111, d2, d2 + 1, r2, hL,
                  by simp [hL₁, pushL0111_1], by simp [specL],
                  by rw [Nat.sub_eq_zero_of_le (by omega)]; simp [hrd],
                  by rw [show d2 + 1 - d2 = 1 by omega]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL], by simp⟩,
                  le_refl _, by omega, fun h => by cases h⟩
            | L0 =>
                exact ⟨rd, wr + 4, false, Or.inl ⟨u, [(.L0111, 0)], (.L0, d2) :: r2, hL, by simp [hL₁, pushL0111_1], hrd,
                  by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, le_refl _, le_refl _, fun h => by cases h⟩
            | L1 =>
                exact ⟨rd, wr + 4, false, Or.inl ⟨u, [(.L0111, 0)], (.L1, d2) :: r2, hL, by simp [hL₁, pushL0111_1], hrd,
                  by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩, le_refl _, le_refl _, fun h => by cases h⟩
    | cons fv vt =>
        rcases fv with ⟨tv, dv⟩
        cases tv with
        | L0111 =>
            exact ⟨rd, wr + 4, false, Or.inl ⟨u, (.L0111, dv + 1) :: vt, rest, hL,
              by simp [hL₁, pushL0111_1], hrd,
              by simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length_cons, List.length_nil]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => by cases h⟩
        | L0 =>
            exact ⟨rd, wr + 4, false, Or.inl ⟨u, (.L0111, 0) :: (.L0, dv) :: vt, rest, hL,
              by simp [hL₁, pushL0111_1], hrd,
              by simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length_cons, List.length_nil]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => by cases h⟩
        | L1 =>
            exact ⟨rd, wr + 4, false, Or.inl ⟨u, (.L0111, 0) :: (.L1, dv) :: vt, rest, hL,
              by simp [hL₁, pushL0111_1], hrd,
              by simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length_cons, List.length_nil]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => by cases h⟩
  · cases v with
    | nil =>
        rw [List.nil_append] at hL₁
        cases t with
        | L0 | L1 =>
            exact ⟨rd, wr + 4, decide (d' < d ∧ 2 ≤ d),
              Or.inr ⟨u, [(.L0111, 0)], _, d, d', rest, hL, by simp [hL₁, pushL0111_1], hst,
                by simp [hrd], by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => h⟩
        | L0111 =>
            refine ⟨guardedStackBitLen specL u + (d - (d' + 1)) * specL.stride .L0111 * (specL.word .L0111).length,
              (d' + 1 - d) * specL.stride .L0111 * (specL.word .L0111).length,
              decide (d' + 1 < d ∧ 2 ≤ d),
              Or.inr ⟨u, [], .L0111, d, d' + 1, rest, hL, by simp [hL₁, pushL0111_1], hst, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons], rfl⟩,
              ?_, ?_, ?_⟩
            · simp only [hrd, specL, List.length_cons, List.length_nil]; omega
            · simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega
            · intro hp; simp only [decide_eq_true_eq] at hp ⊢; omega
    | cons fv vt =>
        rcases fv with ⟨tv, dv⟩
        cases tv with
        | L0111 =>
            exact ⟨rd, wr + 4, decide (d' < d ∧ 2 ≤ d),
              Or.inr ⟨u, (.L0111, dv + 1) :: vt, t, d, d', rest, hL,
                by simp [hL₁, pushL0111_1], hst, hrd,
                by simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length_cons, List.length_nil]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => h⟩
        | L0 =>
            exact ⟨rd, wr + 4, decide (d' < d ∧ 2 ≤ d),
              Or.inr ⟨u, (.L0111, 0) :: (.L0, dv) :: vt, t, d, d', rest, hL,
                by simp [hL₁, pushL0111_1], hst, hrd,
                by simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length_cons, List.length_nil]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => h⟩
        | L1 =>
            exact ⟨rd, wr + 4, decide (d' < d ∧ 2 ≤ d),
              Or.inr ⟨u, (.L0111, 0) :: (.L1, dv) :: vt, t, d, d', rest, hL,
                by simp [hL₁, pushL0111_1], hst, hrd,
                by simp only [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length_cons, List.length_nil]; omega, rfl⟩,
              le_refl _, le_refl _, fun h => h⟩

private theorem huR_R0001_01_rd : ∀ (d rd wr : ℕ) (peel : Bool),
    HalfUpdate specR [(.R0001, d)] [(.R0, 0), (.R1, 0)] rd wr peel →
    rd = 4 * (d + 1) := by
  intro d rd wr peel hu
  rcases hu with ⟨u, v, rest, h1, h2, hrd, _, _⟩ | ⟨u, v, t, d1, d2, rest, h1, h2, _, _, _, _⟩
  · have hlen := congrArg List.length h1; simp at hlen
    rcases (by omega : (u.length = 0 ∧ rest.length = 1) ∨ (u.length = 1 ∧ rest.length = 0)) with ⟨hu0, _⟩ | ⟨_, hr0⟩
    · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
      subst hu_nil; simp at h1; rw [← h1] at h2
      have hrev := congrArg List.reverse h2
      cases v using List.reverseRecOn <;> simp at hrev
    · have hr_nil : rest = [] := List.eq_nil_of_length_eq_zero hr0
      subst hr_nil; simp at h1; rw [← h1] at hrd; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hrd; exact hrd
  · have hlen := congrArg List.length h1; simp at hlen
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr_nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu_nil; subst hr_nil; simp at h1 h2
    obtain ⟨ht, _⟩ := h1; cases ht
    have hrev := congrArg List.reverse h2
    cases v using List.reverseRecOn <;> simp at hrev

private theorem local_step_mEL_0111 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} r) 12 =
      some (l <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} r) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> r)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> l) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> l) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> r)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h6 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) =
      some (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h8 : step target_tm (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) =
      some (((1 : Fin 2) >> l) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h9 : step target_tm (((1 : Fin 2) >> l) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> r)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) =
      some (((1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have h12 : step target_tm (((1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) =
      some (l <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [Option.map, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  simp only [ms_succ, ms_zero, Option.bind_some, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem local_step_mEL_L0111 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l) <{{4}} r) (12 * (d + 1)) =
      some (l <{{4}} ((([0, 1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)) := by
  induction d generalizing r with
  | zero =>
      simp only [pow_one_l, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact local_step_mEL_0111 l r
  | succ d ih =>
      rw [pow_succ_l ([0, 1, 1, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 := local_step_mEL_0111 ((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l) r
      have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)
      have hpow : (([0, 1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r) =
          (([0, 1, 0, 0] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [show (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r = [0, 1, 0, 0] +> r from rfl,
          ← append_assoc_lb, ← pow_succ_right_l]
      rw [hpow] at h2
      have hm := ms_add h1 h2
      rwa [show 12 + 12 * (d + 1) = 12 * (d + 1 + 1) by omega] at hm

private theorem pow_0100_decomp : ∀ k : ℕ,
    ([0, 1, 0, 0] : List (Fin 2)) ^ (k + 2) = [0, 1] ++ ([0, 0, 0, 1] ^ (k + 1)) ++ [0, 0]
  | 0 => rfl
  | k' + 1 => by
      have ih := pow_0100_decomp k'
      have hstep : ([0, 1, 0, 0] : List (Fin 2)) ^ (k' + 3) =
          (([0, 1, 0, 0] : List (Fin 2)) ^ (k' + 2)) ++ [0, 1, 0, 0] := by
        simpa [list_pow_one'] using list_pow_add' ([0, 1, 0, 0] : List (Fin 2)) (k' + 2) 1
      have hr : ([0, 0, 0, 1] : List (Fin 2)) ^ (k' + 2) =
          (([0, 0, 0, 1] : List (Fin 2)) ^ (k' + 1)) ++ [0, 0, 0, 1] := by
        simpa [list_pow_one'] using list_pow_add' ([0, 0, 0, 1] : List (Fin 2)) (k' + 1) 1
      rw [hstep, ih, hr]; simp only [List.append_assoc]; rfl

private theorem encR_pushB_0100_nil (D : ℕ) :
    encGuardedHalf specR (ofPGPairsR (PriorGuarded.pushB_0100 (D + 1) [])) =
      (([0, 1, 0, 0] : List (Fin 2)) ^ (D + 1)) +> default := by
  cases D with
  | zero =>
      simp only [PriorGuarded.pushB_0100, PriorGuarded.pushB0001, PriorGuarded.pushB0, PriorGuarded.pushB_01,
        PriorGuarded.pushB1, ofPGPairsR, List.map_cons, List.map_nil, ofPGTokR, encGuardedHalf_nil, encGuardedHalf_cons, specR,
        Nat.mul_zero, Nat.zero_add, pow_one_l, ListBlank.append]
      rw [zero_cons_default_lb, zero_cons_default_lb]
  | succ k =>
      have heq : ofPGPairsR (PriorGuarded.pushB_0100 (k + 2) []) = [(.R0, 0), (.R1, 0), (.R0001, k)] := rfl
      rw [heq]
      simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.mul_zero, Nat.zero_add, Nat.one_mul, pow_one_l]
      rw [show k + 1 + 1 = k + 2 from rfl, pow_0100_decomp k]
      simp only [List.append_assoc, append_assoc_lb, ListBlank.append, zero_cons_default_lb]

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
  have hc0L : ∀ m X, gsEffCushionLen specL (modePfxL m) X = 0 := fun _ _ => by simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
  have hc0R : ∀ m X, gsEffCushionLen specR (modePfxR m) X = 0 := fun _ _ => by simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
  cases hsm : PriorGuarded.stepMacro (toGLC s) with
  | none => simp only [stepStack, hsm] at hs; simp at hs
  | some g₁ =>
      simp only [stepStack, hsm] at hs
      set s₁ := ofGLC g₁
      have hg₁ : g₁ = toGLC s₁ := (to_ofGLC g₁).symm
      have hraw1 := step_sound_raw s s₁ hv (by rwa [← hg₁])
      by_cases hfp : isFusePair s g₁ = true
      · obtain ⟨hmBR, ⟨d, hRd⟩, hg1m, hg1R⟩ := isFusePair_spec hfp
        have hs1m : s₁.mode = .mCR := by simp [s₁, hg1m, ofGLC, ofPGMode]
        have hs1R : s₁.R = [(.R0, 0), (.R1, 0)] := by simp [s₁, hg1R, ofGLC, ofPGPairsR, ofPGTokR]
        have hg₂_eq : PriorGuarded.stepMacro g₁ = some ⟨.mCR, PriorGuarded.pushA0111 1 g₁.L, []⟩ := by
          rcases g₁ with ⟨mg, Lg, Rg⟩; dsimp only at hg1m hg1R; subst hg1m; subst hg1R; rfl
        have hs'_eq : s' = ⟨.mCR, pushL0111_1 s₁.L, []⟩ := by
          rw [if_pos hfp, hg₂_eq] at hs
          cases hs; rw [hg₁]; simp only [ofGLC, toGLC, ofPGMode, ofPGPairsR, List.map_nil]; rw [ofPG_pushA0111_1]
        have hv2 : evalOneSidedValid guardSpec s' = true := by
          have hg2_raw : PriorGuarded.stepMacro (toGLC s₁) = some (toGLC s') := by
            rw [← hg₁, hg₂_eq, hs'_eq]; simp only [toGLC, toPGMode, toPGPairsR, List.map_nil]
            rw [hg₁, ← ofPG_pushA0111_1, to_ofPGPairsL]; rfl
          exact (step_sound_raw s₁ s' hraw1.1 hg2_raw).1
        obtain ⟨hv1, n₁, hj1, _, _, hms1⟩ := hraw1
        have hs2_ms : (evalStackCfg s₁) [target_tm]⊢^{4} evalStackCfg s' := by
          rw [show s₁ = ⟨.mCR, s₁.L, [(.R0, 0), (.R1, 0)]⟩ by rcases s₁ with ⟨a, b, c⟩; simp_all]
          rw [hs'_eq, evalStackCfg, evalStackCfg, encL_pushL0111_1]
          exact step_mCR_01_nil (encGuardedHalf specL s₁.L)
        rcases hj1 with ⟨hn1_pos, rdL₁, wrL₁, rdR₁, wrR₁, pL₁, pR₁, huL₁, huR₁, hrd₁, hwr₁, hnot₁, hsame₁, hpL₁, hpR₁⟩
        obtain ⟨rdL', wrL', pL', huL', hrdL', hwrL', hpL'⟩ := halfUpdate_pushL0111_1 huL₁
        have hrdR₁_val : rdR₁ = 4 * (d + 1) := by
          rw [hRd, hs1R] at huR₁; exact huR_R0001_01_rd d rdR₁ wrR₁ pR₁ huR₁
        have hs1L_ne : s₁.L ≠ [] := by
          intro hnil
          have hhd := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s₁).mp hv1 |>.1
          rw [hs1m, hnil] at hhd; simp [guardSpec] at hhd
        have hsame1_b : guardedStackBitLen specL s.L ≤ guardedStackBitLen specL s₁.L := by
          have h := hsame₁ (by simp [hmBR, hs1m, modeIsRight])
          simp [hmBR, modeIsRight, hs1L_ne] at h; exact h.1
        subst hs'_eq
        refine ⟨hv2, n₁ + 4, ?_, (fun _ h => by cases h), (fun h => by simp [hmBR, modeIsRight] at h), ms_add hms1 hs2_ms⟩
        rw [hc0L, hc0R, hc0L, hc0R]
        refine ⟨by omega, rdL', wrL', 4 * (d + 1), 0, pL', false, huL',
          Or.inl ⟨[(.R0001, d)], [], [], hRd, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩,
          by omega, by omega, by simp, ?_, ?_, (fun h => by cases h)⟩
        · intro _; rw [hmBR]
          exact ⟨Or.inr (by rw [bitLen_pushL0111_1]; omega), rfl⟩
        · intro hp
          left
          have hlt := hpL₁ (hpL' hp)
          rcases hlt with h1 | ⟨h2, _⟩
          · rw [bitLen_pushL0111_1]; omega
          · rw [hmBR, modeIsRight] at h2; cases h2
      · rw [if_neg hfp] at hs
        injection hs with heq
        have hs_eq : s' = s₁ := heq.symm
        rw [hs_eq]
        rcases hraw1 with ⟨hv', n, hj, hdl, hdr, hms⟩
        exact ⟨hv', n, by rw [hc0L, hc0R, hc0L, hc0R]; exact hj, hdl, hdr, hms⟩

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
  | mBR | mCR => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
  | mEL =>
      cases L with
      | nil => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
      | cons f Lt =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 | L1 => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
          | L0111 =>
              cases R with
              | cons _ _ => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
              | nil =>
                  let R' := ofPGPairsR (PriorGuarded.pushB_0100 (d + 1) [])
                  have hs_rfl : s' = ⟨.mEL, Lt, R'⟩ := by
                    have hstep : stepStack ⟨.mEL, (.L0111, d) :: Lt, []⟩ = some ⟨.mEL, Lt, R'⟩ := by
                      unfold stepStack
                      have hsm : PriorGuarded.stepMacro (toGLC ⟨.mEL, (.L0111, d) :: Lt, []⟩) =
                          some ⟨.mEL, toPGPairsL Lt, PriorGuarded.pushB_0100 (d + 1) []⟩ := rfl
                      rw [hsm]; dsimp only
                      have hfp : isFusePair ⟨.mEL, (.L0111, d) :: Lt, []⟩
                          ⟨.mEL, toPGPairsL Lt, PriorGuarded.pushB_0100 (d + 1) []⟩ = false := rfl
                      rw [if_neg (by rw [hfp]; decide)]
                      change some (ofGLC ⟨.mEL, toPGPairsL Lt, PriorGuarded.pushB_0100 (d + 1) []⟩) = some ⟨.mEL, Lt, R'⟩
                      dsimp only [ofGLC, ofPGMode]; rw [of_toPGPairsL]
                    rw [hstep] at hs; exact (Option.some.inj hs).symm
                  subst hs_rfl
                  have hms_local := local_step_mEL_L0111 d (encGuardedHalf specL Lt) default
                  have hlocal : (evalStackCfg ⟨.mEL, (.L0111, d) :: Lt, []⟩) [target_tm]⊢^{12 * (d + 1)}
                      evalStackCfg ⟨.mEL, Lt, R'⟩ := by
                    dsimp only [evalStackCfg]
                    simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul]
                    dsimp only [R']
                    rw [encR_pushB_0100_nil d]
                    exact hms_local
                  have hbitR : guardedStackBitLen specR R' = 4 * d + 2 := by
                    cases d with
                    | zero => rfl
                    | succ k => dsimp [R']; simp [PriorGuarded.pushB_0100, PriorGuarded.pushB0001, PriorGuarded.pushB0, PriorGuarded.pushB_01, PriorGuarded.pushB1, ofPGPairsR, ofPGTokR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  have huL : HalfUpdate specL ((.L0111, d) :: Lt) Lt (4 * (d + 1)) 0 false := by
                    refine Or.inl ⟨[(.L0111, d)], [], Lt, rfl, rfl, ?_, rfl, rfl⟩
                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                  have huR : HalfUpdate specR [] R' 0 (4 * d + 2) false :=
                    Or.inl ⟨[], R', [], rfl, by simp, rfl, hbitR.symm, rfl⟩
                  have hc0L1 : gsEffCushionLen specL (modePfxL .mEL) ((.L0111, d) :: Lt) = 0 := by
                    simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
                  have hc0L2 : gsEffCushionLen specL (modePfxL .mEL) Lt = 0 := by
                    simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
                  have hc0R1 : gsEffCushionLen specR (modePfxR .mEL) [] = 0 := by
                    simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
                  have hc0R2 : gsEffCushionLen specR (modePfxR .mEL) R' = 0 := by
                    simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
                  refine ⟨hv', 12 * (d + 1), ?_, (fun h => by cases h), (fun _ h => by cases h), hlocal⟩
                  rw [hc0L1, hc0L2, hc0R1, hc0R2]
                  exact ⟨by omega, 4 * (d + 1), 0, 0, 4 * d + 2, false, false, huL, huR,
                    by omega, by omega, by simp, (fun _ => ⟨Or.inr (by rw [hbitR]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons]), rfl⟩),
                    (fun h => by cases h), (fun h => by cases h)⟩

private theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hv_pg : PriorGuarded.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hh_pg : PriorGuarded.stepMacro (toGLC s) = none := by
    unfold stepStack at hh
    cases h : PriorGuarded.stepMacro (toGLC s) with
    | none => rfl
    | some g₁ =>
        rw [h] at hh; dsimp only at hh
        by_cases hfp : isFusePair s g₁ = true
        · obtain ⟨_, _, hg1m, hg1R⟩ := isFusePair_spec hfp
          rcases g₁ with ⟨mg, Lg, Rg⟩; dsimp only at hg1m hg1R; subst hg1m; subst hg1R
          have hstep : PriorGuarded.stepMacro ⟨.mCR, Lg, [(.R0, 0), (.R1, 0)]⟩ =
              some ⟨.mCR, PriorGuarded.pushA0111 1 Lg, []⟩ := rfl
          rw [if_pos hfp, hstep] at hh; simp at hh
        · rw [if_neg hfp] at hh; simp at hh
  obtain ⟨k_h, cfg_h, hk, hms, hnone⟩ := PriorGuarded.guarded_list_counter_halt_sound (toGLC s) hv_pg hh_pg
  exact ⟨k_h, cfg_h, hk, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms, by simpa [target_tm_eq_grd] using hnone⟩

-- Section 5: Depth, Sweep & Orbit Witnesses
private def rep10R : ℕ → List (TokR × ℕ)
  | 0 => [(.R1, 0)]
  | n + 1 => (.R1, 0) :: (.R0, 0) :: rep10R n

private theorem rep10R_len : ∀ n : ℕ, (rep10R n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [rep10R, rep10R_len n]; omega

private theorem rep10R_head : ∀ n : ℕ, ∃ rs, rep10R n = (.R1, 0) :: rs
  | 0 => ⟨[], rfl⟩
  | n + 1 => ⟨(.R0, 0) :: rep10R n, rfl⟩

private theorem winTailR_rep10R : ∀ n : ℕ,
    checkWordStackWindows guardSpec.winOkR (rep10R n) = true ∧
    checkWordStackTail guardSpec.tailOkR (rep10R n) = true
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
      have ⟨hw, ht⟩ := winTailR_rep10R n
      obtain ⟨rs, hrs⟩ := rep10R_head n
      simp only [rep10R, hrs] at hw ht ⊢
      refine ⟨?_, ht⟩
      cases rs with
      | nil => simp [checkWordStackWindows, guardSpec, decide_tag_le1]
      | cons f rs' => dsimp [checkWordStackWindows]; rw [hw]; simp [guardSpec, decide_tag_le1]

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mEL, [], rep10R D⟩
private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0111, D)], []⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨(OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec (s_depth D)).mpr ?_,
    by simp [s_depth, rep10R_len]; omega⟩
  exact ⟨rfl, rfl, rfl, (winTailR_rep10R D).1, rfl, (winTailR_rep10R D).2, by simp [s_depth, guardSpec, evalOneSidedDfa, dfaSpecL]⟩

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
  let R' := ofPGPairsR (PriorGuarded.pushB_0100 (D + 1) [])
  have hv : evalOneSidedValid guardSpec (s_sweep D) = true := by
    simp [evalOneSidedValid, guardSpec, s_sweep, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, evalOneSidedDfa, dfaSpecL]
  have hbitR : guardedStackBitLen specR R' = 4 * D + 2 := by
    cases D with
    | zero => rfl
    | succ k => dsimp [R']; simp [PriorGuarded.pushB_0100, PriorGuarded.pushB0001, PriorGuarded.pushB0, PriorGuarded.pushB_01, PriorGuarded.pushB1, ofPGPairsR, ofPGTokR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
  refine ⟨hv, ⟨.mEL, [], R'⟩, 12 * (D + 1), rfl, by omega, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
  · have hc0L : ∀ X : List (TokL × ℕ), gsEffCushionLen specL (modePfxL .mEL) X = 0 := fun _ => by simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
    have hc0R : ∀ X : List (TokR × ℕ), gsEffCushionLen specR (modePfxR .mEL) X = 0 := fun _ => by simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
    simp only [s_sweep, hc0L, hc0R, modeIsRight]
    refine ⟨by omega, 4 * (D + 1), 0, 0, 4 * D + 2, false, false, ?_, ?_,
      by omega, by omega, by simp, (fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]), rfl⟩),
      (fun h => by cases h), (fun h => by cases h)⟩
    · refine Or.inl ⟨[(.L0111, D)], [], [], rfl, rfl, ?_, rfl, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    · exact Or.inl ⟨[], R', [], rfl, by simp, rfl, hbitR.symm, rfl⟩
  · have hms := PriorGuarded.sweep_EL_0111 (D + 1) default default
    rw [← target_tm_eq_grd] at hms
    rw [s_sweep, evalStackCfg, evalStackCfg]
    simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul]
    rw [encR_pushB_0100_nil D]
    simpa [encGuardedHalf_nil, encGuardedHalf_cons, specL, specR, Nat.one_mul, PriorGuarded.cfgL] using hms
  · refine Or.inl ⟨[(.L0111, D)], [], [], rfl, rfl, ?_⟩
    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  have h := PriorGuarded.init_reaches_guarded_list_counter_system
  have hs₀ : PriorGuarded.evalListCounterCfg PriorGuarded.startState = evalStackCfg s₀ := by
    rw [evalStackCfg_eq_prior]; rfl
  rwa [← target_tm_eq_grd, hs₀] at h

private def stEq (a b : GuardedStackState StackMode TokL TokR) : Bool :=
  a.mode == b.mode && a.L == b.L && a.R == b.R

private theorem stEq_eq {a b : GuardedStackState StackMode TokL TokR} (h : stEq a b = true) : a = b := by
  rcases a with ⟨ma, La, Ra⟩; rcases b with ⟨mb, Lb, Rb⟩
  simp only [stEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private theorem iter_step_eq (n : ℕ) (s target : GuardedStackState StackMode TokL TokR)
    (h : (match iterGuardedStack stepStack n s with | some s' => stEq s' target | none => false) = true) :
    iterGuardedStack stepStack n s = some target := by
  cases hi : iterGuardedStack stepStack n s with
  | none => simp [hi] at h
  | some s' => simp [hi] at h; exact congrArg some (stEq_eq h)

private theorem iter_add {S : Type*} (f : S → Option S) (a b : ℕ) (s s1 s2 : S)
    (h1 : iterGuardedStack f a s = some s1) (h2 : iterGuardedStack f b s1 = some s2) :
    iterGuardedStack f (a + b) s = some s2 := by
  induction a generalizing s with
  | zero => cases h1; simpa using h2
  | succ a ih =>
      rw [Nat.succ_add]; simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ] at h1 ⊢
      cases hf : f s with | none => rw [hf] at h1; cases h1 | some sm => rw [hf] at h1; exact ih sm h1

private def st_250 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0111, 11)], [(.R0, 0), (.R1, 1)]⟩
private def st_500 : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 2), (.L0111, 11)], [(.R1, 0), (.R0001, 7)]⟩
private def st_750 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0111, 9), (.L0, 1), (.L0111, 17)], [(.R0, 0), (.R1, 1)]⟩
private def st_1000 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0, 1), (.L0111, 12)], [(.R0, 0), (.R1, 0), (.R0001, 23), (.R0, 0), (.R0001, 0), (.R1, 0)]⟩
private def st_1250 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0111, 2), (.L0, 1), (.L0111, 42)], [(.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_1500 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1), (.L0111, 30), (.L0, 1), (.L0111, 23)], [(.R0, 1), (.R1, 1)]⟩
private def st_1750 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0111, 8), (.L0, 1), (.L0111, 54)], [(.R0, 0), (.R1, 3)]⟩
private def st_2000 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0111, 56), (.L0, 1), (.L0111, 15)], [(.R0, 0), (.R1, 0), (.R0001, 0), (.R1, 0)]⟩
private def st_2250 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L1, 0), (.L0111, 34), (.L0, 1), (.L0111, 45)], [(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_2500 : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 0), (.L0111, 12), (.L0, 1), (.L0111, 76)], [(.R0, 1), (.R1, 1)]⟩
private def st_2750 : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 2), (.L0111, 7)], [(.R1, 0), (.R0001, 89), (.R0, 1), (.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_3000 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0111, 67), (.L0, 1), (.L0111, 38)], [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_3250 : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 2), (.L0111, 68)], [(.R1, 0), (.R0001, 47), (.R1, 0)]⟩
private def st_3500 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0111, 24), (.L0, 1), (.L0111, 98)], [(.R1, 0), (.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_3750 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L1, 0), (.L0, 0), (.L1, 0), (.L0111, 2), (.L0, 1), (.L0111, 129)], []⟩
private def st_4000 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0111, 118), (.L0, 1), (.L0111, 22)], [(.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_4250 : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 2), (.L0111, 52)], [(.R1, 0), (.R0001, 96), (.R0, 1), (.R1, 1)]⟩
private def st_4500 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L1, 0), (.L0111, 75), (.L0, 1), (.L0111, 83)], []⟩
private def st_4750 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0111, 53), (.L0, 1), (.L0111, 112)], [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 0), (.R0, 1), (.R1, 1)]⟩
private def st_5000 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0111, 31), (.L0, 1), (.L0111, 143)], []⟩
private def st_5250 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0111, 10), (.L0, 1), (.L0111, 173)], [(.R0, 0), (.R1, 0), (.R0001, 0), (.R1, 0)]⟩
private def st_5500 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.L0111, 178), (.L0, 1), (.L0111, 9)], [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 0), (.R0, 0), (.R1, 0), (.R0001, 0), (.R0, 1), (.R0001, 0), (.R1, 0)]⟩
private def st_5571 : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 2), (.L0111, 170), (.L0, 1), (.L0111, 17)], [(.R0001, 3)]⟩
private theorem ck_250 : iterGuardedStack stepStack 250 s₀ = some st_250 := iter_step_eq 250 s₀ st_250 (by decide)
private theorem reach_250 : iterGuardedStack stepStack 250 s₀ = some st_250 := ck_250
private theorem ck_500 : iterGuardedStack stepStack 250 st_250 = some st_500 := iter_step_eq 250 st_250 st_500 (by decide)
private theorem reach_500 : iterGuardedStack stepStack 500 s₀ = some st_500 :=
  iter_add stepStack 250 250 s₀ st_250 st_500 reach_250 ck_500
private theorem ck_750 : iterGuardedStack stepStack 250 st_500 = some st_750 := iter_step_eq 250 st_500 st_750 (by decide)
private theorem reach_750 : iterGuardedStack stepStack 750 s₀ = some st_750 :=
  iter_add stepStack 500 250 s₀ st_500 st_750 reach_500 ck_750
private theorem ck_1000 : iterGuardedStack stepStack 250 st_750 = some st_1000 := iter_step_eq 250 st_750 st_1000 (by decide)
private theorem reach_1000 : iterGuardedStack stepStack 1000 s₀ = some st_1000 :=
  iter_add stepStack 750 250 s₀ st_750 st_1000 reach_750 ck_1000
private theorem ck_1250 : iterGuardedStack stepStack 250 st_1000 = some st_1250 := iter_step_eq 250 st_1000 st_1250 (by decide)
private theorem reach_1250 : iterGuardedStack stepStack 1250 s₀ = some st_1250 :=
  iter_add stepStack 1000 250 s₀ st_1000 st_1250 reach_1000 ck_1250
private theorem ck_1500 : iterGuardedStack stepStack 250 st_1250 = some st_1500 := iter_step_eq 250 st_1250 st_1500 (by decide)
private theorem reach_1500 : iterGuardedStack stepStack 1500 s₀ = some st_1500 :=
  iter_add stepStack 1250 250 s₀ st_1250 st_1500 reach_1250 ck_1500
private theorem ck_1750 : iterGuardedStack stepStack 250 st_1500 = some st_1750 := iter_step_eq 250 st_1500 st_1750 (by decide)
private theorem reach_1750 : iterGuardedStack stepStack 1750 s₀ = some st_1750 :=
  iter_add stepStack 1500 250 s₀ st_1500 st_1750 reach_1500 ck_1750
private theorem ck_2000 : iterGuardedStack stepStack 250 st_1750 = some st_2000 := iter_step_eq 250 st_1750 st_2000 (by decide)
private theorem reach_2000 : iterGuardedStack stepStack 2000 s₀ = some st_2000 :=
  iter_add stepStack 1750 250 s₀ st_1750 st_2000 reach_1750 ck_2000
private theorem ck_2250 : iterGuardedStack stepStack 250 st_2000 = some st_2250 := iter_step_eq 250 st_2000 st_2250 (by decide)
private theorem reach_2250 : iterGuardedStack stepStack 2250 s₀ = some st_2250 :=
  iter_add stepStack 2000 250 s₀ st_2000 st_2250 reach_2000 ck_2250
private theorem ck_2500 : iterGuardedStack stepStack 250 st_2250 = some st_2500 := iter_step_eq 250 st_2250 st_2500 (by decide)
private theorem reach_2500 : iterGuardedStack stepStack 2500 s₀ = some st_2500 :=
  iter_add stepStack 2250 250 s₀ st_2250 st_2500 reach_2250 ck_2500
private theorem ck_2750 : iterGuardedStack stepStack 250 st_2500 = some st_2750 := iter_step_eq 250 st_2500 st_2750 (by decide)
private theorem reach_2750 : iterGuardedStack stepStack 2750 s₀ = some st_2750 :=
  iter_add stepStack 2500 250 s₀ st_2500 st_2750 reach_2500 ck_2750
private theorem ck_3000 : iterGuardedStack stepStack 250 st_2750 = some st_3000 := iter_step_eq 250 st_2750 st_3000 (by decide)
private theorem reach_3000 : iterGuardedStack stepStack 3000 s₀ = some st_3000 :=
  iter_add stepStack 2750 250 s₀ st_2750 st_3000 reach_2750 ck_3000
private theorem ck_3250 : iterGuardedStack stepStack 250 st_3000 = some st_3250 := iter_step_eq 250 st_3000 st_3250 (by decide)
private theorem reach_3250 : iterGuardedStack stepStack 3250 s₀ = some st_3250 :=
  iter_add stepStack 3000 250 s₀ st_3000 st_3250 reach_3000 ck_3250
private theorem ck_3500 : iterGuardedStack stepStack 250 st_3250 = some st_3500 := iter_step_eq 250 st_3250 st_3500 (by decide)
private theorem reach_3500 : iterGuardedStack stepStack 3500 s₀ = some st_3500 :=
  iter_add stepStack 3250 250 s₀ st_3250 st_3500 reach_3250 ck_3500
private theorem ck_3750 : iterGuardedStack stepStack 250 st_3500 = some st_3750 := iter_step_eq 250 st_3500 st_3750 (by decide)
private theorem reach_3750 : iterGuardedStack stepStack 3750 s₀ = some st_3750 :=
  iter_add stepStack 3500 250 s₀ st_3500 st_3750 reach_3500 ck_3750
private theorem ck_4000 : iterGuardedStack stepStack 250 st_3750 = some st_4000 := iter_step_eq 250 st_3750 st_4000 (by decide)
private theorem reach_4000 : iterGuardedStack stepStack 4000 s₀ = some st_4000 :=
  iter_add stepStack 3750 250 s₀ st_3750 st_4000 reach_3750 ck_4000
private theorem ck_4250 : iterGuardedStack stepStack 250 st_4000 = some st_4250 := iter_step_eq 250 st_4000 st_4250 (by decide)
private theorem reach_4250 : iterGuardedStack stepStack 4250 s₀ = some st_4250 :=
  iter_add stepStack 4000 250 s₀ st_4000 st_4250 reach_4000 ck_4250
private theorem ck_4500 : iterGuardedStack stepStack 250 st_4250 = some st_4500 := iter_step_eq 250 st_4250 st_4500 (by decide)
private theorem reach_4500 : iterGuardedStack stepStack 4500 s₀ = some st_4500 :=
  iter_add stepStack 4250 250 s₀ st_4250 st_4500 reach_4250 ck_4500
private theorem ck_4750 : iterGuardedStack stepStack 250 st_4500 = some st_4750 := iter_step_eq 250 st_4500 st_4750 (by decide)
private theorem reach_4750 : iterGuardedStack stepStack 4750 s₀ = some st_4750 :=
  iter_add stepStack 4500 250 s₀ st_4500 st_4750 reach_4500 ck_4750
private theorem ck_5000 : iterGuardedStack stepStack 250 st_4750 = some st_5000 := iter_step_eq 250 st_4750 st_5000 (by decide)
private theorem reach_5000 : iterGuardedStack stepStack 5000 s₀ = some st_5000 :=
  iter_add stepStack 4750 250 s₀ st_4750 st_5000 reach_4750 ck_5000
private theorem ck_5250 : iterGuardedStack stepStack 250 st_5000 = some st_5250 := iter_step_eq 250 st_5000 st_5250 (by decide)
private theorem reach_5250 : iterGuardedStack stepStack 5250 s₀ = some st_5250 :=
  iter_add stepStack 5000 250 s₀ st_5000 st_5250 reach_5000 ck_5250
private theorem ck_5500 : iterGuardedStack stepStack 250 st_5250 = some st_5500 := iter_step_eq 250 st_5250 st_5500 (by decide)
private theorem reach_5500 : iterGuardedStack stepStack 5500 s₀ = some st_5500 :=
  iter_add stepStack 5250 250 s₀ st_5250 st_5500 reach_5250 ck_5500
private theorem ck_5571 : iterGuardedStack stepStack 71 st_5500 = some st_5571 := iter_step_eq 71 st_5500 st_5571 (by decide)
private theorem reach_5571 : iterGuardedStack stepStack 5571 s₀ = some st_5571 :=
  iter_add stepStack 5500 71 s₀ st_5500 st_5571 reach_5500 ck_5571

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists stepStack s₀ (n := 11) (pred := fun s =>
    decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 12 ∧ 2 ≤ s.L.length + s.R.length)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ (n := 80) (pred := fun s =>
    decide (24 ≤ guardedTotalBitLen specL specR s)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨11, 80, s1, s2, by decide, by decide, by decide, hs1, hs2, by omega, by omega, hp1.2.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide => 2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧ guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide => 2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧ guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have h1 := checkOrbitAt_exists stepStack s₀ (n := 28) (pred := fun s =>
    decide (2 ≤ s.L.length ∧ 12 ≤ guardedStackBitLen specL s.L ∧ guardedStackBitLen specL s.L ≤ 12)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ (n := 86) (pred := fun s =>
    decide (24 ≤ guardedStackBitLen specL s.L)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨28, 86, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, by omega, by omega⟩

private def checkWordSweepL (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.L, stepStack s with | (.L0111, d) :: rest, some s' => decide (3 ≤ d ∧ s'.L == rest) | _, _ => false

private def checkWordSweepR (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.R, stepStack s with | (.R0001, d) :: rest, some s' => decide (3 ≤ d ∧ s'.R == rest) | _, _ => false

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧ ∃ d rest, s_orbL.L = (.L0111, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 80) (pred := checkWordSweepL) (by decide)
  cases hL : s.L with
  | nil => simp [checkWordSweepL, hL] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L0 | L1 => simp [checkWordSweepL, hL] at hchk
      | L0111 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepL, hL, hst] at hchk
          | some s' =>
              simp only [checkWordSweepL, hL, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨80, s, s', by decide, hs, hst, d, rest, hL, hchk.1, (.L0111, d), by rw [hL, hchk.2]⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧ ∃ d rest, s_orbR.R = (.R0001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  have hchk : checkWordSweepR st_5571 = true := by decide
  cases hR : st_5571.R with
  | nil => simp [checkWordSweepR, hR] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | R0 | R1 => simp [checkWordSweepR, hR] at hchk
      | R0001 =>
          cases hst : stepStack st_5571 with
          | none => simp [checkWordSweepR, hR, hst] at hchk
          | some s' =>
              simp only [checkWordSweepR, hR, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨5571, st_5571, s', by decide, reach_5571, hst, d, rest, hR, hchk.1, (.R0001, d), by rw [hR, hchk.2]⟩

private theorem modes_visited_witness :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m; cases m with
  | mBR => obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 0) (pred := fun s => decide (s.mode = .mBR)) (by decide); exact ⟨0, s, by decide, hs, of_decide_eq_true hchk⟩
  | mCR => obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 1) (pred := fun s => decide (s.mode = .mCR)) (by decide); exact ⟨1, s, by decide, hs, of_decide_eq_true hchk⟩
  | mEL => obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ (n := 2) (pred := fun s => decide (s.mode = .mEL)) (by decide); exact ⟨2, s, by decide, hs, of_decide_eq_true hchk⟩

-- Section 6: Audits & Goal
private theorem audit_modes :
    ∃ modes : List StackMode, modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mBR, .mCR, .mEL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧ 1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧ 1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧ 2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧ 1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧ (specL.stride t = 0 → specL.offset t = 1) ∧ ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧ (2 ≤ (specL.word t).length → ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧ 1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧ (specR.stride t = 0 → specR.offset t = 1) ∧ ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧ (2 ≤ (specR.word t).length → ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) :=
  ⟨[.L0111, .L0, .L1], [.R0001, .R0, .R1], by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by cases t <;> decide, fun t => by cases t <;> decide⟩

private theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m; cases m with
  | mBR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mCR => exact ⟨2, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mEL => exact ⟨4, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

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
  refine ⟨0, fun s _ => ?_⟩; rcases s with ⟨m, _, _⟩; cases m <;> simp [evalStackCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 4, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L0111, .R0001,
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

end BusyBeaver.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH
