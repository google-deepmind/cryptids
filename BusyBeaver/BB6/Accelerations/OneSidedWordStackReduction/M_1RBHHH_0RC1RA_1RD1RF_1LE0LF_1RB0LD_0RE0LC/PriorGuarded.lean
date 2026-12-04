/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================

inductive ListCounterMode
  | mAR
  | mER
  | mDL
  deriving DecidableEq, Repr

inductive TokL
  | L01
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L01 => [0, 1]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R01 => [0, 1]
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | _ :: r₂ :: rest => validL (r₂ :: rest)

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R01, _)] => true
  | [(.R1, _)] => true
  | [(.R0, _)] => false
  | (.R01, _) :: (.R01, _) :: _ => false
  | (.R01, _) :: r₂ :: rest => validR (r₂ :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: r₂ :: rest => validR (r₂ :: rest)
  | (.R0, _) :: (.R01, d₂) :: rest => validR ((.R01, d₂) :: rest)
  | (.R0, _) :: _ => false

def headNotR1 : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => false
  | _ => true

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R &&
    match s.mode with
    | .mDL => headNotR1 s.R
    | .mAR => true
    | .mER => true

def pushL1 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, k)]
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | f :: rest => (.L1, k) :: f :: rest

def pushL01 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L01, k)]
  | (.L01, d) :: rest => (.L01, d + k + 1) :: rest
  | f :: rest => (.L01, k) :: f :: rest

def pushR01 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R01, k)]
  | (.R01, d) :: rest => (.R01, d + k + 1) :: rest
  | f :: rest => (.R01, k) :: f :: rest

def pushR1 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, k)]
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | f :: rest => (.R1, k) :: f :: rest

def pushR0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R01, d) :: rest => (.R0, 0) :: (.R01, d) :: rest
  | (.R1, 0) :: rest => pushR01 0 rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest

def bounceR0 (L : List (TokL × ℕ)) (z d₂ : ℕ) (Rs₂ : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  match z with
  | 0 => ⟨.mDL, pushL1 0 L,
      match d₂ with
      | 0 => pushR01 0 (pushR0 Rs₂)
      | d₂' + 1 => (.R01, 0) :: (.R0, 0) :: (.R01, d₂') :: Rs₂⟩
  | 1 => ⟨.mDL, pushL01 0 L,
      match d₂ with
      | 0 => (.R01, 0) :: pushR1 0 Rs₂
      | d₂' + 1 => (.R01, 0) :: (.R1, 0) :: (.R01, d₂') :: Rs₂⟩
  | 2 => ⟨.mDL, pushL01 0 L, (.R01, d₂ + 1) :: Rs₂⟩
  | z' + 3 => ⟨.mDL, pushL01 0 L, (.R01, 0) :: (.R0, z') :: (.R01, d₂) :: Rs₂⟩

def stepRight (isA : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match R with
  | [] => some ⟨.mDL, pushL01 0 L, [(.R01, 0)]⟩
  | (.R1, 0) :: Rs => if isA then none else some ⟨.mDL, L, pushR0 Rs⟩
  | (.R1, d + 1) :: Rs => if isA then none else some ⟨.mDL, L, pushR0 ((.R1, d) :: Rs)⟩
  | (.R01, d) :: Rs => some ⟨.mAR, pushL1 (2 * d + 1) L, Rs⟩
  | (.R0, 0) :: (_, 0) :: [] => some ⟨.mER, pushL01 1 L, []⟩
  | (.R0, 0) :: (_, 0) :: (.R1, 0) :: Rs₃ => some ⟨.mER, pushL01 1 L, Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R1, 1) :: Rs₃ => some ⟨.mDL, pushL01 1 L, pushR0 Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R1, 2) :: Rs₃ => some ⟨.mDL, pushL01 1 L, pushR01 0 Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R1, o' + 3) :: Rs₃ =>
      some ⟨.mDL, pushL01 1 L, (.R01, 0) :: (.R1, o') :: Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R0, 0) :: Rs₃ => some ⟨.mER, pushL01 1 L, Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R0, 1) :: Rs₃ => some ⟨.mER, pushL01 1 L, (.R0, 0) :: Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R0, z₃ + 2) :: (_, d₃) :: Rs₄ =>
      some (bounceR0 (pushL01 1 L) z₃ d₃ Rs₄)
  | (.R0, 0) :: (_, 0) :: _ => none
  | (.R0, 0) :: (_, 1) :: Rs₂ => some ⟨.mDL, pushL01 1 L, pushR0 Rs₂⟩
  | (.R0, 0) :: (_, d₂ + 2) :: Rs₂ =>
      some ⟨.mDL, pushL01 1 L, (.R0, 0) :: (.R01, d₂) :: Rs₂⟩
  | (.R0, z + 1) :: (_, d₂) :: Rs₂ =>
      some (bounceR0 L z d₂ Rs₂)
  | (.R0, _) :: [] => none

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mDL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 1)], s.R⟩
      | (.L01, d) :: Ls => some ⟨.mDL, Ls, pushR01 d s.R⟩
      | (.L1, 0) :: Ls => some ⟨.mER, Ls, pushR0 s.R⟩
      | (.L1, 1) :: [] => some ⟨.mDL, [], pushR01 0 (pushR0 s.R)⟩
      | (.L1, 1) :: (_, 0) :: Ls₂ => some ⟨.mDL, pushL1 0 Ls₂, pushR01 0 (pushR0 s.R)⟩
      | (.L1, 1) :: (_, d₂ + 1) :: Ls₂ => some ⟨.mER, (.L01, d₂ + 2) :: Ls₂, s.R⟩
      | (.L1, 2) :: Ls => some ⟨.mER, pushL01 0 Ls, pushR0 s.R⟩
      | (.L1, 3) :: Ls => some ⟨.mER, (.L01, 0) :: (.L1, 0) :: Ls, pushR0 s.R⟩
      | (.L1, 4) :: Ls => some ⟨.mER, (.L01, 0) :: (.L1, 1) :: Ls, pushR0 s.R⟩
      | (.L1, 5) :: Ls => some ⟨.mER, (.L01, 0) :: (.L1, 2) :: Ls, pushR0 s.R⟩
      | (.L1, d + 6) :: Ls =>
          match s.R with
          | [] => some ⟨.mER, (.L01, 0) :: (.L1, d) :: Ls, [(.R0, 0), (.R01, 2)]⟩
          | _ :: _ => some ⟨.mER, (.L01, 0) :: (.L1, d + 3) :: Ls, pushR0 s.R⟩
  | .mAR => stepRight true s.L s.R
  | .mER => stepRight false s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.L1, 1)], [(.R01, 1)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

-- ============================================================================
-- Section 2: Oriented Mode Decoding & Encoding Algebra
-- ============================================================================

def modeIsRight : ListCounterMode → Bool
  | .mAR => true
  | .mER => true
  | .mDL => false

def modePfxL : ListCounterMode → List (Fin 2) := fun _ => []
def modePfxR : ListCounterMode → List (Fin 2) := fun _ => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (encCounterHalf specL s.L) {{0}}> (encCounterHalf specR s.R)
  | .mER => (encCounterHalf specL s.L) {{4}}> (encCounterHalf specR s.R)
  | .mDL => (encCounterHalf specL s.L) <{{3}} (encCounterHalf specR s.R)

private theorem list_pow_zero {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl

private theorem list_pow_one {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := by
  change l ++ [] = l
  exact List.append_nil l

private theorem list_pow_succ_left {α : Type*} (l : List α) (n : ℕ) :
    l ^ (n + 1) = l ++ (l ^ n) := rfl

private theorem list_pow_add {α : Type*} (l : List α) (m n : ℕ) :
    l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => change l ^ (0 + n) = [] ++ (l ^ n); simp
  | succ m ih =>
      rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

private theorem append_assoc_lb (a b : List (Fin 2)) (s : ListBlank (Fin 2)) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext
  intro i
  cases i <;> rfl

private theorem default_head_lb : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_lb : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem cons_inj_lb {a b : Fin 2} {x y : ListBlank (Fin 2)}
    (h : a >> x = b >> y) : a = b ∧ x = y :=
  ⟨by simpa [ListBlank.head_cons] using congrArg ListBlank.head h,
   by simpa [ListBlank.tail_cons] using congrArg ListBlank.tail h⟩

private theorem evalRecL_L01 (d : ℕ) :
    evalCounterRecord specL (.L01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRecL_L1 (d : ℕ) :
    evalCounterRecord specL (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRecR_R01 (d : ℕ) :
    evalCounterRecord specR (.R01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem evalRecR_R0 (d : ℕ) :
    evalCounterRecord specR (.R0, d) = ([0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem evalRecR_R1 (d : ℕ) :
    evalCounterRecord specR (.R1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encR_nil : encCounterHalf specR [] = default := rfl

private theorem encL_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, d) :: Ls) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L01]

private theorem encL_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: Ls) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L1]

private theorem encR_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R01, d) :: Rs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R01]

private theorem encR_R0 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: Rs) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R0]

private theorem encR_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: Rs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R1]

private theorem pow_len {α : Type*} (w : List α) (n : ℕ) :
    (w ^ n).length = w.length * n := by
  induction n with
  | zero => rw [list_pow_zero]; simp
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.mul_succ]; omega

private theorem recLenL_L01 (d : ℕ) : recordBitLen specL (.L01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecL_L01, pow_len]

private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp [recordBitLen, evalRecL_L1, pow_len]

private theorem recLenR_R01 (d : ℕ) : recordBitLen specR (.R01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecR_R01, pow_len]

private theorem recLenR_R0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R0, pow_len]

private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R1, pow_len]

private theorem strideL_eq (t : TokL) : specL.stride t = 1 := rfl
private theorem strideR_eq (t : TokR) : specR.stride t = 1 := rfl
private theorem bodyLen_L01 : (specL.body .L01).length = 2 := rfl
private theorem bodyLen_L1  : (specL.body .L1).length  = 1 := rfl
private theorem bodyLen_R01 : (specR.body .R01).length = 2 := rfl
private theorem bodyLen_R0  : (specR.body .R0).length  = 1 := rfl
private theorem bodyLen_R1  : (specR.body .R1).length  = 1 := rfl

private theorem stkLen_append {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok)
    (a b : List (Tok × ℕ)) :
    stackRecordBitLen spec (a ++ b) = stackRecordBitLen spec a + stackRecordBitLen spec b := by
  induction a with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp only [List.cons_append, stackRecordBitLen, ih]; omega

-- ============================================================================
-- Section 3: Validity Preservation & Push Helper Soundness
-- ============================================================================

private theorem validL_tail {f : TokL × ℕ} {Ls : List (TokL × ℕ)} (h : validL (f :: Ls) = true) :
    validL Ls = true := by
  rcases f with ⟨t, d⟩
  cases Ls with
  | nil => rfl
  | cons g rest =>
      rcases g with ⟨t2, d2⟩
      cases t <;> cases t2 <;> simp [validL] at h ⊢ <;> exact h

private theorem validR_tail {f : TokR × ℕ} {Rs : List (TokR × ℕ)} (h : validR (f :: Rs) = true) :
    validR Rs = true := by
  rcases f with ⟨t, d⟩
  cases Rs with
  | nil => rfl
  | cons g rest =>
      rcases g with ⟨t2, d2⟩
      cases t <;> cases t2 <;> simp [validR] at h ⊢ <;> exact h

private theorem validL_pushL1 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL1 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          cases rest with
          | nil => rfl
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 <;> simp [validL] at h <;> simpa [pushL1, validL] using h
      | L01 => simpa [pushL1, validL] using h

private theorem validL_pushL01 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL01 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 =>
          cases rest with
          | nil => rfl
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 <;> simp [validL] at h <;> simpa [pushL01, validL] using h
      | L1 => simpa [pushL01, validL] using h

private theorem pushL1_zero_pushL01_one (L₀ : List (TokL × ℕ)) :
    pushL1 0 (pushL01 1 L₀) = [(.L1, 0)] ++ pushL01 1 L₀ := by
  cases L₀ with
  | nil => rfl
  | cons f rs => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem pushL01_zero_pushL01_one (L₀ : List (TokL × ℕ)) :
    pushL01 0 (pushL01 1 L₀) = pushL01 2 L₀ := by
  cases L₀ with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 => simp [pushL01]
      | L1 => rfl

private theorem encL_pushL1 (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 k L) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL1, encL_L1, encL_nil]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [pushL1, encL_L1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | L01 => simp [pushL1, encL_L1]

private theorem encL_pushL01 (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL01 k L) =
      (([0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL01, encL_L01, encL_nil]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 =>
          simp only [pushL01, encL_L01]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | L1 => simp [pushL01, encL_L01]

private theorem validR_pushR01 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR01 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          cases rest with
          | nil => rfl
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 <;> simp [validR] at h <;> simpa [pushR01, validR] using h
      | R0 => simpa [pushR01, validR] using h
      | R1 => simpa [pushR01, validR] using h

private theorem headNotR1_pushR01 (k : ℕ) (R : List (TokR × ℕ)) :
    headNotR1 (pushR01 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem encR_pushR01 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR01 k R) =
      (([0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR01, encR_R01, encR_nil]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          simp only [pushR01, encR_R01]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | R0 => simp [pushR01, encR_R01]
      | R1 => simp [pushR01, encR_R01]

private theorem validR_pushR1 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR1 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          cases rest with
          | nil => rfl
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 <;> simp [validR] at h <;> simpa [pushR1, validR] using h
      | R01 => simpa [pushR1, validR] using h
      | R0 => simpa [pushR1, validR] using h

private theorem validR_cons_R01_pushR1 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR ((.R01, 0) :: pushR1 k R) = true := by
  have hp := validR_pushR1 k h
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simpa [pushR1, validR] using hp

private theorem encR_pushR1 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR1 k R) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR1, encR_R1, encR_nil]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [pushR1, encR_R1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | R01 => simp [pushR1, encR_R1]
      | R0 => simp [pushR1, encR_R1]

private theorem validR_pushR0 {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR0 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          cases rest with
          | nil => simp [validR] at h
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 <;> simp [validR] at h
              simpa [pushR0, validR] using h
      | R01 => simpa [pushR0, validR] using h
      | R1 =>
          cases d with
          | zero => exact validR_pushR01 0 (validR_tail h)
          | succ d' =>
              have hsub : validR ((.R1, d') :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons g rest2 =>
                    rcases g with ⟨t2, d2⟩
                    cases t2 <;> simp [validR] at h ⊢ <;> exact h
              simpa [pushR0, validR] using hsub

private theorem headNotR1_pushR0 (R : List (TokR × ℕ)) :
    headNotR1 (pushR0 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => rfl
      | R01 => rfl
      | R1 =>
          cases d with
          | zero => exact headNotR1_pushR01 0 rest
          | succ _ => rfl

private theorem encR_pushR0 (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR0 R) = (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR0, encR_nil, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          simp only [pushR0, encR_R0]
          rw [show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add, append_assoc_lb]
          simp [list_pow_one, ListBlank.append]
      | R01 =>
          simp [pushR0, encR_R0, encR_R01, list_pow_one, ListBlank.append]
      | R1 =>
          cases d with
          | zero =>
              simp [pushR0, encR_pushR01, encR_R1, list_pow_one, ListBlank.append]
          | succ d' =>
              simp only [pushR0, encR_R01, encR_R1]
              rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([1] : List (Fin 2)) (d' + 1)]
              simp [ListBlank.append]

-- ============================================================================
-- Section 4: Merged (`NoAdjStride0` + `NoTripleCommute`), Anchored, Injectivity,
--            and `IsTrulyNowhereDenseFamily` (`NoFactor [0, 0, 1]`)
-- ============================================================================

private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true →
    MergedCounterSide specL L
  | [], _ => trivial
  | [_], _ => by simp [MergedCounterSide, specL]
  | (.L01, _) :: (.L01, _) :: _, h => by simp [validL] at h
  | (.L1, _) :: (.L1, _) :: _, h => by simp [validL] at h
  | (.L01, d₁) :: (.L1, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]
  | (.L1, d₁) :: (.L01, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]

private theorem anchoredL_all : ∀ (L : List (TokL × ℕ)), AnchoredCounterSide specL L
  | [] => trivial
  | [(.L01, d)] => by
      simp only [AnchoredCounterSide, evalRecL_L01]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | [(.L1, d)] => by
      simp only [AnchoredCounterSide, evalRecL_L1]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | _ :: r₂ :: rest => anchoredL_all (r₂ :: rest)

private theorem mergedR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true →
    MergedCounterSide specR R
  | [], _ => trivial
  | [(.R01, _)], _ => by simp [MergedCounterSide, specR]
  | [(.R1, _)], _ => by simp [MergedCounterSide, specR]
  | [(.R0, _)], h => by simp [validR] at h
  | (.R01, _) :: (.R01, _) :: _, h => by simp [validR] at h
  | (.R1, _) :: (.R1, _) :: _, h => by simp [validR] at h
  | (.R0, _) :: (.R0, _) :: _, h => by simp [validR] at h
  | (.R0, _) :: (.R1, _) :: _, h => by simp [validR] at h
  | (.R01, _) :: (.R0, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]
  | (.R01, _) :: (.R1, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]
  | (.R1, _) :: (.R01, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]
  | (.R1, _) :: (.R0, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]
  | (.R0, _) :: (.R01, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]

private theorem anchoredR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true →
    AnchoredCounterSide specR R
  | [], _ => trivial
  | [(.R01, d)], _ => by
      simp only [AnchoredCounterSide, evalRecR_R01]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | [(.R1, d)], _ => by
      simp only [AnchoredCounterSide, evalRecR_R1]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | [(.R0, _)], h => by simp [validR] at h
  | r₁ :: r₂ :: rest, h =>
      anchoredR_of_validR (R := r₂ :: rest) (validR_tail (f := r₁) (Rs := r₂ :: rest) h)

private theorem encL_ne_default : ∀ {L : List (TokL × ℕ)}, L ≠ [] →
    encCounterHalf specL L ≠ default
  | [], hne => absurd rfl hne
  | (.L01, d) :: Ls, _ => by
      intro h
      rw [encL_L01, list_pow_succ_left, append_assoc_lb] at h
      have h1 := congrArg (fun x => x.tail.head) h
      simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, default_head_lb, default_tail_lb] at h1
  | (.L1, d) :: Ls, _ => by
      intro h
      rw [encL_L1, list_pow_succ_left, append_assoc_lb] at h
      have h0 := congrArg ListBlank.head h
      simp [ListBlank.append, ListBlank.head_cons, default_head_lb] at h0

private theorem encL_head_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L01, d) :: Ls)).head = 0 := by
  rw [encL_L01, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem encL_head_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L1, d) :: Ls)).head = 1 := by
  rw [encL_L1, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem pow01_inj {d₁ d₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)}
    (h1 : ¬(t₁.head = 0 ∧ t₁.tail.head = 1))
    (h2 : ¬(t₂.head = 0 ∧ t₂.tail.head = 1))
    (heq : (([0, 1] : List (Fin 2)) ^ (d₁ + 1)) +> t₁ =
           (([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> t₂) :
    d₁ = d₂ ∧ t₁ = t₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          simp only [Nat.zero_add, list_pow_one, ListBlank.append] at heq
          exact ⟨rfl, (cons_inj_lb (cons_inj_lb heq).2).2⟩
      | succ d₂ =>
          rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          have heq' := (cons_inj_lb (cons_inj_lb heq).2).2
          rw [list_pow_succ_left, append_assoc_lb] at heq'
          exfalso; apply h1; rw [heq']
          simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
  | succ d₁ ih =>
      cases d₂ with
      | zero =>
          rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([0, 1] : List (Fin 2)) (d₁ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          have heq' := (cons_inj_lb (cons_inj_lb heq).2).2
          rw [list_pow_succ_left, append_assoc_lb] at heq'
          exfalso; apply h2; rw [← heq']
          simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
      | succ d₂ =>
          rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d₁ + 1), append_assoc_lb,
              list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          obtain ⟨hd, ht⟩ := ih ((cons_inj_lb (cons_inj_lb heq).2).2)
          exact ⟨congrArg Nat.succ hd, ht⟩

private theorem pow1_inj {d₁ d₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)}
    (h1 : t₁.head = 0) (h2 : t₂.head = 0)
    (heq : (([1] : List (Fin 2)) ^ (d₁ + 1)) +> t₁ =
           (([1] : List (Fin 2)) ^ (d₂ + 1)) +> t₂) :
    d₁ = d₂ ∧ t₁ = t₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          simp only [Nat.zero_add, list_pow_one, ListBlank.append] at heq
          exact ⟨rfl, (cons_inj_lb heq).2⟩
      | succ d₂ =>
          rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([1] : List (Fin 2)) (d₂ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          have heq' := (cons_inj_lb heq).2
          rw [list_pow_succ_left, append_assoc_lb] at heq'
          have hh := congrArg ListBlank.head heq'
          rw [h1] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh
  | succ d₁ ih =>
      cases d₂ with
      | zero =>
          rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([1] : List (Fin 2)) (d₁ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          have heq' := (cons_inj_lb heq).2
          rw [list_pow_succ_left, append_assoc_lb] at heq'
          have hh := congrArg ListBlank.head heq'
          rw [h2] at hh; simp [ListBlank.append, ListBlank.head_cons] at hh
      | succ d₂ =>
          rw [list_pow_succ_left ([1] : List (Fin 2)) (d₁ + 1), append_assoc_lb,
              list_pow_succ_left ([1] : List (Fin 2)) (d₂ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          obtain ⟨hd, ht⟩ := ih ((cons_inj_lb heq).2)
          exact ⟨congrArg Nat.succ hd, ht⟩

private theorem encL_not_01_of_not_L01 {L : List (TokL × ℕ)} (h : ∀ d r, L ≠ (.L01, d) :: r) :
    ¬((encCounterHalf specL L).head = 0 ∧ (encCounterHalf specL L).tail.head = 1) := by
  cases L with
  | nil => simp [encL_nil, default_head_lb, default_tail_lb]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 => exact absurd rfl (h d rs)
      | L1 => simp [encL_head_L1]

private theorem encL_head0_of_not_L1 {L : List (TokL × ℕ)} (h : ∀ d r, L ≠ (.L1, d) :: r) :
    (encCounterHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (h d rs)
      | L01 => exact encL_head_L01 d rs

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, heq => absurd heq.symm (encL_ne_default (by simp))
  | _ :: _, [], _, _, heq => absurd heq (encL_ne_default (by simp))
  | (.L01, d₁) :: Ls₁, (.L1, d₂) :: Ls₂, _, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [encL_head_L01, encL_head_L1] at hh; cases hh
  | (.L1, d₁) :: Ls₁, (.L01, d₂) :: Ls₂, _, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [encL_head_L1, encL_head_L01] at hh; cases hh
  | (.L01, d₁) :: Ls₁, (.L01, d₂) :: Ls₂, h1, h2, heq => by
      rw [encL_L01, encL_L01] at heq
      have hn1 : ∀ d r, Ls₁ ≠ (.L01, d) :: r := fun d r hE => by subst hE; simp [validL] at h1
      have hn2 : ∀ d r, Ls₂ ≠ (.L01, d) :: r := fun d r hE => by subst hE; simp [validL] at h2
      obtain ⟨rfl, hrest⟩ := pow01_inj (encL_not_01_of_not_L01 hn1) (encL_not_01_of_not_L01 hn2) heq
      rw [encL_inj (validL_tail h1) (validL_tail h2) hrest]
  | (.L1, d₁) :: Ls₁, (.L1, d₂) :: Ls₂, h1, h2, heq => by
      rw [encL_L1, encL_L1] at heq
      have hn1 : ∀ d r, Ls₁ ≠ (.L1, d) :: r := fun d r hE => by subst hE; simp [validL] at h1
      have hn2 : ∀ d r, Ls₂ ≠ (.L1, d) :: r := fun d r hE => by subst hE; simp [validL] at h2
      obtain ⟨rfl, hrest⟩ := pow1_inj (encL_head0_of_not_L1 hn1) (encL_head0_of_not_L1 hn2) heq
      rw [encL_inj (validL_tail h1) (validL_tail h2) hrest]

private theorem encR_has_one : ∀ {R : List (TokR × ℕ)}, validR R = true → R ≠ [] →
    ∃ i : ℕ, (encCounterHalf specR R).nth i = 1
  | [], _, hne => absurd rfl hne
  | (.R01, d) :: Rs, _, _ =>
      ⟨1, by
        rw [encR_R01, list_pow_succ_left, append_assoc_lb]
        simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]⟩
  | (.R1, d) :: Rs, _, _ =>
      ⟨0, by
        rw [encR_R1, list_pow_succ_left, append_assoc_lb]
        simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]⟩
  | [(.R0, _)], h, _ => by simp [validR] at h
  | (.R0, d) :: r₂ :: rest, h, _ => by
      obtain ⟨i, hi⟩ := encR_has_one (validR_tail h) (by simp)
      refine ⟨(d + 1) + i, ?_⟩
      rw [encR_R0]
      have hnth : ∀ (k : ℕ) (t : ListBlank (Fin 2)),
          ((([0] : List (Fin 2)) ^ k) +> t).nth (k + i) = t.nth i := by
        intro k t
        induction k with
        | zero => rw [list_pow_zero]; simp
        | succ k ihk =>
            rw [list_pow_succ_left, append_assoc_lb, Nat.succ_add]
            simpa [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons] using ihk
      exact (hnth (d + 1) (encCounterHalf specR (r₂ :: rest))).trans hi

private theorem encR_ne_default {R : List (TokR × ℕ)} (h : validR R = true) (hne : R ≠ []) :
    encCounterHalf specR R ≠ default := by
  intro heq
  obtain ⟨i, hi⟩ := encR_has_one h hne
  rw [heq] at hi
  change (0 : Fin 2) = 1 at hi
  cases hi

private theorem encR_head_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    (encCounterHalf specR ((.R01, d) :: Rs)).head = 0 ∧
    (encCounterHalf specR ((.R01, d) :: Rs)).tail.head = 1 := by
  rw [encR_R01, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encR_head_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    (encCounterHalf specR ((.R1, d) :: Rs)).head = 1 := by
  rw [encR_R1, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem encR_head_R0 {d : ℕ} {Rs : List (TokR × ℕ)} (h : validR ((.R0, d) :: Rs) = true) :
    (encCounterHalf specR ((.R0, d) :: Rs)).head = 0 ∧
    (encCounterHalf specR ((.R0, d) :: Rs)).tail.head = 0 := by
  cases Rs with
  | nil => simp [validR] at h
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg <;> simp [validR] at h
      cases d with
      | zero =>
          simp only [encR_R0, Nat.zero_add, list_pow_one, ListBlank.append, ListBlank.head_cons,
            ListBlank.tail_cons, (encR_head_R01 dg gs).1, and_self]
      | succ d' =>
          rw [encR_R0, list_pow_succ_left ([0] : List (Fin 2)) (d' + 1), append_assoc_lb,
              list_pow_succ_left ([0] : List (Fin 2)) d', append_assoc_lb]
          simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encR_not_01_of_not_R01 {R : List (TokR × ℕ)}
    (hv : validR R = true) (h : ∀ d r, R ≠ (.R01, d) :: r) :
    ¬((encCounterHalf specR R).head = 0 ∧ (encCounterHalf specR R).tail.head = 1) := by
  cases R with
  | nil => simp [encR_nil, default_head_lb, default_tail_lb]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 => exact absurd rfl (h d rs)
      | R1 => simp [encR_head_R1]
      | R0 => simp [(encR_head_R0 hv).2]

private theorem encR_head0_of_not_R1 {R : List (TokR × ℕ)}
    (hv : validR R = true) (h : ∀ d r, R ≠ (.R1, d) :: r) :
    (encCounterHalf specR R).head = 0 := by
  cases R with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (h d rs)
      | R01 => exact (encR_head_R01 d rs).1
      | R0 => exact (encR_head_R0 hv).1

private theorem pow0_R01_inj {z₁ z₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)}
    (h1 : t₁.head = 0 ∧ t₁.tail.head = 1)
    (h2 : t₂.head = 0 ∧ t₂.tail.head = 1)
    (heq : (([0] : List (Fin 2)) ^ (z₁ + 1)) +> t₁ =
           (([0] : List (Fin 2)) ^ (z₂ + 1)) +> t₂) :
    z₁ = z₂ ∧ t₁ = t₂ := by
  induction z₁ generalizing z₂ with
  | zero =>
      cases z₂ with
      | zero =>
          simp only [Nat.zero_add, list_pow_one, ListBlank.append] at heq
          exact ⟨rfl, (cons_inj_lb heq).2⟩
      | succ z₂ =>
          rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([0] : List (Fin 2)) (z₂ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          have heq' := (cons_inj_lb heq).2
          cases z₂ with
          | zero =>
              simp only [Nat.zero_add, list_pow_one, ListBlank.append] at heq'
              have hth := congrArg (fun x => x.tail.head) heq'
              rw [h1.2, ListBlank.tail_cons, h2.1] at hth; cases hth
          | succ z₂' =>
              rw [list_pow_succ_left ([0] : List (Fin 2)) (z₂' + 1), append_assoc_lb,
                  list_pow_succ_left ([0] : List (Fin 2)) z₂', append_assoc_lb] at heq'
              have hth := congrArg (fun x => x.tail.head) heq'
              rw [h1.2] at hth
              simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons] at hth
  | succ z₁ ih =>
      cases z₂ with
      | zero =>
          rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([0] : List (Fin 2)) (z₁ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          have heq' := (cons_inj_lb heq).2
          cases z₁ with
          | zero =>
              simp only [Nat.zero_add, list_pow_one, ListBlank.append] at heq'
              have hth := congrArg (fun x => x.tail.head) heq'
              rw [h2.2, ListBlank.tail_cons, h1.1] at hth; cases hth
          | succ z₁' =>
              rw [list_pow_succ_left ([0] : List (Fin 2)) (z₁' + 1), append_assoc_lb,
                  list_pow_succ_left ([0] : List (Fin 2)) z₁', append_assoc_lb] at heq'
              have hth := congrArg (fun x => x.tail.head) heq'
              rw [h2.2] at hth
              simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons] at hth
      | succ z₂ =>
          rw [list_pow_succ_left ([0] : List (Fin 2)) (z₁ + 1), append_assoc_lb,
              list_pow_succ_left ([0] : List (Fin 2)) (z₂ + 1), append_assoc_lb] at heq
          simp only [ListBlank.append] at heq
          obtain ⟨hz, ht⟩ := ih ((cons_inj_lb heq).2)
          exact ⟨congrArg Nat.succ hz, ht⟩

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h2, heq => absurd heq.symm (encR_ne_default h2 (by simp))
  | _ :: _, [], h1, _, heq => absurd heq (encR_ne_default h1 (by simp))
  | (t₁, d₁) :: Rs₁, (t₂, d₂) :: Rs₂, h1, h2, heq => by
      have hh := congrArg ListBlank.head heq
      have hth := congrArg (fun x => x.tail.head) heq
      cases t₁ with
      | R1 =>
          cases t₂ with
          | R01 => rw [encR_head_R1, (encR_head_R01 d₂ Rs₂).1] at hh; cases hh
          | R0 => rw [encR_head_R1, (encR_head_R0 h2).1] at hh; cases hh
          | R1 =>
              rw [encR_R1, encR_R1] at heq
              have hn1 : ∀ d r, Rs₁ ≠ (.R1, d) :: r := fun d r hE => by subst hE; simp [validR] at h1
              have hn2 : ∀ d r, Rs₂ ≠ (.R1, d) :: r := fun d r hE => by subst hE; simp [validR] at h2
              obtain ⟨rfl, hrest⟩ := pow1_inj
                (encR_head0_of_not_R1 (validR_tail h1) hn1)
                (encR_head0_of_not_R1 (validR_tail h2) hn2) heq
              rw [encR_inj (validR_tail h1) (validR_tail h2) hrest]
      | R01 =>
          cases t₂ with
          | R1 => rw [(encR_head_R01 d₁ Rs₁).1, encR_head_R1] at hh; cases hh
          | R0 => rw [(encR_head_R01 d₁ Rs₁).2, (encR_head_R0 h2).2] at hth; cases hth
          | R01 =>
              rw [encR_R01, encR_R01] at heq
              have hn1 : ∀ d r, Rs₁ ≠ (.R01, d) :: r := fun d r hE => by subst hE; simp [validR] at h1
              have hn2 : ∀ d r, Rs₂ ≠ (.R01, d) :: r := fun d r hE => by subst hE; simp [validR] at h2
              obtain ⟨rfl, hrest⟩ := pow01_inj
                (encR_not_01_of_not_R01 (validR_tail h1) hn1)
                (encR_not_01_of_not_R01 (validR_tail h2) hn2) heq
              rw [encR_inj (validR_tail h1) (validR_tail h2) hrest]
      | R0 =>
          cases t₂ with
          | R1 => rw [(encR_head_R0 h1).1, encR_head_R1] at hh; cases hh
          | R01 => rw [(encR_head_R0 h1).2, (encR_head_R01 d₂ Rs₂).2] at hth; cases hth
          | R0 =>
              have hr1 : ∃ d' gs, Rs₁ = (.R01, d') :: gs := by
                cases Rs₁ with
                | nil => simp [validR] at h1
                | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at h1; exact ⟨dg, gs, rfl⟩
              have hr2 : ∃ d' gs, Rs₂ = (.R01, d') :: gs := by
                cases Rs₂ with
                | nil => simp [validR] at h2
                | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at h2; exact ⟨dg, gs, rfl⟩
              rcases hr1 with ⟨da, gsa, hEq1⟩
              rcases hr2 with ⟨db, gsb, hEq2⟩
              rw [encR_R0, encR_R0] at heq
              obtain ⟨rfl, hrest⟩ := pow0_R01_inj
                (by rw [hEq1]; exact encR_head_R01 da gsa)
                (by rw [hEq2]; exact encR_head_R01 db gsb) heq
              rw [encR_inj (validR_tail h1) (validR_tail h2) hrest]

private theorem listblank_cons_head_tail (t : ListBlank (Fin 2)) : t.head >> t.tail = t := by
  apply ListBlank.ext
  intro i
  cases i with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons]
  | succ i => simp [ListBlank.nth_succ, ListBlank.tail_cons]

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at hv₁ hv₂
  have hq := congrArg Cfg.q heq
  cases m₁ <;> cases m₂ <;> simp [evalListCounterCfg] at hq heq
  · rcases heq with ⟨hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj hv₁.1.1 hv₂.1.1 hL, encR_inj hv₁.1.2 hv₂.1.2 hR]
  · rcases heq with ⟨hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj hv₁.1.1 hv₂.1.1 hL, encR_inj hv₁.1.2 hv₂.1.2 hR]
  · rcases heq with ⟨hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj hv₁.1.1 hv₂.1.1 hL, encR_inj hv₁.1.2 hv₂.1.2 hR]

private def No001 (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private theorem no001_default : No001 default := by
  intro pos ⟨_, _, h2⟩
  change (0 : Fin 2) = 1 at h2
  cases h2

private theorem no001_cons1 {t : ListBlank (Fin 2)} (ht : No001 t) :
    No001 ((1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_zero, ListBlank.head_cons] at h0
  | p + 1 =>
      simp only [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 1 + 1 = (p + 1) + 1 from rfl, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 1 + 2 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_cons01 {t : ListBlank (Fin 2)} (ht : No001 t) :
    No001 ((0 : Fin 2) >> (1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | 1 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h0
  | p + 2 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 2 + 1 = (p + 1) + 2 by omega,
          ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 2 + 2 = (p + 2) + 2 by omega,
          ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_pow1 (d : ℕ) {t : ListBlank (Fin 2)} (ht : No001 t) :
    No001 ((([1] : List (Fin 2)) ^ (d + 1)) +> t) := by
  induction d with
  | zero => simpa [list_pow_one, ListBlank.append] using no001_cons1 ht
  | succ d ih =>
      rw [list_pow_succ_left ([1] : List (Fin 2)) (d + 1), append_assoc_lb]
      simpa [ListBlank.append] using no001_cons1 ih

private theorem no001_pow01 (d : ℕ) {t : ListBlank (Fin 2)} (ht : No001 t) :
    No001 ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> t) := by
  induction d with
  | zero => simpa [list_pow_one, ListBlank.append] using no001_cons01 ht
  | succ d ih =>
      rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      simpa [ListBlank.append] using no001_cons01 ih

private theorem no001_encL : ∀ (L : List (TokL × ℕ)), No001 (encCounterHalf specL L)
  | [] => no001_default
  | (.L01, d) :: Ls => by rw [encL_L01]; exact no001_pow01 d (no001_encL Ls)
  | (.L1, d) :: Ls => by rw [encL_L1]; exact no001_pow1 d (no001_encL Ls)

theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encL s.L pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 5: Multi-Step & `GLCFinalStepDir` Execution Lemmas on `target_tm`
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem glcDir_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (hn : 1 ≤ n) (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : GLCFinalStepDir target_tm c₂ n d) :
    GLCFinalStepDir target_tm c₁ (m + n) d := by
  rcases h2 with ⟨cp, hcp, hmv⟩
  refine ⟨cp, ?_, hmv⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact ms_add h1 hcp

private theorem finish_E1 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (l {{4}}> ((1 : Fin 2) >> r))) :
    multiStep target_tm c (kp + 1) = some (l <{{3}} ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.left := by
  refine ⟨?_, ⟨l {{4}}> ((1 : Fin 2) >> r), hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem finish_F0 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (l {{5}}> ((0 : Fin 2) >> r))) :
    multiStep target_tm c (kp + 1) = some (((0 : Fin 2) >> l) {{4}}> r) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.right := by
  refine ⟨?_, ⟨l {{5}}> ((0 : Fin 2) >> r), hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem finish_F0_left {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (((0 : Fin 2) >> l) <{{5}} r)) :
    multiStep target_tm c (kp + 1) = some (((0 : Fin 2) >> l) {{4}}> r) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.right := by
  refine ⟨?_, ⟨((0 : Fin 2) >> l) <{{5}} r, hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem finish_B1 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (l {{1}}> ((1 : Fin 2) >> r))) :
    multiStep target_tm c (kp + 1) = some (((1 : Fin 2) >> l) {{0}}> r) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.right := by
  refine ⟨?_, ⟨l {{1}}> ((1 : Fin 2) >> r), hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_mDL_L01 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ((((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} r) (2 * (d + 1)) =
      some (l <{{3}} (((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) := by
  induction d generalizing r with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
        step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
        default_head_lb, default_tail_lb, zero_cons_default_lb]
  | succ d ih =>
      rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          ((([0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} r) 2 =
          some ((((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} (([0, 1] : List (Fin 2)) +> r)) := by
        simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
          step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
          ListBlank.append, default_head_lb, default_tail_lb, zero_cons_default_lb]
      have h2 := ih (([0, 1] : List (Fin 2)) +> r)
      have hpow : (([0, 1] : List (Fin 2)) ^ (d + 1)) +> (([0, 1] : List (Fin 2)) +> r) =
          (([0, 1] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [← append_assoc_lb, show ([0, 1] : List (Fin 2)) ^ (d + 2) =
          (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ [0, 1] by
            have := list_pow_add ([0, 1] : List (Fin 2)) (d + 1) 1
            simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 2 * (d + 1 + 1) = 2 + 2 * (d + 1) by omega]
      exact ms_add h1 h2

theorem step_mAR_R01 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{0}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) (2 * (d + 1)) =
      some ((((([1] : List (Fin 2)) ^ (2 * d + 2)) +> l)) {{0}}> r) := by
  induction d generalizing l with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, Nat.mul_zero, ListBlank.append,
        list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append]
      simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
        step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
        ListBlank.append, default_head_lb, default_tail_lb, zero_cons_default_lb]
  | succ d ih =>
      rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          (l {{0}}> (([0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) 2 =
          some (((([1] : List (Fin 2)) ^ 2) +> l) {{0}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) := by
        simp only [list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append, ListBlank.append,
          ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
          step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
          default_head_lb, default_tail_lb, zero_cons_default_lb]
      have h2 := ih ((([1] : List (Fin 2)) ^ 2) +> l)
      have hpow : (([1] : List (Fin 2)) ^ (2 * d + 2)) +> ((([1] : List (Fin 2)) ^ 2) +> l) =
          (([1] : List (Fin 2)) ^ (2 * (d + 1) + 2)) +> l := by
        rw [← append_assoc_lb, ← list_pow_add, show (2 * d + 2) + 2 = 2 * (d + 1) + 2 by omega]
      rw [hpow] at h2
      rw [show 2 * (d + 1 + 1) = 2 + 2 * (d + 1) by omega]
      exact ms_add h1 h2

private theorem step_mRight_R01 (q : Fin 6) (hq : q = 0 ∨ q = 4) (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{q}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) (2 * (d + 1)) =
      some ((((([1] : List (Fin 2)) ^ (2 * d + 2)) +> l)) {{0}}> r) := by
  rcases hq with rfl | rfl
  · exact step_mAR_R01 d l r
  · cases d with
    | zero =>
        simp only [list_pow_one, Nat.zero_add, Nat.mul_one, Nat.mul_zero, ListBlank.append,
          list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append,
          ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
          step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
          default_head_lb, default_tail_lb, zero_cons_default_lb]
    | succ d =>
        rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
        have h1 : multiStep target_tm
            (l {{4}}> (([0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) 2 =
            some (((([1] : List (Fin 2)) ^ 2) +> l) {{0}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) := by
          simp only [list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append, ListBlank.append,
            ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
            step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
            default_head_lb, default_tail_lb, zero_cons_default_lb]
        have h2 := step_mAR_R01 d ((([1] : List (Fin 2)) ^ 2) +> l) r
        have hpow : (([1] : List (Fin 2)) ^ (2 * d + 2)) +> ((([1] : List (Fin 2)) ^ 2) +> l) =
            (([1] : List (Fin 2)) ^ (2 * (d + 1) + 2)) +> l := by
          rw [← append_assoc_lb, ← list_pow_add, show (2 * d + 2) + 2 = 2 * (d + 1) + 2 by omega]
        rw [hpow] at h2
        rw [show 2 * (d + 1 + 1) = 2 + 2 * (d + 1) by omega]
        exact ms_add h1 h2

private theorem step_mDL_nil (r : ListBlank (Fin 2)) :
    multiStep target_tm ((default : ListBlank (Fin 2)) <{{3}} r) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> default) {{0}}> r) ∧
      GLCFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{3}} r) 3 Dir.right := by
  apply finish_B1 (kp := 2)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mDL_1_0 (l r : ListBlank (Fin 2)) (h0 : l.head = 0) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{3}} r) 2 =
      some (l {{4}}> ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (((1 : Fin 2) >> l) <{{3}} r) 2 Dir.right := by
  have hl : (0 : Fin 2) >> l.tail = l := by
    rw [← h0]; exact listblank_cons_head_tail l
  have hprev : multiStep target_tm (((1 : Fin 2) >> l) <{{3}} r) 1 =
      some (((0 : Fin 2) >> l.tail) <{{5}} ((0 : Fin 2) >> r)) := by
    rw [hl]
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have ⟨hms, hdir⟩ := finish_F0_left hprev
  rw [hl] at hms
  exact ⟨hms, hdir⟩

private theorem step_mDL_11_nil (r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{3}} r) 5 =
      some ((default : ListBlank (Fin 2)) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mDL_11_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r) 5 =
      some (((1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_11_0101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r) 11 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{4}}> r) ∧
      GLCFinalStepDir target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r) 11 Dir.right := by
  apply finish_F0 (kp := 10)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_111 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r) 4 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) {{4}}> ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r) 4 Dir.right := by
  apply finish_F0 (kp := 3)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_1pow7_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} default) 17 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{4}}>
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default)) ∧
      GLCFinalStepDir target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} default) 17 Dir.right := by
  apply finish_F0 (kp := 16)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mRight_nil (q : Fin 6) (hq : q = 0 ∨ q = 4) (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> default) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> default)) ∧
      GLCFinalStepDir target_tm (l {{q}}> default) 5 Dir.left := by
  apply finish_E1 (kp := 4)
  rcases hq with rfl | rfl <;>
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mAR_1_halt (l r : ListBlank (Fin 2)) :
    (step target_tm (l {{0}}> ((1 : Fin 2) >> r))).isNone := by
  simp [step, target_tm, ListBlank.head_cons]

private theorem step_mER_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{4}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{3}} ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (l {{4}}> ((1 : Fin 2) >> r)) 1 Dir.left :=
  finish_E1 (kp := 0) rfl

private theorem step_mRight_0010 (q : Fin 6) (hq : q = 0 ∨ q = 4) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 4 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{4}}> r) := by
  rcases hq with rfl | rfl <;>
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mRight_0011 (q : Fin 6) (hq : q = 0 ∨ q = 4) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 6 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{4}}> r) := by
  rcases hq with rfl | rfl <;>
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mRight_00111 (q : Fin 6) (hq : q = 0 ∨ q = 4) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 7 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm
        (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 7 Dir.left := by
  apply finish_E1 (kp := 6)
  exact step_mRight_0011 q hq l ((1 : Fin 2) >> r)

private theorem step_mRight_00101 (q : Fin 6) (hq : q = 0 ∨ q = 4) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 5 Dir.left := by
  apply finish_E1 (kp := 4)
  exact step_mRight_0010 q hq l ((1 : Fin 2) >> r)

private theorem step_mRight_0001 (q : Fin 6) (hq : q = 0 ∨ q = 4) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 8 =
      some (((1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 8 Dir.left := by
  apply finish_E1 (kp := 7)
  rcases hq with rfl | rfl <;>
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mRight_0000 (q : Fin 6) (hq : q = 0 ∨ q = 4) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (l {{q}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) 5 Dir.left := by
  apply finish_E1 (kp := 4)
  rcases hq with rfl | rfl <;>
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- ============================================================================
-- Section 6: Compositional `CounterHalfUpdate` & `CounterUnifiedJBLU` Combinators
-- ============================================================================

private theorem hu_refl {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prepend_pushL1 (k : ℕ) (u v rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (v ++ pushL1 k rest)
      (stackRecordBitLen specL u) (stackRecordBitLen specL v + (k + 1)) false ∧
    stackRecordBitLen specL (v ++ pushL1 k rest) =
      stackRecordBitLen specL v + (k + 1) + stackRecordBitLen specL rest := by
  cases rest with
  | nil =>
      refine ⟨?_, by simp [pushL1, stkLen_append, stackRecordBitLen, recLenL_L1]; try omega⟩
      have h := hu_caseA specL u (v ++ [(.L1, k)]) []
      simpa [pushL1, List.append_nil, stkLen_append, stackRecordBitLen, recLenL_L1] using h
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          refine ⟨Or.inr ⟨u, v, .L1, d, d + k + 1, rs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩, ?_⟩
          · rw [strideL_eq, bodyLen_L1]; omega
          · rw [strideL_eq, bodyLen_L1]; omega
          · simp; try omega
          · simp [pushL1, stkLen_append, stackRecordBitLen, recLenL_L1]; try omega
      | L01 =>
          refine ⟨?_, by simp [pushL1, stkLen_append, stackRecordBitLen, recLenL_L1]; try omega⟩
          have h := hu_caseA specL u (v ++ [(.L1, k)]) ((.L01, d) :: rs)
          simpa [pushL1, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L1] using h

private theorem hu_prepend_pushL01 (k : ℕ) (u v rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (v ++ pushL01 k rest)
      (stackRecordBitLen specL u) (stackRecordBitLen specL v + 2 * (k + 1)) false ∧
    stackRecordBitLen specL (v ++ pushL01 k rest) =
      stackRecordBitLen specL v + 2 * (k + 1) + stackRecordBitLen specL rest := by
  cases rest with
  | nil =>
      refine ⟨?_, by simp [pushL01, stkLen_append, stackRecordBitLen, recLenL_L01]; try omega⟩
      have h := hu_caseA specL u (v ++ [(.L01, k)]) []
      simpa [pushL01, List.append_nil, stkLen_append, stackRecordBitLen, recLenL_L01] using h
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 =>
          refine ⟨Or.inr ⟨u, v, .L01, d, d + k + 1, rs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩, ?_⟩
          · rw [strideL_eq, bodyLen_L01]; omega
          · rw [strideL_eq, bodyLen_L01]; omega
          · simp; try omega
          · simp [pushL01, stkLen_append, stackRecordBitLen, recLenL_L01]; try omega
      | L1 =>
          refine ⟨?_, by simp [pushL01, stkLen_append, stackRecordBitLen, recLenL_L01]; try omega⟩
          have h := hu_caseA specL u (v ++ [(.L01, k)]) ((.L1, d) :: rs)
          simpa [pushL01, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L01] using h

private theorem hu_prepend_pushR01 (k : ℕ) (u v rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (v ++ pushR01 k rest)
      (stackRecordBitLen specR u) (stackRecordBitLen specR v + 2 * (k + 1)) false ∧
    stackRecordBitLen specR (v ++ pushR01 k rest) =
      stackRecordBitLen specR v + 2 * (k + 1) + stackRecordBitLen specR rest := by
  cases rest with
  | nil =>
      refine ⟨?_, by simp [pushR01, stkLen_append, stackRecordBitLen, recLenR_R01]; try omega⟩
      have h := hu_caseA specR u (v ++ [(.R01, k)]) []
      simpa [pushR01, List.append_nil, stkLen_append, stackRecordBitLen, recLenR_R01] using h
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          refine ⟨Or.inr ⟨u, v, .R01, d, d + k + 1, rs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩, ?_⟩
          · rw [strideR_eq, bodyLen_R01]; omega
          · rw [strideR_eq, bodyLen_R01]; omega
          · simp; try omega
          · simp [pushR01, stkLen_append, stackRecordBitLen, recLenR_R01]; try omega
      | R0 =>
          refine ⟨?_, by simp [pushR01, stkLen_append, stackRecordBitLen, recLenR_R01]; try omega⟩
          have h := hu_caseA specR u (v ++ [(.R01, k)]) ((.R0, d) :: rs)
          simpa [pushR01, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R01] using h
      | R1 =>
          refine ⟨?_, by simp [pushR01, stkLen_append, stackRecordBitLen, recLenR_R01]; try omega⟩
          have h := hu_caseA specR u (v ++ [(.R01, k)]) ((.R1, d) :: rs)
          simpa [pushR01, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R01] using h

private theorem hu_prepend_pushR1 (k : ℕ) (u v rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (v ++ pushR1 k rest)
      (stackRecordBitLen specR u) (stackRecordBitLen specR v + (k + 1)) false ∧
    stackRecordBitLen specR (v ++ pushR1 k rest) =
      stackRecordBitLen specR v + (k + 1) + stackRecordBitLen specR rest := by
  cases rest with
  | nil =>
      refine ⟨?_, by simp [pushR1, stkLen_append, stackRecordBitLen, recLenR_R1]; try omega⟩
      have h := hu_caseA specR u (v ++ [(.R1, k)]) []
      simpa [pushR1, List.append_nil, stkLen_append, stackRecordBitLen, recLenR_R1] using h
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          refine ⟨Or.inr ⟨u, v, .R1, d, d + k + 1, rs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩, ?_⟩
          · rw [strideR_eq, bodyLen_R1]; omega
          · rw [strideR_eq, bodyLen_R1]; omega
          · simp; try omega
          · simp [pushR1, stkLen_append, stackRecordBitLen, recLenR_R1]; try omega
      | R01 =>
          refine ⟨?_, by simp [pushR1, stkLen_append, stackRecordBitLen, recLenR_R1]; try omega⟩
          have h := hu_caseA specR u (v ++ [(.R1, k)]) ((.R01, d) :: rs)
          simpa [pushR1, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R1] using h
      | R0 =>
          refine ⟨?_, by simp [pushR1, stkLen_append, stackRecordBitLen, recLenR_R1]; try omega⟩
          have h := hu_caseA specR u (v ++ [(.R1, k)]) ((.R0, d) :: rs)
          simpa [pushR1, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R1] using h

private theorem hu_prepend_pushR0 (u v rest : List (TokR × ℕ)) :
    ∃ rd wr peel,
      rd ≤ stackRecordBitLen specR u + 1 ∧
      wr ≤ stackRecordBitLen specR v + 2 ∧
      CounterHalfUpdate specR (u ++ rest) (v ++ pushR0 rest) rd wr peel ∧
      (peel = true → stackRecordBitLen specR (v ++ pushR0 rest) =
        stackRecordBitLen specR v + 1 + stackRecordBitLen specR rest) := by
  cases rest with
  | nil =>
      refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v, false, by omega, by omega, ?_, by simp⟩
      simpa [pushR0, List.append_nil] using hu_caseA specR u v []
  | cons f gs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v + 1, false, by omega, by omega,
            Or.inr ⟨u, v, .R0, d, d + 1, gs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩, by simp⟩
          · rw [strideR_eq, bodyLen_R0]; omega
          · rw [strideR_eq, bodyLen_R0]; omega
          · simp; try omega
      | R01 =>
          refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v + 1, false, by omega, by omega, ?_, by simp⟩
          have h := hu_caseA specR u (v ++ [(.R0, 0)]) ((.R01, d) :: gs)
          simpa [pushR0, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R0] using h
      | R1 =>
          cases d with
          | zero =>
              obtain ⟨hhu, _⟩ := hu_prepend_pushR01 0 (u ++ [(.R1, 0)]) v gs
              refine ⟨stackRecordBitLen specR u + 1, stackRecordBitLen specR v + 2, false,
                le_rfl, le_rfl, ?_, by simp⟩
              simpa [pushR0, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R1] using hhu
          | succ d' =>
              refine ⟨stackRecordBitLen specR u + 1, stackRecordBitLen specR v + 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                le_rfl, le_rfl, Or.inr ⟨u, v ++ [(.R01, 0)], .R1, d' + 1, d', gs, rfl, ?_, by rw [strideR_eq], ?_, ?_, rfl⟩, ?_⟩
              · simp [pushR0, List.append_assoc]
              · rw [strideR_eq, bodyLen_R1]; omega
              · rw [strideR_eq, bodyLen_R1]; simp [stkLen_append, stackRecordBitLen, recLenR_R01]
              · intro _
                simp [pushR0, stkLen_append, stackRecordBitLen, recLenR_R01, recLenR_R1]; omega

private theorem hu_prepend_pushR01_pushR0 (u rest : List (TokR × ℕ)) :
    ∃ rd wr peel,
      rd ≤ stackRecordBitLen specR u + 1 ∧
      wr ≤ 4 ∧
      CounterHalfUpdate specR (u ++ rest) (pushR01 0 (pushR0 rest)) rd wr peel ∧
      (peel = true → stackRecordBitLen specR (pushR01 0 (pushR0 rest)) =
        3 + stackRecordBitLen specR rest) := by
  cases rest with
  | nil =>
      refine ⟨stackRecordBitLen specR u, 2, false, by omega, by omega, ?_, by simp⟩
      have h := hu_caseA specR u [(.R01, 0)] []
      simpa [pushR0, pushR01, List.append_nil, stackRecordBitLen, recLenR_R01] using h
  | cons f gs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨stackRecordBitLen specR u, 3, false, by omega, by omega,
            Or.inr ⟨u, [(.R01, 0)], .R0, d, d + 1, gs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩, by simp⟩
          · rw [strideR_eq, bodyLen_R0]; omega
          · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen, recLenR_R01]
          · simp; try omega
      | R01 =>
          refine ⟨stackRecordBitLen specR u, 3, false, by omega, by omega, ?_, by simp⟩
          have h := hu_caseA specR u [(.R01, 0), (.R0, 0)] ((.R01, d) :: gs)
          simpa [pushR0, pushR01, stackRecordBitLen, recLenR_R01, recLenR_R0] using h
      | R1 =>
          cases d with
          | zero =>
              have hmerge : pushR01 0 (pushR01 0 gs) = pushR01 1 gs := by
                cases gs with
                | nil => rfl
                | cons g gs' =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | R01 => simp [pushR01]
                    | R0 => rfl
                    | R1 => rfl
              obtain ⟨hhu, _⟩ := hu_prepend_pushR01 1 (u ++ [(.R1, 0)]) [] gs
              refine ⟨stackRecordBitLen specR u + 1, 4, false, le_rfl, le_rfl, ?_, by simp⟩
              rw [pushR0, hmerge]
              simpa [List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R1] using hhu
          | succ d' =>
              refine ⟨stackRecordBitLen specR u + 1, 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                le_rfl, le_rfl,
                Or.inr ⟨u, [(.R01, 1)], .R1, d' + 1, d', gs, rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩, ?_⟩
              · rw [strideR_eq, bodyLen_R1]; omega
              · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen, recLenR_R01]
              · intro _
                simp [pushR0, pushR01, stackRecordBitLen, recLenR_R01, recLenR_R1]; omega

private theorem hu_pushR0_notR1 {R : List (TokR × ℕ)} (h : headNotR1 R = true) :
    ∃ wr, wr ≤ 1 ∧ CounterHalfUpdate specR R (pushR0 R) 0 wr false ∧
      stackRecordBitLen specR R ≤ stackRecordBitLen specR (pushR0 R) ∧
      (R ≠ [] → stackRecordBitLen specR (pushR0 R) = stackRecordBitLen specR R + 1) := by
  cases R with
  | nil => exact ⟨0, by omega, hu_refl specR [], le_rfl, fun hne => absurd rfl hne⟩
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => simp [headNotR1] at h
      | R0 =>
          refine ⟨1, le_rfl, Or.inr ⟨[], [], .R0, d, d + 1, rs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩, ?_, ?_⟩
          · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen]
          · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen]
          · simp; try omega
          · simp [pushR0, stackRecordBitLen, recLenR_R0]; try omega
          · intro _; simp [pushR0, stackRecordBitLen, recLenR_R0]; try omega
      | R01 =>
          refine ⟨1, le_rfl, ?_, ?_, ?_⟩
          · have h0 := hu_caseA specR [] [(.R0, 0)] ((.R01, d) :: rs)
            simpa [pushR0, stackRecordBitLen, recLenR_R0] using h0
          · simp [pushR0, stackRecordBitLen, recLenR_R0]
          · intro _; simp [pushR0, stackRecordBitLen, recLenR_R0]; try omega

private theorem hu_pushR01_pushR0_notR1 {R : List (TokR × ℕ)} (h : headNotR1 R = true) :
    ∃ wr, wr ≤ 3 ∧ CounterHalfUpdate specR R (pushR01 0 (pushR0 R)) 0 wr false ∧
      stackRecordBitLen specR R ≤ stackRecordBitLen specR (pushR01 0 (pushR0 R)) := by
  cases R with
  | nil =>
      refine ⟨2, by omega, ?_, ?_⟩
      · have h0 := hu_caseA specR [] [(.R01, 0)] []
        simpa [pushR0, pushR01, stackRecordBitLen, recLenR_R01] using h0
      · simp [pushR0, pushR01, stackRecordBitLen, recLenR_R01]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => simp [headNotR1] at h
      | R0 =>
          refine ⟨3, le_rfl, Or.inr ⟨[], [(.R01, 0)], .R0, d, d + 1, rs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩, ?_⟩
          · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen]
          · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen, recLenR_R01]
          · simp; try omega
          · simp [pushR0, pushR01, stackRecordBitLen, recLenR_R01, recLenR_R0]; try omega
      | R01 =>
          refine ⟨3, le_rfl, ?_, ?_⟩
          · have h0 := hu_caseA specR [] [(.R01, 0), (.R0, 0)] ((.R01, d) :: rs)
            simpa [pushR0, pushR01, stackRecordBitLen, recLenR_R01, recLenR_R0] using h0
          · simp [pushR0, pushR01, stackRecordBitLen, recLenR_R01, recLenR_R0]; try omega

private theorem scp_same_L {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgR : stackRecordBitLen specR s.R ≤ stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  unfold StrictCounterProgress CounterUnifiedJBLU
  dsimp only
  refine ⟨⟨hk, ⟨rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by simp, ?_, by simp, by simp⟩⟩,
    (fun h => by rw [hm] at h; cases h),
    (fun _ h => by rw [hm'] at h; cases h)⟩
  intro _
  simp [hm, modePfxR, glcEffCushionLen, hgR]

private theorem scp_same_R {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgL : stackRecordBitLen specL s.L ≤ stackRecordBitLen specL s'.L) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  unfold StrictCounterProgress CounterUnifiedJBLU
  dsimp only
  refine ⟨⟨hk, ⟨rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by simp, ?_, by simp, by simp⟩⟩,
    (fun _ h => by rw [hm'] at h; cases h),
    (fun h => by rw [hm] at h; cases h)⟩
  intro _
  simp [hm, modePfxL, glcEffCushionLen, hgL]

private theorem scp_flip_LR {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL peelL)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hcons : peelL = true →
      stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.right) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  unfold StrictCounterProgress CounterUnifiedJBLU
  dsimp only
  refine ⟨⟨hk, ⟨rdL, wrL, rdR, wrR, peelL, false, hL, hR, hrd, hwr, by simp,
    (fun h => by rw [hm, hm'] at h; cases h), ?_, by simp⟩⟩,
    (fun h => by rw [hm] at h; cases h),
    (fun _ _ => hdir)⟩
  intro hp
  right
  refine ⟨hm, hm', ?_⟩
  simpa [modePfxL, modePfxR, glcEffCushionLen] using hcons hp

private theorem scp_flip_RL {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {peelR : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hcons : peelR = true →
      stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.left) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  unfold StrictCounterProgress CounterUnifiedJBLU
  dsimp only
  refine ⟨⟨hk, ⟨rdL, wrL, rdR, wrR, false, peelR, hL, hR, hrd, hwr, by simp,
    (fun h => by rw [hm, hm'] at h; cases h), by simp, ?_⟩⟩,
    (fun _ _ => hdir),
    (fun h => by rw [hm] at h; cases h)⟩
  intro hp
  right
  refine ⟨hm, hm', ?_⟩
  simpa [modePfxL, modePfxR, glcEffCushionLen] using hcons hp

-- ============================================================================
-- Section 7: `bounceR0_sound`, `stepRight_sound`, `guarded_list_counter_step_sound`
-- ============================================================================

private theorem bounceR0_mode (L : List (TokL × ℕ)) (z d₂ : ℕ) (Rs₂ : List (TokR × ℕ)) :
    modeIsRight (bounceR0 L z d₂ Rs₂).mode = false := by
  match z with
  | 0 | 1 | 2 | _ + 3 => rfl

private theorem bounceL1_jblu (L₀ L : List (TokL × ℕ)) (extra_k : ℕ) (uR : List (TokR × ℕ))
    (hin : (extra_k = 0 ∧ L = L₀ ∧ uR = []) ∨
           (extra_k = 4 ∧ L = pushL01 1 L₀ ∧ uR = [(.R0, 0), (.R01, 0)])) :
    ∃ wrL, wrL = extra_k + 1 ∧
      CounterHalfUpdate specL L₀ (pushL1 0 L) 0 wrL false ∧
      stackRecordBitLen specL (pushL1 0 L) = stackRecordBitLen specL L₀ + extra_k + 1 ∧
      stackRecordBitLen specR uR = (if extra_k = 0 then 0 else 3) := by
  rcases hin with ⟨rfl, hL, rfl⟩ | ⟨rfl, hL, rfl⟩
  · rw [hL]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushL1 0 [] [] L₀
    exact ⟨1, rfl, by simpa [stackRecordBitLen] using hhu,
      by simp [stackRecordBitLen] at hlen; omega, rfl⟩
  · rw [hL]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushL01 1 [] [(.L1, 0)] L₀
    rw [← pushL1_zero_pushL01_one L₀] at hhu hlen
    exact ⟨5, rfl, by simpa [stackRecordBitLen, recLenL_L1] using hhu,
      by simp [stackRecordBitLen, recLenL_L1] at hlen; omega,
      by simp [stackRecordBitLen, recLenR_R0, recLenR_R01]⟩

private theorem bounceL01_jblu (L₀ L : List (TokL × ℕ)) (extra_k : ℕ) (uR : List (TokR × ℕ))
    (hin : (extra_k = 0 ∧ L = L₀ ∧ uR = []) ∨
           (extra_k = 4 ∧ L = pushL01 1 L₀ ∧ uR = [(.R0, 0), (.R01, 0)])) :
    ∃ wrL, wrL = extra_k + 2 ∧
      CounterHalfUpdate specL L₀ (pushL01 0 L) 0 wrL false ∧
      stackRecordBitLen specL (pushL01 0 L) = stackRecordBitLen specL L₀ + extra_k + 2 ∧
      stackRecordBitLen specR uR = (if extra_k = 0 then 0 else 3) := by
  rcases hin with ⟨rfl, hL, rfl⟩ | ⟨rfl, hL, rfl⟩
  · rw [hL]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushL01 0 [] [] L₀
    exact ⟨2, rfl, by simpa [stackRecordBitLen] using hhu,
      by simp [stackRecordBitLen] at hlen; omega, rfl⟩
  · rw [hL]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushL01 2 [] [] L₀
    rw [← pushL01_zero_pushL01_one L₀] at hhu hlen
    exact ⟨6, rfl, by simpa [stackRecordBitLen] using hhu,
      by simp [stackRecordBitLen] at hlen; omega,
      by simp [stackRecordBitLen, recLenR_R0, recLenR_R01]⟩

private theorem bounceR0_sound (q : Fin 6) (hq : q = 0 ∨ q = 4)
    (L₀ L : List (TokL × ℕ)) (uR : List (TokR × ℕ)) (extra_k z d₂ : ℕ)
    (Rs₂ : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR ((.R01, d₂) :: Rs₂) = true)
    (hin : (extra_k = 0 ∧ L = L₀ ∧ uR = []) ∨
           (extra_k = 4 ∧ L = pushL01 1 L₀ ∧ uR = [(.R0, 0), (.R01, 0)])) :
    validState (bounceR0 L z d₂ Rs₂) = true ∧
    ∃ kb : ℕ, 5 ≤ kb ∧ kb ≤ 8 ∧
      multiStep target_tm
        ((encCounterHalf specL L) {{q}}> (encCounterHalf specR ((.R0, z + 1) :: (.R01, d₂) :: Rs₂))) kb =
        some (evalListCounterCfg (bounceR0 L z d₂ Rs₂)) ∧
      GLCFinalStepDir target_tm
        ((encCounterHalf specL L) {{q}}> (encCounterHalf specR ((.R0, z + 1) :: (.R01, d₂) :: Rs₂))) kb Dir.left ∧
      ∃ rdL wrL rdR wrR peelR,
        CounterHalfUpdate specL L₀ (bounceR0 L z d₂ Rs₂).L rdL wrL false ∧
        CounterHalfUpdate specR (uR ++ (.R0, z + 1 + (if extra_k = 0 then 0 else 1)) :: (.R01, d₂) :: Rs₂)
          (bounceR0 L z d₂ Rs₂).R rdR wrR peelR ∧
        rdL + rdR ≤ kb + extra_k + 16 ∧
        wrL + wrR ≤ kb + extra_k + 16 ∧
        (peelR = true →
          stackRecordBitLen specL L₀ +
            stackRecordBitLen specR (uR ++ (.R0, z + 1 + (if extra_k = 0 then 0 else 1)) :: (.R01, d₂) :: Rs₂) ≤
            stackRecordBitLen specL (bounceR0 L z d₂ Rs₂).L +
            stackRecordBitLen specR (bounceR0 L z d₂ Rs₂).R) := by
  have hvRs2 : validR Rs₂ = true := validR_tail hvR
  have hek : extra_k = 0 ∨ extra_k = 4 := by rcases hin with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  match z with
  | 0 =>
      obtain ⟨wrL, hwrL, hL_hu, hL_len, huR_len⟩ := bounceL1_jblu L₀ L extra_k uR hin
      let z_in := 0 + 1 + (if extra_k = 0 then 0 else 1)
      cases d₂ with
      | zero =>
          have hval : validState (bounceR0 L 0 0 Rs₂) = true := by
            simp [bounceR0, validState, validL_pushL1 0 hvL,
              validR_pushR01 0 (validR_pushR0 hvRs2), headNotR1_pushR01]
          have ⟨hms, hdir⟩ := step_mRight_0001 q hq (encCounterHalf specL L) (encCounterHalf specR Rs₂)
          have hencR_in : encCounterHalf specR ((.R0, 1) :: (.R01, 0) :: Rs₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Rs₂ := by
            simp [encR_R0, encR_R01, list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((1 : Fin 2) >> encCounterHalf specL L) <{{3}}
              ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Rs₂)) =
              evalListCounterCfg (bounceR0 L 0 0 Rs₂) := by
            simp [bounceR0, evalListCounterCfg, encL_pushL1, encR_pushR01, encR_pushR0,
              list_pow_one, ListBlank.append]
          obtain ⟨rdR, wrR, peelR, hrdR, hwrR, hR_hu, hR_peel⟩ :=
            hu_prepend_pushR01_pushR0 (uR ++ [(.R0, z_in), (.R01, 0)]) Rs₂
          refine ⟨hval, 8, by omega, by omega,
            by rw [hencR_in, ← henc_out]; exact hms,
            by rw [hencR_in]; exact hdir,
            0, wrL, rdR, wrR, peelR, hL_hu,
            by simpa [bounceR0, z_in, List.append_assoc] using hR_hu,
            ?_, ?_, ?_⟩
          · simp only [stkLen_append, stackRecordBitLen, recLenR_R0, recLenR_R01, huR_len] at hrdR
            rcases hek with rfl | rfl <;> simp [z_in] at hrdR <;> omega
          · rcases hek with rfl | rfl <;> omega
          · intro hp
            have hp_len := hR_peel hp
            simp only [bounceR0, stkLen_append, stackRecordBitLen, recLenR_R0, recLenR_R01,
              huR_len, hL_len, hp_len]
            rcases hek with rfl | rfl <;> simp <;> omega
      | succ d₂' =>
          have hsub : validR ((.R01, d₂') :: Rs₂) = true := by
            cases Rs₂ with
            | nil => rfl
            | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
          have hval : validState (bounceR0 L 0 (d₂' + 1) Rs₂) = true := by
            simp [bounceR0, validState, validR, validL_pushL1 0 hvL, headNotR1, hsub]
          have ⟨hms, hdir⟩ := step_mRight_0001 q hq (encCounterHalf specL L)
            (encCounterHalf specR ((.R01, d₂') :: Rs₂))
          have hencR_in : encCounterHalf specR ((.R0, 1) :: (.R01, d₂' + 1) :: Rs₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                encCounterHalf specR ((.R01, d₂') :: Rs₂) := by
            rw [encR_R0, encR_R01 (d₂' + 1), list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1),
                append_assoc_lb, ← encR_R01 d₂']
            simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((1 : Fin 2) >> encCounterHalf specL L) <{{3}}
              ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R01, d₂') :: Rs₂))) =
              evalListCounterCfg (bounceR0 L 0 (d₂' + 1) Rs₂) := by
            simp [bounceR0, evalListCounterCfg, encL_pushL1, encR_R01, encR_R0,
              list_pow_one, ListBlank.append]
          let u := uR ++ [(.R0, z_in)]
          let peelR := decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)
          have hR_hu : CounterHalfUpdate specR (uR ++ (.R0, z_in) :: (.R01, d₂' + 1) :: Rs₂)
              ((.R01, 0) :: (.R0, 0) :: (.R01, d₂') :: Rs₂)
              (stackRecordBitLen specR u + 2) 3 peelR := by
            refine Or.inr ⟨u, [(.R01, 0), (.R0, 0)], .R01, d₂' + 1, d₂', Rs₂,
              by simp [u, List.append_assoc], rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
            · rw [strideR_eq, bodyLen_R01]; omega
            · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen, recLenR_R01, recLenR_R0]
          refine ⟨hval, 8, by omega, by omega,
            by rw [hencR_in, ← henc_out]; exact hms,
            by rw [hencR_in]; exact hdir,
            0, wrL, stackRecordBitLen specR u + 2, 3, peelR, hL_hu, hR_hu, ?_, ?_, ?_⟩
          · simp only [u, stkLen_append, stackRecordBitLen, recLenR_R0, huR_len]
            rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          · rcases hek with rfl | rfl <;> omega
          · intro hp
            have hd2 : 1 ≤ d₂' := by simp [peelR] at hp; omega
            simp only [bounceR0, stkLen_append, stackRecordBitLen, recLenR_R0, recLenR_R01,
              huR_len, hL_len]
            rcases hek with rfl | rfl <;> simp <;> omega
  | 1 =>
      obtain ⟨wrL, hwrL, hL_hu, hL_len, huR_len⟩ := bounceL01_jblu L₀ L extra_k uR hin
      let z_in := 1 + 1 + (if extra_k = 0 then 0 else 1)
      cases d₂ with
      | zero =>
          have hval : validState (bounceR0 L 1 0 Rs₂) = true := by
            simp [bounceR0, validState, validL_pushL01 0 hvL,
              validR_cons_R01_pushR1 0 hvRs2, headNotR1]
          have ⟨hms, hdir⟩ := step_mRight_0000 q hq (encCounterHalf specL L)
            ((1 : Fin 2) >> encCounterHalf specR Rs₂)
          have hencR_in : encCounterHalf specR ((.R0, 2) :: (.R01, 0) :: Rs₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                ((1 : Fin 2) >> encCounterHalf specR Rs₂) := by
            simp [encR_R0, encR_R01, list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{3}}
              ((0 : Fin 2) >> (1 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR Rs₂))) =
              evalListCounterCfg (bounceR0 L 1 0 Rs₂) := by
            simp [bounceR0, evalListCounterCfg, encL_pushL01, encR_R01, encR_pushR1,
              list_pow_one, ListBlank.append]
          obtain ⟨hR_hu, _⟩ := hu_prepend_pushR1 0 (uR ++ [(.R0, z_in), (.R01, 0)]) [(.R01, 0)] Rs₂
          refine ⟨hval, 5, by omega, by omega,
            by rw [hencR_in, ← henc_out]; exact hms,
            by rw [hencR_in]; exact hdir,
            0, wrL, stackRecordBitLen specR (uR ++ [(.R0, z_in), (.R01, 0)]), 3, false, hL_hu,
            by simpa [bounceR0, z_in, List.append_assoc, stackRecordBitLen, recLenR_R01] using hR_hu,
            ?_, ?_, by simp⟩
          · simp only [stkLen_append, stackRecordBitLen, recLenR_R0, recLenR_R01, huR_len]
            rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          · rcases hek with rfl | rfl <;> omega
      | succ d₂' =>
          have hsub : validR ((.R01, d₂') :: Rs₂) = true := by
            cases Rs₂ with
            | nil => rfl
            | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
          have hval : validState (bounceR0 L 1 (d₂' + 1) Rs₂) = true := by
            simp [bounceR0, validState, validR, validL_pushL01 0 hvL, headNotR1, hsub]
          have ⟨hms, hdir⟩ := step_mRight_0000 q hq (encCounterHalf specL L)
            ((1 : Fin 2) >> encCounterHalf specR ((.R01, d₂') :: Rs₂))
          have hencR_in : encCounterHalf specR ((.R0, 2) :: (.R01, d₂' + 1) :: Rs₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                ((1 : Fin 2) >> encCounterHalf specR ((.R01, d₂') :: Rs₂)) := by
            rw [encR_R0, encR_R01 (d₂' + 1), list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1),
                append_assoc_lb, ← encR_R01 d₂']
            simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{3}}
              ((0 : Fin 2) >> (1 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R01, d₂') :: Rs₂)))) =
              evalListCounterCfg (bounceR0 L 1 (d₂' + 1) Rs₂) := by
            simp [bounceR0, evalListCounterCfg, encL_pushL01, encR_R01, encR_R1,
              list_pow_one, ListBlank.append]
          let u := uR ++ [(.R0, z_in)]
          let peelR := decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)
          have hR_hu : CounterHalfUpdate specR (uR ++ (.R0, z_in) :: (.R01, d₂' + 1) :: Rs₂)
              ((.R01, 0) :: (.R1, 0) :: (.R01, d₂') :: Rs₂)
              (stackRecordBitLen specR u + 2) 3 peelR := by
            refine Or.inr ⟨u, [(.R01, 0), (.R1, 0)], .R01, d₂' + 1, d₂', Rs₂,
              by simp [u, List.append_assoc], rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
            · rw [strideR_eq, bodyLen_R01]; omega
            · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen, recLenR_R01, recLenR_R1]
          refine ⟨hval, 5, by omega, by omega,
            by rw [hencR_in, ← henc_out]; exact hms,
            by rw [hencR_in]; exact hdir,
            0, wrL, stackRecordBitLen specR u + 2, 3, peelR, hL_hu, hR_hu, ?_, ?_, ?_⟩
          · simp only [u, stkLen_append, stackRecordBitLen, recLenR_R0, huR_len]
            rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          · rcases hek with rfl | rfl <;> omega
          · intro hp
            have hd2 : 1 ≤ d₂' := by simp [peelR] at hp; omega
            simp only [bounceR0, stkLen_append, stackRecordBitLen, recLenR_R0, recLenR_R01,
              recLenR_R1, huR_len, hL_len]
            rcases hek with rfl | rfl <;> simp <;> omega
  | 2 =>
      obtain ⟨wrL, hwrL, hL_hu, hL_len, huR_len⟩ := bounceL01_jblu L₀ L extra_k uR hin
      let z_in := 2 + 1 + (if extra_k = 0 then 0 else 1)
      have hvR_plus : validR ((.R01, d₂ + 1) :: Rs₂) = true := by
        cases Rs₂ with
        | nil => rfl
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
      have hval : validState (bounceR0 L 2 d₂ Rs₂) = true := by
        simp [bounceR0, validState, validL_pushL01 0 hvL, hvR_plus, headNotR1]
      have ⟨hms, hdir⟩ := step_mRight_0000 q hq (encCounterHalf specL L)
        (encCounterHalf specR ((.R01, d₂) :: Rs₂))
      have hencR_in : encCounterHalf specR ((.R0, 3) :: (.R01, d₂) :: Rs₂) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
            encCounterHalf specR ((.R01, d₂) :: Rs₂) := by
        simp [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append]
      have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{3}}
          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR ((.R01, d₂) :: Rs₂))) =
          evalListCounterCfg (bounceR0 L 2 d₂ Rs₂) := by
        simp only [bounceR0, evalListCounterCfg, encL_pushL01, list_pow_one, ListBlank.append]
        rw [encR_R01 (d₂ + 1), list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂ + 1),
            append_assoc_lb, ← encR_R01 d₂]
        rfl
      let u := uR ++ [(.R0, z_in)]
      have hR_hu : CounterHalfUpdate specR (uR ++ (.R0, z_in) :: (.R01, d₂) :: Rs₂) ((.R01, d₂ + 1) :: Rs₂)
          (stackRecordBitLen specR u) 2 false := by
        refine Or.inr ⟨u, [], .R01, d₂, d₂ + 1, Rs₂,
          by simp [u, List.append_assoc], rfl, by rw [strideR_eq], ?_, ?_, ?_⟩
        · rw [strideR_eq, bodyLen_R01]; omega
        · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen]
        · simp; try omega
      refine ⟨hval, 5, by omega, by omega,
        by rw [hencR_in, ← henc_out]; exact hms,
        by rw [hencR_in]; exact hdir,
        0, wrL, stackRecordBitLen specR u, 2, false, hL_hu, hR_hu, ?_, ?_, by simp⟩
      · simp only [u, stkLen_append, stackRecordBitLen, recLenR_R0, huR_len]
        rcases hek with rfl | rfl <;> simp [z_in] <;> omega
      · rcases hek with rfl | rfl <;> omega
  | z' + 3 =>
      obtain ⟨wrL, hwrL, hL_hu, hL_len, huR_len⟩ := bounceL01_jblu L₀ L extra_k uR hin
      let z_in := z' + 3 + 1 + (if extra_k = 0 then 0 else 1)
      have hval : validState (bounceR0 L (z' + 3) d₂ Rs₂) = true := by
        simp [bounceR0, validState, validR, validL_pushL01 0 hvL, hvR, headNotR1]
      have ⟨hms, hdir⟩ := step_mRight_0000 q hq (encCounterHalf specL L)
        (encCounterHalf specR ((.R0, z') :: (.R01, d₂) :: Rs₂))
      have hencR_in : encCounterHalf specR ((.R0, z' + 4) :: (.R01, d₂) :: Rs₂) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
            encCounterHalf specR ((.R0, z') :: (.R01, d₂) :: Rs₂) := by
        rw [encR_R0 (z' + 4), show z' + 4 + 1 = 4 + (z' + 1) by omega,
            list_pow_add ([0] : List (Fin 2)) 4 (z' + 1), append_assoc_lb, ← encR_R0 z']
        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
      have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{3}}
          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR ((.R0, z') :: (.R01, d₂) :: Rs₂))) =
          evalListCounterCfg (bounceR0 L (z' + 3) d₂ Rs₂) := by
        simp [bounceR0, evalListCounterCfg, encL_pushL01, encR_R01, list_pow_one, ListBlank.append]
      let peelR := decide (z' < z_in ∧ 2 ≤ z_in)
      have hR_hu : CounterHalfUpdate specR (uR ++ (.R0, z_in) :: (.R01, d₂) :: Rs₂)
          ((.R01, 0) :: (.R0, z') :: (.R01, d₂) :: Rs₂)
          (stackRecordBitLen specR uR + (z_in - z')) 2 peelR := by
        refine Or.inr ⟨uR, [(.R01, 0)], .R0, z_in, z', (.R01, d₂) :: Rs₂,
          rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
        · rw [strideR_eq, bodyLen_R0]; omega
        · rw [strideR_eq, bodyLen_R0]
          have hge : z' ≤ z_in := by rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          simp [stackRecordBitLen, recLenR_R01]; omega
      refine ⟨hval, 5, by omega, by omega,
        by rw [hencR_in, ← henc_out]; exact hms,
        by rw [hencR_in]; exact hdir,
        0, wrL, stackRecordBitLen specR uR + (z_in - z'), 2, peelR, hL_hu, hR_hu, ?_, ?_, ?_⟩
      · simp only [huR_len]
        rcases hek with rfl | rfl <;> simp [z_in] <;> omega
      · rcases hek with rfl | rfl <;> omega
      · intro _
        simp only [bounceR0, stkLen_append, stackRecordBitLen, recLenR_R0, recLenR_R01,
          huR_len, hL_len]
        rcases hek with rfl | rfl <;> simp <;> omega

private theorem stepRight_sound
    (m : ListCounterMode) (isA : Bool) (q : Fin 6)
    (hm_info : modeIsRight m = true ∧
      (q = 0 ∨ q = 4) ∧
      (isA = false → q = 4) ∧
      (∀ L R, evalListCounterCfg ⟨m, L, R⟩ = (encCounterHalf specL L) {{q}}> (encCounterHalf specR R)))
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepRight isA L R = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨m, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨m, L, R⟩) k_step = some (evalListCounterCfg s') := by
  rcases hm_info with ⟨hmR_true, hq, hnotA, heval⟩
  cases R with
  | nil =>
      simp only [stepRight, Option.some.injEq] at hs; subst hs
      obtain ⟨hL_hu, _⟩ := hu_prepend_pushL01 0 [] [] L
      have ⟨hms, hdir⟩ := step_mRight_nil q hq (encCounterHalf specL L)
      refine ⟨by simp [sys, validState, validL_pushL01 0 hvL, validR, headNotR1], 5, ?_, ?_⟩
      · refine scp_flip_RL hmR_true rfl (by omega)
          (by simpa [stackRecordBitLen] using hL_hu)
          (by simpa [stackRecordBitLen, recLenR_R01] using hu_caseA specR [] [(.R01, 0)] [])
          (by omega) (by omega) (by simp) (by rw [heval]; simpa [encR_nil] using hdir)
      · rw [heval]
        simpa [evalListCounterCfg, encR_nil, encL_pushL01, encR_R01, list_pow_one, ListBlank.append] using hms
  | cons f Rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          cases isA with
          | true => cases d <;> simp [stepRight] at hs
          | false =>
              have hqE : q = 4 := hnotA rfl
              subst hqE
              have hvRs : validR Rs = true := validR_tail hvR
              have hnR1 : headNotR1 Rs = true := by
                cases Rs with
                | nil => rfl
                | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR <;> rfl
              have ⟨hms, hdir⟩ := step_mER_1 (encCounterHalf specL L)
                ((([1] : List (Fin 2)) ^ d) +> encCounterHalf specR Rs)
              have henc_in : evalListCounterCfg ⟨m, L, (.R1, d) :: Rs⟩ =
                  ((encCounterHalf specL L) {{4}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encCounterHalf specR Rs))) := by
                rw [heval]; simp [encR_R1, list_pow_succ_left, ListBlank.append]
              cases d with
              | zero =>
                  simp [stepRight] at hs; subst hs
                  have hR_hu : ∃ rdR wrR, rdR ≤ 1 ∧ wrR ≤ 1 ∧
                      CounterHalfUpdate specR ((.R1, 0) :: Rs) (pushR0 Rs) rdR wrR false := by
                    cases Rs with
                    | nil =>
                        exact ⟨1, 0, le_rfl, by omega,
                          by simpa [pushR0, stackRecordBitLen, recLenR_R1] using hu_caseA specR [(.R1, 0)] [] []⟩
                    | cons g gs =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | R1 => simp [headNotR1] at hnR1
                        | R0 =>
                            refine ⟨1, 1, le_rfl, le_rfl,
                              Or.inr ⟨[(.R1, 0)], [], .R0, dg, dg + 1, gs, rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩⟩
                            · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen, recLenR_R1]
                            · rw [strideR_eq, bodyLen_R0]; simp [stackRecordBitLen]
                            · simp; try omega
                        | R01 =>
                            exact ⟨1, 1, le_rfl, le_rfl,
                              by simpa [pushR0, stackRecordBitLen, recLenR_R1, recLenR_R0] using
                                hu_caseA specR [(.R1, 0)] [(.R0, 0)] ((.R01, dg) :: gs)⟩
                  obtain ⟨rdR, wrR, hrdR, hwrR, hhuR⟩ := hR_hu
                  refine ⟨by simp [sys, validState, hvL, validR_pushR0 hvRs, headNotR1_pushR0], 1, ?_, ?_⟩
                  · refine scp_flip_RL hmR_true rfl (by omega) (hu_refl specL L) hhuR
                      (by omega) (by omega) (by simp)
                      (by rw [henc_in]; simpa [list_pow_zero, ListBlank.append] using hdir)
                  · rw [henc_in]
                    simpa [evalListCounterCfg, encR_pushR0, list_pow_zero, ListBlank.append] using hms
              | succ d' =>
                  simp [stepRight] at hs; subst hs
                  have hvR_sub : validR ((.R1, d') :: Rs) = true := by
                    cases Rs with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
                  cases d' with
                  | zero =>
                      obtain ⟨hR_hu, _⟩ := hu_prepend_pushR01 0 [(.R1, 1)] [] Rs
                      refine ⟨by simp [sys, validState, hvL, validR_pushR0 hvR_sub, headNotR1_pushR0], 1, ?_, ?_⟩
                      · refine scp_flip_RL hmR_true rfl (by omega) (hu_refl specL L)
                          (by simpa [pushR0, stackRecordBitLen, recLenR_R1] using hR_hu)
                          (by omega) (by omega) (by simp)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in]
                        simpa [evalListCounterCfg, encR_pushR0, encR_R1, list_pow_one, ListBlank.append] using hms
                  | succ d'' =>
                      let peelR := decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2)
                      have hR_hu : CounterHalfUpdate specR ((.R1, d'' + 2) :: Rs)
                          (pushR0 ((.R1, d'' + 1) :: Rs)) 2 2 peelR := by
                        refine Or.inr ⟨[], [(.R01, 0)], .R1, d'' + 2, d'', Rs,
                          rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen]; try omega
                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen, recLenR_R01]
                      refine ⟨by simp [sys, validState, hvL, validR_pushR0 hvR_sub, headNotR1_pushR0], 1, ?_, ?_⟩
                      · refine scp_flip_RL hmR_true rfl (by omega) (hu_refl specL L) hR_hu
                          (by omega) (by omega)
                          (fun _ => by dsimp only; simp [pushR0, stackRecordBitLen, recLenR_R1, recLenR_R01]; omega)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in]
                        simpa [evalListCounterCfg, encR_pushR0, encR_R1] using hms
      | R01 =>
          simp only [stepRight, Option.some.injEq] at hs; subst hs
          obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL1 (2 * d + 1) [] [] L
          refine ⟨by simp [sys, validState, validL_pushL1 (2 * d + 1) hvL, validR_tail hvR],
            2 * (d + 1), ?_, ?_⟩
          · refine scp_same_R hmR_true rfl (by omega)
              (by simpa [stackRecordBitLen] using hL_hu)
              (by simpa [stackRecordBitLen, recLenR_R01] using hu_caseA specR [(.R01, d)] [] Rs)
              (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hL_len; omega)
          · rw [heval]
            simpa [evalListCounterCfg, encR_R01, encL_pushL1] using
              step_mRight_R01 q hq d (encCounterHalf specL L) (encCounterHalf specR Rs)
      | R0 =>
          cases Rs with
          | nil => simp [validR] at hvR
          | cons g Rs₂ =>
              rcases g with ⟨tg, d₂⟩
              cases tg with
              | R0 => simp [validR] at hvR
              | R1 => simp [validR] at hvR
              | R01 =>
                  have hvR01 : validR ((.R01, d₂) :: Rs₂) = true := validR_tail hvR
                  cases d with
                  | succ z =>
                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                      obtain ⟨hval, kb, hkb5, _, hms, hdir, rdL, wrL, rdR, wrR, peelR,
                        hL_hu, hR_hu, hrd, hwr, hcons⟩ :=
                        bounceR0_sound q hq L L [] 0 z d₂ Rs₂ hvL hvR01 (Or.inl ⟨rfl, rfl, rfl⟩)
                      refine ⟨hval, kb, ?_, by rw [heval]; exact hms⟩
                      exact scp_flip_RL hmR_true (bounceR0_mode L z d₂ Rs₂) (by omega) hL_hu hR_hu
                        (by omega) (by omega) hcons (by rw [heval]; exact hdir)
                  | zero =>
                      match d₂ with
                      | 0 =>
                          cases Rs₂ with
                          | nil =>
                              simp only [stepRight, Option.some.injEq] at hs; subst hs
                              obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 1 [] [] L
                              refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, validR], 4, ?_, ?_⟩
                              · refine scp_same_R hmR_true rfl (by omega)
                                  (by simpa [stackRecordBitLen] using hL_hu)
                                  (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R01] using
                                    hu_caseA specR [(.R0, 0), (.R01, 0)] [] [])
                                  (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hL_len; omega)
                              · rw [heval]
                                have hms := step_mRight_0010 q hq (encCounterHalf specL L) default
                                simpa [evalListCounterCfg, encL_pushL01, encR_R0, encR_R01, encR_nil,
                                  list_pow_succ_left, list_pow_zero, ListBlank.append,
                                  zero_cons_default_lb] using hms
                          | cons h3 Rs₃ =>
                              rcases h3 with ⟨t3, d3⟩
                              cases t3 with
                              | R01 => simp [validR] at hvR01
                              | R1 =>
                                  have hvR3 : validR ((.R1, d3) :: Rs₃) = true := validR_tail hvR01
                                  have hvRs3 : validR Rs₃ = true := validR_tail hvR3
                                  obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 1 [] [] L
                                  match d3 with
                                  | 0 =>
                                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                                      refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, hvRs3], 6, ?_, ?_⟩
                                      · refine scp_same_R hmR_true rfl (by omega)
                                          (by simpa [stackRecordBitLen] using hL_hu)
                                          (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R01, recLenR_R1] using
                                            hu_caseA specR [(.R0, 0), (.R01, 0), (.R1, 0)] [] Rs₃)
                                          (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hL_len; omega)
                                      · rw [heval]
                                        have hms := step_mRight_0011 q hq (encCounterHalf specL L) (encCounterHalf specR Rs₃)
                                        simpa [evalListCounterCfg, encL_pushL01, encR_R0, encR_R01, encR_R1,
                                          list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                  | 1 =>
                                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                                      obtain ⟨rdR, wrR, peelR, hrdR, hwrR, hR_hu, hR_peel⟩ :=
                                        hu_prepend_pushR0 [(.R0, 0), (.R01, 0), (.R1, 1)] [] Rs₃
                                      have ⟨hms, hdir⟩ := step_mRight_00111 q hq (encCounterHalf specL L) (encCounterHalf specR Rs₃)
                                      have henc_in : evalListCounterCfg ⟨m, L, (.R0, 0) :: (.R01, 0) :: (.R1, 1) :: Rs₃⟩ =
                                          ((encCounterHalf specL L) {{q}}>
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Rs₃)) := by
                                        rw [heval]
                                        simp [encR_R0, encR_R01, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append]
                                      refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, validR_pushR0 hvRs3, headNotR1_pushR0],
                                        7, ?_, ?_⟩
                                      · simp only [stackRecordBitLen, recLenR_R0, recLenR_R01, recLenR_R1] at hrdR hwrR
                                        refine scp_flip_RL hmR_true rfl (by omega)
                                          (by simpa [stackRecordBitLen] using hL_hu)
                                          (by simpa using hR_hu)
                                          (by omega) (by omega)
                                          (fun hp => by
                                            have hp_len := hR_peel hp
                                            dsimp only
                                            simp only [List.nil_append, stackRecordBitLen, recLenR_R0, recLenR_R01, recLenR_R1] at hL_len hp_len ⊢
                                            omega)
                                          (by rw [henc_in]; exact hdir)
                                      · rw [henc_in]
                                        simpa [evalListCounterCfg, encL_pushL01, encR_pushR0,
                                          list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                  | 2 =>
                                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                                      obtain ⟨hR_hu, _⟩ := hu_prepend_pushR01 0 [(.R0, 0), (.R01, 0), (.R1, 2)] [] Rs₃
                                      have ⟨hms, hdir⟩ := step_mRight_00111 q hq (encCounterHalf specL L)
                                        ((1 : Fin 2) >> encCounterHalf specR Rs₃)
                                      have henc_in : evalListCounterCfg ⟨m, L, (.R0, 0) :: (.R01, 0) :: (.R1, 2) :: Rs₃⟩ =
                                          ((encCounterHalf specL L) {{q}}>
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                              ((1 : Fin 2) >> encCounterHalf specR Rs₃))) := by
                                        rw [heval]
                                        simp [encR_R0, encR_R01, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append]
                                      refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, validR_pushR01 0 hvRs3, headNotR1_pushR01],
                                        7, ?_, ?_⟩
                                      · refine scp_flip_RL hmR_true rfl (by omega)
                                          (by simpa [stackRecordBitLen] using hL_hu)
                                          (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R01, recLenR_R1] using hR_hu)
                                          (by omega) (by omega) (by simp)
                                          (by rw [henc_in]; exact hdir)
                                      · rw [henc_in]
                                        simpa [evalListCounterCfg, encL_pushL01, encR_pushR01,
                                          list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                  | o' + 3 =>
                                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                                      have hvR1_sub : validR ((.R1, o') :: Rs₃) = true := by
                                        cases Rs₃ with
                                        | nil => rfl
                                        | cons g4 gs4 => rcases g4 with ⟨t4, d4⟩; cases t4 <;> simp [validR] at hvR3 ⊢ <;> exact hvR3
                                      let peelR := decide (o' < o' + 3 ∧ 2 ≤ o' + 3)
                                      have hR_hu : CounterHalfUpdate specR
                                          ((.R0, 0) :: (.R01, 0) :: (.R1, o' + 3) :: Rs₃)
                                          ((.R01, 0) :: (.R1, o') :: Rs₃) 6 2 peelR := by
                                        refine Or.inr ⟨[(.R0, 0), (.R01, 0)], [(.R01, 0)], .R1, o' + 3, o', Rs₃,
                                          rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
                                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen, recLenR_R0, recLenR_R01]; try omega
                                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen, recLenR_R01]
                                      have ⟨hms, hdir⟩ := step_mRight_00111 q hq (encCounterHalf specL L)
                                        ((1 : Fin 2) >> encCounterHalf specR ((.R1, o') :: Rs₃))
                                      have henc_in : evalListCounterCfg ⟨m, L, (.R0, 0) :: (.R01, 0) :: (.R1, o' + 3) :: Rs₃⟩ =
                                          ((encCounterHalf specL L) {{q}}>
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                              ((1 : Fin 2) >> encCounterHalf specR ((.R1, o') :: Rs₃)))) := by
                                        rw [heval, encR_R0 0, encR_R01 0, encR_R1 (o' + 3),
                                            show o' + 3 + 1 = 3 + (o' + 1) by omega,
                                            list_pow_add ([1] : List (Fin 2)) 3 (o' + 1), append_assoc_lb,
                                            ← encR_R1 o']
                                        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                                      refine ⟨by simp [sys, validState, validR, validL_pushL01 1 hvL, hvR1_sub, headNotR1],
                                        7, ?_, ?_⟩
                                      · refine scp_flip_RL hmR_true rfl (by omega)
                                          (by simpa [stackRecordBitLen] using hL_hu)
                                          hR_hu (by omega) (by omega)
                                          (fun _ => by
                                            dsimp only
                                            simp only [List.nil_append, stackRecordBitLen, recLenR_R0, recLenR_R01, recLenR_R1] at hL_len ⊢
                                            omega)
                                          (by rw [henc_in]; exact hdir)
                                      · rw [henc_in]
                                        simpa [evalListCounterCfg, encL_pushL01, encR_R01,
                                          list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                              | R0 =>
                                  have hvR3 : validR ((.R0, d3) :: Rs₃) = true := validR_tail hvR01
                                  match d3 with
                                  | 0 =>
                                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                                      obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 1 [] [] L
                                      refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, validR_tail hvR3], 4, ?_, ?_⟩
                                      · refine scp_same_R hmR_true rfl (by omega)
                                          (by simpa [stackRecordBitLen] using hL_hu)
                                          (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R01] using
                                            hu_caseA specR [(.R0, 0), (.R01, 0), (.R0, 0)] [] Rs₃)
                                          (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hL_len; omega)
                                      · rw [heval]
                                        have hms := step_mRight_0010 q hq (encCounterHalf specL L) (encCounterHalf specR Rs₃)
                                        simpa [evalListCounterCfg, encL_pushL01, encR_R0, encR_R01,
                                          list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                  | 1 =>
                                      simp only [stepRight, Option.some.injEq] at hs; subst hs
                                      have hvR3_0 : validR ((.R0, 0) :: Rs₃) = true := by
                                        cases Rs₃ with
                                        | nil => simp [validR] at hvR3
                                        | cons g4 gs4 => rcases g4 with ⟨t4, d4⟩; cases t4 <;> simp [validR] at hvR3 ⊢ <;> exact hvR3
                                      obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 1 [] [] L
                                      refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, hvR3_0], 4, ?_, ?_⟩
                                      · refine scp_same_R hmR_true rfl (by omega)
                                          (by simpa [stackRecordBitLen] using hL_hu)
                                          (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R01] using
                                            hu_caseA specR [(.R0, 0), (.R01, 0), (.R0, 1)] [(.R0, 0)] Rs₃)
                                          (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hL_len; omega)
                                      · rw [heval]
                                        have hms := step_mRight_0010 q hq (encCounterHalf specL L)
                                          (encCounterHalf specR ((.R0, 0) :: Rs₃))
                                        simpa [evalListCounterCfg, encL_pushL01, encR_R0, encR_R01,
                                          list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                  | z₃ + 2 =>
                                      cases Rs₃ with
                                      | nil => simp [validR] at hvR3
                                      | cons g4 Rs₄ =>
                                          rcases g4 with ⟨t4, d4⟩
                                          cases t4 with
                                          | R0 => simp [validR] at hvR3
                                          | R1 => simp [validR] at hvR3
                                          | R01 =>
                                              simp only [stepRight, Option.some.injEq] at hs; subst hs
                                              have hvR4 : validR ((.R01, d4) :: Rs₄) = true := validR_tail hvR3
                                              obtain ⟨hval, kb, hkb5, _, hms_b, hdir_b, rdL, wrL, rdR, wrR, peelR,
                                                hL_hu, hR_hu, hrd, hwr, hcons⟩ :=
                                                bounceR0_sound 4 (Or.inr rfl) L (pushL01 1 L) [(.R0, 0), (.R01, 0)] 4 z₃ d4 Rs₄
                                                  (validL_pushL01 1 hvL) hvR4 (Or.inr ⟨rfl, rfl, rfl⟩)
                                              have hms_pre : multiStep target_tm
                                                  (evalListCounterCfg ⟨m, L, (.R0, 0) :: (.R01, 0) :: (.R0, z₃ + 2) :: (.R01, d4) :: Rs₄⟩) 4 =
                                                  some ((encCounterHalf specL (pushL01 1 L)) {{4}}>
                                                    (encCounterHalf specR ((.R0, z₃ + 1) :: (.R01, d4) :: Rs₄))) := by
                                                have h0 := step_mRight_0010 q hq (encCounterHalf specL L)
                                                  (encCounterHalf specR ((.R0, z₃ + 1) :: (.R01, d4) :: Rs₄))
                                                rw [heval, encR_R0 0, encR_R01 0, encR_R0 (z₃ + 2),
                                                    list_pow_succ_left ([0] : List (Fin 2)) (z₃ + 2),
                                                    append_assoc_lb, ← encR_R0 (z₃ + 1)]
                                                simpa [encL_pushL01, list_pow_succ_left, list_pow_zero, ListBlank.append] using h0
                                              refine ⟨hval, 4 + kb, ?_, ms_add hms_pre hms_b⟩
                                              exact scp_flip_RL hmR_true (bounceR0_mode (pushL01 1 L) z₃ d4 Rs₄) (by omega) hL_hu
                                                (by simpa using hR_hu)
                                                (by omega) (by omega)
                                                (fun hp => by simpa using hcons hp)
                                                (glcDir_add (by omega) hms_pre hdir_b)
                      | 1 =>
                          simp only [stepRight, Option.some.injEq] at hs; subst hs
                          have hvRs2 : validR Rs₂ = true := validR_tail hvR01
                          obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 1 [] [] L
                          obtain ⟨rdR, wrR, peelR, hrdR, hwrR, hR_hu, hR_peel⟩ :=
                            hu_prepend_pushR0 [(.R0, 0), (.R01, 1)] [] Rs₂
                          have ⟨hms, hdir⟩ := step_mRight_00101 q hq (encCounterHalf specL L) (encCounterHalf specR Rs₂)
                          have henc_in : evalListCounterCfg ⟨m, L, (.R0, 0) :: (.R01, 1) :: Rs₂⟩ =
                              ((encCounterHalf specL L) {{q}}>
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Rs₂)) := by
                            rw [heval]
                            simp [encR_R0, encR_R01, list_pow_succ_left, list_pow_zero, ListBlank.append]
                          refine ⟨by simp [sys, validState, validL_pushL01 1 hvL, validR_pushR0 hvRs2, headNotR1_pushR0],
                            5, ?_, ?_⟩
                          · simp only [stackRecordBitLen, recLenR_R0, recLenR_R01] at hrdR hwrR
                            refine scp_flip_RL hmR_true rfl (by omega)
                              (by simpa [stackRecordBitLen] using hL_hu)
                              (by simpa using hR_hu)
                              (by omega) (by omega)
                              (fun hp => by
                                have hp_len := hR_peel hp
                                dsimp only
                                simp only [List.nil_append, stackRecordBitLen, recLenR_R0, recLenR_R01] at hL_len hp_len ⊢
                                omega)
                              (by rw [henc_in]; exact hdir)
                          · rw [henc_in]
                            simpa [evalListCounterCfg, encL_pushL01, encR_pushR0,
                              list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                      | d₂' + 2 =>
                          simp only [stepRight, Option.some.injEq] at hs; subst hs
                          have hvR_sub : validR ((.R01, d₂') :: Rs₂) = true := by
                            cases Rs₂ with
                            | nil => rfl
                            | cons g3 gs3 => rcases g3 with ⟨t3, d3⟩; cases t3 <;> simp [validR] at hvR01 ⊢ <;> exact hvR01
                          obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 1 [] [] L
                          let peelR := decide (d₂' < d₂' + 2 ∧ 2 ≤ d₂' + 2)
                          have hR_hu : CounterHalfUpdate specR
                              ((.R0, 0) :: (.R01, d₂' + 2) :: Rs₂)
                              ((.R0, 0) :: (.R01, d₂') :: Rs₂) 5 1 peelR := by
                            refine Or.inr ⟨[(.R0, 0)], [(.R0, 0)], .R01, d₂' + 2, d₂', Rs₂,
                              rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
                            · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen, recLenR_R0]; try omega
                            · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen, recLenR_R0]
                          have ⟨hms, hdir⟩ := step_mRight_00101 q hq (encCounterHalf specL L)
                            (encCounterHalf specR ((.R01, d₂') :: Rs₂))
                          have henc_in : evalListCounterCfg ⟨m, L, (.R0, 0) :: (.R01, d₂' + 2) :: Rs₂⟩ =
                              ((encCounterHalf specL L) {{q}}>
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                  encCounterHalf specR ((.R01, d₂') :: Rs₂))) := by
                            rw [heval, encR_R0 0, encR_R01 (d₂' + 2),
                                list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 2), append_assoc_lb,
                                list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1), append_assoc_lb,
                                ← encR_R01 d₂']
                            simp [list_pow_one, ListBlank.append]
                          refine ⟨by simp [sys, validState, validR, validL_pushL01 1 hvL, hvR_sub, headNotR1],
                            5, ?_, ?_⟩
                          · refine scp_flip_RL hmR_true rfl (by omega)
                              (by simpa [stackRecordBitLen] using hL_hu)
                              hR_hu (by omega) (by omega)
                              (fun _ => by
                                dsimp only
                                simp only [List.nil_append, stackRecordBitLen, recLenR_R0, recLenR_R01] at hL_len ⊢
                                omega)
                              (by rw [henc_in]; exact hdir)
                          · rw [henc_in]
                            simpa [evalListCounterCfg, encL_pushL01, encR_R0,
                              list_pow_succ_left, list_pow_zero, ListBlank.append] using hms

theorem guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        modeIsRight modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, hmR⟩
  cases m with
  | mAR =>
      exact stepRight_sound .mAR true 0
        ⟨rfl, Or.inl rfl, (fun h => by cases h), fun _ _ => rfl⟩ L R s' hvL hvR hs
  | mER =>
      exact stepRight_sound .mER false 4
        ⟨rfl, Or.inr rfl, (fun _ => rfl), fun _ _ => rfl⟩ L R s' hvL hvR hs
  | mDL =>
      cases L with
      | nil =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          have ⟨hms, hdir⟩ := step_mDL_nil (encCounterHalf specR R)
          refine ⟨by simp [sys, validState, validL, hvR], 3, ?_, ?_⟩
          · refine scp_flip_LR rfl rfl (by omega)
              (by simpa [stackRecordBitLen, recLenL_L1] using hu_caseA specL [] [(.L1, 1)] [])
              (hu_refl specR R) (by omega) (by omega) (by simp) hdir
          · simpa [evalListCounterCfg, encL_nil, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR01 d [] [] R
              refine ⟨by simp [sys, validState, validL_tail hvL, validR_pushR01 d hvR, headNotR1_pushR01],
                2 * (d + 1), ?_, ?_⟩
              · refine scp_same_L rfl rfl (by omega)
                  (by simpa [stackRecordBitLen, recLenL_L01] using hu_caseA specL [(.L01, d)] [] Ls)
                  (by simpa [stackRecordBitLen] using hR_hu)
                  (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hR_len; omega)
              · simpa [evalListCounterCfg, encL_L01, encR_pushR01] using
                  step_mDL_L01 d (encCounterHalf specL Ls) (encCounterHalf specR R)
          | L1 =>
              have hnL1 : ∀ d' rs, Ls ≠ (.L1, d') :: rs := fun d' rs hE => by
                subst hE; simp [validL] at hvL
              have hvLs : validL Ls = true := validL_tail hvL
              match d with
              | 0 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  obtain ⟨wrR, hwrR, hR_hu, _, _⟩ := hu_pushR0_notR1 hmR
                  have ⟨hms, hdir⟩ := step_mDL_1_0 (encCounterHalf specL Ls) (encCounterHalf specR R)
                    (encL_head0_of_not_L1 hnL1)
                  refine ⟨by simp [sys, validState, hvLs, validR_pushR0 hvR], 2, ?_, ?_⟩
                  · refine scp_flip_LR rfl rfl (by omega)
                      (by simpa [stackRecordBitLen, recLenL_L1] using hu_caseA specL [(.L1, 0)] [] Ls)
                      hR_hu (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encL_L1, list_pow_one, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encL_L1, encR_pushR0, list_pow_one, ListBlank.append] using hms
              | 1 =>
                  cases Ls with
                  | nil =>
                      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                      obtain ⟨wrR, hwrR, hR_hu, hgR⟩ := hu_pushR01_pushR0_notR1 hmR
                      refine ⟨by simp [sys, validState, validL,
                        validR_pushR01 0 (validR_pushR0 hvR), headNotR1_pushR01], 5, ?_, ?_⟩
                      · refine scp_same_L rfl rfl (by omega)
                          (by simpa [stackRecordBitLen, recLenL_L1] using hu_caseA specL [(.L1, 1)] [] [])
                          hR_hu (by omega) (by omega) hgR
                      · simpa [evalListCounterCfg, encL_L1, encL_nil, encR_pushR01, encR_pushR0,
                          list_pow_succ_left, list_pow_zero, ListBlank.append] using
                          step_mDL_11_nil (encCounterHalf specR R)
                  | cons g Ls₂ =>
                      rcases g with ⟨tg, d₂⟩
                      cases tg with
                      | L1 => exact absurd rfl (hnL1 d₂ Ls₂)
                      | L01 =>
                          have hvLs2 : validL Ls₂ = true := validL_tail hvLs
                          cases d₂ with
                          | zero =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              obtain ⟨hL_hu, _⟩ := hu_prepend_pushL1 0 [(.L1, 1), (.L01, 0)] [] Ls₂
                              obtain ⟨wrR, hwrR, hR_hu, hgR⟩ := hu_pushR01_pushR0_notR1 hmR
                              refine ⟨by simp [sys, validState, validL_pushL1 0 hvLs2,
                                validR_pushR01 0 (validR_pushR0 hvR), headNotR1_pushR01], 5, ?_, ?_⟩
                              · refine scp_same_L rfl rfl (by omega)
                                  (by simpa [stackRecordBitLen, recLenL_L1, recLenL_L01] using hL_hu)
                                  hR_hu (by omega) (by omega) hgR
                              · simpa [evalListCounterCfg, encL_L1, encL_L01, encL_pushL1,
                                  encR_pushR01, encR_pushR0, list_pow_succ_left, list_pow_zero,
                                  ListBlank.append] using
                                  step_mDL_11_01 (encCounterHalf specL Ls₂) (encCounterHalf specR R)
                          | succ d₂' =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hvL_out : validL ((.L01, d₂' + 2) :: Ls₂) = true := by
                                cases Ls₂ with
                                | nil => rfl
                                | cons h3 rs3 => rcases h3 with ⟨t3, d3⟩; cases t3 <;> simp [validL] at hvLs ⊢ <;> exact hvLs
                              have hL_hu : CounterHalfUpdate specL
                                  ((.L1, 1) :: (.L01, d₂' + 1) :: Ls₂) ((.L01, d₂' + 2) :: Ls₂) 2 2 false := by
                                refine Or.inr ⟨[(.L1, 1)], [], .L01, d₂' + 1, d₂' + 2, Ls₂,
                                  rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩
                                · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen, recLenL_L1]
                                · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen]
                                · simp; try omega
                              have ⟨hms, hdir⟩ := step_mDL_11_0101
                                ((([0, 1] : List (Fin 2)) ^ d₂') +> encCounterHalf specL Ls₂)
                                (encCounterHalf specR R)
                              have henc_in : evalListCounterCfg ⟨.mDL, (.L1, 1) :: (.L01, d₂' + 1) :: Ls₂, R⟩ =
                                  (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                    ((([0, 1] : List (Fin 2)) ^ d₂') +> encCounterHalf specL Ls₂)) <{{3}} encCounterHalf specR R) := by
                                simp only [evalListCounterCfg, encL_L1, encL_L01]
                                rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) d₂', append_assoc_lb]
                                simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                              have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                    ((([0, 1] : List (Fin 2)) ^ d₂') +> encCounterHalf specL Ls₂)) {{4}}> encCounterHalf specR R) =
                                  evalListCounterCfg ⟨.mER, (.L01, d₂' + 2) :: Ls₂, R⟩ := by
                                simp only [evalListCounterCfg, encL_L01]
                                rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 2), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) d₂', append_assoc_lb]
                                simp [ListBlank.append]
                              refine ⟨by simp [sys, validState, hvL_out, hvR], 11, ?_, ?_⟩
                              · refine scp_flip_LR rfl rfl (by omega) hL_hu (hu_refl specR R)
                                  (by omega) (by omega) (by simp) (by rw [henc_in]; exact hdir)
                              · rw [henc_in, ← henc_out]; exact hms
              | 2 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  obtain ⟨hL_hu, _⟩ := hu_prepend_pushL01 0 [(.L1, 2)] [] Ls
                  obtain ⟨wrR, hwrR, hR_hu, _, _⟩ := hu_pushR0_notR1 hmR
                  have ⟨hms, hdir⟩ := step_mDL_111 (encCounterHalf specL Ls) (encCounterHalf specR R)
                  refine ⟨by simp [sys, validState, validL_pushL01 0 hvLs, validR_pushR0 hvR], 4, ?_, ?_⟩
                  · refine scp_flip_LR rfl rfl (by omega)
                      (by simpa [stackRecordBitLen, recLenL_L1] using hL_hu)
                      hR_hu (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encL_L1, encL_pushL01, encR_pushR0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | 3 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvL_out : validL ((.L01, 0) :: (.L1, 0) :: Ls) = true := by
                    cases Ls with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
                  obtain ⟨wrR, hwrR, hR_hu, _, _⟩ := hu_pushR0_notR1 hmR
                  have ⟨hms, hdir⟩ := step_mDL_111 (encCounterHalf specL ((.L1, 0) :: Ls)) (encCounterHalf specR R)
                  refine ⟨by simp [sys, validState, hvL_out, validR_pushR0 hvR], 4, ?_, ?_⟩
                  · refine scp_flip_LR rfl rfl (by omega)
                      (by simpa [stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specL [(.L1, 3)] [(.L01, 0), (.L1, 0)] Ls)
                      hR_hu (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encL_L1, encL_L01, encR_pushR0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | 4 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvL_out : validL ((.L01, 0) :: (.L1, 1) :: Ls) = true := by
                    cases Ls with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
                  obtain ⟨wrR, hwrR, hR_hu, _, _⟩ := hu_pushR0_notR1 hmR
                  have ⟨hms, hdir⟩ := step_mDL_111 (encCounterHalf specL ((.L1, 1) :: Ls)) (encCounterHalf specR R)
                  refine ⟨by simp [sys, validState, hvL_out, validR_pushR0 hvR], 4, ?_, ?_⟩
                  · refine scp_flip_LR rfl rfl (by omega)
                      (by simpa [stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specL [(.L1, 4)] [(.L01, 0), (.L1, 1)] Ls)
                      hR_hu (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encL_L1, encL_L01, encR_pushR0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | 5 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvL_out : validL ((.L01, 0) :: (.L1, 2) :: Ls) = true := by
                    cases Ls with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
                  obtain ⟨wrR, hwrR, hR_hu, _, _⟩ := hu_pushR0_notR1 hmR
                  have ⟨hms, hdir⟩ := step_mDL_111 (encCounterHalf specL ((.L1, 2) :: Ls)) (encCounterHalf specR R)
                  refine ⟨by simp [sys, validState, hvL_out, validR_pushR0 hvR], 4, ?_, ?_⟩
                  · refine scp_flip_LR rfl rfl (by omega)
                      (by simpa [stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specL [(.L1, 5)] [(.L01, 0), (.L1, 2)] Ls)
                      hR_hu (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encL_L1, encL_L01, encR_pushR0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | d' + 6 =>
                  have hvL_sub : ∀ k, validL ((.L01, 0) :: (.L1, k) :: Ls) = true := fun k => by
                    cases Ls with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
                  cases R with
                  | nil =>
                      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                      let peelL := decide (d' < d' + 6 ∧ 2 ≤ d' + 6)
                      have hL_hu : CounterHalfUpdate specL ((.L1, d' + 6) :: Ls)
                          ((.L01, 0) :: (.L1, d') :: Ls) 6 2 peelL := by
                        refine Or.inr ⟨[], [(.L01, 0)], .L1, d' + 6, d', Ls,
                          rfl, rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
                        · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen]; try omega
                        · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen, recLenL_L01]
                      have hR_hu : CounterHalfUpdate specR [] [(.R0, 0), (.R01, 2)] 0 7 false := by
                        simpa [stackRecordBitLen, recLenR_R0, recLenR_R01] using
                          hu_caseA specR [] [(.R0, 0), (.R01, 2)] []
                      have ⟨hms, hdir⟩ := step_mDL_1pow7_nil
                        ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)
                      have henc_in : evalListCounterCfg ⟨.mDL, (.L1, d' + 6) :: Ls, []⟩ =
                          (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                            ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) <{{3}} default) := by
                        simp only [evalListCounterCfg, encL_L1, encR_nil]
                        rw [show d' + 6 + 1 = 7 + d' by omega, list_pow_add ([1] : List (Fin 2)) 7 d', append_assoc_lb]
                        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                      have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                            ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) {{4}}>
                          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default)) =
                          evalListCounterCfg ⟨.mER, (.L01, 0) :: (.L1, d') :: Ls, [(.R0, 0), (.R01, 2)]⟩ := by
                        simp [evalListCounterCfg, encL_L01, encL_L1, encR_R0, encR_R01, encR_nil,
                          list_pow_succ_left, list_pow_zero, ListBlank.append]
                      refine ⟨by simp [sys, validState, hvL_sub d', validR], 17, ?_, ?_⟩
                      · refine scp_flip_LR rfl rfl (by omega) hL_hu hR_hu (by omega) (by omega)
                          (fun _ => by simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenR_R0, recLenR_R01]; omega)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in, ← henc_out]; exact hms
                  | cons rf rfs =>
                      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                      obtain ⟨wrR, hwrR, hR_hu, _, hR_ne⟩ := hu_pushR0_notR1 hmR
                      let peelL := decide (d' + 3 < d' + 6 ∧ 2 ≤ d' + 6)
                      have hL_hu : CounterHalfUpdate specL ((.L1, d' + 6) :: Ls)
                          ((.L01, 0) :: (.L1, d' + 3) :: Ls) 3 2 peelL := by
                        refine Or.inr ⟨[], [(.L01, 0)], .L1, d' + 6, d' + 3, Ls,
                          rfl, rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
                        · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen]; try omega
                        · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen, recLenL_L01]
                      have ⟨hms, hdir⟩ := step_mDL_111
                        (encCounterHalf specL ((.L1, d' + 3) :: Ls)) (encCounterHalf specR (rf :: rfs))
                      have henc_in : evalListCounterCfg ⟨.mDL, (.L1, d' + 6) :: Ls, rf :: rfs⟩ =
                          (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                            encCounterHalf specL ((.L1, d' + 3) :: Ls)) <{{3}} encCounterHalf specR (rf :: rfs)) := by
                        simp only [evalListCounterCfg, encL_L1]
                        rw [show d' + 6 + 1 = 3 + (d' + 3 + 1) by omega,
                            list_pow_add ([1] : List (Fin 2)) 3 (d' + 3 + 1), append_assoc_lb]
                        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                      have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L1, d' + 3) :: Ls)) {{4}}>
                          ((0 : Fin 2) >> encCounterHalf specR (rf :: rfs))) =
                          evalListCounterCfg ⟨.mER, (.L01, 0) :: (.L1, d' + 3) :: Ls, pushR0 (rf :: rfs)⟩ := by
                        simp [evalListCounterCfg, encL_L01, encR_pushR0, list_pow_one, ListBlank.append]
                      refine ⟨by simp [sys, validState, hvL_sub (d' + 3), validR_pushR0 hvR], 4, ?_, ?_⟩
                      · refine scp_flip_LR rfl rfl (by omega) hL_hu hR_hu (by omega) (by omega)
                          (fun _ => by
                            have hr1 := hR_ne (by simp)
                            simp only [stackRecordBitLen, recLenL_L1, recLenL_L01] at hr1 ⊢
                            omega)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in, ← henc_out]; exact hms

private theorem halt_stepRight_impossible (isA : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvR : validR R = true) (hh : stepRight isA L R = none) :
    isA = true ∧ ∃ d Rs, R = (.R1, d) :: Rs := by
  cases R with
  | nil => simp [stepRight] at hh
  | cons f Rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          cases isA with
          | true => exact ⟨rfl, d, Rs, rfl⟩
          | false => cases d <;> simp [stepRight] at hh
      | R01 => simp [stepRight] at hh
      | R0 =>
          cases Rs with
          | nil => simp [validR] at hvR
          | cons g Rs₂ =>
              rcases g with ⟨tg, d₂⟩
              cases tg with
              | R0 => simp [validR] at hvR
              | R1 => simp [validR] at hvR
              | R01 =>
                  have hvR01 : validR ((.R01, d₂) :: Rs₂) = true := validR_tail hvR
                  cases d with
                  | succ _ => simp [stepRight] at hh
                  | zero =>
                      match d₂ with
                      | 1 | _ + 2 => simp [stepRight] at hh
                      | 0 =>
                          cases Rs₂ with
                          | nil => simp [stepRight] at hh
                          | cons h3 Rs₃ =>
                              rcases h3 with ⟨t3, d3⟩
                              cases t3 with
                              | R01 => simp [validR] at hvR01
                              | R1 =>
                                  match d3 with
                                  | 0 | 1 | 2 | _ + 3 => simp [stepRight] at hh
                              | R0 =>
                                  have hvR3 : validR ((.R0, d3) :: Rs₃) = true := validR_tail hvR01
                                  match d3 with
                                  | 0 | 1 => simp [stepRight] at hh
                                  | z₃ + 2 =>
                                      cases Rs₃ with
                                      | nil => simp [validR] at hvR3
                                      | cons g4 Rs₄ =>
                                          rcases g4 with ⟨t4, _⟩
                                          cases t4 <;> simp [validR] at hvR3
                                          simp [stepRight] at hh

theorem guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hh : sys.stepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨_, hvR⟩, _⟩
  cases m with
  | mDL =>
      cases L with
      | nil => simp [sys, stepMacro] at hh
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 => simp [sys, stepMacro] at hh
          | L1 =>
              match d with
              | 0 | 2 | 3 | 4 | 5 => simp [sys, stepMacro] at hh
              | 1 =>
                  cases Ls with
                  | nil => simp [sys, stepMacro] at hh
                  | cons g _ => rcases g with ⟨_, d2⟩; cases d2 <;> simp [sys, stepMacro] at hh
              | _ + 6 => cases R <;> simp [sys, stepMacro] at hh
  | mER =>
      obtain ⟨hA, _⟩ := halt_stepRight_impossible false L R hvR hh
      cases hA
  | mAR =>
      obtain ⟨_, d, Rs, rfl⟩ := halt_stepRight_impossible true L R hvR hh
      refine ⟨0, evalListCounterCfg ⟨.mAR, L, (.R1, d) :: Rs⟩, by omega, rfl, ?_⟩
      simpa [evalListCounterCfg, encR_R1, list_pow_succ_left, ListBlank.append] using
        step_mAR_1_halt (encCounterHalf specL L) ((([1] : List (Fin 2)) ^ d) +> encCounterHalf specR Rs)

-- ============================================================================
-- Section 8: Blank-Tape Entry, Mode Visitation, Orbit Witnesses & Sweep Family
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨10, by decide, ?_⟩
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
      ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [h_init]
  simp only [sys, startState, evalListCounterCfg, encL_L1, encL_nil, encR_R01, encR_nil,
    list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append, ListBlank.append]
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem mode_vis_0 :
    (match iterGuardedMacro stepMacro 0 startState with
     | some s => decide (s.mode = .mAR)
     | none => false) = true := rfl

private theorem mode_vis_2 :
    (match iterGuardedMacro stepMacro 2 startState with
     | some s => decide (s.mode = .mDL)
     | none => false) = true := rfl

private theorem mode_vis_4 :
    (match iterGuardedMacro stepMacro 4 startState with
     | some s => decide (s.mode = .mER)
     | none => false) = true := rfl

private theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAR =>
      have h := mode_vis_0
      cases hiter : iterGuardedMacro stepMacro 0 startState with
      | none => rw [hiter] at h; cases h
      | some s => rw [hiter] at h; exact ⟨0, s, by decide, hiter, of_decide_eq_true h⟩
  | mER =>
      have h := mode_vis_4
      cases hiter : iterGuardedMacro stepMacro 4 startState with
      | none => rw [hiter] at h; cases h
      | some s => rw [hiter] at h; exact ⟨4, s, by decide, hiter, of_decide_eq_true h⟩
  | mDL =>
      have h := mode_vis_2
      cases hiter : iterGuardedMacro stepMacro 2 startState with
      | none => rw [hiter] at h; cases h
      | some s => rw [hiter] at h; exact ⟨2, s, by decide, hiter, of_decide_eq_true h⟩

private def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.L.length) && s.L.any (fun r => 12 ≤ recordBitLen specL r)

private def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) &&
    s.L.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specL.stride r.1 * (specL.body r.1).length))

private def is_sw_pred (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.L with
  | .mDL, (.L01, d) :: _ => decide (6 ≤ d)
  | _, _ => false

private theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 47 startState with
     | some s => pred_nd s
     | none => false) = true := rfl

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 47 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨47, s, by decide, hiter, hlen, r, hmem, hrb⟩

private theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 47 startState with
     | some s => pred_grow s
     | none => false) = true := rfl

private theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧ 12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧ 12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro stepMacro 47 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, hL⟩
      exact ⟨47, s, by decide, hiter, hlen, Or.inl hL⟩

private theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 47 startState with
     | some s => is_sw_pred s
     | none => false) = true := rfl

private theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  have h := orbit_sw_check
  cases hiter : iterGuardedMacro stepMacro 47 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_pred] at h
      cases L with
      | nil => simp at h
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t <;> simp at h
          let s' : GLCState ListCounterMode TokL TokR := ⟨.mDL, Ls, pushR01 d R⟩
          have hs : sys.stepMacro ⟨.mDL, (.L01, d) :: Ls, R⟩ = some s' := rfl
          refine ⟨47, ⟨.mDL, (.L01, d) :: Ls, R⟩, s', 2 * (d + 1), by decide, hiter, hs, by omega, ?_, ?_⟩
          · simp only [evalListCounterCfg, s', encL_L01, encR_pushR01]
            exact step_mDL_L01 d (encCounterHalf specL Ls) (encCounterHalf specR R)
          · refine Or.inl ⟨⟨(.L01, d), Ls, rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
            simp only [sys, topRecordBitLen, recLenL_L01]
            omega

private def altL : ℕ → List (TokL × ℕ)
  | 0 => []
  | n + 1 =>
      match altL n with
      | (.L01, d) :: rs => (.L1, 0) :: (.L01, d) :: rs
      | rs => (.L01, 0) :: rs

private theorem validL_altL : ∀ D : ℕ, validL (altL D) = true ∧ (altL D).length = D
  | 0 => ⟨rfl, rfl⟩
  | D + 1 => by
      obtain ⟨hv, hlen⟩ := validL_altL D
      simp only [altL]
      cases h : altL D with
      | nil => rw [h] at hlen; exact ⟨rfl, by simp [← hlen]⟩
      | cons f rs =>
          rw [h] at hv hlen
          rcases f with ⟨t, d⟩
          cases t with
          | L01 => exact ⟨by simpa [validL] using hv, by simp [← hlen]⟩
          | L1 => exact ⟨by simpa [validL] using hv, by simp [← hlen]⟩

private theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  obtain ⟨hv, hlen⟩ := validL_altL D
  exact ⟨⟨.mAR, altL D, []⟩, by simp [sys, validState, hv, validR], by simp [hlen]⟩

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.L01, n)], []⟩

private theorem parametric_sweep_family :
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (sf n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (sf n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨
           (ConsumesTopCounter sys.specR (sf n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (sf n).R)) := by
  refine ⟨s_fam, fun n => ?_⟩
  refine ⟨by simp [sys, validState, s_fam, validL, validR, headNotR1],
    ⟨.mDL, [], [(.R01, n)]⟩, 2 * (n + 1), rfl, by omega, ?_, ?_⟩
  · simp only [evalListCounterCfg, s_fam, encL_L01, encL_nil, encR_R01, encR_nil]
    exact step_mDL_L01 n default default
  · refine Or.inl ⟨⟨(.L01, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenL_L01]
    omega

-- ============================================================================
-- Section 9: Remaining Audit Obligations & Goal Theorem
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mAR, .mER, .mDL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L01, .L1], [.R01, .R0, .R1],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> simp,
    fun t => by cases t <;> simp⟩

private theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

private theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

private theorem audit_modes_view :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mAR => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩
  | mER => exact ⟨by decide, by decide, 4, fun _ _ => rfl⟩
  | mDL => exact ⟨by decide, by decide, 3, fun _ _ => rfl⟩

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedL_of_validL hv.1.1, mergedR_of_validR hv.1.2,
    anchoredL_all s.L, anchoredR_of_validR hv.1.2⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks, audit_specL, audit_specR,
    audit_modes_view, audit_canonical, evalListCounterCfg_inj,
    Or.inl ⟨left_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide, by decide,
    init_reaches_guarded_list_counter_system,
    modes_visited_witness,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.PriorGuarded
