/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
--            (Exact Mirror Twin of Holdout this machine, `mir = True`, `perm = BCDAEF`)
-- ============================================================================

/-- Two nullary head modes of Holdout this machine, eliminating 4 raw TM states (`C`, `D`, `E`, `F`). -/
inductive ListCounterMode
  | mBL
  | mAR
  deriving DecidableEq, Repr

/-- Passive left-stack record tags (canonical bijection on `ListBlank (Fin 2)`, all `stride = 1`):
    - `L01`: `[0, 1] ^ (d + 1)`
    - `L0`:  `[0] ^ (d + 1)` (always immediately followed by `L01`)
    - `L1`:  `[1] ^ (d + 1)` -/
inductive TokL
  | L01
  | L0
  | L1
  deriving DecidableEq, Repr

/-- Active right-stack record tags (`NoFactor [0, 0, 1]`, all `stride = 1`):
    - `R01`: `[0, 1] ^ (d + 1)`
    - `R1`:  `[1] ^ (d + 1)` -/
inductive TokR
  | R01
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L01 => [0, 1]
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R01 => [0, 1]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L01, _)] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L01, _) :: r₂ :: rest => validL (r₂ :: rest)
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: r₂ :: rest => validL (r₂ :: rest)
  | (.L0, _) :: (.L01, d₂) :: rest => validL ((.L01, d₂) :: rest)
  | (.L0, _) :: _ => false

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.R01, _) :: (.R01, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false
  | _ :: r₂ :: rest => validR (r₂ :: rest)

def headNotL1 : List (TokL × ℕ) → Bool
  | (.L1, _) :: _ => false
  | _ => true

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R &&
    match s.mode with
    | .mAR => headNotL1 s.L
    | .mBL => true

def pushR1 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, k)]
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | f :: rest => (.R1, k) :: f :: rest

def pushR01 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R01, k)]
  | (.R01, d) :: rest => (.R01, d + k + 1) :: rest
  | f :: rest => (.R01, k) :: f :: rest

def pushL01 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L01, k)]
  | (.L01, d) :: rest => (.L01, d + k + 1) :: rest
  | f :: rest => (.L01, k) :: f :: rest

def pushL1 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, k)]
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | f :: rest => (.L1, k) :: f :: rest

def pushL0 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L01, d) :: rest => (.L0, 0) :: (.L01, d) :: rest
  | (.L1, 0) :: rest => pushL01 0 rest
  | (.L1, d + 1) :: rest => (.L01, 0) :: (.L1, d) :: rest

def bounceL0 (R : List (TokR × ℕ)) (z d₂ : ℕ) (Ls₂ : List (TokL × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  match z with
  | 0 => ⟨.mAR,
      match d₂ with
      | 0 => pushL01 0 (pushL0 Ls₂)
      | d₂' + 1 => (.L01, 0) :: (.L0, 0) :: (.L01, d₂') :: Ls₂,
      pushR1 0 R⟩
  | 1 => ⟨.mAR,
      match d₂ with
      | 0 => (.L01, 0) :: pushL1 0 Ls₂
      | d₂' + 1 => (.L01, 0) :: (.L1, 0) :: (.L01, d₂') :: Ls₂,
      pushR01 0 R⟩
  | 2 => ⟨.mAR, (.L01, d₂ + 1) :: Ls₂, pushR01 0 R⟩
  | z' + 3 => ⟨.mAR, (.L01, 0) :: (.L0, z') :: (.L01, d₂) :: Ls₂, pushR01 0 R⟩

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
      match s.R with
      | [] => some ⟨.mBL, s.L, [(.R1, 1)]⟩
      | (.R01, d) :: Rs => some ⟨.mAR, pushL01 d s.L, Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mBL, pushL0 s.L, Rs⟩
      | (.R1, 1) :: [] => some ⟨.mAR, pushL01 0 (pushL0 s.L), []⟩
      | (.R1, 1) :: (_, 0) :: Rs₂ => some ⟨.mAR, pushL01 0 (pushL0 s.L), pushR1 0 Rs₂⟩
      | (.R1, 1) :: (_, d₂ + 1) :: Rs₂ => some ⟨.mBL, s.L, (.R01, d₂ + 2) :: Rs₂⟩
      | (.R1, 2) :: Rs => some ⟨.mBL, pushL0 s.L, pushR01 0 Rs⟩
      | (.R1, 3) :: Rs => some ⟨.mBL, pushL0 s.L, (.R01, 0) :: (.R1, 0) :: Rs⟩
      | (.R1, 4) :: Rs => some ⟨.mBL, pushL0 s.L, (.R01, 0) :: (.R1, 1) :: Rs⟩
      | (.R1, 5) :: Rs => some ⟨.mBL, pushL0 s.L, (.R01, 0) :: (.R1, 2) :: Rs⟩
      | (.R1, d + 6) :: Rs =>
          match s.L with
          | [] => some ⟨.mBL, [(.L0, 0), (.L01, 2)], (.R01, 0) :: (.R1, d) :: Rs⟩
          | _ :: _ => some ⟨.mBL, pushL0 s.L, (.R01, 0) :: (.R1, d + 3) :: Rs⟩
  | .mBL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L01, 0)], pushR01 0 s.R⟩
      | (.L1, 0) :: Ls => some ⟨.mAR, pushL0 Ls, s.R⟩
      | (.L1, d + 1) :: Ls => some ⟨.mAR, pushL0 ((.L1, d) :: Ls), s.R⟩
      | (.L01, d) :: Ls => some ⟨.mBL, Ls, pushR1 (2 * d + 1) s.R⟩
      | (.L0, 0) :: (_, 0) :: [] => some ⟨.mBL, [], pushR01 1 s.R⟩
      | (.L0, 0) :: (_, 0) :: (.L1, _) :: _ => none
      | (.L0, 0) :: (_, 0) :: (.L0, 0) :: Ls₃ => some ⟨.mBL, Ls₃, pushR01 1 s.R⟩
      | (.L0, 0) :: (_, 0) :: (.L0, 1) :: Ls₃ => some ⟨.mBL, (.L0, 0) :: Ls₃, pushR01 1 s.R⟩
      | (.L0, 0) :: (_, 0) :: (.L0, z₃ + 2) :: (_, d₃) :: Ls₄ =>
          some (bounceL0 (pushR01 1 s.R) z₃ d₃ Ls₄)
      | (.L0, 0) :: (_, 0) :: _ => none
      | (.L0, 0) :: (_, 1) :: Ls₂ => some ⟨.mAR, pushL0 Ls₂, pushR01 1 s.R⟩
      | (.L0, 0) :: (_, d₂ + 2) :: Ls₂ =>
          some ⟨.mAR, (.L0, 0) :: (.L01, d₂) :: Ls₂, pushR01 1 s.R⟩
      | (.L0, z + 1) :: (_, d₂) :: Ls₂ =>
          some (bounceL0 s.R z d₂ Ls₂)
      | (.L0, _) :: [] => none

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.L01, 0)], [(.R01, 0), (.R1, 1)]⟩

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
  | .mBL => false
  | .mAR => true

def modePfxL : ListCounterMode → List (Fin 2) := fun _ => []
def modePfxR : ListCounterMode → List (Fin 2) := fun _ => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mBL => (encCounterHalf specL s.L) <{{1}} (encCounterHalf specR s.R)
  | .mAR => (encCounterHalf specL s.L) {{0}}> (encCounterHalf specR s.R)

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

private theorem evalRecR_R01 (d : ℕ) :
    evalCounterRecord specR (.R01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem evalRecR_R1 (d : ℕ) :
    evalCounterRecord specR (.R1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem evalRecL_L01 (d : ℕ) :
    evalCounterRecord specL (.L01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRecL_L0 (d : ℕ) :
    evalCounterRecord specL (.L0, d) = ([0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRecL_L1 (d : ℕ) :
    evalCounterRecord specL (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem encR_nil : encCounterHalf specR [] = default := rfl
private theorem encL_nil : encCounterHalf specL [] = default := rfl

private theorem encR_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R01, d) :: Rs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R01]

private theorem encR_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: Rs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R1]

private theorem encL_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, d) :: Ls) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L01]

private theorem encL_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: Ls) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L0]

private theorem encL_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: Ls) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L1]

private theorem pow_len {α : Type*} (w : List α) (n : ℕ) :
    (w ^ n).length = w.length * n := by
  induction n with
  | zero => rw [list_pow_zero]; simp
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.mul_succ]; omega

private theorem recLenR_R01 (d : ℕ) : recordBitLen specR (.R01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecR_R01, pow_len]

private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R1, pow_len]

private theorem recLenL_L01 (d : ℕ) : recordBitLen specL (.L01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecL_L01, pow_len]

private theorem recLenL_L0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 1 := by
  simp [recordBitLen, evalRecL_L0, pow_len]

private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp [recordBitLen, evalRecL_L1, pow_len]

private theorem strideR_eq (t : TokR) : specR.stride t = 1 := rfl
private theorem strideL_eq (t : TokL) : specL.stride t = 1 := rfl
private theorem bodyLen_R01 : (specR.body .R01).length = 2 := rfl
private theorem bodyLen_R1  : (specR.body .R1).length  = 1 := rfl
private theorem bodyLen_L01 : (specL.body .L01).length = 2 := rfl
private theorem bodyLen_L0  : (specL.body .L0).length  = 1 := rfl
private theorem bodyLen_L1  : (specL.body .L1).length  = 1 := rfl

private theorem stkLen_append {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok)
    (a b : List (Tok × ℕ)) :
    stackRecordBitLen spec (a ++ b) = stackRecordBitLen spec a + stackRecordBitLen spec b := by
  induction a with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp only [List.cons_append, stackRecordBitLen, ih]; omega

-- ============================================================================
-- Section 3: Validity Preservation & Push Helper Soundness
-- ============================================================================

private theorem validR_tail {f : TokR × ℕ} {Rs : List (TokR × ℕ)} (h : validR (f :: Rs) = true) :
    validR Rs = true := by
  rcases f with ⟨t, d⟩
  cases Rs with
  | nil => rfl
  | cons g rest =>
      rcases g with ⟨t2, d2⟩
      cases t <;> cases t2 <;> simp [validR] at h ⊢ <;> exact h

private theorem validL_tail {f : TokL × ℕ} {Ls : List (TokL × ℕ)} (h : validL (f :: Ls) = true) :
    validL Ls = true := by
  rcases f with ⟨t, d⟩
  cases Ls with
  | nil => rfl
  | cons g rest =>
      rcases g with ⟨t2, d2⟩
      cases t <;> cases t2 <;> simp [validL] at h ⊢ <;> exact h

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
      | R1 => simpa [pushR01, validR] using h

private theorem pushR1_zero_pushR01_one (R₀ : List (TokR × ℕ)) :
    pushR1 0 (pushR01 1 R₀) = [(.R1, 0)] ++ pushR01 1 R₀ := by
  cases R₀ with
  | nil => rfl
  | cons f rs => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem pushR01_zero_pushR01_one (R₀ : List (TokR × ℕ)) :
    pushR01 0 (pushR01 1 R₀) = pushR01 2 R₀ := by
  cases R₀ with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 => simp [pushR01]
      | R1 => rfl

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
      | R1 => simp [pushR01, encR_R01]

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
      | L0 => simpa [pushL01, validL] using h
      | L1 => simpa [pushL01, validL] using h

private theorem headNotL1_pushL01 (k : ℕ) (L : List (TokL × ℕ)) :
    headNotL1 (pushL01 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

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
      | L0 => simp [pushL01, encL_L01]
      | L1 => simp [pushL01, encL_L01]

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
      | L0 => simpa [pushL1, validL] using h

private theorem validL_cons_L01_pushL1 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL ((.L01, 0) :: pushL1 k L) = true := by
  have hp := validL_pushL1 k h
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simpa [pushL1, validL] using hp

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
      | L0 => simp [pushL1, encL_L1]

private theorem validL_pushL0 {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL0 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          cases rest with
          | nil => simp [validL] at h
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 <;> simp [validL] at h
              simpa [pushL0, validL] using h
      | L01 => simpa [pushL0, validL] using h
      | L1 =>
          cases d with
          | zero => exact validL_pushL01 0 (validL_tail h)
          | succ d' =>
              have hsub : validL ((.L1, d') :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons g rest2 =>
                    rcases g with ⟨t2, d2⟩
                    cases t2 <;> simp [validL] at h ⊢ <;> exact h
              simpa [pushL0, validL] using hsub

private theorem headNotL1_pushL0 (L : List (TokL × ℕ)) :
    headNotL1 (pushL0 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => rfl
      | L01 => rfl
      | L1 =>
          cases d with
          | zero => exact headNotL1_pushL01 0 rest
          | succ _ => rfl

private theorem encL_pushL0 (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL0 L) = (0 : Fin 2) >> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL0, encL_nil, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [pushL0, encL_L0]
          rw [show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add, append_assoc_lb]
          simp [list_pow_one, ListBlank.append]
      | L01 =>
          simp [pushL0, encL_L0, encL_L01, list_pow_one, ListBlank.append]
      | L1 =>
          cases d with
          | zero =>
              simp [pushL0, encL_pushL01, encL_L1, list_pow_one, ListBlank.append]
          | succ d' =>
              simp only [pushL0, encL_L01, encL_L1]
              rw [Nat.zero_add, list_pow_one, list_pow_succ_left ([1] : List (Fin 2)) (d' + 1)]
              simp [ListBlank.append]

-- ============================================================================
-- Section 4: Merged, Anchored, Injectivity & Right-Side `IsTrulyNowhereDenseFamily`
-- ============================================================================

private theorem mergedR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true →
    MergedCounterSide specR R
  | [], _ => trivial
  | [_], _ => by simp [MergedCounterSide, specR]
  | (.R01, _) :: (.R01, _) :: _, h => by simp [validR] at h
  | (.R1, _) :: (.R1, _) :: _, h => by simp [validR] at h
  | (.R01, d₁) :: (.R1, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]
  | (.R1, d₁) :: (.R01, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by decide, ?_, mergedR_of_validR (validR_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specR]

private theorem anchoredR_all : ∀ (R : List (TokR × ℕ)), AnchoredCounterSide specR R
  | [] => trivial
  | [(.R01, d)] => by
      simp only [AnchoredCounterSide, evalRecR_R01]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | [(.R1, d)] => by
      simp only [AnchoredCounterSide, evalRecR_R1]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | _ :: r₂ :: rest => anchoredR_all (r₂ :: rest)

private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true →
    MergedCounterSide specL L
  | [], _ => trivial
  | [(.L01, _)], _ => by simp [MergedCounterSide, specL]
  | [(.L1, _)], _ => by simp [MergedCounterSide, specL]
  | [(.L0, _)], h => by simp [validL] at h
  | (.L01, _) :: (.L01, _) :: _, h => by simp [validL] at h
  | (.L1, _) :: (.L1, _) :: _, h => by simp [validL] at h
  | (.L0, _) :: (.L0, _) :: _, h => by simp [validL] at h
  | (.L0, _) :: (.L1, _) :: _, h => by simp [validL] at h
  | (.L01, _) :: (.L0, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]
  | (.L01, _) :: (.L1, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]
  | (.L1, _) :: (.L01, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]
  | (.L1, _) :: (.L0, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]
  | (.L0, _) :: (.L01, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by decide, ?_, mergedL_of_validL (validL_tail h)⟩
      cases rest with
      | nil => trivial
      | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [specL]

private theorem anchoredL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true →
    AnchoredCounterSide specL L
  | [], _ => trivial
  | [(.L01, d)], _ => by
      simp only [AnchoredCounterSide, evalRecL_L01]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | [(.L1, d)], _ => by
      simp only [AnchoredCounterSide, evalRecL_L1]
      exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | [(.L0, _)], h => by simp [validL] at h
  | r₁ :: r₂ :: rest, h =>
      anchoredL_of_validL (L := r₂ :: rest) (validL_tail (f := r₁) (Ls := r₂ :: rest) h)

private theorem encR_ne_default : ∀ {R : List (TokR × ℕ)}, R ≠ [] →
    encCounterHalf specR R ≠ default
  | [], hne => absurd rfl hne
  | (.R01, d) :: Rs, _ => by
      intro h
      rw [encR_R01, list_pow_succ_left, append_assoc_lb] at h
      have h1 := congrArg (fun x => x.tail.head) h
      simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, default_head_lb, default_tail_lb] at h1
  | (.R1, d) :: Rs, _ => by
      intro h
      rw [encR_R1, list_pow_succ_left, append_assoc_lb] at h
      have h0 := congrArg ListBlank.head h
      simp [ListBlank.append, ListBlank.head_cons, default_head_lb] at h0

private theorem encR_head_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    (encCounterHalf specR ((.R01, d) :: Rs)).head = 0 := by
  rw [encR_R01, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem encR_head_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    (encCounterHalf specR ((.R1, d) :: Rs)).head = 1 := by
  rw [encR_R1, list_pow_succ_left, append_assoc_lb]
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

private theorem encR_not_01_of_not_R01 {R : List (TokR × ℕ)} (h : ∀ d r, R ≠ (.R01, d) :: r) :
    ¬((encCounterHalf specR R).head = 0 ∧ (encCounterHalf specR R).tail.head = 1) := by
  cases R with
  | nil => simp [encR_nil, default_head_lb, default_tail_lb]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 => exact absurd rfl (h d rs)
      | R1 => simp [encR_head_R1]

private theorem encR_head0_of_not_R1 {R : List (TokR × ℕ)} (h : ∀ d r, R ≠ (.R1, d) :: r) :
    (encCounterHalf specR R).head = 0 := by
  cases R with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (h d rs)
      | R01 => exact encR_head_R01 d rs

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, heq => absurd heq.symm (encR_ne_default (by simp))
  | _ :: _, [], _, _, heq => absurd heq (encR_ne_default (by simp))
  | (.R01, d₁) :: Rs₁, (.R1, d₂) :: Rs₂, _, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [encR_head_R01, encR_head_R1] at hh; cases hh
  | (.R1, d₁) :: Rs₁, (.R01, d₂) :: Rs₂, _, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [encR_head_R1, encR_head_R01] at hh; cases hh
  | (.R01, d₁) :: Rs₁, (.R01, d₂) :: Rs₂, h1, h2, heq => by
      rw [encR_R01, encR_R01] at heq
      have hn1 : ∀ d r, Rs₁ ≠ (.R01, d) :: r := fun d r hE => by subst hE; simp [validR] at h1
      have hn2 : ∀ d r, Rs₂ ≠ (.R01, d) :: r := fun d r hE => by subst hE; simp [validR] at h2
      obtain ⟨rfl, hrest⟩ := pow01_inj (encR_not_01_of_not_R01 hn1) (encR_not_01_of_not_R01 hn2) heq
      rw [encR_inj (validR_tail h1) (validR_tail h2) hrest]
  | (.R1, d₁) :: Rs₁, (.R1, d₂) :: Rs₂, h1, h2, heq => by
      rw [encR_R1, encR_R1] at heq
      have hn1 : ∀ d r, Rs₁ ≠ (.R1, d) :: r := fun d r hE => by subst hE; simp [validR] at h1
      have hn2 : ∀ d r, Rs₂ ≠ (.R1, d) :: r := fun d r hE => by subst hE; simp [validR] at h2
      obtain ⟨rfl, hrest⟩ := pow1_inj (encR_head0_of_not_R1 hn1) (encR_head0_of_not_R1 hn2) heq
      rw [encR_inj (validR_tail h1) (validR_tail h2) hrest]

private theorem encL_has_one : ∀ {L : List (TokL × ℕ)}, validL L = true → L ≠ [] →
    ∃ i : ℕ, (encCounterHalf specL L).nth i = 1
  | [], _, hne => absurd rfl hne
  | (.L01, d) :: Ls, _, _ =>
      ⟨1, by
        rw [encL_L01, list_pow_succ_left, append_assoc_lb]
        simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]⟩
  | (.L1, d) :: Ls, _, _ =>
      ⟨0, by
        rw [encL_L1, list_pow_succ_left, append_assoc_lb]
        simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]⟩
  | [(.L0, _)], h, _ => by simp [validL] at h
  | (.L0, d) :: r₂ :: rest, h, _ => by
      obtain ⟨i, hi⟩ := encL_has_one (validL_tail h) (by simp)
      refine ⟨(d + 1) + i, ?_⟩
      rw [encL_L0]
      have hnth : ∀ (k : ℕ) (t : ListBlank (Fin 2)),
          ((([0] : List (Fin 2)) ^ k) +> t).nth (k + i) = t.nth i := by
        intro k t
        induction k with
        | zero => rw [list_pow_zero]; simp
        | succ k ihk =>
            rw [list_pow_succ_left, append_assoc_lb, Nat.succ_add]
            simpa [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons] using ihk
      exact (hnth (d + 1) (encCounterHalf specL (r₂ :: rest))).trans hi

private theorem encL_ne_default {L : List (TokL × ℕ)} (h : validL L = true) (hne : L ≠ []) :
    encCounterHalf specL L ≠ default := by
  intro heq
  obtain ⟨i, hi⟩ := encL_has_one h hne
  rw [heq] at hi
  change (0 : Fin 2) = 1 at hi
  cases hi

private theorem encL_head_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L01, d) :: Ls)).head = 0 ∧
    (encCounterHalf specL ((.L01, d) :: Ls)).tail.head = 1 := by
  rw [encL_L01, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encL_head_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L1, d) :: Ls)).head = 1 := by
  rw [encL_L1, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem encL_head_L0 {d : ℕ} {Ls : List (TokL × ℕ)} (h : validL ((.L0, d) :: Ls) = true) :
    (encCounterHalf specL ((.L0, d) :: Ls)).head = 0 ∧
    (encCounterHalf specL ((.L0, d) :: Ls)).tail.head = 0 := by
  cases Ls with
  | nil => simp [validL] at h
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg <;> simp [validL] at h
      cases d with
      | zero =>
          simp only [encL_L0, Nat.zero_add, list_pow_one, ListBlank.append, ListBlank.head_cons,
            ListBlank.tail_cons, (encL_head_L01 dg gs).1, and_self]
      | succ d' =>
          rw [encL_L0, list_pow_succ_left ([0] : List (Fin 2)) (d' + 1), append_assoc_lb,
              list_pow_succ_left ([0] : List (Fin 2)) d', append_assoc_lb]
          simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encL_not_01_of_not_L01 {L : List (TokL × ℕ)}
    (hv : validL L = true) (h : ∀ d r, L ≠ (.L01, d) :: r) :
    ¬((encCounterHalf specL L).head = 0 ∧ (encCounterHalf specL L).tail.head = 1) := by
  cases L with
  | nil => simp [encL_nil, default_head_lb, default_tail_lb]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 => exact absurd rfl (h d rs)
      | L1 => simp [encL_head_L1]
      | L0 => simp [(encL_head_L0 hv).2]

private theorem encL_head0_of_not_L1 {L : List (TokL × ℕ)}
    (hv : validL L = true) (h : ∀ d r, L ≠ (.L1, d) :: r) :
    (encCounterHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (h d rs)
      | L01 => exact (encL_head_L01 d rs).1
      | L0 => exact (encL_head_L0 hv).1

private theorem pow0_L01_inj {z₁ z₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)}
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

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h2, heq => absurd heq.symm (encL_ne_default h2 (by simp))
  | _ :: _, [], h1, _, heq => absurd heq (encL_ne_default h1 (by simp))
  | (t₁, d₁) :: Ls₁, (t₂, d₂) :: Ls₂, h1, h2, heq => by
      have hh := congrArg ListBlank.head heq
      have hth := congrArg (fun x => x.tail.head) heq
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L01 => rw [encL_head_L1, (encL_head_L01 d₂ Ls₂).1] at hh; cases hh
          | L0 => rw [encL_head_L1, (encL_head_L0 h2).1] at hh; cases hh
          | L1 =>
              rw [encL_L1, encL_L1] at heq
              have hn1 : ∀ d r, Ls₁ ≠ (.L1, d) :: r := fun d r hE => by subst hE; simp [validL] at h1
              have hn2 : ∀ d r, Ls₂ ≠ (.L1, d) :: r := fun d r hE => by subst hE; simp [validL] at h2
              obtain ⟨rfl, hrest⟩ := pow1_inj
                (encL_head0_of_not_L1 (validL_tail h1) hn1)
                (encL_head0_of_not_L1 (validL_tail h2) hn2) heq
              rw [encL_inj (validL_tail h1) (validL_tail h2) hrest]
      | L01 =>
          cases t₂ with
          | L1 => rw [(encL_head_L01 d₁ Ls₁).1, encL_head_L1] at hh; cases hh
          | L0 => rw [(encL_head_L01 d₁ Ls₁).2, (encL_head_L0 h2).2] at hth; cases hth
          | L01 =>
              rw [encL_L01, encL_L01] at heq
              have hn1 : ∀ d r, Ls₁ ≠ (.L01, d) :: r := fun d r hE => by subst hE; simp [validL] at h1
              have hn2 : ∀ d r, Ls₂ ≠ (.L01, d) :: r := fun d r hE => by subst hE; simp [validL] at h2
              obtain ⟨rfl, hrest⟩ := pow01_inj
                (encL_not_01_of_not_L01 (validL_tail h1) hn1)
                (encL_not_01_of_not_L01 (validL_tail h2) hn2) heq
              rw [encL_inj (validL_tail h1) (validL_tail h2) hrest]
      | L0 =>
          cases t₂ with
          | L1 => rw [(encL_head_L0 h1).1, encL_head_L1] at hh; cases hh
          | L01 => rw [(encL_head_L0 h1).2, (encL_head_L01 d₂ Ls₂).2] at hth; cases hth
          | L0 =>
              have hr1 : ∃ d' gs, Ls₁ = (.L01, d') :: gs := by
                cases Ls₁ with
                | nil => simp [validL] at h1
                | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at h1; exact ⟨dg, gs, rfl⟩
              have hr2 : ∃ d' gs, Ls₂ = (.L01, d') :: gs := by
                cases Ls₂ with
                | nil => simp [validL] at h2
                | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at h2; exact ⟨dg, gs, rfl⟩
              rcases hr1 with ⟨da, gsa, hEq1⟩
              rcases hr2 with ⟨db, gsb, hEq2⟩
              rw [encL_L0, encL_L0] at heq
              obtain ⟨rfl, hrest⟩ := pow0_L01_inj
                (by rw [hEq1]; exact encL_head_L01 da gsa)
                (by rw [hEq2]; exact encL_head_L01 db gsb) heq
              rw [encL_inj (validL_tail h1) (validL_tail h2) hrest]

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
  · rcases heq with ⟨hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj hv₁.1.1 hv₂.1.1 hL, encR_inj hv₁.1.2 hv₂.1.2 hR]
  · rcases heq with ⟨hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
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

private theorem no001_encR : ∀ (R : List (TokR × ℕ)), No001 (encCounterHalf specR R)
  | [] => no001_default
  | (.R01, d) :: Rs => by rw [encR_R01]; exact no001_pow01 d (no001_encR Rs)
  | (.R1, d) :: Rs => by rw [encR_R1]; exact no001_pow1 d (no001_encR Rs)

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specR s.R) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encR s.R pos ⟨h0, h1, h2⟩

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

private theorem finish_B1 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (((1 : Fin 2) >> l) <{{1}} r)) :
    multiStep target_tm c (kp + 1) = some (((0 : Fin 2) >> l) {{0}}> r) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.right := by
  refine ⟨?_, ⟨((1 : Fin 2) >> l) <{{1}} r, hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem finish_F0 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (((0 : Fin 2) >> l) <{{5}} r)) :
    multiStep target_tm c (kp + 1) = some (l <{{1}} ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.left := by
  refine ⟨?_, ⟨((0 : Fin 2) >> l) <{{5}} r, hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem finish_E0 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (l {{4}}> ((0 : Fin 2) >> r))) :
    multiStep target_tm c (kp + 1) = some (l <{{1}} ((0 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.left := by
  refine ⟨?_, ⟨l {{4}}> ((0 : Fin 2) >> r), hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem finish_C1 {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {kp : ℕ}
    (hprev : multiStep target_tm c kp = some (((1 : Fin 2) >> l) <{{2}} r)) :
    multiStep target_tm c (kp + 1) = some (l <{{1}} ((1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm c (kp + 1) Dir.left := by
  refine ⟨?_, ⟨((1 : Fin 2) >> l) <{{2}} r, hprev, by simp [glcStepMoveDir, target_tm, ListBlank.head_cons]⟩⟩
  rw [ms_succ, hprev, Option.bind_some]
  simp [step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_mAR_R01 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{0}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) (2 * (d + 1)) =
      some (((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l) {{0}}> r) := by
  induction d generalizing l with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
        step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
        default_head_lb, default_tail_lb, zero_cons_default_lb]
  | succ d ih =>
      rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          (l {{0}}> (([0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) 2 =
          some ((([0, 1] : List (Fin 2)) +> l) {{0}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) := by
        simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
          step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
          ListBlank.append, default_head_lb, default_tail_lb, zero_cons_default_lb]
      have h2 := ih (([0, 1] : List (Fin 2)) +> l)
      have hpow : (([0, 1] : List (Fin 2)) ^ (d + 1)) +> (([0, 1] : List (Fin 2)) +> l) =
          (([0, 1] : List (Fin 2)) ^ (d + 2)) +> l := by
        rw [← append_assoc_lb, show ([0, 1] : List (Fin 2)) ^ (d + 2) =
          (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ [0, 1] by
            have := list_pow_add ([0, 1] : List (Fin 2)) (d + 1) 1
            simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 2 * (d + 1 + 1) = 2 + 2 * (d + 1) by omega]
      exact ms_add h1 h2

theorem step_mBL_L01 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ((((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{1}} r) (2 * (d + 1)) =
      some (l <{{1}} (((([1] : List (Fin 2)) ^ (2 * d + 2)) +> r))) := by
  induction d generalizing r with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, Nat.mul_zero, ListBlank.append,
        list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append]
      simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
        step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
        ListBlank.append, default_head_lb, default_tail_lb, zero_cons_default_lb]
  | succ d ih =>
      rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          ((([0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{1}} r) 2 =
          some ((((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{1}} ((([1] : List (Fin 2)) ^ 2) +> r)) := by
        simp only [list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append, ListBlank.append,
          ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
          step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
          default_head_lb, default_tail_lb, zero_cons_default_lb]
      have h2 := ih ((([1] : List (Fin 2)) ^ 2) +> r)
      have hpow : (([1] : List (Fin 2)) ^ (2 * d + 2)) +> ((([1] : List (Fin 2)) ^ 2) +> r) =
          (([1] : List (Fin 2)) ^ (2 * (d + 1) + 2)) +> r := by
        rw [← append_assoc_lb, ← list_pow_add, show (2 * d + 2) + 2 = 2 * (d + 1) + 2 by omega]
      rw [hpow] at h2
      rw [show 2 * (d + 1 + 1) = 2 + 2 * (d + 1) by omega]
      exact ms_add h1 h2

private theorem step_mAR_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> default) 3 =
      some (l <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) ∧
      GLCFinalStepDir target_tm (l {{0}}> default) 3 Dir.left := by
  apply finish_C1 (kp := 2)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mAR_1_0 (l r : ListBlank (Fin 2)) (h0 : r.head = 0) :
    multiStep target_tm (l {{0}}> ((1 : Fin 2) >> r)) 2 =
      some (((0 : Fin 2) >> l) <{{1}} r) ∧
      GLCFinalStepDir target_tm (l {{0}}> ((1 : Fin 2) >> r)) 2 Dir.left := by
  have hr : (0 : Fin 2) >> r.tail = r := by
    rw [← h0]; exact listblank_cons_head_tail r
  have hprev : multiStep target_tm (l {{0}}> ((1 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{4}}> ((0 : Fin 2) >> r.tail)) := by
    rw [hr]
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have ⟨hms, hdir⟩ := finish_E0 hprev
  rw [hr] at hms
  exact ⟨hms, hdir⟩

private theorem step_mAR_11_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> default)) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> default) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mAR_11_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> ((1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAR_11_0101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 11 =
      some (l <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm
        (l {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 11 Dir.left := by
  apply finish_F0 (kp := 10)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAR_111 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 4 =
      some (((0 : Fin 2) >> l) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (l {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 4 Dir.left := by
  apply finish_F0 (kp := 3)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAR_1pow7_nil (r : ListBlank (Fin 2)) :
    multiStep target_tm
      ((default : ListBlank (Fin 2)) {{0}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 17 =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default) <{{1}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm
        ((default : ListBlank (Fin 2)) {{0}}>
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 17 Dir.left := by
  apply finish_F0 (kp := 16)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mBL_nil (r : ListBlank (Fin 2)) :
    multiStep target_tm ((default : ListBlank (Fin 2)) <{{1}} r) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> default) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{1}} r) 5 Dir.right := by
  apply finish_B1 (kp := 4)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mBL_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{1}} r) 1 =
      some (((0 : Fin 2) >> l) {{0}}> r) ∧
      GLCFinalStepDir target_tm (((1 : Fin 2) >> l) <{{1}} r) 1 Dir.right :=
  finish_B1 (kp := 0) rfl

private theorem step_mBL_0010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{1}} r) 4 =
      some (l <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mBL_00101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r) 5 =
      some (((0 : Fin 2) >> l) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r) 5 Dir.right := by
  apply finish_B1 (kp := 4)
  exact step_mBL_0010 ((1 : Fin 2) >> l) r

private theorem step_mBL_0011_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r) 3 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  refine ⟨((1 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r), ?_, ?_⟩
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · simp [step, target_tm, ListBlank.head_cons]

private theorem step_mBL_0001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r) 8 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> ((1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r) 8 Dir.right := by
  apply finish_B1 (kp := 7)
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mBL_0000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{1}} r) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) ∧
      GLCFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{1}} r) 5 Dir.right := by
  apply finish_B1 (kp := 4)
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
      | R1 =>
          refine ⟨?_, by simp [pushR01, stkLen_append, stackRecordBitLen, recLenR_R01]; try omega⟩
          have h := hu_caseA specR u (v ++ [(.R01, k)]) ((.R1, d) :: rs)
          simpa [pushR01, List.append_assoc, stkLen_append, stackRecordBitLen, recLenR_R01] using h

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
      | L0 =>
          refine ⟨?_, by simp [pushL01, stkLen_append, stackRecordBitLen, recLenL_L01]; try omega⟩
          have h := hu_caseA specL u (v ++ [(.L01, k)]) ((.L0, d) :: rs)
          simpa [pushL01, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L01] using h
      | L1 =>
          refine ⟨?_, by simp [pushL01, stkLen_append, stackRecordBitLen, recLenL_L01]; try omega⟩
          have h := hu_caseA specL u (v ++ [(.L01, k)]) ((.L1, d) :: rs)
          simpa [pushL01, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L01] using h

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
      | L0 =>
          refine ⟨?_, by simp [pushL1, stkLen_append, stackRecordBitLen, recLenL_L1]; try omega⟩
          have h := hu_caseA specL u (v ++ [(.L1, k)]) ((.L0, d) :: rs)
          simpa [pushL1, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L1] using h

private theorem hu_prepend_pushL0 (u v rest : List (TokL × ℕ)) :
    ∃ rd wr peel,
      rd ≤ stackRecordBitLen specL u + 1 ∧
      wr ≤ stackRecordBitLen specL v + 2 ∧
      CounterHalfUpdate specL (u ++ rest) (v ++ pushL0 rest) rd wr peel ∧
      (peel = true → stackRecordBitLen specL (v ++ pushL0 rest) =
        stackRecordBitLen specL v + 1 + stackRecordBitLen specL rest) := by
  cases rest with
  | nil =>
      refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v, false, by omega, by omega, ?_, by simp⟩
      simpa [pushL0, List.append_nil] using hu_caseA specL u v []
  | cons f gs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega,
            Or.inr ⟨u, v, .L0, d, d + 1, gs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩, by simp⟩
          · rw [strideL_eq, bodyLen_L0]; omega
          · rw [strideL_eq, bodyLen_L0]; omega
          · simp; try omega
      | L01 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega, ?_, by simp⟩
          have h := hu_caseA specL u (v ++ [(.L0, 0)]) ((.L01, d) :: gs)
          simpa [pushL0, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L0] using h
      | L1 =>
          cases d with
          | zero =>
              obtain ⟨hhu, _⟩ := hu_prepend_pushL01 0 (u ++ [(.L1, 0)]) v gs
              refine ⟨stackRecordBitLen specL u + 1, stackRecordBitLen specL v + 2, false,
                le_rfl, le_rfl, ?_, by simp⟩
              simpa [pushL0, List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L1] using hhu
          | succ d' =>
              refine ⟨stackRecordBitLen specL u + 1, stackRecordBitLen specL v + 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                le_rfl, le_rfl, Or.inr ⟨u, v ++ [(.L01, 0)], .L1, d' + 1, d', gs, rfl, ?_, by rw [strideL_eq], ?_, ?_, rfl⟩, ?_⟩
              · simp [pushL0, List.append_assoc]
              · rw [strideL_eq, bodyLen_L1]; omega
              · rw [strideL_eq, bodyLen_L1]; simp [stkLen_append, stackRecordBitLen, recLenL_L01]
              · intro _
                simp [pushL0, stkLen_append, stackRecordBitLen, recLenL_L01, recLenL_L1]; omega

private theorem hu_prepend_pushL01_pushL0 (u rest : List (TokL × ℕ)) :
    ∃ rd wr peel,
      rd ≤ stackRecordBitLen specL u + 1 ∧
      wr ≤ 4 ∧
      CounterHalfUpdate specL (u ++ rest) (pushL01 0 (pushL0 rest)) rd wr peel ∧
      (peel = true → stackRecordBitLen specL (pushL01 0 (pushL0 rest)) =
        3 + stackRecordBitLen specL rest) := by
  cases rest with
  | nil =>
      refine ⟨stackRecordBitLen specL u, 2, false, by omega, by omega, ?_, by simp⟩
      have h := hu_caseA specL u [(.L01, 0)] []
      simpa [pushL0, pushL01, List.append_nil, stackRecordBitLen, recLenL_L01] using h
  | cons f gs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨stackRecordBitLen specL u, 3, false, by omega, by omega,
            Or.inr ⟨u, [(.L01, 0)], .L0, d, d + 1, gs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩, by simp⟩
          · rw [strideL_eq, bodyLen_L0]; omega
          · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen, recLenL_L01]
          · simp; try omega
      | L01 =>
          refine ⟨stackRecordBitLen specL u, 3, false, by omega, by omega, ?_, by simp⟩
          have h := hu_caseA specL u [(.L01, 0), (.L0, 0)] ((.L01, d) :: gs)
          simpa [pushL0, pushL01, stackRecordBitLen, recLenL_L01, recLenL_L0] using h
      | L1 =>
          cases d with
          | zero =>
              have hmerge : pushL01 0 (pushL01 0 gs) = pushL01 1 gs := by
                cases gs with
                | nil => rfl
                | cons g gs' =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L01 => simp [pushL01]
                    | L0 => rfl
                    | L1 => rfl
              obtain ⟨hhu, _⟩ := hu_prepend_pushL01 1 (u ++ [(.L1, 0)]) [] gs
              refine ⟨stackRecordBitLen specL u + 1, 4, false, le_rfl, le_rfl, ?_, by simp⟩
              rw [pushL0, hmerge]
              simpa [List.append_assoc, stkLen_append, stackRecordBitLen, recLenL_L1] using hhu
          | succ d' =>
              refine ⟨stackRecordBitLen specL u + 1, 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                le_rfl, le_rfl,
                Or.inr ⟨u, [(.L01, 1)], .L1, d' + 1, d', gs, rfl, rfl, by rw [strideL_eq], ?_, ?_, rfl⟩, ?_⟩
              · rw [strideL_eq, bodyLen_L1]; omega
              · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen, recLenL_L01]
              · intro _
                simp [pushL0, pushL01, stackRecordBitLen, recLenL_L01, recLenL_L1]; omega

private theorem hu_pushL0_notL1 {L : List (TokL × ℕ)} (h : headNotL1 L = true) :
    ∃ wr, wr ≤ 1 ∧ CounterHalfUpdate specL L (pushL0 L) 0 wr false ∧
      stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushL0 L) ∧
      (L ≠ [] → stackRecordBitLen specL (pushL0 L) = stackRecordBitLen specL L + 1) := by
  cases L with
  | nil => exact ⟨0, by omega, hu_refl specL [], le_rfl, fun hne => absurd rfl hne⟩
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp [headNotL1] at h
      | L0 =>
          refine ⟨1, le_rfl, Or.inr ⟨[], [], .L0, d, d + 1, rs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩, ?_, ?_⟩
          · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen]
          · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen]
          · simp; try omega
          · simp [pushL0, stackRecordBitLen, recLenL_L0]; try omega
          · intro _; simp [pushL0, stackRecordBitLen, recLenL_L0]; try omega
      | L01 =>
          refine ⟨1, le_rfl, ?_, ?_, ?_⟩
          · have h0 := hu_caseA specL [] [(.L0, 0)] ((.L01, d) :: rs)
            simpa [pushL0, stackRecordBitLen, recLenL_L0] using h0
          · simp [pushL0, stackRecordBitLen, recLenL_L0]
          · intro _; simp [pushL0, stackRecordBitLen, recLenL_L0]; try omega

private theorem hu_pushL01_pushL0_notL1 {L : List (TokL × ℕ)} (h : headNotL1 L = true) :
    ∃ wr, wr ≤ 3 ∧ CounterHalfUpdate specL L (pushL01 0 (pushL0 L)) 0 wr false ∧
      stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushL01 0 (pushL0 L)) := by
  cases L with
  | nil =>
      refine ⟨2, by omega, ?_, ?_⟩
      · have h0 := hu_caseA specL [] [(.L01, 0)] []
        simpa [pushL0, pushL01, stackRecordBitLen, recLenL_L01] using h0
      · simp [pushL0, pushL01, stackRecordBitLen, recLenL_L01]
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp [headNotL1] at h
      | L0 =>
          refine ⟨3, le_rfl, Or.inr ⟨[], [(.L01, 0)], .L0, d, d + 1, rs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩, ?_⟩
          · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen]
          · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen, recLenL_L01]
          · simp; try omega
          · simp [pushL0, pushL01, stackRecordBitLen, recLenL_L01, recLenL_L0]; try omega
      | L01 =>
          refine ⟨3, le_rfl, ?_, ?_⟩
          · have h0 := hu_caseA specL [] [(.L01, 0), (.L0, 0)] ((.L01, d) :: rs)
            simpa [pushL0, pushL01, stackRecordBitLen, recLenL_L01, recLenL_L0] using h0
          · simp [pushL0, pushL01, stackRecordBitLen, recLenL_L01, recLenL_L0]; try omega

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
-- Section 7: `bounceL0_sound`, `guarded_list_counter_step_sound`, & Halt Soundness
-- ============================================================================

private theorem bounceL0_mode (R : List (TokR × ℕ)) (z d₂ : ℕ) (Ls₂ : List (TokL × ℕ)) :
    modeIsRight (bounceL0 R z d₂ Ls₂).mode = true := by
  match z with
  | 0 | 1 | 2 | _ + 3 => rfl

private theorem bounceR1_jblu (R₀ R : List (TokR × ℕ)) (extra_k : ℕ) (uL : List (TokL × ℕ))
    (hin : (extra_k = 0 ∧ R = R₀ ∧ uL = []) ∨
           (extra_k = 4 ∧ R = pushR01 1 R₀ ∧ uL = [(.L0, 0), (.L01, 0)])) :
    ∃ wrR, wrR = extra_k + 1 ∧
      CounterHalfUpdate specR R₀ (pushR1 0 R) 0 wrR false ∧
      stackRecordBitLen specR (pushR1 0 R) = stackRecordBitLen specR R₀ + extra_k + 1 ∧
      stackRecordBitLen specL uL = (if extra_k = 0 then 0 else 3) := by
  rcases hin with ⟨rfl, hR, rfl⟩ | ⟨rfl, hR, rfl⟩
  · rw [hR]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushR1 0 [] [] R₀
    exact ⟨1, rfl, by simpa [stackRecordBitLen] using hhu,
      by simp [stackRecordBitLen] at hlen; omega, rfl⟩
  · rw [hR]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushR01 1 [] [(.R1, 0)] R₀
    rw [← pushR1_zero_pushR01_one R₀] at hhu hlen
    exact ⟨5, rfl, by simpa [stackRecordBitLen, recLenR_R1] using hhu,
      by simp [stackRecordBitLen, recLenR_R1] at hlen; omega,
      by simp [stackRecordBitLen, recLenL_L0, recLenL_L01]⟩

private theorem bounceR01_jblu (R₀ R : List (TokR × ℕ)) (extra_k : ℕ) (uL : List (TokL × ℕ))
    (hin : (extra_k = 0 ∧ R = R₀ ∧ uL = []) ∨
           (extra_k = 4 ∧ R = pushR01 1 R₀ ∧ uL = [(.L0, 0), (.L01, 0)])) :
    ∃ wrR, wrR = extra_k + 2 ∧
      CounterHalfUpdate specR R₀ (pushR01 0 R) 0 wrR false ∧
      stackRecordBitLen specR (pushR01 0 R) = stackRecordBitLen specR R₀ + extra_k + 2 ∧
      stackRecordBitLen specL uL = (if extra_k = 0 then 0 else 3) := by
  rcases hin with ⟨rfl, hR, rfl⟩ | ⟨rfl, hR, rfl⟩
  · rw [hR]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushR01 0 [] [] R₀
    exact ⟨2, rfl, by simpa [stackRecordBitLen] using hhu,
      by simp [stackRecordBitLen] at hlen; omega, rfl⟩
  · rw [hR]
    obtain ⟨hhu, hlen⟩ := hu_prepend_pushR01 2 [] [] R₀
    rw [← pushR01_zero_pushR01_one R₀] at hhu hlen
    exact ⟨6, rfl, by simpa [stackRecordBitLen] using hhu,
      by simp [stackRecordBitLen] at hlen; omega,
      by simp [stackRecordBitLen, recLenL_L0, recLenL_L01]⟩

private theorem bounceL0_sound (R₀ R : List (TokR × ℕ)) (uL : List (TokL × ℕ)) (extra_k z d₂ : ℕ)
    (Ls₂ : List (TokL × ℕ))
    (hvR : validR R = true) (hvL : validL ((.L01, d₂) :: Ls₂) = true)
    (hin : (extra_k = 0 ∧ R = R₀ ∧ uL = []) ∨
           (extra_k = 4 ∧ R = pushR01 1 R₀ ∧ uL = [(.L0, 0), (.L01, 0)])) :
    validState (bounceL0 R z d₂ Ls₂) = true ∧
    ∃ kb : ℕ, 5 ≤ kb ∧ kb ≤ 8 ∧
      multiStep target_tm
        ((encCounterHalf specL ((.L0, z + 1) :: (.L01, d₂) :: Ls₂)) <{{1}} (encCounterHalf specR R)) kb =
        some (evalListCounterCfg (bounceL0 R z d₂ Ls₂)) ∧
      GLCFinalStepDir target_tm
        ((encCounterHalf specL ((.L0, z + 1) :: (.L01, d₂) :: Ls₂)) <{{1}} (encCounterHalf specR R)) kb Dir.right ∧
      ∃ rdL wrL peelL rdR wrR,
        CounterHalfUpdate specL (uL ++ (.L0, z + 1 + (if extra_k = 0 then 0 else 1)) :: (.L01, d₂) :: Ls₂)
          (bounceL0 R z d₂ Ls₂).L rdL wrL peelL ∧
        CounterHalfUpdate specR R₀ (bounceL0 R z d₂ Ls₂).R rdR wrR false ∧
        rdL + rdR ≤ kb + extra_k + 16 ∧
        wrL + wrR ≤ kb + extra_k + 16 ∧
        (peelL = true →
          stackRecordBitLen specL (uL ++ (.L0, z + 1 + (if extra_k = 0 then 0 else 1)) :: (.L01, d₂) :: Ls₂) +
            stackRecordBitLen specR R₀ ≤
            stackRecordBitLen specL (bounceL0 R z d₂ Ls₂).L +
            stackRecordBitLen specR (bounceL0 R z d₂ Ls₂).R) := by
  have hvLs2 : validL Ls₂ = true := validL_tail hvL
  have hek : extra_k = 0 ∨ extra_k = 4 := by rcases hin with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  match z with
  | 0 =>
      obtain ⟨wrR, hwrR, hR_hu, hR_len, huL_len⟩ := bounceR1_jblu R₀ R extra_k uL hin
      let z_in := 0 + 1 + (if extra_k = 0 then 0 else 1)
      cases d₂ with
      | zero =>
          have hval : validState (bounceL0 R 0 0 Ls₂) = true := by
            simp [bounceL0, validState, validR_pushR1 0 hvR,
              validL_pushL01 0 (validL_pushL0 hvLs2), headNotL1_pushL01]
          have ⟨hms, hdir⟩ := step_mBL_0001 (encCounterHalf specL Ls₂) (encCounterHalf specR R)
          have hencL_in : encCounterHalf specL ((.L0, 1) :: (.L01, 0) :: Ls₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls₂ := by
            simp [encL_L0, encL_L01, list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL Ls₂) {{0}}>
              ((1 : Fin 2) >> encCounterHalf specR R)) =
              evalListCounterCfg (bounceL0 R 0 0 Ls₂) := by
            simp [bounceL0, evalListCounterCfg, encR_pushR1, encL_pushL01, encL_pushL0,
              list_pow_one, ListBlank.append]
          obtain ⟨rdL, wrL, peelL, hrdL, hwrL, hL_hu, hL_peel⟩ :=
            hu_prepend_pushL01_pushL0 (uL ++ [(.L0, z_in), (.L01, 0)]) Ls₂
          refine ⟨hval, 8, by omega, by omega,
            by rw [hencL_in, ← henc_out]; exact hms,
            by rw [hencL_in]; exact hdir,
            rdL, wrL, peelL, 0, wrR,
            by simpa [bounceL0, z_in, List.append_assoc] using hL_hu,
            hR_hu, ?_, ?_, ?_⟩
          · simp only [stkLen_append, stackRecordBitLen, recLenL_L0, recLenL_L01, huL_len] at hrdL
            rcases hek with rfl | rfl <;> simp [z_in] at hrdL <;> omega
          · rcases hek with rfl | rfl <;> omega
          · intro hp
            have hp_len := hL_peel hp
            simp only [bounceL0, stkLen_append, stackRecordBitLen, recLenL_L0, recLenL_L01,
              huL_len, hR_len, hp_len]
            rcases hek with rfl | rfl <;> simp <;> omega
      | succ d₂' =>
          have hsub : validL ((.L01, d₂') :: Ls₂) = true := by
            cases Ls₂ with
            | nil => rfl
            | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
          have hval : validState (bounceL0 R 0 (d₂' + 1) Ls₂) = true := by
            simp [bounceL0, validState, validL, validR_pushR1 0 hvR, headNotL1, hsub]
          have ⟨hms, hdir⟩ := step_mBL_0001
            (encCounterHalf specL ((.L01, d₂') :: Ls₂)) (encCounterHalf specR R)
          have hencL_in : encCounterHalf specL ((.L0, 1) :: (.L01, d₂' + 1) :: Ls₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                encCounterHalf specL ((.L01, d₂') :: Ls₂) := by
            rw [encL_L0, encL_L01 (d₂' + 1), list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1),
                append_assoc_lb, ← encL_L01 d₂']
            simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L01, d₂') :: Ls₂)) {{0}}>
              ((1 : Fin 2) >> encCounterHalf specR R)) =
              evalListCounterCfg (bounceL0 R 0 (d₂' + 1) Ls₂) := by
            simp [bounceL0, evalListCounterCfg, encR_pushR1, encL_L01, encL_L0,
              list_pow_one, ListBlank.append]
          let u := uL ++ [(.L0, z_in)]
          let peelL := decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)
          have hL_hu : CounterHalfUpdate specL (uL ++ (.L0, z_in) :: (.L01, d₂' + 1) :: Ls₂)
              ((.L01, 0) :: (.L0, 0) :: (.L01, d₂') :: Ls₂)
              (stackRecordBitLen specL u + 2) 3 peelL := by
            refine Or.inr ⟨u, [(.L01, 0), (.L0, 0)], .L01, d₂' + 1, d₂', Ls₂,
              by simp [u, List.append_assoc], rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
            · rw [strideL_eq, bodyLen_L01]; omega
            · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen, recLenL_L01, recLenL_L0]
          refine ⟨hval, 8, by omega, by omega,
            by rw [hencL_in, ← henc_out]; exact hms,
            by rw [hencL_in]; exact hdir,
            stackRecordBitLen specL u + 2, 3, peelL, 0, wrR, hL_hu, hR_hu, ?_, ?_, ?_⟩
          · simp only [u, stkLen_append, stackRecordBitLen, recLenL_L0, huL_len]
            rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          · rcases hek with rfl | rfl <;> omega
          · intro hp
            have hd2 : 1 ≤ d₂' := by simp [peelL] at hp; omega
            simp only [bounceL0, stkLen_append, stackRecordBitLen, recLenL_L0, recLenL_L01,
              huL_len, hR_len]
            rcases hek with rfl | rfl <;> simp <;> omega
  | 1 =>
      obtain ⟨wrR, hwrR, hR_hu, hR_len, huL_len⟩ := bounceR01_jblu R₀ R extra_k uL hin
      let z_in := 1 + 1 + (if extra_k = 0 then 0 else 1)
      cases d₂ with
      | zero =>
          have hval : validState (bounceL0 R 1 0 Ls₂) = true := by
            simp [bounceL0, validState, validR_pushR01 0 hvR,
              validL_cons_L01_pushL1 0 hvLs2, headNotL1]
          have ⟨hms, hdir⟩ := step_mBL_0000
            ((1 : Fin 2) >> encCounterHalf specL Ls₂) (encCounterHalf specR R)
          have hencL_in : encCounterHalf specL ((.L0, 2) :: (.L01, 0) :: Ls₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                ((1 : Fin 2) >> encCounterHalf specL Ls₂) := by
            simp [encL_L0, encL_L01, list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL Ls₂)) {{0}}>
              ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) =
              evalListCounterCfg (bounceL0 R 1 0 Ls₂) := by
            simp [bounceL0, evalListCounterCfg, encR_pushR01, encL_L01, encL_pushL1,
              list_pow_one, ListBlank.append]
          obtain ⟨hL_hu, _⟩ := hu_prepend_pushL1 0 (uL ++ [(.L0, z_in), (.L01, 0)]) [(.L01, 0)] Ls₂
          refine ⟨hval, 5, by omega, by omega,
            by rw [hencL_in, ← henc_out]; exact hms,
            by rw [hencL_in]; exact hdir,
            stackRecordBitLen specL (uL ++ [(.L0, z_in), (.L01, 0)]), 3, false, 0, wrR,
            by simpa [bounceL0, z_in, List.append_assoc, stackRecordBitLen, recLenL_L01] using hL_hu,
            hR_hu, ?_, ?_, by simp⟩
          · simp only [stkLen_append, stackRecordBitLen, recLenL_L0, recLenL_L01, huL_len]
            rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          · rcases hek with rfl | rfl <;> omega
      | succ d₂' =>
          have hsub : validL ((.L01, d₂') :: Ls₂) = true := by
            cases Ls₂ with
            | nil => rfl
            | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
          have hval : validState (bounceL0 R 1 (d₂' + 1) Ls₂) = true := by
            simp [bounceL0, validState, validL, validR_pushR01 0 hvR, headNotL1, hsub]
          have ⟨hms, hdir⟩ := step_mBL_0000
            ((1 : Fin 2) >> encCounterHalf specL ((.L01, d₂') :: Ls₂)) (encCounterHalf specR R)
          have hencL_in : encCounterHalf specL ((.L0, 2) :: (.L01, d₂' + 1) :: Ls₂) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                ((1 : Fin 2) >> encCounterHalf specL ((.L01, d₂') :: Ls₂)) := by
            rw [encL_L0, encL_L01 (d₂' + 1), list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1),
                append_assoc_lb, ← encL_L01 d₂']
            simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
          have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL ((.L01, d₂') :: Ls₂))) {{0}}>
              ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) =
              evalListCounterCfg (bounceL0 R 1 (d₂' + 1) Ls₂) := by
            simp [bounceL0, evalListCounterCfg, encR_pushR01, encL_L01, encL_L1,
              list_pow_one, ListBlank.append]
          let u := uL ++ [(.L0, z_in)]
          let peelL := decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)
          have hL_hu : CounterHalfUpdate specL (uL ++ (.L0, z_in) :: (.L01, d₂' + 1) :: Ls₂)
              ((.L01, 0) :: (.L1, 0) :: (.L01, d₂') :: Ls₂)
              (stackRecordBitLen specL u + 2) 3 peelL := by
            refine Or.inr ⟨u, [(.L01, 0), (.L1, 0)], .L01, d₂' + 1, d₂', Ls₂,
              by simp [u, List.append_assoc], rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
            · rw [strideL_eq, bodyLen_L01]; omega
            · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen, recLenL_L01, recLenL_L1]
          refine ⟨hval, 5, by omega, by omega,
            by rw [hencL_in, ← henc_out]; exact hms,
            by rw [hencL_in]; exact hdir,
            stackRecordBitLen specL u + 2, 3, peelL, 0, wrR, hL_hu, hR_hu, ?_, ?_, ?_⟩
          · simp only [u, stkLen_append, stackRecordBitLen, recLenL_L0, huL_len]
            rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          · rcases hek with rfl | rfl <;> omega
          · intro hp
            have hd2 : 1 ≤ d₂' := by simp [peelL] at hp; omega
            simp only [bounceL0, stkLen_append, stackRecordBitLen, recLenL_L0, recLenL_L01,
              recLenL_L1, huL_len, hR_len]
            rcases hek with rfl | rfl <;> simp <;> omega
  | 2 =>
      obtain ⟨wrR, hwrR, hR_hu, hR_len, huL_len⟩ := bounceR01_jblu R₀ R extra_k uL hin
      let z_in := 2 + 1 + (if extra_k = 0 then 0 else 1)
      have hvL_plus : validL ((.L01, d₂ + 1) :: Ls₂) = true := by
        cases Ls₂ with
        | nil => rfl
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
      have hval : validState (bounceL0 R 2 d₂ Ls₂) = true := by
        simp [bounceL0, validState, validR_pushR01 0 hvR, hvL_plus, headNotL1]
      have ⟨hms, hdir⟩ := step_mBL_0000
        (encCounterHalf specL ((.L01, d₂) :: Ls₂)) (encCounterHalf specR R)
      have hencL_in : encCounterHalf specL ((.L0, 3) :: (.L01, d₂) :: Ls₂) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
            encCounterHalf specL ((.L01, d₂) :: Ls₂) := by
        simp [encL_L0, list_pow_succ_left, list_pow_zero, ListBlank.append]
      have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L01, d₂) :: Ls₂)) {{0}}>
          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) =
          evalListCounterCfg (bounceL0 R 2 d₂ Ls₂) := by
        simp only [bounceL0, evalListCounterCfg, encR_pushR01, list_pow_one, ListBlank.append]
        rw [encL_L01 (d₂ + 1), list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂ + 1),
            append_assoc_lb, ← encL_L01 d₂]
        rfl
      let u := uL ++ [(.L0, z_in)]
      have hL_hu : CounterHalfUpdate specL (uL ++ (.L0, z_in) :: (.L01, d₂) :: Ls₂) ((.L01, d₂ + 1) :: Ls₂)
          (stackRecordBitLen specL u) 2 false := by
        refine Or.inr ⟨u, [], .L01, d₂, d₂ + 1, Ls₂,
          by simp [u, List.append_assoc], rfl, by rw [strideL_eq], ?_, ?_, ?_⟩
        · rw [strideL_eq, bodyLen_L01]; omega
        · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen]
        · simp; try omega
      refine ⟨hval, 5, by omega, by omega,
        by rw [hencL_in, ← henc_out]; exact hms,
        by rw [hencL_in]; exact hdir,
        stackRecordBitLen specL u, 2, false, 0, wrR, hL_hu, hR_hu, ?_, ?_, by simp⟩
      · simp only [u, stkLen_append, stackRecordBitLen, recLenL_L0, huL_len]
        rcases hek with rfl | rfl <;> simp [z_in] <;> omega
      · rcases hek with rfl | rfl <;> omega
  | z' + 3 =>
      obtain ⟨wrR, hwrR, hR_hu, hR_len, huL_len⟩ := bounceR01_jblu R₀ R extra_k uL hin
      let z_in := z' + 3 + 1 + (if extra_k = 0 then 0 else 1)
      have hval : validState (bounceL0 R (z' + 3) d₂ Ls₂) = true := by
        simp [bounceL0, validState, validL, validR_pushR01 0 hvR, hvL, headNotL1]
      have ⟨hms, hdir⟩ := step_mBL_0000
        (encCounterHalf specL ((.L0, z') :: (.L01, d₂) :: Ls₂)) (encCounterHalf specR R)
      have hencL_in : encCounterHalf specL ((.L0, z' + 4) :: (.L01, d₂) :: Ls₂) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
            encCounterHalf specL ((.L0, z') :: (.L01, d₂) :: Ls₂) := by
        rw [encL_L0 (z' + 4), show z' + 4 + 1 = 4 + (z' + 1) by omega,
            list_pow_add ([0] : List (Fin 2)) 4 (z' + 1), append_assoc_lb, ← encL_L0 z']
        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
      have henc_out : (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0, z') :: (.L01, d₂) :: Ls₂)) {{0}}>
          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) =
          evalListCounterCfg (bounceL0 R (z' + 3) d₂ Ls₂) := by
        simp [bounceL0, evalListCounterCfg, encR_pushR01, encL_L01, list_pow_one, ListBlank.append]
      let peelL := decide (z' < z_in ∧ 2 ≤ z_in)
      have hL_hu : CounterHalfUpdate specL (uL ++ (.L0, z_in) :: (.L01, d₂) :: Ls₂)
          ((.L01, 0) :: (.L0, z') :: (.L01, d₂) :: Ls₂)
          (stackRecordBitLen specL uL + (z_in - z')) 2 peelL := by
        refine Or.inr ⟨uL, [(.L01, 0)], .L0, z_in, z', (.L01, d₂) :: Ls₂,
          rfl, rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
        · rw [strideL_eq, bodyLen_L0]; omega
        · rw [strideL_eq, bodyLen_L0]
          have hge : z' ≤ z_in := by rcases hek with rfl | rfl <;> simp [z_in] <;> omega
          simp [stackRecordBitLen, recLenL_L01]; omega
      refine ⟨hval, 5, by omega, by omega,
        by rw [hencL_in, ← henc_out]; exact hms,
        by rw [hencL_in]; exact hdir,
        stackRecordBitLen specL uL + (z_in - z'), 2, peelL, 0, wrR, hL_hu, hR_hu, ?_, ?_, ?_⟩
      · simp only [huL_len]
        rcases hek with rfl | rfl <;> simp [z_in] <;> omega
      · rcases hek with rfl | rfl <;> omega
      · intro _
        simp only [bounceL0, stkLen_append, stackRecordBitLen, recLenL_L0, recLenL_L01,
          huL_len, hR_len]
        rcases hek with rfl | rfl <;> simp <;> omega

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
  rcases hv with ⟨⟨hvL, hvR⟩, hmL⟩
  cases m with
  | mAR =>
      cases R with
      | nil =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          have ⟨hms, hdir⟩ := step_mAR_nil (encCounterHalf specL L)
          refine ⟨by simp [sys, validState, hvL, validR], 3, ?_, ?_⟩
          · refine scp_flip_RL rfl rfl (by omega)
              (hu_refl specL L)
              (by simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specR [] [(.R1, 1)] [])
              (by omega) (by omega) (by simp) hdir
          · simpa [evalListCounterCfg, encR_nil, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
      | cons f Rs =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              obtain ⟨hL_hu, hL_len⟩ := hu_prepend_pushL01 d [] [] L
              refine ⟨by simp [sys, validState, validR_tail hvR, validL_pushL01 d hvL, headNotL1_pushL01],
                2 * (d + 1), ?_, ?_⟩
              · refine scp_same_R rfl rfl (by omega)
                  (by simpa [stackRecordBitLen] using hL_hu)
                  (by simpa [stackRecordBitLen, recLenR_R01] using hu_caseA specR [(.R01, d)] [] Rs)
                  (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hL_len; omega)
              · simpa [evalListCounterCfg, encR_R01, encL_pushL01] using
                  step_mAR_R01 d (encCounterHalf specL L) (encCounterHalf specR Rs)
          | R1 =>
              have hnR1 : ∀ d' rs, Rs ≠ (.R1, d') :: rs := fun d' rs hE => by
                subst hE; simp [validR] at hvR
              have hvRs : validR Rs = true := validR_tail hvR
              match d with
              | 0 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  obtain ⟨wrL, hwrL, hL_hu, _, _⟩ := hu_pushL0_notL1 hmL
                  have ⟨hms, hdir⟩ := step_mAR_1_0 (encCounterHalf specL L) (encCounterHalf specR Rs)
                    (encR_head0_of_not_R1 hnR1)
                  refine ⟨by simp [sys, validState, hvRs, validL_pushL0 hvL], 2, ?_, ?_⟩
                  · refine scp_flip_RL rfl rfl (by omega)
                      hL_hu
                      (by simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specR [(.R1, 0)] [] Rs)
                      (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encR_R1, list_pow_one, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encR_R1, encL_pushL0, list_pow_one, ListBlank.append] using hms
              | 1 =>
                  cases Rs with
                  | nil =>
                      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                      obtain ⟨wrL, hwrL, hL_hu, hgL⟩ := hu_pushL01_pushL0_notL1 hmL
                      refine ⟨by simp [sys, validState, validR,
                        validL_pushL01 0 (validL_pushL0 hvL), headNotL1_pushL01], 5, ?_, ?_⟩
                      · refine scp_same_R rfl rfl (by omega)
                          hL_hu
                          (by simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specR [(.R1, 1)] [] [])
                          (by omega) (by omega) hgL
                      · simpa [evalListCounterCfg, encR_R1, encR_nil, encL_pushL01, encL_pushL0,
                          list_pow_succ_left, list_pow_zero, ListBlank.append] using
                          step_mAR_11_nil (encCounterHalf specL L)
                  | cons g Rs₂ =>
                      rcases g with ⟨tg, d₂⟩
                      cases tg with
                      | R1 => exact absurd rfl (hnR1 d₂ Rs₂)
                      | R01 =>
                          have hvRs2 : validR Rs₂ = true := validR_tail hvRs
                          cases d₂ with
                          | zero =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              obtain ⟨hR_hu, _⟩ := hu_prepend_pushR1 0 [(.R1, 1), (.R01, 0)] [] Rs₂
                              obtain ⟨wrL, hwrL, hL_hu, hgL⟩ := hu_pushL01_pushL0_notL1 hmL
                              refine ⟨by simp [sys, validState, validR_pushR1 0 hvRs2,
                                validL_pushL01 0 (validL_pushL0 hvL), headNotL1_pushL01], 5, ?_, ?_⟩
                              · refine scp_same_R rfl rfl (by omega)
                                  hL_hu
                                  (by simpa [stackRecordBitLen, recLenR_R1, recLenR_R01] using hR_hu)
                                  (by omega) (by omega) hgL
                              · simpa [evalListCounterCfg, encR_R1, encR_R01, encR_pushR1,
                                  encL_pushL01, encL_pushL0, list_pow_succ_left, list_pow_zero,
                                  ListBlank.append] using
                                  step_mAR_11_01 (encCounterHalf specL L) (encCounterHalf specR Rs₂)
                          | succ d₂' =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hvR_out : validR ((.R01, d₂' + 2) :: Rs₂) = true := by
                                cases Rs₂ with
                                | nil => rfl
                                | cons h3 rs3 => rcases h3 with ⟨t3, d3⟩; cases t3 <;> simp [validR] at hvRs ⊢ <;> exact hvRs
                              have hR_hu : CounterHalfUpdate specR
                                  ((.R1, 1) :: (.R01, d₂' + 1) :: Rs₂) ((.R01, d₂' + 2) :: Rs₂) 2 2 false := by
                                refine Or.inr ⟨[(.R1, 1)], [], .R01, d₂' + 1, d₂' + 2, Rs₂,
                                  rfl, rfl, by rw [strideR_eq], ?_, ?_, ?_⟩
                                · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen, recLenR_R1]
                                · rw [strideR_eq, bodyLen_R01]; simp [stackRecordBitLen]
                                · simp; try omega
                              have ⟨hms, hdir⟩ := step_mAR_11_0101 (encCounterHalf specL L)
                                ((([0, 1] : List (Fin 2)) ^ d₂') +> encCounterHalf specR Rs₂)
                              have henc_in : evalListCounterCfg ⟨.mAR, L, (.R1, 1) :: (.R01, d₂' + 1) :: Rs₂⟩ =
                                  (encCounterHalf specL L {{0}}>
                                    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                      ((([0, 1] : List (Fin 2)) ^ d₂') +> encCounterHalf specR Rs₂))) := by
                                simp only [evalListCounterCfg, encR_R1, encR_R01]
                                rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) d₂', append_assoc_lb]
                                simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                              have henc_out : (encCounterHalf specL L <{{1}}
                                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                      ((([0, 1] : List (Fin 2)) ^ d₂') +> encCounterHalf specR Rs₂))) =
                                  evalListCounterCfg ⟨.mBL, L, (.R01, d₂' + 2) :: Rs₂⟩ := by
                                simp only [evalListCounterCfg, encR_R01]
                                rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 2), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) d₂', append_assoc_lb]
                                simp [ListBlank.append]
                              refine ⟨by simp [sys, validState, hvR_out, hvL], 11, ?_, ?_⟩
                              · refine scp_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
                                  (by omega) (by omega) (by simp) (by rw [henc_in]; exact hdir)
                              · rw [henc_in, ← henc_out]; exact hms
              | 2 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  obtain ⟨hR_hu, _⟩ := hu_prepend_pushR01 0 [(.R1, 2)] [] Rs
                  obtain ⟨wrL, hwrL, hL_hu, _, _⟩ := hu_pushL0_notL1 hmL
                  have ⟨hms, hdir⟩ := step_mAR_111 (encCounterHalf specL L) (encCounterHalf specR Rs)
                  refine ⟨by simp [sys, validState, validR_pushR01 0 hvRs, validL_pushL0 hvL], 4, ?_, ?_⟩
                  · refine scp_flip_RL rfl rfl (by omega) hL_hu
                      (by simpa [stackRecordBitLen, recLenR_R1] using hR_hu)
                      (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encR_R1, encR_pushR01, encL_pushL0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | 3 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvR_out : validR ((.R01, 0) :: (.R1, 0) :: Rs) = true := by
                    cases Rs with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
                  obtain ⟨wrL, hwrL, hL_hu, _, _⟩ := hu_pushL0_notL1 hmL
                  have ⟨hms, hdir⟩ := step_mAR_111 (encCounterHalf specL L) (encCounterHalf specR ((.R1, 0) :: Rs))
                  refine ⟨by simp [sys, validState, hvR_out, validL_pushL0 hvL], 4, ?_, ?_⟩
                  · refine scp_flip_RL rfl rfl (by omega) hL_hu
                      (by simpa [stackRecordBitLen, recLenR_R1, recLenR_R01] using
                        hu_caseA specR [(.R1, 3)] [(.R01, 0), (.R1, 0)] Rs)
                      (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encR_R1, encR_R01, encL_pushL0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | 4 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvR_out : validR ((.R01, 0) :: (.R1, 1) :: Rs) = true := by
                    cases Rs with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
                  obtain ⟨wrL, hwrL, hL_hu, _, _⟩ := hu_pushL0_notL1 hmL
                  have ⟨hms, hdir⟩ := step_mAR_111 (encCounterHalf specL L) (encCounterHalf specR ((.R1, 1) :: Rs))
                  refine ⟨by simp [sys, validState, hvR_out, validL_pushL0 hvL], 4, ?_, ?_⟩
                  · refine scp_flip_RL rfl rfl (by omega) hL_hu
                      (by simpa [stackRecordBitLen, recLenR_R1, recLenR_R01] using
                        hu_caseA specR [(.R1, 4)] [(.R01, 0), (.R1, 1)] Rs)
                      (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encR_R1, encR_R01, encL_pushL0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | 5 =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvR_out : validR ((.R01, 0) :: (.R1, 2) :: Rs) = true := by
                    cases Rs with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
                  obtain ⟨wrL, hwrL, hL_hu, _, _⟩ := hu_pushL0_notL1 hmL
                  have ⟨hms, hdir⟩ := step_mAR_111 (encCounterHalf specL L) (encCounterHalf specR ((.R1, 2) :: Rs))
                  refine ⟨by simp [sys, validState, hvR_out, validL_pushL0 hvL], 4, ?_, ?_⟩
                  · refine scp_flip_RL rfl rfl (by omega) hL_hu
                      (by simpa [stackRecordBitLen, recLenR_R1, recLenR_R01] using
                        hu_caseA specR [(.R1, 5)] [(.R01, 0), (.R1, 2)] Rs)
                      (by omega) (by omega) (by simp)
                      (by simpa [evalListCounterCfg, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hdir)
                  · simpa [evalListCounterCfg, encR_R1, encR_R01, encL_pushL0,
                      list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
              | d' + 6 =>
                  have hvR_sub : ∀ k, validR ((.R01, 0) :: (.R1, k) :: Rs) = true := fun k => by
                    cases Rs with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validR] at hvR ⊢ <;> exact hvR
                  cases L with
                  | nil =>
                      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                      let peelR := decide (d' < d' + 6 ∧ 2 ≤ d' + 6)
                      have hR_hu : CounterHalfUpdate specR ((.R1, d' + 6) :: Rs)
                          ((.R01, 0) :: (.R1, d') :: Rs) 6 2 peelR := by
                        refine Or.inr ⟨[], [(.R01, 0)], .R1, d' + 6, d', Rs,
                          rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen]; try omega
                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen, recLenR_R01]
                      have hL_hu : CounterHalfUpdate specL [] [(.L0, 0), (.L01, 2)] 0 7 false := by
                        simpa [stackRecordBitLen, recLenL_L0, recLenL_L01] using
                          hu_caseA specL [] [(.L0, 0), (.L01, 2)] []
                      have ⟨hms, hdir⟩ := step_mAR_1pow7_nil
                        ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Rs)
                      have henc_in : evalListCounterCfg ⟨.mAR, [], (.R1, d' + 6) :: Rs⟩ =
                          ((default : ListBlank (Fin 2)) {{0}}>
                            ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Rs))) := by
                        simp only [evalListCounterCfg, encR_R1, encL_nil]
                        rw [show d' + 6 + 1 = 7 + d' by omega, list_pow_add ([1] : List (Fin 2)) 7 d', append_assoc_lb]
                        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                      have henc_out : (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default) <{{1}}
                            ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Rs))) =
                          evalListCounterCfg ⟨.mBL, [(.L0, 0), (.L01, 2)], (.R01, 0) :: (.R1, d') :: Rs⟩ := by
                        simp [evalListCounterCfg, encR_R01, encR_R1, encL_L0, encL_L01, encL_nil,
                          list_pow_succ_left, list_pow_zero, ListBlank.append]
                      refine ⟨by simp [sys, validState, hvR_sub d', validL], 17, ?_, ?_⟩
                      · refine scp_flip_RL rfl rfl (by omega) hL_hu hR_hu (by omega) (by omega)
                          (fun _ => by simp [stackRecordBitLen, recLenR_R1, recLenR_R01, recLenL_L0, recLenL_L01]; omega)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in, ← henc_out]; exact hms
                  | cons lf lfs =>
                      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                      obtain ⟨wrL, hwrL, hL_hu, _, hL_ne⟩ := hu_pushL0_notL1 hmL
                      let peelR := decide (d' + 3 < d' + 6 ∧ 2 ≤ d' + 6)
                      have hR_hu : CounterHalfUpdate specR ((.R1, d' + 6) :: Rs)
                          ((.R01, 0) :: (.R1, d' + 3) :: Rs) 3 2 peelR := by
                        refine Or.inr ⟨[], [(.R01, 0)], .R1, d' + 6, d' + 3, Rs,
                          rfl, rfl, by rw [strideR_eq], ?_, ?_, rfl⟩
                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen]; try omega
                        · rw [strideR_eq, bodyLen_R1]; simp [stackRecordBitLen, recLenR_R01]
                      have ⟨hms, hdir⟩ := step_mAR_111
                        (encCounterHalf specL (lf :: lfs)) (encCounterHalf specR ((.R1, d' + 3) :: Rs))
                      have henc_in : evalListCounterCfg ⟨.mAR, lf :: lfs, (.R1, d' + 6) :: Rs⟩ =
                          (encCounterHalf specL (lf :: lfs) {{0}}>
                            ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              encCounterHalf specR ((.R1, d' + 3) :: Rs))) := by
                        simp only [evalListCounterCfg, encR_R1]
                        rw [show d' + 6 + 1 = 3 + (d' + 3 + 1) by omega,
                            list_pow_add ([1] : List (Fin 2)) 3 (d' + 3 + 1), append_assoc_lb]
                        simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
                      have henc_out : (((0 : Fin 2) >> encCounterHalf specL (lf :: lfs)) <{{1}}
                          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR ((.R1, d' + 3) :: Rs))) =
                          evalListCounterCfg ⟨.mBL, pushL0 (lf :: lfs), (.R01, 0) :: (.R1, d' + 3) :: Rs⟩ := by
                        simp [evalListCounterCfg, encR_R01, encL_pushL0, list_pow_one, ListBlank.append]
                      refine ⟨by simp [sys, validState, hvR_sub (d' + 3), validL_pushL0 hvL], 4, ?_, ?_⟩
                      · refine scp_flip_RL rfl rfl (by omega) hL_hu hR_hu (by omega) (by omega)
                          (fun _ => by
                            have hl1 := hL_ne (by simp)
                            dsimp only
                            simp only [stackRecordBitLen, recLenR_R1, recLenR_R01] at hl1 ⊢
                            omega)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in, ← henc_out]; exact hms
  | mBL =>
      cases L with
      | nil =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          obtain ⟨hR_hu, _⟩ := hu_prepend_pushR01 0 [] [] R
          have ⟨hms, hdir⟩ := step_mBL_nil (encCounterHalf specR R)
          refine ⟨by simp [sys, validState, validR_pushR01 0 hvR, validL, headNotL1], 5, ?_, ?_⟩
          · refine scp_flip_LR rfl rfl (by omega)
              (by simpa [stackRecordBitLen, recLenL_L01] using hu_caseA specL [] [(.L01, 0)] [])
              (by simpa [stackRecordBitLen] using hR_hu)
              (by omega) (by omega) (by simp) hdir
          · simpa [evalListCounterCfg, encL_nil, encR_pushR01, encL_L01, list_pow_one, ListBlank.append] using hms
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              have hvLs : validL Ls = true := validL_tail hvL
              have hnL1 : headNotL1 Ls = true := by
                cases Ls with
                | nil => rfl
                | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL <;> rfl
              have ⟨hms, hdir⟩ := step_mBL_1
                ((([1] : List (Fin 2)) ^ d) +> encCounterHalf specL Ls) (encCounterHalf specR R)
              have henc_in : evalListCounterCfg ⟨.mBL, (.L1, d) :: Ls, R⟩ =
                  ((((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encCounterHalf specL Ls))) <{{1}} (encCounterHalf specR R)) := by
                simp [evalListCounterCfg, encL_L1, list_pow_succ_left, ListBlank.append]
              cases d with
              | zero =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hL_hu : ∃ rdL wrL, rdL ≤ 1 ∧ wrL ≤ 1 ∧
                      CounterHalfUpdate specL ((.L1, 0) :: Ls) (pushL0 Ls) rdL wrL false := by
                    cases Ls with
                    | nil =>
                        exact ⟨1, 0, le_rfl, by omega,
                          by simpa [pushL0, stackRecordBitLen, recLenL_L1] using hu_caseA specL [(.L1, 0)] [] []⟩
                    | cons g gs =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | L1 => simp [headNotL1] at hnL1
                        | L0 =>
                            refine ⟨1, 1, le_rfl, le_rfl,
                              Or.inr ⟨[(.L1, 0)], [], .L0, dg, dg + 1, gs, rfl, rfl, by rw [strideL_eq], ?_, ?_, ?_⟩⟩
                            · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen, recLenL_L1]
                            · rw [strideL_eq, bodyLen_L0]; simp [stackRecordBitLen]
                            · simp; try omega
                        | L01 =>
                            exact ⟨1, 1, le_rfl, le_rfl,
                              by simpa [pushL0, stackRecordBitLen, recLenL_L1, recLenL_L0] using
                                hu_caseA specL [(.L1, 0)] [(.L0, 0)] ((.L01, dg) :: gs)⟩
                  obtain ⟨rdL, wrL, hrdL, hwrL, hhuL⟩ := hL_hu
                  refine ⟨by simp [sys, validState, hvR, validL_pushL0 hvLs, headNotL1_pushL0], 1, ?_, ?_⟩
                  · refine scp_flip_LR rfl rfl (by omega) hhuL (hu_refl specR R)
                      (by omega) (by omega) (by simp)
                      (by rw [henc_in]; simpa [list_pow_zero, ListBlank.append] using hdir)
                  · rw [henc_in]
                    simpa [evalListCounterCfg, encL_pushL0, list_pow_zero, ListBlank.append] using hms
              | succ d' =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hvL_sub : validL ((.L1, d') :: Ls) = true := by
                    cases Ls with
                    | nil => rfl
                    | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> simp [validL] at hvL ⊢ <;> exact hvL
                  cases d' with
                  | zero =>
                      obtain ⟨hL_hu, _⟩ := hu_prepend_pushL01 0 [(.L1, 1)] [] Ls
                      refine ⟨by simp [sys, validState, hvR, validL_pushL0 hvL_sub, headNotL1_pushL0], 1, ?_, ?_⟩
                      · refine scp_flip_LR rfl rfl (by omega)
                          (by simpa [pushL0, stackRecordBitLen, recLenL_L1] using hL_hu)
                          (hu_refl specR R)
                          (by omega) (by omega) (by simp)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in]
                        simpa [evalListCounterCfg, encL_pushL0, encL_L1, list_pow_one, ListBlank.append] using hms
                  | succ d'' =>
                      let peelL := decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2)
                      have hL_hu : CounterHalfUpdate specL ((.L1, d'' + 2) :: Ls)
                          (pushL0 ((.L1, d'' + 1) :: Ls)) 2 2 peelL := by
                        refine Or.inr ⟨[], [(.L01, 0)], .L1, d'' + 2, d'', Ls,
                          rfl, rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
                        · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen]; try omega
                        · rw [strideL_eq, bodyLen_L1]; simp [stackRecordBitLen, recLenL_L01]
                      refine ⟨by simp [sys, validState, hvR, validL_pushL0 hvL_sub, headNotL1_pushL0], 1, ?_, ?_⟩
                      · refine scp_flip_LR rfl rfl (by omega) hL_hu (hu_refl specR R)
                          (by omega) (by omega)
                          (fun _ => by dsimp only; simp [pushL0, stackRecordBitLen, recLenL_L1, recLenL_L01]; omega)
                          (by rw [henc_in]; exact hdir)
                      · rw [henc_in]
                        simpa [evalListCounterCfg, encL_pushL0, encL_L1] using hms
          | L01 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR1 (2 * d + 1) [] [] R
              refine ⟨by simp [sys, validState, validR_pushR1 (2 * d + 1) hvR, validL_tail hvL],
                2 * (d + 1), ?_, ?_⟩
              · refine scp_same_L rfl rfl (by omega)
                  (by simpa [stackRecordBitLen, recLenL_L01] using hu_caseA specL [(.L01, d)] [] Ls)
                  (by simpa [stackRecordBitLen] using hR_hu)
                  (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hR_len; omega)
              · simpa [evalListCounterCfg, encL_L01, encR_pushR1] using
                  step_mBL_L01 d (encCounterHalf specL Ls) (encCounterHalf specR R)
          | L0 =>
              cases Ls with
              | nil => simp [validL] at hvL
              | cons g Ls₂ =>
                  rcases g with ⟨tg, d₂⟩
                  cases tg with
                  | L0 => simp [validL] at hvL
                  | L1 => simp [validL] at hvL
                  | L01 =>
                      have hvL01 : validL ((.L01, d₂) :: Ls₂) = true := validL_tail hvL
                      cases d with
                      | succ z =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          obtain ⟨hval, kb, hkb5, _, hms, hdir, rdL, wrL, peelL, rdR, wrR,
                            hL_hu, hR_hu, hrd, hwr, hcons⟩ :=
                            bounceL0_sound R R [] 0 z d₂ Ls₂ hvR hvL01 (Or.inl ⟨rfl, rfl, rfl⟩)
                          refine ⟨hval, kb, ?_, hms⟩
                          exact scp_flip_LR rfl (bounceL0_mode R z d₂ Ls₂) (by omega) hL_hu hR_hu
                            (by omega) (by omega) hcons hdir
                      | zero =>
                          match d₂ with
                          | 0 =>
                              cases Ls₂ with
                              | nil =>
                                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                                  obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR01 1 [] [] R
                                  refine ⟨by simp [sys, validState, validR_pushR01 1 hvR, validL], 4, ?_, ?_⟩
                                  · refine scp_same_L rfl rfl (by omega)
                                      (by simpa [stackRecordBitLen, recLenL_L0, recLenL_L01] using
                                        hu_caseA specL [(.L0, 0), (.L01, 0)] [] [])
                                      (by simpa [stackRecordBitLen] using hR_hu)
                                      (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hR_len; omega)
                                  · have hms := step_mBL_0010 default (encCounterHalf specR R)
                                    simpa [evalListCounterCfg, encR_pushR01, encL_L0, encL_L01, encL_nil,
                                      list_pow_succ_left, list_pow_zero, ListBlank.append,
                                      zero_cons_default_lb] using hms
                              | cons h3 Ls₃ =>
                                  rcases h3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L01 => simp [validL] at hvL01
                                  | L1 => simp [sys, stepMacro] at hs
                                  | L0 =>
                                      have hvL3 : validL ((.L0, d3) :: Ls₃) = true := validL_tail hvL01
                                      match d3 with
                                      | 0 =>
                                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                                          obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR01 1 [] [] R
                                          refine ⟨by simp [sys, validState, validR_pushR01 1 hvR, validL_tail hvL3], 4, ?_, ?_⟩
                                          · refine scp_same_L rfl rfl (by omega)
                                              (by simpa [stackRecordBitLen, recLenL_L0, recLenL_L01] using
                                                hu_caseA specL [(.L0, 0), (.L01, 0), (.L0, 0)] [] Ls₃)
                                              (by simpa [stackRecordBitLen] using hR_hu)
                                              (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hR_len; omega)
                                          · have hms := step_mBL_0010 (encCounterHalf specL Ls₃) (encCounterHalf specR R)
                                            simpa [evalListCounterCfg, encR_pushR01, encL_L0, encL_L01,
                                              list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                      | 1 =>
                                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                                          have hvL3_0 : validL ((.L0, 0) :: Ls₃) = true := by
                                            cases Ls₃ with
                                            | nil => simp [validL] at hvL3
                                            | cons g4 gs4 => rcases g4 with ⟨t4, d4⟩; cases t4 <;> simp [validL] at hvL3 ⊢ <;> exact hvL3
                                          obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR01 1 [] [] R
                                          refine ⟨by simp [sys, validState, validR_pushR01 1 hvR, hvL3_0], 4, ?_, ?_⟩
                                          · refine scp_same_L rfl rfl (by omega)
                                              (by simpa [stackRecordBitLen, recLenL_L0, recLenL_L01] using
                                                hu_caseA specL [(.L0, 0), (.L01, 0), (.L0, 1)] [(.L0, 0)] Ls₃)
                                              (by simpa [stackRecordBitLen] using hR_hu)
                                              (by omega) (by omega) (by dsimp only; simp [stackRecordBitLen] at hR_len; omega)
                                          · have hms := step_mBL_0010
                                              (encCounterHalf specL ((.L0, 0) :: Ls₃)) (encCounterHalf specR R)
                                            simpa [evalListCounterCfg, encR_pushR01, encL_L0, encL_L01,
                                              list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                                      | z₃ + 2 =>
                                          cases Ls₃ with
                                          | nil => simp [validL] at hvL3
                                          | cons g4 Ls₄ =>
                                              rcases g4 with ⟨t4, d4⟩
                                              cases t4 with
                                              | L0 => simp [validL] at hvL3
                                              | L1 => simp [validL] at hvL3
                                              | L01 =>
                                                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                                                  have hvL4 : validL ((.L01, d4) :: Ls₄) = true := validL_tail hvL3
                                                  obtain ⟨hval, kb, hkb5, _, hms_b, hdir_b, rdL, wrL, peelL, rdR, wrR,
                                                    hL_hu, hR_hu, hrd, hwr, hcons⟩ :=
                                                    bounceL0_sound R (pushR01 1 R) [(.L0, 0), (.L01, 0)] 4 z₃ d4 Ls₄
                                                      (validR_pushR01 1 hvR) hvL4 (Or.inr ⟨rfl, rfl, rfl⟩)
                                                  have hms_pre : multiStep target_tm
                                                      (evalListCounterCfg ⟨.mBL, (.L0, 0) :: (.L01, 0) :: (.L0, z₃ + 2) :: (.L01, d4) :: Ls₄, R⟩) 4 =
                                                      some ((encCounterHalf specL ((.L0, z₃ + 1) :: (.L01, d4) :: Ls₄)) <{{1}}
                                                        (encCounterHalf specR (pushR01 1 R))) := by
                                                    have h0 := step_mBL_0010
                                                      (encCounterHalf specL ((.L0, z₃ + 1) :: (.L01, d4) :: Ls₄))
                                                      (encCounterHalf specR R)
                                                    rw [evalListCounterCfg, encL_L0 0, encL_L01 0, encL_L0 (z₃ + 2),
                                                        list_pow_succ_left ([0] : List (Fin 2)) (z₃ + 2),
                                                        append_assoc_lb, ← encL_L0 (z₃ + 1)]
                                                    simpa [encR_pushR01, list_pow_succ_left, list_pow_zero, ListBlank.append] using h0
                                                  refine ⟨hval, 4 + kb, ?_, ms_add hms_pre hms_b⟩
                                                  exact scp_flip_LR rfl (bounceL0_mode (pushR01 1 R) z₃ d4 Ls₄) (by omega)
                                                    (by simpa using hL_hu) hR_hu
                                                    (by omega) (by omega)
                                                    (fun hp => by simpa using hcons hp)
                                                    (glcDir_add (by omega) hms_pre hdir_b)
                          | 1 =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hvLs2 : validL Ls₂ = true := validL_tail hvL01
                              obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR01 1 [] [] R
                              obtain ⟨rdL, wrL, peelL, hrdL, hwrL, hL_hu, hL_peel⟩ :=
                                hu_prepend_pushL0 [(.L0, 0), (.L01, 1)] [] Ls₂
                              have ⟨hms, hdir⟩ := step_mBL_00101 (encCounterHalf specL Ls₂) (encCounterHalf specR R)
                              have henc_in : evalListCounterCfg ⟨.mBL, (.L0, 0) :: (.L01, 1) :: Ls₂, R⟩ =
                                  (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls₂) <{{1}}
                                    (encCounterHalf specR R)) := by
                                simp [evalListCounterCfg, encL_L0, encL_L01, list_pow_succ_left, list_pow_zero, ListBlank.append]
                              refine ⟨by simp [sys, validState, validR_pushR01 1 hvR, validL_pushL0 hvLs2, headNotL1_pushL0],
                                5, ?_, ?_⟩
                              · simp only [stackRecordBitLen, recLenL_L0, recLenL_L01] at hrdL hwrL
                                refine scp_flip_LR rfl rfl (by omega)
                                  (by simpa using hL_hu)
                                  (by simpa [stackRecordBitLen] using hR_hu)
                                  (by omega) (by omega)
                                  (fun hp => by
                                    have hp_len := hL_peel hp
                                    dsimp only
                                    simp only [List.nil_append, stackRecordBitLen, recLenL_L0, recLenL_L01] at hR_len hp_len ⊢
                                    omega)
                                  (by rw [henc_in]; exact hdir)
                              · rw [henc_in]
                                simpa [evalListCounterCfg, encR_pushR01, encL_pushL0,
                                  list_pow_succ_left, list_pow_zero, ListBlank.append] using hms
                          | d₂' + 2 =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hvL_sub : validL ((.L01, d₂') :: Ls₂) = true := by
                                cases Ls₂ with
                                | nil => rfl
                                | cons g3 gs3 => rcases g3 with ⟨t3, d3⟩; cases t3 <;> simp [validL] at hvL01 ⊢ <;> exact hvL01
                              obtain ⟨hR_hu, hR_len⟩ := hu_prepend_pushR01 1 [] [] R
                              let peelL := decide (d₂' < d₂' + 2 ∧ 2 ≤ d₂' + 2)
                              have hL_hu : CounterHalfUpdate specL
                                  ((.L0, 0) :: (.L01, d₂' + 2) :: Ls₂)
                                  ((.L0, 0) :: (.L01, d₂') :: Ls₂) 5 1 peelL := by
                                refine Or.inr ⟨[(.L0, 0)], [(.L0, 0)], .L01, d₂' + 2, d₂', Ls₂,
                                  rfl, rfl, by rw [strideL_eq], ?_, ?_, rfl⟩
                                · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen, recLenL_L0]; try omega
                                · rw [strideL_eq, bodyLen_L01]; simp [stackRecordBitLen, recLenL_L0]
                              have ⟨hms, hdir⟩ := step_mBL_00101
                                (encCounterHalf specL ((.L01, d₂') :: Ls₂)) (encCounterHalf specR R)
                              have henc_in : evalListCounterCfg ⟨.mBL, (.L0, 0) :: (.L01, d₂' + 2) :: Ls₂, R⟩ =
                                  (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                      encCounterHalf specL ((.L01, d₂') :: Ls₂)) <{{1}}
                                    (encCounterHalf specR R)) := by
                                rw [evalListCounterCfg, encL_L0 0, encL_L01 (d₂' + 2),
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 2), append_assoc_lb,
                                    list_pow_succ_left ([0, 1] : List (Fin 2)) (d₂' + 1), append_assoc_lb,
                                    ← encL_L01 d₂']
                                simp [list_pow_one, ListBlank.append]
                              refine ⟨by simp [sys, validState, validL, validR_pushR01 1 hvR, hvL_sub, headNotL1],
                                5, ?_, ?_⟩
                              · refine scp_flip_LR rfl rfl (by omega) hL_hu
                                  (by simpa [stackRecordBitLen] using hR_hu)
                                  (by omega) (by omega)
                                  (fun _ => by
                                    dsimp only
                                    simp only [List.nil_append, stackRecordBitLen, recLenL_L0, recLenL_L01] at hR_len ⊢
                                    omega)
                                  (by rw [henc_in]; exact hdir)
                              · rw [henc_in]
                                simpa [evalListCounterCfg, encR_pushR01, encL_L0,
                                  list_pow_succ_left, list_pow_zero, ListBlank.append] using hms

theorem guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hh : sys.stepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, _⟩, _⟩
  cases m with
  | mAR =>
      cases R with
      | nil => simp [sys, stepMacro] at hh
      | cons f Rs =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 => simp [sys, stepMacro] at hh
          | R1 =>
              match d with
              | 0 | 2 | 3 | 4 | 5 => simp [sys, stepMacro] at hh
              | 1 =>
                  cases Rs with
                  | nil => simp [sys, stepMacro] at hh
                  | cons g _ => rcases g with ⟨_, d2⟩; cases d2 <;> simp [sys, stepMacro] at hh
              | _ + 6 => cases L <;> simp [sys, stepMacro] at hh
  | mBL =>
      cases L with
      | nil => simp [sys, stepMacro] at hh
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => cases d <;> simp [sys, stepMacro] at hh
          | L01 => simp [sys, stepMacro] at hh
          | L0 =>
              cases Ls with
              | nil => simp [validL] at hvL
              | cons g Ls₂ =>
                  rcases g with ⟨tg, d₂⟩
                  cases tg with
                  | L0 => simp [validL] at hvL
                  | L1 => simp [validL] at hvL
                  | L01 =>
                      have hvL01 : validL ((.L01, d₂) :: Ls₂) = true := validL_tail hvL
                      cases d with
                      | succ _ => simp [sys, stepMacro] at hh
                      | zero =>
                          match d₂ with
                          | 1 | _ + 2 => simp [sys, stepMacro] at hh
                          | 0 =>
                              cases Ls₂ with
                              | nil => simp [sys, stepMacro] at hh
                              | cons h3 Ls₃ =>
                                  rcases h3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L01 => simp [validL] at hvL01
                                  | L0 =>
                                      have hvL3 : validL ((.L0, d3) :: Ls₃) = true := validL_tail hvL01
                                      match d3 with
                                      | 0 | 1 => simp [sys, stepMacro] at hh
                                      | z₃ + 2 =>
                                          cases Ls₃ with
                                          | nil => simp [validL] at hvL3
                                          | cons g4 Ls₄ =>
                                              rcases g4 with ⟨t4, _⟩
                                              cases t4 <;> simp [validL] at hvL3
                                              simp [sys, stepMacro] at hh
                                  | L1 =>
                                      obtain ⟨cfg_h, hms, hnone⟩ := step_mBL_0011_halt
                                        ((([1] : List (Fin 2)) ^ d3) +> encCounterHalf specL Ls₃)
                                        (encCounterHalf specR R)
                                      refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                                      simpa [evalListCounterCfg, encL_L0, encL_L01, encL_L1,
                                        list_pow_succ_left, list_pow_zero, ListBlank.append] using hms

-- ============================================================================
-- Section 8: Blank-Tape Entry, Mode Visitation, Orbit Witnesses & Sweep Family
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨8, by decide, ?_⟩
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
      ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [h_init]
  simp only [sys, startState, evalListCounterCfg, encL_L01, encL_nil, encR_R01, encR_R1, encR_nil,
    list_pow_succ_left, list_pow_zero, List.cons_append, List.nil_append, ListBlank.append]
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem mode_vis_0 :
    (match iterGuardedMacro stepMacro 0 startState with
     | some s => decide (s.mode = .mAR)
     | none => false) = true := rfl

private theorem mode_vis_3 :
    (match iterGuardedMacro stepMacro 3 startState with
     | some s => decide (s.mode = .mBL)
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
  | mBL =>
      have h := mode_vis_3
      cases hiter : iterGuardedMacro stepMacro 3 startState with
      | none => rw [hiter] at h; cases h
      | some s => rw [hiter] at h; exact ⟨3, s, by decide, hiter, of_decide_eq_true h⟩

private def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.R.length) && s.R.any (fun r => 12 ≤ recordBitLen specR r)

private def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) &&
    s.R.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specR.stride r.1 * (specR.body r.1).length))

private def is_sw_81 (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.R with
  | .mAR, (.R01, d) :: _ => decide (6 ≤ d)
  | _, _ => false

private theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 67 startState with
     | some s => pred_nd s
     | none => false) = true := rfl

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 67 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨67, s, by decide, hiter, hlen, r, hmem, hrb⟩

private theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 81 startState with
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
  cases hiter : iterGuardedMacro stepMacro 81 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, hR⟩
      exact ⟨81, s, by decide, hiter, hlen, Or.inr hR⟩

private theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 81 startState with
     | some s => is_sw_81 s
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
  cases hiter : iterGuardedMacro stepMacro 81 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_81] at h
      cases R with
      | nil => simp at h
      | cons f Rs =>
          rcases f with ⟨t, d⟩
          cases t <;> simp at h
          let s' : GLCState ListCounterMode TokL TokR := ⟨.mAR, pushL01 d L, Rs⟩
          have hs : sys.stepMacro ⟨.mAR, L, (.R01, d) :: Rs⟩ = some s' := rfl
          refine ⟨81, ⟨.mAR, L, (.R01, d) :: Rs⟩, s', 2 * (d + 1), by decide, hiter, hs, by omega, ?_, ?_⟩
          · simp only [evalListCounterCfg, s', encR_R01, encL_pushL01]
            exact step_mAR_R01 d (encCounterHalf specL L) (encCounterHalf specR Rs)
          · refine Or.inr ⟨⟨(.R01, d), Rs, rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
            simp only [sys, topRecordBitLen, recLenR_R01]
            omega

private def altR : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 =>
      match altR n with
      | (.R01, d) :: rs => (.R1, 0) :: (.R01, d) :: rs
      | rs => (.R01, 0) :: rs

private theorem validR_altR : ∀ D : ℕ, validR (altR D) = true ∧ (altR D).length = D
  | 0 => ⟨rfl, rfl⟩
  | D + 1 => by
      obtain ⟨hv, hlen⟩ := validR_altR D
      simp only [altR]
      cases h : altR D with
      | nil => rw [h] at hlen; exact ⟨rfl, by simp [← hlen]⟩
      | cons f rs =>
          rw [h] at hv hlen
          rcases f with ⟨t, d⟩
          cases t with
          | R01 => exact ⟨by simpa [validR] using hv, by simp [← hlen]⟩
          | R1 => exact ⟨by simpa [validR] using hv, by simp [← hlen]⟩

private theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  obtain ⟨hv, hlen⟩ := validR_altR D
  exact ⟨⟨.mBL, [], altR D⟩, by simp [sys, validState, hv, validL], by simp [hlen]⟩

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [], [(.R01, n)]⟩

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
  refine ⟨by simp [sys, validState, s_fam, validL, validR, headNotL1],
    ⟨.mAR, [(.L01, n)], []⟩, 2 * (n + 1), rfl, by omega, ?_, ?_⟩
  · simp only [evalListCounterCfg, s_fam, encR_R01, encR_nil, encL_L01, encL_nil]
    exact step_mAR_R01 n default default
  · refine Or.inr ⟨⟨(.R01, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenR_R01]
    omega

-- ============================================================================
-- Section 9: Remaining Audit Obligations & Goal Theorem
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mBL, .mAR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L01, .L0, .L1], [.R01, .R1],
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
  | mBL => exact ⟨by decide, by decide, 1, fun _ _ => rfl⟩
  | mAR => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedL_of_validL hv.1.1, mergedR_of_validR hv.1.2,
    anchoredL_of_validL hv.1.1, anchoredR_all s.R⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨2, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks, audit_specL, audit_specR,
    audit_modes_view, audit_canonical, evalListCounterCfg_inj,
    Or.inr ⟨right_truly_nowhere_dense, orbit_nd_witness⟩,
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

end BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.PriorGuarded
