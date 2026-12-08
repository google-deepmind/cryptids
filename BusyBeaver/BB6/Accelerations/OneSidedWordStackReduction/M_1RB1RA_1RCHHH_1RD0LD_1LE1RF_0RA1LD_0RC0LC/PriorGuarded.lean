/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================

/-- Three nullary head modes of Holdout this machine, with distinct raw TM control states
    `D` (`3`), `A` (`0`), and `F` (`5`). Eliminates 3 raw states: `B` (`1`), `C` (`2`), `E` (`4`). -/
inductive ListCounterMode
  | mDL
  | mAR
  | mFR
  deriving DecidableEq, Repr

/-- Left half-tape tokens: both `stride = 1` (ZERO `stride = 0`!), strictly `NoFactor [0, 0, 1]`. -/
inductive TokL
  | L01
  | L1
  deriving DecidableEq, Repr

/-- Right half-tape tokens: both `stride = 1` (ZERO `stride = 0`!), canonical run-length encoding. -/
inductive TokR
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
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(_, _)] => true
  | (t₁, _) :: (t₂, d₂) :: rest => decide (t₁ ≠ t₂) && validL ((t₂, d₂) :: rest)

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | (t₁, _) :: (t₂, d₂) :: rest => decide (t₁ ≠ t₂) && validR ((t₂, d₂) :: rest)

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, [] => [(.L1, n)]
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, (.L01, d) :: rest => (.L1, n) :: (.L01, d) :: rest

def pushL01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, [] => [(.L01, n)]
  | n + 1, (.L01, d) :: rest => (.L01, d + n + 1) :: rest
  | n + 1, (.L1, d) :: rest => (.L01, n) :: (.L1, d) :: rest

def pushR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | n + 1, (.R0, d) :: rest => (.R0, d + n + 1) :: rest
  | n + 1, (.R1, d) :: rest => (.R0, n) :: (.R1, d) :: rest

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, [] => [(.R1, n)]
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, (.R0, d) :: rest => (.R1, n) :: (.R0, d) :: rest

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mDL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], s.R⟩
      | (.L01, d) :: rest => some ⟨.mDL, rest, pushR1 (2 * (d + 1)) s.R⟩
      | (.L1, 0) :: rest => some ⟨.mFR, rest, s.R⟩
      | (.L1, d + 1) :: rest => some ⟨.mFR, (.L1, d) :: rest, s.R⟩
  | .mFR =>
      match s.R with
      | [] => some ⟨.mDL, s.L, [(.R1, 3)]⟩
      | (.R1, 0) :: rest => some ⟨.mDL, s.L, pushR0 2 rest⟩
      | (.R1, r + 1) :: rest => some ⟨.mDL, s.L, (.R0, 1) :: (.R1, r) :: rest⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 => some ⟨.mDL, s.L, pushR1 2 (pushR0 1 rest2)⟩
      | (.R0, 0) :: (.R1, r1 + 1) :: rest2 =>
          some ⟨.mDL, s.L, (.R1, 1) :: (.R0, 0) :: (.R1, r1) :: rest2⟩
      | (.R0, 0) :: _ => none
      | (.R0, 1) :: (.R1, 0) :: rest2 => some ⟨.mFR, pushL1 1 (pushL01 1 s.L), rest2⟩
      | (.R0, 1) :: (.R1, 1) :: rest2 =>
          some ⟨.mDL, pushL1 1 (pushL01 1 s.L), pushR0 2 rest2⟩
      | (.R0, 1) :: (.R1, r1 + 2) :: rest2 =>
          some ⟨.mDL, pushL1 1 (pushL01 1 s.L), (.R0, 1) :: (.R1, r1) :: rest2⟩
      | (.R0, 1) :: _ => none
      | (.R0, 2) :: rest => some ⟨.mDL, s.L, pushR1 4 rest⟩
      | (.R0, r + 3) :: rest => some ⟨.mDL, s.L, (.R1, 3) :: (.R0, r) :: rest⟩
  | .mAR =>
      match s.R with
      | [] => some ⟨.mDL, pushL1 2 s.L, [(.R1, 1)]⟩
      | (.R1, r) :: rest => some ⟨.mAR, pushL1 (r + 1) s.L, rest⟩
      | (.R0, 0) :: _ => none
      | (.R0, 1) :: (.R1, 0) :: rest2 => some ⟨.mDL, pushL1 2 s.L, pushR0 1 rest2⟩
      | (.R0, 1) :: (.R1, r1 + 1) :: rest2 =>
          some ⟨.mDL, pushL1 2 s.L, (.R0, 0) :: (.R1, r1) :: rest2⟩
      | (.R0, 1) :: _ => none
      | (.R0, 2) :: (.R1, 0) :: rest2 => some ⟨.mFR, pushL1 3 s.L, rest2⟩
      | (.R0, 2) :: (.R1, 1) :: rest2 => some ⟨.mDL, pushL1 3 s.L, pushR0 2 rest2⟩
      | (.R0, 2) :: (.R1, r1 + 2) :: rest2 =>
          some ⟨.mDL, pushL1 3 s.L, (.R0, 1) :: (.R1, r1) :: rest2⟩
      | (.R0, 2) :: _ => none
      | (.R0, 3) :: rest => some ⟨.mDL, pushL1 2 s.L, pushR1 2 rest⟩
      | (.R0, r + 4) :: rest => some ⟨.mDL, pushL1 2 s.L, (.R1, 1) :: (.R0, r) :: rest⟩

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.L1, 1)], [(.R1, 1)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def modeIsRight : ListCounterMode → Bool
  | .mDL => false
  | .mAR => true
  | .mFR => true

def modePfxL : ListCounterMode → List (Fin 2)
  | .mDL => []
  | .mAR => []
  | .mFR => [1]

def modePfxR (_ : ListCounterMode) : List (Fin 2) := []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encCounterHalf specL s.L
  let r := encCounterHalf specR s.R
  match s.mode with
  | .mDL => l <{{3}} r
  | .mAR => l {{0}}> r
  | .mFR => (([1] : List (Fin 2)) +> l) {{5}}> r

-- ============================================================================
-- Section 2: Tape / ListBlank & Bit-Length Algebraic Helpers
-- ============================================================================

private theorem list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private theorem list_pow_one (w : List (Fin 2)) : w ^ 1 = w := List.append_nil w
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih => simp [Nat.succ_add, list_pow_succ_left, ih, List.append_assoc]

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ListBlank.append, ih]

private theorem zero_cons_default_lb :
    (0 : Fin 2) >> (default : ListBlank (Fin 2)) = (default : ListBlank (Fin 2)) := by
  ext n; cases n <;> rfl

private theorem zeros_pow_default_lb (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [list_pow_succ_left, append_assoc_lb, ih]
      exact zero_cons_default_lb

private theorem cons_inj_lb {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 : (a >> t₁).head = (b >> t₂).head := congrArg ListBlank.head h
  have h2 : (a >> t₁).tail = (b >> t₂).tail := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private theorem listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private theorem default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encR_nil : encCounterHalf specR [] = default := rfl

private theorem lb_pow_0_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_01_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> t) := rfl

private theorem encL_L01 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, d) :: L) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encL_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: L) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encR_R0 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: R) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encR_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: R) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encL_L01_zero (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L01]; rfl

private theorem encL_L01_succ (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, d + 1) :: L) =
      (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L01, d) :: L) := by
  rw [encL_L01, encL_L01, lb_pow_01_succ]

private theorem encL_L1_zero (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, 0) :: L) = (1 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L1]; rfl

private theorem encL_L1_succ (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d + 1) :: L) =
      (1 : Fin 2) >> encCounterHalf specL ((.L1, d) :: L) := by
  rw [encL_L1, encL_L1, lb_pow_1_succ]

private theorem encR_R0_zero (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, 0) :: R) = (0 : Fin 2) >> encCounterHalf specR R := by
  rw [encR_R0]; rfl

private theorem encR_R0_succ (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d + 1) :: R) =
      (0 : Fin 2) >> encCounterHalf specR ((.R0, d) :: R) := by
  rw [encR_R0, encR_R0, lb_pow_0_succ]

private theorem encR_R1_zero (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, 0) :: R) = (1 : Fin 2) >> encCounterHalf specR R := by
  rw [encR_R1]; rfl

private theorem encR_R1_succ (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d + 1) :: R) =
      (1 : Fin 2) >> encCounterHalf specR ((.R1, d) :: R) := by
  rw [encR_R1, encR_R1, lb_pow_1_succ]

private theorem len_list_pow (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih => simp only [list_pow_succ_left, List.length_append, ih, Nat.succ_mul]; omega

private theorem recLenL_L01 (d : ℕ) : recordBitLen specL (.L01, d) = 2 * (d + 1) := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]
  omega

private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]
  omega

private theorem recLenR_R0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]
  omega

private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]
  omega

private theorem stackLen_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons r rs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem glcEff_mDL (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mDL) L = 0 := rfl
private theorem glcEff_mAR (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mAR) L = 0 := rfl
private theorem glcEff_mFR (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mFR) L = 1 := by
  cases L <;> rfl
private theorem glcEff_R (m : ListCounterMode) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR m) R = 0 := rfl

-- ============================================================================
-- Section 3: Validity, Encoding & `CounterHalfUpdate` Lemmas for Push Helpers
-- ============================================================================

private theorem validL_tail {a : TokL × ℕ} {L : List (TokL × ℕ)} (h : validL (a :: L) = true) :
    validL L = true := by
  cases L with
  | nil => rfl
  | cons b rest =>
      rcases a with ⟨t₁, d₁⟩; rcases b with ⟨t₂, d₂⟩
      simp only [validL, Bool.and_eq_true] at h; exact h.2

private theorem validR_tail {a : TokR × ℕ} {R : List (TokR × ℕ)} (h : validR (a :: R) = true) :
    validR R = true := by
  cases R with
  | nil => rfl
  | cons b rest =>
      rcases a with ⟨t₁, d₁⟩; rcases b with ⟨t₂, d₂⟩
      simp only [validR, Bool.and_eq_true] at h; exact h.2

private theorem validL_ne_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private theorem validR_ne_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private theorem validR_R0_head {d : ℕ} {R : List (TokR × ℕ)}
    (h : validR ((.R0, d) :: R) = true) : ∃ k rest, R = (.R1, k) :: rest := by
  cases R with
  | nil => simp [validR] at h
  | cons r rest =>
      rcases r with ⟨t, k⟩
      cases t with
      | R0 => exfalso; exact validR_ne_head h rfl
      | R1 => exact ⟨k, rest, rfl⟩

private theorem validL_pushL1 (n : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL1 n L) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [pushL1, validL, decide_eq_true_eq, Bool.and_eq_true]
              exact ⟨by decide, h⟩
          | L1 =>
              cases rest with
              | nil => rfl
              | cons r2 rest2 => simpa [pushL1, validL] using h

private theorem enc_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 n L) =
      (([1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n =>
      cases L with
      | nil => simp [pushL1, encL_L1, encL_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp [pushL1, encL_L1]
          | L1 =>
              simp only [pushL1, encL_L1]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]

private theorem bitlen_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL1 n L) = n + stackRecordBitLen specL L := by
  cases n with
  | zero => simp [pushL1]
  | succ n =>
      cases L with
      | nil => simp [pushL1, stackRecordBitLen, recLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with | L01 => simp [pushL1, stackRecordBitLen, recLenL_L1] | L1 => simp [pushL1, stackRecordBitLen, recLenL_L1]; omega

private theorem halfUpdate_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (pushL1 n L) 0 n false := by
  cases n with
  | zero => exact Or.inl ⟨[], [], L, rfl, rfl, rfl, rfl, rfl⟩
  | succ n =>
      cases L with
      | nil =>
          exact Or.inl ⟨[], [(.L1, n)], [], rfl, rfl, rfl,
            by simp [stackRecordBitLen, recLenL_L1], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              exact Or.inl ⟨[], [(.L1, n)], (.L01, d) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L1], rfl⟩
          | L1 =>
              exact Or.inr ⟨[], [], .L1, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp [stackRecordBitLen, specL]; omega,
                by simp [stackRecordBitLen, specL]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem validL_pushL01 (n : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL01 n L) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushL01, validL, decide_eq_true_eq, Bool.and_eq_true]
              exact ⟨by decide, h⟩
          | L01 =>
              cases rest with
              | nil => rfl
              | cons r2 rest2 => simpa [pushL01, validL] using h

private theorem enc_pushL01 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL01 n L) =
      (([0, 1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n =>
      cases L with
      | nil => simp [pushL01, encL_L01, encL_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => simp [pushL01, encL_L01]
          | L01 =>
              simp only [pushL01, encL_L01]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]

private theorem bitlen_pushL01 (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL01 n L) = 2 * n + stackRecordBitLen specL L := by
  cases n with
  | zero => simp [pushL01]
  | succ n =>
      cases L with
      | nil => simp [pushL01, stackRecordBitLen, recLenL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => simp [pushL01, stackRecordBitLen, recLenL_L01]
          | L01 => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega

private theorem halfUpdate_pushL1_pushL01_1 (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (pushL1 1 (pushL01 1 L)) 0 3 false := by
  cases L with
  | nil =>
      exact Or.inl ⟨[], [(.L1, 0), (.L01, 0)], [], rfl, rfl, rfl,
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L01], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          exact Or.inl ⟨[], [(.L1, 0), (.L01, 0)], (.L1, d) :: rest, rfl, rfl, rfl,
            by simp [stackRecordBitLen, recLenL_L1, recLenL_L01], rfl⟩
      | L01 =>
          exact Or.inr ⟨[], [(.L1, 0)], .L01, d, d + 1, rest, rfl, rfl, by decide,
            by simp [stackRecordBitLen, specL],
            by simp only [stackRecordBitLen, recLenL_L1]; simp [specL],
            by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem validR_pushR0 (n : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR0 n R) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushR0, validR, decide_eq_true_eq, Bool.and_eq_true]
              exact ⟨by decide, h⟩
          | R0 =>
              cases rest with
              | nil => simp [validR] at h
              | cons r2 rest2 => simpa [pushR0, validR] using h

private theorem enc_pushR0 (n : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR0 n R) =
      (([0] : List (Fin 2)) ^ n) +> encCounterHalf specR R := by
  cases n with
  | zero => rfl
  | succ n =>
      cases R with
      | nil => exact (zeros_pow_default_lb (n + 1)).symm
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp [pushR0, encR_R0]
          | R0 =>
              simp only [pushR0, encR_R0]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]

private theorem halfUpdate_pushR0 (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, wr ≤ n ∧ CounterHalfUpdate specR R (pushR0 n R) 0 wr false := by
  cases n with
  | zero => exact ⟨0, le_rfl, Or.inl ⟨[], [], R, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ n =>
      cases R with
      | nil => exact ⟨0, by omega, Or.inl ⟨[], [], [], rfl, rfl, rfl, rfl, rfl⟩⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              exact ⟨n + 1, le_rfl, Or.inl ⟨[], [(.R0, n)], (.R1, d) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenR_R0], rfl⟩⟩
          | R0 =>
              exact ⟨n + 1, le_rfl, Or.inr ⟨[], [], .R0, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp [stackRecordBitLen, specR]; omega,
                by simp [stackRecordBitLen, specR]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩⟩

private theorem validR_pushR1 (n : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR1 n R) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [pushR1, validR, decide_eq_true_eq, Bool.and_eq_true]
              exact ⟨by decide, h⟩
          | R1 =>
              cases rest with
              | nil => rfl
              | cons r2 rest2 => simpa [pushR1, validR] using h

private theorem enc_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR1 n R) =
      (([1] : List (Fin 2)) ^ n) +> encCounterHalf specR R := by
  cases n with
  | zero => rfl
  | succ n =>
      cases R with
      | nil => simp [pushR1, encR_R1, encR_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp [pushR1, encR_R1]
          | R1 =>
              simp only [pushR1, encR_R1]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]

private theorem halfUpdate_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    CounterHalfUpdate specR R (pushR1 n R) 0 n false := by
  cases n with
  | zero => exact Or.inl ⟨[], [], R, rfl, rfl, rfl, rfl, rfl⟩
  | succ n =>
      cases R with
      | nil =>
          exact Or.inl ⟨[], [(.R1, n)], [], rfl, rfl, rfl,
            by simp [stackRecordBitLen, recLenR_R1], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              exact Or.inl ⟨[], [(.R1, n)], (.R0, d) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenR_R1], rfl⟩
          | R1 =>
              exact Or.inr ⟨[], [], .R1, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp [stackRecordBitLen, specR]; omega,
                by simp [stackRecordBitLen, specR]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

-- ============================================================================
-- Section 4: Global Injectivity & True Cantor Nowhere Density (`NoFactor [0, 0, 1]` on `L`)
-- ============================================================================

private theorem encL_head_L01 (d : ℕ) (L : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L01, d) :: L)).head = 0 := by
  rw [encL_L01, lb_pow_01_succ]; exact ListBlank.head_cons _ _

private theorem encL_head_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L1, d) :: L)).head = 1 := by
  rw [encL_L1, lb_pow_1_succ]; exact ListBlank.head_cons _ _

private theorem encR_head_R0 (d : ℕ) (R : List (TokR × ℕ)) :
    (encCounterHalf specR ((.R0, d) :: R)).head = 0 := by
  rw [encR_R0, lb_pow_0_succ]; exact ListBlank.head_cons _ _

private theorem encR_head_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    (encCounterHalf specR ((.R1, d) :: R)).head = 1 := by
  rw [encR_R1, lb_pow_1_succ]; exact ListBlank.head_cons _ _

private theorem encL_ne_default {L : List (TokL × ℕ)} (hne : L ≠ []) :
    encCounterHalf specL L ≠ default := by
  cases L with
  | nil => exact absurd rfl hne
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          intro h
          have h0 := congrArg ListBlank.head h
          rw [encL_head_L1, default_head] at h0; cases h0
      | L01 =>
          intro h
          have h1 := congrArg (fun x => x.tail.head) h
          rw [encL_L01, lb_pow_01_succ] at h1
          simp only [ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
          cases h1

private theorem encR_ne_default {R : List (TokR × ℕ)} (hv : validR R = true) (hne : R ≠ []) :
    encCounterHalf specR R ≠ default := by
  induction R with
  | nil => exact absurd rfl hne
  | cons r rest ih =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          intro h
          have h0 := congrArg ListBlank.head h
          rw [encR_head_R1, default_head] at h0; cases h0
      | R0 =>
          rcases validR_R0_head hv with ⟨k, rs, hrest⟩
          subst hrest
          have h1 : encCounterHalf specR ((.R0, d) :: (.R1, k) :: rs) =
              (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR ((.R1, k) :: rs) :=
            encR_R0 d _
          intro h
          rw [h1] at h
          have hnth := congrArg (fun x : ListBlank (Fin 2) => x.nth (d + 1)) h
          have hdef : (default : ListBlank (Fin 2)).nth (d + 1) = 0 := rfl
          have hshift : ∀ (m : ℕ) (t : ListBlank (Fin 2)),
              ((([0] : List (Fin 2)) ^ m) +> t).nth m = t.head := by
            intro m t
            induction m with
            | zero => exact ListBlank.nth_zero t
            | succ m ihm =>
                rw [lb_pow_0_succ, ListBlank.nth_succ, ListBlank.tail_cons]
                exact ihm
          rw [hshift (d + 1) _, encR_head_R1, hdef] at hnth
          cases hnth

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, _, h => absurd h.symm (encL_ne_default (List.cons_ne_nil r rs))
  | r :: rs, [], _, _, h => absurd h (encL_ne_default (List.cons_ne_nil r rs))
  | (.L01, d₁) :: _, (.L1, d₂) :: _, _, _, h => by
      have h0 := congrArg ListBlank.head h
      rw [encL_head_L01, encL_head_L1] at h0; cases h0
  | (.L1, d₁) :: _, (.L01, d₂) :: _, _, _, h => by
      have h0 := congrArg ListBlank.head h
      rw [encL_head_L1, encL_head_L01] at h0; cases h0
  | (.L01, 0) :: rs₁, (.L01, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L01_zero, encL_L01_zero] at h
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) (cons_inj_lb (cons_inj_lb h).2).2)
  | (.L01, 0) :: rs₁, (.L01, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encL_L01_zero, encL_L01_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encL_ne_default (List.cons_ne_nil _ _))
      | cons r rs₁' =>
          rcases r with ⟨t, k⟩
          cases t with
          | L01 => exfalso; exact validL_ne_head hv₁ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L1, encL_head_L01] at h0; cases h0
  | (.L01, d₁ + 1) :: rs₁, (.L01, 0) :: rs₂, _, hv₂, h => by
      rw [encL_L01_succ, encL_L01_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₂ with
      | nil => exact absurd ht (encL_ne_default (List.cons_ne_nil _ _))
      | cons r rs₂' =>
          rcases r with ⟨t, k⟩
          cases t with
          | L01 => exfalso; exact validL_ne_head hv₂ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L01, encL_head_L1] at h0; cases h0
  | (.L01, d₁ + 1) :: rs₁, (.L01, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L01_succ, encL_L01_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      have hv₁' : validL ((.L01, d₁) :: rs₁) = true := by
        cases rs₁ with | nil => rfl | cons _ _ => exact hv₁
      have hv₂' : validL ((.L01, d₂) :: rs₂) = true := by
        cases rs₂ with | nil => rfl | cons _ _ => exact hv₂
      have heq := encL_inj hv₁' hv₂' ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.L1, 0) :: rs₁, (.L1, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L1_zero, encL_L1_zero] at h
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) (cons_inj_lb h).2)
  | (.L1, 0) :: rs₁, (.L1, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encL_L1_zero, encL_L1_succ] at h
      have ht := (cons_inj_lb h).2
      have h0 := congrArg ListBlank.head ht
      cases rs₁ with
      | nil => rw [encL_nil, default_head, encL_head_L1] at h0; cases h0
      | cons r rs₁' =>
          rcases r with ⟨t, k⟩
          cases t with
          | L1 => exfalso; exact validL_ne_head hv₁ rfl
          | L01 => rw [encL_head_L01, encL_head_L1] at h0; cases h0
  | (.L1, d₁ + 1) :: rs₁, (.L1, 0) :: rs₂, _, hv₂, h => by
      rw [encL_L1_succ, encL_L1_zero] at h
      have ht := (cons_inj_lb h).2
      have h0 := congrArg ListBlank.head ht
      cases rs₂ with
      | nil => rw [encL_nil, default_head, encL_head_L1] at h0; cases h0
      | cons r rs₂' =>
          rcases r with ⟨t, k⟩
          cases t with
          | L1 => exfalso; exact validL_ne_head hv₂ rfl
          | L01 => rw [encL_head_L1, encL_head_L01] at h0; cases h0
  | (.L1, d₁ + 1) :: rs₁, (.L1, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L1_succ, encL_L1_succ] at h
      have ht := (cons_inj_lb h).2
      have hv₁' : validL ((.L1, d₁) :: rs₁) = true := by
        cases rs₁ with | nil => rfl | cons _ _ => exact hv₁
      have hv₂' : validL ((.L1, d₂) :: rs₂) = true := by
        cases rs₂ with | nil => rfl | cons _ _ => exact hv₂
      have heq := encL_inj hv₁' hv₂' ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, hv₂, h => absurd h.symm (encR_ne_default hv₂ (List.cons_ne_nil r rs))
  | r :: rs, [], hv₁, _, h => absurd h (encR_ne_default hv₁ (List.cons_ne_nil r rs))
  | (.R0, _) :: _, (.R1, _) :: _, _, _, h => by
      have h0 := congrArg ListBlank.head h
      rw [encR_head_R0, encR_head_R1] at h0; cases h0
  | (.R1, _) :: _, (.R0, _) :: _, _, _, h => by
      have h0 := congrArg ListBlank.head h
      rw [encR_head_R1, encR_head_R0] at h0; cases h0
  | (.R0, 0) :: rs₁, (.R0, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R0_zero, encR_R0_zero] at h
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) (cons_inj_lb h).2)
  | (.R0, 0) :: rs₁, (.R0, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encR_R0_zero, encR_R0_succ] at h
      have ht := (cons_inj_lb h).2
      rcases validR_R0_head hv₁ with ⟨k, rs, hrs⟩
      subst hrs
      have h0 := congrArg ListBlank.head ht
      rw [encR_head_R1, encR_head_R0] at h0; cases h0
  | (.R0, d₁ + 1) :: rs₁, (.R0, 0) :: rs₂, _, hv₂, h => by
      rw [encR_R0_succ, encR_R0_zero] at h
      have ht := (cons_inj_lb h).2
      rcases validR_R0_head hv₂ with ⟨k, rs, hrs⟩
      subst hrs
      have h0 := congrArg ListBlank.head ht
      rw [encR_head_R0, encR_head_R1] at h0; cases h0
  | (.R0, d₁ + 1) :: rs₁, (.R0, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R0_succ, encR_R0_succ] at h
      have ht := (cons_inj_lb h).2
      have hv₁' : validR ((.R0, d₁) :: rs₁) = true := by
        cases rs₁ with | nil => simp [validR] at hv₁ | cons _ _ => exact hv₁
      have hv₂' : validR ((.R0, d₂) :: rs₂) = true := by
        cases rs₂ with | nil => simp [validR] at hv₂ | cons _ _ => exact hv₂
      have heq := encR_inj hv₁' hv₂' ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.R1, 0) :: rs₁, (.R1, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R1_zero, encR_R1_zero] at h
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) (cons_inj_lb h).2)
  | (.R1, 0) :: rs₁, (.R1, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encR_R1_zero, encR_R1_succ] at h
      have ht := (cons_inj_lb h).2
      have h0 := congrArg ListBlank.head ht
      cases rs₁ with
      | nil => rw [encR_nil, default_head, encR_head_R1] at h0; cases h0
      | cons r rs₁' =>
          rcases r with ⟨t, k⟩
          cases t with
          | R1 => exfalso; exact validR_ne_head hv₁ rfl
          | R0 => rw [encR_head_R0, encR_head_R1] at h0; cases h0
  | (.R1, d₁ + 1) :: rs₁, (.R1, 0) :: rs₂, _, hv₂, h => by
      rw [encR_R1_succ, encR_R1_zero] at h
      have ht := (cons_inj_lb h).2
      have h0 := congrArg ListBlank.head ht
      cases rs₂ with
      | nil => rw [encR_nil, default_head, encR_head_R1] at h0; cases h0
      | cons r rs₂' =>
          rcases r with ⟨t, k⟩
          cases t with
          | R1 => exfalso; exact validR_ne_head hv₂ rfl
          | R0 => rw [encR_head_R1, encR_head_R0] at h0; cases h0
  | (.R1, d₁ + 1) :: rs₁, (.R1, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R1_succ, encR_R1_succ] at h
      have ht := (cons_inj_lb h).2
      have hv₁' : validR ((.R1, d₁) :: rs₁) = true := by
        cases rs₁ with | nil => rfl | cons _ _ => exact hv₁
      have hv₂' : validR ((.R1, d₂) :: rs₂) = true := by
        cases rs₂ with | nil => rfl | cons _ _ => exact hv₂
      have heq := encR_inj hv₁' hv₂' ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]

theorem evalListCounterCfg_inj :
    ∀ s₁ s₂, sys.validState s₁ = true → sys.validState s₂ = true →
      evalListCounterCfg s₁ = evalListCounterCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ hv₁ hv₂ heq
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at hv₁ hv₂
  cases m₁ <;> cases m₂ <;> simp only [evalListCounterCfg] at heq
  · have ht := congrArg Cfg.tape heq
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.left ht)
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := congrArg Tape.right ht
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have ht := congrArg Cfg.tape heq
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := congrArg Tape.left ht
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.right ht)
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have ht := congrArg Cfg.tape heq
    have hL1 : ((1 : Fin 2) >> encCounterHalf specL L₁) = ((1 : Fin 2) >> encCounterHalf specL L₂) :=
      congrArg Tape.left ht
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := (cons_inj_lb hL1).2
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.right ht)
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]

-- True Cantor nowhere density on `L`: `NoFactor [0, 0, 1]`!
private theorem no001_cons1 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> t).nth pos = 0 ∧
      ((1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((1 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons] at h0
  | succ p =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 1 + 1 = (p + 1) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 1 + 2 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_pow1 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1] : List (Fin 2)) ^ n) +> t).nth pos = 0 ∧
      ((([1] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 0 ∧
      ((([1] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [list_pow_succ_left, append_assoc_lb]; exact no001_cons1 ih

private theorem no001_cons01 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> (1 : Fin 2) >> t).nth pos = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h1
  | 1 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h0
  | p + 2 =>
      rw [show p + 2 = (p + 1) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 2 + 1 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          show p + 2 = (p + 1) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 2 + 2 = (p + 3) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          show p + 3 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_pow01 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([0, 1] : List (Fin 2)) ^ n) +> t).nth pos = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [list_pow_succ_left, append_assoc_lb]; exact no001_cons01 ih

private theorem no001_encL : ∀ (L : List (TokL × ℕ)),
    ∀ pos : ℕ, ¬((encCounterHalf specL L).nth pos = 0 ∧
      (encCounterHalf specL L).nth (pos + 1) = 0 ∧
      (encCounterHalf specL L).nth (pos + 2) = 1)
  | [], pos => by
      intro ⟨_, _, h2⟩
      have : (default : ListBlank (Fin 2)).nth (pos + 2) = 0 := rfl
      rw [encL_nil, this] at h2; cases h2
  | (.L01, d) :: Ls, pos => by rw [encL_L01]; exact no001_pow01 (d + 1) (no001_encL Ls) pos
  | (.L1, d) :: Ls, pos => by rw [encL_L1]; exact no001_pow1 (d + 1) (no001_encL Ls) pos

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
-- Section 5: Raw TM Multi-Step & Inductive Sweep Theorems (2 Dynamic Sweeps!)
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_step_right {c₀ c₁ c₂ : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h1 : multiStep target_tm c₀ k = some c₁) (h2 : step target_tm c₁ = some c₂) :
    multiStep target_tm c₀ (k + 1) = some c₂ := by
  rw [ms_succ, h1, Option.bind_some, h2]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem ms_1_R {q q' : Fin 6} {h b : Fin 2} {l r : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) :
    multiStep target_tm (l {{q}}> (h >> r)) 1 = some ((b >> l) {{q'}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, step, hM, Option.map,
    Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_R_to_L {q q' : Fin 6} {h b : Fin 2} {l r : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) :
    step target_tm (l {{q}}> (h >> r)) = some (l <{{q'}} (b >> r)) := by
  simp only [step, hM, Option.map, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_L_to_R {q q' : Fin 6} {h b : Fin 2} {l r : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) :
    step target_tm ((h >> l) <{{q}} r) = some ((b >> l) {{q'}}> r) := by
  simp only [step, hM, Option.map, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem dir_of_cfg_R {c₀ : Cfg (Fin 2) (Fin 6)} {k : ℕ} {q q' : Fin 6}
    {h b : Fin 2} {d : Dir} {l r : ListBlank (Fin 2)}
    (hprev : multiStep target_tm c₀ k = some (l {{q}}> (h >> r)))
    (hM : target_tm q h = some (some q', Stmt.write b d)) :
    GLCFinalStepDir target_tm c₀ (k + 1) d :=
  ⟨l {{q}}> (h >> r), by simpa using hprev, by simp [glcStepMoveDir, hM, ListBlank.head_cons]⟩

private theorem dir_of_cfg_L {c₀ : Cfg (Fin 2) (Fin 6)} {k : ℕ} {q q' : Fin 6}
    {h b : Fin 2} {d : Dir} {l r : ListBlank (Fin 2)}
    (hprev : multiStep target_tm c₀ k = some ((h >> l) <{{q}} r))
    (hM : target_tm q h = some (some q', Stmt.write b d)) :
    GLCFinalStepDir target_tm c₀ (k + 1) d :=
  ⟨(h >> l) <{{q}} r, by simpa using hprev, by simp [glcStepMoveDir, hM, ListBlank.head_cons]⟩

private theorem step_DL_01_one (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r) 2 =
      some (l <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
    Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

/-- Inductive sweep 1 (`mDL` leftward across `[0, 1]^m`): `2 * m` raw steps. -/
theorem walk_DL_01 (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((([0, 1] : List (Fin 2)) ^ m) +> l) <{{3}} r) (2 * m) =
      some (l <{{3}} ((([1] : List (Fin 2)) ^ (2 * m)) +> r)) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
      rw [lb_pow_01_succ]
      have h1 := step_DL_01_one ((([0, 1] : List (Fin 2)) ^ m) +> l) r
      have h2 := ms_add h1 (ih ((1 : Fin 2) >> (1 : Fin 2) >> r))
      rw [show 2 + 2 * m = 2 * (m + 1) by omega] at h2
      have hR : (([1] : List (Fin 2)) ^ (2 * m)) +> ((1 : Fin 2) >> (1 : Fin 2) >> r) =
          (([1] : List (Fin 2)) ^ (2 * (m + 1))) +> r := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, list_pow_add, append_assoc_lb]; rfl
      rw [hR] at h2
      exact h2

/-- Inductive sweep 2 (`mAR` rightward across `1^m`): `m` raw steps. -/
theorem walk_AR_1 (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((([1] : List (Fin 2)) ^ m) +> r)) m =
      some (((([1] : List (Fin 2)) ^ m) +> l) {{0}}> r) := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
      rw [lb_pow_1_succ]
      have h1 : multiStep target_tm (l {{0}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> r))) 1 =
          some (((1 : Fin 2) >> l) {{0}}> ((([1] : List (Fin 2)) ^ m) +> r)) :=
        ms_1_R (by rfl)
      have h2 := ms_add h1 (ih ((1 : Fin 2) >> l))
      rw [show 1 + m = m + 1 by omega] at h2
      have hL : (([1] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> l) =
          (([1] : List (Fin 2)) ^ (m + 1)) +> l := by
        rw [list_pow_add, list_pow_one, append_assoc_lb]; rfl
      rw [hL] at h2
      exact h2

-- ============================================================================
-- Section 6: `StrictCounterProgress` Constructors
-- ============================================================================

private theorem hu_bitlen_eq_L {xs xs' : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate specL xs xs' rd wr p) :
    stackRecordBitLen specL xs + wr = stackRecordBitLen specL xs' + rd := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, _⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, _, rfl, rfl, _⟩
  · simp only [stackLen_append]; omega
  · cases t with
    | L01 =>
        simp only [stackLen_append, stackRecordBitLen, recLenL_L01]
        simp only [specL, List.length_cons, List.length_nil]
        omega
    | L1 =>
        simp only [stackLen_append, stackRecordBitLen, recLenL_L1]
        simp only [specL, List.length_cons, List.length_nil]
        omega

private theorem hu_bitlen_eq_R {xs xs' : List (TokR × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate specR xs xs' rd wr p) :
    stackRecordBitLen specR xs + wr = stackRecordBitLen specR xs' + rd := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, _⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, _, rfl, rfl, _⟩
  · simp only [stackLen_append]; omega
  · cases t with
    | R0 =>
        simp only [stackLen_append, stackRecordBitLen, recLenR_R0]
        simp only [specR, List.length_cons, List.length_nil]
        omega
    | R1 =>
        simp only [stackLen_append, stackRecordBitLen, recLenR_R1]
        simp only [specR, List.length_cons, List.length_nil]
        omega

private theorem scp_same_no_peel {s s' : GLCState ListCounterMode TokL TokR}
    {rdL wrL rdR wrR k : ℕ}
    (hsame : modeIsRight s.mode = modeIsRight s'.mode)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpas : if modeIsRight s.mode then
        glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L ≤
          glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L
      else
        stackRecordBitLen specR s.R ≤ stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr,
    by simp, ?_, by simp, by simp⟩, ?_, ?_⟩
  · intro _
    cases hm : modeIsRight s.mode
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpas
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inr ?_, trivial⟩
      simp only [glcEff_R, Nat.zero_add]; exact hpas
    · simp only [hm, ↓reduceIte] at hpas
      simp only [↓reduceIte]
      exact ⟨Or.inr hpas, trivial⟩
  · intro h1 h2; rw [hsame] at h1; rw [h1] at h2; cases h2
  · intro h1 h2; rw [hsame] at h1; rw [h1] at h2; cases h2

private theorem scp_flip_FT {s s' : GLCState ListCounterMode TokL TokR}
    {rdL wrL rdR wrR k : ℕ} {peelL : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL peelL)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hbal : peelL = true →
      glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L <
        glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L ∨
      glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.right) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, peelL, false, hL, hR, hrd, hwr,
    by simp, (fun h => by rw [hm, hm'] at h; cases h), ?_, by simp⟩,
    (fun h1 _ => by rw [hm] at h1; cases h1), (fun _ _ => hdir)⟩
  intro hp
  rcases hbal hp with hgrow | htot
  · exact Or.inl hgrow
  · exact Or.inr ⟨hm, hm', by simp only [glcEff_R, Nat.add_zero]; omega⟩

private theorem scp_flip_TF {s s' : GLCState ListCounterMode TokL TokR}
    {rdL wrL rdR wrR k : ℕ} {peelR : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hbal : peelR = true →
      stackRecordBitLen specR s.R < stackRecordBitLen specR s'.R ∨
      glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.left) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, peelR, hL, hR, hrd, hwr,
    by simp, (fun h => by rw [hm, hm'] at h; cases h), by simp, ?_⟩,
    (fun _ _ => hdir), (fun h1 _ => by rw [hm] at h1; cases h1)⟩
  intro hp
  simp only [glcEff_R, Nat.zero_add, Nat.add_zero]
  rcases hbal hp with hgrow | htot
  · exact Or.inl hgrow
  · exact Or.inr ⟨hm, hm', by omega⟩

private theorem hu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (X : List (Tok × ℕ)) :
    CounterHalfUpdate spec X X 0 0 false :=
  Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem halfUpdate_drop_pushR0 (u : List (TokR × ℕ)) (n : ℕ) (rest : List (TokR × ℕ)) :
    ∃ wr, wr ≤ n ∧ CounterHalfUpdate specR (u ++ rest) (pushR0 n rest)
      (stackRecordBitLen specR u) wr false := by
  rcases halfUpdate_pushR0 n rest with ⟨wr, hwr, hu⟩
  cases n with
  | zero => exact ⟨0, le_rfl, hu_caseA specR u [] rest⟩
  | succ n =>
      cases rest with
      | nil =>
          exact ⟨0, by omega, by simpa [pushR0, List.append_nil, stackRecordBitLen] using hu_caseA specR u [] []⟩
      | cons r rs =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              exact ⟨n + 1, le_rfl, by
                simpa [pushR0, stackRecordBitLen, recLenR_R0] using
                  hu_caseA specR u [(.R0, n)] ((.R1, d) :: rs)⟩
          | R0 =>
              exact ⟨n + 1, le_rfl, Or.inr ⟨u, [], .R0, d, d + n + 1, rs, rfl, rfl, by decide,
                by simp [specR]; omega,
                by simp [stackRecordBitLen, specR]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩⟩

private theorem halfUpdate_drop_pushR1 (u : List (TokR × ℕ)) (n : ℕ) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (pushR1 n rest)
      (stackRecordBitLen specR u) n false := by
  cases n with
  | zero => exact hu_caseA specR u [] rest
  | succ n =>
      cases rest with
      | nil =>
          simpa [pushR1, List.append_nil, stackRecordBitLen, recLenR_R1] using
            hu_caseA specR u [(.R1, n)] []
      | cons r rs =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              simpa [pushR1, stackRecordBitLen, recLenR_R1] using
                hu_caseA specR u [(.R1, n)] ((.R0, d) :: rs)
          | R1 =>
              exact Or.inr ⟨u, [], .R1, d, d + n + 1, rs, rfl, rfl, by decide,
                by simp [specR]; omega,
                by simp [stackRecordBitLen, specR]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem halfUpdate_drop_pushR1_2_pushR0_1 (u : List (TokR × ℕ)) (rest : List (TokR × ℕ)) :
    ∃ wr, wr ≤ 3 ∧ CounterHalfUpdate specR (u ++ rest) (pushR1 2 (pushR0 1 rest))
      (stackRecordBitLen specR u) wr false := by
  cases rest with
  | nil =>
      exact ⟨2, by omega, by
        simpa [pushR0, pushR1, List.append_nil, stackRecordBitLen, recLenR_R1] using
          hu_caseA specR u [(.R1, 1)] []⟩
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          exact ⟨3, le_rfl, by
            simpa [pushR0, pushR1, stackRecordBitLen, recLenR_R1, recLenR_R0] using
              hu_caseA specR u [(.R1, 1), (.R0, 0)] ((.R1, d) :: rs)⟩
      | R0 =>
          exact ⟨3, le_rfl, Or.inr ⟨u, [(.R1, 1)], .R0, d, d + 1, rs, rfl, rfl, by decide,
            by simp [specR],
            by simp only [stackRecordBitLen, recLenR_R1]; simp [specR],
            by symm; simp only [decide_eq_false_iff_not]; omega⟩⟩

-- ============================================================================
-- Section 7: Exhaustive Step Soundness (`guarded_list_counter_step_sound`)
-- ============================================================================

private theorem step_mDL_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMacro ⟨.mDL, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mDL, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨.mDL, L, R⟩) k = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mDL, [], R⟩) 2 =
          some ((default : ListBlank (Fin 2)) {{0}}> ((1 : Fin 2) >> encCounterHalf specR R)) := by
        simp only [evalListCounterCfg, encL_nil]
        simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
          Tape.write, Tape.move, default_head, default_tail, ListBlank.head_cons,
          ListBlank.tail_cons, zero_cons_default_lb]
      have h3 : multiStep target_tm (evalListCounterCfg ⟨.mDL, [], R⟩) 3 =
          some (evalListCounterCfg ⟨.mAR, [(.L1, 0)], R⟩) := by
        refine ms_step_right hms ?_
        simp only [evalListCounterCfg, encL_L1_zero, encL_nil]
        simp only [step, target_tm, Option.map, Tape.write, Tape.move,
          ListBlank.head_cons, ListBlank.tail_cons]
      have hdir := dir_of_cfg_R hms (by rfl)
      exact ⟨by simp [validState, validL, hvR], 3,
        scp_flip_FT rfl rfl (by omega)
          (by simpa [stackRecordBitLen, recLenL_L1] using hu_caseA specL [] [(.L1, 0)] [])
          (hu_refl specR R) (by omega) (by omega) (by simp) hdir, h3⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          have hhuR := halfUpdate_pushR1 (2 * (d + 1)) R
          have hpas := hu_bitlen_eq_R hhuR
          refine ⟨by simp [validState, validL_tail hvL, validR_pushR1 (2 * (d + 1)) hvR],
            2 * (d + 1),
            scp_same_no_peel rfl (by omega)
              (by simpa [stackRecordBitLen, recLenL_L01] using hu_caseA specL [(.L01, d)] [] rest)
              hhuR (by omega) (by omega) (by simp only [modeIsRight, Bool.false_eq_true, ↓reduceIte]; omega), ?_⟩
          simp only [evalListCounterCfg, encL_L01, enc_pushR1]
          exact walk_DL_01 (d + 1) (encCounterHalf specL rest) (encCounterHalf specR R)
      | L1 =>
          cases d with
          | zero =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mDL, (.L1, 0) :: rest, R⟩) 0 =
                  some (((1 : Fin 2) >> encCounterHalf specL rest) <{{3}} encCounterHalf specR R) := by
                simp only [evalListCounterCfg, encL_L1_zero, ms_zero]
              have h1 : multiStep target_tm (evalListCounterCfg ⟨.mDL, (.L1, 0) :: rest, R⟩) 1 =
                  some (evalListCounterCfg ⟨.mFR, rest, R⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg]
                exact step_L_to_R (by rfl)
              have hdir := dir_of_cfg_L hms (by rfl)
              exact ⟨by simp [validState, validL_tail hvL, hvR], 1,
                scp_flip_FT rfl rfl (by omega)
                  (by simpa [stackRecordBitLen, recLenL_L1] using hu_caseA specL [(.L1, 0)] [] rest)
                  (hu_refl specR R) (by omega) (by omega) (by simp) hdir, h1⟩
          | succ d' =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hvt : validL ((.L1, d') :: rest) = true := by
                cases rest with | nil => rfl | cons _ _ => exact hvL
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mDL, (.L1, d' + 1) :: rest, R⟩) 0 =
                  some (((1 : Fin 2) >> encCounterHalf specL ((.L1, d') :: rest)) <{{3}}
                    encCounterHalf specR R) := by
                simp only [evalListCounterCfg, encL_L1_succ, ms_zero]
              have h1 : multiStep target_tm (evalListCounterCfg ⟨.mDL, (.L1, d' + 1) :: rest, R⟩) 1 =
                  some (evalListCounterCfg ⟨.mFR, (.L1, d') :: rest, R⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg]
                exact step_L_to_R (by rfl)
              have hdir := dir_of_cfg_L hms (by rfl)
              have huL : CounterHalfUpdate specL ((.L1, d' + 1) :: rest) ((.L1, d') :: rest) 1 0
                  (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
                Or.inr ⟨[], [], .L1, d' + 1, d', rest, rfl, rfl, by decide,
                  by simp [stackRecordBitLen, specL], by simp [stackRecordBitLen, specL], rfl⟩
              refine ⟨by simp [validState, hvt, hvR], 1,
                scp_flip_FT rfl rfl (by omega) huL (hu_refl specR R)
                  (by omega) (by omega) ?_ hdir, h1⟩
              intro _
              right
              simp only [glcEff_mDL, glcEff_mFR, stackRecordBitLen, recLenL_L1]
              omega

private theorem step_mFR_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMacro ⟨.mFR, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mFR, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨.mFR, L, R⟩) k = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, []⟩) 5 =
          some (((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
            ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
        simp only [evalListCounterCfg, encR_nil]
        simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
          Tape.write, Tape.move, ListBlank.append, default_head, default_tail,
          ListBlank.head_cons, ListBlank.tail_cons]
      have h6 : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, []⟩) 6 =
          some (evalListCounterCfg ⟨.mDL, L, [(.R1, 3)]⟩) := by
        refine ms_step_right hms ?_
        simp only [evalListCounterCfg, encR_R1_succ, encR_R1_zero, encR_nil]
        simp only [step, target_tm, Option.map, Tape.write, Tape.move,
          ListBlank.head_cons, ListBlank.tail_cons]
      have hdir := dir_of_cfg_L hms (by rfl)
      exact ⟨by simp [validState, hvL, validR], 6,
        scp_flip_TF rfl rfl (by omega) (hu_refl specL L)
          (by simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specR [] [(.R1, 3)] [])
          (by omega) (by omega) (by simp) hdir, h6⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          cases d with
          | zero =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R1, 0) :: rest⟩) 1 =
                  some (((1 : Fin 2) >> encCounterHalf specL L) <{{2}}
                    ((0 : Fin 2) >> encCounterHalf specR rest)) := by
                simp only [evalListCounterCfg, encR_R1_zero]
                simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                  Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
              have h2 : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R1, 0) :: rest⟩) 2 =
                  some (evalListCounterCfg ⟨.mDL, L, pushR0 2 rest⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg, enc_pushR0]
                simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                  ListBlank.head_cons, ListBlank.tail_cons]; rfl
              have hdir := dir_of_cfg_L hms (by rfl)
              rcases halfUpdate_drop_pushR0 [(.R1, 0)] 2 rest with ⟨wrR, hwrR, huR⟩
              simp only [stackRecordBitLen, recLenR_R1, Nat.add_zero] at huR
              exact ⟨by simp [validState, hvL, validR_pushR0 2 (validR_tail hvR)], 2,
                scp_flip_TF rfl rfl (by omega) (hu_refl specL L) huR
                  (by omega) (by omega) (by simp) hdir, h2⟩
          | succ d' =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hvt : validR ((.R1, d') :: rest) = true := by
                cases rest with | nil => rfl | cons _ _ => exact hvR
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R1, d' + 1) :: rest⟩) 1 =
                  some (((1 : Fin 2) >> encCounterHalf specL L) <{{2}}
                    ((0 : Fin 2) >> encCounterHalf specR ((.R1, d') :: rest))) := by
                simp only [evalListCounterCfg, encR_R1_succ]
                simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                  Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
              have h2 : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R1, d' + 1) :: rest⟩) 2 =
                  some (evalListCounterCfg ⟨.mDL, L, (.R0, 1) :: (.R1, d') :: rest⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero]
                simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                  ListBlank.head_cons, ListBlank.tail_cons]
              have hdir := dir_of_cfg_L hms (by rfl)
              have huR : CounterHalfUpdate specR ((.R1, d' + 1) :: rest)
                  ((.R0, 1) :: (.R1, d') :: rest) 1 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
                Or.inr ⟨[], [(.R0, 1)], .R1, d' + 1, d', rest, rfl, rfl, by decide,
                  by simp [stackRecordBitLen, specR],
                  by simp only [stackRecordBitLen, recLenR_R0]; simp [specR], rfl⟩
              refine ⟨by simp [validState, hvL, validR, hvt], 2,
                scp_flip_TF rfl rfl (by omega) (hu_refl specL L) huR
                  (by omega) (by omega) ?_ hdir, h2⟩
              intro _; left
              simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
      | R0 =>
          match d with
          | 0 =>
              rcases validR_R0_head hvR with ⟨r1, rest2, hrest⟩
              subst hrest
              cases r1 with
              | zero =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 0) :: (.R1, 0) :: rest2⟩) 3 =
                      some (((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
                        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest2)) := by
                    simp only [evalListCounterCfg, encR_R0_zero, encR_R1_zero]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
                  have h4 : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 0) :: (.R1, 0) :: rest2⟩) 4 =
                      some (evalListCounterCfg ⟨.mDL, L, pushR1 2 (pushR0 1 rest2)⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushR1, enc_pushR0]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]; rfl
                  have hdir := dir_of_cfg_L hms (by rfl)
                  rcases halfUpdate_drop_pushR1_2_pushR0_1 [(.R0, 0), (.R1, 0)] rest2 with ⟨wrR, hwrR, huR⟩
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1, Nat.add_zero] at huR
                  exact ⟨by simp [validState, hvL, validR_pushR1 2 (validR_pushR0 1 (validR_tail (validR_tail hvR)))],
                    4, scp_flip_TF rfl rfl (by omega) (hu_refl specL L) huR
                      (by omega) (by omega) (by simp) hdir, h4⟩
              | succ r1' =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hvt : validR ((.R1, r1') :: rest2) = true := by
                    have hv2 := validR_tail hvR
                    cases rest2 with | nil => rfl | cons _ _ => exact hv2
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 0) :: (.R1, r1' + 1) :: rest2⟩) 3 =
                      some (((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
                        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R1, r1') :: rest2))) := by
                    simp only [evalListCounterCfg, encR_R0_zero, encR_R1_succ]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
                  have h4 : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 0) :: (.R1, r1' + 1) :: rest2⟩) 4 =
                      some (evalListCounterCfg ⟨.mDL, L, (.R1, 1) :: (.R0, 0) :: (.R1, r1') :: rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, encR_R1_succ, encR_R1_zero, encR_R0_zero]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_L hms (by rfl)
                  have huR : CounterHalfUpdate specR ((.R0, 0) :: (.R1, r1' + 1) :: rest2)
                      ((.R1, 1) :: (.R0, 0) :: (.R1, r1') :: rest2) 2 3 (decide (r1' < r1' + 1 ∧ 2 ≤ r1' + 1)) :=
                    Or.inr ⟨[(.R0, 0)], [(.R1, 1), (.R0, 0)], .R1, r1' + 1, r1', rest2, rfl, rfl, by decide,
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR],
                      by simp only [stackRecordBitLen, recLenR_R1, recLenR_R0]; simp [specR], rfl⟩
                  refine ⟨by simp [validState, hvL, validR, hvt], 4,
                    scp_flip_TF rfl rfl (by omega) (hu_refl specL L) huR
                      (by omega) (by omega) ?_ hdir, h4⟩
                  intro _; left
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
          | 1 =>
              rcases validR_R0_head hvR with ⟨r1, rest2, hrest⟩
              subst hrest
              match r1 with
              | 0 =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have huL := halfUpdate_pushL1_pushL01_1 L
                  have hpasL : glcEffCushionLen (modePfxL .mFR) L + stackRecordBitLen specL L ≤
                      glcEffCushionLen (modePfxL .mFR) (pushL1 1 (pushL01 1 L)) +
                        stackRecordBitLen specL (pushL1 1 (pushL01 1 L)) := by
                    rw [glcEff_mFR, glcEff_mFR, bitlen_pushL1, bitlen_pushL01]; omega
                  refine ⟨by simp [validState, validL_pushL1 1 (validL_pushL01 1 hvL),
                      validR_tail (validR_tail hvR)], 3,
                    scp_same_no_peel rfl (by omega) huL
                      (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R1] using
                        hu_caseA specR [(.R0, 1), (.R1, 0)] [] rest2)
                      (by omega) (by omega) (by dsimp only [modeIsRight]; exact hpasL), ?_⟩
                  simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero, encR_R1_zero,
                    enc_pushL1, enc_pushL01]
                  simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                    Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
                  rfl
              | 1 =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 1) :: (.R1, 1) :: rest2⟩) 4 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                        encCounterHalf specL L) <{{2}} ((0 : Fin 2) >> encCounterHalf specR rest2)) := by
                    simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero, encR_R1_succ, encR_R1_zero]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
                  have h5 : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 1) :: (.R1, 1) :: rest2⟩) 5 =
                      some (evalListCounterCfg ⟨.mDL, pushL1 1 (pushL01 1 L), pushR0 2 rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushL1, enc_pushL01, enc_pushR0, lb_pow_1_succ, lb_pow_01_succ, lb_pow_0_succ, list_pow_zero, ListBlank.append]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_L hms (by rfl)
                  rcases halfUpdate_drop_pushR0 [(.R0, 1), (.R1, 1)] 2 rest2 with ⟨wrR, hwrR, huR⟩
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1, Nat.add_zero] at huR
                  exact ⟨by simp [validState, validL_pushL1 1 (validL_pushL01 1 hvL),
                      validR_pushR0 2 (validR_tail (validR_tail hvR))], 5,
                    scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1_pushL01_1 L) huR
                      (by omega) (by omega) (by simp) hdir, h5⟩
              | r1' + 2 =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hvt : validR ((.R1, r1') :: rest2) = true := by
                    have hv2 := validR_tail hvR
                    cases rest2 with | nil => rfl | cons _ _ => exact hv2
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 1) :: (.R1, r1' + 2) :: rest2⟩) 4 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                        encCounterHalf specL L) <{{2}}
                        ((0 : Fin 2) >> encCounterHalf specR ((.R1, r1') :: rest2))) := by
                    simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero]
                    rw [encR_R1_succ, encR_R1_succ]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
                  have h5 : multiStep target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R0, 1) :: (.R1, r1' + 2) :: rest2⟩) 5 =
                      some (evalListCounterCfg ⟨.mDL, pushL1 1 (pushL01 1 L),
                        (.R0, 1) :: (.R1, r1') :: rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushL1, enc_pushL01, encR_R0_succ, encR_R0_zero, lb_pow_1_succ, lb_pow_01_succ, list_pow_zero, ListBlank.append]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_L hms (by rfl)
                  have huR : CounterHalfUpdate specR ((.R0, 1) :: (.R1, r1' + 2) :: rest2)
                      ((.R0, 1) :: (.R1, r1') :: rest2) 4 2 true :=
                    Or.inr ⟨[(.R0, 1)], [(.R0, 1)], .R1, r1' + 2, r1', rest2, rfl, rfl, by decide,
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR],
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR],
                      by symm; simp only [decide_eq_true_eq]; omega⟩
                  refine ⟨by simp [validState, validL_pushL1 1 (validL_pushL01 1 hvL), validR, hvt], 5,
                    scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1_pushL01_1 L) huR
                      (by omega) (by omega) ?_ hdir, h5⟩
                  intro _; right
                  rw [glcEff_mFR, glcEff_mDL, bitlen_pushL1, bitlen_pushL01]
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
          | 2 =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R0, 2) :: rest⟩) 5 =
                  some (((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
                    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest)) := by
                simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero]
                simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                  Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
              have h6 : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R0, 2) :: rest⟩) 6 =
                  some (evalListCounterCfg ⟨.mDL, L, pushR1 4 rest⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg, enc_pushR1]
                simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                  ListBlank.head_cons, ListBlank.tail_cons]; rfl
              have hdir := dir_of_cfg_L hms (by rfl)
              have huR := halfUpdate_drop_pushR1 [(.R0, 2)] 4 rest
              simp only [stackRecordBitLen, recLenR_R0, Nat.add_zero] at huR
              exact ⟨by simp [validState, hvL, validR_pushR1 4 (validR_tail hvR)], 6,
                scp_flip_TF rfl rfl (by omega) (hu_refl specL L) huR
                  (by omega) (by omega) (by simp) hdir, h6⟩
          | d' + 3 =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hvt : validR ((.R0, d') :: rest) = true := by
                cases rest with | nil => simp [validR] at hvR | cons _ _ => exact hvR
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R0, d' + 3) :: rest⟩) 5 =
                  some (((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
                    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                      encCounterHalf specR ((.R0, d') :: rest))) := by
                simp only [evalListCounterCfg]
                rw [encR_R0_succ, encR_R0_succ, encR_R0_succ]
                simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                  Tape.write, Tape.move, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
              have h6 : multiStep target_tm (evalListCounterCfg ⟨.mFR, L, (.R0, d' + 3) :: rest⟩) 6 =
                  some (evalListCounterCfg ⟨.mDL, L, (.R1, 3) :: (.R0, d') :: rest⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg, encR_R1_succ, encR_R1_zero]
                simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                  ListBlank.head_cons, ListBlank.tail_cons]
              have hdir := dir_of_cfg_L hms (by rfl)
              have huR : CounterHalfUpdate specR ((.R0, d' + 3) :: rest)
                  ((.R1, 3) :: (.R0, d') :: rest) 3 4 true :=
                Or.inr ⟨[], [(.R1, 3)], .R0, d' + 3, d', rest, rfl, rfl, by decide,
                  by simp [stackRecordBitLen, specR],
                  by simp only [stackRecordBitLen, recLenR_R1]; simp [specR],
                  by symm; simp only [decide_eq_true_eq]; omega⟩
              refine ⟨by simp [validState, hvL, validR, hvt], 6,
                scp_flip_TF rfl rfl (by omega) (hu_refl specL L) huR
                  (by omega) (by omega) ?_ hdir, h6⟩
              intro _; left
              simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega

private theorem step_mAR_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMacro ⟨.mAR, L, R⟩ = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mAR, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨.mAR, L, R⟩) k = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mAR, L, []⟩) 4 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{4}}
            ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
        simp only [evalListCounterCfg, encR_nil]
        simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
          Tape.write, Tape.move, default_head, default_tail,
          ListBlank.head_cons, ListBlank.tail_cons]
      have h5 : multiStep target_tm (evalListCounterCfg ⟨.mAR, L, []⟩) 5 =
          some (evalListCounterCfg ⟨.mDL, pushL1 2 L, [(.R1, 1)]⟩) := by
        refine ms_step_right hms ?_
        simp only [evalListCounterCfg, enc_pushL1, encR_R1_succ, encR_R1_zero, encR_nil, lb_pow_1_succ, list_pow_zero, ListBlank.append]
        simp only [step, target_tm, Option.map, Tape.write, Tape.move,
          ListBlank.head_cons, ListBlank.tail_cons]
      have hdir := dir_of_cfg_L hms (by rfl)
      exact ⟨by simp [validState, validL_pushL1 2 hvL, validR], 5,
        scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 2 L)
          (by simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specR [] [(.R1, 1)] [])
          (by omega) (by omega) (by simp) hdir, h5⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          have hpasL : glcEffCushionLen (modePfxL .mAR) L + stackRecordBitLen specL L ≤
              glcEffCushionLen (modePfxL .mAR) (pushL1 (d + 1) L) +
                stackRecordBitLen specL (pushL1 (d + 1) L) := by
            rw [glcEff_mAR, bitlen_pushL1]; omega
          refine ⟨by simp [validState, validL_pushL1 (d + 1) hvL, validR_tail hvR], d + 1,
            scp_same_no_peel rfl (by omega) (halfUpdate_pushL1 (d + 1) L)
              (by simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specR [(.R1, d)] [] rest)
              (by omega) (by omega) (by dsimp only [modeIsRight]; exact hpasL), ?_⟩
          simp only [evalListCounterCfg, encR_R1, enc_pushL1]
          exact walk_AR_1 (d + 1) (encCounterHalf specL L) (encCounterHalf specR rest)
      | R0 =>
          match d with
          | 0 => simp [stepMacro] at hs
          | 1 =>
              rcases validR_R0_head hvR with ⟨r1, rest2, hrest⟩
              subst hrest
              cases r1 with
              | zero =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 1) :: (.R1, 0) :: rest2⟩) 2 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) {{2}}>
                        ((1 : Fin 2) >> encCounterHalf specR rest2)) := by
                    simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero, encR_R1_zero]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
                  have h3 : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 1) :: (.R1, 0) :: rest2⟩) 3 =
                      some (evalListCounterCfg ⟨.mDL, pushL1 2 L, pushR0 1 rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushL1, enc_pushR0, lb_pow_1_succ, lb_pow_0_succ, list_pow_zero, ListBlank.append]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_R hms (by rfl)
                  rcases halfUpdate_drop_pushR0 [(.R0, 1), (.R1, 0)] 1 rest2 with ⟨wrR, hwrR, huR⟩
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1, Nat.add_zero] at huR
                  exact ⟨by simp [validState, validL_pushL1 2 hvL,
                      validR_pushR0 1 (validR_tail (validR_tail hvR))], 3,
                    scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 2 L) huR
                      (by omega) (by omega) (by simp) hdir, h3⟩
              | succ r1' =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hvt : validR ((.R1, r1') :: rest2) = true := by
                    have hv2 := validR_tail hvR
                    cases rest2 with | nil => rfl | cons _ _ => exact hv2
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 1) :: (.R1, r1' + 1) :: rest2⟩) 2 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) {{2}}>
                        ((1 : Fin 2) >> encCounterHalf specR ((.R1, r1') :: rest2))) := by
                    simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero, encR_R1_succ]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
                  have h3 : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 1) :: (.R1, r1' + 1) :: rest2⟩) 3 =
                      some (evalListCounterCfg ⟨.mDL, pushL1 2 L, (.R0, 0) :: (.R1, r1') :: rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushL1, encR_R0_zero, lb_pow_1_succ, list_pow_zero, ListBlank.append]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_R hms (by rfl)
                  have huR : CounterHalfUpdate specR ((.R0, 1) :: (.R1, r1' + 1) :: rest2)
                      ((.R0, 0) :: (.R1, r1') :: rest2) 3 1 (decide (r1' < r1' + 1 ∧ 2 ≤ r1' + 1)) :=
                    Or.inr ⟨[(.R0, 1)], [(.R0, 0)], .R1, r1' + 1, r1', rest2, rfl, rfl, by decide,
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR],
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR], rfl⟩
                  refine ⟨by simp [validState, validL_pushL1 2 hvL, validR, hvt], 3,
                    scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 2 L) huR
                      (by omega) (by omega) ?_ hdir, h3⟩
                  intro _; right
                  rw [glcEff_mAR, glcEff_mDL, bitlen_pushL1]
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
          | 2 =>
              rcases validR_R0_head hvR with ⟨r1, rest2, hrest⟩
              subst hrest
              match r1 with
              | 0 =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hpasL : glcEffCushionLen (modePfxL .mAR) L + stackRecordBitLen specL L ≤
                      glcEffCushionLen (modePfxL .mFR) (pushL1 3 L) +
                        stackRecordBitLen specL (pushL1 3 L) := by
                    rw [glcEff_mAR, glcEff_mFR, bitlen_pushL1]; omega
                  refine ⟨by simp [validState, validL_pushL1 3 hvL,
                      validR_tail (validR_tail hvR)], 4,
                    scp_same_no_peel rfl (by omega) (halfUpdate_pushL1 3 L)
                      (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R1] using
                        hu_caseA specR [(.R0, 2), (.R1, 0)] [] rest2)
                      (by omega) (by omega) (by dsimp only [modeIsRight]; exact hpasL), ?_⟩
                  simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero, encR_R1_zero, enc_pushL1]
                  simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                    Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]; rfl
              | 1 =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 2) :: (.R1, 1) :: rest2⟩) 5 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                        encCounterHalf specL L) <{{2}} ((0 : Fin 2) >> encCounterHalf specR rest2)) := by
                    simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero, encR_R1_succ, encR_R1_zero]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
                  have h6 : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 2) :: (.R1, 1) :: rest2⟩) 6 =
                      some (evalListCounterCfg ⟨.mDL, pushL1 3 L, pushR0 2 rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushL1, enc_pushR0, lb_pow_1_succ, lb_pow_0_succ, list_pow_zero, ListBlank.append]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_L hms (by rfl)
                  rcases halfUpdate_drop_pushR0 [(.R0, 2), (.R1, 1)] 2 rest2 with ⟨wrR, hwrR, huR⟩
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1, Nat.add_zero] at huR
                  exact ⟨by simp [validState, validL_pushL1 3 hvL,
                      validR_pushR0 2 (validR_tail (validR_tail hvR))], 6,
                    scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 3 L) huR
                      (by omega) (by omega) (by simp) hdir, h6⟩
              | r1' + 2 =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  have hvt : validR ((.R1, r1') :: rest2) = true := by
                    have hv2 := validR_tail hvR
                    cases rest2 with | nil => rfl | cons _ _ => exact hv2
                  have hms : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 2) :: (.R1, r1' + 2) :: rest2⟩) 5 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                        encCounterHalf specL L) <{{2}}
                        ((0 : Fin 2) >> encCounterHalf specR ((.R1, r1') :: rest2))) := by
                    simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero]
                    rw [encR_R1_succ, encR_R1_succ]
                    simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                      Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
                  have h6 : multiStep target_tm
                      (evalListCounterCfg ⟨.mAR, L, (.R0, 2) :: (.R1, r1' + 2) :: rest2⟩) 6 =
                      some (evalListCounterCfg ⟨.mDL, pushL1 3 L, (.R0, 1) :: (.R1, r1') :: rest2⟩) := by
                    refine ms_step_right hms ?_
                    simp only [evalListCounterCfg, enc_pushL1, encR_R0_succ, encR_R0_zero, lb_pow_1_succ, list_pow_zero, ListBlank.append]
                    simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                      ListBlank.head_cons, ListBlank.tail_cons]
                  have hdir := dir_of_cfg_L hms (by rfl)
                  have huR : CounterHalfUpdate specR ((.R0, 2) :: (.R1, r1' + 2) :: rest2)
                      ((.R0, 1) :: (.R1, r1') :: rest2) 5 2 true :=
                    Or.inr ⟨[(.R0, 2)], [(.R0, 1)], .R1, r1' + 2, r1', rest2, rfl, rfl, by decide,
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR],
                      by simp only [stackRecordBitLen, recLenR_R0]; simp [specR],
                      by symm; simp only [decide_eq_true_eq]; omega⟩
                  refine ⟨by simp [validState, validL_pushL1 3 hvL, validR, hvt], 6,
                    scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 3 L) huR
                      (by omega) (by omega) ?_ hdir, h6⟩
                  intro _; right
                  rw [glcEff_mAR, glcEff_mDL, bitlen_pushL1]
                  simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
          | 3 =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mAR, L, (.R0, 3) :: rest⟩) 4 =
                  some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{4}}
                    ((1 : Fin 2) >> encCounterHalf specR rest)) := by
                simp only [evalListCounterCfg, encR_R0_succ, encR_R0_zero]
                simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                  Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
              have h5 : multiStep target_tm (evalListCounterCfg ⟨.mAR, L, (.R0, 3) :: rest⟩) 5 =
                  some (evalListCounterCfg ⟨.mDL, pushL1 2 L, pushR1 2 rest⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg, enc_pushL1, enc_pushR1, lb_pow_1_succ, list_pow_zero, ListBlank.append]
                simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                  ListBlank.head_cons, ListBlank.tail_cons]
              have hdir := dir_of_cfg_L hms (by rfl)
              have huR := halfUpdate_drop_pushR1 [(.R0, 3)] 2 rest
              simp only [stackRecordBitLen, recLenR_R0, Nat.add_zero] at huR
              exact ⟨by simp [validState, validL_pushL1 2 hvL, validR_pushR1 2 (validR_tail hvR)], 5,
                scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 2 L) huR
                  (by omega) (by omega) (by simp) hdir, h5⟩
          | d' + 4 =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              have hvt : validR ((.R0, d') :: rest) = true := by
                cases rest with | nil => simp [validR] at hvR | cons _ _ => exact hvR
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mAR, L, (.R0, d' + 4) :: rest⟩) 4 =
                  some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) <{{4}}
                    ((1 : Fin 2) >> encCounterHalf specR ((.R0, d') :: rest))) := by
                simp only [evalListCounterCfg]
                rw [encR_R0_succ, encR_R0_succ, encR_R0_succ, encR_R0_succ]
                simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                  Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
              have h5 : multiStep target_tm (evalListCounterCfg ⟨.mAR, L, (.R0, d' + 4) :: rest⟩) 5 =
                  some (evalListCounterCfg ⟨.mDL, pushL1 2 L, (.R1, 1) :: (.R0, d') :: rest⟩) := by
                refine ms_step_right hms ?_
                simp only [evalListCounterCfg, enc_pushL1, encR_R1_succ, encR_R1_zero, lb_pow_1_succ, list_pow_zero, ListBlank.append]
                simp only [step, target_tm, Option.map, Tape.write, Tape.move,
                  ListBlank.head_cons, ListBlank.tail_cons]
              have hdir := dir_of_cfg_L hms (by rfl)
              have huR : CounterHalfUpdate specR ((.R0, d' + 4) :: rest)
                  ((.R1, 1) :: (.R0, d') :: rest) 4 2 true :=
                Or.inr ⟨[], [(.R1, 1)], .R0, d' + 4, d', rest, rfl, rfl, by decide,
                  by simp [stackRecordBitLen, specR],
                  by simp only [stackRecordBitLen, recLenR_R1]; simp [specR],
                  by symm; simp only [decide_eq_true_eq]; omega⟩
              refine ⟨by simp [validState, validL_pushL1 2 hvL, validR, hvt], 5,
                scp_flip_TF rfl rfl (by omega) (halfUpdate_pushL1 2 L) huR
                  (by omega) (by omega) ?_ hdir, h5⟩
              intro _; right
              rw [glcEff_mAR, glcEff_mDL, bitlen_pushL1]
              simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega

theorem guarded_list_counter_step_sound :
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧ ∃ k_step,
        StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  intro s s' hv hs
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  cases m with
  | mDL => exact step_mDL_sound L R hv.1 hv.2 hs
  | mFR => exact step_mFR_sound L R hv.1 hv.2 hs
  | mAR => exact step_mAR_sound L R hv.1 hv.2 hs

-- ============================================================================
-- Section 8: Bounded Halting Branch Fidelity (`k_halt = 1 ≤ 64`, `GLC-1`)
-- ============================================================================

theorem guarded_list_counter_halt_sound :
    ∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
        (step target_tm cfg_h).isNone := by
  intro s hv hn
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  cases m with
  | mDL =>
      cases L with
      | nil => simp [sys, stepMacro] at hn
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t <;> cases d <;> simp [sys, stepMacro] at hn
  | mFR =>
      cases R with
      | nil => simp [sys, stepMacro] at hn
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => cases d <;> simp [sys, stepMacro] at hn
          | R0 =>
              match d with
              | 0 =>
                  rcases validR_R0_head hv.2 with ⟨r1, rest2, hrest⟩
                  subst hrest; cases r1 <;> simp [sys, stepMacro] at hn
              | 1 =>
                  rcases validR_R0_head hv.2 with ⟨r1, rest2, hrest⟩
                  subst hrest
                  match r1 with
                  | 0 => simp [sys, stepMacro] at hn
                  | 1 => simp [sys, stepMacro] at hn
                  | _ + 2 => simp [sys, stepMacro] at hn
              | 2 => simp [sys, stepMacro] at hn
              | _ + 3 => simp [sys, stepMacro] at hn
  | mAR =>
      cases R with
      | nil => simp [sys, stepMacro] at hn
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp [sys, stepMacro] at hn
          | R0 =>
              match d with
              | 0 =>
                  rcases validR_R0_head hv.2 with ⟨r1, rest2, hrest⟩
                  subst hrest
                  refine ⟨1, ⟨some 1, ⟨1, (1 : Fin 2) >> encCounterHalf specL L,
                    ((([1] : List (Fin 2)) ^ r1) +> encCounterHalf specR rest2)⟩⟩,
                    by omega, ?_, by simp [step, target_tm]⟩
                  simp only [evalListCounterCfg, encR_R0_zero, encR_R1, lb_pow_1_succ]
                  simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
                    Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
              | 1 =>
                  rcases validR_R0_head hv.2 with ⟨r1, rest2, hrest⟩
                  subst hrest; cases r1 <;> simp [sys, stepMacro] at hn
              | 2 =>
                  rcases validR_R0_head hv.2 with ⟨r1, rest2, hrest⟩
                  subst hrest
                  match r1 with
                  | 0 => simp [sys, stepMacro] at hn
                  | 1 => simp [sys, stepMacro] at hn
                  | _ + 2 => simp [sys, stepMacro] at hn
              | 3 => simp [sys, stepMacro] at hn
              | _ + 4 => simp [sys, stepMacro] at hn

-- ============================================================================
-- Section 9: Entry, Modes Visited, Orbit Witnesses, Unbounded Depth & Audit
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨5, by omega, ?_⟩
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) = ⟨some 0, ⟨0, default, default⟩⟩ := rfl
  rw [hinit]
  simp only [sys, startState, evalListCounterCfg, encL_L1_succ, encL_L1_zero, encL_nil,
    encR_R1_succ, encR_R1_zero, encR_nil]
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
    Tape.write, Tape.move, default_head, default_tail, ListBlank.head_cons,
    ListBlank.tail_cons]

theorem orbit_modes_visited :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mDL => exact ⟨0, startState, by omega, rfl, rfl⟩
  | mFR => exact ⟨1, ⟨.mFR, [(.L1, 0)], [(.R1, 1)]⟩, by omega, rfl, rfl⟩
  | mAR =>
      exact ⟨9, ⟨.mAR, [(.L1, 0)], [(.R1, 1), (.R0, 1), (.R1, 2)]⟩,
        by omega, by decide +kernel, rfl⟩

def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  decide (2 ≤ s.L.length) && s.L.any (fun r => decide (12 ≤ recordBitLen specL r))

private theorem orbit_nd_check :
    (iterGuardedMacro sys.stepMacro 235 sys.start).map pred_nd = some true := by
  decide +kernel

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro sys.stepMacro 235 sys.start with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [Option.map_some, Option.some.injEq, pred_nd, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, r, hr, hbit⟩
      exact ⟨235, s, by omega, hiter, hlen, r, hr, hbit⟩

def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  decide (3 ≤ s.L.length + s.R.length) &&
    (s.L.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specL.stride r.1 * (specL.body r.1).length)) ||
     s.R.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specR.stride r.1 * (specR.body r.1).length)))

private theorem orbit_grow_check :
    (iterGuardedMacro sys.stepMacro 68 sys.start).map pred_grow = some true := by
  decide +kernel

theorem orbit_grow_witness :
    ∃ n_grow s_grow, n_grow ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro sys.stepMacro 68 sys.start with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [Option.map_some, Option.some.injEq, pred_grow, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, hL | hR⟩
      · rcases hL with ⟨r, hr, h2, hb⟩
        exact ⟨68, s, by omega, hiter, hlen, Or.inl ⟨r, hr, h2, hb⟩⟩
      · rcases hR with ⟨r, hr, h2, hb⟩
        exact ⟨68, s, by omega, hiter, hlen, Or.inr ⟨r, hr, h2, hb⟩⟩

def s_sw_447 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.L01, 5), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 3)],
         [(.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1)]⟩

private theorem orbit_sw_iter :
    iterGuardedMacro sys.stepMacro 447 sys.start = some s_sw_447 := by
  decide +kernel

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  refine ⟨447, s_sw_447,
    ⟨.mDL, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 3)],
           pushR1 12 [(.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1)]⟩,
    12, by omega, orbit_sw_iter, rfl, by omega, ?_, ?_⟩
  · simp only [s_sw_447, evalListCounterCfg, encL_L01, enc_pushR1]
    exact walk_DL_01 6
      (encCounterHalf specL [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 3)])
      (encCounterHalf specR [(.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1)])
  · refine Or.inl ⟨⟨(.L01, 5), [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 3)], rfl,
      Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [s_sw_447, sys, topRecordBitLen, recLenL_L01]

def altRepL (D : ℕ) : List (TokL × ℕ) :=
  (List.replicate D [(TokL.L1, 0), (TokL.L01, 0)]).flatten

def s_depth (D : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, altRepL D, []⟩

private theorem validL_alt_rep (D : ℕ) : validL (altRepL D) = true := by
  induction D with
  | zero => rfl
  | succ D ih =>
      cases D with
      | zero => rfl
      | succ D' =>
          have heq : altRepL (D' + 2) =
              (TokL.L1, 0) :: (TokL.L01, 0) :: (TokL.L1, 0) :: (TokL.L01, 0) :: altRepL D' := rfl
          have heq2 : altRepL (D' + 1) = (TokL.L1, 0) :: (TokL.L01, 0) :: altRepL D' := rfl
          rw [heq]
          rw [heq2] at ih
          change (decide (TokL.L1 ≠ TokL.L01) && (decide (TokL.L01 ≠ TokL.L1) &&
            validL ((TokL.L1, 0) :: (TokL.L01, 0) :: altRepL D'))) = true
          rw [ih]; rfl

private theorem length_alt_rep (D : ℕ) : (altRepL D).length = 2 * D := by
  induction D with
  | zero => rfl
  | succ D ih =>
      have heq : altRepL (D + 1) = (TokL.L1, 0) :: (TokL.L01, 0) :: altRepL D := rfl
      rw [heq]; simp only [List.length_cons, ih]; omega

theorem unbounded_valid_depth :
    ∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  intro D
  refine ⟨s_depth D, ?_, ?_⟩
  · simp [sys, s_depth, validState, validR, validL_alt_rep]
  · simp [s_depth, length_alt_rep]; omega

def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.L01, n)], []⟩

theorem parametric_sweep_family :
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (sf n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (sf n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨
           (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R)) := by
  refine ⟨s_fam, fun n => ⟨rfl, ⟨.mDL, [], pushR1 (2 * (n + 1)) []⟩, 2 * (n + 1), rfl, by omega, ?_, ?_⟩⟩
  · simp only [s_fam, evalListCounterCfg, encL_L01, encL_nil, enc_pushR1, encR_nil]
    exact walk_DL_01 (n + 1) default default
  · refine Or.inl ⟨⟨(.L01, n), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [s_fam, sys, topRecordBitLen, recLenL_L01]; omega

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mDL, .mAR, .mFR], by decide, by decide, by decide, fun m => by cases m <;> decide⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L01, .L1], [.R0, .R1], by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide, fun t => by cases t <;> decide⟩

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

theorem audit_modes_oriented :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mDL => exact ⟨by decide, by decide, 3, fun _ _ => rfl⟩
  | mAR => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩
  | mFR => exact ⟨by decide, by decide, 5, fun _ _ => rfl⟩

private theorem merged_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specL] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      have hne := validL_ne_head hv
      refine ⟨fun h => by simp [specL] at h, fun h => by simp [specL] at h, ?_, ?_,
        merged_of_validL (validL_tail hv)⟩
      · intro ⟨_, _, _, _, _, hbody⟩
        cases t₁ <;> cases t₂
        · exact hne rfl
        · simp [specL] at hbody
        · simp [specL] at hbody
        · exact hne rfl
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hcomm, _⟩
            cases t₁ <;> cases t₂
            · exact hne rfl
            · simp [specL] at hcomm
            · simp [specL] at hcomm
            · exact hne rfl

private theorem merged_of_validR : ∀ {R : List (TokR × ℕ)},
    validR R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specR] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      have hne := validR_ne_head hv
      refine ⟨fun h => by simp [specR] at h, fun h => by simp [specR] at h, ?_, ?_,
        merged_of_validR (validR_tail hv)⟩
      · intro ⟨_, _, _, _, _, hbody⟩
        cases t₁ <;> cases t₂
        · exact hne rfl
        · simp [specR] at hbody
        · simp [specR] at hbody
        · exact hne rfl
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hcomm, _⟩
            cases t₁ <;> cases t₂
            · exact hne rfl
            · simp [specR] at hcomm
            · simp [specR] at hcomm
            · exact hne rfl

private theorem anchored_of_validL : ∀ {L : List (TokL × ℕ)},
    AnchoredCounterSide specL L
  | [] => trivial
  | [(.L01, d)] => ⟨1, by simp [evalCounterRecord, specL, list_pow_succ_left], by decide⟩
  | [(.L1, d)] => ⟨1, by simp [evalCounterRecord, specL, list_pow_succ_left], by decide⟩
  | _ :: r₂ :: rest => anchored_of_validL (L := r₂ :: rest)

private theorem anchored_of_validR : ∀ {R : List (TokR × ℕ)},
    validR R = true → AnchoredCounterSide specR R
  | [], _ => trivial
  | [(.R0, _)], hv => by simp [validR] at hv
  | [(.R1, d)], _ => ⟨1, by simp [evalCounterRecord, specR, list_pow_succ_left], by decide⟩
  | _ :: r₂ :: rest, hv => anchored_of_validR (R := r₂ :: rest) (validR_tail hv)

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨merged_of_validL hv.1, merged_of_validR hv.2, anchored_of_validL, anchored_of_validR hv.2⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ h => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg] at h

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm := by
  refine ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks, audit_specL, audit_specR, audit_modes_oriented,
    audit_canonical, evalListCounterCfg_inj,
    Or.inl ⟨left_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide,
    by decide,
    init_reaches_guarded_list_counter_system,
    orbit_modes_visited,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.PriorGuarded
