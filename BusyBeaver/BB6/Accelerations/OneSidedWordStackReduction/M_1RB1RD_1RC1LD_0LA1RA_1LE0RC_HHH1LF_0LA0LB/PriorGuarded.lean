/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import Mathlib.Tactic.Ring

/-!
# Busy Beaver Machine `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1200000

/-! ### 1. Pure Machine-Independent Guarded List-Counter System (`sys`) -/

inductive ListCounterMode
  | mCR
  | mFL
  | mAL
  deriving DecidableEq, Repr

inductive TokL
  | L011
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | RO
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body := fun
    | .L011 => [0, 1, 1]
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body := fun .RO => [1]
  sfx := fun .RO => [0]
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.L011, _)] => true
  | (t₁, _) :: (t₂, d₂) :: rest =>
      decide (t₁ ≠ t₂) &&
      (match t₁, t₂ with
       | .L0, .L1 => decide (d₂ = 0)
       | _, _ => true) &&
      validL ((t₂, d₂) :: rest)

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode with
  | .mAL => s.R.isEmpty && validL s.L
  | .mCR => validL s.L
  | .mFL => validL s.L

def pushL1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | (.L1, d) :: rest => (.L1, d + n' + 1) :: rest
      | _ => (.L1, n') :: L

def pushL011 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | (.L011, d) :: rest => (.L011, d + n' + 1) :: rest
      | _ => (.L011, n') :: L

def pushBit0 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match L with
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L011, d) :: rest => (.L0, 0) :: (.L011, d) :: rest
  | (.L1, 0) :: rest => (.L0, 0) :: (.L1, 0) :: rest
  | (.L1, 1) :: rest => pushL011 1 rest
  | (.L1, d + 2) :: rest => (.L011, 0) :: (.L1, d) :: rest

def push01 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushBit0 (pushL1 1 L)

def bumpR (delta : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match delta with
  | 0 => R
  | d' + 1 =>
      match R with
      | [] => [(.RO, d')]
      | (.RO, d) :: rest => (.RO, d + d' + 1) :: rest

def stepCR (L : List (TokL × ℕ)) : List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mAL, L, []⟩
  | (.RO, d) :: Rs =>
      let q := d / 3
      let L_mid := pushL011 q L
      match d % 3 with
      | 0 =>
          match Rs with
          | [] => some ⟨.mCR, pushL1 3 L_mid, []⟩
          | _ :: _ => some ⟨.mCR, push01 L_mid, Rs⟩
      | 1 => some ⟨.mFL, pushL1 1 L_mid, bumpR 2 Rs⟩
      | _ => some ⟨.mCR, pushL1 4 L_mid, Rs⟩

def stepAL_L1_2 : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => none
  | (.L0, d2) :: Ls2 =>
      match d2, Ls2 with
      | 0, (.L1, 0) :: Ls3 => some ⟨.mFL, Ls3, [(.RO, 2), (.RO, 1)]⟩
      | _, _ => none
  | (.L011, d2) :: Ls2 =>
      let k_blk := d2 + 1
      let mm := k_blk / 2
      if k_blk % 2 = 1 then
        some ⟨.mFL, pushL1 1 Ls2, (.RO, 2) :: (List.replicate mm (.RO, 4) ++ [(.RO, 1)])⟩
      else
        some ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ [(.RO, 1)]⟩
  | (.L1, _) :: _ => none

def stepAL : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mCR, [(.L1, 1)], []⟩
  | (t, d) :: Ls =>
      match t with
      | .L0 =>
          match d with
          | 0 => some ⟨.mCR, pushL1 2 Ls, []⟩
          | d' + 1 => some ⟨.mCR, pushL1 2 ((.L0, d') :: Ls), []⟩
      | .L011 =>
          match d with
          | 0 => some ⟨.mCR, pushL1 4 Ls, []⟩
          | d' + 1 => some ⟨.mCR, pushL1 4 ((.L011, d') :: Ls), []⟩
      | .L1 =>
          match d with
          | 0 => some ⟨.mFL, Ls, [(.RO, 1)]⟩
          | 1 => some ⟨.mFL, (.L1, 0) :: Ls, [(.RO, 1)]⟩
          | 2 => stepAL_L1_2 Ls
          | 3 => some ⟨.mCR, pushBit0 Ls, [(.RO, 0), (.RO, 1)]⟩
          | d' + 4 => some ⟨.mCR, pushBit0 ((.L1, d') :: Ls), [(.RO, 0), (.RO, 1)]⟩

def stepFL_L0_0 (R : List (TokR × ℕ)) : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | (.L1, 0) :: Ls2 => some ⟨.mFL, Ls2, bumpR 2 R⟩
  | (.L011, d2) :: Ls2 =>
      match d2 with
      | 0 => some ⟨.mCR, pushL1 4 Ls2, R⟩
      | d2' + 1 => some ⟨.mCR, pushL1 4 ((.L011, d2') :: Ls2), R⟩
  | _ => none

def stepFL_L1_0 (R : List (TokR × ℕ)) : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mFL, [], bumpR 2 R⟩
  | (t2, d2) :: Ls2 =>
      match t2 with
      | .L0 =>
          match d2 with
          | 0 => some ⟨.mFL, Ls2, bumpR 2 R⟩
          | 1 => some ⟨.mFL, (.L0, 0) :: Ls2, bumpR 2 R⟩
          | 2 => some ⟨.mCR, pushL1 2 Ls2, bumpR 2 R⟩
          | d2' + 3 => some ⟨.mCR, pushL1 2 ((.L0, d2') :: Ls2), bumpR 2 R⟩
      | .L011 =>
          let k_blk := d2 + 1
          let mm := k_blk / 2
          if k_blk % 2 = 1 then
            some ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ bumpR 2 R⟩
          else
            some ⟨.mFL, pushL1 1 Ls2, (.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 2 R)⟩
      | .L1 => none

def stepFL_L1_1 (R : List (TokR × ℕ)) : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => none
  | (t2, d2) :: Ls2 =>
      match t2 with
      | .L0 =>
          match d2, Ls2 with
          | 0, (.L1, 0) :: Ls3 => some ⟨.mFL, Ls3, (.RO, 2) :: R⟩
          | _, _ => none
      | .L011 =>
          let k_blk := d2 + 1
          let mm := k_blk / 2
          if k_blk % 2 = 1 then
            some ⟨.mFL, pushL1 1 Ls2, (.RO, 2) :: (List.replicate mm (.RO, 4) ++ R)⟩
          else
            some ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ R⟩
      | .L1 => none

def stepFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match L with
  | [] => some ⟨.mCR, [(.L1, 1)], R⟩
  | (t, d) :: Ls =>
      match t with
      | .L0 =>
          match d with
          | 0 => stepFL_L0_0 R Ls
          | 1 => some ⟨.mCR, pushL1 2 Ls, R⟩
          | d' + 2 => some ⟨.mCR, pushL1 2 ((.L0, d') :: Ls), R⟩
      | .L011 =>
          match d with
          | 0 => some ⟨.mFL, pushL1 1 Ls, bumpR 2 R⟩
          | d' + 1 =>
              let k_blk := d' + 2
              let mm := k_blk / 2
              if k_blk % 2 = 0 then
                some ⟨.mFL, pushL1 2 Ls, List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R⟩
              else
                some ⟨.mFL, pushL1 1 Ls, (.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R)⟩
      | .L1 =>
          match d with
          | 0 => stepFL_L1_0 R Ls
          | 1 => stepFL_L1_1 R Ls
          | 2 => some ⟨.mCR, pushBit0 Ls, (.RO, 0) :: R⟩
          | d' + 3 => some ⟨.mCR, pushBit0 ((.L1, d') :: Ls), (.RO, 0) :: R⟩

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mCR => stepCR s.L s.R
  | .mAL => stepAL s.L
  | .mFL => stepFL s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

/-! ### 2. Machine-Dependent Decoding & Orientation -/

def modeIsRight : ListCounterMode → Bool
  | .mCR => true
  | .mFL => false
  | .mAL => false

def modePfxL : ListCounterMode → List (Fin 2) := fun _ => []
def modePfxR : ListCounterMode → List (Fin 2) := fun _ => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mCR => encCounterHalf specL s.L {{2}}> encCounterHalf specR s.R
  | .mFL => encCounterHalf specL s.L <{{5}} encCounterHalf specR s.R
  | .mAL => encCounterHalf specL s.L <{{0}} encCounterHalf specR s.R

/-! ### 3. ListBlank & Arithmetic Micro-Lemmas -/

private theorem head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem default_nth (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [ListBlank.nth_succ, tail_default]; exact ih

private theorem cons_zero_default : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  apply ListBlank.ext
  intro n
  cases n with
  | zero => rw [ListBlank.nth_zero, ListBlank.head_cons]; rfl
  | succ k => rw [ListBlank.nth_succ, ListBlank.tail_cons, default_nth, default_nth]

private theorem append_nil_lb (t : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> t = t := rfl

private theorem append_cons_lb (a : Fin 2) (l : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a :: l) +> t = a >> (l +> t) := rfl

private theorem list_repeat_add (w : List (Fin 2)) (a b : ℕ) :
    (w ^ (a + b)) = (w ^ a) ++ (w ^ b) := by
  induction a with
  | zero => simp [List.replicate, HPow.hPow]
  | succ k ih =>
      rw [Nat.succ_add]
      show w ++ (w ^ (k + b)) = (w ++ (w ^ k)) ++ (w ^ b)
      rw [ih, List.append_assoc]

private theorem list_repeat_succ (w : List (Fin 2)) (n : ℕ) :
    (w ^ (n + 1)) = w ++ (w ^ n) := rfl

private theorem list_repeat_zero (w : List (Fin 2)) : (w ^ (0 : ℕ)) = [] := rfl

private theorem list_repeat_one (w : List (Fin 2)) : (w ^ (1 : ℕ)) = w := by
  show w ++ [] = w; simp

private theorem list_repeat_length (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_repeat_zero]
  | succ k ih =>
      show (w ++ (w ^ k)).length = (k + 1) * w.length
      rw [List.length_append, ih]; ring

private theorem append_repeat_add (w : List (Fin 2)) (a b : ℕ) (t : ListBlank (Fin 2)) :
    (w ^ (a + b)) +> t = (w ^ a) +> ((w ^ b) +> t) := by
  rw [list_repeat_add, ListBlank.append_assoc]

private theorem cons_inj {a : Fin 2} {t₁ t₂ : ListBlank (Fin 2)} (h : a >> t₁ = a >> t₂) :
    t₁ = t₂ := by
  have ht := congrArg ListBlank.tail h
  simpa [ListBlank.tail_cons] using ht

private theorem head_eq_of_eq {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b := by
  have hh := congrArg ListBlank.head h
  simpa [ListBlank.head_cons] using hh

private theorem append_repeat_inj (w : List (Fin 2)) (n : ℕ) {t₁ t₂ : ListBlank (Fin 2)}
    (h : (w ^ n) +> t₁ = (w ^ n) +> t₂) : t₁ = t₂ := by
  have hall : ∀ (l : List (Fin 2)) {x y : ListBlank (Fin 2)}, l +> x = l +> y → x = y := by
    intro l
    induction l with
    | nil => intro _ _ hx; exact hx
    | cons c cs ih => intro _ _ hx; exact ih (cons_inj hx)
  exact hall (w ^ n) h

private theorem repeat_mul_three_ones (q : ℕ) :
    ([1] : List (Fin 2)) ^ (3 * q) = ([1, 1, 1] : List (Fin 2)) ^ q := by
  induction q with
  | zero => rfl
  | succ k ih =>
      have h1 : 3 * (k + 1) = 3 + 3 * k := by omega
      rw [h1, list_repeat_add, ih]; rfl

private theorem repeat_mul_two_011 (m : ℕ) :
    ([0, 1, 1] : List (Fin 2)) ^ (2 * m) = ([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have h1 : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h1, list_repeat_add, ih]; rfl

private theorem multiStep_succ (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm c (n + 1) = (multiStep target_tm c n).bind (step target_tm) := by
  simp [multiStep, Function.iterate_succ_apply']

private theorem multiStep_add (c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)) (a b : ℕ)
    (h₁ : multiStep target_tm c₁ a = some c₂)
    (h₂ : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ := by
  induction b generalizing c₃ with
  | zero =>
      simp [multiStep] at h₂
      simpa [h₂] using h₁
  | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, multiStep_succ]
      rw [multiStep_succ] at h₂
      cases hm : multiStep target_tm c₂ k with
      | none => rw [hm] at h₂; simp at h₂
      | some cm =>
          rw [hm] at h₂
          rw [ih cm hm]
          exact h₂

private theorem multiStep_one_of_step {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm c₁ = some c₂) : multiStep target_tm c₁ 1 = some c₂ := h

private theorem iter_add {State : Type*} (f : State → Option State) :
    ∀ a b (s₁ s₂ s₃ : State),
      iterGuardedMacro f a s₁ = some s₂ →
      iterGuardedMacro f b s₂ = some s₃ →
      iterGuardedMacro f (a + b) s₁ = some s₃
  | 0, _, _, _, _, h1, h2 => by
      simp only [iterGuardedMacro, Option.some.injEq] at h1
      subst h1; simpa using h2
  | a + 1, b, s₁, s₂, s₃, h1, h2 => by
      rw [show (a + 1) + b = (a + b) + 1 by omega]
      simp only [iterGuardedMacro] at h1 ⊢
      cases hs : f s₁ with
      | none => rw [hs] at h1; simp at h1
      | some sm =>
          rw [hs] at h1
          exact iter_add f a b sm s₂ s₃ h1 h2

/-! ### 4. Simplifications for `evalCounterRecord`, `recordBitLen`, `stackRecordBitLen` -/

private theorem evalRec_L011 (d : ℕ) : evalCounterRecord specL (.L011, d) = ([0, 1, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRec_L0 (d : ℕ) : evalCounterRecord specL (.L0, d) = ([0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRec_L1 (d : ℕ) : evalCounterRecord specL (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRec_RO (d : ℕ) : evalCounterRecord specR (.RO, d) = (([1] : List (Fin 2)) ^ (d + 1)) ++ [0] := by
  simp [evalCounterRecord, specR]

private theorem bitLen_L011 (d : ℕ) : recordBitLen specL (.L011, d) = 3 * (d + 1) := by
  rw [recordBitLen, evalRec_L011, list_repeat_length]; simp; ring

private theorem bitLen_L0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 1 := by
  rw [recordBitLen, evalRec_L0, list_repeat_length]; simp

private theorem bitLen_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  rw [recordBitLen, evalRec_L1, list_repeat_length]; simp

private theorem bitLen_RO (d : ℕ) : recordBitLen specR (.RO, d) = d + 2 := by
  rw [recordBitLen, evalRec_RO, List.length_append, list_repeat_length]; simp

private theorem sbl_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem sbl_rep_RO4 (m : ℕ) :
    stackRecordBitLen specR (List.replicate m (.RO, 4)) = 6 * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, stackRecordBitLen, ih, bitLen_RO]; omega

/-! ### 5. Structural Audits (`modes`, `toks`, `specL`, `specR`, `oriented`, `q_elim`) -/

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mCR, .mFL, .mAL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L011, .L0, .L1], [.RO], by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   fun t => by cases t <;> simp, fun t => by cases t; simp⟩

private theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> simp [sys, specL]

private theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t; simp [sys, specR]

private theorem audit_oriented_modes :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mCR => exact ⟨by decide, by decide, 2, fun L R => rfl⟩
  | mFL => exact ⟨by decide, by decide, 5, fun L R => rfl⟩
  | mAL => exact ⟨by decide, by decide, 0, fun L R => rfl⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  cases hm : s.mode <;> simp [evalListCounterCfg, hm]

/-! ### 6. Canonicality (`MergedCounterSide` w/ `NoAdjStride0` + `NoTripleCommute`, `AnchoredCounterSide`) -/

private theorem validL_tail : ∀ {r : TokL × ℕ} {rest : List (TokL × ℕ)},
    validL (r :: rest) = true → validL rest = true
  | _, [], _ => rfl
  | (t₁, d₁), (t₂, d₂) :: rest, h => by
      unfold validL at h
      simp only [Bool.and_eq_true] at h
      exact h.2

private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(t, _)], _ => by intro hs; cases t <;> simp [specL] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have hne : t₁ ≠ t₂ := by
        unfold validL at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1
      have htail : MergedCounterSide specL ((t₂, d₂) :: rest) :=
        mergedL_of_validL (validL_tail h)
      refine ⟨?_, ?_, ?_, ?_, htail⟩
      · intro hs; cases t₁ <;> simp [specL] at hs
      · intro hs; cases t₁ <;> simp [specL] at hs
      · intro ⟨_, _, _, _, _, hbody⟩
        cases t₁ <;> cases t₂ <;> simp [specL] at hne hbody
      · cases rest with
        | nil => trivial
        | cons _ _ =>
            intro ⟨_, _, _, _, _, _, hcomm, _⟩
            cases t₁ <;> cases t₂ <;> simp [specL] at hne hcomm

private theorem mergedR_all : ∀ (R : List (TokR × ℕ)), MergedCounterSide specR R
  | [] => trivial
  | [(.RO, _)] => by intro hs; simp [specR] at hs
  | (.RO, _) :: (.RO, d₂) :: rest => by
      refine ⟨by intro hs; simp [specR] at hs,
              by intro hs; simp [specR] at hs,
              by simp [specR],
              ?_, mergedR_all ((.RO, d₂) :: rest)⟩
      cases rest with
      | nil => trivial
      | cons _ _ => simp [specR]

private theorem anchoredL_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → AnchoredCounterSide specL L
  | [], _ => trivial
  | [(.L0, _)], h => by simp [validL] at h
  | [(.L1, _)], _ => ⟨1, by rw [evalRec_L1, list_repeat_succ]; simp, by decide⟩
  | [(.L011, _)], _ => ⟨1, by rw [evalRec_L011, list_repeat_succ]; simp, by decide⟩
  | r₁ :: r₂ :: rest, h => @anchoredL_of_validL (r₂ :: rest) (@validL_tail r₁ (r₂ :: rest) h)

private theorem anchoredR_all : ∀ (R : List (TokR × ℕ)), AnchoredCounterSide specR R
  | [] => trivial
  | [(.RO, _)] => ⟨1, by rw [evalRec_RO, list_repeat_succ]; simp, by decide⟩
  | _ :: r₂ :: rest => anchoredR_all (r₂ :: rest)

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hs
  have hL : validL s.L = true := by
    cases hm : s.mode <;> simp [sys, validState, hm] at hs
    · exact hs
    · exact hs
    · exact hs.2
  exact ⟨mergedL_of_validL hL, mergedR_all s.R, anchoredL_of_validL hL, anchoredR_all s.R⟩

/-! ### 7. Global Injectivity (`evalListCounterCfg_inj`) -/

private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encR_nil : encCounterHalf specR [] = default := rfl

private theorem encR_cons_eq (d : ℕ) (rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.RO, d) :: rs) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encCounterHalf specR rs) := by
  simp only [encCounterHalf, evalRec_RO, ListBlank.append_assoc]
  rfl

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _ => rfl
  | [], (.RO, d) :: rs, h => by
      rw [encR_cons_eq, list_repeat_succ, ListBlank.append_assoc] at h
      have h0 := congrArg ListBlank.head h
      have : (0 : Fin 2) = 1 := by
        rw [encCounterHalf, head_default, append_cons_lb, ListBlank.head_cons] at h0; exact h0
      exact absurd this (by decide)
  | (.RO, d) :: rs, [], h => by
      rw [encR_cons_eq, list_repeat_succ, ListBlank.append_assoc] at h
      have h0 := congrArg ListBlank.head h
      have : (1 : Fin 2) = 0 := by
        rw [encCounterHalf, head_default, append_cons_lb, ListBlank.head_cons] at h0; exact h0
      exact absurd this (by decide)
  | (.RO, d₁) :: rs₁, (.RO, d₂) :: rs₂, h => by
      have hd : d₁ = d₂ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
          rw [hk] at h
          rw [encR_cons_eq, encR_cons_eq] at h
          rw [show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega, append_repeat_add [1] (d₁ + 1) (k + 1)] at h
          have h' := append_repeat_inj [1] (d₁ + 1) h
          rw [list_repeat_succ, ListBlank.append_assoc] at h'
          exact absurd (head_eq_of_eq h') (by decide)
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
          rw [hk] at h
          rw [encR_cons_eq, encR_cons_eq] at h
          rw [show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega, append_repeat_add [1] (d₂ + 1) (k + 1)] at h
          have h' := append_repeat_inj [1] (d₂ + 1) h
          rw [list_repeat_succ, ListBlank.append_assoc] at h'
          exact absurd (head_eq_of_eq h') (by decide)
      subst hd
      rw [encR_cons_eq, encR_cons_eq] at h
      have h' := cons_inj (append_repeat_inj [1] (d₁ + 1) h)
      exact congrArg ((.RO, d₁) :: ·) (encR_inj h')

private theorem encL_cons_L0 (d : ℕ) (rs : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: rs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rs := by
  simp only [encCounterHalf, evalRec_L0]

private theorem encL_cons_L1 (d : ℕ) (rs : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: rs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rs := by
  simp only [encCounterHalf, evalRec_L1]

private theorem encL_cons_L011 (d : ℕ) (rs : List (TokL × ℕ)) :
    encCounterHalf specL ((.L011, d) :: rs) = (([0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rs := by
  simp only [encCounterHalf, evalRec_L011]

private theorem encL_ne_default : ∀ {L : List (TokL × ℕ)},
    L ≠ [] → validL L = true → encCounterHalf specL L ≠ default
  | [], hne, _ => absurd rfl hne
  | (.L1, _) :: _, _, _ => by
      intro h
      rw [encL_cons_L1, list_repeat_succ, ListBlank.append_assoc] at h
      have h0 := congrArg ListBlank.head h
      have : (1 : Fin 2) = 0 := by
        rw [head_default, append_cons_lb, ListBlank.head_cons] at h0; exact h0
      exact absurd this (by decide)
  | (.L011, _) :: _, _, _ => by
      intro h
      rw [encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at h
      have h1 := congrArg (fun t => t.nth 1) h
      rw [append_cons_lb, append_cons_lb, ListBlank.nth_succ, ListBlank.tail_cons,
          ListBlank.nth_zero, ListBlank.head_cons, default_nth] at h1
      exact absurd h1 (by decide)
  | [(.L0, _)], _, hv => by simp [validL] at hv
  | (.L0, d) :: r₂ :: rest, _, hv => by
      intro h
      rw [encL_cons_L0] at h
      have h0z : ∀ (n : ℕ) (t : ListBlank (Fin 2)), (([0] : List (Fin 2)) ^ n) +> t = default → t = default := by
        intro n
        induction n with
        | zero => intro t ht; exact ht
        | succ k ih =>
            intro t ht
            apply ih
            rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb] at ht
            rw [← cons_zero_default] at ht
            exact cons_inj ht
      exact encL_ne_default (by simp) (@validL_tail (.L0, d) (r₂ :: rest) hv) (h0z (d + 1) _ h)

private theorem encL_head_zero_of_ne_L1 : ∀ {L : List (TokL × ℕ)},
    (∀ d r, L ≠ (.L1, d) :: r) → (encCounterHalf specL L).head = 0
  | [], _ => rfl
  | (.L1, d) :: r, hne => absurd rfl (hne d r)
  | (.L0, _) :: _, _ => by
      rw [encL_cons_L0, list_repeat_succ, ListBlank.append_assoc, append_cons_lb, ListBlank.head_cons]
  | (.L011, _) :: _, _ => by
      rw [encL_cons_L011, list_repeat_succ, ListBlank.append_assoc, append_cons_lb, ListBlank.head_cons]

private theorem encL_L0_not_011 {d : ℕ} {r : List (TokL × ℕ)}
    (hv : validL ((.L0, d) :: r) = true) {t : ListBlank (Fin 2)} :
    encCounterHalf specL ((.L0, d) :: r) ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t := by
  intro heq
  cases d with
  | succ d' =>
      rw [encL_cons_L0] at heq
      have h1 := congrArg (fun x => x.nth 1) heq
      rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb,
          list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb] at h1
      simp only [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero, ListBlank.head_cons] at h1
      exact absurd h1 (by decide)
  | zero =>
      cases r with
      | nil => simp [validL] at hv
      | cons r₁ r' =>
          rcases r₁ with ⟨t₁, d₁⟩
          cases t₁ with
          | L0 => simp [validL] at hv
          | L011 =>
              rw [encL_cons_L0, list_repeat_one, append_cons_lb, append_nil_lb,
                  encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at heq
              have h1 := cons_inj heq
              exact absurd (head_eq_of_eq h1) (by decide)
          | L1 =>
              have hd1 : d₁ = 0 := by
                simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at hv
                exact hv.1.2
              subst hd1
              have hne : ∀ d₂ r₂, r' ≠ (.L1, d₂) :: r₂ := by
                intro d₂ r₂ heq2
                have hv' := validL_tail hv
                rw [heq2] at hv'
                simp [validL] at hv'
              rw [encL_cons_L0, list_repeat_one, append_cons_lb, append_nil_lb,
                  encL_cons_L1, list_repeat_one, append_cons_lb, append_nil_lb] at heq
              have h2 := cons_inj (cons_inj heq)
              have hh := congrArg ListBlank.head h2
              rw [encL_head_zero_of_ne_L1 hne, ListBlank.head_cons] at hh
              exact absurd hh (by decide)

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, h => absurd h.symm (encL_ne_default (by simp) hv2)
  | _ :: _, [], hv1, _, h => absurd h (encL_ne_default (by simp) hv1)
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv1, hv2, h => by
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L0 =>
              rw [encL_cons_L1, list_repeat_succ, ListBlank.append_assoc,
                  encL_cons_L0, list_repeat_succ, ListBlank.append_assoc] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L011 =>
              rw [encL_cons_L1, list_repeat_succ, ListBlank.append_assoc,
                  encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L1 =>
              have hd : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                  rw [hk, encL_cons_L1, encL_cons_L1,
                      show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega, append_repeat_add [1] (d₁ + 1) (k + 1)] at h
                  have h' := append_repeat_inj [1] (d₁ + 1) h
                  have hh := congrArg ListBlank.head h'
                  have hne1 : ∀ d r, r₁ ≠ (.L1, d) :: r := by
                    intro d r hr; rw [hr] at hv1; simp [validL] at hv1
                  rw [encL_head_zero_of_ne_L1 hne1, list_repeat_succ, ListBlank.append_assoc, append_cons_lb, ListBlank.head_cons] at hh
                  exact absurd hh (by decide)
                · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                  rw [hk, encL_cons_L1, encL_cons_L1,
                      show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega, append_repeat_add [1] (d₂ + 1) (k + 1)] at h
                  have h' := append_repeat_inj [1] (d₂ + 1) h
                  have hh := congrArg ListBlank.head h'
                  have hne2 : ∀ d r, r₂ ≠ (.L1, d) :: r := by
                    intro d r hr; rw [hr] at hv2; simp [validL] at hv2
                  rw [encL_head_zero_of_ne_L1 hne2, list_repeat_succ, ListBlank.append_assoc, append_cons_lb, ListBlank.head_cons] at hh
                  exact absurd hh (by decide)
              subst hd
              rw [encL_cons_L1, encL_cons_L1] at h
              exact congrArg ((.L1, d₁) :: ·)
                (encL_inj (validL_tail hv1) (validL_tail hv2) (append_repeat_inj [1] (d₁ + 1) h))
      | L011 =>
          cases t₂ with
          | L1 =>
              rw [encL_cons_L011, list_repeat_succ, ListBlank.append_assoc,
                  encL_cons_L1, list_repeat_succ, ListBlank.append_assoc] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L0 =>
              rw [encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at h
              exact absurd h.symm (encL_L0_not_011 hv2)
          | L011 =>
              have hnot011 : ∀ (L : List (TokL × ℕ)), validL ((.L011, 0) :: L) = true →
                  ∀ t, encCounterHalf specL L ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t := by
                intro L hvL t ht
                cases L with
                | nil =>
                    have h1 := congrArg (fun x => x.nth 1) ht
                    rw [encCounterHalf, default_nth, ListBlank.nth_succ, ListBlank.tail_cons,
                        ListBlank.nth_zero, ListBlank.head_cons] at h1
                    exact absurd h1 (by decide)
                | cons p ps =>
                    rcases p with ⟨tp, dp⟩
                    cases tp with
                    | L011 => simp [validL] at hvL
                    | L1 =>
                        rw [encL_cons_L1, list_repeat_succ, ListBlank.append_assoc] at ht
                        exact absurd (head_eq_of_eq ht) (by decide)
                    | L0 => exact encL_L0_not_011 (@validL_tail (.L011, 0) ((.L0, dp) :: ps) hvL) ht
              have hd : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                  rw [hk, encL_cons_L011, encL_cons_L011,
                      show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega, append_repeat_add [0, 1, 1] (d₁ + 1) (k + 1)] at h
                  have h' := append_repeat_inj [0, 1, 1] (d₁ + 1) h
                  rw [list_repeat_succ, ListBlank.append_assoc] at h'
                  have hv1' : validL ((.L011, 0) :: r₁) = true := by
                    cases r₁ with | nil => rfl | cons _ _ => simpa [validL] using hv1
                  exact hnot011 r₁ hv1' _ h'
                · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                  rw [hk, encL_cons_L011, encL_cons_L011,
                      show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega, append_repeat_add [0, 1, 1] (d₂ + 1) (k + 1)] at h
                  have h' := append_repeat_inj [0, 1, 1] (d₂ + 1) h
                  rw [list_repeat_succ, ListBlank.append_assoc] at h'
                  have hv2' : validL ((.L011, 0) :: r₂) = true := by
                    cases r₂ with | nil => rfl | cons _ _ => simpa [validL] using hv2
                  exact hnot011 r₂ hv2' _ h'.symm
              subst hd
              rw [encL_cons_L011, encL_cons_L011] at h
              exact congrArg ((.L011, d₁) :: ·)
                (encL_inj (validL_tail hv1) (validL_tail hv2) (append_repeat_inj [0, 1, 1] (d₁ + 1) h))
      | L0 =>
          cases t₂ with
          | L1 =>
              rw [encL_cons_L0, list_repeat_succ, ListBlank.append_assoc,
                  encL_cons_L1, list_repeat_succ, ListBlank.append_assoc] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L011 =>
              rw [encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at h
              exact absurd h (encL_L0_not_011 hv1)
          | L0 =>
              have hstep : ∀ {d_a d_b : ℕ} {ra rb : List (TokL × ℕ)},
                  d_a < d_b → validL ((.L0, d_a) :: ra) = true → validL ((.L0, d_b) :: rb) = true →
                  encCounterHalf specL ((.L0, d_a) :: ra) = encCounterHalf specL ((.L0, d_b) :: rb) → False := by
                intro d_a d_b ra rb hlt hva hvb heq
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encL_cons_L0, encL_cons_L0,
                    show d_a + k + 1 + 1 = (d_a + 1) + (k + 1) by omega, append_repeat_add [0] (d_a + 1) (k + 1)] at heq
                have h' := append_repeat_inj [0] (d_a + 1) heq
                have hvb' : validL ((.L0, k) :: rb) = true := by
                  cases rb with | nil => simp [validL] at hvb | cons _ _ => simpa [validL] using hvb
                rw [← encL_cons_L0 k rb] at h'
                cases ra with
                | nil => simp [validL] at hva
                | cons p ps =>
                    rcases p with ⟨tp, dp⟩
                    cases tp with
                    | L0 => simp [validL] at hva
                    | L1 =>
                        rw [encL_cons_L1, list_repeat_succ, ListBlank.append_assoc,
                            encL_cons_L0, list_repeat_succ, ListBlank.append_assoc] at h'
                        exact absurd (head_eq_of_eq h') (by decide)
                    | L011 =>
                        rw [encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at h'
                        exact encL_L0_not_011 hvb' h'.symm
              have hd : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact hstep hlt hv1 hv2 h
                · exact hstep hgt hv2 hv1 h.symm
              subst hd
              rw [encL_cons_L0, encL_cons_L0] at h
              exact congrArg ((.L0, d₁) :: ·)
                (encL_inj (validL_tail hv1) (validL_tail hv2) (append_repeat_inj [0] (d₁ + 1) h))

theorem evalListCounterCfg_inj :
    ∀ s₁ s₂, sys.validState s₁ = true → sys.validState s₂ = true →
      evalListCounterCfg s₁ = evalListCounterCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  have hm : m₁ = m₂ := by
    have hq := congrArg Cfg.q heq
    cases m₁ <;> cases m₂ <;> simp [evalListCounterCfg] at hq ⊢
  subst hm
  have hL1 : validL L₁ = true := by
    cases m₁ <;> simp [sys, validState] at hv1
    · exact hv1
    · exact hv1
    · exact hv1.2
  have hL2 : validL L₂ = true := by
    cases m₁ <;> simp [sys, validState] at hv2
    · exact hv2
    · exact hv2
    · exact hv2.2
  have ht := congrArg Cfg.tape heq
  cases m₁ with
  | mCR =>
      simp only [evalListCounterCfg] at ht
      have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := congrArg Tape.left ht
      have hh : (encCounterHalf specR R₁).head = (encCounterHalf specR R₂).head := congrArg Tape.head ht
      have htl : (encCounterHalf specR R₁).tail = (encCounterHalf specR R₂).tail := congrArg Tape.right ht
      have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
        rw [← ListBlank.cons_head_tail (encCounterHalf specR R₁),
            ← ListBlank.cons_head_tail (encCounterHalf specR R₂), hh, htl]
      rw [encL_inj hL1 hL2 hL, encR_inj hR]
  | mFL | mAL =>
      simp only [evalListCounterCfg] at ht
      have hh : (encCounterHalf specL L₁).head = (encCounterHalf specL L₂).head := congrArg Tape.head ht
      have htl : (encCounterHalf specL L₁).tail = (encCounterHalf specL L₂).tail := congrArg Tape.left ht
      have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := congrArg Tape.right ht
      have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
        rw [← ListBlank.cons_head_tail (encCounterHalf specL L₁),
            ← ListBlank.cons_head_tail (encCounterHalf specL L₂), hh, htl]
      rw [encL_inj hL1 hL2 hL, encR_inj hR]

/-! ### 8. Active-Side `IsTrulyNowhereDenseFamily` (`NoFactor [0, 0, 1]` on `R`!) -/

private theorem repeat_ones_nth_lt {k n : ℕ} (t : ListBlank (Fin 2)) (h : n < k) :
    ((([1] : List (Fin 2)) ^ k) +> t).nth n = 1 := by
  induction k generalizing n with
  | zero => omega
  | succ k' ih =>
      rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb]
      cases n with
      | zero => rw [ListBlank.nth_zero, ListBlank.head_cons]
      | succ n' => rw [ListBlank.nth_succ, ListBlank.tail_cons]; exact ih (by omega)

private theorem repeat_ones_nth_ge {k m : ℕ} (t : ListBlank (Fin 2)) :
    ((([1] : List (Fin 2)) ^ k) +> t).nth (k + m) = t.nth m := by
  induction k with
  | zero => simp [list_repeat_zero]
  | succ k' ih =>
      rw [show k' + 1 + m = (k' + m) + 1 by omega, list_repeat_succ, ListBlank.append_assoc,
          append_cons_lb, append_nil_lb, ListBlank.nth_succ, ListBlank.tail_cons]
      exact ih

private theorem encR_no_001 : ∀ (R : List (TokR × ℕ)) (n : ℕ),
    ¬((encCounterHalf specR R).nth n = 0 ∧
      (encCounterHalf specR R).nth (n + 1) = 0 ∧
      (encCounterHalf specR R).nth (n + 2) = 1)
  | [], n, ⟨_, _, h2⟩ => by
      rw [encCounterHalf, default_nth] at h2
      exact absurd h2 (by decide)
  | (.RO, d) :: rs, n, ⟨h0, h1, h2⟩ => by
      rw [encR_cons_eq] at h0 h1 h2
      by_cases hlt : n < d + 1
      · rw [repeat_ones_nth_lt _ hlt] at h0
        exact absurd h0 (by decide)
      · by_cases heq : n = d + 1
        · subst heq
          cases rs with
          | nil =>
              have hm : d + 1 + 2 = (d + 1) + 2 := rfl
              rw [hm, repeat_ones_nth_ge] at h2
              rw [ListBlank.nth_succ, ListBlank.tail_cons, encCounterHalf, default_nth] at h2
              exact absurd h2 (by decide)
          | cons r' rs' =>
              rcases r' with ⟨t', d'⟩
              cases t'
              rw [show d + 1 + 1 = (d + 1) + 1 by omega, repeat_ones_nth_ge,
                  ListBlank.nth_succ, ListBlank.tail_cons, encR_cons_eq,
                  repeat_ones_nth_lt _ (Nat.succ_pos d')] at h1
              exact absurd h1 (by decide)
        · have hge : d + 2 ≤ n := by omega
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
          have step_nth : ∀ c, ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encCounterHalf specR rs)).nth ((d + 2 + m) + c) =
              (encCounterHalf specR rs).nth (m + c) := by
            intro c
            rw [show (d + 2 + m) + c = (d + 1) + ((m + c) + 1) by omega,
                repeat_ones_nth_ge, ListBlank.nth_succ, ListBlank.tail_cons]
          have h0' : (encCounterHalf specR rs).nth m = 0 := by
            simpa using (step_nth 0).symm.trans h0
          have h1' : (encCounterHalf specR rs).nth (m + 1) = 0 := by
            simpa using (step_nth 1).symm.trans h1
          have h2' : (encCounterHalf specR rs).nth (m + 2) = 1 := by
            simpa using (step_nth 2).symm.trans h2
          exact encR_no_001 rs m ⟨h0', h1', h2'⟩

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => sys.validState s = true)
      (fun s => encCounterHalf sys.specR s.R) := by
  intro _ _ n
  refine ⟨[0, 0, 1], by decide, fun s' _ ⟨_, hmatch⟩ => ?_⟩
  have h0 : (encCounterHalf specR s'.R).nth n = 0 := by
    have hm := hmatch 0 (by decide); exact hm
  have h1 : (encCounterHalf specR s'.R).nth (n + 1) = 0 := by
    have hm := hmatch 1 (by decide); exact hm
  have h2 : (encCounterHalf specR s'.R).nth (n + 2) = 1 := by
    have hm := hmatch 2 (by decide); exact hm
  exact encR_no_001 s'.R n ⟨h0, h1, h2⟩

/-! ### 9. Push Helper Validity, Bit-Length, Encoding, and Half-Update Lemmas -/

private theorem validL_pushL1 (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1 n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases L with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 =>
              cases rest with | nil => rfl | cons _ _ => simpa [pushL1, validL] using hv
          | L0 | L011 =>
              simp only [pushL1, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩

private theorem validL_pushL011 (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL011 n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases L with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L011 =>
              cases rest with | nil => rfl | cons _ _ => simpa [pushL011, validL] using hv
          | L0 | L1 =>
              simp only [pushL011, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩

private theorem validL_pushBit0 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushBit0 L) = true := by
  cases L with
  | nil => rfl
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0 =>
          cases rest with | nil => simp [validL] at hv | cons _ _ => simpa [pushBit0, validL] using hv
      | L011 =>
          simp only [pushBit0, validL, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by decide, trivial⟩, hv⟩
      | L1 =>
          match d with
          | 0 =>
              simp only [pushBit0, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩
          | 1 => exact validL_pushL011 1 (validL_tail hv)
          | d' + 2 =>
              have hrest : validL ((.L1, d') :: rest) = true := by
                cases rest with | nil => rfl | cons _ _ => simpa [validL] using hv
              simp only [pushBit0, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hrest⟩

private theorem validL_push01 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (push01 L) = true :=
  validL_pushBit0 (validL_pushL1 1 hv)

private theorem encL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 n L) = (([1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp [pushL1, encL_cons_L1]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushL1, encL_cons_L1]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add]
          | L0 | L011 => simp [pushL1, encL_cons_L1]

private theorem encL_pushL011 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL011 n L) = (([0, 1, 1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp [pushL011, encL_cons_L011]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L011 =>
              simp only [pushL011, encL_cons_L011]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add]
          | L0 | L1 => simp [pushL011, encL_cons_L011]

private theorem encL_pushBit0 (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushBit0 L) = (0 : Fin 2) >> encCounterHalf specL L := by
  cases L with
  | nil => exact cons_zero_default.symm
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [pushBit0, encL_cons_L0]
          rw [show d + 1 + 1 = 1 + (d + 1) by omega, append_repeat_add]; rfl
      | L011 =>
          simp only [pushBit0, encL_cons_L0]; rfl
      | L1 =>
          match d with
          | 0 => simp only [pushBit0, encL_cons_L0]; rfl
          | 1 => rw [pushBit0, encL_pushL011, encL_cons_L1]; rfl
          | d' + 2 =>
              dsimp only [pushBit0]
              rw [encL_cons_L011, encL_cons_L1, encL_cons_L1,
                  show d' + 2 + 1 = 2 + (d' + 1) by omega, append_repeat_add [1] 2 (d' + 1)]
              rfl

private theorem encL_push01 (L : List (TokL × ℕ)) :
    encCounterHalf specL (push01 L) = (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [push01, encL_pushBit0, encL_pushL1]; rfl

private theorem encR_bumpR (delta : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (bumpR delta R) = (([1] : List (Fin 2)) ^ delta) +> encCounterHalf specR R := by
  cases delta with
  | zero => rfl
  | succ d' =>
      cases R with
      | nil =>
          dsimp only [bumpR]
          rw [encR_cons_eq, encCounterHalf, cons_zero_default]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t
          dsimp only [bumpR]
          rw [encR_cons_eq, encR_cons_eq, show d + d' + 1 + 1 = (d' + 1) + (d + 1) by omega, append_repeat_add]

private theorem encR_rep_RO4 (m : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (List.replicate m (.RO, 4) ++ R) =
      (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specR R := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, encR_cons_eq, ih]
      rfl

private theorem sbl_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL1 n L) = stackRecordBitLen specL L + n := by
  cases n with
  | zero => simp [pushL1]
  | succ n' =>
      cases L with
      | nil => simp [pushL1, stackRecordBitLen, bitLen_L1]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t <;> simp [pushL1, stackRecordBitLen, bitLen_L1] <;> omega

private theorem sbl_pushL011 (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL011 n L) = stackRecordBitLen specL L + 3 * n := by
  cases n with
  | zero => simp [pushL011]
  | succ n' =>
      cases L with
      | nil => simp [pushL011, stackRecordBitLen, bitLen_L011]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t <;> simp [pushL011, stackRecordBitLen, bitLen_L011] <;> omega

private theorem sbl_pushBit0 (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushBit0 L) =
      match L with
      | [] => 0
      | _ :: _ => stackRecordBitLen specL L + 1 := by
  cases L with
  | nil => rfl
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0 => simp [pushBit0, stackRecordBitLen, bitLen_L0]; omega
      | L011 => simp [pushBit0, stackRecordBitLen, bitLen_L0, bitLen_L011]; omega
      | L1 =>
          match d with
          | 0 => simp [pushBit0, stackRecordBitLen, bitLen_L0, bitLen_L1]; omega
          | 1 => simp only [pushBit0, stackRecordBitLen, sbl_pushL011, bitLen_L1]; omega
          | d' + 2 => simp [pushBit0, stackRecordBitLen, bitLen_L011, bitLen_L1]; omega

private theorem sbl_push01 (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push01 L) = stackRecordBitLen specL L + 2 := by
  rw [push01, sbl_pushBit0]
  cases L with
  | nil => simp [pushL1, stackRecordBitLen, bitLen_L1]
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t <;> simp [pushL1, stackRecordBitLen, bitLen_L1] <;> omega

private theorem sbl_bumpR (delta : ℕ) (R : List (TokR × ℕ)) (hd : 1 ≤ delta) :
    stackRecordBitLen specR R + delta ≤ stackRecordBitLen specR (bumpR delta R) ∧
    stackRecordBitLen specR (bumpR delta R) ≤ stackRecordBitLen specR R + delta + 1 := by
  cases delta with
  | zero => omega
  | succ d' =>
      cases R with
      | nil => simp [bumpR, stackRecordBitLen, bitLen_RO]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t
          simp [bumpR, stackRecordBitLen, bitLen_RO]; omega

/-! ### 10. Reusable `CounterHalfUpdate` Building Blocks -/

private theorem chu_prefix {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (X : List (Tok × ℕ)) : CounterHalfUpdate spec X X 0 0 false :=
  Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_pop_pushL1 (u : List (TokL × ℕ)) (n : ℕ) (rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (pushL1 n rest)
      (stackRecordBitLen specL u) n false := by
  cases n with
  | zero => exact Or.inl ⟨u, [], rest, rfl, rfl, rfl, rfl, rfl⟩
  | succ n' =>
      cases rest with
      | nil =>
          refine Or.inl ⟨u, [(.L1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [stackRecordBitLen, bitLen_L1]
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨u, [], .L1, d, d + n' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [specL]; omega
              · simp [specL, stackRecordBitLen]; omega
              · exact (decide_eq_false (by omega)).symm
          | L0 =>
              refine Or.inl ⟨u, [(.L1, n')], (.L0, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
              simp [stackRecordBitLen, bitLen_L1]
          | L011 =>
              refine Or.inl ⟨u, [(.L1, n')], (.L011, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
              simp [stackRecordBitLen, bitLen_L1]

private theorem chu_pushL011 (q : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (pushL011 q L) 0 (3 * q) false := by
  cases q with
  | zero => exact chu_refl specL L
  | succ q' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], [(.L011, q')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [stackRecordBitLen, bitLen_L011]
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | L011 =>
              refine Or.inr ⟨[], [], .L011, d, d + q' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [specL, stackRecordBitLen]; omega
              · simp [specL, stackRecordBitLen]; omega
              · exact (decide_eq_false (by omega)).symm
          | L0 =>
              refine Or.inl ⟨[], [(.L011, q')], (.L0, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
              simp [stackRecordBitLen, bitLen_L011]
          | L1 =>
              refine Or.inl ⟨[], [(.L011, q')], (.L1, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
              simp [stackRecordBitLen, bitLen_L011]

private theorem chu_pushL1_pushL011 (n q : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (pushL1 n (pushL011 q L)) 0 (n + 3 * q) false := by
  cases q with
  | zero =>
      have h := chu_pop_pushL1 [] n L
      simpa [pushL011, stackRecordBitLen] using h
  | succ q' =>
      cases n with
      | zero => simpa [pushL1] using chu_pushL011 (q' + 1) L
      | succ n' =>
          cases L with
          | nil =>
              refine Or.inl ⟨[], [(.L1, n'), (.L011, q')], [], rfl, rfl, rfl, ?_, rfl⟩
              simp [stackRecordBitLen, bitLen_L1, bitLen_L011]
          | cons p rs =>
              rcases p with ⟨t, d⟩
              cases t with
              | L011 =>
                  refine Or.inr ⟨[], [(.L1, n')], .L011, d, d + q' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
                  · have hsub : d - (d + q' + 1) = 0 := by omega
                    simp [stackRecordBitLen, hsub]
                  · simp only [stackRecordBitLen, bitLen_L1]
                    dsimp only [specL]
                    simp only [List.length_cons, List.length_nil]
                    omega
                  · exact (decide_eq_false (by omega)).symm
              | L0 =>
                  refine Or.inl ⟨[], [(.L1, n'), (.L011, q')], (.L0, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
                  simp [stackRecordBitLen, bitLen_L1, bitLen_L011]
              | L1 =>
                  refine Or.inl ⟨[], [(.L1, n'), (.L011, q')], (.L1, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
                  simp [stackRecordBitLen, bitLen_L1, bitLen_L011]

private theorem chu_push01_pushL011 (q : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr peel,
      CounterHalfUpdate specL L (push01 (pushL011 q L)) rd wr peel ∧
      rd ≤ 1 ∧ wr ≤ 3 * q + 3 ∧
      (peel = true → stackRecordBitLen specL L < stackRecordBitLen specL (push01 (pushL011 q L))) := by
  cases q with
  | zero =>
      cases L with
      | nil =>
          refine ⟨0, 2, false,
            Or.inl ⟨[], [(.L0, 0), (.L1, 0)], [], rfl, rfl, rfl,
              by simp [stackRecordBitLen, bitLen_L0, bitLen_L1], rfl⟩,
            by omega, by omega, by simp⟩
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0 =>
              refine ⟨0, 2, false,
                Or.inl ⟨[], [(.L0, 0), (.L1, 0)], (.L0, d) :: rs, rfl, rfl, rfl,
                  by simp [stackRecordBitLen, bitLen_L0, bitLen_L1], rfl⟩,
                by omega, by omega, by simp⟩
          | L011 =>
              refine ⟨0, 2, false,
                Or.inl ⟨[], [(.L0, 0), (.L1, 0)], (.L011, d) :: rs, rfl, rfl, rfl,
                  by simp [stackRecordBitLen, bitLen_L0, bitLen_L1], rfl⟩,
                by omega, by omega, by simp⟩
          | L1 =>
              match d with
              | 0 =>
                  cases rs with
                  | nil =>
                      refine ⟨1, 3, false,
                        Or.inl ⟨[(.L1, 0)], [(.L011, 0)], [], rfl, rfl,
                          by simp [stackRecordBitLen, bitLen_L1],
                          by simp [stackRecordBitLen, bitLen_L011], rfl⟩,
                        by omega, by omega, by simp⟩
                  | cons p2 rs2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | L011 =>
                          refine ⟨1, 3, false,
                            Or.inr ⟨[(.L1, 0)], [], .L011, d2, d2 + 1, rs2, rfl, rfl, by decide,
                              (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                              (decide_eq_false (by omega)).symm⟩,
                            by omega, by omega, by simp⟩
                      | L0 =>
                          refine ⟨1, 3, false,
                            Or.inl ⟨[(.L1, 0)], [(.L011, 0)], (.L0, d2) :: rs2, rfl, rfl,
                              by simp [stackRecordBitLen, bitLen_L1],
                              by simp [stackRecordBitLen, bitLen_L011], rfl⟩,
                            by omega, by omega, by simp⟩
                      | L1 =>
                          refine ⟨1, 3, false,
                            Or.inl ⟨[(.L1, 0)], [(.L011, 0)], (.L1, d2) :: rs2, rfl, rfl,
                              by simp [stackRecordBitLen, bitLen_L1],
                              by simp [stackRecordBitLen, bitLen_L011], rfl⟩,
                            by omega, by omega, by simp⟩
              | d' + 1 =>
                  refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.L011, 0)], .L1, d' + 1, d', rs, rfl, rfl, by decide,
                      by simp [specL, stackRecordBitLen],
                      by simp [stackRecordBitLen, bitLen_L011], rfl⟩,
                    by omega, by omega, ?_⟩
                  intro _
                  rw [pushL011, sbl_push01]; omega
  | succ q' =>
      cases L with
      | nil =>
          refine ⟨0, 3 * (q' + 1) + 2, false,
            Or.inl ⟨[], [(.L0, 0), (.L1, 0), (.L011, q')], [], rfl, rfl, rfl,
              by simp [stackRecordBitLen, bitLen_L0, bitLen_L1, bitLen_L011]; omega, rfl⟩,
            by omega, by omega, by simp⟩
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | L011 =>
              refine ⟨0, 3 * (q' + 1) + 2, false,
                Or.inr ⟨[], [(.L0, 0), (.L1, 0)], .L011, d, d + q' + 1, rs, rfl, rfl, by decide,
                  (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                  (by simp only [stackRecordBitLen, bitLen_L0, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                  (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, by simp⟩
          | L0 =>
              refine ⟨0, 3 * (q' + 1) + 2, false,
                Or.inl ⟨[], [(.L0, 0), (.L1, 0), (.L011, q')], (.L0, d) :: rs, rfl, rfl, rfl,
                  by simp [stackRecordBitLen, bitLen_L0, bitLen_L1, bitLen_L011]; omega, rfl⟩,
                by omega, by omega, by simp⟩
          | L1 =>
              refine ⟨0, 3 * (q' + 1) + 2, false,
                Or.inl ⟨[], [(.L0, 0), (.L1, 0), (.L011, q')], (.L1, d) :: rs, rfl, rfl, rfl,
                  by simp [stackRecordBitLen, bitLen_L0, bitLen_L1, bitLen_L011]; omega, rfl⟩,
                by omega, by omega, by simp⟩

private theorem chu_pop_pushBit0_noL1 (u : List (TokL × ℕ)) {Ls : List (TokL × ℕ)}
    (hne : ∀ d r, Ls ≠ (.L1, d) :: r) :
    CounterHalfUpdate specL (u ++ Ls) (pushBit0 Ls)
      (stackRecordBitLen specL u) 1 false ∨
    CounterHalfUpdate specL (u ++ Ls) (pushBit0 Ls)
      (stackRecordBitLen specL u) 0 false := by
  cases Ls with
  | nil => exact Or.inr (Or.inl ⟨u, [], [], by simp, rfl, rfl, rfl, rfl⟩)
  | cons p rs =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne d rs)
      | L0 =>
          refine Or.inl (Or.inr ⟨u, [], .L0, d, d + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩)
          · simp only [specL, List.length_cons, List.length_nil]; omega
          · simp only [specL, stackRecordBitLen, List.length_cons, List.length_nil]; omega
          · exact (decide_eq_false (by omega)).symm
      | L011 =>
          exact Or.inl (Or.inl ⟨u, [(.L0, 0)], (.L011, d) :: rs, rfl, rfl, rfl,
            by simp [stackRecordBitLen, bitLen_L0], rfl⟩)

private theorem chu_rep_bumpR (pfx : List (TokR × ℕ)) (delta : ℕ) (hd : 1 ≤ delta)
    (R : List (TokR × ℕ)) :
    ∃ wr, CounterHalfUpdate specR R (pfx ++ bumpR delta R) 0 wr false ∧
          wr ≤ stackRecordBitLen specR pfx + delta + 1 := by
  cases delta with
  | zero => omega
  | succ d' =>
      cases R with
      | nil =>
          refine ⟨stackRecordBitLen specR (pfx ++ [(.RO, d')]),
            Or.inl ⟨[], pfx ++ [(.RO, d')], [], rfl, by simp [bumpR], rfl, rfl, rfl⟩, ?_⟩
          rw [sbl_append]; simp [stackRecordBitLen, bitLen_RO]; omega
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t
          refine ⟨stackRecordBitLen specR pfx + (d' + 1),
            Or.inr ⟨[], pfx, .RO, d, d + d' + 1, rs, rfl, rfl, by decide,
              (by simp only [stackRecordBitLen]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
              (by dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
              (decide_eq_false (by omega)).symm⟩,
            by omega⟩

/-! ### 11. Exact Raw-TM Micro-Step & Inductive Sweep Theorems -/

private theorem mstep_cons {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step target_tm c₁ = some c₂)
    (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (n + 1) = some c₃ := by
  rw [show n + 1 = 1 + n by omega]
  exact multiStep_add c₁ c₂ c₃ 1 n h1 h2

private theorem mstep_0 (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private theorem raw_A0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨0, L, R⟩⟩ = some ⟨some 1, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_A1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some ⟨some 3, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some ⟨some 2, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some ⟨some 3, ⟨L.head, L.tail, (1 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some ⟨some 0, ⟨L.head, L.tail, (0 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some ⟨some 0, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some ⟨some 4, ⟨L.head, L.tail, (1 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some ⟨some 2, ⟨R.head, (0 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some ⟨some 5, ⟨L.head, L.tail, (1 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some ⟨some 0, ⟨L.head, L.tail, (0 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some ⟨some 1, ⟨L.head, L.tail, (0 : Fin 2) >> R⟩⟩ := rfl

private theorem step_C_0 (L : ListBlank (Fin 2)) :
    step target_tm (L {{2}}> default) = some (L <{{0}} default) := by
  show step target_tm ⟨some 2, ⟨(default : ListBlank (Fin 2)).head, L, (default : ListBlank (Fin 2)).tail⟩⟩ =
    some ⟨some 0, ⟨L.head, L.tail, default⟩⟩
  rw [head_default, tail_default, raw_C0, cons_zero_default]

private theorem step_C_111 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 3 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) := by
  have s1 : step target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_C1 L ((1 : Fin 2) >> (1 : Fin 2) >> R)
  have s2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _)))

theorem sweep_C_111 : ∀ (q : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (L {{2}}> ((([1, 1, 1] : List (Fin 2)) ^ q) +> R)) (3 * q) =
      some (((([0, 1, 1] : List (Fin 2)) ^ q) +> L) {{2}}> R)
  | 0, L, R => rfl
  | q + 1, L, R => by
      have h1 : 3 * (q + 1) = 3 + 3 * q := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha : multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ q) +> R))) 3 =
          some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((([1, 1, 1] : List (Fin 2)) ^ q) +> R)) :=
        step_C_111 L _
      have hb := sweep_C_111 q ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R
      have hc := multiStep_add _ _ _ 3 (3 * q) ha hb
      have hcomm : (([0, 1, 1] : List (Fin 2)) ^ q) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) = (([0, 1, 1] : List (Fin 2)) ^ (q + 1)) +> L := by
        have : ([0, 1, 1] : List (Fin 2)) ^ (q + 1) = (([0, 1, 1] : List (Fin 2)) ^ q) ++ [0, 1, 1] := by
          rw [list_repeat_add, list_repeat_one]
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc
      exact hc

private theorem step_C_10_nil (L : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> default)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> default) := by
  rw [cons_zero_default]
  have s1 : step target_tm (L {{2}}> ((1 : Fin 2) >> default)) =
      some (((1 : Fin 2) >> L) {{0}}> default) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_C1 L default
  have s2 : step target_tm (((1 : Fin 2) >> L) {{0}}> default) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> default) := by
    show step target_tm ⟨some 0, ⟨(default : ListBlank (Fin 2)).head, (1 : Fin 2) >> L, (default : ListBlank (Fin 2)).tail⟩⟩ = _
    rw [head_default, tail_default]; exact raw_A0 ((1 : Fin 2) >> L) default
  have s3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> default) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> default) := by
    show step target_tm ⟨some 1, ⟨(default : ListBlank (Fin 2)).head, (1 : Fin 2) >> (1 : Fin 2) >> L, (default : ListBlank (Fin 2)).tail⟩⟩ = _
    rw [head_default, tail_default]; exact raw_B0 ((1 : Fin 2) >> (1 : Fin 2) >> L) default
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _)))

private theorem step_C_101 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 4 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) := by
  have s1 : step target_tm (L {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_C1 L ((0 : Fin 2) >> (1 : Fin 2) >> R)
  have s2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R
  have s4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_cons s4 (mstep_0 _))))

private theorem step_C_110 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 4 =
      some (((1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
  have s1 : step target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_C1 L ((1 : Fin 2) >> (0 : Fin 2) >> R)
  have s2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> L) R
  have s4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_E1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_cons s4 (mstep_0 _))))

private theorem step_C_1110 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 6 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) := by
  have h1 := step_C_111 L ((0 : Fin 2) >> R)
  have s1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_C0 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R
  have s2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R
  exact multiStep_add _ _ _ 3 3 h1 (mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _))))

private theorem step_A_0 (L : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> L) <{{0}} default) 2 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> default) := by
  have s1 : step target_tm (((0 : Fin 2) >> L) <{{0}} default) =
      some (((1 : Fin 2) >> L) {{1}}> default) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A0 L default
  have s2 : step target_tm (((1 : Fin 2) >> L) {{1}}> default) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> default) := by
    show step target_tm ⟨some 1, ⟨(default : ListBlank (Fin 2)).head, (1 : Fin 2) >> L, (default : ListBlank (Fin 2)).tail⟩⟩ = _
    rw [head_default, tail_default]; exact raw_B0 ((1 : Fin 2) >> L) default
  exact mstep_cons s1 (mstep_cons s2 (mstep_0 _))

private theorem step_A_1 (L : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> L) <{{0}} default) 3 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
  have s1 : step target_tm (((1 : Fin 2) >> L) <{{0}} default) =
      some (((1 : Fin 2) >> L) {{3}}> default) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A1 L default
  have s2 : step target_tm (((1 : Fin 2) >> L) {{3}}> default) =
      some (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> default)) := by
    show step target_tm ⟨some 3, ⟨(default : ListBlank (Fin 2)).head, (1 : Fin 2) >> L, (default : ListBlank (Fin 2)).tail⟩⟩ = _
    rw [head_default, tail_default]; exact raw_D0 ((1 : Fin 2) >> L) default
  have s3 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> default)) =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_E1 L ((1 : Fin 2) >> default)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _)))

private theorem step_F_00 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) := by
  have s1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) =
      some (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_F0 ((0 : Fin 2) >> L) R
  have s2 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A0 L ((0 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B0 ((1 : Fin 2) >> L) R
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _)))

private theorem step_F_01 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 4 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
  have s1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) =
      some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_F0 ((1 : Fin 2) >> L) R
  have s2 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A1 L ((0 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D0 ((1 : Fin 2) >> L) R
  have s4 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_E1 L ((1 : Fin 2) >> R)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_cons s4 (mstep_0 _))))

private theorem step_F_10 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 6 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
  have s1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) =
      some (((0 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_F1 ((0 : Fin 2) >> L) R
  have s2 : step target_tm (((0 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B0 L ((0 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_C0 ((1 : Fin 2) >> L) R
  have s4 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_A1 L ((0 : Fin 2) >> R)
  have s5 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D0 ((1 : Fin 2) >> L) R
  have s6 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_E1 L ((1 : Fin 2) >> R)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_cons s4 (mstep_cons s5 (mstep_cons s6 (mstep_0 _))))))

private theorem step_F_1101 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 4 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have s1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_F1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) R
  have s2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B1 ((0 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have s3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)
  have s4 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_E1 L ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_cons s4 (mstep_0 _))))

private theorem step_F_111 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 3 =
      some (((0 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have s1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_F1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R
  have s2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have s3 : step target_tm (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_D1 L ((1 : Fin 2) >> (0 : Fin 2) >> R)
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _)))

private theorem halt_F_1100 (L R : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  refine ⟨⟨some 4, ⟨0, L, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R⟩⟩, ?_, rfl⟩
  have s1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_F1 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) R
  have s2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]; exact raw_B1 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have s3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some ⟨some 4, ⟨0, L, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R⟩⟩ := by
    have h := raw_D0 ((0 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)
    rw [ListBlank.head_cons, ListBlank.tail_cons]
    simpa only [ListBlank.head_cons, ListBlank.tail_cons] using h
  exact mstep_cons s1 (mstep_cons s2 (mstep_cons s3 (mstep_0 _)))

private theorem step_F_11_011011 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 10 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h1 := step_F_1101 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R
  have h2 := step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  exact multiStep_add _ _ _ 4 6 h1 h2

theorem sweep_F_11_pairs : ∀ (m : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ m) +> L)) <{{5}} R) (10 * m) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ m) +> R))
  | 0, L, R => rfl
  | m + 1, L, R => by
      have h1 : 10 * (m + 1) = 10 + 10 * m := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha := step_F_11_011011 ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ m) +> L) R
      have hb := sweep_F_11_pairs m L ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
      have hc := multiStep_add _ _ _ 10 (10 * m) ha hb
      have hcomm : (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R) =
          (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (m + 1)) +> R := by
        have : ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (m + 1) =
            (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ m) ++ [1, 1, 1, 1, 1, 0] := by
          rw [list_repeat_add, list_repeat_one]
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc
      exact hc

/-! ### 12. Trivial `GLCFinalStepDir` Lemmas -/

private def dirCheckC (q : Fin 6) (b : Fin 2) : Bool :=
  match target_tm q b with
  | none => true
  | some (q', a) =>
      match q' with
      | some qv => if qv = 2 then match a.dir with | Dir.right => true | Dir.left => false else true
      | none => true

private def dirCheckF (q : Fin 6) (b : Fin 2) : Bool :=
  match target_tm q b with
  | none => true
  | some (q', a) =>
      match q' with
      | some qv => if qv = 5 then match a.dir with | Dir.left => true | Dir.right => false else true
      | none => true

private theorem dirCheckC_all : ∀ (q : Fin 6) (b : Fin 2), dirCheckC q b = true := by decide
private theorem dirCheckF_all : ∀ (q : Fin 6) (b : Fin 2), dirCheckF q b = true := by decide

private theorem step_to_C_dir (qv : Fin 6) (Tp : Tape (Fin 2)) (c' : Cfg (Fin 2) (Fin 6))
    (hm : step target_tm ⟨some qv, Tp⟩ = some c') (hq : c'.q = some 2) :
    glcStepMoveDir target_tm ⟨some qv, Tp⟩ = some Dir.right := by
  rcases Tp with ⟨hd, l, r⟩
  have hc := dirCheckC_all qv hd
  dsimp only [step, glcStepMoveDir] at hm ⊢
  dsimp only [dirCheckC] at hc
  cases ht : target_tm qv hd with
  | none => rw [ht] at hm; simp at hm
  | some val =>
      rcases val with ⟨q', a⟩
      rw [ht] at hc hm
      simp only [Option.map_some, Option.some.injEq] at hm ⊢
      subst hm
      cases hq' : q' with
      | none => simp [hq'] at hq
      | some qval =>
          simp only [hq', Option.some.injEq] at hq
          subst hq
          simp only [hq', ↓reduceIte] at hc
          cases hd' : a.dir with
          | right => rfl
          | left => simp [hd'] at hc

private theorem step_to_F_dir (qv : Fin 6) (Tp : Tape (Fin 2)) (c' : Cfg (Fin 2) (Fin 6))
    (hm : step target_tm ⟨some qv, Tp⟩ = some c') (hq : c'.q = some 5) :
    glcStepMoveDir target_tm ⟨some qv, Tp⟩ = some Dir.left := by
  rcases Tp with ⟨hd, l, r⟩
  have hc := dirCheckF_all qv hd
  dsimp only [step, glcStepMoveDir] at hm ⊢
  dsimp only [dirCheckF] at hc
  cases ht : target_tm qv hd with
  | none => rw [ht] at hm; simp at hm
  | some val =>
      rcases val with ⟨q', a⟩
      rw [ht] at hc hm
      simp only [Option.map_some, Option.some.injEq] at hm ⊢
      subst hm
      cases hq' : q' with
      | none => simp [hq'] at hq
      | some qval =>
          simp only [hq', Option.some.injEq] at hq
          subst hq
          simp only [hq', ↓reduceIte] at hc
          cases hd' : a.dir with
          | left => rfl
          | right => simp [hd'] at hc

private theorem final_dir_to_C {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hm : multiStep target_tm c k = some c') (hq : c'.q = some 2) :
    GLCFinalStepDir target_tm c k Dir.right := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega, multiStep_succ] at hm
  cases hp : multiStep target_tm c k' with
  | none => rw [hp] at hm; simp at hm
  | some cp =>
      rw [hp] at hm
      simp only [Option.bind_some] at hm
      refine ⟨cp, by simpa [show k' + 1 - 1 = k' by omega] using hp, ?_⟩
      rcases cp with ⟨qp, Tp⟩
      cases qp with
      | none => simp [step] at hm
      | some qv => exact step_to_C_dir qv Tp c' hm hq

private theorem final_dir_to_F {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hm : multiStep target_tm c k = some c') (hq : c'.q = some 5) :
    GLCFinalStepDir target_tm c k Dir.left := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega, multiStep_succ] at hm
  cases hp : multiStep target_tm c k' with
  | none => rw [hp] at hm; simp at hm
  | some cp =>
      rw [hp] at hm
      simp only [Option.bind_some] at hm
      refine ⟨cp, by simpa [show k' + 1 - 1 = k' by omega] using hp, ?_⟩
      rcases cp with ⟨qp, Tp⟩
      cases qp with
      | none => simp [step] at hm
      | some qv => exact step_to_F_dir qv Tp c' hm hq

/-! ### 13. Convenience Constructors for `StrictCounterProgress` -/

private theorem mk_progress_no_peel
    {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    (hk : 1 ≤ k)
    (hm : multiStep target_tm (evalListCounterCfg s) k = some (evalListCounterCfg s'))
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (hdir : modeIsRight s.mode = modeIsRight s'.mode →
      if modeIsRight s.mode then
        s'.L = [] ∨ stackRecordBitLen specL s.L ≤ stackRecordBitLen specL s'.L
      else
        s'.R = [] ∨ stackRecordBitLen specR s.R ≤ stackRecordBitLen specR s'.R)
    (hfsd_L : modeIsRight s.mode = true → modeIsRight s'.mode = false →
      GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.left) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr,
           by simp, ?_, by simp, by simp⟩, hfsd_L, ?_⟩
  · intro heq
    have hd := hdir heq
    cases hr : modeIsRight s.mode <;> simp [hr, modePfxL, modePfxR, glcEffCushionLen] at hd ⊢
    · exact hd
    · exact hd
  · intro _ ht
    have hms : s'.mode = .mCR := by cases hsm : s'.mode <;> simp [modeIsRight, hsm] at ht; rfl
    exact final_dir_to_C hk hm (by simp [evalListCounterCfg, hms])

private theorem mk_progress_peelL_to_mCR
    {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hk : 1 ≤ k)
    (hsm : s.mode = .mFL ∨ s.mode = .mAL)
    (hsm' : s'.mode = .mCR)
    (hm : multiStep target_tm (evalListCounterCfg s) k = some (evalListCounterCfg s'))
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL peelL)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (htot : peelL = true →
      stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  have hr0 : modeIsRight s.mode = false := by rcases hsm with h | h <;> simp [h, modeIsRight]
  have hr1 : modeIsRight s'.mode = true := by simp [hsm', modeIsRight]
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, peelL, false, hL, hR, hrd, hwr,
           by simp, by simp [hr0, hr1], ?_, by simp⟩,
          by simp [hr0],
          fun _ _ => final_dir_to_C hk hm (by simp [evalListCounterCfg, hsm'])⟩
  intro hp
  right
  refine ⟨hr0, hr1, ?_⟩
  have ht := htot hp
  simp [modePfxL, modePfxR, glcEffCushionLen]
  omega

/-! ### 14. Main Inductive Simulation (`guarded_list_counter_step_sound`) & Halting -/

theorem step_sound_mCR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hv : validL L = true) {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMacro ⟨.mCR, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mCR, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mCR, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMacro, stepCR, Option.some.injEq] at hs
      subst hs
      refine ⟨by simp [sys, validState, hv], 1, ?_, step_C_0 (encCounterHalf specL L)⟩
      refine mk_progress_no_peel (by omega) (step_C_0 (encCounterHalf specL L))
        (chu_refl specL L) (chu_refl specR []) (by omega) (by omega)
        (by simp [modeIsRight]) ?_
      intro _ _
      exact ⟨evalListCounterCfg ⟨.mCR, L, []⟩, rfl,
        by dsimp only [evalListCounterCfg, encL_nil, encR_nil, glcStepMoveDir]; rw [head_default]; rfl⟩
  | cons r Rs =>
      rcases r with ⟨tr, d⟩
      cases tr
      set q := d / 3 with hq_def
      set rem := d % 3 with hrem_def
      have hdiv : d = 3 * q + rem := by omega
      have hrem_lt : rem < 3 := Nat.mod_lt d (by decide)
      have hLmid_v : validL (pushL011 q L) = true := validL_pushL011 q hv
      have hsw : multiStep target_tm
          (encCounterHalf specL L {{2}}> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ (rem + 1)) +> ((0 : Fin 2) >> encCounterHalf specR Rs))))
          (3 * q) =
          some (encCounterHalf specL (pushL011 q L) {{2}}> ((([1] : List (Fin 2)) ^ (rem + 1)) +> ((0 : Fin 2) >> encCounterHalf specR Rs))) := by
        rw [repeat_mul_three_ones, encL_pushL011]
        exact sweep_C_111 q (encCounterHalf specL L) _
      have hencR : encCounterHalf specR ((.RO, d) :: Rs) =
          (([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ (rem + 1)) +> ((0 : Fin 2) >> encCounterHalf specR Rs)) := by
        rw [encR_cons_eq, show d + 1 = 3 * q + (rem + 1) by omega, append_repeat_add [1] (3 * q) (rem + 1)]
      match hrem : rem with
      | 0 =>
          have hrem0 : d % 3 = 0 := hrem_def.symm
          cases Rs with
          | nil =>
              simp only [stepMacro, stepCR, hrem0, Option.some.injEq] at hs
              subst hs
              have htail : multiStep target_tm
                  (encCounterHalf specL (pushL011 q L) {{2}}> ((([1] : List (Fin 2)) ^ (0 + 1)) +> ((0 : Fin 2) >> encCounterHalf specR []))) 3 =
                  some (encCounterHalf specL (pushL1 3 (pushL011 q L)) {{2}}> encCounterHalf specR []) := by
                rw [encL_pushL1]; exact step_C_10_nil _
              have hm : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, [(.RO, d)]⟩) (3 * q + 3) =
                  some (evalListCounterCfg ⟨.mCR, pushL1 3 (pushL011 q L), []⟩) := by
                simp only [evalListCounterCfg]
                rw [hencR]
                exact multiStep_add _ _ _ (3 * q) 3 hsw htail
              refine ⟨by dsimp only [sys, validState]; exact validL_pushL1 3 hLmid_v, 3 * q + 3, ?_, hm⟩
              exact mk_progress_no_peel (by omega) hm
                (chu_pushL1_pushL011 3 q L)
                (chu_prefix specR [(.RO, d)] [] [])
                (by simp [stackRecordBitLen, bitLen_RO]; omega)
                (by simp [stackRecordBitLen]; omega)
                (fun _ => Or.inr (by simp [sbl_pushL1, sbl_pushL011]; omega))
                (by simp [modeIsRight])
          | cons r2 rs2 =>
              rcases r2 with ⟨tr2, d2⟩
              cases tr2
              simp only [stepMacro, stepCR, hrem0, Option.some.injEq] at hs
              subst hs
              have htail : multiStep target_tm
                  (encCounterHalf specL (pushL011 q L) {{2}}> ((([1] : List (Fin 2)) ^ (0 + 1)) +> ((0 : Fin 2) >> encCounterHalf specR ((.RO, d2) :: rs2)))) 4 =
                  some (encCounterHalf specL (push01 (pushL011 q L)) {{2}}> encCounterHalf specR ((.RO, d2) :: rs2)) := by
                rw [encL_push01, encR_cons_eq, list_repeat_succ, ListBlank.append_assoc]
                exact step_C_101 _ _
              have hm : multiStep target_tm
                  (evalListCounterCfg ⟨.mCR, L, (.RO, d) :: (.RO, d2) :: rs2⟩) (3 * q + 4) =
                  some (evalListCounterCfg ⟨.mCR, push01 (pushL011 q L), (.RO, d2) :: rs2⟩) := by
                simp only [evalListCounterCfg]
                rw [hencR]
                exact multiStep_add _ _ _ (3 * q) 4 hsw htail
              obtain ⟨rdL, wrL, peelL, hchuL, hrdL, hwrL, hgrowL⟩ := chu_push01_pushL011 q L
              refine ⟨by dsimp only [sys, validState]; exact validL_push01 hLmid_v, 3 * q + 4, ?_, hm⟩
              refine ⟨⟨by omega, rdL, wrL, d + 2, 0, peelL, false, hchuL,
                Or.inl ⟨[(.RO, d)], [], (.RO, d2) :: rs2, rfl, rfl, by simp [stackRecordBitLen, bitLen_RO], rfl, rfl⟩,
                by omega, by omega, by simp,
                ?_, ?_, by simp⟩, by simp [modeIsRight], by simp [modeIsRight]⟩
              · intro _; simp only [modeIsRight, ↓reduceIte, modePfxL, glcEffCushionLen]
                refine ⟨Or.inr ?_, trivial⟩
                rw [sbl_push01, sbl_pushL011]; omega
              · intro hp; left; simp [modePfxL, glcEffCushionLen]; exact hgrowL hp
      | 1 =>
          have hrem1 : d % 3 = 1 := hrem_def.symm
          simp only [stepMacro, stepCR, hrem1, Option.some.injEq] at hs
          subst hs
          have htail : multiStep target_tm
              (encCounterHalf specL (pushL011 q L) {{2}}> ((([1] : List (Fin 2)) ^ (1 + 1)) +> ((0 : Fin 2) >> encCounterHalf specR Rs))) 4 =
              some (encCounterHalf specL (pushL1 1 (pushL011 q L)) <{{5}} encCounterHalf specR (bumpR 2 Rs)) := by
            rw [encL_pushL1, encR_bumpR]; exact step_C_110 _ _
          have hm : multiStep target_tm
              (evalListCounterCfg ⟨.mCR, L, (.RO, d) :: Rs⟩) (3 * q + 4) =
              some (evalListCounterCfg ⟨.mFL, pushL1 1 (pushL011 q L), bumpR 2 Rs⟩) := by
            simp only [evalListCounterCfg]
            rw [hencR]
            exact multiStep_add _ _ _ (3 * q) 4 hsw htail
          refine ⟨by dsimp only [sys, validState]; exact validL_pushL1 1 hLmid_v, 3 * q + 4, ?_, hm⟩
          cases Rs with
          | nil =>
              exact mk_progress_no_peel (by omega) hm
                (chu_pushL1_pushL011 1 q L)
                (chu_prefix specR [(.RO, d)] [(.RO, 1)] [])
                (by simp [stackRecordBitLen, bitLen_RO]; omega)
                (by simp [stackRecordBitLen, bitLen_RO]; omega)
                (by simp [modeIsRight])
                (fun _ _ => final_dir_to_F (by omega) hm rfl)
          | cons p rs =>
              rcases p with ⟨tp, dp⟩
              cases tp
              have hchuR : CounterHalfUpdate specR ((.RO, d) :: (.RO, dp) :: rs) ((.RO, dp + 2) :: rs) (d + 2) 2 false :=
                Or.inr ⟨[(.RO, d)], [], .RO, dp, dp + 2, rs, rfl, rfl, by decide,
                  (by simp only [stackRecordBitLen, bitLen_RO]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                  (by simp only [stackRecordBitLen]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                  (decide_eq_false (by omega)).symm⟩
              exact mk_progress_no_peel (by omega) hm
                (chu_pushL1_pushL011 1 q L)
                hchuR
                (by omega) (by omega) (by simp [modeIsRight])
                (fun _ _ => final_dir_to_F (by omega) hm rfl)
      | 2 =>
          have hrem2 : d % 3 = 2 := hrem_def.symm
          simp only [stepMacro, stepCR, hrem2, Option.some.injEq] at hs
          subst hs
          have htail : multiStep target_tm
              (encCounterHalf specL (pushL011 q L) {{2}}> ((([1] : List (Fin 2)) ^ (2 + 1)) +> ((0 : Fin 2) >> encCounterHalf specR Rs))) 6 =
              some (encCounterHalf specL (pushL1 4 (pushL011 q L)) {{2}}> encCounterHalf specR Rs) := by
            rw [encL_pushL1]; exact step_C_1110 _ _
          have hm : multiStep target_tm
              (evalListCounterCfg ⟨.mCR, L, (.RO, d) :: Rs⟩) (3 * q + 6) =
              some (evalListCounterCfg ⟨.mCR, pushL1 4 (pushL011 q L), Rs⟩) := by
            simp only [evalListCounterCfg]
            rw [hencR]
            exact multiStep_add _ _ _ (3 * q) 6 hsw htail
          refine ⟨by dsimp only [sys, validState]; exact validL_pushL1 4 hLmid_v, 3 * q + 6, ?_, hm⟩
          exact mk_progress_no_peel (by omega) hm
            (chu_pushL1_pushL011 4 q L)
            (chu_prefix specR [(.RO, d)] [] Rs)
            (by simp [stackRecordBitLen, bitLen_RO]; omega)
            (by simp [stackRecordBitLen]; omega)
            (fun _ => Or.inr (by simp [sbl_pushL1, sbl_pushL011]; omega))
            (by simp [modeIsRight])
      | _ + 3 => omega

theorem sweep_F_11_L011 (d2 : ℕ) (Ls2 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    let k_blk := d2 + 1
    let mm := k_blk / 2
    if k_blk % 2 = 1 then
      multiStep target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L011, d2) :: Ls2)) <{{5}} encCounterHalf specR R)
        (10 * mm + 4) =
        some (encCounterHalf specL (pushL1 1 Ls2) <{{5}}
          encCounterHalf specR ((.RO, 2) :: (List.replicate mm (.RO, 4) ++ R)))
    else
      multiStep target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L011, d2) :: Ls2)) <{{5}} encCounterHalf specR R)
        (10 * mm) =
        some (encCounterHalf specL (pushL1 2 Ls2) <{{5}}
          encCounterHalf specR (List.replicate mm (.RO, 4) ++ R)) := by
  intro k_blk mm
  split_ifs with hodd
  · have hblk : d2 + 1 = 2 * mm + 1 := by omega
    rw [encL_cons_L011, hblk, append_repeat_add [0, 1, 1] (2 * mm) 1, repeat_mul_two_011]
    have ha := sweep_F_11_pairs mm ((([0, 1, 1] : List (Fin 2)) ^ 1) +> encCounterHalf specL Ls2) (encCounterHalf specR R)
    have hb := step_F_1101 ((1 : Fin 2) >> encCounterHalf specL Ls2) ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ mm) +> encCounterHalf specR R)
    have hc := multiStep_add _ _ _ (10 * mm) 4 ha hb
    rw [encL_pushL1, encR_cons_eq, encR_rep_RO4]
    exact hc
  · have hblk : d2 + 1 = 2 * mm := by omega
    rw [encL_cons_L011, hblk, repeat_mul_two_011]
    have ha := sweep_F_11_pairs mm (encCounterHalf specL Ls2) (encCounterHalf specR R)
    rw [encL_pushL1, encR_rep_RO4]
    exact ha

theorem step_sound_mAL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvR : R.isEmpty = true) (hv : validL L = true) {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMacro ⟨.mAL, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mAL, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mAL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | cons _ _ => simp at hvR
  | nil =>
      cases L with
      | nil =>
          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
          have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, [], []⟩) 2 =
              some (evalListCounterCfg ⟨.mCR, [(.L1, 1)], []⟩) := by
            simp only [evalListCounterCfg, encL_nil, encR_nil]
            conv_lhs => rw [← cons_zero_default]
            exact step_A_0 default
          refine ⟨by decide, 2, ?_, hm⟩
          exact mk_progress_no_peel (by omega) hm
            (chu_prefix specL [] [(.L1, 1)] [])
            (chu_refl specR []) (by simp [stackRecordBitLen]) (by simp [stackRecordBitLen, bitLen_L1]) (by simp [modeIsRight]) (by simp [modeIsRight])
      | cons p Ls =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0 =>
              cases d with
              | zero =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L0, 0) :: Ls, []⟩) 2 =
                      some (evalListCounterCfg ⟨.mCR, pushL1 2 Ls, []⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L0, encL_pushL1, encL_nil, encR_nil]
                    exact step_A_0 (encCounterHalf specL Ls)
                  refine ⟨by simp [sys, validState, validL_pushL1 2 (validL_tail hv)], 2, ?_, hm⟩
                  exact mk_progress_no_peel (by omega) hm
                    (chu_pop_pushL1 [(.L0, 0)] 2 Ls) (chu_refl specR [])
                    (by simp [stackRecordBitLen, bitLen_L0]) (by omega)
                    (by simp [modeIsRight]) (by simp [modeIsRight])
              | succ d' =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hv_rem : validL ((.L0, d') :: Ls) = true := by
                    cases Ls with | nil => simp [validL] at hv | cons _ _ => simpa [validL] using hv
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L0, d' + 1) :: Ls, []⟩) 2 =
                      some (evalListCounterCfg ⟨.mCR, pushL1 2 ((.L0, d') :: Ls), []⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L0, encL_pushL1, encL_nil, encR_nil]
                    rw [show d' + 1 + 1 = 1 + (d' + 1) by omega, append_repeat_add [0] 1 (d' + 1)]
                    exact step_A_0 _
                  refine ⟨by simp [sys, validState, validL_pushL1 2 hv_rem], 2, ?_, hm⟩
                  have hL : CounterHalfUpdate specL ((.L0, d' + 1) :: Ls) ((.L1, 1) :: (.L0, d') :: Ls) 1 2
                      (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                    refine Or.inr ⟨[], [(.L1, 1)], .L0, d' + 1, d', Ls, rfl, rfl, by decide,
                      (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                      (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                  exact mk_progress_peelL_to_mCR (by omega) (Or.inr rfl) rfl hm hL (chu_refl specR [])
                    (by omega) (by omega)
                    (fun _ => by simp [pushL1, stackRecordBitLen, bitLen_L0, bitLen_L1]; omega)
          | L011 =>
              cases d with
              | zero =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L011, 0) :: Ls, []⟩) 2 =
                      some (evalListCounterCfg ⟨.mCR, pushL1 4 Ls, []⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L011, encL_pushL1, encL_nil, encR_nil]
                    exact step_A_0 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls)
                  refine ⟨by simp [sys, validState, validL_pushL1 4 (validL_tail hv)], 2, ?_, hm⟩
                  exact mk_progress_no_peel (by omega) hm
                    (chu_pop_pushL1 [(.L011, 0)] 4 Ls) (chu_refl specR [])
                    (by simp [stackRecordBitLen, bitLen_L011]) (by omega)
                    (by simp [modeIsRight]) (by simp [modeIsRight])
              | succ d' =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hv_rem : validL ((.L011, d') :: Ls) = true := by
                    cases Ls with | nil => rfl | cons _ _ => simpa [validL] using hv
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L011, d' + 1) :: Ls, []⟩) 2 =
                      some (evalListCounterCfg ⟨.mCR, pushL1 4 ((.L011, d') :: Ls), []⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L011, encL_pushL1, encL_nil, encR_nil]
                    rw [show d' + 1 + 1 = 1 + (d' + 1) by omega, append_repeat_add [0, 1, 1] 1 (d' + 1)]
                    exact step_A_0 _
                  refine ⟨by simp [sys, validState, validL_pushL1 4 hv_rem], 2, ?_, hm⟩
                  have hL : CounterHalfUpdate specL ((.L011, d' + 1) :: Ls) ((.L1, 3) :: (.L011, d') :: Ls) 3 4
                      (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                    refine Or.inr ⟨[], [(.L1, 3)], .L011, d' + 1, d', Ls, rfl, rfl, by decide,
                      (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                      (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                  exact mk_progress_peelL_to_mCR (by omega) (Or.inr rfl) rfl hm hL (chu_refl specR [])
                    (by omega) (by omega)
                    (fun _ => by simp [pushL1, stackRecordBitLen, bitLen_L011, bitLen_L1]; omega)
          | L1 =>
              match d with
              | 0 =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L1, 0) :: Ls, []⟩) 3 =
                      some (evalListCounterCfg ⟨.mFL, Ls, [(.RO, 1)]⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L1, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                    exact step_A_1 (encCounterHalf specL Ls)
                  refine ⟨by simp [sys, validState, validL_tail hv], 3, ?_, hm⟩
                  exact mk_progress_no_peel (by omega) hm
                    (chu_prefix specL [(.L1, 0)] [] Ls)
                    (chu_prefix specR [] [(.RO, 1)] [])
                    (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_RO])
                    (fun _ => Or.inr (by simp [stackRecordBitLen])) (by simp [modeIsRight])
              | 1 =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hv' : validL ((.L1, 0) :: Ls) = true := by
                    cases Ls with | nil => rfl | cons _ _ => simpa [validL] using hv
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L1, 1) :: Ls, []⟩) 3 =
                      some (evalListCounterCfg ⟨.mFL, (.L1, 0) :: Ls, [(.RO, 1)]⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L1, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                    exact step_A_1 ((1 : Fin 2) >> encCounterHalf specL Ls)
                  refine ⟨by simp [sys, validState, hv'], 3, ?_, hm⟩
                  exact mk_progress_no_peel (by omega) hm
                    (chu_prefix specL [(.L1, 1)] [(.L1, 0)] Ls)
                    (chu_prefix specR [] [(.RO, 1)] [])
                    (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_L1, bitLen_RO])
                    (fun _ => Or.inr (by simp [stackRecordBitLen])) (by simp [modeIsRight])
              | 2 =>
                  cases Ls with
                  | nil => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                  | cons p2 Ls2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => simp [validL] at hv
                      | L0 =>
                          cases d2 with
                          | succ _ => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                          | zero =>
                              cases Ls2 with
                              | nil => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                              | cons p3 Ls3 =>
                                  rcases p3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L0 | L011 => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                                  | L1 =>
                                      cases d3 with
                                      | succ _ => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                                      | zero =>
                                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                                          have hv3 : validL Ls3 = true := validL_tail (validL_tail (validL_tail hv))
                                          have hm : multiStep target_tm
                                              (evalListCounterCfg ⟨.mAL, (.L1, 2) :: (.L0, 0) :: (.L1, 0) :: Ls3, []⟩) 7 =
                                              some (evalListCounterCfg ⟨.mFL, Ls3, [(.RO, 2), (.RO, 1)]⟩) := by
                                            simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                                            have ha := step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls3)
                                            have hb := step_F_1101 (encCounterHalf specL Ls3) ((1 : Fin 2) >> (1 : Fin 2) >> default)
                                            exact multiStep_add _ _ _ 3 4 ha hb
                                          refine ⟨by simp [sys, validState, hv3], 7, ?_, hm⟩
                                          exact mk_progress_no_peel (by omega) hm
                                            (chu_prefix specL [(.L1, 2), (.L0, 0), (.L1, 0)] [] Ls3)
                                            (chu_prefix specR [] [(.RO, 2), (.RO, 1)] [])
                                            (by simp [stackRecordBitLen, bitLen_L1, bitLen_L0])
                                            (by simp [stackRecordBitLen, bitLen_RO])
                                            (fun _ => Or.inr (by simp [stackRecordBitLen]))
                                            (by simp [modeIsRight])
                      | L011 =>
                          set k_blk := d2 + 1 with hk_def
                          set mm := k_blk / 2
                          have hv2 : validL Ls2 = true := validL_tail (validL_tail hv)
                          have hsw_f := sweep_F_11_L011 d2 Ls2 [(.RO, 1)]
                          by_cases hodd : (d2 + 1) % 2 = 1
                          · simp only [stepMacro, stepAL, stepAL_L1_2, stepFL, stepFL_L1_0, stepFL_L1_1] at hs; simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
                            have h1 : multiStep target_tm
                                (evalListCounterCfg ⟨.mAL, (.L1, 2) :: (.L011, d2) :: Ls2, []⟩) 3 =
                                some (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L011, d2) :: Ls2)) <{{5}}
                                  encCounterHalf specR [(.RO, 1)]) := by
                              simp only [evalListCounterCfg, encL_cons_L1, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                              exact step_A_1 _
                            have h2 := hsw_f
                            dsimp only at h2
                            simp only [hodd, ↓reduceIte] at h2
                            have hm := multiStep_add _ _ _ 3 (10 * mm + 4) h1 h2
                            have hblk : d2 + 1 = 2 * mm + 1 := by omega
                            refine ⟨by simp [sys, validState, validL_pushL1 1 hv2], 3 + (10 * mm + 4), ?_, hm⟩
                            exact mk_progress_no_peel (by omega) hm
                              (chu_pop_pushL1 [(.L1, 2), (.L011, d2)] 1 Ls2)
                              (Or.inl ⟨[], (.RO, 2) :: (List.replicate mm (.RO, 4) ++ [(.RO, 1)]), [],
                                rfl, by simp [mm, k_blk], rfl, rfl, rfl⟩)
                              (by simp [stackRecordBitLen, bitLen_L1, bitLen_L011]; omega)
                              (by simp [stackRecordBitLen, sbl_append, sbl_rep_RO4, bitLen_RO]; omega)
                              (fun _ => Or.inr (by simp [stackRecordBitLen]))
                              (by simp [modeIsRight])
                          · simp only [stepMacro, stepAL, stepAL_L1_2, stepFL, stepFL_L1_0, stepFL_L1_1] at hs; simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
                            have h1 : multiStep target_tm
                                (evalListCounterCfg ⟨.mAL, (.L1, 2) :: (.L011, d2) :: Ls2, []⟩) 3 =
                                some (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L011, d2) :: Ls2)) <{{5}}
                                  encCounterHalf specR [(.RO, 1)]) := by
                              simp only [evalListCounterCfg, encL_cons_L1, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                              exact step_A_1 _
                            have h2 := hsw_f
                            dsimp only at h2
                            simp only [hodd, ↓reduceIte] at h2
                            have hm := multiStep_add _ _ _ 3 (10 * mm) h1 h2
                            have hblk : d2 + 1 = 2 * mm := by omega
                            refine ⟨by simp [sys, validState, validL_pushL1 2 hv2], 3 + 10 * mm, ?_, hm⟩
                            exact mk_progress_no_peel (by omega) hm
                              (chu_pop_pushL1 [(.L1, 2), (.L011, d2)] 2 Ls2)
                              (Or.inl ⟨[], List.replicate mm (.RO, 4) ++ [(.RO, 1)], [],
                                rfl, by simp [mm, k_blk], rfl, rfl, rfl⟩)
                              (by simp [stackRecordBitLen, bitLen_L1, bitLen_L011]; omega)
                              (by simp [sbl_append, sbl_rep_RO4, stackRecordBitLen, bitLen_RO]; omega)
                              (fun _ => Or.inr (by simp [stackRecordBitLen]))
                              (by simp [modeIsRight])
              | 3 =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L1, 3) :: Ls, []⟩) 6 =
                      some (evalListCounterCfg ⟨.mCR, pushBit0 Ls, [(.RO, 0), (.RO, 1)]⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L1, encL_pushBit0, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                    have ha := step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls)
                    have hb := step_F_111 (encCounterHalf specL Ls) ((1 : Fin 2) >> (1 : Fin 2) >> default)
                    exact multiStep_add _ _ _ 3 3 ha hb
                  have hne1 : ∀ dd rr, Ls ≠ (.L1, dd) :: rr := by
                    intro dd rr hr; rw [hr] at hv; simp [validL] at hv
                  refine ⟨by simp [sys, validState, validL_pushBit0 (validL_tail hv)], 6, ?_, hm⟩
                  rcases chu_pop_pushBit0_noL1 [(.L1, 3)] hne1 with hL | hL
                  · exact mk_progress_no_peel (by omega) hm hL
                      (chu_prefix specR [] [(.RO, 0), (.RO, 1)] [])
                      (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_RO])
                      (by simp [modeIsRight]) (by simp [modeIsRight])
                  · exact mk_progress_no_peel (by omega) hm hL
                      (chu_prefix specR [] [(.RO, 0), (.RO, 1)] [])
                      (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_RO])
                      (by simp [modeIsRight]) (by simp [modeIsRight])
              | d' + 4 =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hv_rem : validL ((.L1, d') :: Ls) = true := by
                    cases Ls with | nil => rfl | cons _ _ => simpa [validL] using hv
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L1, d' + 4) :: Ls, []⟩) 6 =
                      some (evalListCounterCfg ⟨.mCR, pushBit0 ((.L1, d') :: Ls), [(.RO, 0), (.RO, 1)]⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L1, encL_pushBit0, encR_cons_eq, encL_nil, encR_nil, cons_zero_default]
                    rw [show d' + 4 + 1 = 4 + (d' + 1) by omega, append_repeat_add [1] 4 (d' + 1)]
                    have ha := step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL Ls))
                    have hb := step_F_111 ((([1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL Ls) ((1 : Fin 2) >> (1 : Fin 2) >> default)
                    exact multiStep_add _ _ _ 3 3 ha hb
                  refine ⟨by simp [sys, validState, validL_pushBit0 hv_rem], 6, ?_, hm⟩
                  have hR : CounterHalfUpdate specR [] [(.RO, 0), (.RO, 1)] 0 5 false :=
                    Or.inl ⟨[], [(.RO, 0), (.RO, 1)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, bitLen_RO], rfl⟩
                  have htot_eq : stackRecordBitLen specL ((.L1, d' + 4) :: Ls) + stackRecordBitLen specR [] ≤
                      stackRecordBitLen specL (pushBit0 ((.L1, d') :: Ls)) + stackRecordBitLen specR [(.RO, 0), (.RO, 1)] := by
                    rw [sbl_pushBit0]; simp [stackRecordBitLen, bitLen_L1, bitLen_RO]; omega
                  cases d' with
                  | zero =>
                      exact mk_progress_no_peel (by omega) hm
                        (chu_prefix specL [(.L1, 4)] [(.L0, 0), (.L1, 0)] Ls)
                        hR (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_L0, bitLen_L1]) (by simp [modeIsRight]) (by simp [modeIsRight])
                  | succ d1 =>
                    cases d1 with
                    | zero =>
                      have hchu : CounterHalfUpdate specL ((.L1, 5) :: Ls) (pushL011 1 Ls) 6 3 false := by
                        cases Ls with
                        | nil => exact Or.inl ⟨[(.L1, 5)], [(.L011, 0)], [], rfl, rfl,
                            by simp [stackRecordBitLen, bitLen_L1], by simp [stackRecordBitLen, bitLen_L011], rfl⟩
                        | cons p2 rs2 =>
                            rcases p2 with ⟨t2, d2⟩
                            cases t2 with
                            | L011 =>
                                refine Or.inr ⟨[(.L1, 5)], [], .L011, d2, d2 + 1, rs2, rfl, rfl, by decide,
                                  (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                                  (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                                  (decide_eq_false (by omega)).symm⟩
                            | L0 => exact Or.inl ⟨[(.L1, 5)], [(.L011, 0)], (.L0, d2) :: rs2, rfl, rfl,
                                by simp [stackRecordBitLen, bitLen_L1], by simp [stackRecordBitLen, bitLen_L011], rfl⟩
                            | L1 => exact Or.inl ⟨[(.L1, 5)], [(.L011, 0)], (.L1, d2) :: rs2, rfl, rfl,
                                by simp [stackRecordBitLen, bitLen_L1], by simp [stackRecordBitLen, bitLen_L011], rfl⟩
                      exact mk_progress_no_peel (by omega) hm hchu hR (by omega) (by omega)
                        (by simp [modeIsRight]) (by simp [modeIsRight])
                    | succ d'' =>
                      have hL : CounterHalfUpdate specL ((.L1, d'' + 6) :: Ls) ((.L011, 0) :: (.L1, d'') :: Ls)
                          6 3 (decide (d'' < d'' + 6 ∧ 2 ≤ d'' + 6)) := by
                        refine Or.inr ⟨[], [(.L011, 0)], .L1, d'' + 6, d'', Ls, rfl, rfl, by decide,
                          (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                          (by simp only [stackRecordBitLen, bitLen_L011]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                      exact mk_progress_peelL_to_mCR (by omega) (Or.inr rfl) rfl hm hL hR
                        (by omega) (by omega) (fun _ => htot_eq)

theorem step_sound_mFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hv : validL L = true) {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMacro ⟨.mFL, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mFL, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mFL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, [], R⟩) 3 =
          some (evalListCounterCfg ⟨.mCR, [(.L1, 1)], R⟩) := by
        simp only [evalListCounterCfg, encL_nil, encR_nil]
        have h00 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
          rw [cons_zero_default, cons_zero_default]
        conv_lhs => rw [h00]
        exact step_F_00 default (encCounterHalf specR R)
      refine ⟨by simp [sys, validState, validL], 3, ?_, hm⟩
      exact mk_progress_no_peel (by omega) hm
        (chu_prefix specL [] [(.L1, 1)] [])
        (chu_refl specR R) (by simp [stackRecordBitLen]) (by simp [stackRecordBitLen, bitLen_L1]) (by simp [modeIsRight]) (by simp [modeIsRight])
  | cons p Ls =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0 =>
          match d with
          | 0 =>
              cases Ls with
              | nil => simp [validL] at hv
              | cons p2 Ls2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L0 => simp [validL] at hv
                  | L1 =>
                      have hd2 : d2 = 0 := by
                        simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
                      subst hd2
                      simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                      have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L0, 0) :: (.L1, 0) :: Ls2, R⟩) 4 =
                          some (evalListCounterCfg ⟨.mFL, Ls2, bumpR 2 R⟩) := by
                        simp only [evalListCounterCfg, encL_cons_L0, encL_cons_L1, encR_bumpR]
                        exact step_F_01 (encCounterHalf specL Ls2) (encCounterHalf specR R)
                      obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
                      have hgr := (sbl_bumpR 2 R (by decide)).1
                      refine ⟨by simp [sys, validState, validL_tail (validL_tail hv)], 4, ?_, hm⟩
                      exact mk_progress_no_peel (by omega) hm
                        (chu_prefix specL [(.L0, 0), (.L1, 0)] [] Ls2)
                        (by simpa using hchuR) (by simp [stackRecordBitLen, bitLen_L0, bitLen_L1]) (by simp [stackRecordBitLen] at hwrR ⊢; omega)
                        (fun _ => Or.inr (by dsimp only; omega)) (by simp [modeIsRight])
                  | L011 =>
                      cases d2 with
                      | zero =>
                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                          have hm : multiStep target_tm
                              (evalListCounterCfg ⟨.mFL, (.L0, 0) :: (.L011, 0) :: Ls2, R⟩) 3 =
                              some (evalListCounterCfg ⟨.mCR, pushL1 4 Ls2, R⟩) := by
                            simp only [evalListCounterCfg, encL_cons_L0, encL_cons_L011, encL_pushL1]
                            exact step_F_00 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls2) (encCounterHalf specR R)
                          refine ⟨by simp [sys, validState, validL_pushL1 4 (validL_tail (validL_tail hv))], 3, ?_, hm⟩
                          exact mk_progress_no_peel (by omega) hm
                            (chu_pop_pushL1 [(.L0, 0), (.L011, 0)] 4 Ls2) (chu_refl specR R)
                            (by simp [stackRecordBitLen, bitLen_L0, bitLen_L011]) (by omega)
                            (by simp [modeIsRight]) (by simp [modeIsRight])
                      | succ d2' =>
                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                          have hv_rem : validL ((.L011, d2') :: Ls2) = true := by
                            have hv2 := validL_tail hv
                            cases Ls2 with | nil => rfl | cons _ _ => simpa [validL] using hv2
                          have hm : multiStep target_tm
                              (evalListCounterCfg ⟨.mFL, (.L0, 0) :: (.L011, d2' + 1) :: Ls2, R⟩) 3 =
                              some (evalListCounterCfg ⟨.mCR, pushL1 4 ((.L011, d2') :: Ls2), R⟩) := by
                            simp only [evalListCounterCfg, encL_cons_L0, encL_cons_L011, encL_pushL1]
                            rw [show d2' + 1 + 1 = 1 + (d2' + 1) by omega, append_repeat_add [0, 1, 1] 1 (d2' + 1)]
                            exact step_F_00 _ (encCounterHalf specR R)
                          refine ⟨by simp [sys, validState, validL_pushL1 4 hv_rem], 3, ?_, hm⟩
                          have hL : CounterHalfUpdate specL ((.L0, 0) :: (.L011, d2' + 1) :: Ls2)
                              ((.L1, 3) :: (.L011, d2') :: Ls2) 4 4 (decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1)) := by
                            refine Or.inr ⟨[(.L0, 0)], [(.L1, 3)], .L011, d2' + 1, d2', Ls2, rfl, rfl, by decide,
                              (by simp only [stackRecordBitLen, bitLen_L0]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                          exact mk_progress_peelL_to_mCR (by omega) (Or.inl rfl) rfl hm hL (chu_refl specR R)
                            (by omega) (by omega)
                            (fun _ => by simp [pushL1, stackRecordBitLen, bitLen_L0, bitLen_L011, bitLen_L1]; omega)
          | 1 =>
              simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
              have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L0, 1) :: Ls, R⟩) 3 =
                  some (evalListCounterCfg ⟨.mCR, pushL1 2 Ls, R⟩) := by
                simp only [evalListCounterCfg, encL_cons_L0, encL_pushL1]
                exact step_F_00 (encCounterHalf specL Ls) (encCounterHalf specR R)
              refine ⟨by simp [sys, validState, validL_pushL1 2 (validL_tail hv)], 3, ?_, hm⟩
              exact mk_progress_no_peel (by omega) hm
                (chu_pop_pushL1 [(.L0, 1)] 2 Ls) (chu_refl specR R)
                (by simp [stackRecordBitLen, bitLen_L0]) (by omega)
                (by simp [modeIsRight]) (by simp [modeIsRight])
          | d' + 2 =>
              simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
              have hv_rem : validL ((.L0, d') :: Ls) = true := by
                cases Ls with | nil => simp [validL] at hv | cons _ _ => simpa [validL] using hv
              have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L0, d' + 2) :: Ls, R⟩) 3 =
                  some (evalListCounterCfg ⟨.mCR, pushL1 2 ((.L0, d') :: Ls), R⟩) := by
                simp only [evalListCounterCfg, encL_cons_L0, encL_pushL1]
                rw [show d' + 2 + 1 = 2 + (d' + 1) by omega, append_repeat_add [0] 2 (d' + 1)]
                exact step_F_00 _ (encCounterHalf specR R)
              refine ⟨by simp [sys, validState, validL_pushL1 2 hv_rem], 3, ?_, hm⟩
              have hL : CounterHalfUpdate specL ((.L0, d' + 2) :: Ls) ((.L1, 1) :: (.L0, d') :: Ls) 2 2
                  (decide (d' < d' + 2 ∧ 2 ≤ d' + 2)) := by
                refine Or.inr ⟨[], [(.L1, 1)], .L0, d' + 2, d', Ls, rfl, rfl, by decide,
                  (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                  (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
              exact mk_progress_peelL_to_mCR (by omega) (Or.inl rfl) rfl hm hL (chu_refl specR R)
                (by omega) (by omega)
                (fun _ => by simp [pushL1, stackRecordBitLen, bitLen_L0, bitLen_L1]; omega)
      | L011 =>
          cases d with
          | zero =>
              simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
              have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L011, 0) :: Ls, R⟩) 4 =
                  some (evalListCounterCfg ⟨.mFL, pushL1 1 Ls, bumpR 2 R⟩) := by
                simp only [evalListCounterCfg, encL_cons_L011, encL_pushL1, encR_bumpR]
                exact step_F_01 ((1 : Fin 2) >> encCounterHalf specL Ls) (encCounterHalf specR R)
              obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
              have hgr := (sbl_bumpR 2 R (by decide)).1
              refine ⟨by simp [sys, validState, validL_pushL1 1 (validL_tail hv)], 4, ?_, hm⟩
              exact mk_progress_no_peel (by omega) hm
                (chu_pop_pushL1 [(.L011, 0)] 1 Ls) (by simpa using hchuR)
                (by simp [stackRecordBitLen, bitLen_L011])
                (by simp [stackRecordBitLen] at hwrR; omega)
                (fun _ => Or.inr (by dsimp only; omega)) (by simp [modeIsRight])
          | succ d' =>
              set k_blk := d' + 2
              set mm := k_blk / 2
              have hpre : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L011, d' + 1) :: Ls, R⟩) 10 =
                  some (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) <{{5}}
                    encCounterHalf specR (bumpR 4 R)) := by
                simp only [evalListCounterCfg, encL_cons_L011, encR_bumpR]
                rw [show d' + 1 + 1 = 2 + d' by omega, append_repeat_add [0, 1, 1] 2 d']
                have ha' : multiStep target_tm
                    (((([0, 1, 1] : List (Fin 2)) ^ 2) +> ((([0, 1, 1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) <{{5}} encCounterHalf specR R) 4 =
                    some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) <{{5}}
                      ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) :=
                  step_F_01 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) (encCounterHalf specR R)
                have hb := step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d') +> encCounterHalf specL Ls)) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
                exact multiStep_add _ _ _ 4 6 ha' hb
              by_cases hev : (d' + 2) % 2 = 0
              · simp only [stepMacro, stepFL] at hs; simp only [hev, ↓reduceIte, Option.some.injEq] at hs; subst hs
                have hm_ge : 1 ≤ mm := by omega
                have hd' : d' = 2 * (mm - 1) := by omega
                have hm : multiStep target_tm
                    (evalListCounterCfg ⟨.mFL, (.L011, d' + 1) :: Ls, R⟩) (10 * mm) =
                    some (evalListCounterCfg ⟨.mFL, pushL1 2 Ls, List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R⟩) := by
                  have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L011, d' + 1) :: Ls, R⟩) 10 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (mm - 1)) +> encCounterHalf specL Ls)) <{{5}}
                        encCounterHalf specR (bumpR 4 R)) := by
                    rw [← repeat_mul_two_011, ← hd']; exact hpre
                  have hsw := sweep_F_11_pairs (mm - 1) (encCounterHalf specL Ls) (encCounterHalf specR (bumpR 4 R))
                  have hc := multiStep_add _ _ _ 10 (10 * (mm - 1)) hpre' hsw
                  rw [show 10 + 10 * (mm - 1) = 10 * mm by omega] at hc
                  have hLout : ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls) = encCounterHalf specL (pushL1 2 Ls) := by
                    rw [encL_pushL1]; rfl
                  rw [hLout, ← encR_rep_RO4 (mm - 1) (bumpR 4 R)] at hc
                  exact hc
                obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR (List.replicate (mm - 1) (.RO, 4)) 4 (by decide) R
                have hgr := (sbl_bumpR 4 R (by decide)).1
                refine ⟨by simp [sys, validState, validL_pushL1 2 (validL_tail hv)], 10 * mm, ?_, hm⟩
                exact mk_progress_no_peel (by omega) hm
                  (chu_pop_pushL1 [(.L011, d' + 1)] 2 Ls) hchuR
                  (by simp [stackRecordBitLen, bitLen_L011]; omega)
                  (by rw [sbl_rep_RO4] at hwrR; omega)
                  (fun _ => Or.inr (by dsimp only; rw [sbl_append]; omega)) (by simp [modeIsRight])
              · simp only [stepMacro, stepFL] at hs; simp only [hev, ↓reduceIte, Option.some.injEq] at hs; subst hs
                have hm_ge : 1 ≤ mm := by omega
                have hd' : d' = 2 * (mm - 1) + 1 := by omega
                have hm : multiStep target_tm
                    (evalListCounterCfg ⟨.mFL, (.L011, d' + 1) :: Ls, R⟩) (10 * mm + 4) =
                    some (evalListCounterCfg ⟨.mFL, pushL1 1 Ls,
                      (.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R)⟩) := by
                  have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L011, d' + 1) :: Ls, R⟩) 10 =
                      some (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (mm - 1)) +>
                        ((([0, 1, 1] : List (Fin 2)) ^ 1) +> encCounterHalf specL Ls))) <{{5}}
                        encCounterHalf specR (bumpR 4 R)) := by
                    rw [← repeat_mul_two_011, ← append_repeat_add [0, 1, 1] (2 * (mm - 1)) 1, ← hd']; exact hpre
                  have hsw := sweep_F_11_pairs (mm - 1) ((([0, 1, 1] : List (Fin 2)) ^ 1) +> encCounterHalf specL Ls)
                    (encCounterHalf specR (bumpR 4 R))
                  have hc1 := multiStep_add _ _ _ 10 (10 * (mm - 1)) hpre' hsw
                  have hfin := step_F_1101 ((1 : Fin 2) >> encCounterHalf specL Ls)
                    ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (mm - 1)) +> encCounterHalf specR (bumpR 4 R))
                  have hc2 := multiStep_add _ _ _ (10 + 10 * (mm - 1)) 4 hc1 hfin
                  rw [show 10 + 10 * (mm - 1) + 4 = 10 * mm + 4 by omega] at hc2
                  have hLout : ((1 : Fin 2) >> encCounterHalf specL Ls) = encCounterHalf specL (pushL1 1 Ls) := by
                    rw [encL_pushL1]; rfl
                  have hRout : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                      ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (mm - 1)) +> encCounterHalf specR (bumpR 4 R)) =
                      encCounterHalf specR ((.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R)) := by
                    rw [encR_cons_eq, encR_rep_RO4]; rfl
                  rw [hLout, hRout] at hc2
                  exact hc2
                obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR ((.RO, 2) :: List.replicate (mm - 1) (.RO, 4)) 4 (by decide) R
                have hgr := (sbl_bumpR 4 R (by decide)).1
                refine ⟨by simp [sys, validState, validL_pushL1 1 (validL_tail hv)], 10 * mm + 4, ?_, hm⟩
                exact mk_progress_no_peel (by omega) hm
                  (chu_pop_pushL1 [(.L011, d' + 1)] 1 Ls) hchuR
                  (by simp [stackRecordBitLen, bitLen_L011]; omega)
                  (by simp [stackRecordBitLen, bitLen_RO, sbl_rep_RO4] at hwrR; omega)
                  (fun _ => Or.inr (by dsimp only; simp [stackRecordBitLen, sbl_append]; omega)) (by simp [modeIsRight])
      | L1 =>
          match d with
          | 0 =>
              cases Ls with
              | nil =>
                  simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, [(.L1, 0)], R⟩) 6 =
                      some (evalListCounterCfg ⟨.mFL, [], bumpR 2 R⟩) := by
                    simp only [evalListCounterCfg, encL_cons_L1, encL_nil, encR_nil, encR_bumpR]
                    have h10 : ((([1] : List (Fin 2)) ^ 1) +> (default : ListBlank (Fin 2))) = (1 : Fin 2) >> (0 : Fin 2) >> default := by
                      change (1 : Fin 2) >> (default : ListBlank (Fin 2)) = _; rw [cons_zero_default]
                    conv_lhs => rw [h10]
                    exact step_F_10 default (encCounterHalf specR R)
                  obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
                  have hgr := (sbl_bumpR 2 R (by decide)).1
                  refine ⟨by simp [sys, validState, validL], 6, ?_, hm⟩
                  exact mk_progress_no_peel (by omega) hm
                    (chu_prefix specL [(.L1, 0)] [] [])
                    (by simpa using hchuR) (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen] at hwrR ⊢; omega)
                    (fun _ => Or.inr (by dsimp only; omega)) (by simp [modeIsRight])
              | cons p2 Ls2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => simp [validL] at hv
                  | L0 =>
                      match d2 with
                      | 0 =>
                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                          have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L0, 0) :: Ls2, R⟩) 6 =
                              some (evalListCounterCfg ⟨.mFL, Ls2, bumpR 2 R⟩) := by
                            simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, encR_bumpR]
                            exact step_F_10 (encCounterHalf specL Ls2) (encCounterHalf specR R)
                          obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
                          have hgr := (sbl_bumpR 2 R (by decide)).1
                          refine ⟨by simp [sys, validState, validL_tail (validL_tail hv)], 6, ?_, hm⟩
                          exact mk_progress_no_peel (by omega) hm
                            (chu_prefix specL [(.L1, 0), (.L0, 0)] [] Ls2)
                            (by simpa using hchuR) (by simp [stackRecordBitLen, bitLen_L1, bitLen_L0]) (by simp [stackRecordBitLen] at hwrR ⊢; omega)
                            (fun _ => Or.inr (by dsimp only; omega)) (by simp [modeIsRight])
                      | 1 =>
                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                          have hv' : validL ((.L0, 0) :: Ls2) = true := by
                            have hv2 := validL_tail hv
                            cases Ls2 with | nil => simp [validL] at hv2 | cons _ _ => simpa [validL] using hv2
                          have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L0, 1) :: Ls2, R⟩) 6 =
                              some (evalListCounterCfg ⟨.mFL, (.L0, 0) :: Ls2, bumpR 2 R⟩) := by
                            simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, encR_bumpR]
                            exact step_F_10 ((0 : Fin 2) >> encCounterHalf specL Ls2) (encCounterHalf specR R)
                          obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
                          have hgr := (sbl_bumpR 2 R (by decide)).1
                          refine ⟨by simp [sys, validState, hv'], 6, ?_, hm⟩
                          exact mk_progress_no_peel (by omega) hm
                            (chu_prefix specL [(.L1, 0), (.L0, 1)] [(.L0, 0)] Ls2)
                            (by simpa using hchuR) (by simp [stackRecordBitLen, bitLen_L1, bitLen_L0]) (by simp [stackRecordBitLen, bitLen_L0] at hwrR ⊢; omega)
                            (fun _ => Or.inr (by dsimp only; omega)) (by simp [modeIsRight])
                      | 2 =>
                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                          have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L0, 2) :: Ls2, R⟩) 9 =
                              some (evalListCounterCfg ⟨.mCR, pushL1 2 Ls2, bumpR 2 R⟩) := by
                            simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, encL_pushL1, encR_bumpR]
                            have ha := step_F_10 ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL Ls2) (encCounterHalf specR R)
                            have hb := step_F_00 (encCounterHalf specL Ls2) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
                            exact multiStep_add _ _ _ 6 3 ha hb
                          obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
                          refine ⟨by simp [sys, validState, validL_pushL1 2 (validL_tail (validL_tail hv))], 9, ?_, hm⟩
                          exact mk_progress_no_peel (by omega) hm
                            (chu_pop_pushL1 [(.L1, 0), (.L0, 2)] 2 Ls2) (by simpa using hchuR)
                            (by simp [stackRecordBitLen, bitLen_L1, bitLen_L0])
                            (by simp [stackRecordBitLen] at hwrR; omega)
                            (by simp [modeIsRight]) (by simp [modeIsRight])
                      | d2' + 3 =>
                          simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                          have hv_rem : validL ((.L0, d2') :: Ls2) = true := by
                            have hv2 := validL_tail hv
                            cases Ls2 with | nil => simp [validL] at hv2 | cons _ _ => simpa [validL] using hv2
                          have hm : multiStep target_tm
                              (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L0, d2' + 3) :: Ls2, R⟩) 9 =
                              some (evalListCounterCfg ⟨.mCR, pushL1 2 ((.L0, d2') :: Ls2), bumpR 2 R⟩) := by
                            simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, encL_pushL1, encR_bumpR]
                            rw [show d2' + 3 + 1 = 3 + (d2' + 1) by omega, append_repeat_add [0] 3 (d2' + 1)]
                            have ha := step_F_10 ((0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specL Ls2)) (encCounterHalf specR R)
                            have hb := step_F_00 ((([0] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specL Ls2) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
                            exact multiStep_add _ _ _ 6 3 ha hb
                          obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR [] 2 (by decide) R
                          have hgr := (sbl_bumpR 2 R (by decide)).1
                          refine ⟨by simp [sys, validState, validL_pushL1 2 hv_rem], 9, ?_, hm⟩
                          have hL : CounterHalfUpdate specL ((.L1, 0) :: (.L0, d2' + 3) :: Ls2)
                              ((.L1, 1) :: (.L0, d2') :: Ls2) 4 2 (decide (d2' < d2' + 3 ∧ 2 ≤ d2' + 3)) := by
                            refine Or.inr ⟨[(.L1, 0)], [(.L1, 1)], .L0, d2' + 3, d2', Ls2, rfl, rfl, by decide,
                              (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                          exact mk_progress_peelL_to_mCR (by omega) (Or.inl rfl) rfl hm hL (by simpa using hchuR)
                            (by omega) (by simp [stackRecordBitLen] at hwrR; omega)
                            (fun _ => by simp [pushL1, stackRecordBitLen, bitLen_L1, bitLen_L0]; omega)
                  | L011 =>
                      set k_blk := d2 + 1
                      set mm := k_blk / 2
                      have hv2 : validL Ls2 = true := validL_tail (validL_tail hv)
                      have hpre : multiStep target_tm
                          (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L011, d2) :: Ls2, R⟩) 6 =
                          some (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d2) +> encCounterHalf specL Ls2)) <{{5}}
                            encCounterHalf specR (bumpR 2 R)) := by
                        simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L011, encR_bumpR]
                        rw [show d2 + 1 = 1 + d2 by omega, append_repeat_add [0, 1, 1] 1 d2]
                        exact step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d2) +> encCounterHalf specL Ls2)) (encCounterHalf specR R)
                      by_cases hodd : (d2 + 1) % 2 = 1
                      · simp only [stepMacro, stepAL, stepAL_L1_2, stepFL, stepFL_L1_0, stepFL_L1_1] at hs; simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
                        have hd2 : d2 = 2 * mm := by omega
                        have hm : multiStep target_tm
                            (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L011, d2) :: Ls2, R⟩) (6 + 10 * mm) =
                            some (evalListCounterCfg ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ bumpR 2 R⟩) := by
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L011, d2) :: Ls2, R⟩) 6 =
                              some (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ mm) +> encCounterHalf specL Ls2)) <{{5}}
                                encCounterHalf specR (bumpR 2 R)) := by
                            rw [← repeat_mul_two_011, ← hd2]; exact hpre
                          have hsw := sweep_F_11_pairs mm (encCounterHalf specL Ls2) (encCounterHalf specR (bumpR 2 R))
                          have hc := multiStep_add _ _ _ 6 (10 * mm) hpre' hsw
                          have hLout : ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls2) = encCounterHalf specL (pushL1 2 Ls2) := by
                            rw [encL_pushL1]; rfl
                          rw [hLout, ← encR_rep_RO4 mm (bumpR 2 R)] at hc
                          exact hc
                        obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR (List.replicate mm (.RO, 4)) 2 (by decide) R
                        have hgr := (sbl_bumpR 2 R (by decide)).1
                        refine ⟨by simp [sys, validState, validL_pushL1 2 hv2], 6 + 10 * mm, ?_, hm⟩
                        exact mk_progress_no_peel (by omega) hm
                          (chu_pop_pushL1 [(.L1, 0), (.L011, d2)] 2 Ls2) hchuR
                          (by simp [stackRecordBitLen, bitLen_L1, bitLen_L011]; omega)
                          (by rw [sbl_rep_RO4] at hwrR; omega)
                          (fun _ => Or.inr (by dsimp only; rw [sbl_append]; omega)) (by simp [modeIsRight])
                      · simp only [stepMacro, stepAL, stepAL_L1_2, stepFL, stepFL_L1_0, stepFL_L1_1] at hs; simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
                        have hm_ge : 1 ≤ mm := by omega
                        have hd2 : d2 = 2 * (mm - 1) + 1 := by omega
                        have hm : multiStep target_tm
                            (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L011, d2) :: Ls2, R⟩) (10 * mm) =
                            some (evalListCounterCfg ⟨.mFL, pushL1 1 Ls2,
                              (.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 2 R)⟩) := by
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L011, d2) :: Ls2, R⟩) 6 =
                              some (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (mm - 1)) +>
                                ((([0, 1, 1] : List (Fin 2)) ^ 1) +> encCounterHalf specL Ls2))) <{{5}}
                                encCounterHalf specR (bumpR 2 R)) := by
                            rw [← repeat_mul_two_011, ← append_repeat_add [0, 1, 1] (2 * (mm - 1)) 1, ← hd2]; exact hpre
                          have hsw := sweep_F_11_pairs (mm - 1) ((([0, 1, 1] : List (Fin 2)) ^ 1) +> encCounterHalf specL Ls2)
                            (encCounterHalf specR (bumpR 2 R))
                          have hc1 := multiStep_add _ _ _ 6 (10 * (mm - 1)) hpre' hsw
                          have hfin := step_F_1101 ((1 : Fin 2) >> encCounterHalf specL Ls2)
                            ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (mm - 1)) +> encCounterHalf specR (bumpR 2 R))
                          have hc2 := multiStep_add _ _ _ (6 + 10 * (mm - 1)) 4 hc1 hfin
                          rw [show 6 + 10 * (mm - 1) + 4 = 10 * mm by omega] at hc2
                          have hLout : ((1 : Fin 2) >> encCounterHalf specL Ls2) = encCounterHalf specL (pushL1 1 Ls2) := by
                            rw [encL_pushL1]; rfl
                          have hRout : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                              ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (mm - 1)) +> encCounterHalf specR (bumpR 2 R)) =
                              encCounterHalf specR ((.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 2 R)) := by
                            rw [encR_cons_eq, encR_rep_RO4]; rfl
                          rw [hLout, hRout] at hc2
                          exact hc2
                        obtain ⟨wrR, hchuR, hwrR⟩ := chu_rep_bumpR ((.RO, 2) :: List.replicate (mm - 1) (.RO, 4)) 2 (by decide) R
                        have hgr := (sbl_bumpR 2 R (by decide)).1
                        refine ⟨by simp [sys, validState, validL_pushL1 1 hv2], 10 * mm, ?_, hm⟩
                        exact mk_progress_no_peel (by omega) hm
                          (chu_pop_pushL1 [(.L1, 0), (.L011, d2)] 1 Ls2) hchuR
                          (by simp [stackRecordBitLen, bitLen_L1, bitLen_L011]; omega)
                          (by simp [stackRecordBitLen, bitLen_RO, sbl_rep_RO4] at hwrR; omega)
                          (fun _ => Or.inr (by dsimp only; simp [stackRecordBitLen, sbl_append]; omega)) (by simp [modeIsRight])
          | 1 =>
              cases Ls with
              | nil => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | cons p2 Ls2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => simp [validL] at hv
                  | L0 =>
                      cases d2 with
                      | succ _ => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                      | zero =>
                          cases Ls2 with
                          | nil => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                          | cons p3 Ls3 =>
                              rcases p3 with ⟨t3, d3⟩
                              cases t3 with
                              | L0 | L011 => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                              | L1 =>
                                  cases d3 with
                                  | succ _ => simp [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                                  | zero =>
                                      simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
                                      have hv3 : validL Ls3 = true := validL_tail (validL_tail (validL_tail hv))
                                      have hm : multiStep target_tm
                                          (evalListCounterCfg ⟨.mFL, (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: Ls3, R⟩) 4 =
                                          some (evalListCounterCfg ⟨.mFL, Ls3, (.RO, 2) :: R⟩) := by
                                        simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, encR_cons_eq]
                                        exact step_F_1101 (encCounterHalf specL Ls3) (encCounterHalf specR R)
                                      refine ⟨by simp [sys, validState, hv3], 4, ?_, hm⟩
                                      exact mk_progress_no_peel (by omega) hm
                                        (chu_prefix specL [(.L1, 1), (.L0, 0), (.L1, 0)] [] Ls3)
                                        (chu_prefix specR [] [(.RO, 2)] R)
                                        (by simp [stackRecordBitLen, bitLen_L1, bitLen_L0])
                                        (by simp [stackRecordBitLen, bitLen_RO])
                                        (fun _ => Or.inr (by simp [stackRecordBitLen, bitLen_RO]))
                                        (by simp [modeIsRight])
                  | L011 =>
                      set k_blk := d2 + 1
                      set mm := k_blk / 2
                      have hv2 : validL Ls2 = true := validL_tail (validL_tail hv)
                      have hsw_f := sweep_F_11_L011 d2 Ls2 R
                      by_cases hodd : (d2 + 1) % 2 = 1
                      · simp only [stepMacro, stepAL, stepAL_L1_2, stepFL, stepFL_L1_0, stepFL_L1_1] at hs; simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
                        have hm : multiStep target_tm
                            (evalListCounterCfg ⟨.mFL, (.L1, 1) :: (.L011, d2) :: Ls2, R⟩) (10 * mm + 4) =
                            some (evalListCounterCfg ⟨.mFL, pushL1 1 Ls2,
                              (.RO, 2) :: (List.replicate mm (.RO, 4) ++ R)⟩) := by
                          have h2 := hsw_f
                          dsimp only at h2
                          simp only [hodd, ↓reduceIte] at h2
                          exact h2
                        have hblk : d2 + 1 = 2 * mm + 1 := by omega
                        refine ⟨by simp [sys, validState, validL_pushL1 1 hv2], 10 * mm + 4, ?_, hm⟩
                        exact mk_progress_no_peel (by omega) hm
                          (chu_pop_pushL1 [(.L1, 1), (.L011, d2)] 1 Ls2)
                          (Or.inl ⟨[], (.RO, 2) :: List.replicate mm (.RO, 4), R, rfl, rfl, rfl, rfl, rfl⟩)
                          (by simp [stackRecordBitLen, bitLen_L1, bitLen_L011]; omega)
                          (by simp [stackRecordBitLen, bitLen_RO, sbl_rep_RO4]; omega)
                          (fun _ => Or.inr (by dsimp only; simp [stackRecordBitLen, sbl_append]; omega))
                          (by simp [modeIsRight])
                      · simp only [stepMacro, stepAL, stepAL_L1_2, stepFL, stepFL_L1_0, stepFL_L1_1] at hs; simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
                        have hm_ge : 1 ≤ mm := by omega
                        have hm : multiStep target_tm
                            (evalListCounterCfg ⟨.mFL, (.L1, 1) :: (.L011, d2) :: Ls2, R⟩) (10 * mm) =
                            some (evalListCounterCfg ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ R⟩) := by
                          have h2 := hsw_f
                          dsimp only at h2
                          simp only [hodd, ↓reduceIte] at h2
                          exact h2
                        have hblk : d2 + 1 = 2 * mm := by omega
                        refine ⟨by simp [sys, validState, validL_pushL1 2 hv2], 10 * mm, ?_, hm⟩
                        exact mk_progress_no_peel (by omega) hm
                          (chu_pop_pushL1 [(.L1, 1), (.L011, d2)] 2 Ls2)
                          (Or.inl ⟨[], List.replicate mm (.RO, 4), R, rfl, rfl, rfl, rfl, rfl⟩)
                          (by simp [stackRecordBitLen, bitLen_L1, bitLen_L011]; omega)
                          (by rw [sbl_rep_RO4]; omega)
                          (fun _ => Or.inr (by dsimp only; simp [sbl_append]))
                          (by simp [modeIsRight])
          | 2 =>
              simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
              have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, 2) :: Ls, R⟩) 3 =
                  some (evalListCounterCfg ⟨.mCR, pushBit0 Ls, (.RO, 0) :: R⟩) := by
                simp only [evalListCounterCfg, encL_cons_L1, encL_pushBit0, encR_cons_eq]
                exact step_F_111 (encCounterHalf specL Ls) (encCounterHalf specR R)
              have hne1 : ∀ dd rr, Ls ≠ (.L1, dd) :: rr := by
                intro dd rr hr; rw [hr] at hv; simp [validL] at hv
              refine ⟨by simp [sys, validState, validL_pushBit0 (validL_tail hv)], 3, ?_, hm⟩
              rcases chu_pop_pushBit0_noL1 [(.L1, 2)] hne1 with hL | hL
              · exact mk_progress_no_peel (by omega) hm hL
                  (chu_prefix specR [] [(.RO, 0)] R)
                  (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_RO])
                  (by simp [modeIsRight]) (by simp [modeIsRight])
              · exact mk_progress_no_peel (by omega) hm hL
                  (chu_prefix specR [] [(.RO, 0)] R)
                  (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_RO])
                  (by simp [modeIsRight]) (by simp [modeIsRight])
          | d' + 3 =>
              simp only [stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1, Option.some.injEq] at hs; subst hs
              have hv_rem : validL ((.L1, d') :: Ls) = true := by
                cases Ls with | nil => rfl | cons _ _ => simpa [validL] using hv
              have hm : multiStep target_tm (evalListCounterCfg ⟨.mFL, (.L1, d' + 3) :: Ls, R⟩) 3 =
                  some (evalListCounterCfg ⟨.mCR, pushBit0 ((.L1, d') :: Ls), (.RO, 0) :: R⟩) := by
                simp only [evalListCounterCfg, encL_cons_L1, encL_pushBit0, encR_cons_eq]
                rw [show d' + 3 + 1 = 3 + (d' + 1) by omega, append_repeat_add [1] 3 (d' + 1)]
                exact step_F_111 ((([1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL Ls) (encCounterHalf specR R)
              refine ⟨by simp [sys, validState, validL_pushBit0 hv_rem], 3, ?_, hm⟩
              have hR : CounterHalfUpdate specR R ((.RO, 0) :: R) 0 2 false :=
                Or.inl ⟨[], [(.RO, 0)], R, rfl, rfl, rfl, by simp [stackRecordBitLen, bitLen_RO], rfl⟩
              have htot_eq : stackRecordBitLen specL ((.L1, d' + 3) :: Ls) + stackRecordBitLen specR R ≤
                  stackRecordBitLen specL (pushBit0 ((.L1, d') :: Ls)) + stackRecordBitLen specR ((.RO, 0) :: R) := by
                rw [sbl_pushBit0]; simp [stackRecordBitLen, bitLen_L1, bitLen_RO]; omega
              match d' with
              | 0 =>
                  exact mk_progress_no_peel (by omega) hm
                    (chu_prefix specL [(.L1, 3)] [(.L0, 0), (.L1, 0)] Ls)
                    hR (by simp [stackRecordBitLen, bitLen_L1]) (by simp [stackRecordBitLen, bitLen_L0, bitLen_L1]) (by simp [modeIsRight]) (by simp [modeIsRight])
              | 1 =>
                  have hchu : CounterHalfUpdate specL ((.L1, 4) :: Ls) (pushL011 1 Ls) 5 3 false := by
                    cases Ls with
                    | nil => exact Or.inl ⟨[(.L1, 4)], [(.L011, 0)], [], rfl, rfl,
                        by simp [stackRecordBitLen, bitLen_L1], by simp [stackRecordBitLen, bitLen_L011], rfl⟩
                    | cons p2 rs2 =>
                        rcases p2 with ⟨t2, d2⟩
                        cases t2 with
                        | L011 =>
                            refine Or.inr ⟨[(.L1, 4)], [], .L011, d2, d2 + 1, rs2, rfl, rfl, by decide,
                              (by simp only [stackRecordBitLen, bitLen_L1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                              (decide_eq_false (by omega)).symm⟩
                        | L0 => exact Or.inl ⟨[(.L1, 4)], [(.L011, 0)], (.L0, d2) :: rs2, rfl, rfl,
                            by simp [stackRecordBitLen, bitLen_L1], by simp [stackRecordBitLen, bitLen_L011], rfl⟩
                        | L1 => exact Or.inl ⟨[(.L1, 4)], [(.L011, 0)], (.L1, d2) :: rs2, rfl, rfl,
                            by simp [stackRecordBitLen, bitLen_L1], by simp [stackRecordBitLen, bitLen_L011], rfl⟩
                  exact mk_progress_no_peel (by omega) hm hchu hR (by omega) (by omega)
                    (by simp [modeIsRight]) (by simp [modeIsRight])
              | d'' + 2 =>
                  have hL : CounterHalfUpdate specL ((.L1, d'' + 5) :: Ls) ((.L011, 0) :: (.L1, d'') :: Ls)
                      5 3 (decide (d'' < d'' + 5 ∧ 2 ≤ d'' + 5)) := by
                    refine Or.inr ⟨[], [(.L011, 0)], .L1, d'' + 5, d'', Ls, rfl, rfl, by decide,
                      (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                      (by simp only [stackRecordBitLen, bitLen_L011]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                  exact mk_progress_peelL_to_mCR (by omega) (Or.inl rfl) rfl hm hL hR
                    (by omega) (by omega) (fun _ => htot_eq)

theorem guarded_list_counter_step_sound :
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  intro ⟨m, L, R⟩ s' hv hs
  cases m with
  | mCR => exact step_sound_mCR L R (by simpa [sys, validState] using hv) hs
  | mFL => exact step_sound_mFL L R (by simpa [sys, validState] using hv) hs
  | mAL =>
      have hvs : R.isEmpty = true ∧ validL L = true := by
        simpa [sys, validState, Bool.and_eq_true] using hv
      exact step_sound_mAL L R hvs.1 hvs.2 hs

theorem guarded_list_counter_halt_sound :
    ∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone := by
  intro ⟨m, L, R⟩ hv hs
  cases m with
  | mCR =>
      cases R with
      | nil => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
      | cons r Rs =>
          rcases r with ⟨tr, d⟩; cases tr
          simp only [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
          split at hs
          · cases Rs <;> simp at hs
          · simp at hs
          · simp at hs
  | mAL =>
      have hvs : R.isEmpty = true ∧ validL L = true := by
        simpa [sys, validState, Bool.and_eq_true] using hv
      cases R with
      | cons _ _ => simp at hvs
      | nil =>
          cases L with
          | nil => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
          | cons p Ls =>
              rcases p with ⟨t, d⟩
              cases t with
              | L0 => cases d <;> simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | L011 => cases d <;> simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | L1 =>
                  match d with
                  | 0 | 1 | 3 | _ + 4 => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                  | 2 =>
                      have hpre : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L1, 2) :: Ls, []⟩) 3 =
                          some (((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
                        simp only [evalListCounterCfg, encL_cons_L1, encL_nil, encR_nil]
                        exact step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Ls)
                      cases Ls with
                      | nil =>
                          obtain ⟨cfg_h, hm2, hnone⟩ := halt_F_1100 default ((1 : Fin 2) >> (1 : Fin 2) >> default)
                          have h00 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
                            rw [cons_zero_default, cons_zero_default]
                          rw [encL_nil] at hpre
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mAL, [(.L1, 2)], []⟩) 3 =
                              some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
                            rw [← h00]; exact hpre
                          exact ⟨6, cfg_h, by decide, multiStep_add _ _ _ 3 3 hpre' hm2, hnone⟩
                      | cons p2 Ls2 =>
                          rcases p2 with ⟨t2, d2⟩
                          cases t2 with
                          | L1 => have := hvs.2; simp [validL] at this
                          | L011 =>
                              simp only [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                              split_ifs at hs
                          | L0 =>
                              cases d2 with
                              | succ d2' =>
                                  obtain ⟨cfg_h, hm2, hnone⟩ := halt_F_1100 ((([0] : List (Fin 2)) ^ d2') +> encCounterHalf specL Ls2) ((1 : Fin 2) >> (1 : Fin 2) >> default)
                                  rw [encL_cons_L0, show d2' + 1 + 1 = 2 + d2' by omega, append_repeat_add] at hpre
                                  exact ⟨6, cfg_h, by decide, multiStep_add _ _ _ 3 3 hpre hm2, hnone⟩
                              | zero =>
                                  cases Ls2 with
                                  | nil => have := validL_tail hvs.2; simp [validL] at this
                                  | cons p3 Ls3 =>
                                      rcases p3 with ⟨t3, d3⟩
                                      cases t3 with
                                      | L0 => have := validL_tail hvs.2; simp [validL] at this
                                      | L1 =>
                                          have hd3 : d3 = 0 := by
                                            have := validL_tail hvs.2
                                            simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at this
                                            exact this.1.2
                                          subst hd3
                                          simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                                      | L011 =>
                                          obtain ⟨cfg_h, hm2, hnone⟩ :=
                                            halt_F_1100 ((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d3) +> encCounterHalf specL Ls3)) ((1 : Fin 2) >> (1 : Fin 2) >> default)
                                          rw [encL_cons_L0, list_repeat_one, append_cons_lb, append_nil_lb,
                                              encL_cons_L011, list_repeat_succ, ListBlank.append_assoc] at hpre
                                          exact ⟨6, cfg_h, by decide, multiStep_add _ _ _ 3 3 hpre hm2, hnone⟩
  | mFL =>
      have hvL : validL L = true := by simpa [sys, validState] using hv
      cases L with
      | nil => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
      | cons p Ls =>
          rcases p with ⟨t, d⟩
          cases t with
          | L011 =>
              cases d with
              | zero => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | succ _ => simp only [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs; split_ifs at hs
          | L0 =>
              match d with
              | 1 | _ + 2 => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | 0 =>
                  cases Ls with
                  | nil => simp [validL] at hvL
                  | cons p2 Ls2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => simp [validL] at hvL
                      | L1 =>
                          have hd2 : d2 = 0 := by
                            simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at hvL; exact hvL.1.2
                          subst hd2; simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                      | L011 => cases d2 <;> simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
          | L1 =>
              match d with
              | 2 | _ + 3 => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | 0 =>
                  cases Ls with
                  | nil => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                  | cons p2 Ls2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => simp [validL] at hvL
                      | L011 => simp only [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs; split_ifs at hs
                      | L0 => match d2 with | 0 | 1 | 2 | _ + 3 => simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
              | 1 =>
                  cases Ls with
                  | nil =>
                      obtain ⟨cfg_h, hm, hnone⟩ := halt_F_1100 default (encCounterHalf specR R)
                      refine ⟨3, cfg_h, by decide, ?_, hnone⟩
                      simp only [evalListCounterCfg, encL_cons_L1, encL_nil, encR_nil]
                      have h00 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
                        rw [cons_zero_default, cons_zero_default]
                      rw [show ((([1] : List (Fin 2)) ^ 2) +> (default : ListBlank (Fin 2))) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default by
                        rw [← h00]; rfl]
                      exact hm
                  | cons p2 Ls2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => simp [validL] at hvL
                      | L011 => simp only [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs; split_ifs at hs
                      | L0 =>
                          cases d2 with
                          | succ d2' =>
                              obtain ⟨cfg_h, hm, hnone⟩ :=
                                halt_F_1100 ((([0] : List (Fin 2)) ^ d2') +> encCounterHalf specL Ls2) (encCounterHalf specR R)
                              refine ⟨3, cfg_h, by decide, ?_, hnone⟩
                              simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0]
                              rw [show d2' + 1 + 1 = 2 + d2' by omega, append_repeat_add [0] 2 d2']
                              exact hm
                          | zero =>
                              cases Ls2 with
                              | nil => have := validL_tail hvL; simp [validL] at this
                              | cons p3 Ls3 =>
                                  rcases p3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L0 => have := validL_tail hvL; simp [validL] at this
                                  | L1 =>
                                      have hd3 : d3 = 0 := by
                                        have := validL_tail hvL
                                        simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at this
                                        exact this.1.2
                                      subst hd3; simp [sys, stepMacro, stepCR, stepAL, stepAL_L1_2, stepFL, stepFL_L0_0, stepFL_L1_0, stepFL_L1_1] at hs
                                  | L011 =>
                                      obtain ⟨cfg_h, hm, hnone⟩ :=
                                        halt_F_1100 ((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d3) +> encCounterHalf specL Ls3)) (encCounterHalf specR R)
                                      refine ⟨3, cfg_h, by decide, ?_, hnone⟩
                                      simp only [evalListCounterCfg, encL_cons_L1, encL_cons_L0, list_repeat_one,
                                                 append_cons_lb, append_nil_lb, encL_cons_L011, list_repeat_succ,
                                                 ListBlank.append_assoc]
                                      exact hm

/-! ### 15. Blank-Tape Entry, Orbit Checkpoints, Unbounded Depth, and Parametric Sweep Family -/

theorem init_reaches_start : ReachesPlus target_tm (init []) (evalListCounterCfg startState) := by
  refine ⟨2, by decide, ?_⟩
  have h1 : step target_tm (init []) = some ⟨some 1, ⟨0, (1 : Fin 2) >> default, default⟩⟩ := rfl
  have h2 : step target_tm ⟨some 1, ⟨0, (1 : Fin 2) >> default, default⟩⟩ = some (evalListCounterCfg startState) := rfl
  exact multiStep_add _ _ _ 1 1 (multiStep_one_of_step h1) (multiStep_one_of_step h2)

private def orbitSt_0 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L1, 1)], []⟩
private def orbitSt_1 : GLCState ListCounterMode TokL TokR := ⟨.mAL, [(.L1, 1)], []⟩
private def orbitSt_2 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0)], [(.RO, 1)]⟩
private def orbitSt_10 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L1, 3), (.L0, 0), (.L1, 0)], [(.RO, 1)]⟩
private def orbitSt_20 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L1, 3), (.L011, 0), (.L1, 5)], []⟩
private def orbitSt_30 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 1)], [(.RO, 1)]⟩
private def orbitSt_40 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.RO, 4), (.RO, 1)]⟩
private def orbitSt_50 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 4), (.L011, 1), (.L1, 1)], [(.RO, 2), (.RO, 5)]⟩
private def orbitSt_60 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L011, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.RO, 5)]⟩
private def orbitSt_70 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [], [(.RO, 0), (.RO, 2), (.RO, 6), (.RO, 6), (.RO, 3)]⟩
private def orbitSt_80 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0)], [(.RO, 4), (.RO, 6), (.RO, 1)]⟩
private def orbitSt_90 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 4), (.RO, 5)]⟩
private def orbitSt_100 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 1)]⟩
private def orbitSt_105 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 4), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 2), (.RO, 11)]⟩
private def orbitSt_108 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 11)]⟩
private def orbitSt_110 : GLCState ListCounterMode TokL TokR := ⟨.mAL, [(.L1, 3), (.L011, 2), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], []⟩
private def orbitSt_120 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L1, 2), (.L011, 2), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], []⟩
private def orbitSt_130 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L1, 3), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], []⟩
private def orbitSt_140 : GLCState ListCounterMode TokL TokR := ⟨.mCR, [(.L0, 1), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 0), (.RO, 11)]⟩
private def orbitSt_150 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L0, 1), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 4), (.RO, 9)]⟩
private def orbitSt_154 : GLCState ListCounterMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.RO, 12), (.RO, 9)]⟩

private theorem iter_step_0_1 : iterGuardedMacro stepMacro 1 orbitSt_0 = some orbitSt_1 := rfl
private theorem iter_step_1_2 : iterGuardedMacro stepMacro 1 orbitSt_1 = some orbitSt_2 := rfl
private theorem iter_step_2_10 : iterGuardedMacro stepMacro 8 orbitSt_2 = some orbitSt_10 := rfl
private theorem iter_step_10_20 : iterGuardedMacro stepMacro 10 orbitSt_10 = some orbitSt_20 := rfl
private theorem iter_step_20_30 : iterGuardedMacro stepMacro 10 orbitSt_20 = some orbitSt_30 := rfl
private theorem iter_step_30_40 : iterGuardedMacro stepMacro 10 orbitSt_30 = some orbitSt_40 := rfl
private theorem iter_step_40_50 : iterGuardedMacro stepMacro 10 orbitSt_40 = some orbitSt_50 := rfl
private theorem iter_step_50_60 : iterGuardedMacro stepMacro 10 orbitSt_50 = some orbitSt_60 := rfl
private theorem iter_step_60_70 : iterGuardedMacro stepMacro 10 orbitSt_60 = some orbitSt_70 := rfl
private theorem iter_step_70_80 : iterGuardedMacro stepMacro 10 orbitSt_70 = some orbitSt_80 := rfl
private theorem iter_step_80_90 : iterGuardedMacro stepMacro 10 orbitSt_80 = some orbitSt_90 := rfl
private theorem iter_step_90_100 : iterGuardedMacro stepMacro 10 orbitSt_90 = some orbitSt_100 := rfl
private theorem iter_step_100_105 : iterGuardedMacro stepMacro 5 orbitSt_100 = some orbitSt_105 := rfl
private theorem iter_step_105_108 : iterGuardedMacro stepMacro 3 orbitSt_105 = some orbitSt_108 := rfl
private theorem iter_step_108_110 : iterGuardedMacro stepMacro 2 orbitSt_108 = some orbitSt_110 := rfl
private theorem iter_step_110_120 : iterGuardedMacro stepMacro 10 orbitSt_110 = some orbitSt_120 := rfl
private theorem iter_step_120_130 : iterGuardedMacro stepMacro 10 orbitSt_120 = some orbitSt_130 := rfl
private theorem iter_step_130_140 : iterGuardedMacro stepMacro 10 orbitSt_130 = some orbitSt_140 := rfl
private theorem iter_step_140_150 : iterGuardedMacro stepMacro 10 orbitSt_140 = some orbitSt_150 := rfl
private theorem iter_step_150_154 : iterGuardedMacro stepMacro 4 orbitSt_150 = some orbitSt_154 := rfl

private theorem iter_reach_0 : iterGuardedMacro stepMacro 0 startState = some orbitSt_0 := rfl
private theorem iter_reach_1 : iterGuardedMacro stepMacro 1 startState = some orbitSt_1 :=
  iter_add stepMacro 0 1 startState orbitSt_0 orbitSt_1 iter_reach_0 iter_step_0_1
private theorem iter_reach_2 : iterGuardedMacro stepMacro 2 startState = some orbitSt_2 :=
  iter_add stepMacro 1 1 startState orbitSt_1 orbitSt_2 iter_reach_1 iter_step_1_2
private theorem iter_reach_10 : iterGuardedMacro stepMacro 10 startState = some orbitSt_10 :=
  iter_add stepMacro 2 8 startState orbitSt_2 orbitSt_10 iter_reach_2 iter_step_2_10
private theorem iter_reach_20 : iterGuardedMacro stepMacro 20 startState = some orbitSt_20 :=
  iter_add stepMacro 10 10 startState orbitSt_10 orbitSt_20 iter_reach_10 iter_step_10_20
private theorem iter_reach_30 : iterGuardedMacro stepMacro 30 startState = some orbitSt_30 :=
  iter_add stepMacro 20 10 startState orbitSt_20 orbitSt_30 iter_reach_20 iter_step_20_30
private theorem iter_reach_40 : iterGuardedMacro stepMacro 40 startState = some orbitSt_40 :=
  iter_add stepMacro 30 10 startState orbitSt_30 orbitSt_40 iter_reach_30 iter_step_30_40
private theorem iter_reach_50 : iterGuardedMacro stepMacro 50 startState = some orbitSt_50 :=
  iter_add stepMacro 40 10 startState orbitSt_40 orbitSt_50 iter_reach_40 iter_step_40_50
private theorem iter_reach_60 : iterGuardedMacro stepMacro 60 startState = some orbitSt_60 :=
  iter_add stepMacro 50 10 startState orbitSt_50 orbitSt_60 iter_reach_50 iter_step_50_60
private theorem iter_reach_70 : iterGuardedMacro stepMacro 70 startState = some orbitSt_70 :=
  iter_add stepMacro 60 10 startState orbitSt_60 orbitSt_70 iter_reach_60 iter_step_60_70
private theorem iter_reach_80 : iterGuardedMacro stepMacro 80 startState = some orbitSt_80 :=
  iter_add stepMacro 70 10 startState orbitSt_70 orbitSt_80 iter_reach_70 iter_step_70_80
private theorem iter_reach_90 : iterGuardedMacro stepMacro 90 startState = some orbitSt_90 :=
  iter_add stepMacro 80 10 startState orbitSt_80 orbitSt_90 iter_reach_80 iter_step_80_90
private theorem iter_reach_100 : iterGuardedMacro stepMacro 100 startState = some orbitSt_100 :=
  iter_add stepMacro 90 10 startState orbitSt_90 orbitSt_100 iter_reach_90 iter_step_90_100
private theorem iter_reach_105 : iterGuardedMacro stepMacro 105 startState = some orbitSt_105 :=
  iter_add stepMacro 100 5 startState orbitSt_100 orbitSt_105 iter_reach_100 iter_step_100_105
private theorem iter_reach_108 : iterGuardedMacro stepMacro 108 startState = some orbitSt_108 :=
  iter_add stepMacro 105 3 startState orbitSt_105 orbitSt_108 iter_reach_105 iter_step_105_108
private theorem iter_reach_110 : iterGuardedMacro stepMacro 110 startState = some orbitSt_110 :=
  iter_add stepMacro 108 2 startState orbitSt_108 orbitSt_110 iter_reach_108 iter_step_108_110
private theorem iter_reach_120 : iterGuardedMacro stepMacro 120 startState = some orbitSt_120 :=
  iter_add stepMacro 110 10 startState orbitSt_110 orbitSt_120 iter_reach_110 iter_step_110_120
private theorem iter_reach_130 : iterGuardedMacro stepMacro 130 startState = some orbitSt_130 :=
  iter_add stepMacro 120 10 startState orbitSt_120 orbitSt_130 iter_reach_120 iter_step_120_130
private theorem iter_reach_140 : iterGuardedMacro stepMacro 140 startState = some orbitSt_140 :=
  iter_add stepMacro 130 10 startState orbitSt_130 orbitSt_140 iter_reach_130 iter_step_130_140
private theorem iter_reach_150 : iterGuardedMacro stepMacro 150 startState = some orbitSt_150 :=
  iter_add stepMacro 140 10 startState orbitSt_140 orbitSt_150 iter_reach_140 iter_step_140_150
private theorem iter_reach_154 : iterGuardedMacro stepMacro 154 startState = some orbitSt_154 :=
  iter_add stepMacro 150 4 startState orbitSt_150 orbitSt_154 iter_reach_150 iter_step_150_154

private def orbitSt_108_next : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L011, 2), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], []⟩

private theorem orbit_sw_multi :
    multiStep target_tm (evalListCounterCfg orbitSt_108) 15 =
      some (evalListCounterCfg orbitSt_108_next) := by
  have hsw := sweep_C_111 3 (encCounterHalf specL orbitSt_108.L)
    ((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> encCounterHalf specR []))
  have htail := step_C_1110 ((([0, 1, 1] : List (Fin 2)) ^ 3) +> encCounterHalf specL orbitSt_108.L)
    (encCounterHalf specR [])
  have hcomb := multiStep_add _ _ _ 9 6 hsw htail
  have hL : ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ 3) +> encCounterHalf specL orbitSt_108.L)) =
      encCounterHalf specL orbitSt_108_next.L := by
    rw [← encL_pushL011 3,
        show ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushL011 3 orbitSt_108.L)) =
          (([1] : List (Fin 2)) ^ 4) +> encCounterHalf specL (pushL011 3 orbitSt_108.L) from rfl,
        ← encL_pushL1 4]
    rfl
  have hR_in : encCounterHalf specR orbitSt_108.R =
      ((([1, 1, 1] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> encCounterHalf specR []))) := by
    change encCounterHalf specR [(.RO, 11)] = _
    rw [encR_cons_eq, show (11 : ℕ) + 1 = 3 * 3 + 3 by omega, append_repeat_add, repeat_mul_three_ones]
  simp only [evalListCounterCfg, orbitSt_108, orbitSt_108_next] at hcomb hL hR_in ⊢
  rw [hR_in]
  simpa only [hL] using hcomb

private theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mCR => exact ⟨0, orbitSt_0, by decide, iter_reach_0, rfl⟩
  | mAL => exact ⟨1, orbitSt_1, by decide, iter_reach_1, rfl⟩
  | mFL => exact ⟨2, orbitSt_2, by decide, iter_reach_2, rfl⟩

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r :=
  ⟨105, orbitSt_105, by decide, iter_reach_105, by decide,
   ⟨(.RO, 11), by simp [orbitSt_105], by decide⟩⟩

private theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) :=
  ⟨154, orbitSt_154, by decide, iter_reach_154, by decide,
   Or.inr ⟨(.RO, 12), by simp [orbitSt_154], by decide, by decide⟩⟩

private theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) :=
  ⟨108, orbitSt_108, orbitSt_108_next, 15,
   by decide, iter_reach_108, rfl, by decide, orbit_sw_multi,
   Or.inr ⟨⟨(.RO, 11), [], rfl,
          Or.inl ⟨[], by decide, by decide, rfl⟩⟩, by decide⟩⟩

private theorem unbounded_valid_depth :
    ∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  intro D
  refine ⟨⟨.mCR, [], List.replicate D (.RO, 0)⟩, rfl, ?_⟩
  simp

private theorem parametric_sweep_family :
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (s_fam n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (s_fam n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨
           (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R)) := by
  refine ⟨fun n => ⟨.mCR, [], [(.RO, 3 * (n + 1) + 2)]⟩, fun n => ?_⟩
  refine ⟨rfl, ⟨.mCR, [(.L1, 3), (.L011, n)], []⟩, 3 * (n + 1) + 6, ?_, by omega, ?_, ?_⟩
  · have hd : (3 * (n + 1) + 2) / 3 = n + 1 := by omega
    have hm : (3 * (n + 1) + 2) % 3 = 2 := by omega
    simp [sys, stepMacro, stepCR, hd, hm, pushL011, pushL1]
  · simp only [evalListCounterCfg]
    have hsw := sweep_C_111 (n + 1) (encCounterHalf specL []) ((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> default))
    have htail := step_C_1110 ((([0, 1, 1] : List (Fin 2)) ^ (n + 1)) +> encCounterHalf specL []) default
    have hcomb := multiStep_add _ _ _ (3 * (n + 1)) 6 hsw htail
    have hRin : encCounterHalf specR [(.RO, 3 * (n + 1) + 2)] =
        (([1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> ((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> default)) := by
      rw [encR_cons_eq, show 3 * (n + 1) + 2 + 1 = 3 * (n + 1) + 3 by omega,
          append_repeat_add, repeat_mul_three_ones]; rfl
    rw [hRin]
    have hLout : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ (n + 1)) +> encCounterHalf specL []) =
        encCounterHalf specL [(.L1, 3), (.L011, n)] := by
      rw [encL_cons_L1, encL_cons_L011]; rfl
    rw [hLout] at hcomb
    exact hcomb
  · right
    refine ⟨⟨(.RO, 3 * (n + 1) + 2), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [sys, topRecordBitLen, bitLen_RO]; omega

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm := by
  exact ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance, sys,
    evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes,
    audit_toks,
    audit_specL,
    audit_specR,
    audit_oriented_modes,
    audit_canonical,
    evalListCounterCfg_inj,
    Or.inr ⟨right_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide,
    by decide,
    init_reaches_start,
    modes_visited_witness,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB.PriorGuarded
