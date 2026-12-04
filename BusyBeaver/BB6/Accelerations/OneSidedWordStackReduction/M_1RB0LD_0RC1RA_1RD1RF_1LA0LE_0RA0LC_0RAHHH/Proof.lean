/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH.PriorGuarded

/-!
# Busy Beaver Machine `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

-- ============================================================================
-- Section 1: Purely Symbolic Data-Driven Guarded One-Sided Word-Stack System
-- ============================================================================

/-- Two nullary head modes of Holdout this machine (`1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`),
    eliminating 4 raw TM states (`B`, `C`, `E`, `F`). -/
inductive StackMode
  | mAR
  | mDL
  deriving DecidableEq, Repr

/-- Nowhere-dense left-stack tokens (`NoFactor [0, 0, 1]`, all `stride = 1`, `offset = 1`). -/
inductive TokL
  | L01
  | L1
  deriving DecidableEq, Repr

/-- Universal dense right-stack tokens (all `stride = 1`, `offset = 1`). -/
inductive TokR
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L01 => [0, 1]
    | .L1 => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R01 => [0, 1]
    | .R0 => [0]
    | .R1 => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := fun _ _ => true
  headOkR := fun m h =>
    match m, h with
    | .mDL, (.R1, _) :: _ => false
    | _, _ => true
  winOkL := fun (t₁, _) (t₂, _) _ => t₁ != t₂
  winOkR := fun (t₁, _) (t₂, _) _ =>
    match t₁, t₂ with
    | .R0, .R01 => true
    | .R0, _ => false
    | .R01, .R01 => false
    | .R1, .R1 => false
    | _, _ => true
  tailOkL := fun _ => true
  tailOkR := fun (t, _) =>
    match t with
    | .R0 => false
    | _ => true
  dfa := .leftSide {
    topDown := true
    seed := fun _ _ _ => 0
    step := fun q _ => q
    acc := fun _ _ => true
  }

def modeIsRight : StackMode → Bool
  | .mAR => true
  | .mDL => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (encGuardedHalf specL s.L) {{0}}> (encGuardedHalf specR s.R)
  | .mDL => (encGuardedHalf specL s.L) <{{3}} (encGuardedHalf specR s.R)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- Conversion between local `(StackMode, TokL, TokR)` and `PriorGuarded` equivalents.
def toPGMode : StackMode → PriorGuarded.ListCounterMode
  | .mAR => .mAR
  | .mDL => .mDL

def ofPGMode : PriorGuarded.ListCounterMode → StackMode
  | .mAR => .mAR
  | .mDL => .mDL

def toPGTokL : TokL → PriorGuarded.TokL
  | .L01 => .L01
  | .L1 => .L1

def ofPGTokL : PriorGuarded.TokL → TokL
  | .L01 => .L01
  | .L1 => .L1

def toPGTokR : TokR → PriorGuarded.TokR
  | .R01 => .R01
  | .R0 => .R0
  | .R1 => .R1

def ofPGTokR : PriorGuarded.TokR → TokR
  | .R01 => .R01
  | .R0 => .R0
  | .R1 => .R1

def toPGPairsL (L : List (TokL × ℕ)) : List (PriorGuarded.TokL × ℕ) :=
  L.map fun p => (toPGTokL p.1, p.2)

def ofPGPairsL (L : List (PriorGuarded.TokL × ℕ)) : List (TokL × ℕ) :=
  L.map fun p => (ofPGTokL p.1, p.2)

def toPGPairsR (R : List (TokR × ℕ)) : List (PriorGuarded.TokR × ℕ) :=
  R.map fun p => (toPGTokR p.1, p.2)

def ofPGPairsR (R : List (PriorGuarded.TokR × ℕ)) : List (TokR × ℕ) :=
  R.map fun p => (ofPGTokR p.1, p.2)

def toGLC (s : GuardedStackState StackMode TokL TokR) :
    GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR :=
  ⟨toPGMode s.mode, toPGPairsL s.L, toPGPairsR s.R⟩

def ofGLC (g : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    GuardedStackState StackMode TokL TokR :=
  ⟨ofPGMode g.mode, ofPGPairsL g.L, ofPGPairsR g.R⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (PriorGuarded.stepMacro (toGLC s)).map ofGLC

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1)], [(.R01, 1)]⟩

-- ============================================================================
-- Section 2: Exact Equivalence Between `guardSpec` / `evalStackCfg` & `PriorGuarded`
-- ============================================================================

private theorem target_tm_eq_grd : target_tm = PriorGuarded.target_tm :=
  by funext q a; rcases q with ⟨_ | _ | _ | _ | _ | _, _⟩ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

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

private theorem of_toPGPairsL (L : List (TokL × ℕ)) : ofPGPairsL (toPGPairsL L) = L := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      simp only [ofPGPairsL, toPGPairsL, List.map_cons, of_toPGTokL]
      exact congrArg ((t, d) :: ·) ih

private theorem to_ofPGPairsL (L : List (PriorGuarded.TokL × ℕ)) : toPGPairsL (ofPGPairsL L) = L := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      simp only [ofPGPairsL, toPGPairsL, List.map_cons, to_ofPGTokL]
      exact congrArg ((t, d) :: ·) ih

private theorem of_toPGPairsR (R : List (TokR × ℕ)) : ofPGPairsR (toPGPairsR R) = R := by
  induction R with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      simp only [ofPGPairsR, toPGPairsR, List.map_cons, of_toPGTokR]
      exact congrArg ((t, d) :: ·) ih

private theorem to_ofPGPairsR (R : List (PriorGuarded.TokR × ℕ)) : toPGPairsR (ofPGPairsR R) = R := by
  induction R with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨t, d⟩
      simp only [ofPGPairsR, toPGPairsR, List.map_cons, to_ofPGTokR]
      exact congrArg ((t, d) :: ·) ih

private theorem of_toGLC (s : GuardedStackState StackMode TokL TokR) : ofGLC (toGLC s) = s := by
  rcases s with ⟨m, L, R⟩
  simp [ofGLC, toGLC, of_toPGMode, of_toPGPairsL, of_toPGPairsR]

private theorem to_ofGLC (g : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    toGLC (ofGLC g) = g := by
  rcases g with ⟨m, L, R⟩
  simp [ofGLC, toGLC, to_ofPGMode, to_ofPGPairsL, to_ofPGPairsR]

private theorem checkWinTailL_eq (L : List (TokL × ℕ)) :
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L) =
      PriorGuarded.validL (toPGPairsL L) := by
  match L with
  | [] => rfl
  | [(_, _)] => rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      have ih := checkWinTailL_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;> rfl
      | cons f₃ rest₃ =>
          rcases f₃ with ⟨t₃, d₃⟩
          have ht01 : (TokL.L01 != TokL.L1) = true := rfl
          have ht10 : (TokL.L1 != TokL.L01) = true := rfl
          cases t₁ <;> cases t₂
          · rfl
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, ht01,
              toPGPairsL, toPGTokL, PriorGuarded.validL] using ih
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, ht10,
              toPGPairsL, toPGTokL, PriorGuarded.validL] using ih
          · rfl

private theorem checkWinTailR_eq (R : List (TokR × ℕ)) :
    (checkWordStackWindows guardSpec.winOkR R && checkWordStackTail guardSpec.tailOkR R) =
      PriorGuarded.validR (toPGPairsR R) := by
  match R with
  | [] => rfl
  | [(t, d)] => cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      have ih := checkWinTailR_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;> rfl
      | cons f₃ rest₃ =>
          rcases f₃ with ⟨t₃, d₃⟩
          cases t₁ <;> cases t₂
          · rfl
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, toPGPairsR, toPGTokR, PriorGuarded.validR] using ih
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, toPGPairsR, toPGTokR, PriorGuarded.validR] using ih
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, toPGPairsR, toPGTokR, PriorGuarded.validR] using ih
          · rfl
          · rfl
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, toPGPairsR, toPGTokR, PriorGuarded.validR] using ih
          · simpa [guardSpec, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, toPGPairsR, toPGTokR, PriorGuarded.validR] using ih
          · rfl

private theorem headOkR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    guardSpec.headOkR m ((R.take 2).map fun f => (f.1, tagWordStackCount f.2)) =
      (match toPGMode m with | .mDL => PriorGuarded.headNotR1 (toPGPairsR R) | .mAR => true) := by
  cases m with
  | mAR => rfl
  | mDL =>
      cases R with
      | nil => rfl
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem headOkL_true (m : StackMode) (h : List (TokL × WordStackCountTag)) :
    guardSpec.headOkL m h = true := rfl

private theorem tailL_true : ∀ L : List (TokL × ℕ), checkWordStackTail guardSpec.tailOkL L = true
  | [] => rfl
  | [_] => rfl
  | _ :: f₂ :: rest => tailL_true (f₂ :: rest)

private theorem evalOneSidedValid_iff_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ PriorGuarded.validState (toGLC s) = true := by
  have h1 := OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s
  have hL := checkWinTailL_eq s.L
  have hR := checkWinTailR_eq s.R
  have hHR := headOkR_eq s.mode s.R
  have htL := tailL_true s.L
  have hhL := headOkL_true s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2))
  rw [tailL_true, Bool.and_true] at hL
  rw [h1, hhL, htL, hHR]
  simp only [PriorGuarded.validState, toGLC, ← hL, ← hR, Bool.and_eq_true]
  constructor
  · rintro ⟨_, hheadR, hwinL, hwinR, _, htailR, _⟩
    exact ⟨⟨hwinL, hwinR, htailR⟩, hheadR⟩
  · rintro ⟨⟨hwinL, hwinR, htailR⟩, hheadR⟩
    exact ⟨trivial, hheadR, hwinL, hwinR, trivial, htailR, by simp [guardSpec, evalOneSidedDfa]⟩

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

-- ============================================================================
-- Section 3: Local Framing Hygiene (`NoAdjNonPrimRawNonComm`, `GuardedCoalescedWord`, etc.)
-- ============================================================================

private theorem valid_implies_winL {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackWindows guardSpec.winOkL s.L = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.1

private theorem valid_implies_winR {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackWindows guardSpec.winOkR s.R = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.2.1

private theorem valid_implies_tailR {s : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s = true) :
    checkWordStackTail guardSpec.tailOkR s.R = true :=
  (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv |>.2.2.2.2.2.1

-- Shared primitive-power cancellation helpers for `[0, 1]`, `[0]`, `[1]` concatenations.
private theorem pow_replicate {α : Type*} (x : α) (n : ℕ) :
    ([x] : List α) ^ n = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change [x] ++ ([x] : List α) ^ n = List.replicate (n + 1) x
      rw [ih, List.replicate_succ]
      rfl

private theorem pow_len {α : Type*} (w : List α) (n : ℕ) : (w ^ n).length = w.length * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (w ++ w ^ n).length = w.length * (n + 1)
      rw [List.length_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem list_pow_getElem_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 2 = 0 then (0 : Fin 2) else 1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      cases i with
      | zero => rfl
      | succ i =>
          cases i with
          | zero => rfl
          | succ i =>
              have hi' : i < 2 * m := by omega
              have h := ih i hi'
              change (([0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
                if (i + 2) % 2 = 0 then (0 : Fin 2) else 1
              simpa [Nat.add_mod] using h

private theorem list_pow_getElem_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; simp; exact hi) = x := by
  simp [pow_replicate]

private theorem rot_eq_period_lt' {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : i + p < w.length) :
    w[i]? = w[i + p]? := by
  have h := congrArg (fun l => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop, Nat.add_comm p i] at h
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

private theorem proper_power_witness {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p ≤ w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  by_cases hlen2 : w.length < 2
  · simp [hlen2] at h
  · simp only [hlen2, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨i, hi, hmod, hrot⟩
    have hlt : i + 1 < w.length := by omega
    have hdiv : i + 1 ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
    rcases hdiv with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · omega
      · omega
      · omega
    refine ⟨i + 1, by omega, ?_, hmod, hrot⟩
    rw [hq, Nat.mul_comm 2 (i + 1)]
    exact Nat.mul_le_mul_left (i + 1) hq2

private theorem list_pow_getElem?_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_01 m i hi]

private theorem list_pow_getElem?_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; simp; exact hi), list_pow_getElem_bit x m i hi]

private theorem get?_left {a b : List (Fin 2)} {i : ℕ} (hi : i < a.length) :
    (a ++ b)[i]? = a[i]? :=
  List.getElem?_append_left hi

private theorem get?_right {a b : List (Fin 2)} {i : ℕ} (ha : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? :=
  List.getElem?_append_right ha

private theorem not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b))
    · exact absurd hpp h
    · rfl
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([1] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : 2 * a ≤ p
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 1 b _ (by rw [hlen] at hp2; omega)] at heq
    cases heq
  · by_cases hpodd : p % 2 = 1
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a p (by omega)] at heq
      simp [hpodd] at heq
    · have hpeven : p % 2 = 0 := by omega
      rcases eq_or_lt_of_le hb with rfl | hb2
      · have : (2 * a + 1) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hpeven)
            (Nat.dvd_of_mod_eq_zero (by rw [hlen] at hmod; exact hmod)))
        omega
      · have hp2' : 2 ≤ p := by omega
        have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
          list_pow_getElem?_bit 1 b _ (by omega),
          get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 2) (by omega)] at heq
        have hp2e : (p - 2) % 2 = 0 := by omega
        simp [hp2e] at heq

private theorem not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b))
    · exact absurd hpp h
    · rfl
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([1] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := pow_len _ _
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by
    rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | hp2ge
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + 2 * b - 2 + p < _)
    have hp1' : p = 1 := hp1_eq.symm
    rw [hp1', get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_01 b _ (by omega), list_pow_getElem?_01 b _ (by omega)] at heq
    have h1 : (a + 2 * b - 2 - a) % 2 = 0 := by omega
    have h2 : (a + 2 * b - 2 + 1 - a) % 2 = 1 := by omega
    simp [h1, h2] at heq
  · rcases eq_or_lt_of_le ha with ha_eq | ha2
    · by_cases hpeven : p % 2 = 0
      · have : (1 + 2 * b) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hpeven)
            (Nat.dvd_of_mod_eq_zero (by simpa [hlen, ha_eq] using hmod)))
        omega
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega),
          get?_right (by rw [hlenA]; omega), hlenA,
          list_pow_getElem?_01 b (p - a) (by rw [hlen] at hp2; omega)] at heq
        have hpe : (p - a) % 2 = 0 := by omega
        simp [hpe] at heq
    · by_cases hpa : p < a
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
          list_pow_getElem?_01 b _ (by omega),
          get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a (p - 2) (by omega)] at heq
        have hpe : (a + 2 * b - p + (p - 2) - a) % 2 = 0 := by omega
        simp [hpe] at heq
      · by_cases hpe : (p - a) % 2 = 0
        · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
          rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega),
            get?_right (by rw [hlenA]; omega), hlenA,
            list_pow_getElem?_01 b (p - a) (by rw [hlen] at hp2; omega)] at heq
          simp [hpe] at heq
        · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
          rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 1 (by omega),
            get?_right (by rw [hlenA]; omega), hlenA,
            list_pow_getElem?_01 b (1 + p - a) (by rw [hlen] at hp2; omega)] at heq
          have h1e : (1 + p - a) % 2 = 0 := by omega
          simp [h1e] at heq

private theorem not_pp_0_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b))
    · exact absurd hpp h
    · rfl
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := pow_len _ _
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by
    rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | hp2ge
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + 2 * b - 2 + p < _)
    have hp1' : p = 1 := hp1_eq.symm
    rw [hp1', get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_01 b _ (by omega), list_pow_getElem?_01 b _ (by omega)] at heq
    have h1 : (a + 2 * b - 2 - a) % 2 = 0 := by omega
    have h2 : (a + 2 * b - 2 + 1 - a) % 2 = 1 := by omega
    simp [h1, h2] at heq
  · by_cases hpa : p < a
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
        list_pow_getElem?_01 b _ (by omega),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) (by omega)] at heq
      have hpo : (a + 2 * b - p + (p - 1) - a) % 2 = 1 := by omega
      simp [hpo] at heq
    · by_cases hpo : (p - a) % 2 = 1
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a 0 (by omega),
          get?_right (by rw [hlenA]; omega), hlenA,
          list_pow_getElem?_01 b (p - a) (by rw [hlen] at hp2; omega)] at heq
        simp [hpo] at heq
      · rcases eq_or_lt_of_le ha with ha_eq | ha2
        · have hp3 : 3 ≤ p := by omega
          have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
          rw [get?_right (by rw [hlenA]; omega), get?_right (by rw [hlenA]; omega), hlenA,
            list_pow_getElem?_01 b (2 - a) (by omega),
            list_pow_getElem?_01 b (2 + p - a) (by rw [hlen] at hp2; omega)] at heq
          have h1 : (2 - a) % 2 = 1 := by omega
          have h2 : (2 + p - a) % 2 = 0 := by omega
          simp [h1, h2] at heq
        · rcases eq_or_lt_of_le (Nat.le_of_not_lt hpa) with hpa_eq | hpa_gt
          · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
            rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
              list_pow_getElem?_01 b _ (by omega),
              get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) (by omega)] at heq
            have hpo1 : (a + 2 * b - p + (p - 1) - a) % 2 = 1 := by omega
            simp [hpo1] at heq
          · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
            rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a 1 (by omega),
              get?_right (by rw [hlenA]; omega), hlenA,
              list_pow_getElem?_01 b (1 + p - a) (by rw [hlen] at hp2; omega)] at heq
            have h1o : (1 + p - a) % 2 = 1 := by omega
            simp [h1o] at heq

private theorem not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b))
    · exact absurd hpp h
    · rfl
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([0] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 2 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  rcases eq_or_lt_of_le hp1 with hp1_eq | hp2ge
  · have hp1' : p = 1 := hp1_eq.symm
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, hp1', get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a 1 (by omega)] at heq
    cases heq
  · by_cases hpa : 2 * a ≤ p
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 1 + p < _)
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 1 (by omega),
        get?_right (by rw [hlenA]; omega), hlenA,
        list_pow_getElem?_bit 0 b (1 + p - 2 * a) (by rw [hlen] at hp2; omega)] at heq
      cases heq
    · by_cases hpodd : p % 2 = 1
      · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
        rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
          list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a p (by omega)] at heq
        simp [hpodd] at heq
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
          list_pow_getElem?_bit 0 b _ (by omega),
          get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 1) (by omega)] at heq
        have hp1o : (p - 1) % 2 = 1 := by omega
        simp [hp1o] at heq

private theorem not_pp_bit_bit {x y : Fin 2} (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b))
    · exact absurd hpp h
    · rfl
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p < a
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_bit y b _ (by omega),
      get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (p - 1) (by omega)] at heq
    exact hne (Option.some.inj heq).symm
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 0 (by omega),
      get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_bit y b (p - a) (by rw [hlen] at hp2; omega)] at heq
    exact hne (Option.some.inj heq)

private theorem valid_framesL : ∀ L : List (TokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _ => by
      refine ⟨by simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, ?_⟩
      cases t <;> exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin => by
      have htail := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesL ((t₂, d₂) :: rest) htail
      have hne : t₁ ≠ t₂ := by
        cases rest with
        | nil => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
        | cons _ _ => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specL] at hne ⊢
      refine ⟨⟨by simp [specL], fun _ => hne, hm⟩, ⟨by simp [specL], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest with
        | nil => trivial
        | cons _ _ => exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂
        · exact absurd rfl hne
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp
          cases hpp
        · simp only [specL, Nat.one_mul] at hpp
          rw [not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp
          cases hpp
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
      | R01 => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial,
          Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
      | R1 => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial,
          Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
      have htailt := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail
      have ⟨hm, hs0, htc, hnp, hn3, ha⟩ := valid_framesR ((t₂, d₂) :: rest) hwint htailt
      have hne : t₁ ≠ t₂ := by
        cases rest with
        | nil => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
        | cons _ _ => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, guardSpec] at hwin ⊢
      have hnc : specR.word t₁ ++ specR.word t₂ ≠ specR.word t₂ ++ specR.word t₁ := by
        cases t₁ <;> cases t₂ <;> simp [specR] at hne ⊢
      refine ⟨⟨by simp [specR], fun _ => hne, hm⟩, ⟨by simp [specR], hs0⟩, ?_, ?_, ?_, ha⟩
      · cases rest with
        | nil => trivial
        | cons _ _ => exact ⟨fun h => absurd h.1 hnc, htc⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, hnp⟩
        cases t₁ <;> cases t₂ <;> simp only [specR, Nat.one_mul] at hpp
        · exact absurd rfl hne
        · rw [not_pp_01_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_0_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            refine ⟨fun h => ?_, hn3⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specR] at h

private theorem not_infix_0101_of_all1 (k m : ℕ) :
    ¬ (([0, 1] : List (Fin 2)) ^ 2 <:+: (([1] : List (Fin 2)) ^ k).take m) := by
  intro ⟨p, s, heq⟩
  have h012 : (([0, 1] : List (Fin 2)) ^ 2) = [0, 1, 0, 1] := rfl
  have heq' : p ++ [0, 1, 0, 1] ++ s = List.replicate (min m k) 1 := by
    rw [h012, pow_replicate, List.take_replicate, List.append_assoc] at heq
    simpa [List.append_assoc] using heq
  have hmem0 : (0 : Fin 2) ∈ p ++ [0, 1, 0, 1] ++ s := by simp
  rw [heq', List.mem_replicate] at hmem0
  exact absurd hmem0.2 (by decide)

private theorem not_infix_0101_of_all0 (k m : ℕ) :
    ¬ (([0, 1] : List (Fin 2)) ^ 2 <:+: (([0] : List (Fin 2)) ^ k).take m) := by
  intro ⟨p, s, heq⟩
  have h012 : (([0, 1] : List (Fin 2)) ^ 2) = [0, 1, 0, 1] := rfl
  have heq' : p ++ [0, 1, 0, 1] ++ s = List.replicate (min m k) 0 := by
    rw [h012, pow_replicate, List.take_replicate] at heq
    simpa [List.append_assoc] using heq
  have hmem1 : (1 : Fin 2) ∈ p ++ [0, 1, 0, 1] ++ s := by simp
  rw [heq', List.mem_replicate] at hmem1
  exact absurd hmem1.2 (by decide)

private theorem not_infix_0101_of_all1_all0 (a b : ℕ) :
    ¬ (([0, 1] : List (Fin 2)) ^ 2 <:+: (List.replicate a (1 : Fin 2) ++ List.replicate b 0)) := by
  intro ⟨p, s, heq⟩
  have h012 : (([0, 1] : List (Fin 2)) ^ 2) = [0, 1, 0, 1] := rfl
  rw [h012] at heq
  set lhs := p ++ ([0, 1, 0, 1] ++ s)
  have heq' : lhs = List.replicate a 1 ++ List.replicate b 0 := by
    simpa [lhs, List.append_assoc] using heq
  have hlen_lhs : p.length + 1 < lhs.length := by simp [lhs]
  have hr0 : a ≤ p.length := by
    by_contra hlt
    have hlt' : p.length < (List.replicate a (1 : Fin 2)).length := by simp; omega
    have hg := congrArg (fun l => l[p.length]?) heq'
    rw [List.getElem?_eq_getElem (by omega : p.length < lhs.length),
      get?_left hlt', List.getElem?_eq_getElem hlt', List.getElem_replicate] at hg
    have hget0 : lhs[p.length]'(by omega) = 0 := by simp [lhs, List.getElem_append_right]
    rw [hget0] at hg
    cases hg
  have hr1 : (List.replicate a (1 : Fin 2)).length ≤ p.length + 1 := by simp; omega
  have hr1_len : p.length + 1 - a < (List.replicate b (0 : Fin 2)).length := by
    have := congrArg List.length heq'
    simp [lhs] at this
    simp; omega
  have hg1 := congrArg (fun l => l[p.length + 1]?) heq'
  rw [List.getElem?_eq_getElem hlen_lhs, get?_right hr1, List.length_replicate,
    List.getElem?_eq_getElem hr1_len, List.getElem_replicate] at hg1
  have hget1 : lhs[p.length + 1]'hlen_lhs = 1 := by simp [lhs, List.getElem_append_right]
  rw [hget1] at hg1
  cases hg1

private theorem takeNonTw_stop_zero {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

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

private theorem takeNonTw_step {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (tw t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) (k : ℕ)
    (hne : spec.word t ≠ spec.word tw) :
    takeNonTwPrefix spec tw ((t, d) :: rest) (k + 1) =
      ((spec.word t) ^ (spec.stride t * d + spec.offset t)).take (k + 1) ++
        takeNonTwPrefix spec tw rest
          (k + 1 - (((spec.word t) ^ (spec.stride t * d + spec.offset t)).take (k + 1)).length) := by
  change (if spec.word t ≠ spec.word tw then _ else []) = _
  simp [hne]

private theorem takeNonTw_L1_nil (d : ℕ) :
    takeNonTwPrefix specL .L01 [(.L1, d)] 6 = (([1] : List (Fin 2)) ^ (d + 1)).take 6 := by
  rw [takeNonTw_step specL .L01 .L1 d [] 5 (by decide)]
  rw [takeNonTw_stop specL .L01 [] _ trivial, List.append_nil]
  simp only [specL, Nat.one_mul]

private theorem takeNonTw_L1_L01 (d d₂ : ℕ) (rs : List (TokL × ℕ)) :
    takeNonTwPrefix specL .L01 ((.L1, d) :: (.L01, d₂) :: rs) 6 =
      (([1] : List (Fin 2)) ^ (d + 1)).take 6 := by
  rw [takeNonTw_step specL .L01 .L1 d ((.L01, d₂) :: rs) 5 (by decide)]
  rw [takeNonTw_stop specL .L01 ((.L01, d₂) :: rs) _ rfl, List.append_nil]
  simp only [specL, Nat.one_mul]

private theorem coalesced_L_of_winL : ∀ L : List (TokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true →
    GuardedCoalescedWord specL .L01 L
  | [], _ => trivial
  | (t, d) :: rest, hwin => by
      have ih := coalesced_L_of_winL rest (OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkL hwin)
      refine ⟨?_, ih⟩
      have hw : 3 * (specL.word .L01).length = 6 := rfl
      rw [hw]
      cases t with
      | L01 =>
          simp only [takeNonTwPrefix, ne_eq, not_true_eq_false, ↓reduceIte]
          intro ⟨p, s, heq⟩
          have h0 := congrArg List.length heq
          simp [pow_len, specL] at h0
      | L1 =>
          cases rest with
          | nil =>
              rw [takeNonTw_L1_nil]
              exact not_infix_0101_of_all1 (d + 1) 6
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L1 =>
                  cases rest₂ <;> simp [checkWordStackWindows, guardSpec] at hwin
              | L01 =>
                  rw [takeNonTw_L1_L01]
                  exact not_infix_0101_of_all1 (d + 1) 6

private theorem takeNonTw_R0_R01 (d d₂ : ℕ) (rs : List (TokR × ℕ)) :
    takeNonTwPrefix specR .R01 ((.R0, d) :: (.R01, d₂) :: rs) 6 =
      (([0] : List (Fin 2)) ^ (d + 1)).take 6 := by
  rw [takeNonTw_step specR .R01 .R0 d ((.R01, d₂) :: rs) 5 (by decide)]
  rw [takeNonTw_stop specR .R01 ((.R01, d₂) :: rs) _ rfl, List.append_nil]
  simp only [specR, Nat.one_mul]

private theorem takeNonTw_R1_nil (d : ℕ) :
    takeNonTwPrefix specR .R01 [(.R1, d)] 6 = (([1] : List (Fin 2)) ^ (d + 1)).take 6 := by
  rw [takeNonTw_step specR .R01 .R1 d [] 5 (by decide)]
  rw [takeNonTw_stop specR .R01 [] _ trivial, List.append_nil]
  simp only [specR, Nat.one_mul]

private theorem takeNonTw_R1_R01 (d d₂ : ℕ) (rs : List (TokR × ℕ)) :
    takeNonTwPrefix specR .R01 ((.R1, d) :: (.R01, d₂) :: rs) 6 =
      (([1] : List (Fin 2)) ^ (d + 1)).take 6 := by
  rw [takeNonTw_step specR .R01 .R1 d ((.R01, d₂) :: rs) 5 (by decide)]
  rw [takeNonTw_stop specR .R01 ((.R01, d₂) :: rs) _ rfl, List.append_nil]
  simp only [specR, Nat.one_mul]

private theorem takeNonTw_R1_R0_R01 (d d₂ d₃ : ℕ) (rs : List (TokR × ℕ)) :
    takeNonTwPrefix specR .R01 ((.R1, d) :: (.R0, d₂) :: (.R01, d₃) :: rs) 6 =
      List.replicate (min 6 (d + 1)) (1 : Fin 2) ++
        List.replicate (min (6 - min 6 (d + 1)) (d₂ + 1)) (0 : Fin 2) := by
  have hs1 : specR.stride .R1 * d + specR.offset .R1 = d + 1 := congrArg (· + 1) (Nat.one_mul d)
  have hs0 : specR.stride .R0 * d₂ + specR.offset .R0 = d₂ + 1 := congrArg (· + 1) (Nat.one_mul d₂)
  have hw1 : specR.word .R1 = [1] := rfl
  have hw0 : specR.word .R0 = [0] := rfl
  rw [takeNonTw_step specR .R01 .R1 d ((.R0, d₂) :: (.R01, d₃) :: rs) 5 (by decide), hw1, hs1]
  set c1 := (([1] : List (Fin 2)) ^ (d + 1)).take 6
  have hc1 : c1 = List.replicate (min 6 (d + 1)) (1 : Fin 2) := by
    simp only [c1, pow_replicate, List.take_replicate]
  cases hrem : 6 - c1.length with
  | zero =>
      have hrem' : 6 - min 6 (d + 1) = 0 := by simpa [hc1] using hrem
      rw [takeNonTw_stop_zero, List.append_nil, hc1, hrem']
      simp
  | succ r =>
      rw [takeNonTw_step specR .R01 .R0 d₂ ((.R01, d₃) :: rs) r (by decide), hw0, hs0]
      set c2 := (([0] : List (Fin 2)) ^ (d₂ + 1)).take (r + 1)
      have hc2 : c2 = List.replicate (min (6 - min 6 (d + 1)) (d₂ + 1)) (0 : Fin 2) := by
        simp only [c2, pow_replicate, List.take_replicate, ← hrem, hc1, List.length_replicate]
      rw [takeNonTw_stop specR .R01 ((.R01, d₃) :: rs) _ rfl, List.append_nil, hc1, hc2]

private theorem coalesced_R_of_winR : ∀ R : List (TokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    GuardedCoalescedWord specR .R01 R
  | [], _, _ => trivial
  | (t, d) :: rest, hwin, htail => by
      have ih := coalesced_R_of_winR rest
        (OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin)
        (match rest with
         | [] => rfl
         | _ :: _ => OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail)
      refine ⟨?_, ih⟩
      have hw : 3 * (specR.word .R01).length = 6 := rfl
      rw [hw]
      cases t with
      | R01 =>
          simp only [takeNonTwPrefix, ne_eq, not_true_eq_false, ↓reduceIte]
          intro ⟨p, s, heq⟩
          have h0 := congrArg List.length heq
          simp [pow_len, specR] at h0
      | R0 =>
          cases rest with
          | nil => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R01 =>
                  rw [takeNonTw_R0_R01]
                  exact not_infix_0101_of_all0 (d + 1) 6
              | _ => cases rest₂ <;> simp [checkWordStackWindows, guardSpec] at hwin
      | R1 =>
          cases rest with
          | nil =>
              rw [takeNonTw_R1_nil]
              exact not_infix_0101_of_all1 (d + 1) 6
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R01 =>
                  rw [takeNonTw_R1_R01]
                  exact not_infix_0101_of_all1 (d + 1) 6
              | R1 => cases rest₂ <;> simp [checkWordStackWindows, guardSpec] at hwin
              | R0 =>
                  cases rest₂ with
                  | nil =>
                      have htail' := OneSidedWordStack.checkWordStackTail_tail guardSpec.tailOkR (by simp) htail
                      simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail'
                  | cons f₃ rest₃ =>
                      rcases f₃ with ⟨t₃, d₃⟩
                      cases t₃ with
                      | R01 =>
                          rw [takeNonTw_R1_R0_R01]
                          exact not_infix_0101_of_all1_all0 (min 6 (d + 1)) (min (6 - min 6 (d + 1)) (d₂ + 1))
                      | _ =>
                          have hwint := OneSidedWordStack.checkWordStackWindows_tail guardSpec.winOkR hwin
                          cases rest₃ <;> simp [checkWordStackWindows, guardSpec] at hwint

-- ============================================================================
-- Section 4: Local Inductive Step on `target_tm` (Check `8m`) & Step Soundness
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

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

private theorem list_pow_one' {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
private theorem list_pow_succ' {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ l ^ n := rfl
private theorem list_pow_add' {α : Type*} (l : List α) (m n : ℕ) : l ^ (m + n) = l ^ m ++ l ^ n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, list_pow_succ', list_pow_succ', ih, List.append_assoc]

/-- Direct inductive macro-sweep transition on `target_tm` in mode `mDL` across `L01 ^ (d + 1)`. -/
private theorem local_step_mDL_L01 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ((((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} r) (2 * (d + 1)) =
      some (l <{{3}} (((([0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) := by
  induction d generalizing r with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_one, list_pow_one', ListBlank.append]
      simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
        step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  | succ d ih =>
      rw [list_pow_succ' ([0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          ((([0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} r) 2 =
          some ((((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} (([0, 1] : List (Fin 2)) +> r)) := by
        simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
          step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
          ListBlank.append]
      have h2 := ih (([0, 1] : List (Fin 2)) +> r)
      have hpow : (([0, 1] : List (Fin 2)) ^ (d + 1)) +> (([0, 1] : List (Fin 2)) +> r) =
          (([0, 1] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [← append_assoc_lb, show ([0, 1] : List (Fin 2)) ^ (d + 2) =
          (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ [0, 1] by
            have := list_pow_add' ([0, 1] : List (Fin 2)) (d + 1) 1
            simpa [list_pow_one'] using this]
      rw [hpow] at h2
      rw [show 2 * (d + 1 + 1) = 2 + 2 * (d + 1) by omega]
      exact ms_add h1 h2

-- Frame-bitlen and `HalfUpdate` / `UnifiedJBLU` transport from `PriorGuarded`
private theorem guardedFrameBitLen_L_eq (f : TokL × ℕ) :
    guardedFrameBitLen specL f =
      recordBitLen PriorGuarded.specL (toPGTokL f.1, f.2) := by
  rcases f with ⟨t, d⟩
  cases t <;> simp [guardedFrameBitLen, specL, recordBitLen, evalCounterRecord,
    PriorGuarded.specL, toPGTokL, pow_len]

private theorem guardedFrameBitLen_R_eq (f : TokR × ℕ) :
    guardedFrameBitLen specR f =
      recordBitLen PriorGuarded.specR (toPGTokR f.1, f.2) := by
  rcases f with ⟨t, d⟩
  cases t <;> simp [guardedFrameBitLen, specR, recordBitLen, evalCounterRecord,
    PriorGuarded.specR, toPGTokR, pow_len]

private theorem guardedStackBitLen_L_eq (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L = stackRecordBitLen PriorGuarded.specL (toPGPairsL L) := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsL, guardedFrameBitLen_L_eq, ih]

private theorem guardedStackBitLen_R_eq (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R = stackRecordBitLen PriorGuarded.specR (toPGPairsR R) := by
  induction R with
  | nil => rfl
  | cons f rest ih =>
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsR, guardedFrameBitLen_R_eq, ih]

private theorem toPGPairsL_append (u v : List (TokL × ℕ)) :
    toPGPairsL (u ++ v) = toPGPairsL u ++ toPGPairsL v := List.map_append

private theorem toPGPairsR_append (u v : List (TokR × ℕ)) :
    toPGPairsR (u ++ v) = toPGPairsR u ++ toPGPairsR v := List.map_append

private theorem toPGPairsL_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    toPGPairsL ((t, d) :: rest) = (toPGTokL t, d) :: toPGPairsL rest := rfl

private theorem toPGPairsR_cons (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) :
    toPGPairsR ((t, d) :: rest) = (toPGTokR t, d) :: toPGPairsR rest := rfl

private theorem toPGPairsL_inj {u v : List (TokL × ℕ)} (h : toPGPairsL u = toPGPairsL v) : u = v := by
  have := congrArg ofPGPairsL h
  simpa [of_toPGPairsL] using this

private theorem toPGPairsR_inj {u v : List (TokR × ℕ)} (h : toPGPairsR u = toPGPairsR v) : u = v := by
  have := congrArg ofPGPairsR h
  simpa [of_toPGPairsR] using this

private theorem halfUpdate_L_of_prior {L L' : List (TokL × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specL (toPGPairsL L) (toPGPairsL L') rd wr peel) :
    HalfUpdate specL L L' rd wr peel := by
  rcases h with ⟨u, v, rest, hxs, hxs', hrd, hwr, hp⟩ |
      ⟨u, v, t, d, d', rest, hxs, hxs', _, hrd, hwr, hp⟩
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
  rcases h with ⟨u, v, rest, hxs, hxs', hrd, hwr, hp⟩ |
      ⟨u, v, t, d, d', rest, hxs, hxs', _, hrd, hwr, hp⟩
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
  have hm_eq : ∀ m, PriorGuarded.modeIsRight (toPGMode m) = modeIsRight m := fun m => by cases m <;> rfl
  have hcL : gsEffCushionLen specL (modePfxL s.mode) s.L = 0 := by
    simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
  have hcR : gsEffCushionLen specR (modePfxR s.mode) s.R = 0 := by
    simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
  have hcL' : gsEffCushionLen specL (modePfxL s'.mode) s'.L = 0 := by
    simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
  have hcR' : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0 := by
    simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
  have hcL_pg : ∀ m (L : List (PriorGuarded.TokL × ℕ)), glcEffCushionLen (PriorGuarded.modePfxL m) L = 0 :=
    fun _ _ => by simp [PriorGuarded.modePfxL, glcEffCushionLen]
  have hcR_pg : ∀ m (R : List (PriorGuarded.TokR × ℕ)), glcEffCushionLen (PriorGuarded.modePfxR m) R = 0 :=
    fun _ _ => by simp [PriorGuarded.modePfxR, glcEffCushionLen]
  refine ⟨(evalOneSidedValid_iff_prior s').mpr hv'_pg, n, ?_, ?_, ?_, ?_⟩
  · rcases hscp.1 with ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr, hnot, hsame, hpL, hpR⟩
    rw [hcL, hcR, hcL', hcR']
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
    · intro hp
      simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hpL hp
    · intro hp
      simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hpR hp
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.1 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩
    cases q with
    | none => cases hmv
    | some q' =>
        simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢
        cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.2 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩
    cases q with
    | none => cases hmv
    | some q' =>
        simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢
        cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms

/-- Step-soundness theorem inspected by Comparator Check `8m`: calls `local_step_mDL_L01`
    directly on a live `(.L01, d) :: Ls` parameter while delegating the algebraic JBLU/bounce
    bookkeeping and remaining branches to `PriorGuarded`. -/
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
  | mAR => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
  | mDL =>
      cases L with
      | nil => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => exact ⟨hv', n, hjblu, hdirL, hdirR, hms⟩
          | L01 =>
              have hs_rfl : s' = ⟨.mDL, Ls, ofPGPairsR (PriorGuarded.pushR01 d (toPGPairsR R))⟩ := by
                unfold stepStack at hs
                simp only [toGLC, toPGMode, toPGPairsL_cons, toPGTokL,
                  PriorGuarded.stepMacro, Option.map_some, ofGLC, ofPGMode, of_toPGPairsL,
                  Option.some.injEq] at hs
                exact hs.symm
              subst hs_rfl
              set R' := ofPGPairsR (PriorGuarded.pushR01 d (toPGPairsR R))
              have hpushR : encGuardedHalf specR R' =
                  (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
                have enc_pushR01 : ∀ R₀ : List (TokR × ℕ),
                    encGuardedHalf specR (ofPGPairsR (PriorGuarded.pushR01 d (toPGPairsR R₀))) =
                      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R₀ := by
                  intro R₀
                  rw [encGuardedHalf_R_eq, to_ofPGPairsR, encGuardedHalf_R_eq]
                  cases R₀ with
                  | nil =>
                      simp [toPGPairsR, PriorGuarded.pushR01, encCounterHalf, evalCounterRecord, PriorGuarded.specR]
                  | cons g Rs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R01 =>
                          simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.pushR01,
                            encCounterHalf, evalCounterRecord, PriorGuarded.specR, Nat.one_mul,
                            List.nil_append, List.append_nil]
                          rw [show dg + d + 1 + 1 = (d + 1) + (dg + 1) by omega,
                            list_pow_add', append_assoc_lb]
                      | R0 =>
                          simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.pushR01,
                            encCounterHalf, evalCounterRecord, PriorGuarded.specR, Nat.one_mul,
                            List.nil_append, List.append_nil]
                      | R1 =>
                          simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.pushR01,
                            encCounterHalf, evalCounterRecord, PriorGuarded.specR, Nat.one_mul,
                            List.nil_append, List.append_nil]
                exact enc_pushR01 R
              have hms_local := local_step_mDL_L01 d (encGuardedHalf specL Ls) (encGuardedHalf specR R)
              have hlocal : (evalStackCfg ⟨.mDL, (.L01, d) :: Ls, R⟩) [target_tm]⊢^{2 * (d + 1)}
                  evalStackCfg ⟨.mDL, Ls, R'⟩ := by
                simpa [evalStackCfg, encGuardedHalf_nil, encGuardedHalf_cons, specL, hpushR] using hms_local
              have huL : HalfUpdate specL ((.L01, d) :: Ls) Ls (2 * (d + 1)) 0 false := by
                refine Or.inl ⟨[(.L01, d)], [], Ls, rfl, rfl, ?_, rfl, rfl⟩
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
              have huR : ∃ wrR, HalfUpdate specR R R' 0 wrR false ∧
                  guardedStackBitLen specR R' = guardedStackBitLen specR R + 2 * (d + 1) ∧
                  wrR = 2 * (d + 1) := by
                cases hR0 : R with
                | nil =>
                    have hR' : R' = [(.R01, d)] := by simp [R', hR0, toPGPairsR, PriorGuarded.pushR01, ofPGPairsR, ofPGTokR]
                    refine ⟨2 * (d + 1), Or.inl ⟨[], [(.R01, d)], [], rfl, hR', rfl, ?_, rfl⟩, ?_, rfl⟩
                    · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                    · simp [hR', guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                | cons g Rs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | R01 =>
                        have hR' : R' = (.R01, dg + d + 1) :: Rs := by
                          dsimp [R']; rw [hR0]
                          simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.pushR01,
                            ofPGPairsR, ofPGTokR]
                          exact congrArg ((.R01, dg + d + 1) :: ·) (of_toPGPairsR Rs)
                        refine ⟨2 * (d + 1), Or.inr ⟨[], [], .R01, dg, dg + d + 1, Rs, rfl, hR', ?_, ?_, ?_, ?_⟩, ?_, rfl⟩
                        · simp [specR]
                        · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                        · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                        · symm; rw [decide_eq_false_iff_not]; omega
                        · simp [hR', guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                    | R0 =>
                        have hR' : R' = (.R01, d) :: (.R0, dg) :: Rs := by
                          dsimp [R']; rw [hR0]
                          simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.pushR01,
                            ofPGPairsR, ofPGTokR]
                          exact congrArg ((.R01, d) :: ·) (congrArg ((.R0, dg) :: ·) (of_toPGPairsR Rs))
                        refine ⟨2 * (d + 1), Or.inl ⟨[], [(.R01, d)], (.R0, dg) :: Rs, rfl, hR', rfl, ?_, rfl⟩, ?_, rfl⟩
                        · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                        · simp [hR', guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                    | R1 =>
                        have hR' : R' = (.R01, d) :: (.R1, dg) :: Rs := by
                          dsimp [R']; rw [hR0]
                          simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.pushR01,
                            ofPGPairsR, ofPGTokR]
                          exact congrArg ((.R01, d) :: ·) (congrArg ((.R1, dg) :: ·) (of_toPGPairsR Rs))
                        refine ⟨2 * (d + 1), Or.inl ⟨[], [(.R01, d)], (.R1, dg) :: Rs, rfl, hR', rfl, ?_, rfl⟩, ?_, rfl⟩
                        · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                        · simp [hR', guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              obtain ⟨wrR, hR_hu, hlenR', hwrR⟩ := huR
              have hjblu_loc : UnifiedJBLU specL specR (modeIsRight .mDL) (modeIsRight .mDL)
                  (gsEffCushionLen specL (modePfxL .mDL) ((.L01, d) :: Ls))
                  (gsEffCushionLen specR (modePfxR .mDL) R)
                  (gsEffCushionLen specL (modePfxL .mDL) Ls)
                  (gsEffCushionLen specR (modePfxR .mDL) R')
                  ((.L01, d) :: Ls) Ls R R' (2 * (d + 1)) := by
                have hc0L1 : gsEffCushionLen specL (modePfxL .mDL) ((.L01, d) :: Ls) = 0 := by
                  simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
                have hc0R1 : gsEffCushionLen specR (modePfxR .mDL) R = 0 := by
                  simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
                have hc0L2 : gsEffCushionLen specL (modePfxL .mDL) Ls = 0 := by
                  simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
                have hc0R2 : gsEffCushionLen specR (modePfxR .mDL) R' = 0 := by
                  simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
                rw [hc0L1, hc0R1, hc0L2, hc0R2]
                refine ⟨by omega, 2 * (d + 1), 0, 0, wrR, false, false, huL, hR_hu,
                  by omega, by rw [hwrR]; omega, by simp,
                  (fun _ => ⟨Or.inr (by rw [hlenR']; omega), rfl⟩),
                  (fun h => by cases h), (fun h => by cases h)⟩
              exact ⟨hv', 2 * (d + 1), hjblu_loc,
                (fun h => by cases h), (fun _ h2 => by cases h2), hlocal⟩

private theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true)
    (hh : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hv_pg : PriorGuarded.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hh_pg : PriorGuarded.stepMacro (toGLC s) = none := by
    unfold stepStack at hh
    cases h : PriorGuarded.stepMacro (toGLC s) <;> simp [h] at hh ⊢
  obtain ⟨k_h, cfg_h, hk, hms, hnone⟩ := PriorGuarded.guarded_list_counter_halt_sound (toGLC s) hv_pg hh_pg
  exact ⟨k_h, cfg_h, hk, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms,
    by simpa [target_tm_eq_grd] using hnone⟩

-- ============================================================================
-- Section 5: Unbounded Depth / Sweep Families & Blank-Tape Orbit Witnesses
-- ============================================================================

private def altL : ℕ → List (TokL × ℕ)
  | 0 => []
  | n + 1 =>
      match altL n with
      | (.L01, d) :: rs => (.L1, 0) :: (.L01, d) :: rs
      | rs => (.L01, 0) :: rs

private theorem validWinL_altL : ∀ D : ℕ,
    checkWordStackWindows guardSpec.winOkL (altL D) = true ∧ (altL D).length = D
  | 0 => ⟨rfl, rfl⟩
  | D + 1 => by
      obtain ⟨hv, hlen⟩ := validWinL_altL D
      simp only [altL]
      cases h : altL D with
      | nil => rw [h] at hlen; exact ⟨rfl, by simp [← hlen]⟩
      | cons f rs =>
          rw [h] at hv hlen
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              refine ⟨?_, by simp [← hlen]⟩
              cases rs with
              | nil => exact rfl
              | cons _ _ => exact (Bool.and_eq_true _ _).mpr ⟨rfl, hv⟩
          | L1 =>
              refine ⟨?_, by simp [← hlen]⟩
              cases rs with
              | nil => exact rfl
              | cons _ _ => exact (Bool.and_eq_true _ _).mpr ⟨rfl, hv⟩

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, altL D, []⟩

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, D)], []⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  obtain ⟨hv, hlen⟩ := validWinL_altL D
  refine ⟨?_, by simp [s_depth, hlen]⟩
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  exact ⟨headOkL_true _ _, rfl, hv, rfl, tailL_true _, rfl, rfl⟩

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
      ((∃ u pfx rest,
          (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
          D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest,
          (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
          D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨by simp [evalOneSidedValid, guardSpec, s_sweep, checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, evalOneSidedDfa],
    ⟨.mDL, [], [(.R01, D)]⟩, 2 * (D + 1), rfl, by omega, ?_, (fun h => by cases h), (fun _ h2 => by cases h2), ?_, ?_⟩
  · have hc0 : ∀ X : List (TokL × ℕ), gsEffCushionLen specL [] X = 0 := fun _ => rfl
    have hc1 : ∀ X : List (TokR × ℕ), gsEffCushionLen specR [] X = 0 := fun _ => rfl
    simp only [s_sweep, modePfxL, modePfxR, hc0, hc1, modeIsRight]
    refine ⟨by omega, 2 * (D + 1), 0, 0, 2 * (D + 1), false, false, ?_, ?_,
      by omega, by omega, by simp, fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]), rfl⟩,
      (fun h => by cases h), (fun h => by cases h)⟩
    · refine Or.inl ⟨[(.L01, D)], [], [], rfl, rfl, ?_, rfl, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    · refine Or.inl ⟨[], [(.R01, D)], [], rfl, rfl, rfl, ?_, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
  · have hms := local_step_mDL_L01 D default default
    simpa [s_sweep, evalStackCfg, encGuardedHalf_nil, encGuardedHalf_cons, specL, specR] using hms
  · refine Or.inl ⟨[(.L01, D)], [], [], rfl, rfl, ?_⟩
    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    omega

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  have h := PriorGuarded.init_reaches_guarded_list_counter_system
  have hs₀ : PriorGuarded.evalListCounterCfg PriorGuarded.sys.start = evalStackCfg s₀ := by
    simp [evalStackCfg_eq_prior, s₀, toGLC, toPGMode, toPGPairsL, toPGPairsR, toPGTokL, toPGTokR]
    rfl
  rwa [← target_tm_eq_grd, hs₀] at h

private theorem checkOrbitAt_exists {n : ℕ} {pred : GuardedStackState StackMode TokL TokR → Bool}
    (h : (match iterGuardedStack stepStack n s₀ with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepStack n s₀ = some s ∧ pred s = true := by
  cases hiter : iterGuardedStack stepStack n s₀ with
  | none => rw [hiter] at h; cases h
  | some s => rw [hiter] at h; exact ⟨s, rfl, h⟩

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists (n := 12) (pred := fun s =>
    decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 12 ∧ 2 ≤ s.L.length + s.R.length)) (by decide)
  have h2 := checkOrbitAt_exists (n := 41) (pred := fun s =>
    decide (24 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 24)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩
  rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨12, 41, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, by omega, hp1.2.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide =>
           2 ≤ s_nd1.L.length ∧
           12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide =>
           2 ≤ s_nd1.R.length ∧
           12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have h1 := checkOrbitAt_exists (n := 12) (pred := fun s =>
    decide (2 ≤ s.L.length ∧ 12 ≤ guardedStackBitLen specL s.L ∧ guardedStackBitLen specL s.L ≤ 12)) (by decide)
  have h2 := checkOrbitAt_exists (n := 59) (pred := fun s =>
    decide (26 ≤ guardedStackBitLen specL s.L)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩
  rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨12, 59, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, hp1.2.1, by omega⟩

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
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists (n := 47) (pred := checkWordSweepL) (by decide)
  cases hL : s.L with
  | nil => simp [checkWordSweepL, hL] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp [checkWordSweepL, hL] at hchk
      | L01 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepL, hL, hst] at hchk
          | some s' =>
              simp only [checkWordSweepL, hL, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨47, s, s', by decide, hs, hst, d, rest, hL, hchk.1, (.L01, d), by rw [hL, hchk.2]⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists (n := 57) (pred := checkWordSweepR) (by decide)
  cases hR : s.R with
  | nil => simp [checkWordSweepR, hR] at hchk
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp [checkWordSweepR, hR] at hchk
      | R1 => simp [checkWordSweepR, hR] at hchk
      | R01 =>
          cases hst : stepStack s with
          | none => simp [checkWordSweepR, hR, hst] at hchk
          | some s' =>
              simp only [checkWordSweepR, hR, hst, decide_eq_true_eq, beq_iff_eq] at hchk
              exact ⟨57, s, s', by decide, hs, hst, d, rest, hR, hchk.1, (.R01, d), by rw [hR, hchk.2]⟩

private theorem modes_visited_witness :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAR =>
      obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists (n := 0) (pred := fun s => decide (s.mode = .mAR)) (by decide)
      exact ⟨0, s, by decide, hs, of_decide_eq_true hchk⟩
  | mDL =>
      obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists (n := 2) (pred := fun s => decide (s.mode = .mDL)) (by decide)
      exact ⟨2, s, by decide, hs, of_decide_eq_true hchk⟩

-- ============================================================================
-- Section 6: Remaining Structural Audit Obligations
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mAR, .mDL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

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
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) :=
  ⟨[.L01, .L1], [.R01, .R0, .R1],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide,
    fun t => by cases t <;> decide⟩

private theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mDL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_eval_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hv₁ : evalOneSidedValid guardSpec s₁ = true)
    (hv₂ : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  have heq_pg : PriorGuarded.evalListCounterCfg (toGLC s₁) = PriorGuarded.evalListCounterCfg (toGLC s₂) := by
    simpa [evalStackCfg_eq_prior] using heq
  have hglc := PriorGuarded.evalListCounterCfg_inj (toGLC s₁) (toGLC s₂)
    ((evalOneSidedValid_iff_prior s₁).mp hv₁) ((evalOneSidedValid_iff_prior s₂).mp hv₂) heq_pg
  have h := congrArg ofGLC hglc
  simpa [of_toGLC] using h

private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
          (fun s => encGuardedHalf specL s.L)
    | .rightSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
          (fun s => encGuardedHalf specR s.R) := by
  intro s hs n
  obtain ⟨ext, hne, hforb⟩ :=
    PriorGuarded.left_truly_nowhere_dense (toGLC s) ((evalOneSidedValid_iff_prior s).mp hs) n
  exact ⟨ext, hne, fun s' hs' hcyl =>
    hforb (toGLC s') ((evalOneSidedValid_iff_prior s').mp hs') (by
      simpa [encGuardedHalf_L_eq, toGLC, PriorGuarded.sys] using hcyl)⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> simp [evalStackCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L01, .R01,
    by decide, by decide, by decide,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specL] at h ⊢,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specR] at h ⊢,
    audit_modes, audit_toks, audit_valid_modes, audit_eval_inj,
    fun _ => Iff.rfl,
    fun s hv =>
      have hl := valid_framesL s.L (valid_implies_winL hv)
      have hr := valid_framesR s.R (valid_implies_winR hv) (valid_implies_tailR hv)
      ⟨hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2.1, hr.2.2.1,
        hl.2.2.2.1, hr.2.2.2.1, hl.2.2.2.2.1, hr.2.2.2.2.1, hl.2.2.2.2.2, hr.2.2.2.2.2⟩,
    audit_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hv => coalesced_L_of_winL s.L (valid_implies_winL hv)⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hv => coalesced_R_of_winR s.R (valid_implies_winR hv) (valid_implies_tailR hv)⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L_witness, orbit_word_sweep_R_witness, modes_visited_witness⟩⟩

end BusyBeaver.M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH

