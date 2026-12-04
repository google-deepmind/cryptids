/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.PriorGuarded

/-!
# Busy Beaver Machine `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

inductive StackMode
  | mAR
  | mDR
  | mBL
  | mCL
  | mEL
  deriving DecidableEq, Repr
inductive TokL
  | L01
  | L0
  | L1
  deriving DecidableEq, Repr
inductive TokR
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word | .L01 => [0, 1] | .L0 => [0] | .L1 => [1]
  stride := fun _ => 1
  offset | .L01 => 1 | .L0 => 2 | .L1 => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word | .R01 => [0, 1] | .R0 => [0] | .R1 => [1]
  stride := fun _ => 1
  offset | .R01 => 1 | .R0 => 2 | .R1 => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true | .mDR => true | .mBL => false | .mCL => false | .mEL => false
def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

def dfaAcc322 (q : Fin 13) : Bool :=
  q.val != 0 && q.val != 2 && q.val != 3 && q.val != 4 && q.val != 11

def headBits2RTag : List (TokR × WordStackCountTag) → Bool × Bool
  | [] => (false, false)
  | (.R01, _) :: _ => (false, true)
  | (.R0, _) :: _ => (false, false)
  | (.R1, (d, _)) :: _ => (true, d.val != 0)

def modeSeed322 : StackMode → Bool × Bool → Fin 13
  | .mAR, (false, false) => 1 | .mAR, (false, true) => 2 | .mAR, (true, _) => 3
  | .mDR, (false, false) => 4 | .mDR, (false, true) => 5 | .mDR, (true, false) => 6 | .mDR, (true, true) => 5
  | .mBL, (_, false) => 0 | .mBL, (_, true) => 7
  | .mCL, (false, _) => 0 | .mCL, (true, _) => 8
  | .mEL, (false, false) => 7 | .mEL, (false, true) => 5 | .mEL, (true, _) => 0

def dfaStep322 (q : Fin 13) (f : TokL × WordStackCountTag) : Fin 13 :=
  let dv := f.2.1.val
  match f.1 with
  | .L0 =>
      match q.val with
      | 1 | 6 | 8 | 9 | 10 | 12 => 9
      | 2 | 3 => 3
      | 5 | 7 => if dv == 0 then 12 else 9
      | _ => 0
  | .L1 =>
      match q.val with
      | 1 => if dv == 0 then 4 else 0
      | 2 | 7 => if dv == 0 then 10 else if dv == 1 then 5 else 0
      | 3 | 9 | 10 => if dv == 0 then 5 else 0
      | 8 | 12 => if dv == 0 then 7 else if dv == 1 then 10 else if dv == 2 then 5 else 0
      | 11 => if dv == 0 then 2 else if dv == 1 then 10 else if dv == 2 then 5 else 0
      | _ => 0
  | .L01 =>
      match q.val with
      | 0 | 11 => 0
      | 1 | 2 | 3 | 9 | 12 => if dv == 0 then 5 else 7
      | 4 => if dv == 0 then 2 else if dv == 1 then 5 else 7
      | _ => 7

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 12 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.L01, _), (.L01, _), _ => false | (.L1, _), (.L1, _), _ => false
    | (.L0, _), (.L0, _), _ => false | (.L0, _), (.L01, _), _ => false | _, _, _ => true
  winOkR
    | (.R01, _), (.R01, _), _ => false | (.R1, _), (.R1, _), _ => false
    | (.R0, _), (.R0, _), _ => false | (.R0, _), (.R01, _), _ => false | _, _, _ => true
  tailOkL | (.L0, _) => false | _ => true
  tailOkR | (.R0, _) => false | _ => true
  dfa := .leftSide {
    topDown := true
    seed := fun m td _ => modeSeed322 m (headBits2RTag td)
    step := dfaStep322
    acc := fun _ qEnd => dfaAcc322 qEnd
  }

def toPGMode : StackMode → PriorGuarded.ListCounterMode
  | .mAR => .mAR | .mDR => .mDR | .mBL => .mBL | .mCL => .mCL | .mEL => .mEL
def ofPGMode : PriorGuarded.ListCounterMode → StackMode
  | .mAR => .mAR | .mDR => .mDR | .mBL => .mBL | .mCL => .mCL | .mEL => .mEL
def toPGTokL : TokL → PriorGuarded.TokL | .L01 => .L01 | .L0 => .L0 | .L1 => .L1
def ofPGTokL : PriorGuarded.TokL → TokL | .L01 => .L01 | .L0 => .L0 | .L1 => .L1
def toPGTokR : TokR → PriorGuarded.TokR | .R01 => .R01 | .R0 => .R0 | .R1 => .R1
def ofPGTokR : PriorGuarded.TokR → TokR | .R01 => .R01 | .R0 => .R0 | .R1 => .R1
def toPGPairsL (xs : List (TokL × ℕ)) : List (PriorGuarded.TokL × ℕ) := xs.map fun p => (toPGTokL p.1, p.2)
def ofPGPairsL (xs : List (PriorGuarded.TokL × ℕ)) : List (TokL × ℕ) := xs.map fun p => (ofPGTokL p.1, p.2)
def toPGPairsR (xs : List (TokR × ℕ)) : List (PriorGuarded.TokR × ℕ) := xs.map fun p => (toPGTokR p.1, p.2)
def ofPGPairsR (xs : List (PriorGuarded.TokR × ℕ)) : List (TokR × ℕ) := xs.map fun p => (ofPGTokR p.1, p.2)
def toGLC (s : GuardedStackState StackMode TokL TokR) :
    GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR :=
  ⟨toPGMode s.mode, toPGPairsL s.L, toPGPairsR s.R⟩
def ofGLC (s : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    GuardedStackState StackMode TokL TokR :=
  ⟨ofPGMode s.mode, ofPGPairsL s.L, ofPGPairsR s.R⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => encGuardedHalf specL s.L {{0}}> encGuardedHalf specR s.R
  | .mDR => encGuardedHalf specL s.L {{3}}> encGuardedHalf specR s.R
  | .mBL => encGuardedHalf specL s.L <{{1}} encGuardedHalf specR s.R
  | .mCL => encGuardedHalf specL s.L <{{2}} encGuardedHalf specR s.R
  | .mEL => encGuardedHalf specL s.L <{{4}} encGuardedHalf specR s.R

def stepStack (s : GuardedStackState StackMode TokL TokR) : Option (GuardedStackState StackMode TokL TokR) :=
  (PriorGuarded.stepMacro (toGLC s)).map ofGLC

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.L1, 0)], [(.R1, 0)]⟩

private theorem of_toPGMode (m : StackMode) : ofPGMode (toPGMode m) = m := by cases m <;> rfl
private theorem to_ofPGMode (m : PriorGuarded.ListCounterMode) : toPGMode (ofPGMode m) = m := by cases m <;> rfl
private theorem of_toPGTokL (t : TokL) : ofPGTokL (toPGTokL t) = t := by cases t <;> rfl
private theorem to_ofPGTokL (t : PriorGuarded.TokL) : toPGTokL (ofPGTokL t) = t := by cases t <;> rfl
private theorem of_toPGTokR (t : TokR) : ofPGTokR (toPGTokR t) = t := by cases t <;> rfl
private theorem to_ofPGTokR (t : PriorGuarded.TokR) : toPGTokR (ofPGTokR t) = t := by cases t <;> rfl
private theorem of_toPGPairsL (xs : List (TokL × ℕ)) : ofPGPairsL (toPGPairsL xs) = xs := by
  induction xs with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsL, toPGPairsL, List.map_cons, of_toPGTokL]; exact congrArg ((t, d) :: ·) ih
private theorem to_ofPGPairsL (xs : List (PriorGuarded.TokL × ℕ)) : toPGPairsL (ofPGPairsL xs) = xs := by
  induction xs with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsL, toPGPairsL, List.map_cons, to_ofPGTokL]; exact congrArg ((t, d) :: ·) ih
private theorem of_toPGPairsR (xs : List (TokR × ℕ)) : ofPGPairsR (toPGPairsR xs) = xs := by
  induction xs with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsR, toPGPairsR, List.map_cons, of_toPGTokR]; exact congrArg ((t, d) :: ·) ih
private theorem to_ofPGPairsR (xs : List (PriorGuarded.TokR × ℕ)) : toPGPairsR (ofPGPairsR xs) = xs := by
  induction xs with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; simp only [ofPGPairsR, toPGPairsR, List.map_cons, to_ofPGTokR]; exact congrArg ((t, d) :: ·) ih
private theorem of_toGLC (s : GuardedStackState StackMode TokL TokR) : ofGLC (toGLC s) = s := by
  rcases s with ⟨m, L, R⟩; simp [ofGLC, toGLC, of_toPGMode, of_toPGPairsL, of_toPGPairsR]
private theorem to_ofGLC (s : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) : toGLC (ofGLC s) = s := by
  rcases s with ⟨m, L, R⟩; simp [ofGLC, toGLC, to_ofPGMode, to_ofPGPairsL, to_ofPGPairsR]

private theorem target_tm_eq_grd : target_tm = PriorGuarded.target_tm := by
  funext q b; match q, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem checkOrbitAt_exists {S : Type*} (stepS : S → Option S) (s0 : S)
    (n : ℕ) (pred : S → Bool)
    (h : (match iterGuardedStack stepS n s0 with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepS n s0 = some s ∧ pred s = true := by
  cases hiter : iterGuardedStack stepS n s0 with | none => rw [hiter] at h; cases h | some s => rw [hiter] at h; exact ⟨s, rfl, h⟩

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

private theorem list_pow_zero' {Γ : Type*} (w : List Γ) : w ^ (0 : ℕ) = [] := rfl
private theorem list_pow_one' {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
private theorem list_pow_succ' {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ l ^ n := rfl
private theorem list_pow_add' {α : Type*} (l : List α) (m n : ℕ) : l ^ (m + n) = l ^ m ++ l ^ n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, list_pow_succ', list_pow_succ', ih, List.append_assoc]

private theorem pow_len {α : Type*} (w : List α) (n : ℕ) : (w ^ n).length = w.length * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (w ++ w ^ n).length = w.length * (n + 1)
      rw [List.length_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem pow_replicate {α : Type*} (x : α) (n : ℕ) :
    ([x] : List α) ^ n = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change [x] ++ ([x] : List α) ^ n = List.replicate (n + 1) x
      rw [ih, List.replicate_succ]; rfl

private theorem list_pow_getElem_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; simp; exact hi) = x := by
  simp [pow_replicate]

private theorem list_pow_getElem?_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; simp; exact hi), list_pow_getElem_bit x m i hi]

private theorem get?_left {a b : List (Fin 2)} {i : ℕ} (hi : i < a.length) :
    (a ++ b)[i]? = a[i]? :=
  List.getElem?_append_left hi

private theorem get?_right {a b : List (Fin 2)} {i : ℕ} (ha : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? :=
  List.getElem?_append_right ha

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
    have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> omega
    refine ⟨i + 1, by omega, ?_, hmod, hrot⟩
    rw [hq, Nat.mul_comm 2 (i + 1)]
    exact Nat.mul_le_mul_left (i + 1) hq2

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

private theorem list_pow_getElem?_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_01 m i hi]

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


private def evalNonTw01 {Tok : Type*} [DecidableEq Tok] (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) : List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word tw then
        (spec.word t ^ (spec.stride t * d + spec.offset t)) ++ evalNonTw01 spec tw rest
      else []

private theorem takeNonTw_prefix_eval {Tok : Type*} [DecidableEq Tok]
    (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) :
    ∀ (xs : List (Tok × ℕ)) (cap : ℕ),
      takeNonTwPrefix spec tw xs cap <+: evalNonTw01 spec tw xs
  | [], cap => by cases cap <;> exact ⟨[], rfl⟩
  | (t, d) :: rest, 0 => ⟨evalNonTw01 spec tw ((t, d) :: rest), rfl⟩
  | (t, d) :: rest, cap + 1 => by
      simp only [takeNonTwPrefix, evalNonTw01]
      by_cases hne : spec.word t ≠ spec.word tw
      · rw [if_pos hne, if_pos hne]
        set w := spec.word t ^ (spec.stride t * d + spec.offset t)
        by_cases hlen : w.length ≤ cap + 1
        · have htake : w.take (cap + 1) = w := List.take_of_length_le hlen
          rw [htake]
          obtain ⟨s, hs⟩ := takeNonTw_prefix_eval spec tw rest (cap + 1 - w.length)
          exact ⟨s, by rw [List.append_assoc, hs]⟩
        · have hrem : cap + 1 - (w.take (cap + 1)).length = 0 := by
            rw [List.length_take]; omega
          rw [hrem]
          have ht0 : takeNonTwPrefix spec tw rest 0 = [] := by cases rest <;> rfl
          rw [ht0, List.append_nil]
          exact ⟨w.drop (cap + 1) ++ evalNonTw01 spec tw rest, by
            rw [← List.append_assoc, List.take_append_drop]⟩
      · rw [if_neg hne, if_neg hne]

private theorem not_infix_of_prefix {α : Type*} {a b c : List α}
    (hpre : a <+: b) (hni : ¬ (c <:+: b)) : ¬ (c <:+: a) := by
  intro ⟨p, s, heq⟩
  obtain ⟨t, ht⟩ := hpre
  exact hni ⟨p, s ++ t, by rw [← ht, ← heq]; simp [List.append_assoc]⟩

private theorem list_101_zeros_aux (tail s : List (Fin 2))
    (hni : ¬ ([1, 0, 1] : List (Fin 2)) <:+: tail) :
    ∀ (k : ℕ) (p : List (Fin 2)),
      p ++ [1, 0, 1] ++ s = List.replicate k (0 : Fin 2) ++ tail → False
  | 0, p, heq => hni ⟨p, s, heq⟩
  | k + 1, [], heq => by cases heq
  | k + 1, b :: p', heq => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      exact list_101_zeros_aux tail s hni k p' heq.2

private theorem list_101_not_infix_zeros_prepend :
    ∀ {k : ℕ} {tail : List (Fin 2)},
      2 ≤ k →
      ¬ ([1, 0, 1] : List (Fin 2)) <:+: tail →
      ¬ ([1, 0, 1] : List (Fin 2)) <:+: (List.replicate k (0 : Fin 2) ++ tail) := by
  intro k tail _ hni ⟨p, s, heq⟩
  exact list_101_zeros_aux tail s hni k p heq

private theorem list_101_ones_aux (tail s : List (Fin 2))
    (hno01 : ¬ ([0, 1] : List (Fin 2)) <+: tail)
    (hni : ¬ ([1, 0, 1] : List (Fin 2)) <:+: tail) :
    ∀ (k : ℕ) (p : List (Fin 2)),
      p ++ [1, 0, 1] ++ s = List.replicate k (1 : Fin 2) ++ tail → False
  | 0, p, heq => hni ⟨p, s, heq⟩
  | 1, [], heq => by
      simp only [List.nil_append, List.replicate_one, List.cons_append, List.cons.injEq] at heq
      exact hno01 ⟨s, heq.2⟩
  | k + 2, [], heq => by
      simp only [List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.2.1 (by decide)
  | k + 1, b :: p', heq => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      exact list_101_ones_aux tail s hno01 hni k p' heq.2

private theorem list_101_not_infix_ones_prepend :
    ∀ {k : ℕ} {tail : List (Fin 2)},
      (¬ ([0, 1] : List (Fin 2)) <+: tail) →
      ¬ ([1, 0, 1] : List (Fin 2)) <:+: tail →
      ¬ ([1, 0, 1] : List (Fin 2)) <:+: (List.replicate k (1 : Fin 2) ++ tail) := by
  intro k tail hno01 hni ⟨p, s, heq⟩
  exact list_101_ones_aux tail s hno01 hni k p heq

private theorem not_infix_0101_of_not_101 {w : List (Fin 2)}
    (h : ¬ ([1, 0, 1] : List (Fin 2)) <:+: w) :
    ¬ ([0, 1, 0, 1] : List (Fin 2)) <:+: w := by
  intro ⟨p, s, heq⟩
  exact h ⟨p ++ [0], s, by simpa [List.append_assoc] using heq⟩


private theorem default_head_bit : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_bit : (default : ListBlank (Fin 2)).tail = default := rfl
private theorem zero_cons_default_lb : ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

private def lbTake : ℕ → ListBlank (Fin 2) → List (Fin 2)
  | 0, _ => []
  | n + 1, t => t.head :: lbTake n t.tail

private theorem lbTake_eq_append (n : ℕ) (u : List (Fin 2)) :
    ∃ tail : List (Fin 2),
      u +> (default : ListBlank (Fin 2)) =
        (lbTake n (u +> default) ++ tail) +> (default : ListBlank (Fin 2)) := by
  induction n generalizing u with
  | zero => exact ⟨u, rfl⟩
  | succ n ih =>
      cases u with
      | nil =>
          obtain ⟨tail, ht⟩ := ih []
          refine ⟨tail, ?_⟩
          simp only [lbTake, ListBlank.append, List.cons_append] at ht ⊢
          rw [default_head_bit, default_tail_bit, ← ht, zero_cons_default_lb]
      | cons a us =>
          obtain ⟨tail, ht⟩ := ih us
          refine ⟨tail, ?_⟩
          change a >> (us +> default) =
            ((a >> (us +> default)).head :: lbTake n (a >> (us +> default)).tail ++ tail) +> default
          simp only [ListBlank.head_cons, ListBlank.tail_cons, List.cons_append]
          exact congrArg (a >> ·) ht

private theorem lbTake_add_eq (n : ℕ) (t : ListBlank (Fin 2)) (ext : List (Fin 2))
    (h : ∀ j (hj : j < ext.length), t.nth (n + j) = ext[j]) :
    lbTake (n + ext.length) t = lbTake n t ++ ext := by
  induction n generalizing t with
  | zero =>
      simp only [Nat.zero_add, lbTake, List.nil_append]
      induction ext generalizing t with
      | nil => rfl
      | cons e es ihe =>
          simp only [List.length_cons, lbTake]
          have h0 : t.head = e := by rw [← ListBlank.nth_zero]; exact h 0 (by simp)
          rw [h0]; congr 1
          exact ihe t.tail (fun j hj => by rw [← ListBlank.nth_succ]; exact h (j + 1) (by simp; omega))
  | succ n ih =>
      rw [Nat.succ_add]; simp only [lbTake, List.cons_append]; congr 1
      exact ih t.tail (fun j hj => by
        have := h j hj
        rw [show n + 1 + j = (n + j) + 1 by omega] at this
        simpa [ListBlank.nth_succ] using this)

private theorem lb_eq_implies_zeros_pad : ∀ (u v : List (Fin 2)),
    u +> (default : ListBlank (Fin 2)) = v +> (default : ListBlank (Fin 2)) →
    (∃ k, u = v ++ List.replicate k 0) ∨ (∃ k, v = u ++ List.replicate k 0)
  | [], [] => fun _ => Or.inl ⟨0, rfl⟩
  | [], b :: vs => fun h => by
      have hb : (0 : Fin 2) = b := by
        have := congrArg ListBlank.head h; simpa [default_head_bit, ListBlank.head_cons] using this
      subst hb
      have ht : (default : ListBlank (Fin 2)) = vs +> default := by
        have := congrArg ListBlank.tail h; simpa [default_tail_bit, ListBlank.tail_cons] using this
      rcases lb_eq_implies_zeros_pad [] vs ht with ⟨k, hk⟩ | ⟨k, hk⟩
      · cases k with
        | zero => simp at hk; subst hk; exact Or.inr ⟨1, rfl⟩
        | succ k' => simp at hk
      · exact Or.inr ⟨k + 1, by simp [hk, List.replicate_succ]⟩
  | a :: us, [] => fun h => by
      rcases lb_eq_implies_zeros_pad [] (a :: us) h.symm with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inr ⟨k, hk⟩
      · exact Or.inl ⟨k, hk⟩
  | a :: us, b :: vs => fun h => by
      have hab : a = b := by
        have := congrArg ListBlank.head h; simpa [ListBlank.head_cons] using this
      subst hab
      have ht : us +> (default : ListBlank (Fin 2)) = vs +> default := by
        have := congrArg ListBlank.tail h; simpa [ListBlank.tail_cons] using this
      rcases lb_eq_implies_zeros_pad us vs ht with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨k, by simp [hk]⟩
      · exact Or.inr ⟨k, by simp [hk]⟩


private theorem encGuardedHalf_L_eq (L : List (TokL × ℕ)) :
    encGuardedHalf specL L = encCounterHalf PriorGuarded.specL (toPGPairsL L) := by
  induction L with | nil => rfl | cons f ps ih =>
    rcases f with ⟨t, d⟩
    change (specL.word t ^ (specL.stride t * d + specL.offset t)) +> encGuardedHalf specL ps =
      (([] ++ PriorGuarded.specL.body (toPGTokL t) ^ (PriorGuarded.specL.stride (toPGTokL t) * d + PriorGuarded.specL.offset (toPGTokL t))) ++ []) +> encCounterHalf PriorGuarded.specL (toPGPairsL ps)
    rw [ih]; cases t <;> simp [specL, PriorGuarded.specL, toPGTokL]

private theorem encGuardedHalf_R_eq (R : List (TokR × ℕ)) :
    encGuardedHalf specR R = encCounterHalf PriorGuarded.specR (toPGPairsR R) := by
  induction R with | nil => rfl | cons f ps ih =>
    rcases f with ⟨t, d⟩
    change (specR.word t ^ (specR.stride t * d + specR.offset t)) +> encGuardedHalf specR ps =
      (([] ++ PriorGuarded.specR.body (toPGTokR t) ^ (PriorGuarded.specR.stride (toPGTokR t) * d + PriorGuarded.specR.offset (toPGTokR t))) ++ []) +> encCounterHalf PriorGuarded.specR (toPGPairsR ps)
    rw [ih]; cases t <;> simp [specR, PriorGuarded.specR, toPGTokR]

private theorem evalStackCfg_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalStackCfg s = PriorGuarded.evalListCounterCfg (toGLC s) := by
  rcases s with ⟨m, L, R⟩; cases m <;> simp [evalStackCfg, PriorGuarded.evalListCounterCfg, toGLC, toPGMode, encGuardedHalf_L_eq, encGuardedHalf_R_eq]

private theorem checkWinTailL_eq : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L) =
      PriorGuarded.validCanonL (toPGPairsL L)
  | [] => rfl | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil => cases t₁ <;> cases t₂ <;> rfl
      | cons _ _ => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsL, toPGTokL, PriorGuarded.validCanonL] at ih ⊢ <;> exact ih

private theorem checkWinTailR_eq : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows guardSpec.winOkR R && checkWordStackTail guardSpec.tailOkR R) =
      PriorGuarded.validCanonR (toPGPairsR R)
  | [] => rfl | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil => cases t₁ <;> cases t₂ <;> rfl
      | cons _ _ => cases t₁ <;> cases t₂ <;> simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, toPGPairsR, toPGTokR, PriorGuarded.validCanonR] at ih ⊢ <;> exact ih

private def stToFin : PriorGuarded.DfaState → Fin 13
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4 | .s5 => 5
  | .s6 => 6 | .s7 => 7 | .s8 => 8 | .s9 => 9 | .s10 => 10 | .s11 => 11 | .s12 => 12

private theorem dfaStep322_eq (st : PriorGuarded.DfaState) (t : TokL) (d : ℕ) :
    dfaStep322 (stToFin st) (t, tagWordStackCount d) =
      stToFin (PriorGuarded.dfaStepRec st (toPGTokL t, d)) := by
  cases t with
  | L0 =>
      rcases d with _ | k
      · cases st <;> rfl
      · have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
        cases st <;> simp [dfaStep322, tagWordStackCount, stToFin, toPGTokL, PriorGuarded.dfaStepRec, h0]
  | L01 =>
      rcases d with _ | _ | k
      · cases st <;> rfl
      · cases st <;> rfl
      · have h0 : (min (k + 2) 4 == 0) = false := beq_false_of_ne (by omega)
        have h1 : (min (k + 2) 4 == 1) = false := beq_false_of_ne (by omega)
        cases st <;> simp [dfaStep322, tagWordStackCount, stToFin, toPGTokL, PriorGuarded.dfaStepRec, h0, h1]
  | L1 =>
      rcases d with _ | _ | _ | k
      · cases st <;> rfl
      · cases st <;> rfl
      · cases st <;> rfl
      · have h0 : (min (k + 3) 4 == 0) = false := beq_false_of_ne (by omega)
        have h1 : (min (k + 3) 4 == 1) = false := beq_false_of_ne (by omega)
        have h2 : (min (k + 3) 4 == 2) = false := beq_false_of_ne (by omega)
        cases st <;> simp [dfaStep322, tagWordStackCount, stToFin, toPGTokL, PriorGuarded.dfaStepRec, h0, h1, h2]

private theorem dfaRun_eq (L : List (TokL × ℕ)) (st : PriorGuarded.DfaState) :
    L.foldl (fun q f => dfaStep322 q (f.1, tagWordStackCount f.2)) (stToFin st) =
      stToFin (PriorGuarded.dfaRunL st (toPGPairsL L)) := by
  induction L generalizing st with | nil => rfl | cons f ps ih =>
    rcases f with ⟨t, d⟩
    change ps.foldl (fun q f => dfaStep322 q (f.1, tagWordStackCount f.2)) (dfaStep322 (stToFin st) (t, tagWordStackCount d)) =
      stToFin (PriorGuarded.dfaRunL (PriorGuarded.dfaStepRec st (toPGTokL t, d)) (toPGPairsL ps))
    rw [dfaStep322_eq, ih]

private theorem headBits2RTag_eq (R : List (TokR × ℕ)) :
    headBits2RTag ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) = PriorGuarded.headBits2R (toPGPairsR R) := by
  cases R with | nil => rfl | cons f _ => rcases f with ⟨t, d⟩; cases t with
    | R01 | R0 => rfl
    | R1 => cases d with | zero => rfl | succ k => simp [headBits2RTag, tagWordStackCount, toPGPairsR, toPGTokR, PriorGuarded.headBits2R]

private theorem modeSeed322_eq (m : StackMode) (b : Bool × Bool) :
    modeSeed322 m b = stToFin (PriorGuarded.modeDfaInit (toPGMode m) b) := by
  rcases b with ⟨b1, b2⟩; cases m <;> cases b1 <;> cases b2 <;> rfl

private theorem dfaAcc322_eq (st : PriorGuarded.DfaState) : dfaAcc322 (stToFin st) = PriorGuarded.dfaIsAcc st := by
  cases st <;> rfl

private theorem evalOneSidedValid_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = PriorGuarded.validState (toGLC s) := by
  rcases s with ⟨m, L, R⟩
  have hdfa : evalOneSidedDfa
      { topDown := true, seed := (fun m td _ => modeSeed322 m (headBits2RTag td)),
         step := dfaStep322, acc := (fun _ qEnd => dfaAcc322 qEnd) }
      m L R = PriorGuarded.dfaIsAcc (PriorGuarded.dfaRunL (PriorGuarded.modeDfaInit (toPGMode m) (PriorGuarded.headBits2R (toPGPairsR R))) (toPGPairsL L)) := by
    change dfaAcc322 (L.foldl (fun q f => dfaStep322 q (f.1, tagWordStackCount f.2)) (modeSeed322 m (headBits2RTag ((R.take 4).map fun f => (f.1, tagWordStackCount f.2))))) = _
    rw [headBits2RTag_eq, modeSeed322_eq, dfaRun_eq, dfaAcc322_eq]
  change (true && true && checkWordStackWindows guardSpec.winOkL L && checkWordStackWindows guardSpec.winOkR R &&
    checkWordStackTail guardSpec.tailOkL L && checkWordStackTail guardSpec.tailOkR R &&
    evalOneSidedDfa ({ topDown := true, seed := fun m td _ => modeSeed322 m (headBits2RTag td), step := dfaStep322, acc := fun _ qEnd => dfaAcc322 qEnd } : OneSidedWordStackDfa StackMode TokL TokR 12) m L R) =
    PriorGuarded.validState (toGLC ⟨m, L, R⟩)
  rw [hdfa]
  simp only [PriorGuarded.validState, toGLC, ← checkWinTailL_eq L, ← checkWinTailR_eq R, Bool.true_and]
  cases checkWordStackWindows guardSpec.winOkL L <;> cases checkWordStackWindows guardSpec.winOkR R <;>
    cases checkWordStackTail guardSpec.tailOkL L <;> cases checkWordStackTail guardSpec.tailOkR R <;>
    cases PriorGuarded.dfaIsAcc _ <;> rfl

private theorem evalOneSidedValid_iff_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ PriorGuarded.validState (toGLC s) = true := by
  rw [evalOneSidedValid_eq_prior]

-- Direct 13-state DFA bit-run equivalence (`NoFactor [1, 1, 1, 1]`)
private def dfaBitStep (q : Fin 13) (b : Fin 2) : Fin 13 :=
  match b with
  | 0 => match q.val with
    | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 3 | 4 => 11 | 5 => 8 | 6 => 12
    | 7 => 8 | 8 => 12 | 9 => 9 | 10 => 12 | 11 => 0 | _ => 9
  | 1 => match q.val with
    | 0 => 0 | 1 => 4 | 2 => 10 | 3 => 5 | 4 => 0 | 5 => 0 | 6 => 0
    | 7 => 10 | 8 => 7 | 9 => 5 | 10 => 5 | 11 => 2 | _ => 7

private def dfaBitRun (q : Fin 13) (bs : List (Fin 2)) : Fin 13 := bs.foldl dfaBitStep q
private theorem dfaBitRun_append (q : Fin 13) (a b : List (Fin 2)) : dfaBitRun q (a ++ b) = dfaBitRun (dfaBitRun q a) b := List.foldl_append

private theorem dfaBitRun_zero_acc (q : Fin 13) (k : ℕ) :
    dfaAcc322 (dfaBitRun q (List.replicate k 0)) = dfaAcc322 q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      have hstep : dfaBitRun q (List.replicate (k + 1) 0) = dfaBitRun (dfaBitStep q 0) (List.replicate k 0) := rfl
      rw [hstep, ih (dfaBitStep q 0)]
      match q with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl

private theorem dfaBitRun_sink (bs : List (Fin 2)) : dfaBitRun 0 bs = 0 := by
  induction bs with | nil => rfl | cons b bs ih =>
    have h0 : dfaBitStep 0 b = 0 := by match b with | 0 | 1 => rfl
    simp only [dfaBitRun, List.foldl_cons, h0]; exact ih

private theorem dfaBitRun_forb (q : Fin 13) : dfaBitRun q [1, 1, 1, 1] = 0 := by
  match q with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl

private def encBitsL : List (TokL × ℕ) → List (Fin 2)
  | [] => [] | (t, d) :: rest => (specL.word t ^ (specL.stride t * d + specL.offset t)) ++ encBitsL rest

private theorem encGuardedHalf_eq_bitsL (L : List (TokL × ℕ)) :
    encGuardedHalf specL L = encBitsL L +> (default : ListBlank (Fin 2)) := by
  induction L with | nil => rfl | cons f ps ih =>
    rcases f with ⟨t, d⟩; change _ +> encGuardedHalf specL ps = (_ ++ encBitsL ps) +> default; rw [ih, append_assoc_lb]

private theorem dfaBitRun_frame (q : Fin 13) (t : TokL) (d : ℕ) :
    dfaBitRun q (specL.word t ^ (specL.stride t * d + specL.offset t)) =
      dfaStep322 q (t, tagWordStackCount d) := by
  cases t with
  | L0 =>
      have h0 : ∀ n (x : Fin 13), dfaBitRun x (([0] : List (Fin 2)) ^ (n + 2)) = dfaStep322 x (.L0, tagWordStackCount n) := by
        intro n; induction n with
        | zero => intro x; match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
        | succ m ih =>
            intro x
            rw [show ([0] : List (Fin 2)) ^ (m + 3) = [0] ++ ([0] : List (Fin 2)) ^ (m + 2) from rfl, dfaBitRun_append, ih]
            rcases m with _ | k
            · match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
            · match x with
              | 0 | 1 | 2 | 3 | 4 | 6 | 8 | 9 | 10 | 11 | 12 => rfl
              | 5 | 7 => simp [dfaBitRun, dfaBitStep, dfaStep322, tagWordStackCount]
      simpa [specL] using h0 d q
  | L01 =>
      have h0 : ∀ n (x : Fin 13), dfaBitRun x (([0, 1] : List (Fin 2)) ^ (n + 1)) = dfaStep322 x (.L01, tagWordStackCount n) := by
        intro n; induction n with
        | zero => intro x; match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
        | succ m ih =>
            intro x
            rw [show ([0, 1] : List (Fin 2)) ^ (m + 2) = [0, 1] ++ ([0, 1] : List (Fin 2)) ^ (m + 1) from rfl, dfaBitRun_append, ih]
            rcases m with _ | _ | k
            · match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
            · match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
            · match x with
              | 0 | 5 | 6 | 7 | 8 | 10 | 11 => rfl
              | 1 | 2 | 3 | 9 | 12 =>
                  have h0' : (min (k + 3) 4 == 0) = false := beq_false_of_ne (by omega)
                  simp [dfaBitRun, dfaBitStep, dfaStep322, tagWordStackCount, h0']
              | 4 =>
                  have h0' : (min (k + 3) 4 == 0) = false := beq_false_of_ne (by omega)
                  have h1' : (min (k + 3) 4 == 1) = false := beq_false_of_ne (by omega)
                  have ha : (min (k + 2) 4 == 0) = false := beq_false_of_ne (by omega)
                  simp [dfaBitRun, dfaBitStep, dfaStep322, tagWordStackCount, h0', h1', ha]
      simpa [specL] using h0 d q
  | L1 =>
      have h0 : ∀ n (x : Fin 13), dfaBitRun x (([1] : List (Fin 2)) ^ (n + 1)) = dfaStep322 x (.L1, tagWordStackCount n) := by
        intro n; induction n with
        | zero => intro x; match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
        | succ m ih =>
            intro x
            rw [show ([1] : List (Fin 2)) ^ (m + 2) = [1] ++ ([1] : List (Fin 2)) ^ (m + 1) from rfl, dfaBitRun_append, ih]
            rcases m with _ | _ | _ | k
            · match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
            · match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
            · match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
            · match x with
              | 0 | 4 | 5 | 6 => rfl
              | 1 | 3 | 9 | 10 =>
                  simp [dfaBitRun, dfaBitStep, dfaStep322, tagWordStackCount]
              | 2 | 7 =>
                  have ha : (min (k + 3) 4 == 0) = false := beq_false_of_ne (by omega)
                  simp [dfaBitRun, dfaBitStep, dfaStep322, tagWordStackCount, ha]
              | 8 | 11 | 12 =>
                  have ha : (min (k + 3) 4 == 0) = false := beq_false_of_ne (by omega)
                  have hb : (min (k + 3) 4 == 1) = false := beq_false_of_ne (by omega)
                  simp [dfaBitRun, dfaBitStep, dfaStep322, tagWordStackCount, ha, hb]
      simpa [specL] using h0 d q

private theorem dfaFold_eq_bitRun (L : List (TokL × ℕ)) (q : Fin 13) :
    L.foldl (fun x f => dfaStep322 x (f.1, tagWordStackCount f.2)) q = dfaBitRun q (encBitsL L) := by
  induction L generalizing q with | nil => rfl | cons f ps ih =>
    rcases f with ⟨t, d⟩; simp only [List.foldl_cons, encBitsL, dfaBitRun_append, dfaBitRun_frame, ih]

private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L)
    | .rightSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  intro s _ n
  refine ⟨[1, 1, 1, 1], by decide, fun s' hs' ⟨_, hmatch⟩ => ?_⟩
  have hacc : dfaAcc322 (s'.L.foldl (fun q f => dfaStep322 q (f.1, tagWordStackCount f.2))
      (modeSeed322 s'.mode (headBits2RTag ((s'.R.take 4).map fun f => (f.1, tagWordStackCount f.2))))) = true := by
    have hp := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s').mp hs'
    simpa [evalOneSidedDfa, guardSpec] using hp.2.2.2.2.2.2
  rw [dfaFold_eq_bitRun] at hacc
  set q0 := modeSeed322 s'.mode (headBits2RTag ((s'.R.take 4).map fun f => (f.1, tagWordStackCount f.2)))
  set t := encGuardedHalf specL s'.L
  have ht : t = encBitsL s'.L +> (default : ListBlank (Fin 2)) := encGuardedHalf_eq_bitsL s'.L
  obtain ⟨tail, htail⟩ := lbTake_eq_append (n + 4) (encBitsL s'.L)
  rw [← ht] at htail
  have htake : lbTake (n + 4) t = lbTake n t ++ [1, 1, 1, 1] := lbTake_add_eq n t [1, 1, 1, 1] hmatch
  rw [htake, List.append_assoc] at htail
  have hdead : dfaBitRun q0 (lbTake n t ++ ([1, 1, 1, 1] ++ tail)) = 0 := by
    rw [dfaBitRun_append, dfaBitRun_append, dfaBitRun_forb, dfaBitRun_sink]
  rcases lb_eq_implies_zeros_pad (encBitsL s'.L) (lbTake n t ++ ([1, 1, 1, 1] ++ tail)) (ht.symm.trans htail) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, dfaBitRun_append, dfaBitRun_zero_acc, hdead] at hacc; cases hacc
  · have h2 := congrArg (fun w => dfaAcc322 (dfaBitRun q0 w)) hk
    rw [hdead, dfaBitRun_append, dfaBitRun_zero_acc, hacc] at h2; cases h2


private theorem valid_framesL : ∀ L : List (TokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true →
    checkWordStackTail guardSpec.tailOkL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | L0 => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | L01 => exact ⟨by simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
      | L1 => exact ⟨by simp [specL, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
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
        · rw [not_pp_01_0 (d₁ + 1) (d₂ + 2) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_0_01 (d₁ + 2) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 2) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 2) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with | nil => trivial | cons r₃ _ =>
          refine ⟨fun h => ?_, hn3⟩
          cases t₁ <;> cases t₂ <;> cases r₃.1 <;> simp [specL] at h

private theorem valid_framesR : ∀ R : List (TokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | R0 => simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at htail
      | R01 => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
      | R1 => exact ⟨by simp [specR, GuardedMergedFrames_nil, GuardedMergedFrames_singleton, GuardedMergedFrames_cons_cons], trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩⟩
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
        · rw [not_pp_01_0 (d₁ + 1) (d₂ + 2) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_0_01 (d₁ + 2) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
        · rw [not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (d₁ + 2) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)] at hpp; cases hpp
        · rw [not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (d₁ + 1) (d₂ + 2) (by omega) (by omega)] at hpp; cases hpp
        · exact absurd rfl hne
      · cases rest with | nil => trivial | cons r₃ _ =>
          refine ⟨fun h => ?_, hn3⟩
          cases t₁ <;> cases t₂ <;> cases r₃.1 <;> simp [specR] at h

private theorem evalNonTwL_no_101 : ∀ L : List (TokL × ℕ),
    ¬ ([1, 0, 1] : List (Fin 2)) <:+: evalNonTw01 specL .L01 L
  | [] => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw01] at this
  | (.L01, _) :: _ => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw01, specL] at this
  | (.L0, d) :: rest => by
      have ih := evalNonTwL_no_101 rest
      have hev : evalNonTw01 specL .L01 ((.L0, d) :: rest) =
          List.replicate (d + 2) (0 : Fin 2) ++ evalNonTw01 specL .L01 rest := by
        simp [evalNonTw01, specL, pow_replicate]
      rw [hev]; exact list_101_not_infix_zeros_prepend (by omega) ih
  | (.L1, d) :: rest => by
      have ih := evalNonTwL_no_101 rest
      have hno01 : ¬ ([0, 1] : List (Fin 2)) <+: evalNonTw01 specL .L01 rest := by
        cases rest with
        | nil => intro ⟨s, h⟩; cases h
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | L01 => intro ⟨s, h⟩; simp [evalNonTw01, specL] at h
          | L1 => intro ⟨s, h⟩; simp [evalNonTw01, specL, list_pow_succ'] at h
          | L0 => intro ⟨s, h⟩; simp [evalNonTw01, specL, list_pow_succ'] at h
      have hev : evalNonTw01 specL .L01 ((.L1, d) :: rest) =
          List.replicate (d + 1) (1 : Fin 2) ++ evalNonTw01 specL .L01 rest := by
        simp [evalNonTw01, specL, pow_replicate]
      rw [hev]; exact list_101_not_infix_ones_prepend hno01 ih

private theorem coalesced_L : ∀ L : List (TokL × ℕ), GuardedCoalescedWord specL .L01 L
  | [] => trivial
  | f :: rest =>
      ⟨not_infix_of_prefix (takeNonTw_prefix_eval specL .L01 (f :: rest) _)
        (not_infix_0101_of_not_101 (evalNonTwL_no_101 (f :: rest))), coalesced_L rest⟩

private theorem evalNonTwR_no_101 : ∀ R : List (TokR × ℕ),
    ¬ ([1, 0, 1] : List (Fin 2)) <:+: evalNonTw01 specR .R01 R
  | [] => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw01] at this
  | (.R01, _) :: _ => by intro ⟨p, s, h⟩; have := congrArg List.length h; simp [evalNonTw01, specR] at this
  | (.R0, d) :: rest => by
      have ih := evalNonTwR_no_101 rest
      have hev : evalNonTw01 specR .R01 ((.R0, d) :: rest) =
          List.replicate (d + 2) (0 : Fin 2) ++ evalNonTw01 specR .R01 rest := by
        simp [evalNonTw01, specR, pow_replicate]
      rw [hev]; exact list_101_not_infix_zeros_prepend (by omega) ih
  | (.R1, d) :: rest => by
      have ih := evalNonTwR_no_101 rest
      have hno01 : ¬ ([0, 1] : List (Fin 2)) <+: evalNonTw01 specR .R01 rest := by
        cases rest with
        | nil => intro ⟨s, h⟩; cases h
        | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with
          | R01 => intro ⟨s, h⟩; simp [evalNonTw01, specR] at h
          | R1 => intro ⟨s, h⟩; simp [evalNonTw01, specR, list_pow_succ'] at h
          | R0 => intro ⟨s, h⟩; simp [evalNonTw01, specR, list_pow_succ'] at h
      have hev : evalNonTw01 specR .R01 ((.R1, d) :: rest) =
          List.replicate (d + 1) (1 : Fin 2) ++ evalNonTw01 specR .R01 rest := by
        simp [evalNonTw01, specR, pow_replicate]
      rw [hev]; exact list_101_not_infix_ones_prepend hno01 ih

private theorem coalesced_R : ∀ R : List (TokR × ℕ), GuardedCoalescedWord specR .R01 R
  | [] => trivial
  | f :: rest =>
      ⟨not_infix_of_prefix (takeNonTw_prefix_eval specR .R01 (f :: rest) _)
        (not_infix_0101_of_not_101 (evalNonTwR_no_101 (f :: rest))), coalesced_R rest⟩


private theorem list_pow_len {α : Type*} (w : List α) : ∀ k : ℕ, (w ^ k).length = w.length * k
  | 0 => rfl
  | k + 1 => by
      change (w ++ w ^ k).length = w.length * (k + 1)
      rw [List.length_append, list_pow_len w k, Nat.mul_succ, Nat.add_comm]

private theorem guardedFrameBitLen_L_eq (f : TokL × ℕ) :
    guardedFrameBitLen specL f = recordBitLen PriorGuarded.specL (toPGTokL f.1, f.2) := by
  rcases f with ⟨t, d⟩; cases t <;> simp [guardedFrameBitLen, recordBitLen, evalCounterRecord, specL, PriorGuarded.specL, toPGTokL, list_pow_len]
private theorem guardedFrameBitLen_R_eq (f : TokR × ℕ) :
    guardedFrameBitLen specR f = recordBitLen PriorGuarded.specR (toPGTokR f.1, f.2) := by
  rcases f with ⟨t, d⟩; cases t <;> simp [guardedFrameBitLen, recordBitLen, evalCounterRecord, specR, PriorGuarded.specR, toPGTokR, list_pow_len]

private theorem guardedStackBitLen_L_eq (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L = stackRecordBitLen PriorGuarded.specL (toPGPairsL L) := by
  induction L with | nil => rfl | cons f ps ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsL, guardedFrameBitLen_L_eq, ih]
private theorem guardedStackBitLen_R_eq (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R = stackRecordBitLen PriorGuarded.specR (toPGPairsR R) := by
  induction R with | nil => rfl | cons f ps ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsR, guardedFrameBitLen_R_eq, ih]

private theorem halfUpdate_L_of_prior {L L' : List (TokL × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specL (toPGPairsL L) (toPGPairsL L') rd wr peel) :
    HalfUpdate specL L L' rd wr peel := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ | ⟨u, v, t, d₁, d₂, rest, hu, hv, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofPGPairsL u, ofPGPairsL v, ofPGPairsL rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsL hu; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · have h1 := congrArg ofPGPairsL hv; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; exact hlu
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; exact hlv
  · refine Or.inr ⟨ofPGPairsL u, ofPGPairsL v, ofPGTokL t, d₁, d₂, ofPGPairsL rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsL hu; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · have h1 := congrArg ofPGPairsL hv; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · cases t <;> rfl
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; cases t <;> simpa [ofPGTokL, specL, PriorGuarded.specL] using hlu
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; cases t <;> simpa [ofPGTokL, specL, PriorGuarded.specL] using hlv

private theorem halfUpdate_R_of_prior {R R' : List (TokR × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specR (toPGPairsR R) (toPGPairsR R') rd wr peel) :
    HalfUpdate specR R R' rd wr peel := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ | ⟨u, v, t, d₁, d₂, rest, hu, hv, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofPGPairsR u, ofPGPairsR v, ofPGPairsR rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsR hu; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · have h1 := congrArg ofPGPairsR hv; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; exact hlu
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; exact hlv
  · refine Or.inr ⟨ofPGPairsR u, ofPGPairsR v, ofPGTokR t, d₁, d₂, ofPGPairsR rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsR hu; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · have h1 := congrArg ofPGPairsR hv; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · cases t <;> rfl
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; cases t <;> simpa [ofPGTokR, specR, PriorGuarded.specR] using hlu
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; cases t <;> simpa [ofPGTokR, specR, PriorGuarded.specR] using hlv


private theorem local_step_mBL_L01 (d : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm ((([0, 1] : List (Fin 2)) ^ (d + 1) +> L) <{{1}} R) (2 * (d + 1)) =
      some (L <{{1}} (([0, 1] : List (Fin 2)) ^ (d + 1) +> R)) := by
  have h1 : ∀ l r : ListBlank (Fin 2),
      multiStep target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> l)) <{{1}} r) 2 =
        some (l <{{1}} ((0 : Fin 2) >> ((1 : Fin 2) >> r))) := by
    intro l r; simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have hloop : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      multiStep target_tm ((([0, 1] : List (Fin 2)) ^ k +> l) <{{1}} r) (2 * k) =
        some (l <{{1}} (([0, 1] : List (Fin 2)) ^ k +> r)) := by
    intro k; induction k with | zero => intro l r; rfl | succ k ih =>
      intro l r
      have hcomb := ms_add (h1 (([0, 1] : List (Fin 2)) ^ k +> l) r) (ih l ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
      have hr : ([0, 1] : List (Fin 2)) ^ k +> ((0 : Fin 2) >> ((1 : Fin 2) >> r)) = ([0, 1] : List (Fin 2)) ^ (k + 1) +> r := by
        simpa [append_assoc_lb] using congrArg (· +> r) (show ([0, 1] : List (Fin 2)) ^ k ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ (k + 1) by rw [show ([0, 1] : List (Fin 2)) ^ k ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ k ++ ([0, 1] : List (Fin 2)) ^ 1 from rfl, ← list_pow_add'])
      rw [show 2 + 2 * k = 2 * (k + 1) by omega, hr] at hcomb; exact hcomb
  exact hloop (d + 1) L R


private theorem step_sound_bridge
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have hv_pg : PriorGuarded.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hs_pg : PriorGuarded.stepMacro (toGLC s) = some (toGLC s') := by
    unfold stepStack at hs
    cases h : PriorGuarded.stepMacro (toGLC s) with
    | none => rw [h] at hs; simp at hs
    | some g => rw [h] at hs; simp only [Option.map_some, Option.some.injEq] at hs; rw [← hs, to_ofGLC]
  obtain ⟨hv'_pg, n, hscp, hms⟩ := PriorGuarded.guarded_list_counter_step_sound (toGLC s) (toGLC s') hv_pg hs_pg
  have hm_eq : ∀ m, PriorGuarded.modeIsRight (toPGMode m) = modeIsRight m := fun m => by cases m <;> rfl
  have hcL : ∀ m X, gsEffCushionLen specL (modePfxL m) X = 0 := fun _ _ => by simp [specL, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxL]
  have hcR : ∀ m X, gsEffCushionLen specR (modePfxR m) X = 0 := fun _ _ => by simp [specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR]
  have hcL_pg : ∀ m (L : List (PriorGuarded.TokL × ℕ)), glcEffCushionLen (PriorGuarded.modePfxL m) L = 0 :=
    fun m _ => by cases m <;> rfl
  have hcR_pg : ∀ m (R : List (PriorGuarded.TokR × ℕ)), glcEffCushionLen (PriorGuarded.modePfxR m) R = 0 :=
    fun m _ => by cases m <;> rfl
  refine ⟨(evalOneSidedValid_iff_prior s').mpr hv'_pg, n, ?_, ?_, ?_, ?_⟩
  · rcases hscp.1 with ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr, hnot, hsame, hpL, hpR⟩
    rw [hcL, hcR, hcL, hcR]
    simp only [PriorGuarded.sys, toGLC, hm_eq, hcL_pg, hcR_pg] at huL huR hnot hsame hpL hpR
    refine ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, halfUpdate_L_of_prior huL, halfUpdate_R_of_prior huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hnot
    · intro heqm; have hs0 := hsame heqm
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
    rcases cp with ⟨q, T⟩; cases q with | none => cases hmv | some q' =>
      simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢; cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.2 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩; cases q with | none => cases hmv | some q' =>
      simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢; cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms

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


theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have ⟨hv', n, hj, hdL, hdR, hms⟩ := step_sound_bridge s s' hv hs
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR | mDR | mCL | mEL => exact ⟨hv', n, hj, hdL, hdR, hms⟩
  | mBL => cases L with | nil => exact ⟨hv', n, hj, hdL, hdR, hms⟩ | cons f Ls =>
      rcases f with ⟨t, d⟩; cases t with | L0 | L1 => exact ⟨hv', n, hj, hdL, hdR, hms⟩ | L01 =>
        have hs' : s' = ⟨.mBL, Ls, ofPGPairsR (PriorGuarded.push01R (d + 1) (toPGPairsR R))⟩ := by
          change some ⟨.mBL, ofPGPairsL (toPGPairsL Ls), ofPGPairsR (PriorGuarded.push01R (d + 1) (toPGPairsR R))⟩ = some s' at hs
          rw [of_toPGPairsL] at hs; injection hs with h; exact h.symm
        subst hs'; set R' := ofPGPairsR (PriorGuarded.push01R (d + 1) (toPGPairsR R))
        have hpushR : encGuardedHalf specR R' = ([0, 1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specR R := by
          cases R with
          | nil => change encGuardedHalf specR [(.R01, d)] = ([0, 1] : List (Fin 2)) ^ (d + 1) +> (default : ListBlank (Fin 2)); simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]
          | cons g ys => rcases g with ⟨tg, dg⟩; cases tg with
            | R01 =>
                have hsub : R' = (.R01, dg + d + 1) :: ys := by change (.R01, dg + d + 1) :: ofPGPairsR (toPGPairsR ys) = _; rw [of_toPGPairsR]
                rw [hsub]; simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.one_mul]
                rw [show dg + d + 1 + 1 = (d + 1) + (dg + 1) by omega, list_pow_add', append_assoc_lb]
            | R0 =>
                have hsub : R' = (.R01, d) :: (.R0, dg) :: ys := by change (.R01, d) :: (.R0, dg) :: ofPGPairsR (toPGPairsR ys) = _; rw [of_toPGPairsR]
                rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]
            | R1 =>
                have hsub : R' = (.R01, d) :: (.R1, dg) :: ys := by change (.R01, d) :: (.R1, dg) :: ofPGPairsR (toPGPairsR ys) = _; rw [of_toPGPairsR]
                rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]
        have hloc : (evalStackCfg ⟨.mBL, (.L01, d) :: Ls, R⟩) [target_tm]⊢^{2 * (d + 1)} evalStackCfg ⟨.mBL, Ls, R'⟩ := by
          simpa [evalStackCfg, hpushR, encGuardedHalf_nil, encGuardedHalf_cons, specL] using local_step_mBL_L01 d (encGuardedHalf specL Ls) (encGuardedHalf specR R)
        have huR : HalfUpdate specR R R' 0 (2 * (d + 1)) false ∧ guardedStackBitLen specR R' = guardedStackBitLen specR R + 2 * (d + 1) := by
          cases R with
          | nil =>
              have hsub : R' = [(.R01, d)] := rfl
              refine ⟨Or.inl ⟨[], [(.R01, d)], [], rfl, hsub, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩, by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]⟩
          | cons g ys => rcases g with ⟨tg, dg⟩; cases tg with
            | R01 =>
                have hsub : R' = (.R01, dg + d + 1) :: ys := by change (.R01, dg + d + 1) :: ofPGPairsR (toPGPairsR ys) = _; rw [of_toPGPairsR]
                refine ⟨Or.inr ⟨[], [], .R01, dg, dg + d + 1, ys, rfl, hsub, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, by simp [show ¬(dg + d + 1 < dg) by omega]⟩, ?_⟩
                rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
            | R0 =>
                have hsub : R' = (.R01, d) :: (.R0, dg) :: ys := by change (.R01, d) :: (.R0, dg) :: ofPGPairsR (toPGPairsR ys) = _; rw [of_toPGPairsR]
                refine ⟨Or.inl ⟨[], [(.R01, d)], (.R0, dg) :: ys, rfl, hsub, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩, ?_⟩
                rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
            | R1 =>
                have hsub : R' = (.R01, d) :: (.R1, dg) :: ys := by change (.R01, d) :: (.R1, dg) :: ofPGPairsR (toPGPairsR ys) = _; rw [of_toPGPairsR]
                refine ⟨Or.inl ⟨[], [(.R01, d)], (.R1, dg) :: ys, rfl, hsub, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩, ?_⟩
                rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
        have hj' : UnifiedJBLU specL specR false false 0 0 0 0 ((.L01, d) :: Ls) Ls R R' (2 * (d + 1)) :=
          ⟨by omega, 2 * (d + 1), 0, 0, 2 * (d + 1), false, false,
            Or.inl ⟨[(.L01, d)], [], Ls, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩,
            huR.1, by omega, by omega, by simp, fun _ => ⟨Or.inr (by omega), rfl⟩, by simp, by simp⟩
        exact ⟨hv', 2 * (d + 1), by simpa [modeIsRight, modePfxL, modePfxR, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons] using hj',
          (fun h => by cases h), (fun _ h => by cases h), hloc⟩

private def altRCore : ℕ → List (TokR × ℕ)
  | 0 => [] | n + 1 => match altRCore n with | (.R01, d) :: rs => (.R1, 0) :: (.R01, d) :: rs | rs => (.R01, 0) :: rs
private def altR : ℕ → List (TokR × ℕ)
  | 0 => [] | D + 1 => (.R01, 0) :: match altRCore D with | (.R01, d) :: rs => (.R1, 0) :: (.R01, d) :: rs | rs => rs

private theorem altRCore_ok : ∀ n : ℕ,
    checkWordStackWindows guardSpec.winOkR (altRCore n) = true ∧
    checkWordStackTail guardSpec.tailOkR (altRCore n) = true ∧ (altRCore n).length = n
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 => by
      obtain ⟨hw, ht, hl⟩ := altRCore_ok n; simp only [altRCore]
      cases h : altRCore n with | nil => rw [h] at hl; exact ⟨rfl, rfl, by simp [← hl]⟩ | cons f rs =>
        rw [h] at hw ht hl; rcases f with ⟨t, d⟩; cases t <;> refine ⟨?_, ht, by simp [← hl]⟩ <;>
          (cases rs <;> [exact rfl; exact (Bool.and_eq_true _ _).mpr ⟨rfl, hw⟩])

private def s_depth : ℕ → GuardedStackState StackMode TokL TokR
  | 0 => ⟨.mAR, [], []⟩
  | D' + 1 => ⟨.mDR, [], altR (D' + 1)⟩
private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.L01, D)], [(.R01, 0)]⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  cases D with
  | zero => exact ⟨rfl, le_refl 0⟩
  | succ D' =>
      obtain ⟨hw, ht, hl⟩ := altRCore_ok D'
      have hok : checkWordStackWindows guardSpec.winOkR (altR (D' + 1)) = true ∧
          checkWordStackTail guardSpec.tailOkR (altR (D' + 1)) = true ∧ D' + 1 ≤ (altR (D' + 1)).length := by
        dsimp only [altR]; cases h : altRCore D' with
        | nil => rw [h] at hl; have hD0 : D' = 0 := hl.symm; subst hD0; exact ⟨rfl, rfl, by decide⟩
        | cons f rs =>
            rw [h] at hw ht hl; rcases f with ⟨t, d⟩; cases t with
            | R01 => refine ⟨?_, ht, by simp [← hl]⟩; cases rs <;> [exact rfl; exact (Bool.and_eq_true _ _).mpr ⟨rfl, (Bool.and_eq_true _ _).mpr ⟨rfl, hw⟩⟩]
            | R1 => refine ⟨?_, ht, by simp [← hl]⟩; cases rs <;> [exact rfl; exact (Bool.and_eq_true _ _).mpr ⟨rfl, hw⟩]
            | R0 => refine ⟨?_, ht, by simp [← hl]⟩; cases rs <;> [exact rfl; exact (Bool.and_eq_true _ _).mpr ⟨rfl, hw⟩]
      refine ⟨?_, by simp [s_depth]; omega⟩
      rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
      exact ⟨rfl, rfl, rfl, hok.1, rfl, hok.2.1, rfl⟩

private theorem s_sweep_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_sweep D) = true ∧ ∃ s' n, stepStack (s_sweep D) = some s' ∧ D + 1 ≤ n ∧
      UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L) (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
      (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [target_tm]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest, (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧ D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest, (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧ D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨rfl, ⟨.mBL, [], [(.R01, D + 1)]⟩, 2 * (D + 1), by change some ({ mode := StackMode.mBL, L := [], R := [(.R01, 0 + (D + 1))] } : GuardedStackState StackMode TokL TokR) = some ({ mode := StackMode.mBL, L := [], R := [(.R01, D + 1)] } : GuardedStackState StackMode TokL TokR); rw [Nat.zero_add], by omega, ?_, (fun h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
  · have hj : UnifiedJBLU specL specR false false 0 0 0 0 [(.L01, D)] [] [(.R01, 0)] [(.R01, D + 1)] (2 * (D + 1)) :=
      ⟨by omega, 2 * (D + 1), 0, 0, 2 * (D + 1), false, false,
        Or.inl ⟨[(.L01, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl, rfl⟩,
        Or.inr ⟨[], [], .R01, 0, D + 1, [], rfl, rfl, by decide, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, by simp⟩,
        by omega, by omega, by simp, fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]), rfl⟩, by simp, by simp⟩
    simpa [s_sweep, modeIsRight, modePfxL, modePfxR, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons] using hj
  · have hr := local_step_mBL_L01 D default (([0, 1] : List (Fin 2)) +> default)
    have hcomb : ([0, 1] : List (Fin 2)) ^ (D + 1) +> (([0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) =
        ([0, 1] : List (Fin 2)) ^ (D + 2) +> default := by
      have hpow : ([0, 1] : List (Fin 2)) ^ (D + 1) ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ (D + 2) := by
        rw [show ([0, 1] : List (Fin 2)) ^ (D + 1) ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ (D + 1) ++ ([0, 1] : List (Fin 2)) ^ 1 from rfl, ← list_pow_add']
      rw [← append_assoc_lb, hpow]
    change multiStep target_tm (([0, 1] ^ (1 * D + 1) +> default) <{{1}} ([0, 1] ^ (1 * 0 + 1) +> default)) (2 * (D + 1)) =
      some (default <{{1}} ([0, 1] ^ (1 * (D + 1) + 1) +> default))
    simp only [Nat.one_mul, Nat.mul_zero, Nat.zero_add]
    rw [show ([0, 1] : List (Fin 2)) ^ 1 = [0, 1] from rfl]
    rwa [← hcomb]
  · exact Or.inl ⟨[(.L01, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩

theorem init_reaches_one_sided_word_stack_system : (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  have h := PriorGuarded.init_reaches_guarded_list_counter_system
  have hs₀ : PriorGuarded.evalListCounterCfg PriorGuarded.sys.start = evalStackCfg s₀ := by rw [evalStackCfg_eq_prior]; rfl
  rwa [← target_tm_eq_grd, hs₀] at h

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧ iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧ guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists stepStack s₀ 16 (fun s => decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 12 ∧ 2 ≤ s.L.length + s.R.length)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ 58 (fun s => decide (24 ≤ guardedTotalBitLen specL specR s)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩; simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨16, 58, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, by omega, hp1.2.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧ iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide => 2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧ guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide => 2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧ guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have h1 := checkOrbitAt_exists stepStack s₀ 16 (fun s => decide (2 ≤ s.L.length ∧ 12 ≤ guardedStackBitLen specL s.L ∧ guardedStackBitLen specL s.L ≤ 12)) (by decide)
  have h2 := checkOrbitAt_exists stepStack s₀ 62 (fun s => decide (24 ≤ guardedStackBitLen specL s.L)) (by decide)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩; simp only [decide_eq_true_eq] at hp1 hp2
  exact ⟨16, 62, s1, s2, by decide, by decide, by decide, hs1, hs2, hp1.1, hp1.2.1, by omega⟩

private def checkWordSweepL (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.L, stepStack s with | (.L01, d) :: rest, some s' => decide (3 ≤ d ∧ s'.L == rest) | _, _ => false
private def checkWordSweepR (s : GuardedStackState StackMode TokL TokR) : Bool :=
  match s.R, stepStack s with | (.R01, d) :: rest, some s' => decide (3 ≤ d ∧ s'.R == rest) | _, _ => false

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧ stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ 23 checkWordSweepL (by decide)
  cases hL : s.L with | nil => simp [checkWordSweepL, hL] at hchk | cons f rest =>
    rcases f with ⟨t, d⟩; cases t with | L0 | L1 => simp [checkWordSweepL, hL] at hchk | L01 =>
      cases hst : stepStack s with | none => simp [checkWordSweepL, hL, hst] at hchk | some s' =>
        simp only [checkWordSweepL, hL, hst, decide_eq_true_eq, beq_iff_eq] at hchk
        exact ⟨23, s, s', by decide, hs, hst, d, rest, hL, hchk.1, (.L01, d), by rw [hL, hchk.2]⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧ stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  obtain ⟨s, hs, hchk⟩ := checkOrbitAt_exists stepStack s₀ 14 checkWordSweepR (by decide)
  cases hR : s.R with | nil => simp [checkWordSweepR, hR] at hchk | cons f rest =>
    rcases f with ⟨t, d⟩; cases t with | R0 | R1 => simp [checkWordSweepR, hR] at hchk | R01 =>
      cases hst : stepStack s with | none => simp [checkWordSweepR, hR, hst] at hchk | some s' =>
        simp only [checkWordSweepR, hR, hst, decide_eq_true_eq, beq_iff_eq] at hchk
        exact ⟨14, s, s', by decide, hs, hst, d, rest, hR, hchk.1, (.R01, d), by rw [hR, hchk.2]⟩

private theorem modes_visited_witness :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m; cases m with
  | mCL => obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 0 (fun s => decide (s.mode = .mCL)) (by decide); exact ⟨0, s, by decide, hs, of_decide_eq_true h⟩
  | mBL => obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 1 (fun s => decide (s.mode = .mBL)) (by decide); exact ⟨1, s, by decide, hs, of_decide_eq_true h⟩
  | mAR => obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 3 (fun s => decide (s.mode = .mAR)) (by decide); exact ⟨3, s, by decide, hs, of_decide_eq_true h⟩
  | mDR => obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 8 (fun s => decide (s.mode = .mDR)) (by decide); exact ⟨8, s, by decide, hs, of_decide_eq_true h⟩
  | mEL => obtain ⟨s, hs, h⟩ := checkOrbitAt_exists stepStack s₀ 23 (fun s => decide (s.mode = .mEL)) (by decide); exact ⟨23, s, by decide, hs, of_decide_eq_true h⟩

private theorem audit_modes :
    ∃ modes : List StackMode, modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mAR, .mDR, .mBL, .mCL, .mEL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧ 1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧ 1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧ 2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧ 1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧ (specL.stride t = 0 → specL.offset t = 1) ∧ ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧ (2 ≤ (specL.word t).length → ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧ 1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧ (specR.stride t = 0 → specR.offset t = 1) ∧ ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧ (2 ≤ (specR.word t).length → ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) :=
  ⟨[.L01, .L0, .L1], [.R01, .R0, .R1], by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun t => by cases t <;> decide, fun t => by cases t <;> decide⟩

private theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m; cases m with
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mDR => exact ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBL => exact ⟨1, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mEL => exact ⟨4, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_eval_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hv₁ : evalOneSidedValid guardSpec s₁ = true) (hv₂ : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  have hglc := PriorGuarded.evalListCounterCfg_inj (toGLC s₁) (toGLC s₂)
    ((evalOneSidedValid_iff_prior s₁).mp hv₁) ((evalOneSidedValid_iff_prior s₂).mp hv₂)
    (by simpa [evalStackCfg_eq_prior] using heq)
  simpa [of_toGLC] using congrArg ofGLC hglc

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ => ?_⟩; rcases s with ⟨m, _, _⟩; cases m <;> simp [evalStackCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 12, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L01, .R01,
    by decide, by decide, by decide,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specL] at h ⊢,
    fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> simp [specR] at h ⊢,
    audit_modes, audit_toks, audit_valid_modes, audit_eval_inj, fun _ => Iff.rfl,
    fun s hv =>
      have hp := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv
      have hl := valid_framesL s.L hp.2.2.1 hp.2.2.2.2.1
      have hr := valid_framesR s.R hp.2.2.2.1 hp.2.2.2.2.2.1
      ⟨hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2.1, hr.2.2.1, hl.2.2.2.1, hr.2.2.2.1,
        hl.2.2.2.2.1, hr.2.2.2.2.1, hl.2.2.2.2.2, hr.2.2.2.2.2⟩,
    audit_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s _ => coalesced_L s.L⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s _ => coalesced_R s.R⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L_witness, orbit_word_sweep_R_witness, modes_visited_witness⟩⟩

end BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB
