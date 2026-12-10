/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RC_1LC0RC_0RA0LD_0LEHHH_0LF1LD_1LC1LE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-- Nullary head modes at the left tape boundary (`L = []`) for `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` (`E1=180` pair `797:[180, 192]`). -/
inductive SegMode
  | mAR
  | mDL
  | mEL

/-- Segmented state: boundary mode plus the right tape body preceding the anchored `[1]` gadget. -/
abbrev SegState := SegMode × List (Fin 2)

/-- Left-side sweep tokens emitted during rightward `mAR` scans and drained by `mDL`/`mEL`. -/
inductive LTok
  | l01
  | l001

def lTokWord : LTok → List (Fin 2)
  | .l01 => [0, 1]
  | .l001 => [0, 0, 1]

def encL : List LTok → ListBlank (Fin 2)
  | [] => default
  | t :: ls => lTokWord t +> encL ls

def countL01 : List LTok → ℕ
  | [] => 0
  | .l01 :: ls => countL01 ls + 1
  | .l001 :: ls => countL01 ls

/-- Prefix-hereditary credit balance (`2 * ones - zeros - 3 * pairs11 ≥ 0` on every prefix).
    Starting at credit `c : ℕ` (`0` = floor) with adjacent-`1` flag `prevOne : Bool`:
    - `0` costs `1` (`Δ = -1`, resetting `prevOne := false`)
    - `1` after `0` earns `2` (`Δ = +2`, setting `prevOne := true`)
    - `1` after `1` forms a `11` pair and costs `1` (`Δ = +2 - 3 = -1`, keeping `prevOne := true`).
    Unlike a global sum inequality, `PrefixOk` holds on *every* prefix independently of trailing
    symbols, so it constructively certifies true topological cylinder exclusion
    (`WordRunStack.IsTrulyNowhereDenseHalf`, `int(cl(E)) = ∅`). -/
def PrefixOk : ℕ → Bool → List (Fin 2) → Prop
  | _, _, [] => True
  | c, _, ⟨0, _⟩ :: xs => 1 ≤ c ∧ PrefixOk (c - 1) false xs
  | c, false, ⟨1, _⟩ :: xs => PrefixOk (c + 2) true xs
  | c, true, ⟨1, _⟩ :: xs => 1 ≤ c ∧ PrefixOk (c - 1) true xs

/-- Prefix invariant on the pushed left token stack `L`: every `.l001` token requires at least
    one prior `.l01` token deeper in `L` (`1 ≤ countL01 Ls`). -/
def StackOk : List LTok → Prop
  | [] => True
  | .l01 :: ls => StackOk ls
  | .l001 :: ls => 1 ≤ countL01 ls ∧ StackOk ls

def modeSlack : SegMode → ℕ
  | .mAR => 0
  | .mDL => 0
  | .mEL => 1

def ValidSeg (s : SegState) : Prop :=
  PrefixOk (modeSlack s.1) false (s.2 ++ [1])

def modeOf (s : SegState) : SegMode := s.1

def bitWord (b : Fin 2) : List (Fin 2) := [b]

def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.map bitWord), .gadget [1]]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  match s.1 with
  | .mAR => evalSegmentedHalf (segsL s) {{0}}> evalSegmentedHalf (segsR s)
  | .mDL => evalSegmentedHalf (segsL s) <{{3}} evalSegmentedHalf (segsR s)
  | .mEL => evalSegmentedHalf (segsL s) <{{4}} evalSegmentedHalf (segsR s)

private theorem zMz (config : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm config 0 = some config := rfl

private theorem zMs (config : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm config (n + 1) =
      Option.bind (multiStep target_tm config n) (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem zMt {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n m : ℕ}
    (h1 : c₁ [target_tm]⊢^{n} c₂) (h2 : c₂ [target_tm]⊢^{m} c₃) :
    c₁ [target_tm]⊢^{n + m} c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ n m h1 h2

private theorem zRp_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h1 with ⟨n1, hn1, h1'⟩
  rcases h2 with ⟨n2, hn2, h2'⟩
  exact ⟨n1 + n2, by omega, zMt h1' h2'⟩

private theorem z00 :
    Turing.ListBlank.cons (0 : Fin 2) (default : ListBlank (Fin 2)) = default := by
  apply Turing.ListBlank.ext
  intro i
  cases i <;> rfl

private theorem zDh : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem zDt : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem listBlank_append_cons (a : Fin 2) (xs : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    ((a :: xs) +> lb) = a >> (xs +> lb) := rfl

private theorem listBlank_append_append (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    ((xs ++ ys) +> lb) = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.cons_append, listBlank_append_cons, ih]

private theorem evalFinWord_bitWord (xs : List (Fin 2)) :
    evalSegRegion (.finWord (xs.map bitWord)) = xs := by
  induction xs with
  | nil => simp [evalSegRegion]
  | cons b xs ih =>
      simp [evalSegRegion, bitWord, ih]

private theorem evalSegsL_eq (s : SegState) :
    evalSegmentedHalf (segsL s) = (default : ListBlank (Fin 2)) := rfl

private theorem evalSegsR_eq (s : SegState) :
    evalSegmentedHalf (segsR s) = (s.2 ++ [1]) +> (default : ListBlank (Fin 2)) := by
  simp only [segsR, evalSegmentedHalf, evalFinWord_bitWord, evalSegRegion]
  rw [listBlank_append_append]

private theorem prefixOk_mono_le :
    ∀ (xs : List (Fin 2)) (c c' : ℕ) (p : Bool),
      c ≤ c' → PrefixOk c p xs → PrefixOk c' p xs
  | [], _, _, _, _, _ => trivial
  | ⟨0, _⟩ :: xs, _, _, _, hle, ⟨h1, hr⟩ =>
      ⟨by omega, prefixOk_mono_le xs _ _ false (by omega) hr⟩
  | ⟨1, _⟩ :: xs, _, _, false, hle, hr =>
      prefixOk_mono_le xs _ _ true (by omega) hr
  | ⟨1, _⟩ :: xs, _, _, true, hle, ⟨h1, hr⟩ =>
      ⟨by omega, prefixOk_mono_le xs _ _ true (by omega) hr⟩

private theorem prefixOk_mono_prev {c : ℕ} {xs : List (Fin 2)}
    (h : PrefixOk c true xs) : PrefixOk c false xs := by
  cases xs with
  | nil => trivial
  | cons b ys =>
      match b with
      | ⟨0, _⟩ => exact h
      | ⟨1, _⟩ =>
          rcases h with ⟨_, hrest⟩
          exact prefixOk_mono_le ys _ _ true (by omega) hrest

private theorem prefixOk_00_to_01 {c : ℕ} {xs : List (Fin 2)}
    (h : PrefixOk c false ((0 : Fin 2) :: (0 : Fin 2) :: xs)) :
    PrefixOk c false ((0 : Fin 2) :: (1 : Fin 2) :: xs) := by
  rcases h with ⟨hc1, hc2, hrest⟩
  refine ⟨hc1, ?_⟩
  cases xs with
  | nil => trivial
  | cons b ys =>
      match b with
      | ⟨0, _⟩ =>
          rcases hrest with ⟨h0, htail⟩
          exact ⟨by omega, prefixOk_mono_le ys _ _ false (by omega) htail⟩
      | ⟨1, _⟩ =>
          refine ⟨by omega, ?_⟩
          change PrefixOk (c - 1 - 1 + 2) true ys at hrest
          have heq : c - 1 + 2 - 1 = c - 1 - 1 + 2 := by omega
          simpa only [heq] using hrest

private theorem prefixOk_drop_le (n : ℕ) :
    ∀ (c : ℕ) (p : Bool) (xs : List (Fin 2)),
      PrefixOk c p xs →
      ∃ p', PrefixOk (c + 2 * n) p' (xs.drop n) := by
  induction n with
  | zero => intro c p xs h; exact ⟨p, by simpa using h⟩
  | succ n ih =>
      intro c p xs h
      cases xs with
      | nil => exact ⟨p, by simp [PrefixOk]⟩
      | cons b ys =>
          match b with
          | ⟨0, _⟩ =>
              rcases h with ⟨_, hrest⟩
              rcases ih (c - 1) false ys hrest with ⟨p', hp⟩
              refine ⟨p', ?_⟩
              simpa [List.drop_succ_cons] using prefixOk_mono_le _ _ _ _ (by omega) hp
          | ⟨1, _⟩ =>
              cases p with
              | false =>
                  rcases ih (c + 2) true ys h with ⟨p', hp⟩
                  refine ⟨p', ?_⟩
                  simpa [List.drop_succ_cons] using prefixOk_mono_le _ _ _ _ (by omega) hp
              | true =>
                  rcases h with ⟨_, hrest⟩
                  rcases ih (c - 1) true ys hrest with ⟨p', hp⟩
                  refine ⟨p', ?_⟩
                  simpa [List.drop_succ_cons] using prefixOk_mono_le _ _ _ _ (by omega) hp

private theorem prefixOk_zero_run (k : ℕ) :
    ∀ (c : ℕ) (p : Bool) (xs : List (Fin 2)) (hlen : k ≤ xs.length),
      (∀ j (hj : j < k), xs[j]'(Nat.lt_of_lt_of_le hj hlen) = 0) →
      PrefixOk c p xs →
      k ≤ c := by
  induction k with
  | zero => intro _ _ _ _ _ _; omega
  | succ k ih =>
      intro c p xs hlen hz hok
      cases xs with
      | nil => simp at hlen
      | cons b ys =>
          have hlen' : k ≤ ys.length := by simp at hlen; omega
          have hb0 : b = 0 := hz 0 (by omega)
          subst hb0
          rcases hok with ⟨hc1, hrest⟩
          have hz' : ∀ j (hj : j < k), ys[j]'(Nat.lt_of_lt_of_le hj hlen') = 0 := by
            intro j hj
            exact hz (j + 1) (by omega)
          have hsub := ih (c - 1) false ys hlen' hz' hrest
          omega

private theorem step_mDL_l01 (l r : ListBlank (Fin 2)) :
    ((([0, 1] : List (Fin 2)) +> l) <{{3}} r) [target_tm]⊢^{2}
      (l <{{3}} (([1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mEL_l01 (l r : ListBlank (Fin 2)) :
    ((([0, 1] : List (Fin 2)) +> l) <{{4}} r) [target_tm]⊢^{2}
      (l <{{4}} (([1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mDL_l001 (l r : ListBlank (Fin 2)) :
    ((([0, 0, 1] : List (Fin 2)) +> l) <{{3}} r) [target_tm]⊢^{3}
      (l <{{4}} (([1, 0, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mEL_l001 (l r : ListBlank (Fin 2)) :
    ((([0, 0, 1] : List (Fin 2)) +> l) <{{4}} r) [target_tm]⊢^{3}
      (l <{{3}} (([0, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mDL_nil (r : ListBlank (Fin 2)) :
    ((default : ListBlank (Fin 2)) <{{3}} r) [target_tm]⊢^{1}
      ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    zDh, zDt]

private theorem step_mEL_nil (r : ListBlank (Fin 2)) :
    ((default : ListBlank (Fin 2)) <{{4}} r) [target_tm]⊢^{3}
      ((default : ListBlank (Fin 2)) {{0}}> (([1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt, z00]

private theorem step_mAR_10 (l r : ListBlank (Fin 2)) :
    (l {{0}}> (([1, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{2}
      ((([0, 1] : List (Fin 2)) +> l) {{0}}> r) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mAR_010 (l r : ListBlank (Fin 2)) :
    (l {{0}}> (([0, 1, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{3}
      ((([0, 0, 1] : List (Fin 2)) +> l) {{0}}> r) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mAR_00 (l r : ListBlank (Fin 2)) :
    (l {{0}}> (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{3}
      (l <{{3}} (([0, 1] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mAR_011 (l r : ListBlank (Fin 2)) :
    (l {{0}}> (([0, 1, 1] : List (Fin 2)) +> r)) [target_tm]⊢^{3}
      ((([0, 1] : List (Fin 2)) +> l) <{{3}} ((0 : Fin 2) >> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_mAR_end1 (l : ListBlank (Fin 2)) :
    (l {{0}}> (([1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{5}
      ((([0, 1] : List (Fin 2)) +> l) <{{3}} (([0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_mAR_end01 (l : ListBlank (Fin 2)) :
    (l {{0}}> (([0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{6}
      ((([0, 0, 1] : List (Fin 2)) +> l) <{{3}} (([0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_mAR_end011 (l : ListBlank (Fin 2)) :
    (l {{0}}> (([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{5}
      (l <{{3}} (([1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, z00]

private theorem step_mAR_halt11 (l r : ListBlank (Fin 2)) :
    ∃ cfg', ((l {{0}}> (([1, 1] : List (Fin 2)) +> r)) [target_tm]⊢^{2} cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨(((1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> r)), ?_, ?_⟩
  · simp only [zMs, zMz, Option.bind_some, Option.map,
      step, target_tm, Turing.Tape.write, Turing.Tape.move,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Turing.ListBlank.append]
  · simp [step, target_tm]

/-- Multi-step inductive leftward sweep draining the entire `List LTok` stack `L` to `default`. -/
theorem sweepLeft_sound (L : List LTok) :
    ∀ (isEL : Bool) (body : List (Fin 2)),
      StackOk L →
      PrefixOk (countL01 L) false (body ++ [1]) →
      ∃ (m' : SegMode) (body' : List (Fin 2)) (n : ℕ),
        ValidSeg (m', body') ∧
        (if isEL then (encL L <{{4}} ((body ++ [1]) +> (default : ListBlank (Fin 2))))
         else (encL L <{{3}} ((body ++ [1]) +> (default : ListBlank (Fin 2)))))
          [target_tm]⊢^{n} evalCfg (m', body') := by
  induction L with
  | nil =>
      intro isEL body _ hphi
      cases isEL with
      | false =>
          refine ⟨.mDL, body, 0, hphi, ?_⟩
          simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL, Bool.false_eq_true, ↓reduceIte]
          exact zMz _
      | true =>
          refine ⟨.mEL, body, 0,
            prefixOk_mono_le (body ++ [1]) 0 1 false (by omega) hphi, ?_⟩
          simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL, ↓reduceIte]
          exact zMz _
  | cons tok Ls ih =>
      intro isEL body hS hphi
      cases tok with
      | l01 =>
          cases isEL with
          | false =>
              have hphi' : PrefixOk (countL01 Ls) false ((1 :: 0 :: body) ++ [1]) := by
                change 1 ≤ countL01 Ls + 2 ∧
                  PrefixOk (countL01 Ls + 2 - 1) false (body ++ [1])
                refine ⟨by omega, ?_⟩
                simpa only [countL01, show countL01 Ls + 2 - 1 = countL01 Ls + 1 by omega] using hphi
              rcases ih false (1 :: 0 :: body) hS hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 2 + n, hval, ?_⟩
              have h1 := step_mDL_l01 (encL Ls) ((body ++ [1]) +> (default : ListBlank (Fin 2)))
              have heq :
                  (([1, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    (((1 :: 0 :: body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, listBlank_append_cons]
                rfl
              rw [heq] at h1
              exact zMt h1 hreach
          | true =>
              have hphi' : PrefixOk (countL01 Ls) false ((1 :: 0 :: body) ++ [1]) := by
                change 1 ≤ countL01 Ls + 2 ∧
                  PrefixOk (countL01 Ls + 2 - 1) false (body ++ [1])
                refine ⟨by omega, ?_⟩
                simpa only [countL01, show countL01 Ls + 2 - 1 = countL01 Ls + 1 by omega] using hphi
              rcases ih true (1 :: 0 :: body) hS hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 2 + n, hval, ?_⟩
              have h1 := step_mEL_l01 (encL Ls) ((body ++ [1]) +> (default : ListBlank (Fin 2)))
              have heq :
                  (([1, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    (((1 :: 0 :: body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, listBlank_append_cons]
                rfl
              rw [heq] at h1
              exact zMt h1 hreach
      | l001 =>
          rcases hS with ⟨h1c, hSLs⟩
          cases isEL with
          | false =>
              have hphi' : PrefixOk (countL01 Ls) false ((1 :: 0 :: 0 :: body) ++ [1]) := by
                change 1 ≤ countL01 Ls + 2 ∧ 1 ≤ countL01 Ls + 2 - 1 ∧
                  PrefixOk (countL01 Ls + 2 - 1 - 1) false (body ++ [1])
                refine ⟨by omega, by omega, ?_⟩
                simpa only [countL01, show countL01 Ls + 2 - 1 - 1 = countL01 Ls by omega] using hphi
              rcases ih true (1 :: 0 :: 0 :: body) hSLs hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 3 + n, hval, ?_⟩
              have h1 := step_mDL_l001 (encL Ls) ((body ++ [1]) +> (default : ListBlank (Fin 2)))
              have heq :
                  (([1, 0, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    (((1 :: 0 :: 0 :: body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, listBlank_append_cons]
                rfl
              rw [heq] at h1
              exact zMt h1 hreach
          | true =>
              have hphi' : PrefixOk (countL01 Ls) false ((0 :: 1 :: 0 :: body) ++ [1]) := by
                change 1 ≤ countL01 Ls ∧ 1 ≤ countL01 Ls - 1 + 2 ∧
                  PrefixOk (countL01 Ls - 1 + 2 - 1) false (body ++ [1])
                refine ⟨h1c, by omega, ?_⟩
                simpa only [countL01, show countL01 Ls - 1 + 2 - 1 = countL01 Ls by omega] using hphi
              rcases ih false (0 :: 1 :: 0 :: body) hSLs hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 3 + n, hval, ?_⟩
              have h1 := step_mEL_l001 (encL Ls) ((body ++ [1]) +> (default : ListBlank (Fin 2)))
              have heq :
                  (([0, 1, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    (((0 :: 1 :: 0 :: body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, listBlank_append_cons]
                rfl
              rw [heq] at h1
              exact zMt h1 hreach

/-- Helper wrapper turning a bounce into `mDL` at `k ≥ 1` steps plus `sweepLeft_sound` into `⊢⁺`. -/
private theorem bounce_to_mDL {c₀ : Cfg (Fin 2) (Fin 6)} {k : ℕ} (hk : 1 ≤ k)
    {body : List (Fin 2)} {L : List LTok}
    (h1 : c₀ [target_tm]⊢^{k} (encL L <{{3}} ((body ++ [1]) +> (default : ListBlank (Fin 2)))))
    (hS : StackOk L)
    (hphi : PrefixOk (countL01 L) false (body ++ [1])) :
    ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases sweepLeft_sound L false body hS hphi with ⟨m', body', n, hval, h2⟩
  refine ⟨evalCfg (m', body'), ⟨k + n, by omega, zMt h1 h2⟩, Or.inl ⟨(m', body'), hval, rfl⟩⟩

/-- 0-to-2-bit lookahead carry state for structural `List.rec` rightward `mAR` scanning. -/
inductive ScanCarry
  | pNil
  | p0
  | p1
  | p01

def carryBits : ScanCarry → List (Fin 2)
  | .pNil => []
  | .p0 => [0]
  | .p1 => [1]
  | .p01 => [0, 1]

/-- Multi-step rightward `mAR` scan by direct structural `List.rec` over `body : List (Fin 2)`
    using the 4-state `ScanCarry` lookahead buffer (`[]`, `[0]`, `[1]`, `[0, 1]`). -/
theorem scanRight_sound (body : List (Fin 2)) :
    ∀ (p : ScanCarry) (L : List LTok),
      StackOk L →
      PrefixOk (countL01 L) false ((carryBits p ++ body) ++ [1]) →
      ∃ cfg',
        ((encL L {{0}}> (((carryBits p ++ body) ++ [1]) +> (default : ListBlank (Fin 2))))
          [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction body with
  | nil =>
      intro p L hS hphi
      cases p with
      | pNil =>
          have h1 := step_mAR_end1 (encL L)
          exact bounce_to_mDL (k := 5) (by omega) (body := [0]) (L := .l01 :: L) h1 hS
            ⟨by simp [countL01], trivial⟩
      | p0 =>
          have h1 := step_mAR_end01 (encL L)
          exact bounce_to_mDL (k := 6) (by omega) (body := [0]) (L := .l001 :: L) h1
            ⟨hphi.1, hS⟩ hphi
      | p1 =>
          rcases step_mAR_halt11 (encL L) (default : ListBlank (Fin 2)) with ⟨cfg', h1, hnone⟩
          exact ⟨cfg', ⟨2, by omega, h1⟩, Or.inr hnone⟩
      | p01 =>
          have h1 := step_mAR_end011 (encL L)
          exact bounce_to_mDL (k := 5) (by omega) (body := []) (L := L) h1 hS trivial
  | cons b rest ih =>
      intro p L hS hphi
      cases p with
      | pNil =>
          match b with
          | ⟨0, _⟩ => exact ih .p0 L hS hphi
          | ⟨1, _⟩ => exact ih .p1 L hS hphi
      | p0 =>
          match b with
          | ⟨0, _⟩ =>
              have h1 := step_mAR_00 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
              exact bounce_to_mDL (k := 3) (by omega) (body := 0 :: 1 :: rest) (L := L) h1 hS
                (prefixOk_00_to_01 hphi)
          | ⟨1, _⟩ => exact ih .p01 L hS hphi
      | p1 =>
          match b with
          | ⟨0, _⟩ =>
              have hphi' : PrefixOk (countL01 (.l01 :: L)) false (rest ++ [1]) := by
                rcases hphi with ⟨_, hrest⟩
                have heq : countL01 L + 2 - 1 = countL01 L + 1 := by omega
                change PrefixOk (countL01 L + 2 - 1) false (rest ++ [1]) at hrest
                rw [heq] at hrest
                exact hrest
              rcases ih .pNil (.l01 :: L) hS hphi' with ⟨cfg', h2, hpost⟩
              have h1 := step_mAR_10 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
              have h1' :
                  (encL L {{0}}> (((1 :: 0 :: rest) ++ [1]) +> (default : ListBlank (Fin 2))))
                    [target_tm]⊢⁺
                  (encL (.l01 :: L) {{0}}> ((rest ++ [1]) +> (default : ListBlank (Fin 2)))) :=
                ⟨2, by omega, h1⟩
              exact ⟨cfg', zRp_trans h1' h2, hpost⟩
          | ⟨1, _⟩ =>
              rcases step_mAR_halt11 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2))) with
                ⟨cfg', h1, hnone⟩
              exact ⟨cfg', ⟨2, by omega, h1⟩, Or.inr hnone⟩
      | p01 =>
          match b with
          | ⟨0, _⟩ =>
              rcases hphi with ⟨hc1, _, hrest⟩
              have hphi' : PrefixOk (countL01 (.l001 :: L)) false (rest ++ [1]) := by
                have heq : countL01 L - 1 + 2 - 1 = countL01 L := by omega
                change PrefixOk (countL01 L - 1 + 2 - 1) false (rest ++ [1]) at hrest
                rw [heq] at hrest
                exact hrest
              rcases ih .pNil (.l001 :: L) ⟨hc1, hS⟩ hphi' with ⟨cfg', h2, hpost⟩
              have h1 := step_mAR_010 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
              have h1' :
                  (encL L {{0}}>
                      (((0 :: 1 :: 0 :: rest) ++ [1]) +> (default : ListBlank (Fin 2))))
                    [target_tm]⊢⁺
                  (encL (.l001 :: L) {{0}}> ((rest ++ [1]) +> (default : ListBlank (Fin 2)))) :=
                ⟨3, by omega, h1⟩
              exact ⟨cfg', zRp_trans h1' h2, hpost⟩
          | ⟨1, _⟩ =>
              have h1 := step_mAR_011 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
              rcases hphi with ⟨hc1, _, hrest⟩
              have hphi' : PrefixOk (countL01 (.l01 :: L)) false ((0 :: rest) ++ [1]) := by
                refine ⟨by simp [countL01], ?_⟩
                have heq1 : countL01 L - 1 + 2 - 1 = countL01 L := by omega
                change PrefixOk (countL01 L - 1 + 2 - 1) true (rest ++ [1]) at hrest
                rw [heq1] at hrest
                have hnext : PrefixOk (countL01 L) false (rest ++ [1]) := prefixOk_mono_prev hrest
                have heq2 : countL01 L + 1 - 1 = countL01 L := by omega
                change PrefixOk (countL01 L + 1 - 1) false (rest ++ [1])
                rw [heq2]
                exact hnext
              exact bounce_to_mDL (k := 3) (by omega) (body := 0 :: rest) (L := .l01 :: L)
                h1 hS hphi'

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, body⟩
  cases m with
  | mAR =>
      have hres := scanRight_sound body .pNil [] trivial hs
      have hev : evalCfg (.mAR, body) =
          (encL [] {{0}}> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) := by
        simp [evalCfg, evalSegsL_eq, evalSegsR_eq, encL]
      rw [hev]
      exact hres
  | mDL =>
      refine ⟨evalCfg (.mEL, 0 :: body), ?_, Or.inl ⟨(.mEL, 0 :: body), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, List.cons_append, listBlank_append_cons]
        exact ⟨1, by omega, step_mDL_nil ((body ++ [1]) +> (default : ListBlank (Fin 2)))⟩
      · exact ⟨Nat.le_refl 1, hs⟩
  | mEL =>
      refine ⟨evalCfg (.mAR, 1 :: 0 :: body), ?_, Or.inl ⟨(.mAR, 1 :: 0 :: body), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, List.cons_append, listBlank_append_cons]
        exact ⟨3, by omega, step_mEL_nil ((body ++ [1]) +> (default : ListBlank (Fin 2)))⟩
      · change 1 ≤ 2 ∧ PrefixOk 1 false (body ++ [1])
        exact ⟨by omega, hs⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

private theorem init_reaches_s0 :
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  refine ⟨(.mDL, [1, 0, 0, 1]), ?_, ?_⟩
  · simp [ValidSeg, modeSlack, PrefixOk]
  · have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
        ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
    rw [h_init]
    have h03 : ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2)))
        [target_tm]⊢^{3}
        ((default : ListBlank (Fin 2)) <{{3}} (([0, 1] : List (Fin 2)) +> default)) := by
      simp only [zMs, zMz, Option.bind_some, Option.map,
        step, target_tm, Turing.Tape.write, Turing.Tape.move,
        Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.ListBlank.append, zDh, zDt]
    have h34 := step_mDL_nil (([0, 1] : List (Fin 2)) +> default)
    have h47 := step_mEL_nil (([0, 0, 1] : List (Fin 2)) +> default)
    have h79 := step_mAR_10 (default : ListBlank (Fin 2)) (([0, 0, 1] : List (Fin 2)) +> default)
    have h912 := step_mAR_00 (([0, 1] : List (Fin 2)) +> default) (([1] : List (Fin 2)) +> default)
    have h1214 := step_mDL_l01 (default : ListBlank (Fin 2)) (([0, 1, 1] : List (Fin 2)) +> default)
    have h14 := zMt (zMt (zMt (zMt (zMt h03 h34) h47) h79) h912) h1214
    refine ⟨14, by omega, ?_⟩
    simpa only [evalCfg, evalSegsL_eq, evalSegsR_eq, List.cons_append, List.nil_append,
      listBlank_append_cons, Turing.ListBlank.append] using h14

private theorem listBlank_nth_append_lt (xs : List (Fin 2)) (lb : ListBlank (Fin 2))
    (i : ℕ) (hi : i < xs.length) :
    (xs +> lb).nth i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [listBlank_append_cons, Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons,
            List.getElem_cons_succ]
          exact ih i (by simpa using hi)

private theorem listBlank_nth_append_ge (xs : List (Fin 2)) (lb : ListBlank (Fin 2))
    (i : ℕ) (hi : xs.length ≤ i) :
    (xs +> lb).nth i = lb.nth (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
          simp only [listBlank_append_cons, Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons,
            List.length_cons, Nat.succ_sub_succ_eq_sub]
          exact ih i (by simpa using hi)

/-- True topological cylinder-exclusion nowhere-density (`int(cl(E)) = ∅`) for `segsL`. -/
private theorem segsL_truly_nowhere_dense : WordRunStack.IsTrulyNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isTrulyNowhereDenseHalf_of_noFactor ValidSeg segsL [1]
    (fun _ _ => WordRunStack.noFactor_default [1] 0 (by decide) (by decide))

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  segsL_truly_nowhere_dense.toIsNowhereDenseFamily

/-- True topological cylinder-exclusion nowhere-density (`int(cl(E)) = ∅`) for `segsR`:
    for every `n`, the non-empty finite extension `ext = 0^(2 * n + 2) ++ [1]` excludes the entire
    open cylinder `{ t | t[n..n+2n+3) = ext }` with zero dependence on the infinite `0^∞` tail. -/
private theorem segsR_truly_nowhere_dense : WordRunStack.IsTrulyNowhereDenseHalf ValidSeg segsR := by
  intro _ _ n
  let M : ℕ := 2 * n + 2
  let ext : List (Fin 2) := List.replicate M (0 : Fin 2) ++ [1]
  refine ⟨ext, by simp [ext], ?_⟩
  intro s' hs' ⟨_, hmatch⟩
  have h1_lt : M < ext.length := by simp [ext]
  have h1_nth : (evalSegmentedHalf (segsR s')).nth (n + M) = 1 := by
    have hm := hmatch M h1_lt
    have hge : (List.replicate M (0 : Fin 2)).length ≤ M := by simp
    simpa [ext, List.getElem_append_right hge] using hm
  rw [evalSegsR_eq] at h1_nth
  have hlen_lt : n + M < (s'.2 ++ [1]).length := by
    rcases Nat.lt_or_ge (n + M) (s'.2 ++ [1]).length with hlt | hge
    · exact hlt
    · have h0 : ((s'.2 ++ [1]) +> (default : ListBlank (Fin 2))).nth (n + M) = 0 := by
        rw [listBlank_nth_append_ge (s'.2 ++ [1]) default (n + M) hge]
        rfl
      rw [h0] at h1_nth
      exact absurd h1_nth (by decide)
  have hdrop_len : M ≤ ((s'.2 ++ [1]).drop n).length := by
    rw [List.length_drop]; omega
  rcases prefixOk_drop_le n (modeSlack s'.1) false (s'.2 ++ [1]) hs' with ⟨p', hp'⟩
  have hM_le : M ≤ modeSlack s'.1 + 2 * n := by
    apply prefixOk_zero_run M (modeSlack s'.1 + 2 * n) p' ((s'.2 ++ [1]).drop n) hdrop_len _ hp'
    intro j hj
    have hj_ext : j < ext.length := by simp [ext]; omega
    have hnj : n + j < (s'.2 ++ [1]).length := by omega
    rw [List.getElem_drop, ← listBlank_nth_append_lt (s'.2 ++ [1]) default (n + j) hnj,
      ← evalSegsR_eq s']
    have hm := hmatch j hj_ext
    rw [hm]
    have hjM : j < (List.replicate M (0 : Fin 2)).length := by simp; omega
    simp [ext, List.getElem_append_left hjM]
  have hslack : modeSlack s'.1 ≤ 1 := by
    cases s'.1 <;> simp [modeSlack]
  dsimp only [M] at hM_le
  omega

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  segsR_truly_nowhere_dense.toIsNowhereDenseFamily

private theorem seg_modes_valid :
    ∃ modes : List SegMode, 1 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : SegMode, m ∈ modes := by
  refine ⟨[.mAR, .mDL, .mEL], by decide, by decide, ?_⟩
  intro m
  cases m <;> simp

private theorem seg_lengths_valid :
    ∀ s : SegState, ValidSeg s → (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  intro s _
  simp [segsL, segsR]

private theorem seg_views_valid :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mAR =>
      refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨ms, body⟩
      simp only [modeOf] at hm
      subst hm
      exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mDL =>
      refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨ms, body⟩
      simp only [modeOf] at hm
      subst hm
      exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mEL =>
      refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨ms, body⟩
      simp only [modeOf] at hm
      subst hm
      exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    seg_modes_valid
    seg_lengths_valid
    seg_views_valid
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_s0
    segmented_system_closed

end BusyBeaver.M_1RB1RC_1LC0RC_0RA0LD_0LEHHH_0LF1LD_1LC1LE
