/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`

Formal `HasStackReduction` proof for `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`,
a full-sweep 2-mode (`mB`, `mC`) symmetric `(3, 3)`-separator zero-digit pair-stack
(`dSym = 0, sSym = 1`). Local excursion and half-tape exit tables are encoded as balanced
`Nat.ble` lookup trees and discharged purely in the Lean kernel via `decide +kernel`,
using the `No1111` factor invariant and `c11` defect potential. Anchors the 3-machine
mirrored E1 equivalence triple with `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` and
`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
-- Full-sweep 2-mode (`{.mB, .mC}`) 2nd-order pair-stack reduction for the mirrored E1
-- triple anchored at `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`.
-- Pure constructive kernel proof over balanced `Nat.ble` lookup trees verified via `decide
-- +kernel`.

local notation "zB" => ListBlank (Fin 2)
set_option maxRecDepth 20000

open BusyBeaver.PairStack

private theorem fin2_cases_eq (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem fin6_cases_eq (q : Fin 6) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
  rcases q with ⟨_ | _ | _ | _ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

local macro "f2" x:ident : tactic =>
  `(tactic| (rcases fin2_cases_eq $x with h_eq | h_eq <;> subst h_eq))

local macro "f6" x:ident : tactic =>
  `(tactic| (rcases fin6_cases_eq $x with h_eq | h_eq | h_eq | h_eq | h_eq | h_eq <;> subst h_eq))

private theorem nth_cons_succ (a : Fin 2) (t : zB) (i : ℕ) : (a >> t).nth (i + 1) = t.nth i := by
  rw [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons]

private theorem nth0_eq (t : zB) : t.nth 0 = t.head := Turing.ListBlank.nth_zero t

private theorem nth1_eq (t : zB) : t.nth 1 = t.tail.head := by
  rw [Turing.ListBlank.nth_succ, Turing.ListBlank.nth_zero]

private theorem nth2_eq (t : zB) : t.nth 2 = t.tail.tail.head := by
  change t.nth (1 + 1) = _
  rw [Turing.ListBlank.nth_succ, nth1_eq]

private theorem nth3_eq (t : zB) : t.nth 3 = t.tail.tail.tail.head := by
  change t.nth (2 + 1) = _
  rw [Turing.ListBlank.nth_succ, nth2_eq]

private theorem nth4_eq (t : zB) : t.nth 4 = t.tail.tail.tail.tail.head := by
  change t.nth (3 + 1) = _
  rw [Turing.ListBlank.nth_succ, nth3_eq]

private theorem nth5_eq (t : zB) : t.nth 5 = t.tail.tail.tail.tail.tail.head := by
  change t.nth (4 + 1) = _
  rw [Turing.ListBlank.nth_succ, nth4_eq]

private theorem nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

-- ============================================================================
-- Section 1: Stack Mode & Encoding Definitions (`(0, 1)` polarity, `maxSep = 3`)
-- ============================================================================

private inductive StackMode where
  | mB
  | mC

private def cModeState : StackMode → Fin 6
  | .mB => 1
  | .mC => 2

private def modeState : StackMode → Fin 6
  | .mB => 0
  | .mC => 1

private def encLeft : List (ℕ × ℕ) → zB := PairStack.encLeftParam 0 1 1 1 1 3
private def encRight : List (ℕ × ℕ) → zB := PairStack.encRightParam 0 1 1 1 1 3

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (modeState m), ⟨0, applyView (.id []) (encLeft L), applyView (.tail []) (encRight R)⟩⟩

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 0 :=
  PairStack.encLeftParam_head 0 1 1 1 1 3 (by omega) a b L

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 0 :=
  PairStack.encRightParam_head 0 1 1 1 1 3 (by omega) d b R

private theorem encLeft_eq_encRight (S : List (ℕ × ℕ)) : encLeft S = encRight S := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rcases p with ⟨a, b⟩
    simp only [encLeft, encRight, PairStack.encLeftParam_cons, PairStack.encRightParam_cons]
    have hih : PairStack.encLeftParam 0 1 1 1 1 3 S = PairStack.encRightParam 0 1 1 1 1 3 S := ih
    rw [hih]

/-- `No1111 t`: `t` contains no factor `1111` (`1^4`). -/
private def No1111 (t : zB) : Prop :=
  ∀ i : ℕ, ¬ (t.nth i = 1 ∧ t.nth (i + 1) = 1 ∧ t.nth (i + 2) = 1 ∧ t.nth (i + 3) = 1)

private theorem default_nth (i : ℕ) : (default : zB).nth i = 0 := by
  induction i with
  | zero => rfl
  | succ _ ih => exact ih

private theorem no1111_default : No1111 (default : zB) := by
  intro i ⟨h0, _, _, _⟩
  rw [default_nth] at h0
  exact absurd h0 (by decide)

private theorem no1111_cons_zero {t : zB} (ht : No1111 t) : No1111 ((0 : Fin 2) >> t) := by
  intro i ⟨h0, h1, h2, h3⟩
  cases i with
  | zero => simp [Turing.ListBlank.nth_zero, Turing.ListBlank.head_cons] at h0
  | succ i =>
    simp only [nth_cons_succ] at h0 h1 h2 h3
    exact ht i ⟨h0, h1, h2, h3⟩

private theorem no_four_ones_cons_0 (k : ℕ) (t : zB) (ht : No1111 t) :
    No1111 ((([0] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact no1111_cons_zero ih

private theorem encLeft_no1111_and_head0 (L : List (ℕ × ℕ)) :
    No1111 (encLeft L) ∧ (encLeft L).head = 0 := by
  induction L with
  | nil => exact ⟨no1111_default, rfl⟩
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    rcases ih with ⟨hno, hh⟩
    have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have h0at : (encLeft L).nth 0 = 0 := by rw [Turing.ListBlank.nth_zero]; exact hh
    have h1 : No1111 ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft L) := by
      rcases hmod with hb | hb | hb <;> rw [hb]
      · intro i ⟨c0, c1, c2, c3⟩
        cases i with
        | zero =>
          change ((1 : Fin 2) >> encLeft L).nth 1 = 1 at c1
          rw [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons, h0at] at c1
          exact absurd c1 (by decide)
        | succ i =>
          simp only [show (([1] : List (Fin 2)) ^ (1 + 0)) +>
            encLeft L = (1 : Fin 2) >> encLeft L from rfl,
            nth_cons_succ] at c0 c1 c2 c3
          exact hno i ⟨c0, c1, c2, c3⟩
      · intro i ⟨c0, c1, c2, c3⟩
        cases i with
        | zero =>
          change ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)).nth 2 = 1 at c2
          rw [nth2_eq, Turing.ListBlank.tail_cons, Turing.ListBlank.tail_cons, hh] at c2
          exact absurd c2 (by decide)
        | succ i =>
          cases i with
          | zero =>
            change ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)).nth 2 = 1 at c1
            rw [nth2_eq, Turing.ListBlank.tail_cons, Turing.ListBlank.tail_cons, hh] at c1
            exact absurd c1 (by decide)
          | succ i =>
            simp only [show (([1] : List (Fin 2)) ^ (1 + 1)) +>
              encLeft L = (1 : Fin 2) >> ((1 : Fin 2) >> encLeft L) from rfl,
              nth_cons_succ] at c0 c1 c2 c3
            exact hno i ⟨c0, c1, c2, c3⟩
      · intro i ⟨c0, c1, c2, c3⟩
        cases i with
        | zero =>
          change ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L))).nth 3 = 1 at c3
          rw [nth3_eq, Turing.ListBlank.tail_cons, Turing.ListBlank.tail_cons,
            Turing.ListBlank.tail_cons, hh] at c3
          exact absurd c3 (by decide)
        | succ i =>
          cases i with
          | zero =>
            change ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L))).nth 3 = 1 at c2
            rw [nth3_eq, Turing.ListBlank.tail_cons, Turing.ListBlank.tail_cons,
              Turing.ListBlank.tail_cons, hh] at c2
            exact absurd c2 (by decide)
          | succ i =>
            cases i with
            | zero =>
              change ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L))).nth 3 = 1 at c1
              rw [nth3_eq, Turing.ListBlank.tail_cons, Turing.ListBlank.tail_cons,
                Turing.ListBlank.tail_cons, hh] at c1
              exact absurd c1 (by decide)
            | succ i =>
              simp only [show (([1] : List (Fin 2)) ^ (1 + 2)) +> encLeft L =
                  (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)) from rfl,
                nth_cons_succ] at c0 c1 c2 c3
              exact hno i ⟨c0, c1, c2, c3⟩
    exact ⟨no_four_ones_cons_0 (1 * a + 1) _ h1, audit_encLeft_head a b L⟩

private theorem audit_encLeft_not_surjective :
    ∃ t : zB, t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> default)))),
      rfl, ?_⟩
  intro L heq
  have hno := (encLeft_no1111_and_head0 L).1 1
  rw [heq] at hno
  exact hno ⟨rfl, rfl, rfl, rfl⟩

private theorem encLeft_nil : encLeft [] = default := rfl
private theorem encRight_nil : encRight [] = default := rfl

private theorem audit_encRight_not_surjective :
    ∃ t : zB, t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  obtain ⟨t, ht, hall⟩ := audit_encLeft_not_surjective
  exact ⟨t, ht, fun R h => hall R ((encLeft_eq_encRight R).trans h)⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mB, .mC], by decide, fun m => by cases m <;> simp⟩

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  refine ⟨modeState m, .id [], .tail [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 2: Canonical Machine (`M563`), `ListBlank` Algebra, `c11`, `defects`
-- ============================================================================

/-- Canonical E1 cluster anchor machine `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`. -/
private def cm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => none

private def evalCanonCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (cModeState m), ⟨0, applyView (.tail []) (encLeft L), applyView (.id []) (encRight R)⟩⟩

private def mkLB (xs : List (Fin 2)) : zB := xs +> (default : zB)

private theorem mkLB_nil : mkLB [] = default := rfl
private theorem mkLB_cons (a : Fin 2) (xs : List (Fin 2)) : mkLB (a :: xs) = a >> mkLB xs := rfl

private theorem mkLB_append (xs ys : List (Fin 2)) : mkLB (xs ++ ys) = xs +> mkLB ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.cons_append, mkLB_cons, ih]; rfl

private theorem mkLB_eq_listBlank_mk (xs : List (Fin 2)) : mkLB xs = Turing.ListBlank.mk xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [mkLB_cons, ih]; rfl

private theorem exists_mkLB (t : zB) : ∃ xs : List (Fin 2), t = mkLB xs := by
  induction t using Quotient.inductionOn with
  | _ xs => exact ⟨xs, (mkLB_eq_listBlank_mk xs).symm⟩

private def trim0 : List (Fin 2) → List (Fin 2)
  | [] => []
  | a :: xs =>
    let r := trim0 xs
    if r.isEmpty && (a.val == 0) then [] else a :: r

private def isCanon : List (Fin 2) → Bool
  | [] => true
  | [a] => a.val == 1
  | _ :: b :: xs => isCanon (b :: xs)

private theorem isCanon_tail {a : Fin 2} {xs : List (Fin 2)} (h : isCanon (a :: xs) = true) :
    isCanon xs = true := by
  cases xs with
  | nil => rfl
  | cons b ys => exact h

private theorem isCanon_trim0 (xs : List (Fin 2)) : isCanon (trim0 xs) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp only [trim0]
    cases hr : trim0 xs with
    | nil => f2 a <;> rfl
    | cons b ys =>
      rw [hr] at ih
      exact ih

private theorem mkLB_trim0 (xs : List (Fin 2)) : mkLB (trim0 xs) = mkLB xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp only [trim0]
    cases hr : trim0 xs with
    | nil =>
      rw [hr] at ih
      f2 a
      · change default = (0 : Fin 2) >> mkLB xs
        rw [← ih, mkLB_nil]
        exact zero_cons_default.symm
      · change (1 : Fin 2) >> default = (1 : Fin 2) >> mkLB xs
        rw [← ih, mkLB_nil]
    | cons b ys =>
      rw [hr] at ih
      change a >> mkLB (b :: ys) = a >> mkLB xs
      rw [ih]

private theorem exists_canon_mkLB (t : zB) : ∃ xs : List (Fin 2), isCanon xs = true ∧
  t = mkLB xs := by
  obtain ⟨xs, rfl⟩ := exists_mkLB t
  exact ⟨trim0 xs, isCanon_trim0 xs, (mkLB_trim0 xs).symm⟩

private theorem isCanon_append {xs ys : List (Fin 2)} (hy : isCanon ys = true) (hne : ys ≠ []) :
    isCanon (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    cases hxy : xs ++ ys with
    | nil =>
      cases xs with
      | nil => exact absurd hxy hne
      | cons _ _ => exact absurd hxy (List.cons_ne_nil _ _)
    | cons b zs =>
      rw [List.cons_append, hxy]
      change isCanon (b :: zs) = true
      rw [← hxy]
      exact ih

private theorem isCanon_not_default {xs : List (Fin 2)} (hc : isCanon xs = true) (hne : xs ≠ []) :
    mkLB xs ≠ default := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    cases xs with
    | nil =>
      f2 a
      · exact absurd hc (by decide)
      · intro heq
        have hhd := congrArg Turing.ListBlank.head heq
        exact absurd hhd (by decide)
    | cons b ys =>
      intro heq
      have htl := congrArg Turing.ListBlank.tail heq
      rw [mkLB_cons, Turing.ListBlank.tail_cons, default_tail] at htl
      exact ih hc (List.cons_ne_nil b ys) htl

private theorem mkLB_inj_canon {xs ys : List (Fin 2)} (hx : isCanon xs = true) (hy : isCanon ys =
  true)
    (heq : mkLB xs = mkLB ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => exact absurd heq.symm (isCanon_not_default hy (List.cons_ne_nil b ys))
  | cons a xs ih =>
    cases ys with
    | nil => exact absurd heq (isCanon_not_default hx (List.cons_ne_nil a xs))
    | cons b ys =>
      have hhd : a = b := by
        have h := congrArg Turing.ListBlank.head heq
        rwa [mkLB_cons, mkLB_cons, Turing.ListBlank.head_cons, Turing.ListBlank.head_cons] at h
      have htl : mkLB xs = mkLB ys := by
        have h := congrArg Turing.ListBlank.tail heq
        rwa [mkLB_cons, mkLB_cons, Turing.ListBlank.tail_cons, Turing.ListBlank.tail_cons] at h
      subst hhd
      exact congrArg (a :: ·) (ih (isCanon_tail hx) (isCanon_tail hy) htl)

private theorem mkLB_eq_cons_tail (xs : List (Fin 2)) :
    (mkLB xs).head = xs.headD 0 ∧ (mkLB xs).tail = mkLB xs.tail := by
  cases xs with
  | nil => exact ⟨default_head, default_tail⟩
  | cons a xs =>
    exact ⟨Turing.ListBlank.head_cons a (mkLB xs), Turing.ListBlank.tail_cons a (mkLB xs)⟩

private def ccons (a : Fin 2) (xs : List (Fin 2)) : List (Fin 2) :=
  match xs with
  | [] => if a.val == 0 then [] else [a]
  | _ :: _ => a :: xs

private theorem isCanon_ccons (a : Fin 2) {xs : List (Fin 2)} (h : isCanon xs = true) :
    isCanon (ccons a xs) = true := by
  cases xs with
  | nil => f2 a <;> rfl
  | cons b ys => exact h

private theorem mkLB_ccons (a : Fin 2) (xs : List (Fin 2)) : mkLB (ccons a xs) = a >> mkLB xs := by
  cases xs with
  | nil =>
    f2 a
    · exact zero_cons_default.symm
    · rfl
  | cons b ys => rfl

-- 6-bit prefix for ExitL (`k = 6`, `rm : Fin 64`)
private def pfx6 (t : zB) : Fin 64 :=
  ⟨(t.nth 0).val + 2 * (t.nth 1).val + 4 * (t.nth 2).val + 8 * (t.nth 3).val +
    16 * (t.nth 4).val + 32 * (t.nth 5).val, by
    have := (t.nth 0).isLt; have := (t.nth 1).isLt; have := (t.nth 2).isLt
    have := (t.nth 3).isLt; have := (t.nth 4).isLt; have := (t.nth 5).isLt; omega⟩

private def join6 (b0 : Fin 2) (rm : Fin 64) : Fin 64 :=
  ⟨b0.val + 2 * (rm.val % 32), by have := b0.isLt; omega⟩

private theorem pfx6_eq_join6 (t : zB) : pfx6 t = join6 t.head (pfx6 t.tail) := by
  ext
  simp only [pfx6, join6, Turing.ListBlank.nth_zero, Turing.ListBlank.nth_succ]
  have := t.head.isLt; have := (t.tail.nth 0).isLt; have := (t.tail.nth 1).isLt
  have := (t.tail.nth 2).isLt; have := (t.tail.nth 3).isLt; have := (t.tail.nth 4).isLt
  have := (t.tail.nth 5).isLt; omega

private theorem pfx6_cons (b : Fin 2) (t : zB) : pfx6 (b >> t) = join6 b (pfx6 t) := by
  rw [pfx6_eq_join6, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

private theorem pfx6_tail_split (t : zB) :
    ∃ b6 : Fin 2, pfx6 t.tail =
      ⟨(pfx6 t).val / 2 + 32 * b6.val, by have := (pfx6 t).isLt; have := b6.isLt; omega⟩ := by
  refine ⟨t.tail.nth 5, ?_⟩
  ext
  simp only [pfx6, Turing.ListBlank.nth_zero, Turing.ListBlank.nth_succ]
  have := t.head.isLt; have := (t.tail.nth 0).isLt; have := (t.tail.nth 1).isLt
  have := (t.tail.nth 2).isLt; have := (t.tail.nth 3).isLt; have := (t.tail.nth 4).isLt
  have := (t.tail.nth 5).isLt; omega

private theorem pfx6_head_eq (t : zB) : t.head = ⟨(pfx6 t).val % 2, Nat.mod_lt _ (by omega)⟩ := by
  ext
  simp only [pfx6, Turing.ListBlank.nth_zero]
  have := t.head.isLt; have := (t.nth 1).isLt; have := (t.nth 2).isLt
  have := (t.nth 3).isLt; have := (t.nth 4).isLt; have := (t.nth 5).isLt; omega

private def bitAt (m : ℕ) (k : ℕ) : Fin 2 := ⟨(m / (2 ^ k)) % 2, Nat.mod_lt _ (by omega)⟩

private def bits6 (b0 : Fin 2) (rm : Fin 64) : List (Fin 2) :=
  [b0, bitAt rm.val 0, bitAt rm.val 1, bitAt rm.val 2, bitAt rm.val 3, bitAt rm.val 4]

private def bits5 (rm : Fin 64) : List (Fin 2) :=
  [bitAt rm.val 0, bitAt rm.val 1, bitAt rm.val 2, bitAt rm.val 3, bitAt rm.val 4]

private theorem pfx6_bitAt (t : zB) :
    bitAt (pfx6 t).val 0 = t.nth 0 ∧ bitAt (pfx6 t).val 1 = t.nth 1 ∧
    bitAt (pfx6 t).val 2 = t.nth 2 ∧ bitAt (pfx6 t).val 3 = t.nth 3 ∧
    bitAt (pfx6 t).val 4 = t.nth 4 ∧ bitAt (pfx6 t).val 5 = t.nth 5 := by
  have h0 := (t.nth 0).isLt; have h1 := (t.nth 1).isLt; have h2 := (t.nth 2).isLt
  have h3 := (t.nth 3).isLt; have h4 := (t.nth 4).isLt; have h5 := (t.nth 5).isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    (simp only [bitAt, pfx6]; omega)

private theorem split5_eq (t : zB) :
    t = [t.nth 0, t.nth 1, t.nth 2, t.nth 3, t.nth 4] +> t.tail.tail.tail.tail.tail := by
  rw [nth0_eq, nth1_eq, nth2_eq, nth3_eq, nth4_eq]
  simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.cons_head_tail]

private theorem split5_tail_head (t : zB) :
    t.tail.tail.tail.tail.tail.head = bitAt (pfx6 t).val 5 := by
  rw [(pfx6_bitAt t).2.2.2.2.2, nth5_eq]

private theorem pack5_pfx6 (a0 a1 a2 a3 a4 : Fin 2) (t : zB) :
    pfx6 ([a0, a1, a2, a3, a4] +> t) =
      ⟨a0.val + 2 * a1.val + 4 * a2.val + 8 * a3.val + 16 * a4.val + 32 * t.head.val, by
        have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
        have := a4.isLt; have := t.head.isLt; omega⟩ := by
  ext
  dsimp only [pfx6]
  rw [nth0_eq, nth1_eq, nth2_eq, nth3_eq, nth4_eq, nth5_eq]
  simp only [listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

-- `c11` potential for ExitL
private def c11L : List (Fin 2) → ℕ
  | [] => 0
  | b0 :: rest =>
    (if b0.val == 1 && (rest.headD 0).val == 1 then 1 else 0) + c11L rest

private theorem c11L_append_zero (xs : List (Fin 2)) : c11L (xs ++ [0]) = c11L xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => f2 a <;> rfl
    | cons b t =>
      change (if a.val == 1 && b.val == 1 then 1 else 0) + c11L ((b :: t) ++ [0]) =
        (if a.val == 1 && b.val == 1 then 1 else 0) + c11L (b :: t)
      rw [ih]

private theorem replicate_succ_append (k : ℕ) (a : Fin 2) :
    List.replicate (k + 1) a = List.replicate k a ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change a :: List.replicate (k + 1) a = (a :: List.replicate k a) ++ [a]
    rw [ih]; rfl

private theorem c11L_blankExtends {xs ys : List (Fin 2)} (h : Turing.BlankExtends xs ys) :
    c11L xs = c11L ys := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (default : Fin 2) = 0 from rfl, replicate_succ_append, ← List.append_assoc,
      c11L_append_zero]
    simpa [show (default : Fin 2) = 0 from rfl] using ih

private def c11 (t : zB) : ℕ :=
  Turing.ListBlank.liftOn t c11L (fun _ _ h => c11L_blankExtends h)

private theorem c11_mkLB (xs : List (Fin 2)) : c11 (mkLB xs) = c11L xs := by
  rw [mkLB_eq_listBlank_mk]; rfl

private def fn2 (b0 : Fin 2) (rm : Fin 64) : ℤ :=
  if b0.val == 1 && rm.val % 2 == 1 then 1 else 0

private theorem c11_cons (b0 : Fin 2) (t : zB) :
    (c11 (b0 >> t) : ℤ) = fn2 b0 (pfx6 t) + (c11 t : ℤ) := by
  obtain ⟨xs, rfl⟩ := exists_mkLB t
  have h1 : (mkLB xs).head = xs.headD 0 := (mkLB_eq_cons_tail xs).1
  have hmod : (pfx6 (mkLB xs)).val % 2 = (xs.headD 0).val := by
    have hp := pfx6_head_eq (mkLB xs)
    rw [h1] at hp
    exact (congrArg Fin.val hp).symm
  rw [← mkLB_cons, c11_mkLB, c11_mkLB]
  dsimp only [c11L, fn2]
  rw [hmod]
  f2 b0 <;> (rcases fin2_cases_eq (xs.headD 0) with h | h <;> rw [h] <;> simp)

private theorem c11_append_eq (xs : List (Fin 2)) (t : zB) :
    c11 (xs +> t) = c11L (xs ++ [t.head]) + c11 t := by
  induction xs with
  | nil =>
    simp only [listblank_append_nil, List.nil_append]
    rcases fin2_cases_eq t.head with h | h <;> simp [h, c11L]
  | cons a xs ih =>
    rw [listblank_append_cons, List.cons_append]
    have hc : (c11 (a >> (xs +> t)) : ℤ) = fn2 a (pfx6 (xs +> t)) + (c11 (xs +> t) : ℤ) :=
      c11_cons a (xs +> t)
    have hhd : (xs +> t).head = (xs ++ [t.head]).headD 0 := by
      cases xs with
      | nil => rfl
      | cons b ys => simp [Turing.ListBlank.head_cons]
    have hmod : (pfx6 (xs +> t)).val % 2 = ((xs ++ [t.head]).headD 0).val := by
      have hp := pfx6_head_eq (xs +> t)
      rw [hhd] at hp
      exact (congrArg Fin.val hp).symm
    have hstep : c11 (a >> (xs +> t)) =
        (if a.val == 1 && ((xs ++ [t.head]).headD 0).val == 1 then 1 else 0) + c11 (xs +> t) := by
      dsimp only [fn2] at hc
      rw [hmod] at hc
      f2 a <;> (
        rcases fin2_cases_eq ((xs ++ [t.head]).headD 0) with h | h <;> rw [h] at hc ⊢ <;> simp
          at hc ⊢ <;> omega)
    rw [hstep, ih]
    dsimp only [c11L]
    omega

-- Balanced binary tree selector helpers (`noncomputable` to avoid codegen)
private noncomputable def selN (b : Bool) (t f : ℕ) : ℕ :=
  match b with | true => t | false => f

private noncomputable def selL7 (b : Bool) (t f : List (Fin 6 × Fin 64 × ℤ)) : List (Fin 6 × Fin 64
  × ℤ) :=
  match b with | true => t | false => f

private noncomputable def selLR (b : Bool) (t f : List (Fin 6 × Fin 96 × ℤ)) : List (Fin 6 × Fin 96
  × ℤ) :=
  match b with | true => t | false => f

-- Pure-Bool lookup on `List (Fin 6 × Fin N × ℤ)` (no `DecidableEq` overhead)
private noncomputable def lookupMax64 (xs : List (Fin 6 × Fin 64 × ℤ)) (q' : Fin 6) (m' : Fin 64) :
  Option ℤ :=
  match xs with
  | [] => none
  | (q, m, v) :: rest =>
    if Nat.beq q.val q'.val && Nat.beq m.val m'.val then some v else lookupMax64 rest q' m'

private theorem lookupMax64_mem {xs : List (Fin 6 × Fin 64 × ℤ)} {q' : Fin 6} {m' : Fin 64} {v : ℤ}
    (h : lookupMax64 xs q' m' = some v) : (q', m', v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨q, m, w⟩
    dsimp only [lookupMax64] at h
    cases hb : (Nat.beq q.val q'.val && Nat.beq m.val m'.val) with
    | true =>
      rw [hb] at h
      simp only [Option.some.injEq, ↓reduceIte] at h
      subst h
      have ⟨hq, hm⟩ := Bool.and_eq_true_iff.mp hb
      have hq' : q = q' := Fin.ext (Nat.eq_of_beq_eq_true hq)
      have hm' : m = m' := Fin.ext (Nat.eq_of_beq_eq_true hm)
      subst hq'; subst hm'
      exact List.mem_cons_self
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private noncomputable def lookupMax96 (xs : List (Fin 6 × Fin 96 × ℤ)) (q' : Fin 6) (m' : Fin 96) :
  Option ℤ :=
  match xs with
  | [] => none
  | (q, m, v) :: rest =>
    if Nat.beq q.val q'.val && Nat.beq m.val m'.val then some v else lookupMax96 rest q' m'

private theorem lookupMax96_mem {xs : List (Fin 6 × Fin 96 × ℤ)} {q' : Fin 6} {m' : Fin 96} {v : ℤ}
    (h : lookupMax96 xs q' m' = some v) : (q', m', v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨q, m, w⟩
    dsimp only [lookupMax96] at h
    cases hb : (Nat.beq q.val q'.val && Nat.beq m.val m'.val) with
    | true =>
      rw [hb] at h
      simp only [Option.some.injEq, ↓reduceIte] at h
      subst h
      have ⟨hq, hm⟩ := Bool.and_eq_true_iff.mp hb
      have hq' : q = q' := Fin.ext (Nat.eq_of_beq_eq_true hq)
      have hm' : m = m' := Fin.ext (Nat.eq_of_beq_eq_true hm)
      subst hq'; subst hm'
      exact List.mem_cons_self
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

-- ============================================================================
-- Section 3: Exact `ExitL` and `c11` Conservation (`evalR_terminates`, `k = 6`)
-- ============================================================================

private inductive ExitL : ℕ → Fin 6 → zB → Fin 6 → zB → Prop where
  | base {q q' : Fin 6} {w : Fin 2} {r : zB} :
      cm q r.head = some (some q', Stmt.write w Dir.left) →
      ExitL 1 q r q' (w >> r.tail)
  | bounce {n₁ n₂ : ℕ} {q q₁ q₂ q' : Fin 6} {w : Fin 2} {r r₁ r' : zB} :
      cm q r.head = some (some q₁, Stmt.write w Dir.right) →
      ExitL n₁ q₁ r.tail q₂ r₁ →
      ExitL n₂ q₂ (w >> r₁) q' r' →
      ExitL (1 + n₁ + n₂) q r q' r'

private theorem ExitL.pos {n q r q' r'} (h : ExitL n q r q' r') : n > 0 := by
  cases h <;> omega

private theorem ExitL.run {n q r q' r'} (h : ExitL n q r q' r') (L : zB) :
    multiStep cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ n = some ⟨some q', ⟨L.head, L.tail, r'⟩⟩ := by
  induction h generalizing L with
  | base htr =>
    rw [multiStep_one, step]
    simp only [htr, Option.map_some, Turing.Tape.move, Tape.write]
  | @bounce n₁ n₂ q q₁ q₂ q' w r r₁ r' htr _ _ ih₁ ih₂ =>
    have h1 : step cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ = some
      ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩ := by
      simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
    have h2 := ih₁ (w >> L)
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h2
    have h3 := ih₂ L
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h3
    rw [show 1 + n₁ + n₂ = (n₁ + n₂) + 1 by omega, multiStep_succ, h1, Option.bind_some]
    exact multiStep_trans h2 h3

private def HaltsGe0 (q : Fin 6) (r : zB) : Prop :=
  ∀ L : zB, ∃ n c', multiStep cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ n = some c' ∧ (step cm c').isNone

private theorem HaltsGe0.of_none {q : Fin 6} {r : zB} (h : cm q r.head = none) : HaltsGe0 q r :=
  fun L => ⟨0, ⟨some q, ⟨r.head, L, r.tail⟩⟩, rfl, by simp [step, h]⟩

private theorem HaltsGe0.of_stepR {q q₁ : Fin 6} {w : Fin 2} {r : zB}
    (htr : cm q r.head = some (some q₁, Stmt.write w Dir.right))
    (hh : HaltsGe0 q₁ r.tail) : HaltsGe0 q r := by
  intro L
  obtain ⟨n, c', hms, hn⟩ := hh (w >> L)
  refine ⟨n + 1, c', ?_, hn⟩
  rw [multiStep_succ]
  have h1 : step cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ = some
    ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩ := by
    simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
  rw [h1, Option.bind_some]
  exact hms

private theorem HaltsGe0.of_bounce {n₁ : ℕ} {q q₁ q₂ : Fin 6} {w : Fin 2} {r r₁ : zB}
    (htr : cm q r.head = some (some q₁, Stmt.write w Dir.right))
    (hex : ExitL n₁ q₁ r.tail q₂ r₁)
    (hh : HaltsGe0 q₂ (w >> r₁)) : HaltsGe0 q r := by
  intro L
  have h1 : step cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ = some
    ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩ := by
    simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
  have h2 := hex.run (w >> L)
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h2
  obtain ⟨n₂, c', h3, hn⟩ := hh L
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h3
  refine ⟨1 + n₁ + n₂, c', ?_, hn⟩
  rw [show 1 + n₁ + n₂ = (n₁ + n₂) + 1 by omega, multiStep_succ, h1, Option.bind_some]
  exact multiStep_trans h2 h3

private def idx7 (q : Fin 6) (b0 : Fin 2) (rm : Fin 64) : ℕ := q.val * 128 + b0.val * 64 + rm.val
private def idx6 (q : Fin 6) (m6 : Fin 64) : ℕ := q.val * 64 + m6.val

private noncomputable def spec7List (i : ℕ) : List (Fin 6 × Fin 64 × ℤ) :=
  (selL7 (Nat.ble i 383) (selL7 (Nat.ble i 191) (selL7 (Nat.ble i 95) (selL7 (Nat.ble i 47) (selL7
    (Nat.ble i 23) (selL7 (Nat.ble i 11) (selL7 (Nat.ble i 5) (selL7 (Nat.ble i 2) (selL7 (Nat.ble
      i 1) (selL7 (Nat.ble i 0) [(0, 7, 2)] [(2, 20, 0)]) [(4,
        10, 0)]) (selL7 (Nat.ble i 4) (selL7 (Nat.ble i 3) [(4, 2, -1)] [(0, 15, 3)]) [(5, 19,
          2)])) (selL7 (Nat.ble i 8) (selL7 (Nat.ble i 7) (selL7 (Nat.ble i 6) [(0, 21, -1)] [(4,
            10, -2)]) [(0,
              23, 2)]) (selL7 (Nat.ble i 10) (selL7 (Nat.ble i 9) [(4, 42, 0)] [(4, 26, 1)]) [(4,
                18, -1)]))) (selL7 (Nat.ble i 17) (selL7 (Nat.ble i 14) (selL7 (Nat.ble i 13)
                  (selL7 (Nat.ble i 12) [(0, 31, 3)] [(4, 10, -1)]) [(4, 10, 0), (4, 12, 0),
                    (4, 42, 0), (4, 44, -2), (4, 50, 0),
                      (4, 58,
                        0)]) (selL7 (Nat.ble i 16) (selL7 (Nat.ble i 15) [(4, 26, -2)] [(0,
                          39, 2)]) [(2, 52,
                            1)])) (selL7 (Nat.ble i 20) (selL7 (Nat.ble i 19) (selL7 (Nat.ble i 18)
                              [(4, 42, 0)] [(4, 34, -1)]) [(0,
                                47, 3)]) (selL7 (Nat.ble i 22) (selL7 (Nat.ble i 21) [(4, 10, 2),
    (4, 12, 2), (4, 42, 2), (4, 44, 0), (4, 50, 2), (4, 58, 2)] [(0, 53, 0)]) [(4, 42, -2)]))))
    (selL7 (Nat.ble i 35) (selL7 (Nat.ble i 29) (selL7 (Nat.ble i 26) (selL7 (Nat.ble i 25) (selL7
    (Nat.ble i 24) [(0, 55, 2)] [(2, 20, 1), (2, 24, 1), (2, 36, 1), (2, 52, 1)]) [(4, 58, 1)])
    (selL7 (Nat.ble i 28) (selL7 (Nat.ble i 27) [(4, 50, -1)] [(0, 63, 3)]) [(4, 42, -2)])) (selL7
    (Nat.ble i 32) (selL7 (Nat.ble i 31) (selL7 (Nat.ble i 30) [(0, 21, -1), (0, 25, -1), (0, 37,
    -1), (0, 53, -1)] [(4, 58, -2)]) [(0, 7, 2)]) (selL7 (Nat.ble i 34) (selL7 (Nat.ble i 33) [(2,
    20, 0)] [(4, 10, 0)]) [(4, 2, -1)]))) (selL7 (Nat.ble i 41) (selL7 (Nat.ble i 38) (selL7
    (Nat.ble i 37) (selL7 (Nat.ble i 36) [(0, 15, 3)] [(4, 10, 0), (4, 12, 0), (4, 14, 2), (4, 42,
    1), (4, 46, 2), (4, 50, 0), (4, 58, -1), (5, 19, 2), (5, 27, 0), (5, 35, 2), (5, 51, 2)]) [(0,
    21, -1)]) (selL7 (Nat.ble i 40) (selL7 (Nat.ble i 39) [(4, 10, -2)] [(0, 23, 2)]) [(4, 42, 1)]))
    (selL7 (Nat.ble i 44) (selL7 (Nat.ble i 43) (selL7 (Nat.ble i 42) [(4, 26, 1)] [(4, 18, -1)])
    [(0, 31, 3)]) (selL7 (Nat.ble i 46) (selL7 (Nat.ble i 45) [(4, 10, -1)] [(4, 42, -2)]) [(4, 26,
    -2)]))))) (selL7 (Nat.ble i 71) (selL7 (Nat.ble i 59) (selL7 (Nat.ble i 53) (selL7 (Nat.ble i
    50) (selL7 (Nat.ble i 49) (selL7 (Nat.ble i 48) [(0, 39, 2)] [(2, 52, 1)]) [(4, 42, 0)]) (selL7
    (Nat.ble i 52) (selL7 (Nat.ble i 51) [(4, 34, -1)] [(0, 47, 3)]) [(4, 42, -1)])) (selL7 (Nat.ble
    i 56) (selL7 (Nat.ble i 55) (selL7 (Nat.ble i 54) [(0, 53, 0)] [(4, 42, -2)]) [(0, 55, 2)])
    (selL7 (Nat.ble i 58) (selL7 (Nat.ble i 57) [(2, 6, -1), (2, 20, 1), (2, 24, 1), (2, 28, 1), (2,
    36, 1), (2, 38, -1), (2, 52, 1), (4, 10, 0), (4, 11, 1), (4, 12, 0), (4, 14, -1), (4, 42, 0),
    (4, 43, 1), (4, 44, -2), (4, 50, 0), (4, 51, 1), (4, 58, 0), (5, 19, 0), (5, 35, 0)] [(4, 58,
    1)]) [(4, 50, -1)]))) (selL7 (Nat.ble i 65) (selL7 (Nat.ble i 62) (selL7 (Nat.ble i 61) (selL7
    (Nat.ble i 60) [(0, 63, 3)] [(4, 42, -2)]) [(0, 6, -1), (0, 7, -2), (0, 21, -1), (0, 25, -1),
    (0, 29, -1), (0, 37, -1), (0, 38, -1), (0, 39, -2), (0, 53, -1), (0, 54, -3), (2, 20, -1), (2,
    24, -1), (2, 36, -1), (2, 52, -1), (3, 9, -2), (3, 41, -2), (3, 49, -2), (4, 10, 0), (4, 12, 0),
    (4, 14, 0), (4, 19, -2), (4, 35, -2), (4, 42, 0), (4, 44, -2), (4, 46, 0), (4, 50, 0), (4, 58,
    0), (5, 19, 0), (5, 27, -2), (5, 35, 0), (5, 51, 0)]) (selL7 (Nat.ble i 64) (selL7 (Nat.ble i
    63) [(4, 58, -2)] [(4, 0, 0)]) [(4, 2, -1)])) (selL7 (Nat.ble i 68) (selL7 (Nat.ble i 67) (selL7
    (Nat.ble i 66) [(4, 4, 0)] [(4, 6, -1)]) [(4, 8, 0)]) (selL7 (Nat.ble i 70) (selL7 (Nat.ble i
    69) [(4, 10, -1)] [(4, 12, 0)]) [(4, 14, -1)])))) (selL7 (Nat.ble i 83) (selL7 (Nat.ble i 77)
    (selL7 (Nat.ble i 74) (selL7 (Nat.ble i 73) (selL7 (Nat.ble i 72) [(4, 16, 0)] [(4, 18, -1)])
    [(4, 20, 0)]) (selL7 (Nat.ble i 76) (selL7 (Nat.ble i 75) [(4, 22, -1)] [(4, 24, 0)]) [(4, 26,
    -1)])) (selL7 (Nat.ble i 80) (selL7 (Nat.ble i 79) (selL7 (Nat.ble i 78) [(4, 28, 0)] [(4, 30,
    -1)]) [(4, 32, 0)]) (selL7 (Nat.ble i 82) (selL7 (Nat.ble i 81) [(4, 34, -1)] [(4, 36, 0)]) [(4,
    38, -1)]))) (selL7 (Nat.ble i 89) (selL7 (Nat.ble i 86) (selL7 (Nat.ble i 85) (selL7 (Nat.ble i
    84) [(4, 40, 0)] [(4, 42, -1)]) [(4, 44, 0)]) (selL7 (Nat.ble i 88) (selL7 (Nat.ble i 87) [(4,
    46, -1)] [(4, 48, 0)]) [(4, 50, -1)])) (selL7 (Nat.ble i 92) (selL7 (Nat.ble i 91) (selL7
    (Nat.ble i 90) [(4, 52, 0)] [(4, 54, -1)]) [(4, 56, 0)]) (selL7 (Nat.ble i 94) (selL7 (Nat.ble i
    93) [(4, 58, -1)] [(4, 60, 0)]) [(4, 62, -1)])))))) (selL7 (Nat.ble i 143) (selL7 (Nat.ble i
    119) (selL7 (Nat.ble i 107) (selL7 (Nat.ble i 101) (selL7 (Nat.ble i 98) (selL7 (Nat.ble i 97)
    (selL7 (Nat.ble i 96) [(4, 0, 0)] [(4, 2, -1)]) [(4, 4, 0)]) (selL7 (Nat.ble i 100) (selL7
    (Nat.ble i 99) [(4, 6, -1)] [(4, 8, 0)]) [(4, 10, -1)])) (selL7 (Nat.ble i 104) (selL7 (Nat.ble
    i 103) (selL7 (Nat.ble i 102) [(4, 12, 0)] [(4, 14, -1)]) [(4, 16, 0)]) (selL7 (Nat.ble i 106)
    (selL7 (Nat.ble i 105) [(4, 18, -1)] [(4, 20, 0)]) [(4, 22, -1)]))) (selL7 (Nat.ble i 113)
    (selL7 (Nat.ble i 110) (selL7 (Nat.ble i 109) (selL7 (Nat.ble i 108) [(4, 24, 0)] [(4, 26, -1)])
    [(4, 28, 0)]) (selL7 (Nat.ble i 112) (selL7 (Nat.ble i 111) [(4, 30, -1)] [(4, 32, 0)]) [(4, 34,
    -1)])) (selL7 (Nat.ble i 116) (selL7 (Nat.ble i 115) (selL7 (Nat.ble i 114) [(4, 36, 0)] [(4,
    38, -1)]) [(4, 40, 0)]) (selL7 (Nat.ble i 118) (selL7 (Nat.ble i 117) [(4, 42, -1)] [(4, 44,
    0)]) [(4, 46, -1)])))) (selL7 (Nat.ble i 131) (selL7 (Nat.ble i 125) (selL7 (Nat.ble i 122)
    (selL7 (Nat.ble i 121) (selL7 (Nat.ble i 120) [(4, 48, 0)] [(4, 50, -1)]) [(4, 52, 0)]) (selL7
    (Nat.ble i 124) (selL7 (Nat.ble i 123) [(4, 54, -1)] [(4, 56, 0)]) [(4, 58, -1)])) (selL7
    (Nat.ble i 128) (selL7 (Nat.ble i 127) (selL7 (Nat.ble i 126) [(4, 60, 0)] [(4, 62, -1)]) [(2,
    1, 0)]) (selL7 (Nat.ble i 130) (selL7 (Nat.ble i 129) [(2, 3, 1)] [(2, 5, 0)]) [(2, 7, 1)])))
    (selL7 (Nat.ble i 137) (selL7 (Nat.ble i 134) (selL7 (Nat.ble i 133) (selL7 (Nat.ble i 132) [(2,
    9, 0)] [(2, 11, 1)]) [(2, 13, 0)]) (selL7 (Nat.ble i 136) (selL7 (Nat.ble i 135) [(2, 15, 1)]
    [(2, 17, 0)]) [(2, 19, 1)])) (selL7 (Nat.ble i 140) (selL7 (Nat.ble i 139) (selL7 (Nat.ble i
    138) [(2, 21, 0)] [(2, 23, 1)]) [(2, 25, 0)]) (selL7 (Nat.ble i 142) (selL7 (Nat.ble i 141) [(2,
    27, 1)] [(2, 29, 0)]) [(2, 31, 1)]))))) (selL7 (Nat.ble i 167) (selL7 (Nat.ble i 155) (selL7
    (Nat.ble i 149) (selL7 (Nat.ble i 146) (selL7 (Nat.ble i 145) (selL7 (Nat.ble i 144) [(2, 33,
    0)] [(2, 35, 1)]) [(2, 37, 0)]) (selL7 (Nat.ble i 148) (selL7 (Nat.ble i 147) [(2, 39, 1)] [(2,
    41, 0)]) [(2, 43, 1)])) (selL7 (Nat.ble i 152) (selL7 (Nat.ble i 151) (selL7 (Nat.ble i 150)
    [(2, 45, 0)] [(2, 47, 1)]) [(2, 49, 0)]) (selL7 (Nat.ble i 154) (selL7 (Nat.ble i 153) [(2, 51,
    1)] [(2, 53, 0)]) [(2, 55, 1)]))) (selL7 (Nat.ble i 161) (selL7 (Nat.ble i 158) (selL7 (Nat.ble
    i 157) (selL7 (Nat.ble i 156) [(2, 57, 0)] [(2, 59, 1)]) [(2, 61, 0)]) (selL7 (Nat.ble i 160)
    (selL7 (Nat.ble i 159) [(2, 63, 1)] [(2, 1, 0)]) [(2, 3, 1)])) (selL7 (Nat.ble i 164) (selL7
    (Nat.ble i 163) (selL7 (Nat.ble i 162) [(2, 5, 0)] [(2, 7, 1)]) [(2, 9, 0)]) (selL7 (Nat.ble i
    166) (selL7 (Nat.ble i 165) [(2, 11, 1)] [(2, 13, 0)]) [(2, 15, 1)])))) (selL7 (Nat.ble i 179)
    (selL7 (Nat.ble i 173) (selL7 (Nat.ble i 170) (selL7 (Nat.ble i 169) (selL7 (Nat.ble i 168) [(2,
    17, 0)] [(2, 19, 1)]) [(2, 21, 0)]) (selL7 (Nat.ble i 172) (selL7 (Nat.ble i 171) [(2, 23, 1)]
    [(2, 25, 0)]) [(2, 27, 1)])) (selL7 (Nat.ble i 176) (selL7 (Nat.ble i 175) (selL7 (Nat.ble i
    174) [(2, 29, 0)] [(2, 31, 1)]) [(2, 33, 0)]) (selL7 (Nat.ble i 178) (selL7 (Nat.ble i 177) [(2,
    35, 1)] [(2, 37, 0)]) [(2, 39, 1)]))) (selL7 (Nat.ble i 185) (selL7 (Nat.ble i 182) (selL7
    (Nat.ble i 181) (selL7 (Nat.ble i 180) [(2, 41, 0)] [(2, 43, 1)]) [(2, 45, 0)]) (selL7 (Nat.ble
    i 184) (selL7 (Nat.ble i 183) [(2, 47, 1)] [(2, 49, 0)]) [(2, 51, 1)])) (selL7 (Nat.ble i 188)
    (selL7 (Nat.ble i 187) (selL7 (Nat.ble i 186) [(2, 53, 0)] [(2, 55, 1)]) [(2, 57, 0)]) (selL7
    (Nat.ble i 190) (selL7 (Nat.ble i 189) [(2, 59, 1)] [(2, 61, 0)]) [(2, 63, 1)]))))))) (selL7
    (Nat.ble i 287) (selL7 (Nat.ble i 239) (selL7 (Nat.ble i 215) (selL7 (Nat.ble i 203) (selL7
    (Nat.ble i 197) (selL7 (Nat.ble i 194) (selL7 (Nat.ble i 193) (selL7 (Nat.ble i 192) [(4, 10,
    0)] [(0, 1, -1)]) [(3, 41, 0)]) (selL7 (Nat.ble i 196) (selL7 (Nat.ble i 195) [(0, 5, -2)] [(0,
    21, 0)]) [(0, 9, -1)])) (selL7 (Nat.ble i 200) (selL7 (Nat.ble i 199) (selL7 (Nat.ble i 198)
    [(0, 5, -1)] [(0, 13, -2)]) [(4, 26, 1)]) (selL7 (Nat.ble i 202) (selL7 (Nat.ble i 201) [(0, 17,
    -1)] [(0, 6, 2), (0, 21, 1), (0, 25, 0), (0, 29, 2), (0, 37, 0), (0, 38, 2), (0, 53, -1), (0,
    54, 0)]) [(0, 21, -2)]))) (selL7 (Nat.ble i 209) (selL7 (Nat.ble i 206) (selL7 (Nat.ble i 205)
    (selL7 (Nat.ble i 204) [(4, 10, 1), (4, 12, 1), (4, 42, 1), (4, 44, -1), (4, 50, 1), (4, 58, 1)]
    [(0, 25, -1)]) [(0, 21, -2)]) (selL7 (Nat.ble i 208) (selL7 (Nat.ble i 207) [(0, 29, -2)] [(4,
    42, 0)]) [(0, 33, -1)])) (selL7 (Nat.ble i 212) (selL7 (Nat.ble i 211) (selL7 (Nat.ble i 210)
    [(0, 21, 1)] [(0, 37, -2)]) [(0, 53, 1)]) (selL7 (Nat.ble i 214) (selL7 (Nat.ble i 213) [(0, 41,
    -1)] [(0, 37, -1)]) [(0, 45, -2)])))) (selL7 (Nat.ble i 227) (selL7 (Nat.ble i 221) (selL7
    (Nat.ble i 218) (selL7 (Nat.ble i 217) (selL7 (Nat.ble i 216) [(4, 58, 1)] [(0, 49, -1)]) [(0,
    21, -1)]) (selL7 (Nat.ble i 220) (selL7 (Nat.ble i 219) [(0, 53, -2)] [(0, 21, 0), (0, 25, 0),
    (0, 37, 0), (0, 53, 0)]) [(0, 57, -1)])) (selL7 (Nat.ble i 224) (selL7 (Nat.ble i 223) (selL7
    (Nat.ble i 222) [(0, 53, -2)] [(0, 61, -2)]) [(4, 10, 0)]) (selL7 (Nat.ble i 226) (selL7
    (Nat.ble i 225) [(0, 1, -1)] [(3, 41, 1)]) [(0, 5, -2)]))) (selL7 (Nat.ble i 233) (selL7
    (Nat.ble i 230) (selL7 (Nat.ble i 229) (selL7 (Nat.ble i 228) [(0, 21, 0)] [(0, 9, -1)]) [(0, 5,
    -1)]) (selL7 (Nat.ble i 232) (selL7 (Nat.ble i 231) [(0, 13, -2)] [(4, 26, 1)]) [(0, 17, -1)]))
    (selL7 (Nat.ble i 236) (selL7 (Nat.ble i 235) (selL7 (Nat.ble i 234) [(0, 21, 2), (0, 25, 2),
    (0, 37, 2), (0, 53, 2)] [(0, 21, -2)]) [(4, 42, -1)]) (selL7 (Nat.ble i 238) (selL7 (Nat.ble i
    237) [(0, 25, -1)] [(0, 21, -2)]) [(0, 29, -2)]))))) (selL7 (Nat.ble i 263) (selL7 (Nat.ble i
    251) (selL7 (Nat.ble i 245) (selL7 (Nat.ble i 242) (selL7 (Nat.ble i 241) (selL7 (Nat.ble i 240)
    [(4, 42, 0)] [(0, 33, -1)]) [(0, 6, 0), (0, 21, 0), (0, 23, 2), (0, 25, 0), (0, 29, -1), (0, 37,
    0), (0, 38, 0), (0, 39, 2), (0, 53, 0), (3, 9, 1), (3, 13, -1), (3, 41, 1), (3, 49, 1), (3, 57,
    1)]) (selL7 (Nat.ble i 244) (selL7 (Nat.ble i 243) [(0, 37, -2)] [(0, 53, 1)]) [(0, 41, -1)]))
    (selL7 (Nat.ble i 248) (selL7 (Nat.ble i 247) (selL7 (Nat.ble i 246) [(0, 37, -1)] [(0, 45,
    -2)]) [(4, 58, 1)]) (selL7 (Nat.ble i 250) (selL7 (Nat.ble i 249) [(0, 49, -1)] [(0, 21, -2)])
    [(0, 53, -2)]))) (selL7 (Nat.ble i 257) (selL7 (Nat.ble i 254) (selL7 (Nat.ble i 253) (selL7
    (Nat.ble i 252) [(0, 6, 0), (0, 7, -1), (0, 21, 0), (0, 25, 0), (0, 29, 0), (0, 37, 0), (0, 38,
    0), (0, 39, -1), (0, 53, 0), (0, 54, -2), (2, 20, 0), (2, 24, 0), (2, 36, 0), (2, 52, 0), (3, 9,
    -1), (3, 41, -1), (3, 49, -1), (4, 10, 1), (4, 12, 1), (4, 14, 1), (4, 19, -1), (4, 35, -1), (4,
    42, 1), (4, 44, -1), (4, 46, 1), (4, 50, 1), (4, 58, 1), (5, 19, 1), (5, 27, -1), (5, 35, 1),
    (5, 51, 1)] [(0, 57, -1)]) [(0, 53, -2)]) (selL7 (Nat.ble i 256) (selL7 (Nat.ble i 255) [(0, 61,
    -2)] [(3, 1, 0)]) [(3, 3, 1)])) (selL7 (Nat.ble i 260) (selL7 (Nat.ble i 259) (selL7 (Nat.ble i
    258) [(3, 5, 0)] [(3, 7, 1)]) [(3, 9, 0)]) (selL7 (Nat.ble i 262) (selL7 (Nat.ble i 261) [(3,
    11, 1)] [(3, 13, 0)]) [(3, 15, 1)])))) (selL7 (Nat.ble i 275) (selL7 (Nat.ble i 269) (selL7
    (Nat.ble i 266) (selL7 (Nat.ble i 265) (selL7 (Nat.ble i 264) [(3, 17, 0)] [(3, 19, 1)]) [(3,
    21, 0)]) (selL7 (Nat.ble i 268) (selL7 (Nat.ble i 267) [(3, 23, 1)] [(3, 25, 0)]) [(3, 27, 1)]))
    (selL7 (Nat.ble i 272) (selL7 (Nat.ble i 271) (selL7 (Nat.ble i 270) [(3, 29, 0)] [(3, 31, 1)])
    [(3, 33, 0)]) (selL7 (Nat.ble i 274) (selL7 (Nat.ble i 273) [(3, 35, 1)] [(3, 37, 0)]) [(3, 39,
    1)]))) (selL7 (Nat.ble i 281) (selL7 (Nat.ble i 278) (selL7 (Nat.ble i 277) (selL7 (Nat.ble i
    276) [(3, 41, 0)] [(3, 43, 1)]) [(3, 45, 0)]) (selL7 (Nat.ble i 280) (selL7 (Nat.ble i 279) [(3,
    47, 1)] [(3, 49, 0)]) [(3, 51, 1)])) (selL7 (Nat.ble i 284) (selL7 (Nat.ble i 283) (selL7
    (Nat.ble i 282) [(3, 53, 0)] [(3, 55, 1)]) [(3, 57, 0)]) (selL7 (Nat.ble i 286) (selL7 (Nat.ble
    i 285) [(3, 59, 1)] [(3, 61, 0)]) [(3, 63, 1)])))))) (selL7 (Nat.ble i 335) (selL7 (Nat.ble i
    311) (selL7 (Nat.ble i 299) (selL7 (Nat.ble i 293) (selL7 (Nat.ble i 290) (selL7 (Nat.ble i 289)
    (selL7 (Nat.ble i 288) [(3, 1, 0)] [(3, 3, 1)]) [(3, 5, 0)]) (selL7 (Nat.ble i 292) (selL7
    (Nat.ble i 291) [(3, 7, 1)] [(3, 9, 0)]) [(3, 11, 1)])) (selL7 (Nat.ble i 296) (selL7 (Nat.ble i
    295) (selL7 (Nat.ble i 294) [(3, 13, 0)] [(3, 15, 1)]) [(3, 17, 0)]) (selL7 (Nat.ble i 298)
    (selL7 (Nat.ble i 297) [(3, 19, 1)] [(3, 21, 0)]) [(3, 23, 1)]))) (selL7 (Nat.ble i 305) (selL7
    (Nat.ble i 302) (selL7 (Nat.ble i 301) (selL7 (Nat.ble i 300) [(3, 25, 0)] [(3, 27, 1)]) [(3,
    29, 0)]) (selL7 (Nat.ble i 304) (selL7 (Nat.ble i 303) [(3, 31, 1)] [(3, 33, 0)]) [(3, 35, 1)]))
    (selL7 (Nat.ble i 308) (selL7 (Nat.ble i 307) (selL7 (Nat.ble i 306) [(3, 37, 0)] [(3, 39, 1)])
    [(3, 41, 0)]) (selL7 (Nat.ble i 310) (selL7 (Nat.ble i 309) [(3, 43, 1)] [(3, 45, 0)]) [(3, 47,
    1)])))) (selL7 (Nat.ble i 323) (selL7 (Nat.ble i 317) (selL7 (Nat.ble i 314) (selL7 (Nat.ble i
    313) (selL7 (Nat.ble i 312) [(3, 49, 0)] [(3, 51, 1)]) [(3, 53, 0)]) (selL7 (Nat.ble i 316)
    (selL7 (Nat.ble i 315) [(3, 55, 1)] [(3, 57, 0)]) [(3, 59, 1)])) (selL7 (Nat.ble i 320) (selL7
    (Nat.ble i 319) (selL7 (Nat.ble i 318) [(3, 61, 0)] [(3, 63, 1)]) [(4, 3, 1)]) (selL7 (Nat.ble i
    322) (selL7 (Nat.ble i 321) [(0, 7, 1)] [(4, 7, 2)]) [(4, 10, -2)]))) (selL7 (Nat.ble i 329)
    (selL7 (Nat.ble i 326) (selL7 (Nat.ble i 325) (selL7 (Nat.ble i 324) [(4, 11, 1)] [(0, 15, 2)])
    [(4, 15, 2)]) (selL7 (Nat.ble i 328) (selL7 (Nat.ble i 327) [(0, 21, -3)] [(4, 19, 1)]) [(0, 23,
    1)])) (selL7 (Nat.ble i 332) (selL7 (Nat.ble i 331) (selL7 (Nat.ble i 330) [(4, 23, 2)] [(4, 26,
    -1)]) [(4, 27, 1)]) (selL7 (Nat.ble i 334) (selL7 (Nat.ble i 333) [(0, 31, 2)] [(4, 31, 2)])
    [(4, 10, -2), (4, 12, -2), (4, 42, -2), (4, 44, -4), (4, 50, -2), (4, 58, -2)]))))) (selL7
    (Nat.ble i 359) (selL7 (Nat.ble i 347) (selL7 (Nat.ble i 341) (selL7 (Nat.ble i 338) (selL7
    (Nat.ble i 337) (selL7 (Nat.ble i 336) [(4, 35, 1)] [(0, 39, 1)]) [(4, 39, 2)]) (selL7 (Nat.ble
    i 340) (selL7 (Nat.ble i 339) [(4, 42, -2)] [(4, 43, 1)]) [(0, 47, 2)])) (selL7 (Nat.ble i 344)
    (selL7 (Nat.ble i 343) (selL7 (Nat.ble i 342) [(4, 47, 2)] [(0, 53, -2)]) [(4, 51, 1)]) (selL7
    (Nat.ble i 346) (selL7 (Nat.ble i 345) [(0, 55, 1)] [(4, 55, 2)]) [(4, 58, -1)]))) (selL7
    (Nat.ble i 353) (selL7 (Nat.ble i 350) (selL7 (Nat.ble i 349) (selL7 (Nat.ble i 348) [(4, 59,
    1)] [(0, 63, 2)]) [(4, 63, 2)]) (selL7 (Nat.ble i 352) (selL7 (Nat.ble i 351) [(0, 21, -3), (0,
    25, -3), (0, 37, -3), (0, 53, -3)] [(4, 3, 1)]) [(0, 7, 1)])) (selL7 (Nat.ble i 356) (selL7
    (Nat.ble i 355) (selL7 (Nat.ble i 354) [(4, 7, 2)] [(4, 10, -2)]) [(4, 11, 1)]) (selL7 (Nat.ble
    i 358) (selL7 (Nat.ble i 357) [(0, 15, 2)] [(4, 15, 2)]) [(0, 21, -3)])))) (selL7 (Nat.ble i
    371) (selL7 (Nat.ble i 365) (selL7 (Nat.ble i 362) (selL7 (Nat.ble i 361) (selL7 (Nat.ble i 360)
    [(4, 19, 1)] [(0, 23, 1)]) [(4, 23, 2)]) (selL7 (Nat.ble i 364) (selL7 (Nat.ble i 363) [(4, 26,
    -1)] [(4, 27, 1)]) [(0, 31, 2)])) (selL7 (Nat.ble i 368) (selL7 (Nat.ble i 367) (selL7 (Nat.ble
    i 366) [(4, 31, 2)] [(4, 42, -4)]) [(4, 35, 1)]) (selL7 (Nat.ble i 370) (selL7 (Nat.ble i 369)
    [(0, 39, 1)] [(4, 39, 2)]) [(4, 42, -2)]))) (selL7 (Nat.ble i 377) (selL7 (Nat.ble i 374) (selL7
    (Nat.ble i 373) (selL7 (Nat.ble i 372) [(4, 43, 1)] [(0, 47, 2)]) [(4, 47, 2)]) (selL7 (Nat.ble
    i 376) (selL7 (Nat.ble i 375) [(0, 53, -2)] [(4, 51, 1)]) [(0, 55, 1)])) (selL7 (Nat.ble i 380)
    (selL7 (Nat.ble i 379) (selL7 (Nat.ble i 378) [(4, 55, 2)] [(4, 58, -1)]) [(4, 59, 1)]) (selL7
    (Nat.ble i 382) (selL7 (Nat.ble i 381) [(0, 63, 2)] [(4, 63, 2)]) [(0, 6, -3), (0, 7, -4), (0,
    21, -3), (0, 25, -3), (0, 29, -3), (0, 37, -3), (0, 38, -3), (0, 39, -4), (0, 53, -3), (0, 54,
    -5), (2, 20, -3), (2, 24, -3), (2, 36, -3), (2, 52, -3), (3, 9, -4), (3, 41, -4), (3, 49, -4),
    (4, 10, -2), (4, 12, -2), (4, 14, -2), (4, 19, -4), (4, 35, -4), (4, 42, -2), (4, 44, -4), (4,
    46, -2), (4, 50, -2), (4, 58, -2), (5, 19, -2), (5, 27, -4), (5, 35, -2), (5, 51, -2)]))))))))
    (selL7 (Nat.ble i 575) (selL7 (Nat.ble i 479) (selL7 (Nat.ble i 431) (selL7 (Nat.ble i 407)
    (selL7 (Nat.ble i 395) (selL7 (Nat.ble i 389) (selL7 (Nat.ble i 386) (selL7 (Nat.ble i 385)
    (selL7 (Nat.ble i 384) [(4, 1, 0)] [(4, 3, 1)]) [(4, 5, 0)]) (selL7 (Nat.ble i 388) (selL7
    (Nat.ble i 387) [(4, 7, 1)] [(4, 9, 0)]) [(4, 11, 1)])) (selL7 (Nat.ble i 392) (selL7 (Nat.ble i
    391) (selL7 (Nat.ble i 390) [(4, 13, 0)] [(4, 15, 1)]) [(4, 17, 0)]) (selL7 (Nat.ble i 394)
    (selL7 (Nat.ble i 393) [(4, 19, 1)] [(4, 21, 0)]) [(4, 23, 1)]))) (selL7 (Nat.ble i 401) (selL7
    (Nat.ble i 398) (selL7 (Nat.ble i 397) (selL7 (Nat.ble i 396) [(4, 25, 0)] [(4, 27, 1)]) [(4,
    29, 0)]) (selL7 (Nat.ble i 400) (selL7 (Nat.ble i 399) [(4, 31, 1)] [(4, 33, 0)]) [(4, 35, 1)]))
    (selL7 (Nat.ble i 404) (selL7 (Nat.ble i 403) (selL7 (Nat.ble i 402) [(4, 37, 0)] [(4, 39, 1)])
    [(4, 41, 0)]) (selL7 (Nat.ble i 406) (selL7 (Nat.ble i 405) [(4, 43, 1)] [(4, 45, 0)]) [(4, 47,
    1)])))) (selL7 (Nat.ble i 419) (selL7 (Nat.ble i 413) (selL7 (Nat.ble i 410) (selL7 (Nat.ble i
    409) (selL7 (Nat.ble i 408) [(4, 49, 0)] [(4, 51, 1)]) [(4, 53, 0)]) (selL7 (Nat.ble i 412)
    (selL7 (Nat.ble i 411) [(4, 55, 1)] [(4, 57, 0)]) [(4, 59, 1)])) (selL7 (Nat.ble i 416) (selL7
    (Nat.ble i 415) (selL7 (Nat.ble i 414) [(4, 61, 0)] [(4, 63, 1)]) [(4, 1, 0)]) (selL7 (Nat.ble i
    418) (selL7 (Nat.ble i 417) [(4, 3, 1)] [(4, 5, 0)]) [(4, 7, 1)]))) (selL7 (Nat.ble i 425)
    (selL7 (Nat.ble i 422) (selL7 (Nat.ble i 421) (selL7 (Nat.ble i 420) [(4, 9, 0)] [(4, 11, 1)])
    [(4, 13, 0)]) (selL7 (Nat.ble i 424) (selL7 (Nat.ble i 423) [(4, 15, 1)] [(4, 17, 0)]) [(4, 19,
    1)])) (selL7 (Nat.ble i 428) (selL7 (Nat.ble i 427) (selL7 (Nat.ble i 426) [(4, 21, 0)] [(4, 23,
    1)]) [(4, 25, 0)]) (selL7 (Nat.ble i 430) (selL7 (Nat.ble i 429) [(4, 27, 1)] [(4, 29, 0)]) [(4,
    31, 1)]))))) (selL7 (Nat.ble i 455) (selL7 (Nat.ble i 443) (selL7 (Nat.ble i 437) (selL7
    (Nat.ble i 434) (selL7 (Nat.ble i 433) (selL7 (Nat.ble i 432) [(4, 33, 0)] [(4, 35, 1)]) [(4,
    37, 0)]) (selL7 (Nat.ble i 436) (selL7 (Nat.ble i 435) [(4, 39, 1)] [(4, 41, 0)]) [(4, 43, 1)]))
    (selL7 (Nat.ble i 440) (selL7 (Nat.ble i 439) (selL7 (Nat.ble i 438) [(4, 45, 0)] [(4, 47, 1)])
    [(4, 49, 0)]) (selL7 (Nat.ble i 442) (selL7 (Nat.ble i 441) [(4, 51, 1)] [(4, 53, 0)]) [(4, 55,
    1)]))) (selL7 (Nat.ble i 449) (selL7 (Nat.ble i 446) (selL7 (Nat.ble i 445) (selL7 (Nat.ble i
    444) [(4, 57, 0)] [(4, 59, 1)]) [(4, 61, 0)]) (selL7 (Nat.ble i 448) (selL7 (Nat.ble i 447) [(4,
    63, 1)] [(5, 1, 0)]) [(5, 3, 0)])) (selL7 (Nat.ble i 452) (selL7 (Nat.ble i 451) (selL7 (Nat.ble
    i 450) [(5, 5, 0)] [(5, 7, 0)]) [(5, 9, 0)]) (selL7 (Nat.ble i 454) (selL7 (Nat.ble i 453) [(5,
    11, 0)] [(5, 13, 0)]) [(5, 15, 0)])))) (selL7 (Nat.ble i 467) (selL7 (Nat.ble i 461) (selL7
    (Nat.ble i 458) (selL7 (Nat.ble i 457) (selL7 (Nat.ble i 456) [(5, 17, 0)] [(5, 19, 0)]) [(5,
    21, 0)]) (selL7 (Nat.ble i 460) (selL7 (Nat.ble i 459) [(5, 23, 0)] [(5, 25, 0)]) [(5, 27, 0)]))
    (selL7 (Nat.ble i 464) (selL7 (Nat.ble i 463) (selL7 (Nat.ble i 462) [(5, 29, 0)] [(5, 31, 0)])
    [(5, 33, 0)]) (selL7 (Nat.ble i 466) (selL7 (Nat.ble i 465) [(5, 35, 0)] [(5, 37, 0)]) [(5, 39,
    0)]))) (selL7 (Nat.ble i 473) (selL7 (Nat.ble i 470) (selL7 (Nat.ble i 469) (selL7 (Nat.ble i
    468) [(5, 41, 0)] [(5, 43, 0)]) [(5, 45, 0)]) (selL7 (Nat.ble i 472) (selL7 (Nat.ble i 471) [(5,
    47, 0)] [(5, 49, 0)]) [(5, 51, 0)])) (selL7 (Nat.ble i 476) (selL7 (Nat.ble i 475) (selL7
    (Nat.ble i 474) [(5, 53, 0)] [(5, 55, 0)]) [(5, 57, 0)]) (selL7 (Nat.ble i 478) (selL7 (Nat.ble
    i 477) [(5, 59, 0)] [(5, 61, 0)]) [(5, 63, 0)])))))) (selL7 (Nat.ble i 527) (selL7 (Nat.ble i
    503) (selL7 (Nat.ble i 491) (selL7 (Nat.ble i 485) (selL7 (Nat.ble i 482) (selL7 (Nat.ble i 481)
    (selL7 (Nat.ble i 480) [(5, 1, 0)] [(5, 3, 0)]) [(5, 5, 0)]) (selL7 (Nat.ble i 484) (selL7
    (Nat.ble i 483) [(5, 7, 0)] [(5, 9, 0)]) [(5, 11, 0)])) (selL7 (Nat.ble i 488) (selL7 (Nat.ble i
    487) (selL7 (Nat.ble i 486) [(5, 13, 0)] [(5, 15, 0)]) [(5, 17, 0)]) (selL7 (Nat.ble i 490)
    (selL7 (Nat.ble i 489) [(5, 19, 0)] [(5, 21, 0)]) [(5, 23, 0)]))) (selL7 (Nat.ble i 497) (selL7
    (Nat.ble i 494) (selL7 (Nat.ble i 493) (selL7 (Nat.ble i 492) [(5, 25, 0)] [(5, 27, 0)]) [(5,
    29, 0)]) (selL7 (Nat.ble i 496) (selL7 (Nat.ble i 495) [(5, 31, 0)] [(5, 33, 0)]) [(5, 35, 0)]))
    (selL7 (Nat.ble i 500) (selL7 (Nat.ble i 499) (selL7 (Nat.ble i 498) [(5, 37, 0)] [(5, 39, 0)])
    [(5, 41, 0)]) (selL7 (Nat.ble i 502) (selL7 (Nat.ble i 501) [(5, 43, 0)] [(5, 45, 0)]) [(5, 47,
    0)])))) (selL7 (Nat.ble i 515) (selL7 (Nat.ble i 509) (selL7 (Nat.ble i 506) (selL7 (Nat.ble i
    505) (selL7 (Nat.ble i 504) [(5, 49, 0)] [(5, 51, 0)]) [(5, 53, 0)]) (selL7 (Nat.ble i 508)
    (selL7 (Nat.ble i 507) [(5, 55, 0)] [(5, 57, 0)]) [(5, 59, 0)])) (selL7 (Nat.ble i 512) (selL7
    (Nat.ble i 511) (selL7 (Nat.ble i 510) [(5, 61, 0)] [(5, 63, 0)]) [(0, 1, 0)]) (selL7 (Nat.ble i
    514) (selL7 (Nat.ble i 513) [(0, 3, 1)] [(0, 5, 0)]) [(0, 7, 1)]))) (selL7 (Nat.ble i 521)
    (selL7 (Nat.ble i 518) (selL7 (Nat.ble i 517) (selL7 (Nat.ble i 516) [(0, 9, 0)] [(0, 11, 1)])
    [(0, 13, 0)]) (selL7 (Nat.ble i 520) (selL7 (Nat.ble i 519) [(0, 15, 1)] [(0, 17, 0)]) [(0, 19,
    1)])) (selL7 (Nat.ble i 524) (selL7 (Nat.ble i 523) (selL7 (Nat.ble i 522) [(0, 21, 0)] [(0, 23,
    1)]) [(0, 25, 0)]) (selL7 (Nat.ble i 526) (selL7 (Nat.ble i 525) [(0, 27, 1)] [(0, 29, 0)]) [(0,
    31, 1)]))))) (selL7 (Nat.ble i 551) (selL7 (Nat.ble i 539) (selL7 (Nat.ble i 533) (selL7
    (Nat.ble i 530) (selL7 (Nat.ble i 529) (selL7 (Nat.ble i 528) [(0, 33, 0)] [(0, 35, 1)]) [(0,
    37, 0)]) (selL7 (Nat.ble i 532) (selL7 (Nat.ble i 531) [(0, 39, 1)] [(0, 41, 0)]) [(0, 43, 1)]))
    (selL7 (Nat.ble i 536) (selL7 (Nat.ble i 535) (selL7 (Nat.ble i 534) [(0, 45, 0)] [(0, 47, 1)])
    [(0, 49, 0)]) (selL7 (Nat.ble i 538) (selL7 (Nat.ble i 537) [(0, 51, 1)] [(0, 53, 0)]) [(0, 55,
    1)]))) (selL7 (Nat.ble i 545) (selL7 (Nat.ble i 542) (selL7 (Nat.ble i 541) (selL7 (Nat.ble i
    540) [(0, 57, 0)] [(0, 59, 1)]) [(0, 61, 0)]) (selL7 (Nat.ble i 544) (selL7 (Nat.ble i 543) [(0,
    63, 1)] [(0, 1, 0)]) [(0, 3, 1)])) (selL7 (Nat.ble i 548) (selL7 (Nat.ble i 547) (selL7 (Nat.ble
    i 546) [(0, 5, 0)] [(0, 7, 1)]) [(0, 9, 0)]) (selL7 (Nat.ble i 550) (selL7 (Nat.ble i 549) [(0,
    11, 1)] [(0, 13, 0)]) [(0, 15, 1)])))) (selL7 (Nat.ble i 563) (selL7 (Nat.ble i 557) (selL7
    (Nat.ble i 554) (selL7 (Nat.ble i 553) (selL7 (Nat.ble i 552) [(0, 17, 0)] [(0, 19, 1)]) [(0,
    21, 0)]) (selL7 (Nat.ble i 556) (selL7 (Nat.ble i 555) [(0, 23, 1)] [(0, 25, 0)]) [(0, 27, 1)]))
    (selL7 (Nat.ble i 560) (selL7 (Nat.ble i 559) (selL7 (Nat.ble i 558) [(0, 29, 0)] [(0, 31, 1)])
    [(0, 33, 0)]) (selL7 (Nat.ble i 562) (selL7 (Nat.ble i 561) [(0, 35, 1)] [(0, 37, 0)]) [(0, 39,
    1)]))) (selL7 (Nat.ble i 569) (selL7 (Nat.ble i 566) (selL7 (Nat.ble i 565) (selL7 (Nat.ble i
    564) [(0, 41, 0)] [(0, 43, 1)]) [(0, 45, 0)]) (selL7 (Nat.ble i 568) (selL7 (Nat.ble i 567) [(0,
    47, 1)] [(0, 49, 0)]) [(0, 51, 1)])) (selL7 (Nat.ble i 572) (selL7 (Nat.ble i 571) (selL7
    (Nat.ble i 570) [(0, 53, 0)] [(0, 55, 1)]) [(0, 57, 0)]) (selL7 (Nat.ble i 574) (selL7 (Nat.ble
    i 573) [(0, 59, 1)] [(0, 61, 0)]) [(0, 63, 1)]))))))) (selL7 (Nat.ble i 671) (selL7 (Nat.ble i
    623) (selL7 (Nat.ble i 599) (selL7 (Nat.ble i 587) (selL7 (Nat.ble i 581) (selL7 (Nat.ble i 578)
    (selL7 (Nat.ble i 577) (selL7 (Nat.ble i 576) [(2, 0, 0)] [(2, 2, -1)]) [(2, 4, 0)]) (selL7
    (Nat.ble i 580) (selL7 (Nat.ble i 579) [(2, 6, -1)] [(2, 8, 0)]) [(2, 10, -1)])) (selL7 (Nat.ble
    i 584) (selL7 (Nat.ble i 583) (selL7 (Nat.ble i 582) [(2, 12, 0)] [(2, 14, -1)]) [(2, 16, 0)])
    (selL7 (Nat.ble i 586) (selL7 (Nat.ble i 585) [(2, 18, -1)] [(2, 20, 0)]) [(2, 22, -1)])))
    (selL7 (Nat.ble i 593) (selL7 (Nat.ble i 590) (selL7 (Nat.ble i 589) (selL7 (Nat.ble i 588) [(2,
    24, 0)] [(2, 26, -1)]) [(2, 28, 0)]) (selL7 (Nat.ble i 592) (selL7 (Nat.ble i 591) [(2, 30, -1)]
    [(2, 32, 0)]) [(2, 34, -1)])) (selL7 (Nat.ble i 596) (selL7 (Nat.ble i 595) (selL7 (Nat.ble i
    594) [(2, 36, 0)] [(2, 38, -1)]) [(2, 40, 0)]) (selL7 (Nat.ble i 598) (selL7 (Nat.ble i 597)
    [(2, 42, -1)] [(2, 44, 0)]) [(2, 46, -1)])))) (selL7 (Nat.ble i 611) (selL7 (Nat.ble i 605)
    (selL7 (Nat.ble i 602) (selL7 (Nat.ble i 601) (selL7 (Nat.ble i 600) [(2, 48, 0)] [(2, 50, -1)])
    [(2, 52, 0)]) (selL7 (Nat.ble i 604) (selL7 (Nat.ble i 603) [(2, 54, -1)] [(2, 56, 0)]) [(2, 58,
    -1)])) (selL7 (Nat.ble i 608) (selL7 (Nat.ble i 607) (selL7 (Nat.ble i 606) [(2, 60, 0)] [(2,
    62, -1)]) [(2, 0, 0)]) (selL7 (Nat.ble i 610) (selL7 (Nat.ble i 609) [(2, 2, -1)] [(2, 4, 0)])
    [(2, 6, -1)]))) (selL7 (Nat.ble i 617) (selL7 (Nat.ble i 614) (selL7 (Nat.ble i 613) (selL7
    (Nat.ble i 612) [(2, 8, 0)] [(2, 10, -1)]) [(2, 12, 0)]) (selL7 (Nat.ble i 616) (selL7 (Nat.ble
    i 615) [(2, 14, -1)] [(2, 16, 0)]) [(2, 18, -1)])) (selL7 (Nat.ble i 620) (selL7 (Nat.ble i 619)
    (selL7 (Nat.ble i 618) [(2, 20, 0)] [(2, 22, -1)]) [(2, 24, 0)]) (selL7 (Nat.ble i 622) (selL7
    (Nat.ble i 621) [(2, 26, -1)] [(2, 28, 0)]) [(2, 30, -1)]))))) (selL7 (Nat.ble i 647) (selL7
    (Nat.ble i 635) (selL7 (Nat.ble i 629) (selL7 (Nat.ble i 626) (selL7 (Nat.ble i 625) (selL7
    (Nat.ble i 624) [(2, 32, 0)] [(2, 34, -1)]) [(2, 36, 0)]) (selL7 (Nat.ble i 628) (selL7 (Nat.ble
    i 627) [(2, 38, -1)] [(2, 40, 0)]) [(2, 42, -1)])) (selL7 (Nat.ble i 632) (selL7 (Nat.ble i 631)
    (selL7 (Nat.ble i 630) [(2, 44, 0)] [(2, 46, -1)]) [(2, 48, 0)]) (selL7 (Nat.ble i 634) (selL7
    (Nat.ble i 633) [(2, 50, -1)] [(2, 52, 0)]) [(2, 54, -1)]))) (selL7 (Nat.ble i 641) (selL7
    (Nat.ble i 638) (selL7 (Nat.ble i 637) (selL7 (Nat.ble i 636) [(2, 56, 0)] [(2, 58, -1)]) [(2,
    60, 0)]) (selL7 (Nat.ble i 640) (selL7 (Nat.ble i 639) [(2, 62, -1)] [(0, 0, 0)]) [(0, 2, 0)]))
    (selL7 (Nat.ble i 644) (selL7 (Nat.ble i 643) (selL7 (Nat.ble i 642) [(0, 4, 0)] [(0, 6, 0)])
    [(0, 8, 0)]) (selL7 (Nat.ble i 646) (selL7 (Nat.ble i 645) [(0, 10, 0)] [(0, 12, 0)]) [(0, 14,
    0)])))) (selL7 (Nat.ble i 659) (selL7 (Nat.ble i 653) (selL7 (Nat.ble i 650) (selL7 (Nat.ble i
    649) (selL7 (Nat.ble i 648) [(0, 16, 0)] [(0, 18, 0)]) [(0, 20, 0)]) (selL7 (Nat.ble i 652)
    (selL7 (Nat.ble i 651) [(0, 22, 0)] [(0, 24, 0)]) [(0, 26, 0)])) (selL7 (Nat.ble i 656) (selL7
    (Nat.ble i 655) (selL7 (Nat.ble i 654) [(0, 28, 0)] [(0, 30, 0)]) [(0, 32, 0)]) (selL7 (Nat.ble
    i 658) (selL7 (Nat.ble i 657) [(0, 34, 0)] [(0, 36, 0)]) [(0, 38, 0)]))) (selL7 (Nat.ble i 665)
    (selL7 (Nat.ble i 662) (selL7 (Nat.ble i 661) (selL7 (Nat.ble i 660) [(0, 40, 0)] [(0, 42, 0)])
    [(0, 44, 0)]) (selL7 (Nat.ble i 664) (selL7 (Nat.ble i 663) [(0, 46, 0)] [(0, 48, 0)]) [(0, 50,
    0)])) (selL7 (Nat.ble i 668) (selL7 (Nat.ble i 667) (selL7 (Nat.ble i 666) [(0, 52, 0)] [(0, 54,
    0)]) [(0, 56, 0)]) (selL7 (Nat.ble i 670) (selL7 (Nat.ble i 669) [(0, 58, 0)] [(0, 60, 0)]) [(0,
    62, 0)])))))) (selL7 (Nat.ble i 719) (selL7 (Nat.ble i 695) (selL7 (Nat.ble i 683) (selL7
    (Nat.ble i 677) (selL7 (Nat.ble i 674) (selL7 (Nat.ble i 673) (selL7 (Nat.ble i 672) [(0, 0, 0)]
    [(0, 2, 0)]) [(0, 4, 0)]) (selL7 (Nat.ble i 676) (selL7 (Nat.ble i 675) [(0, 6, 0)] [(0, 8, 0)])
    [(0, 10, 0)])) (selL7 (Nat.ble i 680) (selL7 (Nat.ble i 679) (selL7 (Nat.ble i 678) [(0, 12, 0)]
    [(0, 14, 0)]) [(0, 16, 0)]) (selL7 (Nat.ble i 682) (selL7 (Nat.ble i 681) [(0, 18, 0)] [(0, 20,
    0)]) [(0, 22, 0)]))) (selL7 (Nat.ble i 689) (selL7 (Nat.ble i 686) (selL7 (Nat.ble i 685) (selL7
    (Nat.ble i 684) [(0, 24, 0)] [(0, 26, 0)]) [(0, 28, 0)]) (selL7 (Nat.ble i 688) (selL7 (Nat.ble
    i 687) [(0, 30, 0)] [(0, 32, 0)]) [(0, 34, 0)])) (selL7 (Nat.ble i 692) (selL7 (Nat.ble i 691)
    (selL7 (Nat.ble i 690) [(0, 36, 0)] [(0, 38, 0)]) [(0, 40, 0)]) (selL7 (Nat.ble i 694) (selL7
    (Nat.ble i 693) [(0, 42, 0)] [(0, 44, 0)]) [(0, 46, 0)])))) (selL7 (Nat.ble i 707) (selL7
    (Nat.ble i 701) (selL7 (Nat.ble i 698) (selL7 (Nat.ble i 697) (selL7 (Nat.ble i 696) [(0, 48,
    0)] [(0, 50, 0)]) [(0, 52, 0)]) (selL7 (Nat.ble i 700) (selL7 (Nat.ble i 699) [(0, 54, 0)] [(0,
    56, 0)]) [(0, 58, 0)])) (selL7 (Nat.ble i 704) (selL7 (Nat.ble i 703) (selL7 (Nat.ble i 702)
    [(0, 60, 0)] [(0, 62, 0)]) []) [])) [])) []))))

private noncomputable def spec6List (i : ℕ) : List (Fin 6 × Fin 64 × ℤ) :=
  (selL7 (Nat.ble i 191) (selL7 (Nat.ble i 95) (selL7 (Nat.ble i 47) (selL7 (Nat.ble i 23) (selL7
    (Nat.ble i 11) (selL7 (Nat.ble i 5) (selL7 (Nat.ble i 2) (selL7 (Nat.ble i 1) (selL7 (Nat.ble i
      0) [(0, 7, 2)] [(4, 0, 0)]) [(2, 20,
        0)]) (selL7 (Nat.ble i 4) (selL7 (Nat.ble i 3) [(4, 2, -1)] [(4, 10, 0)]) [(4,
          4, 0)])) (selL7 (Nat.ble i 8) (selL7 (Nat.ble i 7) (selL7 (Nat.ble i 6) [(4, 2, -1)] [(4,
            6, -1)]) [(0,
              15, 3)]) (selL7 (Nat.ble i 10) (selL7 (Nat.ble i 9) [(4, 8, 0)] [(4, 10, 0),
                (4, 12, 0), (4, 14, 2), (4, 42, 1), (4, 46, 2), (4, 50, 0), (4, 58, -1), (5, 19, 2),
                  (5, 27, 0), (5, 35, 2),
                    (5, 51,
                      2)]) [(4,
                        10, -1)]))) (selL7 (Nat.ble i 17) (selL7 (Nat.ble i 14) (selL7 (Nat.ble i
                          13) (selL7 (Nat.ble i 12) [(0, 21, -1)] [(4, 12, 0)]) [(4,
                            10, -2)]) (selL7 (Nat.ble i 16) (selL7 (Nat.ble i 15) [(4, 14, -1)] [(0,
                              23, 2)]) [(4,
                                16, 0)])) (selL7 (Nat.ble i 20) (selL7 (Nat.ble i 19) (selL7
    (Nat.ble i 18) [(4, 42, 1)] [(4, 18, -1)]) [(4, 26, 1)]) (selL7 (Nat.ble i 22) (selL7 (Nat.ble i
    21) [(4, 20, 0)] [(4, 18, -1)]) [(4, 22, -1)])))) (selL7 (Nat.ble i 35) (selL7 (Nat.ble i 29)
    (selL7 (Nat.ble i 26) (selL7 (Nat.ble i 25) (selL7 (Nat.ble i 24) [(0, 31, 3)] [(4, 24, 0)])
    [(4, 10, -1)]) (selL7 (Nat.ble i 28) (selL7 (Nat.ble i 27) [(4, 26, -1)] [(4, 10, 0), (4, 12,
    0), (4, 42, 0), (4, 44, -2), (4, 50, 0), (4, 58, 0)]) [(4, 28, 0)])) (selL7 (Nat.ble i 32)
    (selL7 (Nat.ble i 31) (selL7 (Nat.ble i 30) [(4, 26, -2)] [(4, 30, -1)]) [(0, 39, 2)]) (selL7
    (Nat.ble i 34) (selL7 (Nat.ble i 33) [(4, 32, 0)] [(2, 52, 1)]) [(4, 34, -1)]))) (selL7 (Nat.ble
    i 41) (selL7 (Nat.ble i 38) (selL7 (Nat.ble i 37) (selL7 (Nat.ble i 36) [(4, 42, 0)] [(4, 36,
    0)]) [(4, 34, -1)]) (selL7 (Nat.ble i 40) (selL7 (Nat.ble i 39) [(4, 38, -1)] [(0, 47, 3)]) [(4,
    40, 0)])) (selL7 (Nat.ble i 44) (selL7 (Nat.ble i 43) (selL7 (Nat.ble i 42) [(4, 10, 2), (4, 12,
    2), (4, 42, 2), (4, 44, 0), (4, 50, 2), (4, 58, 2)] [(4, 42, -1)]) [(0, 53, 0)]) (selL7 (Nat.ble
    i 46) (selL7 (Nat.ble i 45) [(4, 44, 0)] [(4, 42, -2)]) [(4, 46, -1)]))))) (selL7 (Nat.ble i 71)
    (selL7 (Nat.ble i 59) (selL7 (Nat.ble i 53) (selL7 (Nat.ble i 50) (selL7 (Nat.ble i 49) (selL7
    (Nat.ble i 48) [(0, 55, 2)] [(4, 48, 0)]) [(2, 6, -1), (2, 20, 1), (2, 24, 1), (2, 28, 1), (2,
    36, 1), (2, 38, -1), (2, 52, 1), (4, 10, 0), (4, 11, 1), (4, 12, 0), (4, 14, -1), (4, 42, 0),
    (4, 43, 1), (4, 44, -2), (4, 50, 0), (4, 51, 1), (4, 58, 0), (5, 19, 0), (5, 35, 0)]) (selL7
    (Nat.ble i 52) (selL7 (Nat.ble i 51) [(4, 50, -1)] [(4, 58, 1)]) [(4, 52, 0)])) (selL7 (Nat.ble
    i 56) (selL7 (Nat.ble i 55) (selL7 (Nat.ble i 54) [(4, 50, -1)] [(4, 54, -1)]) [(0, 63, 3)])
    (selL7 (Nat.ble i 58) (selL7 (Nat.ble i 57) [(4, 56, 0)] [(4, 42, -2)]) [(4, 58, -1)]))) (selL7
    (Nat.ble i 65) (selL7 (Nat.ble i 62) (selL7 (Nat.ble i 61) (selL7 (Nat.ble i 60) [(0, 6, -1),
    (0, 7, -2), (0, 21, -1), (0, 25, -1), (0, 29, -1), (0, 37, -1), (0, 38, -1), (0, 39, -2), (0,
    53, -1), (0, 54, -3), (2, 20, -1), (2, 24, -1), (2, 36, -1), (2, 52, -1), (3, 9, -2), (3, 41,
    -2), (3, 49, -2), (4, 10, 0), (4, 12, 0), (4, 14, 0), (4, 19, -2), (4, 35, -2), (4, 42, 0), (4,
    44, -2), (4, 46, 0), (4, 50, 0), (4, 58, 0), (5, 19, 0), (5, 27, -2), (5, 35, 0), (5, 51, 0)]
    [(4, 60, 0)]) [(4, 58, -2)]) (selL7 (Nat.ble i 64) (selL7 (Nat.ble i 63) [(4, 62, -1)] [(2, 1,
    0)]) [(4, 10, 0)])) (selL7 (Nat.ble i 68) (selL7 (Nat.ble i 67) (selL7 (Nat.ble i 66) [(2, 3,
    1)] [(0, 1, -1)]) [(2, 5, 0)]) (selL7 (Nat.ble i 70) (selL7 (Nat.ble i 69) [(3, 41, 1)] [(2, 7,
    1)]) [(0, 5, -2)])))) (selL7 (Nat.ble i 83) (selL7 (Nat.ble i 77) (selL7 (Nat.ble i 74) (selL7
    (Nat.ble i 73) (selL7 (Nat.ble i 72) [(2, 9, 0)] [(0, 21, 0)]) [(2, 11, 1)]) (selL7 (Nat.ble i
    76) (selL7 (Nat.ble i 75) [(0, 9, -1)] [(2, 13, 0)]) [(0, 5, -1)])) (selL7 (Nat.ble i 80) (selL7
    (Nat.ble i 79) (selL7 (Nat.ble i 78) [(2, 15, 1)] [(0, 13, -2)]) [(2, 17, 0)]) (selL7 (Nat.ble i
    82) (selL7 (Nat.ble i 81) [(4, 26, 1)] [(2, 19, 1)]) [(0, 17, -1)]))) (selL7 (Nat.ble i 89)
    (selL7 (Nat.ble i 86) (selL7 (Nat.ble i 85) (selL7 (Nat.ble i 84) [(2, 21, 0)] [(0, 6, 2), (0,
    21, 2), (0, 25, 2), (0, 29, 2), (0, 37, 2), (0, 38, 2), (0, 53, 2), (0, 54, 0)]) [(2, 23, 1)])
    (selL7 (Nat.ble i 88) (selL7 (Nat.ble i 87) [(0, 21, -2)] [(2, 25, 0)]) [(4, 10, 1), (4, 12, 1),
    (4, 42, 1), (4, 44, -1), (4, 50, 1), (4, 58, 1)])) (selL7 (Nat.ble i 92) (selL7 (Nat.ble i 91)
    (selL7 (Nat.ble i 90) [(2, 27, 1)] [(0, 25, -1)]) [(2, 29, 0)]) (selL7 (Nat.ble i 94) (selL7
    (Nat.ble i 93) [(0, 21, -2)] [(2, 31, 1)]) [(0, 29, -2)])))))) (selL7 (Nat.ble i 143) (selL7
    (Nat.ble i 119) (selL7 (Nat.ble i 107) (selL7 (Nat.ble i 101) (selL7 (Nat.ble i 98) (selL7
    (Nat.ble i 97) (selL7 (Nat.ble i 96) [(2, 33, 0)] [(4, 42, 0)]) [(2, 35, 1)]) (selL7 (Nat.ble i
    100) (selL7 (Nat.ble i 99) [(0, 33, -1)] [(2, 37, 0)]) [(0, 6, 0), (0, 21, 1), (0, 23, 2), (0,
    25, 0), (0, 29, -1), (0, 37, 0), (0, 38, 0), (0, 39, 2), (0, 53, 0), (3, 9, 1), (3, 13, -1), (3,
    41, 1), (3, 49, 1), (3, 57, 1)])) (selL7 (Nat.ble i 104) (selL7 (Nat.ble i 103) (selL7 (Nat.ble
    i 102) [(2, 39, 1)] [(0, 37, -2)]) [(2, 41, 0)]) (selL7 (Nat.ble i 106) (selL7 (Nat.ble i 105)
    [(0, 53, 1)] [(2, 43, 1)]) [(0, 41, -1)]))) (selL7 (Nat.ble i 113) (selL7 (Nat.ble i 110) (selL7
    (Nat.ble i 109) (selL7 (Nat.ble i 108) [(2, 45, 0)] [(0, 37, -1)]) [(2, 47, 1)]) (selL7 (Nat.ble
    i 112) (selL7 (Nat.ble i 111) [(0, 45, -2)] [(2, 49, 0)]) [(4, 58, 1)])) (selL7 (Nat.ble i 116)
    (selL7 (Nat.ble i 115) (selL7 (Nat.ble i 114) [(2, 51, 1)] [(0, 49, -1)]) [(2, 53, 0)]) (selL7
    (Nat.ble i 118) (selL7 (Nat.ble i 117) [(0, 21, -1)] [(2, 55, 1)]) [(0, 53, -2)])))) (selL7
    (Nat.ble i 131) (selL7 (Nat.ble i 125) (selL7 (Nat.ble i 122) (selL7 (Nat.ble i 121) (selL7
    (Nat.ble i 120) [(2, 57, 0)] [(0, 6, 0), (0, 7, -1), (0, 21, 0), (0, 25, 0), (0, 29, 0), (0, 37,
    0), (0, 38, 0), (0, 39, -1), (0, 53, 0), (0, 54, -2), (2, 20, 0), (2, 24, 0), (2, 36, 0), (2,
    52, 0), (3, 9, -1), (3, 41, -1), (3, 49, -1), (4, 10, 1), (4, 12, 1), (4, 14, 1), (4, 19, -1),
    (4, 35, -1), (4, 42, 1), (4, 44, -1), (4, 46, 1), (4, 50, 1), (4, 58, 1), (5, 19, 1), (5, 27,
    -1), (5, 35, 1), (5, 51, 1)]) [(2, 59, 1)]) (selL7 (Nat.ble i 124) (selL7 (Nat.ble i 123) [(0,
    57, -1)] [(2, 61, 0)]) [(0, 53, -2)])) (selL7 (Nat.ble i 128) (selL7 (Nat.ble i 127) (selL7
    (Nat.ble i 126) [(2, 63, 1)] [(0, 61, -2)]) [(3, 1, 0)]) (selL7 (Nat.ble i 130) (selL7 (Nat.ble
    i 129) [(4, 3, 1)] [(3, 3, 1)]) [(0, 7, 1)]))) (selL7 (Nat.ble i 137) (selL7 (Nat.ble i 134)
    (selL7 (Nat.ble i 133) (selL7 (Nat.ble i 132) [(3, 5, 0)] [(4, 7, 2)]) [(3, 7, 1)]) (selL7
    (Nat.ble i 136) (selL7 (Nat.ble i 135) [(4, 10, -2)] [(3, 9, 0)]) [(4, 11, 1)])) (selL7 (Nat.ble
    i 140) (selL7 (Nat.ble i 139) (selL7 (Nat.ble i 138) [(3, 11, 1)] [(0, 15, 2)]) [(3, 13, 0)])
    (selL7 (Nat.ble i 142) (selL7 (Nat.ble i 141) [(4, 15, 2)] [(3, 15, 1)]) [(0, 21, -3)])))))
    (selL7 (Nat.ble i 167) (selL7 (Nat.ble i 155) (selL7 (Nat.ble i 149) (selL7 (Nat.ble i 146)
    (selL7 (Nat.ble i 145) (selL7 (Nat.ble i 144) [(3, 17, 0)] [(4, 19, 1)]) [(3, 19, 1)]) (selL7
    (Nat.ble i 148) (selL7 (Nat.ble i 147) [(0, 23, 1)] [(3, 21, 0)]) [(4, 23, 2)])) (selL7 (Nat.ble
    i 152) (selL7 (Nat.ble i 151) (selL7 (Nat.ble i 150) [(3, 23, 1)] [(4, 26, -1)]) [(3, 25, 0)])
    (selL7 (Nat.ble i 154) (selL7 (Nat.ble i 153) [(4, 27, 1)] [(3, 27, 1)]) [(0, 31, 2)]))) (selL7
    (Nat.ble i 161) (selL7 (Nat.ble i 158) (selL7 (Nat.ble i 157) (selL7 (Nat.ble i 156) [(3, 29,
    0)] [(4, 31, 2)]) [(3, 31, 1)]) (selL7 (Nat.ble i 160) (selL7 (Nat.ble i 159) [(4, 10, -2), (4,
    12, -2), (4, 42, -2), (4, 44, -4), (4, 50, -2), (4, 58, -2)] [(3, 33, 0)]) [(4, 35, 1)])) (selL7
    (Nat.ble i 164) (selL7 (Nat.ble i 163) (selL7 (Nat.ble i 162) [(3, 35, 1)] [(0, 39, 1)]) [(3,
    37, 0)]) (selL7 (Nat.ble i 166) (selL7 (Nat.ble i 165) [(4, 39, 2)] [(3, 39, 1)]) [(4, 42,
    -2)])))) (selL7 (Nat.ble i 179) (selL7 (Nat.ble i 173) (selL7 (Nat.ble i 170) (selL7 (Nat.ble i
    169) (selL7 (Nat.ble i 168) [(3, 41, 0)] [(4, 43, 1)]) [(3, 43, 1)]) (selL7 (Nat.ble i 172)
    (selL7 (Nat.ble i 171) [(0, 47, 2)] [(3, 45, 0)]) [(4, 47, 2)])) (selL7 (Nat.ble i 176) (selL7
    (Nat.ble i 175) (selL7 (Nat.ble i 174) [(3, 47, 1)] [(0, 53, -2)]) [(3, 49, 0)]) (selL7 (Nat.ble
    i 178) (selL7 (Nat.ble i 177) [(4, 51, 1)] [(3, 51, 1)]) [(0, 55, 1)]))) (selL7 (Nat.ble i 185)
    (selL7 (Nat.ble i 182) (selL7 (Nat.ble i 181) (selL7 (Nat.ble i 180) [(3, 53, 0)] [(4, 55, 2)])
    [(3, 55, 1)]) (selL7 (Nat.ble i 184) (selL7 (Nat.ble i 183) [(4, 58, -1)] [(3, 57, 0)]) [(4, 59,
    1)])) (selL7 (Nat.ble i 188) (selL7 (Nat.ble i 187) (selL7 (Nat.ble i 186) [(3, 59, 1)] [(0, 63,
    2)]) [(3, 61, 0)]) (selL7 (Nat.ble i 190) (selL7 (Nat.ble i 189) [(4, 63, 2)] [(3, 63, 1)]) [(0,
    6, -3), (0, 7, -4), (0, 21, -3), (0, 25, -3), (0, 29, -3), (0, 37, -3), (0, 38, -3), (0, 39,
    -4), (0, 53, -3), (0, 54, -5), (2, 20, -3), (2, 24, -3), (2, 36, -3), (2, 52, -3), (3, 9, -4),
    (3, 41, -4), (3, 49, -4), (4, 10, -2), (4, 12, -2), (4, 14, -2), (4, 19, -4), (4, 35, -4), (4,
    42, -2), (4, 44, -4), (4, 46, -2), (4, 50, -2), (4, 58, -2), (5, 19, -2), (5, 27, -4), (5, 35,
    -2), (5, 51, -2)]))))))) (selL7 (Nat.ble i 287) (selL7 (Nat.ble i 239) (selL7 (Nat.ble i 215)
    (selL7 (Nat.ble i 203) (selL7 (Nat.ble i 197) (selL7 (Nat.ble i 194) (selL7 (Nat.ble i 193)
    (selL7 (Nat.ble i 192) [(4, 1, 0)] [(5, 1, 0)]) [(4, 3, 1)]) (selL7 (Nat.ble i 196) (selL7
    (Nat.ble i 195) [(5, 3, 0)] [(4, 5, 0)]) [(5, 5, 0)])) (selL7 (Nat.ble i 200) (selL7 (Nat.ble i
    199) (selL7 (Nat.ble i 198) [(4, 7, 1)] [(5, 7, 0)]) [(4, 9, 0)]) (selL7 (Nat.ble i 202) (selL7
    (Nat.ble i 201) [(5, 9, 0)] [(4, 11, 1)]) [(5, 11, 0)]))) (selL7 (Nat.ble i 209) (selL7 (Nat.ble
    i 206) (selL7 (Nat.ble i 205) (selL7 (Nat.ble i 204) [(4, 13, 0)] [(5, 13, 0)]) [(4, 15, 1)])
    (selL7 (Nat.ble i 208) (selL7 (Nat.ble i 207) [(5, 15, 0)] [(4, 17, 0)]) [(5, 17, 0)])) (selL7
    (Nat.ble i 212) (selL7 (Nat.ble i 211) (selL7 (Nat.ble i 210) [(4, 19, 1)] [(5, 19, 0)]) [(4,
    21, 0)]) (selL7 (Nat.ble i 214) (selL7 (Nat.ble i 213) [(5, 21, 0)] [(4, 23, 1)]) [(5, 23,
    0)])))) (selL7 (Nat.ble i 227) (selL7 (Nat.ble i 221) (selL7 (Nat.ble i 218) (selL7 (Nat.ble i
    217) (selL7 (Nat.ble i 216) [(4, 25, 0)] [(5, 25, 0)]) [(4, 27, 1)]) (selL7 (Nat.ble i 220)
    (selL7 (Nat.ble i 219) [(5, 27, 0)] [(4, 29, 0)]) [(5, 29, 0)])) (selL7 (Nat.ble i 224) (selL7
    (Nat.ble i 223) (selL7 (Nat.ble i 222) [(4, 31, 1)] [(5, 31, 0)]) [(4, 33, 0)]) (selL7 (Nat.ble
    i 226) (selL7 (Nat.ble i 225) [(5, 33, 0)] [(4, 35, 1)]) [(5, 35, 0)]))) (selL7 (Nat.ble i 233)
    (selL7 (Nat.ble i 230) (selL7 (Nat.ble i 229) (selL7 (Nat.ble i 228) [(4, 37, 0)] [(5, 37, 0)])
    [(4, 39, 1)]) (selL7 (Nat.ble i 232) (selL7 (Nat.ble i 231) [(5, 39, 0)] [(4, 41, 0)]) [(5, 41,
    0)])) (selL7 (Nat.ble i 236) (selL7 (Nat.ble i 235) (selL7 (Nat.ble i 234) [(4, 43, 1)] [(5, 43,
    0)]) [(4, 45, 0)]) (selL7 (Nat.ble i 238) (selL7 (Nat.ble i 237) [(5, 45, 0)] [(4, 47, 1)]) [(5,
    47, 0)]))))) (selL7 (Nat.ble i 263) (selL7 (Nat.ble i 251) (selL7 (Nat.ble i 245) (selL7
    (Nat.ble i 242) (selL7 (Nat.ble i 241) (selL7 (Nat.ble i 240) [(4, 49, 0)] [(5, 49, 0)]) [(4,
    51, 1)]) (selL7 (Nat.ble i 244) (selL7 (Nat.ble i 243) [(5, 51, 0)] [(4, 53, 0)]) [(5, 53, 0)]))
    (selL7 (Nat.ble i 248) (selL7 (Nat.ble i 247) (selL7 (Nat.ble i 246) [(4, 55, 1)] [(5, 55, 0)])
    [(4, 57, 0)]) (selL7 (Nat.ble i 250) (selL7 (Nat.ble i 249) [(5, 57, 0)] [(4, 59, 1)]) [(5, 59,
    0)]))) (selL7 (Nat.ble i 257) (selL7 (Nat.ble i 254) (selL7 (Nat.ble i 253) (selL7 (Nat.ble i
    252) [(4, 61, 0)] [(5, 61, 0)]) [(4, 63, 1)]) (selL7 (Nat.ble i 256) (selL7 (Nat.ble i 255) [(5,
    63, 0)] [(0, 1, 0)]) [(2, 0, 0)])) (selL7 (Nat.ble i 260) (selL7 (Nat.ble i 259) (selL7 (Nat.ble
    i 258) [(0, 3, 1)] [(2, 2, -1)]) [(0, 5, 0)]) (selL7 (Nat.ble i 262) (selL7 (Nat.ble i 261) [(2,
    4, 0)] [(0, 7, 1)]) [(2, 6, -1)])))) (selL7 (Nat.ble i 275) (selL7 (Nat.ble i 269) (selL7
    (Nat.ble i 266) (selL7 (Nat.ble i 265) (selL7 (Nat.ble i 264) [(0, 9, 0)] [(2, 8, 0)]) [(0, 11,
    1)]) (selL7 (Nat.ble i 268) (selL7 (Nat.ble i 267) [(2, 10, -1)] [(0, 13, 0)]) [(2, 12, 0)]))
    (selL7 (Nat.ble i 272) (selL7 (Nat.ble i 271) (selL7 (Nat.ble i 270) [(0, 15, 1)] [(2, 14, -1)])
    [(0, 17, 0)]) (selL7 (Nat.ble i 274) (selL7 (Nat.ble i 273) [(2, 16, 0)] [(0, 19, 1)]) [(2, 18,
    -1)]))) (selL7 (Nat.ble i 281) (selL7 (Nat.ble i 278) (selL7 (Nat.ble i 277) (selL7 (Nat.ble i
    276) [(0, 21, 0)] [(2, 20, 0)]) [(0, 23, 1)]) (selL7 (Nat.ble i 280) (selL7 (Nat.ble i 279) [(2,
    22, -1)] [(0, 25, 0)]) [(2, 24, 0)])) (selL7 (Nat.ble i 284) (selL7 (Nat.ble i 283) (selL7
    (Nat.ble i 282) [(0, 27, 1)] [(2, 26, -1)]) [(0, 29, 0)]) (selL7 (Nat.ble i 286) (selL7 (Nat.ble
    i 285) [(2, 28, 0)] [(0, 31, 1)]) [(2, 30, -1)])))))) (selL7 (Nat.ble i 335) (selL7 (Nat.ble i
    311) (selL7 (Nat.ble i 299) (selL7 (Nat.ble i 293) (selL7 (Nat.ble i 290) (selL7 (Nat.ble i 289)
    (selL7 (Nat.ble i 288) [(0, 33, 0)] [(2, 32, 0)]) [(0, 35, 1)]) (selL7 (Nat.ble i 292) (selL7
    (Nat.ble i 291) [(2, 34, -1)] [(0, 37, 0)]) [(2, 36, 0)])) (selL7 (Nat.ble i 296) (selL7
    (Nat.ble i 295) (selL7 (Nat.ble i 294) [(0, 39, 1)] [(2, 38, -1)]) [(0, 41, 0)]) (selL7 (Nat.ble
    i 298) (selL7 (Nat.ble i 297) [(2, 40, 0)] [(0, 43, 1)]) [(2, 42, -1)]))) (selL7 (Nat.ble i 305)
    (selL7 (Nat.ble i 302) (selL7 (Nat.ble i 301) (selL7 (Nat.ble i 300) [(0, 45, 0)] [(2, 44, 0)])
    [(0, 47, 1)]) (selL7 (Nat.ble i 304) (selL7 (Nat.ble i 303) [(2, 46, -1)] [(0, 49, 0)]) [(2, 48,
    0)])) (selL7 (Nat.ble i 308) (selL7 (Nat.ble i 307) (selL7 (Nat.ble i 306) [(0, 51, 1)] [(2, 50,
    -1)]) [(0, 53, 0)]) (selL7 (Nat.ble i 310) (selL7 (Nat.ble i 309) [(2, 52, 0)] [(0, 55, 1)])
    [(2, 54, -1)])))) (selL7 (Nat.ble i 323) (selL7 (Nat.ble i 317) (selL7 (Nat.ble i 314) (selL7
    (Nat.ble i 313) (selL7 (Nat.ble i 312) [(0, 57, 0)] [(2, 56, 0)]) [(0, 59, 1)]) (selL7 (Nat.ble
    i 316) (selL7 (Nat.ble i 315) [(2, 58, -1)] [(0, 61, 0)]) [(2, 60, 0)])) (selL7 (Nat.ble i 320)
    (selL7 (Nat.ble i 319) (selL7 (Nat.ble i 318) [(0, 63, 1)] [(2, 62, -1)]) [(0, 0, 0)]) (selL7
    (Nat.ble i 322) (selL7 (Nat.ble i 321) [] [(0, 2, 0)]) []))) (selL7 (Nat.ble i 329) (selL7
    (Nat.ble i 326) (selL7 (Nat.ble i 325) (selL7 (Nat.ble i 324) [(0, 4, 0)] []) [(0, 6, 0)])
    (selL7 (Nat.ble i 328) (selL7 (Nat.ble i 327) [] [(0, 8, 0)]) [])) (selL7 (Nat.ble i 332) (selL7
    (Nat.ble i 331) (selL7 (Nat.ble i 330) [(0, 10, 0)] []) [(0, 12, 0)]) (selL7 (Nat.ble i 334)
    (selL7 (Nat.ble i 333) [] [(0, 14, 0)]) []))))) (selL7 (Nat.ble i 359) (selL7 (Nat.ble i 347)
    (selL7 (Nat.ble i 341) (selL7 (Nat.ble i 338) (selL7 (Nat.ble i 337) (selL7 (Nat.ble i 336) [(0,
    16, 0)] []) [(0, 18, 0)]) (selL7 (Nat.ble i 340) (selL7 (Nat.ble i 339) [] [(0, 20, 0)]) []))
    (selL7 (Nat.ble i 344) (selL7 (Nat.ble i 343) (selL7 (Nat.ble i 342) [(0, 22, 0)] []) [(0, 24,
    0)]) (selL7 (Nat.ble i 346) (selL7 (Nat.ble i 345) [] [(0, 26, 0)]) []))) (selL7 (Nat.ble i 353)
    (selL7 (Nat.ble i 350) (selL7 (Nat.ble i 349) (selL7 (Nat.ble i 348) [(0, 28, 0)] []) [(0, 30,
    0)]) (selL7 (Nat.ble i 352) (selL7 (Nat.ble i 351) [] [(0, 32, 0)]) [])) (selL7 (Nat.ble i 356)
    (selL7 (Nat.ble i 355) (selL7 (Nat.ble i 354) [(0, 34, 0)] []) [(0, 36, 0)]) (selL7 (Nat.ble i
    358) (selL7 (Nat.ble i 357) [] [(0, 38, 0)]) [])))) (selL7 (Nat.ble i 371) (selL7 (Nat.ble i
    365) (selL7 (Nat.ble i 362) (selL7 (Nat.ble i 361) (selL7 (Nat.ble i 360) [(0, 40, 0)] []) [(0,
    42, 0)]) (selL7 (Nat.ble i 364) (selL7 (Nat.ble i 363) [] [(0, 44, 0)]) [])) (selL7 (Nat.ble i
    368) (selL7 (Nat.ble i 367) (selL7 (Nat.ble i 366) [(0, 46, 0)] []) [(0, 48, 0)]) (selL7
    (Nat.ble i 370) (selL7 (Nat.ble i 369) [] [(0, 50, 0)]) []))) (selL7 (Nat.ble i 377) (selL7
    (Nat.ble i 374) (selL7 (Nat.ble i 373) (selL7 (Nat.ble i 372) [(0, 52, 0)] []) [(0, 54, 0)])
    (selL7 (Nat.ble i 376) (selL7 (Nat.ble i 375) [] [(0, 56, 0)]) [])) (selL7 (Nat.ble i 380)
    (selL7 (Nat.ble i 379) (selL7 (Nat.ble i 378) [(0, 58, 0)] []) [(0, 60, 0)]) (selL7 (Nat.ble i
    382) (selL7 (Nat.ble i 381) [] [(0, 62, 0)]) []))))))))

private noncomputable def u7Val (q : Fin 6) (b0 : Fin 2) (rm : Fin 64) (q' : Fin 6) (mo' : Fin 64)
  : Option ℤ :=
  lookupMax64 (spec7List (idx7 q b0 rm)) q' mo'

private noncomputable def u6Val (q : Fin 6) (m6 : Fin 64) (q' : Fin 6) (mo' : Fin 64) : Option ℤ :=
  lookupMax64 (spec6List (idx6 q m6)) q' mo'

private noncomputable def checkSpec7Sub6Q (q : Fin 6) : Bool :=
  (List.finRange 2).all fun b0 =>
  (List.finRange 64).all fun rm =>
    let m6 := join6 b0 rm
    (spec7List (idx7 q b0 rm)).all fun (qo, mo, v7) =>
      match u6Val q m6 qo mo with
      | some v6 => decide (v7 ≤ v6)
      | none => false

private theorem checkSpec7Sub6_0 : checkSpec7Sub6Q 0 = true := by decide +kernel
private theorem checkSpec7Sub6_1 : checkSpec7Sub6Q 1 = true := by decide +kernel
private theorem checkSpec7Sub6_2 : checkSpec7Sub6Q 2 = true := by decide +kernel
private theorem checkSpec7Sub6_3 : checkSpec7Sub6Q 3 = true := by decide +kernel
private theorem checkSpec7Sub6_4 : checkSpec7Sub6Q 4 = true := by decide +kernel
private theorem checkSpec7Sub6_5 : checkSpec7Sub6Q 5 = true := by decide +kernel

private theorem checkSpec7Sub6_ok (q : Fin 6) : checkSpec7Sub6Q q = true := by
  f6 q
  · exact checkSpec7Sub6_0
  · exact checkSpec7Sub6_1
  · exact checkSpec7Sub6_2
  · exact checkSpec7Sub6_3
  · exact checkSpec7Sub6_4
  · exact checkSpec7Sub6_5

private theorem u7_le_u6 {q : Fin 6} {b0 : Fin 2} {rm : Fin 64} {qo : Fin 6} {mo : Fin 64} {v7 : ℤ}
    (h : u7Val q b0 rm qo mo = some v7) :
    ∃ v6 : ℤ, u6Val q (join6 b0 rm) qo mo = some v6 ∧ v7 ≤ v6 := by
  have hc := checkSpec7Sub6_ok q
  simp only [checkSpec7Sub6Q, List.all_eq_true] at hc
  have hm := hc b0 (List.mem_finRange b0) rm (List.mem_finRange rm) (qo, mo, v7) (lookupMax64_mem h)
  cases hu : u6Val q (join6 b0 rm) qo mo with
  | none => rw [hu] at hm; exact Bool.noConfusion hm
  | some v6 => rw [hu] at hm; exact ⟨v6, rfl, of_decide_eq_true hm⟩

private noncomputable def checkU7ClosedQ (q : Fin 6) : Bool :=
  (List.finRange 2).all fun b0 =>
  (List.finRange 64).all fun rm =>
    match cm q b0 with
    | none => true
    | some (none, _) => true
    | some (some q', Stmt.write w Dir.left) =>
      match u7Val q b0 rm q' (join6 w rm) with
      | some v => decide (fn2 w rm - fn2 b0 rm ≤ v)
      | none => false
    | some (some q₁, Stmt.write w Dir.right) =>
      (spec6List (idx6 q₁ rm)).all fun (q₂, rm₂, d1) =>
        (spec7List (idx7 q₂ w rm₂)).all fun (qo, mo, d2) =>
          match u7Val q b0 rm qo mo with
          | some v => decide (fn2 w rm₂ - fn2 b0 rm + d1 + d2 ≤ v)
          | none => false

private theorem checkU7Closed_0 : checkU7ClosedQ 0 = true := by decide +kernel
private theorem checkU7Closed_1 : checkU7ClosedQ 1 = true := by decide +kernel
private theorem checkU7Closed_2 : checkU7ClosedQ 2 = true := by decide +kernel
private theorem checkU7Closed_3 : checkU7ClosedQ 3 = true := by decide +kernel
private theorem checkU7Closed_4 : checkU7ClosedQ 4 = true := by decide +kernel
private theorem checkU7Closed_5 : checkU7ClosedQ 5 = true := by decide +kernel

private theorem checkU7Closed_ok (q : Fin 6) : checkU7ClosedQ q = true := by
  f6 q
  · exact checkU7Closed_0
  · exact checkU7Closed_1
  · exact checkU7Closed_2
  · exact checkU7Closed_3
  · exact checkU7Closed_4
  · exact checkU7Closed_5

private theorem ExitL.spec7_and_c11 {n q r q' r'} (h : ExitL n q r q' r') :
    ∃ u : ℤ, u7Val q r.head (pfx6 r.tail) q' (pfx6 r') = some u ∧
      (c11 r' : ℤ) - (c11 r : ℤ) ≤ u := by
  induction h with
  | @base q q' w r htr =>
    have hc := checkU7Closed_ok q
    simp only [checkU7ClosedQ, List.all_eq_true] at hc
    have hq := hc r.head (List.mem_finRange _) (pfx6 r.tail) (List.mem_finRange _)
    rw [htr] at hq
    dsimp only at hq
    cases hu : u7Val q r.head (pfx6 r.tail) q' (join6 w (pfx6 r.tail)) with
    | none => rw [hu] at hq; exact Bool.noConfusion hq
    | some v =>
      rw [hu] at hq
      have hle : fn2 w (pfx6 r.tail) - fn2 r.head (pfx6 r.tail) ≤ v := of_decide_eq_true hq
      refine ⟨v, ?_, ?_⟩
      · rwa [pfx6_cons]
      · have h1 := c11_cons w r.tail
        have h2 := c11_cons r.head r.tail
        rw [Turing.ListBlank.cons_head_tail] at h2
        omega
  | @bounce n₁ n₂ q q₁ q₂ q' w r r₁ r' htr h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u1, hu1, hc1⟩ := ih₁
    obtain ⟨v1, hv1, hle1⟩ := u7_le_u6 hu1
    have hpfx1 : join6 r.tail.head (pfx6 r.tail.tail) = pfx6 r.tail := (pfx6_eq_join6 r.tail).symm
    rw [hpfx1] at hv1
    obtain ⟨u2, hu2, hc2⟩ := ih₂
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hu2
    have hc := checkU7Closed_ok q
    simp only [checkU7ClosedQ, List.all_eq_true] at hc
    have hq := hc r.head (List.mem_finRange _) (pfx6 r.tail) (List.mem_finRange _)
    rw [htr] at hq
    dsimp only at hq
    simp only [List.all_eq_true] at hq
    have hb := hq (q₂, pfx6 r₁, v1) (lookupMax64_mem hv1) (q', pfx6 r', u2) (lookupMax64_mem hu2)
    dsimp only at hb
    cases hu : u7Val q r.head (pfx6 r.tail) q' (pfx6 r') with
    | none => rw [hu] at hb; exact Bool.noConfusion hb
    | some v =>
      rw [hu] at hb
      dsimp only at hb
      have hle : fn2 w (pfx6 r₁) - fn2 r.head (pfx6 r.tail) + v1 + u2 ≤ v := of_decide_eq_true hb
      have hcr : (c11 r : ℤ) = fn2 r.head (pfx6 r.tail) + (c11 r.tail : ℤ) := by
        have hx := c11_cons r.head r.tail; rwa [Turing.ListBlank.cons_head_tail] at hx
      have hcw : (c11 (w >> r₁) : ℤ) = fn2 w (pfx6 r₁) + (c11 r₁ : ℤ) := c11_cons w r₁
      exact ⟨v, rfl, by omega⟩

private theorem ExitL.spec6_and_c11 {n q r q' r'} (h : ExitL n q r q' r') :
    ∃ u : ℤ, u6Val q (pfx6 r) q' (pfx6 r') = some u ∧
      (c11 r' : ℤ) - (c11 r : ℤ) ≤ u := by
  obtain ⟨v7, hv7, hle⟩ := h.spec7_and_c11
  obtain ⟨v6, hv6, h76⟩ := u7_le_u6 hv7
  rw [← pfx6_eq_join6] at hv6
  exact ⟨v6, hv6, by omega⟩

-- Unified result type for recursive local & unbounded simulations
private inductive BoxRes where
  | timeout
  | halt
  | exit (n : ℕ) (q : Fin 6) (out : List (Fin 2))

private def simBoxL : ℕ → Fin 6 → List (Fin 2) → BoxRes
  | 0, _, _ => .timeout
  | _ + 1, _, [] => .timeout
  | fuel + 1, q, a :: rest =>
    match cm q a with
    | none => .halt
    | some (none, _) => .timeout
    | some (some q₁, Stmt.write w Dir.left) => .exit 1 q₁ (w :: rest)
    | some (some q₁, Stmt.write w Dir.right) =>
      match simBoxL fuel q₁ rest with
      | .timeout => .timeout
      | .halt => .halt
      | .exit n₁ q₂ r₁ =>
        match simBoxL fuel q₂ (w :: r₁) with
        | .timeout => .timeout
        | .halt => .halt
        | .exit n₂ q' r' => .exit (1 + n₁ + n₂) q' r'

private theorem simBoxL_sound (fuel : ℕ) (q : Fin 6) (xs : List (Fin 2)) (t : zB) :
    match simBoxL fuel q xs with
    | .timeout => True
    | .halt => HaltsGe0 q (xs +> t)
    | .exit n q' out => out.length = xs.length ∧ ExitL n q (xs +> t) q' (out +> t) := by
  induction fuel generalizing q xs with
  | zero => trivial
  | succ fuel ih =>
    cases xs with
    | nil => trivial
    | cons a rest =>
      dsimp only [simBoxL]
      cases htr : cm q a with
      | none =>
        dsimp only
        exact HaltsGe0.of_none (by simp [Turing.ListBlank.head_cons, htr])
      | some val =>
        rcases val with ⟨mq, st⟩
        cases mq with
        | none => exact True.intro
        | some q₁ =>
          rcases st with ⟨w, d⟩
          cases d with
          | left =>
            dsimp only
            refine ⟨rfl, ?_⟩
            have htr' : cm q (a >> (rest +> t)).head = some (some q₁, Stmt.write w Dir.left) := by
              simpa [Turing.ListBlank.head_cons] using htr
            simpa [listblank_append_cons, Turing.ListBlank.tail_cons] using ExitL.base htr'
          | right =>
            dsimp only
            have htr' : cm q (a >> (rest +> t)).head = some (some q₁, Stmt.write w Dir.right) := by
              simpa [Turing.ListBlank.head_cons] using htr
            have h1 := ih q₁ rest
            cases hs1 : simBoxL fuel q₁ rest with
            | timeout => exact True.intro
            | halt =>
              rw [hs1] at h1; dsimp only at h1 ⊢
              exact HaltsGe0.of_stepR htr' (by simpa [Turing.ListBlank.tail_cons] using h1)
            | exit n₁ q₂ out1 =>
              rw [hs1] at h1; dsimp only at h1 ⊢
              rcases h1 with ⟨hlen1, hex1⟩
              have h2 := ih q₂ (w :: out1)
              cases hs2 : simBoxL fuel q₂ (w :: out1) with
              | timeout => exact True.intro
              | halt =>
                rw [hs2] at h2; dsimp only at h2 ⊢
                exact HaltsGe0.of_bounce htr' (by simpa [Turing.ListBlank.tail_cons] using hex1)
                  (by simpa [listblank_append_cons] using h2)
              | exit n₂ q' out2 =>
                rw [hs2] at h2; dsimp only at h2 ⊢
                rcases h2 with ⟨hlen2, hex2⟩
                refine ⟨by simp [hlen2, hlen1], ?_⟩
                exact ExitL.bounce htr' (by simpa [Turing.ListBlank.tail_cons] using hex1)
                  (by simpa [listblank_append_cons] using hex2)

private def simExitL : ℕ → Fin 6 → List (Fin 2) → BoxRes
  | 0, _, _ => .timeout
  | fuel + 1, q, r =>
    match cm q (r.headD 0) with
    | none => .halt
    | some (none, _) => .timeout
    | some (some q₁, Stmt.write w Dir.left) => .exit 1 q₁ (w :: r.tail)
    | some (some q₁, Stmt.write w Dir.right) =>
      match simExitL fuel q₁ r.tail with
      | .timeout => .timeout
      | .halt => .halt
      | .exit n₁ q₂ r₁ =>
        match simExitL fuel q₂ (w :: r₁) with
        | .timeout => .timeout
        | .halt => .halt
        | .exit n₂ q' r' => .exit (1 + n₁ + n₂) q' r'

private theorem simExitL_sound (fuel : ℕ) (q : Fin 6) (r : List (Fin 2)) :
    match simExitL fuel q r with
    | .timeout => True
    | .halt => HaltsGe0 q (mkLB r)
    | .exit n q' r' => ExitL n q (mkLB r) q' (mkLB r') := by
  induction fuel generalizing q r with
  | zero => trivial
  | succ fuel ih =>
    have hhd : (mkLB r).head = r.headD 0 := (mkLB_eq_cons_tail r).1
    have htl : (mkLB r).tail = mkLB r.tail := (mkLB_eq_cons_tail r).2
    dsimp only [simExitL]
    cases htr : cm q (r.headD 0) with
    | none =>
      dsimp only
      exact HaltsGe0.of_none (by rw [hhd]; exact htr)
    | some val =>
      rcases val with ⟨mq, st⟩
      cases mq with
      | none => exact True.intro
      | some q₁ =>
        rcases st with ⟨w, d⟩
        cases d with
        | left =>
          dsimp only
          have htr' : cm q (mkLB r).head = some (some q₁, Stmt.write w Dir.left) := by
            rw [hhd]; exact htr
          have hb := ExitL.base htr'
          rw [htl] at hb; exact hb
        | right =>
          dsimp only
          have htr' : cm q (mkLB r).head = some (some q₁, Stmt.write w Dir.right) := by
            rw [hhd]; exact htr
          have h1 := ih q₁ r.tail
          cases hs1 : simExitL fuel q₁ r.tail with
          | timeout => exact True.intro
          | halt =>
            rw [hs1] at h1; dsimp only at h1 ⊢
            exact HaltsGe0.of_stepR htr' (by rw [htl]; exact h1)
          | exit n₁ q₂ out1 =>
            rw [hs1] at h1; dsimp only at h1 ⊢
            have h2 := ih q₂ (w :: out1)
            cases hs2 : simExitL fuel q₂ (w :: out1) with
            | timeout => exact True.intro
            | halt =>
              rw [hs2] at h2; dsimp only at h2 ⊢
              exact HaltsGe0.of_bounce htr' (by rw [htl]; exact h1) h2
            | exit n₂ q' out2 =>
              rw [hs2] at h2; dsimp only at h2 ⊢
              exact ExitL.bounce htr' (by rw [htl]; exact h1) h2

private noncomputable def checkBaseLQ (q : Fin 6) : Bool :=
  (List.finRange 2).all fun b0 =>
  (List.finRange 2).all fun b1 =>
  (List.finRange 2).all fun b2 =>
  (List.finRange 2).all fun b3 =>
  (List.finRange 2).all fun b4 =>
    match simExitL 12 q [b0, b1, b2, b3, b4] with
    | .timeout => false
    | _ => true

private theorem checkBaseL_0 : checkBaseLQ 0 = true := by decide +kernel
private theorem checkBaseL_1 : checkBaseLQ 1 = true := by decide +kernel
private theorem checkBaseL_2 : checkBaseLQ 2 = true := by decide +kernel
private theorem checkBaseL_3 : checkBaseLQ 3 = true := by decide +kernel
private theorem checkBaseL_4 : checkBaseLQ 4 = true := by decide +kernel
private theorem checkBaseL_5 : checkBaseLQ 5 = true := by decide +kernel

private theorem mkLB_pad5 (xs : List (Fin 2)) (h : xs.length ≤ 5) :
    mkLB xs = mkLB [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  · simp [mkLB]
  · simp [mkLB]
  · simp [mkLB]
  · simp [mkLB]
  · simp [mkLB]
  · rfl
  · simp at h

private theorem evalR_base5 (q : Fin 6) (xs : List (Fin 2)) (hlen : xs.length ≤ 5) :
    HaltsGe0 q (mkLB xs) ∨ ∃ n q' r', ExitL n q (mkLB xs) q' r' := by
  rw [mkLB_pad5 xs hlen]
  set p := [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0]
  have hc : checkBaseLQ q = true := by
    f6 q
    · exact checkBaseL_0
    · exact checkBaseL_1
    · exact checkBaseL_2
    · exact checkBaseL_3
    · exact checkBaseL_4
    · exact checkBaseL_5
  simp only [checkBaseLQ, List.all_eq_true] at hc
  have hok := hc (xs.getD 0 0) (List.mem_finRange _) (xs.getD 1 0) (List.mem_finRange _)
    (xs.getD 2 0) (List.mem_finRange _) (xs.getD 3 0) (List.mem_finRange _) (xs.getD 4 0)
      (List.mem_finRange _)
  have hs := simExitL_sound 12 q p
  cases hres : simExitL 12 q p with
  | timeout => rw [hres] at hok; exact Bool.noConfusion hok
  | halt => rw [hres] at hs; exact Or.inl hs
  | exit n q' r' => rw [hres] at hs; exact Or.inr ⟨n, q', mkLB r', hs⟩

private noncomputable def bias7 (i : ℕ) : ℕ :=
  (selN (Nat.ble i 383) (selN (Nat.ble i 191) (selN (Nat.ble i 95) (selN (Nat.ble i 47) (selN
    (Nat.ble i 23) (selN (Nat.ble i 11) (selN (Nat.ble i 5) (selN (Nat.ble i 2) 0 (selN (Nat.ble i
      4) 0 2)) 0) (selN (Nat.ble i 17) (selN (Nat.ble i 14) (selN (Nat.ble i 13) 0 2) 0) (selN
        (Nat.ble i 20) 0 (selN (Nat.ble i 22) (selN (Nat.ble i 21) 2 0) 0)))) (selN (Nat.ble i 35)
          (selN (Nat.ble i 29) (selN (Nat.ble i 26) (selN (Nat.ble i 25) (selN (Nat.ble i 24) 0 2)
            0) 0) (selN (Nat.ble i 32) (selN (Nat.ble i 31) (selN (Nat.ble i 30) 2 0) 0) 0)) (selN
              (Nat.ble i 41) (selN (Nat.ble i 38) (selN (Nat.ble i 37) (selN (Nat.ble i 36) 0 2) 0)
                0) (selN (Nat.ble i 44) 0 (selN (Nat.ble i 46) (selN (Nat.ble i 45) 0 2) 0)))))
                  (selN (Nat.ble i 71) (selN (Nat.ble i 59) (selN (Nat.ble i 53) (selN (Nat.ble i
                    50) 0 (selN (Nat.ble i 52) 0 2)) (selN (Nat.ble i 56) 0 (selN (Nat.ble i 58)
                      (selN (Nat.ble i 57) 2 0) 0))) (selN (Nat.ble i 65) (selN (Nat.ble i 62)
                        (selN (Nat.ble i 61) 0 2) 0) 0)) 0)) 0) (selN (Nat.ble i 287) (selN
                          (Nat.ble i 239) (selN (Nat.ble i 215) (selN (Nat.ble i 203) (selN
                            (Nat.ble i 197) 0 (selN (Nat.ble i 200) 0 (selN (Nat.ble i 202) (selN
                              (Nat.ble i 201) 0 2) 0))) (selN (Nat.ble i 209) (selN (Nat.ble i 206)
                                (selN (Nat.ble i 205) (selN (Nat.ble i 204) 2 0) 0) 0) (selN
    (Nat.ble i 212) (selN (Nat.ble i 211) (selN (Nat.ble i 210) 2 0) 0) 0))) (selN (Nat.ble i 227)
    (selN (Nat.ble i 221) (selN (Nat.ble i 218) 0 (selN (Nat.ble i 220) (selN (Nat.ble i 219) 0 2)
    0)) 0) (selN (Nat.ble i 233) 0 (selN (Nat.ble i 236) (selN (Nat.ble i 235) (selN (Nat.ble i 234)
    2 0) 2) 0)))) (selN (Nat.ble i 263) (selN (Nat.ble i 251) (selN (Nat.ble i 245) (selN (Nat.ble i
    242) (selN (Nat.ble i 241) 0 2) 0) 0) (selN (Nat.ble i 257) (selN (Nat.ble i 254) (selN (Nat.ble
    i 253) (selN (Nat.ble i 252) 2 0) 0) 0) 0)) 0)) 0)) 0)

private noncomputable def rk7 (i : ℕ) : ℕ :=
  (selN (Nat.ble i 383) (selN (Nat.ble i 191) (selN (Nat.ble i 95) (selN (Nat.ble i 47) (selN
    (Nat.ble i 23) (selN (Nat.ble i 11) 0 (selN (Nat.ble i 17) (selN (Nat.ble i 14) (selN (Nat.ble
      i 13) 0 2) 0) 0)) (selN (Nat.ble i 35) (selN (Nat.ble i 29) 0 (selN (Nat.ble i 32) (selN
        (Nat.ble i 31) (selN (Nat.ble i 30) 1 0) 0) 0)) (selN (Nat.ble i 41) 0 (selN (Nat.ble i 44)
          0 (selN (Nat.ble i 46) (selN (Nat.ble i 45) 0 2) 0))))) (selN (Nat.ble i 71) (selN
            (Nat.ble i 59) 0 (selN (Nat.ble i 65) (selN (Nat.ble i 62) (selN (Nat.ble i 61) 0 1) 0)
              0)) 0)) 0) (selN (Nat.ble i 287) (selN (Nat.ble i 239) (selN (Nat.ble i 215) (selN
                (Nat.ble i 203) 0 (selN (Nat.ble i 209) (selN (Nat.ble i 206) (selN (Nat.ble i 205)
                  (selN (Nat.ble i 204) 1 0) 0) 0) 0)) (selN (Nat.ble i 227) 0 (selN (Nat.ble i
                    233) 0 (selN (Nat.ble i 236) (selN (Nat.ble i 235) 0 1) 0)))) 0) (selN (Nat.ble
                      i 335) (selN (Nat.ble i 311) 0 (selN (Nat.ble i 323) 0 (selN (Nat.ble i 329)
                        0 (selN (Nat.ble i 332) 0 (selN (Nat.ble i 334) 0 1))))) (selN (Nat.ble i
                          359) 0 (selN (Nat.ble i 371) (selN (Nat.ble i 365) 0 (selN (Nat.ble i
                            368) (selN (Nat.ble i 367) (selN (Nat.ble i 366) 0 1) 0) 0)) 0))))) 0)

private noncomputable def isLocalL (q : Fin 6) (b0 : Fin 2) (rm : Fin 64) : Bool :=
  match simBoxL 7 q (bits6 b0 rm) with
  | .timeout => false
  | _ => true

private theorem evalR_of_localL {q : Fin 6} {r : zB} (hloc : isLocalL q r.head (pfx6 r.tail) =
  true) :
    HaltsGe0 q r ∨ ∃ n q' r', ExitL n q r q' r' := by
  have hbits : bits6 r.head (pfx6 r.tail) =
      [r.head, r.tail.nth 0, r.tail.nth 1, r.tail.nth 2, r.tail.nth 3, r.tail.nth 4] := by
    have hb := pfx6_bitAt r.tail
    simp only [bits6, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1]
  have hsp : r = bits6 r.head (pfx6 r.tail) +> r.tail.tail.tail.tail.tail.tail := by
    rw [hbits, listblank_append_cons, ← split5_eq r.tail, Turing.ListBlank.cons_head_tail]
  have hs := simBoxL_sound 7 q (bits6 r.head (pfx6 r.tail)) r.tail.tail.tail.tail.tail.tail
  unfold isLocalL at hloc
  cases hres : simBoxL 7 q (bits6 r.head (pfx6 r.tail)) with
  | timeout => rw [hres] at hloc; exact Bool.noConfusion hloc
  | halt => rw [hres] at hs; rw [hsp]; exact Or.inl hs
  | exit n q' out => rw [hres] at hs; rw [hsp]; exact Or.inr ⟨n, q', out +> _, hs.2⟩

private noncomputable def pack5 (out : List (Fin 2)) (b6 : Fin 2) : Fin 64 :=
  ⟨(out.getD 0 0).val + 2 * (out.getD 1 0).val + 4 * (out.getD 2 0).val +
    8 * (out.getD 3 0).val + 16 * (out.getD 4 0).val + 32 * b6.val, by
    have := (out.getD 0 0).isLt; have := (out.getD 1 0).isLt; have := (out.getD 2 0).isLt
    have := (out.getD 3 0).isLt; have := (out.getD 4 0).isLt; have := b6.isLt; omega⟩

private noncomputable def checkRk7AndBias7Q (q : Fin 6) : Bool :=
  (List.finRange 2).all fun b0 =>
  (List.finRange 64).all fun rm =>
    if isLocalL q b0 rm then true
    else
      match cm q b0 with
      | some (some nq, Stmt.write w Dir.right) =>
        match simBoxL 7 nq (bits5 rm) with
        | .halt => true
        | .exit _ q₂ out5 =>
          let b6 := bitAt rm.val 5
          let rm2 := pack5 out5 b6
          let d1 : ℤ := (c11L (out5 ++ [b6]) : ℤ) - (c11L (bits5 rm ++ [b6]) : ℤ)
          if isLocalL q₂ w rm2 then true
          else
            decide (rk7 (idx7 q₂ w rm2) < rk7 (idx7 q b0 rm)) &&
            decide (d1 + fn2 w rm2 - fn2 b0 rm + (bias7 (idx7 q₂ w rm2) : ℤ) ≤ (bias7 (idx7 q b0
              rm) : ℤ))
        | .timeout =>
          let nb0 : Fin 2 := ⟨rm.val % 2, Nat.mod_lt _ (by omega)⟩
          ((List.finRange 2).all fun b7 =>
            let nrm : Fin 64 :=
              ⟨rm.val / 2 + 32 * b7.val, by have := rm.isLt; have := b7.isLt; omega⟩
            if isLocalL nq nb0 nrm then true
            else decide ((bias7 (idx7 nq nb0 nrm) : ℤ) ≤ fn2 b0 rm + (bias7 (idx7 q b0 rm) : ℤ))) &&
          ((spec6List (idx6 nq rm)).all fun (q₂, rm2, d1) =>
            if isLocalL q₂ w rm2 then true
            else decide (d1 + fn2 w rm2 - fn2 b0 rm + (bias7 (idx7 q₂ w rm2) : ℤ) + 1 ≤ (bias7
              (idx7 q b0 rm) : ℤ)))
      | _ => false

private theorem checkRk7AndBias7_0 : checkRk7AndBias7Q 0 = true := by decide +kernel
private theorem checkRk7AndBias7_1 : checkRk7AndBias7Q 1 = true := by decide +kernel
private theorem checkRk7AndBias7_2 : checkRk7AndBias7Q 2 = true := by decide +kernel
private theorem checkRk7AndBias7_3 : checkRk7AndBias7Q 3 = true := by decide +kernel
private theorem checkRk7AndBias7_4 : checkRk7AndBias7Q 4 = true := by decide +kernel
private theorem checkRk7AndBias7_5 : checkRk7AndBias7Q 5 = true := by decide +kernel

private theorem checkRk7AndBias7_ok (q : Fin 6) : checkRk7AndBias7Q q = true := by
  f6 q
  · exact checkRk7AndBias7_0
  · exact checkRk7AndBias7_1
  · exact checkRk7AndBias7_2
  · exact checkRk7AndBias7_3
  · exact checkRk7AndBias7_4
  · exact checkRk7AndBias7_5

private theorem evalR_terminates_aux :
    ∀ (M : ℕ) (L : ℕ) (rk : ℕ) (q : Fin 6) (xs : List (Fin 2)),
      c11 (mkLB xs) + bias7 (idx7 q (mkLB xs).head (pfx6 (mkLB xs).tail)) = M →
      xs.length = L →
      rk7 (idx7 q (mkLB xs).head (pfx6 (mkLB xs).tail)) = rk →
      HaltsGe0 q (mkLB xs) ∨ ∃ n q' r', ExitL n q (mkLB xs) q' r' := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ihM =>
    intro L
    induction L using Nat.strong_induction_on with
    | h L ihL =>
      intro rk
      induction rk using Nat.strong_induction_on with
      | h rk ihRk =>
        intro q xs hM hL hrk
        rcases Nat.lt_or_ge 5 xs.length with hgt5 | hle5
        · -- `xs.length ≥ 6`
          cases hloc : isLocalL q (mkLB xs).head (pfx6 (mkLB xs).tail) with
          | true => exact evalR_of_localL hloc
          | false =>
            rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, tail⟩⟩⟩⟩⟩⟩
            · simp at hgt5
            · simp at hgt5
            · simp at hgt5
            · simp at hgt5
            · simp at hgt5
            · simp at hgt5
            · set rest := b1 :: b2 :: b3 :: b4 :: b5 :: tail
              set xs_full := b0 :: rest
              have hhd : (mkLB xs_full).head = b0 := Turing.ListBlank.head_cons b0 (mkLB rest)
              have htl : (mkLB xs_full).tail = mkLB rest :=
                Turing.ListBlank.tail_cons b0 (mkLB rest)
              set rm := pfx6 (mkLB rest)
              rw [hhd, htl] at hloc hM hrk
              have hM_rm : c11 (mkLB xs_full) + bias7 (idx7 q b0 rm) = M := hM
              have hc := checkRk7AndBias7_ok q
              simp only [checkRk7AndBias7Q, List.all_eq_true] at hc
              have hq := hc b0 (List.mem_finRange _) rm (List.mem_finRange _)
              rw [hloc] at hq
              simp only [Bool.false_eq_true, ↓reduceIte] at hq
              cases htr : cm q b0 with
              | none => rw [htr] at hq; exact Bool.noConfusion hq
              | some val =>
                rcases val with ⟨mq, st⟩
                cases mq with
                | none => rw [htr] at hq; exact Bool.noConfusion hq
                | some nq =>
                  rcases st with ⟨w, d⟩
                  cases d with
                  | left => rw [htr] at hq; exact Bool.noConfusion hq
                  | right =>
                    rw [htr] at hq
                    dsimp only at hq
                    have htr' : cm q (mkLB xs_full).head = some (some nq,
                      Stmt.write w Dir.right) := by
                      rw [hhd]; exact htr
                    have hrest_bits : bits5 rm = [b1, b2, b3, b4, b5] := by
                      have hb := pfx6_bitAt (mkLB rest)
                      dsimp only [bits5, rm]
                      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1]
                      rw [nth0_eq, nth1_eq, nth2_eq, nth3_eq, nth4_eq]
                      simp only [rest, mkLB_cons, Turing.ListBlank.head_cons,
                        Turing.ListBlank.tail_cons]
                    have hrest_eq : mkLB rest = [b1, b2, b3, b4, b5] +> mkLB tail := rfl
                    have hb6_eq : bitAt rm.val 5 = (mkLB tail).head := by
                      have h5 := split5_tail_head (mkLB rest)
                      simpa [rm, rest, mkLB_cons, Turing.ListBlank.tail_cons] using h5.symm
                    cases hs1 : simBoxL 7 nq (bits5 rm) with
                    | halt =>
                      have hsound := simBoxL_sound 7 nq (bits5 rm) (mkLB tail)
                      rw [hs1, hrest_bits, ← hrest_eq] at hsound
                      exact Or.inl (HaltsGe0.of_stepR htr' (by rw [htl]; exact hsound))
                    | exit n₁ q₂ out5 =>
                      rw [hs1] at hq
                      dsimp only at hq
                      have hsound := simBoxL_sound 7 nq (bits5 rm) (mkLB tail)
                      rw [hs1, hrest_bits, ← hrest_eq] at hsound
                      rcases hsound with ⟨hlen5, hex1⟩
 -- `out5` has length 5
                      rcases out5 with _ |
                        ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, os⟩⟩⟩⟩⟩⟩
                      · simp at hlen5
                      · simp at hlen5
                      · simp at hlen5
                      · simp at hlen5
                      · simp at hlen5
                      · -- length 5!
                        set outL := [o0, o1, o2, o3, o4]
                        have hrm2 : pfx6 (outL +> mkLB tail) = pack5 outL (bitAt rm.val 5) := by
                          rw [hb6_eq, pack5_pfx6]; rfl
                        have hnew_mk : w >> (outL +> mkLB tail) = mkLB (w :: outL ++ tail) := by
                          rw [List.cons_append, mkLB_cons, mkLB_append]
                        cases hloc2 : isLocalL q₂ w (pack5 outL (bitAt rm.val 5)) with
                        | true =>
                          have hr2 : isLocalL q₂ (w >> (outL +>
                            mkLB tail)).head (pfx6 (w >> (outL +> mkLB tail)).tail) = true := by
                            simpa [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
                              hrm2] using hloc2
                          rcases evalR_of_localL hr2 with hh2 | ⟨n₂, q', r', hex2⟩
                          · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                          · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                              (by rw [htl]; exact hex1) hex2⟩
                        | false =>
                          rw [hloc2] at hq
                          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hq
                          have hrk_lt : rk7 (idx7 q₂ w (pack5 outL (bitAt rm.val 5))) < rk7 (idx7 q
                            b0 rm) :=
                            of_decide_eq_true hq.1
                          have hbias_le : ((c11L (outL ++ [bitAt rm.val 5]) : ℤ) - (c11L (bits5 rm
                            ++ [bitAt rm.val 5]) : ℤ)) +
                              fn2 w (pack5 outL (bitAt rm.val 5)) - fn2 b0 rm +
                              (bias7 (idx7 q₂ w (pack5 outL (bitAt rm.val 5))) : ℤ) ≤
                              (bias7 (idx7 q b0 rm) : ℤ) := of_decide_eq_true hq.2
                          have hc_in : c11 (mkLB rest) = c11L (bits5 rm ++ [bitAt rm.val 5]) + c11
                            (mkLB tail) := by
                            rw [hrest_eq, ← hrest_bits, hb6_eq]; exact c11_append_eq _ (mkLB tail)
                          have hc_out : c11 (outL +>
                            mkLB tail) = c11L (outL ++ [bitAt rm.val 5]) + c11 (mkLB tail) := by
                            rw [hb6_eq]; exact c11_append_eq outL (mkLB tail)
                          have hc_orig : (c11 (mkLB xs_full) : ℤ) = fn2 b0 rm + (c11 (mkLB rest) :
                            ℤ) := c11_cons b0 (mkLB rest)
                          have hc_mid : (c11 (w >> (outL +> mkLB tail)) : ℤ) =
                              fn2 w (pack5 outL (bitAt rm.val 5)) + (c11 (outL +> mkLB tail) : ℤ) :=
                                by
                            rw [← hrm2]; exact c11_cons w (outL +> mkLB tail)
                          have hM_le : c11 (mkLB (w :: outL ++ tail)) +
                              bias7 (idx7 q₂ (mkLB (w :: outL ++ tail)).head (pfx6 (mkLB (w :: outL
                                ++ tail)).tail)) ≤ M := by
                            rw [← hnew_mk, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
                              hrm2]
                            omega
                          have hcall2 : HaltsGe0 q₂ (mkLB (w :: outL ++ tail)) ∨
                              ∃ n₂ q' r', ExitL n₂ q₂ (mkLB (w :: outL ++ tail)) q' r' := by
                            rcases Nat.lt_or_ge (c11 (mkLB (w :: outL ++ tail)) +
                                bias7 (idx7 q₂ (mkLB (w :: outL ++ tail)).head (pfx6 (mkLB (w ::
                                  outL ++ tail)).tail))) M with hlt | hge
                            · exact ihM _ hlt _ _ q₂ (w :: outL ++ tail) rfl rfl rfl
                            · have heqM : c11 (mkLB (w :: outL ++ tail)) +
                                  bias7 (idx7 q₂ (mkLB (w :: outL ++ tail)).head (pfx6 (mkLB (w ::
                                    outL ++ tail)).tail)) = M := by omega
                              have heqL : (w :: outL ++ tail).length = L := by
                                rw [← hL]; simp [xs_full, rest, outL]
                              have hrk_lt' : rk7 (idx7 q₂ (mkLB (w :: outL ++ tail)).head (pfx6
                                (mkLB (w :: outL ++ tail)).tail)) < rk := by
                                rw [← hrk, ← hnew_mk, Turing.ListBlank.head_cons,
                                  Turing.ListBlank.tail_cons, hrm2]
                                exact hrk_lt
                              exact ihRk _ hrk_lt' q₂ (w :: outL ++ tail) heqM heqL rfl
                          rw [← hnew_mk] at hcall2
                          rcases hcall2 with hh2 | ⟨n₂, q', r', hex2⟩
                          · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                          · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                              (by rw [htl]; exact hex1) hex2⟩
                      · simp at hlen5
                    | timeout =>
                      rw [hs1] at hq
                      dsimp only at hq
                      simp only [Bool.and_eq_true, List.all_eq_true] at hq
                      rcases hq with ⟨hq1, hq2⟩
                      have hcall1 : HaltsGe0 nq (mkLB rest) ∨
                        ∃ n₁ q₂ r₁, ExitL n₁ nq (mkLB rest) q₂ r₁ := by
                        cases hloc1 : isLocalL nq (mkLB rest).head (pfx6 (mkLB rest).tail) with
                        | true => exact evalR_of_localL hloc1
                        | false =>
                          obtain ⟨b7, hb7⟩ := pfx6_tail_split (mkLB rest)
                          have hb1_val : (mkLB rest).head = ⟨rm.val % 2, Nat.mod_lt _
                            (by omega)⟩ := pfx6_head_eq (mkLB rest)
                          have h1b := hq1 b7 (List.mem_finRange b7)
                          rw [← hb1_val, ← hb7, hloc1] at h1b
                          simp only [Bool.false_eq_true, ↓reduceIte] at h1b
                          have hcb1 : (bias7 (idx7 nq (mkLB rest).head (pfx6 (mkLB rest).tail)) :
                            ℤ) ≤
                              fn2 b0 rm + (bias7 (idx7 q b0 rm) : ℤ) := of_decide_eq_true h1b
                          have hc_orig : (c11 (mkLB xs_full) : ℤ) = fn2 b0 rm + (c11 (mkLB rest) :
                            ℤ) := c11_cons b0 (mkLB rest)
                          have hM1_le : c11 (mkLB rest) + bias7 (idx7 nq (mkLB rest).head (pfx6
                            (mkLB rest).tail)) ≤ M := by omega
                          rcases Nat.lt_or_ge (c11 (mkLB rest) + bias7 (idx7 nq (mkLB rest).head
                            (pfx6 (mkLB rest).tail))) M with hlt1 | hge1
                          · exact ihM _ hlt1 _ _ nq rest rfl rfl rfl
                          · have heqM1 : c11 (mkLB rest) + bias7 (idx7 nq (mkLB rest).head (pfx6
                              (mkLB rest).tail)) = M := by omega
                            have hL1 : rest.length < L := by rw [← hL]; simp [xs_full]
                            exact ihL _ hL1 _ nq rest heqM1 rfl rfl
                      rcases hcall1 with hh1 | ⟨n₁, q₂, r₁, hex1⟩
                      · exact Or.inl (HaltsGe0.of_stepR htr' (by rw [htl]; exact hh1))
                      · obtain ⟨u1, hu1, hc1⟩ := hex1.spec6_and_c11
                        set rm2 := pfx6 r₁
                        cases hloc2 : isLocalL q₂ w rm2 with
                        | true =>
                          have hr2 : isLocalL q₂ (w >> r₁).head (pfx6 (w >> r₁).tail) = true := by
                            simpa [Turing.ListBlank.head_cons,
                              Turing.ListBlank.tail_cons] using hloc2
                          rcases evalR_of_localL hr2 with hh2 | ⟨n₂, q', r', hex2⟩
                          · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                          · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                              (by rw [htl]; exact hex1) hex2⟩
                        | false =>
                          have hb2 := hq2 (q₂, rm2, u1) (lookupMax64_mem hu1)
                          rw [hloc2] at hb2
                          simp only [Bool.false_eq_true, ↓reduceIte] at hb2
                          have hstrict : u1 + fn2 w rm2 - fn2 b0 rm + (bias7 (idx7 q₂ w rm2) : ℤ) +
                            1 ≤
                              (bias7 (idx7 q b0 rm) : ℤ) := of_decide_eq_true hb2
                          obtain ⟨r₁L, hr₁L⟩ := exists_mkLB r₁
                          have hc_orig : (c11 (mkLB xs_full) : ℤ) = fn2 b0 rm + (c11 (mkLB rest) :
                            ℤ) := c11_cons b0 (mkLB rest)
                          have hc_mid : (c11 (w >> r₁) : ℤ) = fn2 w rm2 + (c11 r₁ : ℤ) :=
                            c11_cons w r₁
                          have hM2_lt : c11 (mkLB (w :: r₁L)) +
                              bias7 (idx7 q₂ (mkLB (w :: r₁L)).head (pfx6 (mkLB (w :: r₁L)).tail))
                                < M := by
                            rw [mkLB_cons, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
                              ← hr₁L]
                            change c11 (w >> r₁) + bias7 (idx7 q₂ w rm2) < M
                            omega
                          have hcall2 := ihM _ hM2_lt (w :: r₁L).length _ q₂ (w :: r₁L) rfl rfl rfl
                          rw [mkLB_cons, ← hr₁L] at hcall2
                          rcases hcall2 with hh2 | ⟨n₂, q', r', hex2⟩
                          · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                          · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                              (by rw [htl]; exact hex1) hex2⟩
        · exact evalR_base5 q xs hle5

private theorem evalR_terminates (q : Fin 6) (r : zB) :
    HaltsGe0 q r ∨ ∃ n q' r', ExitL n q r q' r' := by
  obtain ⟨xs, rfl⟩ := exists_mkLB r
  exact evalR_terminates_aux _ _ _ q xs rfl rfl rfl

private theorem escape_left_list (xs : List (Fin 2)) :
    ∀ (q : Fin 6) (a : Fin 2) (R : zB),
      (∃ n c', multiStep cm ⟨some q, ⟨a, mkLB xs, R⟩⟩ n = some c' ∧ (step cm c').isNone) ∨
      (∃ n q' R', n ≥ xs.length + 1 ∧ multiStep cm ⟨some q, ⟨a, mkLB xs, R⟩⟩ n =
        some ⟨some q', ⟨0, default, R'⟩⟩) := by
  induction xs with
  | nil =>
    intro q a R
    rcases evalR_terminates q (a >> R) with hh | ⟨n, q', r', hex⟩
    · obtain ⟨n, c', hms, hn⟩ := hh default
      exact Or.inl ⟨n, c', by simpa [mkLB_nil] using hms, hn⟩
    · have hrun := hex.run default
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head,
        default_tail] at hrun
      exact Or.inr ⟨n, q', r', hex.pos, by simpa [mkLB_nil] using hrun⟩
  | cons b xs ih =>
    intro q a R
    rcases evalR_terminates q (a >> R) with hh | ⟨n₁, q₁, r₁, hex⟩
    · obtain ⟨n, c', hms, hn⟩ := hh (b >> mkLB xs)
      exact Or.inl ⟨n, c', by simpa [mkLB_cons] using hms, hn⟩
    · have hrun1 := hex.run (b >> mkLB xs)
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hrun1
      rcases ih q₁ b r₁ with ⟨n₂, c', hms2, hn⟩ | ⟨n₂, q₂, R₂, hn2, hms2⟩
      · exact Or.inl ⟨n₁ + n₂, c', multiStep_trans hrun1 hms2, hn⟩
      · exact Or.inr ⟨n₁ + n₂, q₂, R₂, by have := hex.pos; simp; omega, multiStep_trans hrun1 hms2⟩

-- ============================================================================
-- Section 4: `StayGe0` & `distR` (`No1111` on Left Half-Tape, `k = 6`)
-- ============================================================================

private inductive StayGe0 : ℕ → ℕ → ℕ → Cfg (Fin 2) (Fin 6) → Cfg (Fin 2) (Fin 6) → Prop where
  | refl (h : ℕ) (c : Cfg (Fin 2) (Fin 6)) : StayGe0 0 h h c c
  | stepR {n h₁ h₂ : ℕ} {q q' : Fin 6} {a w : Fin 2} {L R : zB} {c₂ : Cfg (Fin 2) (Fin 6)} :
      cm q a = some (some q', Stmt.write w Dir.right) →
      StayGe0 n (h₁ + 1) h₂ ⟨some q', ⟨R.head, w >> L, R.tail⟩⟩ c₂ →
      StayGe0 (n + 1) h₁ h₂ ⟨some q, ⟨a, L, R⟩⟩ c₂
  | stepL {n h₁ h₂ : ℕ} {q q' : Fin 6} {a w : Fin 2} {L R : zB} {c₂ : Cfg (Fin 2) (Fin 6)} :
      cm q a = some (some q', Stmt.write w Dir.left) →
      StayGe0 n h₁ h₂ ⟨some q', ⟨L.head, L.tail, w >> R⟩⟩ c₂ →
      StayGe0 (n + 1) (h₁ + 1) h₂ ⟨some q, ⟨a, L, R⟩⟩ c₂

private theorem StayGe0.shift {n h₁ h₂ : ℕ} {c₁ c₂} (d : ℕ) (h : StayGe0 n h₁ h₂ c₁ c₂) :
    StayGe0 n (h₁ + d) (h₂ + d) c₁ c₂ := by
  induction h with
  | refl h c => exact StayGe0.refl (h + d) c
  | @stepR m a₁ a₂ _ _ _ _ _ _ _ htr _ ih =>
    rw [show a₁ + 1 + d = (a₁ + d) + 1 by omega] at ih
    exact StayGe0.stepR htr ih
  | @stepL m a₁ a₂ _ _ _ _ _ _ _ htr _ ih =>
    rw [show a₁ + 1 + d = (a₁ + d) + 1 by omega]
    exact StayGe0.stepL htr ih

private theorem StayGe0.trans {n₁ n₂ h₁ h₂ h₃ : ℕ} {c₁ c₂ c₃}
    (h1 : StayGe0 n₁ h₁ h₂ c₁ c₂) (h2 : StayGe0 n₂ h₂ h₃ c₂ c₃) :
    StayGe0 (n₁ + n₂) h₁ h₃ c₁ c₃ := by
  induction h1 with
  | refl => simpa using h2
  | @stepR m _ _ _ _ _ _ _ _ _ htr _ ih =>
    rw [show m + 1 + n₂ = (m + n₂) + 1 by omega]
    exact StayGe0.stepR htr (ih h2)
  | @stepL m _ _ _ _ _ _ _ _ _ htr _ ih =>
    rw [show m + 1 + n₂ = (m + n₂) + 1 by omega]
    exact StayGe0.stepL htr (ih h2)

private theorem StayGe0.snocR {n h₁ h₂ : ℕ} {c₁} {q q' : Fin 6} {a w : Fin 2} {L R : zB}
    (h : StayGe0 n h₁ h₂ c₁ ⟨some q, ⟨a, L, R⟩⟩)
    (htr : cm q a = some (some q', Stmt.write w Dir.right)) :
    StayGe0 (n + 1) h₁ (h₂ + 1) c₁ ⟨some q', ⟨R.head, w >> L, R.tail⟩⟩ :=
  h.trans (StayGe0.stepR htr (StayGe0.refl _ _))

private theorem StayGe0.snocL {n h₁ h₂ : ℕ} {c₁} {q q' : Fin 6} {a w : Fin 2} {L R : zB}
    (h : StayGe0 n h₁ (h₂ + 1) c₁ ⟨some q, ⟨a, L, R⟩⟩)
    (htr : cm q a = some (some q', Stmt.write w Dir.left)) :
    StayGe0 (n + 1) h₁ h₂ c₁ ⟨some q', ⟨L.head, L.tail, w >> R⟩⟩ :=
  h.trans (StayGe0.stepL htr (StayGe0.refl _ _))

private theorem StayGe0.left_tail_eq {n h₁ h₂ : ℕ} {c₁ c₂} (h : StayGe0 n h₁ h₂ c₁ c₂) :
    (ListBlank.tail^[h₂]) c₂.tape.left = (ListBlank.tail^[h₁]) c₁.tape.left := by
  induction h with
  | refl => rfl
  | stepR _ _ ih => rw [ih, Function.iterate_succ_apply]; simp [Turing.ListBlank.tail_cons]
  | stepL _ _ ih => rw [ih, Function.iterate_succ_apply]

private theorem ExitL.toStayGe0 {n q r q' r'} (h : ExitL n q r q' r') (L : zB) :
    StayGe0 n 1 0 ⟨some q, ⟨r.head, L, r.tail⟩⟩ ⟨some q', ⟨L.head, L.tail, r'⟩⟩ := by
  induction h generalizing L with
  | base htr => exact StayGe0.stepL htr (StayGe0.refl 0 _)
  | @bounce n₁ n₂ q q₁ q₂ q' w r r₁ r' htr _ _ ih₁ ih₂ =>
    have hs1 : StayGe0 n₁ 2 1 ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩
      ⟨some q₂, ⟨w, L, r₁⟩⟩ := by
      have s := (ih₁ (w >> L)).shift 1
      simpa [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] using s
    have hs2 : StayGe0 n₂ 1 0 ⟨some q₂, ⟨w, L, r₁⟩⟩ ⟨some q', ⟨L.head, L.tail, r'⟩⟩ := by
      simpa [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] using ih₂ L
    have hs := StayGe0.stepR htr (hs1.trans hs2)
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hs

private theorem stayGe0_split_down :
    ∀ (n : ℕ) {d h₂ : ℕ} {q : Fin 6} {a : Fin 2} {L R : zB} {c₂ : Cfg (Fin 2) (Fin 6)},
      StayGe0 n (d + 1) h₂ ⟨some q, ⟨a, L, R⟩⟩ c₂ →
      (∃ (n₁ n₂ : ℕ) (q₂ : Fin 6) (R₁ : zB),
        n₁ + n₂ = n ∧ n₁ > 0 ∧
        ExitL n₁ q (a >> R) q₂ R₁ ∧
        StayGe0 n₂ d h₂ ⟨some q₂, ⟨L.head, L.tail, R₁⟩⟩ c₂) ∨
      (∃ h₂' : ℕ, h₂ = h₂' + (d + 1) ∧ StayGe0 n 0 h₂' ⟨some q, ⟨a, L, R⟩⟩ c₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d h₂ q a L R c₂ hrun
    cases hrun with
    | refl => exact Or.inr ⟨0, by omega, StayGe0.refl 0 _⟩
    | @stepL m _ _ _ q' _ w _ _ _ htr hrest =>
      have hex : ExitL 1 q (a >> R) q' (w >> R) := by
        have h := ExitL.base (r := a >> R) (by simpa [Turing.ListBlank.head_cons] using htr)
        simpa [Turing.ListBlank.tail_cons] using h
      exact Or.inl ⟨1, m, q', w >> R, by omega, by omega, hex, hrest⟩
    | @stepR m _ _ _ q₁ _ w _ _ _ htr hrest =>
      rcases ih m
        (by omega) hrest with ⟨m₁, m₂, q₂, R₁, hsum, hm1, hex1, hrest2⟩ | ⟨h₂', hh2, hshift⟩
      · have hex1' : ExitL m₁ q₁ R q₂ R₁ := by
          simpa [Turing.ListBlank.cons_head_tail] using hex1
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hrest2
        rcases ih m₂
          (by omega) hrest2 with ⟨m₃, m₄, q₃, R₃, hsum2, hm3, hex2, hrest3⟩ | ⟨h₂', hh2, hshift⟩
        · have htr' : cm q (a >> R).head = some (some q₁, Stmt.write w Dir.right) := by
            simpa [Turing.ListBlank.head_cons] using htr
          have hb : ExitL (1 + m₁ + m₃) q (a >> R) q₃ R₃ :=
            ExitL.bounce htr' (by simpa [Turing.ListBlank.tail_cons] using hex1') hex2
          exact Or.inl ⟨1 + m₁ + m₃, m₄, q₃, R₃, by omega, by omega, hb, hrest3⟩
        · refine Or.inr ⟨h₂', hh2, ?_⟩
          have hs1 := hex1'.toStayGe0 (w >> L)
          simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hs1
          have hs := StayGe0.stepR htr (hs1.trans (by simpa using hshift))
          rw [show m₁ + m₂ + 1 = m + 1 by omega] at hs
          exact hs
      · refine Or.inr ⟨h₂' + 1, by omega, ?_⟩
        exact StayGe0.stepR htr (by simpa using hshift.shift 1)

private theorem multiStep_decomp_default {n : ℕ} {c₀ c₂ : Cfg (Fin 2) (Fin 6)}
    (hL0 : c₀.tape.left = default)
    (hrun : multiStep cm c₀ n = some c₂) :
    ∃ (k h : ℕ) (c₁ : Cfg (Fin 2) (Fin 6)),
      c₁.tape.left = default ∧ StayGe0 k 0 h c₁ c₂ := by
  induction n generalizing c₂ with
  | zero =>
    simp only [multiStep_zero, Option.some.injEq] at hrun
    subst hrun
    exact ⟨0, 0, c₀, hL0, StayGe0.refl 0 c₀⟩
  | succ n ih =>
    rw [multiStep_succ'] at hrun
    cases hm : multiStep cm c₀ n with
    | none => rw [hm, Option.bind_none] at hrun; cases hrun
    | some c_mid =>
      rw [hm, Option.bind_some] at hrun
      obtain ⟨k, h, c₁, hc1L, hstay⟩ := ih hm
      rcases c_mid with ⟨qm, ⟨am, Lm, Rm⟩⟩
      cases qm with
      | none => simp [step] at hrun
      | some q =>
        simp only [step] at hrun
        cases htr : cm q am with
        | none => simp [htr] at hrun
        | some val =>
          rcases val with ⟨mq', st⟩
          rw [htr, Option.map_some, Option.some.injEq] at hrun
          cases mq' with
          | none =>
            f6 q <;> f2 am <;> cases htr
          | some q' =>
            rcases st with ⟨w, d⟩
            cases d with
            | right =>
              have hc2 : c₂ = ⟨some q', ⟨Rm.head, w >> Lm, Rm.tail⟩⟩ := hrun.symm
              rw [hc2]
              exact ⟨k + 1, h + 1, c₁, hc1L, hstay.snocR htr⟩
            | left =>
              have hc2 : c₂ = ⟨some q', ⟨Lm.head, Lm.tail, w >> Rm⟩⟩ := hrun.symm
              cases h with
              | zero =>
                have hLm : Lm = default := by
                  have hte := hstay.left_tail_eq
                  simpa [hc1L] using hte
                rw [hc2]
                refine ⟨0, 0, ⟨some q', ⟨Lm.head, Lm.tail, w >> Rm⟩⟩, ?_, StayGe0.refl 0 _⟩
                simp [hLm]
              | succ h' =>
                rw [hc2]
                exact ⟨k + 1, h', c₁, hc1L, hstay.snocL htr⟩

private noncomputable def distR (i : ℕ) : ℕ :=
  (selN (Nat.ble i 383) (selN (Nat.ble i 191) (selN (Nat.ble i 95) (selN (Nat.ble i 47) (selN
    (Nat.ble i 23) (selN (Nat.ble i 11) (selN (Nat.ble i 5) 0 (selN (Nat.ble i 8) (selN (Nat.ble i
      7) 1 0) 0)) (selN (Nat.ble i 17) (selN (Nat.ble i 14) 0 (selN (Nat.ble i 16) (selN (Nat.ble i
        15) 1 0) 0)) (selN (Nat.ble i 20) 0 (selN (Nat.ble i 22) (selN (Nat.ble i 21) 2 0) 1))))
          (selN (Nat.ble i 35) (selN (Nat.ble i 29) (selN (Nat.ble i 26) (selN (Nat.ble i 25) (selN
            (Nat.ble i 24) 0 1) 0) (selN (Nat.ble i 28) 0 1)) (selN (Nat.ble i 32) (selN (Nat.ble i
              31) (selN (Nat.ble i 30) 0 1) 0) 0)) (selN (Nat.ble i 41) (selN (Nat.ble i 38) (selN
                (Nat.ble i 37) (selN (Nat.ble i 36) 0 1) 1) (selN (Nat.ble i 40) (selN (Nat.ble i
                  39) 1 0) 0)) (selN (Nat.ble i 44) 0 (selN (Nat.ble i 46) 0 1))))) (selN (Nat.ble
                    i 71) (selN (Nat.ble i 59) (selN (Nat.ble i 53) (selN (Nat.ble i 50) 0 (selN
                      (Nat.ble i 52) 0 2)) (selN (Nat.ble i 56) (selN (Nat.ble i 55) 1 0) 0)) (selN
                        (Nat.ble i 65) (selN (Nat.ble i 62) 0 (selN (Nat.ble i 64) (selN (Nat.ble i
                          63) 1 0) 0)) (selN (Nat.ble i 68) 0 (selN (Nat.ble i 70) (selN (Nat.ble i
                            69) 1 2) 0)))) (selN (Nat.ble i 83) (selN (Nat.ble i 77) (selN (Nat.ble
                              i 74) 0 (selN (Nat.ble i 76) 0 1)) 0) (selN (Nat.ble i 89) (selN
                                (Nat.ble i 86) (selN (Nat.ble i 85) (selN (Nat.ble i 84) 0 2) 0)
    (selN (Nat.ble i 88) (selN (Nat.ble i 87) 1 0) 2)) (selN (Nat.ble i 92) 0 (selN (Nat.ble i 94)
    (selN (Nat.ble i 93) 2 0) 0)))))) (selN (Nat.ble i 143) (selN (Nat.ble i 119) (selN (Nat.ble i
    107) (selN (Nat.ble i 101) (selN (Nat.ble i 98) 0 (selN (Nat.ble i 100) 0 2)) (selN (Nat.ble i
    104) (selN (Nat.ble i 103) (selN (Nat.ble i 102) 2 1) 0) 0)) (selN (Nat.ble i 113) (selN
    (Nat.ble i 110) (selN (Nat.ble i 109) (selN (Nat.ble i 108) 0 1) 0) 0) (selN (Nat.ble i 116) 0
    (selN (Nat.ble i 118) 2 0)))) (selN (Nat.ble i 131) (selN (Nat.ble i 125) (selN (Nat.ble i 122)
    0 (selN (Nat.ble i 124) 0 1)) (selN (Nat.ble i 128) (selN (Nat.ble i 127) 0 1) (selN (Nat.ble i
    130) 1 2))) 1)) (selN (Nat.ble i 167) (selN (Nat.ble i 155) (selN (Nat.ble i 149) (selN (Nat.ble
    i 146) 1 (selN (Nat.ble i 148) (selN (Nat.ble i 147) 2 1) 1)) (selN (Nat.ble i 152) 1 (selN
    (Nat.ble i 154) 1 2))) (selN (Nat.ble i 161) 1 (selN (Nat.ble i 164) (selN (Nat.ble i 163) (selN
    (Nat.ble i 162) 1 2) 1) 1))) (selN (Nat.ble i 179) (selN (Nat.ble i 173) 1 (selN (Nat.ble i 176)
    1 (selN (Nat.ble i 178) 1 2))) (selN (Nat.ble i 185) 1 (selN (Nat.ble i 188) (selN (Nat.ble i
    187) (selN (Nat.ble i 186) 1 2) 1) 1)))))) (selN (Nat.ble i 287) (selN (Nat.ble i 239) (selN
    (Nat.ble i 215) (selN (Nat.ble i 203) (selN (Nat.ble i 197) (selN (Nat.ble i 194) 1 (selN
    (Nat.ble i 196) (selN (Nat.ble i 195) 2 1) 1)) (selN (Nat.ble i 200) (selN (Nat.ble i 199) (selN
    (Nat.ble i 198) 1 2) 1) (selN (Nat.ble i 202) (selN (Nat.ble i 201) 1 3) 2))) (selN (Nat.ble i
    209) (selN (Nat.ble i 206) (selN (Nat.ble i 205) (selN (Nat.ble i 204) 2 1) 2) (selN (Nat.ble i
    208) (selN (Nat.ble i 207) 2 1) 1)) (selN (Nat.ble i 212) (selN (Nat.ble i 211) 2 1) (selN
    (Nat.ble i 214) 1 2)))) (selN (Nat.ble i 227) (selN (Nat.ble i 221) (selN (Nat.ble i 218) (selN
    (Nat.ble i 217) 1 3) (selN (Nat.ble i 220) (selN (Nat.ble i 219) 2 1) 1)) (selN (Nat.ble i 224)
    (selN (Nat.ble i 223) (selN (Nat.ble i 222) 1 2) 1) (selN (Nat.ble i 226) 1 2))) (selN (Nat.ble
    i 233) (selN (Nat.ble i 230) 1 (selN (Nat.ble i 232) (selN (Nat.ble i 231) 2 1) 1)) (selN
    (Nat.ble i 236) (selN (Nat.ble i 235) (selN (Nat.ble i 234) 3 2) 2) (selN (Nat.ble i 238) (selN
    (Nat.ble i 237) 1 2) 2))))) (selN (Nat.ble i 263) (selN (Nat.ble i 251) (selN (Nat.ble i 245)
    (selN (Nat.ble i 242) (selN (Nat.ble i 241) 1 2) (selN (Nat.ble i 244) (selN (Nat.ble i 243) 2
    1) 1)) (selN (Nat.ble i 248) (selN (Nat.ble i 247) (selN (Nat.ble i 246) 1 2) 1) (selN (Nat.ble
    i 250) (selN (Nat.ble i 249) 1 3) 2))) (selN (Nat.ble i 257) (selN (Nat.ble i 254) 1 (selN
    (Nat.ble i 256) (selN (Nat.ble i 255) 2 0) 0)) (selN (Nat.ble i 260) 0 (selN (Nat.ble i 262)
    (selN (Nat.ble i 261) 0 2) 0)))) (selN (Nat.ble i 275) 0 (selN (Nat.ble i 281) (selN (Nat.ble i
    278) (selN (Nat.ble i 277) (selN (Nat.ble i 276) 2 0) 0) (selN (Nat.ble i 280) (selN (Nat.ble i
    279) 0 2) 0)) (selN (Nat.ble i 284) (selN (Nat.ble i 283) 0 2) 0))))) (selN (Nat.ble i 335)
    (selN (Nat.ble i 311) (selN (Nat.ble i 299) (selN (Nat.ble i 293) (selN (Nat.ble i 290) 0 (selN
    (Nat.ble i 292) (selN (Nat.ble i 291) 0 2) 0)) (selN (Nat.ble i 296) (selN (Nat.ble i 295) (selN
    (Nat.ble i 294) 2 0) 0) 0)) (selN (Nat.ble i 305) 0 (selN (Nat.ble i 308) (selN (Nat.ble i 307)
    0 2) 0))) (selN (Nat.ble i 323) 0 (selN (Nat.ble i 329) (selN (Nat.ble i 326) 0 (selN (Nat.ble i
    328) (selN (Nat.ble i 327) 1 0) 0)) 0))) (selN (Nat.ble i 359) (selN (Nat.ble i 347) 0 (selN
    (Nat.ble i 353) 0 (selN (Nat.ble i 356) 0 (selN (Nat.ble i 358) 0 1)))) (selN (Nat.ble i 371) 0
    (selN (Nat.ble i 377) (selN (Nat.ble i 374) 0 (selN (Nat.ble i 376) (selN (Nat.ble i 375) 1 0)
    0)) 0)))))) (selN (Nat.ble i 575) (selN (Nat.ble i 479) (selN (Nat.ble i 431) (selN (Nat.ble i
    407) (selN (Nat.ble i 395) (selN (Nat.ble i 389) 0 (selN (Nat.ble i 392) 0 (selN (Nat.ble i 394)
    (selN (Nat.ble i 393) 1 0) 0))) 0) (selN (Nat.ble i 419) 0 (selN (Nat.ble i 425) (selN (Nat.ble
    i 422) 0 (selN (Nat.ble i 424) 0 1)) 0))) (selN (Nat.ble i 455) (selN (Nat.ble i 443) (selN
    (Nat.ble i 437) (selN (Nat.ble i 434) (selN (Nat.ble i 433) (selN (Nat.ble i 432) 0 1) 0) 0) 0)
    0) (selN (Nat.ble i 467) (selN (Nat.ble i 461) (selN (Nat.ble i 458) (selN (Nat.ble i 457) (selN
    (Nat.ble i 456) 0 1) 0) (selN (Nat.ble i 460) 0 1)) 0) 0))) (selN (Nat.ble i 527) (selN (Nat.ble
    i 503) (selN (Nat.ble i 491) (selN (Nat.ble i 485) 0 (selN (Nat.ble i 488) 0 (selN (Nat.ble i
    490) (selN (Nat.ble i 489) 1 0) 0))) (selN (Nat.ble i 497) (selN (Nat.ble i 494) 0 (selN
    (Nat.ble i 496) 0 1)) 0)) (selN (Nat.ble i 515) (selN (Nat.ble i 509) (selN (Nat.ble i 506)
    (selN (Nat.ble i 505) (selN (Nat.ble i 504) 0 1) 0) 0) (selN (Nat.ble i 512) (selN (Nat.ble i
    511) 0 1) (selN (Nat.ble i 514) (selN (Nat.ble i 513) 0 2) 0))) (selN (Nat.ble i 521) (selN
    (Nat.ble i 518) (selN (Nat.ble i 517) (selN (Nat.ble i 516) 1 0) 2) (selN (Nat.ble i 520) (selN
    (Nat.ble i 519) 0 1) 0)) (selN (Nat.ble i 524) (selN (Nat.ble i 523) (selN (Nat.ble i 522) 3 2)
    3) (selN (Nat.ble i 526) (selN (Nat.ble i 525) 0 3) 0))))) (selN (Nat.ble i 551) (selN (Nat.ble
    i 539) (selN (Nat.ble i 533) (selN (Nat.ble i 530) (selN (Nat.ble i 529) (selN (Nat.ble i 528) 1
    0) 2) (selN (Nat.ble i 532) 1 0)) (selN (Nat.ble i 536) (selN (Nat.ble i 535) (selN (Nat.ble i
    534) 2 0) 1) (selN (Nat.ble i 538) (selN (Nat.ble i 537) 0 2) 0))) (selN (Nat.ble i 545) (selN
    (Nat.ble i 542) (selN (Nat.ble i 541) (selN (Nat.ble i 540) 1 0) 2) (selN (Nat.ble i 544) (selN
    (Nat.ble i 543) 0 1) 0)) (selN (Nat.ble i 548) (selN (Nat.ble i 547) (selN (Nat.ble i 546) 2 1)
    1) (selN (Nat.ble i 550) (selN (Nat.ble i 549) 0 2) 0)))) (selN (Nat.ble i 563) (selN (Nat.ble i
    557) (selN (Nat.ble i 554) (selN (Nat.ble i 553) (selN (Nat.ble i 552) 1 0) 3) (selN (Nat.ble i
    556) (selN (Nat.ble i 555) 2 3) 0)) (selN (Nat.ble i 560) (selN (Nat.ble i 559) (selN (Nat.ble i
    558) 3 0) 1) (selN (Nat.ble i 562) (selN (Nat.ble i 561) 0 3) 2))) (selN (Nat.ble i 569) (selN
    (Nat.ble i 566) (selN (Nat.ble i 565) (selN (Nat.ble i 564) 1 0) 2) (selN (Nat.ble i 568) (selN
    (Nat.ble i 567) 0 1) 0)) (selN (Nat.ble i 572) (selN (Nat.ble i 571) (selN (Nat.ble i 570) 3 0)
    1) (selN (Nat.ble i 574) (selN (Nat.ble i 573) 0 2) 0))))))) (selN (Nat.ble i 671) (selN
    (Nat.ble i 623) (selN (Nat.ble i 599) (selN (Nat.ble i 587) (selN (Nat.ble i 581) 0 (selN
    (Nat.ble i 584) 0 (selN (Nat.ble i 586) (selN (Nat.ble i 585) 0 1) 0))) (selN (Nat.ble i 593)
    (selN (Nat.ble i 590) (selN (Nat.ble i 589) (selN (Nat.ble i 588) 1 0) 0) 0) 0)) (selN (Nat.ble
    i 611) 0 (selN (Nat.ble i 617) 0 (selN (Nat.ble i 620) (selN (Nat.ble i 619) (selN (Nat.ble i
    618) 1 0) 1) 0)))) (selN (Nat.ble i 647) (selN (Nat.ble i 635) (selN (Nat.ble i 629) (selN
    (Nat.ble i 626) (selN (Nat.ble i 625) 0 1) 0) (selN (Nat.ble i 632) 0 (selN (Nat.ble i 634)
    (selN (Nat.ble i 633) 0 1) 0))) 0) (selN (Nat.ble i 659) (selN (Nat.ble i 653) 0 (selN (Nat.ble
    i 656) 0 (selN (Nat.ble i 658) 0 3))) (selN (Nat.ble i 665) 0 (selN (Nat.ble i 668) (selN
    (Nat.ble i 667) (selN (Nat.ble i 666) 0 3) 0) 0))))) (selN (Nat.ble i 719) (selN (Nat.ble i 695)
    (selN (Nat.ble i 683) (selN (Nat.ble i 677) (selN (Nat.ble i 674) 0 (selN (Nat.ble i 676) (selN
    (Nat.ble i 675) 3 0) 0)) 0) (selN (Nat.ble i 689) 0 (selN (Nat.ble i 692) (selN (Nat.ble i 691)
    (selN (Nat.ble i 690) 0 3) 0) 0))) 0) 0))))

private noncomputable def checkDistRQ (q : Fin 6) : Bool :=
  (List.finRange 2).all fun b0 =>
  (List.finRange 64).all fun rm =>
    let d := distR (idx7 q b0 rm)
    decide (d ≤ 3) &&
    match cm q b0 with
    | some (some nq, Stmt.write w Dir.right) =>
      ((spec6List (idx6 nq rm)).all fun (q₂, rm₂, _) =>
        decide (d ≤ distR (idx7 q₂ w rm₂))) &&
      (if w.val == 1 then
        (List.finRange 2).all fun b7 =>
          let vc_b0 : Fin 2 := ⟨rm.val % 2, Nat.mod_lt _ (by omega)⟩
          let vc_rm : Fin 64 :=
            ⟨rm.val / 2 + 32 * b7.val, by have := rm.isLt; have := b7.isLt; omega⟩
          decide (d + 1 ≤ distR (idx7 nq vc_b0 vc_rm))
       else true)
    | _ => true

private theorem checkDistR_0 : checkDistRQ 0 = true := by decide +kernel
private theorem checkDistR_1 : checkDistRQ 1 = true := by decide +kernel
private theorem checkDistR_2 : checkDistRQ 2 = true := by decide +kernel
private theorem checkDistR_3 : checkDistRQ 3 = true := by decide +kernel
private theorem checkDistR_4 : checkDistRQ 4 = true := by decide +kernel
private theorem checkDistR_5 : checkDistRQ 5 = true := by decide +kernel

private theorem checkDistR_ok (q : Fin 6) : checkDistRQ q = true := by
  f6 q
  · exact checkDistR_0
  · exact checkDistR_1
  · exact checkDistR_2
  · exact checkDistR_3
  · exact checkDistR_4
  · exact checkDistR_5

/-- `Lead1Le d L`: `L` starts with at most `d` leading `1`s (`∃ j ≤ d, L.nth j = 0`). -/
private def Lead1Le (d : ℕ) (L : zB) : Prop := ∃ j ≤ d, L.nth j = 0

private theorem lead1Le_mono {d₁ d₂ : ℕ} {L : zB} (h : d₁ ≤ d₂) (hl : Lead1Le d₁ L) : Lead1Le d₂ L
  := by
  rcases hl with ⟨j, hj, h0⟩; exact ⟨j, by omega, h0⟩

private theorem lead1Le_default (d : ℕ) : Lead1Le d (default : zB) :=
  ⟨0, by omega, default_nth 0⟩

private theorem lead1Le_cons_zero (d : ℕ) (L : zB) : Lead1Le d ((0 : Fin 2) >> L) :=
  ⟨0, by omega, by rw [Turing.ListBlank.nth_zero, Turing.ListBlank.head_cons]⟩

private theorem no1111_and_lead1_cons_one {d : ℕ} {L : zB} (hno : No1111 L) (hl : Lead1Le d L) (hd
  : d ≤ 2) :
    No1111 ((1 : Fin 2) >> L) ∧ Lead1Le (d + 1) ((1 : Fin 2) >> L) := by
  rcases hl with ⟨j, hj, h0⟩
  constructor
  · intro i ⟨c0, c1, c2, c3⟩
    cases i with
    | zero =>
      rcases j with _ | _ | _ | j
      · rw [show (0 : ℕ) + 1 = 1 from rfl, nth_cons_succ] at c1
        rw [h0] at c1; exact absurd c1 (by decide)
      · rw [show (0 : ℕ) + 2 = 2 from rfl, nth_cons_succ] at c2
        rw [h0] at c2; exact absurd c2 (by decide)
      · rw [show (0 : ℕ) + 3 = 3 from rfl, nth_cons_succ] at c3
        rw [h0] at c3; exact absurd c3 (by decide)
      · omega
    | succ i =>
      simp only [nth_cons_succ] at c0 c1 c2 c3
      exact hno i ⟨c0, c1, c2, c3⟩
  · exact ⟨j + 1, by omega, by rw [nth_cons_succ]; exact h0⟩

private theorem stayGe0_safe :
    ∀ (k : ℕ) {h : ℕ} {q q' : Fin 6} {a a' : Fin 2} {L L' R R' : zB},
      StayGe0 k 0 h ⟨some q, ⟨a, L, R⟩⟩ ⟨some q', ⟨a', L', R'⟩⟩ →
      No1111 L →
      Lead1Le (distR (idx7 q a (pfx6 R))) L →
      No1111 L' ∧ Lead1Le (distR (idx7 q' a' (pfx6 R'))) L' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro h q q' a a' L L' R R' hrun hno hl
    cases hrun with
    | refl => exact ⟨hno, hl⟩
    | @stepR m _ _ _ q₁ _ w _ _ _ htr hrest =>
      have hc := checkDistR_ok q
      simp only [checkDistRQ, List.all_eq_true] at hc
      have hq := hc a (List.mem_finRange _) (pfx6 R) (List.mem_finRange _)
      rw [htr] at hq
      simp only [Bool.and_eq_true] at hq
      rcases hq with ⟨hd_le3, hbounce, hshift⟩
      rcases stayGe0_split_down m hrest with ⟨n₁, n₂, q₂, R₁, hsum, hn1, hex, hrest2⟩ |
        ⟨h₂', _, hrest_s⟩
      · have hex' : ExitL n₁ q₁ R q₂ R₁ := by simpa [Turing.ListBlank.cons_head_tail] using hex
        obtain ⟨u1, hu1, _⟩ := hex'.spec6_and_c11
        simp only [List.all_eq_true] at hbounce
        have hle := of_decide_eq_true (hbounce (q₂, pfx6 R₁, u1) (lookupMax64_mem hu1))
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hrest2
        exact ih n₂ (by omega) hrest2 hno (lead1Le_mono hle hl)
      · f2 w
        · exact ih m (by omega) hrest_s (no1111_cons_zero hno) (lead1Le_cons_zero _ L)
        · simp only [Fin.val_one, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hshift
          obtain ⟨b7, hb7⟩ := pfx6_tail_split R
          have hhd_val : R.head = ⟨(pfx6 R).val % 2, Nat.mod_lt _ (by omega)⟩ := pfx6_head_eq R
          have hle1 : distR (idx7 q a (pfx6 R)) + 1 ≤ distR (idx7 q₁ R.head (pfx6 R.tail)) := by
            have h1 := of_decide_eq_true (hshift b7 (List.mem_finRange b7))
            rw [hhd_val, hb7]; exact h1
          have hnext_le3 : distR (idx7 q₁ R.head (pfx6 R.tail)) ≤ 3 := by
            have hc2 := checkDistR_ok q₁
            simp only [checkDistRQ, List.all_eq_true] at hc2
            have hq2 := hc2 R.head (List.mem_finRange _) (pfx6 R.tail) (List.mem_finRange _)
            simp only [Bool.and_eq_true] at hq2
            exact of_decide_eq_true hq2.1
          have ⟨hno1, hl1⟩ := no1111_and_lead1_cons_one hno hl (by omega)
          exact ih m (by omega) hrest_s hno1 (lead1Le_mono hle1 hl1)

private theorem left_no1111_of_default {n : ℕ} {c₀ : Cfg (Fin 2) (Fin 6)} {q' : Fin 6} {a' : Fin 2}
  {L' R' : zB}
    (hL0 : c₀.tape.left = default)
    (hrun : multiStep cm c₀ n = some ⟨some q', ⟨a', L', R'⟩⟩) :
    No1111 L' := by
  obtain ⟨k, h, c₁, hc1L, hstay⟩ := multiStep_decomp_default hL0 hrun
  rcases c₁ with ⟨q1, ⟨a1, L1, R1⟩⟩
  simp only at hc1L; subst hc1L
  cases q1 with
  | none => cases hstay
  | some q1 => exact (stayGe0_safe k hstay no1111_default (lead1Le_default _)).1

-- ============================================================================
-- Section 5: Exact `ExitR` & 96-Tag (`depth = 6`) Defect Conservation (`evalL_terminates`)
-- ============================================================================

private inductive ExitR : ℕ → Fin 6 → zB → Fin 6 → zB → Prop where
  | base {q q' : Fin 6} {w : Fin 2} {l : zB} :
      cm q l.head = some (some q', Stmt.write w Dir.right) →
      ExitR 1 q l q' (w >> l.tail)
  | bounce {n₁ n₂ : ℕ} {q q₁ q₂ q' : Fin 6} {w : Fin 2} {l l₁ l' : zB} :
      cm q l.head = some (some q₁, Stmt.write w Dir.left) →
      ExitR n₁ q₁ l.tail q₂ l₁ →
      ExitR n₂ q₂ (w >> l₁) q' l' →
      ExitR (1 + n₁ + n₂) q l q' l'

private theorem ExitR.pos {n q l q' l'} (h : ExitR n q l q' l') : n > 0 := by
  cases h <;> omega

private theorem ExitR.run {n q l q' l'} (h : ExitR n q l q' l') (R : zB) :
    multiStep cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ n = some ⟨some q', ⟨R.head, l', R.tail⟩⟩ := by
  induction h generalizing R with
  | base htr =>
    rw [multiStep_one, step]
    simp only [htr, Option.map_some, Turing.Tape.move, Tape.write]
  | @bounce n₁ n₂ q q₁ q₂ q' w l l₁ l' htr _ _ ih₁ ih₂ =>
    have h1 : step cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ = some
      ⟨some q₁, ⟨l.tail.head, l.tail.tail, w >> R⟩⟩ := by
      simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
    have h2 := ih₁ (w >> R)
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h2
    have h3 := ih₂ R
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h3
    rw [show 1 + n₁ + n₂ = (n₁ + n₂) + 1 by omega, multiStep_succ, h1, Option.bind_some]
    exact multiStep_trans h2 h3

private theorem ExitR.unique {n₁ n₂ q l q₁ q₂ l₁ l₂}
    (h1 : ExitR n₁ q l q₁ l₁) (h2 : ExitR n₂ q l q₂ l₂) :
    n₁ = n₂ ∧ q₁ = q₂ ∧ l₁ = l₂ := by
  induction h1 generalizing n₂ q₂ l₂ with
  | base htr1 =>
    cases h2 with
    | base htr2 =>
      rw [htr1] at htr2
      injection htr2 with hv; injection hv with hq hst
      injection hq with hq'; injection hst with hw _
      subst hq'; subst hw; exact ⟨rfl, rfl, rfl⟩
    | bounce htr2 _ _ => rw [htr1] at htr2; cases htr2
  | bounce htr1 _ _ ih₁ ih₂ =>
    cases h2 with
    | base htr2 => rw [htr1] at htr2; cases htr2
    | bounce htr2 ha2 hb2 =>
      rw [htr1] at htr2
      injection htr2 with hv; injection hv with hq hst
      injection hq with hq'; injection hst with hw _
      subst hq'; subst hw
      obtain ⟨hn1, hqm, hlm⟩ := ih₁ ha2
      subst hn1; subst hqm; subst hlm
      obtain ⟨hn2, hqo, hlo⟩ := ih₂ hb2
      subst hn2; subst hqo; subst hlo
      exact ⟨rfl, rfl, rfl⟩

private inductive HaltsR : Fin 6 → zB → Prop where
  | of_none {q : Fin 6} {l : zB} : cm q l.head = none → HaltsR q l
  | of_stepL {q q₁ : Fin 6} {w : Fin 2} {l : zB} :
      cm q l.head = some (some q₁, Stmt.write w Dir.left) →
      HaltsR q₁ l.tail → HaltsR q l
  | of_bounce {n₁ : ℕ} {q q₁ q₂ : Fin 6} {w : Fin 2} {l l₁ : zB} :
      cm q l.head = some (some q₁, Stmt.write w Dir.left) →
      ExitR n₁ q₁ l.tail q₂ l₁ →
      HaltsR q₂ (w >> l₁) → HaltsR q l

private theorem HaltsR.disjoint_exitR {n q l q' l'} (he : ExitR n q l q' l') (hh : HaltsR q l) :
  False := by
  induction hh generalizing n q' l' with
  | of_none htr =>
    cases he with
    | base h => rw [htr] at h; cases h
    | bounce h _ _ => rw [htr] at h; cases h
  | of_stepL htr _ ih =>
    cases he with
    | base h => rw [htr] at h; cases h
    | bounce h ha _ =>
      rw [htr] at h
      injection h with hv; injection hv with hq _
      injection hq with hq'; subst hq'
      exact ih ha
  | of_bounce htr ha _ ih =>
    cases he with
    | base h => rw [htr] at h; cases h
    | bounce h hb hc =>
      rw [htr] at h
      injection h with hv; injection hv with hq hst
      injection hq with hq'; injection hst with hw _
      subst hq'; subst hw
      obtain ⟨_, hqm, hlm⟩ := ha.unique hb
      subst hqm; subst hlm
      exact ih hc

private theorem HaltsR.run {q l} (h : HaltsR q l) (R : zB) :
    ∃ n c', multiStep cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ n = some c' ∧ (step cm c').isNone := by
  induction h generalizing R with
  | of_none htr => exact ⟨0, ⟨some _, ⟨_, _, R⟩⟩, rfl, by simp [step, htr]⟩
  | @of_stepL q q₁ w l htr _ ih =>
    obtain ⟨n, c', hms, hn⟩ := ih (w >> R)
    refine ⟨n + 1, c', ?_, hn⟩
    have h1 : step cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ = some
      ⟨some q₁, ⟨l.tail.head, l.tail.tail, w >> R⟩⟩ := by
      simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
    rw [multiStep_succ, h1, Option.bind_some]; exact hms
  | @of_bounce n₁ q q₁ q₂ w l l₁ htr hex _ ih =>
    have h1 : step cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ = some
      ⟨some q₁, ⟨l.tail.head, l.tail.tail, w >> R⟩⟩ := by
      simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
    have h2 := hex.run (w >> R)
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h2
    obtain ⟨n₂, c', h3, hn⟩ := ih R
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h3
    refine ⟨1 + n₁ + n₂, c', ?_, hn⟩
    rw [show 1 + n₁ + n₂ = (n₁ + n₂) + 1 by omega, multiStep_succ, h1, Option.bind_some]
    exact multiStep_trans h2 h3

-- `defects` potential on canonical lists
private def defects : List (Fin 2) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if Nat.beq a.val b.val then 1 else 0) + defects (b :: xs)

private theorem defects_append (xs : List (Fin 2)) (b : Fin 2) (rest : List (Fin 2)) :
    defects (xs ++ b :: rest) = defects (xs ++ [b]) + defects (b :: rest) := by
  induction xs with
  | nil => simp [defects]
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons a' ys =>
      change (if Nat.beq a.val a'.val then 1 else 0) + defects ((a' :: ys) ++ b :: rest) =
        ((if Nat.beq a.val a'.val then 1 else 0) + defects ((a' :: ys) ++ [b])) + defects (b ::
          rest)
      rw [ih]; omega

-- 96 binary canonical tags (`Fin 96`): 0..31 exact lists of len < 6, 32..95 6-bit prefixes
private def exactBits (tid : Fin 96) : List (Fin 2) :=
  let v := tid.val
  if Nat.ble v 0 then []
  else if Nat.ble v 1 then [1]
  else if Nat.ble v 3 then [bitAt (v - 2) 0, 1]
  else if Nat.ble v 7 then [bitAt (v - 4) 0, bitAt (v - 4) 1, 1]
  else if Nat.ble v 15 then [bitAt (v - 8) 0, bitAt (v - 8) 1, bitAt (v - 8) 2, 1]
  else [bitAt (v - 16) 0, bitAt (v - 16) 1, bitAt (v - 16) 2, bitAt (v - 16) 3, 1]

private def pfxTagBits (tid : Fin 96) : List (Fin 2) :=
  [bitAt (tid.val - 32) 0, bitAt (tid.val - 32) 1, bitAt (tid.val - 32) 2,
   bitAt (tid.val - 32) 3, bitAt (tid.val - 32) 4, bitAt (tid.val - 32) 5]

private def pfxTagBox5 (tid : Fin 96) : List (Fin 2) :=
  [bitAt (tid.val - 32) 0, bitAt (tid.val - 32) 1, bitAt (tid.val - 32) 2,
   bitAt (tid.val - 32) 3, bitAt (tid.val - 32) 4]

private def tagOfList : List (Fin 2) → Fin 96
  | [] => 0
  | [_] => 1
  | [b0, _] => ⟨2 + b0.val, by have := b0.isLt; omega⟩
  | [b0, b1, _] => ⟨4 + b0.val + 2 * b1.val, by have := b0.isLt; have := b1.isLt; omega⟩
  | [b0, b1, b2, _] => ⟨8 + b0.val + 2 * b1.val + 4 * b2.val, by
      have := b0.isLt; have := b1.isLt; have := b2.isLt; omega⟩
  | [b0, b1, b2, b3, _] => ⟨16 + b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val, by
      have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega⟩
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: _ =>
    ⟨32 + b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 * b5.val, by
      have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
      have := b4.isLt; have := b5.isLt; omega⟩

private theorem exactBits_tagOfList {xs : List (Fin 2)} (hc : isCanon xs = true) (hlt : (tagOfList
  xs).val < 32) :
    exactBits (tagOfList xs) = xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  · rfl
  · f2 a
    · simp [isCanon] at hc
    · rfl
  · f2 b
    · simp [isCanon] at hc
    · f2 a <;> rfl
  · f2 c
    · simp [isCanon] at hc
    · f2 a <;> f2 b <;> rfl
  · f2 d
    · simp [isCanon] at hc
    · f2 a <;> f2 b <;> f2 c <;> rfl
  · f2 e
    · simp [isCanon] at hc
    · f2 a <;> f2 b <;> f2 c <;> f2 d <;> rfl
  · dsimp only [tagOfList] at hlt; omega

private theorem pfxTagBits_of_ge32 {xs : List (Fin 2)} (hge : 32 ≤ (tagOfList xs).val) :
    ∃ (b0 b1 b2 b3 b4 b5 : Fin 2) (rest : List (Fin 2)),
      xs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest ∧
      pfxTagBits (tagOfList xs) = [b0, b1, b2, b3, b4, b5] ∧
      pfxTagBox5 (tagOfList xs) = [b0, b1, b2, b3, b4] ∧
      bitAt ((tagOfList xs).val - 32) 0 = b0 ∧
      bitAt ((tagOfList xs).val - 32) 5 = b5 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, rest⟩⟩⟩⟩⟩⟩
  · dsimp only [tagOfList] at hge; omega
  · dsimp only [tagOfList] at hge; omega
  · dsimp only [tagOfList] at hge; have := b0.isLt; omega
  · dsimp only [tagOfList] at hge; have := b0.isLt; have := b1.isLt; omega
  · dsimp only [tagOfList] at hge; have := b0.isLt; have := b1.isLt; have := b2.isLt; omega
  · dsimp only [tagOfList] at hge; have := b0.isLt; have := b1.isLt; have := b2.isLt;
      have := b3.isLt; omega
  · have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt
    have h3 := b3.isLt; have h4 := b4.isLt; have h5 := b5.isLt
    have e0 : bitAt ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) 0 = b0 :=
      Fin.ext (by dsimp only [tagOfList, bitAt]; omega)
    have e1 : bitAt ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) 1 = b1 :=
      Fin.ext (by dsimp only [tagOfList, bitAt]; omega)
    have e2 : bitAt ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) 2 = b2 :=
      Fin.ext (by dsimp only [tagOfList, bitAt]; omega)
    have e3 : bitAt ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) 3 = b3 :=
      Fin.ext (by dsimp only [tagOfList, bitAt]; omega)
    have e4 : bitAt ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) 4 = b4 :=
      Fin.ext (by dsimp only [tagOfList, bitAt]; omega)
    have e5 : bitAt ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) 5 = b5 :=
      Fin.ext (by dsimp only [tagOfList, bitAt]; omega)
    exact ⟨b0, b1, b2, b3, b4, b5, rest, rfl,
      by simp only [pfxTagBits, e0, e1, e2, e3, e4, e5],
      by simp only [pfxTagBox5, e0, e1, e2, e3, e4], e0, e5⟩

private def cconsTag (a : Fin 2) (tid : Fin 96) : Fin 96 × ℕ :=
  if Nat.beq tid.val 0 then
    if Nat.beq a.val 0 then (0, 0) else (1, 0)
  else if tid.val < 32 then
    let bs := exactBits tid
    let dd := if Nat.beq a.val (bs.headD 0).val then 1 else 0
    (tagOfList (a :: bs), dd)
  else
    let m := tid.val - 32
    let dd := if Nat.beq a.val (m % 2) then 1 else 0
    (⟨32 + a.val + 2 * (m % 32), by have := a.isLt; omega⟩, dd)

private theorem cconsTag_sound (a : Fin 2) {xs : List (Fin 2)} (hc : isCanon xs = true) :
    tagOfList (ccons a xs) = (cconsTag a (tagOfList xs)).1 ∧
    defects (ccons a xs) = defects xs + (cconsTag a (tagOfList xs)).2 := by
  rcases Nat.lt_or_ge (tagOfList xs).val 32 with hlt | hge
  · have hex := exactBits_tagOfList hc hlt
    cases xs with
    | nil =>
      f2 a <;> exact ⟨rfl, rfl⟩
    | cons b ys =>
      have hne0 : (tagOfList (b :: ys)).val ≠ 0 := by
        rcases ys with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> dsimp [tagOfList] <;> omega
      have hbeq0 : Nat.beq (tagOfList (b :: ys)).val 0 = false := nat_beq_false_of_ne hne0
      dsimp only [cconsTag]
      rw [hbeq0, ite_eq_right Bool.false_ne_true, ite_eq_left hlt, hex]
      dsimp only [ccons]
      rw [List.headD_cons]
      refine ⟨rfl, ?_⟩
      change (if Nat.beq a.val b.val then 1 else 0) + defects (b :: ys) =
        defects (b :: ys) + (if Nat.beq a.val b.val then 1 else 0)
      omega
  · obtain ⟨b0, b1, b2, b3, b4, b5, rest, rfl, _, _, _, _⟩ := pfxTagBits_of_ge32 hge
    have hbeq0 : Nat.beq (tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val 0 = false :=
      nat_beq_false_of_ne (by omega)
    dsimp only [cconsTag]
    rw [hbeq0, ite_eq_right Bool.false_ne_true, ite_eq_right (by omega)]
    simp only [ccons]
    have hmod2 : (tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32 =
        b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 * b5.val := by
      dsimp only [tagOfList]; omega
    have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
    have hb3 := b3.isLt; have hb4 := b4.isLt; have hb5 := b5.isLt
    constructor
    · ext; dsimp only [tagOfList]; omega
    · have hm : ((tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)).val - 32) % 2 = b0.val := by
        omega
      rw [hm]
      change (if Nat.beq a.val b0.val then 1 else 0) + defects (b0 :: b1 :: b2 :: b3 :: b4 :: b5 ::
        rest) =
        defects (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) + (if Nat.beq a.val b0.val then 1 else 0)
      omega

private def tailTagsPfx (tid : Fin 96) : List (Fin 96 × ℕ) :=
  let m := tid.val - 32
  let b0 := m % 2
  let b1 := (m / 2) % 2
  let suf := m / 2
  let d_pop := if Nat.beq b0 b1 then 1 else 0
  let pfx0 : Fin 96 := ⟨32 + suf % 32, by omega⟩
  let pfx1 : Fin 96 := ⟨32 + suf % 32 + 32, by omega⟩
  if Nat.beq (m / 32) 1 then
    (⟨16 + suf % 16, by omega⟩, d_pop) :: [(pfx0, d_pop), (pfx1, d_pop)]
  else
    [(pfx0, d_pop), (pfx1, d_pop)]

private theorem tailTagsPfx_mem {b0 b1 b2 b3 b4 b5 : Fin 2} {rest : List (Fin 2)}
    (hc : isCanon (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) = true) :
    (tagOfList (b1 :: b2 :: b3 :: b4 :: b5 :: rest), if Nat.beq b0.val b1.val then 1 else 0) ∈
      tailTagsPfx (tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)) := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt
  have h3 := b3.isLt; have h4 := b4.isLt; have h5 := b5.isLt
  set tid := tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)
  have hm : tid.val - 32 = b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 *
    b5.val := by
    dsimp only [tid, tagOfList]; omega
  have hb0_eq : (tid.val - 32) % 2 = b0.val := by omega
  have hb1_eq : ((tid.val - 32) / 2) % 2 = b1.val := by omega
  have hb5_eq : (tid.val - 32) / 32 = b5.val := by omega
  have hd_eq : (if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) =
      (if Nat.beq b0.val b1.val then 1 else 0) := by rw [hb0_eq, hb1_eq]
  dsimp only [tailTagsPfx]
  cases rest with
  | nil =>
    have hb5_one : b5 = 1 := by
      f2 b5
      · simp [isCanon] at hc
      · rfl
    subst hb5_one
    have hdiv : Nat.beq ((tid.val - 32) / 32) 1 = true := by rw [hb5_eq]; rfl
    rw [hdiv, ite_eq_left rfl]
    have heq : (tagOfList [b1, b2, b3, b4, 1], if Nat.beq b0.val b1.val then 1 else 0) =
        (⟨16 + (tid.val - 32) / 2 % 16, by omega⟩,
          if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) :=
      Prod.ext (Fin.ext (by dsimp [tagOfList]; omega)) hd_eq.symm
    rw [heq]; exact List.mem_cons_self
  | cons b6 rest' =>
    have hmem_pair : ∀ (x : Fin 96 × ℕ) (xs : List (Fin 96 × ℕ)),
        x = (⟨32 + (tid.val - 32) / 2 % 32, by omega⟩,
              if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) ∨
        x = (⟨32 + (tid.val - 32) / 2 % 32 + 32, by omega⟩,
              if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) →
        x ∈ (⟨32 + (tid.val - 32) / 2 % 32, by omega⟩,
              if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) ::
            (⟨32 + (tid.val - 32) / 2 % 32 + 32, by omega⟩,
              if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) :: xs := by
      intro x xs h
      rcases h with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    have hcases : (tagOfList (b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest'),
        if Nat.beq b0.val b1.val then 1 else 0) =
        (⟨32 + (tid.val - 32) / 2 % 32, by omega⟩,
          if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) ∨
        (tagOfList (b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest'),
        if Nat.beq b0.val b1.val then 1 else 0) =
        (⟨32 + (tid.val - 32) / 2 % 32 + 32, by omega⟩,
          if Nat.beq ((tid.val - 32) % 2) (((tid.val - 32) / 2) % 2) then 1 else 0) := by
      f2 b6
      · exact Or.inl (Prod.ext (Fin.ext (by dsimp [tagOfList]; omega)) hd_eq.symm)
      · exact Or.inr (Prod.ext (Fin.ext (by dsimp [tagOfList]; omega)) hd_eq.symm)
    cases hdiv : Nat.beq ((tid.val - 32) / 32) 1 with
    | true => exact List.mem_cons_of_mem _ (hmem_pair _ [] hcases)
    | false => exact hmem_pair _ [] hcases

private def simBoxR : ℕ → Fin 6 → List (Fin 2) → BoxRes
  | 0, _, _ => .timeout
  | _ + 1, _, [] => .timeout
  | fuel + 1, q, a :: rest =>
    match cm q a with
    | none => .halt
    | some (none, _) => .timeout
    | some (some q₁, Stmt.write w Dir.right) => .exit 1 q₁ (w :: rest)
    | some (some q₁, Stmt.write w Dir.left) =>
      match simBoxR fuel q₁ rest with
      | .timeout => .timeout
      | .halt => .halt
      | .exit n₁ q₂ r₁ =>
        match simBoxR fuel q₂ (w :: r₁) with
        | .timeout => .timeout
        | .halt => .halt
        | .exit n₂ q' r' => .exit (1 + n₁ + n₂) q' r'

private theorem simBoxR_sound (fuel : ℕ) (q : Fin 6) (xs : List (Fin 2)) (t : zB) :
    match simBoxR fuel q xs with
    | .timeout => True
    | .halt => HaltsR q (xs +> t)
    | .exit n q' out => out.length = xs.length ∧ ExitR n q (xs +> t) q' (out +> t) := by
  induction fuel generalizing q xs with
  | zero => trivial
  | succ fuel ih =>
    cases xs with
    | nil => trivial
    | cons a rest =>
      dsimp only [simBoxR]
      cases htr : cm q a with
      | none =>
        dsimp only
        exact HaltsR.of_none (by simp [Turing.ListBlank.head_cons, htr])
      | some val =>
        rcases val with ⟨mq, st⟩
        cases mq with
        | none => exact True.intro
        | some q₁ =>
          rcases st with ⟨w, d⟩
          cases d with
          | right =>
            dsimp only
            refine ⟨rfl, ?_⟩
            have htr' : cm q (a >> (rest +> t)).head = some (some q₁, Stmt.write w Dir.right) := by
              simpa [Turing.ListBlank.head_cons] using htr
            simpa [listblank_append_cons, Turing.ListBlank.tail_cons] using ExitR.base htr'
          | left =>
            dsimp only
            have htr' : cm q (a >> (rest +> t)).head = some (some q₁, Stmt.write w Dir.left) := by
              simpa [Turing.ListBlank.head_cons] using htr
            have h1 := ih q₁ rest
            cases hs1 : simBoxR fuel q₁ rest with
            | timeout => exact True.intro
            | halt =>
              rw [hs1] at h1; dsimp only at h1 ⊢
              exact HaltsR.of_stepL htr' (by simpa [Turing.ListBlank.tail_cons] using h1)
            | exit n₁ q₂ out1 =>
              rw [hs1] at h1; dsimp only at h1 ⊢
              rcases h1 with ⟨hlen1, hex1⟩
              have h2 := ih q₂ (w :: out1)
              cases hs2 : simBoxR fuel q₂ (w :: out1) with
              | timeout => exact True.intro
              | halt =>
                rw [hs2] at h2; dsimp only at h2 ⊢
                exact HaltsR.of_bounce htr' (by simpa [Turing.ListBlank.tail_cons] using hex1)
                  (by simpa [listblank_append_cons] using h2)
              | exit n₂ q' out2 =>
                rw [hs2] at h2; dsimp only at h2 ⊢
                rcases h2 with ⟨hlen2, hex2⟩
                refine ⟨by simp [hlen2, hlen1], ?_⟩
                exact ExitR.bounce htr' (by simpa [Turing.ListBlank.tail_cons] using hex1)
                  (by simpa [listblank_append_cons] using hex2)

private def simExactR : ℕ → Fin 6 → List (Fin 2) → BoxRes
  | 0, _, _ => .timeout
  | fuel + 1, q, r =>
    match cm q (r.headD 0) with
    | none => .halt
    | some (none, _) => .timeout
    | some (some q₁, Stmt.write w Dir.right) => .exit 1 q₁ (ccons w r.tail)
    | some (some q₁, Stmt.write w Dir.left) =>
      match simExactR fuel q₁ r.tail with
      | .timeout => .timeout
      | .halt => .halt
      | .exit n₁ q₂ r₁ =>
        match simExactR fuel q₂ (ccons w r₁) with
        | .timeout => .timeout
        | .halt => .halt
        | .exit n₂ q' r' => .exit (1 + n₁ + n₂) q' r'

private theorem simExactR_sound (fuel : ℕ) (q : Fin 6) (r : List (Fin 2)) (hc : isCanon r = true) :
    match simExactR fuel q r with
    | .timeout => True
    | .halt => HaltsR q (mkLB r)
    | .exit n q' r' => isCanon r' = true ∧ ExitR n q (mkLB r) q' (mkLB r') := by
  induction fuel generalizing q r with
  | zero => trivial
  | succ fuel ih =>
    have hhd : (mkLB r).head = r.headD 0 := (mkLB_eq_cons_tail r).1
    have htl : (mkLB r).tail = mkLB r.tail := (mkLB_eq_cons_tail r).2
    have hcr_tail : isCanon r.tail = true := by
      cases r with | nil => rfl | cons _ _ => exact isCanon_tail hc
    dsimp only [simExactR]
    cases htr : cm q (r.headD 0) with
    | none =>
      dsimp only
      exact HaltsR.of_none (by rw [hhd]; exact htr)
    | some val =>
      rcases val with ⟨mq, st⟩
      cases mq with
      | none => exact True.intro
      | some q₁ =>
        rcases st with ⟨w, d⟩
        cases d with
        | right =>
          dsimp only
          refine ⟨isCanon_ccons w hcr_tail, ?_⟩
          have htr' : cm q (mkLB r).head = some (some q₁, Stmt.write w Dir.right) := by
            rw [hhd]; exact htr
          have hb := ExitR.base htr'
          rw [htl, ← mkLB_ccons] at hb; exact hb
        | left =>
          dsimp only
          have htr' : cm q (mkLB r).head = some (some q₁, Stmt.write w Dir.left) := by
            rw [hhd]; exact htr
          have h1 := ih q₁ r.tail hcr_tail
          cases hs1 : simExactR fuel q₁ r.tail with
          | timeout => exact True.intro
          | halt =>
            rw [hs1] at h1; dsimp only at h1 ⊢
            exact HaltsR.of_stepL htr' (by rw [htl]; exact h1)
          | exit n₁ q₂ out1 =>
            rw [hs1] at h1; dsimp only at h1 ⊢
            rcases h1 with ⟨hc1, hex1⟩
            have h2 := ih q₂ (ccons w out1) (isCanon_ccons w hc1)
            cases hs2 : simExactR fuel q₂ (ccons w out1) with
            | timeout => exact True.intro
            | halt =>
              rw [hs2] at h2; dsimp only at h2 ⊢
              rw [mkLB_ccons] at h2
              exact HaltsR.of_bounce htr' (by rw [htl]; exact hex1) h2
            | exit n₂ q' out2 =>
              rw [hs2] at h2; dsimp only at h2 ⊢
              rcases h2 with ⟨hc2, hex2⟩
              rw [mkLB_ccons] at hex2
              exact ⟨hc2, ExitR.bounce htr' (by rw [htl]; exact hex1) hex2⟩

private def idxR (q : Fin 6) (tid : Fin 96) : ℕ := q.val * 96 + tid.val

private noncomputable def specRList (i : ℕ) : List (Fin 6 × Fin 96 × ℤ) :=
  (selLR (Nat.ble i 287) (selLR (Nat.ble i 143) (selLR (Nat.ble i 71) (selLR (Nat.ble i 35) (selLR
    (Nat.ble i 17) (selLR (Nat.ble i 8) (selLR (Nat.ble i 4) (selLR (Nat.ble i 2) (selLR (Nat.ble i
      1) (selLR (Nat.ble i 0) [(1, 1, 0)] [(1, 5, 0)]) [(1, 3,
        1)]) (selLR (Nat.ble i 3) [(2, 72, 1)] [(1,
          5, -1)])) (selLR (Nat.ble i 6) (selLR (Nat.ble i 5) [(1, 21, 0)] [(1, 7,
            1)]) (selLR (Nat.ble i 7) [(1, 53, -2)] [(1,
              9, -1)]))) (selLR (Nat.ble i 13) (selLR (Nat.ble i 11) (selLR (Nat.ble i 10) (selLR
                (Nat.ble i 9) [(1, 13, 0)] [(1, 11, 1)]) [(1,
                  53, -1)]) (selLR (Nat.ble i 12) [(1, 13, -1)] [(0, 74,
                    -1)])) (selLR (Nat.ble i 15) (selLR (Nat.ble i 14) [(1, 15, 1)] [(2, 72,
                      -1)]) (selLR (Nat.ble i 16) [(1, 17, -1)] [(1, 21,
                        -2)])))) (selLR (Nat.ble i 26) (selLR (Nat.ble i 22) (selLR (Nat.ble i 20)
                          (selLR (Nat.ble i 19) (selLR (Nat.ble i 18) [(1, 19, 1)] [(0, 74,
                            -1)]) [(1, 21,
                              -1)]) (selLR (Nat.ble i 21) [(1, 53, 0)] [(1,
                                23, 1)])) (selLR (Nat.ble i 24) (selLR (Nat.ble i 23) [(1, 53, -2)]
    [(1, 25, -1)]) (selLR (Nat.ble i 25) [(1, 29, 0)] [(1, 27, 1)]))) (selLR (Nat.ble i 31) (selLR
    (Nat.ble i 29) (selLR (Nat.ble i 28) (selLR (Nat.ble i 27) [] [(1, 29, -1)]) [(1, 53, -2)])
    (selLR (Nat.ble i 30) [(1, 31, 1)] [(1, 53, -4)])) (selLR (Nat.ble i 33) (selLR (Nat.ble i 32)
    [(1, 33, -1)] [(1, 37, -2)]) (selLR (Nat.ble i 34) [(1, 35, 1)] [(0, 74, -3), (1, 53, -4), (2,
    32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)]))))) (selLR (Nat.ble i 53) (selLR (Nat.ble i 44)
    (selLR (Nat.ble i 40) (selLR (Nat.ble i 38) (selLR (Nat.ble i 37) (selLR (Nat.ble i 36) [(1, 37,
    -1)] [(1, 53, -2)]) [(1, 39, 1)]) (selLR (Nat.ble i 39) [(0, 74, -5), (1, 53, -4), (2, 32, -3),
    (2, 48, -3), (2, 64, -3), (2, 72, -3)] [(1, 41, -1)])) (selLR (Nat.ble i 42) (selLR (Nat.ble i
    41) [(1, 45, 0)] [(1, 43, 1)]) (selLR (Nat.ble i 43) [(0, 74, -3), (1, 53, -2), (2, 32, -1), (2,
    48, -1), (2, 64, -1), (2, 72, -1)] [(1, 45, -1)]))) (selLR (Nat.ble i 49) (selLR (Nat.ble i 47)
    (selLR (Nat.ble i 46) (selLR (Nat.ble i 45) [(0, 74, -1), (1, 53, 0), (2, 32, 1), (2, 48, 1),
    (2, 64, 1), (2, 72, 1)] [(1, 47, 1)]) [(0, 74, -3), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2,
    64, -1), (2, 72, -1)]) (selLR (Nat.ble i 48) [(1, 49, -1)] [(1, 53, -2)])) (selLR (Nat.ble i 51)
    (selLR (Nat.ble i 50) [(1, 51, 1)] [(0, 74, -1), (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64,
    1), (2, 72, 1)]) (selLR (Nat.ble i 52) [(1, 53, -1)] [(0, 74, -1), (1, 53, 0), (2, 32, 1), (2,
    48, 1), (2, 64, 1), (2, 72, 1)])))) (selLR (Nat.ble i 62) (selLR (Nat.ble i 58) (selLR (Nat.ble
    i 56) (selLR (Nat.ble i 55) (selLR (Nat.ble i 54) [(1, 55, 1)] [(0, 74, -1), (1, 53, -2), (2,
    32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)]) [(1, 57, -1)]) (selLR (Nat.ble i 57) [(1, 61,
    0)] [(1, 59, 1)])) (selLR (Nat.ble i 60) (selLR (Nat.ble i 59) [] [(1, 61, -1)]) (selLR (Nat.ble
    i 61) [(0, 74, -1), (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, 1)] [(1, 63, 1)])))
    (selLR (Nat.ble i 67) (selLR (Nat.ble i 65) (selLR (Nat.ble i 64) (selLR (Nat.ble i 63) [(0, 74,
    -1), (1, 53, -4), (2, 32, -3), (2, 48, -3), (2, 64, -3), (2, 72, -3)] [(1, 65, -1)]) [(1, 69,
    -2)]) (selLR (Nat.ble i 66) [(1, 67, 1)] [(0, 74, -3), (1, 53, -2), (2, 32, -1), (2, 48, -1),
    (2, 64, -1), (2, 72, -1)])) (selLR (Nat.ble i 69) (selLR (Nat.ble i 68) [(1, 69, -1)] [(1, 85,
    0)]) (selLR (Nat.ble i 70) [(1, 71, 1)] [(0, 74, -3), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2,
    64, -1), (2, 72, -1)])))))) (selLR (Nat.ble i 107) (selLR (Nat.ble i 89) (selLR (Nat.ble i 80)
    (selLR (Nat.ble i 76) (selLR (Nat.ble i 74) (selLR (Nat.ble i 73) (selLR (Nat.ble i 72) [(1, 73,
    -1)] [(1, 77, 0)]) [(1, 75, 1)]) (selLR (Nat.ble i 75) [(0, 74, -1), (1, 53, 0), (2, 32, 1), (2,
    48, 1), (2, 64, 1), (2, 72, 1)] [(1, 77, -1)])) (selLR (Nat.ble i 78) (selLR (Nat.ble i 77) [(0,
    74, -1), (1, 53, 0), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, 1)] [(1, 79, 1)]) (selLR
    (Nat.ble i 79) [(0, 74, -3), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)]
    [(1, 81, -1)]))) (selLR (Nat.ble i 85) (selLR (Nat.ble i 83) (selLR (Nat.ble i 82) (selLR
    (Nat.ble i 81) [(1, 85, -2)] [(1, 83, 1)]) [(0, 74, -3), (1, 53, 0), (2, 32, -1), (2, 48, -1),
    (2, 64, -1), (2, 72, -1)]) (selLR (Nat.ble i 84) [(1, 85, -1)] [(0, 74, -1), (1, 53, 0), (2, 32,
    1), (2, 48, 1), (2, 64, 1), (2, 72, 1)])) (selLR (Nat.ble i 87) (selLR (Nat.ble i 86) [(1, 87,
    1)] [(0, 74, -1), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)]) (selLR
    (Nat.ble i 88) [(1, 89, -1)] [(1, 93, 0)])))) (selLR (Nat.ble i 98) (selLR (Nat.ble i 94) (selLR
    (Nat.ble i 92) (selLR (Nat.ble i 91) (selLR (Nat.ble i 90) [(1, 91, 1)] []) [(1, 93, -1)])
    (selLR (Nat.ble i 93) [(0, 74, -1), (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, 1)]
    [(1, 95, 1)])) (selLR (Nat.ble i 96) (selLR (Nat.ble i 95) [(0, 74, -1), (1, 53, -4), (2, 32,
    -3), (2, 48, -3), (2, 64, -3), (2, 72, -3)] [(1, 53, 0)]) (selLR (Nat.ble i 97) [(0, 0, 0)] [(2,
    0, 0)]))) (selLR (Nat.ble i 103) (selLR (Nat.ble i 101) (selLR (Nat.ble i 100) (selLR (Nat.ble i
    99) [(0, 2, -1)] [(2, 0, -1)]) [(0, 4, 1)]) (selLR (Nat.ble i 102) [(2, 4, 0)] [(0, 6, -1)]))
    (selLR (Nat.ble i 105) (selLR (Nat.ble i 104) [(0, 74, -2)] [(0, 8, 1)]) (selLR (Nat.ble i 106)
    [(2, 8, 2)] [(0, 10, -1)]))))) (selLR (Nat.ble i 125) (selLR (Nat.ble i 116) (selLR (Nat.ble i
    112) (selLR (Nat.ble i 110) (selLR (Nat.ble i 109) (selLR (Nat.ble i 108) [] [(0, 12, 1)]) [(2,
    12, 0)]) (selLR (Nat.ble i 111) [(0, 14, -1)] [(1, 53, -3)])) (selLR (Nat.ble i 114) (selLR
    (Nat.ble i 113) [(0, 16, 1)] [(2, 16, 2)]) (selLR (Nat.ble i 115) [(0, 18, -1)] [(2, 32, 4)])))
    (selLR (Nat.ble i 121) (selLR (Nat.ble i 119) (selLR (Nat.ble i 118) (selLR (Nat.ble i 117) [(0,
    20, 1)] [(2, 20, 0)]) [(0, 22, -1)]) (selLR (Nat.ble i 120) [(1, 53, -3)] [(0, 24, 1)])) (selLR
    (Nat.ble i 123) (selLR (Nat.ble i 122) [(2, 24, 2)] [(0, 26, -1)]) (selLR (Nat.ble i 124) []
    [(0, 28, 1)])))) (selLR (Nat.ble i 134) (selLR (Nat.ble i 130) (selLR (Nat.ble i 128) (selLR
    (Nat.ble i 127) (selLR (Nat.ble i 126) [(2, 28, 0)] [(0, 30, -1)]) [(0, 74, -6), (1, 53, -5),
    (2, 32, -2), (2, 48, -4), (2, 64, -2), (2, 72, -4)]) (selLR (Nat.ble i 129) [(0, 32, 1)] [(2,
    32, 2)])) (selLR (Nat.ble i 132) (selLR (Nat.ble i 131) [(0, 34, -1)] [(2, 32, 2)]) (selLR
    (Nat.ble i 133) [(0, 36, 1)] [(2, 36, 0)]))) (selLR (Nat.ble i 139) (selLR (Nat.ble i 137)
    (selLR (Nat.ble i 136) (selLR (Nat.ble i 135) [(0, 38, -1)] [(0, 74, -2), (1, 53, -1), (2, 32,
    2), (2, 48, 0), (2, 64, 2), (2, 72, 0)]) [(0, 40, 1)]) (selLR (Nat.ble i 138) [(2, 40, 2)] [(0,
    42, -1)])) (selLR (Nat.ble i 141) (selLR (Nat.ble i 140) [] [(0, 44, 1)]) (selLR (Nat.ble i 142)
    [(2, 44, 0)] [(0, 46, -1)]))))))) (selLR (Nat.ble i 215) (selLR (Nat.ble i 179) (selLR (Nat.ble
    i 161) (selLR (Nat.ble i 152) (selLR (Nat.ble i 148) (selLR (Nat.ble i 146) (selLR (Nat.ble i
    145) (selLR (Nat.ble i 144) [(0, 74, -4), (1, 53, -3), (2, 32, 2), (2, 48, -2), (2, 64, 0), (2,
    72, -2)] [(0, 48, 1)]) [(2, 48, 2)]) (selLR (Nat.ble i 147) [(0, 50, -1)] [(0, 74, -2), (1, 53,
    -1), (2, 32, 4), (2, 48, 0), (2, 64, 2), (2, 72, 0)])) (selLR (Nat.ble i 150) (selLR (Nat.ble i
    149) [(0, 52, 1)] [(2, 52, 0)]) (selLR (Nat.ble i 151) [(0, 54, -1)] [(0, 74, -4), (1, 53, -3),
    (2, 32, 4), (2, 48, -2), (2, 64, 0), (2, 72, -2)]))) (selLR (Nat.ble i 157) (selLR (Nat.ble i
    155) (selLR (Nat.ble i 154) (selLR (Nat.ble i 153) [(0, 56, 1)] [(2, 56, 2)]) [(0, 58, -1)])
    (selLR (Nat.ble i 156) [] [(0, 60, 1)])) (selLR (Nat.ble i 159) (selLR (Nat.ble i 158) [(2, 60,
    0)] [(0, 62, -1)]) (selLR (Nat.ble i 160) [(0, 74, -4), (1, 53, -3), (2, 32, 0), (2, 48, -2),
    (2, 64, 0), (2, 72, -2)] [(0, 64, 1)])))) (selLR (Nat.ble i 170) (selLR (Nat.ble i 166) (selLR
    (Nat.ble i 164) (selLR (Nat.ble i 163) (selLR (Nat.ble i 162) [(2, 64, 2)] [(0, 66, -1)]) [(2,
    64, 2)]) (selLR (Nat.ble i 165) [(0, 68, 1)] [(2, 68, 0)])) (selLR (Nat.ble i 168) (selLR
    (Nat.ble i 167) [(0, 70, -1)] [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 0), (2, 64, 2), (2,
    72, 0)]) (selLR (Nat.ble i 169) [(0, 72, 1)] [(2, 72, 2)]))) (selLR (Nat.ble i 175) (selLR
    (Nat.ble i 173) (selLR (Nat.ble i 172) (selLR (Nat.ble i 171) [(0, 74, -1)] []) [(0, 76, 1)])
    (selLR (Nat.ble i 174) [(2, 76, 0)] [(0, 78, -1)])) (selLR (Nat.ble i 177) (selLR (Nat.ble i
    176) [(0, 74, -4), (1, 53, -3), (2, 32, 2), (2, 48, -2), (2, 64, 0), (2, 72, -2)] [(0, 80, 1)])
    (selLR (Nat.ble i 178) [(2, 80, 2)] [(0, 82, -1)]))))) (selLR (Nat.ble i 197) (selLR (Nat.ble i
    188) (selLR (Nat.ble i 184) (selLR (Nat.ble i 182) (selLR (Nat.ble i 181) (selLR (Nat.ble i 180)
    [(0, 74, -2), (1, 53, -1), (2, 32, 4), (2, 48, 0), (2, 64, 2), (2, 72, 0)] [(0, 84, 1)]) [(2,
    84, 0)]) (selLR (Nat.ble i 183) [(0, 86, -1)] [(0, 74, -4), (1, 53, -3), (2, 32, 4), (2, 48,
    -2), (2, 64, 0), (2, 72, -2)])) (selLR (Nat.ble i 186) (selLR (Nat.ble i 185) [(0, 88, 1)] [(2,
    88, 2)]) (selLR (Nat.ble i 187) [(0, 90, -1)] []))) (selLR (Nat.ble i 193) (selLR (Nat.ble i
    191) (selLR (Nat.ble i 190) (selLR (Nat.ble i 189) [(0, 92, 1)] [(2, 92, 0)]) [(0, 94, -1)])
    (selLR (Nat.ble i 192) [(0, 74, 0)] [(2, 0, 0)])) (selLR (Nat.ble i 195) (selLR (Nat.ble i 194)
    [(2, 0, 0)] [(2, 2, -1)]) (selLR (Nat.ble i 196) [(1, 53, -1)] [(2, 4, 1)])))) (selLR (Nat.ble i
    206) (selLR (Nat.ble i 202) (selLR (Nat.ble i 200) (selLR (Nat.ble i 199) (selLR (Nat.ble i 198)
    [] [(2, 6, -1)]) [(0, 74, -2)]) (selLR (Nat.ble i 201) [(2, 8, 1)] [(2, 64, 4)])) (selLR
    (Nat.ble i 204) (selLR (Nat.ble i 203) [(2, 10, -1)] [(0, 74, -2)]) (selLR (Nat.ble i 205) [(2,
    12, 1)] []))) (selLR (Nat.ble i 211) (selLR (Nat.ble i 209) (selLR (Nat.ble i 208) (selLR
    (Nat.ble i 207) [(2, 14, -1)] [(1, 53, -3)]) [(2, 16, 1)]) (selLR (Nat.ble i 210) [(2, 16, 2)]
    [(2, 18, -1)])) (selLR (Nat.ble i 213) (selLR (Nat.ble i 212) [(0, 74, -1)] [(2, 20, 1)]) (selLR
    (Nat.ble i 214) [] [(2, 22, -1)])))))) (selLR (Nat.ble i 251) (selLR (Nat.ble i 233) (selLR
    (Nat.ble i 224) (selLR (Nat.ble i 220) (selLR (Nat.ble i 218) (selLR (Nat.ble i 217) (selLR
    (Nat.ble i 216) [(2, 32, 2)] [(2, 24, 1)]) [(1, 53, -1)]) (selLR (Nat.ble i 219) [(2, 26, -1)]
    [(1, 53, -3)])) (selLR (Nat.ble i 222) (selLR (Nat.ble i 221) [(2, 28, 1)] []) (selLR (Nat.ble i
    223) [(2, 30, -1)] [(0, 74, -4)]))) (selLR (Nat.ble i 229) (selLR (Nat.ble i 227) (selLR
    (Nat.ble i 226) (selLR (Nat.ble i 225) [(2, 32, 1)] [(2, 32, 2)]) [(2, 34, -1)]) (selLR (Nat.ble
    i 228) [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)] [(2, 36,
    1)])) (selLR (Nat.ble i 231) (selLR (Nat.ble i 230) [] [(2, 38, -1)]) (selLR (Nat.ble i 232)
    [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)] [(2, 40, 1)]))))
    (selLR (Nat.ble i 242) (selLR (Nat.ble i 238) (selLR (Nat.ble i 236) (selLR (Nat.ble i 235)
    (selLR (Nat.ble i 234) [(2, 64, 4)] [(2, 42, -1)]) [(0, 74, -2), (1, 53, -3), (2, 32, 2), (2,
    48, 0), (2, 64, 0), (2, 72, -2)]) (selLR (Nat.ble i 237) [(2, 44, 1)] [])) (selLR (Nat.ble i
    240) (selLR (Nat.ble i 239) [(2, 46, -1)] [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2,
    64, 0), (2, 72, -2)]) (selLR (Nat.ble i 241) [(2, 48, 1)] [(2, 48, 2)]))) (selLR (Nat.ble i 247)
    (selLR (Nat.ble i 245) (selLR (Nat.ble i 244) (selLR (Nat.ble i 243) [(2, 50, -1)] [(0, 74, 0),
    (1, 53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 0)]) [(2, 52, 1)]) (selLR (Nat.ble i
    246) [] [(2, 54, -1)])) (selLR (Nat.ble i 249) (selLR (Nat.ble i 248) [(0, 74, -2), (1, 53, -3),
    (2, 32, 2), (2, 48, 0), (2, 64, 0), (2, 72, -2)] [(2, 56, 1)]) (selLR (Nat.ble i 250) [(0, 74,
    0), (1, 53, -1), (2, 32, 4), (2, 48, 2), (2, 64, 4), (2, 72, 0)] [(2, 58, -1)]))))) (selLR
    (Nat.ble i 269) (selLR (Nat.ble i 260) (selLR (Nat.ble i 256) (selLR (Nat.ble i 254) (selLR
    (Nat.ble i 253) (selLR (Nat.ble i 252) [(0, 74, -2), (1, 53, -3), (2, 32, 2), (2, 48, 0), (2,
    64, 0), (2, 72, -2)] [(2, 60, 1)]) []) (selLR (Nat.ble i 255) [(2, 62, -1)] [(0, 74, -4), (1,
    53, -5), (2, 32, -2), (2, 48, -2), (2, 64, -2), (2, 72, -4)])) (selLR (Nat.ble i 258) (selLR
    (Nat.ble i 257) [(2, 64, 1)] [(2, 64, 2)]) (selLR (Nat.ble i 259) [(2, 66, -1)] [(0, 74, 0), (1,
    53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 0)]))) (selLR (Nat.ble i 265) (selLR
    (Nat.ble i 263) (selLR (Nat.ble i 262) (selLR (Nat.ble i 261) [(2, 68, 1)] []) [(2, 70, -1)])
    (selLR (Nat.ble i 264) [(0, 74, -2), (1, 53, -3), (2, 32, 2), (2, 48, 0), (2, 64, 0), (2, 72,
    -2)] [(2, 72, 1)])) (selLR (Nat.ble i 267) (selLR (Nat.ble i 266) [(0, 74, 0), (1, 53, -1), (2,
    32, 4), (2, 48, 2), (2, 64, 4), (2, 72, 0)] [(2, 74, -1)]) (selLR (Nat.ble i 268) [(0, 74, -2),
    (1, 53, -3), (2, 32, 4), (2, 48, 0), (2, 64, 0), (2, 72, -2)] [(2, 76, 1)])))) (selLR (Nat.ble i
    278) (selLR (Nat.ble i 274) (selLR (Nat.ble i 272) (selLR (Nat.ble i 271) (selLR (Nat.ble i 270)
    [] [(2, 78, -1)]) [(0, 74, -4), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)])
    (selLR (Nat.ble i 273) [(2, 80, 1)] [(2, 80, 2)])) (selLR (Nat.ble i 276) (selLR (Nat.ble i 275)
    [(2, 82, -1)] []) (selLR (Nat.ble i 277) [(2, 84, 1)] []))) (selLR (Nat.ble i 283) (selLR
    (Nat.ble i 281) (selLR (Nat.ble i 280) (selLR (Nat.ble i 279) [(2, 86, -1)] [(0, 74, -4), (1,
    53, -3), (2, 32, 0), (2, 48, -2), (2, 64, 0), (2, 72, -2)]) [(2, 88, 1)]) (selLR (Nat.ble i 282)
    [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 0), (2, 64, 2), (2, 72, 0)] [(2, 90, -1)]))
    (selLR (Nat.ble i 285) (selLR (Nat.ble i 284) [(0, 74, -4), (1, 53, -5), (2, 32, 4), (2, 48,
    -2), (2, 64, -2), (2, 72, -4)] [(2, 92, 1)]) (selLR (Nat.ble i 286) [] [(2, 94, -1)]))))))))
    (selLR (Nat.ble i 431) (selLR (Nat.ble i 359) (selLR (Nat.ble i 323) (selLR (Nat.ble i 305)
    (selLR (Nat.ble i 296) (selLR (Nat.ble i 292) (selLR (Nat.ble i 290) (selLR (Nat.ble i 289)
    (selLR (Nat.ble i 288) [(1, 21, 0)] [(2, 0, 0)]) [(0, 74, 0)]) (selLR (Nat.ble i 291) [] [(1,
    53, -1)])) (selLR (Nat.ble i 294) (selLR (Nat.ble i 293) [(2, 16, 3)] [(1, 53, -1)]) (selLR
    (Nat.ble i 295) [] [(0, 74, -2)]))) (selLR (Nat.ble i 301) (selLR (Nat.ble i 299) (selLR
    (Nat.ble i 298) (selLR (Nat.ble i 297) [(2, 8, 1)] [(1, 53, 0)]) []) (selLR (Nat.ble i 300) [(2,
    64, 2)] [(0, 74, -1)])) (selLR (Nat.ble i 303) (selLR (Nat.ble i 302) [(0, 74, -2)] []) (selLR
    (Nat.ble i 304) [(1, 53, -3)] [(2, 16, 1)])))) (selLR (Nat.ble i 314) (selLR (Nat.ble i 310)
    (selLR (Nat.ble i 308) (selLR (Nat.ble i 307) (selLR (Nat.ble i 306) [(2, 48, 2)] []) [(1, 53,
    -1)]) (selLR (Nat.ble i 309) [(2, 48, 3)] [(1, 53, -1)])) (selLR (Nat.ble i 312) (selLR (Nat.ble
    i 311) [] [(1, 53, -3)]) (selLR (Nat.ble i 313) [(2, 24, 1)] []))) (selLR (Nat.ble i 319) (selLR
    (Nat.ble i 317) (selLR (Nat.ble i 316) (selLR (Nat.ble i 315) [] [(1, 53, -3)]) [(2, 48, 1)])
    (selLR (Nat.ble i 318) [(1, 53, -3)] [])) (selLR (Nat.ble i 321) (selLR (Nat.ble i 320) [(1, 53,
    -5)] [(2, 32, 1)]) (selLR (Nat.ble i 322) [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2,
    64, 0), (2, 72, -2)] []))))) (selLR (Nat.ble i 341) (selLR (Nat.ble i 332) (selLR (Nat.ble i
    328) (selLR (Nat.ble i 326) (selLR (Nat.ble i 325) (selLR (Nat.ble i 324) [(0, 74, -4), (1, 53,
    -3), (2, 32, -2), (2, 48, -2), (2, 64, -2), (2, 72, -2)] [(2, 48, 1)]) [(0, 74, -4), (1, 53,
    -3), (2, 32, 0), (2, 48, -2), (2, 64, 0), (2, 72, -2)]) (selLR (Nat.ble i 327) [] [(0, 74, -2),
    (1, 53, -1), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, 0)])) (selLR (Nat.ble i 330) (selLR
    (Nat.ble i 329) [(2, 40, 1)] [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 0), (2, 64, 2), (2,
    72, 0)]) (selLR (Nat.ble i 331) [] [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 0), (2, 64,
    2), (2, 72, 0)]))) (selLR (Nat.ble i 337) (selLR (Nat.ble i 335) (selLR (Nat.ble i 334) (selLR
    (Nat.ble i 333) [(0, 74, -1), (1, 53, 0), (2, 32, 3), (2, 48, 3), (2, 64, 3), (2, 72, 1)] [(0,
    74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 0), (2, 64, 2), (2, 72, 0)]) []) (selLR (Nat.ble i
    336) [(0, 74, -4), (1, 53, -3), (2, 32, -2), (2, 48, -2), (2, 64, -2), (2, 72, -2)] [(2, 48,
    1)])) (selLR (Nat.ble i 339) (selLR (Nat.ble i 338) [(0, 74, 0), (1, 53, -1), (2, 32, 2), (2,
    48, 2), (2, 64, 2), (2, 72, 0)] []) (selLR (Nat.ble i 340) [(0, 74, -2), (1, 53, -1), (2, 32,
    2), (2, 48, 0), (2, 64, 2), (2, 72, 0)] [(0, 74, -1), (1, 53, 0), (2, 32, 3), (2, 48, 3), (2,
    64, 3), (2, 72, 1)])))) (selLR (Nat.ble i 350) (selLR (Nat.ble i 346) (selLR (Nat.ble i 344)
    (selLR (Nat.ble i 343) (selLR (Nat.ble i 342) [(0, 74, -2), (1, 53, -1), (2, 32, 4), (2, 48, 0),
    (2, 64, 2), (2, 72, 0)] []) [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2,
    72, 0)]) (selLR (Nat.ble i 345) [(2, 56, 1)] [])) (selLR (Nat.ble i 348) (selLR (Nat.ble i 347)
    [] [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)]) (selLR (Nat.ble
    i 349) [(0, 74, -1), (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, -1)] [(0, 74, -4),
    (1, 53, -3), (2, 32, 4), (2, 48, -2), (2, 64, 0), (2, 72, -2)]))) (selLR (Nat.ble i 355) (selLR
    (Nat.ble i 353) (selLR (Nat.ble i 352) (selLR (Nat.ble i 351) [] [(1, 85, -3)]) [(2, 64, 1)])
    (selLR (Nat.ble i 354) [(0, 74, -2), (1, 53, -1), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72,
    0)] [])) (selLR (Nat.ble i 357) (selLR (Nat.ble i 356) [(0, 74, -2), (1, 53, -1), (2, 32, 0),
    (2, 48, 0), (2, 64, 0), (2, 72, 0)] [(2, 80, 3)]) (selLR (Nat.ble i 358) [(0, 74, -2), (1, 53,
    -1), (2, 32, 2), (2, 48, 0), (2, 64, 2), (2, 72, 0)] [])))))) (selLR (Nat.ble i 395) (selLR
    (Nat.ble i 377) (selLR (Nat.ble i 368) (selLR (Nat.ble i 364) (selLR (Nat.ble i 362) (selLR
    (Nat.ble i 361) (selLR (Nat.ble i 360) [(0, 74, -2), (1, 53, -1), (2, 32, 0), (2, 48, 0), (2,
    64, 0), (2, 72, 0)] [(2, 72, 1)]) [(0, 74, 0), (1, 53, 1), (2, 32, 2), (2, 48, 2), (2, 64, 2),
    (2, 72, 2)]) (selLR (Nat.ble i 363) [] [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 0), (2,
    64, 2), (2, 72, 0)])) (selLR (Nat.ble i 366) (selLR (Nat.ble i 365) [(0, 74, -1), (1, 53, 0),
    (2, 32, 3), (2, 48, 3), (2, 64, 3), (2, 72, 1)] [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48,
    0), (2, 64, 2), (2, 72, 0)]) (selLR (Nat.ble i 367) [] [(0, 74, -4), (1, 53, -3), (2, 32, -2),
    (2, 48, -2), (2, 64, -2), (2, 72, -2)]))) (selLR (Nat.ble i 373) (selLR (Nat.ble i 371) (selLR
    (Nat.ble i 370) (selLR (Nat.ble i 369) [(2, 80, 1)] [(0, 74, 0), (1, 53, 1), (2, 32, 2), (2, 48,
    2), (2, 64, 2), (2, 72, 2)]) []) (selLR (Nat.ble i 372) [(0, 74, -2), (1, 53, -1), (2, 32, 2),
    (2, 48, 0), (2, 64, 2), (2, 72, 0)] [(0, 74, -1), (1, 53, 0), (2, 32, 3), (2, 48, 3), (2, 64,
    3), (2, 72, 1)])) (selLR (Nat.ble i 375) (selLR (Nat.ble i 374) [(0, 74, -2), (1, 53, -1), (2,
    32, 4), (2, 48, 0), (2, 64, 2), (2, 72, 0)] []) (selLR (Nat.ble i 376) [(0, 74, -2), (1, 53,
    -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, 0)] [(2, 88, 1)])))) (selLR (Nat.ble i 386)
    (selLR (Nat.ble i 382) (selLR (Nat.ble i 380) (selLR (Nat.ble i 379) [] [(0, 74, -2), (1, 53,
    -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)]) (selLR (Nat.ble i 381) [(0, 74, -1), (1,
    53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, -1)] [(0, 74, -4), (1, 53, -3), (2, 32, 4),
    (2, 48, -2), (2, 64, 0), (2, 72, -2)])) (selLR (Nat.ble i 384) (selLR (Nat.ble i 383) [] [(0, 2,
    0)]) (selLR (Nat.ble i 385) [(1, 53, 0)] [(0, 10, 0)]))) (selLR (Nat.ble i 391) (selLR (Nat.ble
    i 389) (selLR (Nat.ble i 388) (selLR (Nat.ble i 387) [(0, 74, -1)] [(0, 6, 0)]) [(0, 74, 0)])
    (selLR (Nat.ble i 390) [(2, 48, 2)] [(1, 53, -2)])) (selLR (Nat.ble i 393) (selLR (Nat.ble i
    392) [(0, 10, -2)] [(2, 72, 1)]) (selLR (Nat.ble i 394) [(0, 74, 0)] [(0, 74, -1)]))))) (selLR
    (Nat.ble i 413) (selLR (Nat.ble i 404) (selLR (Nat.ble i 400) (selLR (Nat.ble i 398) (selLR
    (Nat.ble i 397) (selLR (Nat.ble i 396) [(0, 14, 0)] []) [(0, 74, -2)]) (selLR (Nat.ble i 399)
    [(0, 74, -3)] [(0, 18, -2)])) (selLR (Nat.ble i 402) (selLR (Nat.ble i 401) [(1, 53, -2)] [(0,
    26, 0)]) (selLR (Nat.ble i 403) [(1, 53, -2)] [(0, 22, 0)]))) (selLR (Nat.ble i 409) (selLR
    (Nat.ble i 407) (selLR (Nat.ble i 406) (selLR (Nat.ble i 405) [(0, 74, 1)] [(0, 74, -1)]) [(0,
    74, -2)]) (selLR (Nat.ble i 408) [(0, 26, -2)] [(1, 53, -2)])) (selLR (Nat.ble i 411) (selLR
    (Nat.ble i 410) [(1, 53, -1)] [(2, 32, 3)]) (selLR (Nat.ble i 412) [(0, 30, 0)] [])))) (selLR
    (Nat.ble i 422) (selLR (Nat.ble i 418) (selLR (Nat.ble i 416) (selLR (Nat.ble i 415) (selLR
    (Nat.ble i 414) [(2, 48, 0)] [(1, 53, -4)]) [(0, 34, -2)]) (selLR (Nat.ble i 417) [(0, 74, -5),
    (1, 53, -4), (2, 32, -3), (2, 48, -3), (2, 64, -3), (2, 72, -3)] [(0, 42, -2)])) (selLR (Nat.ble
    i 420) (selLR (Nat.ble i 419) [(0, 74, -3)] [(0, 38, 0)]) (selLR (Nat.ble i 421) [(0, 74, -1)]
    [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)]))) (selLR (Nat.ble i
    427) (selLR (Nat.ble i 425) (selLR (Nat.ble i 424) (selLR (Nat.ble i 423) [(0, 74, -3), (1, 53,
    -4), (2, 32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -3)] [(0, 42, -2)]) [(0, 74, -1), (1, 53,
    0), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, 1)]) (selLR (Nat.ble i 426) [(0, 74, 0)] [(0,
    74, -1), (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, -1)])) (selLR (Nat.ble i 429)
    (selLR (Nat.ble i 428) [(0, 46, 0)] []) (selLR (Nat.ble i 430) [(0, 74, -2), (1, 53, -3), (2,
    32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)] [(0, 74, -3), (1, 53, -4), (2, 32, 1), (2, 48, -1),
    (2, 64, -1), (2, 72, -3)]))))))) (selLR (Nat.ble i 503) (selLR (Nat.ble i 467) (selLR (Nat.ble i
    449) (selLR (Nat.ble i 440) (selLR (Nat.ble i 436) (selLR (Nat.ble i 434) (selLR (Nat.ble i 433)
    (selLR (Nat.ble i 432) [(0, 50, -2)] [(0, 74, -1), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2,
    64, -1), (2, 72, -1)]) [(0, 58, 0)]) (selLR (Nat.ble i 435) [(0, 74, -1), (1, 53, -2), (2, 32,
    1), (2, 48, 1), (2, 64, 1), (2, 72, -1)] [(0, 54, 0)])) (selLR (Nat.ble i 438) (selLR (Nat.ble i
    437) [(0, 74, 1), (1, 53, 0), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, 1)] [(0, 74, 0), (1,
    53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 0)]) (selLR (Nat.ble i 439) [(0, 74, -1),
    (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, -1)] [(0, 58, -2)]))) (selLR (Nat.ble i
    445) (selLR (Nat.ble i 443) (selLR (Nat.ble i 442) (selLR (Nat.ble i 441) [(0, 74, 1), (1, 53,
    -2), (2, 32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)] [(0, 74, 0), (1, 53, -1), (2, 32, 2),
    (2, 48, 2), (2, 64, 2), (2, 72, 0)]) [(0, 74, -1), (1, 53, -2), (2, 32, 3), (2, 48, 1), (2, 64,
    1), (2, 72, -1)]) (selLR (Nat.ble i 444) [(0, 62, 0)] [])) (selLR (Nat.ble i 447) (selLR
    (Nat.ble i 446) [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, -2)] [(0,
    74, -3), (1, 53, -4), (2, 32, 1), (2, 48, -1), (2, 64, -1), (2, 72, -3)]) (selLR (Nat.ble i 448)
    [(0, 66, -2)] [(0, 74, -3), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)]))))
    (selLR (Nat.ble i 458) (selLR (Nat.ble i 454) (selLR (Nat.ble i 452) (selLR (Nat.ble i 451)
    (selLR (Nat.ble i 450) [(0, 74, -2)] [(0, 74, -3), (1, 53, -4), (2, 32, -1), (2, 48, -1), (2,
    64, -1), (2, 72, -3)]) [(0, 70, 0)]) (selLR (Nat.ble i 453) [(0, 74, -1), (1, 53, -2), (2, 32,
    1), (2, 48, 1), (2, 64, 1), (2, 72, -1)] [(0, 74, 0), (1, 53, -1), (2, 32, 2), (2, 48, 2), (2,
    64, 2), (2, 72, 0)])) (selLR (Nat.ble i 456) (selLR (Nat.ble i 455) [(0, 74, -1), (1, 53, -2),
    (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, -1)] [(0, 74, -2)]) (selLR (Nat.ble i 457) [(0, 74,
    -1), (1, 53, 0), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, 1)] [(0, 74, 0), (1, 53, -1), (2,
    32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 0)]))) (selLR (Nat.ble i 463) (selLR (Nat.ble i 461)
    (selLR (Nat.ble i 460) (selLR (Nat.ble i 459) [(0, 74, -1), (1, 53, -2), (2, 32, 3), (2, 48, 1),
    (2, 64, 1), (2, 72, -1)] [(0, 78, 0)]) []) (selLR (Nat.ble i 462) [(0, 74, -2), (1, 53, -1), (2,
    32, 0), (2, 48, 0), (2, 64, 0), (2, 72, 0)] [(0, 74, -3), (1, 53, -4), (2, 32, 3), (2, 48, -1),
    (2, 64, -1), (2, 72, -3)])) (selLR (Nat.ble i 465) (selLR (Nat.ble i 464) [(0, 82, -2)] [(0, 74,
    -1), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2, 64, -1), (2, 72, -1)]) (selLR (Nat.ble i 466)
    [(0, 90, 0)] [(0, 74, -3), (1, 53, -2), (2, 32, 1), (2, 48, 1), (2, 64, 1), (2, 72, -1)])))))
    (selLR (Nat.ble i 485) (selLR (Nat.ble i 476) (selLR (Nat.ble i 472) (selLR (Nat.ble i 470)
    (selLR (Nat.ble i 469) (selLR (Nat.ble i 468) [(0, 86, 0)] [(0, 74, 1), (1, 53, 0), (2, 32, 1),
    (2, 48, 1), (2, 64, 1), (2, 72, 1)]) []) (selLR (Nat.ble i 471) [] [(0, 90, -2)])) (selLR
    (Nat.ble i 474) (selLR (Nat.ble i 473) [(0, 74, 1), (1, 53, -2), (2, 32, -1), (2, 48, -1), (2,
    64, -1), (2, 72, -1)] [(0, 74, -2), (1, 53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72,
    0)]) (selLR (Nat.ble i 475) [(0, 74, -3), (1, 53, -2), (2, 32, 1), (2, 48, -1), (2, 64, 1), (2,
    72, -1)] [(0, 94, 0)]))) (selLR (Nat.ble i 481) (selLR (Nat.ble i 479) (selLR (Nat.ble i 478)
    (selLR (Nat.ble i 477) [] [(0, 74, -2), (1, 53, -1), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72,
    0)]) [(0, 74, -5), (1, 53, -6), (2, 32, 3), (2, 48, -3), (2, 64, -3), (2, 72, -5)]) (selLR
    (Nat.ble i 480) [(2, 0, 0)] [])) (selLR (Nat.ble i 483) (selLR (Nat.ble i 482) [(2, 8, 2)] [])
    (selLR (Nat.ble i 484) [(2, 4, 0)] [])))) (selLR (Nat.ble i 494) (selLR (Nat.ble i 490) (selLR
    (Nat.ble i 488) (selLR (Nat.ble i 487) (selLR (Nat.ble i 486) [(0, 74, 0)] []) [(2, 8, 0)])
    (selLR (Nat.ble i 489) [] [(2, 72, 2)])) (selLR (Nat.ble i 492) (selLR (Nat.ble i 491) [] [(2,
    12, 0)]) (selLR (Nat.ble i 493) [] [(2, 72, 0)]))) (selLR (Nat.ble i 499) (selLR (Nat.ble i 497)
    (selLR (Nat.ble i 496) (selLR (Nat.ble i 495) [] [(2, 16, 0)]) []) (selLR (Nat.ble i 498) [(2,
    24, 2)] [])) (selLR (Nat.ble i 501) (selLR (Nat.ble i 500) [(2, 20, 0)] []) (selLR (Nat.ble i
    502) [(2, 72, 1)] [])))))) (selLR (Nat.ble i 539) (selLR (Nat.ble i 521) (selLR (Nat.ble i 512)
    (selLR (Nat.ble i 508) (selLR (Nat.ble i 506) (selLR (Nat.ble i 505) (selLR (Nat.ble i 504) [(2,
    24, 0)] []) [(1, 53, -1)]) (selLR (Nat.ble i 507) [] [(2, 28, 0)])) (selLR (Nat.ble i 510)
    (selLR (Nat.ble i 509) [] [(0, 74, -2)]) (selLR (Nat.ble i 511) [] [(2, 32, 0)]))) (selLR
    (Nat.ble i 517) (selLR (Nat.ble i 515) (selLR (Nat.ble i 514) (selLR (Nat.ble i 513) [] [(2, 40,
    0)]) []) (selLR (Nat.ble i 516) [(2, 36, 0)] [])) (selLR (Nat.ble i 519) (selLR (Nat.ble i 518)
    [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, 0)] []) (selLR (Nat.ble i
    520) [(2, 40, 0)] [])))) (selLR (Nat.ble i 530) (selLR (Nat.ble i 526) (selLR (Nat.ble i 524)
    (selLR (Nat.ble i 523) (selLR (Nat.ble i 522) [(2, 72, 2)] []) [(2, 44, 0)]) (selLR (Nat.ble i
    525) [] [(0, 74, -2), (1, 53, -3), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, 0)])) (selLR
    (Nat.ble i 528) (selLR (Nat.ble i 527) [] [(2, 48, 0)]) (selLR (Nat.ble i 529) [] [(2, 56,
    2)]))) (selLR (Nat.ble i 535) (selLR (Nat.ble i 533) (selLR (Nat.ble i 532) (selLR (Nat.ble i
    531) [] [(2, 52, 0)]) []) (selLR (Nat.ble i 534) [(0, 74, 0), (1, 53, -1), (2, 32, 2), (2, 48,
    2), (2, 64, 2), (2, 72, 2)] [])) (selLR (Nat.ble i 537) (selLR (Nat.ble i 536) [(2, 56, 0)] [])
    (selLR (Nat.ble i 538) [(0, 74, 0), (1, 53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 2)]
    []))))) (selLR (Nat.ble i 557) (selLR (Nat.ble i 548) (selLR (Nat.ble i 544) (selLR (Nat.ble i
    542) (selLR (Nat.ble i 541) (selLR (Nat.ble i 540) [(2, 60, 0)] []) [(0, 74, -2), (1, 53, -3),
    (2, 32, 0), (2, 48, 0), (2, 64, 0), (2, 72, 0)]) (selLR (Nat.ble i 543) [] [(2, 64, 0)])) (selLR
    (Nat.ble i 546) (selLR (Nat.ble i 545) [] [(2, 72, 0)]) (selLR (Nat.ble i 547) [] [(2, 68,
    0)]))) (selLR (Nat.ble i 553) (selLR (Nat.ble i 551) (selLR (Nat.ble i 550) (selLR (Nat.ble i
    549) [] [(0, 74, 0), (1, 53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 2)]) []) (selLR
    (Nat.ble i 552) [(2, 72, 0)] [])) (selLR (Nat.ble i 555) (selLR (Nat.ble i 554) [(0, 74, 0), (1,
    53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 2)] []) (selLR (Nat.ble i 556) [(2, 76, 0)]
    [])))) (selLR (Nat.ble i 566) (selLR (Nat.ble i 562) (selLR (Nat.ble i 560) (selLR (Nat.ble i
    559) (selLR (Nat.ble i 558) [(0, 74, -2), (1, 53, -1), (2, 32, 0), (2, 48, 0), (2, 64, 0), (2,
    72, 0)] []) [(2, 80, 0)]) (selLR (Nat.ble i 561) [] [(2, 88, 2)])) (selLR (Nat.ble i 564) (selLR
    (Nat.ble i 563) [] [(2, 84, 0)]) [])) (selLR (Nat.ble i 571) (selLR (Nat.ble i 569) (selLR
    (Nat.ble i 568) (selLR (Nat.ble i 567) [] [(2, 88, 0)]) []) (selLR (Nat.ble i 570) [(0, 74, 0),
    (1, 53, -1), (2, 32, 2), (2, 48, 2), (2, 64, 2), (2, 72, 0)] [])) (selLR (Nat.ble i 573) (selLR
    (Nat.ble i 572) [(2, 92, 0)] []) (selLR (Nat.ble i 574) [(0, 74, -4), (1, 53, -1), (2, 32, -2),
    (2, 48, -2), (2, 64, -2), (2, 72, -2)] [])))))))))

private noncomputable def uRVal (q : Fin 6) (tid : Fin 96) (q' : Fin 6) (tid' : Fin 96) : Option ℤ
  :=
  lookupMax96 (specRList (idxR q tid)) q' tid'

private noncomputable def phiR (i : ℕ) : ℕ :=
  (selN (Nat.ble i 287) (selN (Nat.ble i 143) (selN (Nat.ble i 71) (selN (Nat.ble i 35) (selN
    (Nat.ble i 17) 0 (selN (Nat.ble i 26) 0 (selN (Nat.ble i 31) 0 (selN (Nat.ble i 33) 0 (selN
      (Nat.ble i 34) 0 9))))) (selN (Nat.ble i 53) (selN (Nat.ble i 44) (selN (Nat.ble i 40) (selN
        (Nat.ble i 38) 0 (selN (Nat.ble i 39) 9 0)) (selN (Nat.ble i 42) 0 (selN (Nat.ble i 43) 9
          0))) (selN (Nat.ble i 49) (selN (Nat.ble i 47) (selN (Nat.ble i 46) (selN (Nat.ble i 45)
            9 0) 9) 0) (selN (Nat.ble i 51) (selN (Nat.ble i 50) 0 9) (selN (Nat.ble i 52) 0 9))))
              (selN (Nat.ble i 62) (selN (Nat.ble i 58) (selN (Nat.ble i 56) (selN (Nat.ble i 55)
                (selN (Nat.ble i 54) 0 9) 0) 0) (selN (Nat.ble i 60) 0 (selN (Nat.ble i 61) 9 0)))
                  (selN (Nat.ble i 67) (selN (Nat.ble i 65) (selN (Nat.ble i 64) (selN (Nat.ble i
                    63) 9 0) 0) (selN (Nat.ble i 66) 0 9)) (selN (Nat.ble i 69) 0 (selN (Nat.ble i
                      70) 0 9)))))) (selN (Nat.ble i 107) (selN (Nat.ble i 89) (selN (Nat.ble i 80)
                        (selN (Nat.ble i 76) (selN (Nat.ble i 74) 0 (selN (Nat.ble i 75) 9 0))
                          (selN (Nat.ble i 78) (selN (Nat.ble i 77) 9 0) (selN (Nat.ble i 79) 9
                            0))) (selN (Nat.ble i 85) (selN (Nat.ble i 83) (selN (Nat.ble i 82) 0
                              9) (selN (Nat.ble i 84) 0 9)) (selN (Nat.ble i 87) (selN (Nat.ble i
                                86) 0 9) 0))) (selN (Nat.ble i 98) (selN (Nat.ble i 94) (selN
    (Nat.ble i 92) 0 (selN (Nat.ble i 93) 9 0)) (selN (Nat.ble i 96) (selN (Nat.ble i 95) 9 0) 0))
    0)) (selN (Nat.ble i 125) 0 (selN (Nat.ble i 134) (selN (Nat.ble i 130) (selN (Nat.ble i 128)
    (selN (Nat.ble i 127) 0 12) 0) 0) (selN (Nat.ble i 139) (selN (Nat.ble i 137) (selN (Nat.ble i
    136) (selN (Nat.ble i 135) 0 12) 0) 0) 0))))) (selN (Nat.ble i 215) (selN (Nat.ble i 179) (selN
    (Nat.ble i 161) (selN (Nat.ble i 152) (selN (Nat.ble i 148) (selN (Nat.ble i 146) (selN (Nat.ble
    i 145) (selN (Nat.ble i 144) 12 0) 0) (selN (Nat.ble i 147) 0 12)) (selN (Nat.ble i 150) 0 (selN
    (Nat.ble i 151) 0 12))) (selN (Nat.ble i 157) 0 (selN (Nat.ble i 159) 0 (selN (Nat.ble i 160) 12
    0)))) (selN (Nat.ble i 170) (selN (Nat.ble i 166) 0 (selN (Nat.ble i 168) (selN (Nat.ble i 167)
    0 12) 0)) (selN (Nat.ble i 175) 0 (selN (Nat.ble i 177) (selN (Nat.ble i 176) 12 0) 0)))) (selN
    (Nat.ble i 197) (selN (Nat.ble i 188) (selN (Nat.ble i 184) (selN (Nat.ble i 182) (selN (Nat.ble
    i 181) (selN (Nat.ble i 180) 12 0) 0) (selN (Nat.ble i 183) 0 12)) 0) 0) 0)) (selN (Nat.ble i
    251) (selN (Nat.ble i 233) (selN (Nat.ble i 224) 0 (selN (Nat.ble i 229) (selN (Nat.ble i 227) 0
    (selN (Nat.ble i 228) 11 0)) (selN (Nat.ble i 231) 0 (selN (Nat.ble i 232) 8 0)))) (selN
    (Nat.ble i 242) (selN (Nat.ble i 238) (selN (Nat.ble i 236) (selN (Nat.ble i 235) (selN (Nat.ble
    i 234) 11 0) 11) 0) (selN (Nat.ble i 240) (selN (Nat.ble i 239) 0 6) 0)) (selN (Nat.ble i 247)
    (selN (Nat.ble i 245) (selN (Nat.ble i 244) (selN (Nat.ble i 243) 0 11) 0) 0) (selN (Nat.ble i
    249) (selN (Nat.ble i 248) 8 0) (selN (Nat.ble i 250) 11 0))))) (selN (Nat.ble i 269) (selN
    (Nat.ble i 260) (selN (Nat.ble i 256) (selN (Nat.ble i 254) (selN (Nat.ble i 253) (selN (Nat.ble
    i 252) 11 0) 0) (selN (Nat.ble i 255) 0 2)) (selN (Nat.ble i 258) 0 (selN (Nat.ble i 259) 0
    11))) (selN (Nat.ble i 265) (selN (Nat.ble i 263) 0 (selN (Nat.ble i 264) 8 0)) (selN (Nat.ble i
    267) (selN (Nat.ble i 266) 11 0) (selN (Nat.ble i 268) 11 0)))) (selN (Nat.ble i 278) (selN
    (Nat.ble i 274) (selN (Nat.ble i 272) (selN (Nat.ble i 271) 0 8) 0) (selN (Nat.ble i 276) (selN
    (Nat.ble i 275) 0 11) 0)) (selN (Nat.ble i 283) (selN (Nat.ble i 281) (selN (Nat.ble i 280)
    (selN (Nat.ble i 279) 0 8) 0) (selN (Nat.ble i 282) 11 0)) (selN (Nat.ble i 285) (selN (Nat.ble
    i 284) 11 0) 0))))))) (selN (Nat.ble i 431) (selN (Nat.ble i 359) (selN (Nat.ble i 323) (selN
    (Nat.ble i 305) 0 (selN (Nat.ble i 314) 0 (selN (Nat.ble i 319) 0 (selN (Nat.ble i 321) 0 (selN
    (Nat.ble i 322) 12 0))))) (selN (Nat.ble i 341) (selN (Nat.ble i 332) (selN (Nat.ble i 328)
    (selN (Nat.ble i 326) (selN (Nat.ble i 325) (selN (Nat.ble i 324) 10 0) 12) (selN (Nat.ble i
    327) 0 8)) (selN (Nat.ble i 330) (selN (Nat.ble i 329) 0 12) (selN (Nat.ble i 331) 0 10))) (selN
    (Nat.ble i 337) (selN (Nat.ble i 335) (selN (Nat.ble i 334) (selN (Nat.ble i 333) 11 12) 0)
    (selN (Nat.ble i 336) 4 0)) (selN (Nat.ble i 339) (selN (Nat.ble i 338) 12 0) (selN (Nat.ble i
    340) 10 11)))) (selN (Nat.ble i 350) (selN (Nat.ble i 346) (selN (Nat.ble i 344) (selN (Nat.ble
    i 343) (selN (Nat.ble i 342) 12 0) 10) 0) (selN (Nat.ble i 348) (selN (Nat.ble i 347) 0 10)
    (selN (Nat.ble i 349) 11 12))) (selN (Nat.ble i 355) (selN (Nat.ble i 353) 0 (selN (Nat.ble i
    354) 12 0)) (selN (Nat.ble i 357) (selN (Nat.ble i 356) 10 0) (selN (Nat.ble i 358) 12 0))))))
    (selN (Nat.ble i 395) (selN (Nat.ble i 377) (selN (Nat.ble i 368) (selN (Nat.ble i 364) (selN
    (Nat.ble i 362) (selN (Nat.ble i 361) (selN (Nat.ble i 360) 8 0) 12) (selN (Nat.ble i 363) 0
    10)) (selN (Nat.ble i 366) (selN (Nat.ble i 365) 11 12) (selN (Nat.ble i 367) 0 4))) (selN
    (Nat.ble i 373) (selN (Nat.ble i 371) (selN (Nat.ble i 370) (selN (Nat.ble i 369) 0 12) 0) (selN
    (Nat.ble i 372) 10 11)) (selN (Nat.ble i 375) (selN (Nat.ble i 374) 12 0) (selN (Nat.ble i 376)
    10 0)))) (selN (Nat.ble i 386) (selN (Nat.ble i 382) (selN (Nat.ble i 380) (selN (Nat.ble i 379)
    0 10) (selN (Nat.ble i 381) 11 12)) 0) 0)) (selN (Nat.ble i 413) 0 (selN (Nat.ble i 422) (selN
    (Nat.ble i 418) (selN (Nat.ble i 416) 0 (selN (Nat.ble i 417) 11 0)) (selN (Nat.ble i 420) (selN
    (Nat.ble i 419) 11 0) (selN (Nat.ble i 421) 11 9))) (selN (Nat.ble i 427) (selN (Nat.ble i 425)
    (selN (Nat.ble i 424) (selN (Nat.ble i 423) 11 0) 11) (selN (Nat.ble i 426) 9 11)) (selN
    (Nat.ble i 429) 0 (selN (Nat.ble i 430) 9 11))))))) (selN (Nat.ble i 503) (selN (Nat.ble i 467)
    (selN (Nat.ble i 449) (selN (Nat.ble i 440) (selN (Nat.ble i 436) (selN (Nat.ble i 434) (selN
    (Nat.ble i 433) (selN (Nat.ble i 432) 0 11) 0) (selN (Nat.ble i 435) 11 0)) (selN (Nat.ble i
    438) (selN (Nat.ble i 437) 11 9) (selN (Nat.ble i 439) 11 0))) (selN (Nat.ble i 445) (selN
    (Nat.ble i 443) (selN (Nat.ble i 442) (selN (Nat.ble i 441) 11 9) 11) 0) (selN (Nat.ble i 447)
    (selN (Nat.ble i 446) 9 11) (selN (Nat.ble i 448) 0 11)))) (selN (Nat.ble i 458) (selN (Nat.ble
    i 454) (selN (Nat.ble i 452) (selN (Nat.ble i 451) (selN (Nat.ble i 450) 0 11) 0) (selN (Nat.ble
    i 453) 11 9)) (selN (Nat.ble i 456) (selN (Nat.ble i 455) 11 0) (selN (Nat.ble i 457) 11 9)))
    (selN (Nat.ble i 463) (selN (Nat.ble i 461) (selN (Nat.ble i 460) (selN (Nat.ble i 459) 11 0) 0)
    (selN (Nat.ble i 462) 9 11)) (selN (Nat.ble i 465) (selN (Nat.ble i 464) 0 11) (selN (Nat.ble i
    466) 0 11))))) (selN (Nat.ble i 485) (selN (Nat.ble i 476) (selN (Nat.ble i 472) (selN (Nat.ble
    i 470) (selN (Nat.ble i 469) (selN (Nat.ble i 468) 0 11) 9) (selN (Nat.ble i 471) 11 0)) (selN
    (Nat.ble i 474) (selN (Nat.ble i 473) 11 9) (selN (Nat.ble i 475) 11 0))) (selN (Nat.ble i 481)
    (selN (Nat.ble i 479) (selN (Nat.ble i 478) (selN (Nat.ble i 477) 0 9) 11) 0) 0)) 0)) (selN
    (Nat.ble i 539) (selN (Nat.ble i 521) (selN (Nat.ble i 512) 0 (selN (Nat.ble i 517) 0 (selN
    (Nat.ble i 519) (selN (Nat.ble i 518) 11 0) 0))) (selN (Nat.ble i 530) (selN (Nat.ble i 526)
    (selN (Nat.ble i 524) (selN (Nat.ble i 523) (selN (Nat.ble i 522) 11 0) 0) (selN (Nat.ble i 525)
    0 11)) 0) (selN (Nat.ble i 535) (selN (Nat.ble i 533) 0 (selN (Nat.ble i 534) 11 0)) (selN
    (Nat.ble i 537) 0 (selN (Nat.ble i 538) 11 0))))) (selN (Nat.ble i 557) (selN (Nat.ble i 548)
    (selN (Nat.ble i 544) (selN (Nat.ble i 542) (selN (Nat.ble i 541) 0 11) 0) 0) (selN (Nat.ble i
    553) (selN (Nat.ble i 551) (selN (Nat.ble i 550) (selN (Nat.ble i 549) 0 11) 0) 0) (selN
    (Nat.ble i 555) (selN (Nat.ble i 554) 11 0) 0))) (selN (Nat.ble i 566) (selN (Nat.ble i 562)
    (selN (Nat.ble i 560) (selN (Nat.ble i 559) (selN (Nat.ble i 558) 11 0) 0) 0) (selN (Nat.ble i
    564) 0 (selN (Nat.ble i 565) 0 11))) (selN (Nat.ble i 571) (selN (Nat.ble i 569) 0 (selN
    (Nat.ble i 570) 11 0)) (selN (Nat.ble i 573) 0 (selN (Nat.ble i 574) 11 0)))))))))

private noncomputable def isSolvedR (q : Fin 6) (tid : Fin 96) : Bool :=
  if tid.val < 32 then true
  else
    match simBoxR 6 q (pfxTagBox5 tid) with
    | .timeout => false
    | _ => true

private noncomputable def checkExactRQ (q : Fin 6) : Bool :=
  (List.finRange 32).all fun i =>
    let tid : Fin 96 := ⟨i.val, by omega⟩
    let bs := exactBits tid
    isCanon bs &&
    match simExactR 32 q bs with
    | .timeout => false
    | .halt => true
    | .exit _ qo out =>
      match uRVal q tid qo (tagOfList out) with
      | some v => decide ((defects out : ℤ) - (defects bs : ℤ) ≤ v)
      | none => false

private theorem checkExactR_0 : checkExactRQ 0 = true := by decide +kernel
private theorem checkExactR_1 : checkExactRQ 1 = true := by decide +kernel
private theorem checkExactR_2 : checkExactRQ 2 = true := by decide +kernel
private theorem checkExactR_3 : checkExactRQ 3 = true := by decide +kernel
private theorem checkExactR_4 : checkExactRQ 4 = true := by decide +kernel
private theorem checkExactR_5 : checkExactRQ 5 = true := by decide +kernel

private theorem checkExactR_ok (q : Fin 6) : checkExactRQ q = true := by
  f6 q
  · exact checkExactR_0
  · exact checkExactR_1
  · exact checkExactR_2
  · exact checkExactR_3
  · exact checkExactR_4
  · exact checkExactR_5

private noncomputable def checkBoxRQ (q : Fin 6) : Bool :=
  (List.finRange 64).all fun m =>
    let tid : Fin 96 := ⟨32 + m.val, by omega⟩
    let b5 := bitAt m.val 5
    match simBoxR 6 q (pfxTagBox5 tid) with
    | .timeout => true
    | .halt => true
    | .exit _ qo out5 =>
      let full6 := out5 ++ [b5]
      match uRVal q tid qo (tagOfList full6) with
      | some v => decide ((defects full6 : ℤ) - (defects (pfxTagBits tid) : ℤ) ≤ v)
      | none => false

private theorem checkBoxR_0 : checkBoxRQ 0 = true := by decide +kernel
private theorem checkBoxR_1 : checkBoxRQ 1 = true := by decide +kernel
private theorem checkBoxR_2 : checkBoxRQ 2 = true := by decide +kernel
private theorem checkBoxR_3 : checkBoxRQ 3 = true := by decide +kernel
private theorem checkBoxR_4 : checkBoxRQ 4 = true := by decide +kernel
private theorem checkBoxR_5 : checkBoxRQ 5 = true := by decide +kernel

private theorem checkBoxR_ok (q : Fin 6) : checkBoxRQ q = true := by
  f6 q
  · exact checkBoxR_0
  · exact checkBoxR_1
  · exact checkBoxR_2
  · exact checkBoxR_3
  · exact checkBoxR_4
  · exact checkBoxR_5

private noncomputable def checkRecRQ (q : Fin 6) : Bool :=
  (List.finRange 64).all fun m =>
    let tid : Fin 96 := ⟨32 + m.val, by omega⟩
    if isSolvedR q tid then true
    else
      let b0 := bitAt m.val 0
      match cm q b0 with
      | some (some nq, Stmt.write w Dir.left) =>
        (tailTagsPfx tid).all fun (rt, d_pop) =>
          (specRList (idxR nq rt)).all fun (q₂, r1t, d1) =>
            let mt_pair := cconsTag w r1t
            let mt := mt_pair.1
            let d_push := mt_pair.2
            (specRList (idxR q₂ mt)).all fun (qo, ot, d2) =>
              match uRVal q tid qo ot with
              | some v => decide ((d_push : ℤ) - (d_pop : ℤ) + d1 + d2 ≤ v)
              | none => false
      | _ => false

private theorem checkRecR_0 : checkRecRQ 0 = true := by decide +kernel
private theorem checkRecR_1 : checkRecRQ 1 = true := by decide +kernel
private theorem checkRecR_2 : checkRecRQ 2 = true := by decide +kernel
private theorem checkRecR_3 : checkRecRQ 3 = true := by decide +kernel
private theorem checkRecR_4 : checkRecRQ 4 = true := by decide +kernel
private theorem checkRecR_5 : checkRecRQ 5 = true := by decide +kernel

private theorem checkRecR_ok (q : Fin 6) : checkRecRQ q = true := by
  f6 q
  · exact checkRecR_0
  · exact checkRecR_1
  · exact checkRecR_2
  · exact checkRecR_3
  · exact checkRecR_4
  · exact checkRecR_5

private noncomputable def checkOutStatesR : Bool :=
  (List.finRange 6).all fun q =>
  (List.finRange 96).all fun tid =>
    (specRList (idxR q tid)).all fun (qo, _, _) => decide (qo.val < 3)

private theorem checkOutStatesR_ok : checkOutStatesR = true := by decide +kernel

private theorem uR_out_lt3 {q : Fin 6} {tid : Fin 96} {qo : Fin 6} {ot : Fin 96} {v : ℤ}
    (h : uRVal q tid qo ot = some v) : qo.val < 3 := by
  have hc := checkOutStatesR_ok
  simp only [checkOutStatesR, List.all_eq_true] at hc
  exact of_decide_eq_true (hc q (List.mem_finRange _) tid (List.mem_finRange _) (qo,
    ot, v) (lookupMax96_mem h))

private theorem tagOfList_append_five {out5 : List (Fin 2)} (hlen : out5.length = 5) (b5 : Fin 2)
  (rest : List (Fin 2)) :
    tagOfList (out5 ++ b5 :: rest) = tagOfList (out5 ++ [b5]) := by
  rcases out5 with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | _⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rfl
  · simp at hlen

private theorem ExitR.spec_and_defects :
    ∀ (n : ℕ) {q q' : Fin 6} {xs xs' : List (Fin 2)},
      isCanon xs = true → isCanon xs' = true →
      ExitR n q (mkLB xs) q' (mkLB xs') →
      ∃ u : ℤ, uRVal q (tagOfList xs) q' (tagOfList xs') = some u ∧
        (defects xs' : ℤ) - (defects xs : ℤ) ≤ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q q' xs xs' hcx hcx' hex
    rcases Nat.lt_or_ge (tagOfList xs).val 32 with hlt | hge
    · -- Exact tag (`tid < 32`)
      have hxs_eq : exactBits (tagOfList xs) = xs := exactBits_tagOfList hcx hlt
      have hc := checkExactR_ok q
      simp only [checkExactRQ, List.all_eq_true] at hc
      have hchk := hc ⟨(tagOfList xs).val, hlt⟩ (List.mem_finRange _)
      have htid_eq : (⟨(tagOfList xs).val, by omega⟩ : Fin 96) = tagOfList xs := Fin.ext rfl
      rw [htid_eq, hxs_eq] at hchk
      simp only [Bool.and_eq_true] at hchk
      have hs := simExactR_sound 32 q xs hcx
      cases hsim : simExactR 32 q xs with
      | timeout => rw [hsim] at hchk; exact Bool.noConfusion hchk.2
      | halt =>
        rw [hsim] at hs
        exact False.elim (hs.disjoint_exitR hex)
      | exit n0 qo out =>
        rw [hsim] at hs hchk
        dsimp only at hs hchk
        rcases hs with ⟨hcout, hex0⟩
        obtain ⟨_, hqo, hlout⟩ := hex0.unique hex
        subst hqo
        have hout_eq : out = xs' := mkLB_inj_canon hcout hcx' hlout
        subst hout_eq
        have hchk2 := hchk.2
        cases hu : uRVal q (tagOfList xs) qo (tagOfList out) with
        | none => rw [hu] at hchk2; exact Bool.noConfusion hchk2
        | some v =>
          rw [hu] at hchk2
          exact ⟨v, rfl, of_decide_eq_true hchk2⟩
    · -- Prefix tag (`tid ≥ 32`, `xs.length ≥ 6`)
      obtain ⟨b0, b1, b2, b3, b4, b5, rest, rfl, hpfx, hbox, eb0, eb5⟩ := pfxTagBits_of_ge32 hge
      set tid := tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)
      have hm_lt : tid.val - 32 < 64 := by have := tid.isLt; omega
      set m : Fin 64 := ⟨tid.val - 32, hm_lt⟩
      have htid_m : (⟨32 + m.val, by omega⟩ : Fin 96) = tid := Fin.ext (by dsimp [m]; omega)
      have hbox_eq : pfxTagBox5 tid = [b0, b1, b2, b3, b4] := hbox
      have hxs_split : mkLB (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) =
          [b0, b1, b2, b3, b4] +> mkLB (b5 :: rest) := rfl
      cases hsim : simBoxR 6 q (pfxTagBox5 tid) with
      | halt =>
        have hs := simBoxR_sound 6 q (pfxTagBox5 tid) (mkLB (b5 :: rest))
        rw [hsim, hbox_eq, ← hxs_split] at hs
        exact False.elim (hs.disjoint_exitR hex)
      | exit n0 qo out5 =>
        have hs := simBoxR_sound 6 q (pfxTagBox5 tid) (mkLB (b5 :: rest))
        rw [hsim, hbox_eq, ← hxs_split] at hs
        rcases hs with ⟨hlen5, hex0⟩
        rw [← mkLB_append] at hex0
        have hcr : isCanon (b5 :: rest) = true :=
          isCanon_tail (isCanon_tail (isCanon_tail (isCanon_tail (isCanon_tail hcx))))
        have hcout : isCanon (out5 ++ b5 :: rest) = true :=
          isCanon_append hcr (List.cons_ne_nil b5 rest)
        obtain ⟨_, hqo, hlout⟩ := hex0.unique hex
        subst hqo
        have hout_eq : out5 ++ b5 :: rest = xs' := mkLB_inj_canon hcout hcx' hlout
        subst hout_eq
        have hc := checkBoxR_ok q
        simp only [checkBoxRQ, List.all_eq_true] at hc
        have hchk := hc m (List.mem_finRange m)
        rw [htid_m, hsim] at hchk
        dsimp only at hchk
        have hlen5' : out5.length = 5 := by simpa [List.length] using hlen5
        have htag_eq : tagOfList (out5 ++ b5 :: rest) = tagOfList (out5 ++ [bitAt m.val 5]) := by
          rw [show bitAt m.val 5 = b5 from eb5]; exact tagOfList_append_five hlen5' b5 rest
        have hdef_out : defects (out5 ++ b5 :: rest) = defects (out5 ++ [b5]) + defects (b5 ::
          rest) :=
          defects_append out5 b5 rest
        have hdef_in : defects (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) =
            defects (pfxTagBits tid) + defects (b5 :: rest) := by
          rw [hpfx]; exact defects_append [b0, b1, b2, b3, b4] b5 rest
        cases hu : uRVal q tid qo (tagOfList (out5 ++ [bitAt m.val 5])) with
        | none => rw [hu] at hchk; exact Bool.noConfusion hchk
        | some v =>
          rw [hu] at hchk
          have hle : (defects (out5 ++ [bitAt m.val 5]) : ℤ) - (defects (pfxTagBits tid) : ℤ) ≤ v :=
            of_decide_eq_true hchk
          rw [htag_eq]
          refine ⟨v, hu, ?_⟩
          rw [show bitAt m.val 5 = b5 from eb5] at hle
          omega
      | timeout =>
 -- Recursive case (`136` states)!
        have hnot_s : isSolvedR q tid = false := by
          dsimp only [isSolvedR]
          rw [ite_eq_right (by omega), hsim]
        have hc := checkRecR_ok q
        simp only [checkRecRQ, List.all_eq_true] at hc
        have hchk := hc m (List.mem_finRange m)
        rw [htid_m, hnot_s] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rw [show bitAt m.val 0 = b0 from eb0] at hchk
        cases htr : cm q b0 with
        | none => rw [htr] at hchk; exact Bool.noConfusion hchk
        | some val =>
          rcases val with ⟨mq, st⟩
          cases mq with
          | none => rw [htr] at hchk; exact Bool.noConfusion hchk
          | some nq =>
            rcases st with ⟨w, d⟩
            cases d with
            | right => rw [htr] at hchk; exact Bool.noConfusion hchk
            | left =>
              rw [htr] at hchk
              dsimp only at hchk
              simp only [List.all_eq_true] at hchk
              generalize hl_in_eq : mkLB (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) = l_in at hex
              generalize hl_out_eq : mkLB xs' = l_out at hex
              cases hex with
              | base hbad =>
                rw [← hl_in_eq, mkLB_cons, Turing.ListBlank.head_cons, htr] at hbad; cases hbad
              | @bounce n₁ n₂ _ q₁ q₂ _ w' _ l₁ _ htr2 hex1 hex2 =>
                rw [← hl_in_eq, mkLB_cons, Turing.ListBlank.head_cons, htr] at htr2
                injection htr2 with hv; injection hv with hq1 hst1
                injection hq1 with hq1'; injection hst1 with hw' _
                subst hq1'; subst hw'
                rw [← hl_in_eq, mkLB_cons, Turing.ListBlank.tail_cons] at hex1
                rw [← hl_out_eq] at hex2
                obtain ⟨r1, hcr1, hr1⟩ := exists_canon_mkLB l₁
                subst hr1
                have hctail : isCanon (b1 :: b2 :: b3 :: b4 :: b5 :: rest) = true :=
                  isCanon_tail hcx
                have hn1_lt : n₁ < 1 + n₁ + n₂ := by have := hex2.pos; omega
                have hn2_lt : n₂ < 1 + n₁ + n₂ := by have := hex1.pos; omega
                obtain ⟨d1, hd1, hdef1⟩ := ih n₁ hn1_lt hctail hcr1 hex1
                have hcc : isCanon (ccons w r1) = true := isCanon_ccons w hcr1
                rw [← mkLB_ccons w r1] at hex2
                obtain ⟨d2, hd2, hdef2⟩ := ih n₂ hn2_lt hcc hcx' hex2
                have hmem := tailTagsPfx_mem hcx
                have hct := cconsTag_sound w hcr1
                have hb := hchk (tagOfList (b1 :: b2 :: b3 :: b4 :: b5 :: rest),
                  if Nat.beq b0.val b1.val then 1 else 0) hmem
                  (q₂, tagOfList r1, d1) (lookupMax96_mem hd1)
                  (q', tagOfList xs', d2) (lookupMax96_mem (by rw [← hct.1]; exact hd2))
                dsimp only at hb
                cases hu : uRVal q tid q' (tagOfList xs') with
                | none => rw [hu] at hb; exact Bool.noConfusion hb
                | some v =>
                  rw [hu] at hb
                  dsimp only at hb
                  have hle : ((cconsTag w (tagOfList r1)).2 : ℤ) -
                      ((if Nat.beq b0.val b1.val then 1 else 0) : ℕ) + d1 + d2 ≤ v :=
                        of_decide_eq_true hb
                  have hdef_in : defects (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) =
                      (if Nat.beq b0.val b1.val then 1 else 0) + defects (b1 :: b2 :: b3 :: b4 ::
                        b5 :: rest) := rfl
                  have hdef_cc := hct.2
                  refine ⟨v, rfl, ?_⟩
                  omega

private noncomputable def checkPhiRQ (q : Fin 6) : Bool :=
  (List.finRange 64).all fun m =>
    let tid : Fin 96 := ⟨32 + m.val, by omega⟩
    if isSolvedR q tid then true
    else
      let b0 := bitAt m.val 0
      match cm q b0 with
      | some (some nq, Stmt.write w Dir.left) =>
        (tailTagsPfx tid).all fun (rt, d_pop) =>
          (if isSolvedR nq rt then true
           else decide (phiR (idxR nq rt) ≤ phiR (idxR q tid) + 2 * d_pop)) &&
          ((specRList (idxR nq rt)).all fun (q₂, r1t, d1) =>
            let mt_pair := cconsTag w r1t
            let mt := mt_pair.1
            let d_push := mt_pair.2
            if isSolvedR q₂ mt then true
            else decide ((phiR (idxR q₂ mt) : ℤ) + 2 * (d_push : ℤ) + 2 * d1 + 1 ≤
              (phiR (idxR q tid) : ℤ) + 2 * (d_pop : ℤ)))
      | _ => false

private theorem checkPhiR_0 : checkPhiRQ 0 = true := by decide +kernel
private theorem checkPhiR_1 : checkPhiRQ 1 = true := by decide +kernel
private theorem checkPhiR_2 : checkPhiRQ 2 = true := by decide +kernel
private theorem checkPhiR_3 : checkPhiRQ 3 = true := by decide +kernel
private theorem checkPhiR_4 : checkPhiRQ 4 = true := by decide +kernel
private theorem checkPhiR_5 : checkPhiRQ 5 = true := by decide +kernel

private theorem checkPhiR_ok (q : Fin 6) : checkPhiRQ q = true := by
  f6 q
  · exact checkPhiR_0
  · exact checkPhiR_1
  · exact checkPhiR_2
  · exact checkPhiR_3
  · exact checkPhiR_4
  · exact checkPhiR_5

private theorem evalL_of_solved {q : Fin 6} {xs : List (Fin 2)} (hc : isCanon xs = true)
    (hs : isSolvedR q (tagOfList xs) = true) :
    HaltsR q (mkLB xs) ∨ ∃ n q' xs', isCanon xs' = true ∧ ExitR n q (mkLB xs) q' (mkLB xs') := by
  rcases Nat.lt_or_ge (tagOfList xs).val 32 with hlt | hge
  · have hxs_eq : exactBits (tagOfList xs) = xs := exactBits_tagOfList hc hlt
    have hok := checkExactR_ok q
    simp only [checkExactRQ, List.all_eq_true] at hok
    have hchk := hok ⟨(tagOfList xs).val, hlt⟩ (List.mem_finRange _)
    rw [show (⟨(tagOfList xs).val, by omega⟩ : Fin 96) = tagOfList xs from Fin.ext rfl,
      hxs_eq] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hsim_s := simExactR_sound 32 q xs hc
    cases hres : simExactR 32 q xs with
    | timeout => rw [hres] at hchk; exact Bool.noConfusion hchk.2
    | halt => rw [hres] at hsim_s; exact Or.inl hsim_s
    | exit n qo out => rw [hres] at hsim_s; exact Or.inr ⟨n, qo, out, hsim_s.1, hsim_s.2⟩
  · obtain ⟨b0, b1, b2, b3, b4, b5, rest, rfl, _, hbox, _, _⟩ := pfxTagBits_of_ge32 hge
    set tid := tagOfList (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest)
    dsimp only [isSolvedR] at hs
    rw [ite_eq_right (by omega)] at hs
    have hsim_s := simBoxR_sound 6 q (pfxTagBox5 tid) (mkLB (b5 :: rest))
    have hxs_sp : mkLB (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) = [b0, b1, b2, b3,
      b4] +> mkLB (b5 :: rest) := rfl
    cases hres : simBoxR 6 q (pfxTagBox5 tid) with
    | timeout => rw [hres] at hs; exact Bool.noConfusion hs
    | halt => rw [hres, hbox, ← hxs_sp] at hsim_s; exact Or.inl hsim_s
    | exit n qo out5 =>
      rw [hres, hbox, ← hxs_sp] at hsim_s
      rcases hsim_s with ⟨_, hex⟩
      rw [← mkLB_append] at hex
      have hcr : isCanon (b5 :: rest) = true :=
        isCanon_tail (isCanon_tail (isCanon_tail (isCanon_tail (isCanon_tail hc))))
      exact Or.inr ⟨n, qo, out5 ++ b5 :: rest, isCanon_append hcr (List.cons_ne_nil b5 rest), hex⟩

private theorem evalL_terminates_aux :
    ∀ (M : ℕ) (L : ℕ) (q : Fin 6) (xs : List (Fin 2)),
      isCanon xs = true →
      2 * defects xs + phiR (idxR q (tagOfList xs)) = M →
      xs.length = L →
      HaltsR q (mkLB xs) ∨ ∃ n q' xs', isCanon xs' = true ∧ ExitR n q (mkLB xs) q' (mkLB xs') := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ihM =>
    intro L
    induction L using Nat.strong_induction_on with
    | h L ihL =>
      intro q xs hc hM hL
      cases hsol : isSolvedR q (tagOfList xs) with
      | true => exact evalL_of_solved hc hsol
      | false =>
        have hge : 32 ≤ (tagOfList xs).val := by
          rcases Nat.lt_or_ge (tagOfList xs).val 32 with hlt | hge
          · dsimp only [isSolvedR] at hsol
            rw [ite_eq_left hlt] at hsol
            exact Bool.noConfusion hsol
          · exact hge
        obtain ⟨b0, b1, b2, b3, b4, b5, rest, rfl, _, _, eb0, _⟩ := pfxTagBits_of_ge32 hge
        set xs_full := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest
        set xs_tail := b1 :: b2 :: b3 :: b4 :: b5 :: rest
        set tid := tagOfList xs_full
        have hm_lt : tid.val - 32 < 64 := by have := tid.isLt; omega
        set m : Fin 64 := ⟨tid.val - 32, hm_lt⟩
        have htid_m : (⟨32 + m.val, by omega⟩ : Fin 96) = tid := Fin.ext (by dsimp [m]; omega)
        have hchk := checkPhiR_ok q
        simp only [checkPhiRQ, List.all_eq_true] at hchk
        have hq := hchk m (List.mem_finRange m)
        rw [htid_m, hsol] at hq
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        rw [show bitAt m.val 0 = b0 from eb0] at hq
        cases htr : cm q b0 with
        | none => rw [htr] at hq; exact Bool.noConfusion hq
        | some val =>
          rcases val with ⟨mq, st⟩
          cases mq with
          | none => rw [htr] at hq; exact Bool.noConfusion hq
          | some nq =>
            rcases st with ⟨w, d⟩
            cases d with
            | right => rw [htr] at hq; exact Bool.noConfusion hq
            | left =>
              rw [htr] at hq
              dsimp only at hq
              simp only [List.all_eq_true] at hq
              have hmem := tailTagsPfx_mem hc
              have hp := hq (tagOfList xs_tail, if Nat.beq b0.val b1.val then 1 else 0) hmem
              simp only [Bool.and_eq_true] at hp
              rcases hp with ⟨hp1, hp2⟩
              have hctail : isCanon xs_tail = true := isCanon_tail hc
              have htr' : cm q (mkLB xs_full).head = some (some nq, Stmt.write w Dir.left) := by
                simpa [xs_full, mkLB_cons, Turing.ListBlank.head_cons] using htr
              have hdef_in : defects xs_full = (if Nat.beq b0.val b1.val then 1 else 0) + defects
                xs_tail := rfl
              have hM_tid : 2 * defects xs_full + phiR (idxR q tid) = M := hM
              have hcall1 : HaltsR nq (mkLB xs_tail) ∨
                  ∃ n₁ q₂ r1, isCanon r1 = true ∧ ExitR n₁ nq (mkLB xs_tail) q₂ (mkLB r1) := by
                cases hsol1 : isSolvedR nq (tagOfList xs_tail) with
                | true => exact evalL_of_solved hctail hsol1
                | false =>
                  rw [hsol1] at hp1
                  simp only [Bool.false_eq_true, ↓reduceIte] at hp1
                  have hle1 : phiR (idxR nq (tagOfList xs_tail)) ≤
                      phiR (idxR q tid) + 2 * (if Nat.beq b0.val b1.val then 1 else 0) :=
                    of_decide_eq_true hp1
                  have hM1_le : 2 * defects xs_tail + phiR (idxR nq (tagOfList xs_tail)) ≤ M := by
                    omega
                  rcases Nat.lt_or_ge (2 * defects xs_tail + phiR (idxR nq (tagOfList xs_tail))) M
                    with hlt1 | hge1
                  · exact ihM _ hlt1 _ nq xs_tail hctail rfl rfl
                  · have hL1 : xs_tail.length < L := by rw [← hL]; simp [xs_full, xs_tail]
                    exact ihL _ hL1 nq xs_tail hctail (by omega) rfl
              rcases hcall1 with hh1 | ⟨n₁, q₂, r1, hcr1, hex1⟩
              · exact Or.inl (HaltsR.of_stepL htr'
                  (by simpa [xs_full, xs_tail, mkLB_cons, Turing.ListBlank.tail_cons] using hh1))
              · obtain ⟨d1, hd1, hdef1⟩ := ExitR.spec_and_defects n₁ hctail hcr1 hex1
                have hct := cconsTag_sound w hcr1
                have hcc : isCanon (ccons w r1) = true := isCanon_ccons w hcr1
                have hcall2 : HaltsR q₂ (mkLB (ccons w r1)) ∨
                    ∃ n₂ q' xs', isCanon xs' = true ∧
                      ExitR n₂ q₂ (mkLB (ccons w r1)) q' (mkLB xs') := by
                  cases hsol2 : isSolvedR q₂ (tagOfList (ccons w r1)) with
                  | true => exact evalL_of_solved hcc hsol2
                  | false =>
                    simp only [List.all_eq_true] at hp2
                    have h2 := hp2 (q₂, tagOfList r1, d1) (lookupMax96_mem hd1)
                    rw [← hct.1, hsol2] at h2
                    simp only [Bool.false_eq_true, ↓reduceIte] at h2
                    have hlt2_z := of_decide_eq_true h2
                    have hdef_cc := hct.2
                    have hM2_lt : 2 * defects (ccons w r1) + phiR (idxR q₂ (tagOfList (ccons w
                      r1))) < M := by
                      omega
                    exact ihM _ hM2_lt _ q₂ (ccons w r1) hcc rfl rfl
                rcases hcall2 with hh2 | ⟨n₂, q', xs', hcx', hex2⟩
                · rw [mkLB_ccons] at hh2
                  exact Or.inl (HaltsR.of_bounce htr'
                    (by simpa [xs_full, xs_tail, mkLB_cons,
                        Turing.ListBlank.tail_cons] using hex1) hh2)
                · rw [mkLB_ccons] at hex2
                  exact Or.inr ⟨1 + n₁ + n₂, q', xs', hcx',
                    ExitR.bounce htr'
                      (by simpa [xs_full, xs_tail, mkLB_cons,
                          Turing.ListBlank.tail_cons] using hex1) hex2⟩

private theorem evalL_terminates (q : Fin 6) (l : zB) :
    HaltsR q l ∨ ∃ n q' l', ExitR n q l q' l' ∧ q'.val < 3 := by
  obtain ⟨xs, hcx, rfl⟩ := exists_canon_mkLB l
  rcases evalL_terminates_aux _ _ q xs hcx rfl rfl with hh | ⟨n, q', xs', hcx', hex⟩
  · exact Or.inl hh
  · obtain ⟨u, hu, _⟩ := ExitR.spec_and_defects n hcx hcx' hex
    exact Or.inr ⟨n, q', mkLB xs', hex, uR_out_lt3 hu⟩

private theorem escape_right_list (xs : List (Fin 2)) :
    ∀ (q : Fin 6) (a : Fin 2) (L : zB),
      (∃ n c', multiStep cm ⟨some q, ⟨a, L, mkLB xs⟩⟩ n = some c' ∧ (step cm c').isNone) ∨
      (∃ n q' L', n ≥ xs.length + 1 ∧ q'.val < 3 ∧
        multiStep cm ⟨some q, ⟨a, L, mkLB xs⟩⟩ n = some ⟨some q', ⟨0, L', default⟩⟩) := by
  induction xs with
  | nil =>
    intro q a L
    rcases evalL_terminates q (a >> L) with hh | ⟨n, q', l', hex, hqlt⟩
    · obtain ⟨n, c', hms, hn⟩ := hh.run default
      exact Or.inl ⟨n, c', by simpa [mkLB_nil] using hms, hn⟩
    · have hrun := hex.run default
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head,
        default_tail] at hrun
      exact Or.inr ⟨n, q', l', hex.pos, hqlt, by simpa [mkLB_nil] using hrun⟩
  | cons b xs ih =>
    intro q a L
    rcases evalL_terminates q (a >> L) with hh | ⟨n₁, q₁, l₁, hex, _⟩
    · obtain ⟨n, c', hms, hn⟩ := hh.run (b >> mkLB xs)
      exact Or.inl ⟨n, c', by simpa [mkLB_cons] using hms, hn⟩
    · have hrun1 := hex.run (b >> mkLB xs)
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hrun1
      rcases ih q₁ b l₁ with ⟨n₂, c', hms2, hn⟩ | ⟨n₂, q₂, L₂, hn2, hq2, hms2⟩
      · exact Or.inl ⟨n₁ + n₂, c', multiStep_trans hrun1 hms2, hn⟩
      · exact Or.inr
          ⟨n₁ + n₂, q₂, L₂, by have := hex.pos; simp; omega, hq2, multiStep_trans hrun1 hms2⟩

-- ============================================================================
-- Section 6: Surjectivity of `(encLeft L).tail` onto `No1111`
-- ============================================================================

private theorem no1111_tail {t : zB} (h : No1111 t) : No1111 t.tail := by
  intro i ⟨h0, h1, h2, h3⟩
  exact h (i + 1) ⟨by rwa [Turing.ListBlank.nth_succ], by rwa [Turing.ListBlank.nth_succ],
    by rwa [Turing.ListBlank.nth_succ], by rwa [Turing.ListBlank.nth_succ]⟩

private theorem no1111_tail_cons {a : Fin 2} {t : zB} (h : No1111 (a >> t)) : No1111 t := by
  have := no1111_tail h
  rwa [Turing.ListBlank.tail_cons] at this

private theorem exists_encLeft_of_head0_no1111_aux :
    ∀ (n : ℕ) (xs : List (Fin 2)),
      xs.length = n →
      No1111 (mkLB xs) →
      ∃ L : List (ℕ × ℕ), encLeft L = (0 : Fin 2) >> mkLB xs := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hn hno
    cases xs with
    | nil => exact ⟨[], zero_cons_default.symm⟩
    | cons a rest =>
      f2 a
      · have hno_r : No1111 (mkLB rest) := no1111_tail_cons hno
        obtain ⟨L, hL⟩ := ih rest.length (by simp at hn; omega) rest rfl hno_r
        cases L with
        | nil =>
          refine ⟨[], ?_⟩
          change (default : zB) = (0 : Fin 2) >> ((0 : Fin 2) >> mkLB rest)
          have h0 : (0 : Fin 2) >> mkLB rest = default := hL.symm
          rw [h0, zero_cons_default]
        | cons p L' =>
          rcases p with ⟨a0, b0⟩
          refine ⟨(a0 + 1, b0) :: L', ?_⟩
          have hs := PairStack.encLeftParam_succ 0 1 1 1 1 3 a0 b0 L'
          change PairStack.encLeftParam 0 1 1 1 1 3 ((a0 + 1,
            b0) :: L') = (0 : Fin 2) >> ((0 : Fin 2) >> mkLB rest)
          simp only [show (([0] : List (Fin 2)) ^ 1) = [0] from rfl,
            listblank_append_cons, listblank_append_nil] at hs
          rw [hs,
            show PairStack.encLeftParam 0 1 1 1 1 3 ((a0, b0) :: L') = encLeft ((a0,
              b0) :: L') from rfl, hL]
      · cases rest with
        | nil => exact ⟨[(0, 0)], rfl⟩
        | cons b r1 =>
          f2 b
          · have hno_r : No1111 (mkLB r1) := no1111_tail_cons (no1111_tail_cons hno)
            obtain ⟨L, hL⟩ := ih r1.length (by simp at hn; omega) r1 rfl hno_r
            refine ⟨(0, 0) :: L, ?_⟩
            change (0 : Fin 2) >> ((1 : Fin 2) >> encLeft L) = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 :
              Fin 2) >> mkLB r1))
            rw [hL]
          · cases r1 with
            | nil => exact ⟨[(0, 1)], rfl⟩
            | cons c r2 =>
              f2 c
              · have hno_r : No1111 (mkLB r2) :=
                  no1111_tail_cons (no1111_tail_cons (no1111_tail_cons hno))
                obtain ⟨L, hL⟩ := ih r2.length (by simp at hn; omega) r2 rfl hno_r
                refine ⟨(0, 1) :: L, ?_⟩
                change (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)) =
                  (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> mkLB r2)))
                rw [hL]
              · cases r2 with
                | nil => exact ⟨[(0, 2)], rfl⟩
                | cons d r3 =>
                  f2 d
                  · have hno_r : No1111 (mkLB r3) :=
                      no1111_tail_cons (no1111_tail_cons (no1111_tail_cons (no1111_tail_cons hno)))
                    obtain ⟨L, hL⟩ := ih r3.length (by simp at hn; omega) r3 rfl hno_r
                    refine ⟨(0, 2) :: L, ?_⟩
                    change (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft
                      L))) =
                      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2)
                        >> mkLB r3))))
                    rw [hL]
                  · exfalso; exact hno 0 ⟨
                      by rw [nth0_eq, mkLB_cons, Turing.ListBlank.head_cons],
                      by rw [show (0 : ℕ) + 1 = 1 from rfl, nth1_eq, mkLB_cons,
                        Turing.ListBlank.tail_cons, mkLB_cons, Turing.ListBlank.head_cons],
                      by rw [show (0 : ℕ) + 2 = 2 from rfl, nth2_eq, mkLB_cons,
                        Turing.ListBlank.tail_cons, mkLB_cons, Turing.ListBlank.tail_cons,
                          mkLB_cons, Turing.ListBlank.head_cons],
                      by rw [show (0 : ℕ) + 3 = 3 from rfl, nth3_eq, mkLB_cons,
                        Turing.ListBlank.tail_cons, mkLB_cons, Turing.ListBlank.tail_cons,
                          mkLB_cons, Turing.ListBlank.tail_cons, mkLB_cons,
                            Turing.ListBlank.head_cons]⟩

private theorem exists_encLeft_tail_of_no1111 {t : zB} (h : No1111 t) :
    ∃ L : List (ℕ × ℕ), (encLeft L).tail = t := by
  obtain ⟨xs, rfl⟩ := exists_mkLB t
  obtain ⟨L, hL⟩ := exists_encLeft_of_head0_no1111_aux xs.length xs rfl h
  exact ⟨L, by rw [hL, Turing.ListBlank.tail_cons]⟩

-- ============================================================================
-- Section 7: Full-Sweep Closure, Transfer & Blank-Tape Reachability
-- ============================================================================

private theorem cm_0_0 : cm 0 0 = some (some 1, Stmt.write 1 Dir.right) := rfl
private theorem cm_1_0 : cm 1 0 = some (some 2, Stmt.write 1 Dir.left) := rfl
private theorem cm_2_0 : cm 2 0 = some (some 3, Stmt.write 1 Dir.left) := rfl

private theorem canon_stack_closed (m : StackMode) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ReachesPlus cm (evalCanonCfg m L R) cfg' ∧
      ((∃ m' L' R', cfg' = evalCanonCfg m' L' R') ∨ (step cm cfg').isNone) := by
  set c0 := evalCanonCfg m L R
  have hstep0 : ∃ c_s, step cm c0 = some c_s := by
    cases m
    · exact ⟨_, by simp [c0, evalCanonCfg, step, cModeState, cm_1_0]; rfl⟩
    · exact ⟨_, by simp [c0, evalCanonCfg, step, cModeState, cm_2_0]; rfl⟩
  have hL_not_none : ∀ c', multiStep cm c0 0 = some c' → ¬ (step cm c').isNone := by
    intro c' h0; simp only [multiStep_zero, Option.some.injEq] at h0; subst h0
    obtain ⟨cs, hcs⟩ := hstep0; rw [hcs]; simp
  obtain ⟨xsL, hxsL⟩ := exists_mkLB (applyView (.tail []) (encLeft L))
  have hc0_eq : c0 = ⟨some (cModeState m), ⟨0, mkLB xsL, applyView (.id []) (encRight R)⟩⟩ := by
    cases m <;> simp [c0, evalCanonCfg, cModeState, hxsL]
  rw [hc0_eq]
  rcases escape_left_list xsL (cModeState m) 0 (applyView (.id []) (encRight R)) with
    ⟨n₁, c', hms1, hn1⟩ | ⟨n₁, q₁, R₁, hn1_pos, hrun1⟩
  · have hpos : n₁ > 0 := by
      cases n₁ with
      | zero => exact absurd hn1 (hL_not_none c' (by rw [hc0_eq]; exact hms1))
      | succ _ => omega
    exact ⟨c', ⟨n₁, hpos, hms1⟩, Or.inr hn1⟩
  · set c₁ : Cfg (Fin 2) (Fin 6) := ⟨some q₁, ⟨0, default, R₁⟩⟩
    have hc1L : c₁.tape.left = default := rfl
    obtain ⟨xsR, hxsR⟩ := exists_mkLB R₁
    have hrun1' : multiStep cm
      ⟨some (cModeState m), ⟨0, mkLB xsL, applyView (.id []) (encRight R)⟩⟩ n₁ =
        some ⟨some q₁, ⟨0, default, mkLB xsR⟩⟩ := by rw [← hxsR]; exact hrun1
    rcases escape_right_list xsR q₁ 0 default with
      ⟨n₂, c', hms2, hn2⟩ | ⟨n₂, q₂, L₂, hn2_pos, hq2R, hrun2⟩
    · exact ⟨c', ⟨n₁ + n₂, by omega, multiStep_trans hrun1' hms2⟩, Or.inr hn2⟩
    · have hrun2_c1 : multiStep cm c₁ n₂ = some ⟨some q₂, ⟨0, L₂, default⟩⟩ := by
        simpa [c₁, hxsR] using hrun2
      f6 q₂
      · -- A (0): 1 extra step `A0 -> 1RB` -> B (1) = `.mB`
        have h1 : step cm ⟨some 0, ⟨0, L₂, default⟩⟩ = some
          ⟨some 1, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ := by
          simp [step, cm_0_0, Turing.Tape.move, Tape.write]
        have h1' : multiStep cm ⟨some 0, ⟨0, L₂, default⟩⟩ 1 = some
          ⟨some 1, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ := by
          rw [multiStep_one]; exact h1
        have hrun' : multiStep cm c₁ (n₂ + 1) = some ⟨some 1, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ :=
          multiStep_trans hrun2_c1 h1'
        have hno : No1111 ((1 : Fin 2) >> L₂) := left_no1111_of_default hc1L hrun'
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 1, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩,
          ⟨n₁ + (n₂ + 1), by omega, multiStep_trans hrun1 hrun'⟩,
          Or.inl ⟨.mB, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView, hL', encRight_nil]
      · -- B (1): already in `.mB`!
        have hno : No1111 L₂ := left_no1111_of_default hc1L hrun2_c1
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 1, ⟨0, L₂, default⟩⟩,
          ⟨n₁ + n₂, by omega, multiStep_trans hrun1 hrun2_c1⟩,
          Or.inl ⟨.mB, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView, hL', encRight_nil]
      · -- C (2): already in `.mC`!
        have hno : No1111 L₂ := left_no1111_of_default hc1L hrun2_c1
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 2, ⟨0, L₂, default⟩⟩,
          ⟨n₁ + n₂, by omega, multiStep_trans hrun1 hrun2_c1⟩,
          Or.inl ⟨.mC, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView, hL', encRight_nil]
      · exact absurd hq2R (by decide)
      · exact absurd hq2R (by decide)
      · exact absurd hq2R (by decide)

private def c2s : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5

private def fromCanonTape (t : Tape (Fin 2)) : Tape (Fin 2) := ⟨t.head, t.right, t.left⟩

private def fromCanonCfg (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map c2s, fromCanonTape c.tape⟩

private theorem step_fromCanon (c : Cfg (Fin 2) (Fin 6)) :
    step target_tm (fromCanonCfg c) = (step cm c).map fromCanonCfg := by
  rcases c with ⟨q, ⟨a, L, R⟩⟩
  cases q with
  | none => rfl
  | some q =>
    f6 q <;> f2 a <;>
      simp [step, cm, target_tm, fromCanonCfg, fromCanonTape, c2s, Turing.Tape.move, Tape.write]

private theorem multiStep_fromCanon {n : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : multiStep cm c₁ n = some c₂) :
    multiStep target_tm (fromCanonCfg c₁) n = some (fromCanonCfg c₂) := by
  induction n generalizing c₁ with
  | zero =>
    simp only [multiStep_zero, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [multiStep_succ] at h ⊢
    rcases hst : step cm c₁ with _ | c_mid
    · rw [hst, Option.bind_none] at h; cases h
    · rw [hst, Option.bind_some] at h
      rw [step_fromCanon, hst, Option.map_some, Option.bind_some]
      exact ih h

private theorem step_isNone_fromCanon {c : Cfg (Fin 2) (Fin 6)}
    (h : (step cm c).isNone) : (step target_tm (fromCanonCfg c)).isNone := by
  rw [step_fromCanon]
  cases hc : step cm c with
  | none => rfl
  | some _ => rw [hc] at h; exact Bool.noConfusion h

private theorem fromCanonCfg_eval (m : StackMode) (L R : List (ℕ × ℕ)) :
    fromCanonCfg (evalCanonCfg m L R) = evalStackCfg m R L := by
  cases m <;> simp [fromCanonCfg, fromCanonTape, evalCanonCfg, evalStackCfg, c2s, cModeState,
    modeState,
    encLeft_eq_encRight]

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', ReachesPlus target_tm cfg cfg' ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  obtain ⟨c', ⟨n, hn, hms⟩, hc'⟩ := canon_stack_closed m R L
  refine ⟨fromCanonCfg c', ⟨n, hn, ?_⟩, ?_⟩
  · rw [← fromCanonCfg_eval m R L]
    exact multiStep_fromCanon hms
  · rcases hc' with ⟨m', L', R', rfl⟩ | hnone
    · exact Or.inl ⟨m', R', L', fromCanonCfg_eval m' L' R'⟩
    · exact Or.inr (step_isNone_fromCanon hnone)

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : StackTuple 2)
        (g : StackTuple 2 → StackTuple 2)
        (f : List (StackTuple 2) → List (StackTuple 2)),
        (∀ s, s.length ≤ (f s).length) ∧
        ∀ z L R,
          ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R)
            (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : StackTuple 2)
        (g : StackTuple 2 → StackTuple 2)
        (f : List (StackTuple 2) → List (StackTuple 2)),
        (∀ s, s.length ≤ (f s).length) ∧
        ∀ z L R,
          ReachesPlus target_tm (evalStackCfg m L (x :: z :: R))
            (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.mC, .mC, (1, 0), id, fun L => (0, 1) :: L, fun s => by simp, ?_⟩
  intro z L R
  refine ⟨3, by omega, ?_⟩
  have hz : (encRight (z :: R)).head = 0 := by
    rcases z with ⟨a, b⟩; exact PairStack.encRightParam_head 0 1 1 1 1 3 (by omega) a b R
  have hR : (encRight ((1, 0) :: z :: R)).tail =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encRight (z :: R)).tail)) := by
    have h1 : encRight ((1,
      0) :: z :: R) = (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encRight (z :: R))) := rfl
    rw [h1, Turing.ListBlank.tail_cons]
    conv_lhs => rw [← Turing.ListBlank.cons_head_tail (encRight (z :: R)), hz]
  have hL : encLeft ((0,
    1) :: L) = (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)) := rfl
  simp only [evalStackCfg, modeState, applyView, listblank_append_nil, id]
  rw [hR, hL]
  rw [multiStep_succ, step]
  simp only [target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, Option.map_some, Option.bind_some]
  rw [multiStep_succ, step]
  simp only [target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, Option.map_some, Option.bind_some]
  rw [multiStep_one, step]
  simp only [target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, Option.map_some]

-- Fast concrete list-tape runner for `init_reaches_stack_system` (36 steps)
private def stepListCfg : Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2) →
    Option (Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2))
  | (none, _, _, _) => none
  | (some q, a, L, R) =>
    match target_tm q a with
    | none => none
    | some (q', Stmt.write w Dir.left) => some (q', L.headD 0, L.tail, w :: R)
    | some (q', Stmt.write w Dir.right) => some (q', R.headD 0, w :: L, R.tail)

private def toCfg : Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2) → Cfg (Fin 2) (Fin 6)
  | (q, a, L, R) => ⟨q, ⟨a, mkLB L, mkLB R⟩⟩

private theorem stepListCfg_sound (s s' : Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2))
    (h : stepListCfg s = some s') : step target_tm (toCfg s) = some (toCfg s') := by
  rcases s with ⟨q, a, L, R⟩
  cases q with
  | none => simp [stepListCfg] at h
  | some q =>
    simp only [stepListCfg] at h
    cases htr : target_tm q a with
    | none => rw [htr] at h; cases h
    | some val =>
      rcases val with ⟨q', st⟩
      rcases st with ⟨w, d⟩
      rw [htr] at h
      cases d <;> (
        simp only [Option.some.injEq] at h
        subst h
        simp only [toCfg, step, htr, Option.map_some, Turing.Tape.move, Tape.write,
          (mkLB_eq_cons_tail L).1, (mkLB_eq_cons_tail L).2,
          (mkLB_eq_cons_tail R).1, (mkLB_eq_cons_tail R).2, mkLB_cons]
      )

private def runListCfg (n : ℕ) (s : Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2)) :
    Option (Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2)) :=
  (Option.bind · stepListCfg)^[n] (some s)

private theorem runListCfg_sound (n : ℕ) (s s' : Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin
  2))
    (h : runListCfg n s = some s') : multiStep target_tm (toCfg s) n = some (toCfg s') := by
  induction n generalizing s with
  | zero =>
    simp only [runListCfg, Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    simp only [runListCfg, Function.iterate_succ_apply] at h
    cases h1 : stepListCfg s with
    | none =>
      rw [Option.bind_some, h1] at h
      have hnone : ∀ k, (Option.bind · stepListCfg)^[k] none = none := by
        intro k;
          induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply,
            Option.bind_none, ihk]
      rw [hnone] at h; cases h
    | some sm =>
      rw [Option.bind_some, h1] at h
      rw [multiStep_succ, stepListCfg_sound s sm h1, Option.bind_some]
      exact ih sm h

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (StackTuple 2)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧
      (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.mC, [], [(3, 0), (0, 0), (0, 0), (0, 0)], ?_, by decide,
    ⟨(3, 0), by simp, by decide⟩⟩
  refine ⟨36, by omega, ?_⟩
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) = toCfg (some 0, 0, [], []) := rfl
  rw [hinit]
  have hrun : runListCfg 36 (some 0, 0, [], []) =
      some (some (modeState .mC), 0, [], [0, 0, 0, 1, 0, 1, 0, 1, 0, 1]) := by decide +kernel
  have hms := runListCfg_sound 36 _ _ hrun
  have hL : mkLB [] = applyView (.id []) (encLeft []) := by
    have h1 : trim0 [] = [] := by decide
    rw [← mkLB_trim0 [], h1]; rfl
  have hR : mkLB [0, 0, 0, 1, 0, 1, 0, 1,
    0, 1] = applyView (.tail []) (encRight [(3, 0), (0, 0), (0, 0), (0, 0)]) := by
    have h1 : trim0 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1] = [0, 0, 0, 1, 0, 1, 0, 1, 0, 1] := by decide
    rw [← mkLB_trim0 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1], h1]; rfl
  simpa [toCfg, evalStackCfg, hL, hR] using hms
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, 0, 1, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl,
    audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    PairStack.blockEncodingParam 1 1 1 3 1 1 1 3 (by omega) (by omega) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) 0 1,
    audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH
