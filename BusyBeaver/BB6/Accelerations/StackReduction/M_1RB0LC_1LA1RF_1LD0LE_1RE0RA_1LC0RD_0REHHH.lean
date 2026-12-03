/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---`

Formal `HasStackReduction` proof for `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---`,
a 2-mode (`mC`, `mD`) `(3, 3)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`),
mirrored E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0REHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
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

-- ============================================================================
-- Section 1: Stack Mode & Encoding Definitions (`(0, 1)` polarity, `maxSep = 3`)
-- ============================================================================

private inductive StackMode where
  | mC
  | mD
deriving DecidableEq, Repr

@[simp] private def modeState : StackMode → Fin 6
  | .mC => 3
  | .mD => 0

@[simp] private def cModeState : StackMode → Fin 6
  | .mC => 2
  | .mD => 3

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
        rcases i with _ | _ | i
        · change ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)).nth 2 = 1 at c2
          simp only [nth_cons_succ, h0at] at c2
          exact absurd c2 (by decide)
        · change ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)).nth 2 = 1 at c1
          simp only [nth_cons_succ, h0at] at c1
          exact absurd c1 (by decide)
        · simp only [show (([1] : List (Fin 2)) ^ (1 + 1)) +>
            encLeft L = (1 : Fin 2) >> ((1 : Fin 2) >> encLeft L) from rfl,
            nth_cons_succ] at c0 c1 c2 c3
          exact hno i ⟨c0, c1, c2, c3⟩
      · intro i ⟨c0, c1, c2, c3⟩
        rcases i with _ | _ | _ | i
        · change ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L))).nth 3 = 1 at c3
          simp only [nth_cons_succ, h0at] at c3
          exact absurd c3 (by decide)
        · change ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L))).nth 3 = 1 at c2
          simp only [nth_cons_succ, h0at] at c2
          exact absurd c2 (by decide)
        · change ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L))).nth 3 = 1 at c1
          simp only [nth_cons_succ, h0at] at c1
          exact absurd c1 (by decide)
        · simp only [show (([1] : List (Fin 2)) ^ (1 + 2)) +>
            encLeft L = (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)) from rfl,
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
  ⟨[.mC, .mD], by decide, fun m => by cases m <;> simp⟩

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  refine ⟨modeState m, .id [], .tail [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 2: Canonical Machine & `ListBlank` / `List` Algebra
-- ============================================================================

private def cm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => none

private def evalCanonCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (cModeState m), ⟨0, applyView (.tail []) (encLeft L), applyView (.id []) (encRight R)⟩⟩

private def mkLB (xs : List (Fin 2)) : zB := xs +> (default : zB)

@[simp] private theorem mkLB_nil : mkLB [] = default := rfl
@[simp] private theorem mkLB_cons (a : Fin 2) (xs : List (Fin 2)) : mkLB (a :: xs) = a >> mkLB xs :=
  rfl

private theorem mkLB_eq_listBlank_mk (xs : List (Fin 2)) : mkLB xs = Turing.ListBlank.mk xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mkLB_cons, ih]
    rfl

private theorem exists_mkLB (t : zB) : ∃ xs : List (Fin 2), t = mkLB xs := by
  induction t using Quotient.inductionOn with
  | _ xs => exact ⟨xs, (mkLB_eq_listBlank_mk xs).symm⟩

private def trim0 : List (Fin 2) → List (Fin 2)
  | [] => []
  | a :: xs =>
    let r := trim0 xs
    if r.isEmpty && a == 0 then [] else a :: r

private def isCanon : List (Fin 2) → Bool
  | [] => true
  | [a] => a == 1
  | _ :: b :: xs => isCanon (b :: xs)

private theorem isCanon_trim0 (xs : List (Fin 2)) : isCanon (trim0 xs) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp only [trim0]
    cases hr : trim0 xs with
    | nil => f2 a <;> rfl
    | cons b ys =>
      simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, isCanon]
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
      · simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, mkLB_nil,
          mkLB_cons, ← ih]
        exact zero_cons_default.symm
      · simp [← ih]
    | cons b ys =>
      rw [hr] at ih
      simp [← ih]

private theorem exists_canon_mkLB (t : zB) : ∃ xs : List (Fin 2), isCanon xs = true ∧
  t = mkLB xs := by
  obtain ⟨xs, rfl⟩ := exists_mkLB t
  exact ⟨trim0 xs, isCanon_trim0 xs, (mkLB_trim0 xs).symm⟩

private theorem mkLB_pad3 (xs : List (Fin 2)) (h : xs.length ≤ 3) :
    mkLB xs = mkLB [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp [mkLB]
  · simp [mkLB]
  · simp [mkLB]
  · simp [mkLB]
  · simp at h

private theorem mkLB_eq_cons_tail (xs : List (Fin 2)) :
    (mkLB xs).head = xs.headD 0 ∧ (mkLB xs).tail = mkLB xs.tail := by
  cases xs with
  | nil => simp [mkLB]
  | cons a xs => simp [mkLB, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

private def pfx4 (t : zB) : Fin 16 :=
  ⟨(t.nth 0).val + 2 * (t.nth 1).val + 4 * (t.nth 2).val + 8 * (t.nth 3).val, by
    have := (t.nth 0).isLt; have := (t.nth 1).isLt; have := (t.nth 2).isLt; have := (t.nth 3).isLt;
      omega⟩

@[simp] private def join4 (b0 : Fin 2) (rm : Fin 16) : Fin 16 :=
  ⟨b0.val + 2 * (rm.val % 8), by have := b0.isLt; omega⟩

private theorem pfx4_eq_join4 (t : zB) : pfx4 t = join4 t.head (pfx4 t.tail) := by
  ext
  simp only [pfx4, join4, Turing.ListBlank.nth_zero, Turing.ListBlank.nth_succ]
  have h0 := (t.tail.nth 0).isLt; have h1 := (t.tail.nth 1).isLt
  have h2 := (t.tail.nth 2).isLt; have h3 := (t.tail.nth 3).isLt
  omega

private theorem pfx4_cons (b : Fin 2) (t : zB) : pfx4 (b >> t) = join4 b (pfx4 t) := by
  rw [pfx4_eq_join4, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

private theorem pfx4_tail_split (t : zB) :
    ∃ b4 : Fin 2, pfx4 t.tail =
      ⟨(pfx4 t).val / 2 + 8 * b4.val, by have := (pfx4 t).isLt; have := b4.isLt; omega⟩ := by
  refine ⟨t.tail.nth 3, ?_⟩
  ext
  simp only [pfx4, Turing.ListBlank.nth_zero, Turing.ListBlank.nth_succ]
  have h0 := t.head.isLt; have h1 := (t.tail.nth 0).isLt; have h2 := (t.tail.nth 1).isLt
  have h3 := (t.tail.nth 2).isLt; have h4 := (t.tail.nth 3).isLt
  omega

private def c111L : List (Fin 2) → ℕ
  | [] => 0
  | b0 :: rest =>
    (if b0 = 1 ∧ rest.headD 0 = 1 ∧ rest.tail.headD 0 = 1 then 1 else 0) + c111L rest

private theorem c111L_append_zero (xs : List (Fin 2)) : c111L (xs ++ [0]) = c111L xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases xs with _ | ⟨b, _ | ⟨c, t⟩⟩
    · f2 a <;> rfl
    · f2 a <;> f2 b <;> rfl
    · have : c111L ((a :: b :: c :: t) ++ [0]) = (if a = 1 ∧ b = 1 ∧
        c = 1 then 1 else 0) + c111L ((b :: c :: t) ++ [0]) := rfl
      rw [this, ih]; rfl

private theorem replicate_succ_append (k : ℕ) (a : Fin 2) :
    List.replicate (k + 1) a = List.replicate k a ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change a :: List.replicate (k + 1) a = (a :: List.replicate k a) ++ [a]
    rw [ih]; rfl

private theorem c111L_blankExtends {xs ys : List (Fin 2)} (h : Turing.BlankExtends xs ys) :
    c111L xs = c111L ys := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (default : Fin 2) = 0 from rfl, replicate_succ_append, ← List.append_assoc,
      c111L_append_zero]
    simpa [show (default : Fin 2) = 0 from rfl] using ih

private def c111 (t : zB) : ℕ :=
  Turing.ListBlank.liftOn t c111L (fun _ _ h => c111L_blankExtends h)

private theorem c111_mkLB (xs : List (Fin 2)) : c111 (mkLB xs) = c111L xs := by
  rw [mkLB_eq_listBlank_mk]; rfl

@[simp] private def fn3 (b0 : Fin 2) (rm : Fin 16) : ℤ :=
  if b0.val == 1 && rm.val % 4 == 3 then 1 else 0

private theorem c111_cons (b0 : Fin 2) (t : zB) :
    (c111 (b0 >> t) : ℤ) = fn3 b0 (pfx4 t) + (c111 t : ℤ) := by
  obtain ⟨xs, rfl⟩ := exists_mkLB t
  rw [← mkLB_cons, c111_mkLB, c111_mkLB]
  have h1 : (mkLB xs).nth 0 = xs.headD 0 := by
    cases xs with
    | nil => exact default_nth 0
    | cons a t => rw [mkLB_cons, Turing.ListBlank.nth_zero, Turing.ListBlank.head_cons]; rfl
  have h2 : (mkLB xs).nth 1 = xs.tail.headD 0 := by
    rcases xs with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact default_nth 1
    · rw [mkLB_cons, nth_cons_succ]; exact default_nth 0
    · rw [mkLB_cons, nth_cons_succ, mkLB_cons, Turing.ListBlank.nth_zero,
        Turing.ListBlank.head_cons]; rfl
  have hmod : (pfx4 (mkLB xs)).val % 4 = ((mkLB xs).nth 0).val + 2 * ((mkLB xs).nth 1).val := by
    simp only [pfx4]
    have := ((mkLB xs).nth 0).isLt; have := ((mkLB xs).nth 1).isLt
    have := ((mkLB xs).nth 2).isLt; have := ((mkLB xs).nth 3).isLt
    omega
  simp only [c111L, fn3, hmod, h1, h2]
  rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
  · f2 b0 <;> simp
  · f2 b0 <;> f2 x <;> simp
  · f2 b0 <;> f2 x <;> f2 y <;> simp

-- ============================================================================
-- Section 3: Exact `ExitL` and `c111` Conservation (`evalR_terminates`)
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
  induction h <;> omega

private theorem ExitL.run {n q r q' r'} (h : ExitL n q r q' r') (L : zB) :
    multiStep cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ n = some ⟨some q', ⟨L.head, L.tail, r'⟩⟩ := by
  induction h generalizing L with
  | @base q q' w r htr =>
    rw [multiStep_one, step]
    simp only [htr, Option.map_some, Turing.Tape.move, Tape.write]
  | @bounce n₁ n₂ q q₁ q₂ q' w r r₁ r' htr h₁ h₂ ih₁ ih₂ =>
    have hstep1 : step cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ =
        some ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩ := by
      simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
    have hstep2 := ih₁ (w >> L)
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hstep2
    have hstep3 := ih₂ L
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hstep3
    exact multiStep_trans (multiStep_trans (multiStep_one cm _ ▸ hstep1) hstep2) hstep3

private def HaltsGe0 (q : Fin 6) (r : zB) : Prop :=
  ∀ L : zB, ∃ n c', multiStep cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ n = some c' ∧
    (step cm c').isNone

private theorem HaltsGe0.of_none {q : Fin 6} {r : zB} (h : cm q r.head = none) : HaltsGe0 q r := by
  intro L; refine ⟨0, ⟨some q, ⟨r.head, L, r.tail⟩⟩, rfl, ?_⟩; simp [step, h]

private theorem HaltsGe0.of_stepR {q q₁ : Fin 6} {w : Fin 2} {r : zB}
    (htr : cm q r.head = some (some q₁, Stmt.write w Dir.right))
    (hh : HaltsGe0 q₁ r.tail) : HaltsGe0 q r := by
  intro L
  obtain ⟨n, c', hms, hn⟩ := hh (w >> L)
  have h1 : step cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ = some
    ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩ := by
    simp [step, htr, Turing.Tape.move, Tape.write]
  exact ⟨1 + n, c', multiStep_trans (multiStep_one cm _ ▸ h1) hms, hn⟩

private theorem HaltsGe0.of_bounce {n₁ : ℕ} {q q₁ q₂ : Fin 6} {w : Fin 2} {r r₁ : zB}
    (htr : cm q r.head = some (some q₁, Stmt.write w Dir.right))
    (he : ExitL n₁ q₁ r.tail q₂ r₁) (hh : HaltsGe0 q₂ (w >> r₁)) : HaltsGe0 q r := by
  intro L
  obtain ⟨n₂, c', hms, hn⟩ := hh L
  have h1 : step cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ = some
    ⟨some q₁, ⟨r.tail.head, w >> L, r.tail.tail⟩⟩ := by
    simp [step, htr, Turing.Tape.move, Tape.write]
  have h2 := he.run (w >> L)
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h2 hms
  exact ⟨1 + n₁ + n₂, c', multiStep_trans (multiStep_trans (multiStep_one cm _ ▸ h1) h2) hms, hn⟩

@[inline] private def selL5 (b : Bool) (t f : List (Fin 6 × Fin 16 × ℤ)) : List (Fin 6 × Fin 16 ×
  ℤ) :=
  match b with | true => t | false => f

@[inline] private def selN (b : Bool) (t f : ℕ) : ℕ :=
  match b with | true => t | false => f

private def idx5 (q : Fin 6) (b0 : Fin 2) (rm : Fin 16) : ℕ := q.val * 32 + b0.val * 16 + rm.val
private def idx4 (q : Fin 6) (m4 : Fin 16) : ℕ := q.val * 16 + m4.val

private def spec5List (i : ℕ) : List (Fin 6 × Fin 16 × ℤ) :=
  (selL5 (Nat.ble i 95)
  (selL5 (Nat.ble i 47)
    (selL5 (Nat.ble i 23)
      (selL5 (Nat.ble i 11)
        (selL5 (Nat.ble i 5)
          (selL5 (Nat.ble i 2)
            (selL5 (Nat.ble i 0) [(3, 4, 0)] (selL5 (Nat.ble i 1) [(5, 3, 1)] [(2, 10, 0)]))
            (selL5 (Nat.ble i 3)
              [(2, 2, 0)]
              (selL5 (Nat.ble i 4) [(3, 12, 0)] [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)])))
          (selL5 (Nat.ble i 8)
            (selL5 (Nat.ble i 6) [(3, 4, 1),
              (3, 8, 1)] (selL5 (Nat.ble i 7) [(2, 10, -1)] [(3, 4, 0)]))
            (selL5 (Nat.ble i 9)
              [(2, 2, -1), (2, 10, 1), (2, 12, -2), (3, 4, 0), (3, 8, 0), (5, 3, 1)]
              (selL5 (Nat.ble i 10) [(2, 10, 1)] [(2, 2, 0)]))))
        (selL5 (Nat.ble i 17)
          (selL5 (Nat.ble i 14)
            (selL5 (Nat.ble i 12)
              [(3, 12, 1)]
              (selL5 (Nat.ble i 13)
                [(2, 10, 0)]
                [(0, 5, -1), (0, 13, -1), (2, 2, 0), (2, 10, 0), (2, 12, -1), (3, 4, 0), (3, 8, 0),
                  (5, 3, -2)]))
            (selL5 (Nat.ble i 15) [(2, 10, -2)] (selL5 (Nat.ble i 16) [(2, 0, 0)] [(2, 2, 0)])))
          (selL5 (Nat.ble i 20)
            (selL5 (Nat.ble i 18) [(2, 4, 0)] (selL5 (Nat.ble i 19) [(2, 6, -1)] [(2, 8, 0)]))
            (selL5 (Nat.ble i 21) [(2, 10, 0)] (selL5 (Nat.ble i 22) [(2, 12, 0)] [(2, 14, -1)])))))
      (selL5 (Nat.ble i 35)
        (selL5 (Nat.ble i 29)
          (selL5 (Nat.ble i 26)
            (selL5 (Nat.ble i 24) [(2, 0, 0)] (selL5 (Nat.ble i 25) [(2, 2, 0)] [(2, 4, 0)]))
            (selL5 (Nat.ble i 27) [(2, 6, -1)] (selL5 (Nat.ble i 28) [(2, 8, 0)] [(2, 10, 0)])))
          (selL5 (Nat.ble i 32)
            (selL5 (Nat.ble i 30) [(2, 12, 0)] (selL5 (Nat.ble i 31) [(2, 14, -1)] [(2, 2, 0)]))
            (selL5 (Nat.ble i 33)
              [(0, 5, 0)]
              (selL5 (Nat.ble i 34) [(2, 6, 0)] [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)]))))
        (selL5 (Nat.ble i 41)
          (selL5 (Nat.ble i 38)
            (selL5 (Nat.ble i 36) [(2, 10, 0)] (selL5 (Nat.ble i 37) [(0, 13, 0)] [(2, 14, 1)]))
            (selL5 (Nat.ble i 39)
              [(0, 5, 0), (0, 6, -1), (0, 9, 0)]
              (selL5 (Nat.ble i 40) [(2, 2, 0)] [(0, 5, 0)])))
          (selL5 (Nat.ble i 44)
            (selL5 (Nat.ble i 42) [(2, 6, 0)] (selL5 (Nat.ble i 43) [(2, 10, 1)] [(2, 10, 0)]))
            (selL5 (Nat.ble i 45)
              [(0, 13, 1)]
              (selL5 (Nat.ble i 46)
                [(2, 14, 1)]
                [(0, 5, -1), (0, 6, -1), (0, 9, -1), (2, 2, 0), (2, 10, 0), (2, 12, 0), (3, 4, -1),
                  (3, 8, -1), (4, 1, -2), (4, 9, -2), (5, 3, 0)]))))))
    (selL5 (Nat.ble i 71)
      (selL5 (Nat.ble i 59)
        (selL5 (Nat.ble i 53)
          (selL5 (Nat.ble i 50)
            (selL5 (Nat.ble i 48)
              [(4, 9, 0)]
              (selL5 (Nat.ble i 49) [(0, 1, 0)] [(0, 5, 1), (0, 6, 1), (0, 9, -2), (4, 1, 0),
                (4, 9, 0)]))
            (selL5 (Nat.ble i 51) [(0, 5, -1)] (selL5 (Nat.ble i 52) [(0, 5, 1)] [(0, 9, 0)])))
          (selL5 (Nat.ble i 56)
            (selL5 (Nat.ble i 54) [(0, 5, 0)] (selL5 (Nat.ble i 55) [(0, 13, -2)] [(4, 9, 1)]))
            (selL5 (Nat.ble i 57)
              [(0, 1, 0)]
              (selL5 (Nat.ble i 58) [(0, 5, 1), (0, 6, 0), (0, 9, 1)] [(0, 5, -1)]))))
        (selL5 (Nat.ble i 65)
          (selL5 (Nat.ble i 62)
            (selL5 (Nat.ble i 60)
              [(0, 5, 0), (0, 6, -2), (0, 9, -1), (2, 2, 0), (2, 10, 0), (2, 12, 0), (4, 1, 1),
                (4, 9, 1), (5, 3, -1)]
              (selL5 (Nat.ble i 61) [(0, 9, 0)] [(0, 5, -1)]))
            (selL5 (Nat.ble i 63) [(0, 13, -2)] (selL5 (Nat.ble i 64) [(0, 1, 0)] [(0, 3, 0)])))
          (selL5 (Nat.ble i 68)
            (selL5 (Nat.ble i 66) [(0, 5, 0)] (selL5 (Nat.ble i 67) [(0, 7, 1)] [(0, 9, 0)]))
            (selL5 (Nat.ble i 69) [(0, 11, 0)] (selL5 (Nat.ble i 70) [(0, 13, 0)] [(0, 15, 1)])))))
      (selL5 (Nat.ble i 83)
        (selL5 (Nat.ble i 77)
          (selL5 (Nat.ble i 74)
            (selL5 (Nat.ble i 72) [(0, 1, 0)] (selL5 (Nat.ble i 73) [(0, 3, 0)] [(0, 5, 0)]))
            (selL5 (Nat.ble i 75) [(0, 7, 1)] (selL5 (Nat.ble i 76) [(0, 9, 0)] [(0, 11, 0)])))
          (selL5 (Nat.ble i 80)
            (selL5 (Nat.ble i 78) [(0, 13, 0)] (selL5 (Nat.ble i 79) [(0, 15, 1)] [(3, 0, 0)]))
            (selL5 (Nat.ble i 81) [(3, 2, 0)] (selL5 (Nat.ble i 82) [(3, 4, 0)] [(3, 6, -1)]))))
        (selL5 (Nat.ble i 89)
          (selL5 (Nat.ble i 86)
            (selL5 (Nat.ble i 84) [(3, 8, 0)] (selL5 (Nat.ble i 85) [(3, 10, 0)] [(3, 12, 0)]))
            (selL5 (Nat.ble i 87) [(3, 14, -1)] (selL5 (Nat.ble i 88) [(3, 0, 0)] [(3, 2, 0)])))
          (selL5 (Nat.ble i 92)
            (selL5 (Nat.ble i 90) [(3, 4, 0)] (selL5 (Nat.ble i 91) [(3, 6, -1)] [(3, 8, 0)]))
            (selL5 (Nat.ble i 93) [(3, 10,
              0)] (selL5 (Nat.ble i 94) [(3, 12, 0)] [(3, 14, -1)])))))))
  (selL5 (Nat.ble i 143)
    (selL5 (Nat.ble i 119)
      (selL5 (Nat.ble i 107)
        (selL5 (Nat.ble i 101)
          (selL5 (Nat.ble i 98)
            (selL5 (Nat.ble i 96) [(4, 1, 0)] (selL5 (Nat.ble i 97) [(4, 3, 0)] [(4, 5, 0)]))
            (selL5 (Nat.ble i 99) [(4, 7, 1)] (selL5 (Nat.ble i 100) [(4, 9, 0)] [(4, 11, 0)])))
          (selL5 (Nat.ble i 104)
            (selL5 (Nat.ble i 102) [(4, 13, 0)] (selL5 (Nat.ble i 103) [(4, 15, 1)] [(4, 1, 0)]))
            (selL5 (Nat.ble i 105) [(4, 3, 0)] (selL5 (Nat.ble i 106) [(4, 5, 0)] [(4, 7, 1)]))))
        (selL5 (Nat.ble i 113)
          (selL5 (Nat.ble i 110)
            (selL5 (Nat.ble i 108) [(4, 9, 0)] (selL5 (Nat.ble i 109) [(4, 11, 0)] [(4, 13, 0)]))
            (selL5 (Nat.ble i 111) [(4, 15, 1)] (selL5 (Nat.ble i 112) [(0, 5, 0)] [(2, 10, 2)])))
          (selL5 (Nat.ble i 116)
            (selL5 (Nat.ble i 114)
              [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)]
              (selL5 (Nat.ble i 115) [(5, 3, 0)] [(0, 13, 0)]))
            (selL5 (Nat.ble i 117)
              [(2, 2, 2), (2, 10, 2), (2, 12, 2), (3, 4, 2), (3, 8, 2), (5, 3, 2)]
              (selL5 (Nat.ble i 118)
                [(0, 5, 1), (0, 6, 0), (0, 9, 1)]
                [(2, 2, -1), (2, 10, -1), (2, 12, -1), (5, 3, -2)])))))
      (selL5 (Nat.ble i 131)
        (selL5 (Nat.ble i 125)
          (selL5 (Nat.ble i 122)
            (selL5 (Nat.ble i 120)
              [(0, 5, 0)]
              (selL5 (Nat.ble i 121)
                [(0, 5, 0), (0, 6, -1), (0, 9, 0), (2, 2, 2), (2, 10, 2), (2, 12, 2), (3, 4, -1),
                  (3, 8, -1), (5, 3, 1)]
                [(2, 10, 1)]))
            (selL5 (Nat.ble i 123)
              [(2, 2, -2), (2, 10, 0), (2, 12, -3), (3, 4, -1), (3, 8, -1), (5, 3, 0)]
              (selL5 (Nat.ble i 124) [(0, 13, 1)] [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)])))
          (selL5 (Nat.ble i 128)
            (selL5 (Nat.ble i 126)
              [(0, 5, 0), (0, 6, 0), (0, 9, 0), (2, 2, 1), (2, 10, 1), (2, 12, 1), (3, 4, 0),
                (3, 8, 0), (4, 1, -1), (4, 9, -1), (5, 3, 1)]
              (selL5 (Nat.ble i 127) [(2, 10, -3)] [(5, 3, 0)]))
            (selL5 (Nat.ble i 129)
              [(2, 10, 0)]
              (selL5 (Nat.ble i 130)
                [(5, 7, 1)]
                [(0, 5, -1), (0, 13, -1), (2, 2, 0), (2, 10, 0), (2, 12, -1), (3, 4, 2),
                  (3, 8, 2)]))))
        (selL5 (Nat.ble i 137)
          (selL5 (Nat.ble i 134)
            (selL5 (Nat.ble i 132)
              [(5, 11, 0)]
              (selL5 (Nat.ble i 133) [(3, 4, 1), (3, 8, 1)] [(5, 15, 2)]))
            (selL5 (Nat.ble i 135)
              [(0, 5, -1), (0, 13, -1), (3, 4, 0), (3, 8, -3)]
              (selL5 (Nat.ble i 136) [(5, 3, 0)] [(2, 10, 1)])))
          (selL5 (Nat.ble i 140)
            (selL5 (Nat.ble i 138)
              [(5, 7, 1)]
              (selL5 (Nat.ble i 139) [(0, 5, 2), (0, 13, 2), (3, 4, 2), (3, 8, 2)] [(5, 11, 0)]))
            (selL5 (Nat.ble i 141)
              [(0, 5, 0), (0, 13, 0), (2, 2, 1), (2, 10, 1), (2, 12, 0), (3, 4, 1), (3, 8, 1),
                (5, 3, -1)]
              (selL5 (Nat.ble i 142) [(5, 15, 2)] [(3, 4, -1), (3, 8, -1)]))))))
    (selL5 (Nat.ble i 167)
      (selL5 (Nat.ble i 155)
        (selL5 (Nat.ble i 149)
          (selL5 (Nat.ble i 146)
            (selL5 (Nat.ble i 144) [(5, 1, 0)] (selL5 (Nat.ble i 145) [(5, 3, 0)] [(5, 5, 0)]))
            (selL5 (Nat.ble i 147) [(5, 7, 0)] (selL5 (Nat.ble i 148) [(5, 9, 0)] [(5, 11, 0)])))
          (selL5 (Nat.ble i 152)
            (selL5 (Nat.ble i 150) [(5, 13, 0)] (selL5 (Nat.ble i 151) [(5, 15, 0)] [(5, 1, 0)]))
            (selL5 (Nat.ble i 153) [(5, 3, 0)] (selL5 (Nat.ble i 154) [(5, 5, 0)] [(5, 7, 0)]))))
        (selL5 (Nat.ble i 161)
          (selL5 (Nat.ble i 158)
            (selL5 (Nat.ble i 156) [(5, 9, 0)] (selL5 (Nat.ble i 157) [(5, 11, 0)] [(5, 13, 0)]))
            (selL5 (Nat.ble i 159) [(5, 15, 0)] (selL5 (Nat.ble i 160) [(0, 0, 0)] [(0, 2, 0)])))
          (selL5 (Nat.ble i 164)
            (selL5 (Nat.ble i 162) [(0, 4, 0)] (selL5 (Nat.ble i 163) [(0, 6, 0)] [(0, 8, 0)]))
            (selL5 (Nat.ble i 165) [(0, 10,
              0)] (selL5 (Nat.ble i 166) [(0, 12, 0)] [(0, 14, 0)])))))
      (selL5 (Nat.ble i 179)
        (selL5 (Nat.ble i 173)
          (selL5 (Nat.ble i 170)
            (selL5 (Nat.ble i 168) [(0, 0, 0)] (selL5 (Nat.ble i 169) [(0, 2, 0)] [(0, 4, 0)]))
            (selL5 (Nat.ble i 171) [(0, 6, 0)] (selL5 (Nat.ble i 172) [(0, 8, 0)] [(0, 10, 0)])))
          (selL5 (Nat.ble i 176)
            (selL5 (Nat.ble i 174) [(0, 12, 0)] (selL5 (Nat.ble i 175) [(0, 14, 0)] []))
            []))
        []))))

private def spec4List (i : ℕ) : List (Fin 6 × Fin 16 × ℤ) :=
  (selL5 (Nat.ble i 47)
  (selL5 (Nat.ble i 23)
    (selL5 (Nat.ble i 11)
      (selL5 (Nat.ble i 5)
        (selL5 (Nat.ble i 2)
          (selL5 (Nat.ble i 0)
            [(3, 4, 0)]
            (selL5 (Nat.ble i 1)
              [(2, 0, 0)]
              [(2, 2, -1), (2, 10, 1), (2, 12, -2), (3, 4, 0), (3, 8, 0), (5, 3, 1)]))
          (selL5 (Nat.ble i 3) [(2, 2, 0)] (selL5 (Nat.ble i 4) [(2, 10, 1)] [(2, 4, 0)])))
        (selL5 (Nat.ble i 8)
          (selL5 (Nat.ble i 6) [(2, 2, 0)] (selL5 (Nat.ble i 7) [(2, 6, -1)] [(3, 12, 1)]))
          (selL5 (Nat.ble i 9)
            [(2, 8, 0)]
            (selL5 (Nat.ble i 10) [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)] [(2, 10, 0)]))))
      (selL5 (Nat.ble i 17)
        (selL5 (Nat.ble i 14)
          (selL5 (Nat.ble i 12)
            [(0, 5, -1), (0, 13, -1), (2, 2, 0), (2, 10, 0), (2, 12, -1), (3, 4, 1), (3, 8, 1),
              (5, 3, -2)]
            (selL5 (Nat.ble i 13) [(2, 12, 0)] [(2, 10, -1)]))
          (selL5 (Nat.ble i 15) [(2, 14, -1)] (selL5 (Nat.ble i 16) [(2, 2, 0)] [(4, 9, 1)])))
        (selL5 (Nat.ble i 20)
          (selL5 (Nat.ble i 18) [(0, 5, 0)] (selL5 (Nat.ble i 19) [(0, 1, 0)] [(2, 6, 0)]))
          (selL5 (Nat.ble i 21)
            [(0, 5, 1), (0, 6, 1), (0, 9, 1), (4, 1, 0), (4, 9, 0)]
            (selL5 (Nat.ble i 22) [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)] [(0, 5, -1)])))))
    (selL5 (Nat.ble i 35)
      (selL5 (Nat.ble i 29)
        (selL5 (Nat.ble i 26)
          (selL5 (Nat.ble i 24)
            [(2, 10, 0)]
            (selL5 (Nat.ble i 25)
              [(0, 5, 1), (0, 6, -2), (0, 9, -1), (2, 2, 0), (2, 10, 0), (2, 12, 0), (4, 1, 1),
                (4, 9, 1), (5, 3, -1)]
              [(0, 13, 1)]))
          (selL5 (Nat.ble i 27) [(0, 9, 0)] (selL5 (Nat.ble i 28) [(2, 14, 1)] [(0, 5, 0)])))
        (selL5 (Nat.ble i 32)
          (selL5 (Nat.ble i 30)
            [(0, 5, 0), (0, 6, -1), (0, 9, 0), (2, 2, 0), (2, 10, 0), (2, 12, 0), (3, 4, -1),
              (3, 8, -1), (4, 1, -2), (4, 9, -2), (5, 3, 0)]
            (selL5 (Nat.ble i 31) [(0, 13, -2)] [(0, 1, 0)]))
          (selL5 (Nat.ble i 33) [(3, 0, 0)] (selL5 (Nat.ble i 34) [(0, 3, 0)] [(3, 2, 0)]))))
      (selL5 (Nat.ble i 41)
        (selL5 (Nat.ble i 38)
          (selL5 (Nat.ble i 36) [(0, 5, 0)] (selL5 (Nat.ble i 37) [(3, 4, 0)] [(0, 7, 1)]))
          (selL5 (Nat.ble i 39) [(3, 6, -1)] (selL5 (Nat.ble i 40) [(0, 9, 0)] [(3, 8, 0)])))
        (selL5 (Nat.ble i 44)
          (selL5 (Nat.ble i 42) [(0, 11, 0)] (selL5 (Nat.ble i 43) [(3, 10, 0)] [(0, 13, 0)]))
          (selL5 (Nat.ble i 45) [(3, 12, 0)] (selL5 (Nat.ble i 46) [(0, 15, 1)] [(3, 14, -1)]))))))
  (selL5 (Nat.ble i 71)
    (selL5 (Nat.ble i 59)
      (selL5 (Nat.ble i 53)
        (selL5 (Nat.ble i 50)
          (selL5 (Nat.ble i 48) [(4, 1, 0)] (selL5 (Nat.ble i 49) [(0, 5, 0)] [(4, 3, 0)]))
          (selL5 (Nat.ble i 51)
            [(0, 5, 0), (0, 6, -1), (0, 9, 0), (2, 2, 2), (2, 10, 2), (2, 12, 2), (3, 4, -1),
              (3, 8, -1), (5, 3, 1)]
            (selL5 (Nat.ble i 52) [(4, 5, 0)] [(2, 2, 1), (2, 10, 1), (2, 12, 1), (5, 3, 0)])))
        (selL5 (Nat.ble i 56)
          (selL5 (Nat.ble i 54)
            [(4, 7, 1)]
            (selL5 (Nat.ble i 55)
              [(2, 2, -2), (2, 10, 0), (2, 12, -3), (3, 4, -1), (3, 8, -1), (5, 3, 0)]
              [(4, 9, 0)]))
          (selL5 (Nat.ble i 57)
            [(0, 13, 1)]
            (selL5 (Nat.ble i 58)
              [(4, 11, 0)]
              [(2, 2, 2), (2, 10, 2), (2, 12, 2), (3, 4, 2), (3, 8, 2), (5, 3, 2)]))))
      (selL5 (Nat.ble i 65)
        (selL5 (Nat.ble i 62)
          (selL5 (Nat.ble i 60)
            [(4, 13, 0)]
            (selL5 (Nat.ble i 61)
              [(0, 5, 1), (0, 6, 0), (0, 9, 1), (2, 2, 1), (2, 10, 1), (2, 12, 1), (3, 4, 0),
                (3, 8, 0), (4, 1, -1), (4, 9, -1), (5, 3, 1)]
              [(4, 15, 1)]))
          (selL5 (Nat.ble i 63)
            [(2, 2, -1), (2, 10, -1), (2, 12, -1), (5, 3, -2)]
            (selL5 (Nat.ble i 64) [(5, 3, 0)] [(5, 1, 0)])))
        (selL5 (Nat.ble i 68)
          (selL5 (Nat.ble i 66) [(2, 10, 1)] (selL5 (Nat.ble i 67) [(5, 3, 0)] [(5, 7, 1)]))
          (selL5 (Nat.ble i 69)
            [(5, 5, 0)]
            (selL5 (Nat.ble i 70)
              [(0, 5, 2), (0, 13, 2), (2, 2, 0), (2, 10, 0), (2, 12, -1), (3, 4, 2), (3, 8, 2)]
              [(5, 7, 0)])))))
    (selL5 (Nat.ble i 83)
      (selL5 (Nat.ble i 77)
        (selL5 (Nat.ble i 74)
          (selL5 (Nat.ble i 72)
            [(5, 11, 0)]
            (selL5 (Nat.ble i 73)
              [(5, 9, 0)]
              [(0, 5, 0), (0, 13, 0), (2, 2, 1), (2, 10, 1), (2, 12, 0), (3, 4, 1), (3, 8, 1),
                (5, 3, -1)]))
          (selL5 (Nat.ble i 75) [(5, 11, 0)] (selL5 (Nat.ble i 76) [(5, 15, 2)] [(5, 13, 0)])))
        (selL5 (Nat.ble i 80)
          (selL5 (Nat.ble i 78)
            [(0, 5, -1), (0, 13, -1), (3, 4, 0), (3, 8, -1)]
            (selL5 (Nat.ble i 79) [(5, 15, 0)] [(0, 0, 0)]))
          (selL5 (Nat.ble i 81) [] (selL5 (Nat.ble i 82) [(0, 2, 0)] []))))
      (selL5 (Nat.ble i 89)
        (selL5 (Nat.ble i 86)
          (selL5 (Nat.ble i 84) [(0, 4, 0)] (selL5 (Nat.ble i 85) [] [(0, 6, 0)]))
          (selL5 (Nat.ble i 87) [] (selL5 (Nat.ble i 88) [(0, 8, 0)] [])))
        (selL5 (Nat.ble i 92)
          (selL5 (Nat.ble i 90) [(0, 10, 0)] (selL5 (Nat.ble i 91) [] [(0, 12, 0)]))
          (selL5 (Nat.ble i 93) [] (selL5 (Nat.ble i 94) [(0, 14, 0)] [])))))))

private def lookupMax (xs : List (Fin 6 × Fin 16 × ℤ)) (q' : Fin 6) (mo' : Fin 16) : Option ℤ :=
  xs.findSome? fun (a, b, v) => if a == q' && b == mo' then some v else none

private def u5Val (q : Fin 6) (b0 : Fin 2) (rm : Fin 16) (q' : Fin 6) (mo' : Fin 16) : Option ℤ :=
  lookupMax (spec5List (idx5 q b0 rm)) q' mo'

private def u4Val (q : Fin 6) (m4 : Fin 16) (q' : Fin 6) (mo' : Fin 16) : Option ℤ :=
  lookupMax (spec4List (idx4 q m4)) q' mo'

private theorem lookupMax_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List (α × β × ℤ)} {q' : α} {mo' : β} {v : ℤ}
    (h : (xs.findSome? fun (a, b, w) => if a == q' && b == mo' then some w else none) = some v) :
    (q', mo', v) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons p xs ih =>
    rcases p with ⟨a, b, w⟩
    simp only [List.findSome?_cons] at h
    by_cases hab : (a == q' && b == mo') = true
    · rw [ite_eq_left hab] at h
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, rfl⟩; subst h
      exact List.mem_cons_self
    · rw [ite_eq_right hab] at h
      exact List.mem_cons_of_mem _ (ih h)

private def checkSpec5Sub4 : Bool :=
  (List.finRange 6).all fun q =>
  (List.finRange 2).all fun b0 =>
  (List.finRange 16).all fun rm =>
    (spec5List (idx5 q b0 rm)).all fun (qo, mo, v5) =>
      match u4Val q (join4 b0 rm) qo mo with
      | some v4 => decide (v5 ≤ v4)
      | none => false

private theorem checkSpec5Sub4_ok : checkSpec5Sub4 = true := by decide

private theorem u5_le_u4 {q : Fin 6} {b0 : Fin 2} {rm : Fin 16} {qo : Fin 6} {mo : Fin 16} {v5 : ℤ}
    (h : u5Val q b0 rm qo mo = some v5) :
    ∃ v4 : ℤ, u4Val q (join4 b0 rm) qo mo = some v4 ∧ v5 ≤ v4 := by
  have hmem := lookupMax_mem h
  have hall := checkSpec5Sub4_ok
  simp only [checkSpec5Sub4, List.all_eq_true] at hall
  have hc := hall q (List.mem_finRange q) b0 (List.mem_finRange b0) rm (List.mem_finRange rm) (qo,
    mo, v5) hmem
  cases hu : u4Val q (join4 b0 rm) qo mo with
  | none => simp only [hu] at hc; exact Bool.noConfusion hc
  | some v4 =>
    simp only [hu] at hc
    exact ⟨v4, rfl, of_decide_eq_true hc⟩

private def checkU5Closed : Bool :=
  (List.finRange 6).all fun q =>
  (List.finRange 2).all fun b0 =>
  (List.finRange 16).all fun rm =>
    match cm q b0 with
    | none => true
    | some (none, _) => true
    | some (some nq, Stmt.write w Dir.left) =>
      match u5Val q b0 rm nq (join4 w rm) with
      | some v => decide (fn3 w rm - fn3 b0 rm ≤ v)
      | none => false
    | some (some nq, Stmt.write w Dir.right) =>
      (spec4List (idx4 nq rm)).all fun (q2, rm2, u1) =>
        (spec5List (idx5 q2 w rm2)).all fun (qo, mo4, u2) =>
          match u5Val q b0 rm qo mo4 with
          | some v => decide (u1 + u2 + fn3 w rm2 - fn3 b0 rm ≤ v)
          | none => false

private theorem checkU5Closed_ok : checkU5Closed = true := by decide

private theorem ExitL.spec5_and_c111 {n q r q' r'} (h : ExitL n q r q' r') :
    ∃ v : ℤ, u5Val q r.head (pfx4 r.tail) q' (pfx4 r') = some v ∧
      (c111 r' : ℤ) - (c111 r : ℤ) ≤ v := by
  induction h with
  | @base q q' w r htr =>
    have hc := checkU5Closed_ok
    simp only [checkU5Closed, List.all_eq_true] at hc
    have hq :=
      hc q (List.mem_finRange q) r.head (List.mem_finRange _) (pfx4 r.tail) (List.mem_finRange _)
    try dsimp only at hq
    rw [htr] at hq
    try dsimp only at hq
    cases hu : u5Val q r.head (pfx4 r.tail) q' (join4 w (pfx4 r.tail)) with
    | none => simp only [hu] at hq; exact Bool.noConfusion hq
    | some v =>
      simp only [hu] at hq
      have hle : fn3 w (pfx4 r.tail) - fn3 r.head (pfx4 r.tail) ≤ v := of_decide_eq_true hq
      refine ⟨v, ?_, ?_⟩
      · rw [pfx4_cons]; exact hu
      · have hr1 := c111_cons w r.tail
        have hr0 : (c111 r : ℤ) = fn3 r.head (pfx4 r.tail) + (c111 r.tail : ℤ) := by
          conv_lhs => rw [← Turing.ListBlank.cons_head_tail r]
          exact c111_cons r.head r.tail
        omega
  | @bounce n₁ n₂ q q₁ q₂ q' w r r₁ r' htr h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v₁, hv₁, hc₁⟩ := ih₁
    obtain ⟨u1, hu1, hle1⟩ := u5_le_u4 hv₁
    rw [← pfx4_eq_join4] at hu1
    obtain ⟨v₂, hv₂, hc₂⟩ := ih₂
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hv₂
    have hmem1 := lookupMax_mem hu1
    have hmem2 := lookupMax_mem hv₂
    have hc := checkU5Closed_ok
    simp only [checkU5Closed, List.all_eq_true] at hc
    have hq :=
      hc q (List.mem_finRange q) r.head (List.mem_finRange _) (pfx4 r.tail) (List.mem_finRange _)
    try dsimp only at hq
    rw [htr] at hq
    simp only [List.all_eq_true] at hq
    have hb := hq (q₂, pfx4 r₁, u1) hmem1 (q', pfx4 r', v₂) hmem2
    try dsimp only at hb
    cases hu : u5Val q r.head (pfx4 r.tail) q' (pfx4 r') with
    | none => simp only [hu] at hb; exact Bool.noConfusion hb
    | some v =>
      simp only [hu] at hb
      have hle : u1 + v₂ + fn3 w (pfx4 r₁) - fn3 r.head (pfx4 r.tail) ≤ v := of_decide_eq_true hb
      have hmid := c111_cons w r₁
      have hr0 : (c111 r : ℤ) = fn3 r.head (pfx4 r.tail) + (c111 r.tail : ℤ) := by
        conv_lhs => rw [← Turing.ListBlank.cons_head_tail r]
        exact c111_cons r.head r.tail
      exact ⟨v, rfl, by omega⟩

private theorem ExitL.spec4_and_c111 {n q r q' r'} (h : ExitL n q r q' r') :
    ∃ v : ℤ, u4Val q (pfx4 r) q' (pfx4 r') = some v ∧
      (c111 r' : ℤ) - (c111 r : ℤ) ≤ v := by
  obtain ⟨v5, hv5, hc⟩ := h.spec5_and_c111
  obtain ⟨v4, hv4, hle⟩ := u5_le_u4 hv5
  rw [← pfx4_eq_join4] at hv4
  exact ⟨v4, hv4, by omega⟩

-- Concrete 7-step helper: `B` on `0 1 0 :: t` -> `A` on `1 0 1 :: t`
private theorem ExitL.base_cons {q q' : Fin 6} {a w : Fin 2} {t : zB}
    (h : cm q a = some (some q', Stmt.write w Dir.left)) :
    ExitL 1 q (a >> t) q' (w >> t) := by
  have hb := ExitL.base (r := a >> t) (by rw [Turing.ListBlank.head_cons]; exact h)
  rwa [Turing.ListBlank.tail_cons] at hb

private theorem ExitL.bounce_cons {n₁ n₂ : ℕ} {q q₁ q₂ q' : Fin 6} {a w : Fin 2} {t r₁ r' : zB}
    (h : cm q a = some (some q₁, Stmt.write w Dir.right))
    (h₁ : ExitL n₁ q₁ t q₂ r₁) (h₂ : ExitL n₂ q₂ (w >> r₁) q' r') :
    ExitL (1 + n₁ + n₂) q (a >> t) q' r' := by
  exact ExitL.bounce (r := a >> t) (by rw [Turing.ListBlank.head_cons]; exact h)
    (by rw [Turing.ListBlank.tail_cons]; exact h₁) h₂

private theorem evalR_B_010 (t : zB) :
    ExitL 7 1 ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> t))) 0
      ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) := by
  have h6 : ExitL 1 2 ((0 : Fin 2) >> t) 0 ((1 : Fin 2) >> t) := ExitL.base_cons rfl
  have h5 : ExitL 1 0 ((1 : Fin 2) >> ((1 : Fin 2) >> t)) 2 ((0 : Fin 2) >> ((1 : Fin 2) >> t)) :=
    ExitL.base_cons rfl
  have h4 : ExitL 3 1 ((0 : Fin 2) >> ((0 : Fin 2) >> t)) 2 ((0 : Fin 2) >> ((1 : Fin 2) >> t)) :=
    ExitL.bounce_cons rfl h6 h5
  have h3 : ExitL 1 2 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) 0
      ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) :=
    ExitL.base_cons rfl
  have h2 : ExitL 1 2 ((1 : Fin 2) >> ((0 : Fin 2) >> t)) 3 ((0 : Fin 2) >> ((0 : Fin 2) >> t)) :=
    ExitL.base_cons rfl
  have h1 : ExitL 5 3 ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> t))) 0
      ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) :=
    ExitL.bounce_cons rfl h4 h3
  exact ExitL.bounce_cons rfl h2 h1

private def simExitL : ℕ → Fin 6 → List (Fin 2) → Option (Option (ℕ × Fin 6 × List (Fin 2)))
  | 0, _, _ => none
  | fuel + 1, q, r =>
    let b0 := r.headD 0
    let rest := r.tail
    match cm q b0 with
    | none => some none
    | some (none, _) => some none
    | some (some q₁, Stmt.write w Dir.left) => some (some (1, q₁, w :: rest))
    | some (some q₁, Stmt.write w Dir.right) =>
      match simExitL fuel q₁ rest with
      | none => none
      | some none => some none
      | some (some (n₁, q₂, r₁)) =>
        match simExitL fuel q₂ (w :: r₁) with
        | none => none
        | some none => some none
        | some (some (n₂, q', r')) => some (some (1 + n₁ + n₂, q', r'))

private theorem simExitL_sound (fuel : ℕ) (q : Fin 6) (r : List (Fin 2)) :
    match simExitL fuel q r with
    | none => True
    | some none => HaltsGe0 q (mkLB r)
    | some (some (n, q', r')) => ExitL n q (mkLB r) q' (mkLB r') := by
  induction fuel generalizing q r with
  | zero => trivial
  | succ fuel ih =>
    have hhd : (mkLB r).head = r.headD 0 := (mkLB_eq_cons_tail r).1
    have htl : (mkLB r).tail = mkLB r.tail := (mkLB_eq_cons_tail r).2
    unfold simExitL
    try dsimp only
    cases htr : cm q (r.headD 0) with
    | none => exact HaltsGe0.of_none (by rw [hhd]; exact htr)
    | some val =>
      rcases val with ⟨mq, st⟩
      cases mq with
      | none =>
        try dsimp only
        intro L
        rcases st with ⟨w, d⟩
        refine
          ⟨1, ⟨none, ((⟨(mkLB r).head, L, (mkLB r).tail⟩ : Tape (Fin 2)).write w).move d⟩, ?_, rfl⟩
        rw [multiStep_one, step]; simp only [hhd, htr, Option.map_some]
      | some q₁ =>
        rcases st with ⟨w, d⟩
        cases d with
        | left =>
          try dsimp only
          have htr' : cm q (mkLB r).head = some (some q₁, Stmt.write w Dir.left) := by
            rw [hhd]; exact htr
          have hb := ExitL.base htr'; rw [htl] at hb; exact hb
        | right =>
          try dsimp only
          have htr' : cm q (mkLB r).head = some (some q₁, Stmt.write w Dir.right) := by
            rw [hhd]; exact htr
          have h1 := ih q₁ r.tail
          generalize hs1 : simExitL fuel q₁ r.tail = r1_opt at h1 ⊢
          cases r1_opt with
          | none => trivial
          | some o1 =>
            try dsimp only
            cases o1 with
            | none => exact HaltsGe0.of_stepR htr' (by rw [htl]; exact h1)
            | some res1 =>
              rcases res1 with ⟨n₁, q₂, r₁⟩
              have h2 := ih q₂ (w :: r₁)
              try dsimp only
              generalize hs2 : simExitL fuel q₂ (w :: r₁) = r2_opt at h2 ⊢
              cases r2_opt with
              | none => trivial
              | some o2 =>
                try dsimp only
                cases o2 with
                | none => exact HaltsGe0.of_bounce htr' (by rw [htl]; exact h1) h2
                | some res2 =>
                  rcases res2 with ⟨n₂, q', r'⟩
                  exact ExitL.bounce htr' (by rw [htl]; exact h1) h2

private def checkBase48 : Bool :=
  (List.finRange 6).all fun q =>
  (List.finRange 2).all fun b0 =>
  (List.finRange 2).all fun b1 =>
  (List.finRange 2).all fun b2 =>
    (simExitL 9 q [b0, b1, b2]).isSome

private theorem checkBase48_ok : checkBase48 = true := by decide

private theorem evalR_base3 (q : Fin 6) (xs : List (Fin 2)) (hlen : xs.length ≤ 3) :
    HaltsGe0 q (mkLB xs) ∨ ∃ n q' r', ExitL n q (mkLB xs) q' r' := by
  rw [mkLB_pad3 xs hlen]
  set b0 := xs.getD 0 0; set b1 := xs.getD 1 0; set b2 := xs.getD 2 0
  have hok := checkBase48_ok
  simp only [checkBase48, List.all_eq_true] at hok
  have hs :=
    hok q (List.mem_finRange _) b0 (List.mem_finRange _) b1 (List.mem_finRange _) b2
      (List.mem_finRange _)
  have hsim := simExitL_sound 9 q [b0, b1, b2]
  cases hr : simExitL 9 q [b0, b1, b2] with
  | none => rw [hr] at hs; exact Bool.noConfusion hs
  | some o =>
    rw [hr] at hsim
    cases o with
    | none => exact Or.inl hsim
    | some res => rcases res with ⟨n, q', r'⟩; exact Or.inr ⟨n, q', mkLB r', hsim⟩

private def rk5 (i : ℕ) : ℕ :=
  (selN (Nat.ble i 95)
  (selN (Nat.ble i 47)
    (selN (Nat.ble i 23)
      (selN (Nat.ble i 11)
        1
        (selN (Nat.ble i 17)
          (selN (Nat.ble i 14)
            (selN (Nat.ble i 12) 1 (selN (Nat.ble i 13) 1 2))
            (selN (Nat.ble i 15) 1 0))
          0))
      (selN (Nat.ble i 35)
        (selN (Nat.ble i 29)
          0
          (selN (Nat.ble i 32)
            (selN (Nat.ble i 30) 0 (selN (Nat.ble i 31) 0 1))
            (selN (Nat.ble i 33) 2 (selN (Nat.ble i 34) 1 3))))
        (selN (Nat.ble i 41)
          (selN (Nat.ble i 38)
            (selN (Nat.ble i 36) 1 (selN (Nat.ble i 37) 2 1))
            (selN (Nat.ble i 39) 2 (selN (Nat.ble i 40) 1 2)))
          (selN (Nat.ble i 44)
            (selN (Nat.ble i 42) 1 (selN (Nat.ble i 43) 3 1))
            (selN (Nat.ble i 45) 2 (selN (Nat.ble i 46) 1 3))))))
    (selN (Nat.ble i 71)
      (selN (Nat.ble i 59)
        1
        (selN (Nat.ble i 65)
          (selN (Nat.ble i 62) (selN (Nat.ble i 60) 2 1) (selN (Nat.ble i 63) 1 0))
          0))
      0))
  (selN (Nat.ble i 143)
    (selN (Nat.ble i 119)
      (selN (Nat.ble i 107)
        0
        (selN (Nat.ble i 113)
          (selN (Nat.ble i 110) 0 (selN (Nat.ble i 111) 0 (selN (Nat.ble i 112) 1 2)))
          (selN (Nat.ble i 116)
            (selN (Nat.ble i 114) 2 (selN (Nat.ble i 115) 2 1))
            (selN (Nat.ble i 117) 2 (selN (Nat.ble i 118) 1 2)))))
      (selN (Nat.ble i 131)
        (selN (Nat.ble i 125)
          (selN (Nat.ble i 122)
            (selN (Nat.ble i 120) 1 2)
            (selN (Nat.ble i 123) 2 (selN (Nat.ble i 124) 1 2)))
          (selN (Nat.ble i 128)
            (selN (Nat.ble i 126) 2 (selN (Nat.ble i 127) 2 1))
            (selN (Nat.ble i 129) 1 (selN (Nat.ble i 130) 1 2))))
        (selN (Nat.ble i 137)
          (selN (Nat.ble i 134) 1 (selN (Nat.ble i 135) 2 1))
          (selN (Nat.ble i 140)
            (selN (Nat.ble i 138) 1 (selN (Nat.ble i 139) 2 1))
            (selN (Nat.ble i 141) 2 1)))))
    0))

private def bias5 (i : ℕ) : ℕ :=
  (selN (Nat.ble i 95)
  (selN (Nat.ble i 47)
    (selN (Nat.ble i 23)
      (selN (Nat.ble i 11)
        (selN (Nat.ble i 5)
          (selN (Nat.ble i 2) 1 (selN (Nat.ble i 3) 0 1))
          (selN (Nat.ble i 8)
            (selN (Nat.ble i 6) 1 (selN (Nat.ble i 7) 0 1))
            (selN (Nat.ble i 9) 1 (selN (Nat.ble i 10) 1 0))))
        (selN (Nat.ble i 17)
          (selN (Nat.ble i 14)
            (selN (Nat.ble i 12) 1 (selN (Nat.ble i 13) 0 1))
            (selN (Nat.ble i 15) 0 3))
          3))
      (selN (Nat.ble i 35)
        (selN (Nat.ble i 29)
          3
          (selN (Nat.ble i 32)
            (selN (Nat.ble i 30) 3 (selN (Nat.ble i 31) 3 1))
            (selN (Nat.ble i 33) 3 (selN (Nat.ble i 34) 0 1))))
        (selN (Nat.ble i 41)
          (selN (Nat.ble i 38)
            (selN (Nat.ble i 36) 0 (selN (Nat.ble i 37) 3 1))
            (selN (Nat.ble i 39) 1 (selN (Nat.ble i 40) 1 3)))
          (selN (Nat.ble i 44)
            (selN (Nat.ble i 42) 0 (selN (Nat.ble i 43) 1 0))
            (selN (Nat.ble i 45) 3 1)))))
    (selN (Nat.ble i 71)
      (selN (Nat.ble i 59)
        (selN (Nat.ble i 53)
          (selN (Nat.ble i 50)
            (selN (Nat.ble i 48) 1 (selN (Nat.ble i 49) 0 1))
            (selN (Nat.ble i 51) 0 (selN (Nat.ble i 52) 1 0)))
          (selN (Nat.ble i 56)
            (selN (Nat.ble i 54) 0 (selN (Nat.ble i 55) 0 1))
            (selN (Nat.ble i 57) 0 (selN (Nat.ble i 58) 1 0))))
        (selN (Nat.ble i 65)
          (selN (Nat.ble i 62) (selN (Nat.ble i 60) 1 0) (selN (Nat.ble i 63) 0 3))
          3))
      3))
  (selN (Nat.ble i 143)
    (selN (Nat.ble i 119)
      (selN (Nat.ble i 107)
        3
        (selN (Nat.ble i 113)
          (selN (Nat.ble i 110) 3 (selN (Nat.ble i 111) 3 (selN (Nat.ble i 112) 1 3)))
          (selN (Nat.ble i 116)
            (selN (Nat.ble i 114) 1 (selN (Nat.ble i 115) 3 0))
            (selN (Nat.ble i 117) 3 (selN (Nat.ble i 118) 2 3)))))
      (selN (Nat.ble i 131)
        (selN (Nat.ble i 125)
          (selN (Nat.ble i 122)
            (selN (Nat.ble i 120) 0 (selN (Nat.ble i 121) 3 1))
            (selN (Nat.ble i 123) 3 (selN (Nat.ble i 124) 1 3)))
          (selN (Nat.ble i 128) (selN (Nat.ble i 126) 2 3) (selN (Nat.ble i 129) 1 3)))
        (selN (Nat.ble i 137)
          (selN (Nat.ble i 134) 3 (selN (Nat.ble i 135) 3 (selN (Nat.ble i 136) 3 1)))
          3)))
    3))

private def isImmR (q : Fin 6) (b0 : Fin 2) : Bool :=
  match cm q b0 with
  | none => true
  | some (none, _) => true
  | some (some _, Stmt.write _ Dir.left) => true
  | some (some _, Stmt.write _ Dir.right) => false

private def isLoc5 (q : Fin 6) (b0 : Fin 2) (rm : Fin 16) : Bool :=
  isImmR q b0 || (q.val == 1 && b0.val == 0 && rm.val % 4 == 1)

private def isLoc4 (q : Fin 6) (m4 : Fin 16) : Bool :=
  isImmR q ⟨m4.val % 2, Nat.mod_lt _ (by omega)⟩ || (q.val == 1 && m4.val % 8 == 2)

private def checkRk5AndBias5 : Bool :=
  (List.finRange 6).all fun q =>
  (List.finRange 2).all fun b0 =>
  (List.finRange 16).all fun rm =>
    if isLoc5 q b0 rm then true else
    match cm q b0 with
    | some (some nq, Stmt.write w Dir.right) =>
      let bU : ℤ := bias5 (idx5 q b0 rm)
      let rU : ℕ := rk5 (idx5 q b0 rm)
      let fIn := fn3 b0 rm
      if isLoc4 nq rm then
        (spec4List (idx4 nq rm)).all fun (q2, rm2, u1) =>
          (decide (rk5 (idx5 q2 w rm2) < rU)) &&
          (if isLoc5 q2 w rm2 then true else
            decide (u1 + fn3 w rm2 - fIn + (bias5 (idx5 q2 w rm2) : ℤ) ≤ bU))
      else
        ((List.finRange 2).all fun b5 =>
          let vc_b0 : Fin 2 := ⟨rm.val % 2, Nat.mod_lt _ (by omega)⟩
          let vc_rm : Fin 16 :=
            ⟨rm.val / 2 + 8 * b5.val, by have := rm.isLt; have := b5.isLt; omega⟩
          decide ((bias5 (idx5 nq vc_b0 vc_rm) : ℤ) ≤ fIn + bU)) &&
        ((spec4List (idx4 nq rm)).all fun (q2, rm2, u1) =>
          if isLoc5 q2 w rm2 then true else
            decide (u1 + fn3 w rm2 - fIn + (bias5 (idx5 q2 w rm2) : ℤ) + 1 ≤ bU))
    | _ => false

private theorem checkRk5AndBias5_ok : checkRk5AndBias5 = true := by decide

private theorem evalR_local5 (q : Fin 6) (t : zB) (hloc : isLoc5 q t.head (pfx4 t.tail) = true) :
    HaltsGe0 q t ∨ ∃ n q' r', ExitL n q t q' r' := by
  simp only [isLoc5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hloc
  rcases hloc with himm | ⟨⟨hq, hb0⟩, hmod⟩
  · cases htr : cm q t.head with
    | none => exact Or.inl (HaltsGe0.of_none htr)
    | some val =>
      rcases val with ⟨mq, st⟩
      cases mq with
      | none =>
        exact Or.inl fun L =>
          ⟨1, ⟨none, ((⟨t.head, L, t.tail⟩ : Tape (Fin 2)).write st.symbol).move st.dir⟩,
          by rw [multiStep_one, step]; simp [htr], rfl⟩
      | some q₁ =>
        rcases st with ⟨w, d⟩
        cases d with
        | left => exact Or.inr ⟨1, q₁, w >> t.tail, ExitL.base htr⟩
        | right => simp [isImmR, htr] at himm
  · have hq1 : q = 1 := Fin.ext hq
    have hb0' : t.head = 0 := Fin.ext hb0
    have hrm : (pfx4 t.tail).val % 4 = (t.tail.nth 0).val + 2 * (t.tail.nth 1).val := by
      simp only [pfx4]
      have := (t.tail.nth 0).isLt; have := (t.tail.nth 1).isLt
      have := (t.tail.nth 2).isLt; have := (t.tail.nth 3).isLt
      omega
    rw [hrm] at hmod
    have h1 : (t.tail.nth 0).val = 1 := by
      have := (t.tail.nth 0).isLt; have := (t.tail.nth 1).isLt; omega
    have h2 : (t.tail.nth 1).val = 0 := by
      have := (t.tail.nth 0).isLt; have := (t.tail.nth 1).isLt; omega
    have hb1 : t.tail.head = 1 := Fin.ext (by rw [← Turing.ListBlank.nth_zero]; exact h1)
    have hb2 : t.tail.tail.head = 0 := Fin.ext
      (by rw [← Turing.ListBlank.nth_zero, ← Turing.ListBlank.nth_succ]; exact h2)
    have ht : t = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> t.tail.tail.tail)) := by
      conv_lhs => rw [← Turing.ListBlank.cons_head_tail t, hb0']
      conv_lhs => rw [← Turing.ListBlank.cons_head_tail t.tail, hb1]
      conv_lhs => rw [← Turing.ListBlank.cons_head_tail t.tail.tail, hb2]
    subst hq1; rw [ht]
    exact Or.inr ⟨7, 0, _, evalR_B_010 _⟩

private theorem evalR_terminates_aux :
    ∀ (M : ℕ) (L : ℕ) (rk : ℕ) (q : Fin 6) (xs : List (Fin 2)),
      c111 (mkLB xs) + bias5 (idx5 q (mkLB xs).head (pfx4 (mkLB xs).tail)) = M →
      xs.length = L →
      rk5 (idx5 q (mkLB xs).head (pfx4 (mkLB xs).tail)) = rk →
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
        by_cases hlen : xs.length ≤ 3
        · exact evalR_base3 q xs hlen
        · have hge4 : 4 ≤ xs.length := by omega
          rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩⟩
          · simp at hge4
          · simp at hge4
          · simp at hge4
          · simp at hge4
          set xs_full := b0 :: b1 :: b2 :: b3 :: tail
          set rest := b1 :: b2 :: b3 :: tail
          have hhd : (mkLB xs_full).head = b0 := Turing.ListBlank.head_cons b0 (mkLB rest)
          have htl : (mkLB xs_full).tail = mkLB rest := Turing.ListBlank.tail_cons b0 (mkLB rest)
          set rm := pfx4 (mkLB rest)
          by_cases hloc : isLoc5 q b0 rm = true
          · exact evalR_local5 q (mkLB xs_full) (by simpa [hhd, htl] using hloc)
          · have hchk := checkRk5AndBias5_ok
            simp only [checkRk5AndBias5, List.all_eq_true] at hchk
            have hq :=
              hchk q (List.mem_finRange _) b0 (List.mem_finRange _) rm (List.mem_finRange _)
            rw [ite_eq_right hloc] at hq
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
                    Stmt.write w Dir.right) := by rw [hhd]; exact htr
                  by_cases hloc4 : isLoc4 nq rm = true
                  · rw [ite_eq_left hloc4] at hq
                    simp only [List.all_eq_true] at hq
                    have hrm0 : (rm.val % 2) = b1.val := by
                      simp only [rm, pfx4, rest, mkLB_cons, Turing.ListBlank.nth_zero,
                        Turing.ListBlank.head_cons,
                        Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons]
                      have := b1.isLt; have := b2.isLt; have := b3.isLt;
                        have := ((mkLB tail).nth 0).isLt; omega
                    have hrm_mod8 : rm.val % 8 = b1.val + 2 * b2.val + 4 * b3.val := by
                      simp only [rm, pfx4, rest, mkLB_cons, Turing.ListBlank.nth_zero,
                        Turing.ListBlank.head_cons,
                        Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons]
                      have := b1.isLt; have := b2.isLt; have := b3.isLt;
                        have := ((mkLB tail).nth 0).isLt; omega
                    simp only [isLoc4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hloc4
                    have hsub : HaltsGe0 nq (mkLB rest) ∨
                        ∃ (n₁ : ℕ) (q₂ : Fin 6) (rest' : List (Fin 2)), rest'.length = rest.length ∧
                          ExitL n₁ nq (mkLB rest) q₂ (mkLB rest') := by
                      rcases hloc4 with himm4 | ⟨hnq, hm8⟩
                      · have hb1_eq : (⟨rm.val % 2, Nat.mod_lt _
                          (by omega)⟩ : Fin 2) = b1 := Fin.ext hrm0
                        rw [hb1_eq] at himm4
                        cases htr1 : cm nq b1 with
                        | none =>
                          exact Or.inl (HaltsGe0.of_none
                            (by rw [show (mkLB rest).head = b1 from Turing.ListBlank.head_cons b1
                                _]; exact htr1))
                        | some v1 =>
                          rcases v1 with ⟨mq1, st1⟩
                          cases mq1 with
                          | none =>
                            exact Or.inl fun L0 =>
                              ⟨1, ⟨none,
                                ((⟨b1, L0,
                                  mkLB (b2 :: b3 :: tail)⟩ : Tape (Fin 2)).write st1.symbol).move
                                    st1.dir⟩,
                              (by
                                rw [multiStep_one, step]
                                simp [rest, mkLB_cons, Turing.ListBlank.head_cons,
                                  Turing.ListBlank.tail_cons, htr1]), rfl⟩
                          | some q₂ =>
                            rcases st1 with ⟨w1, d1⟩
                            cases d1 with
                            | left =>
                              exact Or.inr
                                ⟨1, q₂, w1 :: b2 :: b3 :: tail, rfl, ExitL.base_cons htr1⟩
                            | right => simp [isImmR, htr1] at himm4
                      · have hnq1 : nq = 1 := Fin.ext hnq
                        rw [hrm_mod8] at hm8
                        have := b1.isLt; have := b2.isLt; have := b3.isLt
                        have hb1 : b1 = 0 := Fin.ext (by omega)
                        have hb2 : b2 = 1 := Fin.ext (by omega)
                        have hb3 : b3 = 0 := Fin.ext (by omega)
                        subst hnq1; subst hb1; subst hb2; subst hb3
                        exact Or.inr ⟨7, 0, 1 :: 0 :: 1 :: tail, rfl, evalR_B_010 (mkLB tail)⟩
                    rcases hsub with hh | ⟨n₁, q₂, rest', hlen', hex1⟩
                    · exact Or.inl (HaltsGe0.of_stepR htr' (by rw [htl]; exact hh))
                    · obtain ⟨u1, hu1, hc1⟩ := hex1.spec4_and_c111
                      set rm2 := pfx4 (mkLB rest')
                      have hb_all := hq (q₂, rm2, u1) (lookupMax_mem hu1)
                      simp only [Bool.and_eq_true] at hb_all
                      have hrk_lt : rk5 (idx5 q₂ w rm2) < rk5 (idx5 q b0 rm) :=
                        of_decide_eq_true hb_all.1
                      by_cases hloc_mid : isLoc5 q₂ w rm2 = true
                      · have h2 := evalR_local5 q₂ (w >> mkLB rest')
                          (by simpa [Turing.ListBlank.head_cons,
                              Turing.ListBlank.tail_cons] using hloc_mid)
                        rcases h2 with hh2 | ⟨n₂, q', r', hex2⟩
                        · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                        · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                            (by rw [htl]; exact hex1) hex2⟩
                      · have hbias_le : u1 + fn3 w rm2 - fn3 b0 rm + (bias5 (idx5 q₂ w rm2) : ℤ) ≤
                          (bias5 (idx5 q b0 rm) : ℤ) := by
                          have hb2 := hb_all.2; rw [ite_eq_right hloc_mid] at hb2;
                            exact of_decide_eq_true hb2
                        have hc_orig : (c111 (b0 >> mkLB rest) : ℤ) = fn3 b0 rm + (c111 (mkLB rest)
                          : ℤ) := c111_cons b0 (mkLB rest)
                        have hc_mid : (c111 (w >> mkLB rest') : ℤ) = fn3 w rm2 + (c111 (mkLB rest')
                          : ℤ) := c111_cons w (mkLB rest')
                        have hM_le : c111 (mkLB (w :: rest')) + bias5 (idx5 q₂ w rm2) ≤ M := by
                          have : (c111 (w >> mkLB rest') : ℤ) + (bias5 (idx5 q₂ w rm2) : ℤ) ≤
                              (c111 (b0 >> mkLB rest) : ℤ) + (bias5 (idx5 q b0 rm) : ℤ) := by omega
                          have hM' : c111 (b0 >> mkLB rest) + bias5 (idx5 q b0 rm) = M := by
                            simpa [xs_full, rest, rm, hhd, htl] using hM
                          rw [mkLB_cons]; omega
                        have hhd2 : (mkLB (w :: rest')).head = w :=
                          Turing.ListBlank.head_cons w (mkLB rest')
                        have htl2 : (mkLB (w :: rest')).tail = mkLB rest' :=
                          Turing.ListBlank.tail_cons w (mkLB rest')
                        have hres2 : HaltsGe0 q₂ (mkLB (w :: rest')) ∨
                          ∃ n₂ q' r', ExitL n₂ q₂ (mkLB (w :: rest')) q' r' := by
                          by_cases hlt : c111 (mkLB (w :: rest')) + bias5 (idx5 q₂ w rm2) < M
                          · exact ihM _ hlt (w :: rest').length _ q₂ (w :: rest')
                              (by rw [hhd2, htl2]) rfl rfl
                          · have heqM : c111 (mkLB (w :: rest')) + bias5 (idx5 q₂ w rm2) = M := by
                              omega
                            have heqL : (w :: rest').length = L := by
                              simp [rest, xs_full] at hlen' hL ⊢; omega
                            have hrk' : rk5 (idx5 q b0 rm) = rk := by
                              simpa [xs_full, rest, rm, hhd, htl] using hrk
                            exact ihRk _ (by rw [hhd2, htl2, ← hrk']; exact hrk_lt) q₂ (w :: rest')
                              (by rw [hhd2, htl2]; exact heqM) heqL rfl
                        rcases hres2 with hh2 | ⟨n₂, q', r', hex2⟩
                        · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                        · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                            (by rw [htl]; exact hex1) hex2⟩
                  · rw [ite_eq_right hloc4] at hq
                    simp only [Bool.and_eq_true, List.all_eq_true] at hq
                    rcases hq with ⟨hq1, hq2⟩
                    obtain ⟨b5, hb5⟩ := pfx4_tail_split (mkLB rest)
                    have hb1_val : (mkLB rest).head = ⟨rm.val % 2, Nat.mod_lt _ (by omega)⟩ := by
                      ext
                      simp only [rm, pfx4, Turing.ListBlank.nth_zero]
                      have := ((mkLB rest).head).isLt; have := ((mkLB rest).nth 1).isLt
                      have := ((mkLB rest).nth 2).isLt; have := ((mkLB rest).nth 3).isLt
                      omega
                    have hcb1 : (bias5 (idx5 nq (mkLB rest).head (pfx4 (mkLB rest).tail)) : ℤ) ≤
                        fn3 b0 rm + (bias5 (idx5 q b0 rm) : ℤ) := by
                      have h1 := of_decide_eq_true (hq1 b5 (List.mem_finRange b5))
                      rw [hb1_val, hb5]; exact h1
                    have hc_orig : (c111 (b0 >> mkLB rest) : ℤ) = fn3 b0 rm + (c111 (mkLB rest) :
                      ℤ) := c111_cons b0 (mkLB rest)
                    have hM1_le : c111 (mkLB rest) + bias5 (idx5 nq (mkLB rest).head (pfx4 (mkLB
                      rest).tail)) ≤ M := by
                      have hM' : c111 (b0 >> mkLB rest) + bias5 (idx5 q b0 rm) = M := by
                        simpa [xs_full, rest, rm, hhd, htl] using hM
                      have : (c111 (mkLB rest) : ℤ) + (bias5 (idx5 nq (mkLB rest).head (pfx4 (mkLB
                        rest).tail)) : ℤ) ≤
                          (c111 (b0 >> mkLB rest) : ℤ) + (bias5 (idx5 q b0 rm) : ℤ) := by omega
                      omega
                    have hcall1 : HaltsGe0 nq (mkLB rest) ∨
                      ∃ n₁ q₂ r₁, ExitL n₁ nq (mkLB rest) q₂ r₁ := by
                      by_cases hlt1 : c111 (mkLB rest) + bias5 (idx5 nq (mkLB rest).head (pfx4
                        (mkLB rest).tail)) < M
                      · exact ihM _ hlt1 rest.length _ nq rest rfl rfl rfl
                      · have heqM1 : c111 (mkLB rest) + bias5 (idx5 nq (mkLB rest).head (pfx4 (mkLB
                          rest).tail)) = M := by omega
                        have hL1 : rest.length < L := by simp [rest, xs_full] at hL ⊢; omega
                        exact ihL _ hL1 _ nq rest heqM1 rfl rfl
                    rcases hcall1 with hh1 | ⟨n₁, q₂, r₁, hex1⟩
                    · exact Or.inl (HaltsGe0.of_stepR htr' (by rw [htl]; exact hh1))
                    · obtain ⟨u1, hu1, hc1⟩ := hex1.spec4_and_c111
                      set rm2 := pfx4 r₁
                      by_cases hloc_mid : isLoc5 q₂ w rm2 = true
                      · have h2 := evalR_local5 q₂ (w >> r₁)
                          (by simpa [Turing.ListBlank.head_cons,
                              Turing.ListBlank.tail_cons] using hloc_mid)
                        rcases h2 with hh2 | ⟨n₂, q', r', hex2⟩
                        · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                        · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                            (by rw [htl]; exact hex1) hex2⟩
                      · have hb2 := hq2 (q₂, rm2, u1) (lookupMax_mem hu1)
                        rw [ite_eq_right hloc_mid] at hb2
                        have hstrict : u1 + fn3 w rm2 - fn3 b0 rm + (bias5 (idx5 q₂ w rm2) : ℤ) + 1
                          ≤ (bias5 (idx5 q b0 rm) : ℤ) :=
                          of_decide_eq_true hb2
                        obtain ⟨r₁L, hr₁L⟩ := exists_mkLB r₁
                        have hc_mid : (c111 (w >> r₁) : ℤ) = fn3 w rm2 + (c111 r₁ : ℤ) :=
                          c111_cons w r₁
                        have hM' : c111 (b0 >> mkLB rest) + bias5 (idx5 q b0 rm) = M := by
                          simpa [xs_full, rest, rm, hhd, htl] using hM
                        have hM2_lt : c111 (mkLB (w :: r₁L)) + bias5 (idx5 q₂ w rm2) < M := by
                          have : (c111 (w >> r₁) : ℤ) + (bias5 (idx5 q₂ w rm2) : ℤ) + 1 ≤
                              (c111 (b0 >> mkLB rest) : ℤ) + (bias5 (idx5 q b0 rm) : ℤ) := by omega
                          rw [mkLB_cons, ← hr₁L]; omega
                        have hcall2 : HaltsGe0 q₂ (mkLB (w :: r₁L)) ∨
                          ∃ n₂ q' r', ExitL n₂ q₂ (mkLB (w :: r₁L)) q' r' :=
                          ihM _
                            (by simpa [mkLB_cons, Turing.ListBlank.head_cons,
                                Turing.ListBlank.tail_cons, ← hr₁L] using hM2_lt)
                            (w :: r₁L).length _ q₂ (w :: r₁L) rfl rfl rfl
                        rw [mkLB_cons, ← hr₁L] at hcall2
                        rcases hcall2 with hh2 | ⟨n₂, q', r', hex2⟩
                        · exact Or.inl (HaltsGe0.of_bounce htr' (by rw [htl]; exact hex1) hh2)
                        · exact Or.inr ⟨1 + n₁ + n₂, q', r', ExitL.bounce htr'
                            (by rw [htl]; exact hex1) hex2⟩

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
      exact Or.inl ⟨n, c', by simpa using hms, hn⟩
    · have hrun := hex.run default
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head,
        default_tail] at hrun
      exact Or.inr ⟨n, q', r', hex.pos, hrun⟩
  | cons b xs ih =>
    intro q a R
    rcases evalR_terminates q (a >> R) with hh | ⟨n₁, q₁, r₁, hex⟩
    · obtain ⟨n, c', hms, hn⟩ := hh (b >> mkLB xs)
      exact Or.inl ⟨n, c', by simpa using hms, hn⟩
    · have hrun1 := hex.run (b >> mkLB xs)
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hrun1
      rcases ih q₁ b r₁ with ⟨n₂, c', hms2, hn⟩ | ⟨n₂, q₂, R₂, hn2, hms2⟩
      · exact Or.inl ⟨n₁ + n₂, c', multiStep_trans hrun1 hms2, hn⟩
      · exact Or.inr ⟨n₁ + n₂, q₂, R₂, by have := hex.pos; simp; omega, multiStep_trans hrun1 hms2⟩

-- ============================================================================
-- Section 4: `StayGe0` & `distR` (`No1111` on Left Half-Tape)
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
  | @bounce n₁ n₂ q q₁ q₂ q' w r r₁ r' htr h₁ h₂ ih₁ ih₂ =>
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
            f6 q <;> f2 am <;> simp [cm] at htr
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

private def distR (i : ℕ) : ℕ :=
  (selN (Nat.ble i 95)
  (selN (Nat.ble i 47)
    (selN (Nat.ble i 23)
      (selN (Nat.ble i 11)
        (selN (Nat.ble i 5)
          (selN (Nat.ble i 2)
            (selN (Nat.ble i 0) 0 (selN (Nat.ble i 1) 1 0))
            (selN (Nat.ble i 3) 0 (selN (Nat.ble i 4) 0 2)))
          (selN (Nat.ble i 8) (selN (Nat.ble i 6) 1 0) (selN (Nat.ble i 9) 1 0)))
        (selN (Nat.ble i 17)
          (selN (Nat.ble i 14)
            (selN (Nat.ble i 12) 0 (selN (Nat.ble i 13) 2 0))
            (selN (Nat.ble i 15) 0 (selN (Nat.ble i 16) 0 1)))
          (selN (Nat.ble i 20)
            (selN (Nat.ble i 18) 0 (selN (Nat.ble i 19) 1 0))
            (selN (Nat.ble i 21) 2 (selN (Nat.ble i 22) 2 1)))))
      (selN (Nat.ble i 35)
        (selN (Nat.ble i 29)
          (selN (Nat.ble i 26)
            (selN (Nat.ble i 24) 0 (selN (Nat.ble i 25) 2 0))
            (selN (Nat.ble i 27) 1 (selN (Nat.ble i 28) 0 1)))
          (selN (Nat.ble i 32)
            (selN (Nat.ble i 30) 0 1)
            (selN (Nat.ble i 33) 1 (selN (Nat.ble i 34) 1 2))))
        (selN (Nat.ble i 41)
          1
          (selN (Nat.ble i 44) (selN (Nat.ble i 42) 1 (selN (Nat.ble i 43) 2 1)) 1))))
    (selN (Nat.ble i 71)
      (selN (Nat.ble i 59)
        (selN (Nat.ble i 53)
          (selN (Nat.ble i 50)
            (selN (Nat.ble i 48) 2 (selN (Nat.ble i 49) 1 3))
            (selN (Nat.ble i 51) 1 (selN (Nat.ble i 52) 2 1)))
          (selN (Nat.ble i 56)
            (selN (Nat.ble i 54) 3 (selN (Nat.ble i 55) 1 2))
            (selN (Nat.ble i 57) 1 (selN (Nat.ble i 58) 3 1))))
        (selN (Nat.ble i 65)
          (selN (Nat.ble i 62)
            (selN (Nat.ble i 60) 2 (selN (Nat.ble i 61) 1 3))
            (selN (Nat.ble i 63) 1 2))
          (selN (Nat.ble i 68) (selN (Nat.ble i 66) 3 2) 2)))
      (selN (Nat.ble i 83)
        (selN (Nat.ble i 77)
          (selN (Nat.ble i 74)
            (selN (Nat.ble i 72) 2 (selN (Nat.ble i 73) 2 3))
            (selN (Nat.ble i 75) 2 (selN (Nat.ble i 76) 3 2)))
          (selN (Nat.ble i 80) 2 (selN (Nat.ble i 81) 3 2)))
        (selN (Nat.ble i 89)
          (selN (Nat.ble i 86)
            (selN (Nat.ble i 84) 2 (selN (Nat.ble i 85) 3 2))
            (selN (Nat.ble i 87) 2 (selN (Nat.ble i 88) 2 3)))
          (selN (Nat.ble i 92) 2 (selN (Nat.ble i 93) 3 2))))))
  (selN (Nat.ble i 143)
    (selN (Nat.ble i 119)
      (selN (Nat.ble i 107)
        (selN (Nat.ble i 101)
          (selN (Nat.ble i 98) 1 (selN (Nat.ble i 99) 1 (selN (Nat.ble i 100) 3 1)))
          (selN (Nat.ble i 104) (selN (Nat.ble i 102) 1 (selN (Nat.ble i 103) 1 3)) 1))
        (selN (Nat.ble i 113)
          (selN (Nat.ble i 110)
            (selN (Nat.ble i 108) 2 1)
            (selN (Nat.ble i 111) 1 (selN (Nat.ble i 112) 2 1)))
          (selN (Nat.ble i 116) (selN (Nat.ble i 114) 2 (selN (Nat.ble i 115) 1 2)) 1)))
      (selN (Nat.ble i 131)
        (selN (Nat.ble i 125)
          (selN (Nat.ble i 122)
            (selN (Nat.ble i 120) 2 (selN (Nat.ble i 121) 1 2))
            (selN (Nat.ble i 123) 1 (selN (Nat.ble i 124) 2 1)))
          (selN (Nat.ble i 128)
            (selN (Nat.ble i 126) 1 (selN (Nat.ble i 127) 1 0))
            (selN (Nat.ble i 129) 1 0)))
        (selN (Nat.ble i 137)
          (selN (Nat.ble i 134) 0 (selN (Nat.ble i 135) 0 (selN (Nat.ble i 136) 0 1)))
          0)))
    (selN (Nat.ble i 167)
      (selN (Nat.ble i 155)
        (selN (Nat.ble i 149)
          (selN (Nat.ble i 146) (selN (Nat.ble i 144) 0 (selN (Nat.ble i 145) 2 0)) 0)
          (selN (Nat.ble i 152) 0 (selN (Nat.ble i 153) 2 0)))
        (selN (Nat.ble i 161)
          0
          (selN (Nat.ble i 164) (selN (Nat.ble i 162) 0 (selN (Nat.ble i 163) 3 0)) 0)))
      (selN (Nat.ble i 179)
        (selN (Nat.ble i 173)
          0
          (selN (Nat.ble i 176) 0 (selN (Nat.ble i 177) 0 (selN (Nat.ble i 178) 0 1))))
        0))))

private def checkDistR : Bool :=
  (List.finRange 6).all fun q =>
  (List.finRange 2).all fun b0 =>
  (List.finRange 16).all fun rm =>
    let d := distR (idx5 q b0 rm)
    decide (d ≤ 3) &&
    match cm q b0 with
    | some (some nq, Stmt.write w Dir.right) =>
      ((spec4List (idx4 nq rm)).all fun (q2, rm2, _) =>
        decide (d ≤ distR (idx5 q2 w rm2))) &&
      (if w == 1 then
        (List.finRange 2).all fun b5 =>
          let vc_b0 : Fin 2 := ⟨rm.val % 2, Nat.mod_lt _ (by omega)⟩
          let vc_rm : Fin 16 :=
            ⟨rm.val / 2 + 8 * b5.val, by have := rm.isLt; have := b5.isLt; omega⟩
          decide (d + 1 ≤ distR (idx5 nq vc_b0 vc_rm))
       else true)
    | _ => true

private theorem checkDistR_ok : checkDistR = true := by decide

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
      Lead1Le (distR (idx5 q a (pfx4 R))) L →
      No1111 L' ∧ Lead1Le (distR (idx5 q' a' (pfx4 R'))) L' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro h q q' a a' L L' R R' hrun hno hl
    cases hrun with
    | refl => exact ⟨hno, hl⟩
    | @stepR m _ _ _ q₁ _ w _ _ _ htr hrest =>
      have hc := checkDistR_ok
      simp only [checkDistR, List.all_eq_true] at hc
      have hq := hc q (List.mem_finRange _) a (List.mem_finRange _) (pfx4 R) (List.mem_finRange _)
      simp only [Bool.and_eq_true, htr] at hq
      rcases hq with ⟨hd_le3, hbounce, hshift⟩
      rcases stayGe0_split_down m hrest with ⟨n₁, n₂, q₂, R₁, hsum, hn1, hex, hrest2⟩ |
        ⟨h₂', _, hrest_s⟩
      · -- Returns to height 0: apply `distR` bounce monotonicity!
        have hex' : ExitL n₁ q₁ R q₂ R₁ := by simpa [Turing.ListBlank.cons_head_tail] using hex
        obtain ⟨u1, hu1, _⟩ := hex'.spec4_and_c111
        simp only [List.all_eq_true] at hbounce
        have hle := of_decide_eq_true (hbounce (q₂, pfx4 R₁, u1) (lookupMax_mem hu1))
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hrest2
        exact ih n₂ (by omega) hrest2 hno (lead1Le_mono hle hl)
      · -- Never returns to height 0: shift edge!
        f2 w
        · exact ih m (by omega) hrest_s (no1111_cons_zero hno) (lead1Le_cons_zero _ L)
        · simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hshift
          obtain ⟨b5, hb5⟩ := pfx4_tail_split R
          have hhd_val : R.head = ⟨(pfx4 R).val % 2, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only [pfx4, Turing.ListBlank.nth_zero]
            have := R.head.isLt; have := (R.nth 1).isLt; have := (R.nth 2).isLt;
              have := (R.nth 3).isLt; omega
          have hle1 : distR (idx5 q a (pfx4 R)) + 1 ≤ distR (idx5 q₁ R.head (pfx4 R.tail)) := by
            have h1 := of_decide_eq_true (hshift b5 (List.mem_finRange b5))
            rw [hhd_val, hb5]; exact h1
          have hnext_le3 : distR (idx5 q₁ R.head (pfx4 R.tail)) ≤ 3 := by
            have hc2 := checkDistR_ok
            simp only [checkDistR, List.all_eq_true] at hc2
            have hq2 :=
              hc2 q₁ (List.mem_finRange _) R.head (List.mem_finRange _) (pfx4 R.tail)
                (List.mem_finRange _)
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
  | some q1 =>
    exact (stayGe0_safe k hstay no1111_default (lead1Le_default _)).1

-- ============================================================================
-- Section 5: Exact `ExitR` & 7-Tag Defect Conservation (`evalL_terminates`)
-- ============================================================================

private inductive Tag where
  | E | T1 | T00 | T01 | T100 | T101 | T11
deriving DecidableEq, Repr

private def allTags : List Tag := [.E, .T1, .T00, .T01, .T100, .T101, .T11]

private theorem mem_allTags (t : Tag) : t ∈ allTags := by cases t <;> simp [allTags]

private def tagHead : Tag → Fin 2
  | .E | .T00 | .T01 => 0
  | .T1 | .T100 | .T101 | .T11 => 1

private def cconsTag : Fin 2 → Tag → Tag × ℕ
  | 0, .E => (.E, 0)
  | 0, .T00 => (.T00, 1)
  | 0, .T01 => (.T00, 1)
  | 0, _ => (.T01, 0)
  | 1, .E => (.T1, 0)
  | 1, .T00 => (.T100, 0)
  | 1, .T01 => (.T101, 0)
  | 1, _ => (.T11, 1)

private def ccons (a : Fin 2) (xs : List (Fin 2)) : List (Fin 2) :=
  if a = 0 ∧ xs = [] then [] else a :: xs

private theorem isCanon_ccons (a : Fin 2) (xs : List (Fin 2)) (h : isCanon xs = true) :
    isCanon (ccons a xs) = true := by
  cases xs with
  | nil => f2 a <;> rfl
  | cons b ys => simp [ccons, isCanon, h]

private theorem mkLB_ccons (a : Fin 2) (xs : List (Fin 2)) : mkLB (ccons a xs) = a >> mkLB xs := by
  cases xs with
  | nil =>
    rcases fin2_cases_eq a with rfl | rfl
    · change (default : zB) = (0 : Fin 2) >> default
      exact zero_cons_default.symm
    · rfl
  | cons b ys => simp [ccons]

private def tagOf : List (Fin 2) → Tag
  | [] => .E
  | [_] => .T1
  | 0 :: 0 :: _ => .T00
  | 0 :: 1 :: _ => .T01
  | 1 :: 1 :: _ => .T11
  | 1 :: 0 :: 0 :: _ => .T100
  | 1 :: 0 :: 1 :: _ => .T101
  | [1, 0] => .E -- impossible for `isCanon`

private def defects : List (Fin 2) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a = b then 1 else 0) + defects (b :: xs)

private theorem tagOf_head {xs : List (Fin 2)} (hc : isCanon xs = true) :
    xs.headD 0 = tagHead (tagOf xs) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · rfl
  · f2 a
    · simp [isCanon] at hc
    · rfl
  · f2 a <;> f2 b <;> simp [isCanon] at hc <;> rfl
  · f2 a <;> f2 b <;> f2 c <;> rfl

private theorem ccons_tag_and_defects (a : Fin 2) {xs : List (Fin 2)} (hc : isCanon xs = true) :
    tagOf (ccons a xs) = (cconsTag a (tagOf xs)).1 ∧
    defects (ccons a xs) = defects xs + (cconsTag a (tagOf xs)).2 := by
  rcases xs with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
  · f2 a <;> simp [ccons, tagOf, cconsTag, defects]
  · f2 b
    · simp [isCanon] at hc
    · f2 a <;> simp [ccons, tagOf, cconsTag, defects]
  · f2 c
    · simp [isCanon] at hc
    · f2 b <;> f2 a <;> simp [ccons, tagOf, cconsTag, defects]
  · f2 b <;> f2 c <;> f2 d <;> f2 a <;> simp [ccons, tagOf, cconsTag, defects, Nat.add_comm]

private theorem canon_tail_of_cons {a : Fin 2} {rest : List (Fin 2)} (hc : isCanon (a :: rest) =
  true) (hne : rest ≠ []) :
    isCanon rest = true := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons b ys => exact hc

private theorem cons_eq_ccons {a : Fin 2} {rest : List (Fin 2)} (hne : rest ≠ []) :
    ccons a rest = a :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [ccons]

/-- `ExitR n q l q' l'`: mirrored `ExitL` — starting at `pos = 0` in state `q` with left half-tape
`l`
 and arbitrary untouched right half-tape `R`,
   exits RIGHT (`pos = +1`) in `n ≥ 1` steps in state `q'`
 leaving left half-tape `l'`. -/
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
  induction h <;> omega

private theorem ExitR.right_q {n q l q' l'} (h : ExitR n q l q' l') :
    q'.val ≤ 3 := by
  induction h with
  | @base q q' w l htr =>
    generalize hlh : l.head = lhb at htr
    f6 q <;> f2 lhb <;> (dsimp only [cm] at htr; cases htr; try decide)
  | bounce _ _ _ _ ih2 => exact ih2

private theorem ExitR.run {n q l q' l'} (h : ExitR n q l q' l') (R : zB) :
    multiStep cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ n = some ⟨some q', ⟨R.head, l', R.tail⟩⟩ := by
  induction h generalizing R with
  | @base q q' w l htr =>
    rw [multiStep_one, step]
    simp only [htr, Option.map_some, Turing.Tape.move, Tape.write]
  | @bounce n₁ n₂ q q₁ q₂ q' w l l₁ l' htr h₁ h₂ ih₁ ih₂ =>
    have hstep1 : step cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ =
        some ⟨some q₁, ⟨l.tail.head, l.tail.tail, w >> R⟩⟩ := by
      simp only [step, htr, Option.map_some, Turing.Tape.move, Tape.write]
    have hstep2 := ih₁ (w >> R)
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hstep2
    have hstep3 := ih₂ R
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at hstep3
    exact multiStep_trans (multiStep_trans (multiStep_one cm _ ▸ hstep1) hstep2) hstep3

private def HaltsLe0 (q : Fin 6) (l : zB) : Prop :=
  ∀ R : zB, ∃ n c', multiStep cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ n = some c' ∧
    (step cm c').isNone

private theorem HaltsLe0.of_none {q : Fin 6} {l : zB} (h : cm q l.head = none) : HaltsLe0 q l := by
  intro R; refine ⟨0, ⟨some q, ⟨l.head, l.tail, R⟩⟩, rfl, ?_⟩; simp [step, h]

private theorem HaltsLe0.of_stepL {q q₁ : Fin 6} {w : Fin 2} {l : zB}
    (htr : cm q l.head = some (some q₁, Stmt.write w Dir.left))
    (hh : HaltsLe0 q₁ l.tail) : HaltsLe0 q l := by
  intro R
  obtain ⟨n, c', hms, hn⟩ := hh (w >> R)
  have h1 : step cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ = some
    ⟨some q₁, ⟨l.tail.head, l.tail.tail, w >> R⟩⟩ := by
    simp [step, htr, Turing.Tape.move, Tape.write]
  exact ⟨1 + n, c', multiStep_trans (multiStep_one cm _ ▸ h1) hms, hn⟩

private theorem HaltsLe0.of_bounce {n₁ : ℕ} {q q₁ q₂ : Fin 6} {w : Fin 2} {l l₁ : zB}
    (htr : cm q l.head = some (some q₁, Stmt.write w Dir.left))
    (he : ExitR n₁ q₁ l.tail q₂ l₁) (hh : HaltsLe0 q₂ (w >> l₁)) : HaltsLe0 q l := by
  intro R
  obtain ⟨n₂, c', hms, hn⟩ := hh R
  have h1 : step cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ = some
    ⟨some q₁, ⟨l.tail.head, l.tail.tail, w >> R⟩⟩ := by
    simp [step, htr, Turing.Tape.move, Tape.write]
  have h2 := he.run (w >> R)
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h2 hms
  exact ⟨1 + n₁ + n₂, c', multiStep_trans (multiStep_trans (multiStep_one cm _ ▸ h1) h2) hms, hn⟩

private theorem HaltsLe0.of_stepL_cons {q q₁ : Fin 6} {a w : Fin 2} {t : zB}
    (htr : cm q a = some (some q₁, Stmt.write w Dir.left))
    (hh : HaltsLe0 q₁ t) : HaltsLe0 q (a >> t) :=
  HaltsLe0.of_stepL (l := a >> t) (by rw [Turing.ListBlank.head_cons]; exact htr)
    (by rw [Turing.ListBlank.tail_cons]; exact hh)

private theorem HaltsLe0.of_bounce_cons {n₁ : ℕ} {q q₁ q₂ : Fin 6} {a w : Fin 2} {t l₁ : zB}
    (htr : cm q a = some (some q₁, Stmt.write w Dir.left))
    (he : ExitR n₁ q₁ t q₂ l₁) (hh : HaltsLe0 q₂ (w >> l₁)) : HaltsLe0 q (a >> t) :=
  HaltsLe0.of_bounce (l := a >> t) (by rw [Turing.ListBlank.head_cons]; exact htr)
    (by rw [Turing.ListBlank.tail_cons]; exact he) hh

-- Concrete 5-step helper: `A` on `1 0 0 :: rest` -> `B` on `1 0 1 :: rest`!
private theorem ExitR.base_cons {q q' : Fin 6} {a w : Fin 2} {t : zB}
    (h : cm q a = some (some q', Stmt.write w Dir.right)) :
    ExitR 1 q (a >> t) q' (w >> t) := by
  have hb := ExitR.base (l := a >> t) (by rw [Turing.ListBlank.head_cons]; exact h)
  rwa [Turing.ListBlank.tail_cons] at hb

private theorem ExitR.bounce_cons {n₁ n₂ : ℕ} {q q₁ q₂ q' : Fin 6} {a w : Fin 2} {t l₁ l' : zB}
    (h : cm q a = some (some q₁, Stmt.write w Dir.left))
    (h₁ : ExitR n₁ q₁ t q₂ l₁) (h₂ : ExitR n₂ q₂ (w >> l₁) q' l') :
    ExitR (1 + n₁ + n₂) q (a >> t) q' l' := by
  exact ExitR.bounce (l := a >> t) (by rw [Turing.ListBlank.head_cons]; exact h)
    (by rw [Turing.ListBlank.tail_cons]; exact h₁) h₂

private theorem evalL_A_100 (t : zB) :
    ExitR 5 0 ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> t))) 1
      ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) := by
  have h4 : ExitR 1 0 ((0 : Fin 2) >> t) 1 ((1 : Fin 2) >> t) := ExitR.base_cons rfl
  have h3 : ExitR 1 1 ((1 : Fin 2) >> ((1 : Fin 2) >> t)) 0 ((0 : Fin 2) >> ((1 : Fin 2) >> t)) :=
    ExitR.base_cons rfl
  have h2 : ExitR 3 2 ((0 : Fin 2) >> ((0 : Fin 2) >> t)) 0 ((0 : Fin 2) >> ((1 : Fin 2) >> t)) :=
    ExitR.bounce_cons rfl h4 h3
  have h1 : ExitR 1 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) 1
      ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> t))) :=
    ExitR.base_cons rfl
  exact ExitR.bounce_cons rfl h2 h1

-- Fuel-bounded concrete `ExitR` interpreter for the 12 base cases (`[], [1]`)
private def simExitR : ℕ → Fin 6 → List (Fin 2) → Option (Option (ℕ × Fin 6 × List (Fin 2)))
  | 0, _, _ => none
  | fuel + 1, q, l =>
    let b0 := l.headD 0
    let rest := l.tail
    match cm q b0 with
    | none => some none
    | some (none, _) => some none
    | some (some q₁, Stmt.write w Dir.right) => some (some (1, q₁, w :: rest))
    | some (some q₁, Stmt.write w Dir.left) =>
      match simExitR fuel q₁ rest with
      | none => none
      | some none => some none
      | some (some (n₁, q₂, l₁)) =>
        match simExitR fuel q₂ (w :: l₁) with
        | none => none
        | some none => some none
        | some (some (n₂, q', l')) => some (some (1 + n₁ + n₂, q', l'))

private theorem simExitR_sound (fuel : ℕ) (q : Fin 6) (l : List (Fin 2)) :
    match simExitR fuel q l with
    | none => True
    | some none => HaltsLe0 q (mkLB l)
    | some (some (n, q', l')) => ExitR n q (mkLB l) q' (mkLB l') := by
  induction fuel generalizing q l with
  | zero => trivial
  | succ fuel ih =>
    have hhd : (mkLB l).head = l.headD 0 := (mkLB_eq_cons_tail l).1
    have htl : (mkLB l).tail = mkLB l.tail := (mkLB_eq_cons_tail l).2
    unfold simExitR
    try dsimp only
    cases htr : cm q (l.headD 0) with
    | none => exact HaltsLe0.of_none (by rw [hhd]; exact htr)
    | some val =>
      rcases val with ⟨mq, st⟩
      cases mq with
      | none =>
        try dsimp only
        intro R
        rcases st with ⟨w, d⟩
        refine
          ⟨1, ⟨none, ((⟨(mkLB l).head, (mkLB l).tail, R⟩ : Tape (Fin 2)).write w).move d⟩, ?_, rfl⟩
        rw [multiStep_one, step]; simp only [hhd, htr, Option.map_some]
      | some q₁ =>
        rcases st with ⟨w, d⟩
        cases d with
        | right =>
          try dsimp only
          have htr' : cm q (mkLB l).head = some (some q₁, Stmt.write w Dir.right) := by
            rw [hhd]; exact htr
          have hb := ExitR.base htr'; rw [htl] at hb; exact hb
        | left =>
          try dsimp only
          have htr' : cm q (mkLB l).head = some (some q₁, Stmt.write w Dir.left) := by
            rw [hhd]; exact htr
          have h1 := ih q₁ l.tail
          generalize hs1 : simExitR fuel q₁ l.tail = l1_opt at h1 ⊢
          cases l1_opt with
          | none => trivial
          | some o1 =>
            try dsimp only
            cases o1 with
            | none => exact HaltsLe0.of_stepL htr' (by rw [htl]; exact h1)
            | some res1 =>
              rcases res1 with ⟨n₁, q₂, l₁⟩
              have h2 := ih q₂ (w :: l₁)
              try dsimp only
              generalize hs2 : simExitR fuel q₂ (w :: l₁) = l2_opt at h2 ⊢
              cases l2_opt with
              | none => trivial
              | some o2 =>
                try dsimp only
                cases o2 with
                | none => exact HaltsLe0.of_bounce htr' (by rw [htl]; exact h1) h2
                | some res2 =>
                  rcases res2 with ⟨n₂, q', l'⟩
                  exact ExitR.bounce htr' (by rw [htl]; exact h1) h2

private def biasL (_ : Fin 6) (_ : Fin 2) : ℕ := 0

private def rankL (q : Fin 6) (b0 : Fin 2) : ℕ :=
  match q.val, b0.val with
  | 0, 1 => 1 | 2, 0 => 1
  | 5, 0 => 2
  | 4, 1 => 3 | 3, 0 => 4 | 2, 1 => 5
  | _, _ => 0

private def specLList : Fin 6 → Tag → List (Fin 6 × Tag × ℤ)
  | 0, .E => [(1, .T1, 0)]
  | 0, .T1 => [(1, .T101, 0)]
  | 0, .T00 => [(1, .T100, -1), (1, .T101, -1)]
  | 0, .T01 => [(1, .T11, 1)]
  | 0, .T100 => [(1, .T101, 0)]
  | 0, .T101 => [(0, .T01, -1), (1, .T101, 0), (2, .T100, -2), (2, .T101, -2), (2, .T11, 0)]
  | 0, .T11 => [(0, .T01, -1), (1, .T101, 0), (2, .T100, -2), (2, .T101, -2), (2, .T11, 0)]
  | 1, .E => [(2, .T1, 0)]
  | 1, .T1 => [(0, .E, 0)]
  | 1, .T00 => [(2, .T100, -1), (2, .T101, -1)]
  | 1, .T01 => [(2, .T11, 1)]
  | 1, .T100 => [(0, .T00, 1)]
  | 1, .T101 => [(0, .T00, 1)]
  | 1, .T11 => [(0, .T01, -1)]
  | 2, .E => [(0, .T01, 0)]
  | 2, .T1 => [(2, .T101, 0)]
  | 2, .T00 => [(0, .T01, 0)]
  | 2, .T01 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, -1)]
  | 2, .T100 => [(2, .T101, 0)]
  | 2, .T101 => [(0, .T01, 1), (1, .T101, 0), (2, .T100, -2), (2, .T101, -2), (2, .T11, 0)]
  | 2, .T11 => [(2, .T1, -1), (2, .T100, 0), (2, .T101, -2)]
  | 3, .E => [(1, .T01, 0)]
  | 3, .T1 => [(1, .E, 0)]
  | 3, .T00 => [(1, .T01, 0)]
  | 3, .T01 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, 1), (2, .T101, -1), (2, .T11, -1)]
  | 3, .T100 => [(1, .T00, 1)]
  | 3, .T101 => [(1, .T00, 1)]
  | 3, .T11 => [(1, .T01, -1)]
  | 4, .E => [(3, .T1, 0)]
  | 4, .T1 => [(2, .T101, 0)]
  | 4, .T00 => [(3, .T100, -1), (3, .T101, -1)]
  | 4, .T01 => [(3, .T11, 1)]
  | 4, .T100 => [(2, .T101, 0)]
  | 4, .T101 => [(0, .T01, -1), (1, .T101, 0), (2, .T100, 0), (2, .T101, 0), (2, .T11, 0)]
  | 5, .E => [(2, .T11, 1)]
  | 5, .T00 => [(2, .T11, 1)]
  | 5, .T01 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, 1)]
  | _, _ => []

private def specInnerList : Fin 6 → Fin 2 → Tag → List (Fin 6 × Tag × ℤ)
  | 0, 0, .E => [(1, .T1, 0)]
  | 0, 0, .T1 => [(1, .T11, 1)]
  | 0, 0, .T00 => [(1, .T100, 0)]
  | 0, 0, .T01 => [(1, .T101, 0)]
  | 0, 0, .T100 => [(1, .T11, 1)]
  | 0, 0, .T101 => [(1, .T11, 1)]
  | 0, 0, .T11 => [(1, .T11, 1)]
  | 0, 1, .E => [(1, .T101, 0)]
  | 0, 1, .T1 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, -1)]
  | 0, 1, .T00 => [(1, .T101, 0)]
  | 0, 1, .T01 => [(0, .T01, -1), (1, .T101, 0), (2, .T100, -2), (2, .T101, -2), (2, .T11, 0)]
  | 0, 1, .T100 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, -1)]
  | 0, 1, .T101 => [(0, .T01, 0), (1, .T101, 1), (2, .T100, -1), (2, .T101, -1), (2, .T11, 1)]
  | 0, 1, .T11 => [(0, .T01, 0), (1, .T101, -3), (2, .T100, -3), (2, .T101, -3), (2, .T11, -3)]
  | 1, 0, .E => [(2, .T1, 0)]
  | 1, 0, .T1 => [(2, .T11, 1)]
  | 1, 0, .T00 => [(2, .T100, 0)]
  | 1, 0, .T01 => [(2, .T101, 0)]
  | 1, 0, .T100 => [(2, .T11, 1)]
  | 1, 0, .T101 => [(2, .T11, 1)]
  | 1, 0, .T11 => [(2, .T11, 1)]
  | 1, 1, .E => [(0, .E, 0)]
  | 1, 1, .T1 => [(0, .T01, 0)]
  | 1, 1, .T00 => [(0, .T00, 1)]
  | 1, 1, .T01 => [(0, .T00, 1)]
  | 1, 1, .T100 => [(0, .T01, 0)]
  | 1, 1, .T101 => [(0, .T01, 0)]
  | 1, 1, .T11 => [(0, .T01, 0)]
  | 2, 0, .E => [(0, .T01, 0)]
  | 2, 0, .T1 => [(0, .T01, 0)]
  | 2, 0, .T00 => [(0, .T01, -1)]
  | 2, 0, .T01 => [(0, .T01, 1)]
  | 2, 0, .T100 => [(0, .T01, 0)]
  | 2, 0, .T101 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, -1)]
  | 2, 0, .T11 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, -1)]
  | 2, 1, .E => [(2, .T101, 0)]
  | 2, 1, .T1 => [(2, .T1, 0)]
  | 2, 1, .T00 => [(2, .T101, 0)]
  | 2, 1, .T01 => [(0, .T01, 1), (1, .T101, 0), (2, .T100, -2), (2, .T101, -2), (2, .T11, 0)]
  | 2, 1, .T100 => [(2, .T100, 1)]
  | 2, 1, .T101 => [(2, .T100, 1)]
  | 2, 1, .T11 => [(2, .T101, -1)]
  | 3, 0, .E => [(1, .T01, 0)]
  | 3, 0, .T1 => [(2, .T100, 1)]
  | 3, 0, .T00 => [(1, .T01, -1)]
  | 3, 0, .T01 => [(1, .T01, 1)]
  | 3, 0, .T100 => [(2, .T100, 1)]
  | 3, 0, .T101 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, 1), (2, .T101, -1), (2, .T11, -1)]
  | 3, 1, .E => [(1, .E, 0)]
  | 3, 1, .T1 => [(1, .T01, 0)]
  | 3, 1, .T00 => [(1, .T00, 1)]
  | 3, 1, .T01 => [(1, .T00, 1)]
  | 3, 1, .T100 => [(1, .T01, 0)]
  | 3, 1, .T101 => [(1, .T01, 0)]
  | 3, 1, .T11 => [(1, .T01, 0)]
  | 4, 0, .E => [(3, .T1, 0)]
  | 4, 0, .T1 => [(3, .T11, 1)]
  | 4, 0, .T00 => [(3, .T100, 0)]
  | 4, 0, .T01 => [(3, .T101, 0)]
  | 4, 0, .T100 => [(3, .T11, 1)]
  | 4, 0, .T101 => [(3, .T11, 1)]
  | 4, 0, .T11 => [(3, .T11, 1)]
  | 4, 1, .E => [(2, .T101, 0)]
  | 4, 1, .T00 => [(2, .T101, 0)]
  | 4, 1, .T01 => [(0, .T01, -1), (1, .T101, 0), (2, .T100, 0), (2, .T101, 0), (2, .T11, 0)]
  | 5, 0, .E => [(2, .T11, 1)]
  | 5, 0, .T1 => [(2, .T11, 1)]
  | 5, 0, .T00 => [(2, .T11, 0)]
  | 5, 0, .T01 => [(2, .T11, 2)]
  | 5, 0, .T100 => [(2, .T11, 1)]
  | 5, 0, .T101 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, 1)]
  | 5, 0, .T11 => [(0, .T01, 0), (1, .T101, -1), (2, .T100, -1), (2, .T101, -1), (2, .T11, 1)]
  | _, _, _ => []

private def phiL : Fin 6 → Fin 2 → Tag → ℕ
  | 0, 1, .E => 1
  | 0, 1, .T1 => 2
  | 0, 1, .T00 => 1
  | 0, 1, .T01 => 1
  | 0, 1, .T100 => 2
  | 0, 1, .T101 => 3
  | 0, 1, .T11 => 2
  | 2, 0, .E => 1
  | 2, 0, .T1 => 1
  | 2, 0, .T01 => 3
  | 2, 0, .T100 => 1
  | 2, 0, .T101 => 1
  | 2, 0, .T11 => 1
  | 2, 1, .E => 1
  | 2, 1, .T1 => 1
  | 2, 1, .T00 => 1
  | 2, 1, .T01 => 4
  | 2, 1, .T100 => 3
  | 2, 1, .T101 => 3
  | 3, 0, .E => 1
  | 3, 0, .T1 => 4
  | 3, 0, .T01 => 3
  | 3, 0, .T100 => 4
  | 3, 0, .T101 => 4
  | 4, 1, .E => 3
  | 4, 1, .T00 => 3
  | 4, 1, .T01 => 3
  | 5, 0, .E => 1
  | 5, 0, .T1 => 1
  | 5, 0, .T01 => 3
  | 5, 0, .T100 => 1
  | 5, 0, .T101 => 2
  | 5, 0, .T11 => 2
  | _, _, _ => 0

private def reqS : Fin 6 → Fin 2 → Tag → ℤ
  | 0, 1, .T1 => 1
  | 0, 1, .T00 => 1
  | 0, 1, .T01 => 1
  | 0, 1, .T100 => 5
  | 0, 1, .T101 => 5
  | 0, 1, .T11 => 5
  | 2, 0, .T101 => 1
  | 2, 0, .T11 => 1
  | 2, 1, .T00 => 4
  | 2, 1, .T01 => 4
  | 3, 0, .T100 => 3
  | 3, 0, .T101 => 3
  | 3, 0, .T11 => 3
  | 4, 1, .T00 => 2
  | 4, 1, .T01 => 2
  | 5, 0, .T101 => 1
  | 5, 0, .T11 => 1
  | _, _, _ => -999

private def specLVal (q : Fin 6) (t : Tag) (q' : Fin 6) (t' : Tag) : Option ℤ :=
  (specLList q t).findSome? fun (a, b, v) => if a == q' && b == t' then some v else none

private def specIVal (q : Fin 6) (cb : Fin 2) (t : Tag) (q' : Fin 6) (t' : Tag) : Option ℤ :=
  (specInnerList q cb t).findSome? fun (a, b, v) => if a == q' && b == t' then some v else none

private def isBaseL (q : Fin 6) (t : Tag) : Bool :=
  t == .E || t == .T1 || (q.val == 0 && t == .T100) ||
  match cm q (tagHead t) with
  | none => true
  | some (none, _) => true
  | some (some _, Stmt.write _ Dir.right) => true
  | some (some _, Stmt.write _ Dir.left) => false

private def checkBaseL : Bool :=
  (List.finRange 6).all fun q =>
    (match simExitR 3 q [] with
     | none => false
     | some none => true
     | some (some (_, q', l')) =>
       let lt := trim0 l'
       match specLVal q .E q' (tagOf lt) with
       | some v => decide ((defects lt : ℤ) ≤ v)
       | none => false) &&
    (match simExitR 3 q [1] with
     | none => false
     | some none => true
     | some (some (_, q', l')) =>
       let lt := trim0 l'
       match specLVal q .T1 q' (tagOf lt) with
       | some v => decide ((defects lt : ℤ) ≤ v)
       | none => false) &&
    (match specLVal 0 .T100 1 .T101 with
     | some v => decide ((0 : ℤ) ≤ v)
     | none => false)

private theorem checkBaseL_ok : checkBaseL = true := by decide

private def checkEvalLTables : Bool :=
 -- 1. Check 1-step right exit matches SpecL
  ((List.finRange 6).all fun q =>
   allTags.all fun t0 =>
   allTags.all fun tr =>
     if t0 == .E || t0 == .T1 || tr == .E then true else
     let b0 := tagHead t0
     if (cconsTag b0 tr).1 != t0 then true else
     let din : ℤ := (cconsTag b0 tr).2
     match cm q b0 with
     | some (some nq, Stmt.write w Dir.right) =>
       let (tgOut, dout) := cconsTag w tr
       match specLVal q t0 nq tgOut with
       | some v => decide ((dout : ℤ) - din ≤ v)
       | none => false
     | _ => true) &&
 -- 2. Check inner bounce `phiL`, `reqS`, `specInnerList` closure on ALL 84 nodes
  ((List.finRange 6).all fun q =>
   (List.finRange 2).all fun cb =>
   allTags.all fun tg =>
     match cm q cb with
     | none => true
     | some (none, _) => true
     | some (some nq, Stmt.write w Dir.right) =>
       let (tgOut, dout) := cconsTag w tg
       match specIVal q cb tg nq tgOut with
       | some v => decide ((dout : ℤ) ≤ v)
       | none => false
     | some (some nq, Stmt.write w Dir.left) =>
       (if !isBaseL nq tg then
         decide ((6 * biasL nq (tagHead tg) + rankL nq (tagHead tg) : ℤ) ≤ reqS q cb tg)
        else true) &&
       ((specLList nq tg).all fun (qr, tn, mdd) =>
         decide ((phiL qr w tn : ℤ) + 2 * mdd + 1 ≤ (phiL q cb tg : ℤ)) &&
         (if reqS qr w tn > -500 then decide (reqS q cb tg > -500 ∧
           6 * mdd + reqS qr w tn ≤ reqS q cb tg) else true) &&
         ((specInnerList qr w tn).all fun (qo, tgOut, vdd) =>
           match specIVal q cb tg qo tgOut with
           | some v => decide (mdd + vdd ≤ v)
           | none => false))) &&
 -- 3. Check outer split `(q0, t0) -> (tr0, din)`: Call `d0`, after Call `d1 strict`, and `SI - din
 -- <= SpecL`!
  ((List.finRange 6).all fun q0 =>
   allTags.all fun t0 =>
   allTags.all fun tr0 =>
     if isBaseL q0 t0 || tr0 == .E then true else
     let b0 := tagHead t0
     if (cconsTag b0 tr0).1 != t0 then true else
     let din : ℤ := (cconsTag b0 tr0).2
     match cm q0 b0 with
     | some (some nq, Stmt.write w Dir.left) =>
       let avail : ℤ := 6 * (din + biasL q0 b0) + rankL q0 b0
       (if !isBaseL nq tr0 then
         decide ((6 * biasL nq (tagHead tr0) + rankL nq (tagHead tr0) : ℤ) ≤ avail)
        else true) &&
       ((specLList nq tr0).all fun (qr, tn, mdd) =>
         (if reqS qr w tn > -500 then decide (6 * mdd + reqS qr w tn < avail) else true) &&
         ((specInnerList qr w tn).all fun (qo, tgOut, vdd) =>
           match specLVal q0 t0 qo tgOut with
           | some v => decide (mdd + vdd - din ≤ v)
           | none => false))
     | _ => false)

private theorem checkEvalLTables_ok : checkEvalLTables = true := by decide

private def outerM (q : Fin 6) (xs : List (Fin 2)) : ℕ :=
  6 * (defects xs + biasL q (tagHead (tagOf xs))) + rankL q (tagHead (tagOf xs))

private def EvalLRes (q : Fin 6) (xs : List (Fin 2)) : Prop :=
  HaltsLe0 q (mkLB xs) ∨
  ∃ (n : ℕ) (q' : Fin 6) (xs' : List (Fin 2)) (v : ℤ),
    isCanon xs' = true ∧
    ExitR n q (mkLB xs) q' (mkLB xs') ∧
    specLVal q (tagOf xs) q' (tagOf xs') = some v ∧
    (defects xs' : ℤ) ≤ (defects xs : ℤ) + v

private theorem evalL_base_case (q : Fin 6) (xs : List (Fin 2)) (hc : isCanon xs = true)
    (hb : isBaseL q (tagOf xs) = true) : EvalLRes q xs := by
  have hchk := checkBaseL_ok
  simp only [checkBaseL, List.all_eq_true, Bool.and_eq_true] at hchk
  rcases hchk q (List.mem_finRange q) with ⟨⟨hE, h1⟩, hA100⟩
  cases htg : tagOf xs with
  | E =>
    have hnil : xs = [] := by
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · rfl
      · simp [tagOf] at htg
      · f2 a <;> f2 b <;> simp [isCanon] at hc <;> simp [tagOf] at htg
      · f2 a <;> f2 b <;> f2 c <;> simp [tagOf] at htg
    subst hnil
    have hsim := simExitR_sound 3 q []
    cases hr : simExitR 3 q [] with
    | none => rw [hr] at hE; exact Bool.noConfusion hE
    | some o =>
      rw [hr] at hE hsim
      cases o with
      | none => exact Or.inl hsim
      | some res =>
        rcases res with ⟨n, q', l'⟩
        dsimp only at hE
        set lt := trim0 l'
        cases hv : specLVal q .E q' (tagOf lt) with
        | none => simp only [lt, hv] at hE; exact Bool.noConfusion hE
        | some v =>
          simp only [lt, hv] at hE
          have hle : (defects lt : ℤ) ≤ v := of_decide_eq_true hE
          exact Or.inr
            ⟨n, q', lt, v, isCanon_trim0 l', by rw [mkLB_trim0]; exact hsim,
              hv, by simp [defects]; omega⟩
  | T1 =>
    have h1x : xs = [1] := by
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp [tagOf] at htg
      · rcases fin2_cases_eq a with rfl | rfl
        · simp [isCanon] at hc
        · rfl
      · f2 a <;> f2 b <;> simp [isCanon] at hc <;> simp [tagOf] at htg
      · f2 a <;> f2 b <;> f2 c <;> simp [tagOf] at htg
    subst h1x
    have hsim := simExitR_sound 3 q [1]
    cases hr : simExitR 3 q [1] with
    | none => rw [hr] at h1; exact Bool.noConfusion h1
    | some o =>
      rw [hr] at h1 hsim
      cases o with
      | none => exact Or.inl hsim
      | some res =>
        rcases res with ⟨n, q', l'⟩
        dsimp only at h1
        set lt := trim0 l'
        cases hv : specLVal q .T1 q' (tagOf lt) with
        | none => simp only [lt, hv] at h1; exact Bool.noConfusion h1
        | some v =>
          simp only [lt, hv] at h1
          have hle : (defects lt : ℤ) ≤ v := of_decide_eq_true h1
          exact Or.inr
            ⟨n, q', lt, v, isCanon_trim0 l', by rw [mkLB_trim0]; exact hsim,
              hv, by simp [defects]; omega⟩
  | _ =>
    by_cases hA : q.val = 0 ∧ tagOf xs = .T100
    · rcases hA with ⟨hq0, ht100⟩
      have hq : q = 0 := Fin.ext hq0
      subst hq
 -- xs = 1 :: 0 :: 0 :: r0 :: rest
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [tagOf] at ht100
      · simp [tagOf] at ht100
      · f2 a <;> f2 b <;> simp [tagOf] at ht100
      · f2 a <;> f2 b <;> f2 c <;> simp [tagOf] at ht100
        cases rest with
        | nil => simp [isCanon] at hc
        | cons r0 tail =>
          have hcan_out : isCanon (1 :: 0 :: 1 :: r0 :: tail) = true := hc
          have htg_out : tagOf (1 :: 0 :: 1 :: r0 :: tail) = .T101 := rfl
          have hd_le : defects (1 :: 0 :: 1 :: r0 :: tail) ≤ defects (1 :: 0 :: 0 :: r0 :: tail) :=
            by
            f2 r0 <;> (simp [defects]; try omega)
          cases hv : specLVal 0 .T100 1 .T101 with
          | none => rw [hv] at hA100; exact Bool.noConfusion hA100
          | some v =>
            rw [hv] at hA100
            have hv0 : (0 : ℤ) ≤ v := of_decide_eq_true hA100
            exact Or.inr ⟨5, 1, 1 :: 0 :: 1 :: r0 :: tail, v, hcan_out,
              evalL_A_100 (mkLB (r0 :: tail)), by rw [htg_out]; exact hv, by omega⟩
    · -- 1-step right exit or halt!
      have hhb := tagOf_head hc
      have hne_e : tagOf xs ≠ .E := by rw [htg]; decide
      have hne_t1 : tagOf xs ≠ .T1 := by rw [htg]; decide
      have hxs_cons : ∃ b0 rest, xs = b0 :: rest ∧ rest ≠ [] := by
        rcases xs with _ | ⟨b0, _ | ⟨b1, t⟩⟩
        · simp [tagOf] at hne_e
        · simp [tagOf] at hne_t1
        · exact ⟨b0, b1 :: t, rfl, List.cons_ne_nil _ _⟩
      rcases hxs_cons with ⟨b0, rest, rfl, hne⟩
      have hb0 : b0 = tagHead (tagOf (b0 :: rest)) := by simpa using hhb
      have hcr : isCanon rest = true := canon_tail_of_cons hc hne
      have htr_ok : (isBaseL q (tagOf (b0 :: rest)) = true) := hb
      simp only [isBaseL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htr_ok
      have hstep_case : (match cm q b0 with
          | none => true | some (none, _) => true
          | some (some _, Stmt.write _ Dir.right) => true
          | some (some _, Stmt.write _ Dir.left) => false) = true := by
        rw [hb0]
        rcases htr_ok with ((h1 | h2) | h3) | h4
        · exact absurd h1 hne_e
        · exact absurd h2 hne_t1
        · exact absurd h3 hA
        · exact h4
      cases htr : cm q b0 with
      | none => exact Or.inl (HaltsLe0.of_none (by simpa using htr))
      | some val =>
        rcases val with ⟨mq, st⟩
        cases mq with
        | none =>
          exact Or.inl fun R =>
            ⟨1, ⟨none, ((⟨b0, mkLB rest, R⟩ : Tape (Fin 2)).write st.symbol).move st.dir⟩,
            by rw [multiStep_one, step]; simp [htr], rfl⟩
        | some nq =>
          rcases st with ⟨w, d⟩
          cases d with
          | left => simp [htr] at hstep_case
          | right =>
            have hcc := ccons_tag_and_defects b0 hcr
            rw [cons_eq_ccons hne] at hcc
            have hcw := ccons_tag_and_defects w hcr
            have h1 := checkEvalLTables_ok
            simp only [checkEvalLTables, Bool.and_eq_true, List.all_eq_true] at h1
            have hc1 :=
              h1.1.1 q (List.mem_finRange _) (tagOf (b0 :: rest)) (mem_allTags _) (tagOf rest)
                (mem_allTags _)
            have hcond1 : ((tagOf (b0 :: rest) == .E || tagOf (b0 :: rest) == .T1 || tagOf rest ==
              .E) = false) := by
              have hre : tagOf rest ≠ .E := by
                rcases rest with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, t⟩⟩⟩
                · exact absurd rfl hne
                · simp [tagOf]
                · f2 r0 <;> f2 r1 <;> simp [isCanon] at hcr <;> simp [tagOf]
                · f2 r0 <;> f2 r1 <;> f2 r2 <;> simp [tagOf]
              simp [hne_e, hne_t1, hre]
            rw [ite_eq_right (by simp [hcond1])] at hc1
            rw [← hb0] at hc1
            have hcond2 : ((cconsTag b0 (tagOf rest)).1 != tagOf (b0 :: rest)) = false := by
              simp [hcc.1]
            rw [ite_eq_right (by simp [hcond2]), htr] at hc1
            dsimp only at hc1
            cases hv : specLVal q (tagOf (b0 :: rest)) nq (cconsTag w (tagOf rest)).1 with
            | none => simp only [hv] at hc1; exact Bool.noConfusion hc1
            | some v =>
              simp only [hv] at hc1
              have hle : ((cconsTag w (tagOf rest)).2 : ℤ) - ((cconsTag b0 (tagOf rest)).2 : ℤ) ≤ v
                :=
                of_decide_eq_true hc1
              refine Or.inr ⟨1, nq, ccons w rest, v, isCanon_ccons w rest hcr, ?_, ?_, ?_⟩
              · rw [mkLB_ccons]; exact ExitR.base_cons htr
              · rw [hcw.1]; exact hv
              · omega

private theorem evalBounceL (B : ℕ)
    (ihOut : ∀ (q : Fin 6) (xs : List (Fin 2)),
      isCanon xs = true → outerM q xs < B → EvalLRes q xs) :
    ∀ (m : ℕ) (q : Fin 6) (cb : Fin 2) (rest : List (Fin 2)),
      isCanon rest = true →
      2 * defects rest + phiL q cb (tagOf rest) = m →
      (reqS q cb (tagOf rest) > -500 → 6 * (defects rest : ℤ) + reqS q cb (tagOf rest) < (B : ℤ)) →
      HaltsLe0 q (cb >> mkLB rest) ∨
      ∃ (n : ℕ) (qo : Fin 6) (out : List (Fin 2)) (v : ℤ),
        isCanon out = true ∧
        ExitR n q (cb >> mkLB rest) qo (mkLB out) ∧
        specIVal q cb (tagOf rest) qo (tagOf out) = some v ∧
        (defects out : ℤ) ≤ (defects rest : ℤ) + v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro q cb rest hcr hm hbud
    have ht := checkEvalLTables_ok
    simp only [checkEvalLTables, Bool.and_eq_true, List.all_eq_true] at ht
    have hu := ht.1.2 q (List.mem_finRange _) cb (List.mem_finRange _) (tagOf rest) (mem_allTags _)
    cases htr : cm q cb with
    | none => exact Or.inl (HaltsLe0.of_none (by simpa using htr))
    | some val =>
      rcases val with ⟨mq, st⟩
      cases mq with
      | none =>
        exact Or.inl fun R =>
          ⟨1, ⟨none, ((⟨cb, mkLB rest, R⟩ : Tape (Fin 2)).write st.symbol).move st.dir⟩,
          by rw [multiStep_one, step]; simp [htr], rfl⟩
      | some nq =>
        rcases st with ⟨w, d⟩
        rw [htr] at hu
        cases d with
        | right =>
          dsimp only at hu
          have hcw := ccons_tag_and_defects w hcr
          cases hv : specIVal q cb (tagOf rest) nq (cconsTag w (tagOf rest)).1 with
          | none => rw [hv] at hu; exact Bool.noConfusion hu
          | some v =>
            rw [hv] at hu
            have hle : ((cconsTag w (tagOf rest)).2 : ℤ) ≤ v := of_decide_eq_true hu
            refine Or.inr ⟨1, nq, ccons w rest, v, isCanon_ccons w rest hcr, ?_, ?_, ?_⟩
            · rw [mkLB_ccons]; exact ExitR.base_cons htr
            · rw [hcw.1]; exact hv
            · omega
        | left =>
          dsimp only at hu
          simp only [Bool.and_eq_true, List.all_eq_true] at hu
          rcases hu with ⟨hreq_self, htrans⟩
          have hsub : EvalLRes nq rest := by
            by_cases hb : isBaseL nq (tagOf rest) = true
            · exact evalL_base_case nq rest hcr hb
            · have hb' : (!isBaseL nq (tagOf rest)) = true := by simp [hb]
              rw [ite_eq_left hb'] at hreq_self
              have hr_ge : (6 * biasL nq (tagHead (tagOf rest)) + rankL nq (tagHead (tagOf rest)) :
                ℤ) ≤ reqS q cb (tagOf rest) :=
                of_decide_eq_true hreq_self
              have hr_gt : reqS q cb (tagOf rest) > -500 := by omega
              have hltB := hbud hr_gt
              apply ihOut nq rest hcr
              dsimp only [outerM]; omega
          rcases hsub with hh | ⟨n₁, qr, rest₁, mdd, hcr1, hex1, hsp1, hd1⟩
          · exact Or.inl (HaltsLe0.of_stepL_cons htr hh)
          · have hmem := lookupMax_mem hsp1
            have hstep := htrans (qr, tagOf rest₁, mdd) hmem
            dsimp only at hstep
            rcases hstep with ⟨⟨hphi, hreq_nxt⟩, hsi_all⟩
            have hphi_lt : 2 * defects rest₁ + phiL qr w (tagOf rest₁) < m := by
              have hp := of_decide_eq_true hphi
              omega
            have hbud_nxt : reqS qr w (tagOf rest₁) > -500 →
                6 * (defects rest₁ : ℤ) + reqS qr w (tagOf rest₁) < (B : ℤ) := by
              intro hgt
              rw [ite_eq_left hgt] at hreq_nxt
              have ⟨hgt_cur, hle⟩ := of_decide_eq_true hreq_nxt
              have hltB := hbud hgt_cur
              omega
            rcases ih _ hphi_lt qr w rest₁ hcr1 rfl hbud_nxt with hh2 |
              ⟨n₂, qo, out, vdd, hcout, hex2, hsi2, hd2⟩
            · exact Or.inl (HaltsLe0.of_bounce_cons htr hex1 hh2)
            · have hmem2 := lookupMax_mem hsi2
              have hcomb := hsi_all (qo, tagOf out, vdd) hmem2
              cases hv : specIVal q cb (tagOf rest) qo (tagOf out) with
              | none => rw [hv] at hcomb; exact Bool.noConfusion hcomb
              | some v =>
                rw [hv] at hcomb
                have hle : mdd + vdd ≤ v := of_decide_eq_true hcomb
                exact Or.inr ⟨1 + n₁ + n₂, qo, out, v, hcout,
                  ExitR.bounce_cons htr hex1 hex2, hv, by omega⟩

private theorem evalL_terminates_aux :
    ∀ (B : ℕ) (L : ℕ) (q : Fin 6) (xs : List (Fin 2)),
      isCanon xs = true → outerM q xs = B → xs.length = L → EvalLRes q xs := by
  intro B
  induction B using Nat.strong_induction_on with
  | h B ihB =>
    intro L
    induction L using Nat.strong_induction_on with
    | h L ihL =>
      intro q xs hc hB hL
      by_cases hb : isBaseL q (tagOf xs) = true
      · exact evalL_base_case q xs hc hb
      · have hne_e : tagOf xs ≠ .E := by intro h; simp [isBaseL, h] at hb
        have hne_t1 : tagOf xs ≠ .T1 := by intro h; simp [isBaseL, h] at hb
        rcases xs with _ | ⟨b0, _ | ⟨b1, tail⟩⟩
        · simp [tagOf] at hne_e
        · simp [tagOf] at hne_t1
        set rest := b1 :: tail
        have hne : rest ≠ [] := List.cons_ne_nil _ _
        have hcr : isCanon rest = true := canon_tail_of_cons hc hne
        have hre : tagOf rest ≠ .E := by
          rcases rest with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, t⟩⟩⟩
          · exact absurd rfl hne
          · simp [tagOf]
          · f2 r0 <;> f2 r1 <;> simp [isCanon] at hcr <;> simp [tagOf]
          · f2 r0 <;> f2 r1 <;> f2 r2 <;> simp [tagOf]
        have hb0 : b0 = tagHead (tagOf (b0 :: rest)) := by simpa using tagOf_head hc
        have hcc := ccons_tag_and_defects b0 hcr
        rw [cons_eq_ccons hne] at hcc
        have ht := checkEvalLTables_ok
        simp only [checkEvalLTables, Bool.and_eq_true, List.all_eq_true] at ht
        have ho :=
          ht.2 q (List.mem_finRange _) (tagOf (b0 :: rest)) (mem_allTags _) (tagOf rest)
            (mem_allTags _)
        rw [ite_eq_right (by simp [hb, hre])] at ho
        rw [← hb0] at ho
        rw [ite_eq_right (by simp [hcc.1])] at ho
        cases htr : cm q b0 with
        | none => rw [htr] at ho; exact Bool.noConfusion ho
        | some val =>
          rcases val with ⟨mq, st⟩
          cases mq with
          | none => rw [htr] at ho; exact Bool.noConfusion ho
          | some nq =>
            rcases st with ⟨w, d⟩
            cases d with
            | right => rw [htr] at ho; exact Bool.noConfusion ho
            | left =>
              rw [htr] at ho
              dsimp only at ho
              simp only [Bool.and_eq_true, List.all_eq_true] at ho
              rcases ho with ⟨hd0, htrans⟩
 -- Call on `(nq, rest)` (`rest.length < L`, `outerM nq rest ≤ B`!)
              have hcall0 : EvalLRes nq rest := by
                by_cases hb_r : isBaseL nq (tagOf rest) = true
                · exact evalL_base_case nq rest hcr hb_r
                · rw [ite_eq_left (by simp [hb_r])] at hd0
                  have hle := of_decide_eq_true hd0
                  have hM_le : outerM nq rest ≤ B := by
                    dsimp only [outerM] at hB ⊢
                    rw [← hb0] at hB
                    omega
                  by_cases hlt : outerM nq rest < B
                  · exact ihB _ hlt rest.length nq rest hcr rfl rfl
                  · exact ihL _ (by simp [rest] at hL ⊢; omega) nq rest hcr (by omega) rfl
              rcases hcall0 with hh0 | ⟨n₁, qr, rest₁, mdd, hcr1, hex1, hsp1, hd1⟩
              · exact Or.inl (HaltsLe0.of_stepL_cons htr hh0)
              · have hstep := htrans (qr, tagOf rest₁, mdd) (lookupMax_mem hsp1)
                dsimp only at hstep
                rcases hstep with ⟨hreq1, hsi_all⟩
                have hbud : reqS qr w (tagOf rest₁) > -500 →
                    6 * (defects rest₁ : ℤ) + reqS qr w (tagOf rest₁) < (B : ℤ) := by
                  intro hgt
                  rw [ite_eq_left hgt] at hreq1
                  have hlt := of_decide_eq_true hreq1
                  dsimp only [outerM] at hB; rw [← hb0] at hB; omega
                have ihOut : ∀ (q' : Fin 6) (ys : List (Fin 2)),
                  isCanon ys = true → outerM q' ys < B → EvalLRes q' ys :=
                  fun q' ys hy hlt => ihB _ hlt ys.length q' ys hy rfl rfl
                rcases evalBounceL B ihOut _ qr w rest₁ hcr1 rfl hbud with hh2 |
                  ⟨n₂, qo, out, vdd, hcout, hex2, hsi2, hd2⟩
                · exact Or.inl (HaltsLe0.of_bounce_cons htr hex1 hh2)
                · have hcomb := hsi_all (qo, tagOf out, vdd) (lookupMax_mem hsi2)
                  cases hv : specLVal q (tagOf (b0 :: rest)) qo (tagOf out) with
                  | none => rw [hv] at hcomb; exact Bool.noConfusion hcomb
                  | some v =>
                    rw [hv] at hcomb
                    have hle : mdd + vdd - ((cconsTag b0 (tagOf rest)).2 : ℤ) ≤ v :=
                      of_decide_eq_true hcomb
                    exact Or.inr ⟨1 + n₁ + n₂, qo, out, v, hcout,
                      ExitR.bounce_cons htr hex1 hex2, hv, by omega⟩

private theorem evalL_terminates (q : Fin 6) (l : zB) :
    HaltsLe0 q l ∨ ∃ n q' l', ExitR n q l q' l' := by
  obtain ⟨xs, hc, rfl⟩ := exists_canon_mkLB l
  rcases evalL_terminates_aux _ _ q xs hc rfl rfl with hh | ⟨n, q', xs', _, _, hex, _, _⟩
  · exact Or.inl hh
  · exact Or.inr ⟨n, q', mkLB xs', hex⟩

private theorem escape_right_list (xs : List (Fin 2)) :
    ∀ (q : Fin 6) (a : Fin 2) (L : zB),
      (∃ n c', multiStep cm ⟨some q, ⟨a, L, mkLB xs⟩⟩ n = some c' ∧ (step cm c').isNone) ∨
      (∃ n q' L', n ≥ xs.length + 1 ∧ q'.val ≤ 3 ∧
        multiStep cm ⟨some q, ⟨a, L, mkLB xs⟩⟩ n = some ⟨some q', ⟨0, L', default⟩⟩) := by
  induction xs with
  | nil =>
    intro q a L
    rcases evalL_terminates q (a >> L) with hh | ⟨n, q', l', hex⟩
    · obtain ⟨n, c', hms, hn⟩ := hh default
      exact Or.inl ⟨n, c', by simpa using hms, hn⟩
    · have hrun := hex.run default
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head,
        default_tail] at hrun
      exact Or.inr ⟨n, q', l', hex.pos, hex.right_q, hrun⟩
  | cons b xs ih =>
    intro q a L
    rcases evalL_terminates q (a >> L) with hh | ⟨n₁, q₁, l₁, hex⟩
    · obtain ⟨n, c', hms, hn⟩ := hh (b >> mkLB xs)
      exact Or.inl ⟨n, c', by simpa using hms, hn⟩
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

private theorem exists_encLeft_of_head0_no1111 :
    ∀ (xs : List (Fin 2)),
      No1111 (mkLB xs) →
      ∃ L : List (ℕ × ℕ), encLeft L = (0 : Fin 2) >> mkLB xs := by
  intro xs
  induction n : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    intro hno
    cases xs with
    | nil =>
      refine ⟨[], ?_⟩
      exact zero_cons_default.symm
    | cons a rest =>
      f2 a
      · -- `0 :: rest`: if `rest` is all zeros -> `[]`; else bump head `0` count!
        have hno_r : No1111 (mkLB rest) := no1111_tail_cons hno
        obtain ⟨L, hL⟩ := ih rest.length (by simp at n; omega) rest rfl hno_r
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
      · -- `1 :: rest`: count 1, 2, or 3 consecutive leading `1`s (cannot be 4 by `No1111`!)
        cases rest with
        | nil =>
          refine ⟨[(0, 0)], ?_⟩
          rfl
        | cons b r1 =>
          f2 b
          · -- `1 :: 0 :: r1` -> block `(0, 0)` followed by `0 :: r1`!
            have hno_r : No1111 (mkLB r1) := no1111_tail_cons (no1111_tail_cons hno)
            obtain ⟨L, hL⟩ := ih r1.length (by simp at n; omega) r1 rfl hno_r
            refine ⟨(0, 0) :: L, ?_⟩
            change (0 : Fin 2) >> ((1 : Fin 2) >> encLeft L) = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 :
              Fin 2) >> mkLB r1))
            rw [hL]
          · -- `1 :: 1 :: r1`
            cases r1 with
            | nil =>
              refine ⟨[(0, 1)], ?_⟩
              rfl
            | cons c r2 =>
              f2 c
              · -- `1 :: 1 :: 0 :: r2` -> block `(0, 1)` followed by `0 :: r2`!
                have hno_r : No1111 (mkLB r2) :=
                  no1111_tail_cons (no1111_tail_cons (no1111_tail_cons hno))
                obtain ⟨L, hL⟩ := ih r2.length (by simp at n; omega) r2 rfl hno_r
                refine ⟨(0, 1) :: L, ?_⟩
                change (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft L)) =
                  (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> mkLB r2)))
                rw [hL]
              · -- `1 :: 1 :: 1 :: r2`
                cases r2 with
                | nil =>
                  refine ⟨[(0, 2)], ?_⟩
                  rfl
                | cons d r3 =>
                  f2 d
                  · -- `1 :: 1 :: 1 :: 0 :: r3` -> block `(0, 2)` followed by `0 :: r3`!
                    have hno_r : No1111 (mkLB r3) :=
                      no1111_tail_cons (no1111_tail_cons (no1111_tail_cons (no1111_tail_cons hno)))
                    obtain ⟨L, hL⟩ := ih r3.length (by simp at n; omega) r3 rfl hno_r
                    refine ⟨(0, 2) :: L, ?_⟩
                    change (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encLeft
                      L))) =
                      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2)
                        >> mkLB r3))))
                    rw [hL]
                  · exfalso; exact hno 0 ⟨
                      by simp [mkLB_cons, Turing.ListBlank.nth_zero, Turing.ListBlank.head_cons],
                      by simp [mkLB_cons, Turing.ListBlank.nth_zero,
                        Turing.ListBlank.head_cons],
                      by simp [mkLB_cons, Turing.ListBlank.nth_zero,
                        Turing.ListBlank.head_cons],
                      by simp [mkLB_cons, Turing.ListBlank.nth_zero,
                        Turing.ListBlank.head_cons]⟩

private theorem exists_encLeft_tail_of_no1111 {t : zB} (h : No1111 t) :
    ∃ L : List (ℕ × ℕ), (encLeft L).tail = t := by
  obtain ⟨xs, rfl⟩ := exists_mkLB t
  obtain ⟨L, hL⟩ := exists_encLeft_of_head0_no1111 xs h
  exact ⟨L, by rw [hL, Turing.ListBlank.tail_cons]⟩

-- ============================================================================
-- Section 7: Full-Sweep Closure, Transfer & Blank-Tape Reachability
-- ============================================================================

private theorem canon_stack_closed (m : StackMode) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ReachesPlus cm (evalCanonCfg m L R) cfg' ∧
      ((∃ m' L' R', cfg' = evalCanonCfg m' L' R') ∨ (step cm cfg').isNone) := by
  set c0 := evalCanonCfg m L R
  have hstep0 : ∃ c_s, step cm c0 = some c_s := by
    cases m <;> simp [c0, evalCanonCfg, step, cm, cModeState]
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
      · -- A (0): 2 extra steps `A0->1RB, B0->1RC` -> C (2)
        have h1 : step cm ⟨some 0, ⟨0, L₂, default⟩⟩ = some
          ⟨some 1, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ := by
          simp [step, cm, Turing.Tape.move, Tape.write]
        have h2 : step cm ⟨some 1, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ = some
          ⟨some 2, ⟨0, (1 : Fin 2) >> ((1 : Fin 2) >> L₂), default⟩⟩ := by
          simp [step, cm, Turing.Tape.move, Tape.write]
        have hrun' : multiStep cm c₁ (n₂ + 2) = some
          ⟨some 2, ⟨0, (1 : Fin 2) >> ((1 : Fin 2) >> L₂), default⟩⟩ := by
          rw [show n₂ + 2 = (n₂ + 1) + 1 by omega]
          exact multiStep_trans (multiStep_trans hrun2_c1 (multiStep_one cm _ ▸ h1)) (multiStep_one
            cm _ ▸ h2)
        have hno : No1111 ((1 : Fin 2) >> ((1 : Fin 2) >> L₂)) := left_no1111_of_default hc1L hrun'
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 2, ⟨0, (1 : Fin 2) >> ((1 : Fin 2) >> L₂), default⟩⟩,
          ⟨n₁ + (n₂ + 2), by omega, multiStep_trans hrun1 hrun'⟩,
          Or.inl ⟨.mC, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView,
          hL', encRight_nil]
      · -- B (1): 1 extra step `B0->1RC` -> C (2)
        have h1 : step cm ⟨some 1, ⟨0, L₂, default⟩⟩ = some
          ⟨some 2, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ := by
          simp [step, cm, Turing.Tape.move, Tape.write]
        have hrun' : multiStep cm c₁ (n₂ + 1) = some ⟨some 2, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩ :=
          multiStep_trans hrun2_c1 (multiStep_one cm _ ▸ h1)
        have hno : No1111 ((1 : Fin 2) >> L₂) := left_no1111_of_default hc1L hrun'
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 2, ⟨0, (1 : Fin 2) >> L₂, default⟩⟩,
          ⟨n₁ + (n₂ + 1), by omega, multiStep_trans hrun1 hrun'⟩,
          Or.inl ⟨.mC, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView,
          hL', encRight_nil]
      · -- C (2): already in `.mC`!
        have hno : No1111 L₂ := left_no1111_of_default hc1L hrun2_c1
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 2, ⟨0, L₂, default⟩⟩,
          ⟨n₁ + n₂, by omega, multiStep_trans hrun1 hrun2_c1⟩,
          Or.inl ⟨.mC, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView,
          hL', encRight_nil]
      · -- D (q₂ = 3): already in `.mD`!
        have hno : No1111 L₂ := left_no1111_of_default hc1L hrun2_c1
        obtain ⟨L', hL'⟩ := exists_encLeft_tail_of_no1111 hno
        refine ⟨⟨some 3, ⟨0, L₂, default⟩⟩, ⟨n₁ + n₂, by omega, multiStep_trans hrun1 hrun2_c1⟩,
          Or.inl ⟨.mD, L', [], ?_⟩⟩
        simp [evalCanonCfg, cModeState, applyView,
          hL', encRight_nil]
      · exact absurd hq2R (by decide)
      · exact absurd hq2R (by decide)

private def c2s : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | 4 => 1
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
  refine Or.inr ⟨.mC, .mC, (0, 0), id, fun L => (0, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  refine ⟨2, by omega, ?_⟩
  have hz : (encRight (z :: R)).head = 0 := by
    rcases z with ⟨a, b⟩; exact PairStack.encRightParam_head 0 1 1 1 1 3 (by omega) a b R
  have hR : (encRight ((0, 0) :: z :: R)).tail =
      (1 : Fin 2) >> ((0 : Fin 2) >> (encRight (z :: R)).tail) := by
    have h1 : encRight ((0, 0) :: z :: R) = (0 : Fin 2) >> ((1 : Fin 2) >> encRight (z :: R)) := rfl
    rw [h1, Turing.ListBlank.tail_cons]
    conv_lhs => rw [← Turing.ListBlank.cons_head_tail (encRight (z :: R)), hz]
  have hL : encLeft ((0, 0) :: L) = (0 : Fin 2) >> ((1 : Fin 2) >> encLeft L) := rfl
  simp only [evalStackCfg, modeState, applyView, listblank_append_nil, id]
  rw [hR, hL]
  rw [multiStep_succ, step]
  simp only [target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, Option.map_some, Option.bind_some]
  rw [multiStep_one, step]
  simp only [target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, Option.map_some]

-- Fast concrete list-tape runner for `init_reaches_stack_system` (20 steps)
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
  refine ⟨.mD, [(1, 0)], [(0, 0), (0, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  refine ⟨20, by omega, ?_⟩
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) = toCfg (some 0, 0, [], []) := rfl
  rw [hinit]
  have hrun : runListCfg 20 (some 0, 0, [], []) = some (some (modeState .mD), 0, [0, 0, 1],
    [1, 0, 1, 0, 1]) := by decide
  have hms := runListCfg_sound 20 _ _ hrun
  have hL : mkLB [0, 0, 1] = applyView (.id []) (encLeft [(1, 0)]) := by
    have h1 : trim0 [0, 0, 1] = trim0 [0, 0, 1] := by decide
    have h2 : mkLB [0, 0, 1] = mkLB [0, 0, 1] := by rw [← mkLB_trim0 [0, 0, 1], h1, mkLB_trim0]
    have he : encLeft [(1, 0)] = mkLB [0, 0, 1] := rfl
    rw [h2]; simp only [applyView, he, listblank_append_nil]
  have hR : mkLB [1, 0, 1, 0, 1] = applyView (.tail []) (encRight [(0, 0), (0, 0), (0, 0)]) := by
    have h1 : trim0 [1, 0, 1, 0, 1] = trim0 [1, 0, 1, 0, 1] := by decide
    have h2 : mkLB [1, 0, 1, 0, 1] = mkLB [1, 0, 1, 0, 1] := by
      rw [← mkLB_trim0 [1, 0, 1, 0, 1], h1, mkLB_trim0]
    have he : encRight [(0, 0), (0, 0), (0, 0)] = (0 : Fin 2) >> mkLB [1, 0, 1, 0, 1] := rfl
    rw [h2]; simp only [applyView, he, Turing.ListBlank.tail_cons, listblank_append_nil]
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

end BusyBeaver.M_1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0REHHH
