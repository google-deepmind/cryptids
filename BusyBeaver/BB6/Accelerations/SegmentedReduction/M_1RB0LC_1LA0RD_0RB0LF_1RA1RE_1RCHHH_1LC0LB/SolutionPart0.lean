/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.RunWin

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB

/-! ## 1. Canonical Machine Tables  -/

/-- `797:#155 / 608:#114 / 515:#98`: `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`. -/
def tm155 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

/-- `797:#487 / 608:#367 / 515:#312`: `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`. -/
def tm487 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

/-! ## 2. Complete 6/6 `TableIso` Permutations & Proofs -/

/-- State permutation `#155 -> #487`: `[4, 2, 1, 0, 3, 5]` (`flip = false`). -/
def sigma155To487 : Fin 6 → Fin 6
  | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 5

theorem tableIso_155_to_487 :
    ∀ (q : Fin 6) (a : Fin 2),
      tm487 (sigma155To487 q) a = (tm155 q a).map (Counter.conjOut sigma155To487 false) := by
  intro q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-! ## 3. Universal `TableIso` Transport & `Cfg`-View Lemmas -/

theorem reachesIn_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    {k : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : ReachesIn M_src k c₁ c₂) :
    ReachesIn M_tgt k (Counter.conjCfg σ f c₁) (Counter.conjCfg σ f c₂) := by
  unfold ReachesIn at *
  rw [Counter.multiStep_conj_of_tableIso h_iso c₁ k, h, Option.map_some]

theorem reachesPlus_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [M_src]⊢⁺ c₂) :
    (Counter.conjCfg σ f c₁) [M_tgt]⊢⁺ (Counter.conjCfg σ f c₂) := by
  rcases h with ⟨k, hk, hms⟩
  exact ⟨k, hk, reachesIn_conj_of_tableIso h_iso hms⟩

theorem step_isNone_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    (c : Cfg (Fin 2) (Fin 6)) :
    (step M_tgt (Counter.conjCfg σ f c)).isNone = (step M_src c).isNone := by
  rw [Counter.step_conj_of_tableIso h_iso c, Option.isNone_map]

/-! ### Exact `Cfg`-View Transport Lemmas (Non-Mirrored and Mirrored) -/

/-! ### Blank-Tape Start Identities Across All 3 Frames -/

theorem init_487_in_155 :
    (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
      Counter.conjCfg sigma155To487 false ⟨some 3, ⟨0, default, default⟩⟩ :=
  rfl

/-! ## 4. Parameterized Pure-Kernel Finite-Window Micro-Stepper -/

theorem lb_append_assoc (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    (xs ++ ys) +> lb = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

/-- Configuration decoded from a finite window `(q, dR, ls, rs)` over arbitrary tails `(l, r)`. -/
def evalWin (l r : ListBlank (Fin 2)) (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2)) :
    Cfg (Fin 2) (Fin 6) :=
  if dR then (ls +> l) {{q}}> (rs +> r) else (ls +> l) <{{q}} (rs +> r)

theorem evalWin_init (q : Fin 6) :
    evalWin default default q true [] [] = ⟨some q, ⟨0, default, default⟩⟩ := by
  simp [evalWin, ListBlank.append, ListBlank.head_default, ListBlank.tail_default]

def pushWin (b : Bool) (w : Fin 2) (xs : List (Fin 2)) : List (Fin 2) :=
  if b && w == 0 && xs.isEmpty then [] else w :: xs

private theorem pushWin_sound {b : Bool} (w : Fin 2) (xs : List (Fin 2)) (s : ListBlank (Fin 2))
    (hb : b = true → s = default) :
    pushWin b w xs +> s = (w :: xs) +> s := by
  unfold pushWin
  cases b with
  | false => rfl
  | true =>
    rw [hb rfl]
    cases xs with
    | cons _ _ => simp [List.isEmpty]
    | nil =>
      match w with
      | ⟨0, _⟩ => exact (ListBlank.cons_zero_default (n := 2)).symm
      | ⟨1, _⟩ => rfl
      | ⟨_ + 2, hw⟩ => omega

/-- Single reflective TM step on a finite window `(q, dR, ls, rs)` with blank-tail flags `bL, bR`. -/
def stepWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool)
    (st : Fin 6 × Bool × List (Fin 2) × List (Fin 2)) :
    Option (Fin 6 × Bool × List (Fin 2) × List (Fin 2)) :=
  let (q, dR, ls, rs) := st
  let scan? : Option (Fin 2 × List (Fin 2) × List (Fin 2)) :=
    if dR then
      match rs with
      | a :: rs₀ => some (a, ls, rs₀)
      | [] => if bR then some (0, ls, []) else none
    else
      match ls with
      | a :: ls₀ => some (a, ls₀, rs)
      | [] => if bL then some (0, [], rs) else none
  match scan? with
  | none => none
  | some (x, ls₀, rs₀) =>
    match M q x with
    | some (some q', Stmt.write w Dir.right) =>
      some (q', true, pushWin bL w ls₀, rs₀)
    | some (some q', Stmt.write w Dir.left) =>
      some (q', false, ls₀, pushWin bR w rs₀)
    | _ => none

/-- Multi-step reflective TM execution on a finite window (`n` steps). -/
def multiStepWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool) :
    ℕ → (Fin 6 × Bool × List (Fin 2) × List (Fin 2)) →
      Option (Fin 6 × Bool × List (Fin 2) × List (Fin 2))
  | 0, st => some st
  | n + 1, st => (stepWin M bL bR st).bind (multiStepWin M bL bR n)

/-- Boolean certificate checker for an `n`-step window transition (closed by `by decide`). -/
def checkWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool) (n : ℕ)
    (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2))
    (q' : Fin 6) (dR' : Bool) (ls' rs' : List (Fin 2)) : Bool :=
  multiStepWin M bL bR n (q, dR, ls, rs) == some (q', dR', ls', rs')

/-- Boolean certificate checker for a halting window configuration (`step M cfg = none`). -/
def isHaltWin (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool)
    (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2)) : Bool :=
  let scan? : Option (Fin 2) :=
    if dR then
      match rs with
      | a :: _ => some a
      | [] => if bR then some 0 else none
    else
      match ls with
      | a :: _ => some a
      | [] => if bL then some 0 else none
  match scan? with
  | none => false
  | some x => (M q x).isNone

/-- Boolean certificate checker: window runs `n` steps and lands on a halting configuration. -/
def checkWinHalt (M : Machine (Fin 2) (Fin 6)) (bL bR : Bool) (n : ℕ)
    (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2)) : Bool :=
  match multiStepWin M bL bR n (q, dR, ls, rs) with
  | none => false
  | some (q', dR', ls', rs') => isHaltWin M bL bR q' dR' ls' rs'

theorem stepWin_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}
    (hs : stepWin M bL bR (q, dR, ls, rs) = some (q', dR', ls', rs')) :
    step M (evalWin l r q dR ls rs) = some (evalWin l r q' dR' ls' rs') := by
  have h_exec : ∀ (x : Fin 2) (ls₀ rs₀ : List (Fin 2)),
      evalWin l r q dR ls rs = ⟨some q, ⟨x, ls₀ +> l, rs₀ +> r⟩⟩ →
      (match M q x with
       | some (some q₁, Stmt.write w Dir.right) => some (q₁, true, pushWin bL w ls₀, rs₀)
       | some (some q₁, Stmt.write w Dir.left) => some (q₁, false, ls₀, pushWin bR w rs₀)
       | _ => none) = some (q', dR', ls', rs') →
      step M (evalWin l r q dR ls rs) = some (evalWin l r q' dR' ls' rs') := by
    intro x ls₀ rs₀ hev hm
    rw [hev]
    rcases htm : M q x with _ | ⟨q_opt, stmt⟩
    · rw [htm] at hm; nomatch hm
    · rcases q_opt with _ | q₁
      · rw [htm] at hm; nomatch hm
      · rcases stmt with ⟨w, dir⟩
        cases dir with
        | right =>
          rw [htm] at hm
          injection hm with htuple
          injection htuple with hq hd
          injection hd with hdR hls
          injection hls with hls' hrs'
          subst hq; subst hdR; subst hls'; subst hrs'
          simp only [step, htm, Option.map_some, Tape.write, Tape.move, evalWin, ite_true,
            pushWin_sound w ls₀ l hL]
          rfl
        | left =>
          rw [htm] at hm
          injection hm with htuple
          injection htuple with hq hd
          injection hd with hdR hls
          injection hls with hls' hrs'
          subst hq; subst hdR; subst hls'; subst hrs'
          simp only [step, htm, Option.map_some, Tape.write, Tape.move, evalWin, Bool.false_eq_true,
            ite_false, pushWin_sound w rs₀ r hR]
          rfl
  unfold stepWin at hs
  cases dR with
  | true =>
    cases rs with
    | cons a rs₀ =>
      exact h_exec a ls rs₀ (by simp [evalWin, ListBlank.append]) hs
    | nil =>
      cases bR with
      | false => simp at hs
      | true =>
        exact h_exec 0 ls []
          (by simp [evalWin, ListBlank.append, hR rfl, ListBlank.head_default,
            ListBlank.tail_default])
          hs
  | false =>
    cases ls with
    | cons a ls₀ =>
      exact h_exec a ls₀ rs (by simp [evalWin, ListBlank.append]) hs
    | nil =>
      cases bL with
      | false => simp at hs
      | true =>
        exact h_exec 0 [] rs
          (by simp [evalWin, ListBlank.append, hL rfl, ListBlank.head_default,
            ListBlank.tail_default])
          hs

theorem multiStepWin_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default) :
    ∀ (n : ℕ) {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)},
      multiStepWin M bL bR n (q, dR, ls, rs) = some (q', dR', ls', rs') →
      ReachesIn M n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
  | 0, q, q', dR, dR', ls, rs, ls', rs', h => by
    simp only [multiStepWin, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ReachesIn.zero M _
  | n + 1, q, q', dR, dR', ls, rs, ls', rs', h => by
    simp only [multiStepWin] at h
    cases hs : stepWin M bL bR (q, dR, ls, rs) with
    | none => rw [hs] at h; cases h
    | some mid =>
      rcases mid with ⟨qm, dRm, lsm, rsm⟩
      rw [hs, Option.bind_some] at h
      exact ReachesIn.step_left (stepWin_sound hL hR hs) (multiStepWin_sound hL hR n h)

theorem checkWin_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {n : ℕ} {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}
    (h : checkWin M bL bR n q dR ls rs q' dR' ls' rs' = true) :
    ReachesIn M n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs') := by
  unfold checkWin at h
  exact multiStepWin_sound hL hR n (beq_iff_eq.mp h)

theorem checkWin_reachesPlus {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {n : ℕ} (hn : 0 < n) {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}
    (h : checkWin M bL bR n q dR ls rs q' dR' ls' rs' = true) :
    (evalWin l r q dR ls rs) [M]⊢⁺ (evalWin l r q' dR' ls' rs') :=
  ⟨n, hn, checkWin_sound hL hR h⟩

theorem isHaltWin_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {q : Fin 6} {dR : Bool} {ls rs : List (Fin 2)}
    (h : isHaltWin M bL bR q dR ls rs = true) :
    (step M (evalWin l r q dR ls rs)).isNone = true := by
  unfold isHaltWin at h
  cases dR with
  | true =>
    cases rs with
    | cons a rs₀ =>
      simp only [evalWin, ite_true, ListBlank.append, step, ListBlank.head_cons,
        Option.isNone_map]
      exact h
    | nil =>
      cases bR with
      | false => simp at h
      | true =>
        simp only [evalWin, ite_true, ListBlank.append, hR rfl, step, ListBlank.head_default,
          Option.isNone_map]
        exact h
  | false =>
    cases ls with
    | cons a ls₀ =>
      simp only [evalWin, Bool.false_eq_true, ite_false, ListBlank.append, step,
        ListBlank.head_cons, Option.isNone_map]
      exact h
    | nil =>
      cases bL with
      | false => simp at h
      | true =>
        simp only [evalWin, Bool.false_eq_true, ite_false, ListBlank.append, hL rfl, step,
          ListBlank.head_default, Option.isNone_map]
        exact h

theorem checkWinHalt_sound {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : ListBlank (Fin 2)}
    (hL : bL = true → l = default) (hR : bR = true → r = default)
    {n : ℕ} (hn : 0 < n) {q : Fin 6} {dR : Bool} {ls rs : List (Fin 2)}
    (h : checkWinHalt M bL bR n q dR ls rs = true) :
    ∃ cfg', ((evalWin l r q dR ls rs) [M]⊢⁺ cfg') ∧ (step M cfg').isNone = true := by
  unfold checkWinHalt at h
  cases hm : multiStepWin M bL bR n (q, dR, ls, rs) with
  | none => rw [hm] at h; cases h
  | some st' =>
    rcases st' with ⟨q', dR', ls', rs'⟩
    rw [hm] at h
    exact ⟨evalWin l r q' dR' ls' rs', ⟨n, hn, multiStepWin_sound hL hR n hm⟩,
      isHaltWin_sound hL hR h⟩

/-! ## 1. Finite-List Evaluation of `SegRegionKind` Lists -/

/-- Evaluates a list of segmented half-tape regions to a single finite `List (Fin 2)`. -/
def evalSegmentedList : List (SegRegionKind (Fin 2)) → List (Fin 2)
  | [] => []
  | reg :: rest => evalSegRegion reg ++ evalSegmentedList rest

theorem evalSegmentedHalf_eq_append :
    ∀ regs : List (SegRegionKind (Fin 2)),
      evalSegmentedHalf regs = evalSegmentedList regs +> (default : ListBlank (Fin 2))
  | [] => rfl
  | reg :: rest => by
    simp only [evalSegmentedHalf, evalSegmentedList, evalSegmentedHalf_eq_append rest,
      lb_append_assoc]

/-! ## 2. `ListBlank.nth` on `w +> default` & Finite-List Forbidden Factors -/

theorem nth_append_default_of_ge :
    ∀ (w : List (Fin 2)) (n : ℕ), w.length ≤ n →
      (w +> (default : ListBlank (Fin 2))).nth n = 0
  | [], n, _ => WordRunStack.nth_default n
  | _ :: w, 0, h => nomatch Nat.not_succ_le_zero w.length h
  | _ :: w, n + 1, h => by
    simp only [ListBlank.append, WordRunStack.nth_cons_succ]
    exact nth_append_default_of_ge w n (Nat.le_of_succ_le_succ h)

/-! ## 3. Compositional `NoFactor` Lemmas for E1=155 Payloads (`[1,1,1]` & `[0,0,0,1]`) -/

/-! ## 4. General Non-Universal DFA `IsTrulyNowhereDenseHalf` Constructor -/

/-! ## 5. Prefix-Hereditary Credit Balance `IsTrulyNowhereDenseHalf` Constructor (SEG-1) -/

/-! ## 1. Exact 18-Rule `SRS18` Transition System -/

inductive Mode18 where
  | B
  | C
  deriving DecidableEq

abbrev Cfg18 := Mode18 × List (Fin 2) × List (Fin 2)

/-- Exact 18-rule deterministic transition function `(q, l, r) ↦ some (rawSteps, (q', l', r'))`.
    `l` and `r` are head-nearest bit first; `l_exact = true` for wall rules, `r_exact = false`
    for all 18 rules. -/
def step18 : Cfg18 → Option (ℕ × Cfg18)
  -- Wall rules (`l` exact)
  | (.B, [], r) => some (4, (.C, [], 0 :: 0 :: r))                              -- G1
  | (.B, [0], r) => some (22, (.C, [1], r))                                     -- H1
  | (.B, [1], 0 :: r') => some (13, (.C, [1], r'))                              -- H3a
  | (.B, [1], 1 :: r') => some (5, (.C, [1], r'))                               -- H3b
  | (.B, [1, 0], r) => some (7, (.C, [], 1 :: 0 :: 0 :: r))                     -- G101
  | (.B, [1, 0, 1], r) => some (10, (.C, [1], 0 :: 0 :: r))                     -- H2
  -- Interior B rules
  | (.B, 0 :: 0 :: l', r) => some (3, (.C, 0 :: l', 0 :: r))                    -- B1
  | (.B, 0 :: 1 :: l', r) => some (2, (.B, l', 1 :: 0 :: r))                    -- B2
  | (.B, 1 :: 1 :: l', r) => some (2, (.C, l', 0 :: 0 :: r))                    -- B3
  | (.B, 1 :: 0 :: 0 :: l', r) => some (4, (.C, 1 :: l', 0 :: 0 :: r))          -- B4
  | (.B, 1 :: 0 :: 1 :: 0 :: l', r) => some (7, (.C, 1 :: l', 1 :: 0 :: 0 :: r)) -- B5
  | (.B, 1 :: 0 :: 1 :: 1 :: l', r) => some (4, (.B, l', 0 :: 1 :: 0 :: 0 :: r)) -- B6
  -- Interior C rules
  | (.C, l, 0 :: 1 :: r') => some (3, (.B, 0 :: l, 0 :: r'))                    -- C1
  | (.C, l, 0 :: 0 :: 0 :: r') => some (5, (.B, 0 :: l, 0 :: 1 :: r'))          -- C2
  | (.C, l, 0 :: 0 :: 1 :: r') => some (3, (.C, 1 :: 1 :: 0 :: l, r'))          -- C3
  | (.C, l, 1 :: 0 :: 1 :: r') => some (3, (.B, 1 :: 1 :: 0 :: l, r'))          -- C4
  | (.C, l, 1 :: 0 :: 0 :: 0 :: r') => some (6, (.C, 1 :: 1 :: 1 :: 0 :: l, r')) -- C5
  | (.C, l, 1 :: 0 :: 0 :: 1 :: r') => some (4, (.C, 0 :: 1 :: 1 :: 0 :: l, r')) -- C6
  | _ => none

/-! ## 2. Exact Raw-TM Soundness on `tm155` (`evalTracked18`) -/

def mode18State : Mode18 → Fin 6
  | .B => 1
  | .C => 2

def evalTracked18 (c : Cfg18) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (mode18State c.1), ⟨1, (c.2.1 ++ [1]) +> default, c.2.2 +> default⟩⟩

private theorem evalWin_head1 (l r : ListBlank (Fin 2)) (q : Fin 6) (ls rs : List (Fin 2)) :
    evalWin l r q true ls (1 :: rs) = ⟨some q, ⟨1, ls +> l, rs +> r⟩⟩ := by
  simp [evalWin, ListBlank.append]

private theorem evalWin_head1_L (l r : ListBlank (Fin 2)) (q : Fin 6) (ls rs : List (Fin 2)) :
    evalWin l r q false (1 :: ls) rs = ⟨some q, ⟨1, ls +> l, rs +> r⟩⟩ := by
  simp [evalWin, ListBlank.append]

private theorem rule_wall_sound (q q' : Mode18) (ls ls' rs rs' r_tail : List (Fin 2)) (n : ℕ)
    (hchk : checkWin tm155 true false n
      (mode18State q) true (ls ++ [1]) (1 :: rs)
      (mode18State q') true (ls' ++ [1]) (1 :: rs') = true) :
    ReachesIn tm155 n
      (evalTracked18 (q, ls, rs ++ r_tail)) (evalTracked18 (q', ls', rs' ++ r_tail)) := by
  have h := checkWin_sound (M := tm155) (bL := true) (bR := false)
    (l := default) (r := r_tail +> default) (fun _ => rfl) (fun hc => by cases hc) hchk
  rw [evalWin_head1, evalWin_head1] at h
  unfold evalTracked18
  rw [lb_append_assoc rs r_tail, lb_append_assoc rs' r_tail]
  exact h

private theorem rule_int_sound (q q' : Mode18) (ls ls' l_tail rs rs' r_tail : List (Fin 2)) (n : ℕ)
    (hchk : checkWin tm155 false false n
      (mode18State q) true ls (1 :: rs)
      (mode18State q') true ls' (1 :: rs') = true) :
    ReachesIn tm155 n
      (evalTracked18 (q, ls ++ l_tail, rs ++ r_tail))
      (evalTracked18 (q', ls' ++ l_tail, rs' ++ r_tail)) := by
  have h := checkWin_sound (M := tm155) (bL := false) (bR := false)
    (l := (l_tail ++ [1]) +> default) (r := r_tail +> default)
    (fun hc => by cases hc) (fun hc => by cases hc) hchk
  rw [evalWin_head1, evalWin_head1] at h
  unfold evalTracked18
  rw [List.append_assoc ls l_tail [1], lb_append_assoc ls (l_tail ++ [1]),
    List.append_assoc ls' l_tail [1], lb_append_assoc ls' (l_tail ++ [1]),
    lb_append_assoc rs r_tail, lb_append_assoc rs' r_tail]
  exact h

private theorem rule_int_sound_L (q q' : Mode18) (ls ls' l_tail rs rs' r_tail : List (Fin 2)) (n : ℕ)
    (hchk : checkWin tm155 false false n
      (mode18State q) true ls (1 :: rs)
      (mode18State q') false (1 :: ls') rs' = true) :
    ReachesIn tm155 n
      (evalTracked18 (q, ls ++ l_tail, rs ++ r_tail))
      (evalTracked18 (q', ls' ++ l_tail, rs' ++ r_tail)) := by
  have h := checkWin_sound (M := tm155) (bL := false) (bR := false)
    (l := (l_tail ++ [1]) +> default) (r := r_tail +> default)
    (fun hc => by cases hc) (fun hc => by cases hc) hchk
  rw [evalWin_head1, evalWin_head1_L] at h
  unfold evalTracked18
  rw [List.append_assoc ls l_tail [1], lb_append_assoc ls (l_tail ++ [1]),
    List.append_assoc ls' l_tail [1], lb_append_assoc ls' (l_tail ++ [1]),
    lb_append_assoc rs r_tail, lb_append_assoc rs' r_tail]
  exact h

/-- All 18 `step18` rules simulate exact raw-TM transitions of `tm155`. -/
theorem step18_sound {c c' : Cfg18} {n : ℕ} (h : step18 c = some (n, c')) :
    0 < n ∧ ReachesIn tm155 n (evalTracked18 c) (evalTracked18 c') := by
  rcases c with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_wall_sound .B .C [] [] [] [0, 0] r 4 (by decide)⟩
    | [0], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_wall_sound .B .C [0] [1] [] [] r 22 (by decide)⟩
    | [1], 0 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_wall_sound .B .C [1] [1] [0] [] r' 13 (by decide)⟩
    | [1], 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_wall_sound .B .C [1] [1] [1] [] r' 5 (by decide)⟩
    | [1], [] => simp [step18] at h
    | [1, 0], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_wall_sound .B .C [1, 0] [] [] [1, 0, 0] r 7 (by decide)⟩
    | [1, 0, 1], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_wall_sound .B .C [1, 0, 1] [1] [] [0, 0] r 10 (by decide)⟩
    | 0 :: 0 :: l', r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .B .C [0, 0] [0] l' [] [0] r 3 (by decide)⟩
    | 0 :: 1 :: l', r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound_L .B .B [0, 1] [] l' [] [1, 0] r 2 (by decide)⟩
    | 1 :: 1 :: l', r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound_L .B .C [1, 1] [] l' [] [0, 0] r 2 (by decide)⟩
    | 1 :: 0 :: 0 :: l', r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .B .C [1, 0, 0] [1] l' [] [0, 0] r 4 (by decide)⟩
    | 1 :: 0 :: 1 :: 0 :: l', r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .B .C [1, 0, 1, 0] [1] l' [] [1, 0, 0] r 7 (by decide)⟩
    | 1 :: 0 :: 1 :: 1 :: l', r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound_L .B .B [1, 0, 1, 1] [] l' [] [0, 1, 0, 0] r 4 (by decide)⟩
  | C =>
    match r with
    | 0 :: 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound_L .C .B [] [0] l [0, 1] [0] r' 3 (by decide)⟩
    | 0 :: 0 :: 0 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound_L .C .B [] [0] l [0, 0, 0] [0, 1] r' 5 (by decide)⟩
    | 0 :: 0 :: 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .C .C [] [1, 1, 0] l [0, 0, 1] [] r' 3 (by decide)⟩
    | 1 :: 0 :: 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .C .B [] [1, 1, 0] l [1, 0, 1] [] r' 3 (by decide)⟩
    | 1 :: 0 :: 0 :: 0 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .C .C [] [1, 1, 1, 0] l [1, 0, 0, 0] [] r' 6 (by decide)⟩
    | 1 :: 0 :: 0 :: 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by decide, rule_int_sound .C .C [] [0, 1, 1, 0] l [1, 0, 0, 1] [] r' 4 (by decide)⟩
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      simp [step18] at h

/-- `(C, l, 1::1::r')` reaches halting state `(A, 1)` on `tm155` in 2 transitions (`A1 = ---`). -/
theorem step18_C11_halts (l r' : List (Fin 2)) :
    ∃ cfg', ((evalTracked18 (.C, l, 1 :: 1 :: r')) [tm155]⊢⁺ cfg') ∧
      (step tm155 cfg').isNone = true := by
  have h := checkWinHalt_sound (M := tm155) (bL := false) (bR := false)
    (l := (l ++ [1]) +> default) (r := r' +> default)
    (fun hc => by cases hc) (fun hc => by cases hc)
    (n := 2) (by decide) (q := 2) (dR := true) (ls := []) (rs := [1, 1, 1]) (by decide)
  rw [evalWin_head1] at h
  exact h

/-! ## 3. Exact `Q_A / Q_B` Conservation Law (`alt-seg-guard1`) -/

/-! ## 4. Right-Suffix Invariance & Constructive `LFC(SRS18)` Reduction (`alt-seg-flip`) -/

end BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB
