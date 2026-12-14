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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LDHHH.SolutionPart0

/-!
# Pure-Kernel Constructive Termination of `INT16 := SRS18 \ {G1, G101}` (`E155TermINT16`)

Proves full constructive termination (`TermINT16`, zero `Classical.em`, zero `sorry`,
zero `native_decide`) of ALL 16 non-growing rules of `SRS18` (`INT12 ∪ {H1, H2, H3a, H3b}`)
on ALL finite configurations `(q, l, r)`, using the exact `DB(2, 2)` 7-state wall-aware
right-wall peeling certificate (`WL, WR, HB, HC ∈ {0..4}`, 616 constraints verified by
`decide`, adapted from `alt-seg-macro`).

Consequence (`term18_of_G1_G101_peel`):
Proving global `Term18` (which `E155SegMCBridge` lifts directly to `HasSegmentedReduction` on all
3 E1=155 holdouts `#155`, `#487`, `#503`) reduces constructively to bounding only the 2 growing
wall rules `G1 = (.B, [], r)` and `G101 = (.B, [1, 0], r)`!
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LDHHH

/-! ## 1. Exact 16-Rule Non-Growing Sub-System `INT16 := SRS18 \ {G1, G101}` -/

/-- Exact 16-rule transition function `INT16 := SRS18 \ {G1, G101}`. -/
def stepINT16 : Cfg18 → Option Cfg18
  -- Wall rules (excluding G1 = [] and G101 = [1, 0])
  | (.B, [0], r) => some (.C, [1], r)                                -- H1
  | (.B, [1], 0 :: r') => some (.C, [1], r')                         -- H3a
  | (.B, [1], 1 :: r') => some (.C, [1], r')                         -- H3b
  | (.B, [1, 0, 1], r) => some (.C, [1], 0 :: 0 :: r)                -- H2
  -- Interior B rules
  | (.B, 0 :: 0 :: l', r) => some (.C, 0 :: l', 0 :: r)              -- B1
  | (.B, 0 :: 1 :: l', r) => some (.B, l', 1 :: 0 :: r)              -- B2
  | (.B, 1 :: 1 :: l', r) => some (.C, l', 0 :: 0 :: r)              -- B3
  | (.B, 1 :: 0 :: 0 :: l', r) => some (.C, 1 :: l', 0 :: 0 :: r)    -- B4
  | (.B, 1 :: 0 :: 1 :: 0 :: l', r) => some (.C, 1 :: l', 1 :: 0 :: 0 :: r) -- B5
  | (.B, 1 :: 0 :: 1 :: 1 :: l', r) => some (.B, l', 0 :: 1 :: 0 :: 0 :: r) -- B6
  -- Interior C rules
  | (.C, l, 0 :: 1 :: r') => some (.B, 0 :: l, 0 :: r')              -- C1
  | (.C, l, 0 :: 0 :: 0 :: r') => some (.B, 0 :: l, 0 :: 1 :: r')    -- C2
  | (.C, l, 0 :: 0 :: 1 :: r') => some (.C, 1 :: 1 :: 0 :: l, r')    -- C3
  | (.C, l, 1 :: 0 :: 1 :: r') => some (.B, 1 :: 1 :: 0 :: l, r')    -- C4
  | (.C, l, 1 :: 0 :: 0 :: 0 :: r') => some (.C, 1 :: 1 :: 1 :: 0 :: l, r') -- C5
  | (.C, l, 1 :: 0 :: 0 :: 1 :: r') => some (.C, 0 :: 1 :: 1 :: 0 :: l, r') -- C6
  | _ => none

def iterINT16 : ℕ → Cfg18 → Option Cfg18
  | 0, c => some c
  | k + 1, c => (stepINT16 c).bind (iterINT16 k)

theorem stepINT16_len_le {c c' : Cfg18} (h : stepINT16 c = some c') :
    c'.2.1.length + c'.2.2.length ≤ c.2.1.length + c.2.2.length := by
  rcases c with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [0], r | [1], 0 :: r | [1], 1 :: r | [1, 0, 1], r
    | 0 :: 0 :: _, r | 0 :: 1 :: _, r | 1 :: 1 :: _, r | 1 :: 0 :: 0 :: _, r
    | 1 :: 0 :: 1 :: 0 :: _, r | 1 :: 0 :: 1 :: 1 :: _, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h; simp <;> omega
    | [], _ | [1], [] | [1, 0], _ => simp [stepINT16] at h
  | C =>
    match r with
    | 0 :: 1 :: _ | 0 :: 0 :: 0 :: _ | 0 :: 0 :: 1 :: _ | 1 :: 0 :: 1 :: _
    | 1 :: 0 :: 0 :: 0 :: _ | 1 :: 0 :: 0 :: 1 :: _ =>
      simp only [stepINT16, Option.some.injEq] at h; subst h; simp; omega
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      simp [stepINT16] at h

theorem stepINT16_append_right {q q' : Mode18} {l l' r r' : List (Fin 2)}
    (h : stepINT16 (q, l, r) = some (q', l', r')) (t : List (Fin 2)) :
    stepINT16 (q, l, r ++ t) = some (q', l', r' ++ t) := by
  cases q with
  | B =>
    match l, r with
    | [0], r | [1], 0 :: r | [1], 1 :: r | [1, 0, 1], r
    | 0 :: 0 :: _, r | 0 :: 1 :: _, r | 1 :: 1 :: _, r | 1 :: 0 :: 0 :: _, r
    | 1 :: 0 :: 1 :: 0 :: _, r | 1 :: 0 :: 1 :: 1 :: _, r =>
      simp only [stepINT16, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | [], _ | [1], [] | [1, 0], _ => simp [stepINT16] at h
  | C =>
    match r with
    | 0 :: 1 :: _ | 0 :: 0 :: 0 :: _ | 0 :: 0 :: 1 :: _ | 1 :: 0 :: 1 :: _
    | 1 :: 0 :: 0 :: 0 :: _ | 1 :: 0 :: 0 :: 1 :: _ =>
      simp only [stepINT16, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      simp [stepINT16] at h

/-! ## 2. Exact `DB(2, 2)` 7-State Wall-Aware Right-Wall Peeling Certificate -/

/-- 7-state wall-aware lookahead automaton (`0=W/E, 1=P0, 2=P1, 3=D00, 4=D01, 5=D10, 6=D11`). -/
def stepSt7 : Fin 2 → Fin 7 → Fin 7
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => 5
  | ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨1, _⟩, ⟨2, _⟩ => 6
  | ⟨0, _⟩, ⟨3, _⟩ => 3
  | ⟨1, _⟩, ⟨3, _⟩ => 5
  | ⟨0, _⟩, ⟨4, _⟩ => 3
  | ⟨1, _⟩, ⟨4, _⟩ => 5
  | ⟨0, _⟩, ⟨5, _⟩ => 4
  | ⟨1, _⟩, ⟨5, _⟩ => 6
  | ⟨0, _⟩, ⟨6, _⟩ => 4
  | ⟨1, _⟩, ⟨6, _⟩ => 6

def runSt7 : List (Fin 2) → Fin 7 → Fin 7
  | [], s => s
  | b :: xs, s => stepSt7 b (runSt7 xs s)

def stOf7 (w : List (Fin 2)) : Fin 7 := runSt7 w 0

theorem runSt7_append : ∀ (w t : List (Fin 2)) (s : Fin 7),
    runSt7 (w ++ t) s = runSt7 w (runSt7 t s)
  | [], _, _ => rfl
  | b :: xs, t, s => by simp only [List.cons_append, runSt7, runSt7_append xs t s]

def segPot7 (W : Fin 7 → Fin 2 → ℕ) : List (Fin 2) → Fin 7 → ℕ
  | [], _ => 0
  | b :: xs, s => W (runSt7 xs s) b + segPot7 W xs s

theorem segPot7_append (W : Fin 7 → Fin 2 → ℕ) :
    ∀ (w t : List (Fin 2)) (s : Fin 7),
      segPot7 W (w ++ t) s = segPot7 W w (runSt7 t s) + segPot7 W t s
  | [], _, _ => by simp [segPot7]
  | b :: xs, t, s => by
    simp only [List.cons_append, segPot7, runSt7_append, segPot7_append W xs t s]
    omega

/-- Z3-verified `WL` weights (`WL = [[3,1],[4,3],[3,2],[3,2],[3,2],[4,0],[4,3]]`). -/
def wl7 : Fin 7 → Fin 2 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 4 | ⟨1, _⟩, ⟨1, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 3 | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 3 | ⟨3, _⟩, ⟨1, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 3 | ⟨4, _⟩, ⟨1, _⟩ => 2
  | ⟨5, _⟩, ⟨0, _⟩ => 4 | ⟨5, _⟩, ⟨1, _⟩ => 0
  | ⟨6, _⟩, ⟨0, _⟩ => 4 | ⟨6, _⟩, ⟨1, _⟩ => 3

/-- Z3-verified `WR` weights (`WR = [[2,1],[3,4],[3,2],[3,1],[3,4],[2,4],[1,2]]`). -/
def wr7 : Fin 7 → Fin 2 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3 | ⟨1, _⟩, ⟨1, _⟩ => 4
  | ⟨2, _⟩, ⟨0, _⟩ => 3 | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 3 | ⟨3, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => 3 | ⟨4, _⟩, ⟨1, _⟩ => 4
  | ⟨5, _⟩, ⟨0, _⟩ => 2 | ⟨5, _⟩, ⟨1, _⟩ => 4
  | ⟨6, _⟩, ⟨0, _⟩ => 1 | ⟨6, _⟩, ⟨1, _⟩ => 2

/-- Z3-verified `HB`/`HC` head potentials (`7 x 7` each). -/
def h16 : Mode18 → Fin 7 → Fin 7 → ℕ
  | .B, ⟨0, _⟩, _ => 0
  | .B, ⟨1, _⟩, ⟨3, _⟩ => 1 | .B, ⟨1, _⟩, ⟨4, _⟩ => 1 | .B, ⟨1, _⟩, _ => 0
  | .B, ⟨2, _⟩, ⟨5, _⟩ => 2 | .B, ⟨2, _⟩, _ => 0
  | .B, ⟨3, _⟩, ⟨2, _⟩ => 3 | .B, ⟨3, _⟩, ⟨5, _⟩ => 2 | .B, ⟨3, _⟩, ⟨6, _⟩ => 1 | .B, ⟨3, _⟩, _ => 0
  | .B, ⟨4, _⟩, ⟨0, _⟩ => 3 | .B, ⟨4, _⟩, ⟨2, _⟩ => 3 | .B, ⟨4, _⟩, ⟨5, _⟩ => 2 | .B, ⟨4, _⟩, ⟨6, _⟩ => 1 | .B, ⟨4, _⟩, _ => 0
  | .B, ⟨5, _⟩, ⟨0, _⟩ => 1 | .B, ⟨5, _⟩, ⟨1, _⟩ => 1 | .B, ⟨5, _⟩, ⟨2, _⟩ => 1 | .B, ⟨5, _⟩, ⟨3, _⟩ => 4 | .B, ⟨5, _⟩, ⟨4, _⟩ => 1 | .B, ⟨5, _⟩, _ => 0
  | .B, ⟨6, _⟩, ⟨5, _⟩ => 3 | .B, ⟨6, _⟩, ⟨6, _⟩ => 2 | .B, ⟨6, _⟩, _ => 4
  | .C, ⟨0, _⟩, ⟨3, _⟩ => 1 | .C, ⟨0, _⟩, ⟨4, _⟩ => 4 | .C, ⟨0, _⟩, ⟨5, _⟩ => 3 | .C, ⟨0, _⟩, _ => 0
  | .C, ⟨1, _⟩, ⟨3, _⟩ => 1 | .C, ⟨1, _⟩, ⟨4, _⟩ => 4 | .C, ⟨1, _⟩, ⟨5, _⟩ => 3 | .C, ⟨1, _⟩, _ => 0
  | .C, ⟨2, _⟩, ⟨4, _⟩ => 3 | .C, ⟨2, _⟩, ⟨5, _⟩ => 2 | .C, ⟨2, _⟩, _ => 0
  | .C, ⟨3, _⟩, ⟨4, _⟩ => 3 | .C, ⟨3, _⟩, ⟨5, _⟩ => 2 | .C, ⟨3, _⟩, _ => 0
  | .C, ⟨4, _⟩, ⟨4, _⟩ => 3 | .C, ⟨4, _⟩, ⟨5, _⟩ => 2 | .C, ⟨4, _⟩, _ => 0
  | .C, ⟨5, _⟩, ⟨3, _⟩ => 1 | .C, ⟨5, _⟩, ⟨4, _⟩ => 4 | .C, ⟨5, _⟩, ⟨5, _⟩ => 3 | .C, ⟨5, _⟩, _ => 0
  | .C, ⟨6, _⟩, ⟨0, _⟩ => 1 | .C, ⟨6, _⟩, ⟨2, _⟩ => 1 | .C, ⟨6, _⟩, ⟨3, _⟩ => 1 | .C, ⟨6, _⟩, ⟨4, _⟩ => 4 | .C, ⟨6, _⟩, ⟨5, _⟩ => 3 | .C, ⟨6, _⟩, _ => 0

/-- Exact `ℕ`-valued `DB(2, 2)` potential `phi16` for `INT16`. -/
def phi16 (c : Cfg18) : ℕ :=
  segPot7 wl7 c.2.1 0 + segPot7 wr7 c.2.2 0 + h16 c.1 (stOf7 c.2.1) (stOf7 c.2.2)

def all7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

theorem mem_all7 (x : Fin 7) : x ∈ all7 := by
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => simp [all7]

def checkInt16Rule (lexact : Bool) (q q' : Mode18) (li ri lo ro : List (Fin 2)) : Bool :=
  let sLs := if lexact then [(0 : Fin 7)] else all7
  sLs.all fun sLt =>
    all7.all fun sRt =>
      let lhs := segPot7 wl7 lo sLt + segPot7 wr7 ro sRt +
        h16 q' (runSt7 lo sLt) (runSt7 ro sRt)
      let rhs := segPot7 wl7 li sLt + segPot7 wr7 ri sRt +
        h16 q (runSt7 li sLt) (runSt7 ri sRt)
      if sRt == 0 then decide (lhs + 1 ≤ rhs) else decide (lhs ≤ rhs)

private theorem phi16_rule_int (q q' : Mode18) (li ri lo ro : List (Fin 2))
    (hchk : checkInt16Rule false q q' li ri lo ro = true)
    (t u : List (Fin 2)) :
    phi16 (q', lo ++ t, ro ++ u) + (if u = [] then 1 else 0) ≤
      phi16 (q, li ++ t, ri ++ u) := by
  unfold checkInt16Rule at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
  have h := hchk (stOf7 t) (mem_all7 _) (stOf7 u) (mem_all7 _)
  unfold stOf7 at h
  unfold phi16
  simp only [segPot7_append, stOf7, runSt7_append]
  cases u with
  | nil =>
    have h' : segPot7 wl7 lo (runSt7 t 0) + segPot7 wr7 ro 0 +
        h16 q' (runSt7 lo (runSt7 t 0)) (runSt7 ro 0) + 1 ≤
        segPot7 wl7 li (runSt7 t 0) + segPot7 wr7 ri 0 +
        h16 q (runSt7 li (runSt7 t 0)) (runSt7 ri 0) :=
      decide_eq_true_eq.mp h
    rw [if_pos rfl]
    simp only [segPot7, runSt7, Nat.add_zero]
    omega
  | cons a us =>
    have h0 : (runSt7 (a :: us) 0 == (0 : Fin 7)) = false := by
      unfold runSt7
      generalize runSt7 us 0 = st
      match a, st with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩
      | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨0, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨5, _⟩
      | ⟨0, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨6, _⟩ => rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    rw [if_neg (List.cons_ne_nil a us)]
    omega

private theorem phi16_rule_wall (q q' : Mode18) (li ri lo ro : List (Fin 2))
    (hchk : checkInt16Rule true q q' li ri lo ro = true)
    (u : List (Fin 2)) :
    phi16 (q', lo, ro ++ u) + (if u = [] then 1 else 0) ≤
      phi16 (q, li, ri ++ u) := by
  unfold checkInt16Rule at hchk
  simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true] at hchk
  have h := hchk (stOf7 u) (mem_all7 _)
  unfold stOf7 at h
  unfold phi16
  simp only [segPot7_append, stOf7, runSt7_append]
  cases u with
  | nil =>
    have h' : segPot7 wl7 lo 0 + segPot7 wr7 ro 0 +
        h16 q' (runSt7 lo 0) (runSt7 ro 0) + 1 ≤
        segPot7 wl7 li 0 + segPot7 wr7 ri 0 +
        h16 q (runSt7 li 0) (runSt7 ri 0) :=
      decide_eq_true_eq.mp h
    rw [if_pos rfl]
    simp only [segPot7, runSt7, Nat.add_zero]
    omega
  | cons a us =>
    have h0 : (runSt7 (a :: us) 0 == (0 : Fin 7)) = false := by
      unfold runSt7
      generalize runSt7 us 0 = st
      match a, st with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩
      | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨0, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨5, _⟩
      | ⟨0, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨6, _⟩ => rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    rw [if_neg (List.cons_ne_nil a us)]
    omega

private theorem c16_B1 : checkInt16Rule false .B .C [0, 0] [] [0] [0] = true := by decide
private theorem c16_B2 : checkInt16Rule false .B .B [0, 1] [] [] [1, 0] = true := by decide
private theorem c16_B3 : checkInt16Rule false .B .C [1, 1] [] [] [0, 0] = true := by decide
private theorem c16_B4 : checkInt16Rule false .B .C [1, 0, 0] [] [1] [0, 0] = true := by decide
private theorem c16_B5 : checkInt16Rule false .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] = true := by decide
private theorem c16_B6 : checkInt16Rule false .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] = true := by decide
private theorem c16_C1 : checkInt16Rule false .C .B [] [0, 1] [0] [0] = true := by decide
private theorem c16_C2 : checkInt16Rule false .C .B [] [0, 0, 0] [0] [0, 1] = true := by decide
private theorem c16_C3 : checkInt16Rule false .C .C [] [0, 0, 1] [1, 1, 0] [] = true := by decide
private theorem c16_C4 : checkInt16Rule false .C .B [] [1, 0, 1] [1, 1, 0] [] = true := by decide
private theorem c16_C5 : checkInt16Rule false .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] = true := by decide
private theorem c16_C6 : checkInt16Rule false .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] = true := by decide
private theorem c16_H1 : checkInt16Rule true .B .C [0] [] [1] [] = true := by decide
private theorem c16_H3a : checkInt16Rule true .B .C [1] [0] [1] [] = true := by decide
private theorem c16_H3b : checkInt16Rule true .B .C [1] [1] [1] [] = true := by decide
private theorem c16_H2 : checkInt16Rule true .B .C [1, 0, 1] [] [1] [0, 0] = true := by decide

/-- `phi16` never increases on `INT16`, and strictly decreases when `r = []` OR when `stepINT16`
    touches the last bit of `r` (`stepINT16 (q, l, r_pre) = none` for `r = r_pre ++ [b]`). -/
theorem phi16_stepINT16_le {c c' : Cfg18} (h : stepINT16 c = some c') :
    phi16 c' ≤ phi16 c := by
  rcases c with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [0], r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_wall .B .C [0] [] [1] [] c16_H1 r; simp at this; omega
    | [1], 0 :: r' =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_wall .B .C [1] [0] [1] [] c16_H3a r'; simp at this; omega
    | [1], 1 :: r' =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_wall .B .C [1] [1] [1] [] c16_H3b r'; simp at this; omega
    | [1, 0, 1], r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_wall .B .C [1, 0, 1] [] [1] [0, 0] c16_H2 r; simp at this; omega
    | 0 :: 0 :: t, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [0, 0] [] [0] [0] c16_B1 t r; simp at this; omega
    | 0 :: 1 :: t, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .B [0, 1] [] [] [1, 0] c16_B2 t r; simp at this; omega
    | 1 :: 1 :: t, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [1, 1] [] [] [0, 0] c16_B3 t r; simp at this; omega
    | 1 :: 0 :: 0 :: t, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [1, 0, 0] [] [1] [0, 0] c16_B4 t r; simp at this; omega
    | 1 :: 0 :: 1 :: 0 :: t, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] c16_B5 t r; simp at this; omega
    | 1 :: 0 :: 1 :: 1 :: t, r =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] c16_B6 t r; simp at this; omega
    | [], _ | [1], [] | [1, 0], _ => simp [stepINT16] at h
  | C =>
    match r with
    | 0 :: 1 :: u =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .C .B [] [0, 1] [0] [0] c16_C1 l u; simp at this; omega
    | 0 :: 0 :: 0 :: u =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .C .B [] [0, 0, 0] [0] [0, 1] c16_C2 l u; simp at this; omega
    | 0 :: 0 :: 1 :: u =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .C .C [] [0, 0, 1] [1, 1, 0] [] c16_C3 l u; simp at this; omega
    | 1 :: 0 :: 1 :: u =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .C .B [] [1, 0, 1] [1, 1, 0] [] c16_C4 l u; simp at this; omega
    | 1 :: 0 :: 0 :: 0 :: u =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] c16_C5 l u; simp at this; omega
    | 1 :: 0 :: 0 :: 1 :: u =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] c16_C6 l u; simp at this; omega
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      simp [stepINT16] at h

theorem phi16_stepINT16_nil_lt {q : Mode18} {l : List (Fin 2)} {c' : Cfg18}
    (h : stepINT16 (q, l, []) = some c') :
    phi16 c' < phi16 (q, l, []) := by
  cases q with
  | B =>
    match l with
    | [0] =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_wall .B .C [0] [] [1] [] c16_H1 []; simp at this; omega
    | [1, 0, 1] =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_wall .B .C [1, 0, 1] [] [1] [0, 0] c16_H2 []; simp at this; omega
    | 0 :: 0 :: t =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [0, 0] [] [0] [0] c16_B1 t []; simp at this; omega
    | 0 :: 1 :: t =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .B [0, 1] [] [] [1, 0] c16_B2 t []; simp at this; omega
    | 1 :: 1 :: t =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [1, 1] [] [] [0, 0] c16_B3 t []; simp at this; omega
    | 1 :: 0 :: 0 :: t =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [1, 0, 0] [] [1] [0, 0] c16_B4 t []; simp at this; omega
    | 1 :: 0 :: 1 :: 0 :: t =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] c16_B5 t []; simp at this; omega
    | 1 :: 0 :: 1 :: 1 :: t =>
      simp only [stepINT16, Option.some.injEq] at h; subst h
      have := phi16_rule_int .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] c16_B6 t []; simp at this; omega
    | [] | [1] | [1, 0] => simp [stepINT16] at h
  | C => simp [stepINT16] at h

theorem phi16_stepINT16_boundary_lt {q : Mode18} {l r_pre : List (Fin 2)} {b : Fin 2} {c' : Cfg18}
    (hnone : stepINT16 (q, l, r_pre) = none)
    (hsome : stepINT16 (q, l, r_pre ++ [b]) = some c') :
    phi16 c' < phi16 (q, l, r_pre ++ [b]) := by
  have hb : b = 0 ∨ b = 1 := by
    match b with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  cases q with
  | B =>
    match l, r_pre with
    | [1], [] =>
      rcases hb with rfl | rfl
      · simp only [List.nil_append, stepINT16, Option.some.injEq] at hsome; subst hsome
        have := phi16_rule_wall .B .C [1] [0] [1] [] c16_H3a []; simp at this ⊢; omega
      · simp only [List.nil_append, stepINT16, Option.some.injEq] at hsome; subst hsome
        have := phi16_rule_wall .B .C [1] [1] [1] [] c16_H3b []; simp at this ⊢; omega
    | [], _ | [1, 0], _ => simp [stepINT16] at hsome
    | [0], _ | [1], 0 :: _ | [1], 1 :: _ | [1, 0, 1], _
    | 0 :: 0 :: _, _ | 0 :: 1 :: _, _ | 1 :: 1 :: _, _ | 1 :: 0 :: 0 :: _, _
    | 1 :: 0 :: 1 :: 0 :: _, _ | 1 :: 0 :: 1 :: 1 :: _, _ =>
      simp [stepINT16] at hnone
  | C =>
    match r_pre with
    | [] =>
      rcases hb with rfl | rfl <;> simp [stepINT16] at hsome
    | [0] =>
      rcases hb with rfl | rfl
      · simp [stepINT16] at hsome
      · simp only [List.cons_append, List.nil_append, stepINT16, Option.some.injEq] at hsome
        subst hsome
        have := phi16_rule_int .C .B [] [0, 1] [0] [0] c16_C1 l []; simp at this ⊢; omega
    | [1] =>
      rcases hb with rfl | rfl <;> simp [stepINT16] at hsome
    | [0, 0] =>
      rcases hb with rfl | rfl
      · simp only [List.cons_append, List.nil_append, stepINT16, Option.some.injEq] at hsome
        subst hsome
        have := phi16_rule_int .C .B [] [0, 0, 0] [0] [0, 1] c16_C2 l []; simp at this ⊢; omega
      · simp only [List.cons_append, List.nil_append, stepINT16, Option.some.injEq] at hsome
        subst hsome
        have := phi16_rule_int .C .C [] [0, 0, 1] [1, 1, 0] [] c16_C3 l []; simp at this ⊢; omega
    | [1, 0] =>
      rcases hb with rfl | rfl
      · simp [stepINT16] at hsome
      · simp only [List.cons_append, List.nil_append, stepINT16, Option.some.injEq] at hsome
        subst hsome
        have := phi16_rule_int .C .B [] [1, 0, 1] [1, 1, 0] [] c16_C4 l []; simp at this ⊢; omega
    | [1, 0, 0] =>
      rcases hb with rfl | rfl
      · simp only [List.cons_append, List.nil_append, stepINT16, Option.some.injEq] at hsome
        subst hsome
        have := phi16_rule_int .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] c16_C5 l []; simp at this ⊢; omega
      · simp only [List.cons_append, List.nil_append, stepINT16, Option.some.injEq] at hsome
        subst hsome
        have := phi16_rule_int .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] c16_C6 l []; simp at this ⊢; omega
    | 1 :: 1 :: _ =>
      simp only [List.cons_append, stepINT16] at hsome; cases hsome
    | 0 :: 1 :: _ | 0 :: 0 :: 0 :: _ | 0 :: 0 :: 1 :: _ | 1 :: 0 :: 1 :: _
    | 1 :: 0 :: 0 :: 0 :: _ | 1 :: 0 :: 0 :: 1 :: _ =>
      simp [stepINT16] at hnone

/-! ## 3. Constructive `Acc` & `TermINT16` Proof (Zero `Classical.em`) -/

def stepINT16Rel (c' c : Cfg18) : Prop := stepINT16 c = some c'

/-- **Full Constructive Accessibility of `INT16 := SRS18 \ {G1, G101}`:**
    Outer induction on `N = |l| + |r|`, middle induction on `p = phi16 (q, l, r)`,
    inner `Acc.rec` on `(q, l, r.dropLast)`. -/
theorem acc_stepINT16 : ∀ c : Cfg18, Acc stepINT16Rel c := by
  have hN : ∀ (N : ℕ) (c : Cfg18), c.2.1.length + c.2.2.length ≤ N → Acc stepINT16Rel c := by
    intro N
    induction N with
    | zero =>
      intro ⟨q, l, r⟩ hlen
      dsimp only at hlen
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl hr
      refine Acc.intro _ (fun c' hc' => ?_)
      cases q <;> simp [stepINT16Rel, stepINT16] at hc'
    | succ N ihN =>
      have hP : ∀ (p : ℕ) (c : Cfg18),
          c.2.1.length + c.2.2.length ≤ N + 1 → phi16 c ≤ p → Acc stepINT16Rel c := by
        intro p
        induction p with
        | zero =>
          intro ⟨q, l, r⟩ hlen hp
          dsimp only at hlen
          by_cases hne : r = []
          · subst hne
            refine Acc.intro _ (fun c' hc' => ?_)
            have hlt := phi16_stepINT16_nil_lt hc'
            omega
          · obtain ⟨r_pre, b, hr_eq⟩ : ∃ r_pre b, r = r_pre ++ [b] :=
              ⟨r.dropLast, r.getLast hne, (List.dropLast_append_getLast hne).symm⟩
            have hpre_len : (q, l, r_pre).2.1.length + (q, l, r_pre).2.2.length ≤ N := by
              have := congrArg List.length hr_eq
              simp [List.length_append] at this
              dsimp only
              omega
            have hpre_acc : Acc stepINT16Rel (q, l, r_pre) := ihN (q, l, r_pre) hpre_len
            rw [hr_eq] at hlen hp ⊢
            clear hne hr_eq hpre_len
            revert hp hlen
            generalize hc0 : (q, l, r_pre) = c0 at hpre_acc
            induction hpre_acc generalizing q l r_pre with
            | intro c0 _ ihPre =>
              subst hc0
              intro hp hlen
              refine Acc.intro _ (fun c' hc' => ?_)
              cases hstep_pre : stepINT16 (q, l, r_pre) with
              | none =>
                have hlt := phi16_stepINT16_boundary_lt hstep_pre hc'
                omega
              | some res =>
                rcases res with ⟨q', l', r_pre'⟩
                have happ := stepINT16_append_right hstep_pre [b]
                have heq : c' = (q', l', r_pre' ++ [b]) := by
                  rw [stepINT16Rel, happ, Option.some.injEq] at hc'
                  exact hc'.symm
                subst heq
                have hlen' : l'.length + (r_pre' ++ [b]).length ≤ N + 1 :=
                  le_trans (stepINT16_len_le hc') hlen
                have hp' : phi16 (q', l', r_pre' ++ [b]) ≤ 0 :=
                  le_trans (phi16_stepINT16_le hc') hp
                exact ihPre (q', l', r_pre') hstep_pre q' l' r_pre' rfl hp' hlen'
        | succ p ihP =>
          intro ⟨q, l, r⟩ hlen hp
          dsimp only at hlen
          by_cases hne : r = []
          · subst hne
            refine Acc.intro _ (fun c' hc' => ?_)
            have hlt := phi16_stepINT16_nil_lt hc'
            exact ihP c' (le_trans (stepINT16_len_le hc') hlen) (by omega)
          · obtain ⟨r_pre, b, hr_eq⟩ : ∃ r_pre b, r = r_pre ++ [b] :=
              ⟨r.dropLast, r.getLast hne, (List.dropLast_append_getLast hne).symm⟩
            have hpre_len : (q, l, r_pre).2.1.length + (q, l, r_pre).2.2.length ≤ N := by
              have := congrArg List.length hr_eq
              simp [List.length_append] at this
              dsimp only
              omega
            have hpre_acc : Acc stepINT16Rel (q, l, r_pre) := ihN (q, l, r_pre) hpre_len
            rw [hr_eq] at hlen hp ⊢
            clear hne hr_eq hpre_len
            revert hp hlen
            generalize hc0 : (q, l, r_pre) = c0 at hpre_acc
            induction hpre_acc generalizing q l r_pre with
            | intro c0 _ ihPre =>
              subst hc0
              intro hp hlen
              refine Acc.intro _ (fun c' hc' => ?_)
              cases hstep_pre : stepINT16 (q, l, r_pre) with
              | none =>
                have hlt := phi16_stepINT16_boundary_lt hstep_pre hc'
                exact ihP c' (le_trans (stepINT16_len_le hc') hlen) (by omega)
              | some res =>
                rcases res with ⟨q', l', r_pre'⟩
                have happ := stepINT16_append_right hstep_pre [b]
                have heq : c' = (q', l', r_pre' ++ [b]) := by
                  rw [stepINT16Rel, happ, Option.some.injEq] at hc'
                  exact hc'.symm
                subst heq
                have hlen' : l'.length + (r_pre' ++ [b]).length ≤ N + 1 :=
                  le_trans (stepINT16_len_le hc') hlen
                have hp' : phi16 (q', l', r_pre' ++ [b]) ≤ p + 1 :=
                  le_trans (phi16_stepINT16_le hc') hp
                exact ihPre (q', l', r_pre') hstep_pre q' l' r_pre' rfl hp' hlen'
      intro c hlen
      exact hP (phi16 c) c hlen (Nat.le_refl _)
  intro c
  exact hN (c.2.1.length + c.2.2.length) c (Nat.le_refl _)

/-- **Constructive Termination of `INT16 := SRS18 \ {G1, G101}`:**
    Every configuration `(q, l, r)` hits `stepINT16 = none` in finitely many steps! -/
theorem termINT16 : ∀ c : Cfg18, ∃ k : ℕ, (iterINT16 k c).isNone = true := by
  intro c
  have hacc := acc_stepINT16 c
  induction hacc with
  | intro x _ ih =>
    cases hs : stepINT16 x with
    | none => exact ⟨1, by simp [iterINT16, hs]⟩
    | some y =>
      obtain ⟨k, hk⟩ := ih y hs
      exact ⟨k + 1, by simp [iterINT16, hs, hk]⟩

end BusyBeaver.M_1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LDHHH
