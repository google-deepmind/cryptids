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
# Busy Beaver Machine `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS


/-! ### 1. Finite Enums, Structural Guard (`guardSpec`), and Pure Computable `stepStack` -/

/-- Four canonical macro-modes (`1..6`, eliminating TM states `B=1, C=2, E=4, F=5`). -/
inductive StackMode where
  | mA0
  | mDR
  | mA1
  | mA1z
  deriving DecidableEq, Repr

/-- Left half-tape word-run tokens (`Z = [0]`, `O = [1]`, `WL = [0, 0, 0, 1]`). -/
inductive TokL where
  | Z
  | O
  | WL
  deriving DecidableEq, Repr

/-- Right half-tape word-run tokens (`O = [1]`, `WR = [1, 0]`). -/
inductive TokR where
  | O
  | WR
  deriving DecidableEq, Repr

/-- Pure computable data-driven guard (`ndDfaStates = 0`, 1-state trivial `.rightSide` DFA).
    Note: strictly isolated from `stepStack` and `target_tm`. -/
def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := fun _ _ => true
  headOkR := fun m headR =>
    match m, headR with
    | .mA1z, [] => false
    | _, _ => true
  winOkL := fun f₁ f₂ _ =>
    f₁.1 != f₂.1 && !(f₁.1 == .Z && f₂.1 == .O && decide (2 ≤ f₁.2.1.val))
  winOkR := fun f₁ f₂ _ => f₁.1 != f₂.1
  tailOkL := fun f => f.1 != .Z
  tailOkR := fun f => f.1 != .WR
  dfa := .rightSide {
    topDown := true
    seed := fun _ _ _ => ⟨0, by decide⟩
    step := fun _ _ => ⟨0, by decide⟩
    acc := fun _ _ => true
  }

/-! #### Pure Symbolic Half-Tape Smart Constructors (Isolated from `guardSpec` and `target_tm`) -/

def pushOL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, L => (.O, k) :: L

def pushWL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.WL, d) :: rest => (.WL, d + k + 1) :: rest
  | k + 1, L => (.WL, k) :: L

def mergeZerosBeforeOL (tot ok : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  if 3 ≤ tot then
    let tail := match ok with | 0 => rest | ok' + 1 => (.O, ok') :: rest
    let body := pushWL 1 tail
    match tot - 3 with
    | 0 => body
    | r' + 1 => (.Z, r') :: body
  else
    match tot with
    | 0 => (.O, ok) :: rest
    | t' + 1 => (.Z, t') :: (.O, ok) :: rest

def pushZL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | c + 1, (.Z, z) :: rest =>
    match rest with
    | [] => []
    | (.O, ok) :: r2 => mergeZerosBeforeOL (c + z + 2) ok r2
    | (.WL, wk) :: r2 => (.Z, z + c + 1) :: (.WL, wk) :: r2
    | (.Z, z2) :: r2 => (.Z, z + c + 1) :: (.Z, z2) :: r2
  | c + 1, (.O, ok) :: rest => mergeZerosBeforeOL (c + 1) ok rest
  | c + 1, (.WL, wk) :: rest => (.Z, c) :: (.WL, wk) :: rest

def pushOR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, R => (.O, k) :: R

def pushWR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, [] =>
    match k with
    | 0 => [(.O, 0)]
    | k' + 1 => [(.WR, k'), (.O, 0)]
  | k + 1, (.WR, d) :: rest => (.WR, d + k + 1) :: rest
  | k + 1, (.O, d) :: rest => (.WR, k) :: (.O, d) :: rest

/-- Pops one symbol from `L` (`false` = `0`, `true` = `1`). -/
def popL1 : List (TokL × ℕ) → Bool × List (TokL × ℕ)
  | [] => (false, [])
  | (.Z, 0) :: rest => (false, rest)
  | (.Z, d + 1) :: rest => (false, (.Z, d) :: rest)
  | (.O, 0) :: rest => (true, rest)
  | (.O, d + 1) :: rest => (true, (.O, d) :: rest)
  | (.WL, 0) :: rest => (false, pushZL 2 (pushOL 1 rest))
  | (.WL, d + 1) :: rest => (false, pushZL 2 (pushOL 1 ((.WL, d) :: rest)))

/-- Output left stack `0 :: 1^(4k+5) :: 0^(4k+3) :: 1` of the exponential `WR`-pop rule. -/
def loutExp : ℕ → List (TokL × ℕ)
  | 0 => [(.Z, 0), (.O, 4), (.WL, 0)]
  | m + 1 => [(.Z, 0), (.O, 4 * m + 8), (.Z, 4 * m + 3), (.WL, 0)]

/-- Sweeps the entire leading `(.O, d)` (`d ≥ 1`) block of `L` in `A1`/`A1z`. -/
def sweepA1OInto (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (z : Bool) :
    GuardedStackState StackMode TokL TokR :=
  match L with
  | (.O, d + 1) :: rest =>
    let cnt := d + 2
    let pairs := cnt / 2
    let R' := if z then pushWR pairs R else pushWR (pairs - 1) (pushOR 1 R)
    if cnt % 2 = 0 then ⟨.mA1z, rest, R'⟩ else ⟨.mA1z, (.O, 0) :: rest, R'⟩
  | _ =>
    if z then
      match R with
      | [] => ⟨.mA1, L, []⟩
      | _ => ⟨.mA1z, L, R⟩
    else ⟨.mA1, L, R⟩

/-- Macro continuation from `A0(L, R)`. -/
def finishA0Step (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match R with
  | [] => ⟨.mDR, pushOL 1 L, [(.O, 0)]⟩
  | (.O, d) :: rest => ⟨.mA0, pushOL (d + 1) L, rest⟩
  | (.WR, 0) :: rest => ⟨.mDR, pushOL 2 L, pushOR 1 rest⟩
  | (.WR, 1) :: rest => ⟨.mDR, pushOL 2 L, pushOR 1 ((.WR, 0) :: rest)⟩
  | (.WR, d + 2) :: rest => ⟨.mA1, pushOL 1 L, pushOR 3 ((.WR, d) :: rest)⟩

/-- Macro turnaround from `D0(L, R)`; returns `none` exclusively at `L = (.O, 0) :: rest` (`F0` halt). -/
def finishD0Step (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mA0, [(.O, 2)], R⟩
  | (.O, 0) :: _ => none
  | (.O, d + 1) :: rest => some ⟨.mA0, (.O, d + 1) :: rest, R⟩
  | (.Z, 0) :: rest =>
    match rest with
    | [] => some ⟨.mA0, [(.O, 2)], R⟩
    | (.O, ok) :: r2 => some ⟨.mDR, pushZL 2 ((.O, ok) :: r2), R⟩
    | _ =>
      let L2 := (popL1 rest).2
      let L3 := (popL1 L2).2
      some (finishA0Step (pushOL 3 L3) R)
  | (.Z, 1) :: rest =>
    match rest with
    | [] => some ⟨.mA0, [(.O, 2)], R⟩
    | (.O, ok) :: r2 =>
      let L3 := match ok with | 0 => r2 | ok' + 1 => (.O, ok') :: r2
      some (sweepA1OInto L3 (pushOR 3 R) false)
    | _ =>
      let L3 := (popL1 rest).2
      some (finishA0Step (pushOL 3 L3) R)
  | (.Z, 2) :: rest => some (finishA0Step (pushOL 3 rest) R)
  | (.Z, d + 3) :: rest => some (finishA0Step (pushOL 3 ((.Z, d) :: rest)) R)
  | (.WL, 0) :: rest => some (finishA0Step (pushOL 4 rest) R)
  | (.WL, d + 1) :: rest => some (finishA0Step (pushOL 4 ((.WL, d) :: rest)) R)

/-- Pure computable one-sided word-stack macro-step function (`stepStack`).
    Returns `none` iff the machine halts at `F0` within `≤ 5` raw steps.
    Strictly isolated from `guardSpec` and `target_tm`. -/
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mA0 => some (finishA0Step s.L s.R)
  | .mDR =>
    match s.R with
    | [] => finishD0Step s.L []
    | (.O, d) :: rest => some ⟨.mDR, pushZL (d + 1) s.L, rest⟩
    | (.WR, 0) :: rest => finishD0Step (pushZL 1 s.L) rest
    | (.WR, 1) :: rest => finishD0Step (pushZL 1 s.L) ((.WR, 0) :: rest)
    | (.WR, d + 2) :: rest =>
      let tailR := (.WR, d + 1) :: rest
      let (b2, L2) := popL1 s.L
      if !b2 then
        let (b3, L3) := popL1 L2
        let R3 := pushOR 3 tailR
        if b3 then
          match s.L with
          | (.Z, 0) :: _ => some (sweepA1OInto L3 R3 false)
          | _ => some ⟨.mA1, L3, R3⟩
        else
          let Rtail := match d with | 0 => rest | d' + 1 => (.WR, d') :: rest
          some ⟨.mA1, pushOL 4 L3, pushOR 3 Rtail⟩
      else
        match d with
        | 0 => some ⟨.mDR, pushOL 5 s.L, pushOR 1 rest⟩
        | 1 => some ⟨.mA1, pushOL 4 s.L, pushOR 3 rest⟩
        | d' + 2 => some ⟨.mA1, pushOL 4 s.L, pushOR 3 ((.WR, d') :: rest)⟩
  | .mA1 =>
    match s.L with
    | (.O, d + 1) :: rest => some (sweepA1OInto ((.O, d + 1) :: rest) s.R false)
    | (.WL, d) :: rest =>
      match s.R with
      | [] => some ⟨.mA1z, rest, [(.O, 4 * d + 3)]⟩
      | _ =>
        let R1 := pushOR 1 s.R
        let tail := match d with | 0 => rest | d' + 1 => (.WL, d') :: rest
        some ⟨.mDR, pushOL 3 tail, pushOR 1 R1⟩
    | _ =>
      let (b1, L1) := popL1 s.L
      let R1 := pushOR 1 s.R
      if !b1 then
        let (b2, L2) := popL1 L1
        if !b2 then
          let (b3, L3) := popL1 L2
          let R3 := pushWR 1 R1
          if b3 then some (sweepA1OInto L3 R3 false)
          else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
        else
          finishD0Step (pushOL 1 L2) R1
      else
        let (b2, L2) := popL1 L1
        if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
        else some ⟨.mA1z, L2, R1⟩
  | .mA1z =>
    match s.L, s.R with
    | [], (.WR, d) :: rest =>
      if d % 2 = 1 then
        some ⟨.mDR, loutExp ((d - 1) / 2), rest⟩
      else
        let R1 := pushWR 1 ((.WR, d) :: rest)
        some ⟨.mDR, [(.O, 1)], pushOR 1 R1⟩
    | (.WL, d) :: rest, _ => some ⟨.mA1z, rest, pushOR (4 * (d + 1)) s.R⟩
    | (.O, d + 1) :: rest, _ => some (sweepA1OInto ((.O, d + 1) :: rest) s.R true)
    | _, _ =>
      let (b1, L1) := popL1 s.L
      let R1 := pushWR 1 s.R
      if !b1 then
        let (b2, L2) := popL1 L1
        if !b2 then
          let (b3, L3) := popL1 L2
          let R3 := pushWR 1 R1
          if b3 then some (sweepA1OInto L3 R3 false)
          else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
        else
          finishD0Step (pushOL 1 L2) R1
      else
        let (b2, L2) := popL1 L1
        if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
        else some ⟨.mA1z, L2, R1⟩

/-! ### 2. Stack Specs, Mode Views, Decoding, and Membership Predicate -/

def specL : GuardedStackSpec (Fin 2) TokL where
  word := fun
    | .Z => [0]
    | .O => [1]
    | .WL => [0, 0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word := fun
    | .O => [1]
    | .WR => [1, 0]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mA0 => true
  | .mDR => true
  | .mA1 => false
  | .mA1z => false

def modePfxL : StackMode → List (Fin 2)
  | .mA0 => []
  | .mDR => []
  | .mA1 => [1]
  | .mA1z => [1]

def modePfxR : StackMode → List (Fin 2)
  | .mA0 => [0]
  | .mDR => []
  | .mA1 => []
  | .mA1z => [0]

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let lbL := encGuardedHalf specL s.L
  let lbR := encGuardedHalf specR s.R
  match s.mode with
  | .mA0 => ⟨some 0, ⟨0, lbL, lbR⟩⟩
  | .mDR => lbL {{3}}> lbR
  | .mA1 => ⟨some 0, ⟨1, lbL, lbR⟩⟩
  | .mA1z => ⟨some 0, ⟨1, lbL, (0 : Fin 2) >> lbR⟩⟩

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

/-! ### 3. Structural Word-Stack Properties (Valid Frames, Injectivity, Nowhere-Density, Coalescing) -/

private def validL (L : List (TokL × ℕ)) : Prop :=
  checkWordStackWindows guardSpec.winOkL L = true ∧
  checkWordStackTail guardSpec.tailOkL L = true

private def validR (R : List (TokR × ℕ)) : Prop :=
  checkWordStackWindows guardSpec.winOkR R = true ∧
  checkWordStackTail guardSpec.tailOkR R = true

private theorem evalOneSidedValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      (s.mode = .mA1z → s.R ≠ []) ∧ validL s.L ∧ validR s.R := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  have hdfa : evalOneSidedDfa
      { topDown := true
        seed := fun _ _ _ => (⟨0, by decide⟩ : Fin 1)
        step := fun _ _ => (⟨0, by decide⟩ : Fin 1)
        acc := fun _ _ => true } s.mode s.R s.L = true := rfl
  simp only [guardSpec, validL, validR, hdfa, true_and, and_true]
  constructor
  · rintro ⟨hR, hwinL, hwinR, htailL, htailR⟩
    refine ⟨?_, ⟨hwinL, htailL⟩, ⟨hwinR, htailR⟩⟩
    intro hm hnil
    rw [hm, hnil] at hR
    cases hR
  · rintro ⟨hhead, ⟨hwinL, htailL⟩, ⟨hwinR, htailR⟩⟩
    refine ⟨?_, hwinL, hwinR, htailL, htailR⟩
    cases hm : s.mode <;> cases hRs : s.R <;> simp_all

private theorem tagWordStackCount_ge2_iff (d : ℕ) :
    2 ≤ (tagWordStackCount d).1.val ↔ 2 ≤ d := by
  simp only [tagWordStackCount]
  exact Nat.le_min.trans ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩

private theorem validL_cons_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest)) :
    t₁ ≠ t₂ ∧ ¬ (t₁ = .Z ∧ t₂ = .O ∧ 2 ≤ d₁) ∧ validL ((t₂, d₂) :: rest) := by
  rcases h with ⟨hw, ht⟩
  have htail : checkWordStackTail guardSpec.tailOkL ((t₂, d₂) :: rest) = true := ht
  have hwrest : checkWordStackWindows guardSpec.winOkL ((t₂, d₂) :: rest) = true :=
    OneSidedWordStack.checkWordStackWindows_tail _ hw
  have hloc : guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
      (match rest with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
    cases rest with
    | nil => exact hw
    | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hw).1
  simp only [guardSpec, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
    Bool.and_eq_false_iff, beq_iff_eq, decide_eq_true_eq] at hloc
  refine ⟨hloc.1, ?_, hwrest, htail⟩
  rintro ⟨rfl, rfl, hd⟩
  have htag : 2 ≤ (tagWordStackCount d₁).1.val := (tagWordStackCount_ge2_iff d₁).mpr hd
  simp [htag] at hloc

private theorem validL_mk_cons {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (hne : t₁ ≠ t₂) (hno : ¬ (t₁ = .Z ∧ t₂ = .O ∧ 2 ≤ d₁))
    (h : validL ((t₂, d₂) :: rest)) :
    validL ((t₁, d₁) :: (t₂, d₂) :: rest) := by
  have hloc : ∀ opt, guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt = true := by
    intro opt
    dsimp only [guardSpec]
    have hb1 : (t₁ != t₂) = true := bne_iff_ne.mpr hne
    have hb2 : (t₁ == .Z && t₂ == .O && decide (2 ≤ (tagWordStackCount d₁).1.val)) = false := by
      cases t₁ <;> cases t₂ <;> simp
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun hc => hno ⟨rfl, rfl, (tagWordStackCount_ge2_iff d₁).mp (by omega)⟩)
    simp [hb1, hb2]
  rcases h with ⟨hw, ht⟩
  refine ⟨?_, ht⟩
  cases rest with
  | nil => exact hloc none
  | cons f r =>
    simp only [checkWordStackWindows, hloc _, hw, Bool.and_self]

private theorem validR_cons_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest)) :
    t₁ ≠ t₂ ∧ validR ((t₂, d₂) :: rest) := by
  rcases h with ⟨hw, ht⟩
  have hwrest := OneSidedWordStack.checkWordStackWindows_tail _ hw
  have hloc : (t₁ != t₂) = true := by
    cases rest with
    | nil => exact hw
    | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hw).1
  exact ⟨bne_iff_ne.mp hloc, hwrest, ht⟩

private theorem validR_mk_cons {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (hne : t₁ ≠ t₂) (h : validR ((t₂, d₂) :: rest)) :
    validR ((t₁, d₁) :: (t₂, d₂) :: rest) := by
  rcases h with ⟨hw, ht⟩
  refine ⟨?_, ht⟩
  cases rest with
  | nil => exact bne_iff_ne.mpr hne
  | cons f r =>
    dsimp only [checkWordStackWindows]
    rw [show guardSpec.winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (f.1, tagWordStackCount f.2)) = true from bne_iff_ne.mpr hne, hw]
    rfl

private theorem validL_singleton_ne_Z {t : TokL} {d : ℕ} (h : validL [(t, d)]) : t ≠ .Z := by
  rcases h with ⟨_, ht⟩
  exact bne_iff_ne.mp ht

private theorem validR_singleton_eq_O {t : TokR} {d : ℕ} (h : validR [(t, d)]) : t = .O := by
  rcases h with ⟨_, ht⟩
  cases t
  · rfl
  · simp [checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at ht

private theorem list_pow_zero {α : Type*} (w : List α) : (w ^ (0 : ℕ)) = [] := rfl
private theorem list_pow_succ {α : Type*} (w : List α) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl
private theorem list_pow_add {α : Type*} (w : List α) : ∀ m n : ℕ, w ^ (m + n) = w ^ m ++ w ^ n
  | 0, _ => by simp [list_pow_zero]
  | m + 1, n => by
    rw [Nat.succ_add, list_pow_succ, list_pow_succ, List.append_assoc, list_pow_add w m n]
private theorem list_pow_one {α : Type*} (w : List α) : w ^ (1 : ℕ) = w := by simp [list_pow_succ, list_pow_zero]
private theorem list_pow_succ' {α : Type*} (w : List α) (n : ℕ) : w ^ (n + 1) = w ^ n ++ w := by
  have := list_pow_add w n 1
  rwa [list_pow_one] at this
private theorem list_pow_length {α : Type*} (w : List α) : ∀ n : ℕ, (w ^ n).length = n * w.length
  | 0 => by simp [list_pow_zero]
  | n + 1 => by
    rw [list_pow_succ, List.length_append, list_pow_length w n, Nat.succ_mul, Nat.add_comm]

private theorem lbAppend_append (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    (xs ++ ys) +> lb = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (ListBlank.cons b) ih

private theorem lbPre_zeros_default : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> default = default
  | 0 => rfl
  | n + 1 => by
    change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> default) = default
    rw [lbPre_zeros_default n]; exact ListBlank.cons_zero_default

/-! #### Preservation of `validL` / `validR` and `encGuardedHalf` Equivalence for Push/Pop Helpers -/

private theorem pushOL_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (pushOL k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validL_mk_cons (by decide) (fun ⟨h, _⟩ => by cases h) h
      · cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons f2 r2 =>
          rcases validL_cons_head h with ⟨hne, _, htail⟩
          exact validL_mk_cons hne (fun ⟨h, _⟩ => by cases h) htail
      · exact validL_mk_cons (by decide) (fun ⟨h, _⟩ => by cases h) h

private theorem pushWL_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (pushWL k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validL_mk_cons (by decide) (fun ⟨h, _⟩ => by cases h) h
      · exact validL_mk_cons (by decide) (fun ⟨h, _⟩ => by cases h) h
      · cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons f2 r2 =>
          rcases validL_cons_head h with ⟨hne, _, htail⟩
          exact validL_mk_cons hne (fun ⟨h, _⟩ => by cases h) htail

private theorem mergeZerosBeforeOL_valid (tot ok : ℕ) {rest : List (TokL × ℕ)}
    (h : validL ((.O, ok) :: rest)) :
    validL (mergeZerosBeforeOL tot ok rest) := by
  unfold mergeZerosBeforeOL
  split_ifs with h3
  · have haux : ∀ body : List (TokL × ℕ), validL body →
        (∃ wk r', body = (.WL, wk) :: r') →
        validL (match tot - 3 with | 0 => body | r' + 1 => (.Z, r') :: body) := by
      intro body hb hhd
      cases tot - 3 with
      | zero => exact hb
      | succ r' =>
        rcases hhd with ⟨wk, r'', rfl⟩
        exact validL_mk_cons (by decide) ((fun ⟨_, hc, _⟩ => by cases hc)) hb
    apply haux
    · apply pushWL_valid 1
      cases ok with
      | zero =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact (validL_cons_head h).2.2
      | succ ok' =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact validL_mk_cons (validL_cons_head h).1 ((fun ⟨hc, _⟩ => by cases hc)) (validL_cons_head h).2.2
    · cases ok with
      | zero =>
        cases rest with
        | nil => exact ⟨0, [], rfl⟩
        | cons f r => rcases f with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩
      | succ ok' => exact ⟨0, _, rfl⟩
  · cases tot with
    | zero => exact h
    | succ t' =>
      exact validL_mk_cons (by decide) (fun ⟨_, _, hd⟩ => by omega) h

private theorem pushZL_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (pushZL k L) := by
  cases k with
  | zero => exact h
  | succ c =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases rest with
        | nil => exact absurd rfl (validL_singleton_ne_Z h)
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          rcases validL_cons_head h with ⟨hne, _, htail⟩
          cases t2
          · exact absurd rfl hne
          · exact mergeZerosBeforeOL_valid (c + d + 2) d2 htail
          · exact validL_mk_cons (by decide) (fun ⟨_, h, _⟩ => by cases h) htail
      · exact mergeZerosBeforeOL_valid (c + 1) d h
      · exact validL_mk_cons (by decide) (fun ⟨_, h, _⟩ => by cases h) h

private theorem pushOR_valid (k : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushOR k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons f2 r2 => exact validR_mk_cons (validR_cons_head h).1 (validR_cons_head h).2
      · exact validR_mk_cons (by decide) h

private theorem pushWR_valid (k : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushWR k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil =>
      cases k' with
      | zero => exact ⟨rfl, rfl⟩
      | succ k'' => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validR_mk_cons (by decide) h
      · cases rest with
        | nil => exact absurd (validR_singleton_eq_O h) ((fun h => by cases h))
        | cons f2 r2 =>
          change validR ((TokR.WR, d + k' + 1) :: f2 :: r2)
          exact validR_mk_cons (validR_cons_head h).1 (validR_cons_head h).2

private theorem pushWR_ne_nil {k : ℕ} (hk : 1 ≤ k) (R : List (TokR × ℕ)) :
    pushWR k R ≠ [] := by
  cases k with
  | zero => omega
  | succ k' => cases R with
    | nil => cases k' <;> simp [pushWR]
    | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushWR]

private theorem pushOR_ne_nil {k : ℕ} (hk : 1 ≤ k) (R : List (TokR × ℕ)) :
    pushOR k R ≠ [] := by
  cases k with
  | zero => omega
  | succ k' => cases R with
    | nil => simp [pushOR]
    | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushOR]

private theorem popL1_valid {L : List (TokL × ℕ)} (h : validL L) : validL (popL1 L).2 := by
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      cases d with
      | zero =>
        cases rest with
        | nil => exact absurd rfl (validL_singleton_ne_Z h)
        | cons _ _ => exact (validL_cons_head h).2.2
      | succ d' =>
        cases rest with
        | nil => exact absurd rfl (validL_singleton_ne_Z h)
        | cons f2 r2 =>
          rcases validL_cons_head h with ⟨hne, hno, ht⟩
          exact validL_mk_cons hne (fun ⟨h1, h2, hd⟩ => hno ⟨h1, h2, by omega⟩) ht
    | O =>
      cases d with
      | zero =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact (validL_cons_head h).2.2
      | succ d' =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons f2 r2 =>
          exact validL_mk_cons (validL_cons_head h).1 (fun ⟨h, _⟩ => by cases h) (validL_cons_head h).2.2
    | WL =>
      cases d with
      | zero =>
        have ht : validL rest := by
          cases rest with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => exact (validL_cons_head h).2.2
        exact pushZL_valid 2 (pushOL_valid 1 ht)
      | succ d' =>
        have ht : validL ((.WL, d') :: rest) := by
          cases rest with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => exact validL_mk_cons (validL_cons_head h).1 (fun ⟨h, _⟩ => by cases h) (validL_cons_head h).2.2
        exact pushZL_valid 2 (pushOL_valid 1 ht)

private theorem encL_nil : encGuardedHalf specL [] = default := rfl
private theorem encL_cons (t : TokL) (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((t, d) :: L) = (specL.word t ^ (d + 1)) +> encGuardedHalf specL L := by
  simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul]
private theorem encR_nil : encGuardedHalf specR [] = default := rfl
private theorem encR_cons (t : TokR) (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((t, d) :: R) = (specR.word t ^ (d + 1)) +> encGuardedHalf specR R := by
  simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.one_mul]

private theorem encL_pushOL (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushOL k L) = (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [pushOL]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushOL]; rw [encL_cons]; rfl
      · dsimp only [pushOL]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)
      · dsimp only [pushOL]; rw [encL_cons]; rfl

private theorem encL_pushWL (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushWL k L) = (([0, 0, 0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [pushWL]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWL]; rw [encL_cons]; rfl
      · dsimp only [pushWL]; rw [encL_cons]; rfl
      · dsimp only [pushWL]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0, 0, 0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)

private theorem encL_mergeZerosBeforeOL (tot ok : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (mergeZerosBeforeOL tot ok rest) =
      (([0] : List (Fin 2)) ^ tot) +> encGuardedHalf specL ((.O, ok) :: rest) := by
  unfold mergeZerosBeforeOL
  split_ifs with h3
  · have hsplit : tot = (tot - 3) + 3 := by omega
    have h03 : (([0] : List (Fin 2)) ^ 3) = [0, 0, 0] := rfl
    have hstep : ∀ body : List (TokL × ℕ),
        encGuardedHalf specL (match tot - 3 with | 0 => body | r' + 1 => (.Z, r') :: body) =
          (([0] : List (Fin 2)) ^ (tot - 3)) +> encGuardedHalf specL body := by
      intro body
      cases tot - 3 with
      | zero => rfl
      | succ r' => rw [encL_cons]; rfl
    rw [hstep, encL_pushWL, list_pow_one]
    nth_rw 2 [hsplit]; rw [list_pow_add, h03, lbAppend_append]
    cases ok with
    | zero => rw [encL_cons]; rfl
    | succ ok' => rw [encL_cons, encL_cons]; rfl
  · cases tot with
    | zero => rfl
    | succ t' => rw [encL_cons]; rfl

private theorem encL_pushZL (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushZL k L) = (([0] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ c =>
    cases L with
    | nil => exact (lbPre_zeros_default (c + 1)).symm
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases rest with
        | nil =>
          dsimp only [pushZL]; rw [encL_cons, encL_nil]; dsimp only [specL]
          rw [lbPre_zeros_default, lbPre_zeros_default]
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2
          · dsimp only [pushZL]
            rw [encL_cons]; nth_rw 2 [encL_cons]; dsimp only [specL]
            rw [← lbAppend_append, ← list_pow_add]
            congr 1; exact congrArg (([0] : List (Fin 2)) ^ ·) (by omega)
          · dsimp only [pushZL]
            rw [encL_mergeZerosBeforeOL]
            nth_rw 2 [encL_cons]; dsimp only [specL]
            rw [← lbAppend_append, ← list_pow_add]
            congr 1; exact congrArg (([0] : List (Fin 2)) ^ ·) (by omega)
          · dsimp only [pushZL]
            rw [encL_cons]; nth_rw 2 [encL_cons]; dsimp only [specL]
            rw [← lbAppend_append, ← list_pow_add]
            congr 1; exact congrArg (([0] : List (Fin 2)) ^ ·) (by omega)
      · exact encL_mergeZerosBeforeOL (c + 1) d rest
      · dsimp only [pushZL]; rw [encL_cons]; rfl

private theorem encR_pushOR (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushOR k R) = (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => dsimp only [pushOR]; rw [encR_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushOR]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)
      · dsimp only [pushOR]; rw [encR_cons]; rfl

private theorem encR_pushWR (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushWR k R) = (([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil =>
      cases k' with
      | zero =>
        dsimp only [pushWR]; rw [encR_cons, encR_nil]
        change (1 : Fin 2) >> default = (1 : Fin 2) >> ((0 : Fin 2) >> default)
        rw [ListBlank.cons_zero_default]
      | succ k'' =>
        dsimp only [pushWR]; rw [encR_cons, encR_cons, encR_nil]
        change (([1, 0] : List (Fin 2)) ^ (k'' + 1)) +> ((1 : Fin 2) >> default) =
          (([1, 0] : List (Fin 2)) ^ (k'' + 2)) +> default
        rw [list_pow_succ' ([1, 0] : List (Fin 2)) (k'' + 1), lbAppend_append]
        exact congrArg (fun x => (([1, 0] : List (Fin 2)) ^ (k'' + 1)) +> x)
          (by change (1 : Fin 2) >> default = (1 : Fin 2) >> ((0 : Fin 2) >> default)
              rw [ListBlank.cons_zero_default])
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWR]; rw [encR_cons]; rfl
      · dsimp only [pushWR]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1, 0] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)

private theorem encL_popL1 (L : List (TokL × ℕ)) :
    encGuardedHalf specL L =
      (if (popL1 L).1 then (1 : Fin 2) else 0) >> encGuardedHalf specL (popL1 L).2 := by
  cases L with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t <;> cases d
    · rw [encL_cons]; rfl
    · rw [encL_cons, popL1]; dsimp; rw [encL_cons]; rfl
    · rw [encL_cons]; rfl
    · rw [encL_cons, popL1]; dsimp; rw [encL_cons]; rfl
    · simp only [popL1, Bool.false_eq_true, ↓reduceIte, encL_pushZL, encL_pushOL, encL_cons]; rfl
    · simp only [popL1, Bool.false_eq_true, ↓reduceIte, encL_pushZL, encL_pushOL, encL_cons]; rfl

private theorem loutExp_valid (k : ℕ) : validL (loutExp k) := by
  cases k with
  | zero => exact ⟨rfl, rfl⟩
  | succ m =>
    refine validL_mk_cons (by decide) (fun ⟨_, _, hd⟩ => by omega) ?_
    refine validL_mk_cons (by decide) (fun ⟨h, _⟩ => by cases h) ?_
    exact validL_mk_cons (by decide) (fun ⟨_, h, _⟩ => by cases h) ⟨rfl, rfl⟩

private theorem encL_loutExp (k : ℕ) :
    encGuardedHalf specL (loutExp k) =
      (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * k + 5)) +>
        ((([0] : List (Fin 2)) ^ (4 * k + 3)) +> ((1 : Fin 2) >> default))) := by
  cases k with
  | zero => simp only [loutExp, encL_cons, encL_nil, specL]; rfl
  | succ m =>
    dsimp only [loutExp]
    rw [encL_cons, encL_cons, encL_cons, encL_cons, encL_nil]
    dsimp only [specL]
    rw [show 4 * (m + 1) + 5 = 4 * m + 8 + 1 by omega]
    rw [show ([0] : List (Fin 2)) ^ (4 * (m + 1) + 3) =
        (([0] : List (Fin 2)) ^ (4 * m + 4)) ++ [0, 0, 0] from by
      rw [show 4 * (m + 1) + 3 = (4 * m + 4) + 3 by omega, list_pow_add]; rfl]
    rw [lbAppend_append]; rfl

/-! #### One-Sided Topological Nowhere-Density (`NoFactor [0, 0, 1]` on `encGuardedHalf specR`) -/

private theorem lb_nth_cons_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private theorem lb_nth_cons_succ (a : Fin 2) (t : ListBlank (Fin 2)) (i : ℕ) :
    (a >> t).nth (i + 1) = t.nth i := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem lb_nth_default : ∀ i : ℕ, (default : ListBlank (Fin 2)).nth i = 0
  | 0 => by rw [ListBlank.nth_zero]; exact ListBlank.head_mk []
  | i + 1 => by
    rw [ListBlank.nth_succ]
    have ht : (default : ListBlank (Fin 2)).tail = default := ListBlank.tail_mk []
    rw [ht]; exact lb_nth_default i

private theorem encR_nth0_ne_nil {R : List (TokR × ℕ)} (h : R ≠ []) :
    (encGuardedHalf specR R).nth 0 = 1 := by
  cases R with
  | nil => exact absurd rfl h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t <;> (rw [encR_cons]; exact lb_nth_cons_zero 1 _)

private theorem encR_no_001 : ∀ (R : List (TokR × ℕ)) (i : ℕ),
    ¬ ((encGuardedHalf specR R).nth i = 0 ∧
       (encGuardedHalf specR R).nth (i + 1) = 0 ∧
       (encGuardedHalf specR R).nth (i + 2) = 1)
  | [], i, ⟨_, _, h2⟩ => by
    simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, ListBlank.append_nil, lb_nth_default] at h2
    exact absurd h2 (by decide)
  | (.O, 0) :: rest, 0, ⟨h0, _, _⟩ => by
    have : (encGuardedHalf specR ((.O, 0) :: rest)).nth 0 = 1 := lb_nth_cons_zero 1 _
    rw [this] at h0; exact absurd h0 (by decide)
  | (.O, 0) :: rest, i + 1, ⟨h0, h1, h2⟩ => by
    change ((1 : Fin 2) >> encGuardedHalf specR rest).nth (i + 1) = 0 at h0
    change ((1 : Fin 2) >> encGuardedHalf specR rest).nth (i + 2) = 0 at h1
    change ((1 : Fin 2) >> encGuardedHalf specR rest).nth (i + 3) = 1 at h2
    rw [lb_nth_cons_succ] at h0 h1 h2
    exact encR_no_001 rest i ⟨h0, h1, h2⟩
  | (.O, d + 1) :: rest, 0, ⟨h0, _, _⟩ => by
    have : (encGuardedHalf specR ((.O, d + 1) :: rest)).nth 0 = 1 := lb_nth_cons_zero 1 _
    rw [this] at h0; exact absurd h0 (by decide)
  | (.O, d + 1) :: rest, i + 1, ⟨h0, h1, h2⟩ => by
    change ((1 : Fin 2) >> encGuardedHalf specR ((.O, d) :: rest)).nth (i + 1) = 0 at h0
    change ((1 : Fin 2) >> encGuardedHalf specR ((.O, d) :: rest)).nth (i + 2) = 0 at h1
    change ((1 : Fin 2) >> encGuardedHalf specR ((.O, d) :: rest)).nth (i + 3) = 1 at h2
    rw [lb_nth_cons_succ] at h0 h1 h2
    exact encR_no_001 ((.O, d) :: rest) i ⟨h0, h1, h2⟩
  | (.WR, d) :: rest, 0, ⟨h0, _, _⟩ => by
    have : (encGuardedHalf specR ((.WR, d) :: rest)).nth 0 = 1 := lb_nth_cons_zero 1 _
    rw [this] at h0; exact absurd h0 (by decide)
  | (.WR, 0) :: rest, 1, ⟨_, h1, h2⟩ => by
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)).nth 2 = 0 at h1
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)).nth 3 = 1 at h2
    rw [lb_nth_cons_succ, lb_nth_cons_succ] at h1 h2
    cases rest with
    | nil =>
      rw [encGuardedHalf_nil, specR, ListBlank.append_nil, lb_nth_default] at h2
      exact absurd h2 (by decide)
    | cons _ _ =>
      rw [encR_nth0_ne_nil (List.cons_ne_nil _ _)] at h1; exact absurd h1 (by decide)
  | (.WR, 0) :: rest, i + 2, ⟨h0, h1, h2⟩ => by
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)).nth (i + 2) = 0 at h0
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)).nth (i + 3) = 0 at h1
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)).nth (i + 4) = 1 at h2
    rw [lb_nth_cons_succ, lb_nth_cons_succ] at h0 h1 h2
    exact encR_no_001 rest i ⟨h0, h1, h2⟩
  | (.WR, d + 1) :: rest, 1, ⟨_, h1, _⟩ => by
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))).nth 2 = 0 at h1
    rw [lb_nth_cons_succ, lb_nth_cons_succ, encR_nth0_ne_nil (List.cons_ne_nil _ _)] at h1
    exact absurd h1 (by decide)
  | (.WR, d + 1) :: rest, i + 2, ⟨h0, h1, h2⟩ => by
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))).nth (i + 2) = 0 at h0
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))).nth (i + 3) = 0 at h1
    change ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))).nth (i + 4) = 1 at h2
    rw [lb_nth_cons_succ, lb_nth_cons_succ] at h0 h1 h2
    exact encR_no_001 ((.WR, d) :: rest) i ⟨h0, h1, h2⟩

private theorem nowhere_dense_R :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specR s.R) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  exact encR_no_001 s.R pos
    ⟨hmatch 0 (by decide), hmatch 1 (by decide), hmatch 2 (by decide)⟩

/-! #### Global `encL` / `encR` & `evalStackCfg` Injectivity -/

private def flatL : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest => ((specL.word t) ^ (d + 1)) ++ flatL rest

private def flatR : List (TokR × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest => ((specR.word t) ^ (d + 1)) ++ flatR rest

private theorem encL_eq_flatL : ∀ L : List (TokL × ℕ),
    encGuardedHalf specL L = flatL L +> default
  | [] => rfl
  | (t, d) :: rest => by
    change ((specL.word t) ^ (1 * d + 1)) +> encGuardedHalf specL rest = _
    rw [one_mul, flatL, lbAppend_append, encL_eq_flatL rest]

private theorem encR_eq_flatR : ∀ R : List (TokR × ℕ),
    encGuardedHalf specR R = flatR R +> default
  | [] => rfl
  | (t, d) :: rest => by
    change ((specR.word t) ^ (1 * d + 1)) +> encGuardedHalf specR rest = _
    rw [one_mul, flatR, lbAppend_append, encR_eq_flatR rest]

private theorem lbAppend_default_inj {xs ys : List (Fin 2)}
    (hx : xs.getLast? ≠ some 0) (hy : ys.getLast? ≠ some 0)
    (heq : xs +> (default : ListBlank (Fin 2)) = ys +> default) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b yr =>
      exfalso
      have hzeros : ∀ i, ((b :: yr) +> (default : ListBlank (Fin 2))).nth i = 0 := by
        intro i; rw [← heq]; exact lb_nth_default i
      have hlen : yr.length < (b :: yr).length := by simp
      have hlast : (b :: yr).getLast (by simp) = 0 := by
        have hi := hzeros yr.length
        have hget : ∀ (l : List (Fin 2)) (i : ℕ) (hi : i < l.length),
            (l +> (default : ListBlank (Fin 2))).nth i = l[i] := by
          intro l; induction l with
          | nil => intro i hi; simp at hi
          | cons a t ih =>
            intro i hi; cases i with
            | zero => exact lb_nth_cons_zero a _
            | succ j => exact (lb_nth_cons_succ a _ j).trans (ih j (by simpa using hi))
        rw [hget (b :: yr) yr.length (by simp)] at hi
        rw [List.getLast_eq_getElem]; simpa using hi
      exact hy (by simp [List.getLast?_eq_some_getLast, hlast])
  | cons a xr ih =>
    cases ys with
    | nil =>
      exfalso
      have hsym := heq.symm
      have hzeros : ∀ i, ((a :: xr) +> (default : ListBlank (Fin 2))).nth i = 0 := by
        intro i; rw [← hsym]; exact lb_nth_default i
      have hget : ∀ (l : List (Fin 2)) (i : ℕ) (hi : i < l.length),
          (l +> (default : ListBlank (Fin 2))).nth i = l[i] := by
        intro l; induction l with
        | nil => intro i hi; simp at hi
        | cons x t ih' =>
          intro i hi; cases i with
          | zero => exact lb_nth_cons_zero x _
          | succ j => exact (lb_nth_cons_succ x _ j).trans (ih' j (by simpa using hi))
      have hlast : (a :: xr).getLast (by simp) = 0 := by
        have := hzeros xr.length; rw [hget (a :: xr) xr.length (by simp)] at this
        rw [List.getLast_eq_getElem]; simpa using this
      exact hx (by simp [List.getLast?_eq_some_getLast, hlast])
    | cons b yr =>
      have hab : a = b := by
        have := congrArg ListBlank.head heq
        simpa using this
      subst hab
      have htail : xr +> (default : ListBlank (Fin 2)) = yr +> default := by
        have := congrArg ListBlank.tail heq
        simpa using this
      have hx' : xr.getLast? ≠ some 0 := by
        cases xr with | nil => simp | cons _ _ => simpa using hx
      have hy' : yr.getLast? ≠ some 0 := by
        cases yr with | nil => simp | cons _ _ => simpa using hy
      exact congrArg (List.cons a) (ih hx' hy' htail)

private theorem flatL_getLast_ne_zero : ∀ {L : List (TokL × ℕ)}, validL L → (flatL L).getLast? ≠ some 0
  | [], _ => by simp [flatL]
  | [(t, d)], h => by
    have hne := validL_singleton_ne_Z h
    cases t with
    | Z => exact absurd rfl hne
    | O =>
      have : ∀ n : ℕ, (([1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      simp [flatL, specL, this d]
    | WL =>
      have : ∀ n : ℕ, (([0, 0, 0, 1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      simp [flatL, specL, this d]
  | f :: f2 :: rest, h => by
    have hne : flatL (f2 :: rest) ≠ [] := by
      rcases f2 with ⟨t2, d2⟩
      cases t2 <;> simp [flatL, specL, list_pow_succ]
    rw [flatL, List.getLast?_append_of_ne_nil _ hne]
    exact flatL_getLast_ne_zero (validL_cons_head h).2.2

private theorem flatR_getLast_ne_zero : ∀ {R : List (TokR × ℕ)}, validR R → (flatR R).getLast? ≠ some 0
  | [], _ => by simp [flatR]
  | [(t, d)], h => by
    have ht := validR_singleton_eq_O h; subst ht
    have : ∀ n : ℕ, (([1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    simp [flatR, specR, this d]
  | f :: f2 :: rest, h => by
    have hne : flatR (f2 :: rest) ≠ [] := by
      rcases f2 with ⟨t2, d2⟩
      cases t2 <;> simp [flatR, specR, list_pow_succ]
    rw [flatR, List.getLast?_append_of_ne_nil _ hne]
    exact flatR_getLast_ne_zero (validR_cons_head h).2

/-- Canonical run-length decoder from raw bits `List (Fin 2)` back to `List (TokL × ℕ)` (inverse of `flatL`). -/
private def decL : List (Fin 2) → List (TokL × ℕ)
  | [] => []
  | 1 :: xs => pushOL 1 (decL xs)
  | 0 :: xs => pushZL 1 (decL xs)

/-- Canonical run-length decoder from raw bits `List (Fin 2)` back to `List (TokR × ℕ)` (inverse of `flatR`). -/
private def decR : List (Fin 2) → List (TokR × ℕ)
  | [] => []
  | 1 :: 0 :: xs => pushWR 1 (decR xs)
  | 1 :: xs => pushOR 1 (decR xs)
  | 0 :: _ => []

private theorem pushOL_add (a b : ℕ) (L : List (TokL × ℕ)) :
    pushOL a (pushOL b L) = pushOL (a + b) L := by
  cases a with
  | zero => simp [pushOL]
  | succ a' =>
    cases b with
    | zero => simp [pushOL]
    | succ b' =>
      cases L with
      | nil => simp [pushOL]; ring_nf
      | cons f r =>
        rcases f with ⟨t, d⟩
        cases t <;> simp [pushOL] <;> omega

private theorem pushOL_iter_decL (k : ℕ) (xs : List (Fin 2)) :
    decL ((([1] : List (Fin 2)) ^ k) ++ xs) = pushOL k (decL xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change decL (1 :: ((([1] : List (Fin 2)) ^ k) ++ xs)) = _
    simp only [decL, ih, pushOL_add]
    exact congrArg (fun u => pushOL u (decL xs)) (by omega)

private theorem pushZL_mergeZerosBeforeOL (a tot ok : ℕ) (rest : List (TokL × ℕ)) :
    pushZL a (mergeZerosBeforeOL tot ok rest) = mergeZerosBeforeOL (a + tot) ok rest := by
  cases a with
  | zero => simp [pushZL]
  | succ a' =>
    have hbody : ∃ wk r', pushWL 1 (match ok with | 0 => rest | ok' + 1 => (.O, ok') :: rest) =
        (.WL, wk) :: r' := by
      cases ok with
      | zero =>
        cases rest with
        | nil => exact ⟨0, [], rfl⟩
        | cons f r => rcases f with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩
      | succ _ => exact ⟨0, _, rfl⟩
    unfold mergeZerosBeforeOL
    split_ifs with h1 h2 h2
    · dsimp only
      cases h : tot - 3 with
      | zero =>
        obtain ⟨wk, r', heq⟩ := hbody
        rw [heq]
        have heqa : a' + 1 + tot - 3 = a' + 1 := by omega
        rw [heqa]; rfl
      | succ r' =>
        obtain ⟨wk, r'', heq⟩ := hbody
        rw [heq]
        have heqa : a' + 1 + tot - 3 = (a' + r' + 1) + 1 := by omega
        rw [heqa]; simp only [pushZL]; congr 2; omega
    · omega
    · cases tot with
      | zero =>
        simp only [Nat.add_zero]
        cases a' with
        | zero => omega
        | succ a'' =>
          cases a'' with
          | zero => omega
          | succ a''' =>
            simp only [pushZL, mergeZerosBeforeOL, show 3 ≤ a''' + 3 by omega, ↓reduceIte]
      | succ t' =>
        simp only [pushZL, mergeZerosBeforeOL]
        have hlt : 3 ≤ a' + t' + 2 := by omega
        simp only [hlt, ↓reduceIte, show a' + 1 + (t' + 1) = a' + t' + 2 by omega]
    · cases tot with
      | zero =>
        simp only [pushZL, mergeZerosBeforeOL, Nat.add_zero]
        have hlt : ¬ (3 ≤ a' + 1) := by omega
        simp [hlt]
      | succ t' =>
        simp only [pushZL, mergeZerosBeforeOL]
        have hlt : ¬ (3 ≤ a' + t' + 2) := by omega
        simp only [hlt, ↓reduceIte, Nat.add_eq]
        congr 2; omega

private theorem pushZL_pushZL_valid (a b : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    pushZL a (pushZL b L) = pushZL (a + b) L := by
  cases a with
  | zero => simp [pushZL]
  | succ a' => cases b with
    | zero => simp [pushZL]
    | succ b' =>
      cases L with
      | nil => simp [pushZL]
      | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t
        · cases rest with
          | nil => exact absurd rfl (validL_singleton_ne_Z h)
          | cons f2 r2 =>
            rcases f2 with ⟨t2, d2⟩
            rcases validL_cons_head h with ⟨hne, _, _⟩
            cases t2
            · exact absurd rfl hne
            · have hadd : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
              rw [hadd]
              change pushZL (a' + 1) (mergeZerosBeforeOL (b' + d + 2) d2 r2) =
                mergeZerosBeforeOL ((a' + b' + 1) + d + 2) d2 r2
              rw [pushZL_mergeZerosBeforeOL]; congr 1; omega
            · have hadd : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
              rw [hadd]; dsimp only [pushZL]; congr 2; omega
        · have hadd : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
          rw [hadd]
          change pushZL (a' + 1) (mergeZerosBeforeOL (b' + 1) d rest) =
            mergeZerosBeforeOL ((a' + b' + 1) + 1) d rest
          rw [pushZL_mergeZerosBeforeOL]; congr 1
        · have hadd : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
          rw [hadd]; dsimp only [pushZL]; congr 2; omega

private theorem pushZL_iter_decL (k : ℕ) (xs : List (Fin 2)) (h : validL (decL xs)) :
    decL ((([0] : List (Fin 2)) ^ k) ++ xs) = pushZL k (decL xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change decL (0 :: ((([0] : List (Fin 2)) ^ k) ++ xs)) = _
    rw [decL, ih, pushZL_pushZL_valid 1 k h, Nat.add_comm 1 k]

private theorem decL_flatL : ∀ {L : List (TokL × ℕ)}, validL L → decL (flatL L) = L
  | [], _ => rfl
  | (.O, d) :: rest, h => by
    have hrest : validL rest := by
      cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head h).2.2
    rw [flatL, specL, pushOL_iter_decL, decL_flatL hrest]
    cases rest with
    | nil => rfl
    | cons f r =>
      rcases f with ⟨t2, d2⟩
      have hne := (validL_cons_head h).1
      cases t2
      · rfl
      · exact absurd rfl hne
      · rfl
  | (.Z, d) :: rest, h => by
    cases rest with
    | nil => exact absurd rfl (validL_singleton_ne_Z h)
    | cons f r =>
      rcases validL_cons_head h with ⟨hne, hno, hrest⟩
      have hih : decL (flatL (f :: r)) = f :: r := decL_flatL hrest
      have hval : validL (decL (flatL (f :: r))) := by rw [hih]; exact hrest
      rw [flatL, specL, pushZL_iter_decL (d + 1) _ hval, hih]
      rcases f with ⟨t2, d2⟩
      cases t2
      · exact absurd rfl hne
      · have hd : d < 2 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
        simp [pushZL, mergeZerosBeforeOL, show ¬ (3 ≤ d + 1) by omega]
      · rfl
  | (.WL, d) :: rest, h => by
    have hrest : validL rest := by
      cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head h).2.2
    have hih_rest : decL (flatL rest) = rest := decL_flatL hrest
    have hne_or : rest = [] ∨ (∃ f r, rest = f :: r ∧ f.1 ≠ TokL.WL) := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons f r => exact Or.inr ⟨f, r, rfl, fun heq => (validL_cons_head h).1 heq.symm⟩
    clear h
    induction d with
    | zero =>
      change pushZL 1 (pushZL 1 (pushZL 1 (pushOL 1 (decL (flatL rest))))) = (.WL, 0) :: rest
      rw [hih_rest]
      rcases hne_or with rfl | ⟨⟨t2, d2⟩, r, rfl, hne⟩
      · rfl
      · cases t2
        · rfl
        · rfl
        · exact absurd rfl hne
    | succ d' ih =>
      change pushZL 1 (pushZL 1 (pushZL 1 (pushOL 1 (decL (flatL ((.WL, d') :: rest)))))) =
        (.WL, d' + 1) :: rest
      rw [ih]; rfl
termination_by L => L.length

private theorem decR_flatR : ∀ {R : List (TokR × ℕ)}, validR R → decR (flatR R) = R
  | [], _ => rfl
  | (.O, d) :: rest, h => by
    cases rest with
    | nil =>
      clear h
      induction d with
      | zero => rfl
      | succ d' ih =>
        change decR (1 :: flatR [(.O, d')]) = [(.O, d' + 1)]
        have : decR (1 :: flatR [(.O, d')]) = pushOR 1 (decR (flatR [(.O, d')])) := by
          cases d' <;> rfl
        rw [this, ih]; rfl
    | cons f r =>
      have hne := (validR_cons_head h).1
      have hrest := (validR_cons_head h).2
      have hih_r : decR (flatR (f :: r)) = f :: r := decR_flatR hrest
      rcases f with ⟨t2, d2⟩
      cases t2
      · exact absurd rfl hne
      · clear h
        induction d with
        | zero =>
          change pushOR 1 (decR (flatR ((.WR, d2) :: r))) = (.O, 0) :: (.WR, d2) :: r
          rw [hih_r]; rfl
        | succ d' ih =>
          change pushOR 1 (decR (flatR ((.O, d') :: (.WR, d2) :: r))) = (.O, d' + 1) :: (.WR, d2) :: r
          rw [ih]; rfl
  | (.WR, d) :: rest, h => by
    cases rest with
    | nil => exact absurd (validR_singleton_eq_O h) (by decide)
    | cons f r =>
      have hrest := (validR_cons_head h).2
      have hne := (validR_cons_head h).1
      have hih_r : decR (flatR (f :: r)) = f :: r := decR_flatR hrest
      rcases f with ⟨t2, d2⟩
      cases t2
      · clear h
        induction d with
        | zero =>
          change pushWR 1 (decR (flatR ((.O, d2) :: r))) = (.WR, 0) :: (.O, d2) :: r
          rw [hih_r]; rfl
        | succ d' ih =>
          change pushWR 1 (decR (flatR ((.WR, d') :: (.O, d2) :: r))) = (.WR, d' + 1) :: (.O, d2) :: r
          rw [ih]; rfl
      · exact absurd rfl hne
termination_by R => R.length

private theorem encL_inj {L₁ L₂ : List (TokL × ℕ)} (h1 : validL L₁) (h2 : validL L₂)
    (heq : encGuardedHalf specL L₁ = encGuardedHalf specL L₂) : L₁ = L₂ := by
  rw [encL_eq_flatL, encL_eq_flatL] at heq
  have hf := lbAppend_default_inj (flatL_getLast_ne_zero h1) (flatL_getLast_ne_zero h2) heq
  rw [← decL_flatL h1, ← decL_flatL h2, hf]

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)} (h1 : validR R₁) (h2 : validR R₂)
    (heq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂) : R₁ = R₂ := by
  rw [encR_eq_flatR, encR_eq_flatR] at heq
  have hf := lbAppend_default_inj (flatR_getLast_ne_zero h1) (flatR_getLast_ne_zero h2) heq
  rw [← decR_flatR h1, ← decR_flatR h2, hf]

private theorem evalStackCfg_inj : ∀ s₁ s₂ : GuardedStackState StackMode TokL TokR,
    evalOneSidedValid guardSpec s₁ = true →
    evalOneSidedValid guardSpec s₂ = true →
    evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  rintro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  rw [evalOneSidedValid_iff] at hv1 hv2
  rcases hv1 with ⟨hm1, hL1, hR1⟩
  rcases hv2 with ⟨hm2, hL2, hR2⟩
  cases m₁ <;> cases m₂ <;> simp [evalStackCfg, Cfg.headRight] at heq
  · rcases heq with ⟨hL, hR⟩
    exact congrArg₂ (GuardedStackState.mk StackMode.mA0) (encL_inj hL1 hL2 hL) (encR_inj hR1 hR2 hR)
  · rcases heq with ⟨hh, hL, ht⟩
    have hR' : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
      rw [← ListBlank.cons_head_tail (encGuardedHalf specR R₁),
          ← ListBlank.cons_head_tail (encGuardedHalf specR R₂), hh, ht]
    exact congrArg₂ (GuardedStackState.mk StackMode.mDR) (encL_inj hL1 hL2 hL) (encR_inj hR1 hR2 hR')
  · rcases heq with ⟨hL, hR⟩
    exact congrArg₂ (GuardedStackState.mk StackMode.mA1) (encL_inj hL1 hL2 hL) (encR_inj hR1 hR2 hR)
  · exfalso
    rcases heq with ⟨_, hR⟩
    have hne : R₂ ≠ [] := hm2 rfl
    cases R₁ with
    | nil =>
      have h1 : (encGuardedHalf specR []).nth 1 = 0 := lb_nth_default 1
      have h2 : ((0 : Fin 2) >> encGuardedHalf specR R₂).nth 1 = 1 := by
        rw [lb_nth_cons_succ]; exact encR_nth0_ne_nil hne
      have := congrArg (fun lb => lb.nth 1) hR; rw [h1, h2] at this; exact absurd this (by decide)
    | cons f₁ r₁ =>
      have h1 := encR_nth0_ne_nil (R := f₁ :: r₁) (by simp)
      have h2 : ((0 : Fin 2) >> encGuardedHalf specR R₂).nth 0 = 0 := lb_nth_cons_zero 0 _
      have := congrArg (fun lb => lb.nth 0) hR; rw [h1, h2] at this; exact absurd this (by decide)
  · exfalso
    rcases heq with ⟨_, hR⟩
    have hne : R₁ ≠ [] := hm1 rfl
    cases R₂ with
    | nil =>
      have h1 : ((0 : Fin 2) >> encGuardedHalf specR R₁).nth 1 = 1 := by
        rw [lb_nth_cons_succ]; exact encR_nth0_ne_nil hne
      have h2 : (encGuardedHalf specR []).nth 1 = 0 := lb_nth_default 1
      have := congrArg (fun lb => lb.nth 1) hR; rw [h1, h2] at this; exact absurd this (by decide)
    | cons f₂ r₂ =>
      have h1 : ((0 : Fin 2) >> encGuardedHalf specR R₁).nth 0 = 0 := lb_nth_cons_zero 0 _
      have h2 := encR_nth0_ne_nil (R := f₂ :: r₂) (by simp)
      have := congrArg (fun lb => lb.nth 0) hR; rw [h1, h2] at this; exact absurd this (by decide)
  · rcases heq with ⟨hL, hR⟩
    have hR' : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
      have := congrArg ListBlank.tail hR; simpa using this
    exact congrArg₂ (GuardedStackState.mk StackMode.mA1z) (encL_inj hL1 hL2 hL) (encR_inj hR1 hR2 hR')

/-! #### Frame Hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`) -/

private theorem gsIsProperPower_elim {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ p < w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  dsimp only at h
  by_cases hlt : w.length < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    rw [List.any_eq_true] at h
    rcases h with ⟨i, hi, hcond⟩
    simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi hcond
    exact ⟨i + 1, by omega, by omega, hcond.1, hcond.2⟩

private theorem cyclic_shift_eq_get {w : List (Fin 2)} {p j : ℕ}
    (hp : p < w.length) (hrot : w.drop p ++ w.take p = w) (hj : j < w.length) :
    w[(j + p) % w.length]'(Nat.mod_lt _ (by omega)) = w[j]'hj := by
  have hlen : (w.drop p).length = w.length - p := by simp
  have h1 : (w.drop p ++ w.take p)[j]'(by simp; omega) = w[j]'hj := by
    simp only [hrot]
  by_cases hc : j < w.length - p
  · rw [List.getElem_append_left (by omega)] at h1
    simp only [List.getElem_drop] at h1
    have hmod : (j + p) % w.length = p + j := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hmod] using h1
  · rw [List.getElem_append_right (by omega)] at h1
    simp only [List.getElem_take] at h1
    have hmod : (j + p) % w.length = j - (w.length - p) := by
      have : j + p = w.length + (j - (w.length - p)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa [hmod] using h1

private theorem get_pow_const (b : Fin 2) : ∀ (n i : ℕ) (hi : i < (([b] : List (Fin 2)) ^ n).length),
    (([b] : List (Fin 2)) ^ n)[i]'hi = b
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, hi => get_pow_const b n i (by simpa [list_pow_succ] using hi)

private theorem get_pow_wr : ∀ (n i : ℕ) (hi : i < (([1, 0] : List (Fin 2)) ^ n).length),
    (([1, 0] : List (Fin 2)) ^ n)[i]'hi = if i % 2 = 0 then 1 else 0
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, i + 2, hi => by
    have ih := get_pow_wr n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 2) % 2 = 0) ↔ (i % 2 = 0) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem get_pow_wl : ∀ (n i : ℕ) (hi : i < (([0, 0, 0, 1] : List (Fin 2)) ^ n).length),
    (([0, 0, 0, 1] : List (Fin 2)) ^ n)[i]'hi = if i % 4 = 3 then 1 else 0
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, 2, _ => rfl
  | n + 1, 3, _ => rfl
  | n + 1, i + 4, hi => by
    have ih := get_pow_wl n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 4) % 4 = 3) ↔ (i % 4 = 3) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem dvd_two_le_half {n p : ℕ} (hp1 : 1 ≤ p) (hplt : p < n) (hdvd : n % p = 0) :
    2 * p ≤ n := by
  rcases Nat.dvd_of_mod_eq_zero hdvd with ⟨q, hq⟩
  rcases q with _ | _ | q'
  · simp at hq; omega
  · simp at hq; omega
  · rw [hq, Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p (by omega)

private theorem not_proper_const_const {x y : Fin 2} (hxy : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, _, hrot⟩
  set w := (([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)
  have hlen : w.length = a + b := by simp [w, list_pow_length]
  by_cases hpa : p < a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := a + b - 1) (by omega)
    have hidx : (a + b - 1 + p) % w.length = p - 1 := by
      have : a + b - 1 + p = w.length + (p - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hl : w[a + b - 1]'(by omega) = y := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      exact get_pow_const y b _ _
    have hr : w[p - 1]'(by omega) = x := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      exact get_pow_const x a _ _
    simp only [hidx] at hlast; exact hxy (hr.symm.trans (hlast.trans hl))
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hidx : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hl : w[0]'(by omega) = x := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      exact get_pow_const x a _ _
    have hr : w[p]'(by omega) = y := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      exact get_pow_const y b _ _
    simp only [hidx] at h0; exact hxy (hl.symm.trans (h0.symm.trans hr))

private theorem not_proper_O_WR (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ a + 2 * b := dvd_two_le_half hp1 (by omega) (by rw [hlen] at hmod; exact hmod)
  by_cases hpa : p < a + 1
  · have hlast := cyclic_shift_eq_get hplt hrot (j := a + 2 * b - 1) (by omega)
    have hidx : (a + 2 * b - 1 + p) % w.length = p - 1 := by
      have : a + 2 * b - 1 + p = w.length + (p - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hl : w[a + 2 * b - 1]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wr b]; simp [show (a + 2 * b - 1 - a) % 2 = 1 by omega]
    have hr : w[p - 1]'(by omega) = 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      exact get_pow_const 1 a _ _
    simp only [hidx] at hlast; rw [hr, hl] at hlast; exact absurd hlast (by decide)
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have h1 := cyclic_shift_eq_get hplt hrot (j := 1) (by omega)
    have hw0 : w[0]'(by omega) = 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      exact get_pow_const 1 a _ _
    have hw1 : w[1]'(by omega) = 1 := by
      by_cases ha2 : 1 < a
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wr b]; simp [show (1 - a) % 2 = 0 by omega]
    have hp0 : w[p]'(by omega) = if (p - a) % 2 = 0 then 1 else 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_wr b _ _
    have hp1' : p + 1 < a + 2 * b := by omega
    have hp1e : w[p + 1]'(by omega) = if (p + 1 - a) % 2 = 0 then 1 else 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_wr b _ _
    have h0m : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [h0m] at h0; rw [hp0, hw0] at h0
    have h1m : (1 + p) % w.length = p + 1 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [h1m] at h1; rw [hp1e, hw1] at h1
    by_cases he : (p - a) % 2 = 0
    · have ho : (p + 1 - a) % 2 = 1 := by omega
      simp [ho] at h1
    · simp [he] at h0

private theorem not_proper_WR_O (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ 2 * a + b := dvd_two_le_half hp1 (by omega) (by rw [hlen] at hmod; exact hmod)
  by_cases hpa : p < 2 * a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := 2 * a + b - 1) (by omega)
    have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hwl : w[2 * a + b - 1]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
    have hw0 : w[0]'(by omega) = 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      rw [get_pow_wr a]; simp
    have hm1 : (2 * a + b - 1 + p) % w.length = p - 1 := by
      have : 2 * a + b - 1 + p = w.length + (p - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hm1] at hlast; rw [hwl] at hlast
    have h0_m : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [h0_m] at h0; rw [hw0] at h0
    have hp_prev : w[p - 1]'(by omega) = if (p - 1) % 2 = 0 then 1 else 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_wr a _ _
    have hp_cur : w[p]'(by omega) = if p % 2 = 0 then 1 else 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_wr a _ _
    rw [hp_prev] at hlast; rw [hp_cur] at h0
    by_cases he : p % 2 = 0
    · have : (p - 1) % 2 = 1 := by omega
      simp [this] at hlast
    · simp [he] at h0
  · have h1 := cyclic_shift_eq_get hplt hrot (j := 1) (by omega)
    have hw1 : w[1]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      rw [get_pow_wr a]; simp
    have hm1 : (1 + p) % w.length = p + 1 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm1] at h1; rw [hw1] at h1
    have hp1e : w[p + 1]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
    rw [hp1e] at h1; exact absurd h1 (by decide)

private theorem not_proper_Z_WL (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ a + 4 * b := dvd_two_le_half hp1 (by omega) (by rw [hlen] at hmod; exact hmod)
  by_cases hpa : p ≤ a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 1) (by omega)
    have hm : (a + 4 * b - 1 + p) % w.length = p - 1 := by
      have : a + 4 * b - 1 + p = w.length + (p - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hl : w[a + 4 * b - 1]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (a + 4 * b - 1 - a) % 4 = 3 by omega]
    have hr : w[p - 1]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
    simp only [hm] at hlast; rw [hr, hl] at hlast; exact absurd hlast (by decide)
  · have hlen_ge : 4 ≤ w.length := by omega
    have hk_val : ∀ (k : ℕ) (hk : k < 4), w[k]'(by omega) = 0 := by
      intro k hk
      by_cases hka : k < a
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
      · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (k - a) % 4 ≠ 3 by omega]
    set off := (3 - (p - a) % 4) % 4
    have hoff : off < 4 := by omega
    have hlt_pk : p + off < a + 4 * b := by
      have hdiv : (p - a + off) % 4 = 3 := by omega
      have : p - a + off ≤ 4 * b - 1 := by omega
      omega
    have hrot_k := cyclic_shift_eq_get hplt hrot (j := off) (by omega)
    have hoff_m : (off + p) % w.length = p + off := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hoff_m] at hrot_k; rw [hk_val off hoff] at hrot_k
    have h1 : w[p + off]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (p + off - a) % 4 = 3 by omega]
    rw [h1] at hrot_k; exact absurd hrot_k (by decide)

private theorem not_proper_WL_Z (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ 4 * a + b := dvd_two_le_half hp1 (by omega) (by rw [hlen] at hmod; exact hmod)
  by_cases hpa : p < 4 * a
  · by_cases hpmod : (p - 1) % 4 = 3
    · have hlast := cyclic_shift_eq_get hplt hrot (j := 4 * a + b - 1) (by omega)
      have hm : (4 * a + b - 1 + p) % w.length = p - 1 := by
        have : 4 * a + b - 1 + p = w.length + (p - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hl : w[4 * a + b - 1]'(by omega) = 0 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 0 b _ _
      have hr : w[p - 1]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_wl a]; simp [hpmod]
      simp only [hm] at hlast; rw [hr, hl] at hlast; exact absurd hlast (by decide)
    · set off := 3 - (p % 4)
      have hoff : off < 3 ∨ p % 4 = 0 := by omega
      have hoff3 : off < 3 := by omega
      have hpoff : p + off < 4 * a := by omega
      have hrot_k := cyclic_shift_eq_get hplt hrot (j := off) (by omega)
      have hoff_m : (off + p) % w.length = p + off := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hoff_m] at hrot_k
      have h0 : w[off]'(by omega) = 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_wl a]; simp [show off % 4 ≠ 3 by omega]
      have h1 : w[p + off]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_wl a]; simp [show (p + off) % 4 = 3 by omega]
      rw [h0, h1] at hrot_k; exact absurd hrot_k (by decide)
  · have h3 := cyclic_shift_eq_get hplt hrot (j := 3) (by omega)
    have hlt3 : p + 3 < 4 * a + b := by omega
    have h3_m : (3 + p) % w.length = p + 3 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [h3_m] at h3
    have hl : w[3]'(by omega) = 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_wl a]; simp
    have hr : w[p + 3]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 0 b _ _
    rw [hl, hr] at h3; exact absurd h3 (by decide)

private theorem not_proper_O_WL (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, list_pow_length]; omega
  by_cases hpa : p < a
  · by_cases hp2 : 2 ≤ p
    · have hm := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 2) (by omega)
      have hidx : (a + 4 * b - 2 + p) % w.length = p - 2 := by
        have : a + 4 * b - 2 + p = w.length + (p - 2) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hl : w[a + 4 * b - 2]'(by omega) = 0 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (a + 4 * b - 2 - a) % 4 = 2 by omega]
      have hr : w[p - 2]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      simp only [hidx] at hm; rw [hr, hl] at hm; exact absurd hm (by decide)
    · have hp_eq : p = 1 := by omega
      subst hp_eq
      have hm := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 2) (by omega)
      have hidx : (a + 4 * b - 2 + 1) % w.length = a + 4 * b - 1 := by
        rw [show a + 4 * b - 2 + 1 = a + 4 * b - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hl : w[a + 4 * b - 2]'(by omega) = 0 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (a + 4 * b - 2 - a) % 4 = 2 by omega]
      have hr : w[a + 4 * b - 1]'(by omega) = 1 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (a + 4 * b - 1 - a) % 4 = 3 by omega]
      simp only [hidx] at hm; rw [hr, hl] at hm; exact absurd hm (by decide)
  · by_cases hpeq : p = a
    · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
      have h0_m : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [h0_m] at h0
      have hl : w[0]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      have hr : w[p]'(by omega) = 0 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]
        rw [get_pow_wl b]; simp [hpeq]
      rw [hl, hr] at h0; exact absurd h0 (by decide)
    · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
      have hlast := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 1) (by omega)
      have hw0 : w[0]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      have hwl : w[a + 4 * b - 1]'(by omega) = 1 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]; rw [get_pow_wl b]; simp [show (a + 4 * b - 1 - a) % 4 = 3 by omega]
      have hm : (a + 4 * b - 1 + p) % w.length = p - 1 := by
        have : a + 4 * b - 1 + p = w.length + (p - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h0_m : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [h0_m] at h0; rw [hw0] at h0
      simp only [hm] at hlast; rw [hwl] at hlast
      have hwp : w[p]'(by omega) = if (p - a) % 4 = 3 then 1 else 0 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_wl b _ _
      have hwp' : w[p - 1]'(by omega) = if (p - 1 - a) % 4 = 3 then 1 else 0 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_wl b _ _
      rw [hwp] at h0; rw [hwp'] at hlast
      by_cases hm3 : (p - a) % 4 = 3
      · have : (p - 1 - a) % 4 = 2 := by omega
        simp [this] at hlast
      · simp [hm3] at h0

private theorem not_proper_WL_O (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, list_pow_length]; omega
  by_cases hpa : p < 4 * a
  · by_cases hp1e : p = 1
    · subst hp1e
      have hlast := cyclic_shift_eq_get hplt hrot (j := 4 * a + b - 1) (by omega)
      have hm : (4 * a + b - 1 + 1) % w.length = 0 := by
        rw [show 4 * a + b - 1 + 1 = w.length by omega, Nat.mod_self]
      have hl : w[4 * a + b - 1]'(by omega) = 1 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
      have hr : w[0]'(by omega) = 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_wl a]; simp
      simp only [hm] at hlast; rw [hr, hl] at hlast; exact absurd hlast (by decide)
    · have hm1 := cyclic_shift_eq_get hplt hrot (j := 4 * a + b - 1) (by omega)
      have hm2 := cyclic_shift_eq_get hplt hrot (j := 4 * a + b - 2) (by omega)
      have hl1 : w[4 * a + b - 1]'(by omega) = 1 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
      have hl2 : w[4 * a + b - 2]'(by omega) = 1 := by
        by_cases hb2 : 2 ≤ b
        · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
        · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
          rw [get_pow_wl a]; simp [show (4 * a + b - 2) % 4 = 3 by omega]
      have idx1 : (4 * a + b - 1 + p) % w.length = p - 1 := by
        have : 4 * a + b - 1 + p = w.length + (p - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have idx2 : (4 * a + b - 2 + p) % w.length = p - 2 := by
        have : 4 * a + b - 2 + p = w.length + (p - 2) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [idx1] at hm1; rw [hl1] at hm1; simp only [idx2] at hm2; rw [hl2] at hm2
      have hw1 : w[p - 1]'(by omega) = if (p - 1) % 4 = 3 then 1 else 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_wl a _ _
      have hw2 : w[p - 2]'(by omega) = if (p - 2) % 4 = 3 then 1 else 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_wl a _ _
      rw [hw1] at hm1; rw [hw2] at hm2
      by_cases h3 : (p - 1) % 4 = 3
      · have : (p - 2) % 4 = 2 := by omega
        simp [this] at hm2
      · simp [h3] at hm1
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have h0_m : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [h0_m] at h0
    have hl : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_wl a]; simp
    have hr : w[p]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
    rw [hl, hr] at h0; exact absurd h0 (by decide)

private theorem valid_frames_L : ∀ {L : List (TokL × ℕ)}, validL L →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
    NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], h => by
    refine ⟨fun hs => by simp [specL] at hs, trivial, trivial, trivial, trivial, ?_⟩
    cases t
    · exact absurd rfl (validL_singleton_ne_Z h)
    · exact Or.inl ⟨1, by simp [specL], by decide⟩
    · exact Or.inl ⟨1, by simp [specL], by decide⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
    rcases validL_cons_head h with ⟨hne, _, htail⟩
    rcases valid_frames_L htail with ⟨hm, hns, hnt, hnp, hn3, ha⟩
    refine ⟨⟨fun hs => by simp [specL] at hs, fun _ => hne, hm⟩,
            ⟨fun hs => by simp [specL] at hs, hns⟩, ?_, ?_, ?_, ha⟩
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hnt⟩
        rintro ⟨hc, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | exact absurd hc (by decide)
    · refine ⟨?_, hnp⟩
      rintro ⟨_, hpp⟩
      simp only [specL, one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · exact not_proper_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_Z_WL (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
      · exact not_proper_O_WL (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_WL_Z (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_WL_O (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hn3⟩
        rintro ⟨h1, h2, h3, _, _, _, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specL] at h1 h2

private theorem valid_frames_R : ∀ {R : List (TokR × ℕ)}, validR R →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
    NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], h => by
    have ht := validR_singleton_eq_O h; subst ht
    exact ⟨fun hs => by simp [specR] at hs, trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specR], by decide⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
    rcases validR_cons_head h with ⟨hne, htail⟩
    rcases valid_frames_R htail with ⟨hm, hns, hnt, hnp, hn3, ha⟩
    refine ⟨⟨fun hs => by simp [specR] at hs, fun _ => hne, hm⟩,
            ⟨fun hs => by simp [specR] at hs, hns⟩, ?_, ?_, ?_, ha⟩
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hnt⟩
        rintro ⟨hc, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | exact absurd hc (by decide)
    · refine ⟨?_, hnp⟩
      rintro ⟨_, hpp⟩
      simp only [specR, one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · exact not_proper_O_WR (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_WR_O (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hn3⟩
        rintro ⟨h1, h2, _, _, _, _, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specR] at h1 h2

/-! #### Bilateral `GuardedCoalescedWord` (`tL := .WL`, `tR := .WR`) -/

private theorem takeNonTwPrefix_R_all_one : ∀ (R : List (TokR × ℕ)) (fuel : ℕ) (x : Fin 2),
    x ∈ takeNonTwPrefix specR .WR R fuel → x = 1
  | _, 0, _, hx => by simp [takeNonTwPrefix] at hx
  | [], _ + 1, _, hx => by simp [takeNonTwPrefix] at hx
  | (.WR, _) :: _, _ + 1, _, hx => by simp [takeNonTwPrefix, specR] at hx
  | (.O, d) :: rest, fuel + 1, x, hx => by
    have hx' : x ∈ (([1] : List (Fin 2)) ^ (d + 1)).take (fuel + 1) ∨
        x ∈ takeNonTwPrefix specR .WR rest (fuel + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (fuel + 1)).length) := by
      have : ([1] : List (Fin 2)) ≠ [1, 0] := by decide
      simpa [takeNonTwPrefix, specR, this] using hx
    rcases hx' with hx1 | hx2
    · have hmem : x ∈ ([1] : List (Fin 2)) ^ (d + 1) := List.mem_of_mem_take hx1
      have hall1 : ∀ n : ℕ, x ∈ ([1] : List (Fin 2)) ^ n → x = 1 := by
        intro n; induction n with
        | zero => intro h; simp [list_pow_zero] at h
        | succ n ih => intro h; rcases List.mem_cons.mp h with rfl | h'; rfl; exact ih h'
      exact hall1 (d + 1) hmem
    · exact takeNonTwPrefix_R_all_one rest _ x hx2

private theorem coalesced_R : ∀ R : List (TokR × ℕ), GuardedCoalescedWord specR .WR R
  | [] => trivial
  | f :: rest => by
    refine ⟨?_, coalesced_R rest⟩
    intro hinf
    rcases hinf with ⟨p, s, hps⟩
    have h0 : (0 : Fin 2) ∈ takeNonTwPrefix specR .WR (f :: rest) (3 * (specR.word .WR).length) := by
      rw [← hps]; simp [specR, list_pow_succ]
    exact absurd (takeNonTwPrefix_R_all_one (f :: rest) _ 0 h0) (by decide)

/-- Every contiguous `[0, 0, 0, 1]` infix is absent from `takeNonTwPrefix specL .WL L fuel`
    for any `validL L` (because `(.Z, d) :: (.O, _)` forces `d ≤ 1`, and `.WL` terminates the scan). -/
private theorem no_0001_in_takeNonWL : ∀ (L : List (TokL × ℕ)) (fuel : ℕ), validL L →
    ¬ (([0, 0, 0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specL .WL L fuel)
  | _, 0, _, h => by rcases h with ⟨p, s, hp⟩; have := congrArg List.length hp; simp [takeNonTwPrefix] at this
  | [], _ + 1, _, h => by rcases h with ⟨p, s, hp⟩; have := congrArg List.length hp; simp [takeNonTwPrefix] at this
  | (.WL, _) :: _, _ + 1, _, h => by
    rcases h with ⟨p, s, hp⟩; have := congrArg List.length hp; simp [takeNonTwPrefix, specL] at this
  | (.O, d) :: rest, fuel + 1, hv, h => by
    have hsub : validL rest := by
      cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head hv).2.2
    rcases h with ⟨p, s, hp⟩
    set chunk := ((([1] : List (Fin 2)) ^ (d + 1))).take (fuel + 1)
    have hchunk1 : ∀ x ∈ chunk, x = 1 := by
      intro x hx
      have hmem : x ∈ ([1] : List (Fin 2)) ^ (d + 1) := List.mem_of_mem_take hx
      have hall1 : ∀ n : ℕ, x ∈ ([1] : List (Fin 2)) ^ n → x = 1 := by
        intro n; induction n with
        | zero => intro h; simp [list_pow_zero] at h
        | succ n ih => intro h; rcases List.mem_cons.mp h with rfl | hr; rfl; exact ih hr
      exact hall1 (d + 1) hmem
    have heq : p ++ [0, 0, 0, 1] ++ s = chunk ++ takeNonTwPrefix specL .WL rest (fuel + 1 - chunk.length) := by
      simpa [takeNonTwPrefix, specL, chunk, List.append_assoc] using hp
    have hplen : chunk.length ≤ p.length := by
      by_contra hlt
      have hlt' : p.length < chunk.length := by omega
      have hget := congrArg (fun xs : List (Fin 2) => xs[p.length]?) heq
      have h1 : (p ++ [0, 0, 0, 1] ++ s)[p.length]? = some 0 := by simp [List.append_assoc]
      have h2 : (chunk ++ takeNonTwPrefix specL .WL rest (fuel + 1 - chunk.length))[p.length]? =
          some (chunk[p.length]'hlt') := by simp [List.getElem?_append_left hlt']
      rw [h1, h2] at hget
      have := hchunk1 (chunk[p.length]'hlt') (List.getElem_mem hlt')
      simp_all
    have hdrop := congrArg (List.drop chunk.length) heq
    rw [List.drop_left] at hdrop
    exact no_0001_in_takeNonWL rest (fuel + 1 - chunk.length) hsub
      ⟨p.drop chunk.length, s, by
        simpa [List.append_assoc, List.drop_append_of_le_length hplen] using hdrop⟩
  | (.Z, d) :: rest, fuel + 1, hv, h => by
    cases rest with
    | nil => exact absurd rfl (validL_singleton_ne_Z hv)
    | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩
      rcases validL_cons_head hv with ⟨hne, hno, hrest⟩
      cases t2 with
      | Z => exact absurd rfl hne
      | WL =>
        rcases h with ⟨p, s, hp⟩
        have hmem1 : (1 : Fin 2) ∈ takeNonTwPrefix specL .WL ((.Z, d) :: (.WL, d2) :: r2) (fuel + 1) := by
          rw [← hp]; simp
        have htail_nil : takeNonTwPrefix specL .WL ((.WL, d2) :: r2) (fuel + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1)).length) = [] := by
          cases hrem : fuel + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1)).length <;>
            simp [takeNonTwPrefix, specL]
        have htake : takeNonTwPrefix specL .WL ((.Z, d) :: (.WL, d2) :: r2) (fuel + 1) =
            (([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1) := by
          have hnz : specL.word TokL.Z ≠ specL.word TokL.WL := by decide
          have hstep : takeNonTwPrefix specL .WL ((.Z, d) :: (.WL, d2) :: r2) (fuel + 1) =
              ((specL.word TokL.Z ^ (d + 1)).take (fuel + 1)) ++
                takeNonTwPrefix specL .WL ((.WL, d2) :: r2)
                  (fuel + 1 - ((specL.word TokL.Z ^ (d + 1)).take (fuel + 1)).length) := by
            simp [takeNonTwPrefix, hnz, specL]
          rw [hstep, show takeNonTwPrefix specL .WL ((.WL, d2) :: r2) _ = [] from by
            cases (fuel + 1 - ((specL.word TokL.Z ^ (d + 1)).take (fuel + 1)).length) <;>
              simp [takeNonTwPrefix, specL]]
          simp [specL]
        rw [htake] at hmem1
        have := List.mem_of_mem_take hmem1
        have hall0 : ∀ n : ℕ, (1 : Fin 2) ∉ ([0] : List (Fin 2)) ^ n := by
          intro n; induction n with
          | zero => simp [list_pow_zero]
          | succ n ih => intro hm; rcases List.mem_cons.mp hm with hc | hr; exact absurd hc (by decide); exact ih hr
        exact hall0 (d + 1) this
      | O =>
        have hd : d ≤ 1 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
        have hrec := no_0001_in_takeNonWL ((.O, d2) :: r2) (fuel + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1)).length) hrest
        rcases h with ⟨p, s, hp⟩
        set zc := (([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1)
        have hzlen : zc.length ≤ 2 := by
          have hlt1 : zc.length ≤ (([0] : List (Fin 2)) ^ (d + 1)).length := by simp [zc]
          have hl : (([0] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by rw [list_pow_length]; simp
          omega
        set tl := takeNonTwPrefix specL .WL ((.O, d2) :: r2) (fuel + 1 - zc.length)
        have heq : p ++ [0, 0, 0, 1] ++ s = zc ++ tl := by
          simpa [takeNonTwPrefix, specL, zc, tl, List.append_assoc] using hp
        have htl_hd : ∀ (k : ℕ), k = 0 → tl ≠ [] → tl[0]? = some 1 := by
          intro _ _ hne_t
          cases hf : fuel + 1 - zc.length with
          | zero => simp [tl, hf, takeNonTwPrefix] at hne_t
          | succ m => simp [tl, hf, takeNonTwPrefix, specL, list_pow_succ]
        by_cases hpge : zc.length ≤ p.length
        · have hdrop := congrArg (List.drop zc.length) heq
          rw [List.drop_left] at hdrop
          exact hrec ⟨p.drop zc.length, s, by
            simpa [List.append_assoc, List.drop_append_of_le_length hpge] using hdrop⟩
        · have htl_idx : p.length + 2 < (zc ++ tl).length := by
            have hle := congrArg List.length heq; simp only [List.length_append, List.length_cons, List.length_nil] at hle
            change p.length + 4 + s.length = zc.length + tl.length at hle
            rw [List.length_append]; omega
          have hget := congrArg (fun xs : List (Fin 2) => xs[zc.length]?) heq
          have hj : zc.length - p.length ≤ 2 := by omega
          have hne_tl : tl ≠ [] := by
            intro hn; have := congrArg List.length heq; simp [hn] at this; omega
          have h1 : (zc ++ tl)[zc.length]? = some 1 := by
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; exact htl_hd 0 rfl hne_tl
          have h0 : (p ++ [0, 0, 0, 1] ++ s)[zc.length]? = some 0 := by
            have hoff : zc.length = p.length + (zc.length - p.length) := by omega
            rcases hd' : zc.length - p.length with _ | _ | _ | _
            · omega
            · rw [List.append_assoc, List.getElem?_append_right (by omega), hd']; rfl
            · rw [List.append_assoc, List.getElem?_append_right (by omega), hd']; rfl
            · omega
          rw [h0, h1] at hget; exact absurd hget (by decide)
termination_by L _ => L.length

private theorem coalesced_L : ∀ {L : List (TokL × ℕ)}, validL L →
    GuardedCoalescedWord specL .WL L
  | [], _ => trivial
  | f :: rest, hv => by
    have hsub : validL rest := by
      cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head hv).2.2
    refine ⟨?_, coalesced_L hsub⟩
    intro hinf
    have h4 : ([0, 0, 0, 1] : List (Fin 2)) <:+: (specL.word .WL) ^ 2 :=
      ⟨[], [0, 0, 0, 1], rfl⟩
    exact no_0001_in_takeNonWL (f :: rest) (3 * (specL.word .WL).length) hv (h4.trans hinf)

/-! ### 4. Raw TM Multi-Step Primitives, Exponential Cascade `reach_Q`, & `reach_exit_A1z_WR` -/

private abbrev mkCfgLB (q : Fin 6) (h : Fin 2) (L R : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, L, R⟩⟩

private theorem ms_zero (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢^{0} c := rfl

private theorem ms_trans {m n : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢^{m} c₂) (h2 : c₂ [target_tm]⊢^{n} c₃) :
    c₁ [target_tm]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rw [h1]; exact h2

private theorem ms_congr {m n : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : c₁ [target_tm]⊢^{m} c₂) (heq : m = n) : c₁ [target_tm]⊢^{n} c₂ :=
  heq ▸ h

private theorem step_R {q q' : Fin 6} {h b r0 : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right))
    (L R : ListBlank (Fin 2)) :
    step target_tm (mkCfgLB q h L (r0 >> R)) = some (mkCfgLB q' r0 (b >> L) R) := by
  simp [mkCfgLB, step, hM, Tape.write, Tape.move]

private theorem step_L {q q' : Fin 6} {h b l0 : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left))
    (L R : ListBlank (Fin 2)) :
    step target_tm (mkCfgLB q h (l0 >> L) R) = some (mkCfgLB q' l0 L (b >> R)) := by
  simp [mkCfgLB, step, hM, Tape.write, Tape.move]

private theorem ms_step_left {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (hs : step target_tm c₁ = some c₂) (h : c₂ [target_tm]⊢^{n} c₃) :
    c₁ [target_tm]⊢^{n + 1} c₃ :=
  ms_congr (ms_trans (m := 1) hs h) (by omega)

private theorem gsDir_R {q q' : Fin 6} {h b r0 : Fin 2} {L R : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) :
    GSFinalStepDir target_tm (mkCfgLB q h L (r0 >> R)) 1 Dir.right :=
  ⟨mkCfgLB q h L (r0 >> R), rfl, by simp [gsStepMoveDir_none, gsStepMoveDir_some, mkCfgLB, hM]⟩

private theorem gsDir_L {q q' : Fin 6} {h b l0 : Fin 2} {L R : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) :
    GSFinalStepDir target_tm (mkCfgLB q h (l0 >> L) R) 1 Dir.left :=
  ⟨mkCfgLB q h (l0 >> L) R, rfl, by simp [gsStepMoveDir_none, gsStepMoveDir_some, mkCfgLB, hM]⟩

private theorem gsDir_trans {m n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (h1 : c₁ [target_tm]⊢^{m} c₂) (h2 : GSFinalStepDir target_tm c₂ n d) :
    GSFinalStepDir target_tm c₁ (m + n) d := by
  rcases h2 with ⟨cp, hcp, hd⟩
  exact ⟨cp, show multiStep target_tm c₁ (m + n - 1) = some cp by
    rw [show m + n - 1 = m + (n - 1) by omega]; exact ms_trans h1 hcp, hd⟩

private theorem gsDir_congr {m n : ℕ} {c : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (h : GSFinalStepDir target_tm c m d) (heq : m = n) :
    GSFinalStepDir target_tm c n d := heq ▸ h

private abbrev zerosBits (n : ℕ) : List (Fin 2) := ([0] : List (Fin 2)) ^ n
private abbrev onesBits (n : ℕ) : List (Fin 2) := ([1] : List (Fin 2)) ^ n
private abbrev wrBits (n : ℕ) : List (Fin 2) := ([1, 0] : List (Fin 2)) ^ n
private abbrev blkBits (k : ℕ) : List (Fin 2) := onesBits (4 * k + 1) ++ [0]

private theorem blkBits_add (a b : ℕ) : onesBits (4 * a) ++ blkBits b = blkBits (a + b) := by
  simp only [blkBits, onesBits, ← List.append_assoc, ← list_pow_add]
  exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) ++ [0]) (by omega)

/-! #### Core Atomic Step-Chains with Exact Final-Step Directions -/

private theorem reach_A0_one (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 0 L ((1 : Fin 2) >> R)) [target_tm]⊢^{3} mkCfgLB 0 0 ((1 : Fin 2) >> L) R) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 0 L ((1 : Fin 2) >> R)) 3 Dir.right := by
  have h2 : (mkCfgLB 0 0 L ((1 : Fin 2) >> R)) [target_tm]⊢^{2} mkCfgLB 5 1 L ((0 : Fin 2) >> R) :=
    ms_step_left (step_R rfl L R) (ms_step_left (step_L rfl _ _) (ms_zero _))
  refine ⟨ms_congr (ms_trans h2 (ms_step_left (step_R rfl _ _) (ms_zero _))) (by omega),
          gsDir_congr (gsDir_trans (by omega) h2 (gsDir_R rfl)) (by omega)⟩

private theorem reach_A0_ones : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    (mkCfgLB 0 0 L (onesBits k +> R)) [target_tm]⊢^{3 * k} mkCfgLB 0 0 (onesBits k +> L) R
  | 0, L, R => ms_zero _
  | k + 1, L, R => by
    have h1 := (reach_A0_one L (onesBits k +> R)).1
    have h2 := reach_A0_ones k ((1 : Fin 2) >> L) R
    have hL : onesBits k +> ((1 : Fin 2) >> L) = onesBits (k + 1) +> L := by
      change onesBits k +> ([1] +> L) = _; rw [← lbAppend_append, ← list_pow_succ']
    rw [hL] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

private theorem reach_A0_ones_dir (k : ℕ) (L R : ListBlank (Fin 2)) :
    GSFinalStepDir target_tm (mkCfgLB 0 0 L (onesBits (k + 1) +> R)) (3 * (k + 1)) Dir.right := by
  have hpre := reach_A0_ones k L ((1 : Fin 2) >> R)
  have hswap : onesBits (k + 1) +> R = onesBits k +> ((1 : Fin 2) >> R) := by
    dsimp only [onesBits]; rw [list_pow_succ', lbAppend_append]; rfl
  rw [hswap]
  exact gsDir_congr (gsDir_trans (by omega) hpre (reach_A0_one _ R).2) (by omega)

private theorem reach_A0_empty (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 0 L ((0 : Fin 2) >> R)) [target_tm]⊢^{3} ((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 0 L ((0 : Fin 2) >> R)) 3 Dir.right := by
  have h2 : (mkCfgLB 0 0 L ((0 : Fin 2) >> R)) [target_tm]⊢^{2} mkCfgLB 2 1 L ((1 : Fin 2) >> R) :=
    ms_step_left (step_R rfl L R) (ms_step_left (step_L rfl _ _) (ms_zero _))
  have h3 : (mkCfgLB 2 1 L ((1 : Fin 2) >> R)) [target_tm]⊢^{1} ((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R) := by
    simpa [Cfg.headRight, mkCfgLB] using
      ms_step_left (step_R (q := 2) (h := 1) (b := 1) (q' := 3) (r0 := 1) rfl L R) (ms_zero _)
  refine ⟨ms_congr (ms_trans h2 h3) (by omega),
          gsDir_congr (gsDir_trans (by omega) h2 (gsDir_R (q := 2) (h := 1) (b := 1) (q' := 3) (r0 := 1) rfl)) (by omega)⟩

private theorem reach_A0_wr0 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 0 L ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{6} ((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> ((1 : Fin 2) >> R)) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 0 L ((1 : Fin 2) >> ((0 : Fin 2) >> R))) 6 Dir.right := by
  have h1 := (reach_A0_one L ((0 : Fin 2) >> R)).1
  have h2 := reach_A0_empty ((1 : Fin 2) >> L) R
  exact ⟨ms_congr (ms_trans h1 h2.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h1 h2.2) (by omega)⟩

private theorem reach_A0_wr2_to_A1 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 0 L ([1, 0, 1, 0] +> R)) [target_tm]⊢^{11}
      mkCfgLB 0 1 ((1 : Fin 2) >> L) ([1, 1, 1] +> R)) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 0 L ([1, 0, 1, 0] +> R)) 11 Dir.left := by
  have h6 := (reach_A0_wr0 L ((1 : Fin 2) >> ((0 : Fin 2) >> R))).1
  have h10 : (mkCfgLB 0 0 L ([1, 0, 1, 0] +> R)) [target_tm]⊢^{10}
      mkCfgLB 2 0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) ([1, 1] +> R) := by
    refine ms_congr (ms_trans (m := 6) (n := 4) h6 ?_) (by omega)
    have hcfg : (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> R)))) =
        mkCfgLB 3 1 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) ((1 : Fin 2) >> ((0 : Fin 2) >> R)) := by
      simp [Cfg.headRight, mkCfgLB]
    rw [hcfg]
    refine ms_step_left (step_R (q := 3) (h := 1) rfl _ _) ?_
    refine ms_step_left (step_R (q := 3) (h := 1) rfl _ _) ?_
    refine ms_step_left (step_L (q := 3) (h := 0) rfl _ _) ?_
    exact ms_step_left (step_L (q := 1) (h := 0) rfl _ _) (ms_zero _)
  have h11 : (mkCfgLB 2 0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) ([1, 1] +> R)) [target_tm]⊢^{1}
      mkCfgLB 0 1 ((1 : Fin 2) >> L) ([1, 1, 1] +> R) :=
    ms_step_left (step_L (q := 2) (h := 0) rfl _ _) (ms_zero _)
  refine ⟨ms_congr (ms_trans h10 h11) (by omega),
          gsDir_congr (gsDir_trans (by omega) h10 (gsDir_L (q := 2) (h := 0) rfl)) (by omega)⟩

private theorem reach_D1_ones : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    (mkCfgLB 3 1 L (onesBits k +> R)) [target_tm]⊢^{k} mkCfgLB 3 1 (zerosBits k +> L) R
  | 0, L, R => ms_zero _
  | k + 1, L, R => by
    have h1 : (mkCfgLB 3 1 L ((1 : Fin 2) >> (onesBits k +> R))) [target_tm]⊢^{1}
        mkCfgLB 3 1 ((0 : Fin 2) >> L) (onesBits k +> R) :=
      ms_step_left (step_R rfl _ _) (ms_zero _)
    have h2 := reach_D1_ones k ((0 : Fin 2) >> L) R
    have hL : zerosBits k +> ((0 : Fin 2) >> L) = zerosBits (k + 1) +> L := by
      change zerosBits k +> ([0] +> L) = _; rw [← lbAppend_append, ← list_pow_succ']
    rw [hL] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

private theorem reach_D1_frame (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{3}}> (onesBits (k + 1) +> R)) [target_tm]⊢^{k + 1} (zerosBits (k + 1) +> L) {{3}}> R := by
  have hstart : (L {{3}}> (onesBits (k + 1) +> R)) = mkCfgLB 3 1 L (onesBits k +> R) := by
    change (L {{3}}> ((1 : Fin 2) >> (onesBits k +> R))) = _
    simp [Cfg.headRight, mkCfgLB]
  rw [hstart]
  have h1 := reach_D1_ones k L R
  have h2 : (mkCfgLB 3 1 (zerosBits k +> L) (R.head >> R.tail)) [target_tm]⊢^{1}
      (zerosBits (k + 1) +> L) {{3}}> R := by
    have hs := ms_step_left (step_R (q := 3) (h := 1) (r0 := R.head) rfl (zerosBits k +> L) R.tail) (ms_zero _)
    simpa [Cfg.headRight, mkCfgLB, zerosBits, list_pow_succ] using hs
  rw [ListBlank.cons_head_tail] at h2
  exact ms_congr (ms_trans h1 h2) (by omega)

private theorem reach_A1_11_one (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 1 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{2} mkCfgLB 0 1 L ((0 : Fin 2) >> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 1 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) 2 Dir.left := by
  have h1 : (mkCfgLB 0 1 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{1} mkCfgLB 4 1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R) :=
    ms_step_left (step_L rfl _ _) (ms_zero _)
  refine ⟨ms_congr (ms_trans h1 (ms_step_left (step_L rfl _ _) (ms_zero _))) (by omega),
          gsDir_congr (gsDir_trans (by omega) h1 (gsDir_L rfl)) (by omega)⟩

private theorem reach_A1_11 : ∀ (p : ℕ) (L R : ListBlank (Fin 2)),
    (mkCfgLB 0 1 (onesBits (2 * p) +> L) R) [target_tm]⊢^{2 * p}
      mkCfgLB 0 1 L (([0, 1] : List (Fin 2)) ^ p +> R)
  | 0, L, R => ms_zero _
  | p + 1, L, R => by
    have hs : onesBits (2 * (p + 1)) +> L = (1 : Fin 2) >> ((1 : Fin 2) >> (onesBits (2 * p) +> L)) := by
      have he : 2 * (p + 1) = 2 + 2 * p := by omega
      dsimp only [onesBits]; rw [he, list_pow_add, lbAppend_append]; rfl
    rw [hs]
    have h1 := (reach_A1_11_one (onesBits (2 * p) +> L) R).1
    have h2 := reach_A1_11 p L ([0, 1] +> R)
    have hR : (([0, 1] : List (Fin 2)) ^ p) +> ([0, 1] +> R) =
        (([0, 1] : List (Fin 2)) ^ (p + 1)) +> R := by
      rw [← lbAppend_append, ← list_pow_succ']
    rw [hR] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

private theorem reach_A1_11_dir (p : ℕ) (L R : ListBlank (Fin 2)) :
    GSFinalStepDir target_tm (mkCfgLB 0 1 (onesBits (2 * (p + 1)) +> L) R) (2 * (p + 1)) Dir.left := by
  have hs : onesBits (2 * (p + 1)) +> L = onesBits (2 * p) +> ((1 : Fin 2) >> ((1 : Fin 2) >> L)) := by
    have he : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [he]; simp only [onesBits, list_pow_add, lbAppend_append]; rfl
  rw [hs]
  have h1 := reach_A1_11 p ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R
  exact gsDir_congr (gsDir_trans (by omega) h1 (reach_A1_11_one L _).2) (by omega)

private theorem rep01_eq_z_wr (p : ℕ) (R : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (p + 1)) +> R = (0 : Fin 2) >> (wrBits p +> ((1 : Fin 2) >> R)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h1 : ([0, 1] : List (Fin 2)) ^ (p + 2) = 0 :: 1 :: (([0, 1] : List (Fin 2)) ^ (p + 1)) := rfl
    rw [h1]
    change (0 : Fin 2) >> ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (p + 1)) +> R)) = _
    rw [ih]; rfl

private theorem rep01_z_eq_wr (p : ℕ) (R : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ p) +> ((0 : Fin 2) >> R) = (0 : Fin 2) >> (wrBits p +> R) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change (0 : Fin 2) >> ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ p) +> ((0 : Fin 2) >> R))) = _
    rw [ih]; rfl

private theorem reach_A1_WL_one (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 1 ([0, 0, 0, 1] +> L) ((0 : Fin 2) >> R)) [target_tm]⊢^{16}
      mkCfgLB 0 1 L ((0 : Fin 2) >> (onesBits 4 +> R))) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 1 ([0, 0, 0, 1] +> L) ((0 : Fin 2) >> R)) 16 Dir.left := by
  have h15 : (mkCfgLB 0 1 ([0, 0, 0, 1] +> L) ((0 : Fin 2) >> R)) [target_tm]⊢^{15}
      mkCfgLB 4 1 ((1 : Fin 2) >> L) ([1, 1, 1, 1] +> R) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_L rfl _ _) (ms_zero _)
  have h16 : (mkCfgLB 4 1 ((1 : Fin 2) >> L) ([1, 1, 1, 1] +> R)) [target_tm]⊢^{1}
      mkCfgLB 0 1 L ((0 : Fin 2) >> (onesBits 4 +> R)) :=
    ms_step_left (step_L (q := 4) (h := 1) rfl _ _) (ms_zero _)
  refine ⟨ms_congr (ms_trans h15 h16) (by omega),
          gsDir_congr (gsDir_trans (by omega) h15 (gsDir_L (q := 4) (h := 1) rfl)) (by omega)⟩

private theorem reach_A1_WL : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    (mkCfgLB 0 1 (([0, 0, 0, 1] : List (Fin 2)) ^ k +> L) ((0 : Fin 2) >> R)) [target_tm]⊢^{16 * k}
      mkCfgLB 0 1 L ((0 : Fin 2) >> (onesBits (4 * k) +> R))
  | 0, L, R => ms_zero _
  | k + 1, L, R => by
    have h1 := (reach_A1_WL_one (([0, 0, 0, 1] : List (Fin 2)) ^ k +> L) R).1
    have h2 := reach_A1_WL k L (onesBits 4 +> R)
    have hR : onesBits (4 * k) +> (onesBits 4 +> R) = onesBits (4 * (k + 1)) +> R := by
      rw [← lbAppend_append, ← list_pow_add]
      exact congrArg (fun u => onesBits u +> R) (by omega)
    rw [hR] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

/-! #### Exponential Zero-Drain Cascade `reach_Q` and `reach_exit_A1z_WR` (`88 * 2^k - 4 * k - 44`) -/

private theorem reach_bridge (L R : ListBlank (Fin 2)) :
    (mkCfgLB 0 0 ([1, 0, 0, 0] +> L) ([1, 0, 1, 0] +> R)) [target_tm]⊢^{16}
      mkCfgLB 0 0 L ([1, 0, 1, 0, 1, 1, 1, 1] +> R) := by
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_L rfl _ _) (ms_zero _)

private theorem reach_entry_prefix (L R : ListBlank (Fin 2)) :
    (mkCfgLB 0 0 ([0, 0, 0, 0] +> L) ([1, 0, 1, 0] +> R)) [target_tm]⊢^{16}
      mkCfgLB 3 1 ([1, 0, 0, 0] +> L) ([1, 1, 1, 1] +> R) := by
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_R rfl _ _) (ms_zero _)

private theorem reach_entry (a : ℕ) (L R : ListBlank (Fin 2)) :
    (mkCfgLB 0 0 (zerosBits 4 +> L) ((wrBits 2 ++ blkBits a) +> R)) [target_tm]⊢^{4 * a + 22}
      mkCfgLB 3 0 ((zerosBits (4 * a + 6) ++ [1, 0, 0, 0]) +> L) R := by
  have h1 : (mkCfgLB 0 0 (zerosBits 4 +> L) ((wrBits 2 ++ blkBits a) +> R)) [target_tm]⊢^{16}
      mkCfgLB 3 1 ([1, 0, 0, 0] +> L) (onesBits (4 * a + 5) +> ((0 : Fin 2) >> R)) := by
    have hp := reach_entry_prefix L (blkBits a +> R)
    have hr : [1, 1, 1, 1] +> (blkBits a +> R) = onesBits (4 * a + 5) +> ((0 : Fin 2) >> R) := by
      have ho : ([1, 1, 1, 1] : List (Fin 2)) = onesBits 4 := rfl
      rw [ho, blkBits, ← lbAppend_append, ← List.append_assoc, ← list_pow_add]
      rw [show 4 + (4 * a + 1) = 4 * a + 5 by omega, lbAppend_append]; rfl
    rw [show zerosBits 4 = [0, 0, 0, 0] from rfl, show wrBits 2 = [1, 0, 1, 0] from rfl, lbAppend_append]
    rwa [hr] at hp
  have h2 := reach_D1_ones (4 * a + 5) ([1, 0, 0, 0] +> L) ((0 : Fin 2) >> R)
  have h3 : (mkCfgLB 3 1 (zerosBits (4 * a + 5) +> ([1, 0, 0, 0] +> L)) ((0 : Fin 2) >> R)) [target_tm]⊢^{1}
      mkCfgLB 3 0 ((zerosBits (4 * a + 6) ++ [1, 0, 0, 0]) +> L) R := by
    refine ms_step_left (step_R rfl _ _) ?_
    have hL : (0 : Fin 2) >> (zerosBits (4 * a + 5) +> ([1, 0, 0, 0] +> L)) =
        (zerosBits (4 * a + 6) ++ [1, 0, 0, 0]) +> L := by
      rw [lbAppend_append]; rfl
    rw [hL]; exact ms_zero _
  exact ms_congr (ms_trans (ms_trans h1 h2) h3) (by omega)

private theorem reach_fwd_d0_blk (x : ℕ) (L R : ListBlank (Fin 2)) :
    (mkCfgLB 3 0 (zerosBits 3 +> L) (blkBits x +> R)) [target_tm]⊢^{12 * x + 18}
      mkCfgLB 3 1 (onesBits (4 * x + 5) +> L) R := by
  have hpre : (mkCfgLB 3 0 ([0, 0, 0] +> L) (blkBits x +> R)) [target_tm]⊢^{3}
      mkCfgLB 0 0 L ([1, 1, 1] +> (blkBits x +> R)) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_L rfl _ _) (ms_zero _)
  have hrm : [1, 1, 1] +> (blkBits x +> R) = onesBits (4 * x + 4) +> ((0 : Fin 2) >> R) := by
    have ho : ([1, 1, 1] : List (Fin 2)) = onesBits 3 := rfl
    rw [ho, blkBits, ← lbAppend_append, ← List.append_assoc, ← list_pow_add]
    rw [show 3 + (4 * x + 1) = 4 * x + 4 by omega, lbAppend_append]; rfl
  have hmid := reach_A0_ones (4 * x + 4) L ((0 : Fin 2) >> R)
  have hpost : (mkCfgLB 0 0 (onesBits (4 * x + 4) +> L) ((0 : Fin 2) >> R)) [target_tm]⊢^{3}
      mkCfgLB 3 1 (onesBits (4 * x + 5) +> L) R := by
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    rfl
  rw [hrm] at hpre
  exact ms_congr (ms_trans (ms_trans hpre hmid) hpost) (by omega)

private theorem reach_d1_ret_gen (m : ℕ) (L R : ListBlank (Fin 2)) :
    (mkCfgLB 3 1 ((onesBits (2 * m + 1) ++ zerosBits 3) +> L) ([1, 0] +> R)) [target_tm]⊢^{2 * m + 8}
      mkCfgLB 0 0 L ((wrBits (m + 1) ++ onesBits 4) +> R) := by
  have hLsplit : (onesBits (2 * m + 1) ++ zerosBits 3) +> L =
      (1 : Fin 2) >> (onesBits (2 * m) +> ([0, 0, 0] +> L)) := by
    rw [lbAppend_append]; rfl
  have hpre : (mkCfgLB 3 1 ((1 : Fin 2) >> (onesBits (2 * m) +> ([0, 0, 0] +> L))) ([1, 0] +> R))
      [target_tm]⊢^{5} mkCfgLB 0 1 (onesBits (2 * m) +> ([0, 0, 0] +> L)) ([1, 1, 1] +> R) := by
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_L rfl _ _) (ms_zero _)
  have hmid := reach_A1_11 m ([0, 0, 0] +> L) ([1, 1, 1] +> R)
  have hpost : (mkCfgLB 0 1 ([0, 0, 0] +> L) ((([0, 1] : List (Fin 2)) ^ m) +> ([1, 1, 1] +> R)))
      [target_tm]⊢^{3} mkCfgLB 0 0 L ([1, 0, 1] +> ((([0, 1] : List (Fin 2)) ^ m) +> ([1, 1, 1] +> R))) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_L rfl _ _) (ms_zero _)
  have hcat : [1, 0, 1] ++ (([0, 1] : List (Fin 2)) ^ m ++ [1, 1, 1]) = wrBits (m + 1) ++ onesBits 4 := by
    have h01 : ∀ k : ℕ, [1] ++ (([0, 1] : List (Fin 2)) ^ k) = wrBits k ++ [1] := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simpa [list_pow_succ, List.cons_append] using congrArg (fun xs => 1 :: 0 :: xs) ih
    calc [1, 0, 1] ++ (([0, 1] : List (Fin 2)) ^ m ++ [1, 1, 1])
        = [1, 0] ++ (([1] ++ ([0, 1] : List (Fin 2)) ^ m) ++ [1, 1, 1]) := by simp
      _ = [1, 0] ++ ((wrBits m ++ [1]) ++ [1, 1, 1]) := by rw [h01 m]
      _ = wrBits (m + 1) ++ onesBits 4 := by simp [List.append_assoc, wrBits, list_pow_succ]
  have hRout : [1, 0, 1] +> ((([0, 1] : List (Fin 2)) ^ m) +> ([1, 1, 1] +> R)) =
      (wrBits (m + 1) ++ onesBits 4) +> R := by
    rw [← lbAppend_append, ← lbAppend_append, List.append_assoc, hcat]
  rw [hLsplit]; rw [hRout] at hpost
  exact ms_congr (ms_trans (ms_trans hpre hmid) hpost) (by omega)

private theorem reach_d1_ret0 (x : ℕ) (L R : ListBlank (Fin 2)) :
    (mkCfgLB 3 1 ((onesBits (4 * x + 5) ++ zerosBits 3) +> L) (blkBits 0 +> R))
      [target_tm]⊢^{4 * x + 12} mkCfgLB 0 0 L ((wrBits (2 * x + 3) ++ onesBits 4) +> R) := by
  have h := reach_d1_ret_gen (2 * x + 2) L R
  rw [show 2 * (2 * x + 2) + 1 = 4 * x + 5 by omega,
      show (2 * x + 2) + 1 = 2 * x + 3 by omega] at h
  exact ms_congr h (by omega)

private theorem costQ_bound (k : ℕ) : 20 * k ≤ 88 * (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private theorem reach_Q : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    (mkCfgLB 0 0 (zerosBits (4 * k) +> L) (wrBits (2 * k + 3) +> R))
      [target_tm]⊢^{88 * (2 ^ k - 1) - 20 * k}
      mkCfgLB 0 0 L ((wrBits 2 ++ blkBits k ++ onesBits (4 * k)) +> R)
  | 0, L, R => ms_zero _
  | k + 1, L, R => by
    have hLsplit : zerosBits (4 * (k + 1)) +> L = zerosBits (4 * k) +> (zerosBits 4 +> L) := by
      rw [← lbAppend_append, ← list_pow_add]; exact congrArg (fun u => zerosBits u +> L) (by omega)
    have hRsplit : wrBits (2 * (k + 1) + 3) +> R = wrBits (2 * k + 3) +> (wrBits 2 +> R) := by
      rw [← lbAppend_append, ← list_pow_add]; exact congrArg (fun u => wrBits u +> R) (by omega)
    have s1 := reach_Q k (zerosBits 4 +> L) (wrBits 2 +> R)
    have hR1 : (wrBits 2 ++ blkBits k ++ onesBits (4 * k)) +> (wrBits 2 +> R) =
        (wrBits 2 ++ blkBits k) +> (blkBits k +> (blkBits 0 +> R)) := by
      rw [← lbAppend_append, ← lbAppend_append, ← lbAppend_append]
      congr 1
      have hwr2 : wrBits 2 = [1, 0] ++ [1, 0] := rfl
      have hblk0 : blkBits 0 = [1, 0] := rfl
      rw [hwr2, hblk0]
      simp only [List.append_assoc]
      congr 2
      have h1 : onesBits (4 * k) ++ ([1, 0] : List (Fin 2)) = blkBits k := blkBits_add k 0
      simpa [List.append_assoc] using congrArg (· ++ ([1, 0] : List (Fin 2))) h1
    have s2 := reach_entry k L (blkBits k +> (blkBits 0 +> R))
    have hL2 : (zerosBits (4 * k + 6) ++ [1, 0, 0, 0]) +> L =
        zerosBits 3 +> (zerosBits 3 +> (zerosBits (4 * k) +> ([1, 0, 0, 0] +> L))) := by
      rw [← lbAppend_append, ← lbAppend_append, ← lbAppend_append, ← list_pow_add, ← list_pow_add]
      exact congrArg (fun u => (zerosBits u ++ [1, 0, 0, 0]) +> L) (by omega)
    have s3 := reach_fwd_d0_blk k (zerosBits 3 +> (zerosBits (4 * k) +> ([1, 0, 0, 0] +> L))) (blkBits 0 +> R)
    have hL3 : onesBits (4 * k + 5) +> (zerosBits 3 +> (zerosBits (4 * k) +> ([1, 0, 0, 0] +> L))) =
        (onesBits (4 * k + 5) ++ zerosBits 3) +> (zerosBits (4 * k) +> ([1, 0, 0, 0] +> L)) :=
      (lbAppend_append _ _ _).symm
    have s4 := reach_d1_ret0 k (zerosBits (4 * k) +> ([1, 0, 0, 0] +> L)) R
    have hR4 : (wrBits (2 * k + 3) ++ onesBits 4) +> R = wrBits (2 * k + 3) +> (onesBits 4 +> R) :=
      lbAppend_append _ _ R
    have s5 := reach_Q k ([1, 0, 0, 0] +> L) (onesBits 4 +> R)
    have hR5 : (wrBits 2 ++ blkBits k ++ onesBits (4 * k)) +> (onesBits 4 +> R) =
        [1, 0, 1, 0] +> ((blkBits k ++ onesBits (4 * k) ++ onesBits 4) +> R) := by
      have hw : wrBits 2 = [1, 0, 1, 0] := rfl
      rw [← lbAppend_append, ← lbAppend_append, hw]; simp only [List.append_assoc]
    have s6 := reach_bridge L ((blkBits k ++ onesBits (4 * k) ++ onesBits 4) +> R)
    have hR6 : [1, 0, 1, 0, 1, 1, 1, 1] +> ((blkBits k ++ onesBits (4 * k) ++ onesBits 4) +> R) =
        (wrBits 2 ++ blkBits (k + 1) ++ onesBits (4 * (k + 1))) +> R := by
      have h8 : ([1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) = wrBits 2 ++ onesBits 4 := rfl
      have hbk : onesBits 4 ++ blkBits k = blkBits (k + 1) := by
        simpa [Nat.add_comm] using blkBits_add 1 k
      have hon : onesBits (4 * k) ++ onesBits 4 = onesBits (4 * (k + 1)) := by
        rw [← list_pow_add]; exact congrArg onesBits (by omega)
      rw [h8, ← lbAppend_append]
      congr 1
      calc (wrBits 2 ++ onesBits 4) ++ ((blkBits k ++ onesBits (4 * k)) ++ onesBits 4)
          = wrBits 2 ++ ((onesBits 4 ++ blkBits k) ++ (onesBits (4 * k) ++ onesBits 4)) := by simp only [List.append_assoc]
        _ = wrBits 2 ++ blkBits (k + 1) ++ onesBits (4 * (k + 1)) := by rw [hbk, hon]; simp only [List.append_assoc]
    rw [hR1] at s1
    have s12 := ms_trans s1 s2; rw [hL2] at s12
    have s123 := ms_trans s12 s3; rw [hL3] at s123
    have s1234 := ms_trans s123 s4; rw [hR4] at s1234
    have s12345 := ms_trans s1234 s5; rw [hR5] at s12345
    have s123456 := ms_trans s12345 s6; rw [hR6] at s123456
    rw [hLsplit, hRsplit]
    have hb := costQ_bound k
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    exact ms_congr s123456 (by omega)

/-- **Closed-form exponential `WR`-pop theorem**: from blank `L = []` in `mA1z`, reading
    `(.WR, 2*k+1) :: rest` consumes the ENTIRE `WR^(2*k+2)` frame in exact
    `88 * 2^k - 4 * k - 44` raw TM steps (`Dir.right`), landing cleanly at `mDR (loutExp k, rest)`. -/
private theorem reach_exit_A1z_WR (k : ℕ) (R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 1 default ((0 : Fin 2) >> (wrBits (2 * k + 2) +> R)))
      [target_tm]⊢^{88 * 2 ^ k - 4 * k - 44}
      ((0 : Fin 2) >> (onesBits (4 * k + 5) +> (zerosBits (4 * k + 3) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))))) {{3}}> R) ∧
    GSFinalStepDir target_tm
      (mkCfgLB 0 1 default ((0 : Fin 2) >> (wrBits (2 * k + 2) +> R)))
      (88 * 2 ^ k - 4 * k - 44) Dir.right := by
  have hdef : ∀ m : ℕ, (default : ListBlank (Fin 2)) = zerosBits m +> default :=
    fun m => (lbPre_zeros_default m).symm
  have hpre : (mkCfgLB 0 1 default ((0 : Fin 2) >> (wrBits (2 * k + 2) +> R))) [target_tm]⊢^{3}
      mkCfgLB 0 0 default (wrBits (2 * k + 4) +> R) := by
    have hz3 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> default)) := by
      simp [ListBlank.cons_zero_default]
    nth_rw 1 [hz3]
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    rw [show (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (wrBits (2 * k + 2) +> R)))) =
        wrBits (2 * k + 4) +> R from by
      have h1 : wrBits (2 * k + 4) = [1, 0, 1, 0] ++ wrBits (2 * k + 2) := by
        dsimp only [wrBits]; rw [show 2 * k + 4 = 2 + (2 * k + 2) by omega, list_pow_add]; rfl
      rw [h1, lbAppend_append]; rfl]
    exact ms_zero _
  have hQ := reach_Q k (zerosBits 4 +> default) ([1, 0] +> R)
  have hQL : zerosBits (4 * k) +> (zerosBits 4 +> default) = default := by
    rw [← lbAppend_append, ← list_pow_add, lbPre_zeros_default]
  have hQR : wrBits (2 * k + 3) +> ([1, 0] +> R) = wrBits (2 * k + 4) +> R := by
    rw [← lbAppend_append, ← list_pow_succ']
  have hQout : (wrBits 2 ++ blkBits k ++ onesBits (4 * k)) +> ([1, 0] +> R) =
      (wrBits 2 ++ blkBits k) +> (blkBits k +> R) := by
    rw [← lbAppend_append, ← lbAppend_append]
    simp only [List.append_assoc]
    have hblk : onesBits (4 * k) ++ [1, 0] = blkBits k := blkBits_add k 0
    rw [hblk, lbAppend_append]
  rw [hQL, hQR, hQout] at hQ
  have hE := reach_entry k default (blkBits k +> R)
  have hE1 : zerosBits 4 +> (default : ListBlank (Fin 2)) = default := lbPre_zeros_default 4
  have hEL : (zerosBits (4 * k + 6) ++ [1, 0, 0, 0]) +> (default : ListBlank (Fin 2)) =
      zerosBits 3 +> (zerosBits (4 * k + 3) +> ListBlank.cons (1 : Fin 2) default) := by
    rw [lbAppend_append, show ([1, 0, 0, 0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) =
        ListBlank.cons (1 : Fin 2) default from by
      change ListBlank.cons (1 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 default))) = _
      simp [ListBlank.cons_zero_default]]
    dsimp only [zerosBits]
    rw [show 4 * k + 6 = 3 + (4 * k + 3) by omega, list_pow_add, lbAppend_append]
  rw [hEL] at hE
  have hF := reach_fwd_d0_blk k (zerosBits (4 * k + 3) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) R
  have hpreLast := ms_trans (ms_trans (ms_trans hpre hQ) hE) hF
  have hlast : (mkCfgLB 3 1 (onesBits (4 * k + 5) +> (zerosBits (4 * k + 3) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))))
      (R.head >> R.tail)) [target_tm]⊢^{1}
      ((0 : Fin 2) >> (onesBits (4 * k + 5) +> (zerosBits (4 * k + 3) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))))) {{3}}> R :=
    ms_step_left (step_R (q := 3) (h := 1) rfl _ _) (ms_zero _)
  have hdirLast : GSFinalStepDir target_tm
      (mkCfgLB 3 1 (onesBits (4 * k + 5) +> (zerosBits (4 * k + 3) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) R)
      1 Dir.right := by
    rw [← ListBlank.cons_head_tail R]; exact gsDir_R rfl
  rw [ListBlank.cons_head_tail] at hlast
  have hbq := costQ_bound k
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsum : 3 + (88 * (2 ^ k - 1) - 20 * k) + (4 * k + 22) + (12 * k + 18) + 1 =
      88 * 2 ^ k - 4 * k - 44 := by omega
  refine ⟨ms_congr (ms_trans hpreLast hlast) hsum,
          gsDir_congr (gsDir_trans (by omega) hpreLast hdirLast) hsum⟩

private theorem reach_D0_halt (L R : ListBlank (Fin 2)) :
    (mkCfgLB 3 0 ((1 : Fin 2) >> ((0 : Fin 2) >> L)) R) [target_tm]⊢^{2} mkCfgLB 5 0 L ((0 : Fin 2) >> ((1 : Fin 2) >> R)) := by
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_L rfl _ _) (ms_zero _)

private theorem reach_D0_O_ge2 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 3 0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{6} mkCfgLB 0 0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) ∧
    GSFinalStepDir target_tm (mkCfgLB 3 0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) 6 Dir.right := by
  have h3 : (mkCfgLB 3 0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{3} mkCfgLB 0 0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_R rfl _ _) (ms_zero _)
  have h3b := reach_A0_one ((1 : Fin 2) >> L) R
  exact ⟨ms_congr (ms_trans h3 h3b.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h3 h3b.2) (by omega)⟩

private theorem reach_D0_01 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 3 0 ((0 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{5} ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) {{3}}> R) ∧
    GSFinalStepDir target_tm (mkCfgLB 3 0 ((0 : Fin 2) >> ((1 : Fin 2) >> L)) R) 5 Dir.right := by
  have h4 : (mkCfgLB 3 0 ((0 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{4}
      mkCfgLB 3 1 ((0 : Fin 2) >> ((1 : Fin 2) >> L)) (R.head >> R.tail) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    rw [ListBlank.cons_head_tail]; exact ms_zero _
  refine ⟨ms_congr (ms_trans h4 (ms_step_left (step_R rfl _ _) (ms_zero _))) (by omega),
          gsDir_congr (gsDir_trans (by omega) h4 (gsDir_R rfl)) (by omega)⟩

private theorem reach_D0_001 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 3 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) R) [target_tm]⊢^{3} mkCfgLB 0 1 L ([1, 1, 1] +> R)) ∧
    GSFinalStepDir target_tm (mkCfgLB 3 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) R) 3 Dir.left := by
  have h2 : (mkCfgLB 3 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) R) [target_tm]⊢^{2}
      mkCfgLB 2 0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> ((1 : Fin 2) >> R)) :=
    ms_step_left (step_L rfl _ _) (ms_step_left (step_L rfl _ _) (ms_zero _))
  refine ⟨ms_congr (ms_trans h2 (ms_step_left (step_L rfl _ _) (ms_zero _))) (by omega),
          gsDir_congr (gsDir_trans (by omega) h2 (gsDir_L rfl)) (by omega)⟩

private theorem reach_D0_000 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 3 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> L))) R) [target_tm]⊢^{12} mkCfgLB 0 0 ([1, 1, 1] +> L) R) ∧
    GSFinalStepDir target_tm (mkCfgLB 3 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> L))) R) 12 Dir.right := by
  have h3 : (mkCfgLB 3 0 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> L))) R) [target_tm]⊢^{3} mkCfgLB 0 0 L (onesBits 3 +> R) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_L rfl _ _) (ms_zero _)
  exact ⟨ms_congr (ms_trans h3 (reach_A0_ones 3 L R)) (by omega),
         gsDir_congr (gsDir_trans (by omega) h3 (reach_A0_ones_dir 2 L R)) (by omega)⟩

private theorem reach_A1_000 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 1 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> L))) R) [target_tm]⊢^{9} ((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 1 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> L))) R) 9 Dir.right := by
  have h3 : (mkCfgLB 0 1 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> L))) R) [target_tm]⊢^{3}
      mkCfgLB 0 0 L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R))) := by
    refine ms_step_left (step_L rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_L rfl _ _) (ms_zero _)
  have h6 := reach_A0_wr0 L ((1 : Fin 2) >> R)
  exact ⟨ms_congr (ms_trans h3 h6.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h3 h6.2) (by omega)⟩

private theorem reach_A1_001 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 1 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) R) [target_tm]⊢^{3} mkCfgLB 0 1 L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R)))) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 1 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) R) 3 Dir.left := by
  have h2 : (mkCfgLB 0 1 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) R) [target_tm]⊢^{2}
      mkCfgLB 2 0 ((1 : Fin 2) >> L) ((0 : Fin 2) >> ((1 : Fin 2) >> R)) :=
    ms_step_left (step_L rfl _ _) (ms_step_left (step_L rfl _ _) (ms_zero _))
  refine ⟨ms_congr (ms_trans h2 (ms_step_left (step_L rfl _ _) (ms_zero _))) (by omega),
          gsDir_congr (gsDir_trans (by omega) h2 (gsDir_L rfl)) (by omega)⟩

private theorem reach_A1_01 (L R : ListBlank (Fin 2)) :
    (mkCfgLB 0 1 ((0 : Fin 2) >> ((1 : Fin 2) >> L)) R) [target_tm]⊢^{3} mkCfgLB 3 0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R) := by
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_R rfl _ _) (ms_zero _)

private theorem reach_A1_10 (L R : ListBlank (Fin 2)) :
    ((mkCfgLB 0 1 ((1 : Fin 2) >> ((0 : Fin 2) >> L)) R) [target_tm]⊢^{5} ((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (mkCfgLB 0 1 ((1 : Fin 2) >> ((0 : Fin 2) >> L)) R) 5 Dir.right := by
  have h2 : (mkCfgLB 0 1 ((1 : Fin 2) >> ((0 : Fin 2) >> L)) R) [target_tm]⊢^{2} mkCfgLB 0 0 L ((0 : Fin 2) >> ((1 : Fin 2) >> R)) :=
    ms_step_left (step_L rfl _ _) (ms_step_left (step_L rfl _ _) (ms_zero _))
  have h3 := reach_A0_empty L ((1 : Fin 2) >> R)
  exact ⟨ms_congr (ms_trans h2 h3.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h2 h3.2) (by omega)⟩

private theorem reach_D1_wr1_10 (L R : ListBlank (Fin 2)) :
    (mkCfgLB 3 1 ((1 : Fin 2) >> L) ([0, 1, 0] +> R)) [target_tm]⊢^{10}
      mkCfgLB 0 0 ((1 : Fin 2) >> L) (onesBits 3 +> R) := by
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_R rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_L rfl _ _) (ms_zero _)

/-! ### 5. `HalfUpdate`, Effective Cushions, & `UnifiedJBLU` Builders -/

private theorem bitLen_pushOL_eq (k : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushOL k L) = k + guardedStackBitLen specL L := by
  cases k with
  | zero => simp [pushOL]
  | succ k' =>
    cases L with
    | nil => simp [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
      all_goals omega

private theorem bitLen_pushWL_eq (k : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushWL k L) = 4 * k + guardedStackBitLen specL L := by
  cases k with
  | zero => simp [pushWL]
  | succ k' =>
    cases L with
    | nil => simp [pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
      all_goals omega

private theorem bitLen_pushZL_eq (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) (hne : L ≠ []) :
    guardedStackBitLen specL (pushZL k L) = k + guardedStackBitLen specL L := by
  cases k with
  | zero => simp [pushZL]
  | succ c =>
    cases L with
    | nil => exact absurd rfl hne
    | cons f rest =>
      rcases f with ⟨t, d⟩
      have hmerge : ∀ tot ok r,
          guardedStackBitLen specL (mergeZerosBeforeOL tot ok r) =
            tot + (ok + 1 + guardedStackBitLen specL r) := by
        intro tot ok r; unfold mergeZerosBeforeOL
        split_ifs with h3
        · have hwl := fun (L' : List (TokL × ℕ)) => bitLen_pushWL_eq 1 L'
          cases ok <;> cases hm : tot - 3 <;> (
            simp only [hm, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, hwl, List.length_cons, List.length_nil]
            dsimp only [specL]; simp; omega)
        · cases tot
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
      cases t
      · cases rest with
        | nil => exact absurd rfl (validL_singleton_ne_Z h)
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2
          · simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; simp; omega
          · rw [show pushZL (c + 1) ((.Z, d) :: (.O, d2) :: r2) = mergeZerosBeforeOL (c + d + 2) d2 r2 from rfl, hmerge]
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          · simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; simp; omega
      · rw [show pushZL (c + 1) ((.O, d) :: rest) = mergeZerosBeforeOL (c + 1) d rest from rfl, hmerge]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
      · simp [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]

private theorem bitLen_pushOR_eq (k : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushOR k R) = k + guardedStackBitLen specR R := by
  cases k with
  | zero => simp [pushOR]
  | succ k' =>
    cases R with
    | nil => simp [pushOR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushOR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
      all_goals omega

private theorem bitLen_pushWR_ge (k : ℕ) (R : List (TokR × ℕ)) :
    (R = [] → k = 0 → guardedStackBitLen specR (pushWR k R) = 0) ∧
    (R = [] → 1 ≤ k → guardedStackBitLen specR (pushWR k R) = 2 * k - 1) ∧
    (R ≠ [] → guardedStackBitLen specR (pushWR k R) = 2 * k + guardedStackBitLen specR R) := by
  refine ⟨fun hR hk => by subst hR hk; rfl, fun hR hk => ?_, fun hR => ?_⟩
  · subst hR
    cases k with
    | zero => omega
    | succ k' =>
      cases k'
      · simp [pushWR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
      · simp [pushWR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
  · cases k with
    | zero => simp [pushWR]
    | succ k' => cases R with
      | nil => exact absurd rfl hR
      | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t <;> simp [pushWR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
        all_goals omega

private theorem hu_id {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prefix {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prefix_eq {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) {rd wr : ℕ}
    (hrd : rd = guardedStackBitLen spec u) (hwr : wr = guardedStackBitLen spec v) :
    HalfUpdate spec (u ++ rest) (v ++ rest) rd wr false :=
  Or.inl ⟨u, v, rest, rfl, rfl, hrd, hwr, rfl⟩

private theorem hu_prefix_nil {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) {rd wr : ℕ}
    (hrd : rd = guardedStackBitLen spec u) (hwr : wr = guardedStackBitLen spec v) :
    HalfUpdate spec u v rd wr false :=
  Or.inl ⟨u, v, [], (List.append_nil u).symm, (List.append_nil v).symm, hrd, hwr, rfl⟩

private theorem hu_pushOR_pushWR (R : List (TokR × ℕ)) (hRne : R ≠ []) :
    HalfUpdate specR R (pushOR 1 (pushWR 1 R)) 0 3 false := by
  cases R with
  | nil => exact absurd rfl hRne
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => exact Or.inl ⟨[], [(.O, 0), (.WR, 0)], (.O, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
    | WR => exact Or.inr ⟨[], [(.O, 0)], .WR, d, d + 1, rest, rfl, rfl, by simp [specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
        by simp [show ¬ (d + 1 < d) by omega]⟩

private theorem pushOR_1_1 (R : List (TokR × ℕ)) :
    pushOR 1 (pushOR 1 R) = pushOR 2 R := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem hu_pushOL (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushOL k L) 0 k false := by
  cases k with
  | zero => exact hu_id specL L
  | succ k' =>
    cases L with
    | nil => exact Or.inl ⟨[], [(.O, k')], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact Or.inl ⟨[], [(.O, k')], (.Z, d) :: rest, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
      · exact Or.inr ⟨[], [], .O, d, d + k' + 1, rest, rfl, rfl, by simp [specL],
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩
      · exact Or.inl ⟨[], [(.O, k')], (.WL, d) :: rest, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩

private theorem hu_pushOR (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushOR k R) 0 k false := by
  cases k with
  | zero => exact hu_id specR R
  | succ k' =>
    cases R with
    | nil => exact Or.inl ⟨[], [(.O, k')], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact Or.inr ⟨[], [], .O, d, d + k' + 1, rest, rfl, rfl, by simp [specR],
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩
      · exact Or.inl ⟨[], [(.O, k')], (.WR, d) :: rest, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩

private theorem hu_pushWR (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, wr ≤ 2 * k ∧ HalfUpdate specR R (pushWR k R) 0 wr false := by
  cases k with
  | zero => exact ⟨0, by omega, hu_id specR R⟩
  | succ k' =>
    cases R with
    | nil => cases k' with
      | zero => exact ⟨1, by omega, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, rfl, rfl, rfl⟩⟩
      | succ k'' => exact ⟨2 * (k'' + 2) - 1, by omega,
          Or.inl ⟨[], [(.WR, k''), (.O, 0)], [], rfl, rfl, rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact ⟨2 * (k' + 1), by omega, Or.inl ⟨[], [(.WR, k')], (.O, d) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩⟩
      · exact ⟨2 * (k' + 1), by omega, Or.inr ⟨[], [], .WR, d, d + k' + 1, rest, rfl, rfl, by simp [specR],
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩⟩

private theorem hu_pushZL (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ k + 4 ∧ (peel = false ∨
      (L ≠ [] ∧ guardedStackBitLen specL L < guardedStackBitLen specL (pushZL k L))) ∧
      HalfUpdate specL L (pushZL k L) rd wr peel := by
  cases k with
  | zero => exact ⟨0, 0, false, by omega, by omega, Or.inl rfl, hu_id specL L⟩
  | succ c =>
    cases L with
    | nil => exact ⟨0, 0, false, by omega, by omega, Or.inl rfl, hu_id specL []⟩
    | cons f rest =>
      have hbl : guardedStackBitLen specL (f :: rest) < guardedStackBitLen specL (pushZL (c + 1) (f :: rest)) := by
        rw [bitLen_pushZL_eq (c + 1) h (by simp)]; omega
      rcases f with ⟨t, d⟩
      cases t
      · cases rest with
        | nil => exact absurd rfl (validL_singleton_ne_Z h)
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          rcases validL_cons_head h with ⟨hne, hno, hrest⟩
          cases t2
          · exact absurd rfl hne
          · have hd : d ≤ 1 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
            have hu_m : ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ c + 1 + 4 ∧
                HalfUpdate specL ((.Z, d) :: (.O, d2) :: r2) (mergeZerosBeforeOL (c + d + 2) d2 r2) rd wr peel := by
              unfold mergeZerosBeforeOL
              split_ifs with h3
              · cases d2 with
                | zero =>
                  cases r2 with
                  | nil => exact ⟨d + 2, c + d + 3, false, by omega, by omega,
                      Or.inl ⟨[(.Z, d), (.O, 0)],
                        (match c + d + 2 - 3 with | 0 => [(.WL, 0)] | r' + 1 => [(.Z, r'), (.WL, 0)]),
                        [], rfl,
                        by cases hm : c + d + 2 - 3 <;> simp [pushWL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by cases hm : c + d + 2 - 3 <;>
                            (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega), rfl⟩⟩
                  | cons f3 r3 =>
                    rcases f3 with ⟨t3, d3⟩
                    cases t3 with
                    | WL =>
                      refine ⟨d + 2, c + d + 3, false, by omega, by omega, ?_⟩
                      exact Or.inr ⟨[(.Z, d), (.O, 0)], (match c + d + 2 - 3 with | 0 => [] | r' + 1 => [(.Z, r')]),
                        .WL, d3, d3 + 1, r3, rfl,
                        by cases hm : c + d + 2 - 3 <;> simp [pushWL],
                        by simp [specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by cases hm : c + d + 2 - 3 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega),
                        by simp [show ¬ (d3 + 1 < d3) by omega]⟩
                    | _ => exact ⟨d + 2, c + d + 3, false, by omega, by omega,
                        Or.inl ⟨[(.Z, d), (.O, 0)],
                          (match c + d + 2 - 3 with | 0 => [(.WL, 0)] | r' + 1 => [(.Z, r'), (.WL, 0)]),
                          (_, d3) :: r3, rfl,
                          by cases hm : c + d + 2 - 3 <;> simp [pushWL],
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                          by cases hm : c + d + 2 - 3 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega),
                          rfl⟩⟩
                | succ d2' =>
                  refine ⟨d + 2, c + d + 3, decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1), by omega, by omega, ?_⟩
                  exact Or.inr ⟨[(.Z, d)], (match c + d + 2 - 3 with | 0 => [(.WL, 0)] | r' + 1 => [(.Z, r'), (.WL, 0)]),
                    .O, d2' + 1, d2', r2, rfl,
                    by cases hm : c + d + 2 - 3 <;> simp [pushWL],
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by cases hm : c + d + 2 - 3 <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] <;> omega,
                    rfl⟩
              · exact ⟨d + 1, c + d + 2, false, by omega, by omega,
                  Or.inl ⟨[(.Z, d)], [(.Z, c + d + 1)], (.O, d2) :: r2, rfl,
                    by simp [show c + d + 2 = (c + d + 1) + 1 by omega],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩
            rcases hu_m with ⟨rd, wr, peel, hrd, hwr, hhu⟩
            exact ⟨rd, wr, peel, hrd, hwr, Or.inr ⟨by simp, hbl⟩, hhu⟩
          · exact ⟨0, c + 1, false, by omega, by omega, Or.inl rfl,
              Or.inr ⟨[], [], .Z, d, d + c + 1, (.WL, d2) :: r2, rfl, rfl, by simp [specL],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                by simp [show ¬ (d + c + 1 < d) by omega]⟩⟩
      · have hpw : pushZL (c + 1) ((.O, d) :: rest) = mergeZerosBeforeOL (c + 1) d rest := rfl
        have hu_o : ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ c + 1 + 4 ∧
            HalfUpdate specL ((.O, d) :: rest) (mergeZerosBeforeOL (c + 1) d rest) rd wr peel ∧
            (peel = false ∨ ((.O, d) :: rest ≠ [] ∧
              guardedStackBitLen specL ((.O, d) :: rest) < guardedStackBitLen specL (mergeZerosBeforeOL (c + 1) d rest))) := by
          by_cases h3 : 3 ≤ c + 1
          · cases d with
            | zero =>
              cases rest with
              | nil =>
                refine ⟨1, c + 2, false, by omega, by omega, ?_, Or.inl rfl⟩
                unfold mergeZerosBeforeOL; rw [if_pos h3]; dsimp only
                exact Or.inl ⟨[(.O, 0)],
                  (match c + 1 - 3 with | 0 => [(.WL, 0)] | r' + 1 => [(.Z, r'), (.WL, 0)]),
                  [], rfl,
                  by cases hm : c + 1 - 3 <;> simp [pushWL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                  by cases hm : c + 1 - 3 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega), rfl⟩
              | cons f3 r3 =>
                rcases f3 with ⟨t3, d3⟩
                cases t3 with
                | WL =>
                  refine ⟨1, c + 2, false, by omega, by omega, ?_, Or.inl rfl⟩
                  unfold mergeZerosBeforeOL; rw [if_pos h3]; dsimp only
                  exact Or.inr ⟨[(.O, 0)], (match c + 1 - 3 with | 0 => [] | r' + 1 => [(.Z, r')]),
                    .WL, d3, d3 + 1, r3, rfl,
                    by cases hm : c + 1 - 3 <;> simp [pushWL],
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by cases hm : c + 1 - 3 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega),
                    by simp [show ¬ (d3 + 1 < d3) by omega]⟩
                | _ =>
                  refine ⟨1, c + 2, false, by omega, by omega, ?_, Or.inl rfl⟩
                  unfold mergeZerosBeforeOL; rw [if_pos h3]; dsimp only
                  exact Or.inl ⟨[(.O, 0)],
                    (match c + 1 - 3 with | 0 => [(.WL, 0)] | r' + 1 => [(.Z, r'), (.WL, 0)]),
                    (_, d3) :: r3, rfl,
                    by cases hm : c + 1 - 3 <;> simp [pushWL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by cases hm : c + 1 - 3 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega), rfl⟩
            | succ d' =>
              refine ⟨1, c + 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, Or.inr ⟨by simp, by simpa [hpw] using hbl⟩⟩
              unfold mergeZerosBeforeOL; rw [if_pos h3]; dsimp only
              exact Or.inr ⟨[], (match c + 1 - 3 with | 0 => [(.WL, 0)] | r' + 1 => [(.Z, r'), (.WL, 0)]),
                .O, d' + 1, d', rest, rfl,
                by cases hm : c + 1 - 3 <;> simp [pushWL],
                by simp [specL],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                by cases hm : c + 1 - 3 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega), rfl⟩
          · have hme : mergeZerosBeforeOL (c + 1) d rest = (.Z, c) :: (.O, d) :: rest := by
              simp [mergeZerosBeforeOL, h3]
            refine ⟨0, c + 1, false, by omega, by omega, ?_, Or.inl rfl⟩
            rw [hme]
            exact Or.inl ⟨[], [(.Z, c)], (.O, d) :: rest, rfl, rfl, rfl,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
        rcases hu_o with ⟨rd, wr, peel, hrd, hwr, hhu, hpf⟩
        exact ⟨rd, wr, peel, hrd, hwr, by simpa [hpw] using hpf, by simpa [hpw] using hhu⟩
      · exact ⟨0, c + 1, false, by omega, by omega, Or.inl rfl,
          Or.inl ⟨[], [(.Z, c)], (.WL, d) :: rest, rfl, rfl, rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩

private theorem gsEffCushion_vals (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    gsEffCushionLen specL (modePfxL .mA0) L = 0 ∧
    gsEffCushionLen specL (modePfxL .mDR) L = 0 ∧
    gsEffCushionLen specL (modePfxL .mA1) L = 1 ∧
    gsEffCushionLen specL (modePfxL .mA1z) L = 1 ∧
    gsEffCushionLen specR (modePfxR .mA0) R = (if R = [] then 0 else 1) ∧
    gsEffCushionLen specR (modePfxR .mDR) R = 0 ∧
    gsEffCushionLen specR (modePfxR .mA1) R = 0 ∧
    gsEffCushionLen specR (modePfxR .mA1z) R = (if R = [] then 0 else 1) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩ <;>
    (first | cases L <;> rfl | cases R <;> rfl)

/-! ### 6. Modular Transition Soundness (`finishA0Step`, `sweepA1OInto`, `finishD0Step`, `stepStack`) -/

private theorem finishA0Step_sim (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L) (hvR : validR R) :
    let s' := finishA0Step L R
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n, 1 ≤ n ∧
      ((mkCfgLB 0 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) [target_tm]⊢^{n} evalStackCfg s') ∧
      (match s'.mode with
       | .mA0 | .mDR => GSFinalStepDir target_tm
           (mkCfgLB 0 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) n Dir.right
       | .mA1 | .mA1z => GSFinalStepDir target_tm
           (mkCfgLB 0 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) n Dir.left) ∧
      (∃ rdR wrR peelR, HalfUpdate specR R s'.R rdR wrR peelR ∧
        ∃ dL, s'.L = pushOL dL L ∧ 1 ≤ dL ∧ dL ≤ n ∧ rdR ≤ n + 6 ∧ wrR ≤ 6 ∧
        (s'.mode = .mA1 → peelR = decide (s'.R ≠ R) ∨ peelR = false ∨ peelR = true) ∧
        (modeIsRight s'.mode = true → peelR = false) ∧
        (modeIsRight s'.mode = false →
          guardedStackBitLen specL L + (if R = [] then 0 else 1) + guardedStackBitLen specR R ≤
            gsEffCushionLen specL (modePfxL s'.mode) s'.L + guardedStackBitLen specL s'.L +
            gsEffCushionLen specR (modePfxR s'.mode) s'.R + guardedStackBitLen specR s'.R)) := by
  cases R with
  | nil =>
    have hv' : evalOneSidedValid guardSpec ⟨.mDR, pushOL 1 L, [(.O, 0)]⟩ = true :=
      (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 1 hvL, ⟨rfl, rfl⟩⟩
    dsimp only [finishA0Step]
    refine ⟨hv', 3, by omega, ?_, ?_, 0, 1, false,
        hu_prefix specR [] [(.O, 0)] [], 1, rfl, by omega, by omega, by omega, by omega,
        (fun h => by cases h), fun _ => rfl, (fun h => by cases h)⟩
    · have h := (reach_A0_empty (encGuardedHalf specL L) default).1
      rw [evalStackCfg, encL_pushOL, list_pow_one]
      change ((mkCfgLB 0 0 (encGuardedHalf specL L) default) [target_tm]⊢^{3}
        (((1 : Fin 2) >> encGuardedHalf specL L) {{3}}> ((1 : Fin 2) >> default)))
      simpa [ListBlank.cons_zero_default] using h
    · have h := (reach_A0_empty (encGuardedHalf specL L) default).2
      simpa [encGuardedHalf_nil, encGuardedHalf_cons, specR, ListBlank.cons_zero_default] using h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O =>
      have hrest : validR rest := by
        cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validR_cons_head hvR).2
      have hv' : evalOneSidedValid guardSpec ⟨.mA0, pushOL (d + 1) L, rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid (d + 1) hvL, hrest⟩
      dsimp only [finishA0Step]
      refine ⟨hv', 3 * (d + 1), by omega, ?_, ?_, d + 1, 0, false,
          hu_prefix_eq specR [(.O, d)] [] rest (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl,
          d + 1, rfl, by omega, by omega, by omega, by omega,
          (fun h => by cases h), fun _ => rfl, (fun h => by cases h)⟩
      · have h := reach_A0_ones (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR rest)
        rw [evalStackCfg, encL_pushOL]
        simpa [encGuardedHalf_nil, encGuardedHalf_cons, specR, one_mul] using h
      · simpa [encGuardedHalf_nil, encGuardedHalf_cons, specR, one_mul] using
          reach_A0_ones_dir d (encGuardedHalf specL L) (encGuardedHalf specR rest)
    | WR =>
      have hrest : validR rest := by
        cases rest with
        | nil => exact absurd (validR_singleton_eq_O hvR) (by decide)
        | cons _ _ => exact (validR_cons_head hvR).2
      cases d with
      | zero =>
        have hv' : evalOneSidedValid guardSpec ⟨.mDR, pushOL 2 L, pushOR 1 rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 2 hvL, pushOR_valid 1 hrest⟩
        have hhu : HalfUpdate specR ((.WR, 0) :: rest) (pushOR 1 rest) 2 1 false := by
          cases rest with
          | nil => exact absurd (validR_singleton_eq_O hvR) (by decide)
          | cons g r2 =>
            rcases g with ⟨tg, dg⟩
            cases tg
            · exact Or.inr ⟨[(.WR, 0)], [], .O, dg, dg + 1, r2, rfl, rfl, by simp [specR],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                by simp [show ¬ (dg + 1 < dg) by omega]⟩
            · exact absurd rfl (validR_cons_head hvR).1
        dsimp only [finishA0Step]
        refine ⟨hv', 6, by omega, ?_, ?_, 2, 1, false, hhu, 2, rfl, by omega, by omega, by omega, by omega,
            (fun h => by cases h), fun _ => rfl, (fun h => by cases h)⟩
        · have h := (reach_A0_wr0 (encGuardedHalf specL L) (encGuardedHalf specR rest)).1
          rw [evalStackCfg, encL_pushOL, encR_pushOR, encR_cons]
          exact h
        · rw [encR_cons]; exact (reach_A0_wr0 (encGuardedHalf specL L) (encGuardedHalf specR rest)).2
      | succ d1 => cases d1 with
        | zero =>
          have hwr0_v : validR ((.WR, 0) :: rest) := by
            cases rest with
            | nil => exact absurd (validR_singleton_eq_O hvR) (by decide)
            | cons g r2 =>
              rcases g with ⟨tg, dg⟩
              exact validR_mk_cons (validR_cons_head hvR).1 hrest
          have hv' : evalOneSidedValid guardSpec ⟨.mDR, pushOL 2 L, pushOR 1 ((.WR, 0) :: rest)⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 2 hvL, pushOR_valid 1 hwr0_v⟩
          dsimp only [finishA0Step]
          refine ⟨hv', 6, by omega, ?_, ?_, 4, 3, false,
              hu_prefix_eq specR [(.WR, 1)] [(.O, 0), (.WR, 0)] rest
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]),
              2, rfl, by omega, by omega,
              by omega, by omega, (fun h => by cases h), fun _ => rfl, (fun h => by cases h)⟩
          · have h := (reach_A0_wr0 (encGuardedHalf specL L) (encGuardedHalf specR ((.WR, 0) :: rest))).1
            have hsrc : encGuardedHalf specR ((.WR, 1) :: rest) =
                (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, 0) :: rest)) := by
              rw [encR_cons, encR_cons]; rfl
            rw [evalStackCfg, encL_pushOL, encR_pushOR, hsrc]
            exact h
          · have hsrc : encGuardedHalf specR ((.WR, 1) :: rest) =
                (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, 0) :: rest)) := by
              rw [encR_cons, encR_cons]; rfl
            rw [hsrc]; exact (reach_A0_wr0 (encGuardedHalf specL L) (encGuardedHalf specR ((.WR, 0) :: rest))).2
        | succ d2 =>
          have hvtail : validR ((.WR, d2) :: rest) := by
            cases rest with
            | nil => exact absurd (validR_singleton_eq_O hvR) (by decide)
            | cons g r2 => rcases g with ⟨tg, dg⟩; exact validR_mk_cons (validR_cons_head hvR).1 hrest
          have hv' : evalOneSidedValid guardSpec ⟨.mA1, pushOL 1 L, pushOR 3 ((.WR, d2) :: rest)⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 1 hvL, pushOR_valid 3 hvtail⟩
          dsimp only [finishA0Step]
          refine ⟨hv', 11, by omega, ?_, ?_, 4, 3, decide (d2 < d2 + 2 ∧ 2 ≤ d2 + 2),
              Or.inr ⟨[], [(.O, 2)], .WR, d2 + 2, d2, rest, rfl, rfl, by simp [specR],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩,
              1, rfl, by omega, by omega, by omega, by omega,
              fun _ => by right; right; simp, (fun h => by cases h), fun _ => by
                rw [(gsEffCushion_vals (pushOL 1 L) (pushOR 3 ((.WR, d2) :: rest))).2.2.1,
                    (gsEffCushion_vals (pushOL 1 L) (pushOR 3 ((.WR, d2) :: rest))).2.2.2.2.2.2.1,
                    bitLen_pushOL_eq, bitLen_pushOR_eq]
                have hbl1 : guardedStackBitLen specR ((.WR, d2 + 2) :: rest) = 2 * (d2 + 3) + guardedStackBitLen specR rest := by
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                have hbl2 : guardedStackBitLen specR ((.WR, d2) :: rest) = 2 * (d2 + 1) + guardedStackBitLen specR rest := by
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
                rw [hbl1, hbl2]; simp; omega⟩
          · have h := (reach_A0_wr2_to_A1 (encGuardedHalf specL L) (encGuardedHalf specR ((.WR, d2) :: rest))).1
            have hsrc : encGuardedHalf specR ((.WR, d2 + 2) :: rest) =
                [1, 0, 1, 0] +> encGuardedHalf specR ((.WR, d2) :: rest) := by
              rw [encR_cons, encR_cons]; dsimp only [specR]
              rw [show d2 + 2 + 1 = 2 + (d2 + 1) by omega, list_pow_add, lbAppend_append]; rfl
            rw [evalStackCfg, encL_pushOL, encR_pushOR, hsrc]
            exact h
          · have hsrc : encGuardedHalf specR ((.WR, d2 + 2) :: rest) =
                [1, 0, 1, 0] +> encGuardedHalf specR ((.WR, d2) :: rest) := by
              rw [encR_cons, encR_cons]; dsimp only [specR]
              rw [show d2 + 2 + 1 = 2 + (d2 + 1) by omega, list_pow_add, lbAppend_append]; rfl
            rw [hsrc]; exact (reach_A0_wr2_to_A1 (encGuardedHalf specL L) (encGuardedHalf specR ((.WR, d2) :: rest))).2

private theorem sweepA1OInto_sim (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (z : Bool)
    (hvL : validL L) (hvR : validR R) :
    let s' := sweepA1OInto L R z
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      (if z then
         ((mkCfgLB 0 1 (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR R)) [target_tm]⊢^{n} evalStackCfg s')
       else
         ((mkCfgLB 0 1 (encGuardedHalf specL L) (encGuardedHalf specR R)) [target_tm]⊢^{n} evalStackCfg s')) ∧
      (L = (.O, (match L with | (.O, d + 1) :: _ => d | _ => 0) + 1) :: L.tail →
        2 ≤ n ∧ GSFinalStepDir target_tm
          (if z then mkCfgLB 0 1 (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR R)
           else mkCfgLB 0 1 (encGuardedHalf specL L) (encGuardedHalf specR R)) n Dir.left) ∧
      ∃ rdL wrL wrR,
        HalfUpdate specL L s'.L rdL wrL false ∧
        HalfUpdate specR R s'.R 0 wrR false ∧
        rdL ≤ n + 1 ∧ wrL ≤ 1 ∧ wrR ≤ n ∧
        (R = [] → s'.R = [] ∨ 1 ≤ guardedStackBitLen specR s'.R) ∧
        (s'.R = [] ∨
          (if z then (if R = [] then 0 else 1) else 0) + guardedStackBitLen specR R ≤
            gsEffCushionLen specR (modePfxR s'.mode) s'.R + guardedStackBitLen specR s'.R) := by
  cases L with
  | nil =>
    cases z <;> cases R <;>
      refine ⟨(evalOneSidedValid_iff _).mpr ⟨by simp [sweepA1OInto], hvL, hvR⟩, 0, ?_, fun h => by simp at h,
        0, 0, 0, hu_id _ _, hu_id _ _, by omega, by omega, by omega, ?_, ?_⟩ <;>
      simp [evalStackCfg, sweepA1OInto, encR_nil, encGuardedHalf_nil, encGuardedHalf_cons, mkCfgLB, multiStep, ListBlank.cons_zero_default, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR, specR]
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => cases d with
      | zero =>
        cases z <;> cases R <;>
          refine ⟨(evalOneSidedValid_iff _).mpr ⟨by simp [sweepA1OInto], hvL, hvR⟩, 0, ?_, fun h => by simp at h,
            0, 0, 0, hu_id _ _, hu_id _ _, by omega, by omega, by omega, ?_, ?_⟩ <;>
          simp [evalStackCfg, sweepA1OInto, encR_nil, encGuardedHalf_nil, encGuardedHalf_cons, mkCfgLB, multiStep, ListBlank.cons_zero_default, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR, specR]
      | succ d' =>
        have hrest : validL rest := by
          cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head hvL).2.2
        set cnt := d' + 2
        set pairs := cnt / 2
        have hp1 : 1 ≤ pairs := by omega
        have hrem : cnt = 2 * pairs ∨ cnt = 2 * pairs + 1 := by omega
        have hpar : (cnt % 2 = 0) ↔ cnt = 2 * pairs := by omega
        have hLval : validL (if cnt % 2 = 0 then rest else (.O, 0) :: rest) := by
          split_ifs
          · exact hrest
          · cases rest with
            | nil => exact ⟨rfl, rfl⟩
            | cons _ _ => exact validL_mk_cons (validL_cons_head hvL).1 ((fun ⟨h, _⟩ => by cases h)) hrest
        have hRval : validR (if z then pushWR pairs R else pushWR (pairs - 1) (pushOR 1 R)) ∧
            (if z then pushWR pairs R else pushWR (pairs - 1) (pushOR 1 R)) ≠ [] := by
          cases z
          · refine ⟨pushWR_valid (pairs - 1) (pushOR_valid 1 hvR), ?_⟩
            cases hp : pairs - 1 with
            | zero => exact pushOR_ne_nil (by omega) R
            | succ _ => exact pushWR_ne_nil (by omega) _
          · exact ⟨pushWR_valid pairs hvR, pushWR_ne_nil hp1 R⟩
        have hdef : sweepA1OInto ((.O, d' + 1) :: rest) R z =
            ⟨.mA1z, (if cnt % 2 = 0 then rest else (.O, 0) :: rest),
              (if z then pushWR pairs R else pushWR (pairs - 1) (pushOR 1 R))⟩ := by
          dsimp only [sweepA1OInto, cnt, pairs]; split_ifs <;> rfl
        have hvalid' : evalOneSidedValid guardSpec (sweepA1OInto ((.O, d' + 1) :: rest) R z) = true := by
          rw [hdef]; exact (evalOneSidedValid_iff _).mpr ⟨fun _ => hRval.2, hLval, hRval.1⟩
        refine ⟨hvalid', 2 * pairs, ?_, ?_, cnt, (if cnt % 2 = 0 then 0 else 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdef]; cases z
          · have hA := reach_A1_11 pairs (encGuardedHalf specL (if cnt % 2 = 0 then rest else (.O, 0) :: rest)) (encGuardedHalf specR R)
            have hLsrc : onesBits (2 * pairs) +> encGuardedHalf specL (if cnt % 2 = 0 then rest else (.O, 0) :: rest) =
                encGuardedHalf specL ((.O, d' + 1) :: rest) := by
              split_ifs with he
              · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = d' + 2 by omega]
              · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL rest) = _
                rw [← lbAppend_append, ← list_pow_add]
                exact congrArg (fun u => onesBits u +> encGuardedHalf specL rest) (by dsimp only [pairs, cnt] at he ⊢; omega)
            have hRdst : (([0, 1] : List (Fin 2)) ^ pairs) +> encGuardedHalf specR R =
                (0 : Fin 2) >> encGuardedHalf specR (pushWR (pairs - 1) (pushOR 1 R)) := by
              rw [show pairs = (pairs - 1) + 1 by omega, rep01_eq_z_wr, encR_pushWR, encR_pushOR, list_pow_one]; rfl
            rw [hLsrc, hRdst] at hA; simpa [evalStackCfg] using hA
          · have hA := reach_A1_11 pairs (encGuardedHalf specL (if cnt % 2 = 0 then rest else (.O, 0) :: rest)) ((0 : Fin 2) >> encGuardedHalf specR R)
            have hLsrc : onesBits (2 * pairs) +> encGuardedHalf specL (if cnt % 2 = 0 then rest else (.O, 0) :: rest) =
                encGuardedHalf specL ((.O, d' + 1) :: rest) := by
              split_ifs with he
              · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = d' + 2 by omega]
              · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL rest) = _
                rw [← lbAppend_append, ← list_pow_add]
                exact congrArg (fun u => onesBits u +> encGuardedHalf specL rest) (by dsimp only [pairs, cnt] at he ⊢; omega)
            have hRdst : (([0, 1] : List (Fin 2)) ^ pairs) +> ((0 : Fin 2) >> encGuardedHalf specR R) =
                (0 : Fin 2) >> encGuardedHalf specR (pushWR pairs R) := by
              rw [rep01_z_eq_wr, encR_pushWR]
            rw [hLsrc, hRdst] at hA; simpa [evalStackCfg] using hA
        · intro _
          refine ⟨by omega, ?_⟩
          have hd := reach_A1_11_dir (pairs - 1)
            (encGuardedHalf specL (if cnt % 2 = 0 then rest else (.O, 0) :: rest))
            (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R)
          have heq_p : 2 * (pairs - 1 + 1) = 2 * pairs := by omega
          have hLsrc : onesBits (2 * (pairs - 1 + 1)) +> encGuardedHalf specL (if cnt % 2 = 0 then rest else (.O, 0) :: rest) =
              encGuardedHalf specL ((.O, d' + 1) :: rest) := by
            rw [heq_p]
            split_ifs with he
            · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = d' + 2 by omega]
            · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
              change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL rest) = _
              rw [← lbAppend_append, ← list_pow_add]
              exact congrArg (fun u => onesBits u +> encGuardedHalf specL rest) (by dsimp only [pairs, cnt] at he ⊢; omega)
          rw [hLsrc, heq_p] at hd
          cases z <;> simpa using hd
        · exact if z then (if R = [] then 2 * pairs - 1 else 2 * pairs) else 2 * pairs - 1
        · rw [hdef]
          exact Or.inl ⟨[(.O, d' + 1)], (if cnt % 2 = 0 then [] else [(.O, 0)]), rest, rfl,
            by split_ifs <;> rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, cnt],
            by split_ifs <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
        · rw [hdef]; cases z
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases R with
            | nil => exact Or.inl ⟨[], pushWR (pairs - 1) [(.O, 0)], [], rfl, (List.append_nil _).symm, rfl,
                by have := (bitLen_pushWR_ge (pairs - 1) [(.O, 0)]).2.2 (by simp)
                   simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at this ⊢; omega, rfl⟩
            | cons g r2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | O => exact Or.inr ⟨[], (match pairs - 1 with | 0 => [] | k + 1 => [(.WR, k)]), .O, dg, dg + 1, r2,
                  rfl, by cases hp : pairs - 1 <;> rfl, by simp [specR],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                  by cases hp : pairs - 1 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega),
                  by simp [show ¬ (dg + 1 < dg) by omega]⟩
              | WR => exact Or.inl ⟨[], (pushWR (pairs - 1) [(.O, 0)]), (.WR, dg) :: r2, rfl,
                  by cases hp : pairs - 1 <;> rfl, rfl,
                  by cases hp : pairs - 1 <;> (simp [pushWR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega), rfl⟩
          · simp only [↓reduceIte]
            rcases hu_pushWR pairs R with ⟨wr, hwr, hhu⟩
            cases R with
            | nil =>
              have hlen : (if ([] : List (TokR × ℕ)) = [] then 2 * pairs - 1 else 2 * pairs) = 2 * pairs - 1 := if_pos rfl
              cases hp : pairs with
              | zero => omega
              | succ p' =>
                cases p' with
                | zero => exact Or.inl ⟨[], [(.O, 0)], [], rfl, by simp [pushWR], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
                | succ p'' => exact Or.inl ⟨[], [(.WR, p''), (.O, 0)], [], rfl, by simp [pushWR], rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl⟩
            | cons g r2 =>
              have hne : g :: r2 ≠ [] := List.cons_ne_nil g r2
              simp only [hne, ↓reduceIte]
              rcases g with ⟨tg, dg⟩
              cases hp : pairs with
              | zero => omega
              | succ p' =>
                cases tg with
                | O => exact Or.inl ⟨[], [(.WR, p')], (.O, dg) :: r2, rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
                | WR => exact Or.inr ⟨[], [], .WR, dg, dg + p' + 1, r2, rfl, rfl, by simp [specR],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, show dg - (dg + p' + 1) = 0 by omega],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, show dg + p' + 1 - dg = p' + 1 by omega]; omega,
                    by simp [show ¬ (dg + p' + 1 < dg) by omega]⟩
        · omega
        · split_ifs <;> omega
        · split_ifs <;> omega
        · rw [hdef]; intro _; dsimp only; right
          cases z
          · have h1 := (bitLen_pushWR_ge (pairs - 1) (pushOR 1 R)).2.2 (pushOR_ne_nil (by omega) R)
            have h2 := bitLen_pushOR_eq 1 R
            simp only [Bool.false_eq_true, ↓reduceIte] at *; omega
          · cases R with
            | nil =>
              have h1 := (bitLen_pushWR_ge pairs []).2.1 rfl hp1
              simp only [↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
            | cons g r2 =>
              have h1 := (bitLen_pushWR_ge pairs (g :: r2)).2.2 (List.cons_ne_nil g r2)
              simp only [↓reduceIte]; omega
        · rw [hdef]; right; dsimp only
          have hcR : ∀ X : List (TokR × ℕ), X ≠ [] → gsEffCushionLen specR (modePfxR .mA1z) X = 1 := by
            intro X hX; rw [(gsEffCushion_vals [] X).2.2.2.2.2.2.2, if_neg hX]
          cases z
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hne' : pushWR (pairs - 1) (pushOR 1 R) ≠ [] := by
              cases hp : pairs - 1 with
              | zero => exact pushOR_ne_nil (by omega) R
              | succ _ => exact pushWR_ne_nil (by omega) _
            rw [hcR _ hne', (bitLen_pushWR_ge (pairs - 1) (pushOR 1 R)).2.2 (pushOR_ne_nil (by omega) R), bitLen_pushOR_eq 1 R]
            omega
          · simp only [↓reduceIte]
            rw [hcR _ (pushWR_ne_nil hp1 R)]
            cases R with
            | nil =>
              have h1 := (bitLen_pushWR_ge pairs []).2.1 rfl hp1
              simp only [↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
            | cons g r2 =>
              have h1 := (bitLen_pushWR_ge pairs (g :: r2)).2.2 (List.cons_ne_nil g r2)
              simp only [List.cons_ne_nil, ↓reduceIte]; omega
    | Z =>
      cases z <;> cases R <;>
        refine ⟨(evalOneSidedValid_iff _).mpr ⟨by simp [sweepA1OInto], hvL, hvR⟩, 0, ?_, (fun h => by simp at h),
          0, 0, 0, hu_id _ _, hu_id _ _, by omega, by omega, by omega, ?_, ?_⟩ <;>
        simp [evalStackCfg, sweepA1OInto, encR_nil, encGuardedHalf_nil, encGuardedHalf_cons, mkCfgLB, multiStep, ListBlank.cons_zero_default, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR, specR]
    | WL =>
      cases z <;> cases R <;>
        refine ⟨(evalOneSidedValid_iff _).mpr ⟨by simp [sweepA1OInto], hvL, hvR⟩, 0, ?_, (fun h => by simp at h),
          0, 0, 0, hu_id _ _, hu_id _ _, by omega, by omega, by omega, ?_, ?_⟩ <;>
        simp [evalStackCfg, sweepA1OInto, encR_nil, encGuardedHalf_nil, encGuardedHalf_cons, mkCfgLB, multiStep, ListBlank.cons_zero_default, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons, modePfxR, specR]

/-- Exhaustive macro-step soundness for `finishD0Step`: preserves `evalOneSidedValid`, produces an
    exact raw TM step count `n ≥ 5`, honors `GSFinalStepDir`, and emits certified `HalfUpdate`s. -/

private theorem pushOL_add_aux (a b : ℕ) (L : List (TokL × ℕ)) :
    pushOL a (pushOL b L) = pushOL (a + b) L := by
  cases a with
  | zero => simp [pushOL]
  | succ a' => cases b with
    | zero => simp [pushOL]
    | succ b' =>
      rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega]
      cases L with
      | nil => dsimp only [pushOL]; congr 2; omega
      | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t <;> (dsimp only [pushOL]; congr 2; omega)

private theorem finishD0_via_A0
    {L L0 : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (cL0 : ℕ) (hvL0 : validL (pushOL cL0 L0)) (hvR : validR R)
    (h12 : (mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) [target_tm]⊢^{12}
      mkCfgLB 0 0 (encGuardedHalf specL (pushOL cL0 L0)) (encGuardedHalf specR R))
    (hbl_eq : guardedStackBitLen specL L = guardedStackBitLen specL (pushOL cL0 L0))
    (hhuL : ∀ (dL : ℕ), 1 ≤ dL →
      ∃ rdL wrL peelL, rdL ≤ 12 ∧ wrL ≤ dL + 12 ∧
        HalfUpdate specL L (pushOL dL (pushOL cL0 L0)) rdL wrL peelL) :
    let s' := finishA0Step (pushOL cL0 L0) R
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n, 1 ≤ n ∧
      ((mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) [target_tm]⊢^{n} evalStackCfg s') ∧
      GSFinalStepDir target_tm (mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) n
        (if modeIsRight s'.mode then Dir.right else Dir.left) ∧
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        0 (if R = [] then 0 else 0)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n := by
  rcases finishA0Step_sim (pushOL cL0 L0) R hvL0 hvR with
    ⟨hval', nA, hnA, hmsA, hdirA, rdR, wrR, peelR, hhuR, dL, hLout, hdL1, hdLn, hrdR, hwrR, _, hRmon, hRflip⟩
  refine ⟨hval', 12 + nA, by omega, ms_trans h12 hmsA, ?_, ?_⟩
  · cases hm : (finishA0Step (pushOL cL0 L0) R).mode <;>
      simpa [hm, modeIsRight] using gsDir_trans hnA h12 (by simpa [hm] using hdirA)
  · rcases hhuL dL hdL1 with ⟨rdL, wrL, peelL, hrdL, hwrL, hhuL'⟩
    have hLgt : guardedStackBitLen specL L <
        gsEffCushionLen specL (modePfxL (finishA0Step (pushOL cL0 L0) R).mode)
          (finishA0Step (pushOL cL0 L0) R).L +
        guardedStackBitLen specL (finishA0Step (pushOL cL0 L0) R).L := by
      rw [hLout, bitLen_pushOL_eq, hbl_eq]; omega
    refine ⟨by omega, rdL, wrL, rdR, wrR, peelL, peelR, hLout ▸ hhuL', hhuR,
      by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨_, hng⟩, _⟩; exact hng (by omega)
    · intro heq
      have hmr : modeIsRight (finishA0Step (pushOL cL0 L0) R).mode = true := heq.symm
      exact ⟨Or.inr (by omega), hRmon hmr⟩
    · intro _; exact Or.inl (by omega)
    · intro hp
      cases hm : (finishA0Step (pushOL cL0 L0) R).mode with
      | mA0 | mDR =>
        have hmr : modeIsRight (finishA0Step (pushOL cL0 L0) R).mode = true := by simp [hm, modeIsRight]
        have hf := hRmon hmr; rw [hf] at hp; cases hp
      | mA1 | mA1z =>
        have hmr : modeIsRight (finishA0Step (pushOL cL0 L0) R).mode = false := by simp [hm, modeIsRight]
        have hfl := hRflip hmr
        have hif : (if R = [] then 0 else 0) = 0 := by split_ifs <;> rfl
        rw [hif, hbl_eq]
        exact Or.inr ⟨rfl, rfl, by
          have hfl' := hfl
          rw [hm] at hfl'
          omega⟩

private theorem finishD0Step_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L) (hvR : validR R) (s' : GuardedStackState StackMode TokL TokR)
    (hstep : finishD0Step L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n, 1 ≤ n ∧
      ((mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) [target_tm]⊢^{n} evalStackCfg s') ∧
      GSFinalStepDir target_tm (mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) n
        (if modeIsRight s'.mode then Dir.right else Dir.left) ∧
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        0 (if R = [] then 0 else 0)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n := by
  cases L with
  | nil =>
    injection hstep with h'; subst h'
    refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), ⟨rfl, rfl⟩, hvR⟩, 12, by omega, ?_, ?_, ?_⟩
    · have h := (reach_D0_000 default (encGuardedHalf specR R)).1
      change (mkCfgLB 3 0 default (encGuardedHalf specR R)) [target_tm]⊢^{12}
        mkCfgLB 0 0 ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> default))) (encGuardedHalf specR R)
      simpa [ListBlank.cons_zero_default] using h
    · exact (reach_D0_000 default (encGuardedHalf specR R)).2
    · exact ⟨by omega, 0, 3, 0, 0, false, false,
        hu_prefix specL [] [(.O, 2)] [], hu_id specR R,
        by omega, by omega, by simp, fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]), rfl⟩,
        (fun h => by cases h), (fun h => by cases h)⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => cases d with
      | zero => simp [finishD0Step] at hstep
      | succ d' =>
        injection hstep with h'; subst h'
        refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hvL, hvR⟩, 6, by omega, ?_, ?_, ?_⟩
        · exact (reach_D0_O_ge2 _ _).1
        · exact (reach_D0_O_ge2 _ _).2
        · exact ⟨by omega, 0, 0, 0, 0, false, false, hu_id specL _, hu_id specR R,
            by omega, by omega, by simp, fun _ => ⟨Or.inr (by simp [gsEffCushion_vals]), rfl⟩,
            (fun h => by cases h), (fun h => by cases h)⟩
    | Z => cases d with
      | zero =>
        cases rest with
        | nil => exact absurd rfl (validL_singleton_ne_Z hvL)
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          rcases validL_cons_head hvL with ⟨hne, _, hrest⟩
          cases t2 with
          | Z => exact absurd rfl hne
          | O =>
            injection hstep with h'; subst h'
            refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushZL_valid 2 hrest, hvR⟩,
              5, by omega, ?_, ?_, ?_⟩
            · let htail := encGuardedHalf specL (match d2 with | 0 => r2 | k + 1 => (.O, k) :: r2)
              have hsrc : encGuardedHalf specL ((.Z, 0) :: (.O, d2) :: r2) = (0 : Fin 2) >> ((1 : Fin 2) >> htail) := by
                cases d2 with
              | zero => rw [encL_cons, encL_cons]; rfl
                | succ k => rw [encL_cons, encL_cons]; dsimp only [htail]; rw [encL_cons]; rfl
              have hdst : encGuardedHalf specL (pushZL 2 ((.O, d2) :: r2)) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> htail)) := by
                rw [encL_pushZL]
                cases d2 with
              | zero => rw [encL_cons]; rfl
                | succ k => rw [encL_cons]; dsimp only [htail]; rw [encL_cons]; rfl
              have h := (reach_D0_01 htail (encGuardedHalf specR R)).1
              rw [evalStackCfg, hsrc, hdst]; exact h
            · let htail := encGuardedHalf specL (match d2 with | 0 => r2 | k + 1 => (.O, k) :: r2)
              have hsrc : encGuardedHalf specL ((.Z, 0) :: (.O, d2) :: r2) = (0 : Fin 2) >> ((1 : Fin 2) >> htail) := by
                cases d2 with
              | zero => rw [encL_cons, encL_cons]; rfl
                | succ k => rw [encL_cons, encL_cons]; dsimp only [htail]; rw [encL_cons]; rfl
              rw [hsrc]; exact (reach_D0_01 htail (encGuardedHalf specR R)).2
            · have hpush : pushZL 2 ((.O, d2) :: r2) = (.Z, 1) :: (.O, d2) :: r2 := rfl
              refine ⟨by omega, 1, 2, 0, 0, false, false,
                hpush.symm ▸ hu_prefix_eq specL [(.Z, 0)] [(.Z, 1)] ((.O, d2) :: r2)
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                hu_id specR R,
                by omega, by omega, by simp,
                fun _ => ⟨Or.inr (by rw [hpush]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, gsEffCushionLen, modePfxL, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]), rfl⟩,
                (fun h => by cases h), (fun h => by cases h)⟩
          | WL =>
            injection hstep with h'; subst h'
            have hL0eq : (popL1 (popL1 ((.WL, d2) :: r2)).2).2 =
                (.Z, 0) :: pushOL 1 (match d2 with | 0 => r2 | k + 1 => (.WL, k) :: r2) := by
              cases d2 with
              | zero =>
                cases r2 with
                | nil => rfl
                | cons g r3 => rcases g with ⟨tg, dg⟩; cases tg <;> rfl
              | succ k => rfl
            have hL3 : validL (pushOL 3 (popL1 (popL1 ((.WL, d2) :: r2)).2).2) :=
              pushOL_valid 3 (popL1_valid (popL1_valid hrest))
            have h12 : (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 0) :: (.WL, d2) :: r2)) (encGuardedHalf specR R)) [target_tm]⊢^{12}
                mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 (popL1 (popL1 ((.WL, d2) :: r2)).2).2)) (encGuardedHalf specR R) := by
              have hsrc : encGuardedHalf specL ((.Z, 0) :: (.WL, d2) :: r2) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL (popL1 (popL1 ((.WL, d2) :: r2)).2).2)) := by
                rw [hL0eq]
                cases d2 with
              | zero => rw [encL_cons, encL_cons, encL_cons, encL_pushOL]; rfl
                | succ k => rw [encL_cons, encL_cons, encL_cons, encL_pushOL, encL_cons]; rfl
              rw [hsrc, encL_pushOL]
              exact (reach_D0_000 (encGuardedHalf specL (popL1 (popL1 ((.WL, d2) :: r2)).2).2) (encGuardedHalf specR R)).1
            have hbl : guardedStackBitLen specL ((.Z, 0) :: (.WL, d2) :: r2) =
                guardedStackBitLen specL (pushOL 3 (popL1 (popL1 ((.WL, d2) :: r2)).2).2) := by
              rw [bitLen_pushOL_eq, hL0eq]
              cases d2 with
              | zero =>
                rw [show guardedStackBitLen specL ((.Z, 0) :: pushOL 1 r2) = 1 + guardedStackBitLen specL (pushOL 1 r2) from by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], bitLen_pushOL_eq]
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              | succ k =>
                rw [show guardedStackBitLen specL ((.Z, 0) :: pushOL 1 ((.WL, k) :: r2)) = 1 + guardedStackBitLen specL (pushOL 1 ((.WL, k) :: r2)) from by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], bitLen_pushOL_eq]
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            exact finishD0_via_A0 3 hL3 hvR h12 hbl (fun dL hdL => by
              rw [pushOL_add_aux, hL0eq]
              cases d2 with
              | zero =>
                cases r2 with
                | nil =>
                  exact ⟨5, dL + 5, false, by omega, by omega,
                    hu_prefix_nil specL [(.Z, 0), (.WL, 0)] [(.O, dL + 2), (.Z, 0), (.O, 0)]
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
                | cons g r3 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | O =>
                    exact ⟨5, dL + 5, false, by omega, by omega,
                      Or.inr ⟨[(.Z, 0), (.WL, 0)], [(.O, dL + 2), (.Z, 0)], .O, dg, dg + 1, r3, rfl,
                        by simp [pushOL, Nat.add_comm], by simp [specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                        by simp [show ¬ (dg + 1 < dg) by omega]⟩⟩
                  | Z | WL =>
                    exact ⟨5, dL + 5, false, by omega, by omega,
                      hu_prefix_eq specL [(.Z, 0), (.WL, 0)] [(.O, dL + 2), (.Z, 0), (.O, 0)] ((_, dg) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
              | succ d2' =>
                refine ⟨5, dL + 5, decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1), by omega, by omega,
                  Or.inr ⟨[(.Z, 0)], [(.O, dL + 2), (.Z, 0), (.O, 0)], .WL, d2' + 1, d2', r2, rfl,
                    by simp [pushOL], by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)
      | succ d1 => cases d1 with
        | zero =>
          cases rest with
          | nil => exact absurd rfl (validL_singleton_ne_Z hvL)
          | cons f2 r2 =>
            rcases f2 with ⟨t2, d2⟩
            rcases validL_cons_head hvL with ⟨hne, _, hrest⟩
            cases t2 with
            | Z => exact absurd rfl hne
            | O =>
              injection hstep with h'; subst h'
              have h3eq : ∀ L3 : List (TokL × ℕ),
                  encGuardedHalf specL ((.Z, 1) :: (.O, d2) :: r2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L3)) →
                  (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 1) :: (.O, d2) :: r2)) (encGuardedHalf specR R)) [target_tm]⊢^{3}
                    mkCfgLB 0 1 (encGuardedHalf specL L3) (encGuardedHalf specR (pushOR 3 R)) := by
                intro L3 hL
                rw [hL, encR_pushOR]
                exact (reach_D0_001 (encGuardedHalf specL L3) (encGuardedHalf specR R)).1
              cases d2 with
              | zero =>
                have hr2v : validL r2 := by
                  cases r2 with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head hrest).2.2
                have hnoO : ∀ d' r', r2 ≠ (.O, d') :: r' := by
                  intro d' r' heq; subst heq; exact (validL_cons_head hrest).1 rfl
                have hsw : sweepA1OInto r2 (pushOR 3 R) false = ⟨.mA1, r2, pushOR 3 R⟩ := by
                  cases r2 with
                  | nil => rfl
                  | cons f3 r3 =>
                    rcases f3 with ⟨t3, d3⟩
                    cases t3 with
                    | O => exact absurd rfl (hnoO d3 r3)
                    | Z | WL => rfl
                rw [hsw]
                have hsrc : encGuardedHalf specL ((.Z, 1) :: (.O, 0) :: r2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL r2)) := by
                  rw [encL_cons, encL_cons]; rfl
                refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hr2v, pushOR_valid 3 hvR⟩,
                  3, by omega, h3eq r2 hsrc, ?_, ?_⟩
                · rw [hsrc]; exact (reach_D0_001 (encGuardedHalf specL r2) (encGuardedHalf specR R)).2
                · exact ⟨by omega, 3, 0, 0, 3, false, false,
                    hu_prefix_eq specL [(.Z, 1), (.O, 0)] [] r2
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
                    hu_pushOR 3 R,
                    by omega, by omega, by simp, (fun h => by cases h),
                    (fun h => by cases h), (fun h => by cases h)⟩
              | succ d2' =>
                cases d2' with
                | zero =>
                  have hvL3 : validL ((.O, 0) :: r2) := by
                    cases r2 with
                    | nil => exact ⟨rfl, rfl⟩
                    | cons g r3 => rcases g with ⟨tg, dg⟩; exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
                  have hsw : sweepA1OInto ((.O, 0) :: r2) (pushOR 3 R) false = ⟨.mA1, (.O, 0) :: r2, pushOR 3 R⟩ := rfl
                  have hsrc : encGuardedHalf specL ((.Z, 1) :: (.O, 1) :: r2) =
                      (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.O, 0) :: r2))) := by
                    rw [encL_cons, encL_cons, encL_cons]; rfl
                  refine ⟨by simpa [hsw] using (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hvL3, pushOR_valid 3 hvR⟩,
                    3, by omega, by simpa [evalStackCfg, hsw] using h3eq ((.O, 0) :: r2) hsrc, ?_, ?_⟩
                  · rw [hsrc]; exact (reach_D0_001 (encGuardedHalf specL ((.O, 0) :: r2)) (encGuardedHalf specR R)).2
                  · exact ⟨by omega, 4, 1, 0, 3, false, false,
                      Or.inl ⟨[(.Z, 1), (.O, 1)], [(.O, 0)], r2, rfl, rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                      hu_pushOR 3 R, by omega, by omega, by simp, (fun h => by cases h),
                      (fun h => by cases h), (fun h => by cases h)⟩
                | succ ok =>
                  have hvL3 : validL ((.O, ok + 1) :: r2) := by
                    cases r2 with
                    | nil => exact ⟨rfl, rfl⟩
                    | cons g r3 => rcases g with ⟨tg, dg⟩; exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
                  rcases sweepA1OInto_sim ((.O, ok + 1) :: r2) (pushOR 3 R) false hvL3 (pushOR_valid 3 hvR) with
                    ⟨hval', nS, hmsS, hdirS, rdL, wrL, wrR, hhuL, hhuR, hrdL, hwrL, hwrR, _, _⟩
                  -- compute exact `2 * pairs` via reach_A1_11 for clean budget inequality `ok + 5 ≤ 3 + 2 * pairs + 16`!
                  set cnt := ok + 2
                  set pairs := cnt / 2
                  have hp1 : 1 ≤ pairs := by omega
                  have hswdef : sweepA1OInto ((.O, ok + 1) :: r2) (pushOR 3 R) false =
                      ⟨.mA1z, (if cnt % 2 = 0 then r2 else (.O, 0) :: r2),
                        pushWR (pairs - 1) (pushOR 1 (pushOR 3 R))⟩ := by
                    simp only [sweepA1OInto, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> rfl
                  have hsrc : encGuardedHalf specL ((.Z, 1) :: (.O, ok + 2) :: r2) =
                      (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.O, ok + 1) :: r2))) := by
                    rw [encL_cons, encL_cons, encL_cons]; rfl
                  have hR4 : pushOR 1 (pushOR 3 R) = pushOR 4 R := by
                    cases R with | nil => rfl | cons g r3 => rcases g with ⟨tg, dg⟩; cases tg <;> rfl
                  have hms3 := h3eq ((.O, ok + 1) :: r2) hsrc
                  have hdir3 := hdirS rfl
                  have hmsS' : (mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok + 1) :: r2)) (encGuardedHalf specR (pushOR 3 R)))
                      [target_tm]⊢^{2 * pairs} evalStackCfg (sweepA1OInto ((.O, ok + 1) :: r2) (pushOR 3 R) false) := by
                    have hA := reach_A1_11 pairs (encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2)) (encGuardedHalf specR (pushOR 3 R))
                    have hLsrc : onesBits (2 * pairs) +> encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2) =
                        encGuardedHalf specL ((.O, ok + 1) :: r2) := by
                      split_ifs with he
                      · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = ok + 2 by omega]
                      · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                        change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL r2) = _
                        rw [← lbAppend_append, ← list_pow_add]
                        exact congrArg (fun u => onesBits u +> encGuardedHalf specL r2) (by dsimp only [pairs, cnt] at he ⊢; omega)
                    have hRdst : (([0, 1] : List (Fin 2)) ^ pairs) +> encGuardedHalf specR (pushOR 3 R) =
                        (0 : Fin 2) >> encGuardedHalf specR (pushWR (pairs - 1) (pushOR 1 (pushOR 3 R))) := by
                      have hp : pairs = (pairs - 1) + 1 := by omega
                      conv_lhs => rw [hp]
                      rw [rep01_eq_z_wr, encR_pushWR]
                      conv_rhs => rw [encR_pushOR]
                      dsimp only [wrBits]; rfl
                    have hres := hA
                    rw [hLsrc, hRdst] at hres
                    rw [hswdef]; exact hres
                  refine ⟨hval', 3 + 2 * pairs, by omega, ms_trans hms3 hmsS', ?_, ?_⟩
                  · have hm : (if modeIsRight (sweepA1OInto ((.O, ok + 1) :: r2) (pushOR 3 R) false).mode then Dir.right else Dir.left) = Dir.left := by
                      rw [hswdef]; rfl
                    rw [hm]
                    have hd := reach_A1_11_dir (pairs - 1) (encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2)) (encGuardedHalf specR (pushOR 3 R))
                    have hLsrc : onesBits (2 * (pairs - 1 + 1)) +> encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2) =
                        encGuardedHalf specL ((.O, ok + 1) :: r2) := by
                      rw [show 2 * (pairs - 1 + 1) = 2 * pairs by omega]
                      split_ifs with he
                      · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = ok + 2 by omega]
                      · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                        change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL r2) = _
                        rw [← lbAppend_append, ← list_pow_add]
                        exact congrArg (fun u => onesBits u +> encGuardedHalf specL r2) (by dsimp only [pairs, cnt] at he ⊢; omega)
                    rw [hLsrc, show 2 * (pairs - 1 + 1) = 2 * pairs by omega] at hd
                    exact gsDir_trans (by omega) hms3 hd
                  · have hhuL' : HalfUpdate specL ((.Z, 1) :: (.O, ok + 2) :: r2)
                        (if cnt % 2 = 0 then r2 else (.O, 0) :: r2) (ok + 5) (if cnt % 2 = 0 then 0 else 1) false :=
                      Or.inl ⟨[(.Z, 1), (.O, ok + 2)], (if cnt % 2 = 0 then [] else [(.O, 0)]), r2, rfl,
                        by split_ifs <;> rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                        by split_ifs <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
                    have hhuR' : HalfUpdate specR R (pushWR (pairs - 1) (pushOR 4 R)) 0 (2 * (pairs - 1) + 4) false := by
                      cases R with
                      | nil =>
                        refine Or.inl ⟨[], pushWR (pairs - 1) [(.O, 3)], [], rfl, (List.append_nil _).symm, rfl, ?_, rfl⟩
                        have hlen := (bitLen_pushWR_ge (pairs - 1) [(.O, 3)]).2.2 (by simp)
                        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hlen ⊢; omega
                      | cons g r3 =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | O => exact Or.inr ⟨[], (match pairs - 1 with | 0 => [] | k + 1 => [(.WR, k)]),
                            .O, dg, dg + 4, r3, rfl,
                            by cases hp : pairs - 1 <;> rfl, by simp [specR],
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                            by cases hp : pairs - 1 <;> (simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega),
                            by simp [show ¬ (dg + 4 < dg) by omega]⟩
                        | WR => exact Or.inl ⟨[], pushWR (pairs - 1) [(.O, 3)], (.WR, dg) :: r3, rfl,
                            by cases hp : pairs - 1 <;> rfl, rfl,
                            by cases hp : pairs - 1 <;> (simp [pushWR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega), rfl⟩
                    rw [hswdef, hR4]
                    exact ⟨by omega, ok + 5, (if cnt % 2 = 0 then 0 else 1), 0, 2 * (pairs - 1) + 4, false, false,
                      hhuL', hhuR', by omega, by split_ifs <;> omega,
                      by simp, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
            | WL =>
              injection hstep with h'; subst h'
              have hL0eq : (popL1 ((.WL, d2) :: r2)).2 =
                  (.Z, 1) :: pushOL 1 (match d2 with | 0 => r2 | k + 1 => (.WL, k) :: r2) := by
                cases d2 with
              | zero =>
                  cases r2 with
                  | nil => rfl
                  | cons g r3 => rcases g with ⟨tg, dg⟩; cases tg <;> rfl
                | succ k => rfl
              have hL3 := pushOL_valid 3 (popL1_valid hrest)
              have h12 : (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 1) :: (.WL, d2) :: r2)) (encGuardedHalf specR R)) [target_tm]⊢^{12}
                  mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 (popL1 ((.WL, d2) :: r2)).2)) (encGuardedHalf specR R) := by
                have hsrc : encGuardedHalf specL ((.Z, 1) :: (.WL, d2) :: r2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL (popL1 ((.WL, d2) :: r2)).2)) := by
                  rw [hL0eq]
                  cases d2 with
              | zero => rw [encL_cons, encL_cons, encL_cons, encL_pushOL]; rfl
                  | succ k => rw [encL_cons, encL_cons, encL_cons, encL_pushOL, encL_cons]; rfl
                rw [hsrc, encL_pushOL]
                exact (reach_D0_000 (encGuardedHalf specL (popL1 ((.WL, d2) :: r2)).2) (encGuardedHalf specR R)).1
              have hbl : guardedStackBitLen specL ((.Z, 1) :: (.WL, d2) :: r2) =
                  guardedStackBitLen specL (pushOL 3 (popL1 ((.WL, d2) :: r2)).2) := by
                rw [bitLen_pushOL_eq, hL0eq]
                cases d2 with
              | zero =>
                  rw [show guardedStackBitLen specL ((.Z, 1) :: pushOL 1 r2) = 2 + guardedStackBitLen specL (pushOL 1 r2) from by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], bitLen_pushOL_eq]
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                | succ k =>
                  rw [show guardedStackBitLen specL ((.Z, 1) :: pushOL 1 ((.WL, k) :: r2)) = 2 + guardedStackBitLen specL (pushOL 1 ((.WL, k) :: r2)) from by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], bitLen_pushOL_eq]
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              exact finishD0_via_A0 3 hL3 hvR h12 hbl (fun dL hdL => by
                rw [pushOL_add_aux, hL0eq]
                cases d2 with
              | zero =>
                  cases r2 with
                  | nil =>
                    exact ⟨6, dL + 6, false, by omega, by omega,
                      hu_prefix_nil specL [(.Z, 1), (.WL, 0)] [(.O, dL + 2), (.Z, 1), (.O, 0)]
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
                  | cons g r3 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | O =>
                      exact ⟨6, dL + 6, false, by omega, by omega,
                        Or.inr ⟨[(.Z, 1), (.WL, 0)], [(.O, dL + 2), (.Z, 1)], .O, dg, dg + 1, r3, rfl,
                          by simp [pushOL], by simp [specL],
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                          by simp [show ¬ (dg + 1 < dg) by omega]⟩⟩
                    | Z | WL =>
                      exact ⟨6, dL + 6, false, by omega, by omega,
                        hu_prefix_eq specL [(.Z, 1), (.WL, 0)] [(.O, dL + 2), (.Z, 1), (.O, 0)] ((_, dg) :: r3)
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
                | succ d2' =>
                  refine ⟨6, dL + 6, decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1), by omega, by omega,
                    Or.inr ⟨[(.Z, 1)], [(.O, dL + 2), (.Z, 1), (.O, 0)], .WL, d2' + 1, d2', r2, rfl,
                      by simp [pushOL], by simp [specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)
        | succ d2 =>
          cases d2 with
          | zero =>
            injection hstep with h'; subst h'
            have hrest : validL rest := by
              cases rest with | nil => exact absurd rfl (validL_singleton_ne_Z hvL) | cons _ _ => exact (validL_cons_head hvL).2.2
            have h12 : (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 2) :: rest)) (encGuardedHalf specR R)) [target_tm]⊢^{12}
                mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 rest)) (encGuardedHalf specR R) := by
              rw [encL_cons, encL_pushOL]; exact (reach_D0_000 (encGuardedHalf specL rest) (encGuardedHalf specR R)).1
            have hbl : guardedStackBitLen specL ((.Z, 2) :: rest) = guardedStackBitLen specL (pushOL 3 rest) := by
              rw [bitLen_pushOL_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
            exact finishD0_via_A0 3 (pushOL_valid 3 hrest) hvR h12 hbl (fun dL hdL => by
              rw [pushOL_add_aux]
              cases rest with
              | nil => exact ⟨3, dL + 3, false, by omega, by omega,
                  hu_prefix_nil specL [(.Z, 2)] [(.O, dL + 2)]
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
              | cons g r3 =>
                rcases g with ⟨tg, dg⟩
                cases tg with
                | O => exact ⟨3, dL + 3, false, by omega, by omega,
                    Or.inr ⟨[(.Z, 2)], [], .O, dg, dg + dL + 3, r3, rfl,
                      by (have heq : dL + 3 = (dL + 2) + 1 := by omega
                          rw [heq]; dsimp only [pushOL]; congr 2), by simp [specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                      by simp [show ¬ (dg + dL + 3 < dg) by omega]⟩⟩
                | Z | WL => exact ⟨3, dL + 3, false, by omega, by omega,
                    hu_prefix_eq specL [(.Z, 2)] [(.O, dL + 2)] ((_, dg) :: r3)
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩)
          | succ d3 =>
            injection hstep with h'; subst h'
            have hsub : validL ((.Z, d3) :: rest) := by
              cases rest with
              | nil => exact absurd rfl (validL_singleton_ne_Z hvL)
              | cons _ _ =>
                rcases validL_cons_head hvL with ⟨hne, hno, ht⟩
                exact validL_mk_cons hne (fun ⟨h1, h2, hd⟩ => hno ⟨h1, h2, by omega⟩) ht
            have h12 : (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, d3 + 3) :: rest)) (encGuardedHalf specR R)) [target_tm]⊢^{12}
                mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 ((.Z, d3) :: rest))) (encGuardedHalf specR R) := by
              have hsrc : encGuardedHalf specL ((.Z, d3 + 3) :: rest) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.Z, d3) :: rest))) := by
                rw [encL_cons, encL_cons]; dsimp only [specL]
                rw [show d3 + 3 + 1 = 3 + (d3 + 1) by omega, list_pow_add, lbAppend_append]; rfl
              rw [hsrc, encL_pushOL]; exact (reach_D0_000 (encGuardedHalf specL ((.Z, d3) :: rest)) (encGuardedHalf specR R)).1
            have hbl : guardedStackBitLen specL ((.Z, d3 + 3) :: rest) =
                guardedStackBitLen specL (pushOL 3 ((.Z, d3) :: rest)) := by
              rw [bitLen_pushOL_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            exact finishD0_via_A0 3 (pushOL_valid 3 hsub) hvR h12 hbl (fun dL hdL => by
              rw [pushOL_add_aux]
              exact ⟨3, dL + 3, decide (d3 < d3 + 3 ∧ 2 ≤ d3 + 3), by omega, by omega,
                Or.inr ⟨[], [(.O, dL + 2)], .Z, d3 + 3, d3, rest, rfl,
                  by simp [pushOL], by simp [specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)
    | WL =>
      cases d with
      | zero =>
        injection hstep with h'; subst h'
        have hrest : validL rest := by
          cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validL_cons_head hvL).2.2
        have h12 : (mkCfgLB 3 0 (encGuardedHalf specL ((.WL, 0) :: rest)) (encGuardedHalf specR R)) [target_tm]⊢^{12}
            mkCfgLB 0 0 (encGuardedHalf specL (pushOL 4 rest)) (encGuardedHalf specR R) := by
          rw [encL_cons, encL_pushOL]
          simpa [specL, list_pow_one, list_pow_succ, list_pow_zero] using
            (reach_D0_000 ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)).1
        have hbl : guardedStackBitLen specL ((.WL, 0) :: rest) = guardedStackBitLen specL (pushOL 4 rest) := by
          rw [bitLen_pushOL_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
        exact finishD0_via_A0 4 (pushOL_valid 4 hrest) hvR h12 hbl (fun dL hdL => by
          rw [pushOL_add_aux]
          cases rest with
          | nil => exact ⟨4, dL + 4, false, by omega, by omega,
              hu_prefix_nil specL [(.WL, 0)] [(.O, dL + 3)]
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
          | cons g r3 =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | O => exact ⟨4, dL + 4, false, by omega, by omega,
                Or.inr ⟨[(.WL, 0)], [], .O, dg, dg + dL + 4, r3, rfl,
                  by rw [show dL + 4 = (dL + 3) + 1 by omega]; dsimp only [pushOL, List.nil_append]; congr 2,
                  by simp [specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                  by simp [show ¬ (dg + dL + 4 < dg) by omega]⟩⟩
            | Z | WL => exact ⟨4, dL + 4, false, by omega, by omega,
                hu_prefix_eq specL [(.WL, 0)] [(.O, dL + 3)] ((_, dg) :: r3)
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩)
      | succ k =>
        injection hstep with h'; subst h'
        have hsub : validL ((.WL, k) :: rest) := by
          cases rest with
          | nil => exact ⟨rfl, rfl⟩
          | cons g r3 => rcases g with ⟨tg, dg⟩; exact validL_mk_cons (validL_cons_head hvL).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hvL).2.2
        have h12 : (mkCfgLB 3 0 (encGuardedHalf specL ((.WL, k + 1) :: rest)) (encGuardedHalf specR R)) [target_tm]⊢^{12}
            mkCfgLB 0 0 (encGuardedHalf specL (pushOL 4 ((.WL, k) :: rest))) (encGuardedHalf specR R) := by
          have hsrc : encGuardedHalf specL ((.WL, k + 1) :: rest) =
              (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.WL, k) :: rest)))) := by
            rw [encL_cons, encL_cons]; rfl
          rw [hsrc, encL_pushOL]
          simpa [list_pow_succ, list_pow_zero] using
            (reach_D0_000 ((1 : Fin 2) >> encGuardedHalf specL ((.WL, k) :: rest)) (encGuardedHalf specR R)).1
        have hbl : guardedStackBitLen specL ((.WL, k + 1) :: rest) =
            guardedStackBitLen specL (pushOL 4 ((.WL, k) :: rest)) := by
          rw [bitLen_pushOL_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
        exact finishD0_via_A0 4 (pushOL_valid 4 hsub) hvR h12 hbl (fun dL hdL => by
          rw [pushOL_add_aux]
          exact ⟨4, dL + 4, decide (k < k + 1 ∧ 2 ≤ k + 1), by omega, by omega,
            Or.inr ⟨[], [(.O, dL + 3)], .WL, k + 1, k, rest, rfl,
              by simp [pushOL], by simp [specL],
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL],
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)

private theorem validL_Z_pushOL1 (d : ℕ) (hd : d ≤ 1) {L : List (TokL × ℕ)} (h : validL L) :
    validL ((.Z, d) :: pushOL 1 L) := by
  cases L with
  | nil => exact validL_mk_cons (by decide) (fun ⟨_, _, h2⟩ => by omega) ⟨rfl, rfl⟩
  | cons f rest =>
    rcases f with ⟨t, k⟩
    cases t <;> exact validL_mk_cons (by decide) (fun ⟨_, _, h2⟩ => by omega) (pushOL_valid 1 h)

private theorem sweepA1OInto_false_of_O_succ_ne (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (h : ∀ d r, L ≠ (.O, d + 1) :: r) :
    sweepA1OInto L R false = ⟨.mA1, L, R⟩ := by
  cases L with
  | nil => rfl
  | cons f r =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z | WL => rfl
    | O => cases d with | zero => rfl | succ d' => exact absurd rfl (h d' r)

private theorem validR_WR_head_O {d : ℕ} {rest : List (TokR × ℕ)} (h : validR ((.WR, d) :: rest)) :
    ∃ dr r2, rest = (.O, dr) :: r2 ∧ validR rest := by
  cases rest with
  | nil => exact absurd (validR_singleton_eq_O h) (by decide)
  | cons f r2 =>
    rcases f with ⟨t, dr⟩
    cases t with
    | O => exact ⟨dr, r2, rfl, (validR_cons_head h).2⟩
    | WR => exact absurd rfl (validR_cons_head h).1

private theorem validR_WR_count {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.WR, d) :: rest)) (d' : ℕ) : validR ((.WR, d') :: rest) := by
  rcases validR_WR_head_O h with ⟨dr, r2, hrest, hv⟩
  subst hrest
  exact validR_mk_cons (by decide) hv

private theorem validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)} (h : validL (f :: rest)) :
    validL rest := by
  cases rest with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => exact (validL_cons_head h).2.2

private theorem validL_Z_tail_ne_nil {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.Z, d) :: rest)) : rest ≠ [] := by
  intro hnil; subst hnil; exact validL_singleton_ne_Z h rfl

private theorem validL_WL_dec {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.WL, d + 1) :: rest)) : validL ((.WL, d) :: rest) := by
  cases rest with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ =>
    rcases validL_cons_head h with ⟨hne, _, hrest⟩
    exact validL_mk_cons hne (fun ⟨hc, _⟩ => by cases hc) hrest

private theorem hu_pushWR_pushOR (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushWR 1 (pushOR 1 R)) 0 3 false := by
  cases R with
  | nil => exact Or.inl ⟨[], [(.WR, 0), (.O, 0)], [], rfl, rfl, rfl,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => exact Or.inr ⟨[], [(.WR, 0)], .O, d, d + 1, rest, rfl, rfl, by simp [specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
        by simp [show ¬ (d + 1 < d) by omega]⟩
    | WR => exact Or.inl ⟨[], [(.WR, 0), (.O, 0)], (.WR, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩

private theorem hu_pushWR_pushWR (R : List (TokR × ℕ)) (hRne : R ≠ []) :
    HalfUpdate specR R (pushWR 1 (pushWR 1 R)) 0 4 false := by
  cases R with
  | nil => exact absurd rfl hRne
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => exact Or.inl ⟨[], [(.WR, 1)], (.O, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
    | WR => exact Or.inr ⟨[], [], .WR, d, d + 2, rest, rfl, rfl, by simp [specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
        by simp [show ¬ (d + 2 < d) by omega]⟩

private theorem hu_pushWR1_ne (R : List (TokR × ℕ)) (hRne : R ≠ []) :
    HalfUpdate specR R (pushWR 1 R) 0 2 false := by
  cases R with
  | nil => exact absurd rfl hRne
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => exact Or.inl ⟨[], [(.WR, 0)], (.O, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
    | WR => exact Or.inr ⟨[], [], .WR, d, d + 1, rest, rfl, rfl, by simp [specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
        by simp [show ¬ (d + 1 < d) by omega]⟩

private theorem hu_R_cons_WR0 {tailR R' : List (TokR × ℕ)} {rdR wrR : ℕ} {peelR : Bool}
    (h : HalfUpdate specR tailR R' rdR wrR peelR) :
    HalfUpdate specR ((.WR, 0) :: tailR) R' (rdR + 2) wrR peelR := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨(.WR, 0) :: u, v, rest, congrArg ((.WR, 0) :: ·) h1, h2,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, hrd]; omega, hwr, hp⟩
  · exact Or.inr ⟨(.WR, 0) :: u, v, t, d, d', rest, congrArg ((.WR, 0) :: ·) h1, h2, hst,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, hrd]; omega, hwr, hp⟩

private theorem hu_R_inc_WR0 {rest R' : List (TokR × ℕ)} {rdR wrR : ℕ} {peelR : Bool}
    (h : HalfUpdate specR ((.WR, 0) :: rest) R' rdR wrR peelR) :
    ∃ rdR' wrR', rdR' ≤ rdR + 2 ∧ wrR' ≤ wrR ∧
      HalfUpdate specR ((.WR, 1) :: rest) R' rdR' wrR' peelR := by
  rcases h with ⟨u, v, r, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', r, h1, h2, hst, hrd, hwr, hp⟩
  · cases u with
    | nil =>
      rw [List.nil_append] at h1; subst h1
      refine ⟨2, wrR, by omega, by omega,
        Or.inr ⟨[], v, .WR, 1, 0, rest, rfl, h2, by simp [specR],
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, hwr], by simp [hp]⟩⟩
    | cons f u' =>
      injection h1 with hf hr; subst hf
      refine ⟨rdR + 2, wrR, by omega, by omega,
        Or.inl ⟨(.WR, 1) :: u', v, r, congrArg ((.WR, 1) :: ·) hr, h2,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hrd ⊢; omega, hwr, hp⟩⟩
  · cases u with
    | nil =>
      rw [List.nil_append] at h1; injection h1 with hf hr; injection hf with ht hd; subst ht hd hr
      cases d' with
      | zero =>
        refine ⟨2, wrR, by omega, by omega,
          Or.inr ⟨[], v, .WR, 1, 0, rest, rfl, h2, hst,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] at hwr ⊢; omega, by simp [hp]⟩⟩
      | succ d'' =>
        refine ⟨0, wrR - 2, by omega, by omega,
          Or.inr ⟨[], v, .WR, 1, d'' + 1, rest, rfl, h2, hst,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] at hwr ⊢; omega, by simp [hp]⟩⟩
    | cons f u' =>
      injection h1 with hf hr; subst hf
      refine ⟨rdR + 2, wrR, by omega, by omega,
        Or.inr ⟨(.WR, 1) :: u', v, t, d, d', r, congrArg ((.WR, 1) :: ·) hr, h2, hst,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hrd ⊢; omega, hwr, hp⟩⟩

private theorem pushZL2_pushOL1 (L : List (TokL × ℕ)) :
    pushZL 2 (pushOL 1 L) = (.Z, 1) :: pushOL 1 L := by
  cases L with
  | nil => rfl
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem popL1_pushZL2_pushOL1 (L : List (TokL × ℕ)) :
    (popL1 (pushZL 2 (pushOL 1 L))).2 = (.Z, 0) :: pushOL 1 L := by
  rw [pushZL2_pushOL1]; rfl

private theorem finishD0_via_A0_wr
    {L L0 : List (TokL × ℕ)} {R0 tailR : List (TokR × ℕ)}
    (cL0 : ℕ) (hvL0 : validL (pushOL cL0 L0)) (hvTail : validR tailR)
    (htail_r : modeIsRight (finishA0Step (pushOL cL0 L0) tailR).mode = true)
    (hshiftR : ∀ {R' rdR wrR peelR}, HalfUpdate specR tailR R' rdR wrR peelR →
      ∃ rdR' wrR', rdR' ≤ rdR + 2 ∧ wrR' ≤ wrR ∧ HalfUpdate specR R0 R' rdR' wrR' peelR)
    (h13 : ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) [target_tm]⊢^{13}
      mkCfgLB 0 0 (encGuardedHalf specL (pushOL cL0 L0)) (encGuardedHalf specR tailR))
    (hbl_lt : guardedStackBitLen specL L < guardedStackBitLen specL (pushOL cL0 L0))
    (hhuL : ∀ (dL : ℕ), 1 ≤ dL →
      ∃ rdL wrL peelL, rdL ≤ 12 ∧ wrL ≤ dL + 12 ∧
        HalfUpdate specL L (pushOL dL (pushOL cL0 L0)) rdL wrL peelL) :
    let s' := finishA0Step (pushOL cL0 L0) tailR
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        0 0
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R0 s'.R n ∧
      (true = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) n Dir.left) ∧
      (true = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) n Dir.right) ∧
      (((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) [target_tm]⊢^{n} evalStackCfg s') := by
  rcases finishA0Step_sim (pushOL cL0 L0) tailR hvL0 hvTail with
    ⟨hval', nA, hnA, hmsA, _, rdR, wrR, peelR, hhuR, dL, hLout, hdL1, hdLn, hrdR, hwrR, _, hRmon, _⟩
  rcases hhuL dL hdL1 with ⟨rdL, wrL, peelL, hrdL, hwrL, hhuL'⟩
  rcases hshiftR hhuR with ⟨rdR', wrR', hrdR', hwrR', hhuR'⟩
  have hpeelR0 : peelR = false := hRmon htail_r
  have hLgt : guardedStackBitLen specL L <
      gsEffCushionLen specL (modePfxL (finishA0Step (pushOL cL0 L0) tailR).mode)
        (finishA0Step (pushOL cL0 L0) tailR).L +
      guardedStackBitLen specL (finishA0Step (pushOL cL0 L0) tailR).L := by
    rw [hLout, bitLen_pushOL_eq]; omega
  refine ⟨hval', 13 + nA, ?_,
    (fun _ hfl => by rw [htail_r] at hfl; cases hfl),
    (fun h => by cases h),
    ms_trans h13 hmsA⟩
  refine ⟨by omega, rdL, wrL, rdR', wrR', peelL, peelR, hLout ▸ hhuL', hhuR',
    by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, hng⟩, _⟩; exact hng (by omega)
  · intro _; exact ⟨Or.inr (by omega), hpeelR0⟩
  · intro _; exact Or.inl (by omega)
  · intro hp; rw [hpeelR0] at hp; cases hp

private theorem step_mDR_WR01_sound
    (L : List (TokL × ℕ)) (R0 tailR : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L) (hvTail : validR tailR)
    (htail_r : ∀ X, modeIsRight (finishA0Step X tailR).mode = true)
    (hshiftR : ∀ {R' rdR wrR peelR}, HalfUpdate specR tailR R' rdR wrR peelR →
      ∃ rdR' wrR', rdR' ≤ rdR + 2 ∧ wrR' ≤ wrR ∧ HalfUpdate specR R0 R' rdR' wrR' peelR)
    (hstep1 : ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) [target_tm]⊢^{1}
      mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 L)) (encGuardedHalf specR tailR))
    (hstep : finishD0Step (pushZL 1 L) tailR = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        0 0
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R0 s'.R n ∧
      (true = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) n Dir.left) ∧
      (true = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) n Dir.right) ∧
      (((encGuardedHalf specL L) {{3}}> encGuardedHalf specR R0) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
    change finishD0Step [] tailR = some s' at hstep
    injection hstep with h'; subst h'
    rcases hshiftR (hu_id specR tailR) with ⟨rdR', wrR', hrdR', hwrR', hhuR'⟩
    refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), ⟨rfl, rfl⟩, hvTail⟩, 13,
      ⟨by omega, 0, 3, rdR', wrR', false, false,
        hu_prefix_nil specL [] [(.O, 2)] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
        hhuR', by omega, by omega, by simp,
        fun _ => ⟨Or.inr (by dsimp only [gsEffCushionLen, modePfxL]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega), rfl⟩,
        (fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ h => by cases h), (fun h => by cases h), ?_⟩
    have h12 := (reach_D0_000 default (encGuardedHalf specR tailR)).1
    have h12' : (mkCfgLB 3 0 default (encGuardedHalf specR tailR)) [target_tm]⊢^{12}
        evalStackCfg ⟨.mA0, [(.O, 2)], tailR⟩ := by
      change (mkCfgLB 3 0 default (encGuardedHalf specR tailR)) [target_tm]⊢^{12}
        mkCfgLB 0 0 ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> default))) (encGuardedHalf specR tailR)
      simpa [ListBlank.cons_zero_default] using h12
    exact ms_trans hstep1 (by simpa [pushZL, encL_nil] using h12')
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O =>
      change finishD0Step ((.Z, 0) :: (.O, d) :: rest) tailR = some s' at hstep
      dsimp only [finishD0Step] at hstep
      injection hstep with h'; subst h'
      have hpush2 : pushZL 2 ((.O, d) :: rest) = (.Z, 1) :: (.O, d) :: rest := rfl
      rw [hpush2]
      have hvL' : validL ((.Z, 1) :: (.O, d) :: rest) :=
        validL_mk_cons (by decide) (fun ⟨_, _, hd⟩ => by omega) hvL
      rcases hshiftR (hu_id specR tailR) with ⟨rdR', wrR', hrdR', hwrR', hhuR'⟩
      refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hvL', hvTail⟩, 6,
        ⟨by omega, 0, 2, rdR', wrR', false, false,
          hu_prefix_eq specL [] [(.Z, 1)] ((.O, d) :: rest) rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
          hhuR', by omega, by omega, by simp,
          fun _ => ⟨Or.inr (by dsimp only [gsEffCushionLen, modePfxL]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega), rfl⟩,
          (fun h => by cases h), (fun h => by cases h)⟩,
        (fun _ h => by cases h), (fun h => by cases h), ?_⟩
      have h5 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.O, d) :: rest))) (encGuardedHalf specR tailR))
          [target_tm]⊢^{5} evalStackCfg ⟨.mDR, (.Z, 1) :: (.O, d) :: rest, tailR⟩ := by
        rw [encL_pushZL, list_pow_one]
        have henc : encGuardedHalf specL ((.O, d) :: rest) =
            (1 : Fin 2) >> (onesBits d +> encGuardedHalf specL rest) := by
          rw [encL_cons]; rfl
        have hdst : encGuardedHalf specL ((.Z, 1) :: (.O, d) :: rest) =
            (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (onesBits d +> encGuardedHalf specL rest))) := by
          rw [encL_cons, encL_cons]; rfl
        change (mkCfgLB 3 0 ((0 : Fin 2) >> encGuardedHalf specL ((.O, d) :: rest)) (encGuardedHalf specR tailR))
            [target_tm]⊢^{5} (encGuardedHalf specL ((.Z, 1) :: (.O, d) :: rest) {{3}}> encGuardedHalf specR tailR)
        rw [henc, hdst]
        exact (reach_D0_01 (onesBits d +> encGuardedHalf specL rest) (encGuardedHalf specR tailR)).1
      exact ms_trans hstep1 h5
    | WL =>
      set tail := match d with | 0 => rest | d' + 1 => (.WL, d') :: rest
      have htailL : validL tail := by
        cases d with
        | zero => exact validL_tail hvL
        | succ d' => exact validL_WL_dec hvL
      have hL3 : (popL1 (popL1 ((.WL, d) :: rest)).2).2 = (.Z, 0) :: pushOL 1 tail := by
        cases d with
        | zero => exact popL1_pushZL2_pushOL1 rest
        | succ d' => exact popL1_pushZL2_pushOL1 ((.WL, d') :: rest)
      have hpush : pushZL 1 ((.WL, d) :: rest) = (.Z, 0) :: (.WL, d) :: rest := rfl
      rw [hpush] at hstep
      dsimp only [finishD0Step] at hstep
      injection hstep with h'; subst h'
      rw [hL3]
      have hvL0 : validL (pushOL 3 ((.Z, 0) :: pushOL 1 tail)) := pushOL_valid 3 (validL_Z_pushOL1 0 (by omega) htailL)
      have h12 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.WL, d) :: rest))) (encGuardedHalf specR tailR))
          [target_tm]⊢^{12} mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 ((.Z, 0) :: pushOL 1 tail))) (encGuardedHalf specR tailR) := by
        have hsrc : encGuardedHalf specL (pushZL 1 ((.WL, d) :: rest)) =
            (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail)))) := by
          cases d with
          | zero => rw [encL_pushZL, encL_cons]; rfl
          | succ d' => rw [encL_pushZL, encL_cons, encL_cons]; rfl
        have hdst : encGuardedHalf specL (pushOL 3 ((.Z, 0) :: pushOL 1 tail)) =
            [1, 1, 1] +> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail)) := by
          rw [encL_pushOL, encL_cons, encL_pushOL]; rfl
        rw [hsrc, hdst]
        exact (reach_D0_000 ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail)) (encGuardedHalf specR tailR)).1
      have hbl_tail : guardedStackBitLen specL ((.WL, d) :: rest) = 4 + guardedStackBitLen specL tail := by
        cases d <;> (simp [tail, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
      have hbl_lt : guardedStackBitLen specL ((.WL, d) :: rest) <
          guardedStackBitLen specL (pushOL 3 ((.Z, 0) :: pushOL 1 tail)) := by
        have hstep_bl : guardedStackBitLen specL ((.Z, 0) :: pushOL 1 tail) =
            1 + guardedStackBitLen specL (pushOL 1 tail) := by
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
        rw [bitLen_pushOL_eq, hstep_bl, bitLen_pushOL_eq, hbl_tail]; omega
      exact finishD0_via_A0_wr 3 hvL0 hvTail (htail_r _) hshiftR (ms_trans hstep1 h12) hbl_lt (fun dL hdL => by
        rw [pushOL_add_aux]
        have hdef : pushOL (dL + 3) ((.Z, 0) :: pushOL 1 tail) =
            (.O, dL + 2) :: (.Z, 0) :: pushOL 1 tail := by
          rw [show dL + 3 = (dL + 2) + 1 by omega]; rfl
        rw [hdef]
        cases d with
        | zero =>
          cases rest with
          | nil => exact ⟨4, dL + 5, false, by omega, by omega,
              hu_prefix_nil specL [(.WL, 0)] [(.O, dL + 2), (.Z, 0), (.O, 0)]
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
          | cons g r3 =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | O => exact ⟨4, dL + 5, false, by omega, by omega,
                Or.inr ⟨[(.WL, 0)], [(.O, dL + 2), (.Z, 0)], .O, dg, dg + 1, r3, rfl, rfl,
                  by simp [specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                  by simp [show ¬ (dg + 1 < dg) by omega]⟩⟩
            | Z | WL => exact ⟨4, dL + 5, false, by omega, by omega,
                hu_prefix_eq specL [(.WL, 0)] [(.O, dL + 2), (.Z, 0), (.O, 0)] ((_, dg) :: r3)
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
        | succ d' =>
          exact ⟨4, dL + 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega,
            Or.inr ⟨[], [(.O, dL + 2), (.Z, 0), (.O, 0)], .WL, d' + 1, d', rest, rfl, rfl,
              by simp [specL],
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL],
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)
    | Z =>
      cases rest with
      | nil => exact absurd rfl (validL_Z_tail_ne_nil hvL)
      | cons f2 r2 =>
        rcases f2 with ⟨t2, d2⟩
        rcases validL_cons_head hvL with ⟨hne, hno, hrest⟩
        cases t2 with
        | Z => exact absurd rfl hne
        | O =>
          have hd_le : d ≤ 1 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
          cases d with
          | zero =>
            change finishD0Step ((.Z, 1) :: (.O, d2) :: r2) tailR = some s' at hstep
            dsimp only [finishD0Step] at hstep
            injection hstep with h'; subst h'
            cases d2 with
            | zero =>
              have hsw0 : sweepA1OInto r2 (pushOR 3 tailR) false = ⟨.mA1, r2, pushOR 3 tailR⟩ :=
                sweepA1OInto_false_of_O_succ_ne r2 _ (fun d' r' heq => by
                  subst heq; exact absurd rfl (validL_cons_head hrest).1)
              dsimp only; rw [hsw0]
              have hval' : evalOneSidedValid guardSpec ⟨.mA1, r2, pushOR 3 tailR⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), validL_tail hrest, pushOR_valid 3 hvTail⟩
              rcases hshiftR (hu_pushOR 3 tailR) with ⟨rdR', wrR', hrdR', hwrR', hhuR'⟩
              have h3 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.O, 0) :: r2))) (encGuardedHalf specR tailR))
                  [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL r2) (encGuardedHalf specR (pushOR 3 tailR)) := by
                rw [encL_pushZL, list_pow_one, encL_cons, encL_cons, encR_pushOR]
                exact (reach_D0_001 (encGuardedHalf specL r2) (encGuardedHalf specR tailR)).1
              have h3d := (reach_D0_001 (encGuardedHalf specL r2) (encGuardedHalf specR tailR)).2
              refine ⟨hval', 4,
                ⟨by omega, 2, 0, rdR', wrR', false, false,
                  hu_prefix_eq specL [(.Z, 0), (.O, 0)] [] r2
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
                  hhuR', by omega, by omega, by simp,
                  (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩,
                fun _ _ => gsDir_congr (gsDir_trans (m := 1) (n := 3) (by omega) hstep1 (by
                  change GSFinalStepDir target_tm (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 1) :: (.O, 0) :: r2)) (encGuardedHalf specR tailR)) 3 Dir.left
                  rw [encL_cons, encL_cons]; exact h3d)) (by omega),
                (fun h => by cases h), ms_trans hstep1 h3⟩
            | succ d2' =>
              cases d2' with
              | zero =>
                have hsw0 : sweepA1OInto ((.O, 0) :: r2) (pushOR 3 tailR) false = ⟨.mA1, (.O, 0) :: r2, pushOR 3 tailR⟩ := rfl
                dsimp only; rw [hsw0]
                have hr2 : validL ((.O, 0) :: r2) := by
                  cases r2 with
                  | nil => exact ⟨rfl, rfl⟩
                  | cons g r3 => exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
                have hval' : evalOneSidedValid guardSpec ⟨.mA1, (.O, 0) :: r2, pushOR 3 tailR⟩ = true :=
                  (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hr2, pushOR_valid 3 hvTail⟩
                rcases hshiftR (hu_pushOR 3 tailR) with ⟨rdR', wrR', hrdR', hwrR', hhuR'⟩
                have h3 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.O, 1) :: r2))) (encGuardedHalf specR tailR))
                    [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL ((.O, 0) :: r2)) (encGuardedHalf specR (pushOR 3 tailR)) := by
                  rw [encL_pushZL, list_pow_one, encL_cons, encL_cons, encL_cons, encR_pushOR]
                  exact (reach_D0_001 ((1 : Fin 2) >> encGuardedHalf specL r2) (encGuardedHalf specR tailR)).1
                have h3d := (reach_D0_001 ((1 : Fin 2) >> encGuardedHalf specL r2) (encGuardedHalf specR tailR)).2
                refine ⟨hval', 4,
                  ⟨by omega, 3, 1, rdR', wrR', false, false,
                    hu_prefix_eq specL [(.Z, 0), (.O, 1)] [(.O, 0)] r2
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                    hhuR', by omega, by omega, by simp,
                    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩,
                  fun _ _ => gsDir_congr (gsDir_trans (m := 1) (n := 3) (by omega) hstep1 (by
                    change GSFinalStepDir target_tm (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 1) :: (.O, 1) :: r2)) (encGuardedHalf specR tailR)) 3 Dir.left
                    rw [encL_cons, encL_cons]; exact h3d)) (by omega),
                  (fun h => by cases h), ms_trans hstep1 h3⟩
              | succ ok =>
                have hvL3 : validL ((.O, ok + 1) :: r2) := by
                  cases r2 with
                  | nil => exact ⟨rfl, rfl⟩
                  | cons g r3 => exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
                set cnt := ok + 2
                set pairs := cnt / 2
                have hp1 : 1 ≤ pairs := by omega
                have hswdef : sweepA1OInto ((.O, ok + 1) :: r2) (pushOR 3 tailR) false =
                    ⟨.mA1z, (if cnt % 2 = 0 then r2 else (.O, 0) :: r2),
                      pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))⟩ := by
                  simp only [sweepA1OInto, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
                have hval' : evalOneSidedValid guardSpec (sweepA1OInto ((.O, ok + 1) :: r2) (pushOR 3 tailR) false) = true :=
                  (sweepA1OInto_sim ((.O, ok + 1) :: r2) (pushOR 3 tailR) false hvL3 (pushOR_valid 3 hvTail)).1
                have h3 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.O, ok + 2) :: r2))) (encGuardedHalf specR tailR))
                    [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok + 1) :: r2)) (encGuardedHalf specR (pushOR 3 tailR)) := by
                  rw [encL_pushZL, list_pow_one, encL_cons, encL_cons, encL_cons, encR_pushOR]
                  exact (reach_D0_001 _ _).1
                have hLsrc : onesBits (2 * pairs) +> encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2) =
                    encGuardedHalf specL ((.O, ok + 1) :: r2) := by
                  split_ifs with he
                  · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = ok + 2 by omega]
                  · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                    change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL r2) = _
                    rw [← lbAppend_append, ← list_pow_add]
                    exact congrArg (fun u => onesBits u +> encGuardedHalf specL r2) (by dsimp only [pairs, cnt] at he ⊢; omega)
                have hRdst : (([0, 1] : List (Fin 2)) ^ pairs) +> encGuardedHalf specR (pushOR 3 tailR) =
                    (0 : Fin 2) >> encGuardedHalf specR (pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))) := by
                  have hp : pairs = (pairs - 1) + 1 := by omega
                  conv_lhs => rw [hp]
                  rw [rep01_eq_z_wr, encR_pushWR]; conv_rhs => rw [encR_pushOR]
                  dsimp only [wrBits]; rfl
                have hmsS : (mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok + 1) :: r2)) (encGuardedHalf specR (pushOR 3 tailR)))
                    [target_tm]⊢^{2 * pairs} evalStackCfg (sweepA1OInto ((.O, ok + 1) :: r2) (pushOR 3 tailR) false) := by
                  have hA := reach_A1_11 pairs (encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2)) (encGuardedHalf specR (pushOR 3 tailR))
                  rw [hLsrc, hRdst] at hA; rw [hswdef]; exact hA
                have hdirS : GSFinalStepDir target_tm
                    (mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok + 1) :: r2)) (encGuardedHalf specR (pushOR 3 tailR)))
                    (2 * pairs) Dir.left := by
                  have hd := reach_A1_11_dir (pairs - 1) (encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2)) (encGuardedHalf specR (pushOR 3 tailR))
                  have hL' : onesBits (2 * (pairs - 1 + 1)) +> encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2) =
                      encGuardedHalf specL ((.O, ok + 1) :: r2) := by
                    rw [show 2 * (pairs - 1 + 1) = 2 * pairs by omega]; exact hLsrc
                  rw [hL'] at hd
                  exact gsDir_congr hd (by omega)
                have hR4 : pushOR 1 (pushOR 3 tailR) = pushOR 4 tailR := by
                  cases tailR with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
                have huR_full : ∃ wrR, wrR ≤ 2 * pairs + 2 ∧
                    HalfUpdate specR tailR (pushWR (pairs - 1) (pushOR 4 tailR)) 0 wrR false := by
                  cases hm : pairs - 1 with
                  | zero =>
                    exact ⟨4, by omega, by simp [pushWR]; exact hu_pushOR 4 tailR⟩
                  | succ pk =>
                    cases tailR with
                    | nil =>
                      exact ⟨2 * (pk + 1) + 4, by omega,
                        Or.inl ⟨[], [(.WR, pk), (.O, 3)], [], rfl, rfl, rfl,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩⟩
                    | cons g r3 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | O =>
                        exact ⟨2 * (pk + 1) + 4, by omega,
                          Or.inr ⟨[], [(.WR, pk)], .O, dg, dg + 4, r3, rfl, rfl,
                            by simp [specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                            by simp [show ¬ (dg + 4 < dg) by omega]⟩⟩
                      | WR =>
                        exact ⟨2 * (pk + 1) + 4, by omega,
                          Or.inl ⟨[], [(.WR, pk), (.O, 3)], (.WR, dg) :: r3, rfl, rfl, rfl,
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩⟩
                rcases huR_full with ⟨wrR, hwrR, hhuR⟩
                rcases hshiftR (hR4.symm ▸ hhuR) with ⟨rdR', wrR', hrdR', hwrR', hhuR'⟩
                refine ⟨hval', 4 + 2 * pairs, ?_, ?_, (fun h => by cases h),
                  ms_congr (ms_trans (ms_trans hstep1 h3) hmsS) (by omega)⟩
                · rw [hswdef]
                  split_ifs with he
                  · exact ⟨by omega, ok + 4, 0, rdR', wrR', false, false,
                      hu_prefix_eq specL [(.Z, 0), (.O, ok + 2)] [] r2
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega) rfl,
                      hhuR', by omega, by omega, by simp,
                      (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
                  · exact ⟨by omega, ok + 4, 1, rdR', wrR', false, false,
                      hu_prefix_eq specL [(.Z, 0), (.O, ok + 2)] [(.O, 0)] r2
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                      hhuR', by omega, by omega, by simp,
                      (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
                · intro _ _
                  exact gsDir_congr (gsDir_trans (by omega) (ms_trans hstep1 h3) hdirS) (by omega)
          | succ d' =>
            have hd0 : d' = 0 := by omega
            subst hd0
            set Ltail := match d2 with | 0 => r2 | k + 1 => (.O, k) :: r2
            have hLtail_v : validL Ltail := by
              cases d2 with
              | zero => exact validL_tail hrest
              | succ k =>
                cases r2 with
                | nil => exact ⟨rfl, rfl⟩
                | cons _ _ => exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
            have hstep_eq : finishD0Step (pushZL 1 ((.Z, 1) :: (.O, d2) :: r2)) tailR =
                some (finishA0Step (pushOL 4 Ltail) tailR) := by
              cases d2 with
              | zero =>
                cases r2 with
                | nil => rfl
                | cons g r3 => rcases g with ⟨tg, dg⟩; cases tg <;> rfl
              | succ k => rfl
            rw [hstep_eq] at hstep; injection hstep with h'; subst h'
            have h12 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 1) :: (.O, d2) :: r2))) (encGuardedHalf specR tailR))
                [target_tm]⊢^{12} mkCfgLB 0 0 (encGuardedHalf specL (pushOL 4 Ltail)) (encGuardedHalf specR tailR) := by
              have hsrc : encGuardedHalf specL (pushZL 1 ((.Z, 1) :: (.O, d2) :: r2)) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL Ltail))) := by
                rw [encL_pushZL, list_pow_one]
                cases d2 with
                | zero => rw [encL_cons, encL_cons]; rfl
                | succ k => rw [encL_cons, encL_cons, encL_cons]; rfl
              rw [hsrc, encL_pushOL]
              simpa [list_pow_succ, list_pow_zero] using
                (reach_D0_000 ((1 : Fin 2) >> encGuardedHalf specL Ltail) (encGuardedHalf specR tailR)).1
            have hbl_lt : guardedStackBitLen specL ((.Z, 1) :: (.O, d2) :: r2) <
                guardedStackBitLen specL (pushOL 4 Ltail) := by
              rw [bitLen_pushOL_eq]
              cases d2 <;> (simp [Ltail, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
            exact finishD0_via_A0_wr 4 (pushOL_valid 4 hLtail_v) hvTail (htail_r _) hshiftR (ms_trans hstep1 h12) hbl_lt (fun dL hdL => by
              rw [pushOL_add_aux]
              cases d2 with
              | zero =>
                cases r2 with
                | nil => exact ⟨3, dL + 4, false, by omega, by omega,
                    hu_prefix_nil specL [(.Z, 1), (.O, 0)] [(.O, dL + 3)]
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
                | cons g r3 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | O => exact ⟨3, dL + 4, false, by omega, by omega,
                      Or.inr ⟨[(.Z, 1), (.O, 0)], [], .O, dg, dg + dL + 4, r3, rfl,
                        by rw [show dL + 4 = (dL + 3) + 1 by omega]; dsimp only [Ltail, pushOL, List.nil_append]; congr 2,
                        by simp [specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.sub_eq_zero_of_le (by omega : dg ≤ dg + dL + 4)],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                        by simp [show ¬ (dg + dL + 4 < dg) by omega]⟩⟩
                  | Z | WL => exact ⟨3, dL + 4, false, by omega, by omega,
                      hu_prefix_eq specL [(.Z, 1), (.O, 0)] [(.O, dL + 3)] ((_, dg) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by rw [show dL + 4 = (dL + 3) + 1 by omega]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
              | succ k =>
                exact ⟨2, dL + 3, false, by omega, by omega,
                  Or.inr ⟨[(.Z, 1)], [], .O, k + 1, k + dL + 4, r2, rfl,
                    by rw [show dL + 4 = (dL + 3) + 1 by omega]; dsimp only [Ltail, pushOL, List.nil_append]; congr 2,
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.sub_eq_zero_of_le (by omega : k + 1 ≤ k + dL + 4)],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by simp [show ¬ (k + dL + 4 < k + 1) by omega]⟩⟩)
        | WL =>
          cases d with
          | zero =>
            set tail := match d2 with | 0 => r2 | k + 1 => (.WL, k) :: r2
            have htail_v : validL tail := by
              cases d2 with
              | zero => exact validL_tail hrest
              | succ k => exact validL_WL_dec hrest
            have hstep_eq : finishD0Step (pushZL 1 ((.Z, 0) :: (.WL, d2) :: r2)) tailR =
                some (finishA0Step (pushOL 3 ((.Z, 1) :: pushOL 1 tail)) tailR) := by
              change finishD0Step ((.Z, 1) :: (.WL, d2) :: r2) tailR = _
              dsimp only [finishD0Step]; cases d2 <;> simp [popL1, pushZL2_pushOL1, tail]
            rw [hstep_eq] at hstep; injection hstep with h'; subst h'
            have hvL0 : validL (pushOL 3 ((.Z, 1) :: pushOL 1 tail)) := pushOL_valid 3 (validL_Z_pushOL1 1 (by omega) htail_v)
            have h12 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.WL, d2) :: r2))) (encGuardedHalf specR tailR))
                [target_tm]⊢^{12} mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 ((.Z, 1) :: pushOL 1 tail))) (encGuardedHalf specR tailR) := by
              have hsrc : encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.WL, d2) :: r2)) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail))))) := by
                cases d2 with
                | zero => rw [encL_pushZL, encL_cons, encL_cons]; rfl
                | succ k => rw [encL_pushZL, encL_cons, encL_cons, encL_cons]; rfl
              have hdst : encGuardedHalf specL (pushOL 3 ((.Z, 1) :: pushOL 1 tail)) =
                  [1, 1, 1] +> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail))) := by
                rw [encL_pushOL, encL_cons, encL_pushOL]; rfl
              rw [hsrc, hdst]
              exact (reach_D0_000 _ _).1
            have hbl_lt : guardedStackBitLen specL ((.Z, 0) :: (.WL, d2) :: r2) <
                guardedStackBitLen specL (pushOL 3 ((.Z, 1) :: pushOL 1 tail)) := by
              have hstep_bl : guardedStackBitLen specL ((.Z, 1) :: pushOL 1 tail) =
                  2 + guardedStackBitLen specL (pushOL 1 tail) := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
              have hbl_lhs : guardedStackBitLen specL ((.Z, 0) :: (.WL, d2) :: r2) =
                  5 + guardedStackBitLen specL tail := by
                cases d2 <;> (simp [tail, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
              rw [bitLen_pushOL_eq, hstep_bl, bitLen_pushOL_eq, hbl_lhs]; omega
            exact finishD0_via_A0_wr 3 hvL0 hvTail (htail_r _) hshiftR (ms_trans hstep1 h12) hbl_lt (fun dL hdL => by
              rw [pushOL_add_aux]
              have hdef : pushOL (dL + 3) ((.Z, 1) :: pushOL 1 tail) =
                  (.O, dL + 2) :: (.Z, 1) :: pushOL 1 tail := by
                rw [show dL + 3 = (dL + 2) + 1 by omega]; rfl
              rw [hdef]
              cases d2 with
              | zero =>
                cases r2 with
                | nil => exact ⟨5, dL + 6, false, by omega, by omega,
                    hu_prefix_nil specL [(.Z, 0), (.WL, 0)] [(.O, dL + 2), (.Z, 1), (.O, 0)]
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
                | cons g r3 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | O => exact ⟨5, dL + 6, false, by omega, by omega,
                      Or.inr ⟨[(.Z, 0), (.WL, 0)], [(.O, dL + 2), (.Z, 1)], .O, dg, dg + 1, r3, rfl, rfl,
                        by simp [specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                        by simp [show ¬ (dg + 1 < dg) by omega]⟩⟩
                  | Z | WL => exact ⟨5, dL + 6, false, by omega, by omega,
                      hu_prefix_eq specL [(.Z, 0), (.WL, 0)] [(.O, dL + 2), (.Z, 1), (.O, 0)] ((_, dg) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩
              | succ k =>
                exact ⟨5, dL + 6, decide (k < k + 1 ∧ 2 ≤ k + 1), by omega, by omega,
                  Or.inr ⟨[(.Z, 0)], [(.O, dL + 2), (.Z, 1), (.O, 0)], .WL, k + 1, k, r2, rfl, rfl,
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)
          | succ d1 =>
            cases d1 with
            | zero =>
              change finishD0Step ((.Z, 2) :: (.WL, d2) :: r2) tailR = some s' at hstep
              injection hstep with h'; subst h'
              have h12 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 1) :: (.WL, d2) :: r2))) (encGuardedHalf specR tailR))
                  [target_tm]⊢^{12} mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 ((.WL, d2) :: r2))) (encGuardedHalf specR tailR) := by
                rw [encL_pushZL, list_pow_one, encL_cons, encL_pushOL]
                exact (reach_D0_000 (encGuardedHalf specL ((.WL, d2) :: r2)) (encGuardedHalf specR tailR)).1
              have hbl_lt : guardedStackBitLen specL ((.Z, 1) :: (.WL, d2) :: r2) <
                  guardedStackBitLen specL (pushOL 3 ((.WL, d2) :: r2)) := by
                rw [bitLen_pushOL_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
              exact finishD0_via_A0_wr 3 (pushOL_valid 3 hrest) hvTail (htail_r _) hshiftR (ms_trans hstep1 h12) hbl_lt (fun dL hdL => by
                rw [pushOL_add_aux]
                exact ⟨2, dL + 3, false, by omega, by omega,
                  hu_prefix_eq specL [(.Z, 1)] [(.O, dL + 2)] ((.WL, d2) :: r2)
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by rw [show dL + 3 = (dL + 2) + 1 by omega]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)⟩)
            | succ z' =>
              change finishD0Step ((.Z, z' + 3) :: (.WL, d2) :: r2) tailR = some s' at hstep
              injection hstep with h'; subst h'
              have hvZ : validL ((.Z, z') :: (.WL, d2) :: r2) :=
                validL_mk_cons (by decide) (fun ⟨_, h, _⟩ => by cases h) hrest
              have h12 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, z' + 2) :: (.WL, d2) :: r2))) (encGuardedHalf specR tailR))
                  [target_tm]⊢^{12} mkCfgLB 0 0 (encGuardedHalf specL (pushOL 3 ((.Z, z') :: (.WL, d2) :: r2))) (encGuardedHalf specR tailR) := by
                have hsrc : encGuardedHalf specL (pushZL 1 ((.Z, z' + 2) :: (.WL, d2) :: r2)) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.Z, z') :: (.WL, d2) :: r2))) := by
                  rw [encL_pushZL, list_pow_one, encL_cons]
                  conv_rhs => rw [encL_cons]
                  dsimp only [specL]
                  rw [show z' + 2 + 1 = 2 + (z' + 1) by omega, list_pow_add, lbAppend_append]; rfl
                rw [hsrc, encL_pushOL]
                exact (reach_D0_000 (encGuardedHalf specL ((.Z, z') :: (.WL, d2) :: r2)) (encGuardedHalf specR tailR)).1
              have hbl_lt : guardedStackBitLen specL ((.Z, z' + 2) :: (.WL, d2) :: r2) <
                  guardedStackBitLen specL (pushOL 3 ((.Z, z') :: (.WL, d2) :: r2)) := by
                rw [bitLen_pushOL_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
              exact finishD0_via_A0_wr 3 (pushOL_valid 3 hvZ) hvTail (htail_r _) hshiftR (ms_trans hstep1 h12) hbl_lt (fun dL hdL => by
                rw [pushOL_add_aux]
                exact ⟨2, dL + 3, decide (z' < z' + 2 ∧ 2 ≤ z' + 2), by omega, by omega,
                  Or.inr ⟨[], [(.O, dL + 2)], .Z, z' + 2, z', (.WL, d2) :: r2, rfl,
                    by rw [show dL + 3 = (dL + 2) + 1 by omega]; rfl,
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩)

private theorem step_A1_fallback_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (z : Bool)
    (hvL : validL L) (hvR : validR R) (hRne : z = true → R ≠ [])
    (hnotO : ∀ d rest, L ≠ (.O, d + 1) :: rest)
    (hnotWL : ∀ d rest, L ≠ (.WL, d) :: rest)
    (s' : GuardedStackState StackMode TokL TokR)
    (hstep :
      (let (b1, L1) := popL1 L
       let R1 := if z then pushWR 1 R else pushOR 1 R
       if !b1 then
         let (b2, L2) := popL1 L1
         if !b2 then
           let (b3, L3) := popL1 L2
           let R3 := pushWR 1 R1
           if b3 then some (sweepA1OInto L3 R3 false)
           else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
         else
           finishD0Step (pushOL 1 L2) R1
       else
         let (b2, L2) := popL1 L1
         if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
         else some ⟨.mA1z, L2, R1⟩) = some s') :
    let m0 : StackMode := if z then .mA1z else .mA1
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL m0) L)
        (gsEffCushionLen specR (modePfxR m0) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (false = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨m0, L, R⟩) n Dir.left) ∧
      (false = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨m0, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨m0, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  set R1 := if z then pushWR 1 R else pushOR 1 R
  set cR0 : ℕ := if z then 1 else 0
  have hcR0_le : cR0 ≤ 1 := by cases z <;> decide
  have hvR1 : validR R1 := by
    cases z with
    | false => exact pushOR_valid 1 hvR
    | true => exact pushWR_valid 1 hvR
  have hcR0_eq : gsEffCushionLen specR (modePfxR (if z then .mA1z else .mA1)) R = cR0 := by
    cases z with
    | false => rfl
    | true =>
      have hne := hRne rfl
      cases R with | nil => exact absurd rfl hne | cons _ _ => rfl
  have hencR1 : encGuardedHalf specR R1 =
      (1 : Fin 2) >> (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R) := by
    cases z with
    | false => rw [show R1 = pushOR 1 R from rfl, encR_pushOR]; rfl
    | true => rw [show R1 = pushWR 1 R from rfl, encR_pushWR]; rfl
  have hencOR1 : encGuardedHalf specR (pushOR 1 R1) =
      (1 : Fin 2) >> ((1 : Fin 2) >> (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R)) := by
    rw [encR_pushOR, list_pow_one, hencR1]; rfl
  have hencWR1 : encGuardedHalf specR (pushWR 1 R1) =
      (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R))) := by
    rw [encR_pushWR, list_pow_one, hencR1]; rfl
  have hhuR1 : HalfUpdate specR R R1 0 (cR0 + 1) false := by
    cases z with
    | false => exact hu_pushOR 1 R
    | true => exact hu_pushWR1_ne R (hRne rfl)
  have hhuOR1 : HalfUpdate specR R (pushOR 1 R1) 0 (cR0 + 2) false := by
    cases z with
    | false => simpa [R1, cR0, pushOR_1_1] using hu_pushOR 2 R
    | true => exact hu_pushOR_pushWR R (hRne rfl)
  have hhuWR1 : HalfUpdate specR R (pushWR 1 R1) 0 (cR0 + 3) false := by
    cases z with
    | false => exact hu_pushWR_pushOR R
    | true => exact hu_pushWR_pushWR R (hRne rfl)
  have hbitOR1 : guardedStackBitLen specR (pushOR 1 R1) = cR0 + 2 + guardedStackBitLen specR R := by
    cases z with
    | false =>
      have hR1 : R1 = pushOR 1 R := rfl
      have hc : cR0 = 0 := rfl
      rw [hR1, hc, bitLen_pushOR_eq, bitLen_pushOR_eq]; omega
    | true =>
      have hR1 : R1 = pushWR 1 R := rfl
      have hc : cR0 = 1 := rfl
      rw [hR1, hc, bitLen_pushOR_eq, (bitLen_pushWR_ge 1 R).2.2 (hRne rfl)]; omega
  have hbitWR1 : guardedStackBitLen specR (pushWR 1 R1) = cR0 + 3 + guardedStackBitLen specR R := by
    cases z with
    | false =>
      have hR1 : R1 = pushOR 1 R := rfl
      have hc : cR0 = 0 := rfl
      have hne : pushOR 1 R ≠ [] := pushOR_ne_nil (by omega) R
      rw [hR1, hc, (bitLen_pushWR_ge 1 _).2.2 hne, bitLen_pushOR_eq]; omega
    | true =>
      have hR1 : R1 = pushWR 1 R := rfl
      have hc : cR0 = 1 := rfl
      have hne : pushWR 1 R ≠ [] := by
        cases hR : R with
        | nil => exact absurd hR (hRne rfl)
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [pushWR]
      rw [hR1, hc, (bitLen_pushWR_ge 1 _).2.2 hne, (bitLen_pushWR_ge 1 R).2.2 (hRne rfl)]; omega
  have heval0 : evalStackCfg ⟨if z then .mA1z else .mA1, L, R⟩ =
      mkCfgLB 0 1 (encGuardedHalf specL L) (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R) := by
    cases z <;> rfl
  have hcL0_eq : gsEffCushionLen specL (modePfxL (if z then .mA1z else .mA1)) L = 1 := by
    cases z with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte] using (gsEffCushion_vals L R).2.2.1
    | true => simpa only [↓reduceIte] using (gsEffCushion_vals L R).2.2.2.1
  have finish000 : ∀ {L3 : List (TokL × ℕ)} (hL3v : validL L3)
      (hL3eq : encGuardedHalf specL L = (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L3)))
      (rdL wrL : ℕ) (peelL : Bool) (hrdL : rdL ≤ 12) (hwrL : wrL ≤ 12)
      (hhuL : HalfUpdate specL L (pushOL 2 L3) rdL wrL peelL)
      (hcons : peelL = true → guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushOL 2 L3) + 1),
      evalOneSidedValid guardSpec ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩ = true ∧ ∃ n,
        UnifiedJBLU specL specR false true
          (gsEffCushionLen specL (modePfxL (if z then .mA1z else .mA1)) L)
          (gsEffCushionLen specR (modePfxR (if z then .mA1z else .mA1)) R)
          0 0 L (pushOL 2 L3) R (pushOR 1 R1) n ∧
        (false = true → true = false →
          GSFinalStepDir target_tm (evalStackCfg ⟨if z then .mA1z else .mA1, L, R⟩) n Dir.left) ∧
        (false = false → true = true →
          GSFinalStepDir target_tm (evalStackCfg ⟨if z then .mA1z else .mA1, L, R⟩) n Dir.right) ∧
        ((evalStackCfg ⟨if z then .mA1z else .mA1, L, R⟩) [target_tm]⊢^{n}
          evalStackCfg ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩) := by
    intro L3 hL3v hL3eq rdL wrL peelL hrdL hwrL hhuL hcons
    have h9 := reach_A1_000 (encGuardedHalf specL L3)
      (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R)
    refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 2 hL3v, pushOR_valid 1 hvR1⟩, 9,
      ⟨by omega, rdL, wrL, 0, cR0 + 2, peelL, false, hhuL, hhuOR1,
        by omega, by omega, by simp, (fun h => by cases h),
        fun hp => Or.inr ⟨rfl, rfl, by
          have hc := hcons hp
          change gsEffCushionLen specL (modePfxL (if z then .mA1z else .mA1)) L + gsEffCushionLen specR (modePfxR (if z then .mA1z else .mA1)) R + guardedStackBitLen specL L + guardedStackBitLen specR R ≤ 0 + 0 + guardedStackBitLen specL (pushOL 2 L3) + guardedStackBitLen specR (pushOR 1 R1); rw [hcL0_eq, hcR0_eq, hbitOR1]; omega⟩,
        (fun h => by cases h)⟩,
      (fun h => by cases h),
      fun _ _ => by rw [heval0, hL3eq]; exact h9.2,
      by rw [heval0, hL3eq]; change _ [target_tm]⊢^{9} (encGuardedHalf specL (pushOL 2 L3) {{3}}> encGuardedHalf specR (pushOR 1 R1))
         rw [encL_pushOL, hencOR1]; exact h9.1⟩
  cases L with
  | nil =>
    simp only [popL1, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
    exact finish000 ⟨rfl, rfl⟩
      (by rw [encL_nil, ListBlank.cons_zero_default, ListBlank.cons_zero_default, ListBlank.cons_zero_default])
      0 2 false (by omega) (by omega)
      (hu_prefix_nil specL [] [(.O, 1)] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]))
      (fun h => by cases h)
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | WL => exact absurd rfl (hnotWL d rest)
    | O =>
      cases d with
      | succ d' => exact absurd rfl (hnotO d' rest)
      | zero =>
        have hpop_rest : (popL1 rest).1 = false := by
          cases rest with
          | nil => rfl
          | cons g r2 =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | O => exact absurd rfl (validL_cons_head hvL).1
            | Z => cases dg <;> rfl
            | WL => cases dg <;> rfl
        have hstep' : some (GuardedStackState.mk .mDR (pushOL 1 (popL1 rest).2) (pushOR 1 R1)) = some s' := by
          change (if !(true : Bool) then _ else
            let (b2, L2) := popL1 rest
            if !b2 then some (GuardedStackState.mk .mDR (pushOL 1 L2) (pushOR 1 R1))
            else some ⟨.mA1z, L2, R1⟩) = some s' at hstep
          have h1 : (!(true : Bool)) = false := rfl
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hpop_rest, Bool.not_false] at hstep
          exact hstep
        injection hstep' with h'; subst h'
        have hrest : validL rest := validL_tail hvL
        have hval' : evalOneSidedValid guardSpec ⟨.mDR, pushOL 1 (popL1 rest).2, pushOR 1 R1⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 1 (popL1_valid hrest), pushOR_valid 1 hvR1⟩
        have hLsrc : encGuardedHalf specL ((.O, 0) :: rest) =
            (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL (popL1 rest).2) := by
          have hp := encL_popL1 rest
          simp only [hpop_rest, Bool.false_eq_true, ↓reduceIte] at hp
          rw [encL_cons, list_pow_one]; exact congrArg (ListBlank.cons (1 : Fin 2)) hp
        have h10 := reach_A1_10 (encGuardedHalf specL (popL1 rest).2)
          (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R)
        have hLhu : ∃ rdL wrL peelL, rdL ≤ 6 ∧ wrL ≤ 6 ∧
            HalfUpdate specL ((.O, 0) :: rest) (pushOL 1 (popL1 rest).2) rdL wrL peelL ∧
            (peelL = true → guardedStackBitLen specL ((.O, 0) :: rest) ≤
              guardedStackBitLen specL (pushOL 1 (popL1 rest).2) + 1) := by
          cases rest with
          | nil => exact ⟨0, 0, false, by omega, by omega, hu_id specL _, (fun h => by cases h)⟩
          | cons g r2 =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | O => exact absurd rfl (validL_cons_head hvL).1
            | Z => cases dg with
              | zero =>
                cases r2 with
                | nil => exact ⟨2, 1, false, by omega, by omega,
                    hu_prefix_nil specL [(.O, 0), (.Z, 0)] [(.O, 0)]
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                    (fun h => by cases h)⟩
                | cons g3 r3 =>
                  rcases g3 with ⟨t3, d3⟩
                  cases t3 with
                  | O => exact ⟨2, 1, false, by omega, by omega,
                      Or.inr ⟨[(.O, 0), (.Z, 0)], [], .O, d3, d3 + 1, r3, rfl, rfl, by simp [specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [show ¬ (d3 + 1 < d3) by omega]⟩,
                      (fun h => by cases h)⟩
                  | Z | WL => exact ⟨2, 1, false, by omega, by omega,
                      hu_prefix_eq specL [(.O, 0), (.Z, 0)] [(.O, 0)] ((_, d3) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                      (fun h => by cases h)⟩
              | succ dz =>
                exact ⟨2, 1, decide (dz < dz + 1 ∧ 2 ≤ dz + 1), by omega, by omega,
                  Or.inr ⟨[(.O, 0)], [(.O, 0)], .Z, dz + 1, dz, r2, rfl, rfl, by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                  fun _ => by simp [popL1, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
            | WL => cases dg with
              | zero =>
                have hpz : pushOL 1 (pushZL 2 (pushOL 1 r2)) = (.O, 0) :: (.Z, 1) :: pushOL 1 r2 := by
                  rw [pushZL2_pushOL1]; rfl
                cases r2 with
                | nil =>
                  refine ⟨5, 4, false, by omega, by omega, ?_, (fun h => by cases h)⟩
                  dsimp only [popL1]; rw [hpz]
                  exact hu_prefix_nil specL [(.O, 0), (.WL, 0)] [(.O, 0), (.Z, 1), (.O, 0)]
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                | cons g3 r3 =>
                  rcases g3 with ⟨t3, d3⟩
                  cases t3 with
                  | O =>
                    refine ⟨5, 4, false, by omega, by omega, ?_, (fun h => by cases h)⟩
                    dsimp only [popL1]; rw [hpz]
                    exact Or.inr ⟨[(.O, 0), (.WL, 0)], [(.O, 0), (.Z, 1)], .O, d3, d3 + 1, r3, rfl, rfl,
                      by simp [specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                      by simp [show ¬ (d3 + 1 < d3) by omega]⟩
                  | Z | WL =>
                    refine ⟨5, 4, false, by omega, by omega, ?_, (fun h => by cases h)⟩
                    dsimp only [popL1]; rw [hpz]
                    exact hu_prefix_eq specL [(.O, 0), (.WL, 0)] [(.O, 0), (.Z, 1), (.O, 0)] ((_, d3) :: r3)
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
              | succ dw =>
                have hpz : pushOL 1 (pushZL 2 (pushOL 1 ((.WL, dw) :: r2))) =
                    (.O, 0) :: (.Z, 1) :: (.O, 0) :: (.WL, dw) :: r2 := by
                  rw [pushZL2_pushOL1]; rfl
                refine ⟨5, 4, decide (dw < dw + 1 ∧ 2 ≤ dw + 1), by omega, by omega, ?_,
                  fun _ => by
                    dsimp only [popL1]; rw [hpz]
                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                dsimp only [popL1]; rw [hpz]
                exact Or.inr ⟨[(.O, 0)], [(.O, 0), (.Z, 1), (.O, 0)], .WL, dw + 1, dw, r2, rfl, rfl,
                  by simp [specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
        rcases hLhu with ⟨rdL, wrL, peelL, hrdL, hwrL, hhuL, hcons⟩
        refine ⟨hval', 5,
          ⟨by omega, rdL, wrL, 0, cR0 + 2, peelL, false, hhuL, hhuOR1,
            by omega, by omega, by simp, (fun h => by cases h),
            fun hp => Or.inr ⟨rfl, rfl, by
              have hc := hcons hp; dsimp only; rw [hcL0_eq, hcR0_eq, hbitOR1]; change 1 + cR0 + guardedStackBitLen specL ((.O, 0) :: rest) + guardedStackBitLen specR R ≤ 0 + 0 + guardedStackBitLen specL (pushOL 1 (popL1 rest).2) + (cR0 + 2 + guardedStackBitLen specR R); omega⟩,
            (fun h => by cases h)⟩,
          (fun h => by cases h),
          fun _ _ => by rw [heval0, hLsrc]; exact h10.2,
          by rw [heval0, hLsrc]
             change _ [target_tm]⊢^{5} (encGuardedHalf specL (pushOL 1 (popL1 rest).2) {{3}}> encGuardedHalf specR (pushOR 1 R1))
             rw [encL_pushOL, list_pow_one, hencOR1]; exact h10.1⟩
    | Z =>
      cases rest with
      | nil => exact absurd rfl (validL_Z_tail_ne_nil hvL)
      | cons g r2 =>
        rcases g with ⟨t2, d2⟩
        rcases validL_cons_head hvL with ⟨hne, hno, hrest⟩
        cases d with
        | zero =>
          cases t2 with
          | Z => exact absurd rfl hne
          | O =>
            cases d2 with
            | zero =>
              have hpush_O0 : pushOL 1 r2 = (.O, 0) :: r2 := by
                cases r2 with
                | nil => rfl
                | cons g3 _ =>
                  rcases g3 with ⟨t3, _⟩
                  cases t3 with
                  | O => exact absurd rfl (validL_cons_head hrest).1
                  | Z | WL => rfl
              simp only [popL1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              rw [hpush_O0] at hstep; cases hstep
            | succ d2' =>
              have hstep' : some (GuardedStackState.mk .mA0 ((.O, d2' + 1) :: r2) R1) = some s' := by
                simpa only [popL1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pushOL, finishD0Step] using hstep
              injection hstep' with h'; subst h'
              have hLsrc : encGuardedHalf specL ((.Z, 0) :: (.O, d2' + 1) :: r2) =
                  (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> (onesBits d2' +> encGuardedHalf specL r2))) := by
                rw [encL_cons, encL_cons]; rfl
              have h3 := reach_A1_01 ((1 : Fin 2) >> (onesBits d2' +> encGuardedHalf specL r2))
                (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R)
              have h6 := reach_D0_O_ge2 (onesBits d2' +> encGuardedHalf specL r2)
                ((1 : Fin 2) >> (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R))
              refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hrest, hvR1⟩, 9,
                ⟨by omega, 1, 0, 0, cR0 + 1, false, false,
                  hu_prefix_eq specL [(.Z, 0)] [] ((.O, d2' + 1) :: r2)
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
                  hhuR1, by omega, by omega, by simp, (fun h => by cases h),
                  (fun h => by cases h), (fun h => by cases h)⟩,
                (fun h => by cases h),
                fun _ _ => by rw [heval0, hLsrc]; exact gsDir_congr (gsDir_trans (by omega) h3 h6.2) (by omega),
                by rw [heval0, hLsrc]
                   have hdst : evalStackCfg ⟨.mA0, (.O, d2' + 1) :: r2, R1⟩ =
                       mkCfgLB 0 0 ((1 : Fin 2) >> ((1 : Fin 2) >> (onesBits d2' +> encGuardedHalf specL r2)))
                         ((1 : Fin 2) >> (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R)) := by
                     change mkCfgLB 0 0 (encGuardedHalf specL ((.O, d2' + 1) :: r2)) (encGuardedHalf specR R1) = _
                     rw [hencR1, encL_cons]; rfl
                   rw [hdst]; exact ms_congr (ms_trans h3 h6.1) (by omega)⟩
          | WL =>
            set tail := match d2 with | 0 => r2 | dw + 1 => (.WL, dw) :: r2
            have htail_v : validL tail := by
              cases d2 with | zero => exact validL_tail hrest | succ dw => exact validL_WL_dec hrest
            have hstep' : some (GuardedStackState.mk .mDR (pushOL 2 ((.Z, 0) :: pushOL 1 tail)) (pushOR 1 R1)) = some s' := by
              cases d2 <;> simpa [popL1, pushZL2_pushOL1, tail] using hstep
            injection hstep' with h'; subst h'
            have hL3v : validL ((.Z, 0) :: pushOL 1 tail) := validL_Z_pushOL1 0 (by omega) htail_v
            have henc : encGuardedHalf specL ((.Z, 0) :: (.WL, d2) :: r2) =
                (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.Z, 0) :: pushOL 1 tail))) := by
              conv_rhs => rw [encL_cons, encL_pushOL]
              cases d2 with
              | zero => rw [encL_cons, encL_cons]; rfl
              | succ dw =>
                rw [encL_cons, encL_cons]
                dsimp only [tail]
                conv_rhs => rw [encL_cons]
                dsimp only [specL]
                simp only [show dw + 1 + 1 = 1 + (dw + 1) by omega, list_pow_add, lbAppend_append, list_pow_one]
                rfl
            cases d2 with
            | zero =>
              cases r2 with
              | nil =>
                exact finish000 hL3v henc 5 4 false (by omega) (by omega)
                  (hu_prefix_nil specL [(.Z, 0), (.WL, 0)] [(.O, 1), (.Z, 0), (.O, 0)]
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]))
                  (fun h => by cases h)
              | cons g3 r3 =>
                rcases g3 with ⟨t3, d3⟩
                cases t3 with
                | O =>
                  exact finish000 hL3v henc 5 4 false (by omega) (by omega)
                    (Or.inr ⟨[(.Z, 0), (.WL, 0)], [(.O, 1), (.Z, 0)], .O, d3, d3 + 1, r3, rfl, rfl,
                      by simp [specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                      by simp [show ¬ (d3 + 1 < d3) by omega]⟩)
                    (fun h => by cases h)
                | Z | WL =>
                  exact finish000 hL3v henc 5 4 false (by omega) (by omega)
                    (hu_prefix_eq specL [(.Z, 0), (.WL, 0)] [(.O, 1), (.Z, 0), (.O, 0)] ((_, d3) :: r3)
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]))
                    (fun h => by cases h)
            | succ dw =>
              exact finish000 hL3v henc 5 4 (decide (dw < dw + 1 ∧ 2 ≤ dw + 1)) (by omega) (by omega)
                (Or.inr ⟨[(.Z, 0)], [(.O, 1), (.Z, 0), (.O, 0)], .WL, dw + 1, dw, r2, rfl, rfl,
                  by simp [specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩)
                (fun _ => by simp [tail, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
        | succ d1 =>
          cases d1 with
          | zero =>
            cases t2 with
            | Z => exact absurd rfl hne
            | O =>
              set L3 := match d2 with | 0 => r2 | ok' + 1 => (.O, ok') :: r2
              set R3 := pushWR 1 R1
              have hstep' : some (sweepA1OInto L3 R3 false) = some s' := by
                cases d2 <;> simpa [popL1, L3, R3] using hstep
              injection hstep' with h'; subst h'
              have h3 : (mkCfgLB 0 1 (encGuardedHalf specL ((.Z, 1) :: (.O, d2) :: r2))
                  (if z then (0 : Fin 2) >> encGuardedHalf specR R else encGuardedHalf specR R))
                  [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL L3) (encGuardedHalf specR R3) := by
                rw [hencWR1]
                cases d2 with
                | zero => rw [encL_cons, encL_cons]; exact (reach_A1_001 _ _).1
                | succ ok => rw [encL_cons, encL_cons, encL_cons]; exact (reach_A1_001 _ _).1
              have hvR3 : validR R3 := pushWR_valid 1 hvR1
              cases d2 with
              | zero =>
                have hsw0 : sweepA1OInto r2 R3 false = ⟨.mA1, r2, R3⟩ :=
                  sweepA1OInto_false_of_O_succ_ne r2 R3 (fun d' r' heq => by
                    subst heq; exact absurd rfl (validL_cons_head hrest).1)
                dsimp only; rw [hsw0]
                refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), validL_tail hrest, hvR3⟩, 3,
                  ⟨by omega, 3, 0, 0, cR0 + 3, false, false,
                    hu_prefix_eq specL [(.Z, 1), (.O, 0)] [] r2
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
                    hhuWR1, by omega, by omega, by simp,
                    fun _ => ⟨Or.inr (by rw [hcR0_eq, hbitWR1]; change cR0 + guardedStackBitLen specR R ≤ 0 + (cR0 + 3 + guardedStackBitLen specR R); omega), rfl⟩,
                    (fun h => by cases h), (fun h => by cases h)⟩,
                  (fun h => by cases h), (fun _ h => by cases h), by rw [heval0]; exact h3⟩
              | succ d2' =>
                cases d2' with
                | zero =>
                  have hr2v : validL ((.O, 0) :: r2) := by
                    cases r2 with
                    | nil => exact ⟨rfl, rfl⟩
                    | cons _ _ => exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
                  have hsw0 : sweepA1OInto ((.O, 0) :: r2) R3 false = ⟨.mA1, (.O, 0) :: r2, R3⟩ := rfl
                  dsimp only; rw [hsw0]
                  refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hr2v, hvR3⟩, 3,
                    ⟨by omega, 4, 1, 0, cR0 + 3, false, false,
                      hu_prefix_eq specL [(.Z, 1), (.O, 1)] [(.O, 0)] r2
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                      hhuWR1, by omega, by omega, by simp,
                      fun _ => ⟨Or.inr (by rw [hcR0_eq, hbitWR1]; change cR0 + guardedStackBitLen specR R ≤ 0 + (cR0 + 3 + guardedStackBitLen specR R); omega), rfl⟩,
                      (fun h => by cases h), (fun h => by cases h)⟩,
                    (fun h => by cases h), (fun _ h => by cases h), by rw [heval0]; exact h3⟩
                | succ ok =>
                  have hvL3 : validL ((.O, ok + 1) :: r2) := by
                    cases r2 with
                    | nil => exact ⟨rfl, rfl⟩
                    | cons _ _ => exact validL_mk_cons (validL_cons_head hrest).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrest).2.2
                  set cnt := ok + 2
                  set pairs := cnt / 2
                  have hp1 : 1 ≤ pairs := by omega
                  have hswdef : sweepA1OInto ((.O, ok + 1) :: r2) R3 false =
                      ⟨.mA1z, (if cnt % 2 = 0 then r2 else (.O, 0) :: r2),
                        pushWR (pairs - 1) (pushOR 1 R3)⟩ := by
                    simp only [sweepA1OInto, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
                  have hval' := (sweepA1OInto_sim ((.O, ok + 1) :: r2) R3 false hvL3 hvR3).1
                  have hLsrc : onesBits (2 * pairs) +> encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2) =
                      encGuardedHalf specL ((.O, ok + 1) :: r2) := by
                    split_ifs with he
                    · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = ok + 2 by omega]
                    · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                      change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL r2) = _
                      rw [← lbAppend_append, ← list_pow_add]
                      exact congrArg (fun u => onesBits u +> encGuardedHalf specL r2) (by dsimp only [pairs, cnt] at he ⊢; omega)
                  have hRdst : (([0, 1] : List (Fin 2)) ^ pairs) +> encGuardedHalf specR R3 =
                      (0 : Fin 2) >> encGuardedHalf specR (pushWR (pairs - 1) (pushOR 1 R3)) := by
                    have hp : pairs = (pairs - 1) + 1 := by omega
                    conv_lhs => rw [hp]
                    rw [rep01_eq_z_wr]
                    conv_rhs => rw [encR_pushWR, encR_pushOR]
                    dsimp only [wrBits]; rfl
                  have hmsS : (mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok + 1) :: r2)) (encGuardedHalf specR R3))
                      [target_tm]⊢^{2 * pairs} evalStackCfg (sweepA1OInto ((.O, ok + 1) :: r2) R3 false) := by
                    have hA := reach_A1_11 pairs (encGuardedHalf specL (if cnt % 2 = 0 then r2 else (.O, 0) :: r2)) (encGuardedHalf specR R3)
                    rw [hLsrc, hRdst] at hA; rw [hswdef]; exact hA
                  have hRne_fin : pushWR (pairs - 1) (pushOR 1 R3) ≠ [] := by
                    cases pairs - 1 with
                    | zero => exact pushOR_ne_nil (by omega) R3
                    | succ pk =>
                      cases h : pushOR 1 R3 with
                      | nil => exact absurd h (pushOR_ne_nil (by omega) R3)
                      | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> simp [pushWR]
                  have hbit_fin : guardedStackBitLen specR (pushWR (pairs - 1) (pushOR 1 R3)) =
                      2 * (pairs - 1) + 1 + guardedStackBitLen specR R3 := by
                    rw [(bitLen_pushWR_ge (pairs - 1) (pushOR 1 R3)).2.2 (pushOR_ne_nil (by omega) R3), bitLen_pushOR_eq]; omega
                  have hhuR_fin : ∃ wrR, wrR ≤ 2 * pairs + cR0 + 2 ∧
                      HalfUpdate specR R (pushWR (pairs - 1) (pushOR 1 R3)) 0 wrR false := by
                    cases z with
                    | false =>
                      cases R with
                      | nil =>
                        refine ⟨2 * (pairs - 1) + 4, by omega, ?_⟩
                        cases hm : pairs - 1 with
                        | zero =>
                          exact hu_prefix_nil specR [] [(.O, 0), (.WR, 0), (.O, 0)] rfl
                            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                        | succ pk =>
                          exact hu_prefix_nil specR [] [(.WR, pk), (.O, 0), (.WR, 0), (.O, 0)] rfl
                            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)
                      | cons f rR =>
                        rcases f with ⟨tf, df⟩
                        cases tf with
                        | O =>
                          refine ⟨2 * (pairs - 1) + 4, by omega, ?_⟩
                          cases hm : pairs - 1 with
                          | zero => exact Or.inr ⟨[], [(.O, 0), (.WR, 0)], .O, df, df + 1, rR, rfl, rfl,
                              by simp [specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                              by simp [show ¬ (df + 1 < df) by omega]⟩
                          | succ pk => exact Or.inr ⟨[], [(.WR, pk), (.O, 0), (.WR, 0)], .O, df, df + 1, rR, rfl, rfl,
                              by simp [specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                              by simp [show ¬ (df + 1 < df) by omega]⟩
                        | WR =>
                          refine ⟨2 * (pairs - 1) + 4, by omega, ?_⟩
                          cases hm : pairs - 1 with
                          | zero => exact Or.inl ⟨[], [(.O, 0), (.WR, 0), (.O, 0)], (.WR, df) :: rR, rfl, rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
                          | succ pk => exact Or.inl ⟨[], [(.WR, pk), (.O, 0), (.WR, 0), (.O, 0)], (.WR, df) :: rR, rfl, rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
                    | true =>
                      have hc1 : cR0 = 1 := rfl
                      cases R with
                      | nil => exact absurd rfl (hRne rfl)
                      | cons f rR =>
                        rcases f with ⟨tf, df⟩
                        cases tf with
                        | O =>
                          refine ⟨2 * (pairs - 1) + 5, by omega, ?_⟩
                          cases hm : pairs - 1 with
                          | zero => exact Or.inl ⟨[], [(.O, 0), (.WR, 1)], (.O, df) :: rR, rfl, rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
                          | succ pk => exact Or.inl ⟨[], [(.WR, pk), (.O, 0), (.WR, 1)], (.O, df) :: rR, rfl, rfl, rfl,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
                        | WR =>
                          refine ⟨2 * (pairs - 1) + 5, by omega, ?_⟩
                          cases hm : pairs - 1 with
                          | zero => exact Or.inr ⟨[], [(.O, 0)], .WR, df, df + 2, rR, rfl, rfl,
                              by simp [specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                              by simp [show ¬ (df + 2 < df) by omega]⟩
                          | succ pk => exact Or.inr ⟨[], [(.WR, pk), (.O, 0)], .WR, df, df + 2, rR, rfl, rfl,
                              by simp [specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                              by simp [show ¬ (df + 2 < df) by omega]⟩
                  rcases hhuR_fin with ⟨wrR, hwrR, hhuRf⟩
                  refine ⟨hval', 3 + 2 * pairs, ?_, (fun h => by cases h),
                    (fun _ h => by rw [hswdef] at h; cases h),
                    by rw [heval0]; exact ms_trans h3 hmsS⟩
                  rw [hswdef]
                  have hcRf : gsEffCushionLen specR (modePfxR .mA1z) (pushWR (pairs - 1) (pushOR 1 R3)) = 1 := by
                    cases h : pushWR (pairs - 1) (pushOR 1 R3) with
                    | nil => exact absurd h hRne_fin
                    | cons _ _ => rfl
                  by_cases he : cnt % 2 = 0
                  · simp only [he, ↓reduceIte]
                    exact ⟨by omega, ok + 5, 0, 0, wrR, false, false,
                      hu_prefix_eq specL [(.Z, 1), (.O, ok + 2)] [] r2
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega) rfl,
                      hhuRf, by omega, by omega, by simp,
                      fun _ => ⟨Or.inr (by rw [hcR0_eq, hcRf, hbit_fin, hbitWR1]; omega), rfl⟩,
                      (fun h => by cases h), (fun h => by cases h)⟩
                  · simp only [he, ↓reduceIte]
                    exact ⟨by omega, ok + 5, 1, 0, wrR, false, false,
                      hu_prefix_eq specL [(.Z, 1), (.O, ok + 2)] [(.O, 0)] r2
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                      hhuRf, by omega, by omega, by simp,
                      fun _ => ⟨Or.inr (by rw [hcR0_eq, hcRf, hbit_fin, hbitWR1]; omega), rfl⟩,
                      (fun h => by cases h), (fun h => by cases h)⟩
            | WL =>
              set tail := match d2 with | 0 => r2 | dw + 1 => (.WL, dw) :: r2
              have htail_v : validL tail := by
                cases d2 with | zero => exact validL_tail hrest | succ dw => exact validL_WL_dec hrest
              have hstep' : some (GuardedStackState.mk .mDR (pushOL 2 ((.Z, 1) :: pushOL 1 tail)) (pushOR 1 R1)) = some s' := by
                cases d2 <;> simpa [popL1, pushZL2_pushOL1, tail] using hstep
              injection hstep' with h'; subst h'
              have hL3v : validL ((.Z, 1) :: pushOL 1 tail) := validL_Z_pushOL1 1 (by omega) htail_v
              have henc : encGuardedHalf specL ((.Z, 1) :: (.WL, d2) :: r2) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.Z, 1) :: pushOL 1 tail))) := by
                conv_rhs => rw [encL_cons, encL_pushOL]
                cases d2 with
                | zero => rw [encL_cons, encL_cons]; rfl
                | succ dw =>
                  rw [encL_cons, encL_cons]
                  dsimp only [tail]
                  conv_rhs => rw [encL_cons]
                  dsimp only [specL]
                  simp only [show dw + 1 + 1 = 1 + (dw + 1) by omega, list_pow_add, lbAppend_append, list_pow_one]
                  rfl
              cases d2 with
              | zero =>
                cases r2 with
                | nil =>
                  exact finish000 hL3v henc 6 5 false (by omega) (by omega)
                    (hu_prefix_nil specL [(.Z, 1), (.WL, 0)] [(.O, 1), (.Z, 1), (.O, 0)]
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]))
                    (fun h => by cases h)
                | cons g3 r3 =>
                  rcases g3 with ⟨t3, d3⟩
                  cases t3 with
                  | O =>
                  exact finish000 hL3v henc 6 5 false (by omega) (by omega)
                      (Or.inr ⟨[(.Z, 1), (.WL, 0)], [(.O, 1), (.Z, 1)], .O, d3, d3 + 1, r3, rfl, rfl,
                        by simp [specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                        by simp [show ¬ (d3 + 1 < d3) by omega]⟩)
                      (fun h => by cases h)
                  | Z | WL =>
                  exact finish000 hL3v henc 6 5 false (by omega) (by omega)
                      (hu_prefix_eq specL [(.Z, 1), (.WL, 0)] [(.O, 1), (.Z, 1), (.O, 0)] ((_, d3) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]))
                      (fun h => by cases h)
              | succ dw =>
                exact finish000 hL3v henc 6 5 (decide (dw < dw + 1 ∧ 2 ≤ dw + 1)) (by omega) (by omega)
                  (Or.inr ⟨[(.Z, 1)], [(.O, 1), (.Z, 1), (.O, 0)], .WL, dw + 1, dw, r2, rfl, rfl,
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩)
                  (fun _ => by simp [tail, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
          | succ z2 =>
            cases t2 with
            | Z => exact absurd rfl hne
            | O => exact absurd ⟨rfl, rfl, by omega⟩ hno
            | WL =>
              cases z2 with
              | zero =>
                have hstep' : some (GuardedStackState.mk .mDR (pushOL 2 ((.WL, d2) :: r2)) (pushOR 1 R1)) = some s' := by
                  simpa [popL1] using hstep
                injection hstep' with h'; subst h'
                have henc : encGuardedHalf specL ((.Z, 2) :: (.WL, d2) :: r2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.WL, d2) :: r2))) := by
                  rw [encL_cons]; rfl
                exact finish000 hrest henc 3 2 false (by omega) (by omega)
                  (hu_prefix_eq specL [(.Z, 2)] [(.O, 1)] ((.WL, d2) :: r2)
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]))
                  (fun h => by cases h)
              | succ z3 =>
                have hstep' : some (GuardedStackState.mk .mDR (pushOL 2 ((.Z, z3) :: (.WL, d2) :: r2)) (pushOR 1 R1)) = some s' := by
                  simpa [popL1] using hstep
                injection hstep' with h'; subst h'
                have hL3v : validL ((.Z, z3) :: (.WL, d2) :: r2) :=
                  validL_mk_cons (by decide) (fun ⟨_, h, _⟩ => by cases h) hrest
                have henc : encGuardedHalf specL ((.Z, z3 + 3) :: (.WL, d2) :: r2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.Z, z3) :: (.WL, d2) :: r2))) := by
                  rw [encL_cons]; conv_rhs => rw [encL_cons]
                  dsimp only [specL]
                  rw [show z3 + 3 + 1 = 3 + (z3 + 1) by omega, list_pow_add, lbAppend_append]; rfl
                exact finish000 hL3v henc 3 2 (decide (z3 < z3 + 3 ∧ 2 ≤ z3 + 3)) (by omega) (by omega)
                  (Or.inr ⟨[], [(.O, 1)], .Z, z3 + 3, z3, (.WL, d2) :: r2, rfl, rfl,
                    by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩)
                  (fun _ => by simp [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)

/-- **Main One-Sided Word-Stack Simulation Theorem (`one_sided_word_stack_step_sound`)**:
    Every computable macro-step `stepStack s = some s'` preserves `evalOneSidedValid guardSpec`,
    satisfies `UnifiedJBLU` against exact `gsEffCushionLen`, respects `GSFinalStepDir` on every
    mode-orientation flip, and executes `evalStackCfg s [target_tm]⊢^{n} evalStackCfg s'` via
    live inductive multi-step lemmas (`reach_A0_ones`, `reach_D1_frame`, `reach_A1_11`,
    `reach_A1_WL`, and the closed-form exponential `reach_exit_A1z_WR k` with `88 * 2^k - 4*k - 44`). -/
theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true)
    (hstep : stepStack s = some s') :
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
  rw [evalOneSidedValid_iff] at hv
  rcases s with ⟨m, L, R⟩
  rcases hv with ⟨hheadR, hvL, hvR⟩
  dsimp only at hheadR hvL hvR
  cases m with
  | mA0 =>
    simp only [stepStack, Option.some.injEq] at hstep; subst hstep
    rcases finishA0Step_sim L R hvL hvR with ⟨hval', n, hn, hms, hdir, rdR, wrR, peelR, hhuR, dL, hLout, hdL1, hdLn, hrdR, hwrR, _, hRmon, hRflip⟩
    refine ⟨hval', n, ?_, fun _ hfl => ?_, (fun h => by cases h), hms⟩
    · refine ⟨hn, 0, dL, rdR, wrR, false, peelR, hLout ▸ hu_pushOL dL L, hhuR,
        by omega, by omega, by simp, fun heq => ?_, (fun h => by cases h), fun hp => ?_⟩
      · have hmr : modeIsRight (finishA0Step L R).mode = true := heq.symm
        have hcL0 : gsEffCushionLen specL (modePfxL .mA0) L = 0 := (gsEffCushion_vals L R).1
        refine ⟨Or.inr (by dsimp only; rw [hLout, hcL0, bitLen_pushOL_eq]; omega), hRmon hmr⟩
      · cases hm : (finishA0Step L R).mode with
        | mA0 | mDR =>
          have hmr : modeIsRight (finishA0Step L R).mode = true := by simp [hm, modeIsRight]
          have hf := hRmon hmr; rw [hf] at hp; cases hp
        | mA1 | mA1z =>
          have hmr : modeIsRight (finishA0Step L R).mode = false := by simp [hm, modeIsRight]
          have hfl := hRflip hmr
          have hcL0 : gsEffCushionLen specL (modePfxL .mA0) L = 0 := (gsEffCushion_vals L R).1
          have hcR0 : gsEffCushionLen specR (modePfxR .mA0) R = (if R = [] then 0 else 1) := (gsEffCushion_vals L R).2.2.2.2.1
          have hfl' := hfl
          rw [hm] at hfl'
          exact Or.inr ⟨rfl, rfl, by dsimp only; rw [hcL0, hcR0]; omega⟩
    · cases hm : (finishA0Step L R).mode <;> simp [hm, modeIsRight] at hfl
      all_goals simpa [evalStackCfg, mkCfgLB, hm] using hdir
  | mDR =>
    cases R with
    | nil =>
      rcases finishD0Step_sound L [] hvL hvR s' hstep with ⟨hval', n, hn, hms, hdir, hjblu⟩
      have hif0 : (if ([] : List (TokR × ℕ)) = [] then 0 else 0) = 0 := rfl
      rw [hif0] at hjblu
      have hs0 : evalStackCfg ⟨.mDR, L, []⟩ = mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR []) := by
        change (encGuardedHalf specL L {{3}}> (default : ListBlank (Fin 2))) =
          mkCfgLB 3 0 (encGuardedHalf specL L) default
        simp [Cfg.headRight, mkCfgLB, ListBlank.head_default, ListBlank.tail_default]
      refine ⟨hval', n, hjblu, fun _ hfl => ?_, (fun h => by cases h), ?_⟩
      · rw [hs0]; simpa [hfl] using hdir
      · rw [hs0]; exact hms
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O =>
        simp only [stepStack, Option.some.injEq] at hstep; subst hstep
        have hrest : validR rest := by
          cases rest with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact (validR_cons_head hvR).2
        have hval' : evalOneSidedValid guardSpec ⟨.mDR, pushZL (d + 1) L, rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushZL_valid (d + 1) hvL, hrest⟩
        rcases hu_pushZL (d + 1) hvL with ⟨rdL, wrL, peelL, hrdL, hwrL, hpeel, hhuL⟩
        refine ⟨hval', d + 1, ?_, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
        · refine ⟨by omega, rdL, wrL, d + 1, 0, peelL, false, hhuL,
            hu_prefix_eq specR [(.O, d)] [] rest (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl,
            by omega, by omega, by simp,
            fun _ => ⟨by
              cases L with
              | nil => exact Or.inl rfl
              | cons fL rL =>
                right; change 0 + guardedStackBitLen specL (fL :: rL) ≤ 0 + guardedStackBitLen specL (pushZL (d + 1) (fL :: rL))
                rw [bitLen_pushZL_eq (d + 1) hvL (List.cons_ne_nil fL rL)]; omega, rfl⟩,
            fun hp => by
              rcases hpeel with hpf | ⟨_, hlt⟩
              · rw [hpf] at hp; cases hp
              · exact Or.inl (by change 0 + guardedStackBitLen specL L < 0 + guardedStackBitLen specL (pushZL (d + 1) L); omega),
            (fun h => by cases h)⟩
        · have h := reach_D1_frame d (encGuardedHalf specL L) (encGuardedHalf specR rest)
          change ((encGuardedHalf specL L) {{3}}> (encGuardedHalf specR ((.O, d) :: rest))) [target_tm]⊢^{d + 1}
            ((encGuardedHalf specL (pushZL (d + 1) L)) {{3}}> encGuardedHalf specR rest)
          rw [encL_pushZL, encR_cons]; exact h
      | WR =>
        rcases validR_WR_head_O hvR with ⟨dr, r2, hrest_eq, hrest⟩
        have hstep1 (tailR : List (TokR × ℕ)) :
            ((encGuardedHalf specL L) {{3}}> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR tailR)))
              [target_tm]⊢^{1} mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 L)) (encGuardedHalf specR tailR) := by
          have hcfg : ((encGuardedHalf specL L) {{3}}> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR tailR))) =
              mkCfgLB 3 1 (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR tailR) := by
            simp [Cfg.headRight, mkCfgLB]
          rw [hcfg, encL_pushZL, list_pow_one]
          exact ms_step_left (step_R (q := 3) (h := 1) rfl _ _) (ms_zero _)
        cases d with
        | zero =>
          have hR_eq : encGuardedHalf specR ((.WR, 0) :: rest) =
              (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest) := by
            rw [encR_cons]; rfl
          have ht_r : ∀ X, modeIsRight (finishA0Step X rest).mode = true := by
            intro X; rw [hrest_eq]; rfl
          exact step_mDR_WR01_sound L ((.WR, 0) :: rest) rest s' hvL hrest ht_r
            (fun h => ⟨_, _, by omega, by omega, hu_R_cons_WR0 h⟩)
            (hR_eq ▸ hstep1 rest) hstep
        | succ d1 => cases d1 with
          | zero =>
            have hvt : validR ((.WR, 0) :: rest) := validR_WR_count hvR 0
            have hR_eq : encGuardedHalf specR ((.WR, 1) :: rest) =
                (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, 0) :: rest)) := by
              rw [encR_cons, encR_cons]; rfl
            have ht_r : ∀ X, modeIsRight (finishA0Step X ((.WR, 0) :: rest)).mode = true := by
              intro X; rfl
            exact step_mDR_WR01_sound L ((.WR, 1) :: rest) ((.WR, 0) :: rest) s' hvL hvt ht_r
              (fun h => hu_R_inc_WR0 h)
              (hR_eq ▸ hstep1 ((.WR, 0) :: rest)) hstep
          | succ d2 =>
            set tailR := (.WR, d2 + 1) :: rest
            have hvTailR : validR tailR := validR_WR_count hvR (d2 + 1)
            have hR_eq : encGuardedHalf specR ((.WR, d2 + 2) :: rest) =
                (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR tailR) := by
              rw [encR_cons, encR_cons]; rfl
            dsimp only [stepStack] at hstep
            cases hb2 : (popL1 L).1 with
            | true =>
              have hO : ∃ ok rL, L = (.O, ok) :: rL := by
                cases L with
                | nil => simp [popL1] at hb2
                | cons fL rL =>
                  rcases fL with ⟨tL, ok⟩
                  cases tL with
                  | O => exact ⟨ok, rL, rfl⟩
                  | Z | WL => cases ok <;> simp [popL1] at hb2
              rcases hO with ⟨ok, rL, rfl⟩
              have hstep' : (match (generalizing := false) d2 with
                  | 0 => some (GuardedStackState.mk .mDR (pushOL 5 ((.O, ok) :: rL)) (pushOR 1 rest))
                  | 1 => some (GuardedStackState.mk .mA1 (pushOL 4 ((.O, ok) :: rL)) (pushOR 3 rest))
                  | d' + 2 => some (GuardedStackState.mk .mA1 (pushOL 4 ((.O, ok) :: rL)) (pushOR 3 ((.WR, d') :: rest)))) = some s' := by
                cases ok <;> (simp only [popL1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep; exact hstep)
              have hL1 : encGuardedHalf specL ((.O, ok) :: rL) =
                  (1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL) := by
                rw [encL_cons]; rfl
              cases d2 with
              | zero =>
                injection hstep' with h'; subst h'
                have hcfg : ((encGuardedHalf specL ((.O, ok) :: rL)) {{3}}> encGuardedHalf specR ((.WR, 2) :: rest)) =
                    mkCfgLB 3 1 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))
                      ([0, 1, 0] +> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest))) := by
                  rw [hL1, encR_cons]; simp [Cfg.headRight, mkCfgLB, specR, list_pow_succ, list_pow_zero]
                have h10 := reach_D1_wr1_10 (onesBits ok +> encGuardedHalf specL rL)
                  ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest))
                have h9 := reach_A0_ones 3 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))
                  ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest))
                have h6 := reach_A0_wr0 (onesBits 3 +> ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL)))
                  (encGuardedHalf specR rest)
                have h10_9 : (mkCfgLB 3 1 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))
                    ([0, 1, 0] +> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)))) [target_tm]⊢^{19}
                    mkCfgLB 0 0 (onesBits 3 +> ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL)))
                      ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest)) :=
                  ms_congr (ms_trans h10 h9) (by omega)
                have hreach : ((encGuardedHalf specL ((.O, ok) :: rL)) {{3}}> encGuardedHalf specR ((.WR, 2) :: rest)) [target_tm]⊢^{25}
                    evalStackCfg ⟨.mDR, pushOL 5 ((.O, ok) :: rL), pushOR 1 rest⟩ := by
                  rw [hcfg]
                  have htot := ms_congr (n := 25) (ms_trans h10_9 h6.1) (by omega)
                  have hdstL : (1 : Fin 2) >> ((1 : Fin 2) >> (onesBits 3 +> ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL)))) =
                      encGuardedHalf specL (pushOL 5 ((.O, ok) :: rL)) := by
                    rw [encL_pushOL, hL1]; rfl
                  have hdstR : (1 : Fin 2) >> encGuardedHalf specR rest = encGuardedHalf specR (pushOR 1 rest) := by
                    rw [encR_pushOR]; rfl
                  simpa [evalStackCfg, hdstL, hdstR] using htot
                refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 5 hvL, pushOR_valid 1 hrest⟩,
                  25,
                  ⟨by omega, 0, 5, 6, 1, false, false, hu_pushOL 5 ((.O, ok) :: rL),
                    Or.inr ⟨[(.WR, 2)], [], .O, dr, dr + 1, r2, by rw [hrest_eq]; rfl, by rw [hrest_eq]; rfl,
                      by simp [specR], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                      by simp [show ¬ (dr + 1 < dr) by omega]⟩,
                    by omega, by omega, by simp,
                    fun _ => ⟨Or.inr (by dsimp only [gsEffCushionLen, modePfxL]; rw [bitLen_pushOL_eq]; omega), rfl⟩,
                    (fun h => by cases h), (fun h => by cases h)⟩,
                  (fun _ h => by cases h), (fun h => by cases h), hreach⟩
              | succ d2' =>
                set Rtail := match d2' with | 0 => rest | d' + 1 => (.WR, d') :: rest
                have hvRtail : validR Rtail := by
                  cases d2' with | zero => exact hrest | succ d' => exact validR_WR_count hvR d'
                have hstep'' : some (GuardedStackState.mk .mA1 (pushOL 4 ((.O, ok) :: rL)) (pushOR 3 Rtail)) = some s' := by
                  cases d2' <;> exact hstep'
                injection hstep'' with h'; subst h'
                have hRexp : encGuardedHalf specR ((.WR, d2' + 3) :: rest) =
                    (1 : Fin 2) >> ([0, 1, 0] +> ([1, 0, 1, 0] +> encGuardedHalf specR Rtail)) := by
                  cases d2' with
                  | zero => rw [encR_cons]; rfl
                  | succ d' => rw [encR_cons, encR_cons]; rfl
                have hcfg : ((encGuardedHalf specL ((.O, ok) :: rL)) {{3}}> encGuardedHalf specR ((.WR, d2' + 3) :: rest)) =
                    mkCfgLB 3 1 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))
                      ([0, 1, 0] +> ([1, 0, 1, 0] +> encGuardedHalf specR Rtail)) := by
                  rw [hL1, hRexp]; simp [Cfg.headRight, mkCfgLB]
                have h10 := reach_D1_wr1_10 (onesBits ok +> encGuardedHalf specL rL) ([1, 0, 1, 0] +> encGuardedHalf specR Rtail)
                have h9 := reach_A0_ones 3 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL)) ([1, 0, 1, 0] +> encGuardedHalf specR Rtail)
                have h11 := reach_A0_wr2_to_A1 (onesBits 3 +> ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))) (encGuardedHalf specR Rtail)
                have h19 : (mkCfgLB 3 1 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))
                    ([0, 1, 0] +> ([1, 0, 1, 0] +> encGuardedHalf specR Rtail))) [target_tm]⊢^{19}
                    mkCfgLB 0 0 (onesBits 3 +> ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL)))
                      ([1, 0, 1, 0] +> encGuardedHalf specR Rtail) := ms_congr (ms_trans h10 h9) (by omega)
                have hhuR_wr : ∃ peelR, HalfUpdate specR ((.WR, d2' + 3) :: rest) (pushOR 3 Rtail) 8 3 peelR := by
                  cases d2' with
                  | zero => exact ⟨false, Or.inr ⟨[(.WR, 3)], [], .O, dr, dr + 3, r2,
                      by rw [hrest_eq]; rfl, by dsimp only [Rtail]; rw [hrest_eq]; rfl, by simp [specR],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                      by simp [show ¬ (dr + 3 < dr) by omega]⟩⟩
                  | succ d' => exact ⟨decide (d' < d' + 4 ∧ 2 ≤ d' + 4),
                      Or.inr ⟨[], [(.O, 2)], .WR, d' + 4, d', rest, rfl, rfl, by simp [specR],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩⟩
                rcases hhuR_wr with ⟨peelR, hhuR'⟩
                have hbit_Rtail : guardedStackBitLen specR ((.WR, d2' + 3) :: rest) =
                    8 + guardedStackBitLen specR Rtail := by
                  cases d2' <;> (simp [Rtail, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)
                refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 4 hvL, pushOR_valid 3 hvRtail⟩,
                  30,
                  ⟨by omega, 0, 4, 8, 3, false, peelR, hu_pushOL 4 ((.O, ok) :: rL), hhuR',
                    by omega, by omega, by simp, (fun h => by cases h), (fun h => by cases h),
                    fun _ => Or.inr ⟨rfl, rfl, by
                      change 0 + 0 + guardedStackBitLen specL ((.O, ok) :: rL) + guardedStackBitLen specR ((.WR, d2' + 3) :: rest) ≤
                        1 + 0 + guardedStackBitLen specL (pushOL 4 ((.O, ok) :: rL)) + guardedStackBitLen specR (pushOR 3 Rtail)
                      rw [bitLen_pushOL_eq, bitLen_pushOR_eq, hbit_Rtail]; omega⟩⟩,
                  fun _ _ => by rw [evalStackCfg, hcfg]; exact gsDir_congr (gsDir_trans (by omega) h19 h11.2) (by omega),
                  (fun h => by cases h),
                  by rw [evalStackCfg, hcfg]
                     have hdstL : (1 : Fin 2) >> (onesBits 3 +> ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))) =
                         encGuardedHalf specL (pushOL 4 ((.O, ok) :: rL)) := by rw [encL_pushOL, hL1]; rfl
                     have hdstR : [1, 1, 1] +> encGuardedHalf specR Rtail = encGuardedHalf specR (pushOR 3 Rtail) := by
                       rw [encR_pushOR]; rfl
                     have htot := ms_congr (n := 30) (ms_trans h19 h11.1) (by omega)
                     change (mkCfgLB 3 1 ((1 : Fin 2) >> (onesBits ok +> encGuardedHalf specL rL))
                       ([0, 1, 0] +> ([1, 0, 1, 0] +> encGuardedHalf specR Rtail))) [target_tm]⊢^{30}
                       mkCfgLB 0 1 (encGuardedHalf specL (pushOL 4 ((.O, ok) :: rL))) (encGuardedHalf specR (pushOR 3 Rtail))
                     rw [← hdstL, ← hdstR]; exact htot⟩
            | false =>
              cases hb3 : (popL1 (popL1 L).2).1 with
              | true =>
                have hZO : ∃ ok r2L, L = (.Z, 0) :: (.O, ok) :: r2L := by
                  cases L with
                  | nil => simp [popL1] at hb3
                  | cons fL rL =>
                    rcases fL with ⟨tL, dL⟩
                    cases tL with
                    | O => cases dL <;> simp [popL1] at hb2
                    | WL => cases dL <;> (dsimp only [popL1] at hb3; rw [pushZL2_pushOL1] at hb3; simp [popL1] at hb3)
                    | Z => cases dL with
                      | succ dz => cases dz <;> simp [popL1] at hb3
                      | zero =>
                        cases rL with
                        | nil => simp [popL1] at hb3
                        | cons f2 r2L =>
                          rcases f2 with ⟨t2, ok⟩
                          cases t2 with
                          | O => exact ⟨ok, r2L, rfl⟩
                          | Z => cases ok <;> simp [popL1] at hb3
                          | WL => cases ok <;> simp [popL1] at hb3
                rcases hZO with ⟨ok, r2L, rfl⟩
                have hrestL : validL ((.O, ok) :: r2L) := (validL_cons_head hvL).2.2
                have hst1 := hR_eq ▸ hstep1 tailR
                cases ok with
                | zero =>
                  have hsw0 : sweepA1OInto r2L (pushOR 3 tailR) false = ⟨.mA1, r2L, pushOR 3 tailR⟩ :=
                    sweepA1OInto_false_of_O_succ_ne r2L _ (fun d' r' heq => by
                      subst heq; exact absurd rfl (validL_cons_head hrestL).1)
                  simp only [popL1, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
                  rw [hsw0] at hstep; subst hstep
                  have h3 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.O, 0) :: r2L))) (encGuardedHalf specR tailR))
                      [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL r2L) (encGuardedHalf specR (pushOR 3 tailR)) := by
                    rw [encL_pushZL, list_pow_one, encL_cons, encL_cons, encR_pushOR]
                    exact (reach_D0_001 _ _).1
                  have hdir3 := (reach_D0_001 (encGuardedHalf specL r2L) (encGuardedHalf specR tailR)).2
                  refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), validL_tail hrestL, pushOR_valid 3 hvTailR⟩,
                    4,
                    ⟨by omega, 2, 0, 2, 3, false, decide (d2 + 1 < d2 + 2 ∧ 2 ≤ d2 + 2),
                      hu_prefix_eq specL [(.Z, 0), (.O, 0)] [] r2L
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
                      Or.inr ⟨[], [(.O, 2)], .WR, d2 + 2, d2 + 1, rest, rfl, rfl, by simp [specR],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩,
                      by omega, by omega, by simp, (fun h => by cases h), (fun h => by cases h),
                      fun _ => Or.inl (by
                        dsimp only [gsEffCushionLen, modePfxR, tailR]
                        rw [bitLen_pushOR_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)⟩,
                    fun _ _ => gsDir_congr (gsDir_trans (m := 1) (n := 3) (by omega) hst1 (by
                      change GSFinalStepDir target_tm (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 1) :: (.O, 0) :: r2L)) (encGuardedHalf specR tailR)) 3 Dir.left
                      rw [encL_cons, encL_cons]; exact hdir3)) (by omega),
                    (fun h => by cases h), ms_trans hst1 h3⟩
                | succ ok1 =>
                  cases ok1 with
                  | zero =>
                    have hsw0 : sweepA1OInto ((.O, 0) :: r2L) (pushOR 3 tailR) false = ⟨.mA1, (.O, 0) :: r2L, pushOR 3 tailR⟩ := rfl
                    simp only [popL1, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
                    rw [hsw0] at hstep; subst hstep
                    have hr2v : validL ((.O, 0) :: r2L) := by
                      cases r2L with
                      | nil => exact ⟨rfl, rfl⟩
                      | cons _ _ => exact validL_mk_cons (validL_cons_head hrestL).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrestL).2.2
                    have h3 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.O, 1) :: r2L))) (encGuardedHalf specR tailR))
                        [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL ((.O, 0) :: r2L)) (encGuardedHalf specR (pushOR 3 tailR)) := by
                      rw [encL_pushZL, list_pow_one, encL_cons, encL_cons, encL_cons, encR_pushOR]
                      exact (reach_D0_001 ((1 : Fin 2) >> encGuardedHalf specL r2L) (encGuardedHalf specR tailR)).1
                    have hdir3 := (reach_D0_001 ((1 : Fin 2) >> encGuardedHalf specL r2L) (encGuardedHalf specR tailR)).2
                    refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), hr2v, pushOR_valid 3 hvTailR⟩,
                      4,
                      ⟨by omega, 3, 1, 2, 3, false, decide (d2 + 1 < d2 + 2 ∧ 2 ≤ d2 + 2),
                        hu_prefix_eq specL [(.Z, 0), (.O, 1)] [(.O, 0)] r2L
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                        Or.inr ⟨[], [(.O, 2)], .WR, d2 + 2, d2 + 1, rest, rfl, rfl, by simp [specR],
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩,
                        by omega, by omega, by simp, (fun h => by cases h), (fun h => by cases h),
                        fun _ => Or.inl (by
                          dsimp only [gsEffCushionLen, modePfxR, tailR]
                          rw [bitLen_pushOR_eq]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)⟩,
                      fun _ _ => gsDir_congr (gsDir_trans (m := 1) (n := 3) (by omega) hst1 (by
                        change GSFinalStepDir target_tm (mkCfgLB 3 0 (encGuardedHalf specL ((.Z, 1) :: (.O, 1) :: r2L)) (encGuardedHalf specR tailR)) 3 Dir.left
                        rw [encL_cons, encL_cons]; exact hdir3)) (by omega),
                      (fun h => by cases h), ms_trans hst1 h3⟩
                  | succ ok2 =>
                    simp only [popL1, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
                    have hvL3 : validL ((.O, ok2 + 1) :: r2L) := by
                      cases r2L with
                      | nil => exact ⟨rfl, rfl⟩
                      | cons _ _ => exact validL_mk_cons (validL_cons_head hrestL).1 (fun ⟨hc, _⟩ => by cases hc) (validL_cons_head hrestL).2.2
                    set cnt := ok2 + 2
                    set pairs := cnt / 2
                    have hp1 : 1 ≤ pairs := by omega
                    have hswdef : sweepA1OInto ((.O, ok2 + 1) :: r2L) (pushOR 3 tailR) false =
                        ⟨.mA1z, (if cnt % 2 = 0 then r2L else (.O, 0) :: r2L),
                          pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))⟩ := by
                      simp only [sweepA1OInto, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
                    have hval' := (sweepA1OInto_sim ((.O, ok2 + 1) :: r2L) (pushOR 3 tailR) false hvL3 (pushOR_valid 3 hvTailR)).1
                    have h3 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 ((.Z, 0) :: (.O, ok2 + 2) :: r2L))) (encGuardedHalf specR tailR))
                        [target_tm]⊢^{3} mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok2 + 1) :: r2L)) (encGuardedHalf specR (pushOR 3 tailR)) := by
                      rw [encL_pushZL, list_pow_one, encL_cons, encL_cons, encL_cons, encR_pushOR]
                      exact (reach_D0_001 _ _).1
                    have hLsrc : onesBits (2 * pairs) +> encGuardedHalf specL (if cnt % 2 = 0 then r2L else (.O, 0) :: r2L) =
                        encGuardedHalf specL ((.O, ok2 + 1) :: r2L) := by
                      split_ifs with he
                      · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul, show 2 * pairs = ok2 + 2 by omega]
                      · simp [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul]
                        change onesBits (2 * pairs) +> (onesBits 1 +> encGuardedHalf specL r2L) = _
                        rw [← lbAppend_append, ← list_pow_add]
                        exact congrArg (fun u => onesBits u +> encGuardedHalf specL r2L) (by dsimp only [pairs, cnt] at he ⊢; omega)
                    have hRdst : (([0, 1] : List (Fin 2)) ^ pairs) +> encGuardedHalf specR (pushOR 3 tailR) =
                        (0 : Fin 2) >> encGuardedHalf specR (pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))) := by
                      have hp : pairs = (pairs - 1) + 1 := by omega
                      conv_lhs => rw [hp]
                      rw [rep01_eq_z_wr, encR_pushWR]; conv_rhs => rw [encR_pushOR]
                      dsimp only [wrBits]; rfl
                    have hmsS : (mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok2 + 1) :: r2L)) (encGuardedHalf specR (pushOR 3 tailR)))
                        [target_tm]⊢^{2 * pairs} evalStackCfg (sweepA1OInto ((.O, ok2 + 1) :: r2L) (pushOR 3 tailR) false) := by
                      have hA := reach_A1_11 pairs (encGuardedHalf specL (if cnt % 2 = 0 then r2L else (.O, 0) :: r2L)) (encGuardedHalf specR (pushOR 3 tailR))
                      rw [hLsrc, hRdst] at hA; rw [hswdef]; exact hA
                    have hdirS : GSFinalStepDir target_tm
                        (mkCfgLB 0 1 (encGuardedHalf specL ((.O, ok2 + 1) :: r2L)) (encGuardedHalf specR (pushOR 3 tailR)))
                        (2 * pairs) Dir.left := by
                      have hd := reach_A1_11_dir (pairs - 1) (encGuardedHalf specL (if cnt % 2 = 0 then r2L else (.O, 0) :: r2L)) (encGuardedHalf specR (pushOR 3 tailR))
                      have hL' : onesBits (2 * (pairs - 1 + 1)) +> encGuardedHalf specL (if cnt % 2 = 0 then r2L else (.O, 0) :: r2L) =
                          encGuardedHalf specL ((.O, ok2 + 1) :: r2L) := by
                        rw [show 2 * (pairs - 1 + 1) = 2 * pairs by omega]; exact hLsrc
                      rw [hL'] at hd; exact gsDir_congr hd (by omega)
                    have hR4 : pushOR 1 (pushOR 3 tailR) = (.O, 3) :: tailR := rfl
                    have hbitR_out : guardedStackBitLen specR (pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))) =
                        2 * (pairs - 1) + 4 + guardedStackBitLen specR tailR := by
                      rw [hR4, (bitLen_pushWR_ge (pairs - 1) ((.O, 3) :: tailR)).2.2 (by simp)]
                      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
                    have hhuR_sw : HalfUpdate specR ((.WR, d2 + 2) :: rest) (pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR)))
                        2 (2 * (pairs - 1) + 4) (decide (d2 + 1 < d2 + 2 ∧ 2 ≤ d2 + 2)) := by
                      rw [hR4]
                      cases hm : pairs - 1 with
                      | zero => exact Or.inr ⟨[], [(.O, 3)], .WR, d2 + 2, d2 + 1, rest, rfl, rfl, by simp [specR],
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
                      | succ pk => exact Or.inr ⟨[], [(.WR, pk), (.O, 3)], .WR, d2 + 2, d2 + 1, rest, rfl, rfl, by simp [specR],
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
                    refine ⟨hval', 4 + 2 * pairs, ?_, ?_, (fun h => by cases h),
                      ms_congr (ms_trans (ms_trans hst1 h3) hmsS) (by omega)⟩
                    · rw [hswdef]
                      split_ifs with he
                      · exact ⟨by omega, ok2 + 4, 0, 2, 2 * (pairs - 1) + 4, false,
                          decide (d2 + 1 < d2 + 2 ∧ 2 ≤ d2 + 2),
                          hu_prefix_eq specL [(.Z, 0), (.O, ok2 + 2)] [] r2L
                            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega) rfl,
                          hhuR_sw, by omega, by omega, by simp,
                          (fun h => by cases h), (fun h => by cases h),
                          fun _ => Or.inl (by
                            dsimp only
                            have hcu : gsEffCushionLen specR (modePfxR .mA1z) (pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))) = 1 := by
                              rw [hR4]; cases pairs - 1 <;> rfl
                            rw [hcu, hbitR_out]
                            have hcu0 : gsEffCushionLen specR (modePfxR .mDR) ((.WR, d2 + 2) :: rest) = 0 := rfl
                            rw [hcu0]; simp [tailR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)⟩
                      · exact ⟨by omega, ok2 + 4, 1, 2, 2 * (pairs - 1) + 4, false,
                          decide (d2 + 1 < d2 + 2 ∧ 2 ≤ d2 + 2),
                          hu_prefix_eq specL [(.Z, 0), (.O, ok2 + 2)] [(.O, 0)] r2L
                            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
                            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                          hhuR_sw, by omega, by omega, by simp,
                          (fun h => by cases h), (fun h => by cases h),
                          fun _ => Or.inl (by
                            dsimp only
                            have hcu : gsEffCushionLen specR (modePfxR .mA1z) (pushWR (pairs - 1) (pushOR 1 (pushOR 3 tailR))) = 1 := by
                              rw [hR4]; cases pairs - 1 <;> rfl
                            rw [hcu, hbitR_out]
                            have hcu0 : gsEffCushionLen specR (modePfxR .mDR) ((.WR, d2 + 2) :: rest) = 0 := rfl
                            rw [hcu0]; simp [tailR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)⟩
                    · intro _ _
                      exact gsDir_congr (gsDir_trans (by omega) (ms_trans hst1 h3) hdirS) (by omega)
              | false =>
                set L3 := (popL1 (popL1 L).2).2
                set Rtail := match d2 with | 0 => rest | d' + 1 => (.WR, d') :: rest
                have hvRtail : validR Rtail := by
                  cases d2 with | zero => exact hrest | succ d' => exact validR_WR_count hvR d'
                have hstep' : some (GuardedStackState.mk .mA1 (pushOL 4 L3) (pushOR 3 Rtail)) = some s' := by
                  simpa [hb2, hb3, L3, Rtail] using hstep
                injection hstep' with h'; subst h'
                have hL3v : validL L3 := popL1_valid (popL1_valid hvL)
                have hLenc : encGuardedHalf specL L = (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L3) := by
                  have h1 := encL_popL1 L; simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h1
                  have h2 := encL_popL1 (popL1 L).2; simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h2
                  rw [h1, h2]
                have hRexp : encGuardedHalf specR tailR = [1, 0, 1, 0] +> encGuardedHalf specR Rtail := by
                  cases d2 with
                  | zero => rw [encR_cons]; rfl
                  | succ d' => rw [encR_cons, encR_cons]; rfl
                have hst1 := hR_eq ▸ hstep1 tailR
                have h12 : (mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 L)) (encGuardedHalf specR tailR)) [target_tm]⊢^{12}
                    mkCfgLB 0 0 ([1, 1, 1] +> encGuardedHalf specL L3) ([1, 0, 1, 0] +> encGuardedHalf specR Rtail) := by
                  rw [encL_pushZL, list_pow_one, hLenc, hRexp]
                  exact (reach_D0_000 (encGuardedHalf specL L3) ([1, 0, 1, 0] +> encGuardedHalf specR Rtail)).1
                have h11 := reach_A0_wr2_to_A1 ([1, 1, 1] +> encGuardedHalf specL L3) (encGuardedHalf specR Rtail)
                have h13 : ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR ((.WR, d2 + 2) :: rest)) [target_tm]⊢^{13}
                    mkCfgLB 0 0 ([1, 1, 1] +> encGuardedHalf specL L3) ([1, 0, 1, 0] +> encGuardedHalf specR Rtail) :=
                  ms_trans hst1 h12
                have hRhu : ∃ peelR, HalfUpdate specR ((.WR, d2 + 2) :: rest) (pushOR 3 Rtail) 6 3 peelR := by
                  cases d2 with
                  | zero => exact ⟨false, Or.inr ⟨[(.WR, 2)], [], .O, dr, dr + 3, r2,
                      by rw [hrest_eq]; rfl, by dsimp only [Rtail]; rw [hrest_eq]; rfl, by simp [specR],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
                      by simp [show ¬ (dr + 3 < dr) by omega]⟩⟩
                  | succ d' => exact ⟨decide (d' < d' + 3 ∧ 2 ≤ d' + 3),
                      Or.inr ⟨[], [(.O, 2)], .WR, d' + 3, d', rest, rfl, rfl, by simp [specR],
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩⟩
                rcases hRhu with ⟨peelR, hhuR'⟩
                have hLhu : ∃ rdL wrL peelL, rdL ≤ 6 ∧ wrL ≤ 8 ∧
                    HalfUpdate specL L (pushOL 4 L3) rdL wrL peelL ∧
                    guardedStackBitLen specL L + 2 ≤ guardedStackBitLen specL (pushOL 4 L3) := by
                  cases L with
                  | nil => exact ⟨0, 4, false, by omega, by omega,
                      hu_prefix_nil specL [] [(.O, 3)] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                      by simp [L3, popL1, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]⟩
                  | cons fL rL =>
                    rcases fL with ⟨tL, dL⟩
                    cases tL with
                    | O => cases dL <;> simp [popL1] at hb2
                    | Z => cases dL with
                      | zero =>
                        cases rL with
                        | nil => exact absurd rfl (validL_Z_tail_ne_nil hvL)
                        | cons f2 r2L =>
                          rcases f2 with ⟨t2, d2L⟩
                          cases t2 with
                          | Z => exact absurd rfl (validL_cons_head hvL).1
                          | O => cases d2L <;> simp [popL1] at hb3
                          | WL =>
                            set tWL := match d2L with | 0 => r2L | dw + 1 => (.WL, dw) :: r2L
                            have hpL : pushOL 4 L3 = (.O, 3) :: (.Z, 1) :: pushOL 1 tWL := by
                              cases d2L <;> (dsimp only [L3, popL1]; rw [pushZL2_pushOL1]; rfl)
                            cases d2L with
                            | zero =>
                              cases r2L with
                              | nil =>
                                rw [hpL]
                                exact ⟨5, 7, false, by omega, by omega,
                                  hu_prefix_nil specL [(.Z, 0), (.WL, 0)] [(.O, 3), (.Z, 1), (.O, 0)]
                                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                                  by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]⟩
                              | cons g3 r3L =>
                                rcases g3 with ⟨t3, d3⟩
                                rw [hpL]
                                cases t3 with
                                | O => exact ⟨5, 7, false, by omega, by omega,
                                    Or.inr ⟨[(.Z, 0), (.WL, 0)], [(.O, 3), (.Z, 1)], .O, d3, d3 + 1, r3L, rfl, rfl,
                                      by simp [specL],
                                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                      by simp [show ¬ (d3 + 1 < d3) by omega]⟩,
                                    by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                                | Z | WL => exact ⟨5, 7, false, by omega, by omega,
                                    hu_prefix_eq specL [(.Z, 0), (.WL, 0)] [(.O, 3), (.Z, 1), (.O, 0)] ((_, d3) :: r3L)
                                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                                    by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                            | succ dw =>
                              rw [hpL]
                              exact ⟨5, 7, decide (dw < dw + 1 ∧ 2 ≤ dw + 1), by omega, by omega,
                                Or.inr ⟨[(.Z, 0)], [(.O, 3), (.Z, 1), (.O, 0)], .WL, dw + 1, dw, r2L, rfl, rfl,
                                  by simp [specL],
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩,
                                by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                      | succ d1L => cases d1L with
                        | zero =>
                          cases rL with
                          | nil => exact absurd rfl (validL_Z_tail_ne_nil hvL)
                          | cons f2 r2L =>
                            rcases f2 with ⟨t2, d2L⟩
                            cases t2 with
                            | O => exact ⟨2, 4, false, by omega, by omega,
                                Or.inr ⟨[(.Z, 1)], [], .O, d2L, d2L + 4, r2L, rfl, rfl, by simp [specL],
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                                  by simp [show ¬ (d2L + 4 < d2L) by omega]⟩,
                                by simp [L3, popL1, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                            | Z | WL => exact ⟨2, 4, false, by omega, by omega,
                                hu_prefix_eq specL [(.Z, 1)] [(.O, 3)] ((_, d2L) :: r2L)
                                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                                by simp [L3, popL1, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                        | succ dz =>
                          exact ⟨2, 4, decide (dz < dz + 2 ∧ 2 ≤ dz + 2), by omega, by omega,
                            Or.inr ⟨[], [(.O, 3)], .Z, dz + 2, dz, rL, rfl, rfl, by simp [specL],
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩,
                            by simp [L3, popL1, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                    | WL =>
                      set tWL := match dL with | 0 => rL | dw + 1 => (.WL, dw) :: rL
                      have hpL : pushOL 4 L3 = (.O, 3) :: (.Z, 0) :: pushOL 1 tWL := by
                        cases dL with
                        | zero => change pushOL 4 (popL1 (pushZL 2 (pushOL 1 rL))).2 = _; rw [popL1_pushZL2_pushOL1]; rfl
                        | succ dw => change pushOL 4 (popL1 (pushZL 2 (pushOL 1 ((.WL, dw) :: rL)))).2 = _; rw [popL1_pushZL2_pushOL1]; rfl
                      cases dL with
                      | zero =>
                        cases rL with
                        | nil =>
                          rw [hpL]
                          exact ⟨4, 6, false, by omega, by omega,
                            hu_prefix_nil specL [(.WL, 0)] [(.O, 3), (.Z, 0), (.O, 0)]
                              (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                              (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                            by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]⟩
                        | cons g3 r3L =>
                          rcases g3 with ⟨t3, d3⟩
                          rw [hpL]
                          cases t3 with
                          | O => exact ⟨4, 6, false, by omega, by omega,
                              Or.inr ⟨[(.WL, 0)], [(.O, 3), (.Z, 0)], .O, d3, d3 + 1, r3L, rfl, rfl,
                                by simp [specL],
                                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                                by simp [show ¬ (d3 + 1 < d3) by omega]⟩,
                              by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                          | Z | WL => exact ⟨4, 6, false, by omega, by omega,
                              hu_prefix_eq specL [(.WL, 0)] [(.O, 3), (.Z, 0), (.O, 0)] ((_, d3) :: r3L)
                                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                              by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                      | succ dw =>
                        rw [hpL]
                        exact ⟨4, 6, decide (dw < dw + 1 ∧ 2 ≤ dw + 1), by omega, by omega,
                          Or.inr ⟨[], [(.O, 3), (.Z, 0), (.O, 0)], .WL, dw + 1, dw, rL, rfl, rfl,
                            by simp [specL],
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩,
                          by simp [tWL, pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩
                rcases hLhu with ⟨rdL, wrL, peelL, hrdL, hwrL, hhuL', hbitL⟩
                have hbitR : guardedStackBitLen specR ((.WR, d2 + 2) :: rest) =
                    6 + guardedStackBitLen specR Rtail := by
                  cases d2 <;> (simp [Rtail, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)
                have hL_ne : pushOL 4 L3 ≠ [] := by
                  cases L3 with | nil => simp [pushOL] | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> simp [pushOL]
                have hcL' : gsEffCushionLen specL (modePfxL .mA1) (pushOL 4 L3) = 1 := by
                  cases h : pushOL 4 L3 with | nil => exact absurd h hL_ne | cons _ _ => rfl
                refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 4 hL3v, pushOR_valid 3 hvRtail⟩,
                  24,
                  ⟨by omega, rdL, wrL, 6, 3, peelL, peelR, hhuL', hhuR',
                    by omega, by omega,
                    by rintro ⟨⟨_, hng⟩, _⟩; exact hng (by rw [hcL']; change 0 + guardedStackBitLen specL L < 1 + guardedStackBitLen specL (pushOL 4 L3); omega),
                    (fun h => by cases h),
                    fun _ => Or.inl (by rw [hcL']; change 0 + guardedStackBitLen specL L < 1 + guardedStackBitLen specL (pushOL 4 L3); omega),
                    fun _ => Or.inr ⟨rfl, rfl, by
                      rw [hcL']
                      change 0 + 0 + guardedStackBitLen specL L + guardedStackBitLen specR ((.WR, d2 + 2) :: rest) ≤
                        1 + 0 + guardedStackBitLen specL (pushOL 4 L3) + guardedStackBitLen specR (pushOR 3 Rtail)
                      rw [bitLen_pushOR_eq, hbitR]; omega⟩⟩,
                  fun _ _ => gsDir_congr (gsDir_trans (by omega) h13 h11.2) (by omega),
                  (fun h => by cases h),
                  by have hdstL : (1 : Fin 2) >> ([1, 1, 1] +> encGuardedHalf specL L3) = encGuardedHalf specL (pushOL 4 L3) := by
                       rw [encL_pushOL]; rfl
                     have hdstR : [1, 1, 1] +> encGuardedHalf specR Rtail = encGuardedHalf specR (pushOR 3 Rtail) := by
                       rw [encR_pushOR]; rfl
                     change ((encGuardedHalf specL L) {{3}}> encGuardedHalf specR ((.WR, d2 + 2) :: rest)) [target_tm]⊢^{24}
                       mkCfgLB 0 1 (encGuardedHalf specL (pushOL 4 L3)) (encGuardedHalf specR (pushOR 3 Rtail))
                     rw [← hdstL, ← hdstR]
                     exact ms_congr (n := 24) (ms_trans h13 h11.1) (by omega)⟩
  | mA1 =>
    cases L with
    | nil =>
      exact step_A1_fallback_sound [] R false hvL hvR (fun h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) s' hstep
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => cases d with
        | succ d' =>
          simp only [stepStack, Option.some.injEq] at hstep; subst hstep
          rcases sweepA1OInto_sim ((.O, d' + 1) :: rest) R false hvL hvR with
            ⟨hval', n, hms, hdir, rdL, wrL, wrR, hhuL, hhuR, hrdL, hwrL, hwrR, _, hRmon⟩
          have hmode : (sweepA1OInto ((.O, d' + 1) :: rest) R false).mode = .mA1z := by
            dsimp only [sweepA1OInto]; split_ifs <;> rfl
          refine ⟨hval', n,
            ⟨by have := (hdir rfl).1; omega, rdL, wrL, 0, wrR, false, false, hhuL, hhuR,
              by omega, by omega, by simp,
              fun _ => ⟨by have hc : gsEffCushionLen specR (modePfxR .mA1) R = 0 := rfl; simpa [hc] using hRmon, rfl⟩,
              (fun h => by cases h), (fun h => by cases h)⟩,
            (fun h => by cases h),
            (fun _ h => by dsimp only [modeIsRight] at h; rw [hmode] at h; cases h), hms⟩
        | zero =>
          exact step_A1_fallback_sound ((.O, 0) :: rest) R false hvL hvR (fun h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) s' hstep
      | Z =>
        exact step_A1_fallback_sound ((.Z, d) :: rest) R false hvL hvR (fun h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) s' hstep
      | WL =>
        cases R with
        | nil =>
          simp only [stepStack, Option.some.injEq] at hstep; subst hstep
          have hrest : validL rest := validL_tail hvL
          have hms := reach_A1_WL (d + 1) (encGuardedHalf specL rest) default
          refine ⟨(evalOneSidedValid_iff _).mpr ⟨by simp, hrest, ⟨rfl, rfl⟩⟩, 16 * (d + 1),
            ⟨by omega, 4 * (d + 1), 0, 0, 4 * (d + 1), false, false,
              hu_prefix_eq specL [(.WL, d)] [] rest (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
              hu_prefix_eq specR [] [(.O, 4 * d + 3)] [] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega),
              by omega, by omega, by simp,
              fun _ => ⟨Or.inr (by simp [gsEffCushionLen, modePfxR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]; try omega), rfl⟩,
              (fun h => by cases h), (fun h => by cases h)⟩,
            (fun h => by cases h), (fun _ h => by cases h), ?_⟩
          have hdst : (encGuardedHalf specR [(.O, 4 * d + 3)]) = onesBits (4 * (d + 1)) +> default := by
            rw [encR_cons, encR_nil]; rfl
          change (mkCfgLB 0 1 (encGuardedHalf specL ((.WL, d) :: rest)) default) [target_tm]⊢^{16 * (d + 1)}
            mkCfgLB 0 1 (encGuardedHalf specL rest) ((0 : Fin 2) >> encGuardedHalf specR [(.O, 4 * d + 3)])
          rw [encL_cons, hdst]
          simpa [specL, ListBlank.cons_zero_default] using hms
        | cons r0 rs =>
          simp only [stepStack, Option.some.injEq] at hstep; subst hstep
          set tail := match d with | 0 => rest | d' + 1 => (.WL, d') :: rest
          have htailv : validL tail := by
            cases d with | zero => exact validL_tail hvL | succ d' => exact validL_WL_dec hvL
          have h9 := reach_A1_000 ((1 : Fin 2) >> encGuardedHalf specL tail) (encGuardedHalf specR (r0 :: rs))
          have hsrcL : encGuardedHalf specL ((.WL, d) :: rest) =
              (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail))) := by
            cases d with
            | zero => rw [encL_cons]; rfl
            | succ d' => rw [encL_cons, encL_cons]; rfl
          have hdstL : (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL tail)) =
              encGuardedHalf specL (pushOL 3 tail) := by
            rw [encL_pushOL]; rfl
          have hdstR : (1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (r0 :: rs)) =
              encGuardedHalf specR (pushOR 1 (pushOR 1 (r0 :: rs))) := by
            rw [pushOR_1_1, encR_pushOR]; rfl
          have hhuL_wl : ∃ peelL, HalfUpdate specL ((.WL, d) :: rest) (pushOL 3 tail) 4 3 peelL := by
            cases d with
            | zero =>
              cases rest with
              | nil => exact ⟨false, hu_prefix_nil specL [(.WL, 0)] [(.O, 2)]
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])⟩
              | cons g3 r3 =>
                rcases g3 with ⟨t3, d3⟩
                cases t3 with
                | O => exact ⟨false, Or.inr ⟨[(.WL, 0)], [], .O, d3, d3 + 3, r3, rfl, rfl, by simp [specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
                    by simp [show ¬ (d3 + 3 < d3) by omega]⟩⟩
                | Z | WL => exact ⟨false, hu_prefix_eq specL [(.WL, 0)] [(.O, 2)] ((_, d3) :: r3)
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])⟩
            | succ d' => exact ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.O, 2)], .WL, d' + 1, d', rest, rfl, rfl, by simp [specL],
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩⟩
          rcases hhuL_wl with ⟨peelL, hhuL⟩
          have hbit_tail : guardedStackBitLen specL ((.WL, d) :: rest) = 4 + guardedStackBitLen specL tail := by
            cases d <;> (simp [tail, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
          refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), pushOL_valid 3 htailv,
              pushOR_valid 1 (pushOR_valid 1 hvR)⟩,
            9,
            ⟨by omega, 4, 3, 0, 2, peelL, false, hhuL,
              (pushOR_1_1 (r0 :: rs)).symm ▸ hu_pushOR 2 (r0 :: rs),
              by omega, by omega, by simp, (fun h => by cases h),
              fun _ => Or.inr ⟨rfl, rfl, by
                change 1 + 0 + guardedStackBitLen specL ((.WL, d) :: rest) + guardedStackBitLen specR (r0 :: rs) ≤
                  0 + 0 + guardedStackBitLen specL (pushOL 3 tail) + guardedStackBitLen specR (pushOR 1 (pushOR 1 (r0 :: rs)))
                rw [bitLen_pushOL_eq, pushOR_1_1, bitLen_pushOR_eq, hbit_tail]; omega⟩,
              (fun h => by cases h)⟩,
            (fun h => by cases h),
            fun _ _ => by change GSFinalStepDir target_tm (mkCfgLB 0 1 (encGuardedHalf specL ((.WL, d) :: rest)) _) 9 Dir.right; rw [hsrcL]; exact h9.2,
            by change (mkCfgLB 0 1 (encGuardedHalf specL ((.WL, d) :: rest)) (encGuardedHalf specR (r0 :: rs))) [target_tm]⊢^{9}
                 (encGuardedHalf specL (pushOL 3 tail) {{3}}> encGuardedHalf specR (pushOR 1 (pushOR 1 (r0 :: rs))))
               rw [hsrcL, ← hdstL, ← hdstR]; exact h9.1⟩
  | mA1z =>
    have hRne : R ≠ [] := hheadR rfl
    cases L with
    | nil =>
      cases R with
      | nil => exact absurd rfl hRne
      | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | WR =>
          rcases validR_WR_head_O hvR with ⟨_, _, _, hrest⟩
          by_cases hodd : d % 2 = 1
          · simp only [stepStack, hodd, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            set k := (d - 1) / 2
            have hdk : d = 2 * k + 1 := by omega
            have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            have hlin : ∀ m : ℕ, 12 * m + 16 ≤ 88 * 2 ^ m - 28 := by
              intro m; induction m with
              | zero => decide
              | succ m ih =>
                have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
                omega
            have hlk := hlin k
            set n := 88 * 2 ^ k - 4 * k - 44
            have hreach := reach_exit_A1z_WR k (encGuardedHalf specR rest)
            have hblL : guardedStackBitLen specL (loutExp k) = 8 * k + 10 := by
              cases k with
              | zero => rfl
              | succ m => simp [loutExp, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            have hval' : evalOneSidedValid guardSpec ⟨.mDR, loutExp k, rest⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), loutExp_valid k, hrest⟩
            have hsrcR : encGuardedHalf specR ((.WR, d) :: rest) = wrBits (2 * k + 2) +> encGuardedHalf specR rest := by
              rw [encR_cons, hdk]; rfl
            refine ⟨hval', n,
              ⟨by omega, 0, 8 * k + 10, 4 * k + 4, 0, false, false,
                hu_prefix_nil specL [] (loutExp k) rfl hblL.symm,
                hu_prefix_eq specR [(.WR, d)] [] rest
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, hdk]; omega) rfl,
                by omega, by omega, by simp, (fun h => by cases h),
                (fun h => by cases h), (fun h => by cases h)⟩,
              (fun h => by cases h),
              fun _ _ => by simpa [evalStackCfg, encL_nil, mkCfgLB, hsrcR] using hreach.2,
              by rw [evalStackCfg, evalStackCfg, encL_loutExp, encL_nil, hsrcR]
                 simpa [mkCfgLB] using hreach.1⟩
          · simp only [stepStack, hodd, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            have h9 := reach_A1_000 default ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))
            refine ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), ⟨rfl, rfl⟩,
                pushOR_valid 1 (pushWR_valid 1 hvR)⟩,
              9, ⟨by omega, 0, 2, 0, 3, false, false,
                hu_prefix_nil specL [] [(.O, 1)] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]),
                hu_pushOR_pushWR ((.WR, d) :: rest) (by simp),
                by omega, by omega, by simp, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩,
              (fun h => by cases h),
              fun _ _ => by
                change GSFinalStepDir target_tm (mkCfgLB 0 1 default ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))) 9 Dir.right
                simpa [ListBlank.cons_zero_default] using h9.2,
              by change (mkCfgLB 0 1 default ((0 : Fin 2) >> encGuardedHalf specR ((.WR, d) :: rest))) [target_tm]⊢^{9}
                   (encGuardedHalf specL [(.O, 1)] {{3}}> encGuardedHalf specR (pushOR 1 (pushWR 1 ((.WR, d) :: rest))))
                 rw [encR_pushOR, encR_pushWR, list_pow_one, list_pow_one, encL_cons, encL_nil]
                 simpa [specL, list_pow_succ, list_pow_zero, ListBlank.cons_zero_default] using h9.1⟩
        | O =>
          exact step_A1_fallback_sound [] ((.O, d) :: rest) true hvL hvR (fun _ => by simp)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) s' hstep
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | WL =>
        simp only [stepStack, Option.some.injEq] at hstep; subst hstep
        have hrest : validL rest := validL_tail hvL
        have hms := reach_A1_WL (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R)
        refine ⟨(evalOneSidedValid_iff _).mpr ⟨fun _ => pushOR_ne_nil (by omega) R, hrest, pushOR_valid (4 * (d + 1)) hvR⟩,
          16 * (d + 1),
          ⟨by omega, 4 * (d + 1), 0, 0, 4 * (d + 1), false, false,
            hu_prefix_eq specL [(.WL, d)] [] rest (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl,
            hu_pushOR (4 * (d + 1)) R,
            by omega, by omega, by simp,
            fun _ => ⟨Or.inr (by
              have hc1 : gsEffCushionLen specR (modePfxR .mA1z) R = 1 := by
                cases R with | nil => exact absurd rfl hRne | cons _ _ => rfl
              have hc2 : gsEffCushionLen specR (modePfxR .mA1z) (pushOR (4 * (d + 1)) R) = 1 := by
                have hne := pushOR_ne_nil (by omega : 1 ≤ 4 * (d + 1)) R
                cases h : pushOR (4 * (d + 1)) R with | nil => exact absurd h hne | cons _ _ => rfl
              dsimp only; rw [hc1, hc2, bitLen_pushOR_eq]; omega), rfl⟩,
            (fun h => by cases h), (fun h => by cases h)⟩,
          (fun h => by cases h), (fun _ h => by cases h), ?_⟩
        rw [evalStackCfg, evalStackCfg, encR_pushOR]
        simpa [encGuardedHalf_nil, encGuardedHalf_cons, specL, one_mul] using hms
      | O => cases d with
        | succ d' =>
          simp only [stepStack, Option.some.injEq] at hstep; subst hstep
          rcases sweepA1OInto_sim ((.O, d' + 1) :: rest) R true hvL hvR with
            ⟨hval', n, hms, hdir, rdL, wrL, wrR, hhuL, hhuR, hrdL, hwrL, hwrR, _, hRmon⟩
          have hmode : (sweepA1OInto ((.O, d' + 1) :: rest) R true).mode = .mA1z := by
            dsimp only [sweepA1OInto]; split_ifs <;> rfl
          have hcR : gsEffCushionLen specR (modePfxR .mA1z) R = (if R = [] then 0 else 1) :=
            (gsEffCushion_vals [] R).2.2.2.2.2.2.2
          exact ⟨hval', n,
            ⟨by have := (hdir rfl).1; omega, rdL, wrL, 0, wrR, false, false, hhuL, hhuR,
              by omega, by omega, by simp, fun _ => ⟨by simpa [hcR] using hRmon, rfl⟩,
              (fun h => by cases h), (fun h => by cases h)⟩,
            (fun h => by cases h),
            (fun _ h => by dsimp only [modeIsRight] at h; rw [hmode] at h; cases h), hms⟩
        | zero =>
          exact step_A1_fallback_sound ((.O, 0) :: rest) R true hvL hvR (fun _ => hRne)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) s' hstep
      | Z =>
        exact step_A1_fallback_sound ((.Z, d) :: rest) R true hvL hvR (fun _ => hRne)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) s' hstep

/-- Every `none` halt exit of `stepStack` halts at `F0` (`target_tm 5 0 = none`) within `≤ 5` raw steps. -/
private theorem step_none_halts_aux
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true)
    (hnone : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hD0_none : ∀ (L : List (TokL × ℕ)) (R : List (TokR × ℕ)),
      validL L → finishD0Step L R = none →
      ∃ lbL' : ListBlank (Fin 2),
        encGuardedHalf specL L = (1 : Fin 2) >> ((0 : Fin 2) >> lbL') := by
    intro L R hvL hfn
    cases L with
    | nil => simp [finishD0Step] at hfn
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
        cases d with
        | zero =>
          cases rest with
          | nil => simp [finishD0Step] at hfn
          | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 <;> simp [finishD0Step] at hfn
        | succ d1 => cases d1 with
          | zero =>
            cases rest with
            | nil => simp [finishD0Step] at hfn
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 <;> simp [finishD0Step] at hfn
          | succ d2 => cases d2 <;> simp [finishD0Step] at hfn
      | WL => cases d <;> simp [finishD0Step] at hfn
      | O => cases d with
        | succ _ => simp [finishD0Step] at hfn
        | zero =>
          cases rest with
          | nil => exact ⟨default, by rw [encL_cons, encL_nil, ListBlank.cons_zero_default]; rfl⟩
          | cons f2 r2 =>
            rcases f2 with ⟨t2, d2⟩
            cases t2 with
            | Z =>
              cases d2 with
              | zero => exact ⟨encGuardedHalf specL r2, by rw [encL_cons, encL_cons]; rfl⟩
              | succ k => exact ⟨encGuardedHalf specL ((.Z, k) :: r2), by rw [encL_cons, encL_cons, encL_cons]; rfl⟩
            | O => exact absurd rfl (validL_cons_head hvL).1
            | WL =>
              cases d2 with
              | zero => exact ⟨(0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL r2)), by rw [encL_cons, encL_cons]; rfl⟩
              | succ k => exact ⟨(0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.WL, k) :: r2))), by
                  rw [encL_cons, encL_cons, encL_cons]; rfl⟩
  rw [evalOneSidedValid_iff] at hv
  rcases s with ⟨m, L, R⟩
  rcases hv with ⟨hheadR, hvL, hvR⟩
  cases m with
  | mA0 => simp [stepStack] at hnone
  | mDR =>
    cases R with
    | nil =>
      rcases hD0_none L [] hvL hnone with ⟨lbL', hlb⟩
      refine ⟨2, mkCfgLB 5 0 lbL' (ListBlank.cons 0 (ListBlank.cons 1 default)), by omega, ?_, rfl⟩
      rw [evalStackCfg, hlb]; exact reach_D0_halt lbL' default
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => simp [stepStack] at hnone
      | WR => cases d with
        | zero =>
          rcases hD0_none (pushZL 1 L) rest (pushZL_valid 1 hvL) hnone with ⟨lbL', hlb⟩
          refine ⟨3, mkCfgLB 5 0 lbL' ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest)), by omega, ?_, rfl⟩
          have h1 : ((encGuardedHalf specL L) {{3}}> (encGuardedHalf specR ((.WR, 0) :: rest))) [target_tm]⊢^{1}
              mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 L)) (encGuardedHalf specR rest) := by
            rw [encR_cons, encL_pushZL, list_pow_one]
            have hs : (mkCfgLB 3 1 (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR rest)) [target_tm]⊢^{1}
                mkCfgLB 3 0 ((0 : Fin 2) >> encGuardedHalf specL L) (encGuardedHalf specR rest) :=
              ms_step_left (step_R (q := 3) (h := 1) (r0 := 0) rfl (encGuardedHalf specL L) (encGuardedHalf specR rest)) (ms_zero _)
            have hl : ((encGuardedHalf specL L) {{3}}> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest))) =
                mkCfgLB 3 1 (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR rest) := by
              simp [Cfg.headRight, mkCfgLB]
            simpa [specR, list_pow_one, hl] using hs
          rw [hlb] at h1
          exact ms_congr (ms_trans h1 (reach_D0_halt lbL' (encGuardedHalf specR rest))) (by omega)
        | succ d1 => cases d1 with
          | zero =>
            rcases hD0_none (pushZL 1 L) ((.WR, 0) :: rest) (pushZL_valid 1 hvL) hnone with ⟨lbL', hlb⟩
            refine ⟨3, mkCfgLB 5 0 lbL' ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR ((.WR, 0) :: rest))), by omega, ?_, rfl⟩
            have h1 : ((encGuardedHalf specL L) {{3}}> (encGuardedHalf specR ((.WR, 1) :: rest))) [target_tm]⊢^{1}
                mkCfgLB 3 0 (encGuardedHalf specL (pushZL 1 L)) (encGuardedHalf specR ((.WR, 0) :: rest)) := by
              have hsrc : encGuardedHalf specR ((.WR, 1) :: rest) =
                  (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.WR, 0) :: rest)) := by
                rw [encR_cons, encR_cons]; rfl
              rw [hsrc, encL_pushZL, list_pow_one]
              simpa [Cfg.headRight, mkCfgLB] using ms_step_left (step_R (q := 3) (h := 1) (r0 := 0) rfl (encGuardedHalf specL L) (encGuardedHalf specR ((.WR, 0) :: rest))) (ms_zero _)
            rw [hlb] at h1
            exact ms_congr (ms_trans h1 (reach_D0_halt lbL' _)) (by omega)
          | succ d2 =>
            have hne : stepStack ⟨.mDR, L, (.WR, d2 + 2) :: rest⟩ ≠ none := by
              unfold stepStack; dsimp only
              cases (popL1 L).1
              · simp only [Bool.not_false, ↓reduceIte]
                cases (popL1 (popL1 L).2).1
                · simp
                · simp only [↓reduceIte]; cases L with
                  | nil => simp
                  | cons f r => rcases f with ⟨tL, dL⟩; cases tL <;> cases dL <;> simp
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases d2 with | zero => simp | succ d3 => cases d3 <;> simp
            exact absurd hnone hne
  | mA1 =>
    have hbody_none : ∀ (L' : List (TokL × ℕ)) (R1 : List (TokR × ℕ)), validL L' →
        (let (b1, L1) := popL1 L'
         if !b1 then
           let (b2, L2) := popL1 L1
           if !b2 then
             let (b3, L3) := popL1 L2
             if b3 then some (sweepA1OInto L3 (pushWR 1 R1) false)
             else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
           else finishD0Step (pushOL 1 L2) R1
         else
           let (b2, L2) := popL1 L1
           if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
           else some ⟨.mA1z, L2, R1⟩) = none →
        ∃ lbL' : ListBlank (Fin 2), encGuardedHalf specL L' = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> lbL')) := by
      intro L' R1 hv' hfn
      cases hb1 : (popL1 L').1
      · simp only [hb1, Bool.not_false, ↓reduceIte] at hfn
        cases hb2 : (popL1 (popL1 L').2).1
        · simp only [hb2, Bool.not_false, ↓reduceIte] at hfn
          split_ifs at hfn
        · simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfn
          rcases hD0_none _ R1 (pushOL_valid 1 (popL1_valid (popL1_valid hv'))) hfn with ⟨lbL', hlb⟩
          refine ⟨lbL', ?_⟩
          have hpop1 := encL_popL1 L'
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hpop1
          have hpop2 := encL_popL1 (popL1 L').2
          simp only [hb2, ↓reduceIte] at hpop2
          have hpush : encGuardedHalf specL (pushOL 1 (popL1 (popL1 L').2).2) =
              (1 : Fin 2) >> encGuardedHalf specL (popL1 (popL1 L').2).2 := by
            rw [encL_pushOL, list_pow_one]; rfl
          rw [hpush] at hlb
          have htail := congrArg ListBlank.tail hlb
          simp only [ListBlank.tail_cons] at htail
          rw [hpop1, hpop2, htail]
      · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfn
        split_ifs at hfn
    have hLhalt : ∃ lbL' : ListBlank (Fin 2), encGuardedHalf specL L = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> lbL')) := by
      cases L with
      | nil => exact hbody_none [] (pushOR 1 R) hvL hnone
      | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | O => cases d with
          | zero => exact hbody_none ((.O, 0) :: rest) (pushOR 1 R) hvL hnone
          | succ _ => simp [stepStack] at hnone
        | WL => cases R <;> simp [stepStack] at hnone
        | Z => exact hbody_none ((.Z, d) :: rest) (pushOR 1 R) hvL hnone
    rcases hLhalt with ⟨lbL', hlb⟩
    refine ⟨5, mkCfgLB 5 0 lbL' ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR R))), by omega, ?_, rfl⟩
    rw [evalStackCfg, hlb]
    exact ms_congr (ms_trans (reach_A1_01 ((0 : Fin 2) >> lbL') (encGuardedHalf specR R))
      (reach_D0_halt lbL' ((1 : Fin 2) >> encGuardedHalf specR R))) (by omega)
  | mA1z =>
    have hbody_none : ∀ (L' : List (TokL × ℕ)) (R1 : List (TokR × ℕ)), validL L' →
        (let (b1, L1) := popL1 L'
         if !b1 then
           let (b2, L2) := popL1 L1
           if !b2 then
             let (b3, L3) := popL1 L2
             if b3 then some (sweepA1OInto L3 (pushWR 1 R1) false)
             else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
           else finishD0Step (pushOL 1 L2) R1
         else
           let (b2, L2) := popL1 L1
           if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
           else some ⟨.mA1z, L2, R1⟩) = none →
        ∃ lbL' : ListBlank (Fin 2), encGuardedHalf specL L' = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> lbL')) := by
      intro L' R1 hv' hfn
      cases hb1 : (popL1 L').1
      · simp only [hb1, Bool.not_false, ↓reduceIte] at hfn
        cases hb2 : (popL1 (popL1 L').2).1
        · simp only [hb2, Bool.not_false, ↓reduceIte] at hfn
          split_ifs at hfn
        · simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfn
          rcases hD0_none _ R1 (pushOL_valid 1 (popL1_valid (popL1_valid hv'))) hfn with ⟨lbL', hlb⟩
          refine ⟨lbL', ?_⟩
          have hpop1 := encL_popL1 L'
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hpop1
          have hpop2 := encL_popL1 (popL1 L').2
          simp only [hb2, ↓reduceIte] at hpop2
          have hpush : encGuardedHalf specL (pushOL 1 (popL1 (popL1 L').2).2) =
              (1 : Fin 2) >> encGuardedHalf specL (popL1 (popL1 L').2).2 := by
            rw [encL_pushOL, list_pow_one]; rfl
          rw [hpush] at hlb
          have htail := congrArg ListBlank.tail hlb
          simp only [ListBlank.tail_cons] at htail
          rw [hpop1, hpop2, htail]
      · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfn
        split_ifs at hfn
    have hLhalt : ∃ lbL' : ListBlank (Fin 2), encGuardedHalf specL L = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> lbL')) := by
      cases L with
      | nil =>
        cases R with
        | nil => exact absurd rfl (hheadR rfl)
        | cons g r2 => rcases g with ⟨tg, dg⟩; cases tg with
          | O => exact hbody_none [] (pushWR 1 ((.O, dg) :: r2)) hvL hnone
          | WR => dsimp only [stepStack] at hnone; split_ifs at hnone
      | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | O => cases d with
          | zero => exact hbody_none ((.O, 0) :: rest) (pushWR 1 R) hvL hnone
          | succ _ => simp [stepStack] at hnone
        | WL => simp [stepStack] at hnone
        | Z => exact hbody_none ((.Z, d) :: rest) (pushWR 1 R) hvL hnone
    rcases hLhalt with ⟨lbL', hlb⟩
    refine ⟨5, mkCfgLB 5 0 lbL' ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR R)))), by omega, ?_, rfl⟩
    rw [evalStackCfg, hlb]
    exact ms_congr (ms_trans (reach_A1_01 ((0 : Fin 2) >> lbL') ((0 : Fin 2) >> encGuardedHalf specR R))
      (reach_D0_halt lbL' ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR R)))) (by omega)

/-! ### 7. Initial Orbit State `s₀`, Infinite Depth `s_depth`, & Unbounded Sweep `s_sweep` -/

private def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.O, 0)], [(.O, 0)]⟩

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨3, by omega, ?_⟩
  have h := (reach_A0_empty (default : ListBlank (Fin 2)) default).1
  change (mkCfgLB 0 0 default default) [target_tm]⊢^{3}
    (((1 : Fin 2) >> default) {{3}}> ((1 : Fin 2) >> default))
  simpa [ListBlank.cons_zero_default] using h

private def mkAltR : ℕ → List (TokR × ℕ)
  | 0 => [(.O, 0)]
  | n + 1 => (.O, 0) :: (.WR, 0) :: mkAltR n

private theorem mkAltR_valid : ∀ n : ℕ, validR (mkAltR n)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 =>
    validR_mk_cons (by decide) (by
      cases n with
      | zero => exact validR_mk_cons (by decide) ⟨rfl, rfl⟩
      | succ m => exact validR_mk_cons (by decide) (mkAltR_valid (m + 1)))

private theorem mkAltR_len : ∀ n : ℕ, n + 1 ≤ (mkAltR n).length
  | 0 => by simp [mkAltR]
  | n + 1 => by simp [mkAltR]; have := mkAltR_len n; omega

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [], mkAltR D⟩

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [], [(.O, D)]⟩

private theorem valid_modes_aux :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mA0 =>
    refine ⟨0, [], [], by decide, by decide, Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, rfl, rfl⟩, fun L R => rfl⟩)⟩
  | mDR =>
    refine ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩)⟩
  | mA1 =>
    refine ⟨0, [], [], by decide, by decide, Or.inr (Or.inr ⟨1, Or.inr ⟨rfl, rfl, rfl⟩, fun L R => rfl⟩)⟩
  | mA1z =>
    refine ⟨0, [], [0], by decide, by decide, Or.inr (Or.inr ⟨1, Or.inr ⟨rfl, rfl, rfl⟩, fun L R => rfl⟩)⟩

-- Concrete kernel-checked blank-tape orbit snapshots (all `rfl` inside the Lean 4 kernel!)
private def orb_s3 : GuardedStackState StackMode TokL TokR := ⟨.mA1, [], [(.O, 2)]⟩
private def orb_s9 : GuardedStackState StackMode TokL TokR :=
  ⟨.mA1z, [(.O, 0), (.Z, 1), (.O, 1)], [(.O, 3)]⟩
private def orb_s13 : GuardedStackState StackMode TokL TokR := ⟨.mA0, [(.O, 1)], [(.O, 7)]⟩
private def orb_s15 : GuardedStackState StackMode TokL TokR := ⟨.mDR, [(.O, 10)], [(.O, 0)]⟩
private def orb_s18 : GuardedStackState StackMode TokL TokR :=
  ⟨.mA1z, [], [(.WR, 3), (.O, 3)]⟩
private def orb_s19 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.Z, 0), (.O, 8), (.Z, 3), (.WL, 0)], [(.O, 3)]⟩
private def orb_s21 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.O, 3), (.Z, 1), (.O, 8), (.Z, 3), (.WL, 0)], [(.O, 0)]⟩
private def orb_s42 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.O, 0), (.Z, 1), (.O, 0)],
    [(.O, 0), (.WR, 0), (.O, 3), (.WR, 0), (.O, 3), (.WR, 3), (.O, 3)]⟩
private def orb_s185 : GuardedStackState StackMode TokL TokR :=
  ⟨.mA1z, [(.WL, 3)],
    [(.WR, 0), (.O, 11), (.WR, 1), (.O, 0), (.WR, 0), (.O, 3), (.WR, 1), (.O, 3)]⟩
private def orb_s186 : GuardedStackState StackMode TokL TokR :=
  ⟨.mA1z, [],
    [(.O, 15), (.WR, 0), (.O, 11), (.WR, 1), (.O, 0), (.WR, 0), (.O, 3), (.WR, 1), (.O, 3)]⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .WL, .WR,
    by decide,
    by decide, by decide,
    fun {a b} h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    fun {a b} h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    ⟨[.mA0, .mDR, .mA1, .mA1z], by decide, by decide, by decide,
      fun m => by cases m <;> simp⟩,
    ⟨[.Z, .O, .WL], [.O, .WR], by decide, by decide, by decide, by decide,
      by decide, by decide, by decide,
      fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide,
        by decide, (fun h => by cases h), fun _ => by decide,
        fun h => by first | exact absurd h (by decide) | exact ⟨0, by decide, 1, by decide, by decide⟩⟩,
      fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide,
        by decide, (fun h => by cases h), fun _ => by decide,
        fun h => by first | exact absurd h (by decide) | exact ⟨0, by decide, 1, by decide, by decide⟩⟩⟩,
    valid_modes_aux,
    evalStackCfg_inj,
    fun _ => Iff.rfl,
    fun s hs => by
      rw [evalOneSidedValid_iff] at hs
      rcases valid_frames_L hs.2.1 with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases valid_frames_R hs.2.2 with ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨h1, g1, h2, g2, h3, g3, h4, g4, h5, g5, h6, g6⟩,
    nowhere_dense_R,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => coalesced_L ((evalOneSidedValid_iff s).mp hs).2.1⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s _ => coalesced_R s.R⟩,
    ⟨5, fun s _ => by cases hm : s.mode <;> simp [evalStackCfg, hm, Cfg.headRight]⟩,
    one_sided_word_stack_step_sound,
    step_none_halts_aux,
    ⟨s_depth, fun D => ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), ⟨rfl, rfl⟩, mkAltR_valid D⟩,
      by have := mkAltR_len D; simp [s_depth]; omega⟩⟩,
    ⟨s_sweep, fun D => by
      have hv : evalOneSidedValid guardSpec (s_sweep D) = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      refine ⟨hv, ⟨.mDR, [], []⟩, D + 1, rfl, Nat.le_refl _, ?_,
        (fun _ h => by cases h), (fun h => by cases h), ?_, Or.inr ⟨[(.O, D)], [], [], rfl, rfl, by
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]⟩⟩
      · exact ⟨by omega, 0, 0, D + 1, 0, false, false, hu_id specL [],
          hu_prefix_nil specR [(.O, D)] [] (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl,
          by omega, by omega, by simp,
          fun _ => ⟨Or.inl rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h)⟩
      · simpa [s_sweep, evalStackCfg, encGuardedHalf_nil, encGuardedHalf_cons, specL, specR, one_mul, lbPre_zeros_default]
          using reach_D1_frame D default default⟩,
    ⟨s₀, rfl, by decide, init_reaches_one_sided_word_stack_system,
      ⟨15, 21, orb_s15, orb_s21, by decide, by decide, by decide,
        rfl, rfl, by decide, by decide, by decide⟩,
      ⟨18, 42, orb_s18, orb_s42, by decide, by decide, by decide,
        rfl, rfl, by decide, by decide, by decide⟩,
      ⟨185, orb_s185, orb_s186, by decide, rfl, rfl,
        3, [], rfl, by decide, ⟨(.WL, 3), rfl⟩⟩,
      ⟨18, orb_s18, orb_s19, by decide, rfl, rfl,
        3, [(.O, 3)], rfl, by decide, ⟨(.WR, 3), rfl⟩⟩,
      fun m => by
        cases m
        · exact ⟨13, orb_s13, by decide, rfl, rfl⟩
        · exact ⟨0, s₀, by decide, rfl, rfl⟩
        · exact ⟨3, orb_s3, by decide, rfl, rfl⟩
        · exact ⟨9, orb_s9, by decide, rfl, rfl⟩⟩⟩

-- END GOAL STATEMENT

end BusyBeaver.M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA
