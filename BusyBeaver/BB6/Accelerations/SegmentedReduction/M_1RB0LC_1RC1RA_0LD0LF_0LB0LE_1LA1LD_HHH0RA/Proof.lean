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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA.SolutionPart2
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA.SolutionPart3

/-!
# Busy Beaver Machine `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open BusyBeaver

local notation "zB" => ListBlank (Fin 2)

abbrev sA : Fin 6 := 1
abbrev sB : Fin 6 := 2
abbrev sC : Fin 6 := 3
abbrev sD : Fin 6 := 4
abbrev sE : Fin 6 := 0
abbrev sF : Fin 6 := 5

/-- Control modes at the blank-left Poincaré section `default {{q}}> body`. -/
inductive SegMode where
  | mA
  | mE
  deriving DecidableEq

/-- Right half-tape `[1, 1]`-avoiding token alphabet `{[0], [1, 0]}`. -/
inductive RTok where
  | t0
  | t10
  deriving DecidableEq

/-- Underlying binary word for each right-tape token. -/
def rWord : RTok → List (Fin 2)
  | .t0 => [0]
  | .t10 => [1, 0]

/-- Canonical segmented state `(mode, leading10Count, tailTokens)`. -/
abbrev SegState := SegMode × ℕ × List RTok

/-- All encoded segmented states satisfy the `[1, 1]`-avoiding invariant. -/
def ValidSeg (_ : SegState) : Prop := True

/-- Control mode projection. -/
@[simp] def modeOf (s : SegState) : SegMode := s.1

/-- Encode a token list onto the blank half-tape. -/
@[simp] def encToks : List RTok → zB
  | [] => default
  | .t0 :: ts => (0 : Fin 2) >> encToks ts
  | .t10 :: ts => (1 : Fin 2) >> (0 : Fin 2) >> encToks ts

/-- Prepend `k` copies of `[1, 0]` onto a half-tape. -/
@[simp] def prepend10 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (1 : Fin 2) >> (0 : Fin 2) >> prepend10 k t

/-- Peel the maximal leading run of `.t10` tokens from a token stream. -/
def peel10 : List RTok → ℕ × List RTok
  | .t10 :: ts =>
    let p := peel10 ts
    (p.1 + 1, p.2)
  | ts => (0, ts)

/-- Prepend `k` copies of `.t10` to a token stream. -/
def add10 : ℕ → List RTok → List RTok
  | 0, ts => ts
  | k + 1, ts => .t10 :: add10 k ts

local macro "go_refl" : tactic =>
  `(tactic| (
    try simp only [encToks, Cfg.headRight, Cfg.headLeft, init, Tape.mk₁, Tape.mk₂, Tape.mk',
      List.cons_append, List.nil_append, List.append_nil,
      BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
      BusyBeaver.default_head, BusyBeaver.default_tail,
      ListBlank.mk_nil, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons,
      ListBlank.head_default, ListBlank.head_default_fin, ListBlank.tail_default,
      ListBlank.cons_default_default, ListBlank.cons_zero_default]
    exact ReachesStar.refl _ _))

local macro "go_step" : tactic =>
  `(tactic| (
    refine ReachesStar.head (by
      try simp only [encToks, Cfg.headRight, Cfg.headLeft, init, Tape.mk₁, Tape.mk₂, Tape.mk',
        List.cons_append, List.nil_append, List.append_nil,
        BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
        BusyBeaver.default_head, BusyBeaver.default_tail,
        ListBlank.mk_nil, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons,
        ListBlank.head_default, ListBlank.head_default_fin, ListBlank.tail_default,
        ListBlank.cons_default_default, ListBlank.cons_zero_default]
      rfl) ?_
    try simp only [encToks, Tape.write, Tape.move,
      BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
      BusyBeaver.default_head, BusyBeaver.default_tail,
      ListBlank.head_cons, ListBlank.tail_cons,
      ListBlank.head_default, ListBlank.head_default_fin, ListBlank.tail_default,
      ListBlank.cons_default_default, ListBlank.cons_zero_default]))

local macro "go_star" : tactic =>
  `(tactic| repeat (first | go_refl | go_step))

local macro "go_plus" : tactic =>
  `(tactic| (
    refine stepPlus_stepStar_stepPlus (step_stepPlus _ _ _ (by
      try simp only [encToks, Cfg.headRight, Cfg.headLeft, init, Tape.mk₁, Tape.mk₂, Tape.mk',
        List.cons_append, List.nil_append, List.append_nil,
        BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
        BusyBeaver.default_head, BusyBeaver.default_tail,
        ListBlank.mk_nil, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons,
        ListBlank.head_default, ListBlank.head_default_fin, ListBlank.tail_default,
        ListBlank.cons_default_default, ListBlank.cons_zero_default]
      rfl)) ?_
    dsimp only [Option.map]
    try simp only [encToks, Tape.write, Tape.move,
      BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
      BusyBeaver.default_head, BusyBeaver.default_tail,
      ListBlank.head_cons, ListBlank.tail_cons,
      ListBlank.head_default, ListBlank.head_default_fin, ListBlank.tail_default,
      ListBlank.cons_default_default, ListBlank.cons_zero_default]
    go_star))

/-- Left segmented half-tape (always blank `default`). -/
def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

/-- Right segmented half-tape: leading `[1, 0]^k` regular block plus `[1, 1]`-avoiding tail. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1, 0] s.2.1, .finWord (s.2.2.map rWord)]

/-- Configuration evaluator at the blank-left boundary. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let body := prepend10 s.2.1 (encToks s.2.2)
  match s.1 with
  | .mA => default {{sA}}> body
  | .mE => default {{sE}}> body

theorem pow10_append (k : ℕ) (t : zB) :
    ((([1, 0] : List (Fin 2)) ^ k) +> t) = prepend10 k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, prepend10, ih]

theorem evalFinWord_rWord_append (ts : List RTok) :
    (evalSegRegion (.finWord (ts.map rWord)) +> (default : zB)) = encToks ts := by
  induction ts with
  | nil => simp [evalSegRegion, encToks]
  | cons tok rest ih =>
    cases tok <;>
      simp only [List.map_cons, rWord, evalSegRegion, cons_append_list, nil_append_list,
        listblank_append_cons, encToks, ih]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prepend10 s.2.1 (encToks s.2.2) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  rw [evalFinWord_rWord_append, pow10_append]

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mA =>
    refine ⟨sA, .id [], .id [], by simp [viewPrefixLen], by simp [viewPrefixLen], ?_⟩
    intro s _ hm
    rcases s with ⟨sm, k, ts⟩
    simp only [modeOf] at hm
    subst hm
    right; right
    simp [evalCfg, applyView, segsL, evalSegmentedHalf, evalSegmentedHalf_segsR]
  | mE =>
    refine ⟨sE, .id [], .id [], by simp [viewPrefixLen], by simp [viewPrefixLen], ?_⟩
    intro s _ hm
    rcases s with ⟨sm, k, ts⟩
    simp only [modeOf] at hm
    subst hm
    right; right
    simp [evalCfg, applyView, segsL, evalSegmentedHalf, evalSegmentedHalf_segsR]

theorem noFactor11_zero (t : zB) (ht : WordRunStack.NoFactor ([1, 1] : List (Fin 2)) t) :
    WordRunStack.NoFactor ([1, 1] : List (Fin 2)) ((0 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1] 0 t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor11_one_zero (t : zB) (ht : WordRunStack.NoFactor ([1, 1] : List (Fin 2)) t) :
    WordRunStack.NoFactor ([1, 1] : List (Fin 2)) ((1 : Fin 2) >> (0 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1] 1 ((0 : Fin 2) >> t) (noFactor11_zero t ht) 1
    (by decide) (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor11_encToks (ts : List RTok) :
    WordRunStack.NoFactor ([1, 1] : List (Fin 2)) (encToks ts) := by
  induction ts with
  | nil => exact WordRunStack.noFactor_default [1, 1] 0 (by decide) (by decide)
  | cons tok rest ih =>
    cases tok with
    | t0 => exact noFactor11_zero (encToks rest) ih
    | t10 => exact noFactor11_one_zero (encToks rest) ih

theorem noFactor11_prepend10 (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([1, 1] : List (Fin 2)) t) :
    WordRunStack.NoFactor ([1, 1] : List (Fin 2)) (prepend10 k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact noFactor11_one_zero (prepend10 k t) ih

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL ([1] : List (Fin 2))
  intro s _
  simp only [segsL, evalSegmentedHalf]
  exact WordRunStack.noFactor_default [1] 0 (by decide) (by decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  apply WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR ([1, 1] : List (Fin 2))
  intro s _
  rw [evalSegmentedHalf_segsR]
  exact noFactor11_prepend10 s.2.1 (encToks s.2.2) (noFactor11_encToks s.2.2)

/-- Normalize a token stream into canonical `SegState`. -/
def mkSeg (m : SegMode) (ts : List RTok) : SegState :=
  let p := peel10 ts
  (m, p.1, p.2)

theorem prepend10_peel10 (ts : List RTok) :
    prepend10 (peel10 ts).1 (encToks (peel10 ts).2) = encToks ts := by
  induction ts with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | t0 => rfl
    | t10 => simp only [peel10, prepend10, encToks, ih]

theorem encToks_add10 (k : ℕ) (ts : List RTok) :
    encToks (add10 k ts) = prepend10 k (encToks ts) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [add10, encToks, prepend10, ih]

theorem evalCfg_mkSeg_mA (ts : List RTok) :
    evalCfg (mkSeg .mA ts) = (default {{sA}}> encToks ts) := by
  simp [evalCfg, mkSeg, prepend10_peel10]

theorem evalCfg_mkSeg_mE (ts : List RTok) :
    evalCfg (mkSeg .mE ts) = (default {{sE}}> encToks ts) := by
  simp [evalCfg, mkSeg, prepend10_peel10]

/-- Configuration reaches a canonical segmented state or a halting state in `≥ 0` steps. -/
def GoodStar (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ c', (c [target_tm]⊢* c') ∧ ((∃ s', ValidSeg s' ∧ c' = evalCfg s') ∨ (step target_tm c').isNone)

theorem goodStar_prepend {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h12 : c₁ [target_tm]⊢* c₂) (h2 : GoodStar c₂) : GoodStar c₁ := by
  rcases h2 with ⟨c', h2', hfin⟩
  exact ⟨c', h12.trans h2', hfin⟩

theorem goodStar_halt {c : Cfg (Fin 2) (Fin 6)} (hh : (step target_tm c).isNone) : GoodStar c :=
  ⟨c, ReachesStar.refl _ _, Or.inr hh⟩

theorem goodStar_mA (ts : List RTok) : GoodStar (default {{sA}}> encToks ts) :=
  ⟨evalCfg (mkSeg .mA ts), by rw [← evalCfg_mkSeg_mA],
    Or.inl ⟨mkSeg .mA ts, trivial, rfl⟩⟩

theorem goodStar_mE (ts : List RTok) : GoodStar (default {{sE}}> encToks ts) :=
  ⟨evalCfg (mkSeg .mE ts), by rw [← evalCfg_mkSeg_mE],
    Or.inl ⟨mkSeg .mE ts, trivial, rfl⟩⟩

theorem headLeft_default_eq (q : Fin 6) (ts : List RTok) :
    ((default : zB) <{{q}} encToks ts) = (default {{q}}> encToks (.t0 :: ts)) := by
  simp [encToks, ListBlank.head_cons, ListBlank.tail_cons, ListBlank.head_default_fin,
    ListBlank.tail_default]

theorem c_on_1101 (u : List (Fin 2)) (ts : List RTok) :
    (((1 :: 1 :: 0 :: 1 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
      (((1 :: 1 :: 1 :: 1 :: u) +> default) {{sA}}> encToks ts) := by
  go_star

/-- Postcondition for `sB` exiting `l` rightwards. -/
def PostB (q : Fin 6) (l' : List (Fin 2)) : Prop :=
  (q = sA ∧ ∃ u, l' = 1 :: 0 :: u) ∨ (q = sB ∧ ∃ u, l' = 1 :: 1 :: 1 :: u)

/-- Postcondition for `sC` exiting `l` rightwards. -/
def PostC (q : Fin 6) (l' : List (Fin 2)) : Prop :=
  (q = sA ∧ ∃ u, l' = 1 :: 1 :: u) ∨
    (q = sB ∧ ((∃ u, l' = 1 :: 1 :: 0 :: 1 :: u) ∨ (∃ u, l' = 1 :: 1 :: 1 :: 1 :: u)))

/-- Postcondition for `sD` exiting `l` rightwards (onto `0 >> encToks ts`). -/
def PostD (q : Fin 6) (l' : List (Fin 2)) : Prop :=
  (q = sA ∧ ∃ u, l' = 1 :: 0 :: 1 :: u) ∨ (q = sE ∧ ∃ u, l' = 1 :: 1 :: u)

/-- Postcondition for `sE` exiting `l` rightwards. -/
def PostE (q : Fin 6) (l' : List (Fin 2)) : Prop :=
  (q = sA ∧ ∃ u, l' = 1 :: u) ∨
    (q = sB ∧ ((∃ u, l' = 1 :: 1 :: 0 :: u) ∨ (∃ u, l' = 1 :: 1 :: 1 :: 1 :: u)))

theorem f_box_step (l : List (Fin 2)) (ts : List RTok) :
    GoodStar ((l +> default) <{{sF}} encToks ts) ∨
      ∃ l', l'.length = l.length ∧ (∃ u, l' = 0 :: u) ∧
        (((l +> default) <{{sF}} encToks ts) [target_tm]⊢* ((l' +> default) {{sE}}> encToks ts)) := by
  cases l with
  | nil =>
    left
    apply goodStar_halt
    bb_halt
  | cons b rest =>
    rcases b with ⟨_ | _ | k, hk⟩
    · left
      apply goodStar_halt
      bb_halt
    · right
      refine ⟨0 :: rest, rfl, ⟨rest, rfl⟩, ?_⟩
      go_star
    · omega

/-- Compositional bounded-excursion theorem for arbitrary left prefix `l`. -/
theorem left_box (n : ℕ) :
    (∀ l : List (Fin 2), l.length = n → ∀ ts : List RTok,
      GoodStar ((l +> default) <{{sB}} encToks ts) ∨
        ∃ q' l', l'.length = n ∧ PostB q' l' ∧
          (((l +> default) <{{sB}} encToks ts) [target_tm]⊢* ((l' +> default) {{q'}}> encToks ts))) ∧
    (∀ l : List (Fin 2), l.length = n → ∀ ts : List RTok,
      GoodStar ((l +> default) <{{sC}} encToks ts) ∨
        ∃ q' l', l'.length = n ∧ PostC q' l' ∧
          (((l +> default) <{{sC}} encToks ts) [target_tm]⊢* ((l' +> default) {{q'}}> encToks ts))) ∧
    (∀ l : List (Fin 2), l.length = n → ∀ ts : List RTok,
      GoodStar ((l +> default) <{{sD}} encToks (.t0 :: ts)) ∨
        ∃ q' l', l'.length = n ∧ PostD q' l' ∧
          (((l +> default) <{{sD}} encToks (.t0 :: ts)) [target_tm]⊢*
            ((l' +> default) {{q'}}> encToks (.t0 :: ts)))) ∧
    (∀ l : List (Fin 2), l.length = n → ∀ ts : List RTok,
      GoodStar ((l +> default) <{{sE}} encToks ts) ∨
        ∃ q' l', l'.length = n ∧ PostE q' l' ∧
          (((l +> default) <{{sE}} encToks ts) [target_tm]⊢* ((l' +> default) {{q'}}> encToks ts))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have runC1110 : ∀ (u : List (Fin 2)), u.length + 4 ≤ n → ∀ (ts : List RTok),
        GoodStar (((1 :: 1 :: 1 :: 0 :: u) +> default) <{{sC}} encToks ts) ∨
          (∃ w, w.length = u.length ∧
            ((((1 :: 1 :: 1 :: 0 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
              (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks ts))) ∨
          (∃ w, w.length = u.length ∧
            ((((1 :: 1 :: 1 :: 0 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
              (((1 :: 1 :: 0 :: 1 :: w) +> default) {{sB}}> encToks ts))) := by
      intro u hu ts
      have hstep1 : (((1 :: 1 :: 1 :: 0 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
          ((u +> default) <{{sE}} encToks (.t10 :: .t10 :: ts)) := by go_star
      rcases (ih u.length (by omega)).2.2.2 u rfl (.t10 :: .t10 :: ts) with hg | ⟨q1, u1, hu1, hPE, hs1⟩
      · exact Or.inl (goodStar_prepend hstep1 hg)
      · rcases hPE with ⟨rfl, _⟩ | ⟨rfl, hw⟩
        · right; left
          refine ⟨u1, hu1, hstep1.trans (hs1.trans ?_)⟩
          go_star
        · right; right
          have h1 : ∃ v, u1 = 1 :: v := by
            rcases hw with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> exact ⟨_, rfl⟩
          rcases h1 with ⟨v, rfl⟩
          refine ⟨0 :: v, hu1, hstep1.trans (hs1.trans ?_)⟩
          go_star
    have runC1111 : ∀ (u : List (Fin 2)), u.length + 4 ≤ n → ∀ (ts : List RTok),
        GoodStar (((1 :: 1 :: 1 :: 1 :: u) +> default) <{{sC}} encToks ts) ∨
          (∃ w, w.length = u.length ∧
            ((((1 :: 1 :: 1 :: 1 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
              (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks ts))) ∨
          (∃ w, w.length = u.length ∧
            ((((1 :: 1 :: 1 :: 1 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
              (((1 :: 1 :: 0 :: 1 :: w) +> default) {{sB}}> encToks ts))) := by
      intro u hu ts
      have hstep1 : (((1 :: 1 :: 1 :: 1 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
          ((u +> default) <{{sC}} encToks (.t10 :: .t10 :: ts)) := by go_star
      rcases (ih u.length (by omega)).2.1 u rfl (.t10 :: .t10 :: ts) with hg | ⟨q1, u1, hu1, hPC, hs1⟩
      · exact Or.inl (goodStar_prepend hstep1 hg)
      · rcases hPC with ⟨rfl, _⟩ | ⟨rfl, hw⟩
        · right; left
          refine ⟨u1, hu1, hstep1.trans (hs1.trans ?_)⟩
          go_star
        · right; right
          have h1 : ∃ v, u1 = 1 :: v := by
            rcases hw with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> exact ⟨_, rfl⟩
          rcases h1 with ⟨v, rfl⟩
          refine ⟨0 :: v, hu1, hstep1.trans (hs1.trans ?_)⟩
          go_star
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- sB
      intro l hl ts
      cases l with
      | nil =>
        left
        refine goodStar_prepend (c₂ := default {{sA}}> encToks (.t0 :: .t0 :: .t0 :: ts)) ?_
          (goodStar_mA (.t0 :: .t0 :: .t0 :: ts))
        go_star
      | cons b rest =>
        have hrest : rest.length < n := by simp [← hl]
        rcases b with ⟨_ | _ | k, hk⟩
        · -- (sB, 0)
          have hs0 : (((0 :: rest) +> default) <{{sB}} encToks ts) [target_tm]⊢*
              ((rest +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
          rcases (ih rest.length hrest).2.1 rest rfl (.t0 :: ts) with hg | ⟨q1, l1, hl1, hPC, hs1⟩
          · exact Or.inl (goodStar_prepend hs0 hg)
          · rcases hPC with ⟨rfl, u, rfl⟩ | ⟨rfl, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
            · right
              refine ⟨sB, 1 :: 1 :: 1 :: u, by simp [← hl, ← hl1], Or.inr ⟨rfl, u, rfl⟩,
                hs0.trans (hs1.trans ?_)⟩
              go_star
            · right
              have hb : (((1 :: 1 :: 0 :: 1 :: u) +> default) {{sB}}> encToks (.t0 :: ts)) [target_tm]⊢*
                  (((1 :: 1 :: 0 :: 1 :: u) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
              have ha : (((1 :: 1 :: 1 :: 1 :: u) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                  (((1 :: 1 :: 1 :: 1 :: 1 :: u) +> default) {{sB}}> encToks ts) := by go_star
              refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: u, by simp [← hl, ← hl1],
                Or.inr ⟨rfl, 1 :: 1 :: u, rfl⟩,
                hs0.trans (hs1.trans (hb.trans ((c_on_1101 u (.t0 :: ts)).trans ha)))⟩
            · have hb : (((1 :: 1 :: 1 :: 1 :: u) +> default) {{sB}}> encToks (.t0 :: ts)) [target_tm]⊢*
                  (((1 :: 1 :: 1 :: 1 :: u) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
              have hu_le : u.length + 4 ≤ n := by
                have : (1 :: 1 :: 1 :: 1 :: u).length = rest.length := hl1
                simp at this; omega
              rcases runC1111 u hu_le (.t0 :: ts) with hg2 | ⟨w, hw, hsA⟩ | ⟨w, hw, hsB⟩
              · exact Or.inl (goodStar_prepend (hs0.trans (hs1.trans hb)) hg2)
              · right
                have ha : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                    (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hl1, hw],
                  Or.inr ⟨rfl, 1 :: 1 :: w, rfl⟩,
                  hs0.trans (hs1.trans (hb.trans (hsA.trans ha)))⟩
              · right
                have hb2 : (((1 :: 1 :: 0 :: 1 :: w) +> default) {{sB}}> encToks (.t0 :: ts)) [target_tm]⊢*
                    (((1 :: 1 :: 0 :: 1 :: w) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
                have ha2 : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                    (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hl1, hw],
                  Or.inr ⟨rfl, 1 :: 1 :: w, rfl⟩,
                  hs0.trans (hs1.trans (hb.trans (hsB.trans (hb2.trans ((c_on_1101 w (.t0 :: ts)).trans ha2)))))⟩
        · -- (sB, 1)
          have hs0 : (((1 :: rest) +> default) <{{sB}} encToks ts) [target_tm]⊢*
              ((rest +> default) <{{sF}} encToks (.t0 :: ts)) := by go_star
          rcases f_box_step rest (.t0 :: ts) with hg | ⟨l1, hl1, ⟨u, rfl⟩, hs1⟩
          · exact Or.inl (goodStar_prepend hs0 hg)
          · right
            have he : (((0 :: u) +> default) {{sE}}> encToks (.t0 :: ts)) [target_tm]⊢*
                (((1 :: 0 :: u) +> default) {{sA}}> encToks ts) := by go_star
            refine ⟨sA, 1 :: 0 :: u, by simp [← hl, ← hl1], Or.inl ⟨rfl, u, rfl⟩,
              hs0.trans (hs1.trans he)⟩
        · omega
    · -- sC
      intro l hl ts
      cases l with
      | nil =>
        left
        refine goodStar_prepend (c₂ := default {{sA}}> encToks (.t0 :: .t0 :: ts)) ?_
          (goodStar_mA (.t0 :: .t0 :: ts))
        go_star
      | cons b rest =>
        have hrest : rest.length < n := by simp [← hl]
        rcases b with ⟨_ | _ | k, hk⟩
        · -- (sC, 0)
          cases rest with
          | nil =>
            left
            refine goodStar_prepend (c₂ := default {{sA}}> encToks (.t0 :: .t0 :: ts)) ?_
              (goodStar_mA (.t0 :: .t0 :: ts))
            go_star
          | cons b2 u =>
            rcases b2 with ⟨_ | _ | k2, hk2⟩
            · -- rest = 0 :: u
              have hu : u.length < n := by simp [← hl]; omega
              have hs0 : (((0 :: 0 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢*
                  ((u +> default) <{{sD}} encToks (.t0 :: .t0 :: ts)) := by go_star
              rcases (ih u.length hu).2.2.1 u rfl (.t0 :: ts) with hg | ⟨q1, u1, hu1, hPD, hs1⟩
              · exact Or.inl (goodStar_prepend hs0 hg)
              · rcases hPD with ⟨rfl, w, rfl⟩ | ⟨rfl, w, rfl⟩
                · right
                  have hmid : (((1 :: 0 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: .t0 :: ts)) [target_tm]⊢*
                      (((1 :: 1 :: 0 :: 1 :: w) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
                  have hend : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                      (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                  refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hu1],
                    Or.inr ⟨rfl, Or.inr ⟨1 :: w, rfl⟩⟩,
                    hs0.trans (hs1.trans (hmid.trans ((c_on_1101 w (.t0 :: ts)).trans hend)))⟩
                · right
                  have hend : (((1 :: 1 :: w) +> default) {{sE}}> encToks (.t0 :: .t0 :: ts)) [target_tm]⊢*
                      (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                  refine ⟨sB, 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hu1],
                    Or.inr ⟨rfl, Or.inr ⟨w, rfl⟩⟩,
                    hs0.trans (hs1.trans hend)⟩
            · -- rest = 1 :: u
              right
              refine ⟨sA, 1 :: 1 :: u, by simp [← hl], Or.inl ⟨rfl, u, rfl⟩, ?_⟩
              go_star
            · omega
        · -- (sC, 1)
          have hs0 : (((1 :: rest) +> default) <{{sC}} encToks ts) [target_tm]⊢*
              ((rest +> default) <{{sD}} encToks (.t0 :: ts)) := by go_star
          rcases (ih rest.length hrest).2.2.1 rest rfl ts with hg | ⟨q1, l1, hl1, hPD, hs1⟩
          · exact Or.inl (goodStar_prepend hs0 hg)
          · rcases hPD with ⟨rfl, u, rfl⟩ | ⟨rfl, u, rfl⟩
            · right
              refine ⟨sB, 1 :: 1 :: 0 :: 1 :: u, by simp [← hl, ← hl1],
                Or.inr ⟨rfl, Or.inl ⟨u, rfl⟩⟩, hs0.trans (hs1.trans ?_)⟩
              go_star
            · right
              refine ⟨sA, 1 :: 1 :: 1 :: u, by simp [← hl, ← hl1],
                Or.inl ⟨rfl, 1 :: u, rfl⟩, hs0.trans (hs1.trans ?_)⟩
              go_star
        · omega
    · -- sD
      intro l hl ts
      cases l with
      | nil =>
        left
        refine goodStar_prepend (c₂ := default {{sE}}> encToks (.t0 :: .t10 :: ts)) ?_
          (goodStar_mE (.t0 :: .t10 :: ts))
        go_star
      | cons b rest =>
        have hrest : rest.length < n := by simp [← hl]
        rcases b with ⟨_ | _ | k, hk⟩
        · -- (sD, 0)
          have hs0 : (((0 :: rest) +> default) <{{sD}} encToks (.t0 :: ts)) [target_tm]⊢*
              ((rest +> default) <{{sE}} encToks (.t10 :: ts)) := by go_star
          rcases (ih rest.length hrest).2.2.2 rest rfl (.t10 :: ts) with hg | ⟨q1, l1, hl1, hPE, hs1⟩
          · exact Or.inl (goodStar_prepend hs0 hg)
          · rcases hPE with ⟨rfl, u, rfl⟩ | ⟨rfl, h11⟩
            · right
              refine ⟨sE, 1 :: 1 :: u, by simp [← hl, ← hl1], Or.inr ⟨rfl, u, rfl⟩,
                hs0.trans (hs1.trans ?_)⟩
              go_star
            · right
              have hv : ∃ v, l1 = 1 :: 1 :: v := by
                rcases h11 with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> exact ⟨_, rfl⟩
              rcases hv with ⟨v, rfl⟩
              refine ⟨sA, 1 :: 0 :: 1 :: v, by simp [← hl, ← hl1], Or.inl ⟨rfl, v, rfl⟩,
                hs0.trans (hs1.trans ?_)⟩
              go_star
        · -- (sD, 1)
          have hs0 : (((1 :: rest) +> default) <{{sD}} encToks (.t0 :: ts)) [target_tm]⊢*
              ((rest +> default) <{{sC}} encToks (.t10 :: ts)) := by go_star
          rcases (ih rest.length hrest).2.1 rest rfl (.t10 :: ts) with hg | ⟨q1, l1, hl1, hPC, hs1⟩
          · exact Or.inl (goodStar_prepend hs0 hg)
          · rcases hPC with ⟨rfl, u, rfl⟩ | ⟨rfl, h11⟩
            · right
              refine ⟨sE, 1 :: 1 :: 1 :: u, by simp [← hl, ← hl1], Or.inr ⟨rfl, 1 :: u, rfl⟩,
                hs0.trans (hs1.trans ?_)⟩
              go_star
            · right
              have hv : ∃ v, l1 = 1 :: 1 :: v := by
                rcases h11 with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> exact ⟨_, rfl⟩
              rcases hv with ⟨v, rfl⟩
              refine ⟨sA, 1 :: 0 :: 1 :: v, by simp [← hl, ← hl1], Or.inl ⟨rfl, v, rfl⟩,
                hs0.trans (hs1.trans ?_)⟩
              go_star
        · omega
    · -- sE
      intro l hl ts
      cases l with
      | nil =>
        left
        simp only [listblank_append_nil, headLeft_default_eq]
        exact goodStar_mE (.t0 :: ts)
      | cons b rest =>
        have hrest : rest.length < n := by simp [← hl]
        rcases b with ⟨_ | _ | k, hk⟩
        · -- (sE, 0)
          right
          refine ⟨sA, 1 :: rest, by simp [← hl], Or.inl ⟨rfl, rest, rfl⟩, ?_⟩
          go_star
        · -- (sE, 1)
          have hs0 : (((1 :: rest) +> default) <{{sE}} encToks ts) [target_tm]⊢*
              ((rest +> default) <{{sB}} encToks (.t0 :: ts)) := by go_star
          rcases (ih rest.length hrest).1 rest rfl (.t0 :: ts) with hg | ⟨q1, l1, hl1, hPB, hs1⟩
          · exact Or.inl (goodStar_prepend hs0 hg)
          · rcases hPB with ⟨rfl, u, rfl⟩ | ⟨rfl, u, rfl⟩
            · right
              refine ⟨sB, 1 :: 1 :: 0 :: u, by simp [← hl, ← hl1],
                Or.inr ⟨rfl, Or.inl ⟨u, rfl⟩⟩, hs0.trans (hs1.trans ?_)⟩
              go_star
            · have hb : (((1 :: 1 :: 1 :: u) +> default) {{sB}}> encToks (.t0 :: ts)) [target_tm]⊢*
                  (((1 :: 1 :: 1 :: u) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
              cases u with
              | nil =>
                left
                refine goodStar_prepend (hs0.trans (hs1.trans hb)) ?_
                refine goodStar_prepend
                  (c₂ := default {{sE}}> encToks (.t0 :: .t10 :: .t10 :: .t0 :: ts)) ?_
                  (goodStar_mE (.t0 :: .t10 :: .t10 :: .t0 :: ts))
                go_star
              | cons b4 v =>
                have hv_le : v.length + 4 ≤ n := by
                  have : (1 :: 1 :: 1 :: b4 :: v).length = rest.length := hl1
                  simp at this; omega
                rcases b4 with ⟨_ | _ | k4, hk4⟩
                · rcases runC1110 v hv_le (.t0 :: ts) with hg2 | ⟨w, hw, hsA⟩ | ⟨w, hw, hsB⟩
                  · exact Or.inl (goodStar_prepend (hs0.trans (hs1.trans hb)) hg2)
                  · right
                    have ha : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                        (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                    refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hl1, hw],
                      Or.inr ⟨rfl, Or.inr ⟨1 :: w, rfl⟩⟩,
                      hs0.trans (hs1.trans (hb.trans (hsA.trans ha)))⟩
                  · right
                    have hb2 : (((1 :: 1 :: 0 :: 1 :: w) +> default) {{sB}}> encToks (.t0 :: ts)) [target_tm]⊢*
                        (((1 :: 1 :: 0 :: 1 :: w) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
                    have ha2 : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                        (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                    refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hl1, hw],
                      Or.inr ⟨rfl, Or.inr ⟨1 :: w, rfl⟩⟩,
                      hs0.trans (hs1.trans (hb.trans (hsB.trans (hb2.trans ((c_on_1101 w (.t0 :: ts)).trans ha2)))))⟩
                · rcases runC1111 v hv_le (.t0 :: ts) with hg2 | ⟨w, hw, hsA⟩ | ⟨w, hw, hsB⟩
                  · exact Or.inl (goodStar_prepend (hs0.trans (hs1.trans hb)) hg2)
                  · right
                    have ha : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                        (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                    refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hl1, hw],
                      Or.inr ⟨rfl, Or.inr ⟨1 :: w, rfl⟩⟩,
                      hs0.trans (hs1.trans (hb.trans (hsA.trans ha)))⟩
                  · right
                    have hb2 : (((1 :: 1 :: 0 :: 1 :: w) +> default) {{sB}}> encToks (.t0 :: ts)) [target_tm]⊢*
                        (((1 :: 1 :: 0 :: 1 :: w) +> default) <{{sC}} encToks (.t0 :: ts)) := by go_star
                    have ha2 : (((1 :: 1 :: 1 :: 1 :: w) +> default) {{sA}}> encToks (.t0 :: ts)) [target_tm]⊢*
                        (((1 :: 1 :: 1 :: 1 :: 1 :: w) +> default) {{sB}}> encToks ts) := by go_star
                    refine ⟨sB, 1 :: 1 :: 1 :: 1 :: 1 :: w, by simp [← hl, ← hl1, hw],
                      Or.inr ⟨rfl, Or.inr ⟨1 :: w, rfl⟩⟩,
                      hs0.trans (hs1.trans (hb.trans (hsB.trans (hb2.trans ((c_on_1101 w (.t0 :: ts)).trans ha2)))))⟩
                · omega
        · omega

open Solution

/-- Prepend `k` zeros onto a half-tape. -/
def rep0Wall : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (0 : Fin 2) >> rep0Wall k t

/-- Run-length encoded left half-tape `0^{k_0} 1 0^{k_1} 1 ...`. -/
def zeroTapeWall : List ℕ → zB
  | [] => default
  | k :: Z => rep0Wall k ((1 : Fin 2) >> zeroTapeWall Z)

/-- Non-adjacent-one right half-tape `0^{m_0+1} 1 0^{m_1+1} 1 ...` over `default`. -/
def nzBaseWall : List ℕ → zB
  | [] => default
  | m :: Ms => rep0Wall (m + 1) ((1 : Fin 2) >> nzBaseWall Ms)

/-- Canonical default-wall configuration (`sE` moving right or `sD` moving left). -/
def encodeWall (isER : Bool) (M Z : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  if isER then (zeroTapeWall Z) {{sE}}> (nzBaseWall M)
  else (zeroTapeWall Z) <{{sD}} (nzBaseWall M)

/-- Prepend `k` copies of `.t0` onto a token stream. -/
def repT0 : ℕ → List RTok → List RTok
  | 0, ts => ts
  | k + 1, ts => .t0 :: repT0 k ts

/-- Token encoding of `(1 : Fin 2) >> nzBaseWall M`. -/
def oneConsNzToks : List ℕ → List RTok
  | [] => [.t10]
  | m :: Ms => .t10 :: repT0 m (oneConsNzToks Ms)

/-- Canonical `zeroTapeWall` representation of an arbitrary binary prefix `l +> default`. -/
def bitsToZ : List (Fin 2) → List ℕ
  | [] => []
  | b :: rest => if b = 0 then push0ZWall (bitsToZ rest) else 0 :: bitsToZ rest

/-- Termination of `{{sB}}>` at the blank right tail `encToks [] = default`. -/
theorem blank_tail_exits (l : List (Fin 2)) :
    GoodStar ((l +> default) {{sB}}> default) := by
  have h_zero_cons_zt : ∀ Z₀ : List ℕ,
      ((0 : Fin 2) >> zeroTapeWall Z₀) = zeroTapeWall (push0ZWall Z₀) := by
    intro Z₀
    cases Z₀ with
    | nil => simp [zeroTapeWall, push0ZWall, ListBlank.cons_zero_default]
    | cons _ _ => rfl
  have h_bits : ∀ w : List (Fin 2), (w +> default) = zeroTapeWall (bitsToZ w) := by
    intro w
    induction w with
    | nil => rfl
    | cons b rest ih =>
      rcases b with ⟨_ | _ | k, hk⟩
      · change ((0 : Fin 2) >> (rest +> default)) =
          zeroTapeWall (if (0 : Fin 2) = 0 then push0ZWall (bitsToZ rest) else 0 :: bitsToZ rest)
        rw [ih, if_pos rfl]
        exact h_zero_cons_zt (bitsToZ rest)
      · change ((1 : Fin 2) >> (rest +> default)) =
          zeroTapeWall (if (1 : Fin 2) = 0 then push0ZWall (bitsToZ rest) else 0 :: bitsToZ rest)
        have h10 : ((1 : Fin 2) = 0) → False := by decide
        rw [ih, if_neg h10]
        rfl
      · omega
  have h_rep0_toks : ∀ (k : ℕ) (ts : List RTok),
      rep0Wall k (encToks ts) = encToks (repT0 k ts) := by
    intro k
    induction k with
    | zero => intro ts; rfl
    | succ k ih => intro ts; simp only [rep0Wall, repT0, encToks, ih]
  have h_one_nz : ∀ M₀ : List ℕ,
      ((1 : Fin 2) >> nzBaseWall M₀) = encToks (oneConsNzToks M₀) := by
    intro M₀
    induction M₀ with
    | nil =>
      simp [nzBaseWall, oneConsNzToks, encToks, ListBlank.cons_zero_default]
    | cons m Ms ih =>
      simp only [nzBaseWall, rep0Wall, oneConsNzToks, encToks]
      rw [ih, h_rep0_toks]
  have h_step_some : ∀ (b b' : Bool) (M₀ M' Z₀ Z' : List ℕ),
      stepDefaultDefWall (b, M₀, Z₀) = some (b', M', Z') →
      ((encodeWall b M₀ Z₀) [target_tm]⊢* (encodeWall b' M' Z')) := by
    intro b b' M₀ M' Z₀ Z' hs
    cases b with
    | true =>
      cases M₀ with
      | nil =>
        simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        simp only [encodeWall, ↓reduceIte, Bool.false_eq_true, nzBaseWall, zeroTapeWall, rep0Wall]
        go_star
      | cons m1 Ms =>
        cases m1 with
        | zero =>
          simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl, rfl⟩
          simp only [encodeWall, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
          go_star
        | succ m1' =>
          cases m1' with
          | zero =>
            cases Ms with
            | nil =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              simp only [encodeWall, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
              go_star
            | cons m2 Ms' =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              simp only [encodeWall, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
              go_star
          | succ m =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl⟩
            simp only [encodeWall, ↓reduceIte, Bool.false_eq_true, nzBaseWall, zeroTapeWall, rep0Wall]
            go_star
    | false =>
      cases Z₀ with
      | nil => cases hs
      | cons z0 Zs =>
        cases z0 with
        | zero =>
          cases Zs with
          | nil => cases hs
          | cons z1 Zs' =>
            cases z1 with
            | zero =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
              go_star
            | succ z1' =>
              cases z1' with
              | zero =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
                go_star
              | succ z1'' =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
                go_star
        | succ z0' =>
          cases z0' with
          | zero =>
            cases Zs with
            | nil => cases hs
            | cons z1 Zs' =>
              cases z1 with
              | zero =>
                cases Zs' with
                | nil => cases hs
                | cons z2 Zs'' =>
                  cases z2 with
                  | zero =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl, rfl⟩
                    simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall,
                      rep0Wall, ← h_zero_cons_zt]
                    go_star
                  | succ _ => cases hs
              | succ z1' =>
                cases z1' with
                | zero =>
                  simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl, rfl⟩
                  simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall,
                    rep0Wall]
                  go_star
                | succ z1'' =>
                  cases z1'' with
                  | zero =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl, rfl⟩
                    simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall,
                      rep0Wall]
                    go_star
                  | succ z1''' =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl, rfl⟩
                    simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall,
                      rep0Wall]
                    go_star
          | succ z0'' =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl⟩
            simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, zeroTapeWall, rep0Wall]
            go_star
  have h_iter_some : ∀ (n : ℕ) (b b' : Bool) (M₀ M' Z₀ Z' : List ℕ),
      iterStepDefWall n (b, M₀, Z₀) = some (b', M', Z') →
      ((encodeWall b M₀ Z₀) [target_tm]⊢* (encodeWall b' M' Z')) := by
    intro n
    induction n with
    | zero =>
      intro b b' M₀ M' Z₀ Z' h0
      simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl, rfl⟩
      exact ReachesStar.refl _ _
    | succ n ih =>
      intro b b' M₀ M' Z₀ Z' hn
      simp only [iterStepDefWall] at hn
      cases hs : stepDefaultDefWall (b, M₀, Z₀) with
      | none => rw [hs] at hn; cases hn
      | some s1 =>
        rw [hs] at hn
        rcases s1 with ⟨b1, M1, Z1⟩
        exact (h_step_some b b1 M₀ M1 Z₀ Z1 hs).trans (ih b1 b' M1 M' Z1 Z' hn)
  have h_step_none : ∀ (b : Bool) (M₀ Z₀ : List ℕ),
      stepDefaultDefWall (b, M₀, Z₀) = none → GoodStar (encodeWall b M₀ Z₀) := by
    intro b M₀ Z₀ hnone
    cases b with
    | true =>
      cases M₀ with
      | nil => cases hnone
      | cons m1 Ms =>
        cases m1 with
        | zero => cases hnone
        | succ m1' =>
          cases m1' with
          | zero => cases Ms <;> cases hnone
          | succ _ => cases hnone
    | false =>
      cases Z₀ with
      | nil =>
        have hs : (encodeWall false M₀ []) [target_tm]⊢*
            (default <{{sE}} ((1 : Fin 2) >> nzBaseWall M₀)) := by
          simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, zeroTapeWall]
          go_star
        rw [h_one_nz M₀, headLeft_default_eq] at hs
        exact goodStar_prepend hs (goodStar_mE (.t0 :: oneConsNzToks M₀))
      | cons z0 Zs =>
        cases z0 with
        | zero =>
          cases Zs with
          | nil =>
            have hs : (encodeWall false M₀ [0]) [target_tm]⊢*
                (default <{{sA}} ((0 : Fin 2) >> (1 : Fin 2) >> nzBaseWall M₀)) := by
              simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, zeroTapeWall, rep0Wall]
              go_star
            rw [h_one_nz M₀] at hs
            change (encodeWall false M₀ [0]) [target_tm]⊢*
                (default <{{sA}} encToks (.t0 :: oneConsNzToks M₀)) at hs
            rw [headLeft_default_eq] at hs
            exact goodStar_prepend hs (goodStar_mA (.t0 :: .t0 :: oneConsNzToks M₀))
          | cons z1 Zs' =>
            cases z1 with
            | zero => cases hnone
            | succ z1' => cases z1' <;> cases hnone
        | succ z0' =>
          cases z0' with
          | zero =>
            cases Zs with
            | nil =>
              have hs : (encodeWall false M₀ [1]) [target_tm]⊢*
                  (default <{{sA}}
                    ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> nzBaseWall M₀)) := by
                simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, zeroTapeWall, rep0Wall]
                go_star
              rw [h_one_nz M₀] at hs
              change (encodeWall false M₀ [1]) [target_tm]⊢*
                  (default <{{sA}} encToks (.t0 :: .t0 :: .t0 :: oneConsNzToks M₀)) at hs
              rw [headLeft_default_eq] at hs
              exact goodStar_prepend hs (goodStar_mA (.t0 :: .t0 :: .t0 :: .t0 :: oneConsNzToks M₀))
            | cons z1 Zs' =>
              cases z1 with
              | zero =>
                cases Zs' with
                | nil =>
                  have hs : (encodeWall false M₀ [1, 0]) [target_tm]⊢*
                      (default <{{sF}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> nzBaseWall M₀)) := by
                    simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, zeroTapeWall, rep0Wall]
                    go_star
                  exact goodStar_prepend hs (goodStar_halt (by bb_halt))
                | cons z2 Zs'' =>
                  cases z2 with
                  | zero => cases hnone
                  | succ z2' =>
                    have hs : (encodeWall false M₀ (1 :: 0 :: (z2' + 1) :: Zs'')) [target_tm]⊢*
                        (((0 : Fin 2) >> rep0Wall z2' ((1 : Fin 2) >> zeroTapeWall Zs'')) <{{sF}}
                          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> nzBaseWall M₀)) := by
                      simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, zeroTapeWall, rep0Wall]
                      go_star
                    exact goodStar_prepend hs (goodStar_halt (by bb_halt))
              | succ z1' =>
                cases z1' with
                | zero => cases hnone
                | succ z1'' => cases z1'' <;> cases hnone
          | succ _ => cases hnone
  have h_wall_exits : ∀ (b : Bool) (M₀ Z₀ : List ℕ), GoodStar (encodeWall b M₀ Z₀) := by
    intro b M₀ Z₀
    rcases stepDefaultDefWall_terminates (defWall_bounce_bound defWall_hs3_and_hs12) b M₀ Z₀ with
      ⟨n, b', M', Z', hn, hnone⟩
    exact goodStar_prepend (h_iter_some n b b' M₀ M' Z₀ Z' hn) (h_step_none b' M' Z' hnone)
  rw [h_bits l]
  cases hZ : bitsToZ l with
  | nil =>
    have hs : ((zeroTapeWall []) {{sB}}> default) [target_tm]⊢*
        (default <{{sA}} encToks []) := by
      simp only [zeroTapeWall, encToks]
      go_star
    rw [headLeft_default_eq] at hs
    exact goodStar_prepend hs (goodStar_mA [.t0])
  | cons z0 Zs =>
    cases z0 with
    | zero =>
      have hs : ((zeroTapeWall (0 :: Zs)) {{sB}}> default) [target_tm]⊢*
          encodeWall false [] Zs := by
        simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
        go_star
      exact goodStar_prepend hs (h_wall_exits false [] Zs)
    | succ z0' =>
      cases z0' with
      | zero =>
        have hs : ((zeroTapeWall (1 :: Zs)) {{sB}}> default) [target_tm]⊢*
            encodeWall true [] (0 :: Zs) := by
          simp only [encodeWall, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
          go_star
        exact goodStar_prepend hs (h_wall_exits true [] (0 :: Zs))
      | succ z =>
        have hs : ((zeroTapeWall ((z + 2) :: Zs)) {{sB}}> default) [target_tm]⊢*
            encodeWall false [] (z :: Zs) := by
          simp only [encodeWall, Bool.false_eq_true, ↓reduceIte, nzBaseWall, zeroTapeWall, rep0Wall]
          go_star
        exact goodStar_prepend hs (h_wall_exits false [] (z :: Zs))

/-- Multi-step sweep across an entire right-tape token stack `ts : List RTok`. -/
theorem sweep_right_stack_exits (ts : List RTok) :
    ∀ (l : List (Fin 2)) (q : Fin 6), (q = sA ∨ q = sB) →
      ∃ c', (((l +> default) {{q}}> encToks ts) [target_tm]⊢* c') ∧
        ((∃ s', ValidSeg s' ∧ c' = evalCfg s') ∨ (step target_tm c').isNone) := by
  induction ts with
  | nil =>
    intro l q hq
    rcases hq with rfl | rfl
    · have hs : ((l +> default) {{sA}}> encToks []) [target_tm]⊢*
          (((1 :: l) +> default) {{sB}}> default) := by go_star
      exact goodStar_prepend hs (blank_tail_exits (1 :: l))
    · exact blank_tail_exits l
  | cons tok rest ih =>
    intro l q hq
    cases tok with
    | t0 =>
      rcases hq with rfl | rfl
      · have hs : ((l +> default) {{sA}}> encToks (.t0 :: rest)) [target_tm]⊢*
            (((1 :: l) +> default) {{sB}}> encToks rest) := by go_star
        exact goodStar_prepend hs (ih (1 :: l) sB (Or.inr rfl))
      · have heq : ((l +> default) {{sB}}> encToks (.t0 :: rest)) =
            (((0 :: l) +> default) <{{sB}} encToks rest) := by
          simp [encToks, ListBlank.head_cons, ListBlank.tail_cons]
        rw [heq]
        rcases (left_box (0 :: l).length).1 (0 :: l) rfl rest with hg | ⟨q', l', _, hPB, hs1⟩
        · exact hg
        · have hq' : q' = sA ∨ q' = sB := by
            rcases hPB with ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
          exact goodStar_prepend hs1 (ih l' q' hq')
    | t10 =>
      rcases hq with rfl | rfl
      · have hs : ((l +> default) {{sA}}> encToks (.t10 :: rest)) [target_tm]⊢*
            (((1 :: 1 :: l) +> default) {{sA}}> encToks rest) := by go_star
        exact goodStar_prepend hs (ih (1 :: 1 :: l) sA (Or.inl rfl))
      · have hs : ((l +> default) {{sB}}> encToks (.t10 :: rest)) [target_tm]⊢*
            ((l +> default) <{{sF}} encToks (.t0 :: .t0 :: rest)) := by go_star
        rcases f_box_step l (.t0 :: .t0 :: rest) with hg | ⟨l1, _, _, hs1⟩
        · exact goodStar_prepend hs hg
        · have he : ((l1 +> default) {{sE}}> encToks (.t0 :: .t0 :: rest)) [target_tm]⊢*
              (((1 :: 1 :: l1) +> default) {{sB}}> encToks rest) := by go_star
          exact goodStar_prepend (hs.trans (hs1.trans he)) (ih (1 :: 1 :: l1) sB (Or.inr rfl))

/-- Initial canonical segmented state reached from the blank tape in 6 steps. -/
def s₀ : SegState := (.mA, 0, [.t0, .t0, .t10])

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  simp only [s₀, evalCfg, prepend10]
  go_plus

/-- Every canonical segmented state advances in `≥ 1` steps to a segmented state or halt. -/
theorem segmented_step_sound (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, k, ts⟩
  have hbody : evalCfg (m, k, ts) =
      match m with
      | .mA => default {{sA}}> encToks (add10 k ts)
      | .mE => default {{sE}}> encToks (add10 k ts) := by
    cases m <;> simp [evalCfg, encToks_add10]
  rw [hbody]
  cases m with
  | mA =>
    cases hstream : add10 k ts with
    | nil =>
      have hs1 : (default {{sA}}> encToks []) [target_tm]⊢⁺
          (((1 :: []) +> default) {{sB}}> default) := by go_plus
      rcases blank_tail_exits [1] with ⟨c', hsc, hfin⟩
      exact ⟨c', stepPlus_stepStar_stepPlus hs1 hsc, hfin⟩
    | cons tok rest =>
      cases tok with
      | t0 =>
        have hs1 : (default {{sA}}> encToks (.t0 :: rest)) [target_tm]⊢⁺
            (((1 :: []) +> default) {{sB}}> encToks rest) := by go_plus
        rcases sweep_right_stack_exits rest [1] sB (Or.inr rfl) with ⟨c', hsc, hfin⟩
        exact ⟨c', stepPlus_stepStar_stepPlus hs1 hsc, hfin⟩
      | t10 =>
        have hs1 : (default {{sA}}> encToks (.t10 :: rest)) [target_tm]⊢⁺
            (((1 :: 1 :: []) +> default) {{sA}}> encToks rest) := by go_plus
        rcases sweep_right_stack_exits rest [1, 1] sA (Or.inl rfl) with ⟨c', hsc, hfin⟩
        exact ⟨c', stepPlus_stepStar_stepPlus hs1 hsc, hfin⟩
  | mE =>
    cases hstream : add10 k ts with
    | nil =>
      have hs1 : (default {{sE}}> encToks []) [target_tm]⊢⁺
          (((1 :: 1 :: []) +> default) {{sB}}> default) := by go_plus
      rcases blank_tail_exits [1, 1] with ⟨c', hsc, hfin⟩
      exact ⟨c', stepPlus_stepStar_stepPlus hs1 hsc, hfin⟩
    | cons tok rest =>
      cases tok with
      | t0 =>
        have hs1 : (default {{sE}}> encToks (.t0 :: rest)) [target_tm]⊢⁺
            (((1 :: []) +> default) {{sA}}> encToks rest) := by go_plus
        rcases sweep_right_stack_exits rest [1] sA (Or.inl rfl) with ⟨c', hsc, hfin⟩
        exact ⟨c', stepPlus_stepStar_stepPlus hs1 hsc, hfin⟩
      | t10 =>
        have hs1 : (default {{sE}}> encToks (.t10 :: rest)) [target_tm]⊢⁺
            (default {{sA}}> encToks (.t0 :: .t0 :: .t0 :: .t0 :: .t0 :: rest)) := by go_plus
        exact ⟨evalCfg (mkSeg .mA (.t0 :: .t0 :: .t0 :: .t0 :: .t0 :: rest)),
          by rw [evalCfg_mkSeg_mA]; exact hs1,
          Or.inl ⟨_, trivial, rfl⟩⟩

/-- Closure of the canonical segmented system under `⊢⁺`. -/
theorem segmented_system_closed :
    ∀ s, ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound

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
    ⟨[.mA, .mE], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA
