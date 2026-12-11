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
# Busy Beaver Machine `1RB3LB---4LA1RB_2LA4LA4LB3RB1RA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB3LB---4LA1RB_2LA4LA4LB3RB1RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3LBHHH4LA1RB_2LA4LA4LB3RB1RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB3LB---4LA1RB_2LA4LA4LB3RB1RA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 3 Dir.left)
  | 0, 2 => none
  | 0, 3 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 4 => some (some 1, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 4 Dir.left)
  | 1, 2 => some (some 1, Stmt.write 4 Dir.left)
  | 1, 3 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

open Counter

theorem default_head5 : (default : zB).head = 0 := rfl
theorem default_tail5 : (default : zB).tail = default := rfl

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, default_head5]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write, default_head5, default_tail5, listblank_append_cons, listblank_append_nil])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1))

/-- Active head modes for `1RB3LB---4LA1RB_2LA4LA4LB3RB1RA`. -/
inductive SegMode where
  | mBR
  | mAL
  | mBL
deriving DecidableEq

/-- Left half-tape sub-alphabet `{1, 3}` (omitting `0`, `2`, and `4`). -/
inductive SymL where
  | l1
  | l3
deriving DecidableEq

/-- Right half-tape sub-alphabet `{2, 3, 4}` (omitting `0` and `1`). -/
inductive SymR where
  | r2
  | r3
  | r4
deriving DecidableEq

/-- Maps `SymL` tokens to `Fin 5` symbols in `{1, 3}`. -/
@[simp]
def lSym : SymL → Fin 5
  | .l1 => 1
  | .l3 => 3

/-- Maps `SymR` tokens to `Fin 5` symbols in `{2, 3, 4}`. -/
@[simp]
def rSym : SymR → Fin 5
  | .r2 => 2
  | .r3 => 3
  | .r4 => 4

/-- Single-cell word map on the left half-tape. -/
@[simp]
def lWord (x : SymL) : List (Fin 5) := [lSym x]

/-- Single-cell word map on the right half-tape. -/
@[simp]
def rWord (x : SymR) : List (Fin 5) := [rSym x]

/-- Encodes a left token list onto the blank half-tape `default`. -/
@[simp]
def encL : List SymL → zB
  | [] => default
  | x :: xs => lSym x >> encL xs

/-- Encodes a right token list onto the blank half-tape `default`. -/
@[simp]
def encR : List SymR → zB
  | [] => default
  | x :: xs => rSym x >> encR xs

/-- Prepends a unary `4`-run prefix of length `k` onto a half-tape. -/
@[simp]
def prepend4 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (4 : Fin 5) >> prepend4 k t

/-- Pushes `k` copies of `.r4` onto a right token list `Rs`. -/
@[simp]
def pushR4 : ℕ → List SymR → List SymR
  | 0, Rs => Rs
  | k + 1, Rs => .r4 :: pushR4 k Rs

/-- Encoding equivalence between `pushR4 k Rs` and `prepend4 k (encR Rs)`. -/
theorem encR_pushR4 : ∀ (k : ℕ) (Rs : List SymR), encR (pushR4 k Rs) = prepend4 k (encR Rs)
  | 0, _ => rfl
  | k + 1, Rs => by
    simp only [pushR4, encR, rSym, prepend4]
    exact congrArg ((4 : Fin 5) >> ·) (encR_pushR4 k Rs)

/-- Full segmented state `(m, k, Ls, Rs)` with front `4`-run register `k` on `R`. -/
abbrev SegState := SegMode × ℕ × List SymL × List SymR

/-- Projects the active `SegMode` from `SegState`. -/
@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Unconditional validity across all `SegState` inhabitants. -/
@[simp]
def ValidSeg (_ : SegState) : Prop := True

/-- Left half-tape segmented decomposition over `{1, 3}`. -/
@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.1.map lWord)]

/-- Two-region right half-tape segmented decomposition `[.reg [4] k, .finWord ...]`. -/
@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [4] s.2.1, .finWord (s.2.2.2.map rWord)]

theorem encWords_lWord :
    ∀ Ls : List SymL, WordRunStack.encWords lWord Ls = encL Ls
  | [] => rfl
  | x :: Ls => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, lWord, encL,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (lSym x >> ·) (encWords_lWord Ls)

@[simp]
theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.2.1 := by
  simp only [segsL, WordRunStack.evalSegmentedHalf_finWord_map]
  exact encWords_lWord s.2.2.1

theorem encWords_rWord :
    ∀ Rs : List SymR, WordRunStack.encWords rWord Rs = encR Rs
  | [] => rfl
  | x :: Rs => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (rSym x >> ·) (encWords_rWord Rs)

theorem pow4_append_eq_prepend4 :
    ∀ (k : ℕ) (t : zB), (([4] : List (Fin 5)) ^ k) +> t = prepend4 k t
  | 0, _ => rfl
  | k + 1, t => by
    change ([4] ++ ([4] ^ k)) +> t = (4 : Fin 5) >> prepend4 k t
    simp only [List.cons_append, List.nil_append, listblank_append_cons,
      pow4_append_eq_prepend4 k t]

@[simp]
theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prepend4 s.2.1 (encR s.2.2.2) := by
  have hfin : evalSegmentedHalf [.finWord (s.2.2.2.map rWord)] = encR s.2.2.2 := by
    rw [WordRunStack.evalSegmentedHalf_finWord_map]
    exact encWords_rWord s.2.2.2
  rw [segsR, evalSegmentedHalf, evalSegRegion, hfin]
  exact pow4_append_eq_prepend4 s.2.1 (encR s.2.2.2)

/-- Every encoded left half-tape avoids symbol `4`. -/
theorem noFactor_4_encL :
    ∀ Ls : List SymL, WordRunStack.NoFactor [(4 : Fin 5)] (encL Ls)
  | [] => WordRunStack.noFactor_default [(4 : Fin 5)] 0 (by decide) (by decide)
  | x :: Ls => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(4 : Fin 5)] _ (encL Ls)
        (noFactor_4_encL Ls) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

/-- Prefix-extensible nowhere-density on `segsL` via forbidden factor `[4]`. -/
theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [(4 : Fin 5)]
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_4_encL s.2.2.1)

/-- Every encoded right token suffix avoids symbol `1`. -/
theorem noFactor_1_encR :
    ∀ Rs : List SymR, WordRunStack.NoFactor [(1 : Fin 5)] (encR Rs)
  | [] => WordRunStack.noFactor_default [(1 : Fin 5)] 0 (by decide) (by decide)
  | x :: Rs => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(1 : Fin 5)] _ (encR Rs)
        (noFactor_1_encR Rs) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

/-- Prepending `4^k` preserves avoidance of symbol `1`. -/
theorem noFactor_1_prepend4 :
    ∀ (k : ℕ) {t : zB}, WordRunStack.NoFactor [(1 : Fin 5)] t →
      WordRunStack.NoFactor [(1 : Fin 5)] (prepend4 k t)
  | 0, _, ht => ht
  | k + 1, t, ht =>
    WordRunStack.noFactor_cons_of_nth_ne [(1 : Fin 5)] (4 : Fin 5) (prepend4 k t)
      (noFactor_1_prepend4 k ht) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

/-- Prefix-extensible nowhere-density on `segsR` via forbidden factor `[1]`. -/
theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [(1 : Fin 5)]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1_prepend4 s.2.1 (noFactor_1_encR s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Concrete configuration evaluator across `.mBR`, `.mAL`, and `.mBL`. -/
@[simp]
def evalSegCfg : SegMode → ℕ → List SymL → List SymR → Cfg (Fin 5) (Fin 2)
  | .mBR, k, Ls, Rs =>
    (applyView (.id []) (encL Ls)) {{1}}> (applyView (.id []) (prepend4 k (encR Rs)))
  | .mAL, k, Ls, Rs =>
    (applyView (.id []) (encL Ls)) <{{0}} (applyView (.id []) (prepend4 k (encR Rs)))
  | .mBL, k, Ls, Rs =>
    (applyView (.id []) (encL Ls)) <{{1}} (applyView (.id []) (prepend4 k (encR Rs)))

/-- Evaluates a `SegState` tuple into its raw Turing machine configuration. -/
@[simp]
def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 2) (vL vR : HalfTapeView (Fin 5)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

/-- Initial segmented state reached after `1` raw step from `init []`. -/
@[simp]
def s₀ : SegState := (.mBR, 0, [.l1], [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, prepend4, encL, encR, lSym,
    listblank_append_nil, default_head5, default_tail5]
  execute

/-- Unified leftward-scanning configuration (`false` for `.mAL`, `true` for `.mBL`). -/
@[simp]
def cfgL : Bool → List SymL → ℕ → List SymR → Cfg (Fin 5) (Fin 2)
  | false, Ls, k, Rs => evalSegCfg .mAL k Ls Rs
  | true, Ls, k, Rs => evalSegCfg .mBL k Ls Rs

/-- Total target state of a leftward sweep across `Ls : List SymL` starting in `.mAL` or `.mBL`. -/
@[simp]
def sweepLOut : List SymL → Bool → ℕ → List SymR → SegState
  | [], false, k, Rs => (.mBR, k, [.l1], Rs)
  | [], true, k, Rs => (.mBR, k + 2, [.l1], Rs)
  | .l1 :: Ls', false, k, Rs => sweepLOut Ls' true 0 (.r3 :: pushR4 k Rs)
  | .l3 :: Ls', false, k, Rs => sweepLOut Ls' false (k + 1) Rs
  | .l1 :: Ls', true, k, Rs => sweepLOut Ls' false (k + 1) Rs
  | .l3 :: Ls', true, k, Rs => (.mBR, k, .l3 :: Ls', Rs)

theorem step_cfgAL_nil (k : ℕ) (Rs : List SymR) :
    (cfgL false [] k Rs) [target_tm]⊢⁺ evalCfg (.mBR, k, [.l1], Rs) := by
  simp only [cfgL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_cfgAL_l1 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgL false (.l1 :: Ls) k Rs) [target_tm]⊢⁺ cfgL true Ls 0 (.r3 :: pushR4 k Rs) := by
  simp only [cfgL, evalSegCfg, applyView, encL, encR, lSym, rSym, prepend4, encR_pushR4,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l3 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgL false (.l3 :: Ls) k Rs) [target_tm]⊢⁺ cfgL false Ls (k + 1) Rs := by
  simp only [cfgL, evalSegCfg, applyView, encL, lSym, prepend4, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_nil (k : ℕ) (Rs : List SymR) :
    (cfgL true [] k Rs) [target_tm]⊢⁺ evalCfg (.mBR, k + 2, [.l1], Rs) := by
  simp only [cfgL, evalCfg, evalSegCfg, applyView, prepend4, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head5, default_tail5]
  execute

theorem step_cfgBL_l1 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgL true (.l1 :: Ls) k Rs) [target_tm]⊢⁺ cfgL false Ls (k + 1) Rs := by
  simp only [cfgL, evalSegCfg, applyView, encL, lSym, prepend4, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l3 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgL true (.l3 :: Ls) k Rs) [target_tm]⊢⁺ evalCfg (.mBR, k, .l3 :: Ls, Rs) := by
  simp only [cfgL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

/-- Full `List SymL`-inductive leftward sweep from either `.mAL` (`false`) or `.mBL` (`true`). -/
theorem reach_sweepL (Ls : List SymL) (isB : Bool) (k : ℕ) (Rs : List SymR) :
    (cfgL isB Ls k Rs) [target_tm]⊢⁺ evalCfg (sweepLOut Ls isB k Rs) := by
  induction Ls generalizing isB k Rs with
  | nil =>
    cases isB with
    | false => simpa [sweepLOut] using step_cfgAL_nil k Rs
    | true => simpa [sweepLOut] using step_cfgBL_nil k Rs
  | cons x Ls' ih =>
    cases isB with
    | false =>
      cases x with
      | l1 =>
        simp only [sweepLOut]
        exact ReachesPlus.trans (step_cfgAL_l1 Ls' k Rs) (ih true 0 (.r3 :: pushR4 k Rs))
      | l3 =>
        simp only [sweepLOut]
        exact ReachesPlus.trans (step_cfgAL_l3 Ls' k Rs) (ih false (k + 1) Rs)
    | true =>
      cases x with
      | l1 =>
        simp only [sweepLOut]
        exact ReachesPlus.trans (step_cfgBL_l1 Ls' k Rs) (ih false (k + 1) Rs)
      | l3 =>
        simpa [sweepLOut] using step_cfgBL_l3 Ls' k Rs

theorem stepOut_trans {c1 c2 : Cfg (Fin 5) (Fin 2)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hout⟩
  exact ⟨cfg', ReachesPlus.trans h1 h2p, hout⟩

/-- Right-facing `B` configuration reading a leading `4` above `encR Rs`. -/
@[simp]
def cfgB4 (Ls : List SymL) (Rs : List SymR) : Cfg (Fin 5) (Fin 2) :=
  evalSegCfg .mBR 1 Ls Rs

theorem step_cfgB4_nil (Ls : List SymL) :
    (cfgB4 Ls []) [target_tm]⊢⁺ evalCfg (.mBR, 0, .l1 :: .l1 :: Ls, []) := by
  simp only [cfgB4, evalCfg, evalSegCfg, applyView, prepend4, encL, encR, lSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head5, default_tail5]
  execute

theorem step_cfgB4_r2 (Ls : List SymL) (rem : List SymR) :
    (cfgB4 Ls (.r2 :: rem)) [target_tm]⊢⁺ ((encL (.l1 :: Ls)) {{0}}> encR (.r2 :: rem)) := by
  simp only [cfgB4, evalSegCfg, applyView, prepend4, encL, encR, lSym, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgB4_r3 (Ls : List SymL) (rem : List SymR) :
    (cfgB4 Ls (.r3 :: rem)) [target_tm]⊢⁺ evalCfg (.mAL, 1, .l1 :: Ls, rem) := by
  simp only [cfgB4, evalCfg, evalSegCfg, applyView, prepend4, encL, encR, lSym, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgB4_r4 (Ls : List SymL) (rem : List SymR) :
    (cfgB4 Ls (.r4 :: rem)) [target_tm]⊢⁺ evalCfg (.mBR, 0, .l1 :: .l1 :: Ls, rem) := by
  simp only [cfgB4, evalCfg, evalSegCfg, applyView, prepend4, encL, encR, lSym, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

/-- Exhaustive resolution of `cfgB4 Ls Rs` across `Rs = []` and `Rs = r :: rem`. -/
theorem reach_cfgB4 (Ls : List SymL) (Rs : List SymR) :
    ∃ cfg', ((cfgB4 Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases Rs with _ | ⟨r, rem⟩
  · exact ⟨evalCfg (.mBR, 0, .l1 :: .l1 :: Ls, []), step_cfgB4_nil Ls,
      Or.inl ⟨(.mBR, 0, .l1 :: .l1 :: Ls, []), trivial, rfl⟩⟩
  · cases r with
    | r2 =>
      refine ⟨(encL (.l1 :: Ls)) {{0}}> encR (.r2 :: rem), step_cfgB4_r2 Ls rem, Or.inr ?_⟩
      simp [encR, rSym, Turing.ListBlank.head_cons, step, target_tm]
    | r3 =>
      exact ⟨evalCfg (.mAL, 1, .l1 :: Ls, rem), step_cfgB4_r3 Ls rem,
        Or.inl ⟨(.mAL, 1, .l1 :: Ls, rem), trivial, rfl⟩⟩
    | r4 =>
      exact ⟨evalCfg (.mBR, 0, .l1 :: .l1 :: Ls, rem), step_cfgB4_r4 Ls rem,
        Or.inl ⟨(.mBR, 0, .l1 :: .l1 :: Ls, rem), trivial, rfl⟩⟩

theorem step_mBR_k2 (k : ℕ) (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR (k + 2) Ls Rs) [target_tm]⊢⁺ evalCfg (.mBR, k, .l1 :: .l1 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend4, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_nil (Ls : List SymL) :
    (evalSegCfg .mBR 0 Ls []) [target_tm]⊢⁺ evalCfg (.mAL, 0, Ls, [.r2]) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend4, encR, rSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mBR_r2 (Ls : List SymL) (rem : List SymR) :
    (evalSegCfg .mBR 0 Ls (.r2 :: rem)) [target_tm]⊢⁺ evalCfg (.mBL, 1, Ls, rem) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend4, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r3 (Ls : List SymL) (rem : List SymR) :
    (evalSegCfg .mBR 0 Ls (.r3 :: rem)) [target_tm]⊢⁺ evalSegCfg .mBR 0 (.l3 :: Ls) rem := by
  simp only [evalSegCfg, applyView, prepend4, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

/-- `List SymR`-inductive rightward `B`-sweep across `.r3` chains at `k = 0`. -/
theorem reach_sweepR (Rs : List SymR) (Ls : List SymL) :
    ∃ cfg', ((evalSegCfg .mBR 0 Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Rs generalizing Ls with
  | nil =>
    exact ⟨evalCfg (.mAL, 0, Ls, [.r2]), step_mBR_nil Ls,
      Or.inl ⟨(.mAL, 0, Ls, [.r2]), trivial, rfl⟩⟩
  | cons r rem ih =>
    cases r with
    | r2 =>
      exact ⟨evalCfg (.mBL, 1, Ls, rem), step_mBR_r2 Ls rem,
        Or.inl ⟨(.mBL, 1, Ls, rem), trivial, rfl⟩⟩
    | r3 =>
      exact stepOut_trans (step_mBR_r3 Ls rem) (ih (.l3 :: Ls))
    | r4 =>
      exact reach_cfgB4 Ls rem

/-- Total positive-step segmented transition soundness across all modes and tape contents. -/
theorem segmented_step_sound (m : SegMode) (k : ℕ) (Ls : List SymL) (Rs : List SymR) :
    ∃ cfg', ((evalSegCfg m k Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBR =>
    rcases k with _ | _ | k'
    · exact reach_sweepR Rs Ls
    · exact reach_cfgB4 Ls Rs
    · exact ⟨evalCfg (.mBR, k', .l1 :: .l1 :: Ls, Rs), step_mBR_k2 k' Ls Rs,
        Or.inl ⟨(.mBR, k', .l1 :: .l1 :: Ls, Rs), trivial, rfl⟩⟩
  | mAL =>
    let s' := sweepLOut Ls false k Rs
    exact ⟨evalCfg s', reach_sweepL Ls false k Rs, Or.inl ⟨s', trivial, rfl⟩⟩
  | mBL =>
    let s' := sweepLOut Ls true k Rs
    exact ⟨evalCfg s', reach_sweepL Ls true k Rs, Or.inl ⟨s', trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.mBR, .mAL, .mBL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB3LBHHH4LA1RB_2LA4LA4LB3RB1RA
