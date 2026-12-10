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
# Busy Beaver Machine `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` (1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---, 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---)
-- derived_from: suspects/partial/accelerated/m_1rb0lc_1lc0rb_0le1ld_1lb1la_0ra1lf_0lahhh/has_queried_acceleration.lean, mirrored E1 conjugate from `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`

open BusyBeaver

local notation "zB" => ListBlank (Fin 2)

/-- E1 state-conjugation mapping from anchor `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` states `(A,B,C,D,E,F)` to `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` `(B,C,E,A,F,D)` (with spatial mirror left ↔ right). -/
abbrev sA : Fin 6 := 1
abbrev sB : Fin 6 := 2
abbrev sC : Fin 6 := 4
abbrev sD : Fin 6 := 0
abbrev sE : Fin 6 := 5
abbrev sF : Fin 6 := 3

private theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Five left-entering control states `{sA, sB, sD, sE, sF}` (`{B, C, A, F, D}` in `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`) for finite-box excursions. -/
inductive Q5 where
  | A | B | D | E | F
  deriving DecidableEq

def qToFin : Q5 → Fin 6
  | .A => sA
  | .B => sB
  | .D => sD
  | .E => sE
  | .F => sF

/-- Maximum consecutive leading `0`s directly behind the left-moving head for each `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` TM state. -/
def cap (q : Fin 6) : ℕ :=
  match q.val with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 3
  | _ => 0

/-- Left-boundary checkpoint modes at blank left tape `default` (`vL = .id []`),
    parameterized by the mirrored state (`sB=C`, `sC=E`, `sD=A`) and the exact number of leading `0`s
    on the right half-tape behind the head (`≤ cap q`). -/
inductive SegMode where
  | mB0
  | mB1
  | mB2
  | mC1
  | mC2
  | mC3
  | mD0
  | mD1
  deriving DecidableEq

/-- Prefix-code tokens for the right half-tape (`Kraft sum = 15/16 < 1`),
    certifying `NoFactor [0, 0, 0, 0, 1]`. -/
inductive LTok where
  | t1
  | t10
  | t100
  | t1000
  deriving DecidableEq

/-- Bit codeword of each `LTok` (head-adjacent `1` followed by `0..3` zeros). -/
def lWord : LTok → List (Fin 2)
  | .t1 => [1]
  | .t10 => [1, 0]
  | .t100 => [1, 0, 0]
  | .t1000 => [1, 0, 0, 0]

/-- Segmented system state `(mode, d, ts)`: active unary `1^d` register directly adjacent to
    the leading-zero view prefix, followed by the `LTok` stack `ts` encoding the right half-tape. -/
abbrev SegState := SegMode × ℕ × List LTok

def ValidSeg (_ : SegState) : Prop := True

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Prepends `n` copies of `1` onto a half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` copies of `0` onto a half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Evaluates a list of `LTok` prefix-code tokens onto `default`. -/
def encToks : List LTok → zB
  | [] => default
  | tok :: rest => lWord tok +> encToks rest

/-- Right half-tape with `z` leading `0`s directly before `encToks ts`. -/
def zL (z : ℕ) (ts : List LTok) : zB := prependZeros z (encToks ts)

/-- Conses `1` onto `zL z ts` for `z ≤ 3`, absorbing up to 3 leading `0`s into one `LTok`. -/
def pushOneL (z : ℕ) (ts : List LTok) : List LTok :=
  match z with
  | 0 => .t1 :: ts
  | 1 => .t10 :: ts
  | 2 => .t100 :: ts
  | _ => .t1000 :: ts

/-- Splits a leading run of `.t1` tokens into `(d, rest)`. -/
def peelOnes : List LTok → ℕ × List LTok
  | .t1 :: rest => let p := peelOnes rest; (p.1 + 1, p.2)
  | ts => (0, ts)

/-- Prepends `d` unary `.t1` tokens onto `ts`. -/
def addOnes : ℕ → List LTok → List LTok
  | 0, ts => ts
  | d + 1, ts => .t1 :: addOnes d ts

/-- Empty left half-tape `default` at left-boundary checkpoints (mirrored E1 orientation). -/
def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

/-- Two-region right half-tape: unary `[1]^d` register `.reg` followed by `LTok` stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.map lWord)]

private theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  induction n with
  | zero => simp [prependOnes]
  | succ k ih =>
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc,
      ListBlank.append_cons, ListBlank.append_nil, ih]
    rfl

private theorem evalSegmentedHalf_lWord :
    ∀ ts : List LTok, evalSegmentedHalf [.finWord (ts.map lWord)] = encToks ts
  | [] => by simp [encToks, evalSegmentedHalf, evalSegRegion]
  | tok :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih, encToks]

private theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependOnes s.2.1 (encToks s.2.2) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ s.2.1) +>
    evalSegmentedHalf [.finWord (s.2.2.map lWord)] = prependOnes s.2.1 (encToks s.2.2)
  rw [evalSegmentedHalf_lWord, ones_pow_append]

private theorem prependOnes_encToks_eq (d : ℕ) (ts : List LTok) :
    prependOnes d (encToks ts) = encToks (addOnes d ts) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [prependOnes, addOnes, encToks, lWord, ih]
    rfl

private theorem peelOnes_sound (ts : List LTok) :
    prependOnes (peelOnes ts).1 (encToks (peelOnes ts).2) = encToks ts := by
  induction ts with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | t1 =>
      simp only [peelOnes, prependOnes, ih]
      rfl
    | t10 | t100 | t1000 => rfl

private theorem pushOneL_sound {z : ℕ} (hz : z ≤ 3) (ts : List LTok) :
    (1 : Fin 2) >> zL z ts = zL 0 (pushOneL z ts) := by
  rcases z with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- Configuration evaluation at a `SegState` checkpoint (`segsL` is `default`, mirrored E1). -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let body := prependOnes s.2.1 (encToks s.2.2)
  match s.1 with
  | .mB0 => default <{{sB}} body
  | .mB1 => default <{{sB}} ((0 : Fin 2) >> body)
  | .mB2 => default <{{sB}} ((0 : Fin 2) >> (0 : Fin 2) >> body)
  | .mC1 => default <{{sC}} ((0 : Fin 2) >> body)
  | .mC2 => default <{{sC}} ((0 : Fin 2) >> (0 : Fin 2) >> body)
  | .mC3 => default <{{sC}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> body)
  | .mD0 => default <{{sD}} body
  | .mD1 => default <{{sD}} ((0 : Fin 2) >> body)

private theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

private theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mB0 =>
    refine ⟨sB, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mB1 =>
    refine ⟨sB, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mB2 =>
    refine ⟨sB, .id [], .id [0, 0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mC1 =>
    refine ⟨sC, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mC2 =>
    refine ⟨sC, .id [], .id [0, 0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mC3 =>
    refine ⟨sC, .id [], .id [0, 0, 0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mD0 =>
    refine ⟨sD, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))
  | mD1 =>
    refine ⟨sD, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, segsL, evalSegmentedHalf, applyView]))

-- ============================================================================
-- 1. Bilateral `IsNowhereDenseHalf` Proofs (`[0, 0, 0, 0, 1]` on L, `[1]` on R)
-- ============================================================================

private abbrev patL : List (Fin 2) := [0, 0, 0, 0, 1]

private theorem noFactor_patL_default : WordRunStack.NoFactor patL default :=
  WordRunStack.noFactor_default patL 4 (by decide) (by decide)

private theorem noFactor_patL_cons_one {t : zB} (ht : WordRunStack.NoFactor patL t) :
    WordRunStack.NoFactor patL ((1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne patL 1 t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

private theorem noFactor_patL_encToks : ∀ ts : List LTok,
    WordRunStack.NoFactor patL (encToks ts)
  | [] => noFactor_patL_default
  | tok :: rest => by
    have ih := noFactor_patL_encToks rest
    cases rest with
    | nil =>
      cases tok with
      | t1 => exact noFactor_patL_cons_one noFactor_patL_default
      | t10 =>
        change WordRunStack.NoFactor patL ((1 : Fin 2) >> (0 : Fin 2) >> default)
        rw [ListBlank.cons_zero_default]
        exact noFactor_patL_cons_one noFactor_patL_default
      | t100 =>
        change WordRunStack.NoFactor patL ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default)
        rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default]
        exact noFactor_patL_cons_one noFactor_patL_default
      | t1000 =>
        change WordRunStack.NoFactor patL
          ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default)
        rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default, ListBlank.cons_zero_default]
        exact noFactor_patL_cons_one noFactor_patL_default
    | cons tok2 rest2 =>
      have hhd : (encToks (tok2 :: rest2)).nth 0 = 1 := by
        cases tok2 <;> exact WordRunStack.nth_cons_zero 1 _
      cases tok with
      | t1 => exact noFactor_patL_cons_one ih
      | t10 =>
        have h0 : WordRunStack.NoFactor patL ((0 : Fin 2) >> encToks (tok2 :: rest2)) :=
          WordRunStack.noFactor_cons_of_nth_ne patL 0 _ ih 1 (by decide)
            (by rw [WordRunStack.nth_cons_one, hhd]; decide)
        exact noFactor_patL_cons_one h0
      | t100 =>
        have h1 : WordRunStack.NoFactor patL ((0 : Fin 2) >> encToks (tok2 :: rest2)) :=
          WordRunStack.noFactor_cons_of_nth_ne patL 0 _ ih 1 (by decide)
            (by rw [WordRunStack.nth_cons_one, hhd]; decide)
        have h0 : WordRunStack.NoFactor patL
            ((0 : Fin 2) >> (0 : Fin 2) >> encToks (tok2 :: rest2)) :=
          WordRunStack.noFactor_cons_of_nth_ne patL 0 _ h1 2 (by decide)
            (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, hhd]; decide)
        exact noFactor_patL_cons_one h0
      | t1000 =>
        have h2 : WordRunStack.NoFactor patL ((0 : Fin 2) >> encToks (tok2 :: rest2)) :=
          WordRunStack.noFactor_cons_of_nth_ne patL 0 _ ih 1 (by decide)
            (by rw [WordRunStack.nth_cons_one, hhd]; decide)
        have h1 : WordRunStack.NoFactor patL
            ((0 : Fin 2) >> (0 : Fin 2) >> encToks (tok2 :: rest2)) :=
          WordRunStack.noFactor_cons_of_nth_ne patL 0 _ h2 2 (by decide)
            (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, hhd]; decide)
        have h0 : WordRunStack.NoFactor patL
            ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encToks (tok2 :: rest2)) :=
          WordRunStack.noFactor_cons_of_nth_ne patL 0 _ h1 3 (by decide)
            (by
              rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
                WordRunStack.nth_cons_one, hhd]
              decide)
        exact noFactor_patL_cons_one h0

private theorem noFactor_patL_prependOnes (d : ℕ) {t : zB}
    (ht : WordRunStack.NoFactor patL t) :
    WordRunStack.NoFactor patL (prependOnes d t) := by
  induction d with
  | zero => exact ht
  | succ k ih => exact noFactor_patL_cons_one ih

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1]
    (fun _ _ => WordRunStack.noFactor_default [1] 0 (by decide) (by decide))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR patL
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_patL_prependOnes s.2.1 (noFactor_patL_encToks s.2.2))

-- ============================================================================
-- 2. Basic `ReachesStar` / `ReachesPlus` Helpers and Finite Box Micro-Steps
-- ============================================================================


private theorem reachesStar_refl (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c :=
  ⟨0, rfl⟩

private theorem reachesStar_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢* c₂) (h2 : c₂ [target_tm]⊢* c₃) :
    c₁ [target_tm]⊢* c₃ := by
  rcases h1 with ⟨n1, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  refine ⟨n1 + n2, ?_⟩
  unfold multiStep at hn1 hn2 ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, hn1]
  exact hn2

private theorem reachesPlus_trans_star {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : c₂ [target_tm]⊢* c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h1 with ⟨n1, hpos, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  refine ⟨n1 + n2, by omega, ?_⟩
  unfold multiStep at hn1 hn2 ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, hn1]
  exact hn2

private theorem reachesPlus_to_star {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : c₁ [target_tm]⊢⁺ c₂) : c₁ [target_tm]⊢* c₂ :=
  ⟨h.choose, h.choose_spec.2⟩

/-- Micro-step lemmas for right-entering box rules (each ≤ 12 steps). -/
private theorem ms_A1 (l r : zB) :
    (((1 : Fin 2) >> r) <{{sA}} l) [target_tm]⊢* (((0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_A0 (l r : zB) :
    (((0 : Fin 2) >> r) <{{sA}} l) [target_tm]⊢* (r <{{sB}} ((1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_retA1 (l r : zB) :
    (r {{sA}}> ((1 : Fin 2) >> l)) [target_tm]⊢* (((0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_F0 (l r : zB) :
    (((0 : Fin 2) >> r) <{{sF}} l) [target_tm]⊢* (r <{{sA}} ((1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_F1 (l r : zB) :
    (((1 : Fin 2) >> r) <{{sF}} l) [target_tm]⊢* (r <{{sD}} ((1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_B1 (l r : zB) :
    (((1 : Fin 2) >> r) <{{sB}} l) [target_tm]⊢* (r <{{sF}} ((1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_B0 (l r : zB) :
    (((0 : Fin 2) >> r) <{{sB}} l) [target_tm]⊢* (r <{{sC}} ((0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_B00 (l r : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> r) <{{sB}} l) [target_tm]⊢*
      (((1 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_B01_enter (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> r) <{{sB}} l) [target_tm]⊢*
      (r <{{sE}} ((1 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_ret01 (l r : zB) :
    (((0 : Fin 2) >> r) {{sA}}> ((1 : Fin 2) >> (0 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_D0 (l r : zB) :
    (((0 : Fin 2) >> r) <{{sD}} l) [target_tm]⊢* (((1 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_D1 (l r : zB) :
    (((1 : Fin 2) >> r) <{{sD}} l) [target_tm]⊢* (r <{{sB}} ((0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_D10 (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> r) <{{sD}} l) [target_tm]⊢*
      (r <{{sC}} ((0 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_D11_enter (l r : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> r) <{{sD}} l) [target_tm]⊢*
      (r <{{sF}} ((1 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_D100_enter (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r) <{{sD}} l) [target_tm]⊢*
      (r <{{sA}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_ret111 (l r : zB) :
    (r {{sA}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_D101_enter (l r : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) <{{sD}} l) [target_tm]⊢*
      (r <{{sE}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_mid001 (l r : zB) :
    (((0 : Fin 2) >> r) {{sA}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> r) <{{sE}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_ret101 (l r : zB) :
    (((0 : Fin 2) >> r) {{sA}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E0 (l r : zB) :
    (((0 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢* (r <{{sD}} ((0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E00_enter (l r : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢*
      (r <{{sF}} ((1 : Fin 2) >> (1 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_ret11 (l r : zB) :
    (r {{sA}}> ((1 : Fin 2) >> (1 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E01 (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢*
      (r <{{sB}} ((0 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E010 (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢*
      (r <{{sC}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E011_enter (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢*
      (r <{{sF}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E0100_enter (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢*
      (r <{{sA}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_ret0111 (l r : zB) :
    (((0 : Fin 2) >> r) {{sA}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E0101_enter (l r : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) <{{sE}} l) [target_tm]⊢*
      (r <{{sE}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_mid0001 (l r : zB) :
    (((0 : Fin 2) >> r) {{sA}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> r) <{{sE}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_ret0101 (l r : zB) :
    (((0 : Fin 2) >> r) {{sA}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)) [target_tm]⊢*
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) {{sA}}> l) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_E1_halt (l r : zB) :
    (step target_tm (((1 : Fin 2) >> r) <{{sE}} l)).isNone := by
  bb_halt

-- ============================================================================
-- 3. Compositional Finite-Box Operator `runBox5` & Exact Soundness
-- ============================================================================

/-- Fuel-indexed recursive box evaluator (structurally recursive on fuel `k`). -/
def runBox5F : ℕ → Q5 → List (Fin 2) → Option (List (Fin 2))
  | 0, _, _ => none
  | k + 1, q, u =>
    match q, u with
    | .A, [] => none
    | .A, 1 :: t => some (0 :: t)
    | .A, 0 :: t => (runBox5F k .B t).map (0 :: ·)
    | .F, [] => none
    | .F, 0 :: t => (runBox5F k .A t).map (0 :: ·)
    | .F, 1 :: t => (runBox5F k .D t).map (0 :: ·)
    | .B, [] => none
    | .B, [0] => none
    | .B, 1 :: t => (runBox5F k .F t).map (0 :: ·)
    | .B, 0 :: 0 :: t => some (1 :: 0 :: t)
    | .B, 0 :: 1 :: t => (runBox5F k .E t).map (fun t' => 0 :: 1 :: t')
    | .D, [] => none
    | .D, 0 :: t => some (1 :: t)
    | .D, [1] => none
    | .D, [1, 0] => none
    | .D, 1 :: 1 :: t => (runBox5F k .F t).map (fun t' => 0 :: 1 :: t')
    | .D, 1 :: 0 :: 0 :: t => (runBox5F k .A t).map (fun t' => 0 :: 0 :: 0 :: t')
    | .D, 1 :: 0 :: 1 :: t =>
        match runBox5F k .E t with
        | none => none
        | some t1 => (runBox5F k .E t1).map (fun t2 => 0 :: 0 :: 1 :: t2)
    | .E, [] => none
    | .E, 1 :: _ => none
    | .E, [0] => none
    | .E, [0, 1] => none
    | .E, [0, 1, 0] => none
    | .E, 0 :: 0 :: t => (runBox5F k .F t).map (fun t' => 0 :: 0 :: t')
    | .E, 0 :: 1 :: 1 :: t =>
        match runBox5F k .F t with
        | none => none
        | some t1 => (runBox5F k .E t1).map (fun t2 => 0 :: 0 :: 1 :: t2)
    | .E, 0 :: 1 :: 0 :: 0 :: t => (runBox5F k .A t).map (fun t' => 0 :: 1 :: 0 :: 0 :: t')
    | .E, 0 :: 1 :: 0 :: 1 :: t =>
        match runBox5F k .E t with
        | none => none
        | some t1 => (runBox5F k .E t1).map (fun t2 => 0 :: 1 :: 0 :: 1 :: t2)

private theorem runBox5F_len : ∀ (k : ℕ) (q : Q5) (u u' : List (Fin 2)),
    runBox5F k q u = some u' → u'.length = u.length
  | 0, _, _, _, h => by simp [runBox5F] at h
  | k + 1, q, u, u', h => by
    cases q with
    | A =>
      rcases u with _ | ⟨b, t⟩
      · simp [runBox5F] at h
      · rcases fin2_cases b with rfl | rfl
        · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
          simp [runBox5F_len k .B t t' ht']
        · simp [runBox5F] at h; subst h; rfl
    | F =>
      rcases u with _ | ⟨b, t⟩
      · simp [runBox5F] at h
      · rcases fin2_cases b with rfl | rfl
        · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
          simp [runBox5F_len k .A t t' ht']
        · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
          simp [runBox5F_len k .D t t' ht']
    | B =>
      rcases u with _ | ⟨b0, t1⟩
      · simp [runBox5F] at h
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · simp [runBox5F] at h
          · rcases fin2_cases b1 with rfl | rfl
            · simp [runBox5F] at h; subst h; rfl
            · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
              simp [runBox5F_len k .E t2 t' ht']
        · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
          simp [runBox5F_len k .F t1 t' ht']
    | D =>
      rcases u with _ | ⟨b0, t1⟩
      · simp [runBox5F] at h
      · rcases fin2_cases b0 with rfl | rfl
        · simp [runBox5F] at h; subst h; rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · simp [runBox5F] at h
          · rcases fin2_cases b1 with rfl | rfl
            · rcases t2 with _ | ⟨b2, t3⟩
              · simp [runBox5F] at h
              · rcases fin2_cases b2 with rfl | rfl
                · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
                  simp [runBox5F_len k .A t3 t' ht']
                · simp only [runBox5F] at h
                  cases h1 : runBox5F k .E t3 with
                  | none => simp [h1] at h
                  | some t3' =>
                    rw [h1] at h
                    rcases Option.map_eq_some_iff.mp h with ⟨t3'', ht3'', rfl⟩
                    simp [runBox5F_len k .E t3' t3'' ht3'', runBox5F_len k .E t3 t3' h1]
            · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
              simp [runBox5F_len k .F t2 t' ht']
    | E =>
      rcases u with _ | ⟨b0, t1⟩
      · simp [runBox5F] at h
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · simp [runBox5F] at h
          · rcases fin2_cases b1 with rfl | rfl
            · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
              simp [runBox5F_len k .F t2 t' ht']
            · rcases t2 with _ | ⟨b2, t3⟩
              · simp [runBox5F] at h
              · rcases fin2_cases b2 with rfl | rfl
                · rcases t3 with _ | ⟨b3, t4⟩
                  · simp [runBox5F] at h
                  · rcases fin2_cases b3 with rfl | rfl
                    · rcases Option.map_eq_some_iff.mp h with ⟨t', ht', rfl⟩
                      simp [runBox5F_len k .A t4 t' ht']
                    · simp only [runBox5F] at h
                      cases h1 : runBox5F k .E t4 with
                      | none => simp [h1] at h
                      | some t4' =>
                        rw [h1] at h
                        rcases Option.map_eq_some_iff.mp h with ⟨t4'', ht4'', rfl⟩
                        simp [runBox5F_len k .E t4' t4'' ht4'', runBox5F_len k .E t4 t4' h1]
                · simp only [runBox5F] at h
                  cases h1 : runBox5F k .F t3 with
                  | none => simp [h1] at h
                  | some t3' =>
                    rw [h1] at h
                    rcases Option.map_eq_some_iff.mp h with ⟨t3'', ht3'', rfl⟩
                    simp [runBox5F_len k .E t3' t3'' ht3'', runBox5F_len k .F t3 t3' h1]
        · simp [runBox5F] at h

private theorem runBox5F_indep : ∀ (k₁ k₂ : ℕ) (q : Q5) (u : List (Fin 2)),
    u.length ≤ k₁ → u.length ≤ k₂ → runBox5F k₁ q u = runBox5F k₂ q u
  | 0, k₂, q, u, h1, _ => by
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    cases k₂ <;> cases q <;> rfl
  | k₁ + 1, 0, q, u, _, h2 => by
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    cases q <;> rfl
  | k₁ + 1, k₂ + 1, q, u, h1, h2 => by
    cases q with
    | A =>
      rcases u with _ | ⟨b, t⟩
      · rfl
      · rcases fin2_cases b with rfl | rfl
        · simp only [runBox5F]
          rw [runBox5F_indep k₁ k₂ .B t (by simp at h1; omega) (by simp at h2; omega)]
        · rfl
    | F =>
      rcases u with _ | ⟨b, t⟩
      · rfl
      · rcases fin2_cases b with rfl | rfl
        · simp only [runBox5F]
          rw [runBox5F_indep k₁ k₂ .A t (by simp at h1; omega) (by simp at h2; omega)]
        · simp only [runBox5F]
          rw [runBox5F_indep k₁ k₂ .D t (by simp at h1; omega) (by simp at h2; omega)]
    | B =>
      rcases u with _ | ⟨b0, t1⟩
      · rfl
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · rfl
          · rcases fin2_cases b1 with rfl | rfl
            · rfl
            · simp only [runBox5F]
              rw [runBox5F_indep k₁ k₂ .E t2 (by simp at h1; omega) (by simp at h2; omega)]
        · simp only [runBox5F]
          rw [runBox5F_indep k₁ k₂ .F t1 (by simp at h1; omega) (by simp at h2; omega)]
    | D =>
      rcases u with _ | ⟨b0, t1⟩
      · rfl
      · rcases fin2_cases b0 with rfl | rfl
        · rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · rfl
          · rcases fin2_cases b1 with rfl | rfl
            · rcases t2 with _ | ⟨b2, t3⟩
              · rfl
              · rcases fin2_cases b2 with rfl | rfl
                · simp only [runBox5F]
                  rw [runBox5F_indep k₁ k₂ .A t3 (by simp at h1; omega) (by simp at h2; omega)]
                · simp only [runBox5F]
                  have he : runBox5F k₁ .E t3 = runBox5F k₂ .E t3 :=
                    runBox5F_indep k₁ k₂ .E t3 (by simp at h1; omega) (by simp at h2; omega)
                  rw [he]
                  cases hr : runBox5F k₂ .E t3 with
                  | none => rfl
                  | some t3' =>
                    have hlt := runBox5F_len k₂ .E t3 t3' hr
                    dsimp only
                    rw [runBox5F_indep k₁ k₂ .E t3'
                      (by simp at h1; omega) (by simp at h2; omega)]
            · simp only [runBox5F]
              rw [runBox5F_indep k₁ k₂ .F t2 (by simp at h1; omega) (by simp at h2; omega)]
    | E =>
      rcases u with _ | ⟨b0, t1⟩
      · rfl
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · rfl
          · rcases fin2_cases b1 with rfl | rfl
            · simp only [runBox5F]
              rw [runBox5F_indep k₁ k₂ .F t2 (by simp at h1; omega) (by simp at h2; omega)]
            · rcases t2 with _ | ⟨b2, t3⟩
              · rfl
              · rcases fin2_cases b2 with rfl | rfl
                · rcases t3 with _ | ⟨b3, t4⟩
                  · rfl
                  · rcases fin2_cases b3 with rfl | rfl
                    · simp only [runBox5F]
                      rw [runBox5F_indep k₁ k₂ .A t4
                        (by simp at h1; omega) (by simp at h2; omega)]
                    · simp only [runBox5F]
                      have he : runBox5F k₁ .E t4 = runBox5F k₂ .E t4 :=
                        runBox5F_indep k₁ k₂ .E t4 (by simp at h1; omega) (by simp at h2; omega)
                      rw [he]
                      cases hr : runBox5F k₂ .E t4 with
                      | none => rfl
                      | some t4' =>
                        have hlt := runBox5F_len k₂ .E t4 t4' hr
                        dsimp only
                        rw [runBox5F_indep k₁ k₂ .E t4'
                          (by simp at h1; omega) (by simp at h2; omega)]
                · simp only [runBox5F]
                  have hf : runBox5F k₁ .F t3 = runBox5F k₂ .F t3 :=
                    runBox5F_indep k₁ k₂ .F t3 (by simp at h1; omega) (by simp at h2; omega)
                  rw [hf]
                  cases hr : runBox5F k₂ .F t3 with
                  | none => rfl
                  | some t3' =>
                    have hlt := runBox5F_len k₂ .F t3 t3' hr
                    dsimp only
                    rw [runBox5F_indep k₁ k₂ .E t3'
                      (by simp at h1; omega) (by simp at h2; omega)]
        · rfl

/-- Exact compositional box excursion operator `runBox5 q u`:
    returns `some u'` when entering `u` from the left in state `q` exits left in state `sA`
    with rewritten box `u'` (`u'.length = u.length`), and `none` when it halts or exits right. -/
def runBox5 (q : Q5) (u : List (Fin 2)) : Option (List (Fin 2)) :=
  runBox5F u.length q u

private theorem runBox5_eq_fuel {k : ℕ} {q : Q5} {u : List (Fin 2)} (hk : u.length ≤ k) :
    runBox5F k q u = runBox5 q u :=
  runBox5F_indep k u.length q u hk le_rfl

private theorem runBox5_len {q : Q5} {u u' : List (Fin 2)} (h : runBox5 q u = some u') :
    u'.length = u.length :=
  runBox5F_len u.length q u u' h

private theorem runBox5_nil (q : Q5) : runBox5 q [] = none := by
  cases q <;> rfl

private theorem runBox5_A_1 (t : List (Fin 2)) : runBox5 .A (1 :: t) = some (0 :: t) := rfl

private theorem runBox5_A_0 (t : List (Fin 2)) :
    runBox5 .A (0 :: t) = (runBox5 .B t).map (0 :: ·) := by
  simp [runBox5, runBox5F]

private theorem runBox5_F_0 (t : List (Fin 2)) :
    runBox5 .F (0 :: t) = (runBox5 .A t).map (0 :: ·) := by
  simp [runBox5, runBox5F]

private theorem runBox5_F_1 (t : List (Fin 2)) :
    runBox5 .F (1 :: t) = (runBox5 .D t).map (0 :: ·) := by
  simp [runBox5, runBox5F]

private theorem runBox5_B_1 (t : List (Fin 2)) :
    runBox5 .B (1 :: t) = (runBox5 .F t).map (0 :: ·) := by
  simp [runBox5, runBox5F]

private theorem runBox5_B_00 (t : List (Fin 2)) :
    runBox5 .B (0 :: 0 :: t) = some (1 :: 0 :: t) := rfl

private theorem runBox5_B_01 (t : List (Fin 2)) :
    runBox5 .B (0 :: 1 :: t) = (runBox5 .E t).map (fun t' => 0 :: 1 :: t') := by
  change (runBox5F (t.length + 1) .E t).map (fun t' => 0 :: 1 :: t') = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 1)]

private theorem runBox5_D_0 (t : List (Fin 2)) :
    runBox5 .D (0 :: t) = some (1 :: t) := rfl

private theorem runBox5_D_11 (t : List (Fin 2)) :
    runBox5 .D (1 :: 1 :: t) = (runBox5 .F t).map (fun t' => 0 :: 1 :: t') := by
  change (runBox5F (t.length + 1) .F t).map (fun t' => 0 :: 1 :: t') = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 1)]

private theorem runBox5_D_100 (t : List (Fin 2)) :
    runBox5 .D (1 :: 0 :: 0 :: t) = (runBox5 .A t).map (fun t' => 0 :: 0 :: 0 :: t') := by
  change (runBox5F (t.length + 2) .A t).map (fun t' => 0 :: 0 :: 0 :: t') = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 2)]

private theorem runBox5_D_101 (t : List (Fin 2)) :
    runBox5 .D (1 :: 0 :: 1 :: t) =
      match runBox5 .E t with
      | none => none
      | some t1 => (runBox5 .E t1).map (fun t2 => 0 :: 0 :: 1 :: t2) := by
  change (match runBox5F (t.length + 2) .E t with
      | none => none
      | some t1 => (runBox5F (t.length + 2) .E t1).map (fun t2 => 0 :: 0 :: 1 :: t2)) = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 2)]
  cases h1 : runBox5 .E t with
  | none => rfl
  | some t1 =>
    have hl := runBox5_len h1
    dsimp only
    rw [runBox5_eq_fuel (by omega : t1.length ≤ t.length + 2)]

private theorem runBox5_E_00 (t : List (Fin 2)) :
    runBox5 .E (0 :: 0 :: t) = (runBox5 .F t).map (fun t' => 0 :: 0 :: t') := by
  change (runBox5F (t.length + 1) .F t).map (fun t' => 0 :: 0 :: t') = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 1)]

private theorem runBox5_E_011 (t : List (Fin 2)) :
    runBox5 .E (0 :: 1 :: 1 :: t) =
      match runBox5 .F t with
      | none => none
      | some t1 => (runBox5 .E t1).map (fun t2 => 0 :: 0 :: 1 :: t2) := by
  change (match runBox5F (t.length + 2) .F t with
      | none => none
      | some t1 => (runBox5F (t.length + 2) .E t1).map (fun t2 => 0 :: 0 :: 1 :: t2)) = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 2)]
  cases h1 : runBox5 .F t with
  | none => rfl
  | some t1 =>
    have hl := runBox5_len h1
    dsimp only
    rw [runBox5_eq_fuel (by omega : t1.length ≤ t.length + 2)]

private theorem runBox5_E_0100 (t : List (Fin 2)) :
    runBox5 .E (0 :: 1 :: 0 :: 0 :: t) =
      (runBox5 .A t).map (fun t' => 0 :: 1 :: 0 :: 0 :: t') := by
  change (runBox5F (t.length + 3) .A t).map (fun t' => 0 :: 1 :: 0 :: 0 :: t') = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 3)]

private theorem runBox5_E_0101 (t : List (Fin 2)) :
    runBox5 .E (0 :: 1 :: 0 :: 1 :: t) =
      match runBox5 .E t with
      | none => none
      | some t1 => (runBox5 .E t1).map (fun t2 => 0 :: 1 :: 0 :: 1 :: t2) := by
  change (match runBox5F (t.length + 3) .E t with
      | none => none
      | some t1 => (runBox5F (t.length + 3) .E t1).map (fun t2 => 0 :: 1 :: 0 :: 1 :: t2)) = _
  rw [runBox5_eq_fuel (by omega : t.length ≤ t.length + 3)]
  cases h1 : runBox5 .E t with
  | none => rfl
  | some t1 =>
    have hl := runBox5_len h1
    dsimp only
    rw [runBox5_eq_fuel (by omega : t1.length ≤ t.length + 3)]

private theorem runBox5_head_zero {k : ℕ} {q : Q5} {u u' : List (Fin 2)}
    (hq : q = .A ∨ q = .E ∨ q = .F) (heq : runBox5F k q u = some u') :
    ∃ t', u' = 0 :: t' := by
  cases k with
  | zero => simp [runBox5F] at heq
  | succ k' =>
    rcases hq with rfl | rfl | rfl
    · rcases u with _ | ⟨b, t⟩
      · simp [runBox5F] at heq
      · rcases fin2_cases b with rfl | rfl
        · rcases Option.map_eq_some_iff.mp heq with ⟨t', _, rfl⟩; exact ⟨t', rfl⟩
        · simp [runBox5F] at heq; subst heq; exact ⟨t, rfl⟩
    · rcases u with _ | ⟨b0, t1⟩
      · simp [runBox5F] at heq
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · simp [runBox5F] at heq
          · rcases fin2_cases b1 with rfl | rfl
            · rcases Option.map_eq_some_iff.mp heq with ⟨t', _, rfl⟩; exact ⟨0 :: t', rfl⟩
            · rcases t2 with _ | ⟨b2, t3⟩
              · simp [runBox5F] at heq
              · rcases fin2_cases b2 with rfl | rfl
                · rcases t3 with _ | ⟨b3, t4⟩
                  · simp [runBox5F] at heq
                  · rcases fin2_cases b3 with rfl | rfl
                    · rcases Option.map_eq_some_iff.mp heq with ⟨t', _, rfl⟩
                      exact ⟨1 :: 0 :: 0 :: t', rfl⟩
                    · simp only [runBox5F] at heq
                      cases h1 : runBox5F k' .E t4 with
                      | none => simp [h1] at heq
                      | some t4' =>
                        rw [h1] at heq
                        rcases Option.map_eq_some_iff.mp heq with ⟨t4'', _, rfl⟩
                        exact ⟨1 :: 0 :: 1 :: t4'', rfl⟩
                · simp only [runBox5F] at heq
                  cases h1 : runBox5F k' .F t3 with
                  | none => simp [h1] at heq
                  | some t3' =>
                    rw [h1] at heq
                    rcases Option.map_eq_some_iff.mp heq with ⟨t3'', _, rfl⟩
                    exact ⟨0 :: 1 :: t3'', rfl⟩
        · simp [runBox5F] at heq
    · rcases u with _ | ⟨b, t⟩
      · simp [runBox5F] at heq
      · rcases fin2_cases b with rfl | rfl
        · rcases Option.map_eq_some_iff.mp heq with ⟨t', _, rfl⟩; exact ⟨t', rfl⟩
        · rcases Option.map_eq_some_iff.mp heq with ⟨t', _, rfl⟩; exact ⟨t', rfl⟩

/-- Reaching either a halting configuration or a right-exit at `r` with a valid `LTok` left tape
    whose leading zero run satisfies `z' ≤ cap q'` (and `z' ≥ 1` whenever `q' = sC`). -/
def BoxGoal (r : zB) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ cfg', (cfg [target_tm]⊢* cfg') ∧ (step target_tm cfg').isNone) ∨
  (∃ (q' : Fin 6) (z' : ℕ) (ts' : List LTok),
    (cfg [target_tm]⊢* (r <{{q'}} (zL z' ts'))) ∧ z' ≤ cap q' ∧ (q' = sC → 1 ≤ z'))

private theorem boxGoal_of_star {r : zB} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (hs : c₁ [target_tm]⊢* c₂) (hg : BoxGoal r c₂) : BoxGoal r c₁ := by
  rcases hg with ⟨cfg', h', hhalt⟩ | ⟨q', z', ts', h', hcap, hC⟩
  · exact Or.inl ⟨cfg', reachesStar_trans hs h', hhalt⟩
  · exact Or.inr ⟨q', z', ts', reachesStar_trans hs h', hcap, hC⟩

private theorem runBox5F_sound : ∀ (k : ℕ) (q : Q5) (u : List (Fin 2)),
    u.length ≤ k →
    ∀ (z : ℕ) (ts : List LTok) (r : zB), z ≤ cap (qToFin q) →
    match runBox5F k q u with
    | none => BoxGoal r ((u +> r) <{{qToFin q}} (zL z ts))
    | some u' => ((u +> r) <{{qToFin q}} (zL z ts)) [target_tm]⊢*
        ((u' +> r) {{sA}}> (zL z ts))
  | 0, q, u, hk, z, ts, r, hz => by
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    cases q with
    | A => exact Or.inr ⟨sA, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
    | B => exact Or.inr ⟨sB, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
    | D => exact Or.inr ⟨sD, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
    | E => exact Or.inr ⟨sE, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
    | F => exact Or.inr ⟨sF, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
  | k + 1, q, u, hk, z, ts, r, hz => by
    cases q with
    | A =>
      have hz0 : z = 0 := by simp [qToFin, cap] at hz; omega
      subst hz0
      rcases u with _ | ⟨b, t⟩
      · exact Or.inr ⟨sA, 0, ts, reachesStar_refl _, by decide, by decide⟩
      · rcases fin2_cases b with rfl | rfl
        · simp only [runBox5F]
          have hstep := ms_A0 (zL 0 ts) (t +> r)
          have hpush : (1 : Fin 2) >> zL 0 ts = zL 0 (.t1 :: ts) := rfl
          have ih := runBox5F_sound k .B t (by simp at hk; omega) 0 (.t1 :: ts) r (by decide)
          cases hr : runBox5F k .B t with
          | none =>
            rw [hr] at ih; rw [hpush] at hstep
            exact boxGoal_of_star hstep ih
          | some t' =>
            rw [hr] at ih
            exact reachesStar_trans (reachesStar_trans hstep (by rw [← hpush] at ih; exact ih))
              (ms_retA1 (zL 0 ts) (t' +> r))
        · exact ms_A1 (zL 0 ts) (t +> r)
    | F =>
      have hz0 : z = 0 := by simp [qToFin, cap] at hz; omega
      subst hz0
      rcases u with _ | ⟨b, t⟩
      · exact Or.inr ⟨sF, 0, ts, reachesStar_refl _, by decide, by decide⟩
      · rcases fin2_cases b with rfl | rfl
        · simp only [runBox5F]
          have hstep := ms_F0 (zL 0 ts) (t +> r)
          have hpush : (1 : Fin 2) >> zL 0 ts = zL 0 (.t1 :: ts) := rfl
          have ih := runBox5F_sound k .A t (by simp at hk; omega) 0 (.t1 :: ts) r (by decide)
          cases hr : runBox5F k .A t with
          | none => rw [hr] at ih; rw [hpush] at hstep; exact boxGoal_of_star hstep ih
          | some t' =>
            rw [hr] at ih
            exact reachesStar_trans (reachesStar_trans hstep (by rw [← hpush] at ih; exact ih))
              (ms_retA1 (zL 0 ts) (t' +> r))
        · simp only [runBox5F]
          have hstep := ms_F1 (zL 0 ts) (t +> r)
          have hpush : (1 : Fin 2) >> zL 0 ts = zL 0 (.t1 :: ts) := rfl
          have ih := runBox5F_sound k .D t (by simp at hk; omega) 0 (.t1 :: ts) r (by decide)
          cases hr : runBox5F k .D t with
          | none => rw [hr] at ih; rw [hpush] at hstep; exact boxGoal_of_star hstep ih
          | some t' =>
            rw [hr] at ih
            exact reachesStar_trans (reachesStar_trans hstep (by rw [← hpush] at ih; exact ih))
              (ms_retA1 (zL 0 ts) (t' +> r))
    | B =>
      have hz2 : z ≤ 2 := by simpa [qToFin, cap] using hz
      rcases u with _ | ⟨b0, t1⟩
      · exact Or.inr ⟨sB, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · exact Or.inr ⟨sC, z + 1, ts, ms_B0 (zL z ts) r,
              by simp [cap]; omega, fun _ => by omega⟩
          · rcases fin2_cases b1 with rfl | rfl
            · exact ms_B00 (zL z ts) (t2 +> r)
            · simp only [runBox5F]
              have hstep := ms_B01_enter (zL z ts) (t2 +> r)
              have hpush : (1 : Fin 2) >> (0 : Fin 2) >> zL z ts =
                  zL 0 (pushOneL (z + 1) ts) :=
                pushOneL_sound (by omega : z + 1 ≤ 3) ts
              have ih := runBox5F_sound k .E t2 (by simp at hk; omega)
                0 (pushOneL (z + 1) ts) r (by decide)
              cases hr : runBox5F k .E t2 with
              | none =>
                rw [hr] at ih; rw [hpush] at hstep
                exact boxGoal_of_star hstep ih
              | some t2' =>
                rw [hr] at ih
                obtain ⟨t2'', rfl⟩ := runBox5_head_zero (Or.inr (Or.inl rfl)) hr
                rw [← hpush] at ih
                exact reachesStar_trans (reachesStar_trans hstep ih)
                  (ms_ret01 (zL z ts) (t2'' +> r))
        · simp only [runBox5F]
          have hstep := ms_B1 (zL z ts) (t1 +> r)
          have hpush : (1 : Fin 2) >> zL z ts = zL 0 (pushOneL z ts) :=
            pushOneL_sound (by omega : z ≤ 3) ts
          have ih := runBox5F_sound k .F t1 (by simp at hk; omega)
            0 (pushOneL z ts) r (by decide)
          cases hr : runBox5F k .F t1 with
          | none =>
            rw [hr] at ih; rw [hpush] at hstep
            exact boxGoal_of_star hstep ih
          | some t1' =>
            rw [hr] at ih
            rw [← hpush] at ih
            exact reachesStar_trans (reachesStar_trans hstep ih)
              (ms_retA1 (zL z ts) (t1' +> r))
    | D =>
      have hz1 : z ≤ 1 := by simpa [qToFin, cap] using hz
      rcases u with _ | ⟨b0, t1⟩
      · exact Or.inr ⟨sD, z, ts, reachesStar_refl _, hz, fun h => by cases h⟩
      · rcases fin2_cases b0 with rfl | rfl
        · exact ms_D0 (zL z ts) (t1 +> r)
        · rcases t1 with _ | ⟨b1, t2⟩
          · exact Or.inr ⟨sB, z + 1, ts, ms_D1 (zL z ts) r,
              by simp [cap]; omega, fun h => by cases h⟩
          · rcases fin2_cases b1 with rfl | rfl
            · rcases t2 with _ | ⟨b2, t3⟩
              · exact Or.inr ⟨sC, z + 2, ts, ms_D10 (zL z ts) r,
                  by simp [cap]; omega, fun _ => by omega⟩
              · rcases fin2_cases b2 with rfl | rfl
                · simp only [runBox5F]
                  have hstep := ms_D100_enter (zL z ts) (t3 +> r)
                  have hpush : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> zL z ts =
                      zL 0 (.t1 :: .t1 :: pushOneL z ts) := by
                    rw [pushOneL_sound (by omega : z ≤ 3) ts]; rfl
                  have ih := runBox5F_sound k .A t3 (by simp at hk; omega)
                    0 (.t1 :: .t1 :: pushOneL z ts) r (by decide)
                  cases hr : runBox5F k .A t3 with
                  | none =>
                    rw [hr] at ih; rw [hpush] at hstep
                    exact boxGoal_of_star hstep ih
                  | some t3' =>
                    rw [hr] at ih
                    rw [← hpush] at ih
                    exact reachesStar_trans (reachesStar_trans hstep ih)
                      (ms_ret111 (zL z ts) (t3' +> r))
                · simp only [runBox5F]
                  have hstep := ms_D101_enter (zL z ts) (t3 +> r)
                  have hpush1 : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> zL z ts =
                      zL 0 (pushOneL (z + 2) ts) :=
                    pushOneL_sound (by omega : z + 2 ≤ 3) ts
                  have ih1 := runBox5F_sound k .E t3 (by simp at hk; omega)
                    0 (pushOneL (z + 2) ts) r (by decide)
                  cases hr1 : runBox5F k .E t3 with
                  | none =>
                    rw [hr1] at ih1; rw [hpush1] at hstep
                    exact boxGoal_of_star hstep ih1
                  | some t3' =>
                    dsimp only
                    rw [hr1] at ih1
                    have hlen1 := runBox5F_len k .E t3 t3' hr1
                    obtain ⟨t3'', rfl⟩ := runBox5_head_zero (Or.inr (Or.inl rfl)) hr1
                    rw [← hpush1] at ih1
                    have hmid := reachesStar_trans (reachesStar_trans hstep ih1)
                      (ms_mid001 (zL z ts) (t3'' +> r))
                    have hpush2 : (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> zL z ts =
                        zL 0 (.t10 :: pushOneL z ts) := by
                      rw [pushOneL_sound (by omega : z ≤ 3) ts]; rfl
                    have ih2 := runBox5F_sound k .E (0 :: t3'')
                      (by rw [hlen1]; simp at hk; omega)
                      0 (.t10 :: pushOneL z ts) r (by decide)
                    cases hr2 : runBox5F k .E (0 :: t3'') with
                    | none =>
                      rw [hr2] at ih2; rw [hpush2] at hmid
                      exact boxGoal_of_star hmid ih2
                    | some t3''' =>
                      rw [hr2] at ih2
                      obtain ⟨t3'''', rfl⟩ := runBox5_head_zero (Or.inr (Or.inl rfl)) hr2
                      rw [← hpush2] at ih2
                      exact reachesStar_trans (reachesStar_trans hmid ih2)
                        (ms_ret101 (zL z ts) (t3'''' +> r))
            · simp only [runBox5F]
              have hstep := ms_D11_enter (zL z ts) (t2 +> r)
              have hpush : (1 : Fin 2) >> (0 : Fin 2) >> zL z ts =
                  zL 0 (pushOneL (z + 1) ts) :=
                pushOneL_sound (by omega : z + 1 ≤ 3) ts
              have ih := runBox5F_sound k .F t2 (by simp at hk; omega)
                0 (pushOneL (z + 1) ts) r (by decide)
              cases hr : runBox5F k .F t2 with
              | none =>
                rw [hr] at ih; rw [hpush] at hstep
                exact boxGoal_of_star hstep ih
              | some t2' =>
                rw [hr] at ih
                obtain ⟨t2'', rfl⟩ := runBox5_head_zero (Or.inr (Or.inr rfl)) hr
                rw [← hpush] at ih
                exact reachesStar_trans (reachesStar_trans hstep ih)
                  (ms_ret01 (zL z ts) (t2'' +> r))
    | E =>
      have hz0 : z = 0 := by simp [qToFin, cap] at hz; omega
      subst hz0
      rcases u with _ | ⟨b0, t1⟩
      · exact Or.inr ⟨sE, 0, ts, reachesStar_refl _, by decide, by decide⟩
      · rcases fin2_cases b0 with rfl | rfl
        · rcases t1 with _ | ⟨b1, t2⟩
          · exact Or.inr ⟨sD, 1, ts, ms_E0 (zL 0 ts) r, by decide, by decide⟩
          · rcases fin2_cases b1 with rfl | rfl
            · simp only [runBox5F]
              have hstep := ms_E00_enter (zL 0 ts) (t2 +> r)
              have hpush : (1 : Fin 2) >> (1 : Fin 2) >> zL 0 ts = zL 0 (.t1 :: .t1 :: ts) := rfl
              have ih := runBox5F_sound k .F t2 (by simp at hk; omega)
                0 (.t1 :: .t1 :: ts) r (by decide)
              cases hr : runBox5F k .F t2 with
              | none =>
                rw [hr] at ih; rw [hpush] at hstep
                exact boxGoal_of_star hstep ih
              | some t2' =>
                rw [hr] at ih
                rw [← hpush] at ih
                exact reachesStar_trans (reachesStar_trans hstep ih)
                  (ms_ret11 (zL 0 ts) (t2' +> r))
            · rcases t2 with _ | ⟨b2, t3⟩
              · exact Or.inr ⟨sB, 2, ts, ms_E01 (zL 0 ts) r, by decide, by decide⟩
              · rcases fin2_cases b2 with rfl | rfl
                · rcases t3 with _ | ⟨b3, t4⟩
                  · exact Or.inr ⟨sC, 3, ts, ms_E010 (zL 0 ts) r, by decide, fun _ => by decide⟩
                  · rcases fin2_cases b3 with rfl | rfl
                    · simp only [runBox5F]
                      have hstep := ms_E0100_enter (zL 0 ts) (t4 +> r)
                      have hpush :
                          (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> zL 0 ts =
                          zL 0 (.t1 :: .t1 :: .t10 :: ts) := rfl
                      have ih := runBox5F_sound k .A t4 (by simp at hk; omega)
                        0 (.t1 :: .t1 :: .t10 :: ts) r (by decide)
                      cases hr : runBox5F k .A t4 with
                      | none =>
                        rw [hr] at ih; rw [hpush] at hstep
                        exact boxGoal_of_star hstep ih
                      | some t4' =>
                        rw [hr] at ih
                        obtain ⟨t4'', rfl⟩ := runBox5_head_zero (Or.inl rfl) hr
                        rw [← hpush] at ih
                        exact reachesStar_trans (reachesStar_trans hstep ih)
                          (ms_ret0111 (zL 0 ts) (t4'' +> r))
                    · simp only [runBox5F]
                      have hstep := ms_E0101_enter (zL 0 ts) (t4 +> r)
                      have hpush1 :
                          (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> zL 0 ts =
                          zL 0 (.t1000 :: ts) := rfl
                      have ih1 := runBox5F_sound k .E t4 (by simp at hk; omega)
                        0 (.t1000 :: ts) r (by decide)
                      cases hr1 : runBox5F k .E t4 with
                      | none =>
                        rw [hr1] at ih1; rw [hpush1] at hstep
                        exact boxGoal_of_star hstep ih1
                      | some t4' =>
                        dsimp only
                        rw [hr1] at ih1
                        have hlen1 := runBox5F_len k .E t4 t4' hr1
                        obtain ⟨t4'', rfl⟩ := runBox5_head_zero (Or.inr (Or.inl rfl)) hr1
                        rw [← hpush1] at ih1
                        have hmid := reachesStar_trans (reachesStar_trans hstep ih1)
                          (ms_mid0001 (zL 0 ts) (t4'' +> r))
                        have hpush2 :
                            (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> zL 0 ts =
                            zL 0 (.t10 :: .t10 :: ts) := rfl
                        have ih2 := runBox5F_sound k .E (0 :: t4'')
                          (by rw [hlen1]; simp at hk; omega)
                          0 (.t10 :: .t10 :: ts) r (by decide)
                        cases hr2 : runBox5F k .E (0 :: t4'') with
                        | none =>
                          rw [hr2] at ih2; rw [hpush2] at hmid
                          exact boxGoal_of_star hmid ih2
                        | some t4''' =>
                          rw [hr2] at ih2
                          obtain ⟨t4'''', rfl⟩ := runBox5_head_zero (Or.inr (Or.inl rfl)) hr2
                          rw [← hpush2] at ih2
                          exact reachesStar_trans (reachesStar_trans hmid ih2)
                            (ms_ret0101 (zL 0 ts) (t4'''' +> r))
                · simp only [runBox5F]
                  have hstep := ms_E011_enter (zL 0 ts) (t3 +> r)
                  have hpush1 : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> zL 0 ts =
                      zL 0 (.t100 :: ts) := rfl
                  have ih1 := runBox5F_sound k .F t3 (by simp at hk; omega)
                    0 (.t100 :: ts) r (by decide)
                  cases hr1 : runBox5F k .F t3 with
                  | none =>
                    rw [hr1] at ih1; rw [hpush1] at hstep
                    exact boxGoal_of_star hstep ih1
                  | some t3' =>
                    dsimp only
                    rw [hr1] at ih1
                    have hlen1 := runBox5F_len k .F t3 t3' hr1
                    obtain ⟨t3'', rfl⟩ := runBox5_head_zero (Or.inr (Or.inr rfl)) hr1
                    rw [← hpush1] at ih1
                    have hmid := reachesStar_trans (reachesStar_trans hstep ih1)
                      (ms_mid001 (zL 0 ts) (t3'' +> r))
                    have hpush2 : (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> zL 0 ts =
                        zL 0 (.t10 :: .t1 :: ts) := rfl
                    have ih2 := runBox5F_sound k .E (0 :: t3'')
                      (by rw [hlen1]; simp at hk; omega)
                      0 (.t10 :: .t1 :: ts) r (by decide)
                    cases hr2 : runBox5F k .E (0 :: t3'') with
                    | none =>
                      rw [hr2] at ih2; rw [hpush2] at hmid
                      exact boxGoal_of_star hmid ih2
                    | some t3''' =>
                      rw [hr2] at ih2
                      obtain ⟨t3'''', rfl⟩ := runBox5_head_zero (Or.inr (Or.inl rfl)) hr2
                      rw [← hpush2] at ih2
                      exact reachesStar_trans (reachesStar_trans hmid ih2)
                        (ms_ret101 (zL 0 ts) (t3'''' +> r))
        · exact Or.inl ⟨((1 : Fin 2) >> (t1 +> r)) <{{sE}} (zL 0 ts),
            reachesStar_refl _, ms_E1_halt (zL 0 ts) (t1 +> r)⟩

private theorem runBox5_sound (q : Q5) (u : List (Fin 2)) (z : ℕ) (ts : List LTok) (r : zB)
    (hz : z ≤ cap (qToFin q)) :
    match runBox5 q u with
    | none => BoxGoal r ((u +> r) <{{qToFin q}} (zL z ts))
    | some u' => ((u +> r) <{{qToFin q}} (zL z ts)) [target_tm]⊢*
        ((u' +> r) {{sA}}> (zL z ts)) :=
  runBox5F_sound u.length q u le_rfl z ts r hz

-- ============================================================================
-- 4. Pure Iteration Termination: `iterBox5 q (2 ^ (u.length + 1)) u = none`
-- ============================================================================

/-- Iterates `runBox5 q` `k` times (`none` on first halt or right-exit). -/
def iterBox5 (q : Q5) : ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, u => some u
  | k + 1, u => (runBox5 q u).bind (iterBox5 q k)

private theorem iterBox5_add (q : Q5) (a b : ℕ) (u : List (Fin 2)) :
    iterBox5 q (a + b) u = (iterBox5 q a u).bind (iterBox5 q b) := by
  induction a generalizing u with
  | zero => simp [iterBox5]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [iterBox5]
    cases runBox5 q u with
    | none => rfl
    | some u' => exact ih u'

private theorem iterBox5_none_mono {q : Q5} {a b : ℕ} {u : List (Fin 2)}
    (hab : a ≤ b) (h : iterBox5 q a u = none) : iterBox5 q b u = none := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [iterBox5_add, h]; rfl

private theorem iterBox5_len {q : Q5} {k : ℕ} {u u' : List (Fin 2)}
    (h : iterBox5 q k u = some u') : u'.length = u.length := by
  induction k generalizing u with
  | zero => simp [iterBox5] at h; subst h; rfl
  | succ k ih =>
    simp only [iterBox5] at h
    cases hr : runBox5 q u with
    | none => simp [hr] at h
    | some u1 =>
      rw [hr] at h
      exact (ih h).trans (runBox5_len hr)

private theorem iterBox5_head_zero_E {k : ℕ} (hk : 1 ≤ k) {u u' : List (Fin 2)}
    (h : iterBox5 .E k u = some u') : ∃ t', u' = 0 :: t' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, iterBox5_add] at h
  cases hm : iterBox5 .E m u with
  | none => simp [hm] at h
  | some v =>
    rw [hm] at h
    simp only [Option.bind_some, iterBox5] at h
    cases hr : runBox5 .E v with
    | none => simp [hr] at h
    | some v' =>
      rw [hr] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      exact runBox5_head_zero (Or.inr (Or.inl rfl)) hr

private theorem iterBox5_A_zero (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .A k (0 :: t) = (iterBox5 .B k t).map (0 :: ·) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [iterBox5, runBox5_A_0]
    cases runBox5 .B t with
    | none => rfl
    | some t' => exact ih t'

private theorem iterBox5_F_zero (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .F k (0 :: t) = (iterBox5 .A k t).map (0 :: ·) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [iterBox5, runBox5_F_0]
    cases runBox5 .A t with
    | none => rfl
    | some t' => exact ih t'

private theorem iterBox5_B_01 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .B k (0 :: 1 :: t) = (iterBox5 .E k t).map (fun t' => 0 :: 1 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [iterBox5, runBox5_B_01]
    cases runBox5 .E t with
    | none => rfl
    | some t' => exact ih t'

private theorem iterBox5_B_00 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .B (2 * k) (0 :: 0 :: t) =
      (iterBox5 .A k t).map (fun t' => 0 :: 0 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, iterBox5_add]
    have h2 : iterBox5 .B 2 (0 :: 0 :: t) =
        (runBox5 .A t).map (fun t' => 0 :: 0 :: t') := by
      simp only [iterBox5, runBox5_B_00, Option.bind_some, runBox5_B_1, runBox5_F_0]
      cases runBox5 .A t <;> rfl
    rw [h2]
    cases hr : runBox5 .A t with
    | none => simp [iterBox5, hr]
    | some t' =>
      simpa [iterBox5, hr] using ih t'

private theorem iterBox5_D_11 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .D (2 * k) (1 :: 1 :: t) =
      (iterBox5 .F k t).map (fun t' => 1 :: 1 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, iterBox5_add]
    have h2 : iterBox5 .D 2 (1 :: 1 :: t) =
        (runBox5 .F t).map (fun t' => 1 :: 1 :: t') := by
      simp only [iterBox5, runBox5_D_11]
      cases runBox5 .F t with
      | none => rfl
      | some t' => simp [runBox5_D_0]
    rw [h2]
    cases hr : runBox5 .F t with
    | none => simp [iterBox5, hr]
    | some t' =>
      simpa [iterBox5, hr] using ih t'

private theorem iterBox5_D_100 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .D (2 * k) (1 :: 0 :: 0 :: t) =
      (iterBox5 .A k t).map (fun t' => 1 :: 0 :: 0 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, iterBox5_add]
    have h2 : iterBox5 .D 2 (1 :: 0 :: 0 :: t) =
        (runBox5 .A t).map (fun t' => 1 :: 0 :: 0 :: t') := by
      simp only [iterBox5, runBox5_D_100]
      cases runBox5 .A t with
      | none => rfl
      | some t' => simp [runBox5_D_0]
    rw [h2]
    cases hr : runBox5 .A t with
    | none => simp [iterBox5, hr]
    | some t' =>
      simpa [iterBox5, hr] using ih t'

private theorem iterBox5_D_101 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .D (2 * k) (1 :: 0 :: 1 :: t) =
      (iterBox5 .E (2 * k) t).map (fun t' => 1 :: 0 :: 1 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, iterBox5_add, iterBox5_add]
    have h2 : iterBox5 .D 2 (1 :: 0 :: 1 :: t) =
        (iterBox5 .E 2 t).map (fun t' => 1 :: 0 :: 1 :: t') := by
      simp only [iterBox5, runBox5_D_101]
      cases h1 : runBox5 .E t with
      | none => rfl
      | some t1 =>
        simp only [Option.bind_some]
        cases h2 : runBox5 .E t1 with
        | none => rfl
        | some t2 => simp [runBox5_D_0]
    rw [h2]
    cases iterBox5 .E 2 t with
    | none => rfl
    | some t2 => exact ih t2

private theorem iterBox5_E_00 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .E k (0 :: 0 :: t) = (iterBox5 .F k t).map (fun t' => 0 :: 0 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [iterBox5, runBox5_E_00]
    cases runBox5 .F t with
    | none => rfl
    | some t' => exact ih t'

private theorem iterBox5_E_0100 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .E k (0 :: 1 :: 0 :: 0 :: t) =
      (iterBox5 .A k t).map (fun t' => 0 :: 1 :: 0 :: 0 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [iterBox5, runBox5_E_0100]
    cases runBox5 .A t with
    | none => rfl
    | some t' => exact ih t'

private theorem iterBox5_E_0101 (k : ℕ) (t : List (Fin 2)) :
    iterBox5 .E k (0 :: 1 :: 0 :: 1 :: t) =
      (iterBox5 .E (2 * k) t).map (fun t' => 0 :: 1 :: 0 :: 1 :: t') := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have h1 : runBox5 .E (0 :: 1 :: 0 :: 1 :: t) =
        (iterBox5 .E 2 t).map (fun t' => 0 :: 1 :: 0 :: 1 :: t') := by
      simp only [runBox5_E_0101, iterBox5]
      cases runBox5 .E t with
      | none => rfl
      | some t1 =>
        simp only [Option.bind_some]
        cases runBox5 .E t1 <;> rfl
    change (runBox5 .E (0 :: 1 :: 0 :: 1 :: t)).bind (iterBox5 .E k) =
      (iterBox5 .E (2 * (k + 1)) t).map (fun t' => 0 :: 1 :: 0 :: 1 :: t')
    rw [h1, show 2 * (k + 1) = 2 + 2 * k by omega, iterBox5_add]
    cases iterBox5 .E 2 t with
    | none => rfl
    | some t2 => exact ih t2

private theorem iterBox5_one_nil (q : Q5) : iterBox5 q 1 [] = none := by
  simp [iterBox5, runBox5_nil]

/-- Every finite box `u` of length `≤ n` exits right or halts within `2 ^ (n + 1)` iterations
    of `runBox5 q`. -/
private theorem iterBox5_terminates : ∀ (n : ℕ) (q : Q5) (u : List (Fin 2)),
    u.length ≤ n → iterBox5 q (2 ^ (n + 1)) u = none
  | n, q, u, hn => by
    have hpow : ∀ m, 1 ≤ 2 ^ m := fun m => Nat.one_le_pow m 2 (by decide)
    cases q with
    | A =>
      rcases u with _ | ⟨b, t⟩
      · exact iterBox5_none_mono (hpow (n + 1)) (iterBox5_one_nil .A)
      · have htn : t.length ≤ n - 1 := by simp at hn; omega
        have hn1 : n ≥ 1 := by simp at hn; omega
        have ih := iterBox5_terminates (n - 1) .B t htn
        have hle : 1 + 2 ^ ((n - 1) + 1) ≤ 2 ^ (n + 1) := by
          rw [show (n - 1) + 1 = n by omega, pow_succ]
          have := hpow n; omega
        rcases fin2_cases b with rfl | rfl
        · exact iterBox5_none_mono (by omega : 2 ^ ((n - 1) + 1) ≤ 2 ^ (n + 1))
            (by rw [iterBox5_A_zero, ih]; rfl)
        · apply iterBox5_none_mono hle
          rw [iterBox5_add]
          simp [iterBox5, runBox5_A_1, iterBox5_A_zero, ih]
    | F =>
      rcases u with _ | ⟨b, t⟩
      · exact iterBox5_none_mono (hpow (n + 1)) (iterBox5_one_nil .F)
      · have htn : t.length ≤ n - 1 := by simp at hn; omega
        have hn1 : n ≥ 1 := by simp at hn; omega
        have hle : 1 + 2 ^ ((n - 1) + 1) ≤ 2 ^ (n + 1) := by
          rw [show (n - 1) + 1 = n by omega, pow_succ]
          have := hpow n; omega
        rcases fin2_cases b with rfl | rfl
        · have ih := iterBox5_terminates (n - 1) .A t htn
          exact iterBox5_none_mono (by omega : 2 ^ ((n - 1) + 1) ≤ 2 ^ (n + 1))
            (by rw [iterBox5_F_zero, ih]; rfl)
        · apply iterBox5_none_mono hle
          rw [iterBox5_add]
          simp only [iterBox5, runBox5_F_1]
          cases hr : runBox5 .D t with
          | none => rfl
          | some t' =>
            have hlt' : t'.length ≤ n - 1 := by rw [runBox5_len hr]; exact htn
            have ih := iterBox5_terminates (n - 1) .A t' hlt'
            change iterBox5 .F (2 ^ ((n - 1) + 1)) (0 :: t') = none
            rw [iterBox5_F_zero, ih]; rfl
    | B =>
      rcases u with _ | ⟨b0, _ | ⟨b1, t⟩⟩
      · exact iterBox5_none_mono (hpow (n + 1)) (iterBox5_one_nil .B)
      · rcases fin2_cases b0 with rfl | rfl
        · exact iterBox5_none_mono (hpow (n + 1)) (by rfl)
        · exact iterBox5_none_mono (hpow (n + 1)) (by rfl)
      · have htn : t.length ≤ n - 2 := by simp at hn; omega
        have hn2 : n ≥ 2 := by simp at hn; omega
        have hle1 : 2 ^ ((n - 2) + 1) ≤ 2 ^ (n + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hle2 : 1 + 2 * 2 ^ ((n - 2) + 1) ≤ 2 ^ (n + 1) := by
          have h1 : 2 ^ (n + 1) = 4 * 2 ^ ((n - 2) + 1) := by
            rw [show n + 1 = ((n - 2) + 1) + 2 by omega, pow_add]; ring
          have := hpow ((n - 2) + 1); omega
        rcases fin2_cases b0 with rfl | rfl <;> rcases fin2_cases b1 with rfl | rfl
        · have ih := iterBox5_terminates (n - 2) .A t htn
          exact iterBox5_none_mono (by omega : 2 * 2 ^ ((n - 2) + 1) ≤ 2 ^ (n + 1))
            (by rw [iterBox5_B_00, ih]; rfl)
        · have ih := iterBox5_terminates (n - 2) .E t htn
          exact iterBox5_none_mono hle1 (by rw [iterBox5_B_01, ih]; rfl)
        · apply iterBox5_none_mono hle2
          rw [iterBox5_add]
          simp only [iterBox5, runBox5_B_1, runBox5_F_0]
          cases hr : runBox5 .A t with
          | none => rfl
          | some t' =>
            have hlt' : t'.length ≤ n - 2 := by rw [runBox5_len hr]; exact htn
            have ih := iterBox5_terminates (n - 2) .A t' hlt'
            change iterBox5 .B (2 * 2 ^ ((n - 2) + 1)) (0 :: 0 :: t') = none
            rw [iterBox5_B_00, ih]; rfl
        · apply iterBox5_none_mono hle2
          rw [iterBox5_add]
          simp only [iterBox5, runBox5_B_1, runBox5_F_1]
          cases hr : runBox5 .D t with
          | none => rfl
          | some t' =>
            have hlt' : t'.length ≤ n - 2 := by rw [runBox5_len hr]; exact htn
            have ih := iterBox5_terminates (n - 2) .A t' hlt'
            change iterBox5 .B (2 * 2 ^ ((n - 2) + 1)) (0 :: 0 :: t') = none
            rw [iterBox5_B_00, ih]; rfl
    | D =>
      have handleD1 : ∀ (r : List (Fin 2)), r.length ≤ n - 1 → n ≥ 1 →
          iterBox5 .D (2 ^ (n + 1) - 1) (1 :: r) = none := by
        intro r hrn hn1
        have h1le : 1 ≤ 2 ^ (n + 1) - 1 := by
          have : 2 ≤ 2 ^ (n + 1) := by
            rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
            have := hpow (n - 1); omega
          omega
        rcases r with _ | ⟨b1, t2⟩
        · exact iterBox5_none_mono h1le (by rfl : iterBox5 .D 1 [1] = none)
        · rcases fin2_cases b1 with rfl | rfl
          · rcases t2 with _ | ⟨b2, t3⟩
            · exact iterBox5_none_mono h1le (by rfl : iterBox5 .D 1 [1, 0] = none)
            · have hn3 : n ≥ 3 := by simp at hrn; omega
              have ht3n : t3.length ≤ n - 3 := by simp at hrn; omega
              have hle : 2 * 2 ^ ((n - 3) + 1) ≤ 2 ^ (n + 1) - 1 := by
                have h1 : 2 ^ (n + 1) = 8 * 2 ^ ((n - 3) + 1) := by
                  rw [show n + 1 = ((n - 3) + 1) + 3 by omega, pow_add]; ring
                have := hpow ((n - 3) + 1); omega
              rcases fin2_cases b2 with rfl | rfl
              · have ih := iterBox5_terminates (n - 3) .A t3 ht3n
                exact iterBox5_none_mono hle (by rw [iterBox5_D_100, ih]; rfl)
              · have ih := iterBox5_terminates (n - 3) .E t3 ht3n
                have ih2 : iterBox5 .E (2 * 2 ^ ((n - 3) + 1)) t3 = none :=
                  iterBox5_none_mono (by omega) ih
                exact iterBox5_none_mono hle (by rw [iterBox5_D_101, ih2]; rfl)
          · have hn2 : n ≥ 2 := by simp at hrn; omega
            have ht2n : t2.length ≤ n - 2 := by simp at hrn; omega
            have ih := iterBox5_terminates (n - 2) .F t2 ht2n
            have hle : 2 * 2 ^ ((n - 2) + 1) ≤ 2 ^ (n + 1) - 1 := by
              have h1 : 2 ^ (n + 1) = 4 * 2 ^ ((n - 2) + 1) := by
                rw [show n + 1 = ((n - 2) + 1) + 2 by omega, pow_add]; ring
              have := hpow ((n - 2) + 1); omega
            exact iterBox5_none_mono hle (by rw [iterBox5_D_11, ih]; rfl)
      rcases u with _ | ⟨b0, r⟩
      · exact iterBox5_none_mono (hpow (n + 1)) (iterBox5_one_nil .D)
      · have hrn : r.length ≤ n - 1 := by simp at hn; omega
        have hn1 : n ≥ 1 := by simp at hn; omega
        rcases fin2_cases b0 with rfl | rfl
        · rw [show 2 ^ (n + 1) = 1 + (2 ^ (n + 1) - 1) by have := hpow (n + 1); omega,
            iterBox5_add]
          change (runBox5 .D (0 :: r)).bind (fun x => (iterBox5 .D (2 ^ (n + 1) - 1) x)) = none
          rw [runBox5_D_0]
          exact handleD1 r hrn hn1
        · exact iterBox5_none_mono (Nat.sub_le _ 1) (handleD1 r hrn hn1)
    | E =>
      rcases u with _ | ⟨b0, _ | ⟨b1, t2⟩⟩
      · exact iterBox5_none_mono (hpow (n + 1)) (iterBox5_one_nil .E)
      · rcases fin2_cases b0 with rfl | rfl
        · exact iterBox5_none_mono (hpow (n + 1)) (by rfl)
        · exact iterBox5_none_mono (hpow (n + 1)) (by rfl)
      · rcases fin2_cases b0 with rfl | rfl
        · rcases fin2_cases b1 with rfl | rfl
          · have htn : t2.length ≤ n - 2 := by simp at hn; omega
            have hn2 : n ≥ 2 := by simp at hn; omega
            have ih := iterBox5_terminates (n - 2) .F t2 htn
            exact iterBox5_none_mono
              (a := 2 ^ ((n - 2) + 1))
              (Nat.pow_le_pow_right (by decide) (by omega))
              (by rw [iterBox5_E_00, ih]; rfl)
          · rcases t2 with _ | ⟨b2, t3⟩
            · exact iterBox5_none_mono (hpow (n + 1)) (by rfl)
            · rcases fin2_cases b2 with rfl | rfl
              · rcases t3 with _ | ⟨b3, t4⟩
                · exact iterBox5_none_mono (hpow (n + 1)) (by rfl)
                · have htn : t4.length ≤ n - 4 := by simp at hn; omega
                  have hn4 : n ≥ 4 := by simp at hn; omega
                  have hle : 2 ^ ((n - 4) + 1) ≤ 2 ^ (n + 1) :=
                    Nat.pow_le_pow_right (by decide) (by omega)
                  rcases fin2_cases b3 with rfl | rfl
                  · have ih := iterBox5_terminates (n - 4) .A t4 htn
                    exact iterBox5_none_mono hle (by rw [iterBox5_E_0100, ih]; rfl)
                  · have ih := iterBox5_terminates (n - 4) .E t4 htn
                    have ih2 : iterBox5 .E (2 * 2 ^ ((n - 4) + 1)) t4 = none :=
                      iterBox5_none_mono (by omega) ih
                    exact iterBox5_none_mono hle (by rw [iterBox5_E_0101, ih2]; rfl)
              · have hn3 : n ≥ 3 := by simp at hn; omega
                have ht3n : t3.length ≤ n - 3 := by simp at hn; omega
                have hle : 1 + 2 ^ ((n - 2) + 1) ≤ 2 ^ (n + 1) := by
                  have h1 : 2 ^ (n + 1) = 4 * 2 ^ ((n - 2) + 1) := by
                    rw [show n + 1 = ((n - 2) + 1) + 2 by omega, pow_add]; ring
                  have := hpow ((n - 2) + 1); omega
                apply iterBox5_none_mono hle
                rw [iterBox5_add]
                simp only [iterBox5, runBox5_E_011]
                cases hr1 : runBox5 .F t3 with
                | none => rfl
                | some t3' =>
                  dsimp only
                  cases hr2 : runBox5 .E t3' with
                  | none => rfl
                  | some t3'' =>
                    have hlen1 := runBox5_len hr1
                    have hlen2 := runBox5_len hr2
                    have hlt : (1 :: t3'').length ≤ n - 2 := by simp; omega
                    have ih := iterBox5_terminates (n - 2) .F (1 :: t3'') hlt
                    simp only [Option.map_some, Option.bind_some]
                    rw [iterBox5_E_00, ih]; rfl
        · exact iterBox5_none_mono (hpow (n + 1)) (by simp [iterBox5, runBox5, runBox5F])

-- ============================================================================
-- 5. `(0, 1)^(2*q)` Exponential `E`-Amplifier & Blank-Left Exit Theorem
-- ============================================================================

/-- Repeats the 2-bit word `[0, 1]` `m` times. -/
def pair01 : ℕ → List (Fin 2)
  | 0 => []
  | m + 1 => 0 :: 1 :: pair01 m

private theorem pair01_succ_right (k : ℕ) : pair01 (k + 1) = pair01 k ++ [0, 1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 0 :: 1 :: pair01 (k + 1) = 0 :: 1 :: (pair01 k ++ [0, 1])
    rw [ih]

private theorem runBox5_pairsE (q : ℕ) (u : List (Fin 2)) :
    runBox5 .E (pair01 (2 * q) ++ u) =
      (iterBox5 .E (2 ^ q) u).map (fun u' => pair01 (2 * q) ++ u') := by
  induction q generalizing u with
  | zero =>
    simp only [pair01, List.nil_append, pow_zero, iterBox5]
    cases runBox5 .E u <;> rfl
  | succ q ih =>
    have hp : pair01 (2 * (q + 1)) = 0 :: 1 :: 0 :: 1 :: pair01 (2 * q) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]; rfl
    rw [hp]
    change runBox5 .E (0 :: 1 :: 0 :: 1 :: (pair01 (2 * q) ++ u)) = _
    rw [runBox5_E_0101, ih u]
    rw [show 2 ^ (q + 1) = 2 ^ q + 2 ^ q by ring, iterBox5_add]
    cases h1 : iterBox5 .E (2 ^ q) u with
    | none => rfl
    | some u1 =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih u1]
      cases iterBox5 .E (2 ^ q) u1 <;> rfl

private theorem iterBox5_E_pair01_zero (k : ℕ) (t : List (Fin 2)) :
    ∀ u', iterBox5 .E k (0 :: 1 :: 0 :: t) = some u' →
      ∃ t', u' = 0 :: 1 :: 0 :: t' ∧ t'.length = t.length := by
  rcases t with _ | ⟨b, w⟩
  · rcases k with _ | k'
    · intro u' h; simp [iterBox5] at h; exact ⟨[], h.symm, rfl⟩
    · intro u' h; simp [iterBox5, runBox5, runBox5F] at h
  · rcases fin2_cases b with rfl | rfl
    · intro u' h
      rw [iterBox5_E_0100, Option.map_eq_some_iff] at h
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨0 :: w', rfl, by simp [iterBox5_len hw']⟩
    · intro u' h
      rw [iterBox5_E_0101, Option.map_eq_some_iff] at h
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨1 :: w', rfl, by simp [iterBox5_len hw']⟩

private theorem ms_default_shift_00 (t : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> t) {{sA}}> default) [target_tm]⊢*
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) {{sA}}> default) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_default_A0 (t : zB) :
    (t {{sA}}> default) [target_tm]⊢* (t <{{sB}} (zL 0 [.t1])) :=
  reachesPlus_to_star (by bb_steps)

private theorem ms_default_retA1 (t : zB) :
    (t {{sA}}> (zL 0 [.t1])) [target_tm]⊢* (((0 : Fin 2) >> t) {{sA}}> default) :=
  reachesPlus_to_star (by bb_steps)

private theorem step_default_pair_odd (q : ℕ) (u : List (Fin 2)) (r : zB) :
    match iterBox5 .E (2 ^ q) u with
    | none => BoxGoal r (((pair01 (2 * q + 1) ++ u) +> r) {{sA}}> default)
    | some u' =>
      (((pair01 (2 * q + 1) ++ u) +> r) {{sA}}> default) [target_tm]⊢*
        (((pair01 (2 * q + 2) ++ u') +> r) {{sA}}> default) := by
  have hp1 : pair01 (2 * q + 1) ++ u = 0 :: 1 :: (pair01 (2 * q) ++ u) := rfl
  rw [hp1]
  have hgo := ms_default_A0 ((0 :: 1 :: (pair01 (2 * q) ++ u)) +> r)
  have hrb := runBox5_sound .B (0 :: 1 :: (pair01 (2 * q) ++ u)) 0 [.t1] r (by decide)
  have hreq : runBox5 .B (0 :: 1 :: (pair01 (2 * q) ++ u)) =
      (iterBox5 .E (2 ^ q) u).map (fun u' => 0 :: 1 :: (pair01 (2 * q) ++ u')) := by
    rw [runBox5_B_01, runBox5_pairsE]
    cases iterBox5 .E (2 ^ q) u <;> rfl
  rw [hreq] at hrb
  cases hi : iterBox5 .E (2 ^ q) u with
  | none =>
    rw [hi] at hrb
    exact boxGoal_of_star hgo hrb
  | some u' =>
    rw [hi] at hrb
    have h1 := reachesStar_trans (reachesStar_trans hgo hrb)
      (ms_default_retA1 ((0 :: 1 :: (pair01 (2 * q) ++ u')) +> r))
    have h2 := ms_default_shift_00 ((1 :: (pair01 (2 * q) ++ u')) +> r)
    exact reachesStar_trans h1 h2

private theorem step_default_pair_even (q : ℕ) (t : List (Fin 2)) (r : zB) :
    BoxGoal r (((pair01 (2 * q + 2) ++ (0 :: t)) +> r) {{sA}}> default) ∨
    (∃ t', t'.length = t.length ∧
      (((pair01 (2 * q + 2) ++ (0 :: t)) +> r) {{sA}}> default) [target_tm]⊢*
        (((pair01 (2 * (q + 1) + 1) ++ (0 :: t')) +> r) {{sA}}> default)) := by
  have heq_split : pair01 (2 * q + 2) ++ (0 :: t) =
      0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t)) := by
    change 0 :: 1 :: (pair01 (2 * q + 1) ++ (0 :: t)) = _
    rw [pair01_succ_right (2 * q), List.append_assoc]
    rfl
  rw [heq_split]
  have hgo := ms_default_A0 ((0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t))) +> r)
  have hrb := runBox5_sound .B (0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t)))
    0 [.t1] r (by decide)
  have hreq : runBox5 .B (0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t))) =
      (iterBox5 .E (2 ^ q) (0 :: 1 :: 0 :: t)).map
        (fun w' => 0 :: 1 :: (pair01 (2 * q) ++ w')) := by
    rw [runBox5_B_01, runBox5_pairsE]
    cases iterBox5 .E (2 ^ q) (0 :: 1 :: 0 :: t) <;> rfl
  rw [hreq] at hrb
  cases hi : iterBox5 .E (2 ^ q) (0 :: 1 :: 0 :: t) with
  | none =>
    rw [hi] at hrb
    exact Or.inl (boxGoal_of_star hgo hrb)
  | some w' =>
    rw [hi] at hrb
    obtain ⟨t', rfl, hlen⟩ := iterBox5_E_pair01_zero (2 ^ q) t w' hi
    have h1 := reachesStar_trans (reachesStar_trans hgo hrb)
      (ms_default_retA1 ((0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t'))) +> r))
    have h2 := ms_default_shift_00 ((1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t'))) +> r)
    refine Or.inr ⟨t', hlen, ?_⟩
    have hp_back :
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          ((1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t'))) +> r)) =
        ((pair01 (2 * (q + 1) + 1) ++ (0 :: t')) +> r) := by
      have hlist : 0 :: 1 :: 0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t')) =
          pair01 (2 * (q + 1) + 1) ++ (0 :: t') := by
        rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega]
        change 0 :: 1 :: 0 :: 1 :: (pair01 (2 * q) ++ ([0, 1] ++ (0 :: t'))) =
          0 :: 1 :: 0 :: 1 :: (pair01 (2 * q + 1) ++ (0 :: t'))
        rw [pair01_succ_right (2 * q), List.append_assoc]
      change (0 :: 1 :: 0 :: 1 :: (pair01 (2 * q) ++ (0 :: 1 :: 0 :: t'))) +> r = _
      rw [hlist]
    rw [hp_back] at h2
    exact reachesStar_trans h1 h2

private theorem left_pairs_exit : ∀ (rem q : ℕ) (u : List (Fin 2)) (r : zB),
    u.length + 1 ≤ q + rem →
    BoxGoal r (((pair01 (2 * q + 1) ++ u) +> r) {{sA}}> default)
  | 0, q, u, r, hbd => by
    have hstep := step_default_pair_odd q u r
    have hpow : 2 ^ (u.length + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    have hnone : iterBox5 .E (2 ^ q) u = none :=
      iterBox5_none_mono hpow (iterBox5_terminates u.length .E u le_rfl)
    rw [hnone] at hstep
    exact hstep
  | rem + 1, q, u, r, hbd => by
    have hstep := step_default_pair_odd q u r
    cases hi : iterBox5 .E (2 ^ q) u with
    | none => rw [hi] at hstep; exact hstep
    | some u' =>
      rw [hi] at hstep
      have hlu' : u'.length = u.length := iterBox5_len hi
      have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
      obtain ⟨t, rfl⟩ := iterBox5_head_zero_E hpos hi
      rcases step_default_pair_even q t r with hdone | ⟨t', hlt', hreach⟩
      · exact boxGoal_of_star hstep hdone
      · have ih := left_pairs_exit rem (q + 1) (0 :: t') r (by simp at hlu' ⊢; omega)
        exact boxGoal_of_star (reachesStar_trans hstep hreach) ih

/-- From blank right-side mirror tape `(u +> r) {{sA}}> default`, `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` always halts or exits
    left past `u` with a valid right tape (`z ≤ cap q'`, `q' = sC → 1 ≤ z'`). -/
private theorem left_box_exits (u : List (Fin 2)) (r : zB) :
    BoxGoal r ((u +> r) {{sA}}> default) := by
  have h1 := ms_default_A0 (u +> r)
  have hrb := runBox5_sound .B u 0 [.t1] r (by decide)
  cases hr : runBox5 .B u with
  | none => rw [hr] at hrb; exact boxGoal_of_star h1 hrb
  | some u1 =>
    rw [hr] at hrb
    have h2 := reachesStar_trans (reachesStar_trans h1 hrb) (ms_default_retA1 (u1 +> r))
    rcases u1 with _ | ⟨b, t⟩
    · have h3 := reachesStar_trans h2 (ms_default_A0 ((0 : Fin 2) >> r))
      have h4 := ms_B0 (zL 0 [.t1]) r
      exact Or.inr ⟨sC, 1, [.t1], reachesStar_trans h3 h4, by decide, fun _ => by decide⟩
    · rcases fin2_cases b with rfl | rfl
      · have h3 := reachesStar_trans h2 (ms_default_shift_00 (t +> r))
        have hg := left_pairs_exit (t.length + 2) 0 (0 :: t) r (by simp)
        exact boxGoal_of_star h3 hg
      · exact boxGoal_of_star h2 (left_pairs_exit (t.length + 1) 0 t r (by simp))

-- ============================================================================
-- 6. Left-Stack Sweep Theorem (Inductive on `List LTok`!)
-- ============================================================================

private theorem exit_A_zero_step (z : ℕ) (ts : List LTok) (u : List (Fin 2)) (r : zB)
    (hz : z ≤ 2)
    (hbase : ∀ u', BoxGoal r ((u' +> r) {{sA}}> (zL 0 ts))) :
    BoxGoal r ((u +> r) {{sA}}> (zL z ts)) := by
  induction z generalizing u with
  | zero => exact hbase u
  | succ z' ih =>
    have hstep : ((u +> r) {{sA}}> (zL (z' + 1) ts)) [target_tm]⊢*
        ((u +> r) <{{sB}} (zL 0 (pushOneL z' ts))) := by
      have h0 : ((u +> r) {{sA}}> ((0 : Fin 2) >> zL z' ts)) [target_tm]⊢*
          ((u +> r) <{{sB}} ((1 : Fin 2) >> zL z' ts)) :=
        reachesPlus_to_star (by bb_steps)
      rwa [pushOneL_sound (by omega : z' ≤ 3) ts] at h0
    have hrb := runBox5_sound .B u 0 (pushOneL z' ts) r (by decide)
    cases hr : runBox5 .B u with
    | none => rw [hr] at hrb; exact boxGoal_of_star hstep hrb
    | some u' =>
      rw [hr] at hrb
      have hback : ((u' +> r) {{sA}}> (zL 0 (pushOneL z' ts))) [target_tm]⊢*
          (((0 :: u') +> r) {{sA}}> (zL z' ts)) := by
        rw [← pushOneL_sound (by omega : z' ≤ 3) ts]
        exact ms_retA1 (zL z' ts) (u' +> r)
      exact boxGoal_of_star (reachesStar_trans (reachesStar_trans hstep hrb) hback)
        (ih (0 :: u') (by omega))

private theorem exit_A_zero_step3 (z : ℕ) (ts : List LTok) (u : List (Fin 2)) (r : zB)
    (hz : z ≤ 3)
    (hbase : ∀ u', BoxGoal r ((u' +> r) {{sA}}> (zL 0 ts))) :
    BoxGoal r ((u +> r) {{sA}}> (zL z ts)) := by
  rcases Nat.lt_or_eq_of_le hz with hlt | rfl
  · exact exit_A_zero_step z ts u r (by omega) hbase
  · have hstep : ((u +> r) {{sA}}> (zL 3 ts)) [target_tm]⊢*
        ((u +> r) <{{sB}} (zL 0 (pushOneL 2 ts))) := by
      have h0 : ((u +> r) {{sA}}> ((0 : Fin 2) >> zL 2 ts)) [target_tm]⊢*
          ((u +> r) <{{sB}} ((1 : Fin 2) >> zL 2 ts)) :=
        reachesPlus_to_star (by bb_steps)
      rwa [pushOneL_sound (by decide : 2 ≤ 3) ts] at h0
    have hrb := runBox5_sound .B u 0 (pushOneL 2 ts) r (by decide)
    cases hr : runBox5 .B u with
    | none => rw [hr] at hrb; exact boxGoal_of_star hstep hrb
    | some u' =>
      rw [hr] at hrb
      have hback : ((u' +> r) {{sA}}> (zL 0 (pushOneL 2 ts))) [target_tm]⊢*
          (((0 :: u') +> r) {{sA}}> (zL 2 ts)) := by
        rw [← pushOneL_sound (by decide : 2 ≤ 3) ts]
        exact ms_retA1 (zL 2 ts) (u' +> r)
      exact boxGoal_of_star (reachesStar_trans (reachesStar_trans hstep hrb) hback)
        (exit_A_zero_step 2 ts (0 :: u') r le_rfl hbase)

/-- Dynamic multi-step list-sweep reachability theorem inducting over the right `LTok` stack
    (mirrored E1 orientation): for ANY `ts : List LTok`, any finite buffer `u : List (Fin 2)`,
    and any left tape `r`, `(u +> r) {{sA}}> encToks ts` reaches either a halting configuration
    or a valid left-exit `r <{{q'}} zL z' ts'`. -/
theorem sweep_left_stack_exits (ts : List LTok) (u : List (Fin 2)) (r : zB) :
    (∃ cfg', (((u +> r) {{sA}}> (zL 0 ts)) [target_tm]⊢* cfg') ∧
      (step target_tm cfg').isNone) ∨
    (∃ (q' : Fin 6) (z' : ℕ) (ts' : List LTok),
      (((u +> r) {{sA}}> (zL 0 ts)) [target_tm]⊢* (r <{{q'}} (zL z' ts'))) ∧
      z' ≤ cap q' ∧ (q' = sC → 1 ≤ z')) := by
  induction ts generalizing u with
  | nil => exact left_box_exits u r
  | cons tok rest ih =>
    cases tok with
    | t1 =>
      have h1 : ((u +> r) {{sA}}> (zL 0 (.t1 :: rest))) [target_tm]⊢*
          (((0 :: u) +> r) {{sA}}> (zL 0 rest)) := ms_retA1 (zL 0 rest) (u +> r)
      exact boxGoal_of_star h1 (ih (0 :: u))
    | t10 =>
      have h1 : ((u +> r) {{sA}}> (zL 0 (.t10 :: rest))) [target_tm]⊢*
          (((0 :: u) +> r) {{sA}}> (zL 1 rest)) := ms_retA1 (zL 1 rest) (u +> r)
      exact boxGoal_of_star h1 (exit_A_zero_step3 1 rest (0 :: u) r (by decide) ih)
    | t100 =>
      have h1 : ((u +> r) {{sA}}> (zL 0 (.t100 :: rest))) [target_tm]⊢*
          (((0 :: u) +> r) {{sA}}> (zL 2 rest)) := ms_retA1 (zL 2 rest) (u +> r)
      exact boxGoal_of_star h1 (exit_A_zero_step3 2 rest (0 :: u) r (by decide) ih)
    | t1000 =>
      have h1 : ((u +> r) {{sA}}> (zL 0 (.t1000 :: rest))) [target_tm]⊢*
          (((0 :: u) +> r) {{sA}}> (zL 3 rest)) := ms_retA1 (zL 3 rest) (u +> r)
      exact boxGoal_of_star h1 (exit_A_zero_step3 3 rest (0 :: u) r (by decide) ih)

-- ============================================================================
-- 7. Finishing Entry `q' ∈ {A, B, C, D, E, F}` at Blank `default`, Init, & Closure
-- ============================================================================

private theorem mkState_of_right_exit (q : Fin 6) (z : ℕ) (ts : List LTok)
    (hz : z ≤ cap q) (hC : q = sC → 1 ≤ z) :
    ∃ s' : SegState, (default <{{q}} (zL z ts)) [target_tm]⊢* evalCfg s' := by
  rcases q with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | k
  · -- sD (0): z ∈ {0, 1}
    have hz1 : z ≤ 1 := by simpa [cap] using hz
    let p := peelOnes ts
    rcases z with _ | _ | k
    · refine ⟨(.mD0, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · refine ⟨(.mD1, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · omega
  · -- sA (1): B 0 -> 1 L C
    have hz0 : z = 0 := by simp [cap] at hz; omega
    subst hz0
    let p := peelOnes (.t1 :: ts)
    refine ⟨(.mB0, p.1, p.2), ?_⟩
    dsimp only [evalCfg]
    rw [peelOnes_sound (.t1 :: ts)]
    exact reachesPlus_to_star (by bb_steps)
  · -- sB (2): z ∈ {0, 1, 2}
    have hz2 : z ≤ 2 := by simpa [cap] using hz
    let p := peelOnes ts
    rcases z with _ | _ | _ | k
    · refine ⟨(.mB0, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · refine ⟨(.mB1, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · refine ⟨(.mB2, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · omega
  · -- sF (3): D 0 -> 1 L B -> 1 L C -> mB0
    have hz0 : z = 0 := by simp [cap] at hz; omega
    subst hz0
    let p := peelOnes (.t1 :: .t1 :: ts)
    refine ⟨(.mB0, p.1, p.2), ?_⟩
    dsimp only [evalCfg]
    rw [peelOnes_sound (.t1 :: .t1 :: ts)]
    exact reachesPlus_to_star (by bb_steps)
  · -- sC (4): z ∈ {1, 2, 3}
    have hz1 : 1 ≤ z := hC rfl
    have hz3 : z ≤ 3 := by simpa [cap] using hz
    let p := peelOnes ts
    rcases z with _ | _ | _ | _ | k
    · omega
    · refine ⟨(.mC1, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · refine ⟨(.mC2, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · refine ⟨(.mC3, p.1, p.2), ?_⟩
      dsimp only [evalCfg]; rw [peelOnes_sound ts]; exact reachesStar_refl _
    · omega
  · -- sE (5): F 0 -> 0 L A -> mD1
    have hz0 : z = 0 := by simp [cap] at hz; omega
    subst hz0
    let p := peelOnes ts
    refine ⟨(.mD1, p.1, p.2), ?_⟩
    dsimp only [evalCfg]
    rw [peelOnes_sound ts]
    exact reachesPlus_to_star (by bb_steps)
  · omega

private theorem finish_from_A1 (z : ℕ) (hz : z ≤ 2) (ts : List LTok)
    {c₀ : Cfg (Fin 2) (Fin 6)}
    (hplus : c₀ [target_tm]⊢⁺ (((1 : Fin 2) >> default) {{sA}}> (zL z ts))) :
    ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have hg := exit_A_zero_step z ts [1] default hz (fun u' => sweep_left_stack_exits ts u' default)
  rcases hg with ⟨cfg', hs, hhalt⟩ | ⟨q', z', ts', hs, hcap, hC⟩
  · exact ⟨cfg', reachesPlus_trans_star hplus hs, Or.inr hhalt⟩
  · rcases mkState_of_right_exit q' z' ts' hcap hC with ⟨s', hto⟩
    exact ⟨evalCfg s', reachesPlus_trans_star hplus (reachesStar_trans hs hto),
      Or.inl ⟨s', trivial, rfl⟩⟩

def s₀ : SegState := (.mB0, 4, [])

theorem init_reaches_segmented_system : ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  dsimp only [s₀, evalCfg, prependOnes, encToks]
  bb_steps

private theorem ms_B_to_A1 (l : zB) :
    (default <{{sB}} l) [target_tm]⊢⁺ (((1 : Fin 2) >> default) {{sA}}> l) := by
  bb_steps

private theorem ms_C_to_A1 (l : zB) :
    (default <{{sC}} ((0 : Fin 2) >> l)) [target_tm]⊢⁺
      (((1 : Fin 2) >> default) {{sA}}> l) := by
  bb_steps

private theorem ms_D_to_A1 (l : zB) :
    (default <{{sD}} l) [target_tm]⊢⁺ (((1 : Fin 2) >> default) {{sA}}> l) := by
  bb_steps

theorem segmented_step_sound (m : SegMode) (d : ℕ) (ts : List LTok) (_ : ValidSeg (m, d, ts)) :
    ∃ cfg', ((evalCfg (m, d, ts)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  let tsFull := addOnes d ts
  have hbody : prependOnes d (encToks ts) = zL 0 tsFull := prependOnes_encToks_eq d ts
  cases m with
  | mB0 =>
    refine finish_from_A1 0 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_B_to_A1 (zL 0 tsFull)
  | mB1 =>
    refine finish_from_A1 1 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_B_to_A1 (zL 1 tsFull)
  | mB2 =>
    refine finish_from_A1 2 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_B_to_A1 (zL 2 tsFull)
  | mC1 =>
    refine finish_from_A1 0 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_C_to_A1 (zL 0 tsFull)
  | mC2 =>
    refine finish_from_A1 1 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_C_to_A1 (zL 1 tsFull)
  | mC3 =>
    refine finish_from_A1 2 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_C_to_A1 (zL 2 tsFull)
  | mD0 =>
    refine finish_from_A1 0 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_D_to_A1 (zL 0 tsFull)
  | mD1 =>
    refine finish_from_A1 1 (by decide) tsFull ?_
    dsimp only [evalCfg]; rw [hbody]; exact ms_D_to_A1 (zL 1 tsFull)

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hv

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
    ⟨[.mB0, .mB1, .mB2, .mC1, .mC2, .mC3, .mD0, .mD1], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH
