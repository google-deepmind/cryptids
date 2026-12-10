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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.SolutionPart2

/-!
# Busy Beaver Machine `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm172_eq_target : tm172 = target_tm := by
  funext q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- Five canonical extremity modes (`≤ 8`):
`L_E0`, `L_E1`, `L_B1` at `l = []`; `R_B0`, `R_F0` at `r = []`. -/
inductive SegMode where
  | L_E0
  | L_E1
  | L_B1
  | R_B0
  | R_F0
  deriving DecidableEq

/-- Multi-region extremity state: leading `[0,1]`-pair run count + remaining `List Bool` tail. -/
structure SegState where
  mode : SegMode
  leadP : ℕ
  rest : List Bool

def modeOf (s : SegState) : SegMode := s.mode

def rep01 : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: true :: rep01 n

def toBits (leadP : ℕ) (rest : List Bool) : List Bool :=
  rep01 leadP ++ rest

def ofBits : List Bool → ℕ × List Bool
  | false :: true :: rest =>
    let p := ofBits rest
    (p.1 + 1, p.2)
  | bs => (0, bs)

private theorem toBits_ofBits (bs : List Bool) :
    toBits (ofBits bs).1 (ofBits bs).2 = bs := by
  match bs with
  | [] => rfl
  | [b] => cases b <;> rfl
  | false :: true :: rest =>
    simp only [ofBits, toBits, rep01, List.cons_append]
    exact congrArg (false :: true :: ·) (toBits_ofBits rest)
  | false :: false :: rest => rfl
  | true :: b :: rest => rfl

def bitsToFrames : List Bool → List (List (Fin 2) × ℕ)
  | [] => []
  | false :: rest => ([0], 1) :: bitsToFrames rest
  | true :: rest => ([1], 1) :: bitsToFrames rest

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .L_E0 | .L_E1 | .L_B1 => []
  | .R_B0 | .R_F0 => [.reg [0, 1] s.leadP, .wordRun (bitsToFrames s.rest)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .L_E0 | .L_E1 | .L_B1 => [.reg [0, 1] s.leadP, .wordRun (bitsToFrames s.rest)]
  | .R_B0 | .R_F0 => []

def toState (s : SegState) : State172 :=
  match s.mode with
  | .L_E0 => ⟨.qE, false, [], toBits s.leadP s.rest⟩
  | .L_E1 => ⟨.qE, true,  [], toBits s.leadP s.rest⟩
  | .L_B1 => ⟨.qB, true,  [], toBits s.leadP s.rest⟩
  | .R_B0 => ⟨.qB, false, toBits s.leadP s.rest, []⟩
  | .R_F0 => ⟨.qF, false, toBits s.leadP s.rest, []⟩

def ValidSeg (s : SegState) : Prop :=
  D172 (toState s) ≥ 0

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  enc172 (toState s)

private theorem pow_01_eq_map (n : ℕ) :
    ([0, 1] : List (Fin 2)) ^ n = (rep01 n).map toBit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [0, 1] ++ ([0, 1] : List (Fin 2)) ^ n = 0 :: 1 :: (rep01 n).map toBit
    rw [ih]; rfl

private theorem evalWordRun_bitsToFrames (bs : List Bool) :
    evalSegRegion (.wordRun (bitsToFrames bs)) = bs.map toBit := by
  induction bs with
  | nil => simp [bitsToFrames, evalSegRegion]
  | cons b rest ih =>
    cases b <;> (simp only [bitsToFrames, evalSegRegion, List.map_cons, toBit, ih]; rfl)

private theorem pushBits_eq_append (xs : List Bool) (t : ListBlank (Fin 2)) :
    pushBits xs t = ListBlank.append (xs.map toBit) t := by
  induction xs with
  | nil => rfl
  | cons b rest ih => simp [pushBits, ListBlank.append, ih]

private theorem lb_append_assoc (xs ys : List (Fin 2)) (t : ListBlank (Fin 2)) :
    ListBlank.append (xs ++ ys) t = ListBlank.append xs (ListBlank.append ys t) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ListBlank.append, ih]

private theorem evalSegmentedHalf_pair (leadP : ℕ) (rest : List Bool) :
    evalSegmentedHalf [.reg [0, 1] leadP, .wordRun (bitsToFrames rest)] =
      encHalf172 (toBits leadP rest) := by
  simp only [evalSegmentedHalf, evalSegRegion, evalWordRun_bitsToFrames, pow_01_eq_map,
    encHalf172, toBits, pushBits_eq_append, List.map_append, lb_append_assoc]

private theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, lp, rs⟩
  cases m <;> simp [segsL, segsR]

private theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | L_E0 =>
    refine ⟨4, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inl (by simp [evalCfg, enc172, toState, qToFin6, toBit, encHalf172, pushBits,
      applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair])
  | L_E1 =>
    refine ⟨4, .id [], .id [1], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    refine Or.inr (Or.inr ?_)
    simp [evalCfg, enc172, toState, qToFin6, toBit, encHalf172, pushBits,
      applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
  | L_B1 =>
    refine ⟨1, .id [], .id [1], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    refine Or.inr (Or.inr ?_)
    simp [evalCfg, enc172, toState, qToFin6, toBit, encHalf172, pushBits,
      applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
  | R_B0 =>
    refine ⟨1, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inl (by simp [evalCfg, enc172, toState, qToFin6, toBit, encHalf172, pushBits,
      applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair])
  | R_F0 =>
    refine ⟨5, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inl (by simp [evalCfg, enc172, toState, qToFin6, toBit, encHalf172, pushBits,
      applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair])

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply isNowhereDense_of_bool_density ValidSeg
    (fun s => match s.mode with
      | .L_E0 | .L_E1 | .L_B1 => none
      | .R_B0 | .R_F0 => some (toBits s.leadP s.rest))
    segsL
  · intro s _
    rcases s with ⟨m, lp, rs⟩
    cases m <;> simp [segsL, evalSegmentedHalf, evalSegmentedHalf_pair]
  · intro s bs hv hopt
    cases hm : s.mode with
    | L_E0 => rw [hm] at hopt; cases hopt
    | L_E1 => rw [hm] at hopt; cases hopt
    | L_B1 => rw [hm] at hopt; cases hopt
    | R_B0 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact len_le_of_D172_R ⟨.qB, false, toBits s.leadP s.rest, []⟩ rfl hv
    | R_F0 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact len_le_of_D172_R ⟨.qF, false, toBits s.leadP s.rest, []⟩ rfl hv

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  apply isNowhereDense_of_bool_density ValidSeg
    (fun s => match s.mode with
      | .L_E0 | .L_E1 | .L_B1 => some (toBits s.leadP s.rest)
      | .R_B0 | .R_F0 => none)
    segsR
  · intro s _
    rcases s with ⟨m, lp, rs⟩
    cases m <;> simp [segsR, evalSegmentedHalf, evalSegmentedHalf_pair]
  · intro s bs hv hopt
    cases hm : s.mode with
    | L_E0 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact len_le_of_D172_L ⟨.qE, false, [], toBits s.leadP s.rest⟩ rfl hv
    | L_E1 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact len_le_of_D172_L ⟨.qE, true, [], toBits s.leadP s.rest⟩ rfl hv
    | L_B1 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact len_le_of_D172_L ⟨.qB, true, [], toBits s.leadP s.rest⟩ rfl hv
    | R_B0 => rw [hm] at hopt; cases hopt
    | R_F0 => rw [hm] at hopt; cases hopt

private theorem toState_isCanon (s : SegState) : IsCanonExt (toState s) := by
  rcases s with ⟨m, lp, rs⟩
  cases m with
  | L_E0 => exact Or.inl ⟨rfl, rfl, rfl⟩
  | L_E1 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | L_B1 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | R_B0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  | R_F0 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))

private def ofCanonExt (s : State172) (hcan : IsCanonExt s) :
    { st : SegState // toState st = s } := by
  rcases s with ⟨q, hd, l, r⟩
  cases l with
  | nil =>
    cases q with
    | qE =>
      cases hd with
      | false => exact ⟨⟨.L_E0, (ofBits r).1, (ofBits r).2⟩, by simp [toState, toBits_ofBits]⟩
      | true  => exact ⟨⟨.L_E1, (ofBits r).1, (ofBits r).2⟩, by simp [toState, toBits_ofBits]⟩
    | qB =>
      cases hd with
      | true  => exact ⟨⟨.L_B1, (ofBits r).1, (ofBits r).2⟩, by simp [toState, toBits_ofBits]⟩
      | false =>
        cases r with
        | nil => exact ⟨⟨.R_B0, 0, []⟩, rfl⟩
        | cons _ _ =>
          exfalso
          rcases hcan with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, _, hhd⟩ | ⟨hr, _, _⟩ | ⟨hr, _, _⟩
          · cases hq
          · cases hq
          · cases hhd
          · cases hr
          · cases hr
    | qF =>
      cases hd with
      | false =>
        cases r with
        | nil => exact ⟨⟨.R_F0, 0, []⟩, rfl⟩
        | cons _ _ =>
          exfalso
          rcases hcan with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hr, _, _⟩ | ⟨hr, _, _⟩
          · cases hq
          · cases hq
          · cases hq
          · cases hr
          · cases hr
      | true =>
        exfalso
        rcases hcan with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, _, hhd⟩
        · cases hq
        · cases hq
        · cases hq
        · cases hq
        · cases hhd
    | qA =>
      exfalso
      rcases hcan with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ <;> cases hq
    | qC =>
      exfalso
      rcases hcan with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ <;> cases hq
    | qD =>
      exfalso
      rcases hcan with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ <;> cases hq
  | cons b bs =>
    cases r with
    | nil =>
      cases q with
      | qB =>
        cases hd with
        | false =>
          exact ⟨⟨.R_B0, (ofBits (b :: bs)).1, (ofBits (b :: bs)).2⟩,
            by simp [toState, toBits_ofBits]⟩
        | true =>
          exfalso
          rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨_, _, hhd⟩ | ⟨_, hq, _⟩
          · cases hl
          · cases hl
          · cases hl
          · cases hhd
          · cases hq
      | qF =>
        cases hd with
        | false =>
          exact ⟨⟨.R_F0, (ofBits (b :: bs)).1, (ofBits (b :: bs)).2⟩,
            by simp [toState, toBits_ofBits]⟩
        | true =>
          exfalso
          rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨_, hq, _⟩ | ⟨_, _, hhd⟩
          · cases hl
          · cases hl
          · cases hl
          · cases hq
          · cases hhd
      | qA =>
        exfalso
        rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩
        · cases hl
        · cases hl
        · cases hl
        · cases hq
        · cases hq
      | qC =>
        exfalso
        rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩
        · cases hl
        · cases hl
        · cases hl
        · cases hq
        · cases hq
      | qD =>
        exfalso
        rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩
        · cases hl
        · cases hl
        · cases hl
        · cases hq
        · cases hq
      | qE =>
        exfalso
        rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩
        · cases hl
        · cases hl
        · cases hl
        · cases hq
        · cases hq
    | cons _ _ =>
      exfalso
      rcases hcan with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hr, _, _⟩ | ⟨hr, _, _⟩
      · cases hl
      · cases hl
      · cases hl
      · cases hr
      · cases hr

def s₀ : SegState := ⟨.R_B0, 0, [true]⟩

private theorem valid_s₀ : ValidSeg s₀ := by
  unfold ValidSeg s₀ toState toBits rep01
  decide

theorem init_reaches_segmented_system :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ evalCfg s₀ := by
  rw [← tm172_eq_target]
  exact step172_reachesPlus (s := ⟨.qA, false, [], []⟩) (s' := ⟨.qB, false, [true], []⟩) rfl

theorem segmented_step_sound (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rw [← tm172_eq_target]
  rcases canonical_ext_closed (toState s) (toState_isCanon s) hv with ⟨cfg', hplus, hcase⟩
  refine ⟨cfg', hplus, ?_⟩
  rcases hcase with ⟨s', hD', hcan', hcfg⟩ | hhalt
  · rcases ofCanonExt s' hcan' with ⟨st', hst'⟩
    refine Or.inl ⟨st', ?_, ?_⟩
    · simp only [ValidSeg, hst']; exact hD'
    · simp only [evalCfg, hst', hcfg]
  · exact Or.inr hhalt

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hv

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
    ⟨[.L_E0, .L_E1, .L_B1, .R_B0, .R_F0], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH
