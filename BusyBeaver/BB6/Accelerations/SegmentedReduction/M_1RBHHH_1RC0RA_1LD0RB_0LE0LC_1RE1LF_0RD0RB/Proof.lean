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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.SolutionPart2

/-!
# Busy Beaver Machine `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm513_eq_target : tm513 = target_tm := by
  funext q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- Direct 1-hop start-free table isomorphism from core `tm290` (`797:`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`) to `target_tm` (`797:`1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`). -/
theorem tableIso_290_to_target :
    ∀ (q : Fin 6) (a : Fin 2),
      target_tm (sigma290To513 q) a = (tm290 q a).map (Counter.conjOut sigma290To513 true) := by
  rw [← tm513_eq_target]
  exact tableIso_290_to_513

/-- Three canonical extremity modes (`≤ 8`): mirrored `L_A0` / `L_C0` and `R_C0`. -/
inductive SegMode where
  | L_A0
  | L_C0
  | R_C0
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
  | .L_A0 | .L_C0 => [.reg [0, 1] s.leadP, .wordRun (bitsToFrames s.rest)]
  | .R_C0 => []

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .L_A0 | .L_C0 => []
  | .R_C0 => [.reg [0, 1] s.leadP, .wordRun (bitsToFrames s.rest)]

def toState (s : SegState) : State290 :=
  match s.mode with
  | .L_A0 => ⟨.mA, false, [], toBits s.leadP s.rest⟩
  | .L_C0 => ⟨.mC, false, [], toBits s.leadP s.rest⟩
  | .R_C0 => ⟨.mC, false, toBits s.leadP s.rest, []⟩

def ValidSeg (s : SegState) : Prop :=
  D (toState s) ≥ 0

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  Counter.conjCfg sigma290To513 true (enc290 (toState s))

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
      encHalf290 (toBits leadP rest) := by
  simp only [evalSegmentedHalf, evalSegRegion, evalWordRun_bitsToFrames, pow_01_eq_map,
    encHalf290, toBits, pushBits_eq_append, List.map_append, lb_append_assoc]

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
  | L_A0 =>
    refine ⟨2, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inl (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, sigma290To513, enc290,
      toState, modeQ290, toBit, encHalf290, pushBits, applyView, segsL, segsR,
      evalSegmentedHalf, evalSegmentedHalf_pair])
  | L_C0 =>
    refine ⟨4, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inl (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, sigma290To513, enc290,
      toState, modeQ290, toBit, encHalf290, pushBits, applyView, segsL, segsR,
      evalSegmentedHalf, evalSegmentedHalf_pair])
  | R_C0 =>
    refine ⟨4, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inl (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, sigma290To513, enc290,
      toState, modeQ290, toBit, encHalf290, pushBits, applyView, segsL, segsR,
      evalSegmentedHalf, evalSegmentedHalf_pair])

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply isNowhereDense_of_bool_density ValidSeg
    (fun s => match s.mode with
      | .L_A0 | .L_C0 => some (toBits s.leadP s.rest)
      | .R_C0 => none)
    segsL
  · intro s _
    rcases s with ⟨m, lp, rs⟩
    cases m <;> simp [segsL, evalSegmentedHalf, evalSegmentedHalf_pair]
  · intro s bs hv hopt
    cases hm : s.mode with
    | L_A0 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact D_bound_right .mA false _ hv
    | L_C0 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact D_bound_right .mC false _ hv
    | R_C0 => rw [hm] at hopt; cases hopt

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  apply isNowhereDense_of_bool_density ValidSeg
    (fun s => match s.mode with
      | .L_A0 | .L_C0 => none
      | .R_C0 => some (toBits s.leadP s.rest))
    segsR
  · intro s _
    rcases s with ⟨m, lp, rs⟩
    cases m <;> simp [segsR, evalSegmentedHalf, evalSegmentedHalf_pair]
  · intro s bs hv hopt
    cases hm : s.mode with
    | L_A0 => rw [hm] at hopt; cases hopt
    | L_C0 => rw [hm] at hopt; cases hopt
    | R_C0 =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [ValidSeg, toState, hm] at hv
      exact D_bound_left .mC false _ hv

private theorem toState_isCanon (s : SegState) : IsCanon290 (toState s) := by
  rcases s with ⟨m, lp, rs⟩
  cases m with
  | L_A0 => exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  | L_C0 => exact Or.inl ⟨rfl, rfl, Or.inr rfl⟩
  | R_C0 => exact Or.inr ⟨rfl, rfl, rfl⟩

private def ofCanon290 (s : State290) (hcan : IsCanon290 s) :
    { st : SegState // toState st = s } := by
  rcases s with ⟨m, hd, l, r⟩
  by_cases hl : l = []
  · subst hl
    cases hd
    · cases m with
      | mA => exact ⟨⟨.L_A0, (ofBits r).1, (ofBits r).2⟩, by simp [toState, toBits_ofBits]⟩
      | mC => exact ⟨⟨.L_C0, (ofBits r).1, (ofBits r).2⟩, by simp [toState, toBits_ofBits]⟩
      | mE =>
        exfalso
        rcases hcan with ⟨_, _, h | h⟩ | ⟨_, _, h⟩ <;> cases h
    · exfalso
      rcases hcan with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  · by_cases hr : r = []
    · subst hr
      cases hd
      · cases m with
        | mC => exact ⟨⟨.R_C0, (ofBits l).1, (ofBits l).2⟩, by simp [toState, toBits_ofBits]⟩
        | mA =>
          exfalso
          rcases hcan with ⟨h, _, _⟩ | ⟨_, _, h⟩
          · exact hl h
          · cases h
        | mE =>
          exfalso
          rcases hcan with ⟨h, _, _⟩ | ⟨_, _, h⟩
          · exact hl h
          · cases h
      · exfalso
        rcases hcan with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    · exfalso
      rcases hcan with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact hl h
      · exact hr h

def s₀ : SegState := ⟨.L_A0, 0, [true, true]⟩

private theorem valid_s₀ : ValidSeg s₀ := by
  unfold ValidSeg s₀ toState toBits rep01
  decide

private theorem step1_513 :
    step tm513 (init ([] : List (Fin 2))) =
      some (Counter.conjCfg sigma290To513 true (enc290 ⟨.mE, false, [], [true]⟩)) := by
  have h0 : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
      ⟨some 0, ⟨0, default, default⟩⟩ := rfl
  rw [h0]
  simp only [step, tm513, Option.map_some, Counter.conjCfg, Counter.mirrorTape, enc290, modeQ290,
    sigma290To513, toBit, encHalf290, pushBits, Tape.write, Tape.move,
    BusyBeaver.default_head, BusyBeaver.default_tail, ↓reduceIte]

theorem init_reaches_segmented_system :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ evalCfg s₀ := by
  rw [← tm513_eq_target]
  have h1 : ReachesIn tm513 1 (init ([] : List (Fin 2)))
      (Counter.conjCfg sigma290To513 true (enc290 ⟨.mE, false, [], [true]⟩)) := by
    unfold ReachesIn
    rw [multiStep_of_step step1_513]
    rfl
  have h2 : (Counter.conjCfg sigma290To513 true (enc290 ⟨.mE, false, [], [true]⟩)) [tm513]⊢⁺
      evalCfg s₀ :=
    reachesPlus_conj_of_tableIso tableIso_290_to_513
      (step290_reachesPlus (s := ⟨.mE, false, [], [true]⟩)
        (s' := ⟨.mA, false, [], [true, true]⟩) (dt := 1) rfl)
  exact ReachesStar.trans_plus (ReachesIn.to_star h1) h2

theorem segmented_step_sound (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases step_to_canon_290 (toState s) (toState_isCanon s) hv with ⟨cfg', hplus, hcase⟩
  refine ⟨Counter.conjCfg sigma290To513 true cfg',
    reachesPlus_conj_of_tableIso tableIso_290_to_target hplus, ?_⟩
  rcases hcase with ⟨s', hD', hcan', hcfg⟩ | hhalt
  · rcases ofCanon290 s' hcan' with ⟨st', hst'⟩
    refine Or.inl ⟨st', ?_, ?_⟩
    · simp only [ValidSeg, hst']; exact hD'
    · simp only [evalCfg, hst', hcfg]
  · exact Or.inr ((step_isNone_conj_of_tableIso tableIso_290_to_target cfg').trans hhalt)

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
    ⟨[.L_A0, .L_C0, .R_C0], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB
