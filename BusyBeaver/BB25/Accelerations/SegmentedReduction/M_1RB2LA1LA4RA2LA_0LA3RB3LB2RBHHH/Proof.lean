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
# Busy Beaver Machine `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 1 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 4 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 1, 3 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

inductive SegMode where
  | b_scan
  | a_entry
deriving DecidableEq

inductive TokL where
  | t1
  | t2
  | t3
  | t4
deriving DecidableEq

inductive TokR where
  | r1
  | r2
deriving DecidableEq

def wordL : TokL → List (Fin 5)
  | .t1 => [1]
  | .t2 => [2]
  | .t3 => [3]
  | .t4 => [4]

def wordR : TokR → List (Fin 5)
  | .r1 => [1]
  | .r2 => [2]

abbrev SegState := SegMode × ℕ × List TokL × List TokR

def modeOf (s : SegState) : SegMode := s.1

def encL (L : List TokL) : ListBlank (Fin 5) :=
  WordRunStack.encWords wordL L

def encR (R : List TokR) : ListBlank (Fin 5) :=
  WordRunStack.encWords wordR R

def segsL : SegState → List (SegRegionKind (Fin 5))
  | (.b_scan, q, L, _) => [.reg [2] q, .finWord (L.map wordL)]
  | (.a_entry, _, L, _) => [.finWord (L.map wordL)]

def segsR : SegState → List (SegRegionKind (Fin 5))
  | (_, _, _, R) => [.finWord (R.map wordR)]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  match s.1 with
  | .b_scan =>
      Cfg.headRight 1 (evalSegmentedHalf (segsL s)) (evalSegmentedHalf (segsR s))
  | .a_entry =>
      Cfg.headLeft 0 (evalSegmentedHalf (segsL s)) (evalSegmentedHalf (segsR s))

def NoLeadingT2 : List TokL → Prop
  | .t2 :: _ => False
  | _ => True

def ValidSeg : SegState → Prop
  | (.b_scan, _, L, _) => NoLeadingT2 L
  | (.a_entry, q, _, _) => q = 0

theorem evalSegmentedHalf_segsR (m : SegMode) (q : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsR (m, q, L, R)) = encR R :=
  WordRunStack.evalSegmentedHalf_finWord_map wordR R

theorem evalSegmentedHalf_segsL_a (q : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsL (.a_entry, q, L, R)) = encL L :=
  WordRunStack.evalSegmentedHalf_finWord_map wordL L

theorem evalSegmentedHalf_segsL_b (q : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsL (.b_scan, q, L, R)) =
      (([2] : List (Fin 5)) ^ q) +> encL L := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, encL, WordRunStack.encWords]
  exact congrArg ((([2] : List (Fin 5)) ^ q) +> ·)
    (WordRunStack.evalSegRegion_finWord_map wordL L default)

theorem evalCfg_a (L : List TokL) (R : List TokR) :
    evalCfg (.a_entry, 0, L, R) = Cfg.headLeft 0 (encL L) (encR R) := by
  simp only [evalCfg, evalSegmentedHalf_segsL_a, evalSegmentedHalf_segsR]

theorem evalCfg_b (q : ℕ) (L : List TokL) (R : List TokR) :
    evalCfg (.b_scan, q, L, R) =
      Cfg.headRight 1 ((([2] : List (Fin 5)) ^ q) +> encL L) (encR R) := by
  simp only [evalCfg, evalSegmentedHalf_segsL_b, evalSegmentedHalf_segsR]

theorem noFactor_01_default :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) default :=
  WordRunStack.noFactor_default ([0, 1] : List (Fin 5)) 1 (by decide) (by decide)

theorem noFactor_01_cons {x : Fin 5} {t : ListBlank (Fin 5)}
    (hx : x ≠ 0) (ht : WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (x >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne ([0, 1] : List (Fin 5)) x t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; exact hx)

theorem noFactor_01_pow_two : ∀ (q : ℕ) {t : ListBlank (Fin 5)},
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t →
      WordRunStack.NoFactor ([0, 1] : List (Fin 5)) ((([2] : List (Fin 5)) ^ q) +> t)
  | 0, _, ht => ht
  | q + 1, _, ht => by
      rw [list_pow_succ, listblank_append_right_assoc]
      exact noFactor_01_cons (by decide) (noFactor_01_pow_two q ht)

theorem noFactor_01_encL : ∀ L : List TokL,
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (encL L)
  | [] => noFactor_01_default
  | t :: L => by
      cases t <;> exact noFactor_01_cons (by decide) (noFactor_01_encL L)

theorem noFactor_01_encR : ∀ R : List TokR,
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (encR R)
  | [] => noFactor_01_default
  | t :: R => by
      cases t <;> exact noFactor_01_cons (by decide) (noFactor_01_encR R)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL ([0, 1] : List (Fin 5))
    (fun ⟨m, q, L, R⟩ _ => by
      cases m with
      | b_scan =>
        rw [evalSegmentedHalf_segsL_b]
        exact noFactor_01_pow_two q (noFactor_01_encL L)
      | a_entry =>
        rw [evalSegmentedHalf_segsL_a]
        exact noFactor_01_encL L)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR ([0, 1] : List (Fin 5))
    (fun ⟨m, q, L, R⟩ _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_01_encR R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, _, _, _⟩
  cases m <;> simp [segsL, segsR]

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 2) (vL vR : HalfTapeView (Fin 5)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 5),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | b_scan =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, _, _, _⟩ _ rfl
    exact Or.inr (Or.inr rfl)
  | a_entry =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, _, _, _⟩ _ rfl
    exact Or.inr (Or.inl rfl)

theorem init_reaches_segmented_system :
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  refine ⟨(.a_entry, 0, [], [.r2]), rfl, ?_⟩
  rw [evalCfg_a, init_nil_eq_headRight]
  refine ReachesPlus.head
    (step_headRight_default_right (M := target_tm) (q := 0) (q' := 1) (b := 1) rfl default) ?_
  refine ReachesStar.head
    (step_headRight_default_left (M := target_tm) (q := 1) (q' := 0) (b := 0) rfl _) ?_
  rw [ListBlank.cons_zero_default]
  refine ReachesStar.head
    (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
      2) rfl default default) ?_
  exact ReachesStar.refl _ _

def aStepR : TokL → List TokR → List TokR
  | .t1, R => .r2 :: R
  | .t2, R => .r1 :: R
  | .t4, R => .r2 :: R
  | .t3, [] => [.r2, .r2]
  | .t3, .r1 :: R' => .r2 :: .r2 :: R'
  | .t3, .r2 :: R' => .r2 :: .r1 :: R'

def aSweepR : List TokL → List TokR → List TokR
  | [], R => R
  | t :: L, R => aSweepR L (aStepR t R)

theorem a_step_one (t : TokL) (L : List TokL) (R : List TokR) :
    (Cfg.headLeft 0 (encL (t :: L)) (encR R)) [target_tm]⊢⁺
      (Cfg.headLeft 0 (encL L) (encR (aStepR t R))) := by
  cases t with
  | t1 =>
    exact ReachesPlus.single
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
        2) rfl (encL L) (encR R))
  | t2 =>
    exact ReachesPlus.single
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
        1) rfl (encL L) (encR R))
  | t4 =>
    exact ReachesPlus.single
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b :=
        2) rfl (encL L) (encR R))
  | t3 =>
    cases R with
    | nil =>
      refine ReachesPlus.head
        (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
          4) rfl (encL L) default) ?_
      refine ReachesStar.head
        (step_headRight_default_right (M := target_tm) (q := 0) (q' := 1) (b := 1) rfl _) ?_
      refine ReachesStar.head
        (step_headRight_default_left (M := target_tm) (q := 1) (q' := 0) (b := 0) rfl _) ?_
      rw [ListBlank.cons_zero_default]
      refine ReachesStar.head
        (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b := 2) rfl _ default) ?_
      refine ReachesStar.head
        (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b := 2) rfl (encL L) _) ?_
      exact ReachesStar.refl _ _
    | cons r R' =>
      cases r with
      | r1 =>
        refine ReachesPlus.head
          (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
            4) rfl (encL L) _) ?_
        refine ReachesStar.head
          (step_headRight_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
            2) rfl _ (encR R')) ?_
        refine ReachesStar.head
          (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b :=
            2) rfl (encL L) _) ?_
        exact ReachesStar.refl _ _
      | r2 =>
        refine ReachesPlus.head
          (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
            4) rfl (encL L) _) ?_
        refine ReachesStar.head
          (step_headRight_left (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
            1) rfl _ (encR R')) ?_
        refine ReachesStar.head
          (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b :=
            2) rfl (encL L) _) ?_
        exact ReachesStar.refl _ _

theorem a_sweep_sound (L : List TokL) (R : List TokR) :
    (evalCfg (.a_entry, 0, L, R)) [target_tm]⊢⁺
      (evalCfg (.b_scan, 0, [.t1], aSweepR L R)) := by
  induction L generalizing R with
  | nil =>
    rw [evalCfg_a, evalCfg_b, aSweepR]
    exact ReachesPlus.single
      (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b := 1) rfl (encR R))
  | cons t L ih =>
    rw [evalCfg_a, aSweepR]
    have h1 := a_step_one t L R
    have h2 := ih (aStepR t R)
    rw [evalCfg_a] at h2
    exact ReachesPlus.trans h1 h2

theorem encL_replicate_t2_append (q : ℕ) (L : List TokL) :
    encL (List.replicate q .t2 ++ L) = (([2] : List (Fin 5)) ^ q) +> encL L := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [list_pow_succ, listblank_append_right_assoc]
    simp only [List.replicate_succ, List.cons_append, encL, WordRunStack.encWords_cons, wordL]
    exact congrArg ((2 : Fin 5) >> ·) ih

def countTwos : List TokL → ℕ
  | .t2 :: rest => countTwos rest + 1
  | _ => 0

def dropTwos : List TokL → List TokL
  | .t2 :: rest => dropTwos rest
  | rest => rest

theorem noLeadingT2_dropTwos : ∀ L : List TokL, NoLeadingT2 (dropTwos L)
  | [] => trivial
  | .t1 :: _ => trivial
  | .t2 :: rest => noLeadingT2_dropTwos rest
  | .t3 :: _ => trivial
  | .t4 :: _ => trivial

theorem encL_eq_twos_dropTwos : ∀ L : List TokL,
    encL L = (([2] : List (Fin 5)) ^ countTwos L) +> encL (dropTwos L)
  | [] => rfl
  | .t1 :: _ => rfl
  | .t2 :: rest => by
      simp only [countTwos, dropTwos, encL, WordRunStack.encWords_cons, wordL]
      rw [list_pow_succ, listblank_append_right_assoc]
      exact congrArg ((2 : Fin 5) >> ·) (encL_eq_twos_dropTwos rest)
  | .t3 :: _ => rfl
  | .t4 :: _ => rfl

theorem twos_merge (q : ℕ) (L' : List TokL) :
    (([2] : List (Fin 5)) ^ (q + 1)) +> ((2 : Fin 5) >> encL L') =
      (([2] : List (Fin 5)) ^ (q + 2 + countTwos L')) +> encL (dropTwos L') := by
  rw [encL_eq_twos_dropTwos L']
  change (([2] : List (Fin 5)) ^ (q + 1)) +>
      ((([2] : List (Fin 5)) ^ 1) +> ((([2] : List (Fin 5)) ^ countTwos L') +>
        encL (dropTwos L'))) = _
  rw [pow_append_pow, pow_append_pow]

theorem b_walk_left_2s (q : ℕ) (L R : ListBlank (Fin 5)) :
    ReachesStar target_tm
      (Cfg.headLeft 1 ((([2] : List (Fin 5)) ^ q) +> L) R)
      (Cfg.headLeft 1 L ((([3] : List (Fin 5)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => exact ReachesStar.refl _ _
  | succ q ih =>
    rw [list_pow_succ ([2] : List (Fin 5)) q, listblank_append_right_assoc]
    refine ReachesStar.head
      (step_headLeft_left (M := target_tm) (q := 1) (q' := 1) (a := 2) (b := 3) rfl _ R) ?_
    rw [list_pow_succ' ([3] : List (Fin 5)) q, listblank_append_right_assoc]
    exact ih ((3 : Fin 5) >> R)

theorem b_enter_2s (q : ℕ) (L R : ListBlank (Fin 5)) :
    (Cfg.headRight 1 ((([2] : List (Fin 5)) ^ q) +> L) ((2 : Fin 5) >> R)) [target_tm]⊢⁺
      (Cfg.headLeft 1 L ((([3] : List (Fin 5)) ^ (q + 1)) +> R)) := by
  refine ReachesPlus.head
    (step_headRight_left (M := target_tm) (q := 1) (q' := 1) (a := 2) (b := 3) rfl _ R) ?_
  rw [list_pow_succ' ([3] : List (Fin 5)) q, listblank_append_right_assoc]
  exact b_walk_left_2s q L ((3 : Fin 5) >> R)

theorem b_walk_right_3s (k : ℕ) (L R : ListBlank (Fin 5)) :
    ReachesStar target_tm
      (Cfg.headRight 1 L ((([3] : List (Fin 5)) ^ k) +> R))
      (Cfg.headRight 1 ((([2] : List (Fin 5)) ^ k) +> L) R) := by
  induction k generalizing L with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    rw [list_pow_succ ([3] : List (Fin 5)) k, listblank_append_right_assoc]
    refine ReachesStar.head
      (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b := 2) rfl L _) ?_
    rw [list_pow_succ' ([2] : List (Fin 5)) k, listblank_append_right_assoc]
    exact ih ((2 : Fin 5) >> L)

theorem b_left_undercut (R : ListBlank (Fin 5)) :
    (Cfg.headLeft 1 default R) [target_tm]⊢⁺
      (Cfg.headRight 1 (encL [.t1, .t4, .t3, .t3, .t1]) R) := by
  refine ReachesPlus.head (step_headLeft_default_left (M := target_tm) (q := 1) (q' := 0) (b :=
    0) rfl _) ?_
  refine ReachesStar.head (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b :=
    1) rfl _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 0) (a := 0) (b :=
    0) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b :=
    1) rfl _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 0) (a := 0) (b :=
    0) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
    1) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
    4) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b :=
    1) rfl _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 0) (a := 0) (b :=
    0) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
    1) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
    1) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
    1) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b :=
    1) rfl _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 0) (a := 0) (b :=
    0) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
    4) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 0) (q' := 1) (a := 0) (b :=
    1) rfl _ _) ?_
  exact ReachesStar.refl _ _

theorem segmented_step_sound (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, q, L, R⟩
  cases m with
  | a_entry =>
    have hq : q = 0 := h
    subst hq
    exact ⟨evalCfg (.b_scan, 0, [.t1], aSweepR L R), a_sweep_sound L R,
      Or.inl ⟨(.b_scan, 0, [.t1], aSweepR L R), trivial, rfl⟩⟩
  | b_scan =>
    have hL : NoLeadingT2 L := h
    cases R with
    | nil =>
      refine ⟨evalCfg (.a_entry, 0, List.replicate q .t2 ++ L, []), ?_,
        Or.inl ⟨(.a_entry, 0, List.replicate q .t2 ++ L, []), rfl, rfl⟩⟩
      rw [evalCfg_b, evalCfg_a, encL_replicate_t2_append]
      have hstep := step_headRight_default_left (M := target_tm) (q := 1) (q' := 0) (b := 0) rfl
        ((([2] : List (Fin 5)) ^ q) +> encL L)
      rw [ListBlank.cons_zero_default] at hstep
      exact ReachesPlus.single hstep
    | cons r R' =>
      cases r with
      | r1 =>
        refine ⟨evalCfg (.b_scan, 0, .t3 :: (List.replicate q .t2 ++ L), R'), ?_,
          Or.inl ⟨(.b_scan, 0, .t3 :: (List.replicate q .t2 ++ L), R'), trivial, rfl⟩⟩
        rw [evalCfg_b, evalCfg_b]
        have h_enc : (([2] : List (Fin 5)) ^ 0) +> encL (.t3 :: (List.replicate q .t2 ++ L)) =
            (3 : Fin 5) >> ((([2] : List (Fin 5)) ^ q) +> encL L) := by
          change (3 : Fin 5) >> encL (List.replicate q .t2 ++ L) = _
          rw [encL_replicate_t2_append]
        rw [h_enc]
        exact ReachesPlus.single
          (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
            3) rfl _ (encR R'))
      | r2 =>
        have hwalk := b_enter_2s q (encL L) (encR R')
        cases L with
        | nil =>
          refine ⟨evalCfg (.b_scan, q + 1, [.t1, .t4, .t3, .t3, .t1], R'), ?_,
            Or.inl ⟨(.b_scan, q + 1, [.t1, .t4, .t3, .t3, .t1], R'), trivial, rfl⟩⟩
          rw [evalCfg_b, evalCfg_b]
          exact ReachesPlus.trans_star
            (ReachesPlus.trans hwalk (b_left_undercut _))
            (b_walk_right_3s (q + 1) (encL [.t1, .t4, .t3, .t3, .t1]) (encR R'))
        | cons t L' =>
          cases t with
          | t2 => exact False.elim hL
          | t1 =>
            refine ⟨evalCfg (.b_scan, q + 1, .t3 :: L', R'), ?_,
              Or.inl ⟨(.b_scan, q + 1, .t3 :: L', R'), trivial, rfl⟩⟩
            rw [evalCfg_b, evalCfg_b]
            have hturn : (Cfg.headLeft 1 (encL (.t1 :: L')) ((([3] : List (Fin 5)) ^ (q + 1)) +>
              encR R'))
                [target_tm]⊢⁺
                (Cfg.headRight 1 (encL (.t3 :: L')) ((([3] : List (Fin 5)) ^ (q + 1)) +>
                  encR R')) :=
              ReachesPlus.single
                (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
                  3) rfl (encL L') _)
            exact ReachesPlus.trans_star
              (ReachesPlus.trans hwalk hturn)
              (b_walk_right_3s (q + 1) (encL (.t3 :: L')) (encR R'))
          | t3 =>
            refine ⟨evalCfg (.b_scan, q + 2 + countTwos L', dropTwos L', R'), ?_,
              Or.inl ⟨(.b_scan, q + 2 + countTwos L', dropTwos L', R'), noLeadingT2_dropTwos L',
                rfl⟩⟩
            rw [evalCfg_b, evalCfg_b, ← twos_merge q L']
            have hturn : (Cfg.headLeft 1 (encL (.t3 :: L')) ((([3] : List (Fin 5)) ^ (q + 1)) +>
              encR R'))
                [target_tm]⊢⁺
                (Cfg.headRight 1 ((2 : Fin 5) >> encL L') ((([3] : List (Fin 5)) ^ (q + 1)) +>
                  encR R')) :=
              ReachesPlus.single
                (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 3) (b :=
                  2) rfl (encL L') _)
            exact ReachesPlus.trans_star
              (ReachesPlus.trans hwalk hturn)
              (b_walk_right_3s (q + 1) ((2 : Fin 5) >> encL L') (encR R'))
          | t4 =>
            refine ⟨Cfg.headLeft 1 (encL (.t4 :: L')) ((([3] : List (Fin 5)) ^ (q + 1)) +> encR R'),
              ?_, Or.inr ?_⟩
            · rw [evalCfg_b]
              exact hwalk
            · rw [Option.isNone_iff_eq_none]
              exact step_headLeft_none (M := target_tm) (q := 1) (a := 4) rfl (encL L') _

theorem segmented_system_closed (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s h

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.b_scan, .a_entry], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH
