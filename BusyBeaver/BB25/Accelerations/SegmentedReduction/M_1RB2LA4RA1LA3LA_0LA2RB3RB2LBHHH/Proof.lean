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
# Busy Beaver Machine `1RB2LA4RA1LA3LA_0LA2RB3RB2LB---` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2LA4RA1LA3LA_0LA2RB3RB2LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LA4RA1LA3LA_0LA2RB3RB2LBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2LA4RA1LA3LA_0LA2RB3RB2LB---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 4 Dir.right)
  | 0, 3 => some (some 0, Stmt.write 1 Dir.left)
  | 0, 4 => some (some 0, Stmt.write 3 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 3 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

inductive SegMode where
  | b_scan
  | a_scan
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
  | r3
deriving DecidableEq

def wordL : TokL → List (Fin 5)
  | .t1 => [1]
  | .t2 => [2]
  | .t3 => [3]
  | .t4 => [4]

def wordR : TokR → List (Fin 5)
  | .r1 => [1]
  | .r2 => [2]
  | .r3 => [3]

abbrev SegState := SegMode × ℕ × List TokL × List TokR

def modeOf (s : SegState) : SegMode := s.1

def encL (L : List TokL) : ListBlank (Fin 5) :=
  WordRunStack.encWords wordL L

def encR (R : List TokR) : ListBlank (Fin 5) :=
  WordRunStack.encWords wordR R

def segsL : SegState → List (SegRegionKind (Fin 5))
  | (.b_scan, q, L, _) => [.reg [3] q, .finWord (L.map wordL)]
  | (.a_scan, _, L, _) => [.finWord (L.map wordL)]

def segsR : SegState → List (SegRegionKind (Fin 5))
  | (.b_scan, _, _, R) => [.finWord (R.map wordR)]
  | (.a_scan, r, _, R) => [.reg [2] r, .finWord (R.map wordR)]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  match s.1 with
  | .b_scan =>
      Cfg.headRight 1 (evalSegmentedHalf (segsL s)) (evalSegmentedHalf (segsR s))
  | .a_scan =>
      Cfg.headLeft 0 (evalSegmentedHalf (segsL s)) (evalSegmentedHalf (segsR s))

def NoLeadingT3 : List TokL → Prop
  | .t3 :: _ => False
  | _ => True

def NoLeadingR2 : List TokR → Prop
  | .r2 :: _ => False
  | _ => True

def ValidSeg : SegState → Prop
  | (.b_scan, _, L, _) => NoLeadingT3 L
  | (.a_scan, _, _, R) => NoLeadingR2 R

theorem evalSegmentedHalf_segsL_a (r : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsL (.a_scan, r, L, R)) = encL L :=
  WordRunStack.evalSegmentedHalf_finWord_map wordL L

theorem evalSegmentedHalf_segsL_b (q : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsL (.b_scan, q, L, R)) =
      (([3] : List (Fin 5)) ^ q) +> encL L := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, encL, WordRunStack.encWords]
  exact congrArg ((([3] : List (Fin 5)) ^ q) +> ·)
    (WordRunStack.evalSegRegion_finWord_map wordL L default)

theorem evalSegmentedHalf_segsR_b (q : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsR (.b_scan, q, L, R)) = encR R :=
  WordRunStack.evalSegmentedHalf_finWord_map wordR R

theorem evalSegmentedHalf_segsR_a (r : ℕ) (L : List TokL) (R : List TokR) :
    evalSegmentedHalf (segsR (.a_scan, r, L, R)) =
      (([2] : List (Fin 5)) ^ r) +> encR R := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, encR, WordRunStack.encWords]
  exact congrArg ((([2] : List (Fin 5)) ^ r) +> ·)
    (WordRunStack.evalSegRegion_finWord_map wordR R default)

theorem evalCfg_a (r : ℕ) (L : List TokL) (R : List TokR) :
    evalCfg (.a_scan, r, L, R) =
      Cfg.headLeft 0 (encL L) ((([2] : List (Fin 5)) ^ r) +> encR R) := by
  simp only [evalCfg, evalSegmentedHalf_segsL_a, evalSegmentedHalf_segsR_a]

theorem evalCfg_b (q : ℕ) (L : List TokL) (R : List TokR) :
    evalCfg (.b_scan, q, L, R) =
      Cfg.headRight 1 ((([3] : List (Fin 5)) ^ q) +> encL L) (encR R) := by
  simp only [evalCfg, evalSegmentedHalf_segsL_b, evalSegmentedHalf_segsR_b]

theorem noFactor_01_default :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) default :=
  WordRunStack.noFactor_default ([0, 1] : List (Fin 5)) 1 (by decide) (by decide)

theorem noFactor_01_cons {x : Fin 5} {t : ListBlank (Fin 5)}
    (hx : x ≠ 0) (ht : WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (x >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne ([0, 1] : List (Fin 5)) x t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; exact hx)

theorem noFactor_01_pow_three : ∀ (q : ℕ) {t : ListBlank (Fin 5)},
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t →
      WordRunStack.NoFactor ([0, 1] : List (Fin 5)) ((([3] : List (Fin 5)) ^ q) +> t)
  | 0, _, ht => ht
  | q + 1, _, ht => by
      rw [list_pow_succ, listblank_append_right_assoc]
      exact noFactor_01_cons (by decide) (noFactor_01_pow_three q ht)

theorem noFactor_01_pow_two : ∀ (r : ℕ) {t : ListBlank (Fin 5)},
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t →
      WordRunStack.NoFactor ([0, 1] : List (Fin 5)) ((([2] : List (Fin 5)) ^ r) +> t)
  | 0, _, ht => ht
  | r + 1, _, ht => by
      rw [list_pow_succ, listblank_append_right_assoc]
      exact noFactor_01_cons (by decide) (noFactor_01_pow_two r ht)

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
        exact noFactor_01_pow_three q (noFactor_01_encL L)
      | a_scan =>
        rw [evalSegmentedHalf_segsL_a]
        exact noFactor_01_encL L)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR ([0, 1] : List (Fin 5))
    (fun ⟨m, q, L, R⟩ _ => by
      cases m with
      | b_scan =>
        rw [evalSegmentedHalf_segsR_b]
        exact noFactor_01_encR R
      | a_scan =>
        rw [evalSegmentedHalf_segsR_a]
        exact noFactor_01_pow_two q (noFactor_01_encR R))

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
  | a_scan =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, _, _, _⟩ _ rfl
    exact Or.inr (Or.inl rfl)

theorem init_reaches_segmented_system :
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  refine ⟨(.b_scan, 0, [.t1], []), trivial, ?_⟩
  rw [evalCfg_b, init_nil_eq_headRight]
  exact ReachesPlus.single
    (step_headRight_default_right (M := target_tm) (q := 0) (q' := 1) (b := 1) rfl default)

theorem encR_replicate_r2_append (r : ℕ) (R : List TokR) :
    encR (List.replicate r .r2 ++ R) = (([2] : List (Fin 5)) ^ r) +> encR R := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [list_pow_succ, listblank_append_right_assoc]
    simp only [List.replicate_succ, List.cons_append, encR, WordRunStack.encWords_cons, wordR]
    exact congrArg ((2 : Fin 5) >> ·) ih

theorem encR_replicate_r3_append (k : ℕ) (R : List TokR) :
    encR (List.replicate k .r3 ++ R) = (([3] : List (Fin 5)) ^ k) +> encR R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [list_pow_succ, listblank_append_right_assoc]
    simp only [List.replicate_succ, List.cons_append, encR, WordRunStack.encWords_cons, wordR]
    exact congrArg ((3 : Fin 5) >> ·) ih

def aStepState : TokL → ℕ → List TokR → ℕ × List TokR
  | .t1, r, R => (r + 1, R)
  | .t3, r, R => (0, .r1 :: (List.replicate r .r2 ++ R))
  | .t4, r, R => (0, .r3 :: (List.replicate r .r2 ++ R))
  | .t2, r, [] => (0, List.replicate (r + 1) .r3 ++ [.r2])
  | .t2, r, .r1 :: R' => (0, List.replicate (r + 1) .r3 ++ (.r2 :: R'))
  | .t2, r, .r3 :: R' => (0, List.replicate (r + 1) .r3 ++ (.r1 :: R'))
  | .t2, _, .r2 :: R' => (0, .r1 :: R')

theorem noLeadingR2_aStepState (t : TokL) (r : ℕ) (R : List TokR) (hR : NoLeadingR2 R) :
    NoLeadingR2 (aStepState t r R).2 := by
  cases t with
  | t1 => exact hR
  | t3 => trivial
  | t4 => trivial
  | t2 =>
    cases R with
    | nil => simp only [aStepState, List.replicate_succ, List.cons_append]; trivial
    | cons x R' =>
      cases x <;> (simp only [aStepState, List.replicate_succ, List.cons_append]; trivial)

theorem a_walk_right_2s (r : ℕ) (L R : ListBlank (Fin 5)) :
    ReachesStar target_tm
      (Cfg.headRight 0 L ((([2] : List (Fin 5)) ^ r) +> R))
      (Cfg.headRight 0 ((([4] : List (Fin 5)) ^ r) +> L) R) := by
  induction r generalizing L with
  | zero => exact ReachesStar.refl _ _
  | succ r ih =>
    rw [list_pow_succ ([2] : List (Fin 5)) r, listblank_append_right_assoc]
    refine ReachesStar.head
      (step_headRight_right (M := target_tm) (q := 0) (q' := 0) (a := 2) (b := 4) rfl L _) ?_
    rw [list_pow_succ' ([4] : List (Fin 5)) r, listblank_append_right_assoc]
    exact ih ((4 : Fin 5) >> L)

theorem a_enter_2s (r : ℕ) (L R : ListBlank (Fin 5)) :
    (Cfg.headLeft 0 ((2 : Fin 5) >> L) ((([2] : List (Fin 5)) ^ r) +> R)) [target_tm]⊢⁺
      (Cfg.headRight 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> L) R) := by
  refine ReachesPlus.head
    (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 2) (b := 4) rfl L _) ?_
  rw [list_pow_succ' ([4] : List (Fin 5)) r, listblank_append_right_assoc]
  exact a_walk_right_2s r ((4 : Fin 5) >> L) R

theorem a_walk_left_4s (k : ℕ) (L R : ListBlank (Fin 5)) :
    ReachesStar target_tm
      (Cfg.headLeft 0 ((([4] : List (Fin 5)) ^ k) +> L) R)
      (Cfg.headLeft 0 L ((([3] : List (Fin 5)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    rw [list_pow_succ ([4] : List (Fin 5)) k, listblank_append_right_assoc]
    refine ReachesStar.head
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b := 3) rfl _ R) ?_
    rw [list_pow_succ' ([3] : List (Fin 5)) k, listblank_append_right_assoc]
    exact ih ((3 : Fin 5) >> R)

theorem a_step_one (t : TokL) (L : List TokL) (r : ℕ) (R : List TokR) (hR : NoLeadingR2 R) :
    (evalCfg (.a_scan, r, t :: L, R)) [target_tm]⊢⁺
      (evalCfg (.a_scan, (aStepState t r R).1, L, (aStepState t r R).2)) := by
  cases t with
  | t1 =>
    rw [evalCfg_a, evalCfg_a]
    dsimp only [aStepState]
    rw [list_pow_succ ([2] : List (Fin 5)) r, listblank_append_right_assoc]
    exact ReachesPlus.single
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b := 2) rfl (encL L) _)
  | t3 =>
    rw [evalCfg_a, evalCfg_a]
    dsimp only [aStepState]
    have h_enc : (([2] : List (Fin 5)) ^ 0) +> encR (.r1 :: (List.replicate r .r2 ++ R)) =
        (1 : Fin 5) >> ((([2] : List (Fin 5)) ^ r) +> encR R) := by
      change (1 : Fin 5) >> encR (List.replicate r .r2 ++ R) = _
      rw [encR_replicate_r2_append]
    rw [h_enc]
    exact ReachesPlus.single
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 3) (b := 1) rfl (encL L) _)
  | t4 =>
    rw [evalCfg_a, evalCfg_a]
    dsimp only [aStepState]
    have h_enc : (([2] : List (Fin 5)) ^ 0) +> encR (.r3 :: (List.replicate r .r2 ++ R)) =
        (3 : Fin 5) >> ((([2] : List (Fin 5)) ^ r) +> encR R) := by
      change (3 : Fin 5) >> encR (List.replicate r .r2 ++ R) = _
      rw [encR_replicate_r2_append]
    rw [h_enc]
    exact ReachesPlus.single
      (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 4) (b := 3) rfl (encL L) _)
  | t2 =>
    rw [evalCfg_a, evalCfg_a]
    have h_in : (Cfg.headLeft 0 (encL (.t2 :: L)) ((([2] : List (Fin 5)) ^ r) +> encR R))
        [target_tm]⊢⁺
        (Cfg.headRight 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) (encR R)) :=
      a_enter_2s r (encL L) (encR R)
    cases R with
    | nil =>
      dsimp only [aStepState]
      have h_enc : (([2] : List (Fin 5)) ^ 0) +> encR (List.replicate (r + 1) .r3 ++ [.r2]) =
          (([3] : List (Fin 5)) ^ (r + 1)) +> encR [.r2] := by
        change encR (List.replicate (r + 1) .r3 ++ [.r2]) = _
        rw [encR_replicate_r3_append]
      rw [h_enc]
      have h_bounce :
          (Cfg.headRight 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) default) [target_tm]⊢⁺
            (Cfg.headLeft 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) (encR [.r2])) := by
        refine ReachesPlus.head
          (step_headRight_default_right (M := target_tm) (q := 0) (q' := 1) (b := 1) rfl _) ?_
        refine ReachesStar.head
          (step_headRight_default_left (M := target_tm) (q := 1) (q' := 0) (b := 0) rfl _) ?_
        rw [ListBlank.cons_zero_default]
        refine ReachesStar.head
          (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
            2) rfl _ default) ?_
        exact ReachesStar.refl _ _
      exact ReachesPlus.trans_star
        (ReachesPlus.trans h_in h_bounce)
        (a_walk_left_4s (r + 1) (encL L) (encR [.r2]))
    | cons x R' =>
      cases x with
      | r1 =>
        dsimp only [aStepState]
        have h_enc : (([2] : List (Fin 5)) ^ 0) +> encR (List.replicate (r + 1) .r3 ++
          (.r2 :: R')) =
            (([3] : List (Fin 5)) ^ (r + 1)) +> encR (.r2 :: R') := by
          change encR (List.replicate (r + 1) .r3 ++ (.r2 :: R')) = _
          rw [encR_replicate_r3_append]
        rw [h_enc]
        have h_turn :
            (Cfg.headRight 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) (encR (.r1 :: R')))
              [target_tm]⊢⁺
              (Cfg.headLeft 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) (encR (.r2 :: R'))) :=
          ReachesPlus.single
            (step_headRight_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
              2) rfl _ (encR R'))
        exact ReachesPlus.trans_star
          (ReachesPlus.trans h_in h_turn)
          (a_walk_left_4s (r + 1) (encL L) (encR (.r2 :: R')))
      | r3 =>
        dsimp only [aStepState]
        have h_enc : (([2] : List (Fin 5)) ^ 0) +> encR (List.replicate (r + 1) .r3 ++
          (.r1 :: R')) =
            (([3] : List (Fin 5)) ^ (r + 1)) +> encR (.r1 :: R') := by
          change encR (List.replicate (r + 1) .r3 ++ (.r1 :: R')) = _
          rw [encR_replicate_r3_append]
        rw [h_enc]
        have h_turn :
            (Cfg.headRight 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) (encR (.r3 :: R')))
              [target_tm]⊢⁺
              (Cfg.headLeft 0 ((([4] : List (Fin 5)) ^ (r + 1)) +> encL L) (encR (.r1 :: R'))) :=
          ReachesPlus.single
            (step_headRight_left (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
              1) rfl _ (encR R'))
        exact ReachesPlus.trans_star
          (ReachesPlus.trans h_in h_turn)
          (a_walk_left_4s (r + 1) (encL L) (encR (.r1 :: R')))
      | r2 => exact False.elim hR

def aSweepState : List TokL → ℕ → List TokR → ℕ × List TokR
  | [], r, R => (r, R)
  | t :: L, r, R =>
      let nxt := aStepState t r R
      aSweepState L nxt.1 nxt.2

theorem a_sweep_sound (L : List TokL) (r : ℕ) (R : List TokR) (hR : NoLeadingR2 R) :
    (evalCfg (.a_scan, r, L, R)) [target_tm]⊢⁺
      (evalCfg (.b_scan, 0, [.t1],
        List.replicate (aSweepState L r R).1 .r2 ++ (aSweepState L r R).2)) := by
  induction L generalizing r R with
  | nil =>
    rw [evalCfg_a, evalCfg_b, aSweepState]
    have h_enc : encR (List.replicate r .r2 ++ R) = (([2] : List (Fin 5)) ^ r) +> encR R :=
      encR_replicate_r2_append r R
    rw [h_enc]
    exact ReachesPlus.single
      (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b := 1) rfl _)
  | cons t L ih =>
    rw [aSweepState]
    exact ReachesPlus.trans
      (a_step_one t L r R hR)
      (ih (aStepState t r R).1 (aStepState t r R).2 (noLeadingR2_aStepState t r R hR))

theorem encL_replicate_t3_append (q : ℕ) (L : List TokL) :
    encL (List.replicate q .t3 ++ L) = (([3] : List (Fin 5)) ^ q) +> encL L := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [list_pow_succ, listblank_append_right_assoc]
    simp only [List.replicate_succ, List.cons_append, encL, WordRunStack.encWords_cons, wordL]
    exact congrArg ((3 : Fin 5) >> ·) ih

def countThrees : List TokL → ℕ
  | .t3 :: rest => countThrees rest + 1
  | _ => 0

def dropThrees : List TokL → List TokL
  | .t3 :: rest => dropThrees rest
  | rest => rest

theorem noLeadingT3_dropThrees : ∀ L : List TokL, NoLeadingT3 (dropThrees L)
  | [] => trivial
  | .t1 :: _ => trivial
  | .t2 :: _ => trivial
  | .t3 :: rest => noLeadingT3_dropThrees rest
  | .t4 :: _ => trivial

theorem encL_eq_threes_dropThrees : ∀ L : List TokL,
    encL L = (([3] : List (Fin 5)) ^ countThrees L) +> encL (dropThrees L)
  | [] => rfl
  | .t1 :: _ => rfl
  | .t2 :: _ => rfl
  | .t3 :: rest => by
      simp only [countThrees, dropThrees, encL, WordRunStack.encWords_cons, wordL]
      rw [list_pow_succ, listblank_append_right_assoc]
      exact congrArg ((3 : Fin 5) >> ·) (encL_eq_threes_dropThrees rest)
  | .t4 :: _ => rfl

theorem threes_merge (q : ℕ) (L' : List TokL) :
    (([3] : List (Fin 5)) ^ (q + 1)) +> ((3 : Fin 5) >> encL L') =
      (([3] : List (Fin 5)) ^ (q + 2 + countThrees L')) +> encL (dropThrees L') := by
  rw [encL_eq_threes_dropThrees L']
  change (([3] : List (Fin 5)) ^ (q + 1)) +>
      ((([3] : List (Fin 5)) ^ 1) +> ((([3] : List (Fin 5)) ^ countThrees L') +>
        encL (dropThrees L'))) = _
  rw [pow_append_pow, pow_append_pow]

theorem b_walk_left_3s (q : ℕ) (L R : ListBlank (Fin 5)) :
    ReachesStar target_tm
      (Cfg.headLeft 1 ((([3] : List (Fin 5)) ^ q) +> L) R)
      (Cfg.headLeft 1 L ((([2] : List (Fin 5)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => exact ReachesStar.refl _ _
  | succ q ih =>
    rw [list_pow_succ ([3] : List (Fin 5)) q, listblank_append_right_assoc]
    refine ReachesStar.head
      (step_headLeft_left (M := target_tm) (q := 1) (q' := 1) (a := 3) (b := 2) rfl _ R) ?_
    rw [list_pow_succ' ([2] : List (Fin 5)) q, listblank_append_right_assoc]
    exact ih ((2 : Fin 5) >> R)

theorem b_enter_3s (q : ℕ) (L R : ListBlank (Fin 5)) :
    (Cfg.headRight 1 ((([3] : List (Fin 5)) ^ q) +> L) ((3 : Fin 5) >> R)) [target_tm]⊢⁺
      (Cfg.headLeft 1 L ((([2] : List (Fin 5)) ^ (q + 1)) +> R)) := by
  refine ReachesPlus.head
    (step_headRight_left (M := target_tm) (q := 1) (q' := 1) (a := 3) (b := 2) rfl _ R) ?_
  rw [list_pow_succ' ([2] : List (Fin 5)) q, listblank_append_right_assoc]
  exact b_walk_left_3s q L ((2 : Fin 5) >> R)

theorem b_walk_right_2s (k : ℕ) (L R : ListBlank (Fin 5)) :
    ReachesStar target_tm
      (Cfg.headRight 1 L ((([2] : List (Fin 5)) ^ k) +> R))
      (Cfg.headRight 1 ((([3] : List (Fin 5)) ^ k) +> L) R) := by
  induction k generalizing L with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    rw [list_pow_succ ([2] : List (Fin 5)) k, listblank_append_right_assoc]
    refine ReachesStar.head
      (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 2) (b := 3) rfl L _) ?_
    rw [list_pow_succ' ([3] : List (Fin 5)) k, listblank_append_right_assoc]
    exact ih ((3 : Fin 5) >> L)

theorem b_left_undercut (R : ListBlank (Fin 5)) :
    (Cfg.headLeft 1 default R) [target_tm]⊢⁺
      (Cfg.headRight 1 (encL [.t1, .t4, .t3, .t1]) R) := by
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
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 0) (a := 0) (b :=
    0) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 3) (b :=
    1) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_left (M := target_tm) (q := 0) (q' := 0) (a := 1) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_default_right (M := target_tm) (q := 0) (q' := 1) (b :=
    1) rfl _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
    3) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
    2) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_left (M := target_tm) (q := 1) (q' := 0) (a := 0) (b :=
    0) rfl _ _) ?_
  refine ReachesStar.head (step_headLeft_right (M := target_tm) (q := 0) (q' := 0) (a := 2) (b :=
    4) rfl _ _) ?_
  refine ReachesStar.head (step_headRight_right (M := target_tm) (q := 0) (q' := 1) (a := 0) (b :=
    1) rfl _ _) ?_
  exact ReachesStar.refl _ _

theorem segmented_step_sound (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, q, L, R⟩
  cases m with
  | a_scan =>
    have hR : NoLeadingR2 R := h
    exact ⟨evalCfg (.b_scan, 0, [.t1],
        List.replicate (aSweepState L q R).1 .r2 ++ (aSweepState L q R).2),
      a_sweep_sound L q R hR,
      Or.inl ⟨(.b_scan, 0, [.t1],
        List.replicate (aSweepState L q R).1 .r2 ++ (aSweepState L q R).2), trivial, rfl⟩⟩
  | b_scan =>
    have hL : NoLeadingT3 L := h
    cases R with
    | nil =>
      refine ⟨evalCfg (.a_scan, 0, List.replicate q .t3 ++ L, []), ?_,
        Or.inl ⟨(.a_scan, 0, List.replicate q .t3 ++ L, []), trivial, rfl⟩⟩
      rw [evalCfg_b, evalCfg_a, encL_replicate_t3_append]
      have hstep := step_headRight_default_left (M := target_tm) (q := 1) (q' := 0) (b := 0) rfl
        ((([3] : List (Fin 5)) ^ q) +> encL L)
      rw [ListBlank.cons_zero_default] at hstep
      exact ReachesPlus.single hstep
    | cons r R' =>
      cases r with
      | r1 =>
        refine ⟨evalCfg (.b_scan, 0, .t2 :: (List.replicate q .t3 ++ L), R'), ?_,
          Or.inl ⟨(.b_scan, 0, .t2 :: (List.replicate q .t3 ++ L), R'), trivial, rfl⟩⟩
        rw [evalCfg_b, evalCfg_b]
        have h_enc : (([3] : List (Fin 5)) ^ 0) +> encL (.t2 :: (List.replicate q .t3 ++ L)) =
            (2 : Fin 5) >> ((([3] : List (Fin 5)) ^ q) +> encL L) := by
          change (2 : Fin 5) >> encL (List.replicate q .t3 ++ L) = _
          rw [encL_replicate_t3_append]
        rw [h_enc]
        exact ReachesPlus.single
          (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
            2) rfl _ (encR R'))
      | r2 =>
        refine ⟨evalCfg (.b_scan, q + 1, L, R'), ?_,
          Or.inl ⟨(.b_scan, q + 1, L, R'), hL, rfl⟩⟩
        rw [evalCfg_b, evalCfg_b, list_pow_succ ([3] : List (Fin 5)) q,
          listblank_append_right_assoc]
        exact ReachesPlus.single
          (step_headRight_right (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
            3) rfl _ (encR R'))
      | r3 =>
        have hwalk := b_enter_3s q (encL L) (encR R')
        cases L with
        | nil =>
          refine ⟨evalCfg (.b_scan, q + 1, [.t1, .t4, .t3, .t1], R'), ?_,
            Or.inl ⟨(.b_scan, q + 1, [.t1, .t4, .t3, .t1], R'), trivial, rfl⟩⟩
          rw [evalCfg_b, evalCfg_b]
          exact ReachesPlus.trans_star
            (ReachesPlus.trans hwalk (b_left_undercut _))
            (b_walk_right_2s (q + 1) (encL [.t1, .t4, .t3, .t1]) (encR R'))
        | cons t L' =>
          cases t with
          | t3 => exact False.elim hL
          | t1 =>
            refine ⟨evalCfg (.b_scan, q + 1, .t2 :: L', R'), ?_,
              Or.inl ⟨(.b_scan, q + 1, .t2 :: L', R'), trivial, rfl⟩⟩
            rw [evalCfg_b, evalCfg_b]
            have hturn : (Cfg.headLeft 1 (encL (.t1 :: L')) ((([2] : List (Fin 5)) ^ (q + 1)) +>
              encR R'))
                [target_tm]⊢⁺
                (Cfg.headRight 1 (encL (.t2 :: L')) ((([2] : List (Fin 5)) ^ (q + 1)) +>
                  encR R')) :=
              ReachesPlus.single
                (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 1) (b :=
                  2) rfl (encL L') _)
            exact ReachesPlus.trans_star
              (ReachesPlus.trans hwalk hturn)
              (b_walk_right_2s (q + 1) (encL (.t2 :: L')) (encR R'))
          | t2 =>
            refine ⟨evalCfg (.b_scan, q + 2 + countThrees L', dropThrees L', R'), ?_,
              Or.inl ⟨(.b_scan, q + 2 + countThrees L', dropThrees L', R'), noLeadingT3_dropThrees
                L', rfl⟩⟩
            rw [evalCfg_b, evalCfg_b, ← threes_merge q L']
            have hturn : (Cfg.headLeft 1 (encL (.t2 :: L')) ((([2] : List (Fin 5)) ^ (q + 1)) +>
              encR R'))
                [target_tm]⊢⁺
                (Cfg.headRight 1 ((3 : Fin 5) >> encL L') ((([2] : List (Fin 5)) ^ (q + 1)) +>
                  encR R')) :=
              ReachesPlus.single
                (step_headLeft_right (M := target_tm) (q := 1) (q' := 1) (a := 2) (b :=
                  3) rfl (encL L') _)
            exact ReachesPlus.trans_star
              (ReachesPlus.trans hwalk hturn)
              (b_walk_right_2s (q + 1) ((3 : Fin 5) >> encL L') (encR R'))
          | t4 =>
            refine ⟨Cfg.headLeft 1 (encL (.t4 :: L')) ((([2] : List (Fin 5)) ^ (q + 1)) +> encR R'),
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
    ⟨[.b_scan, .a_scan], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB2LA4RA1LA3LA_0LA2RB3RB2LBHHH
