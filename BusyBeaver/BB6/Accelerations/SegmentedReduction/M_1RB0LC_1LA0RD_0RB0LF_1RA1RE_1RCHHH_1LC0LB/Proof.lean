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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.SolutionPart2
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.SolutionPart3

/-!
# Busy Beaver Machine `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.WordRunStack`, `BusyBeaver.RunWin`
and defines `target_tm` for `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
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

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

theorem target_tm_eq_tm487 : target_tm = tm487 := by
  funext q a
  match q, a with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ => rfl

inductive SegMode where
  | mC0
  | mC1
  | mG1
  | mG101
  deriving DecidableEq

structure SegState where
  mode : SegMode
  body : List (Fin 2)
  deriving DecidableEq

def modeOf (s : SegState) : SegMode := s.mode

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .mC0 | .mC1 => [.finWord [s.body], .gadget [1]]
  | .mG1 | .mG101 => []

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .mC0 | .mC1 => []
  | .mG1 | .mG101 => [.finWord [s.body]]

def ValidSeg (s : SegState) : Prop :=
  match s.mode with
  | .mC0 => ValidMC (0 :: s.body)
  | .mC1 => ValidMC (1 :: s.body)
  | .mG1 => Inv18 (.B, [], s.body) ∧ InvR (.B, [], s.body)
  | .mG101 => Inv18 (.B, [1, 0], s.body) ∧ InvR (.B, [1, 0], s.body)

def evalCfg155 (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mC0 => evalMC (0 :: s.body)
  | .mC1 => evalMC (1 :: s.body)
  | .mG1 => evalTracked18 (.B, [], s.body)
  | .mG101 => evalTracked18 (.B, [1, 0], s.body)

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  Counter.conjCfg sigma155To487 false (evalCfg155 s)

theorem evalCfg_mC0 (body : List (Fin 2)) :
    evalCfg ⟨.mC0, body⟩ =
      (applyView (.id [1, 0]) (evalSegmentedHalf (segsL ⟨.mC0, body⟩))) <{{1}}
        (applyView (.id []) (evalSegmentedHalf (segsR ⟨.mC0, body⟩))) := by
  have hev : evalSegmentedHalf (segsL ⟨.mC0, body⟩) = (body ++ [1]) +> default := by
    rw [evalSegmentedHalf_eq_append]
    simp [segsL, evalSegmentedList, evalSegRegion]
  rw [hev]
  simp [evalCfg, evalCfg155, evalMC, evalTracked18, mode18State, segsR, evalSegmentedHalf,
    applyView, ListBlank.append, Counter.conjCfg, Counter.mirrorTape, sigma155To487]

theorem evalCfg_mC1 (body : List (Fin 2)) :
    evalCfg ⟨.mC1, body⟩ =
      (applyView (.id [1, 1]) (evalSegmentedHalf (segsL ⟨.mC1, body⟩))) <{{1}}
        (applyView (.id []) (evalSegmentedHalf (segsR ⟨.mC1, body⟩))) := by
  have hev : evalSegmentedHalf (segsL ⟨.mC1, body⟩) = (body ++ [1]) +> default := by
    rw [evalSegmentedHalf_eq_append]
    simp [segsL, evalSegmentedList, evalSegRegion]
  rw [hev]
  simp [evalCfg, evalCfg155, evalMC, evalTracked18, mode18State, segsR, evalSegmentedHalf,
    applyView, ListBlank.append, Counter.conjCfg, Counter.mirrorTape, sigma155To487]

theorem evalCfg_mG1 (body : List (Fin 2)) :
    evalCfg ⟨.mG1, body⟩ =
      (applyView (.id [1, 1]) (evalSegmentedHalf (segsL ⟨.mG1, body⟩))) <{{2}}
        (applyView (.id []) (evalSegmentedHalf (segsR ⟨.mG1, body⟩))) := by
  have hev : evalSegmentedHalf (segsR ⟨.mG1, body⟩) = body +> default := by
    rw [evalSegmentedHalf_eq_append]
    simp [segsR, evalSegmentedList, evalSegRegion]
  rw [hev]
  simp [evalCfg, evalCfg155, evalTracked18, mode18State, segsL, evalSegmentedHalf,
    applyView, ListBlank.append, Counter.conjCfg, Counter.mirrorTape, sigma155To487]

theorem evalCfg_mG101 (body : List (Fin 2)) :
    evalCfg ⟨.mG101, body⟩ =
      (applyView (.id [1, 1, 0, 1]) (evalSegmentedHalf (segsL ⟨.mG101, body⟩))) <{{2}}
        (applyView (.id []) (evalSegmentedHalf (segsR ⟨.mG101, body⟩))) := by
  have hev : evalSegmentedHalf (segsR ⟨.mG101, body⟩) = body +> default := by
    rw [evalSegmentedHalf_eq_append]
    simp [segsR, evalSegmentedList, evalSegRegion]
  rw [hev]
  simp [evalCfg, evalCfg155, evalTracked18, mode18State, segsL, evalSegmentedHalf,
    applyView, ListBlank.append, Counter.conjCfg, Counter.mirrorTape, sigma155To487]

/-- Dynamic `List`-inducting multi-step reachability over an explicit `SRS18` trace. -/
theorem trace18_reachesStar :
    ∀ (tr : List Cfg18) (c : Cfg18),
      (match tr with
       | [] => True
       | c₁ :: _ => ∃ n, step18 c = some (n, c₁)) →
      (∀ i (hi : i + 1 < tr.length),
        ∃ n, step18 (tr[i]'(by omega)) = some (n, tr[i + 1]'hi)) →
      ReachesStar target_tm
        (Counter.conjCfg sigma155To487 false (evalTracked18 c))
        (Counter.conjCfg sigma155To487 false (evalTracked18 (tr.getLastD c)))
  | [], c, _, _ => ReachesStar.refl target_tm (Counter.conjCfg sigma155To487 false (evalTracked18 c))
  | c₁ :: rest, c, hfirst, hchain => by
    obtain ⟨n, hn⟩ := hfirst
    have hstep : ReachesIn target_tm n
        (Counter.conjCfg sigma155To487 false (evalTracked18 c))
        (Counter.conjCfg sigma155To487 false (evalTracked18 c₁)) := by
      rw [target_tm_eq_tm487]
      exact reachesIn_conj_of_tableIso tableIso_155_to_487 (step18_sound hn).2
    have hrest : ReachesStar target_tm
        (Counter.conjCfg sigma155To487 false (evalTracked18 c₁))
        (Counter.conjCfg sigma155To487 false (evalTracked18 (rest.getLastD c₁))) := by
      apply trace18_reachesStar rest c₁
      · cases rest with
        | nil => trivial
        | cons c₂ _ => exact hchain 0 (by simp)
      · intro i hi
        exact hchain (i + 1) (by simpa using Nat.succ_lt_succ hi)
    obtain ⟨n2, h2⟩ := hrest
    cases rest with
    | nil => exact ⟨n, hstep⟩
    | cons c₂ tail =>
      have hlast : (c₁ :: c₂ :: tail).getLastD c = (c₂ :: tail).getLastD c₁ := rfl
      rw [hlast]
      exact ⟨n + n2, ReachesIn.trans hstep h2⟩

theorem stepINT16_to_step18 {c c' : Cfg18} (h : stepINT16 c = some c') :
    ∃ n, step18 c = some (n, c') := by
  rcases c with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [0], r => simp [stepINT16] at h; subst h; exact ⟨22, rfl⟩
    | [1], 0 :: r => simp [stepINT16] at h; subst h; exact ⟨13, rfl⟩
    | [1], 1 :: r => simp [stepINT16] at h; subst h; exact ⟨5, rfl⟩
    | [1, 0, 1], r => simp [stepINT16] at h; subst h; exact ⟨10, rfl⟩
    | 0 :: 0 :: _, r => simp [stepINT16] at h; subst h; exact ⟨3, rfl⟩
    | 0 :: 1 :: _, r => simp [stepINT16] at h; subst h; exact ⟨2, rfl⟩
    | 1 :: 1 :: _, r => simp [stepINT16] at h; subst h; exact ⟨2, rfl⟩
    | 1 :: 0 :: 0 :: _, r => simp [stepINT16] at h; subst h; exact ⟨4, rfl⟩
    | 1 :: 0 :: 1 :: 0 :: _, r => simp [stepINT16] at h; subst h; exact ⟨7, rfl⟩
    | 1 :: 0 :: 1 :: 1 :: _, r => simp [stepINT16] at h; subst h; exact ⟨4, rfl⟩
    | [], _ | [1], [] | [1, 0], _ => simp [stepINT16] at h
  | C =>
    match r with
    | 0 :: 1 :: _ => simp [stepINT16] at h; subst h; exact ⟨3, rfl⟩
    | 0 :: 0 :: 0 :: _ => simp [stepINT16] at h; subst h; exact ⟨5, rfl⟩
    | 0 :: 0 :: 1 :: _ => simp [stepINT16] at h; subst h; exact ⟨3, rfl⟩
    | 1 :: 0 :: 1 :: _ => simp [stepINT16] at h; subst h; exact ⟨3, rfl⟩
    | 1 :: 0 :: 0 :: 0 :: _ => simp [stepINT16] at h; subst h; exact ⟨6, rfl⟩
    | 1 :: 0 :: 0 :: 1 :: _ => simp [stepINT16] at h; subst h; exact ⟨4, rfl⟩
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ => simp [stepINT16] at h

theorem iterINT16_exit_witness : ∀ (k : ℕ) (c₀ : Cfg18),
    (iterINT16 k c₀).isNone = true →
    ∃ m : ℕ, ∃ cf : Cfg18, iterINT16 m c₀ = some cf ∧ stepINT16 cf = none
  | 0, c₀, h => by simp [iterINT16] at h
  | k + 1, c₀, h => by
    cases hs : stepINT16 c₀ with
    | none => exact ⟨0, c₀, rfl, hs⟩
    | some c₁ =>
      have h' : (iterINT16 k c₁).isNone = true := by simpa [iterINT16, hs] using h
      obtain ⟨m, cf, hiter, hnone⟩ := iterINT16_exit_witness k c₁ h'
      exact ⟨m + 1, cf, by simp [iterINT16, hs, hiter], hnone⟩

/-- Explicit `INT16` trace produced by running `m` steps from `c`. -/
def iterINT16Trace : ℕ → Cfg18 → List Cfg18
  | 0, _ => []
  | m + 1, c =>
    match stepINT16 c with
    | none => []
    | some c₁ => c₁ :: iterINT16Trace m c₁

theorem trace18_cons_step {c cm c' : Cfg18} {tr : List Cfg18} {n : ℕ}
    (hn : step18 c = some (n, cm))
    (hfirst' : match tr with | [] => True | c₁ :: _ => ∃ k, step18 cm = some (k, c₁))
    (hlast : tr.getLastD cm = c')
    (hchain' : ∀ i (hi : i + 1 < tr.length),
      ∃ k, step18 (tr[i]'(Nat.lt_of_succ_lt hi)) = some (k, tr[i + 1]'hi)) :
    (cm :: tr).getLastD c = c' ∧
    (∃ k, step18 c = some (k, cm)) ∧
    (∀ i (hi : i + 1 < (cm :: tr).length),
      ∃ k, step18 ((cm :: tr)[i]'(Nat.lt_of_succ_lt hi)) = some (k, (cm :: tr)[i + 1]'hi)) := by
  cases tr with
  | nil => exact ⟨hlast, ⟨n, hn⟩, fun _ hi => by simp at hi⟩
  | cons c₂ tail =>
    refine ⟨?_, ⟨n, hn⟩, ?_⟩
    · simpa [List.getLastD, List.getLast?_eq_some_getLast (List.cons_ne_nil c₂ tail)] using hlast
    · intro i hi
      cases i with
      | zero => exact hfirst'
      | succ j => exact hchain' j (Nat.lt_of_succ_lt_succ hi)

theorem iterINT16_preserve_and_trace : ∀ (m : ℕ) (c c' : Cfg18),
    iterINT16 m c = some c' → Inv18 c → InvR c →
    Inv18 c' ∧ InvR c' ∧
    (iterINT16Trace m c).getLastD c = c' ∧
    (match iterINT16Trace m c with
     | [] => True
     | c₁ :: _ => ∃ n, step18 c = some (n, c₁)) ∧
    (∀ i (hi : i + 1 < (iterINT16Trace m c).length),
      ∃ n, step18 ((iterINT16Trace m c)[i]'(Nat.lt_of_succ_lt hi)) =
        some (n, (iterINT16Trace m c)[i + 1]'hi))
  | 0, c, c', h, h18, hR => by
    simp only [iterINT16, Option.some.injEq] at h
    subst h
    exact ⟨h18, hR, rfl, trivial, fun _ hi => by simp [iterINT16Trace] at hi⟩
  | m + 1, c, c', h, h18, hR => by
    simp only [iterINT16] at h
    cases hs : stepINT16 c with
    | none => rw [hs] at h; cases h
    | some cm =>
      rw [hs, Option.bind_some] at h
      obtain ⟨n, hn⟩ := stepINT16_to_step18 hs
      have h18' := inv18_step18 hn h18
      have hR' := invR_step18 hn hR
      obtain ⟨hf18, hfR, hlast, hfirst', hchain'⟩ :=
        iterINT16_preserve_and_trace m cm c' h h18' hR'
      simp only [iterINT16Trace, hs]
      exact ⟨hf18, hfR, trace18_cons_step hn hfirst' hlast hchain'⟩

theorem stepINT16_none_cases {cf : Cfg18} (hnone : stepINT16 cf = none) :
    (∃ r, cf = (.B, [], r)) ∨ (∃ r, cf = (.B, [1, 0], r)) ∨ step18 cf = none := by
  rcases cf with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [], r => exact Or.inl ⟨r, rfl⟩
    | [1, 0], r => exact Or.inr (Or.inl ⟨r, rfl⟩)
    | [1], [] => exact Or.inr (Or.inr rfl)
    | [0], _ | [1], 0 :: _ | [1], 1 :: _ | [1, 0, 1], _
    | 0 :: 0 :: _, _ | 0 :: 1 :: _, _ | 1 :: 1 :: _, _ | 1 :: 0 :: 0 :: _, _
    | 1 :: 0 :: 1 :: 0 :: _, _ | 1 :: 0 :: 1 :: 1 :: _, _ =>
      simp [stepINT16] at hnone
  | C =>
    match r with
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      exact Or.inr (Or.inr rfl)
    | 0 :: 1 :: _ | 0 :: 0 :: 0 :: _ | 0 :: 0 :: 1 :: _ | 1 :: 0 :: 1 :: _
    | 1 :: 0 :: 0 :: 0 :: _ | 1 :: 0 :: 0 :: 1 :: _ =>
      simp [stepINT16] at hnone

theorem segsL_nowhereDense : IsTrulyNowhereDenseHalf ValidSeg segsL := by
  intro _ _ n
  let M : ℕ := 3 * n + 14
  let ext : List (Fin 2) := List.replicate M (0 : Fin 2) ++ [1]
  refine ⟨ext, by simp [ext], ?_⟩
  have hnil_contra : ∀ s' : SegState, segsL s' = [] →
      (∀ j (hj : j < ext.length), (evalSegmentedHalf (segsL s')).nth (n + j) = ext[j]) → False := by
    intro s' hnil hm
    have h0 : (evalSegmentedHalf (segsL s')).nth (n + M) = 0 := by
      rw [hnil]
      exact nth_append_default_of_ge [] (n + M) (Nat.zero_le (n + M))
    have hge : (List.replicate M (0 : Fin 2)).length ≤ M := by simp
    have h1 : (evalSegmentedHalf (segsL s')).nth (n + M) = 1 := by
      simpa [ext, List.getElem_append_right hge] using hm M (by simp [ext])
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hmc_contra : ∀ (s' : SegState) (b : Fin 2),
      segsL s' = [.finWord [s'.body], .gadget [1]] → ValidMC (b :: s'.body) →
      (∀ j (hj : j < ext.length), (evalSegmentedHalf (segsL s')).nth (n + j) = ext[j]) → False := by
    intro s' b hsegs hmc hm
    have hev' : evalSegmentedHalf (segsL s') = (s'.body ++ [1]) +> default := by
      rw [hsegs, evalSegmentedHalf_eq_append]
      simp [evalSegmentedList, evalSegRegion]
    have h1_nth : ((s'.body ++ [1]) +> (default : ListBlank (Fin 2))).nth (n + M) = 1 := by
      rw [← hev']
      have hge : (List.replicate M (0 : Fin 2)).length ≤ M := by simp
      simpa [ext, List.getElem_append_right hge] using hm M (by simp [ext])
    have hlen_lt : n + M < (s'.body ++ [1]).length := by
      rcases Nat.lt_or_ge (n + M) (s'.body ++ [1]).length with hlt | hge
      · exact hlt
      · have h0 := nth_append_default_of_ge (s'.body ++ [1]) (n + M) hge
        rw [h0] at h1_nth
        exact absurd h1_nth (by decide)
    have hbody_len : n + M ≤ s'.body.length := by
      simp only [List.length_append, List.length_singleton] at hlen_lt
      omega
    have hbody_ok : PrefixOkWL 11 s'.body := by
      unfold ValidMC at hmc
      simp only [PrefixOkWL] at hmc
      have h1 := hmC_le_eight (ctxL2 (b :: s'.body))
      have h2 := wlWeight_le_three b (ctxL2 s'.body).1 (ctxL2 s'.body).2
      exact prefixOkWL_mono s'.body _ 11 (by omega) hmc.2
    have hdrop := prefixOkWL_drop n 11 s'.body hbody_ok
    have hdrop_len : (3 * n + 12) + 2 ≤ (s'.body.drop n).length := by
      rw [List.length_drop]; dsimp only [M] at hbody_len; omega
    have hle : ((3 * n + 12 : ℕ) : ℤ) ≤ 11 + 3 * (n : ℤ) := by
      apply prefixOkWL_zero_run (3 * n + 12) (11 + 3 * (n : ℤ)) (s'.body.drop n)
        hdrop_len _ hdrop
      intro j hj
      have hnj : n + j < s'.body.length := by dsimp only [M] at hbody_len; omega
      have hnj_app : n + j < (s'.body ++ [1]).length := by simp; omega
      have hget_drop : (s'.body.drop n)[j]'(by omega) = s'.body[n + j]'hnj := List.getElem_drop
      rw [hget_drop]
      have hget_app : s'.body[n + j]'hnj = (s'.body ++ [1])[n + j]'hnj_app :=
        (List.getElem_append_left hnj).symm
      rw [hget_app]
      have hnth : ((s'.body ++ [1]) +> (default : ListBlank (Fin 2))).nth (n + j) =
          (s'.body ++ [1])[n + j]'hnj_app := by
        rw [WordRunStack.nth_append_of_lt (s'.body ++ [1]) default (n + j) hnj_app,
          List.getD_eq_getElem (s'.body ++ [1]) default hnj_app]
      rw [← hnth, ← hev']
      have hmj := hm j (by simp [ext, M]; omega)
      rw [hmj]
      simp [ext, List.getElem_append_left (by simp [M]; omega :
        j < (List.replicate M (0 : Fin 2)).length)]
    omega
  intro s' hv' ⟨_, hmatch⟩
  rcases s' with ⟨mode, body⟩
  cases mode with
  | mG1 => exact hnil_contra ⟨.mG1, body⟩ rfl hmatch
  | mG101 => exact hnil_contra ⟨.mG101, body⟩ rfl hmatch
  | mC0 => exact hmc_contra ⟨.mC0, body⟩ 0 rfl hv' hmatch
  | mC1 => exact hmc_contra ⟨.mC1, body⟩ 1 rfl hv' hmatch

theorem segsR_nowhereDense : IsTrulyNowhereDenseHalf ValidSeg segsR := by
  apply isTrulyNowhereDenseHalf_of_prefixOkWR ValidSeg segsR
  intro s hv
  rcases s with ⟨mode, body⟩
  cases mode with
  | mC0 | mC1 => exact Or.inl rfl
  | mG1 =>
    refine Or.inr ⟨body, ?_, prefixOkWR_one_of_invR_G1 hv.2⟩
    simp [segsR, evalSegmentedList, evalSegRegion]
  | mG101 =>
    refine Or.inr ⟨body, ?_, prefixOkWR_one_of_invR_G101 hv.2⟩
    simp [segsR, evalSegmentedList, evalSegRegion]

theorem init_reaches_segmented_system :
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  refine ⟨⟨.mC1, [1, 1, 0]⟩, validMC_const_1110, ?_⟩
  rw [target_tm_eq_tm487, init_487_in_155]
  exact reachesPlus_conj_of_tableIso tableIso_155_to_487 init_487_in_155_reaches_mC

theorem step155_sound_4mode (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ Counter.conjCfg sigma155To487 false cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg155 s') ∨ (step tm155 cfg').isNone) := by
  have hfirst : ∃ c₁ : Cfg18, Inv18 c₁ ∧ InvR c₁ ∧
      ReachesPlus tm155 (evalCfg155 s) (evalTracked18 c₁) := by
    rcases s with ⟨mode, body⟩
    cases mode with
    | mC0 =>
      exact ⟨(.B, 0 :: 0 :: body, [0, 1]),
        inv18_of_validMC_entry (0 :: body) hv,
        invR_of_mC_entry (0 :: body),
        mC_entry_reachesPlus (0 :: body)⟩
    | mC1 =>
      exact ⟨(.B, 0 :: 1 :: body, [0, 1]),
        inv18_of_validMC_entry (1 :: body) hv,
        invR_of_mC_entry (1 :: body),
        mC_entry_reachesPlus (1 :: body)⟩
    | mG1 =>
      have hs : step18 (.B, [], body) = some (4, (.C, [], 0 :: 0 :: body)) := rfl
      exact ⟨(.C, [], 0 :: 0 :: body),
        inv18_step18 hs hv.1,
        invR_step18 hs hv.2,
        ⟨4, by decide, (step18_sound hs).2⟩⟩
    | mG101 =>
      have hs : step18 (.B, [1, 0], body) = some (7, (.C, [], 1 :: 0 :: 0 :: body)) := rfl
      exact ⟨(.C, [], 1 :: 0 :: 0 :: body),
        inv18_step18 hs hv.1,
        invR_step18 hs hv.2,
        ⟨7, by decide, (step18_sound hs).2⟩⟩
  obtain ⟨c₁, h18_1, hR_1, n1, hn1, hr1⟩ := hfirst
  obtain ⟨k, hk⟩ := termINT16 c₁
  obtain ⟨m, cf, hiter, hnone16⟩ := iterINT16_exit_witness k c₁ hk
  obtain ⟨h18_f, hR_f, hlast, hfirst', hchain'⟩ :=
    iterINT16_preserve_and_trace m c₁ cf hiter h18_1 hR_1
  have hr1' : ReachesIn target_tm n1 (evalCfg s)
      (Counter.conjCfg sigma155To487 false (evalTracked18 c₁)) := by
    rw [target_tm_eq_tm487]
    exact reachesIn_conj_of_tableIso tableIso_155_to_487 hr1
  have hreach2 : ReachesStar target_tm
      (Counter.conjCfg sigma155To487 false (evalTracked18 c₁))
      (Counter.conjCfg sigma155To487 false (evalTracked18 cf)) := by
    rw [← hlast]
    exact trace18_reachesStar (iterINT16Trace m c₁) c₁ hfirst' hchain'
  obtain ⟨n2, hr2⟩ := hreach2
  have hreach : ReachesPlus target_tm (evalCfg s)
      (Counter.conjCfg sigma155To487 false (evalTracked18 cf)) :=
    ⟨n1 + n2, by omega, ReachesIn.trans hr1' hr2⟩
  have hlift : ∀ {c₂ : Cfg (Fin 2) (Fin 6)},
      ReachesPlus tm155 (evalTracked18 cf) c₂ →
      ReachesPlus target_tm (evalCfg s) (Counter.conjCfg sigma155To487 false c₂) := by
    intro c₂ hp
    rw [target_tm_eq_tm487] at hreach ⊢
    exact ReachesPlus.trans hreach (reachesPlus_conj_of_tableIso tableIso_155_to_487 hp)
  have h155_exit : ∃ cfg',
      (cfg' = evalTracked18 cf ∨ ReachesPlus tm155 (evalTracked18 cf) cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg155 s') ∨ (step tm155 cfg').isNone) := by
    rcases stepINT16_none_cases hnone16 with ⟨rf, rfl⟩ | ⟨rf, rfl⟩ | hnone18
    · exact ⟨evalTracked18 (.B, [], rf), Or.inl rfl, Or.inl ⟨⟨.mG1, rf⟩, ⟨h18_f, hR_f⟩, rfl⟩⟩
    · exact ⟨evalTracked18 (.B, [1, 0], rf), Or.inl rfl, Or.inl ⟨⟨.mG101, rf⟩, ⟨h18_f, hR_f⟩, rfl⟩⟩
    · rcases step18_none_cases hnone18 with rfl | ⟨lf, h0 | h10 | h20⟩ | ⟨lf, h11 | h12 | h13⟩ | ⟨lf, rf, rfl⟩
      · exact ⟨evalMC [1], Or.inr exit_B1_nil_reachesPlus,
          Or.inl ⟨⟨.mC1, []⟩, validMC_const_1, rfl⟩⟩
      · subst h0
        have hvm := validMC_of_inv18_exit0 lf (Or.inl rfl) h18_f
        cases lf with
        | nil =>
          exact ⟨evalMC [1, 1, 0], Or.inr mC_nil_reachesPlus_110,
            Or.inl ⟨⟨.mC1, [1, 0]⟩, validMC_const_110, rfl⟩⟩
        | cons b body' =>
          match b with
          | ⟨0, _⟩ => exact ⟨evalMC (0 :: body'), Or.inl rfl, Or.inl ⟨⟨.mC0, body'⟩, hvm, rfl⟩⟩
          | ⟨1, _⟩ => exact ⟨evalMC (1 :: body'), Or.inl rfl, Or.inl ⟨⟨.mC1, body'⟩, hvm, rfl⟩⟩
      · subst h10
        have hvm := validMC_of_inv18_exit0 lf (Or.inr (Or.inl rfl)) h18_f
        have heq : evalTracked18 (.C, lf, [0]) = evalMC lf := by
          unfold evalMC evalTracked18; rw [listBlank_append_zero_default]; rfl
        cases lf with
        | nil =>
          exact ⟨evalMC [1, 1, 0], Or.inr (heq ▸ mC_nil_reachesPlus_110),
            Or.inl ⟨⟨.mC1, [1, 0]⟩, validMC_const_110, rfl⟩⟩
        | cons b body' =>
          match b with
          | ⟨0, _⟩ => exact ⟨evalMC (0 :: body'), Or.inl heq.symm, Or.inl ⟨⟨.mC0, body'⟩, hvm, rfl⟩⟩
          | ⟨1, _⟩ => exact ⟨evalMC (1 :: body'), Or.inl heq.symm, Or.inl ⟨⟨.mC1, body'⟩, hvm, rfl⟩⟩
      · subst h20
        have hvm := validMC_of_inv18_exit0 lf (Or.inr (Or.inr rfl)) h18_f
        have heq : evalTracked18 (.C, lf, [0, 0]) = evalMC lf := by
          unfold evalMC evalTracked18; rw [listBlank_append_zero_zero_default]; rfl
        cases lf with
        | nil =>
          exact ⟨evalMC [1, 1, 0], Or.inr (heq ▸ mC_nil_reachesPlus_110),
            Or.inl ⟨⟨.mC1, [1, 0]⟩, validMC_const_110, rfl⟩⟩
        | cons b body' =>
          match b with
          | ⟨0, _⟩ => exact ⟨evalMC (0 :: body'), Or.inl heq.symm, Or.inl ⟨⟨.mC0, body'⟩, hvm, rfl⟩⟩
          | ⟨1, _⟩ => exact ⟨evalMC (1 :: body'), Or.inl heq.symm, Or.inl ⟨⟨.mC1, body'⟩, hvm, rfl⟩⟩
      · subst h11
        have hvm := validMC_of_inv18_exit1 lf (Or.inl rfl) h18_f
        exact ⟨evalMC (1 :: 1 :: 1 :: 0 :: lf), Or.inr (exit_C1_reachesPlus lf),
          Or.inl ⟨⟨.mC1, 1 :: 1 :: 0 :: lf⟩, hvm, rfl⟩⟩
      · subst h12
        have hvm := validMC_of_inv18_exit1 lf (Or.inr (Or.inl rfl)) h18_f
        have heq : evalTracked18 (.C, lf, [1, 0]) = evalTracked18 (.C, lf, [1]) := by
          unfold evalTracked18; rw [listBlank_append_10_default]
        exact ⟨evalMC (1 :: 1 :: 1 :: 0 :: lf), Or.inr (heq ▸ exit_C1_reachesPlus lf),
          Or.inl ⟨⟨.mC1, 1 :: 1 :: 0 :: lf⟩, hvm, rfl⟩⟩
      · subst h13
        have hvm := validMC_of_inv18_exit1 lf (Or.inr (Or.inr rfl)) h18_f
        have heq : evalTracked18 (.C, lf, [1, 0, 0]) = evalTracked18 (.C, lf, [1]) := by
          unfold evalTracked18; rw [listBlank_append_100_default]
        exact ⟨evalMC (1 :: 1 :: 1 :: 0 :: lf), Or.inr (heq ▸ exit_C1_reachesPlus lf),
          Or.inl ⟨⟨.mC1, 1 :: 1 :: 0 :: lf⟩, hvm, rfl⟩⟩
      · obtain ⟨c_halt, hhalt_reach, hhalt_none⟩ := step18_C11_halts lf rf
        exact ⟨c_halt, Or.inr hhalt_reach, Or.inr hhalt_none⟩
  obtain ⟨cfg', hstep_or_eq, hcase⟩ := h155_exit
  rcases hstep_or_eq with rfl | hp
  · exact ⟨evalTracked18 cf, hreach, hcase⟩
  · exact ⟨cfg', hlift hp, hcase⟩

theorem segmented_step_sound (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hreach, hcase⟩ := step155_sound_4mode s hv
  refine ⟨Counter.conjCfg sigma155To487 false cfg', hreach, ?_⟩
  rcases hcase with ⟨s', hv', rfl⟩ | hnone
  · exact Or.inl ⟨s', hv', rfl⟩
  · rw [target_tm_eq_tm487]
    exact Or.inr ((step_isNone_conj_of_tableIso tableIso_155_to_487 cfg').trans hnone)

theorem segs_len_le_three :
    ∀ s, ValidSeg s → (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  intro s _
  rcases s with ⟨mode, body⟩
  cases mode <;> simp [segsL, segsR]

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mC0 =>
    refine ⟨1, .id [1, 0], .id [], by decide, by decide, ?_⟩
    intro s _ hm
    rcases s with ⟨mode, body⟩
    have hmode : mode = .mC0 := hm
    subst hmode
    right; left
    exact evalCfg_mC0 body
  | mC1 =>
    refine ⟨1, .id [1, 1], .id [], by decide, by decide, ?_⟩
    intro s _ hm
    rcases s with ⟨mode, body⟩
    have hmode : mode = .mC1 := hm
    subst hmode
    right; left
    exact evalCfg_mC1 body
  | mG1 =>
    refine ⟨2, .id [1, 1], .id [], by decide, by decide, ?_⟩
    intro s _ hm
    rcases s with ⟨mode, body⟩
    have hmode : mode = .mG1 := hm
    subst hmode
    right; left
    exact evalCfg_mG1 body
  | mG101 =>
    refine ⟨2, .id [1, 1, 0, 1], .id [], by decide, by decide, ?_⟩
    intro s _ hm
    rcases s with ⟨mode, body⟩
    have hmode : mode = .mG101 := hm
    subst hmode
    right; left
    exact evalCfg_mG101 body

theorem segmented_system_closed :
    ∀ s, ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR evalCfg
    ⟨[.mC0, .mC1, .mG1, .mG101], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhereDense.toIsNowhereDenseHalf)
    (Or.inl segsL_nowhereDense.toIsNowhereDenseHalf)
    (Or.inl segsR_nowhereDense.toIsNowhereDenseHalf)
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB
