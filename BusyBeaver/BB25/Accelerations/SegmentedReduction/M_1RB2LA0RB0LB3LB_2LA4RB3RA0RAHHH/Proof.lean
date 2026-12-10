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
# Busy Beaver Machine `1RB2LA0RB0LB3LB_2LA4RB3RA0RA---` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2LA0RB0LB3LB_2LA4RB3RA0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LA0RB0LB3LB_2LA4RB3RA0RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2LA0RB0LB3LB_2LA4RB3RA0RA---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 0, 2 => some (some 1, Stmt.write 0 Dir.right)
  | 0, 3 => some (some 1, Stmt.write 0 Dir.left)
  | 0, 4 => some (some 1, Stmt.write 3 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 4 Dir.right)
  | 1, 2 => some (some 0, Stmt.write 3 Dir.right)
  | 1, 3 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#16 (1RB2LA0RB0LB3LB_2LA4RB3RA0RA---,
  m_1rb2la0rb0lb3lb_2la4rb3ra0rahhh)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape tokens over `{0, 1, 3, 4}` (`2` never appears on `L`). -/
inductive LTok where
  | s0
  | s1
  | s3
  | s4
  | wL
deriving DecidableEq, Repr

/-- Right half-tape tokens over `{0, 2, 3}` (`1` and `4` never appear on `R`). -/
inductive RTok where
  | s0
  | s2
  | s3
deriving DecidableEq, Repr

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, zDh5]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      ListBlank.cons_zero_default, zDh5, zDt5])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

def lTokWord : LTok → List (Fin 5)
  | .s0 => [0]
  | .s1 => [1]
  | .s3 => [3]
  | .s4 => [4]
  | .wL => [0, 3, 1, 3, 1, 3]

def rTokSym : RTok → Fin 5
  | .s0 => 0
  | .s2 => 2
  | .s3 => 3

def rTokWord (t : RTok) : List (Fin 5) := [rTokSym t]

def prepend022 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => ([0, 2, 2] : List (Fin 5)) +> prepend022 k t

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokWord t +> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokSym t >> encR ts

def push022R : ℕ → List RTok → List RTok
  | 0, R => R
  | k + 1, R => .s0 :: .s2 :: .s2 :: push022R k R

theorem encR_push022R : ∀ (k : ℕ) (R : List RTok),
    encR (push022R k R) = prepend022 k (encR R)
  | 0, _ => rfl
  | k + 1, R => by
    change ListBlank.cons 0 (ListBlank.cons 2 (ListBlank.cons 2 (encR (push022R k R)))) =
      ([0, 2, 2] : List (Fin 5)) +> prepend022 k (encR R)
    rw [encR_push022R k R]
    rfl

def pushZeroL : List LTok → List LTok
  | [] => []
  | .s3 :: .s1 :: .s3 :: .s1 :: .s3 :: rest => .wL :: rest
  | L => .s0 :: L

theorem encL_pushZeroL (L : List LTok) :
    encL (pushZeroL L) = (0 : Fin 5) >> encL L := by
  unfold pushZeroL
  split
  · exact ListBlank.cons_zero_default.symm
  · rfl
  · rfl

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Structural validity predicate excluding immediate halting `(lB, _, .s4 :: _, _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ lTail : List LTok, ¬ (s.1 = .lB ∧ s.2.2.1 = .s4 :: lTail)

/-- Left half-tape `{0, 1, 3, 4}` `.finWord` with coalesced `wL = [0, 3, 1, 3, 1, 3]`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.1.map lTokWord)]

/-- Two-region right half-tape: leading `[0, 2, 2]^k` register `.reg [0, 2, 2] k` + `{0, 2, 3}`
  `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [0, 2, 2] s.2.1, .finWord (s.2.2.2.map rTokWord)]

theorem z022_pow_append (n : ℕ) (t : zB) :
    (([0, 2, 2] : List (Fin 5)) ^ n) +> t = prepend022 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([0, 2, 2] : List (Fin 5)) ++ (([0, 2, 2] : List (Fin 5)) ^ k)) +> t =
      ([0, 2, 2] : List (Fin 5)) +> prepend022 k t
    rw [WordRunStack.append_assoc_blank, ih]

theorem evalSegmentedHalf_lTok :
    ∀ L : List LTok, evalSegmentedHalf [.finWord (L.map lTokWord)] = encL L
  | [] => by simp [encL, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_lTok rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion]
    simp only [evalSegmentedHalf] at ih
    rw [WordRunStack.append_assoc_blank, ih]
    rfl

theorem evalSegmentedHalf_rTok :
    ∀ R : List RTok, evalSegmentedHalf [.finWord (R.map rTokWord)] = encR R
  | [] => by simp [encR, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_rTok rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion, rTokWord]
    simp only [evalSegmentedHalf] at ih
    rw [WordRunStack.append_assoc_blank, ih]
    rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.2.1 := by
  rcases s with ⟨_, _, L, _⟩
  exact evalSegmentedHalf_lTok L

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prepend022 s.2.1 (encR s.2.2.2) := by
  rcases s with ⟨_, k, _, R⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([0, 2, 2] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (R.map rTokWord)] = _
  rw [evalSegmentedHalf_rTok, z022_pow_append]

theorem noFactor_sym_append {bad : Fin 5} :
    ∀ (w : List (Fin 5)), (∀ x ∈ w, x ≠ bad) → ∀ (t : zB),
      WordRunStack.NoFactor ([bad] : List (Fin 5)) t →
      WordRunStack.NoFactor ([bad] : List (Fin 5)) (w +> t)
  | [], _, _, ht => ht
  | x :: xs, hw, t, ht =>
      WordRunStack.noFactor_cons_of_nth_ne [bad] x (xs +> t)
        (noFactor_sym_append xs (fun y hy => hw y (List.Mem.tail _ hy)) t ht)
        0 Nat.zero_lt_one (by
          rw [WordRunStack.nth_cons_zero]
          exact hw x (List.Mem.head _))

theorem noFactor_2_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([2] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [2] 0 (by decide) (by decide)
  | t :: rest =>
      noFactor_sym_append (lTokWord t) (by cases t <;> decide) (encL rest)
        (noFactor_2_encL rest)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [2]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_2_encL s.2.2.1)

theorem noFactor_1_prepend022 (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([1] : List (Fin 5)) (prepend022 k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih => exact noFactor_sym_append [0, 2, 2] (by decide) _ ih

theorem noFactor_1_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([1] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [1] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_1_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [1] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1_prepend022 s.2.1 _ (noFactor_1_encR s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := encL s.2.2.1
  let Rb := prepend022 s.2.1 (encR s.2.2.2)
  match s.1 with
  | .lA => Lb <{{(0 : Fin 2)}} Rb
  | .lB => Lb <{{(1 : Fin 2)}} Rb
  | .rA => Lb {{(0 : Fin 2)}}> Rb
  | .rB => Lb {{(1 : Fin 2)}}> Rb

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 2) (vL vR : HalfTapeView (Fin 5)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 5),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | lA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | lB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | rA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | rB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := by
  rintro lTail ⟨h, _⟩
  cases h

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prepend022, encL, lTokWord, ListBlank.append, encR]
  execute

private theorem ms_one {c₁ c₂ : Cfg (Fin 5) (Fin 2)}
    (h : step target_tm c₁ = some c₂) : c₁ [target_tm]⊢^{1} c₂ := h

private theorem ms_trans {c₁ c₂ c₃ : Cfg (Fin 5) (Fin 2)} {m n : ℕ}
    (h₁ : c₁ [target_tm]⊢^{m} c₂) (h₂ : c₂ [target_tm]⊢^{n} c₃) :
    c₁ [target_tm]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rcases h : (Option.bind · (step target_tm))^[m] (some c₁) with _ | c'
  · rw [h] at h₁; nomatch h₁
  · rw [h] at h₁; cases h₁; exact h₂

private theorem step_left_cfg {q q' : Fin 2} {a w : Fin 5} {d : Dir} (l r : zB)
    (hm : target_tm q a = some (some q', Stmt.write w d)) :
    step target_tm ((a >> l) <{{q}} r) =
      some (match d with | .right => (w >> l) {{q'}}> r | .left => l <{{q'}} (w >> r)) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, hm, Option.map_some,
    Tape.write, Tape.move]
  cases d <;> rfl

private theorem step_right_cfg {q q' : Fin 2} {a w : Fin 5} {d : Dir} (l r : zB)
    (hm : target_tm q a = some (some q', Stmt.write w d)) :
    step target_tm (l {{q}}> (a >> r)) =
      some (match d with | .right => (w >> l) {{q'}}> r | .left => l <{{q'}} (w >> r)) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, hm, Option.map_some,
    Tape.write, Tape.move]
  cases d <;> rfl

private theorem sweep_wL_one (l r : zB) :
    ((([0, 3, 1, 3, 1, 3] : List (Fin 5)) +> l) <{{(1 : Fin 2)}} r) [target_tm]⊢^{10}
      (l <{{(1 : Fin 2)}} (([0, 2, 2] : List (Fin 5)) +> (([0, 2, 2] : List (Fin 5)) +> r))) := by
  have s1 := ms_one (step_left_cfg (([3, 1, 3, 1, 3] : List (Fin 5)) +> l) r (q := 1) (a := 0) rfl)
  have s2 := ms_one (step_left_cfg (([1, 3, 1, 3] : List (Fin 5)) +> l) (([2] : List (Fin 5)) +>
    r) (q := 0) (a := 3) rfl)
  have s3 := ms_one (step_left_cfg (([3, 1, 3] : List (Fin 5)) +> l) (([0, 2] : List (Fin 5)) +>
    r) (q := 1) (a := 1) rfl)
  have s4 := ms_one (step_right_cfg (([4, 3, 1, 3] : List (Fin 5)) +> l) (([2] : List (Fin 5)) +>
    r) (q := 1) (a := 0) rfl)
  have s5 := ms_one (step_left_cfg (([3, 1, 3] : List (Fin 5)) +> l) (([2, 2] : List (Fin 5)) +>
    r) (q := 0) (a := 4) rfl)
  have s6 := ms_one (step_left_cfg (([1, 3] : List (Fin 5)) +> l) (([3, 2, 2] : List (Fin 5)) +>
    r) (q := 1) (a := 3) rfl)
  have s7 := ms_one (step_right_cfg (([0, 1, 3] : List (Fin 5)) +> l) (([2, 2] : List (Fin 5)) +>
    r) (q := 0) (a := 3) rfl)
  have s8 := ms_one (step_left_cfg (([1, 3] : List (Fin 5)) +> l) (([0, 2, 2] : List (Fin 5)) +>
    r) (q := 1) (a := 0) rfl)
  have s9 := ms_one (step_left_cfg (([3] : List (Fin 5)) +> l) (([2, 0, 2, 2] : List (Fin 5)) +>
    r) (q := 0) (a := 1) rfl)
  have s10 := ms_one (step_left_cfg l (([2, 2, 0, 2, 2] : List (Fin 5)) +> r) (q := 0) (a := 3) rfl)
  exact ms_trans s1 (ms_trans s2 (ms_trans s3 (ms_trans s4 (ms_trans s5
    (ms_trans s6 (ms_trans s7 (ms_trans s8 (ms_trans s9 s10))))))))

private theorem reachesPlus_of_ms {c₁ c₂ : Cfg (Fin 5) (Fin 2)} {n : ℕ}
    (hn : 0 < n) (h : c₁ [target_tm]⊢^{n} c₂) : (c₁ [target_tm]⊢⁺ c₂) :=
  ⟨n, hn, h⟩

/-- Full-list leftward `B`-sweep over `.wL = [0, 3, 1, 3, 1, 3]` prefixes of `L`, incrementing `k`
  by `2` per word. -/
def sweepWL : ℕ → List LTok → List RTok → SegState
  | k, .wL :: ls, R => sweepWL (k + 2) ls R
  | k, L, R => (.lB, k, L, R)

theorem sweepWL_mode : ∀ (L : List LTok) (k : ℕ) (R : List RTok),
    (sweepWL k L R).1 = .lB
  | [], _, _ => rfl
  | t :: ls, k, R => by
    cases t <;> simp [sweepWL, sweepWL_mode ls]

theorem reach_sweepWL (L : List LTok) : ∀ (k : ℕ) (R : List RTok),
    (evalCfg (.lB, k, .wL :: L, R)) [target_tm]⊢⁺ evalCfg (sweepWL (k + 2) L R) := by
  induction L with
  | nil =>
    intro k R
    exact reachesPlus_of_ms (by decide) (sweep_wL_one (encL []) (prepend022 k (encR R)))
  | cons t ls ih =>
    intro k R
    cases t with
    | wL =>
      have h1 : (evalCfg (.lB, k, .wL :: .wL :: ls, R)) [target_tm]⊢⁺
          evalCfg (.lB, k + 2, .wL :: ls, R) :=
        reachesPlus_of_ms (by decide) (sweep_wL_one (encL (.wL :: ls)) (prepend022 k (encR R)))
      exact stepPlus_trans h1 (ih (k + 2) R)
    | s0 => exact reachesPlus_of_ms (by decide) (sweep_wL_one (encL (.s0 :: ls)) (prepend022 k (encR
      R)))
    | s1 => exact reachesPlus_of_ms (by decide) (sweep_wL_one (encL (.s1 :: ls)) (prepend022 k (encR
      R)))
    | s3 => exact reachesPlus_of_ms (by decide) (sweep_wL_one (encL (.s3 :: ls)) (prepend022 k (encR
      R)))
    | s4 => exact reachesPlus_of_ms (by decide) (sweep_wL_one (encL (.s4 :: ls)) (prepend022 k (encR
      R)))

def notHeadS4 : List LTok → Bool
  | .s4 :: _ => false
  | _ => true

theorem valid_of_notHeadS4 (s : SegState)
    (h : notHeadS4 s.2.2.1 = true) : ValidSeg s := by
  rintro lTail ⟨_, hl⟩
  rw [hl] at h
  simp [notHeadS4] at h

theorem headS4_of_notHeadS4_false : ∀ (L : List LTok),
    notHeadS4 L = false → ∃ tl, L = .s4 :: tl
  | .s4 :: tl, _ => ⟨tl, rfl⟩
  | [], h => by simp [notHeadS4] at h
  | .s0 :: _, h => by simp [notHeadS4] at h
  | .s1 :: _, h => by simp [notHeadS4] at h
  | .s3 :: _, h => by simp [notHeadS4] at h
  | .wL :: _, h => by simp [notHeadS4] at h

def stepMacro : SegState → Option SegState
  | (.lB, k, [], R) => some (.lA, 0, [], .s2 :: push022R k R)
  | (.lB, k, .wL :: ls, R) =>
      let s' := sweepWL (k + 2) ls R
      if notHeadS4 s'.2.2.1 then some s' else none
  | (.lB, k, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: push022R k R)
  | (.lB, k, .s1 :: ls, R) => some (.rB, k, .s4 :: ls, R)
  | (.lB, k, .s3 :: ls, R) => some (.rA, k, pushZeroL ls, R)
  | (.lB, _, .s4 :: _, _) => none
  | (.lA, k, [], R) => some (.rB, k, [.s1], R)
  | (.lA, k, .s0 :: ls, R) => some (.rB, k, .s1 :: ls, R)
  | (.lA, k, .s1 :: ls, R) => some (.lA, 0, ls, .s2 :: push022R k R)
  | (.lA, k, .s3 :: ls, R) =>
      if notHeadS4 ls then some (.lB, 0, ls, .s0 :: push022R k R) else none
  | (.lA, k, .s4 :: ls, R) =>
      if notHeadS4 ls then some (.lB, 0, ls, .s3 :: push022R k R) else none
  | (.lA, k, .wL :: ls, R) => some (.rB, k, .s1 :: .s3 :: .s1 :: .s3 :: .s1 :: .s3 :: ls, R)
  | (.rA, k + 1, L, R) => some (.rB, k, pushZeroL (.s3 :: .s1 :: L), R)
  | (.rA, 0, L, []) => some (.rB, 0, .s1 :: L, [])
  | (.rA, 0, L, .s0 :: rs) => some (.rB, 0, .s1 :: L, rs)
  | (.rA, 0, L, .s2 :: rs) => some (.rB, 0, pushZeroL L, rs)
  | (.rA, 0, L, .s3 :: rs) =>
      if notHeadS4 L then some (.lB, 0, L, .s0 :: rs) else none
  | (.rB, k + 1, L, R) => some (.lA, 0, L, .s2 :: .s2 :: .s2 :: push022R k R)
  | (.rB, 0, L, []) => some (.lA, 0, L, [.s2])
  | (.rB, 0, L, .s0 :: rs) => some (.lA, 0, L, .s2 :: rs)
  | (.rB, 0, L, .s2 :: rs) => some (.rA, 0, .s3 :: L, rs)
  | (.rB, 0, L, .s3 :: rs) => some (.rA, 0, pushZeroL L, rs)

theorem valid_non_lB {m : SegMode} (hm : m ≠ .lB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro lTail ⟨h, _⟩
  exact hm h

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lB =>
    cases L with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prepend022, encL, encR, rTokSym]
      rw [encR_push022R]
      execute
    | cons t ls =>
      cases t with
      | wL =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 (sweepWL (k + 2) ls R).2.2.1
        · rw [hN] at h; simp at h
        · rw [hN] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          exact ⟨valid_of_notHeadS4 _ hN, reach_sweepWL ls k R⟩
      | s0 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
        rw [encR_push022R]
        execute
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encL, lTokWord, ListBlank.append]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg]
        rw [encL_pushZeroL]
        dsimp only [encL, lTokWord, ListBlank.append]
        execute
      | s4 =>
        exfalso
        exact hv ls ⟨rfl, rfl⟩
  | lA =>
    cases L with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, encL, lTokWord, ListBlank.append]
      execute
    | cons t ls =>
      cases t with
      | s0 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encL, lTokWord, ListBlank.append]
        execute
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
        rw [encR_push022R]
        execute
      | s3 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 ls
        · rw [hN] at h; simp at h
        · rw [hN] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_of_notHeadS4 _ hN, ?_⟩
          dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
          rw [encR_push022R]
          execute
      | s4 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 ls
        · rw [hN] at h; simp at h
        · rw [hN] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_of_notHeadS4 _ hN, ?_⟩
          dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
          rw [encR_push022R]
          execute
      | wL =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encL, lTokWord, ListBlank.append]
        execute
  | rA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prepend022, ListBlank.append]
      rw [encL_pushZeroL]
      dsimp only [encL, lTokWord, ListBlank.append]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR]
        execute
      | cons r rs =>
        cases r with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend022]
          rw [encL_pushZeroL]
          dsimp only [encR, rTokSym]
          execute
        | s3 =>
          simp only [stepMacro] at h
          cases hN : notHeadS4 L
          · rw [hN] at h; simp at h
          · rw [hN] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_of_notHeadS4 _ hN, ?_⟩
            dsimp only [evalCfg, prepend022, encR, rTokSym]
            execute
  | rB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prepend022, ListBlank.append, encR, rTokSym]
      rw [encR_push022R]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend022, encR, rTokSym]
        execute
      | cons r rs =>
        cases r with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend022, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend022]
          rw [encL_pushZeroL]
          dsimp only [encR, rTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lB =>
    cases L with
    | nil => simp [stepMacro] at h
    | cons t ls =>
      cases t with
      | s0 => simp [stepMacro] at h
      | s1 => simp [stepMacro] at h
      | s3 => simp [stepMacro] at h
      | s4 => exact absurd ⟨rfl, rfl⟩ (hv ls)
      | wL =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 (sweepWL (k + 2) ls R).2.2.1
        · have hreach := reach_sweepWL ls k R
          have hm := sweepWL_mode ls (k + 2) R
          rcases headS4_of_notHeadS4_false _ hN with ⟨tl, htl⟩
          rcases hs' : sweepWL (k + 2) ls R with ⟨m', k', L', R'⟩
          rw [hs'] at hreach hm htl
          dsimp only at hm htl
          subst hm; subst htl
          exact ⟨evalCfg (.lB, k', .s4 :: tl, R'), hreach,
            by simp [step, evalCfg, encL, lTokWord, ListBlank.append, target_tm]⟩
        · rw [hN] at h; simp at h
  | lA =>
    cases L with
    | nil => simp [stepMacro] at h
    | cons t ls =>
      cases t with
      | s0 => simp [stepMacro] at h
      | s1 => simp [stepMacro] at h
      | wL => simp [stepMacro] at h
      | s3 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 ls
        · rcases headS4_of_notHeadS4_false ls hN with ⟨tl, rfl⟩
          refine ⟨evalCfg (.lB, 0, .s4 :: tl, .s0 :: push022R k R), ?_,
            by simp [step, evalCfg, encL, lTokWord, ListBlank.append, target_tm]⟩
          dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
          rw [encR_push022R]
          execute
        · rw [hN] at h; simp at h
      | s4 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 ls
        · rcases headS4_of_notHeadS4_false ls hN with ⟨tl, rfl⟩
          refine ⟨evalCfg (.lB, 0, .s4 :: tl, .s3 :: push022R k R), ?_,
            by simp [step, evalCfg, encL, lTokWord, ListBlank.append, target_tm]⟩
          dsimp only [evalCfg, prepend022, encL, lTokWord, ListBlank.append, encR, rTokSym]
          rw [encR_push022R]
          execute
        · rw [hN] at h; simp at h
  | rA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r with
        | s0 => simp [stepMacro] at h
        | s2 => simp [stepMacro] at h
        | s3 =>
          simp only [stepMacro] at h
          cases hN : notHeadS4 L
          · rcases headS4_of_notHeadS4_false L hN with ⟨tl, rfl⟩
            refine ⟨evalCfg (.lB, 0, .s4 :: tl, .s0 :: rs), ?_,
              by simp [step, evalCfg, encL, lTokWord, ListBlank.append, target_tm]⟩
            dsimp only [evalCfg, prepend022, encR, rTokSym]
            execute
          · rw [hN] at h; simp at h
  | rB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r <;> simp [stepMacro] at h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases step_none_halts s hv hsm with ⟨cfg', hp, hn⟩
    exact ⟨cfg', hp, Or.inr hn⟩

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.lA, .lB, .rA, .rB], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB2LA0RB0LB3LB_2LA4RB3RA0RAHHH
