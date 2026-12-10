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
# Busy Beaver Machine `1RB3LB4LA0LB---_2LA0LA1RB0RA3RA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB3LB4LA0LB---_2LA0LA1RB0RA3RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3LB4LA0LBHHH_2LA0LA1RB0RA3RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB3LB4LA0LB---_2LA0LA1RB0RA3RA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 3 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 3 => some (some 1, Stmt.write 0 Dir.left)
  | 0, 4 => none
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 2 => some (some 1, Stmt.write 1 Dir.right)
  | 1, 3 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 3 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#28 (1RB3LB4LA0LB---_2LA0LA1RB0RA3RA,
  m_1rb3lb4la0lbhhh_2la0la1rb0ra3ra)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape tokens over `{0, 1, 3}` (`2` and `4` never appear on `L`). -/
inductive LTok where
  | s0
  | s1
  | s3
deriving DecidableEq, Repr

/-- Right half-tape tokens over `{0, 2, 3, 4}` (`1` never appears on `R`). -/
inductive RTok where
  | s0
  | s2
  | s3
  | s4
  | wR
deriving DecidableEq, Repr

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, zDh5]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      ListBlank.cons_zero_default, zDh5, zDt5])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

def lTokSym : LTok → Fin 5
  | .s0 => 0
  | .s1 => 1
  | .s3 => 3

def lTokWord (t : LTok) : List (Fin 5) := [lTokSym t]

def rTokWord : RTok → List (Fin 5)
  | .s0 => [0]
  | .s2 => [2]
  | .s3 => [3]
  | .s4 => [4]
  | .wR => [0, 3, 2, 3, 2, 3]

def prepend011 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => ([0, 1, 1] : List (Fin 5)) +> prepend011 k t

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokSym t >> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokWord t +> encR ts

def push011L : ℕ → List LTok → List LTok
  | 0, L => L
  | k + 1, L => .s0 :: .s1 :: .s1 :: push011L k L

theorem encL_push011L : ∀ (k : ℕ) (L : List LTok),
    encL (push011L k L) = prepend011 k (encL L)
  | 0, _ => rfl
  | k + 1, L => by
    change ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (encL (push011L k L)))) =
      ([0, 1, 1] : List (Fin 5)) +> prepend011 k (encL L)
    rw [encL_push011L k L]
    rfl

def pushZeroR : List RTok → List RTok
  | [] => []
  | .s3 :: .s2 :: .s3 :: .s2 :: .s3 :: rest => .wR :: rest
  | R => .s0 :: R

theorem encR_pushZeroR (R : List RTok) :
    encR (pushZeroR R) = (0 : Fin 5) >> encR R := by
  unfold pushZeroR
  split
  · exact ListBlank.cons_zero_default.symm
  · rfl
  · rfl

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Structural validity predicate excluding immediate halting `(rA, _, _, .s4 :: _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ rTail : List RTok, ¬ (s.1 = .rA ∧ s.2.2.2 = .s4 :: rTail)

/-- Two-region left half-tape: leading `[0, 1, 1]^k` register `.reg [0, 1, 1] k` + `{0, 1, 3}`
  `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [0, 1, 1] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{0, 2, 3, 4}` `.finWord` with coalesced `wR = [0, 3, 2, 3, 2, 3]`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.2.map rTokWord)]

theorem z011_pow_append (n : ℕ) (t : zB) :
    (([0, 1, 1] : List (Fin 5)) ^ n) +> t = prepend011 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([0, 1, 1] : List (Fin 5)) ++ (([0, 1, 1] : List (Fin 5)) ^ k)) +> t =
      ([0, 1, 1] : List (Fin 5)) +> prepend011 k t
    rw [WordRunStack.append_assoc_blank, ih]

theorem evalSegmentedHalf_lTok :
    ∀ L : List LTok, evalSegmentedHalf [.finWord (L.map lTokWord)] = encL L
  | [] => by simp [encL, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_lTok rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion, lTokWord]
    simp only [evalSegmentedHalf] at ih
    rw [WordRunStack.append_assoc_blank, ih]
    rfl

theorem evalSegmentedHalf_rTok :
    ∀ R : List RTok, evalSegmentedHalf [.finWord (R.map rTokWord)] = encR R
  | [] => by simp [encR, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_rTok rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion]
    simp only [evalSegmentedHalf] at ih
    rw [WordRunStack.append_assoc_blank, ih]
    rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prepend011 s.2.1 (encL s.2.2.1) := by
  rcases s with ⟨_, k, L, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([0, 1, 1] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (L.map lTokWord)] = _
  rw [evalSegmentedHalf_lTok, z011_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rcases s with ⟨_, _, _, R⟩
  exact evalSegmentedHalf_rTok R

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

theorem noFactor_2_prepend011 (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([2] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([2] : List (Fin 5)) (prepend011 k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih => exact noFactor_sym_append [0, 1, 1] (by decide) _ ih

theorem noFactor_2_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([2] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [2] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_2_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [2] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [2]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_2_prepend011 s.2.1 _ (noFactor_2_encL s.2.2.1))

theorem noFactor_1_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([1] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [1] 0 (by decide) (by decide)
  | t :: rest =>
      noFactor_sym_append (rTokWord t) (by cases t <;> decide) (encR rest)
        (noFactor_1_encR rest)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := prepend011 s.2.1 (encL s.2.2.1)
  let Rb := encR s.2.2.2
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
  rintro rTail ⟨h, _⟩
  cases h

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prepend011, encL, lTokSym, encR]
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

private theorem sweep_wR_one (l r : zB) :
    (l {{(0 : Fin 2)}}> (([0, 3, 2, 3, 2, 3] : List (Fin 5)) +> r)) [target_tm]⊢^{10}
      ((([0, 1, 1] : List (Fin 5)) +> (([0, 1, 1] : List (Fin 5)) +> l)) {{(0 : Fin 2)}}> r) := by
  have s1 := ms_one (step_right_cfg l (([3, 2, 3, 2, 3] : List (Fin 5)) +> r) (q := 0) (a := 0) rfl)
  have s2 := ms_one (step_right_cfg (([1] : List (Fin 5)) +> l) (([2, 3, 2, 3] : List (Fin 5)) +>
    r) (q := 1) (a := 3) rfl)
  have s3 := ms_one (step_right_cfg (([0, 1] : List (Fin 5)) +> l) (([3, 2, 3] : List (Fin 5)) +>
    r) (q := 0) (a := 2) rfl)
  have s4 := ms_one (step_left_cfg (([1] : List (Fin 5)) +> l) (([4, 3, 2, 3] : List (Fin 5)) +>
    r) (q := 0) (a := 0) rfl)
  have s5 := ms_one (step_right_cfg (([1, 1] : List (Fin 5)) +> l) (([3, 2, 3] : List (Fin 5)) +>
    r) (q := 1) (a := 4) rfl)
  have s6 := ms_one (step_right_cfg (([3, 1, 1] : List (Fin 5)) +> l) (([2, 3] : List (Fin 5)) +>
    r) (q := 0) (a := 3) rfl)
  have s7 := ms_one (step_left_cfg (([1, 1] : List (Fin 5)) +> l) (([0, 2, 3] : List (Fin 5)) +>
    r) (q := 1) (a := 3) rfl)
  have s8 := ms_one (step_right_cfg (([0, 1, 1] : List (Fin 5)) +> l) (([2, 3] : List (Fin 5)) +>
    r) (q := 0) (a := 0) rfl)
  have s9 := ms_one (step_right_cfg (([1, 0, 1, 1] : List (Fin 5)) +> l) (([3] : List (Fin 5)) +>
    r) (q := 1) (a := 2) rfl)
  have s10 := ms_one (step_right_cfg (([1, 1, 0, 1, 1] : List (Fin 5)) +> l) r (q := 1) (a :=
    3) rfl)
  exact ms_trans s1 (ms_trans s2 (ms_trans s3 (ms_trans s4 (ms_trans s5
    (ms_trans s6 (ms_trans s7 (ms_trans s8 (ms_trans s9 s10))))))))

private theorem reachesPlus_of_ms {c₁ c₂ : Cfg (Fin 5) (Fin 2)} {n : ℕ}
    (hn : 0 < n) (h : c₁ [target_tm]⊢^{n} c₂) : (c₁ [target_tm]⊢⁺ c₂) :=
  ⟨n, hn, h⟩

/-- Full-list rightward `A`-sweep over `.wR = [0, 3, 2, 3, 2, 3]` prefixes of `R`, incrementing `k`
  by `2` per word. -/
def sweepWR : ℕ → List LTok → List RTok → SegState
  | k, L, .wR :: rs => sweepWR (k + 2) L rs
  | k, L, R => (.rA, k, L, R)

theorem sweepWR_mode : ∀ (R : List RTok) (k : ℕ) (L : List LTok),
    (sweepWR k L R).1 = .rA
  | [], _, _ => rfl
  | r :: rs, k, L => by
    cases r <;> simp [sweepWR, sweepWR_mode rs]

theorem reach_sweepWR (R : List RTok) : ∀ (k : ℕ) (L : List LTok),
    (evalCfg (.rA, k, L, .wR :: R)) [target_tm]⊢⁺ evalCfg (sweepWR (k + 2) L R) := by
  induction R with
  | nil =>
    intro k L
    exact reachesPlus_of_ms (by decide) (sweep_wR_one (prepend011 k (encL L)) (encR []))
  | cons r rs ih =>
    intro k L
    cases r with
    | wR =>
      have h1 : (evalCfg (.rA, k, L, .wR :: .wR :: rs)) [target_tm]⊢⁺
          evalCfg (.rA, k + 2, L, .wR :: rs) :=
        reachesPlus_of_ms (by decide) (sweep_wR_one (prepend011 k (encL L)) (encR (.wR :: rs)))
      exact stepPlus_trans h1 (ih (k + 2) L)
    | s0 => exact reachesPlus_of_ms (by decide) (sweep_wR_one (prepend011 k (encL L)) (encR (.s0 ::
      rs)))
    | s2 => exact reachesPlus_of_ms (by decide) (sweep_wR_one (prepend011 k (encL L)) (encR (.s2 ::
      rs)))
    | s3 => exact reachesPlus_of_ms (by decide) (sweep_wR_one (prepend011 k (encL L)) (encR (.s3 ::
      rs)))
    | s4 => exact reachesPlus_of_ms (by decide) (sweep_wR_one (prepend011 k (encL L)) (encR (.s4 ::
      rs)))

def notHeadS4 : List RTok → Bool
  | .s4 :: _ => false
  | _ => true

theorem valid_of_notHeadS4 (s : SegState)
    (h : notHeadS4 s.2.2.2 = true) : ValidSeg s := by
  rintro rTail ⟨_, hr⟩
  rw [hr] at h
  simp [notHeadS4] at h

theorem headS4_of_notHeadS4_false : ∀ (R : List RTok),
    notHeadS4 R = false → ∃ tl, R = .s4 :: tl
  | .s4 :: tl, _ => ⟨tl, rfl⟩
  | [], h => by simp [notHeadS4] at h
  | .s0 :: _, h => by simp [notHeadS4] at h
  | .s2 :: _, h => by simp [notHeadS4] at h
  | .s3 :: _, h => by simp [notHeadS4] at h
  | .wR :: _, h => by simp [notHeadS4] at h

def stepMacro : SegState → Option SegState
  | (.rA, k, L, []) => some (.rB, 0, .s1 :: push011L k L, [])
  | (.rA, k, L, .wR :: rs) =>
      let s' := sweepWR (k + 2) L rs
      if notHeadS4 s'.2.2.2 then some s' else none
  | (.rA, k, L, .s0 :: rs) => some (.rB, 0, .s1 :: push011L k L, rs)
  | (.rA, k, L, .s2 :: rs) => some (.lA, k, L, .s4 :: rs)
  | (.rA, k, L, .s3 :: rs) => some (.lB, k, L, pushZeroR rs)
  | (.rA, _, _, .s4 :: _) => none
  | (.rB, k, L, []) => some (.lA, k, L, [.s2])
  | (.rB, k, L, .s0 :: rs) => some (.lA, k, L, .s2 :: rs)
  | (.rB, k, L, .s2 :: rs) => some (.rB, 0, .s1 :: push011L k L, rs)
  | (.rB, k, L, .s3 :: rs) =>
      if notHeadS4 rs then some (.rA, 0, .s0 :: push011L k L, rs) else none
  | (.rB, k, L, .s4 :: rs) =>
      if notHeadS4 rs then some (.rA, 0, .s3 :: push011L k L, rs) else none
  | (.rB, k, L, .wR :: rs) => some (.lA, k, L, .s2 :: .s3 :: .s2 :: .s3 :: .s2 :: .s3 :: rs)
  | (.lB, k + 1, L, R) => some (.lA, k, L, pushZeroR (.s3 :: .s2 :: R))
  | (.lB, 0, [], R) => some (.lA, 0, [], .s2 :: R)
  | (.lB, 0, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.lA, 0, ls, pushZeroR R)
  | (.lB, 0, .s3 :: ls, R) =>
      if notHeadS4 R then some (.rA, 0, .s0 :: ls, R) else none
  | (.lA, k + 1, L, R) => some (.rB, 0, .s1 :: .s1 :: .s1 :: push011L k L, R)
  | (.lA, 0, [], R) => some (.rB, 0, [.s1], R)
  | (.lA, 0, .s0 :: ls, R) => some (.rB, 0, .s1 :: ls, R)
  | (.lA, 0, .s1 :: ls, R) => some (.lB, 0, ls, .s3 :: R)
  | (.lA, 0, .s3 :: ls, R) => some (.lB, 0, ls, pushZeroR R)

theorem valid_non_rA {m : SegMode} (hm : m ≠ .rA) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro rTail ⟨h, _⟩
  exact hm h

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prepend011, encL, lTokSym, encR]
      rw [encL_push011L]
      execute
    | cons r rs =>
      cases r with
      | wR =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 (sweepWR (k + 2) L rs).2.2.2
        · rw [hN] at h; simp at h
        · rw [hN] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          exact ⟨valid_of_notHeadS4 _ hN, reach_sweepWR rs k L⟩
      | s0 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
        rw [encL_push011L]
        execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokWord, ListBlank.append]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg]
        rw [encR_pushZeroR]
        dsimp only [encR, rTokWord, ListBlank.append]
        execute
      | s4 =>
        exfalso
        exact hv rs ⟨rfl, rfl⟩
  | rB =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, encR, rTokWord, ListBlank.append]
      execute
    | cons r rs =>
      cases r with
      | s0 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokWord, ListBlank.append]
        execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
        rw [encL_push011L]
        execute
      | s3 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 rs
        · rw [hN] at h; simp at h
        · rw [hN] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_of_notHeadS4 _ hN, ?_⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
          rw [encL_push011L]
          execute
      | s4 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 rs
        · rw [hN] at h; simp at h
        · rw [hN] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_of_notHeadS4 _ hN, ?_⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
          rw [encL_push011L]
          execute
      | wR =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokWord, ListBlank.append]
        execute
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prepend011, ListBlank.append]
      rw [encR_pushZeroR]
      dsimp only [encR, rTokWord, ListBlank.append]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend011, encL, encR, rTokWord, ListBlank.append]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
          execute
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend011]
          rw [encR_pushZeroR]
          dsimp only [encL, lTokSym]
          execute
        | s3 =>
          simp only [stepMacro] at h
          cases hN : notHeadS4 R
          · rw [hN] at h; simp at h
          · rw [hN] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_of_notHeadS4 _ hN, ?_⟩
            dsimp only [evalCfg, prepend011, encL, lTokSym]
            execute
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prepend011, ListBlank.append, encL, lTokSym]
      rw [encL_push011L]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prepend011, encL, lTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym]
          execute
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prepend011]
          rw [encR_pushZeroR]
          dsimp only [encL, lTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rA =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r rs =>
      cases r with
      | s0 => simp [stepMacro] at h
      | s2 => simp [stepMacro] at h
      | s3 => simp [stepMacro] at h
      | s4 => exact absurd ⟨rfl, rfl⟩ (hv rs)
      | wR =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 (sweepWR (k + 2) L rs).2.2.2
        · have hreach := reach_sweepWR rs k L
          have hm := sweepWR_mode rs (k + 2) L
          rcases headS4_of_notHeadS4_false _ hN with ⟨tl, htl⟩
          rcases hs' : sweepWR (k + 2) L rs with ⟨m', k', L', R'⟩
          rw [hs'] at hreach hm htl
          dsimp only at hm htl
          subst hm; subst htl
          exact ⟨evalCfg (.rA, k', L', .s4 :: tl), hreach,
            by simp [step, evalCfg, encR, rTokWord, ListBlank.append, target_tm]⟩
        · rw [hN] at h; simp at h
  | rB =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r rs =>
      cases r with
      | s0 => simp [stepMacro] at h
      | s2 => simp [stepMacro] at h
      | wR => simp [stepMacro] at h
      | s3 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 rs
        · rcases headS4_of_notHeadS4_false rs hN with ⟨tl, rfl⟩
          refine ⟨evalCfg (.rA, 0, .s0 :: push011L k L, .s4 :: tl), ?_,
            by simp [step, evalCfg, encR, rTokWord, ListBlank.append, target_tm]⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
          rw [encL_push011L]
          execute
        · rw [hN] at h; simp at h
      | s4 =>
        simp only [stepMacro] at h
        cases hN : notHeadS4 rs
        · rcases headS4_of_notHeadS4_false rs hN with ⟨tl, rfl⟩
          refine ⟨evalCfg (.rA, 0, .s3 :: push011L k L, .s4 :: tl), ?_,
            by simp [step, evalCfg, encR, rTokWord, ListBlank.append, target_tm]⟩
          dsimp only [evalCfg, prepend011, encL, lTokSym, encR, rTokWord, ListBlank.append]
          rw [encL_push011L]
          execute
        · rw [hN] at h; simp at h
  | lB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t with
        | s0 => simp [stepMacro] at h
        | s1 => simp [stepMacro] at h
        | s3 =>
          simp only [stepMacro] at h
          cases hN : notHeadS4 R
          · rcases headS4_of_notHeadS4_false R hN with ⟨tl, rfl⟩
            refine ⟨evalCfg (.rA, 0, .s0 :: ls, .s4 :: tl), ?_,
              by simp [step, evalCfg, encR, rTokWord, ListBlank.append, target_tm]⟩
            dsimp only [evalCfg, prepend011, encL, lTokSym]
            execute
          · rw [hN] at h; simp at h
  | lA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t <;> simp [stepMacro] at h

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

end BusyBeaver.M_1RB3LB4LA0LBHHH_2LA0LA1RB0RA3RA
