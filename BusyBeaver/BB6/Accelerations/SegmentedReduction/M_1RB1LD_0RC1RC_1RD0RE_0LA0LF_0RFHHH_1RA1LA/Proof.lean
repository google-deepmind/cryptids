/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RFHHH_1RA1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB---_1LC0RC_0LD0LC_1RE1RA_0RD1LF_0LE0LF` (1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA, 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA)
-- derived_from: suspects/partial/guarded/m_1rb1ld_0rc1rc_1rd0re_0la0lf_0rfhhh_1ra1la/has_guarded_list_counter_reduction.lean (cl/1026895633)

open WordRunStack

/-- Two oriented segmented checkpoint modes (`q ∈ {A, B}`). -/
inductive SegMode where
  | mAL
  | mBR
  deriving DecidableEq

/-- Left stack frame tags: `.L1` (`[1]^{d+1}`) and `.L0` (`[0]^{d+1}` with `d ≤ 2`). -/
inductive TokL where
  | L1
  | L0
  deriving DecidableEq

/-- Right stack frame tags: `.R011` (`[0, 1, 1]^{d+1}`), `.R1` (`[1]^{d+1}`), `.R0` (`[0]^{d+1}`). -/
inductive TokR where
  | R011
  | R1
  | R0
  deriving DecidableEq

/-- Segmented system state `(mode, b, initL, R)` decomposing `L` into upper `.wordRun` stack `initL`
    above bottom unary `1^b` register `.reg [1] b`, paired with right `.wordRun` stack `R`. -/
abbrev SegState := SegMode × ℕ × List (TokL × ℕ) × List (TokR × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def tokFramesL : TokL × ℕ → List (List (Fin 2) × ℕ)
  | (.L1, d) => [([1], d + 1)]
  | (.L0, d) => [([0], d + 1)]

def framesL : List (TokL × ℕ) → List (List (Fin 2) × ℕ)
  | [] => []
  | r :: rs => tokFramesL r ++ framesL rs

def tokFramesR : TokR × ℕ → List (List (Fin 2) × ℕ)
  | (.R011, d) => [([0, 1, 1], d + 1)]
  | (.R1, d) => [([1], d + 1)]
  | (.R0, d) => [([0], d + 1)]

def framesR : List (TokR × ℕ) → List (List (Fin 2) × ℕ)
  | [] => []
  | r :: rs => tokFramesR r ++ framesR rs

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (framesL s.2.2.1), .reg [1] s.2.1]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (framesR s.2.2.2)]

def encSegL (s : SegState) : ListBlank (Fin 2) :=
  evalSegmentedHalf (segsL s)

def encSegR (s : SegState) : ListBlank (Fin 2) :=
  evalSegmentedHalf (segsR s)

def modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .mAL => { q := 0, dir := .left, vL := .id [], vR := .id [] }
  | .mBR => { q := 1, dir := .right, vL := .id [1], vR := .id [] }

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg modeSpec modeOf encSegL encSegR s

-- ============================================================================
-- 1. Half-Tape Bit Algebra & Multi-Region Decomposition (`splitBotL`)
-- ============================================================================

def rep0 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> rep0 n t

def rep1 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> rep1 n t

def rep011 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 n t))

theorem rep0_add (m n : ℕ) (t : ListBlank (Fin 2)) :
    rep0 (m + n) t = rep0 m (rep0 n t) := by
  induction m with
  | zero => simp [rep0]
  | succ _ ih => simp [Nat.succ_add, rep0, ih]

theorem rep1_add (m n : ℕ) (t : ListBlank (Fin 2)) :
    rep1 (m + n) t = rep1 m (rep1 n t) := by
  induction m with
  | zero => simp [rep1]
  | succ _ ih => simp [Nat.succ_add, rep1, ih]

theorem rep011_add (m n : ℕ) (t : ListBlank (Fin 2)) :
    rep011 (m + n) t = rep011 m (rep011 n t) := by
  induction m with
  | zero => simp [rep011]
  | succ _ ih => simp [Nat.succ_add, rep011, ih]

theorem zero_cons_default : ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext
  intro i
  cases i <;> rfl

theorem rep0_default : ∀ n : ℕ, rep0 n (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | n + 1 => by simp [rep0, rep0_default n, zero_cons_default]

theorem append_list_pow_zero (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ n) +> t = rep0 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([0] : List (Fin 2)) ++ (([0] : List (Fin 2)) ^ k)) +> t = (0 : Fin 2) >> rep0 k t
    simp [ListBlank.append, ih]

theorem append_list_pow_one (n : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ n) +> t = rep1 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([1] : List (Fin 2)) ++ (([1] : List (Fin 2)) ^ k)) +> t = (1 : Fin 2) >> rep1 k t
    simp [ListBlank.append, ih]

theorem append_list_pow_011 (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1] : List (Fin 2)) ^ n) +> t = rep011 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([0, 1, 1] : List (Fin 2)) ++ (([0, 1, 1] : List (Fin 2)) ^ k)) +> t =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 k t))
    simp [ListBlank.append, ih]

private theorem append_list_append : ∀ (l₁ l₂ : List (Fin 2)) (t : ListBlank (Fin 2)),
    ((l₁ ++ l₂) +> t) = (l₁ +> (l₂ +> t))
  | [], _, _ => rfl
  | a :: l₁, l₂, t => by
    rw [List.cons_append, ListBlank.append_cons, ListBlank.append_cons, append_list_append l₁ l₂ t]

def encTokL : TokL × ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | (.L1, d), t => rep1 (d + 1) t
  | (.L0, d), t => rep0 (d + 1) t

def encSideL : List (TokL × ℕ) → ListBlank (Fin 2)
  | [] => default
  | r :: rs => encTokL r (encSideL rs)

def encTokR : TokR × ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | (.R011, d), t => rep011 (d + 1) t
  | (.R1, d), t => rep1 (d + 1) t
  | (.R0, d), t => rep0 (d + 1) t

def encSideR : List (TokR × ℕ) → ListBlank (Fin 2)
  | [] => default
  | r :: rs => encTokR r (encSideR rs)

private theorem evalWordRun_append : ∀ (xs ys : List (List (Fin 2) × ℕ)),
    evalSegRegion (.wordRun (xs ++ ys)) =
      evalSegRegion (.wordRun xs) ++ evalSegRegion (.wordRun ys)
  | [], _ => by simp [evalSegRegion]
  | (w, m) :: rest, ys => by
    simp only [List.cons_append, evalSegRegion, evalWordRun_append rest ys, List.append_assoc]

private theorem evalWordRun_tokFramesL (r : TokL × ℕ) (t : ListBlank (Fin 2)) :
    (evalSegRegion (.wordRun (tokFramesL r)) +> t) = encTokL r t := by
  rcases r with ⟨tk, d⟩
  cases tk with
  | L1 => simp only [tokFramesL, evalSegRegion, List.append_nil, append_list_pow_one, encTokL]
  | L0 => simp only [tokFramesL, evalSegRegion, List.append_nil, append_list_pow_zero, encTokL]

private theorem evalWordRun_framesL_cons (r : TokL × ℕ) (rs : List (TokL × ℕ))
    (t : ListBlank (Fin 2)) :
    (evalSegRegion (.wordRun (framesL (r :: rs))) +> t) =
      encTokL r (evalSegRegion (.wordRun (framesL rs)) +> t) := by
  simp only [framesL, evalWordRun_append, append_list_append, evalWordRun_tokFramesL]

private theorem evalWordRun_tokFramesR (r : TokR × ℕ) (t : ListBlank (Fin 2)) :
    (evalSegRegion (.wordRun (tokFramesR r)) +> t) = encTokR r t := by
  rcases r with ⟨tk, d⟩
  cases tk with
  | R011 => simp only [tokFramesR, evalSegRegion, List.append_nil, append_list_pow_011, encTokR]
  | R1 => simp only [tokFramesR, evalSegRegion, List.append_nil, append_list_pow_one, encTokR]
  | R0 => simp only [tokFramesR, evalSegRegion, List.append_nil, append_list_pow_zero, encTokR]

private theorem evalWordRun_framesR_cons (r : TokR × ℕ) (rs : List (TokR × ℕ))
    (t : ListBlank (Fin 2)) :
    (evalSegRegion (.wordRun (framesR (r :: rs))) +> t) =
      encTokR r (evalSegRegion (.wordRun (framesR rs)) +> t) := by
  simp only [framesR, evalWordRun_append, append_list_append, evalWordRun_tokFramesR]

def splitBotL : List (TokL × ℕ) → ℕ × List (TokL × ℕ)
  | [] => (0, [])
  | [(.L1, d)] => (d + 1, [])
  | [(.L0, d)] => (0, [(.L0, d)])
  | x :: y :: xs =>
    let sp := splitBotL (y :: xs)
    (sp.1, x :: sp.2)

def mkSegState (m : SegMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : SegState :=
  let sp := splitBotL L
  (m, sp.1, sp.2, R)

theorem evalSegsL_splitBotL : ∀ (L : List (TokL × ℕ)),
    evalSegmentedHalf [.wordRun (framesL (splitBotL L).2), .reg [1] (splitBotL L).1] =
      encSideL L
  | [] => by simp [splitBotL, framesL, evalSegmentedHalf, evalSegRegion,
      append_list_pow_one, rep1, encSideL]
  | [(.L1, d)] => by
    simp [splitBotL, framesL, evalSegmentedHalf, evalSegRegion,
      append_list_pow_one, encSideL, encTokL]
  | [(.L0, d)] => by
    simp only [splitBotL, framesL, List.append_nil, evalSegmentedHalf, evalSegRegion,
      append_list_pow_one, rep1, encSideL]
    exact evalWordRun_tokFramesL (.L0, d) default
  | x :: y :: xs => by
    simp only [splitBotL, evalSegmentedHalf]
    rw [evalWordRun_framesL_cons]
    have ih := evalSegsL_splitBotL (y :: xs)
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    rfl

theorem evalSegsR : ∀ (R : List (TokR × ℕ)),
    evalSegmentedHalf [.wordRun (framesR R)] = encSideR R
  | [] => by simp [framesR, evalSegmentedHalf, evalSegRegion, encSideR]
  | r :: rs => by
    simp only [evalSegmentedHalf]
    rw [evalWordRun_framesR_cons]
    have ih := evalSegsR rs
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    rfl

def evalMacroCfg (m : SegMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  match m with
  | .mAL => (encSideL L) <{{(0 : Fin 6)}} (encSideR R)
  | .mBR => ((1 : Fin 2) >> encSideL L) {{(1 : Fin 6)}}> (encSideR R)

theorem evalCfg_eq_macro {s : SegState} {fullL : List (TokL × ℕ)}
    (hsp : splitBotL fullL = (s.2.1, s.2.2.1)) :
    evalCfg s = evalMacroCfg s.1 fullL s.2.2.2 := by
  rcases s with ⟨m, b, initL, R⟩
  have hb : b = (splitBotL fullL).1 := (Prod.mk.inj hsp).1.symm
  have hi : initL = (splitBotL fullL).2 := (Prod.mk.inj hsp).2.symm
  subst hb; subst hi
  have hL : encSegL (m, (splitBotL fullL).1, (splitBotL fullL).2, R) = encSideL fullL :=
    evalSegsL_splitBotL fullL
  have hR : encSegR (m, (splitBotL fullL).1, (splitBotL fullL).2, R) = encSideR R :=
    evalSegsR R
  cases m <;> simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, applyView,
    hL, hR, evalMacroCfg]

theorem evalCfg_mkSegState (m : SegMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg (mkSegState m L R) = evalMacroCfg m L R :=
  evalCfg_eq_macro rfl

-- ============================================================================
-- 2. Structural Validity, Stack Operations & Bilateral `IsNowhereDenseHalf`
-- ============================================================================

/-- Alternating `.L1`/`.L0` anchored at `.L1` with internal `0`-runs bounded by `3` (`b ≤ 2`). -/
def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L1, _) :: (.L0, b) :: rest => validL ((.L0, b) :: rest)
  | (.L0, b) :: (.L1, d) :: rest => decide (b ≤ 2) && validL ((.L1, d) :: rest)
  | _ => false

/-- Canonical greedy decomposition on `R` avoiding `[1, 1, 1]`. -/
def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R1, d)] => decide (d ≤ 1)
  | [(.R011, _)] => true
  | [(.R0, _)] => false
  | (.R1, d) :: (.R011, c) :: rest => decide (d ≤ 1) && validR ((.R011, c) :: rest)
  | (.R1, d) :: (.R0, b) :: rest => decide (d ≤ 1) && validR ((.R0, b) :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R011, _) :: (.R0, b) :: rest => validR ((.R0, b) :: rest)
  | (.R011, _) :: _ => false
  | (.R0, _) :: (.R1, 0) :: rest => validR ((.R1, 0) :: rest)
  | (.R0, _) :: (.R011, c) :: rest => validR ((.R011, c) :: rest)
  | (.R0, _) :: _ => false

def notR11 : List (TokR × ℕ) → Bool
  | (.R1, 1) :: _ => false
  | _ => true

def validState (m : SegMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  validL L && validR R &&
  match m with
  | .mAL => notR11 R
  | .mBR => true

def ValidSeg (s : SegState) : Prop :=
  ∃ fullL : List (TokL × ℕ),
    splitBotL fullL = (s.2.1, s.2.2.1) ∧
    validState s.1 fullL s.2.2.2 = true

def pushL1 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, k)]
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | r :: rest => (.L1, k) :: r :: rest

def pushL0 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + k + 1) :: rest
  | r :: rest => (.L0, k) :: r :: rest

def tailL0 (d : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with | 0 => Ls | d' + 1 => (.L0, d') :: Ls

def popZeroL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, b) :: rest => tailL0 b rest
  | r :: rest => r :: rest

def pushL011 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushL0 0 (pushL1 1 L)

def pushL011Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, L => pushL011Rep n (pushL011 L)

def pushR011 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R011, d) :: rest => (.R011, d + k + 1) :: rest
  | R => (.R011, k) :: R

def pushR0 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R1, 1) :: rest =>
    match k with
    | 0 => pushR011 0 rest
    | k' + 1 => (.R0, k') :: pushR011 0 rest
  | (.R0, d) :: rest => (.R0, d + k + 1) :: rest
  | r :: rest => (.R0, k) :: r :: rest

def pushR1_0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, 0)]
  | (.R1, 0) :: rest => (.R1, 1) :: rest
  | r :: rest => (.R1, 0) :: r :: rest

def pushR101 (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushR1_0 (pushR0 0 (pushR1_0 R))

def pushR101Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, R => pushR101Rep n (pushR101 R)

def tailR011 (d : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d with | 0 => Rs | d' + 1 => (.R011, d') :: Rs

theorem encL_pushL1 (k : ℕ) (L : List (TokL × ℕ)) :
    encSideL (pushL1 k L) = rep1 (k + 1) (encSideL L) := by
  cases L with
  | nil => simp [pushL1, encSideL, encTokL]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | L0 => simp [pushL1, encSideL, encTokL]
    | L1 =>
      simp only [pushL1, encSideL, encTokL]
      rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep1_add]

theorem encL_pushL0 (k : ℕ) (L : List (TokL × ℕ)) :
    encSideL (pushL0 k L) = rep0 (k + 1) (encSideL L) := by
  cases L with
  | nil => simp [pushL0, encSideL, rep0_default]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | L1 => simp [pushL0, encSideL, encTokL]
    | L0 =>
      simp only [pushL0, encSideL, encTokL]
      rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep0_add]

theorem encL_tailL0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encSideL ((.L0, d) :: Ls) = (0 : Fin 2) >> encSideL (tailL0 d Ls) := by
  cases d <;> simp [tailL0, encSideL, encTokL, rep0]

theorem encL_pushL011 (L : List (TokL × ℕ)) :
    encSideL (pushL011 L) =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L)) := by
  simp [pushL011, encL_pushL0, encL_pushL1, rep0, rep1]

theorem encR_pushR011 (k : ℕ) (R : List (TokR × ℕ)) :
    encSideR (pushR011 k R) = rep011 (k + 1) (encSideR R) := by
  cases R with
  | nil => simp [pushR011, encSideR, encTokR]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R0 => simp [pushR011, encSideR, encTokR]
    | R1 => simp [pushR011, encSideR, encTokR]
    | R011 =>
      simp only [pushR011, encSideR, encTokR]
      rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep011_add]

theorem encR_pushR0 (k : ℕ) (R : List (TokR × ℕ)) :
    encSideR (pushR0 k R) = rep0 (k + 1) (encSideR R) := by
  cases R with
  | nil => simp [pushR0, encSideR, rep0_default]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R011 => simp [pushR0, encSideR, encTokR]
    | R0 =>
      simp only [pushR0, encSideR, encTokR]
      rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep0_add]
    | R1 =>
      cases d with
      | zero => simp [pushR0, encSideR, encTokR]
      | succ d' =>
        cases d' with
        | zero =>
          cases k with
          | zero => simp [pushR0, encR_pushR011, encSideR, encTokR, rep0, rep1, rep011]
          | succ k' =>
            simp only [pushR0, encR_pushR011, encSideR, encTokR, rep011, rep1]
            change rep0 (k' + 1) (rep0 1 ((1 : Fin 2) >> ((1 : Fin 2) >> encSideR rest))) =
              rep0 (k' + 1 + 1) ((1 : Fin 2) >> ((1 : Fin 2) >> encSideR rest))
            rw [← rep0_add]
        | succ _ => simp [pushR0, encSideR, encTokR]

theorem encR_pushR1_0 {R : List (TokR × ℕ)} :
    encSideR (pushR1_0 R) = (1 : Fin 2) >> encSideR R := by
  cases R with
  | nil => simp [pushR1_0, encSideR, encTokR, rep1]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R011 => simp [pushR1_0, encSideR, encTokR, rep1]
    | R0 => simp [pushR1_0, encSideR, encTokR, rep1]
    | R1 => cases d <;> simp [pushR1_0, encSideR, encTokR, rep1]

theorem encR_pushR101 (R : List (TokR × ℕ)) :
    encSideR (pushR101 R) =
      (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encSideR R)) := by
  simp [pushR101, encR_pushR1_0, encR_pushR0, rep0]

theorem encR_tailR011 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encSideR ((.R011, d) :: Rs) =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideR (tailR011 d Rs))) := by
  cases d <;> simp [tailR011, encSideR, encTokR, rep011]

theorem validL_tail {r : TokL × ℕ} {L : List (TokL × ℕ)} (hv : validL (r :: L) = true) :
    validL L = true := by
  cases L with
  | nil => rfl
  | cons r2 _ =>
    rcases r with ⟨t1, _⟩; rcases r2 with ⟨t2, _⟩
    cases t1 with
    | L1 =>
      cases t2 with
      | L1 => simp [validL] at hv
      | L0 => simpa [validL] using hv
    | L0 =>
      cases t2 with
      | L0 => simp [validL] at hv
      | L1 => simp only [validL, Bool.and_eq_true] at hv; exact hv.2

theorem validL_cons_L0_cases {b : ℕ} {Ls : List (TokL × ℕ)} (hv : validL ((.L0, b) :: Ls) = true) :
    b ≤ 2 ∧ ∃ c Ls2, Ls = (.L1, c) :: Ls2 ∧ validL ((.L1, c) :: Ls2) = true := by
  cases Ls with
  | nil => simp [validL] at hv
  | cons r rest =>
    rcases r with ⟨t, c⟩
    cases t with
    | L0 => simp [validL] at hv
    | L1 =>
      simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1, c, rest, rfl, hv.2⟩

theorem validL_cons_L1_cases {c : ℕ} {Ls : List (TokL × ℕ)} (hv : validL ((.L1, c) :: Ls) = true) :
    Ls = [] ∨ ∃ b Ls2, Ls = (.L0, b) :: Ls2 ∧ validL ((.L0, b) :: Ls2) = true := by
  cases Ls with
  | nil => exact Or.inl rfl
  | cons r rest =>
    rcases r with ⟨t, b⟩
    cases t with
    | L1 => simp [validL] at hv
    | L0 => exact Or.inr ⟨b, rest, rfl, by simpa [validL] using hv⟩

theorem validL_pushL1 (k : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1 k L) = true := by
  cases L with
  | nil => rfl
  | cons r _ =>
    rcases r with ⟨t, _⟩
    cases t with
    | L0 => exact hv
    | L1 =>
      rcases validL_cons_L1_cases hv with rfl | ⟨_, _, rfl, hv2⟩
      · rfl
      · exact hv2

def headIsL1 : List (TokL × ℕ) → Bool
  | (.L1, _) :: _ => true
  | _ => false

theorem headIsL1_pushL1 (k : ℕ) (L : List (TokL × ℕ)) : headIsL1 (pushL1 k L) = true := by
  cases L with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl

theorem validL_pushL0_of_headIsL1 {k : ℕ} (hk : k ≤ 2) {L : List (TokL × ℕ)}
    (hv : validL L = true) (hh : headIsL1 L = true) :
    validL (pushL0 k L) = true := by
  cases L with
  | nil => simp [headIsL1] at hh
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | L0 => simp [headIsL1] at hh
    | L1 => simp [pushL0, validL, hk, hv]

def okForFinishF : List (TokL × ℕ) → Bool
  | (.L1, _) :: _ => true
  | (.L0, 0) :: _ => true
  | _ => false

theorem validL_pushL0_of_okForFinishF {k : ℕ} (hk : k ≤ 1) {L : List (TokL × ℕ)}
    (hv : validL L = true) (hok : okForFinishF L = true) :
    validL (pushL0 k L) = true := by
  cases L with
  | nil => simp [okForFinishF] at hok
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | L1 => simp [pushL0, validL, show k ≤ 2 by omega, hv]
    | L0 =>
      cases d with
      | succ _ => simp [okForFinishF] at hok
      | zero =>
        obtain ⟨_, c, Ls2, rfl, hv2⟩ := validL_cons_L0_cases hv
        simp [pushL0, validL, show k + 1 ≤ 2 by omega, hv2]

theorem validL_tailL0 {b k : ℕ} (hbk : b ≤ k) {Ls : List (TokL × ℕ)}
    (hv : validL ((.L0, k) :: Ls) = true) :
    validL (tailL0 b Ls) = true := by
  obtain ⟨hk2, c, Ls2, rfl, hv2⟩ := validL_cons_L0_cases hv
  cases b with
  | zero => exact hv2
  | succ b' => simp [tailL0, validL, show b' ≤ 2 by omega, hv2]

theorem validL_pushL011 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL011 L) = true :=
  validL_pushL0_of_headIsL1 (by decide) (validL_pushL1 1 hv) (headIsL1_pushL1 1 L)

theorem validL_pushL011Rep : ∀ (n : ℕ) {L : List (TokL × ℕ)}, validL L = true →
    validL (pushL011Rep n L) = true
  | 0, _, hv => hv
  | n + 1, _, hv => validL_pushL011Rep n (validL_pushL011 hv)

theorem after_L1_popZeroL {c : ℕ} {Ls : List (TokL × ℕ)} (hv : validL ((.L1, c) :: Ls) = true) :
    encSideL Ls = (0 : Fin 2) >> encSideL (popZeroL Ls) ∧
    validL (popZeroL Ls) = true := by
  rcases validL_cons_L1_cases hv with rfl | ⟨b, Ls2, rfl, hv0⟩
  · exact ⟨zero_cons_default.symm, rfl⟩
  · exact ⟨by simpa [popZeroL] using encL_tailL0 b Ls2,
      by simpa [popZeroL] using validL_tailL0 le_rfl hv0⟩

theorem validR_tail {r : TokR × ℕ} {R : List (TokR × ℕ)} (hv : validR (r :: R) = true) :
    validR R = true := by
  rcases r with ⟨t1, _⟩
  cases R with
  | nil => rfl
  | cons r2 _ =>
    rcases r2 with ⟨t2, d2⟩
    cases t1 with
    | R1 =>
      cases t2 with
      | R1 => simp [validR] at hv
      | R011 => simp only [validR, Bool.and_eq_true] at hv; exact hv.2
      | R0 => simp only [validR, Bool.and_eq_true] at hv; exact hv.2
    | R011 =>
      cases t2 with
      | R0 => simpa [validR] using hv
      | R1 => simp [validR] at hv
      | R011 => simp [validR] at hv
    | R0 =>
      cases t2 with
      | R0 => simp [validR] at hv
      | R011 => simpa [validR] using hv
      | R1 =>
        cases d2 with
        | zero => simpa [validR] using hv
        | succ _ => simp [validR] at hv

theorem validR_cons_R1_cases {d : ℕ} {Rs : List (TokR × ℕ)} (hv : validR ((.R1, d) :: Rs) = true) :
    d ≤ 1 ∧
    (Rs = [] ∨
     (∃ c Rs2, Rs = (.R011, c) :: Rs2 ∧ validR ((.R011, c) :: Rs2) = true) ∨
     (∃ b Rs2, Rs = (.R0, b) :: Rs2 ∧ validR ((.R0, b) :: Rs2) = true)) := by
  cases Rs with
  | nil =>
    simp only [validR, decide_eq_true_eq] at hv
    exact ⟨hv, Or.inl rfl⟩
  | cons r rest =>
    rcases r with ⟨t, c⟩
    cases t with
    | R1 => simp [validR] at hv
    | R011 =>
      simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1, Or.inr (Or.inl ⟨c, rest, rfl, hv.2⟩)⟩
    | R0 =>
      simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1, Or.inr (Or.inr ⟨c, rest, rfl, hv.2⟩)⟩

theorem validR_cons_R011_cases {c : ℕ} {Rs : List (TokR × ℕ)} (hv : validR ((.R011, c) :: Rs) = true) :
    Rs = [] ∨ ∃ b Rs2, Rs = (.R0, b) :: Rs2 ∧ validR ((.R0, b) :: Rs2) = true := by
  cases Rs with
  | nil => exact Or.inl rfl
  | cons r rest =>
    rcases r with ⟨t, b⟩
    cases t with
    | R0 => exact Or.inr ⟨b, rest, rfl, by simpa [validR] using hv⟩
    | R1 => simp [validR] at hv
    | R011 => simp [validR] at hv

theorem validR_cons_R0_cases {b : ℕ} {Rs : List (TokR × ℕ)} (hv : validR ((.R0, b) :: Rs) = true) :
    (∃ Rs2, Rs = (.R1, 0) :: Rs2 ∧ validR ((.R1, 0) :: Rs2) = true) ∨
    (∃ c Rs2, Rs = (.R011, c) :: Rs2 ∧ validR ((.R011, c) :: Rs2) = true) := by
  cases Rs with
  | nil => simp [validR] at hv
  | cons r rest =>
    rcases r with ⟨t, c⟩
    cases t with
    | R0 => simp [validR] at hv
    | R011 => exact Or.inr ⟨c, rest, rfl, by simpa [validR] using hv⟩
    | R1 =>
      cases c with
      | zero => exact Or.inl ⟨rest, rfl, by simpa [validR] using hv⟩
      | succ _ => simp [validR] at hv

theorem validR_R0_any {b1 b2 : ℕ} {Rs : List (TokR × ℕ)} (hv : validR ((.R0, b1) :: Rs) = true) :
    validR ((.R0, b2) :: Rs) = true := by
  rcases validR_cons_R0_cases hv with ⟨_, rfl, hv2⟩ | ⟨_, _, rfl, hv2⟩
  · exact hv2
  · exact hv2

theorem validR_pushR011 (k : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true)
    (hnot : ∀ a rest, R ≠ (.R1, a) :: rest) :
    validR (pushR011 k R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R1 => exact absurd rfl (hnot d rest)
    | R0 => simpa [pushR011, validR] using hv
    | R011 =>
      rcases validR_cons_R011_cases hv with rfl | ⟨_, _, rfl, hv2⟩
      · rfl
      · simpa [pushR011, validR] using hv2

theorem validR_pushR0 (k : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR0 k R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R011 => simpa [pushR0, validR] using hv
    | R0 =>
      simp only [pushR0]
      exact validR_R0_any hv
    | R1 =>
      obtain ⟨hd, hrest⟩ := validR_cons_R1_cases hv
      cases d with
      | zero => simpa [pushR0, validR] using hv
      | succ d' =>
        cases d' with
        | zero =>
          have hv_rest : validR rest = true := validR_tail hv
          have hnot_rest : ∀ a r2, rest ≠ (.R1, a) :: r2 := by
            intro a r2 heq; subst heq
            rcases hrest with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
          have hv011 := validR_pushR011 0 hv_rest hnot_rest
          cases k with
          | zero => exact hv011
          | succ _ =>
            cases rest with
            | nil => rfl
            | cons r2 _ => rcases r2 with ⟨t2, _⟩; cases t2 <;> exact hv011
        | succ _ => omega

theorem notR11_pushR0 (k : ℕ) (R : List (TokR × ℕ)) : notR11 (pushR0 k R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R011 => rfl
    | R0 => rfl
    | R1 =>
      cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero =>
          cases k with
          | zero =>
            cases rest with
            | nil => rfl
            | cons r2 _ => rcases r2 with ⟨t2, _⟩; cases t2 <;> rfl
          | succ _ => rfl
        | succ _ => rfl

theorem validR_pushR1_0 {R : List (TokR × ℕ)} (hv : validR R = true) (hnot : notR11 R = true) :
    validR (pushR1_0 R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R011 => simp [pushR1_0, validR, hv]
    | R0 => simp [pushR1_0, validR, hv]
    | R1 =>
      obtain ⟨hd, hrest⟩ := validR_cons_R1_cases hv
      cases d with
      | zero =>
        rcases hrest with rfl | ⟨_, _, rfl, hv2⟩ | ⟨_, _, rfl, hv2⟩
        · rfl
        · simp [pushR1_0, validR, hv2]
        · simp [pushR1_0, validR, hv2]
      | succ d' =>
        cases d' with
        | zero => simp [notR11] at hnot
        | succ _ => omega

theorem validR_pushR101 {R : List (TokR × ℕ)} (hv : validR R = true) (hnot : notR11 R = true) :
    validR (pushR101 R) = true ∧ notR11 (pushR101 R) = true := by
  have hv1 := validR_pushR1_0 hv hnot
  have hv2 := validR_pushR0 0 hv1
  have hn2 := notR11_pushR0 0 (pushR1_0 R)
  refine ⟨validR_pushR1_0 hv2 hn2, ?_⟩
  cases R with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | R011 => rfl
    | R0 => rfl
    | R1 =>
      cases d with
      | zero =>
        cases rest with
        | nil => rfl
        | cons r2 _ => rcases r2 with ⟨t2, _⟩; cases t2 <;> rfl
      | succ d' =>
        cases d' with
        | zero => simp [notR11] at hnot
        | succ _ => rfl

theorem validR_pushR101Rep : ∀ (n : ℕ) {R : List (TokR × ℕ)},
    validR R = true → notR11 R = true →
    validR (pushR101Rep n R) = true ∧ notR11 (pushR101Rep n R) = true
  | 0, _, hv, hn => ⟨hv, hn⟩
  | n + 1, _, hv, hn =>
    let ⟨hv1, hn1⟩ := validR_pushR101 hv hn
    validR_pushR101Rep n hv1 hn1

theorem validR_R1_R0_R1_tailR011 {d : ℕ} {Rs : List (TokR × ℕ)}
    (hv : validR ((.R011, d) :: Rs) = true) :
    validR ((.R1, 0) :: (.R0, 0) :: (.R1, 0) :: tailR011 d Rs) = true := by
  cases d with
  | zero =>
    rcases validR_cons_R011_cases hv with rfl | ⟨_, _, rfl, hv2⟩
    · rfl
    · simpa [tailR011, validR] using hv2
  | succ _ =>
    rcases validR_cons_R011_cases hv with rfl | ⟨_, _, rfl, hv2⟩
    · rfl
    · simpa [tailR011, validR] using hv2

private theorem nth0_eq_head (t : ListBlank (Fin 2)) : t.nth 0 = t.head := by
  rw [← ListBlank.cons_head_tail t]
  simp

private def No00001 (t : ListBlank (Fin 2)) : Prop :=
  ∀ p : ℕ, ¬(t.nth p = 0 ∧ t.nth (p + 1) = 0 ∧ t.nth (p + 2) = 0 ∧
    t.nth (p + 3) = 0 ∧ t.nth (p + 4) = 1)

private theorem shift_no00001 {b : Fin 2} {t : ListBlank (Fin 2)} {p' : ℕ}
    (hp : ((b >> t).nth (p' + 1) = 0 ∧ (b >> t).nth (p' + 1 + 1) = 0 ∧
      (b >> t).nth (p' + 1 + 2) = 0 ∧ (b >> t).nth (p' + 1 + 3) = 0 ∧
      (b >> t).nth (p' + 1 + 4) = 1)) :
    t.nth p' = 0 ∧ t.nth (p' + 1) = 0 ∧ t.nth (p' + 2) = 0 ∧
      t.nth (p' + 3) = 0 ∧ t.nth (p' + 4) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hp.1; rwa [nth_cons_succ] at this
  · have := hp.2.1; rwa [show p' + 1 + 1 = (p' + 1) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2.1; rwa [show p' + 1 + 2 = (p' + 2) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2.2.1; rwa [show p' + 1 + 3 = (p' + 3) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2.2.2; rwa [show p' + 1 + 4 = (p' + 4) + 1 by omega, nth_cons_succ] at this

private theorem no00001_default : No00001 (default : ListBlank (Fin 2)) := by
  intro _ hp; have h4 := hp.2.2.2.2; rw [nth_default] at h4; exact absurd h4 (by decide)

private theorem no00001_1 {v : ListBlank (Fin 2)} (hv : No00001 v) : No00001 ((1 : Fin 2) >> v) := by
  intro p hp; cases p with
  | zero => have h0 := hp.1; rw [nth0_eq_head, ListBlank.head_cons] at h0; exact absurd h0 (by decide)
  | succ p' => exact hv p' (shift_no00001 hp)

private theorem no00001_01 {v : ListBlank (Fin 2)} (hv : No00001 ((1 : Fin 2) >> v)) :
    No00001 ((0 : Fin 2) >> ((1 : Fin 2) >> v)) := by
  intro p hp; cases p with
  | zero =>
    have h1 := hp.2.1; rw [nth_cons_succ, nth0_eq_head, ListBlank.head_cons] at h1
    exact absurd h1 (by decide)
  | succ p' => exact hv p' (shift_no00001 hp)

private theorem no00001_001 {v : ListBlank (Fin 2)} (hv : No00001 ((1 : Fin 2) >> v)) :
    No00001 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> v))) := by
  intro p hp; cases p with
  | zero =>
    have h2 := hp.2.2.1
    rw [nth_cons_succ, nth_cons_succ, nth0_eq_head, ListBlank.head_cons] at h2
    exact absurd h2 (by decide)
  | succ p' => exact no00001_01 hv p' (shift_no00001 hp)

private theorem no00001_0001 {v : ListBlank (Fin 2)} (hv : No00001 ((1 : Fin 2) >> v)) :
    No00001 ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> v)))) := by
  intro p hp; cases p with
  | zero =>
    have h3 := hp.2.2.2.1
    rw [nth_cons_succ, nth_cons_succ, nth_cons_succ, nth0_eq_head, ListBlank.head_cons] at h3
    exact absurd h3 (by decide)
  | succ p' => exact no00001_001 hv p' (shift_no00001 hp)

private theorem no00001_rep1 : ∀ (n : ℕ) {v : ListBlank (Fin 2)}, No00001 v → No00001 (rep1 n v)
  | 0, _, hv => hv
  | n + 1, _, hv => no00001_1 (no00001_rep1 n hv)

private theorem encSideL_no00001_aux : ∀ (N : ℕ) (L : List (TokL × ℕ)),
    L.length ≤ N → validL L = true → No00001 (encSideL L)
  | _, [], _, _ => no00001_default
  | 0, _ :: _, hlen, _ => by simp at hlen
  | N + 1, (.L1, d) :: Ls, hlen, hv =>
    no00001_rep1 (d + 1) (encSideL_no00001_aux N Ls (by simp at hlen; omega) (validL_tail hv))
  | N + 1, (.L0, b) :: Ls, hlen, hv => by
    obtain ⟨hb2, c, Ls2, rfl, hv1⟩ := validL_cons_L0_cases hv
    have h1 : No00001 ((1 : Fin 2) >> rep1 c (encSideL Ls2)) :=
      encSideL_no00001_aux N ((.L1, c) :: Ls2) (by simp at hlen ⊢; omega) hv1
    match b with
    | 0 => exact no00001_01 h1
    | 1 => exact no00001_001 h1
    | 2 => exact no00001_0001 h1
    | _ + 3 => omega

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply isNowhereDenseHalf_of_noFactor ValidSeg segsL ([0, 0, 0, 0, 1] : List (Fin 2))
  rintro ⟨m, b, initL, R⟩ ⟨fullL, hsp, hv⟩ i hpat
  simp only [validState, Bool.and_eq_true] at hv
  have heval : evalSegmentedHalf (segsL (m, b, initL, R)) = encSideL fullL := by
    have hb : b = (splitBotL fullL).1 := (Prod.mk.inj hsp).1.symm
    have hi : initL = (splitBotL fullL).2 := (Prod.mk.inj hsp).2.symm
    subst hb; subst hi
    exact evalSegsL_splitBotL fullL
  rw [heval] at hpat
  exact encSideL_no00001_aux fullL.length fullL le_rfl hv.1.1 i
    ⟨hpat 0 (by decide), hpat 1 (by decide), hpat 2 (by decide),
     hpat 3 (by decide), hpat 4 (by decide)⟩

private theorem head_default_zero : (default : ListBlank (Fin 2)).head = 0 := default_head
private theorem tail_default_eq : (default : ListBlank (Fin 2)).tail = default := default_tail

private theorem encR_after_R1_head_zero {a : ℕ} {Rs : List (TokR × ℕ)}
    (hv : validR ((.R1, a) :: Rs) = true) :
    (encSideR Rs).head = 0 := by
  rcases (validR_cons_R1_cases hv).2 with rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · exact head_default_zero
  · exact ListBlank.head_cons (0 : Fin 2) _
  · exact ListBlank.head_cons (0 : Fin 2) _

private theorem encR_after_R011_head_zero {a : ℕ} {Rs : List (TokR × ℕ)}
    (hv : validR ((.R011, a) :: Rs) = true) :
    (encSideR Rs).head = 0 := by
  rcases validR_cons_R011_cases hv with rfl | ⟨_, _, rfl, _⟩
  · exact head_default_zero
  · exact ListBlank.head_cons (0 : Fin 2) _

private def No111 (t : ListBlank (Fin 2)) : Prop :=
  ∀ p : ℕ, ¬(t.nth p = 1 ∧ t.nth (p + 1) = 1 ∧ t.nth (p + 2) = 1)

private theorem shift_no111 {b : Fin 2} {t : ListBlank (Fin 2)} {p' : ℕ}
    (hp : (b >> t).nth (p' + 1) = 1 ∧ (b >> t).nth (p' + 1 + 1) = 1 ∧
      (b >> t).nth (p' + 1 + 2) = 1) :
    t.nth p' = 1 ∧ t.nth (p' + 1) = 1 ∧ t.nth (p' + 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := hp.1; rwa [nth_cons_succ] at this
  · have := hp.2.1; rwa [show p' + 1 + 1 = (p' + 1) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2; rwa [show p' + 1 + 2 = (p' + 2) + 1 by omega, nth_cons_succ] at this

private theorem no111_default : No111 (default : ListBlank (Fin 2)) := by
  intro _ hp; have h0 := hp.1; rw [nth_default] at h0; exact absurd h0 (by decide)

private theorem no111_0 {v : ListBlank (Fin 2)} (hv : No111 v) : No111 ((0 : Fin 2) >> v) := by
  intro p hp; cases p with
  | zero => have h0 := hp.1; rw [nth0_eq_head, ListBlank.head_cons] at h0; exact absurd h0 (by decide)
  | succ p' => exact hv p' (shift_no111 hp)

private theorem no111_1_of_head0 {v : ListBlank (Fin 2)} (hh : v.head = 0) (hv : No111 v) :
    No111 ((1 : Fin 2) >> v) := by
  intro p hp; cases p with
  | zero =>
    have h1 := hp.2.1; rw [nth_cons_succ, nth0_eq_head, hh] at h1
    exact absurd h1 (by decide)
  | succ p' => exact hv p' (shift_no111 hp)

private theorem no111_11_of_head0 {v : ListBlank (Fin 2)} (hh : v.head = 0) (hv : No111 v) :
    No111 ((1 : Fin 2) >> ((1 : Fin 2) >> v)) := by
  intro p hp; cases p with
  | zero =>
    have h2 := hp.2.2
    rw [nth_cons_succ, nth_cons_succ, nth0_eq_head, hh] at h2
    exact absurd h2 (by decide)
  | succ p' => exact no111_1_of_head0 hh hv p' (shift_no111 hp)

private theorem no111_rep0 : ∀ (n : ℕ) {v : ListBlank (Fin 2)}, No111 v → No111 (rep0 n v)
  | 0, _, hv => hv
  | n + 1, _, hv => no111_0 (no111_rep0 n hv)

private theorem no111_rep011 : ∀ (n : ℕ) {v : ListBlank (Fin 2)},
    v.head = 0 → No111 v → (rep011 n v).head = 0 ∧ No111 (rep011 n v)
  | 0, _, hh, hv => ⟨hh, hv⟩
  | n + 1, _, hh, hv =>
    let ⟨hh', hv'⟩ := no111_rep011 n hh hv
    ⟨ListBlank.head_cons _ _, no111_0 (no111_11_of_head0 hh' hv')⟩

private theorem encSideR_no111_aux : ∀ (N : ℕ) (R : List (TokR × ℕ)),
    R.length ≤ N → validR R = true → No111 (encSideR R)
  | _, [], _, _ => no111_default
  | 0, _ :: _, hlen, _ => by simp at hlen
  | N + 1, (.R0, b) :: Rs, hlen, hv =>
    no111_rep0 (b + 1) (encSideR_no111_aux N Rs (by simp at hlen; omega) (validR_tail hv))
  | N + 1, (.R011, d) :: Rs, hlen, hv =>
    (no111_rep011 (d + 1) (encR_after_R011_head_zero hv)
      (encSideR_no111_aux N Rs (by simp at hlen; omega) (validR_tail hv))).2
  | N + 1, (.R1, d) :: Rs, hlen, hv => by
    have hd := (validR_cons_R1_cases hv).1
    have htail := encSideR_no111_aux N Rs (by simp at hlen; omega) (validR_tail hv)
    have hh := encR_after_R1_head_zero hv
    match d with
    | 0 => exact no111_1_of_head0 hh htail
    | 1 => exact no111_11_of_head0 hh htail
    | _ + 2 => omega

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  apply isNowhereDenseHalf_of_noFactor ValidSeg segsR ([1, 1, 1] : List (Fin 2))
  rintro ⟨m, b, initL, R⟩ ⟨_, _, hv⟩ i hpat
  simp only [validState, Bool.and_eq_true] at hv
  have heval : evalSegmentedHalf (segsR (m, b, initL, R)) = encSideR R := evalSegsR R
  rw [heval] at hpat
  exact encSideR_no111_aux R.length R le_rfl hv.1.2 i
    ⟨hpat 0 (by decide), hpat 1 (by decide), hpat 2 (by decide)⟩

-- ============================================================================
-- 3. TM Primitives, Inductive Sweeps & Multi-Step `List` Sweep (`sweepBR011Go`)
-- ============================================================================

private theorem multiStep_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem mtrans_eq {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n k : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : multiStep target_tm c₂ n = some c₃)
    (hk : m + n = k := by omega) :
    multiStep target_tm c₁ k = some c₃ := by
  subst hk
  exact Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem step_A0_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} r) 1 =
      some (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_A0_L_default (r : ListBlank (Fin 2)) :
    multiStep target_tm ((default : ListBlank (Fin 2)) <{{(0 : Fin 6)}} r) 1 =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{(1 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq]

private theorem step_A0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(0 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_A0_R_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(0 : Fin 6)}}> (default : ListBlank (Fin 2))) 1 =
      some (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> (default : ListBlank (Fin 2))) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq]

private theorem step_A1_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} r) 1 =
      some (l <{{(3 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_A1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{(3 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_B0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(1 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_B0_R_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(1 : Fin 6)}}> (default : ListBlank (Fin 2))) 1 =
      some (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> (default : ListBlank (Fin 2))) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq]

private theorem step_B1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (((1 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_C0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(2 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((1 : Fin 2) >> l) {{(3 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_C0_R_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(2 : Fin 6)}}> (default : ListBlank (Fin 2))) 1 =
      some (((1 : Fin 2) >> l) {{(3 : Fin 6)}}> (default : ListBlank (Fin 2))) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq]

private theorem step_C1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(2 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{(4 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_D0_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{(3 : Fin 6)}} r) 1 =
      some (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_D0_L_default (r : ListBlank (Fin 2)) :
    multiStep target_tm ((default : ListBlank (Fin 2)) <{{(3 : Fin 6)}} r) 1 =
      some ((default : ListBlank (Fin 2)) <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq]

private theorem step_D0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(3 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_D0_R_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(3 : Fin 6)}}> (default : ListBlank (Fin 2))) 1 =
      some (l <{{(0 : Fin 6)}} (default : ListBlank (Fin 2))) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq,
    zero_cons_default]

private theorem step_D1_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{(3 : Fin 6)}} r) 1 =
      some (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_D1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(3 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_E0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(4 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{(5 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_E1_R_none (l r : ListBlank (Fin 2)) :
    step target_tm (l {{(4 : Fin 6)}}> ((1 : Fin 2) >> r)) = none := by
  simp [step, target_tm]

private theorem step_F0_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{(5 : Fin 6)}} r) 1 =
      some (((1 : Fin 2) >> l) {{(0 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_F0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(5 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((1 : Fin 2) >> l) {{(0 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_F0_R_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(5 : Fin 6)}}> (default : ListBlank (Fin 2))) 1 =
      some (((1 : Fin 2) >> l) {{(0 : Fin 6)}}> (default : ListBlank (Fin 2))) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, head_default_zero, tail_default_eq]

private theorem step_F1_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) 1 =
      some (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_F1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(5 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_A_111_once (l : ListBlank (Fin 2)) (R : List (TokR × ℕ)) :
    multiStep target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) <{{(0 : Fin 6)}}
        encSideR R) 3 =
      some (l <{{(0 : Fin 6)}} encSideR (pushR101 R)) := by
  have s1 := step_A1_L ((1 : Fin 2) >> ((1 : Fin 2) >> l)) (encSideR R)
  have s2 := step_D1_L ((1 : Fin 2) >> l) ((1 : Fin 2) >> encSideR R)
  have s3 := step_F1_L l ((0 : Fin 2) >> ((1 : Fin 2) >> encSideR R))
  have c2 := multiStep_trans s1 s2
  have c3 := multiStep_trans c2 s3
  simpa [encR_pushR101] using c3

/-- Inductive `3`-step left sweep (`A1 → 1LD, D1 → 0LF, F1 → 1LA`) across `3 * q` ones on `L`. -/
theorem sweep_A_ones : ∀ (q : ℕ) (l : ListBlank (Fin 2)) (R : List (TokR × ℕ)),
    multiStep target_tm (rep1 (3 * q) l <{{(0 : Fin 6)}} encSideR R) (3 * q) =
      some (l <{{(0 : Fin 6)}} encSideR (pushR101Rep q R))
  | 0, _, _ => rfl
  | q + 1, l, R => by
    have h1 := step_A_111_once (rep1 (3 * q) l) R
    have h2 := sweep_A_ones q l (pushR101 R)
    have h := multiStep_trans h1 h2
    rw [show 3 + 3 * q = 3 * (q + 1) by omega] at h
    simpa [show 3 * (q + 1) = 3 * q + 3 by omega, rep1, pushR101Rep] using h

private theorem step_B_011_once (L : List (TokL × ℕ)) (r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> encSideL L) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))))) 5 =
      some (((1 : Fin 2) >> encSideL (pushL011 L)) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((1 : Fin 2) >> r))) := by
  have s1 := step_B1_R ((1 : Fin 2) >> encSideL L)
    ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r))))
  have s2 := step_C1_R ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L))
    ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))
  have s3 := step_E0_R ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L)))
    ((1 : Fin 2) >> ((1 : Fin 2) >> r))
  have s4 := step_F1_R
    ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L))))
    ((1 : Fin 2) >> r)
  have s5 := step_A0_L ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L)))
    ((1 : Fin 2) >> ((1 : Fin 2) >> r))
  have c2 := multiStep_trans s1 s2
  have c3 := multiStep_trans c2 s3
  have c4 := multiStep_trans c3 s4
  have c5 := multiStep_trans c4 s5
  simpa [encL_pushL011] using c5

/-- Inductive `5`-step right sweep (`B1, C1, E0, F1, A0`) across `n` `[0, 1, 1]` blocks on `R`. -/
theorem sweep_B_011 : ∀ (n : ℕ) (L : List (TokL × ℕ)) (r : ListBlank (Fin 2)),
    multiStep target_tm (((1 : Fin 2) >> encSideL L) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 n r))) (5 * n) =
      some (((1 : Fin 2) >> encSideL (pushL011Rep n L)) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((1 : Fin 2) >> r)))
  | 0, _, _ => rfl
  | n + 1, L, r => by
    have h1 := step_B_011_once L (rep011 n r)
    have h2 := sweep_B_011 n (pushL011 L) r
    have h := multiStep_trans h1 h2
    rw [show 5 + 5 * n = 5 * (n + 1) by omega] at h
    simpa [rep011, pushL011Rep] using h

/-- Multi-record `List`-inductive `.mBR` sweep draining leading `(.R011, d2)` records after `(.R1, 1)`. -/
def sweepBR011Go : List (TokR × ℕ) → ℕ → List (TokL × ℕ) →
    ℕ × List (TokL × ℕ) × List (TokR × ℕ)
  | [], acc, L => (acc, L, [])
  | (.R011, d2) :: Rs, acc, L =>
    sweepBR011Go Rs (acc + 5 * (d2 + 1)) (pushL011Rep (d2 + 1) L)
  | (.R1, d2) :: Rs, acc, L => (acc, L, (.R1, d2) :: Rs)
  | (.R0, d2) :: Rs, acc, L => (acc, L, (.R0, d2) :: Rs)

theorem reach_sweepBR011Go (Rs : List (TokR × ℕ)) :
    ∀ (acc : ℕ) (L : List (TokL × ℕ)) (c0 : Cfg (Fin 2) (Fin 6)),
      multiStep target_tm c0 acc = some (evalMacroCfg .mBR L ((.R1, 1) :: Rs)) →
      acc ≤ (sweepBR011Go Rs acc L).1 ∧
        multiStep target_tm c0 (sweepBR011Go Rs acc L).1 =
          some (evalMacroCfg .mBR (sweepBR011Go Rs acc L).2.1
            ((.R1, 1) :: (sweepBR011Go Rs acc L).2.2)) := by
  induction Rs with
  | nil =>
    intro acc _ _ hacc
    exact ⟨Nat.le_refl acc, hacc⟩
  | cons r rest ih =>
    intro acc L c0 hacc
    rcases r with ⟨tk, d2⟩
    cases tk with
    | R1 => exact ⟨Nat.le_refl acc, hacc⟩
    | R0 => exact ⟨Nat.le_refl acc, hacc⟩
    | R011 =>
      simp only [sweepBR011Go]
      have hst : multiStep target_tm (evalMacroCfg .mBR L ((.R1, 1) :: (.R011, d2) :: rest))
          (5 * (d2 + 1)) =
          some (evalMacroCfg .mBR (pushL011Rep (d2 + 1) L) ((.R1, 1) :: rest)) := by
        dsimp only [evalMacroCfg, encSideR, encTokR, rep1]
        exact sweep_B_011 (d2 + 1) L (encSideR rest)
      obtain ⟨_, hr⟩ := ih (acc + 5 * (d2 + 1)) (pushL011Rep (d2 + 1) L) c0
        (multiStep_trans hacc hst)
      exact ⟨by omega, hr⟩

theorem sweepBR011Go_valid (Rs : List (TokR × ℕ)) :
    ∀ (acc : ℕ) (L : List (TokL × ℕ)),
      validL L = true → validR ((.R1, 1) :: Rs) = true →
      validL (sweepBR011Go Rs acc L).2.1 = true ∧
      validR ((.R1, 1) :: (sweepBR011Go Rs acc L).2.2) = true ∧
      (∀ d rest, (sweepBR011Go Rs acc L).2.2 ≠ (.R011, d) :: rest) := by
  induction Rs with
  | nil =>
    intro _ _ hL hR
    exact ⟨hL, hR, fun _ _ h => by cases h⟩
  | cons r rest ih =>
    intro acc L hL hR
    rcases r with ⟨tk, d2⟩
    cases tk with
    | R1 => exact ⟨hL, hR, fun _ _ h => by cases h⟩
    | R0 => exact ⟨hL, hR, fun _ _ h => by cases h⟩
    | R011 =>
      simp only [sweepBR011Go]
      have hv011 : validR ((.R011, d2) :: rest) = true := validR_tail hR
      have hR' : validR ((.R1, 1) :: rest) = true := by
        rcases validR_cons_R011_cases hv011 with rfl | ⟨_, _, rfl, hv2⟩
        · rfl
        · simp [validR, hv2]
      exact ih (acc + 5 * (d2 + 1)) (pushL011Rep (d2 + 1) L)
        (validL_pushL011Rep (d2 + 1) hL) hR'

private theorem chain_B0C0D0_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> (default : ListBlank (Fin 2))) 3 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) <{{(0 : Fin 6)}}
        (default : ListBlank (Fin 2))) := by
  have s1 := step_B0_R_default ((1 : Fin 2) >> l)
  have s2 := step_C0_R_default ((0 : Fin 2) >> ((1 : Fin 2) >> l))
  have c2 := multiStep_trans s1 s2
  exact mtrans_eq c2 (step_D0_R_default _)

private theorem chain_B0C0D0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) 3 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) <{{(0 : Fin 6)}}
        ((0 : Fin 2) >> r)) := by
  have s1 := step_B0_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((0 : Fin 2) >> r))
  have s2 := step_C0_R ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  have c2 := multiStep_trans s1 s2
  exact mtrans_eq c2 (step_D0_R _ r)

private theorem chain_B0C0D1F1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) 4 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> l)) <{{(0 : Fin 6)}}
        ((1 : Fin 2) >> ((0 : Fin 2) >> r))) := by
  have s1 := step_B0_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  have s2 := step_C0_R ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have s3 := step_D1_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) r
  have c2 := multiStep_trans s1 s2
  have c3 := multiStep_trans c2 s3
  exact mtrans_eq c3 (step_F1_L _ _)

private theorem chain_B1C0D0_default (l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) 3 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) <{{(0 : Fin 6)}}
        (default : ListBlank (Fin 2))) := by
  have s1 := step_B1_R ((1 : Fin 2) >> l) (default : ListBlank (Fin 2))
  have s2 := step_C0_R_default ((1 : Fin 2) >> ((1 : Fin 2) >> l))
  have c2 := multiStep_trans s1 s2
  exact mtrans_eq c2 (step_D0_R_default _)

private theorem chain_B1C0D0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) 3 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) <{{(0 : Fin 6)}}
        ((0 : Fin 2) >> r)) := by
  have s1 := step_B1_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((0 : Fin 2) >> r))
  have s2 := step_C0_R ((1 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  have c2 := multiStep_trans s1 s2
  exact mtrans_eq c2 (step_D0_R _ r)

private theorem chain_B1C0D1F1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) 4 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> l)) <{{(0 : Fin 6)}}
        ((1 : Fin 2) >> ((0 : Fin 2) >> r))) := by
  have s1 := step_B1_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  have s2 := step_C0_R ((1 : Fin 2) >> ((1 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have s3 := step_D1_R ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) r
  have c2 := multiStep_trans s1 s2
  have c3 := multiStep_trans c2 s3
  exact mtrans_eq c3 (step_F1_L _ _)

private theorem chain_B1C1E0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))) 3 =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l)))) {{(5 : Fin 6)}}> r) := by
  have s1 := step_B1_R ((1 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> r))
  have s2 := step_C1_R ((1 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  have s3 := step_E0_R ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) r
  have c2 := multiStep_trans s1 s2
  exact mtrans_eq c2 s3

private theorem chain_B0C1E0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))) 3 =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l)))) {{(5 : Fin 6)}}> r) := by
  have s1 := step_B0_R ((1 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> r))
  have s2 := step_C1_R ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  have s3 := step_E0_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) r
  have c2 := multiStep_trans s1 s2
  exact mtrans_eq c2 s3

private theorem chain_F_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{(5 : Fin 6)}}>
        ((0 : Fin 2) >> ((1 : Fin 2) >> r))) 5 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> l))) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> r)) := by
  have s1 := step_F0_R ((0 : Fin 2) >> ((0 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have s2 := step_A1_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) r
  have s3 := step_D1_L ((0 : Fin 2) >> ((0 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have s4 := step_F0_L ((0 : Fin 2) >> l) ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  have s5 := step_A0_R ((1 : Fin 2) >> ((0 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have c2 := multiStep_trans s1 s2
  have c3 := multiStep_trans c2 s3
  have c4 := multiStep_trans c3 s4
  exact mtrans_eq c4 s5

private theorem chain_F_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{(5 : Fin 6)}}>
        ((0 : Fin 2) >> ((0 : Fin 2) >> r))) 2 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) {{(1 : Fin 6)}}> r) := by
  have s1 := step_F0_R ((0 : Fin 2) >> ((0 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  have s2 := step_A0_R ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) r
  exact mtrans_eq s1 s2

private theorem chain_F_00000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{(5 : Fin 6)}}>
        ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))))) 5 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >>
        ((0 : Fin 2) >> ((0 : Fin 2) >> l)))))) <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  have c2 := chain_F_00 l ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))
  have c3 := chain_B0C0D0 ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l))) r
  exact mtrans_eq c2 c3

private theorem halt_from_B_011 (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm (l {{(1 : Fin 6)}}>
        ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))) 2 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  have s1 := step_B0_R l ((1 : Fin 2) >> ((1 : Fin 2) >> r))
  have s2 := step_C1_R ((0 : Fin 2) >> l) ((1 : Fin 2) >> r)
  refine ⟨_, mtrans_eq s1 s2, ?_⟩
  rw [step_E1_R_none]; rfl

private theorem halt_from_F_00_011 (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{(5 : Fin 6)}}>
        ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))))) 4 =
          some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  have c2 := chain_F_00 l ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))
  obtain ⟨cfg_h, h2, hnone⟩ := halt_from_B_011
    ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> l)))) r
  exact ⟨cfg_h, mtrans_eq c2 h2, hnone⟩

-- ============================================================================
-- 4. Blank-Tape Entry & Segmented System Closure (`segmented_step_sound`)
-- ============================================================================

def s₀ : SegState := mkSegState .mBR [] []

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  rw [show s₀ = mkSegState .mBR [] [] from rfl, evalCfg_mkSegState]
  have h0 : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
      ⟨some 0, ⟨0, default, default⟩⟩ := rfl
  rw [h0]
  simp only [multiStep, Function.iterate_one, Option.bind_some, step, target_tm, Option.map_some,
    Tape.write, Tape.move, head_default_zero, tail_default_eq, evalMacroCfg, encSideL, encSideR]

private theorem packStep {c : Cfg (Fin 2) (Fin 6)} {k : ℕ} {m' : SegMode}
    {L' : List (TokL × ℕ)} {R' : List (TokR × ℕ)} (hk : 0 < k)
    (hms : multiStep target_tm c k = some (evalMacroCfg m' L' R'))
    (hv' : validState m' L' R' = true) :
    ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  ⟨evalCfg (mkSegState m' L' R'),
    ⟨k, hk, by rwa [evalCfg_mkSegState]⟩,
    Or.inl ⟨mkSegState m' L' R', ⟨L', rfl, hv'⟩, rfl⟩⟩

private theorem step_sound_finishF {c : Cfg (Fin 2) (Fin 6)} {k3 : ℕ}
    {L_mid : List (TokL × ℕ)} {R_tail : List (TokR × ℕ)} {d : ℕ}
    (hk3 : 0 < k3)
    (hvLm : validL L_mid = true) (hokLm : okForFinishF L_mid = true)
    (hvR : validR ((.R0, d) :: R_tail) = true)
    (h3 : multiStep target_tm c k3 =
      some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
        (rep0 d (encSideR R_tail)))) :
    ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have hvL00 : validL (pushL0 0 L_mid) = true := validL_pushL0_of_okForFinishF (by decide) hvLm hokLm
  have hvL01 : validL (pushL0 1 L_mid) = true := validL_pushL0_of_okForFinishF (by decide) hvLm hokLm
  match d with
  | 0 =>
    rcases validR_cons_R0_cases hvR with ⟨Rs, rfl, hv1⟩ | ⟨z, Rs, rfl, hv011⟩
    · have hstep := step_F1_R ((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) (encSideR Rs)
      have h3' : multiStep target_tm c k3 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
            ((1 : Fin 2) >> encSideR Rs)) := by
        simpa [rep0, encSideR, encTokR, rep1] using h3
      have hms : multiStep target_tm c (k3 + 1) =
          some (evalMacroCfg .mAL (pushL0 1 L_mid) ((.R1, 0) :: Rs)) := by
        simpa [evalMacroCfg, encL_pushL0, rep0, encSideR, encTokR, rep1] using
          multiStep_trans h3' hstep
      exact packStep (by omega) hms (by simp [validState, hvL01, hv1, notR11])
    · have h3' : multiStep target_tm c k3 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
            ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 z (encSideR Rs))))) := by
        simpa [rep0, encSideR, encTokR, rep011] using h3
      have hc5 := chain_F_01 (encSideL L_mid) ((1 : Fin 2) >> rep011 z (encSideR Rs))
      have h8 := multiStep_trans h3' hc5
      have h8' : multiStep target_tm c (k3 + 5) =
          some (((1 : Fin 2) >> encSideL (pushL1 0 (pushL0 0 L_mid))) {{(1 : Fin 6)}}>
            ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 z (encSideR Rs)))) := by
        simpa [encL_pushL1, encL_pushL0, rep1, rep0] using h8
      have hsw := sweep_B_011 z (pushL1 0 (pushL0 0 L_mid)) (encSideR Rs)
      have hms : multiStep target_tm c (k3 + 5 + 5 * z) =
          some (evalMacroCfg .mBR (pushL011Rep z (pushL1 0 (pushL0 0 L_mid))) ((.R1, 1) :: Rs)) := by
        simpa [evalMacroCfg, encSideR, encTokR, rep1] using multiStep_trans h8' hsw
      have hvR' : validR ((.R1, 1) :: Rs) = true := by
        rcases validR_cons_R011_cases hv011 with rfl | ⟨_, _, rfl, hv2⟩
        · rfl
        · simp [validR, hv2]
      exact packStep (by omega) hms
        (by simp [validState, validL_pushL011Rep z (validL_pushL1 0 hvL00), hvR'])
  | 1 =>
    rcases validR_cons_R0_cases hvR with ⟨Rs, rfl, hv1⟩ | ⟨z, Rs, rfl, hv011⟩
    · have h3' : multiStep target_tm c k3 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
            ((0 : Fin 2) >> ((1 : Fin 2) >> encSideR Rs))) := by
        simpa [rep0, encSideR, encTokR, rep1] using h3
      have hms : multiStep target_tm c (k3 + 5) =
          some (evalMacroCfg .mBR (pushL1 0 (pushL0 0 L_mid)) ((.R1, 0) :: Rs)) := by
        simpa [evalMacroCfg, encL_pushL1, encL_pushL0, rep1, rep0, encSideR, encTokR] using
          multiStep_trans h3' (chain_F_01 _ _)
      exact packStep (by omega) hms
        (by simp [validState, validL_pushL1 0 hvL00, hv1])
    · have h3' : multiStep target_tm c k3 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
            ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >>
              rep011 z (encSideR Rs)))))) := by
        simpa [rep0, encSideR, encTokR, rep011] using h3
      have h5 := multiStep_trans h3' (chain_F_00 _ _)
      have h5' : multiStep target_tm c (k3 + 2) =
          some (((1 : Fin 2) >> encSideL (pushL1 0 (pushL0 1 L_mid))) {{(1 : Fin 6)}}>
            ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 z (encSideR Rs)))) := by
        simpa [encL_pushL1, encL_pushL0, rep1, rep0] using h5
      have hsw := sweep_B_011 z (pushL1 0 (pushL0 1 L_mid)) (encSideR Rs)
      have hms : multiStep target_tm c (k3 + 2 + 5 * z) =
          some (evalMacroCfg .mBR (pushL011Rep z (pushL1 0 (pushL0 1 L_mid))) ((.R1, 1) :: Rs)) := by
        simpa [evalMacroCfg, encSideR, encTokR, rep1] using multiStep_trans h5' hsw
      have hvR' : validR ((.R1, 1) :: Rs) = true := by
        rcases validR_cons_R011_cases hv011 with rfl | ⟨_, _, rfl, hv2⟩
        · rfl
        · simp [validR, hv2]
      exact packStep (by omega) hms
        (by simp [validState, validL_pushL011Rep z (validL_pushL1 0 hvL01), hvR'])
  | 2 =>
    rcases validR_cons_R0_cases hvR with ⟨Rs, rfl, hv1⟩ | ⟨z, Rs, rfl, _⟩
    · have h3' : multiStep target_tm c k3 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
            ((0 : Fin 2) >> ((0 : Fin 2) >> encSideR ((.R1, 0) :: Rs)))) := by
        simpa [rep0] using h3
      have hms : multiStep target_tm c (k3 + 2) =
          some (evalMacroCfg .mBR (pushL1 0 (pushL0 1 L_mid)) ((.R1, 0) :: Rs)) := by
        simpa [evalMacroCfg, encL_pushL1, encL_pushL0, rep1, rep0] using
          multiStep_trans h3' (chain_F_00 _ _)
      exact packStep (by omega) hms
        (by simp [validState, validL_pushL1 0 hvL01, hv1])
    · have h3' : multiStep target_tm c k3 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
            ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >>
              rep011 z (encSideR Rs))))))) := by
        simpa [rep0, encSideR, encTokR, rep011] using h3
      obtain ⟨cfg_h, h4, hst⟩ := halt_from_F_00_011 (encSideL L_mid) (rep011 z (encSideR Rs))
      exact ⟨cfg_h, ⟨k3 + 4, by omega, multiStep_trans h3' h4⟩, Or.inr hst⟩
  | 3 =>
    have h3' : multiStep target_tm c k3 =
        some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
          ((0 : Fin 2) >> ((0 : Fin 2) >> encSideR ((.R0, 0) :: R_tail)))) := by
      simpa [rep0, encSideR, encTokR] using h3
    have hms : multiStep target_tm c (k3 + 2) =
        some (evalMacroCfg .mBR (pushL1 0 (pushL0 1 L_mid)) ((.R0, 0) :: R_tail)) := by
      simpa [evalMacroCfg, encL_pushL1, encL_pushL0, rep1, rep0] using
        multiStep_trans h3' (chain_F_00 _ _)
    exact packStep (by omega) hms
      (by simp [validState, validL_pushL1 0 hvL01, validR_R0_any hvR])
  | 4 =>
    have h3' : multiStep target_tm c k3 =
        some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
          ((0 : Fin 2) >> ((0 : Fin 2) >> encSideR ((.R0, 1) :: R_tail)))) := by
      simpa [rep0, encSideR, encTokR] using h3
    have hms : multiStep target_tm c (k3 + 2) =
        some (evalMacroCfg .mBR (pushL1 0 (pushL0 1 L_mid)) ((.R0, 1) :: R_tail)) := by
      simpa [evalMacroCfg, encL_pushL1, encL_pushL0, rep1, rep0] using
        multiStep_trans h3' (chain_F_00 _ _)
    exact packStep (by omega) hms
      (by simp [validState, validL_pushL1 0 hvL01, validR_R0_any hvR])
  | d' + 5 =>
    have h3' : multiStep target_tm c k3 =
        some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL L_mid)) {{(5 : Fin 6)}}>
          ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
            rep0 d' (encSideR R_tail))))))) := by
      simpa [rep0] using h3
    have hc5 := chain_F_00000 (encSideL L_mid) (rep0 d' (encSideR R_tail))
    have hms : multiStep target_tm c (k3 + 5) =
        some (evalMacroCfg .mAL
          (pushL1 0 (pushL0 0 (pushL1 1 (pushL0 1 L_mid)))) ((.R0, d') :: R_tail)) := by
      simpa [evalMacroCfg, encL_pushL1, encL_pushL0, encSideR, encTokR, rep1, rep0] using
        multiStep_trans h3' hc5
    have hvL_out : validL (pushL1 0 (pushL0 0 (pushL1 1 (pushL0 1 L_mid)))) = true :=
      validL_pushL1 0 (validL_pushL0_of_headIsL1 (by decide)
        (validL_pushL1 1 hvL01) (headIsL1_pushL1 1 _))
    exact packStep (by omega) hms
      (by simp [validState, hvL_out, validR_R0_any hvR, notR11])

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  obtain ⟨L, hsp, hv⟩ := hs
  rw [evalCfg_eq_macro hsp]
  rcases s with ⟨m, _, _, R⟩
  dsimp only at hv ⊢
  simp only [validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, hvM⟩
  cases m with
  | mAL =>
    have hnR : notR11 R = true := hvM
    cases L with
    | nil =>
      have hms : multiStep target_tm (evalMacroCfg .mAL [] R) 1 =
          some (evalMacroCfg .mBR [] R) := by
        simpa [evalMacroCfg, encSideL] using step_A0_L_default (encSideR R)
      exact packStep (by decide) hms (by simp [validState, validL, hvR])
    | cons rL Ls =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | L0 =>
        have hms : multiStep target_tm (evalMacroCfg .mAL ((.L0, d) :: Ls) R) 1 =
            some (evalMacroCfg .mBR (tailL0 d Ls) R) := by
          dsimp only [evalMacroCfg]; rw [encL_tailL0]; exact step_A0_L _ _
        exact packStep (by decide) hms
          (by simp [validState, validL_tailL0 le_rfl hvL, hvR])
      | L1 =>
        have hdm : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
        have hdiv : 3 * (d / 3) + d % 3 = d := Nat.div_add_mod d 3
        rcases hdm with hrem0 | hrem1 | hrem2
        · -- rem = 0
          have hsw := sweep_A_ones (d / 3) ((1 : Fin 2) >> encSideL Ls) R
          have henc : encSideL ((.L1, d) :: Ls) =
              rep1 (3 * (d / 3)) ((1 : Fin 2) >> encSideL Ls) := by
            simp only [encSideL, encTokL]
            rw [show d + 1 = 3 * (d / 3) + 1 by omega, rep1_add]
            rfl
          have hA1 := step_A1_L (encSideL Ls) (encSideR (pushR101Rep (d / 3) R))
          have hsw' : multiStep target_tm (evalMacroCfg .mAL ((.L1, d) :: Ls) R) (3 * (d / 3)) =
              some (((1 : Fin 2) >> encSideL Ls) <{{(0 : Fin 6)}}
                encSideR (pushR101Rep (d / 3) R)) := by
            dsimp only [evalMacroCfg]; rwa [← henc] at hsw
          have h3q1 := multiStep_trans hsw' hA1
          obtain ⟨hvRm, hnRm⟩ := validR_pushR101Rep (d / 3) hvR hnR
          have hvRd : validR (pushR0 0 (pushR1_0 (pushR101Rep (d / 3) R))) = true :=
            validR_pushR0 0 (validR_pushR1_0 hvRm hnRm)
          have hnRd : notR11 (pushR0 0 (pushR1_0 (pushR101Rep (d / 3) R))) = true :=
            notR11_pushR0 0 _
          rcases validL_cons_L1_cases hvL with rfl | ⟨b, Ls2, rfl, hv0⟩
          · have hD0 := step_D0_L_default ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))
            have hms : multiStep target_tm (evalMacroCfg .mAL [(.L1, d)] R) (3 * (d / 3) + 2) =
                some (evalMacroCfg .mAL [] (pushR0 0 (pushR1_0 (pushR101Rep (d / 3) R)))) := by
              have h3q2 := mtrans_eq (k := 3 * (d / 3) + 2) h3q1 hD0
              simpa [evalMacroCfg, encSideL, encR_pushR0, encR_pushR1_0, rep0] using h3q2
            exact packStep (by omega) hms (by simp [validState, validL, hvRd, hnRd])
          · cases b with
            | zero =>
              have h3q1' : multiStep target_tm
                  (evalMacroCfg .mAL ((.L1, d) :: (.L0, 0) :: Ls2) R) (3 * (d / 3) + 1) =
                  some (((0 : Fin 2) >> encSideL Ls2) <{{(3 : Fin 6)}}
                    ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))) := by
                simpa [encSideL, encTokL, rep0] using h3q1
              have hD0 := step_D0_L (encSideL Ls2) ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))
              have hms : multiStep target_tm
                  (evalMacroCfg .mAL ((.L1, d) :: (.L0, 0) :: Ls2) R) (3 * (d / 3) + 2) =
                  some (evalMacroCfg .mAL Ls2 (pushR0 0 (pushR1_0 (pushR101Rep (d / 3) R)))) := by
                have h3q2 := mtrans_eq (k := 3 * (d / 3) + 2) h3q1' hD0
                simpa [evalMacroCfg, encR_pushR0, encR_pushR1_0, rep0] using h3q2
              exact packStep (by omega) hms (by simp [validState, validL_tail hv0, hvRd, hnRd])
            | succ b' =>
              have hL0 : encSideL ((.L0, b' + 1) :: Ls2) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> encSideL (tailL0 b' Ls2)) := by
                cases b' <;> simp [tailL0, encSideL, encTokL, rep0]
              have h3q1' : multiStep target_tm
                  (evalMacroCfg .mAL ((.L1, d) :: (.L0, b' + 1) :: Ls2) R) (3 * (d / 3) + 1) =
                  some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL (tailL0 b' Ls2))) <{{(3 : Fin 6)}}
                    ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))) := by
                simpa [hL0] using h3q1
              have hD0 := step_D0_L ((0 : Fin 2) >> encSideL (tailL0 b' Ls2))
                ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))
              have h3q2 := multiStep_trans h3q1' hD0
              have hA0 := step_A0_L (encSideL (tailL0 b' Ls2))
                ((0 : Fin 2) >> ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R)))
              have hms : multiStep target_tm
                  (evalMacroCfg .mAL ((.L1, d) :: (.L0, b' + 1) :: Ls2) R) (3 * (d / 3) + 3) =
                  some (evalMacroCfg .mBR (tailL0 b' Ls2)
                    (pushR0 0 (pushR1_0 (pushR101Rep (d / 3) R)))) := by
                have h3q3 := mtrans_eq (k := 3 * (d / 3) + 3) h3q2 hA0
                simpa [evalMacroCfg, encR_pushR0, encR_pushR1_0, rep0] using h3q3
              exact packStep (by omega) hms
                (by simp [validState, validL_tailL0 (Nat.le_succ b') hv0, hvRd])
        · -- rem = 1
          obtain ⟨hpop_enc, hpop_v⟩ := after_L1_popZeroL hvL
          have henc : encSideL ((.L1, d) :: Ls) =
              rep1 (3 * (d / 3))
                ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSideL (popZeroL Ls)))) := by
            simp only [encSideL, encTokL]
            rw [show d + 1 = 3 * (d / 3) + 2 by omega, rep1_add, hpop_enc]
            rfl
          have hsw := sweep_A_ones (d / 3)
            ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSideL (popZeroL Ls)))) R
          have hsw' : multiStep target_tm (evalMacroCfg .mAL ((.L1, d) :: Ls) R) (3 * (d / 3)) =
              some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSideL (popZeroL Ls))))
                <{{(0 : Fin 6)}} encSideR (pushR101Rep (d / 3) R)) := by
            dsimp only [evalMacroCfg]; rwa [← henc] at hsw
          have s1 := step_A1_L ((1 : Fin 2) >> ((0 : Fin 2) >> encSideL (popZeroL Ls)))
            (encSideR (pushR101Rep (d / 3) R))
          have s2 := step_D1_L ((0 : Fin 2) >> encSideL (popZeroL Ls))
            ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))
          have s3 := step_F0_L (encSideL (popZeroL Ls))
            ((0 : Fin 2) >> ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R)))
          have s4 := step_A0_R ((1 : Fin 2) >> encSideL (popZeroL Ls))
            ((1 : Fin 2) >> encSideR (pushR101Rep (d / 3) R))
          have c1 := multiStep_trans hsw' s1
          have c2 := multiStep_trans c1 s2
          have c3 := multiStep_trans c2 s3
          have hms : multiStep target_tm (evalMacroCfg .mAL ((.L1, d) :: Ls) R) (3 * (d / 3) + 4) =
              some (evalMacroCfg .mBR (pushL1 0 (popZeroL Ls))
                (pushR1_0 (pushR101Rep (d / 3) R))) := by
            have c4 := mtrans_eq (k := 3 * (d / 3) + 4) c3 s4
            simpa [evalMacroCfg, encL_pushL1, encR_pushR1_0, rep1] using c4
          obtain ⟨hvRm, hnRm⟩ := validR_pushR101Rep (d / 3) hvR hnR
          exact packStep (by omega) hms
            (by simp [validState, validL_pushL1 0 hpop_v, validR_pushR1_0 hvRm hnRm])
        · -- rem = 2
          have hsw := sweep_A_ones (d / 3 + 1) (encSideL Ls) R
          have henc : encSideL ((.L1, d) :: Ls) = rep1 (3 * (d / 3 + 1)) (encSideL Ls) := by
            simp only [encSideL, encTokL]
            rw [show d + 1 = 3 * (d / 3 + 1) by omega]
          have hms : multiStep target_tm (evalMacroCfg .mAL ((.L1, d) :: Ls) R) (3 * (d / 3) + 3) =
              some (evalMacroCfg .mAL Ls (pushR101Rep (d / 3 + 1) R)) := by
            dsimp only [evalMacroCfg]
            rw [← henc, show 3 * (d / 3 + 1) = 3 * (d / 3) + 3 by omega] at hsw
            exact hsw
          obtain ⟨hvR', hnR'⟩ := validR_pushR101Rep (d / 3 + 1) hvR hnR
          exact packStep (by omega) hms (by simp [validState, validL_tail hvL, hvR', hnR'])
  | mBR =>
    cases R with
    | nil =>
      have c3 := chain_B0C0D0_default (encSideL L)
      have hms : multiStep target_tm (evalMacroCfg .mBR L []) 3 =
          some (evalMacroCfg .mAL (pushL1 0 (pushL0 0 (pushL1 0 L))) []) := by
        simpa [evalMacroCfg, encL_pushL1, encL_pushL0, encSideR, rep1, rep0] using c3
      have hvL' : validL (pushL1 0 (pushL0 0 (pushL1 0 L))) = true :=
        validL_pushL1 0 (validL_pushL0_of_headIsL1 (by decide)
          (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L))
      exact packStep (by decide) hms (by simp [validState, hvL', validR, notR11])
    | cons r1 R1 =>
      rcases r1 with ⟨t1, d1⟩
      cases t1 with
      | R011 =>
        obtain ⟨cfg_h, h2, hst⟩ := halt_from_B_011 ((1 : Fin 2) >> encSideL L)
          (rep011 d1 (encSideR R1))
        exact ⟨cfg_h, ⟨2, by decide, by simpa [evalMacroCfg, encSideR, encTokR, rep011] using h2⟩,
          Or.inr hst⟩
      | R1 =>
        obtain ⟨hd1, hR1⟩ := validR_cons_R1_cases hvR
        cases d1 with
        | zero =>
          rcases hR1 with rfl | ⟨d2, R2, rfl, hv011⟩ | ⟨d2, R2, rfl, hv0⟩
          · -- (.R1, 0) :: []
            have c3 := chain_B1C0D0_default (encSideL L)
            have hms : multiStep target_tm (evalMacroCfg .mBR L [(.R1, 0)]) 3 =
                some (evalMacroCfg .mAL (pushL1 2 L) []) := by
              simpa [evalMacroCfg, encL_pushL1, encSideR, encTokR, rep1] using c3
            exact packStep (by decide) hms
              (by simp [validState, validL_pushL1 2 hvL, validR, notR11])
          · -- (.R1, 0) :: (.R011, d2) :: R2
            have c4 := chain_B1C0D1F1 (encSideL L) ((1 : Fin 2) >> encSideR (tailR011 d2 R2))
            have hms : multiStep target_tm (evalMacroCfg .mBR L ((.R1, 0) :: (.R011, d2) :: R2)) 4 =
                some (evalMacroCfg .mAL (pushL1 1 L)
                  ((.R1, 0) :: (.R0, 0) :: (.R1, 0) :: tailR011 d2 R2)) := by
              dsimp only [evalMacroCfg]
              rw [encSideR, encTokR, encR_tailR011, encL_pushL1]
              simpa [encSideR, encTokR, rep1, rep0] using c4
            exact packStep (by decide) hms
              (by simp [validState, validL_pushL1 1 hvL,
                validR_R1_R0_R1_tailR011 hv011, notR11])
          · -- (.R1, 0) :: (.R0, d2) :: R2
            cases d2 with
            | zero =>
              rcases validR_cons_R0_cases hv0 with ⟨R3, rfl, hv1⟩ | ⟨d3, R3, rfl, hv011⟩
              · -- (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: R3
                have hnotR3 : ∀ a r, R3 ≠ (.R1, a) :: r := by
                  intro a r heq; subst heq
                  rcases (validR_cons_R1_cases hv1).2 with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
                have c4 := chain_B1C0D1F1 (encSideL L) (encSideR R3)
                have hms : multiStep target_tm
                    (evalMacroCfg .mBR L ((.R1, 0) :: (.R0, 0) :: (.R1, 0) :: R3)) 4 =
                    some (evalMacroCfg .mAL (pushL1 1 L) (pushR1_0 (pushR0 0 R3))) := by
                  dsimp only [evalMacroCfg]
                  rw [encL_pushL1, encR_pushR1_0, encR_pushR0]
                  simpa [encSideR, encTokR, rep1, rep0] using c4
                have hvR' := validR_pushR1_0 (validR_pushR0 0 (validR_tail hv1)) (notR11_pushR0 0 R3)
                have hnR' : notR11 (pushR1_0 (pushR0 0 R3)) = true := by
                  cases R3 with
                  | nil => rfl
                  | cons r _ => rcases r with ⟨t, _⟩; cases t with
                    | R1 => exact absurd rfl (hnotR3 _ _)
                    | R011 => rfl
                    | R0 => rfl
                exact packStep (by decide) hms
                  (by simp [validState, validL_pushL1 1 hvL, hvR', hnR'])
              · -- (.R1, 0) :: (.R0, 0) :: (.R011, d3) :: R3
                have c3 := chain_B1C0D0 (encSideL L)
                  ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 d3 (encSideR R3)))
                have hms : multiStep target_tm
                    (evalMacroCfg .mBR L ((.R1, 0) :: (.R0, 0) :: (.R011, d3) :: R3)) 3 =
                    some (evalMacroCfg .mAL (pushL1 2 L) ((.R011, d3) :: R3)) := by
                  dsimp only [evalMacroCfg]
                  rw [encL_pushL1]
                  simpa [encSideR, encTokR, rep1, rep0, rep011] using c3
                exact packStep (by decide) hms
                  (by simp [validState, validL_pushL1 2 hvL, hv011, notR11])
            | succ d2' =>
              have c3 := chain_B1C0D0 (encSideL L) (rep0 d2' (encSideR R2))
              have hms : multiStep target_tm
                  (evalMacroCfg .mBR L ((.R1, 0) :: (.R0, d2' + 1) :: R2)) 3 =
                  some (evalMacroCfg .mAL (pushL1 2 L) ((.R0, d2') :: R2)) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL1]
                simpa [encSideR, encTokR, rep1, rep0] using c3
              exact packStep (by decide) hms
                (by simp [validState, validL_pushL1 2 hvL, validR_R0_any hv0, notR11])
        | succ d1' =>
          cases d1' with
          | succ _ => omega
          | zero =>
            -- (.R1, 1) :: R1: contract all leading (.R011, d2) via reach_sweepBR011Go!
            obtain ⟨_, hsw⟩ := reach_sweepBR011Go R1 0 L (evalMacroCfg .mBR L ((.R1, 1) :: R1)) rfl
            obtain ⟨hvL1, hvR1, hnot011⟩ := sweepBR011Go_valid R1 0 L hvL hvR
            set cSw := (sweepBR011Go R1 0 L).1
            set L1 := (sweepBR011Go R1 0 L).2.1
            rcases hRs1 : (sweepBR011Go R1 0 L).2.2 with _ | ⟨⟨t2, d2⟩, R2⟩
            · rw [hRs1] at hsw hvR1
              have c3 := chain_B1C1E0 (encSideL L1) (default : ListBlank (Fin 2))
              have s4 := step_F0_R_default
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L1))))
              have s5 := step_A0_R_default
                ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSideL L1)))))
              have c4 := multiStep_trans c3 s4
              have c5 := multiStep_trans c4 s5
              have hms1 : multiStep target_tm (evalMacroCfg .mBR L1 [(.R1, 1)]) 5 =
                  some (evalMacroCfg .mBR (pushL1 0 (pushL0 1 (pushL1 1 L1))) []) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL1, encL_pushL0, encL_pushL1]
                simpa [encSideR, encTokR, rep1, rep0, zero_cons_default] using c5
              have hvL_out : validL (pushL1 0 (pushL0 1 (pushL1 1 L1))) = true :=
                validL_pushL1 0 (validL_pushL0_of_headIsL1 (by decide)
                  (validL_pushL1 1 hvL1) (headIsL1_pushL1 1 L1))
              exact packStep (k := cSw + 5) (by omega) (mtrans_eq hsw hms1)
                (by simp [validState, hvL_out, validR])
            · rw [hRs1] at hsw hvR1 hnot011
              cases t2 with
              | R011 => exact absurd rfl (hnot011 d2 R2)
              | R1 => simp [validR] at hvR1
              | R0 =>
                have hv0 : validR ((.R0, d2) :: R2) = true := validR_tail hvR1
                have c3 : multiStep target_tm
                    (evalMacroCfg .mBR L1 ((.R1, 1) :: (.R0, d2) :: R2)) 3 =
                    some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL (pushL1 1 L1))) {{(5 : Fin 6)}}>
                      (rep0 d2 (encSideR R2))) := by
                  dsimp only [evalMacroCfg]
                  rw [encL_pushL1]
                  simpa [encSideR, encTokR, rep1, rep0] using
                    chain_B1C1E0 (encSideL L1) (rep0 d2 (encSideR R2))
                have hok : okForFinishF (pushL1 1 L1) = true := by
                  cases L1 with
                  | nil => rfl
                  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl
                exact step_sound_finishF (k3 := cSw + 3) (by omega)
                  (validL_pushL1 1 hvL1) hok hv0 (mtrans_eq hsw c3)
      | R0 =>
        cases d1 with
        | zero =>
          rcases validR_cons_R0_cases hvR with ⟨R2, rfl, hv1⟩ | ⟨d2, R2, rfl, hv011⟩
          · -- (.R0, 0) :: (.R1, 0) :: R2
            rcases (validR_cons_R1_cases hv1).2 with rfl | ⟨d3, R3, rfl, hv011⟩ | ⟨d3, R3, rfl, hv0⟩
            · -- (.R0, 0) :: (.R1, 0) :: []
              have c3 := chain_B0C1E0 (encSideL L) (default : ListBlank (Fin 2))
              have s4 := step_F0_R_default
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encSideL L))))
              have s5 := step_A0_R_default
                ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encSideL L)))))
              have c4 := multiStep_trans c3 s4
              have c5 := multiStep_trans c4 s5
              have hms : multiStep target_tm (evalMacroCfg .mBR L [(.R0, 0), (.R1, 0)]) 5 =
                  some (evalMacroCfg .mBR (pushL1 0 (pushL0 2 (pushL1 0 L))) []) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL1, encL_pushL0, encL_pushL1]
                simpa [encSideR, encTokR, rep1, rep0, zero_cons_default] using c5
              have hvL' : validL (pushL1 0 (pushL0 2 (pushL1 0 L))) = true :=
                validL_pushL1 0 (validL_pushL0_of_headIsL1 (by decide)
                  (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L))
              exact packStep (by decide) hms (by simp [validState, hvL', validR])
            · -- (.R0, 0) :: (.R1, 0) :: (.R011, d3) :: R3
              have c3 := chain_B0C1E0 (encSideL L)
                ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 d3 (encSideR R3)))
              have s4 := step_F1_R
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encSideL L))))
                ((1 : Fin 2) >> rep011 d3 (encSideR R3))
              have s5 := step_A0_L
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encSideL L)))
                ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 d3 (encSideR R3)))
              have c4 := multiStep_trans c3 s4
              have c5 := multiStep_trans c4 s5
              have c5' : multiStep target_tm
                  (evalMacroCfg .mBR L ((.R0, 0) :: (.R1, 0) :: (.R011, d3) :: R3)) 5 =
                  some (((1 : Fin 2) >> encSideL (pushL0 1 (pushL1 0 L))) {{(1 : Fin 6)}}>
                    ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 d3 (encSideR R3)))) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL0, encL_pushL1]
                simpa [encSideR, encTokR, rep0, rep1, rep011] using c5
              have hsw := sweep_B_011 d3 (pushL0 1 (pushL1 0 L)) (encSideR R3)
              have hms : multiStep target_tm
                  (evalMacroCfg .mBR L ((.R0, 0) :: (.R1, 0) :: (.R011, d3) :: R3)) (5 + 5 * d3) =
                  some (evalMacroCfg .mBR
                    (pushL011Rep d3 (pushL0 1 (pushL1 0 L))) ((.R1, 1) :: R3)) := by
                simpa [evalMacroCfg, encSideR, encTokR, rep1] using multiStep_trans c5' hsw
              have hvR' : validR ((.R1, 1) :: R3) = true := by
                rcases validR_cons_R011_cases hv011 with rfl | ⟨_, _, rfl, hv2⟩
                · rfl
                · simp [validR, hv2]
              have hvL' : validL (pushL011Rep d3 (pushL0 1 (pushL1 0 L))) = true :=
                validL_pushL011Rep d3 (validL_pushL0_of_headIsL1 (by decide)
                  (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L))
              exact packStep (by omega) hms (by simp [validState, hvL', hvR'])
            · -- (.R0, 0) :: (.R1, 0) :: (.R0, d3) :: R3 -> finishF!
              have h3 : multiStep target_tm
                  (evalMacroCfg .mBR L ((.R0, 0) :: (.R1, 0) :: (.R0, d3) :: R3)) 3 =
                  some (((0 : Fin 2) >> ((0 : Fin 2) >> encSideL (pushL0 0 (pushL1 0 L))))
                    {{(5 : Fin 6)}}> (rep0 d3 (encSideR R3))) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL0, encL_pushL1]
                simpa [encSideR, encTokR, rep1, rep0] using
                  chain_B0C1E0 (encSideL L) (rep0 d3 (encSideR R3))
              have hok : okForFinishF (pushL0 0 (pushL1 0 L)) = true := by
                cases L with
                | nil => rfl
                | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl
              exact step_sound_finishF (k3 := 3) (by decide)
                (validL_pushL0_of_headIsL1 (by decide) (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L))
                hok hv0 h3
          · -- (.R0, 0) :: (.R011, d2) :: R2
            have c4 := chain_B0C0D1F1 (encSideL L) ((1 : Fin 2) >> encSideR (tailR011 d2 R2))
            have hms : multiStep target_tm (evalMacroCfg .mBR L ((.R0, 0) :: (.R011, d2) :: R2)) 4 =
                some (evalMacroCfg .mAL (pushL0 0 (pushL1 0 L))
                  ((.R1, 0) :: (.R0, 0) :: (.R1, 0) :: tailR011 d2 R2)) := by
              dsimp only [evalMacroCfg]
              rw [encSideR, encTokR, encR_tailR011, encL_pushL0, encL_pushL1]
              simpa [encSideR, encTokR, rep1, rep0] using c4
            have hvL' : validL (pushL0 0 (pushL1 0 L)) = true :=
              validL_pushL0_of_headIsL1 (by decide) (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L)
            exact packStep (by decide) hms
              (by simp [validState, hvL', validR_R1_R0_R1_tailR011 hv011, notR11])
        | succ d1' =>
          cases d1' with
          | zero =>
            rcases validR_cons_R0_cases hvR with ⟨R2, rfl, hv1⟩ | ⟨d2, R2, rfl, hv011⟩
            · -- (.R0, 1) :: (.R1, 0) :: R2
              have hnotR2 : ∀ a r, R2 ≠ (.R1, a) :: r := by
                intro a r heq; subst heq
                rcases (validR_cons_R1_cases hv1).2 with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
              have c4 := chain_B0C0D1F1 (encSideL L) (encSideR R2)
              have hms : multiStep target_tm
                  (evalMacroCfg .mBR L ((.R0, 1) :: (.R1, 0) :: R2)) 4 =
                  some (evalMacroCfg .mAL (pushL0 0 (pushL1 0 L)) (pushR1_0 (pushR0 0 R2))) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL0, encL_pushL1, encR_pushR1_0, encR_pushR0]
                simpa [encSideR, encTokR, rep1, rep0] using c4
              have hvR' := validR_pushR1_0 (validR_pushR0 0 (validR_tail hv1)) (notR11_pushR0 0 R2)
              have hnR' : notR11 (pushR1_0 (pushR0 0 R2)) = true := by
                cases R2 with
                | nil => rfl
                | cons r _ => rcases r with ⟨t, _⟩; cases t with
                  | R1 => exact absurd rfl (hnotR2 _ _)
                  | R011 => rfl
                  | R0 => rfl
              have hvL' : validL (pushL0 0 (pushL1 0 L)) = true :=
                validL_pushL0_of_headIsL1 (by decide) (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L)
              exact packStep (by decide) hms (by simp [validState, hvL', hvR', hnR'])
            · -- (.R0, 1) :: (.R011, d2) :: R2
              have c3 := chain_B0C0D0 (encSideL L)
                ((1 : Fin 2) >> ((1 : Fin 2) >> rep011 d2 (encSideR R2)))
              have hms : multiStep target_tm
                  (evalMacroCfg .mBR L ((.R0, 1) :: (.R011, d2) :: R2)) 3 =
                  some (evalMacroCfg .mAL (pushL1 0 (pushL0 0 (pushL1 0 L)))
                    ((.R011, d2) :: R2)) := by
                dsimp only [evalMacroCfg]
                rw [encL_pushL1, encL_pushL0, encL_pushL1]
                simpa [encSideR, encTokR, rep1, rep0, rep011] using c3
              have hvL' : validL (pushL1 0 (pushL0 0 (pushL1 0 L))) = true :=
                validL_pushL1 0 (validL_pushL0_of_headIsL1 (by decide)
                  (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L))
              exact packStep (by decide) hms (by simp [validState, hvL', hv011, notR11])
          | succ d1'' =>
            have c3 := chain_B0C0D0 (encSideL L) (rep0 d1'' (encSideR R1))
            have hms : multiStep target_tm (evalMacroCfg .mBR L ((.R0, d1'' + 2) :: R1)) 3 =
                some (evalMacroCfg .mAL (pushL1 0 (pushL0 0 (pushL1 0 L))) ((.R0, d1'') :: R1)) := by
              dsimp only [evalMacroCfg]
              rw [encL_pushL1, encL_pushL0, encL_pushL1]
              simpa [encSideR, encTokR, rep1, rep0] using c3
            have hvL' : validL (pushL1 0 (pushL0 0 (pushL1 0 L))) = true :=
              validL_pushL1 0 (validL_pushL0_of_headIsL1 (by decide)
                (validL_pushL1 0 hvL) (headIsL1_pushL1 0 L))
            exact packStep (by decide) hms
              (by simp [validState, hvL', validR_R0_any hvR, notR11])

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_modeSpec ValidSeg modeOf segsL segsR encSegL encSegR evalCfg
    [.mAL, .mBR]
    (by decide) (by decide) (fun m => by cases m <;> simp)
    modeSpec (fun m => by cases m <;> decide) (fun m => by cases m <;> decide)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ => ⟨Nat.le_succ 2, Nat.le_add_left 1 2⟩)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    s₀
    ⟨[], rfl, rfl⟩
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RFHHH_1RA1LA
