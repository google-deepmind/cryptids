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
# Busy Beaver Machine `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB---_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1RC0LE` (1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---, 1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---)
-- derived_from: suspects/partial/guarded/m_1rb0la_0lc0rd_0re1la_0rc1lb_1le0lf_1rdhhh/has_guarded_list_counter_reduction.lean (cl/1026895633)

open WordRunStack

/-- Four oriented segmented checkpoint modes (`q ∈ {A, B, C, E}`). -/
inductive SegMode where
  | mAL
  | mBR
  | mCR
  | mEL
  deriving DecidableEq

/-- Symmetric POZ frame tags: `.P` (`[1, 0]^{d+1}`), `.O` (`[1]^{d+2} ++ [0]`), `.Z` (`[0]^{d+1}`). -/
inductive Tok where
  | P
  | O
  | Z
  deriving DecidableEq

/-- Segmented system state `(mode, b, initL, R)` decomposing `L` into upper `.wordRun` stack `initL`
    above bottom unary `1^b` register `.reg [1] b`, paired with right `.wordRun` stack `R`. -/
abbrev SegState := SegMode × ℕ × List (Tok × ℕ) × List (Tok × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def tokFrames : Tok × ℕ → List (List (Fin 2) × ℕ)
  | (.P, d) => [([1, 0], d + 1)]
  | (.O, d) => [([1], d + 2), ([0], 1)]
  | (.Z, d) => [([0], d + 1)]

def stackFrames : List (Tok × ℕ) → List (List (Fin 2) × ℕ)
  | [] => []
  | r :: rs => tokFrames r ++ stackFrames rs

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (stackFrames s.2.2.1), .reg [1] s.2.1]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (stackFrames s.2.2.2)]

def encSegL (s : SegState) : ListBlank (Fin 2) :=
  evalSegmentedHalf (segsL s)

def encSegR (s : SegState) : ListBlank (Fin 2) :=
  evalSegmentedHalf (segsR s)

def modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .mAL => { q := 0, dir := .left, vL := .id [], vR := .id [1, 0] }
  | .mBR => { q := 1, dir := .right, vL := .id [1], vR := .id [] }
  | .mCR => { q := 2, dir := .right, vL := .id [0], vR := .id [0] }
  | .mEL => { q := 4, dir := .left, vL := .id [], vR := .id [] }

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

def rep10 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> ((0 : Fin 2) >> rep10 n t)

def rep01 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> ((1 : Fin 2) >> rep01 n t)

private theorem rep0_add : ∀ a b (t : ListBlank (Fin 2)), rep0 (a + b) t = rep0 a (rep0 b t)
  | 0, _, _ => by simp [rep0]
  | a + 1, b, t => by rw [Nat.succ_add, rep0, rep0, rep0_add a b t]

private theorem rep1_add : ∀ a b (t : ListBlank (Fin 2)), rep1 (a + b) t = rep1 a (rep1 b t)
  | 0, _, _ => by simp [rep1]
  | a + 1, b, t => by rw [Nat.succ_add, rep1, rep1, rep1_add a b t]

private theorem rep10_add : ∀ a b (t : ListBlank (Fin 2)), rep10 (a + b) t = rep10 a (rep10 b t)
  | 0, _, _ => by simp [rep10]
  | a + 1, b, t => by rw [Nat.succ_add, rep10, rep10, rep10_add a b t]

private theorem rep01_succ_eq (k : ℕ) (t : ListBlank (Fin 2)) :
    rep01 (k + 1) t = (0 : Fin 2) >> rep10 k ((1 : Fin 2) >> t) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    calc rep01 (m + 2) t
        = (0 : Fin 2) >> ((1 : Fin 2) >> rep01 (m + 1) t) := rfl
      _ = (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> rep10 m ((1 : Fin 2) >> t))) := by rw [ih]
      _ = (0 : Fin 2) >> rep10 (m + 1) ((1 : Fin 2) >> t) := rfl

private theorem rep0_cons_zero (n : ℕ) (t : ListBlank (Fin 2)) :
    rep0 n ((0 : Fin 2) >> t) = rep0 (n + 1) t := by
  induction n with
  | zero => rfl
  | succ m ih => simp [rep0, ih]

private theorem rep1_cons_one (n : ℕ) (t : ListBlank (Fin 2)) :
    rep1 n ((1 : Fin 2) >> t) = rep1 (n + 1) t := by
  induction n with
  | zero => rfl
  | succ m ih => simp [rep1, ih]

private theorem rep10_cons_10 (n : ℕ) (t : ListBlank (Fin 2)) :
    rep10 n ((1 : Fin 2) >> ((0 : Fin 2) >> t)) = rep10 (n + 1) t := by
  induction n with
  | zero => rfl
  | succ m ih => simp [rep10, ih]

private theorem rep01_cons_01 (n : ℕ) (t : ListBlank (Fin 2)) :
    rep01 n ((0 : Fin 2) >> ((1 : Fin 2) >> t)) = rep01 (n + 1) t := by
  induction n with
  | zero => rfl
  | succ m ih => simp [rep01, ih]

private theorem zero_cons_default : ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

private theorem append_list_pow_zero : ∀ (n : ℕ) (t : ListBlank (Fin 2)),
    ((([0] : List (Fin 2)) ^ n) +> t) = rep0 n t
  | 0, _ => rfl
  | n + 1, t => by
    change (([0] ++ (([0] : List (Fin 2)) ^ n)) +> t) = (0 : Fin 2) >> rep0 n t
    rw [List.cons_append, List.nil_append, ListBlank.append_cons, append_list_pow_zero n t]

private theorem append_list_pow_one : ∀ (n : ℕ) (t : ListBlank (Fin 2)),
    ((([1] : List (Fin 2)) ^ n) +> t) = rep1 n t
  | 0, _ => rfl
  | n + 1, t => by
    change (([1] ++ (([1] : List (Fin 2)) ^ n)) +> t) = (1 : Fin 2) >> rep1 n t
    rw [List.cons_append, List.nil_append, ListBlank.append_cons, append_list_pow_one n t]

private theorem append_list_pow_10 : ∀ (n : ℕ) (t : ListBlank (Fin 2)),
    ((([1, 0] : List (Fin 2)) ^ n) +> t) = rep10 n t
  | 0, _ => rfl
  | n + 1, t => by
    change (([1, 0] ++ (([1, 0] : List (Fin 2)) ^ n)) +> t) =
      (1 : Fin 2) >> ((0 : Fin 2) >> rep10 n t)
    rw [List.cons_append, List.cons_append, List.nil_append, ListBlank.append_cons,
      ListBlank.append_cons, append_list_pow_10 n t]

private theorem append_list_append : ∀ (l₁ l₂ : List (Fin 2)) (t : ListBlank (Fin 2)),
    ((l₁ ++ l₂) +> t) = (l₁ +> (l₂ +> t))
  | [], _, _ => rfl
  | a :: l₁, l₂, t => by
    rw [List.cons_append, ListBlank.append_cons, ListBlank.append_cons, append_list_append l₁ l₂ t]

def encTok : Tok × ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | (.P, d), t => rep10 (d + 1) t
  | (.O, d), t => rep1 (d + 2) ((0 : Fin 2) >> t)
  | (.Z, d), t => rep0 (d + 1) t

def encSide : List (Tok × ℕ) → ListBlank (Fin 2)
  | [] => default
  | r :: rs => encTok r (encSide rs)

private theorem evalWordRun_append : ∀ (xs ys : List (List (Fin 2) × ℕ)),
    evalSegRegion (.wordRun (xs ++ ys)) =
      evalSegRegion (.wordRun xs) ++ evalSegRegion (.wordRun ys)
  | [], _ => by simp [evalSegRegion]
  | (w, m) :: rest, ys => by
    simp only [List.cons_append, evalSegRegion, evalWordRun_append rest ys, List.append_assoc]

private theorem evalWordRun_tokFrames (r : Tok × ℕ) (t : ListBlank (Fin 2)) :
    (evalSegRegion (.wordRun (tokFrames r)) +> t) = encTok r t := by
  rcases r with ⟨tk, d⟩
  cases tk with
  | P =>
    simp only [tokFrames, evalSegRegion, List.append_nil, append_list_pow_10, encTok]
  | O =>
    simp only [tokFrames, evalSegRegion, List.append_nil, append_list_append,
      append_list_pow_one, encTok]
    rfl
  | Z =>
    simp only [tokFrames, evalSegRegion, List.append_nil, append_list_pow_zero, encTok]

private theorem evalWordRun_stackFrames_cons (r : Tok × ℕ) (rs : List (Tok × ℕ))
    (t : ListBlank (Fin 2)) :
    (evalSegRegion (.wordRun (stackFrames (r :: rs))) +> t) =
      encTok r (evalSegRegion (.wordRun (stackFrames rs)) +> t) := by
  simp only [stackFrames, evalWordRun_append, append_list_append, evalWordRun_tokFrames]

def splitBotL : List (Tok × ℕ) → ℕ × List (Tok × ℕ)
  | [] => (0, [])
  | [(.P, 0)] => (1, [])
  | [(.P, d + 1)] => (1, [(.P, d)])
  | [(.O, d)] => (d + 2, [])
  | [(.Z, d)] => (0, [(.Z, d)])
  | x :: y :: xs =>
    let sp := splitBotL (y :: xs)
    (sp.1, x :: sp.2)

def mkSegState (m : SegMode) (L R : List (Tok × ℕ)) : SegState :=
  let sp := splitBotL L
  (m, sp.1, sp.2, R)

theorem evalSegsL_splitBotL : ∀ (L : List (Tok × ℕ)),
    evalSegmentedHalf [.wordRun (stackFrames (splitBotL L).2), .reg [1] (splitBotL L).1] =
      encSide L
  | [] => by simp [splitBotL, stackFrames, evalSegmentedHalf, evalSegRegion,
      append_list_pow_one, rep1, encSide]
  | [(.P, 0)] => by
    simp only [splitBotL, stackFrames, evalSegmentedHalf, evalSegRegion,
      ListBlank.append_nil, encSide, encTok, rep10]
    rw [zero_cons_default]
    rfl
  | [(.P, d + 1)] => by
    simp only [splitBotL, stackFrames, List.append_nil, evalSegmentedHalf, evalSegRegion,
      append_list_pow_one, rep1, encSide, encTok]
    rw [evalWordRun_tokFrames, encTok, ← rep10_cons_10 (d + 1) default, zero_cons_default]
  | [(.O, d)] => by
    simp only [splitBotL, stackFrames, evalSegmentedHalf, evalSegRegion,
      ListBlank.append_nil, append_list_pow_one, encSide, encTok]
    rw [zero_cons_default]
  | [(.Z, d)] => by
    simp only [splitBotL, stackFrames, List.append_nil, evalSegmentedHalf, evalSegRegion,
      encSide]
    exact evalWordRun_tokFrames (.Z, d) default
  | x :: y :: xs => by
    simp only [splitBotL, evalSegmentedHalf]
    rw [evalWordRun_stackFrames_cons]
    have ih := evalSegsL_splitBotL (y :: xs)
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    rfl

theorem evalSegsR : ∀ (R : List (Tok × ℕ)),
    evalSegmentedHalf [.wordRun (stackFrames R)] = encSide R
  | [] => by simp [stackFrames, evalSegmentedHalf, evalSegRegion, encSide]
  | r :: rs => by
    simp only [evalSegmentedHalf]
    rw [evalWordRun_stackFrames_cons]
    have ih := evalSegsR rs
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    rfl

def evalMacroCfg (m : SegMode) (L R : List (Tok × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  match m with
  | .mAL => (encSide L) <{{(0 : Fin 6)}} ((1 : Fin 2) >> ((0 : Fin 2) >> encSide R))
  | .mBR => ((1 : Fin 2) >> encSide L) {{(1 : Fin 6)}}> (encSide R)
  | .mCR => ((0 : Fin 2) >> encSide L) {{(2 : Fin 6)}}> ((0 : Fin 2) >> encSide R)
  | .mEL => (encSide L) <{{(4 : Fin 6)}} (encSide R)

theorem evalCfg_eq_macro {s : SegState} {fullL : List (Tok × ℕ)}
    (hsp : splitBotL fullL = (s.2.1, s.2.2.1)) :
    evalCfg s = evalMacroCfg s.1 fullL s.2.2.2 := by
  rcases s with ⟨m, b, initL, R⟩
  have hb : b = (splitBotL fullL).1 := (Prod.mk.inj hsp).1.symm
  have hi : initL = (splitBotL fullL).2 := (Prod.mk.inj hsp).2.symm
  subst hb; subst hi
  have hL : encSegL (m, (splitBotL fullL).1, (splitBotL fullL).2, R) = encSide fullL :=
    evalSegsL_splitBotL fullL
  have hR : encSegR (m, (splitBotL fullL).1, (splitBotL fullL).2, R) = encSide R :=
    evalSegsR R
  cases m <;> simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, applyView,
    hL, hR, evalMacroCfg]

theorem evalCfg_mkSegState (m : SegMode) (L R : List (Tok × ℕ)) :
    evalCfg (mkSegState m L R) = evalMacroCfg m L R :=
  evalCfg_eq_macro rfl

-- ============================================================================
-- 2. Canonical POZ Validity (`validSide`), Stack Operations & `NoFactor [0,0,0,1,1]`
-- ============================================================================

def validSide : List (Tok × ℕ) → Bool
  | [] => true
  | [(.P, _)] => true
  | [(.O, _)] => true
  | [(.Z, _)] => false
  | (.P, _) :: (.P, _) :: _ => false
  | (.P, _) :: (.O, d) :: rest => validSide ((.O, d) :: rest)
  | (.P, _) :: (.Z, d) :: rest => validSide ((.Z, d) :: rest)
  | (.O, _) :: (.P, d) :: rest => validSide ((.P, d) :: rest)
  | (.O, _) :: (.O, d) :: rest => validSide ((.O, d) :: rest)
  | (.O, _) :: (.Z, d) :: rest => validSide ((.Z, d) :: rest)
  | (.Z, _) :: (.Z, _) :: _ => false
  | (.Z, _) :: (.P, d) :: rest => validSide ((.P, d) :: rest)
  | (.Z, 0) :: (.O, d) :: rest => validSide ((.O, d) :: rest)
  | (.Z, _ + 1) :: (.O, _) :: _ => false

def validState (m : SegMode) (L R : List (Tok × ℕ)) : Bool :=
  validSide L && validSide R &&
  match m with
  | .mEL => match R with | (.O, _) :: _ => true | _ => false
  | _ => true

def ValidSeg (s : SegState) : Prop :=
  ∃ fullL : List (Tok × ℕ),
    splitBotL fullL = (s.2.1, s.2.2.1) ∧
    validState s.1 fullL s.2.2.2 = true

def tailZ (d : ℕ) (xs : List (Tok × ℕ)) : List (Tok × ℕ) :=
  match d with | 0 => xs | d' + 1 => (.Z, d') :: xs

def tailP (d : ℕ) (xs : List (Tok × ℕ)) : List (Tok × ℕ) :=
  match d with | 0 => xs | d' + 1 => (.P, d') :: xs

def pushP (n : ℕ) : List (Tok × ℕ) → List (Tok × ℕ)
  | (.P, d) :: rest => (.P, d + n + 1) :: rest
  | xs => (.P, n) :: xs

def push1 : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(.P, 0)]
  | (.P, 0) :: rest => (.O, 0) :: rest
  | (.P, d + 1) :: rest => (.O, 0) :: (.P, d) :: rest
  | (.O, d) :: rest => (.O, d + 1) :: rest
  | (.Z, 0) :: rest => pushP 0 rest
  | (.Z, d + 1) :: rest => (.P, 0) :: (.Z, d) :: rest

def push01 (n : ℕ) (L : List (Tok × ℕ)) : List (Tok × ℕ) :=
  match n with
  | 0 => L
  | 1 => (.Z, 0) :: push1 L
  | k + 2 => (.Z, 0) :: pushP k (push1 L)

def push111 : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(.O, 1)]
  | (.P, 0) :: rest => (.O, 2) :: rest
  | (.P, d + 1) :: rest => (.O, 2) :: (.P, d) :: rest
  | (.O, d) :: rest => (.O, d + 3) :: rest
  | (.Z, 0) :: rest => (.O, 1) :: rest
  | (.Z, d + 1) :: rest => (.O, 1) :: (.Z, d) :: rest

theorem encSide_tailZ (d : ℕ) (xs : List (Tok × ℕ)) :
    encSide ((.Z, d) :: xs) = (0 : Fin 2) >> encSide (tailZ d xs) := by
  cases d <;> simp [tailZ, encSide, encTok, rep0]

theorem encSide_tailP (d : ℕ) (xs : List (Tok × ℕ)) :
    encSide ((.P, d) :: xs) = (1 : Fin 2) >> ((0 : Fin 2) >> encSide (tailP d xs)) := by
  cases d <;> simp [tailP, encSide, encTok, rep10]

theorem encSide_pushP (n : ℕ) (xs : List (Tok × ℕ)) :
    encSide (pushP n xs) = rep10 (n + 1) (encSide xs) := by
  cases xs with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | P =>
      simp only [pushP, encSide, encTok]
      rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, rep10_add]
    | O => rfl
    | Z => rfl

theorem encSide_push1 (xs : List (Tok × ℕ)) :
    encSide (push1 xs) = (1 : Fin 2) >> encSide xs := by
  cases xs with
  | nil => simp [push1, encSide, encTok, rep10, zero_cons_default]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | P => cases d <;> simp [push1, encSide, encTok, rep1, rep10]
    | O => simp [push1, encSide, encTok, rep1]
    | Z =>
      cases d with
      | zero => simp [push1, encSide_pushP, encSide, encTok, rep10, rep0]
      | succ _ => simp [push1, encSide, encTok, rep10, rep0]

theorem encSide_push01 (n : ℕ) (L : List (Tok × ℕ)) :
    encSide (push01 n L) = rep01 n (encSide L) := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => simp [push01, encSide, encTok, encSide_push1, rep0, rep01]
    | succ k =>
      simp only [push01, encSide, encTok, encSide_pushP, encSide_push1, rep0]
      rw [rep01_succ_eq]

theorem encSide_push111 (R : List (Tok × ℕ)) :
    encSide (push111 R) = (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encSide R)) := by
  cases R with
  | nil => simp [push111, encSide, encTok, rep1, zero_cons_default]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | P => cases d <;> simp [push111, encSide, encTok, rep1, rep10]
    | O => simp [push111, encSide, encTok, rep1]
    | Z => cases d <;> simp [push111, encSide, encTok, rep1, rep0]

theorem validSide_tail {r : Tok × ℕ} {xs : List (Tok × ℕ)} (hv : validSide (r :: xs) = true) :
    validSide xs = true := by
  cases xs with
  | nil => rfl
  | cons r2 _ =>
    rcases r with ⟨t1, d1⟩; rcases r2 with ⟨t2, _⟩
    cases t1 with
    | P => cases t2 <;> simp [validSide] at hv ⊢ <;> exact hv
    | O => cases t2 <;> simp [validSide] at hv ⊢ <;> exact hv
    | Z =>
      cases t2 with
      | Z => simp [validSide] at hv
      | P => simpa [validSide] using hv
      | O => cases d1 with | zero => simpa [validSide] using hv | succ _ => simp [validSide] at hv

theorem validSide_cons_P_cases {a : ℕ} {xs : List (Tok × ℕ)}
    (hv : validSide ((.P, a) :: xs) = true) :
    xs = [] ∨
    (∃ d xs2, xs = (.O, d) :: xs2 ∧ validSide ((.O, d) :: xs2) = true) ∨
    (∃ d xs2, xs = (.Z, d) :: xs2 ∧ validSide ((.Z, d) :: xs2) = true) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | P => simp [validSide] at hv
    | O => exact Or.inr (Or.inl ⟨d, rest, rfl, by simpa [validSide] using hv⟩)
    | Z => exact Or.inr (Or.inr ⟨d, rest, rfl, by simpa [validSide] using hv⟩)

theorem validSide_cons_Z_cases {d : ℕ} {xs : List (Tok × ℕ)}
    (hv : validSide ((.Z, d) :: xs) = true) :
    (∃ c xs2, xs = (.P, c) :: xs2 ∧ validSide ((.P, c) :: xs2) = true) ∨
    (d = 0 ∧ ∃ c xs2, xs = (.O, c) :: xs2 ∧ validSide ((.O, c) :: xs2) = true) := by
  cases xs with
  | nil => simp [validSide] at hv
  | cons r rest =>
    rcases r with ⟨t, c⟩
    cases t with
    | Z => simp [validSide] at hv
    | P => exact Or.inl ⟨c, rest, rfl, by simpa [validSide] using hv⟩
    | O =>
      cases d with
      | zero => exact Or.inr ⟨rfl, c, rest, rfl, by simpa [validSide] using hv⟩
      | succ _ => simp [validSide] at hv

theorem validSide_tailZ {d : ℕ} {xs : List (Tok × ℕ)} (hv : validSide ((.Z, d) :: xs) = true) :
    validSide (tailZ d xs) = true := by
  cases d with
  | zero => exact validSide_tail hv
  | succ _ =>
    rcases validSide_cons_Z_cases hv with ⟨_, _, rfl, hv2⟩ | ⟨h0, _⟩
    · exact hv2
    · cases h0

theorem validSide_tailP {d : ℕ} {xs : List (Tok × ℕ)} (hv : validSide ((.P, d) :: xs) = true) :
    validSide (tailP d xs) = true := by
  cases d with
  | zero => exact validSide_tail hv
  | succ _ =>
    rcases validSide_cons_P_cases hv with rfl | ⟨_, _, rfl, hv2⟩ | ⟨_, _, rfl, hv2⟩
    · rfl
    · exact hv2
    · exact hv2

theorem validSide_pushP (n : ℕ) {xs : List (Tok × ℕ)} (hv : validSide xs = true) :
    validSide (pushP n xs) = true := by
  cases xs with
  | nil => rfl
  | cons r _ =>
    rcases r with ⟨t, _⟩
    cases t with
    | O => exact hv
    | Z => exact hv
    | P =>
      rcases validSide_cons_P_cases hv with rfl | ⟨_, _, rfl, hv2⟩ | ⟨_, _, rfl, hv2⟩
      · rfl
      · exact hv2
      · exact hv2

theorem validSide_cons_O (d : ℕ) {xs : List (Tok × ℕ)} (hv : validSide xs = true) :
    validSide ((.O, d) :: xs) = true := by
  cases xs with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> exact hv

theorem validSide_push1 {xs : List (Tok × ℕ)} (hv : validSide xs = true) :
    validSide (push1 xs) = true := by
  cases xs with
  | nil => rfl
  | cons r _ =>
    rcases r with ⟨t, d⟩
    cases t with
    | P =>
      cases d with
      | zero => exact validSide_cons_O 0 (validSide_tail hv)
      | succ _ => exact validSide_cons_O 0 (validSide_tailP hv)
    | O => exact validSide_cons_O (d + 1) (validSide_tail hv)
    | Z =>
      cases d with
      | zero => exact validSide_pushP 0 (validSide_tail hv)
      | succ _ => exact validSide_tailZ hv

theorem validSide_cons_Z0_push1 {xs : List (Tok × ℕ)} (hv : validSide xs = true) :
    validSide ((.Z, 0) :: push1 xs) = true := by
  have h1 := validSide_push1 hv
  cases xs with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | P => cases d <;> exact h1
    | O => exact h1
    | Z =>
      cases d with
      | zero =>
        cases rest with
        | nil => rfl
        | cons r2 _ => rcases r2 with ⟨t2, _⟩; cases t2 <;> simpa [push1, pushP, validSide] using h1
      | succ _ => exact h1

theorem validSide_cons_Z_pushP (z k : ℕ) {xs : List (Tok × ℕ)} (hv : validSide xs = true) :
    validSide ((.Z, z) :: pushP k xs) = true := by
  have hp := validSide_pushP k hv
  cases xs with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> exact hp

theorem validSide_push01 (n : ℕ) {L : List (Tok × ℕ)} (hv : validSide L = true) :
    validSide (push01 n L) = true := by
  cases n with
  | zero => exact hv
  | succ m =>
    cases m with
    | zero => exact validSide_cons_Z0_push1 hv
    | succ k => exact validSide_cons_Z_pushP 0 k (validSide_push1 hv)

theorem validSide_push111 {R : List (Tok × ℕ)} (hv : validSide R = true) :
    validSide (push111 R) = true ∧ ∃ r rest, push111 R = (.O, r) :: rest := by
  cases R with
  | nil => exact ⟨rfl, 1, [], rfl⟩
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | P =>
      cases d with
      | zero => exact ⟨validSide_cons_O 2 (validSide_tail hv), 2, rest, rfl⟩
      | succ d' =>
        have htail : validSide ((.P, d') :: rest) = true := by
          rcases validSide_cons_P_cases hv with rfl | ⟨_, _, rfl, hv2⟩ | ⟨_, _, rfl, hv2⟩
          · rfl
          · exact hv2
          · exact hv2
        exact ⟨validSide_cons_O 2 htail, 2, (.P, d') :: rest, rfl⟩
    | O => exact ⟨validSide_cons_O (d + 3) (validSide_tail hv), d + 3, rest, rfl⟩
    | Z =>
      cases d with
      | zero => exact ⟨validSide_cons_O 1 (validSide_tail hv), 1, rest, rfl⟩
      | succ d' => exact ⟨validSide_cons_O 1 (validSide_tailZ hv), 1, (.Z, d') :: rest, rfl⟩

private theorem nth0_eq_head (t : ListBlank (Fin 2)) : t.nth 0 = t.head := by
  rw [← ListBlank.cons_head_tail t]; simp

private def No00011 (t : ListBlank (Fin 2)) : Prop :=
  ∀ p : ℕ, ¬(t.nth p = 0 ∧ t.nth (p + 1) = 0 ∧ t.nth (p + 2) = 0 ∧
    t.nth (p + 3) = 1 ∧ t.nth (p + 4) = 1)

private theorem shift_no00011 {b : Fin 2} {t : ListBlank (Fin 2)} {p' : ℕ}
    (hp : ((b >> t).nth (p' + 1) = 0 ∧ (b >> t).nth (p' + 1 + 1) = 0 ∧
      (b >> t).nth (p' + 1 + 2) = 0 ∧ (b >> t).nth (p' + 1 + 3) = 1 ∧
      (b >> t).nth (p' + 1 + 4) = 1)) :
    t.nth p' = 0 ∧ t.nth (p' + 1) = 0 ∧ t.nth (p' + 2) = 0 ∧
      t.nth (p' + 3) = 1 ∧ t.nth (p' + 4) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hp.1; rwa [nth_cons_succ] at this
  · have := hp.2.1; rwa [show p' + 1 + 1 = (p' + 1) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2.1; rwa [show p' + 1 + 2 = (p' + 2) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2.2.1; rwa [show p' + 1 + 3 = (p' + 3) + 1 by omega, nth_cons_succ] at this
  · have := hp.2.2.2.2; rwa [show p' + 1 + 4 = (p' + 4) + 1 by omega, nth_cons_succ] at this

private theorem no00011_default : No00011 (default : ListBlank (Fin 2)) := by
  intro _ hp; have h3 := hp.2.2.2.1; rw [nth_default] at h3; exact absurd h3 (by decide)

private theorem no00011_1 {v : ListBlank (Fin 2)} (hv : No00011 v) : No00011 ((1 : Fin 2) >> v) := by
  intro p hp; cases p with
  | zero => have h0 := hp.1; rw [nth0_eq_head, ListBlank.head_cons] at h0; exact absurd h0 (by decide)
  | succ p' => exact hv p' (shift_no00011 hp)

private theorem no00011_01 {v : ListBlank (Fin 2)} (hv : No00011 v) :
    No00011 ((0 : Fin 2) >> ((1 : Fin 2) >> v)) := by
  intro p hp; cases p with
  | zero =>
    have h1 := hp.2.1; rw [nth_cons_succ, nth0_eq_head, ListBlank.head_cons] at h1
    exact absurd h1 (by decide)
  | succ p' => exact no00011_1 hv p' (shift_no00011 hp)

private theorem no00011_001 {v : ListBlank (Fin 2)} (hv : No00011 v) :
    No00011 ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> v))) := by
  intro p hp; cases p with
  | zero =>
    have h2 := hp.2.2.1
    rw [nth_cons_succ, nth_cons_succ, nth0_eq_head, ListBlank.head_cons] at h2
    exact absurd h2 (by decide)
  | succ p' => exact no00011_01 hv p' (shift_no00011 hp)

private theorem no00011_rep0_of_000 : ∀ (n : ℕ) {w : ListBlank (Fin 2)},
    No00011 w → w.nth 0 = 0 → w.nth 1 = 0 → w.nth 2 = 0 →
    No00011 (rep0 n w) ∧ (rep0 n w).nth 0 = 0 ∧ (rep0 n w).nth 1 = 0 ∧ (rep0 n w).nth 2 = 0
  | 0, _, hw, h0, h1, h2 => ⟨hw, h0, h1, h2⟩
  | n + 1, w, hw, h0, h1, h2 => by
    obtain ⟨hn, hn0, hn1, hn2⟩ := no00011_rep0_of_000 n hw h0 h1 h2
    refine ⟨fun p hp => ?_, by rw [rep0, nth0_eq_head, ListBlank.head_cons],
      by rw [rep0, nth_cons_succ, hn0],
      by rw [rep0, nth_cons_succ, hn1]⟩
    cases p with
    | zero =>
      have h3 := hp.2.2.2.1
      rw [rep0, nth_cons_succ, hn2] at h3
      exact absurd h3 (by decide)
    | succ p' => exact hn p' (shift_no00011 hp)

private theorem no00011_rep0_10 (n : ℕ) {v : ListBlank (Fin 2)} (hv : No00011 ((0 : Fin 2) >> v)) :
    No00011 (rep0 n ((1 : Fin 2) >> ((0 : Fin 2) >> v))) := by
  match n with
  | 0 => exact no00011_1 hv
  | 1 => exact no00011_01 hv
  | 2 => exact no00011_001 hv
  | k + 3 =>
    have h3 : No00011
        ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> v))))) := by
      intro p hp; cases p with
      | zero =>
        have h4 := hp.2.2.2.2
        rw [nth_cons_succ, nth_cons_succ, nth_cons_succ, nth_cons_succ,
          nth0_eq_head, ListBlank.head_cons] at h4
        exact absurd h4 (by decide)
      | succ p' => exact no00011_001 hv p' (shift_no00011 hp)
    have hr := (no00011_rep0_of_000 k h3
      (by rw [nth0_eq_head, ListBlank.head_cons])
      (by rw [nth_cons_succ, nth0_eq_head, ListBlank.head_cons])
      (by rw [nth_cons_succ, nth_cons_succ, nth0_eq_head, ListBlank.head_cons])).1
    have hrew : rep0 (k + 3) ((1 : Fin 2) >> ((0 : Fin 2) >> v)) =
        rep0 k ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
          ((1 : Fin 2) >> ((0 : Fin 2) >> v))))) := by
      rw [rep0_add k 3]; rfl
    rwa [hrew]

private theorem no00011_rep1 : ∀ (n : ℕ) {v : ListBlank (Fin 2)}, No00011 v → No00011 (rep1 n v)
  | 0, _, hv => hv
  | n + 1, _, hv => no00011_1 (no00011_rep1 n hv)

private theorem no00011_rep10_and_zero : ∀ (n : ℕ) {v : ListBlank (Fin 2)},
    No00011 ((0 : Fin 2) >> v) → No00011 ((0 : Fin 2) >> rep10 n v)
  | 0, _, hv => hv
  | n + 1, _, hv => no00011_01 (no00011_rep10_and_zero n hv)

private theorem encSide_zero_no00011_aux : ∀ (N : ℕ) (xs : List (Tok × ℕ)),
    xs.length ≤ N → validSide xs = true → No00011 ((0 : Fin 2) >> encSide xs)
  | _, [], _, _ => by simp only [encSide]; rw [zero_cons_default]; exact no00011_default
  | 0, _ :: _, hlen, _ => by simp at hlen
  | N + 1, (.P, a) :: rest, hlen, hv =>
    no00011_rep10_and_zero (a + 1)
      (encSide_zero_no00011_aux N rest (by simp at hlen; omega) (validSide_tail hv))
  | N + 1, (.O, a) :: rest, hlen, hv => by
    have hbase := encSide_zero_no00011_aux N rest (by simp at hlen; omega) (validSide_tail hv)
    exact no00011_01 (no00011_rep1 (a + 1) hbase)
  | N + 1, (.Z, d) :: rest, hlen, hv => by
    rcases validSide_cons_Z_cases hv with ⟨c, xs2, rfl, hvP⟩ | ⟨rfl, c, xs2, rfl, hvO⟩
    · have htail := encSide_zero_no00011_aux N xs2 (by simp at hlen; omega) (validSide_tail hvP)
      have hrest := no00011_rep10_and_zero c htail
      simp only [encSide, encTok, rep10]
      exact no00011_rep0_10 (d + 2) hrest
    · have hbase := encSide_zero_no00011_aux N xs2 (by simp at hlen; omega) (validSide_tail hvO)
      simp only [encSide, encTok, rep0, rep1]
      exact no00011_001 (no00011_rep1 (c + 1) hbase)

private theorem encSide_no00011 {xs : List (Tok × ℕ)} (hv : validSide xs = true) :
    No00011 (encSide xs) := by
  have h := encSide_zero_no00011_aux xs.length xs le_rfl hv
  intro p hp
  exact h (p + 1) ⟨by simpa [nth_cons_succ] using hp.1,
    by simpa [show p + 1 + 1 = (p + 1) + 1 by omega, nth_cons_succ] using hp.2.1,
    by simpa [show p + 1 + 2 = (p + 2) + 1 by omega, nth_cons_succ] using hp.2.2.1,
    by simpa [show p + 1 + 3 = (p + 3) + 1 by omega, nth_cons_succ] using hp.2.2.2.1,
    by simpa [show p + 1 + 4 = (p + 4) + 1 by omega, nth_cons_succ] using hp.2.2.2.2⟩

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply isNowhereDenseHalf_of_noFactor ValidSeg segsL ([0, 0, 0, 1, 1] : List (Fin 2))
  rintro ⟨m, b, initL, R⟩ ⟨fullL, hsp, hv⟩ i hpat
  simp only [validState, Bool.and_eq_true] at hv
  have heval : evalSegmentedHalf (segsL (m, b, initL, R)) = encSide fullL := by
    have hb : b = (splitBotL fullL).1 := (Prod.mk.inj hsp).1.symm
    have hi : initL = (splitBotL fullL).2 := (Prod.mk.inj hsp).2.symm
    subst hb; subst hi
    exact evalSegsL_splitBotL fullL
  rw [heval] at hpat
  exact encSide_no00011 hv.1.1 i
    ⟨hpat 0 (by decide), hpat 1 (by decide), hpat 2 (by decide),
     hpat 3 (by decide), hpat 4 (by decide)⟩

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  apply isNowhereDenseHalf_of_noFactor ValidSeg segsR ([0, 0, 0, 1, 1] : List (Fin 2))
  rintro ⟨m, b, initL, R⟩ ⟨_, _, hv⟩ i hpat
  simp only [validState, Bool.and_eq_true] at hv
  have heval : evalSegmentedHalf (segsR (m, b, initL, R)) = encSide R := evalSegsR R
  rw [heval] at hpat
  exact encSide_no00011 hv.1.2 i
    ⟨hpat 0 (by decide), hpat 1 (by decide), hpat 2 (by decide),
     hpat 3 (by decide), hpat 4 (by decide)⟩

-- ============================================================================
-- 3. TM Primitives, Inductive Sweeps & Multi-Step `List` Sweep (`sweepCRGo`)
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

private theorem step_A1_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} r) 1 =
      some (l <{{(0 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_B0_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{(1 : Fin 6)}} r) 1 =
      some (l <{{(2 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_B0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(1 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (l <{{(2 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_B1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{(3 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_C0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(2 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{(4 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_C1_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{(2 : Fin 6)}} r) 1 =
      some (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_C1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(2 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_D0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(3 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_D1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(3 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{(1 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_E0_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{(4 : Fin 6)}} r) 1 =
      some (l <{{(4 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_E0_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(4 : Fin 6)}}> ((0 : Fin 2) >> r)) 1 =
      some (l <{{(4 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_E1_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{(4 : Fin 6)}} r) 1 =
      some (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_E1_R (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(4 : Fin 6)}}> ((1 : Fin 2) >> r)) 1 =
      some (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_F0_L (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{(5 : Fin 6)}} r) 1 =
      some (((1 : Fin 2) >> l) {{(3 : Fin 6)}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move]

private theorem step_F1_L_none (l r : ListBlank (Fin 2)) :
    step target_tm (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) = none := by
  simp [step, target_tm]

theorem sweep_A_ones : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (rep1 n l <{{(0 : Fin 6)}} r) n = some (l <{{(0 : Fin 6)}} rep0 n r)
  | 0, _, _ => rfl
  | n + 1, l, r => by
    have h1 := step_A1_L (rep1 n l) r
    have h2 := sweep_A_ones n l ((0 : Fin 2) >> r)
    rw [rep0_cons_zero] at h2
    have h := multiStep_trans h1 h2
    simpa [rep1, rep0, Nat.add_comm] using h

private theorem step_A_10_once (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> ((0 : Fin 2) >> l)) <{{(0 : Fin 6)}}
        ((1 : Fin 2) >> ((0 : Fin 2) >> r))) 4 =
      some (l <{{(0 : Fin 6)}}
        ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r))))) := by
  have h1 := step_A1_L ((0 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> r))
  have h2 := step_A0_L l ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))
  have h3 := step_B0_R ((1 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> r))
  have h4 := step_C1_L l ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))
  exact multiStep_trans (multiStep_trans (multiStep_trans h1 h2) h3) h4

theorem sweep_A_10 : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (rep10 n l <{{(0 : Fin 6)}} ((1 : Fin 2) >> ((0 : Fin 2) >> r))) (4 * n) =
      some (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> ((0 : Fin 2) >> rep10 n r)))
  | 0, _, _ => rfl
  | n + 1, l, r => by
    have h1 := step_A_10_once (rep10 n l) r
    have h2 := sweep_A_10 n l ((1 : Fin 2) >> ((0 : Fin 2) >> r))
    rw [rep10_cons_10] at h2
    have h := multiStep_trans h1 h2
    simpa [rep10, show 4 + 4 * n = 4 * (n + 1) by omega] using h

private theorem step_B_10_once (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) 4 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) {{(1 : Fin 6)}}>
        ((1 : Fin 2) >> r)) := by
  have h1 := step_B1_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> ((1 : Fin 2) >> r))
  have h2 := step_D0_R ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  have h3 := step_C1_R ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) r
  have h4 := step_A0_L ((0 : Fin 2) >> ((1 : Fin 2) >> l)) ((1 : Fin 2) >> r)
  exact multiStep_trans (multiStep_trans (multiStep_trans h1 h2) h3) h4

theorem sweep_B_10 : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> rep10 n ((1 : Fin 2) >> r)) (4 * n) =
      some (((1 : Fin 2) >> rep01 n l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> r))
  | 0, _, _ => rfl
  | n + 1, l, r => by
    have h1 := step_B_10_once l (match n with
      | 0 => r
      | m + 1 => (0 : Fin 2) >> rep10 m ((1 : Fin 2) >> r))
    have h1' : multiStep target_tm
        (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> rep10 (n + 1) ((1 : Fin 2) >> r)) 4 =
        some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) {{(1 : Fin 6)}}>
          rep10 n ((1 : Fin 2) >> r)) := by
      cases n <;> simpa [rep10] using h1
    have h2 := sweep_B_10 n ((0 : Fin 2) >> ((1 : Fin 2) >> l)) r
    rw [rep01_cons_01] at h2
    have h := multiStep_trans h1' h2
    simpa [show 4 + 4 * n = 4 * (n + 1) by omega] using h

private theorem step_C_10_once (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> r)))) 4 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> l))) {{(2 : Fin 6)}}>
        ((0 : Fin 2) >> r)) := by
  have h1 := step_C0_R ((0 : Fin 2) >> l) ((1 : Fin 2) >> ((0 : Fin 2) >> r))
  have h2 := step_E1_R ((0 : Fin 2) >> ((0 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  have h3 := step_F0_L ((0 : Fin 2) >> l) ((0 : Fin 2) >> ((0 : Fin 2) >> r))
  have h4 := step_D0_R ((1 : Fin 2) >> ((0 : Fin 2) >> l)) ((0 : Fin 2) >> r)
  exact multiStep_trans (multiStep_trans (multiStep_trans h1 h2) h3) h4

theorem sweep_C_10 : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> rep10 n r)) (4 * n) =
      some (((0 : Fin 2) >> rep10 n l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> r))
  | 0, _, _ => rfl
  | n + 1, l, r => by
    have h1 := step_C_10_once l (rep10 n r)
    have h2 := sweep_C_10 n ((1 : Fin 2) >> ((0 : Fin 2) >> l)) r
    rw [rep10_cons_10] at h2
    have h := multiStep_trans h1 h2
    simpa [rep10, show 4 + 4 * n = 4 * (n + 1) by omega] using h

theorem sweep_E_zeros : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (rep0 n l <{{(4 : Fin 6)}} r) n = some (l <{{(4 : Fin 6)}} rep1 n r)
  | 0, _, _ => rfl
  | n + 1, l, r => by
    have h1 := step_E0_L (rep0 n l) r
    have h2 := sweep_E_zeros n l ((1 : Fin 2) >> r)
    rw [rep1_cons_one] at h2
    have h := multiStep_trans h1 h2
    simpa [rep1, rep0, Nat.add_comm] using h

/-- Multi-record `List`-inductive `.mCR` sweep draining leading `(.P, d)` frames onto `L`. -/
def sweepCRGo : List (Tok × ℕ) → ℕ → List (Tok × ℕ) → ℕ × List (Tok × ℕ) × List (Tok × ℕ)
  | [], acc, L => (acc, L, [])
  | (.P, d) :: Rs, acc, L => sweepCRGo Rs (acc + 4 * (d + 1)) (pushP d L)
  | (.O, d) :: Rs, acc, L => (acc, L, (.O, d) :: Rs)
  | (.Z, d) :: Rs, acc, L => (acc, L, (.Z, d) :: Rs)

theorem reach_sweepCRGo (R : List (Tok × ℕ)) :
    ∀ (acc : ℕ) (L : List (Tok × ℕ)) (c0 : Cfg (Fin 2) (Fin 6)),
      multiStep target_tm c0 acc = some (evalMacroCfg .mCR L R) →
      acc ≤ (sweepCRGo R acc L).1 ∧
        multiStep target_tm c0 (sweepCRGo R acc L).1 =
          some (evalMacroCfg .mCR (sweepCRGo R acc L).2.1 (sweepCRGo R acc L).2.2) := by
  induction R with
  | nil =>
    intro acc L _ hacc
    exact ⟨Nat.le_refl acc, hacc⟩
  | cons r Rs ih =>
    intro acc L c0 hacc
    rcases r with ⟨tk, d⟩
    cases tk with
    | O => exact ⟨Nat.le_refl acc, hacc⟩
    | Z => exact ⟨Nat.le_refl acc, hacc⟩
    | P =>
      simp only [sweepCRGo]
      have hst : multiStep target_tm (evalMacroCfg .mCR L ((.P, d) :: Rs)) (4 * (d + 1)) =
          some (evalMacroCfg .mCR (pushP d L) Rs) := by
        dsimp only [evalMacroCfg, encSide, encTok]
        rw [encSide_pushP]
        exact sweep_C_10 (d + 1) (encSide L) (encSide Rs)
      obtain ⟨hle, hr⟩ := ih (acc + 4 * (d + 1)) (pushP d L) c0 (multiStep_trans hacc hst)
      exact ⟨by omega, hr⟩

theorem sweepCRGo_valid (R : List (Tok × ℕ)) :
    ∀ (acc : ℕ) (L : List (Tok × ℕ)),
      validSide L = true → validSide R = true →
      validSide (sweepCRGo R acc L).2.1 = true ∧
      validSide (sweepCRGo R acc L).2.2 = true ∧
      (∀ d rest, (sweepCRGo R acc L).2.2 ≠ (.P, d) :: rest) := by
  induction R with
  | nil =>
    intro _ _ hL hR
    exact ⟨hL, hR, fun _ _ h => by cases h⟩
  | cons r Rs ih =>
    intro acc L hL hR
    rcases r with ⟨tk, d⟩
    cases tk with
    | O => exact ⟨hL, hR, fun _ _ h => by cases h⟩
    | Z => exact ⟨hL, hR, fun _ _ h => by cases h⟩
    | P =>
      simp only [sweepCRGo]
      exact ih (acc + 4 * (d + 1)) (pushP d L) (validSide_pushP d hL) (validSide_tail hR)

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
    Tape.write, Tape.move, BusyBeaver.default_head, BusyBeaver.default_tail, evalMacroCfg, encSide]

private theorem packStep {c : Cfg (Fin 2) (Fin 6)} {k : ℕ} {m' : SegMode}
    {L' R' : List (Tok × ℕ)} (hk : 0 < k)
    (hms : multiStep target_tm c k = some (evalMacroCfg m' L' R'))
    (hv' : validState m' L' R' = true) :
    ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  ⟨evalCfg (mkSegState m' L' R'),
    ⟨k, hk, by rwa [evalCfg_mkSegState]⟩,
    Or.inl ⟨mkSegState m' L' R', ⟨L', rfl, hv'⟩, rfl⟩⟩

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
    cases L with
    | nil =>
      have h := step_A0_L default ((1 : Fin 2) >> ((0 : Fin 2) >> encSide R))
      rw [zero_cons_default] at h
      have hms : multiStep target_tm (evalMacroCfg .mAL [] R) 1 =
          some (evalMacroCfg .mBR [] (pushP 0 R)) := by
        dsimp only [evalMacroCfg, encSide]; rw [encSide_pushP, rep10, rep10]; exact h
      exact packStep (by decide) hms
        (by simp [validState, validSide, validSide_pushP 0 hvR])
    | cons rL restL =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z =>
        have hms : multiStep target_tm (evalMacroCfg .mAL ((.Z, d) :: restL) R) 1 =
            some (evalMacroCfg .mBR (tailZ d restL) (pushP 0 R)) := by
          dsimp only [evalMacroCfg]; rw [encSide_tailZ, encSide_pushP, rep10]
          exact step_A0_L (encSide (tailZ d restL)) ((1 : Fin 2) >> ((0 : Fin 2) >> encSide R))
        exact packStep (by decide) hms
          (by simp [validState, validSide_tailZ hvL, validSide_pushP 0 hvR])
      | O =>
        have hsw := sweep_A_ones (d + 2) ((0 : Fin 2) >> encSide restL)
          ((1 : Fin 2) >> ((0 : Fin 2) >> encSide R))
        have hfin := step_A0_L (encSide restL)
          (rep0 (d + 2) ((1 : Fin 2) >> ((0 : Fin 2) >> encSide R)))
        have hms : multiStep target_tm (evalMacroCfg .mAL ((.O, d) :: restL) R) (d + 3) =
            some (evalMacroCfg .mBR restL ((.Z, d + 1) :: pushP 0 R)) := by
          dsimp only [evalMacroCfg, encSide, encTok]
          rw [encSide_pushP, rep10]
          exact mtrans_eq hsw hfin
        exact packStep (by omega) hms
          (by simp [validState, validSide_tail hvL,
            validSide_cons_Z_pushP (d + 1) 0 hvR])
      | P =>
        have hms : multiStep target_tm (evalMacroCfg .mAL ((.P, d) :: restL) R) (4 * (d + 1)) =
            some (evalMacroCfg .mAL restL (pushP d R)) := by
          dsimp only [evalMacroCfg, encSide, encTok]; rw [encSide_pushP]
          exact sweep_A_10 (d + 1) (encSide restL) (encSide R)
        exact packStep (by omega) hms
          (by simp [validState, validSide_tail hvL, validSide_pushP d hvR])
  | mBR =>
    cases R with
    | nil =>
      have h1 : multiStep target_tm (evalMacroCfg .mBR L []) 1 =
          some (((1 : Fin 2) >> encSide L) <{{(2 : Fin 6)}}
            ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
        rw [show evalMacroCfg .mBR L [] =
          ((1 : Fin 2) >> encSide L) {{(1 : Fin 6)}}> ((0 : Fin 2) >> default) by
            simp [evalMacroCfg, encSide, zero_cons_default]]
        exact step_B0_R ((1 : Fin 2) >> encSide L) default
      have h2 : multiStep target_tm
          (((1 : Fin 2) >> encSide L) <{{(2 : Fin 6)}}
            ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) 1 =
          some (evalMacroCfg .mAL L []) :=
        step_C1_L (encSide L) ((0 : Fin 2) >> (default : ListBlank (Fin 2)))
      exact packStep (k := 2) (by decide) (mtrans_eq h1 h2)
        (by simp [validState, validSide, hvL])
    | cons rR restR =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z =>
        have h1 := step_B0_R ((1 : Fin 2) >> encSide L) (encSide (tailZ d restR))
        have h2 := step_C1_L (encSide L) ((0 : Fin 2) >> encSide (tailZ d restR))
        have hms : multiStep target_tm (evalMacroCfg .mBR L ((.Z, d) :: restR)) 2 =
            some (evalMacroCfg .mAL L (tailZ d restR)) := by
          dsimp only [evalMacroCfg]; rw [encSide_tailZ]; exact mtrans_eq h1 h2
        exact packStep (by decide) hms
          (by simp [validState, hvL, validSide_tailZ hvR])
      | O =>
        cases d with
        | zero =>
          have h1 := step_B1_R ((1 : Fin 2) >> encSide L)
            ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
          have h2 := step_D1_R ((0 : Fin 2) >> ((1 : Fin 2) >> encSide L))
            ((0 : Fin 2) >> encSide restR)
          have h3 := step_B0_L ((1 : Fin 2) >> encSide L)
            ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
          have h4 := step_C1_L (encSide L)
            ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
          have s2 := multiStep_trans h1 h2
          have s3 := multiStep_trans s2 h3
          have hms : multiStep target_tm (evalMacroCfg .mBR L ((.O, 0) :: restR)) 4 =
              some (evalMacroCfg .mAL L (pushP 0 restR)) := by
            dsimp only [evalMacroCfg, encSide, encTok]
            rw [encSide_pushP, rep1, rep1, rep1, rep10, rep10]
            exact mtrans_eq s3 h4
          exact packStep (by decide) hms
            (by simp [validState, hvL, validSide_pushP 0 (validSide_tail hvR)])
        | succ d' =>
          have h1 := step_B1_R ((1 : Fin 2) >> encSide L)
            (rep1 (d' + 2) ((0 : Fin 2) >> encSide restR))
          have h2 := step_D1_R ((0 : Fin 2) >> ((1 : Fin 2) >> encSide L))
            (rep1 (d' + 1) ((0 : Fin 2) >> encSide restR))
          have h3 := step_B0_L ((1 : Fin 2) >> encSide L)
            (rep1 (d' + 2) ((0 : Fin 2) >> encSide restR))
          have h4 := step_C1_L (encSide L)
            ((0 : Fin 2) >> rep1 (d' + 2) ((0 : Fin 2) >> encSide restR))
          have s2 := multiStep_trans h1 h2
          have s3 := multiStep_trans s2 h3
          have hms : multiStep target_tm (evalMacroCfg .mBR L ((.O, d' + 1) :: restR)) 4 =
              some (evalMacroCfg .mAL L ((.O, d') :: restR)) := by
            dsimp only [evalMacroCfg, encSide, encTok]
            exact mtrans_eq s3 h4
          exact packStep (by decide) hms
            (by simp [validState, hvL, validSide_cons_O d' (validSide_tail hvR)])
      | P =>
        cases restR with
        | nil =>
          have hsw := sweep_B_10 d (encSide L) ((0 : Fin 2) >> (default : ListBlank (Fin 2)))
          have h1 := step_B1_R ((1 : Fin 2) >> rep01 d (encSide L))
            ((0 : Fin 2) >> (default : ListBlank (Fin 2)))
          have h2 := step_D0_R ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)))
            (default : ListBlank (Fin 2))
          have h2' : multiStep target_tm
              (((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L))) {{(3 : Fin 6)}}>
                ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) 1 =
              some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L))))
                {{(2 : Fin 6)}}> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
            rw [zero_cons_default]; exact h2
          have s2 := multiStep_trans hsw h1
          have hms : multiStep target_tm (evalMacroCfg .mBR L [(.P, d)]) (4 * d + 2) =
              some (evalMacroCfg .mCR (push01 (d + 1) L) []) := by
            dsimp only [evalMacroCfg, encSide, encTok]
            rw [encSide_push01,
              show rep10 (d + 1) (default : ListBlank (Fin 2)) =
                rep10 d ((1 : Fin 2) >> ((0 : Fin 2) >> (default : ListBlank (Fin 2))))
                from (rep10_cons_10 d default).symm,
              show rep01 (d + 1) (encSide L) =
                (0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)) from rfl]
            exact mtrans_eq s2 h2'
          exact packStep (by omega) hms
            (by simp [validState, validSide, validSide_push01 (d + 1) hvL])
        | cons r2 rest2 =>
          rcases r2 with ⟨t2, d2⟩
          cases t2 with
          | P =>
            have hsw := sweep_B_10 (d + 1) (encSide L)
              ((0 : Fin 2) >> rep10 d2 (encSide rest2))
            have hms : multiStep target_tm
                (evalMacroCfg .mBR L ((.P, d) :: (.P, d2) :: rest2)) (4 * (d + 1)) =
                some (evalMacroCfg .mBR (push01 (d + 1) L) ((.P, d2) :: rest2)) := by
              dsimp only [evalMacroCfg, encSide, encTok]; rw [encSide_push01]
              simpa [rep10] using hsw
            exact packStep (by omega) hms
              (by simp [validState, validSide_push01 (d + 1) hvL, validSide_tail hvR])
          | O =>
            have hsw := sweep_B_10 (d + 1) (encSide L)
              (rep1 (d2 + 1) ((0 : Fin 2) >> encSide rest2))
            have hms : multiStep target_tm
                (evalMacroCfg .mBR L ((.P, d) :: (.O, d2) :: rest2)) (4 * (d + 1)) =
                some (evalMacroCfg .mBR (push01 (d + 1) L) ((.O, d2) :: rest2)) := by
              dsimp only [evalMacroCfg, encSide, encTok]; rw [encSide_push01]
              simpa [rep1] using hsw
            exact packStep (by omega) hms
              (by simp [validState, validSide_push01 (d + 1) hvL, validSide_tail hvR])
          | Z =>
            cases d2 with
            | zero =>
              have hsw := sweep_B_10 d (encSide L)
                ((0 : Fin 2) >> ((0 : Fin 2) >> encSide rest2))
              have h1 := step_B1_R ((1 : Fin 2) >> rep01 d (encSide L))
                ((0 : Fin 2) >> ((0 : Fin 2) >> encSide rest2))
              have h2 := step_D0_R ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)))
                ((0 : Fin 2) >> encSide rest2)
              have s2 := multiStep_trans hsw h1
              have hms : multiStep target_tm
                  (evalMacroCfg .mBR L ((.P, d) :: (.Z, 0) :: rest2)) (4 * d + 2) =
                  some (evalMacroCfg .mCR (push01 (d + 1) L) rest2) := by
                dsimp only [evalMacroCfg, encSide, encTok, rep0]
                rw [encSide_push01,
                  show rep10 (d + 1) ((0 : Fin 2) >> encSide rest2) =
                    rep10 d ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encSide rest2)))
                    from (rep10_cons_10 d _).symm,
                  show rep01 (d + 1) (encSide L) =
                    (0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)) from rfl]
                exact mtrans_eq s2 h2
              exact packStep (by omega) hms
                (by simp [validState, validSide_push01 (d + 1) hvL,
                  validSide_tail (validSide_tail hvR)])
            | succ dr =>
              have hsw := sweep_B_10 d (encSide L)
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encSide (tailZ dr rest2))))
              have h1 := step_B1_R ((1 : Fin 2) >> rep01 d (encSide L))
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encSide (tailZ dr rest2))))
              have h2 := step_D0_R ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)))
                ((0 : Fin 2) >> ((0 : Fin 2) >> encSide (tailZ dr rest2)))
              have h3 := step_C0_R
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L))))
                ((0 : Fin 2) >> encSide (tailZ dr rest2))
              have h4 := step_E0_R
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)))))
                (encSide (tailZ dr rest2))
              have h5 := step_E0_L
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L))))
                ((1 : Fin 2) >> encSide (tailZ dr rest2))
              have h6 := step_E0_L
                ((0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)))
                ((1 : Fin 2) >> ((1 : Fin 2) >> encSide (tailZ dr rest2)))
              have s1 := multiStep_trans hsw h1
              have s2 := multiStep_trans s1 h2
              have s3 := multiStep_trans s2 h3
              have s4 := multiStep_trans s3 h4
              have s5 := multiStep_trans s4 h5
              have hms : multiStep target_tm
                  (evalMacroCfg .mBR L ((.P, d) :: (.Z, dr + 1) :: rest2)) (4 * d + 6) =
                  some (evalMacroCfg .mEL (push01 (d + 1) L) (push111 (tailZ dr rest2))) := by
                have hrz : encSide ((.Z, dr + 1) :: rest2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> encSide (tailZ dr rest2)) := by
                  calc encSide ((.Z, dr + 1) :: rest2)
                      = (0 : Fin 2) >> encSide ((.Z, dr) :: rest2) := rfl
                    _ = (0 : Fin 2) >> ((0 : Fin 2) >> encSide (tailZ dr rest2)) := by
                        rw [encSide_tailZ]
                dsimp only [evalMacroCfg]
                rw [encSide, hrz]
                dsimp only [encTok]
                rw [encSide_push01, encSide_push111,
                  show rep10 (d + 1) ((0 : Fin 2) >> ((0 : Fin 2) >> encSide (tailZ dr rest2))) =
                    rep10 d ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
                      encSide (tailZ dr rest2))))) from (rep10_cons_10 d _).symm,
                  show rep01 (d + 1) (encSide L) =
                    (0 : Fin 2) >> ((1 : Fin 2) >> rep01 d (encSide L)) from rfl]
                exact mtrans_eq s5 h6
              have hvR_t : validSide (tailZ dr rest2) = true :=
                validSide_tailZ (validSide_tailZ (validSide_tail hvR))
              obtain ⟨hvR_out, rO, restO, hROeq⟩ := validSide_push111 hvR_t
              rw [hROeq] at hvR_out
              exact packStep (by omega) hms
                (by simp [validState, validSide_push01 (d + 1) hvL, hvR_out, hROeq])
  | mCR =>
    obtain ⟨_, hsw⟩ := reach_sweepCRGo R 0 L (evalMacroCfg .mCR L R) rfl
    obtain ⟨hvL1, hvR1, hnotP⟩ := sweepCRGo_valid R 0 L hvL hvR
    set cSw := (sweepCRGo R 0 L).1
    set L1 := (sweepCRGo R 0 L).2.1
    rcases hR1 : (sweepCRGo R 0 L).2.2 with _ | ⟨⟨tR, d⟩, restR⟩
    · rw [hR1] at hsw hvR1
      have h1 := step_C0_R ((0 : Fin 2) >> encSide L1) default
      have h2 : multiStep target_tm
          (((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1)) {{(4 : Fin 6)}}> default) 1 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1)) <{{(4 : Fin 6)}}
            ((1 : Fin 2) >> default)) := by
        have ht := step_E0_R ((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1)) default
        rwa [zero_cons_default] at ht
      have h3 := step_E0_L ((0 : Fin 2) >> encSide L1)
        ((1 : Fin 2) >> (default : ListBlank (Fin 2)))
      have h4 := step_E0_L (encSide L1)
        ((1 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))
      have s2 := multiStep_trans h1 h2
      have s3 := multiStep_trans s2 h3
      have hms1 : multiStep target_tm (evalMacroCfg .mCR L1 []) 4 =
          some (evalMacroCfg .mEL L1 [(.O, 1)]) := by
        dsimp only [evalMacroCfg, encSide, encTok]
        rw [rep1, rep1, rep1, zero_cons_default]
        exact mtrans_eq s3 h4
      exact packStep (k := cSw + 4) (by omega) (mtrans_eq hsw hms1)
        (by simp [validState, validSide, hvL1])
    · rw [hR1] at hsw hvR1 hnotP
      cases tR with
      | P => exact absurd rfl (hnotP d restR)
      | Z =>
        have h1 := step_C0_R ((0 : Fin 2) >> encSide L1)
          ((0 : Fin 2) >> encSide (tailZ d restR))
        have h2 := step_E0_R ((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
          (encSide (tailZ d restR))
        have h3 := step_E0_L ((0 : Fin 2) >> encSide L1)
          ((1 : Fin 2) >> encSide (tailZ d restR))
        have h4 := step_E0_L (encSide L1)
          ((1 : Fin 2) >> ((1 : Fin 2) >> encSide (tailZ d restR)))
        have s2 := multiStep_trans h1 h2
        have s3 := multiStep_trans s2 h3
        have hms1 : multiStep target_tm (evalMacroCfg .mCR L1 ((.Z, d) :: restR)) 4 =
            some (evalMacroCfg .mEL L1 (push111 (tailZ d restR))) := by
          dsimp only [evalMacroCfg]; rw [encSide_tailZ, encSide_push111]
          exact mtrans_eq s3 h4
        obtain ⟨hvR_out, rO, restO, hROeq⟩ := validSide_push111 (validSide_tailZ hvR1)
        rw [hROeq] at hvR_out
        exact packStep (k := cSw + 4) (by omega) (mtrans_eq hsw hms1)
          (by simp [validState, hvL1, hvR_out, hROeq])
      | O =>
        cases d with
        | zero =>
          have h1 := step_C0_R ((0 : Fin 2) >> encSide L1)
            ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
          have h2 := step_E1_R ((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
            ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
          have h3 := step_F0_L ((0 : Fin 2) >> encSide L1)
            ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
          have h4 := step_D0_R ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
            ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
          have h5 := step_C1_R
            ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
            ((0 : Fin 2) >> encSide restR)
          have h6 := step_A0_L ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
            ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
          have s2 := multiStep_trans h1 h2
          have s3 := multiStep_trans s2 h3
          have s4 := multiStep_trans s3 h4
          have s5 := multiStep_trans s4 h5
          have hms1 : multiStep target_tm (evalMacroCfg .mCR L1 ((.O, 0) :: restR)) 6 =
              some (evalMacroCfg .mBR (pushP 0 L1) (pushP 0 restR)) := by
            dsimp only [evalMacroCfg, encSide, encTok]
            rw [encSide_pushP, encSide_pushP, rep1, rep1, rep1, rep10, rep10]
            exact mtrans_eq s5 h6
          exact packStep (k := cSw + 6) (by omega) (mtrans_eq hsw hms1)
            (by simp [validState, validSide_pushP 0 hvL1,
              validSide_pushP 0 (validSide_tail hvR1)])
        | succ d' =>
          cases d' with
          | zero =>
            have h1 := step_C0_R ((0 : Fin 2) >> encSide L1)
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))))
            have h2 := step_E1_R ((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
            have h3 := step_F0_L ((0 : Fin 2) >> encSide L1)
              ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))))
            have h4 := step_D0_R ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
            have h5 := step_C1_R
              ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
              ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
            have h6 := step_A0_L ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
            have h7 := step_B1_R
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
              ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
            have h8 := step_D1_R
              ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))))
              ((0 : Fin 2) >> encSide restR)
            have h9 := step_B0_L
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
              ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR))
            have h10 := step_C1_L ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide restR)))
            have s2 := multiStep_trans h1 h2
            have s3 := multiStep_trans s2 h3
            have s4 := multiStep_trans s3 h4
            have s5 := multiStep_trans s4 h5
            have s6 := multiStep_trans s5 h6
            have s7 := multiStep_trans s6 h7
            have s8 := multiStep_trans s7 h8
            have s9 := multiStep_trans s8 h9
            have hms1 : multiStep target_tm (evalMacroCfg .mCR L1 ((.O, 1) :: restR)) 10 =
                some (evalMacroCfg .mAL (pushP 0 L1) (pushP 0 restR)) := by
              dsimp only [evalMacroCfg, encSide, encTok]
              rw [encSide_pushP, encSide_pushP, rep1, rep1, rep1, rep1, rep10, rep10]
              exact mtrans_eq s9 h10
            exact packStep (k := cSw + 10) (by omega) (mtrans_eq hsw hms1)
              (by simp [validState, validSide_pushP 0 hvL1,
                validSide_pushP 0 (validSide_tail hvR1)])
          | succ d'' =>
            have h1 := step_C0_R ((0 : Fin 2) >> encSide L1)
              ((1 : Fin 2) >> ((1 : Fin 2) >> rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR)))
            have h2 := step_E1_R ((0 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((1 : Fin 2) >> rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have h3 := step_F0_L ((0 : Fin 2) >> encSide L1)
              ((0 : Fin 2) >> ((1 : Fin 2) >> rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR)))
            have h4 := step_D0_R ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((1 : Fin 2) >> rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have h5 := step_C1_R
              ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
              (rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have h6 := step_A0_L ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((1 : Fin 2) >> rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have h7 := step_B1_R
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
              (rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have h8 := step_D1_R
              ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))))
              (rep1 (d'' + 1) ((0 : Fin 2) >> encSide restR))
            have h9 := step_B0_L
              ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1)))
              (rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have h10 := step_C1_L ((1 : Fin 2) >> ((0 : Fin 2) >> encSide L1))
              ((0 : Fin 2) >> rep1 (d'' + 2) ((0 : Fin 2) >> encSide restR))
            have s2 := multiStep_trans h1 h2
            have s3 := multiStep_trans s2 h3
            have s4 := multiStep_trans s3 h4
            have s5 := multiStep_trans s4 h5
            have s6 := multiStep_trans s5 h6
            have s7 := multiStep_trans s6 h7
            have s8 := multiStep_trans s7 h8
            have s9 := multiStep_trans s8 h9
            have hms1 : multiStep target_tm (evalMacroCfg .mCR L1 ((.O, d'' + 2) :: restR)) 10 =
                some (evalMacroCfg .mAL (pushP 0 L1) ((.O, d'') :: restR)) := by
              dsimp only [evalMacroCfg, encSide, encTok]
              rw [encSide_pushP, rep10, rep10]
              exact mtrans_eq s9 h10
            exact packStep (k := cSw + 10) (by omega) (mtrans_eq hsw hms1)
              (by simp [validState, validSide_pushP 0 hvL1,
                validSide_cons_O d'' (validSide_tail hvR1)])
  | mEL =>
    cases R with
    | nil => simp at hvM
    | cons rR restR =>
      rcases rR with ⟨tR, r⟩
      cases tR with
      | P | Z => simp at hvM
      | O =>
        cases L with
        | nil =>
          have hms : multiStep target_tm (evalMacroCfg .mEL [] ((.O, r) :: restR)) 1 =
              some (evalMacroCfg .mEL [] ((.O, r + 1) :: restR)) := by
            dsimp only [evalMacroCfg, encSide, encTok]
            rw [← zero_cons_default]
            exact step_E0_L default (rep1 (r + 2) ((0 : Fin 2) >> encSide restR))
          exact packStep (by decide) hms
            (by simp [validState, validSide, validSide_cons_O (r + 1) (validSide_tail hvR)])
        | cons rL restL =>
          rcases rL with ⟨tL, d⟩
          cases tL with
          | O =>
            refine ⟨(rep1 (d + 1) ((0 : Fin 2) >> encSide restL)) <{{(5 : Fin 6)}}
                ((0 : Fin 2) >> encSide ((.O, r) :: restR)),
              ⟨1, by decide, ?_⟩, Or.inr ?_⟩
            · dsimp only [evalMacroCfg, encSide, encTok]
              rw [rep1]
              exact step_E1_L (rep1 (d + 1) ((0 : Fin 2) >> encSide restL))
                (encSide ((.O, r) :: restR))
            · rw [rep1, step_F1_L_none]; rfl
          | P =>
            have h1 := step_E1_L ((0 : Fin 2) >> encSide (tailP d restL))
              (encSide ((.O, r) :: restR))
            have h2 := step_F0_L (encSide (tailP d restL))
              ((0 : Fin 2) >> encSide ((.O, r) :: restR))
            have h3 := step_D0_R ((1 : Fin 2) >> encSide (tailP d restL))
              (encSide ((.O, r) :: restR))
            have h4 := step_C1_R ((0 : Fin 2) >> ((1 : Fin 2) >> encSide (tailP d restL)))
              (rep1 (r + 1) ((0 : Fin 2) >> encSide restR))
            have h5 := step_A0_L ((1 : Fin 2) >> encSide (tailP d restL))
              (rep1 (r + 2) ((0 : Fin 2) >> encSide restR))
            have hms : multiStep target_tm
                (evalMacroCfg .mEL ((.P, d) :: restL) ((.O, r) :: restR)) 5 =
                some (evalMacroCfg .mBR (push1 (tailP d restL)) ((.O, r) :: restR)) := by
              have s2 := multiStep_trans h1 h2
              have h3p := multiStep_trans s2 h3
              dsimp only [evalMacroCfg]
              rw [encSide_tailP, encSide_push1]
              dsimp only [encSide, encTok] at h3p ⊢
              rw [rep1] at h3p
              have s4 := multiStep_trans h3p h4
              exact mtrans_eq s4 h5
            exact packStep (by decide) hms
              (by simp [validState, validSide_push1 (validSide_tailP hvL), hvR])
          | Z =>
            rcases validSide_cons_Z_cases hvL with ⟨c, Ls2, rfl, _⟩ | ⟨rfl, c, Ls2, rfl, _⟩
            · have hsw := sweep_E_zeros (d + 1)
                ((1 : Fin 2) >> ((0 : Fin 2) >> encSide (tailP c Ls2)))
                (encSide ((.O, r) :: restR))
              have hRrep : rep1 (d + 1) (encSide ((.O, r) :: restR)) =
                  encSide ((.O, r + d + 1) :: restR) := by
                dsimp only [encSide, encTok]
                rw [← rep1_add, show d + 1 + (r + 2) = r + d + 1 + 2 by omega]
              have h1 := step_E1_L ((0 : Fin 2) >> encSide (tailP c Ls2))
                (encSide ((.O, r + d + 1) :: restR))
              have h2 := step_F0_L (encSide (tailP c Ls2))
                ((0 : Fin 2) >> encSide ((.O, r + d + 1) :: restR))
              have h3 := step_D0_R ((1 : Fin 2) >> encSide (tailP c Ls2))
                (encSide ((.O, r + d + 1) :: restR))
              have h4 := step_C1_R ((0 : Fin 2) >> ((1 : Fin 2) >> encSide (tailP c Ls2)))
                (rep1 (r + d + 2) ((0 : Fin 2) >> encSide restR))
              have h5 := step_A0_L ((1 : Fin 2) >> encSide (tailP c Ls2))
                (rep1 (r + d + 3) ((0 : Fin 2) >> encSide restR))
              have hms : multiStep target_tm
                  (evalMacroCfg .mEL ((.Z, d) :: (.P, c) :: Ls2) ((.O, r) :: restR)) (d + 6) =
                  some (evalMacroCfg .mBR (push1 (tailP c Ls2)) ((.O, r + d + 1) :: restR)) := by
                have hsw' : multiStep target_tm
                    (evalMacroCfg .mEL ((.Z, d) :: (.P, c) :: Ls2) ((.O, r) :: restR)) (d + 1) =
                    some (((1 : Fin 2) >> ((0 : Fin 2) >> encSide (tailP c Ls2))) <{{(4 : Fin 6)}}
                      encSide ((.O, r + d + 1) :: restR)) := by
                  dsimp only [evalMacroCfg]
                  rw [show encSide ((.Z, d) :: (.P, c) :: Ls2) =
                    rep0 (d + 1) (encSide ((.P, c) :: Ls2)) from rfl,
                    encSide_tailP, ← hRrep]
                  exact hsw
                have s2 := multiStep_trans h1 h2
                have h3p := multiStep_trans s2 h3
                dsimp only [encSide, encTok] at h3p
                rw [rep1] at h3p
                have s4 := multiStep_trans h3p h4
                have h5p := multiStep_trans s4 h5
                dsimp only [evalMacroCfg]
                rw [encSide_push1]
                dsimp only [encSide, encTok]
                exact mtrans_eq hsw' h5p
              exact packStep (by omega) hms
                (by simp [validState,
                  validSide_push1 (validSide_tailP (validSide_tail hvL)),
                  validSide_cons_O (r + d + 1) (validSide_tail hvR)])
            · refine ⟨(rep1 (c + 1) ((0 : Fin 2) >> encSide Ls2)) <{{(5 : Fin 6)}}
                  ((0 : Fin 2) >> ((1 : Fin 2) >> encSide ((.O, r) :: restR))),
                ⟨2, by decide, ?_⟩, Or.inr ?_⟩
              · dsimp only [evalMacroCfg, encSide, encTok]
                rw [rep0, rep1]
                have h1 := step_E0_L
                  ((1 : Fin 2) >> rep1 (c + 1) ((0 : Fin 2) >> encSide Ls2))
                  (encSide ((.O, r) :: restR))
                have h2 := step_E1_L (rep1 (c + 1) ((0 : Fin 2) >> encSide Ls2))
                  ((1 : Fin 2) >> encSide ((.O, r) :: restR))
                exact mtrans_eq h1 h2
              · rw [rep1, step_F1_L_none]; rfl

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_modeSpec ValidSeg modeOf segsL segsR encSegL encSegR evalCfg
    [.mAL, .mBR, .mCR, .mEL]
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

end BusyBeaver.M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH
