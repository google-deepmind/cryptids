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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD.SolutionPart2

/-!
# Busy Beaver Machine `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open BusyBeaver

local notation "zB" => ListBlank (Fin 2)

private theorem target_tm_eq_tm31 : target_tm = tm31 := by
  funext q b
  match q, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- Boundary checkpoint modes at blank right tape `default` (`vR = .id []`),
    splitting each `Mode31` (`mAL`, `mAR`, `mDR`) by whether the top `P` block
    starts with a single `0` (`*F`, or empty `P`) or double `00` (`*T`). -/
inductive SegMode where
  | mALF
  | mALT
  | mARF
  | mART
  | mDRF
  | mDRT
  deriving DecidableEq

/-- Sub-Kraft prefix-code tokens for the left half-tape (`[1]`, `[0, 1]`, `[0, 0, 1]`),
    certifying `NoFactor [0, 0, 0, 1]` unconditionally. -/
inductive LTok where
  | t1
  | t01
  | t001
  deriving DecidableEq

def lWord : LTok → List (Fin 2)
  | .t1 => [1]
  | .t01 => [0, 1]
  | .t001 => [0, 0, 1]

/-- Segmented state `(mode, d, ts)`: leading unary `1^d` run followed by `LTok` stack `ts`. -/
abbrev SegState := SegMode × ℕ × List LTok

def ValidSeg (s : SegState) : Prop :=
  (match s.2.2 with | .t1 :: _ => False | _ => True) ∧
  (s.2.1 = 0 → s.2.2 = []) ∧
  (match s.1 with | .mALT | .mART | .mDRT => 1 ≤ s.2.1 | _ => True)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

def encToks : List LTok → zB
  | [] => default
  | tok :: rest => lWord tok +> encToks rest

/-- Two-region left half-tape: unary `[1]^d` register `.reg` followed by `LTok` stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.map lWord)]

/-- Empty right half-tape `default` at `Empty-R` Poincaré return checkpoints. -/
def segsR (_ : SegState) : List (SegRegionKind (Fin 2)) := []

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

private theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prependOnes s.2.1 (encToks s.2.2) := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ s.2.1) +>
    evalSegmentedHalf [.finWord (s.2.2.map lWord)] = prependOnes s.2.1 (encToks s.2.2)
  rw [evalSegmentedHalf_lWord, ones_pow_append]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let body := prependOnes s.2.1 (encToks s.2.2)
  match s.1 with
  | .mALF => body <{{(0 : Fin 6)}} default
  | .mALT => ((0 : Fin 2) >> body) <{{(0 : Fin 6)}} default
  | .mARF => ((0 : Fin 2) >> body) {{(0 : Fin 6)}}> default
  | .mART => ((0 : Fin 2) >> (0 : Fin 2) >> body) {{(0 : Fin 6)}}> default
  | .mDRF => ((0 : Fin 2) >> body) {{(3 : Fin 6)}}> default
  | .mDRT => ((0 : Fin 2) >> (0 : Fin 2) >> body) {{(3 : Fin 6)}}> default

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
  | mALF =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsL]
    exact Or.inr (Or.inl (by simp [evalCfg, segsR, evalSegmentedHalf, applyView]))
  | mALT =>
    refine ⟨0, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsL]
    exact Or.inr (Or.inl (by simp [evalCfg, segsR, evalSegmentedHalf, applyView]))
  | mARF =>
    refine ⟨0, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsL]
    exact Or.inr (Or.inr (by simp [evalCfg, segsR, evalSegmentedHalf, applyView]))
  | mART =>
    refine ⟨0, .id [0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsL]
    exact Or.inr (Or.inr (by simp [evalCfg, segsR, evalSegmentedHalf, applyView]))
  | mDRF =>
    refine ⟨3, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsL]
    exact Or.inr (Or.inr (by simp [evalCfg, segsR, evalSegmentedHalf, applyView]))
  | mDRT =>
    refine ⟨3, .id [0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    rw [evalSegmentedHalf_segsL]
    exact Or.inr (Or.inr (by simp [evalCfg, segsR, evalSegmentedHalf, applyView]))

-- 100% `Or.inl` bilateral nowhere-density: `[0, 0, 0, 1]` on L, `[1]` on R.

private abbrev patL : List (Fin 2) := [0, 0, 0, 1]

private theorem noFactor_patL_default : WordRunStack.NoFactor patL default :=
  WordRunStack.noFactor_default patL 3 (by decide) (by decide)

private theorem noFactor_patL_cons_one {t : zB} (ht : WordRunStack.NoFactor patL t) :
    WordRunStack.NoFactor patL ((1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne patL 1 t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

private theorem noFactor_patL_encToks : ∀ ts : List LTok,
    WordRunStack.NoFactor patL (encToks ts)
  | [] => noFactor_patL_default
  | tok :: rest => by
    have ih := noFactor_patL_encToks rest
    cases tok with
    | t1 => exact noFactor_patL_cons_one ih
    | t01 =>
      change WordRunStack.NoFactor patL ((0 : Fin 2) >> (1 : Fin 2) >> encToks rest)
      have h1 := noFactor_patL_cons_one ih
      exact WordRunStack.noFactor_cons_of_nth_ne patL 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    | t001 =>
      change WordRunStack.NoFactor patL ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encToks rest)
      have h1 := noFactor_patL_cons_one ih
      have h01 : WordRunStack.NoFactor patL ((0 : Fin 2) >> (1 : Fin 2) >> encToks rest) :=
        WordRunStack.noFactor_cons_of_nth_ne patL 0 _ h1 1 (by decide)
          (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne patL 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

private theorem noFactor_patL_prependOnes (d : ℕ) {t : zB}
    (ht : WordRunStack.NoFactor patL t) :
    WordRunStack.NoFactor patL (prependOnes d t) := by
  induction d with
  | zero => exact ht
  | succ k ih => exact noFactor_patL_cons_one ih

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL patL
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_patL_prependOnes s.2.1 (noFactor_patL_encToks s.2.2))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1]
    (fun _ _ => WordRunStack.noFactor_default [1] 0 (by decide) (by decide))

-- Exact bijection between `ValidSeg` and `Empty-R` `enc31 ⟨m31, P, []⟩` configurations.

private theorem prependOnes_eq_pushOnesAux (d : ℕ) (t : zB) :
    prependOnes d t = pushOnesAux d t := by
  induction d with
  | zero => rfl
  | succ k ih => simp [prependOnes, pushOnesAux, ih]

private theorem pushOnesAux_succ_right (d : ℕ) (t : zB) :
    pushOnesAux (d + 1) t = pushOnesAux d (ListBlank.cons 1 t) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    change ListBlank.cons 1 (pushOnesAux (k + 1) t) =
      ListBlank.cons 1 (pushOnesAux k (ListBlank.cons 1 t))
    rw [ih]

private theorem pushOnes_succ_right (d : ℕ) (t : zB) :
    pushOnes (d + 1) t = pushOnes d (ListBlank.cons 1 t) := by
  simp [pushOnes, pushOnesAux_succ_right]

private def addOnesTok : ℕ → List LTok → List LTok
  | 0, ts => ts
  | d + 1, ts => .t1 :: addOnesTok d ts

private theorem encToks_addOnesTok (d : ℕ) (ts : List LTok) :
    encToks (addOnesTok d ts) = pushOnesAux d (encToks ts) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [addOnesTok, encToks, lWord, pushOnesAux, ih]
    rfl

private def pToToks : List PElem31 → List LTok
  | [] => []
  | (false, d) :: Ps => .t01 :: addOnesTok d (pToToks Ps)
  | (true, d) :: Ps => .t001 :: addOnesTok d (pToToks Ps)

private theorem pToToks_not_t1 (P : List PElem31) :
    match pToToks P with | .t1 :: _ => False | _ => True := by
  rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩ <;> trivial

private theorem encToks_pToToks (P : List PElem31) :
    encToks (pToToks P) = encP31 P := by
  induction P with
  | nil => rfl
  | cons x Ps ih =>
    rcases x with ⟨_ | _, d⟩
    · change (0 : Fin 2) >> (1 : Fin 2) >> encToks (addOnesTok d (pToToks Ps)) =
        ListBlank.cons 0 (pushOnes d (encP31 Ps))
      rw [encToks_addOnesTok, ih]; rfl
    · change (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encToks (addOnesTok d (pToToks Ps)) =
        ListBlank.cons 0 (ListBlank.cons 0 (pushOnes d (encP31 Ps)))
      rw [encToks_addOnesTok, ih]; rfl

private def toksToPAux (b : Bool) (d : ℕ) : List LTok → List PElem31
  | [] => [(b, d)]
  | .t1 :: rest => toksToPAux b (d + 1) rest
  | .t01 :: rest => (b, d) :: toksToPAux false 0 rest
  | .t001 :: rest => (b, d) :: toksToPAux true 0 rest

private theorem encP31_toksToPAux (rest : List LTok) (b : Bool) (d : ℕ) :
    encP31 (toksToPAux b d rest) = ListBlank.cons 0 (pushPTail (b, d) (encToks rest)) := by
  induction rest generalizing b d with
  | nil => rfl
  | cons tok rest' ih =>
    cases tok with
    | t1 =>
      simp only [toksToPAux, ih, encToks, lWord]
      cases b <;> simp [pushPTail, pushOnes_succ_right]
    | t01 =>
      simp only [toksToPAux, encP31, ih, encToks, lWord, pushPTail]
      rfl
    | t001 =>
      simp only [toksToPAux, encP31, ih, encToks, lWord, pushPTail]
      rfl

private def toksToP : List LTok → List PElem31
  | [] => []
  | .t01 :: rest => toksToPAux false 0 rest
  | .t001 :: rest => toksToPAux true 0 rest
  | .t1 :: _ => []

private theorem encP31_toksToP (ts : List LTok)
    (h : match ts with | .t1 :: _ => False | _ => True) :
    encP31 (toksToP ts) = encToks ts := by
  cases ts with
  | nil => rfl
  | cons tok rest =>
    cases tok with
    | t1 => exact False.elim h
    | t01 => simpa [toksToP, pushPTail, pushOnes, pushOnesAux, encToks, lWord] using
        encP31_toksToPAux rest false 0
    | t001 => simpa [toksToP, pushPTail, pushOnes, pushOnesAux, encToks, lWord] using
        encP31_toksToPAux rest true 0

private def encodeEmpR (m : Mode31) (P : List PElem31) : SegState :=
  match m, P with
  | .mAL, [] => (.mALF, 0, [])
  | .mAR, [] => (.mARF, 0, [])
  | .mDR, [] => (.mDRF, 0, [])
  | .mAL, (false, d) :: Ps => (.mALF, d + 1, pToToks Ps)
  | .mAL, (true, d) :: Ps => (.mALT, d + 1, pToToks Ps)
  | .mAR, (false, d) :: Ps => (.mARF, d + 1, pToToks Ps)
  | .mAR, (true, d) :: Ps => (.mART, d + 1, pToToks Ps)
  | .mDR, (false, d) :: Ps => (.mDRF, d + 1, pToToks Ps)
  | .mDR, (true, d) :: Ps => (.mDRT, d + 1, pToToks Ps)

private theorem encodeEmpR_valid (m : Mode31) (P : List PElem31) :
    ValidSeg (encodeEmpR m P) := by
  cases m with
  | mAL | mAR | mDR =>
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · exact ⟨trivial, fun _ => rfl, trivial⟩
    · exact ⟨pToToks_not_t1 Ps, fun h => Nat.noConfusion h, trivial⟩
    · exact ⟨pToToks_not_t1 Ps, fun h => Nat.noConfusion h, Nat.succ_pos d⟩

private theorem evalCfg_encodeEmpR (m : Mode31) (P : List PElem31) :
    evalCfg (encodeEmpR m P) = enc31 ⟨m, P, []⟩ := by
  cases m with
  | mAL =>
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · rfl
    · simp only [encodeEmpR, evalCfg, enc31, encPTail31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, encToks_pToToks]; rfl
    · simp only [encodeEmpR, evalCfg, enc31, encPTail31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, encToks_pToToks]; rfl
  | mAR =>
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · simp only [encodeEmpR, evalCfg, enc31, encP31, encZ31, prependOnes, encToks]
      rw [BusyBeaver.zero_cons_default]
    · simp only [encodeEmpR, evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, encToks_pToToks]; rfl
    · simp only [encodeEmpR, evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, encToks_pToToks]; rfl
  | mDR =>
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · simp only [encodeEmpR, evalCfg, enc31, encP31, encZ31, prependOnes, encToks]
      rw [BusyBeaver.zero_cons_default]
    · simp only [encodeEmpR, evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, encToks_pToToks]; rfl
    · simp only [encodeEmpR, evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, encToks_pToToks]; rfl

private theorem decodeEmpR_exists (m : SegMode) (d : ℕ) (ts : List LTok)
    (hv : ValidSeg (m, d, ts)) :
    ∃ m31 P, evalCfg (m, d, ts) = enc31 ⟨m31, P, []⟩ := by
  rcases hv with ⟨hnt1, hd0, hm1⟩
  cases d with
  | zero =>
    have hts : ts = [] := hd0 rfl
    subst hts
    cases m with
    | mALF => exact ⟨.mAL, [], rfl⟩
    | mARF =>
      refine ⟨.mAR, [], ?_⟩
      simp only [evalCfg, enc31, encP31, encZ31, prependOnes, encToks]
      rw [BusyBeaver.zero_cons_default]
    | mDRF =>
      refine ⟨.mDR, [], ?_⟩
      simp only [evalCfg, enc31, encP31, encZ31, prependOnes, encToks]
      rw [BusyBeaver.zero_cons_default]
    | mALT | mART | mDRT => simp at hm1
  | succ d' =>
    have hts := encP31_toksToP ts hnt1
    cases m with
    | mALF =>
      refine ⟨.mAL, (false, d') :: toksToP ts, ?_⟩
      simp only [evalCfg, enc31, encPTail31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, hts]; rfl
    | mALT =>
      refine ⟨.mAL, (true, d') :: toksToP ts, ?_⟩
      simp only [evalCfg, enc31, encPTail31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, hts]; rfl
    | mARF =>
      refine ⟨.mAR, (false, d') :: toksToP ts, ?_⟩
      simp only [evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, hts]; rfl
    | mART =>
      refine ⟨.mAR, (true, d') :: toksToP ts, ?_⟩
      simp only [evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, hts]; rfl
    | mDRF =>
      refine ⟨.mDR, (false, d') :: toksToP ts, ?_⟩
      simp only [evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, hts]; rfl
    | mDRT =>
      refine ⟨.mDR, (true, d') :: toksToP ts, ?_⟩
      simp only [evalCfg, enc31, encP31, encZ31, pushPTail,
        prependOnes_eq_pushOnesAux, hts]; rfl

-- Structural `List`-induction lifting `bounce_terminates_gb` (`P = []`) to ALL `⟨m, P, Z⟩`.

private theorem empR_callF_step {d : ℕ} {Ps : List PElem31} {m : Mode31} {Z : List ℕ}
    (hm : m = .mAR ∨ m = .mDR)
    (hal : ∀ d' W, EmpRReachable (enc31 ⟨.mAL, (false, d') :: Ps, W⟩)) :
    EmpRReachable (enc31 ⟨m, (false, d) :: Ps, Z⟩) := by
  let b : Bool := match m with | .mDR => true | _ => false
  have hsound : CallFSound d Ps (enc31 ⟨m, (false, d) :: Ps, Z⟩) (callF b Z) := by
    rcases hm with rfl | rfl
    · exact callF_sound false Z d Ps
    · exact callF_sound true Z d Ps
  cases hr : callF b Z with
  | halt => rw [hr] at hsound; exact hsound
  | empty => rw [hr] at hsound; exact hsound
  | r0 W => rw [hr] at hsound; exact empR_of_reachesStar hsound (hal d W)
  | r1 W => rw [hr] at hsound; exact empR_of_reachesStar hsound (hal (d + 1) W)

private theorem empR_callT_step {d : ℕ} {Ps : List PElem31} {m : Mode31} {Z : List ℕ}
    (hm : m = .mAR ∨ m = .mDR)
    (halT : ∀ W, EmpRReachable (enc31 ⟨.mAL, (true, d) :: Ps, W⟩))
    (halF : ∀ d' W, EmpRReachable (enc31 ⟨.mAL, (false, d') :: Ps, W⟩)) :
    EmpRReachable (enc31 ⟨m, (true, d) :: Ps, Z⟩) := by
  let b : Bool := match m with | .mDR => true | _ => false
  have hsound : CallTSound d Ps (enc31 ⟨m, (true, d) :: Ps, Z⟩) (callT b Z) := by
    rcases hm with rfl | rfl
    · exact callT_sound false Z d Ps
    · exact callT_sound true Z d Ps
  cases hr : callT b Z with
  | halt => rw [hr] at hsound; exact hsound
  | empty => rw [hr] at hsound; exact hsound
  | rT W => rw [hr] at hsound; exact empR_of_reachesStar hsound (halT W)
  | rF0 W => rw [hr] at hsound; exact empR_of_reachesStar hsound (halF d W)
  | rF1 W => rw [hr] at hsound; exact empR_of_reachesStar hsound (halF (d + 1) W)

private theorem empR_alF_23 {Ps : List PElem31}
    (hPop : ∀ W, EmpRReachable (enc31 ⟨.mAL, Ps, W⟩))
    (hAdd3 : ∀ W, EmpRReachable (enc31 ⟨.mAR, addOnes3 Ps, W⟩)) :
    (∀ W, EmpRReachable (enc31 ⟨.mAL, (false, 2) :: Ps, W⟩)) ∧
    (∀ W, EmpRReachable (enc31 ⟨.mAL, (false, 3) :: Ps, W⟩)) := by
  refine ⟨fun W => ?_, fun W => ?_⟩
  · exact empR_of_stepSeg31 rfl (empR_of_stepSeg31 rfl (hPop _))
  · exact empR_of_stepSeg31 rfl (empR_of_stepSeg31 rfl (hAdd3 _))

private theorem empR_stack_reaches (Ps : List PElem31) :
    (∀ (d : ℕ) (m : Mode31) (Z : List ℕ),
      (∃ m' P', ReachesStar tm31 (enc31 ⟨m, (false, d) :: Ps, Z⟩) (enc31 ⟨m', P', []⟩)) ∨
      (∃ cfg', ReachesStar tm31 (enc31 ⟨m, (false, d) :: Ps, Z⟩) cfg' ∧ step tm31 cfg' = none)) ∧
    (∀ (d : ℕ) (m : Mode31) (Z : List ℕ),
      (∃ m' P', ReachesStar tm31 (enc31 ⟨m, (true, d) :: Ps, Z⟩) (enc31 ⟨m', P', []⟩)) ∨
      (∃ cfg', ReachesStar tm31 (enc31 ⟨m, (true, d) :: Ps, Z⟩) cfg' ∧ step tm31 cfg' = none)) := by
  induction Ps with
  | nil =>
    have hBounce : ∀ W, EmpRReachable (enc31 ⟨.mAL, [], W⟩) := bounce_terminates_gb
    have hNil2 : ∀ W, EmpRReachable (enc31 ⟨.mAL, [(false, 2)], W⟩) := fun W =>
      empR_of_stepSeg31 rfl (empR_of_stepSeg31 rfl (hBounce _))
    have hNil3 : ∀ W, EmpRReachable (enc31 ⟨.mAL, [(false, 3)], W⟩) := fun W =>
      empR_of_stepSeg31 rfl (empR_of_stepSeg31 rfl (empR_of_stepSeg31 rfl (hNil2 _)))
    have hNil23 : ∀ m W, (m = .mAR ∨ m = .mDR) → EmpRReachable (enc31 ⟨m, [(false, 2)], W⟩) := by
      intro m W hm
      let b : Bool := match m with | .mDR => true | _ => false
      have hsound : CallFSound 2 [] (enc31 ⟨m, [(false, 2)], W⟩) (callF b W) := by
        rcases hm with rfl | rfl
        · exact callF_sound false W 2 []
        · exact callF_sound true W 2 []
      cases hr : callF b W with
      | halt => rw [hr] at hsound; exact hsound
      | empty => rw [hr] at hsound; exact hsound
      | r0 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (hNil2 W')
      | r1 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (hNil3 W')
    have hAlF : ∀ d W, EmpRReachable (enc31 ⟨.mAL, [(false, d)], W⟩) := by
      intro d W
      have hu := unwind_false_even (d / 2) (d % 2) [] W
      have hdeq : 2 * (d / 2) + d % 2 = d := by omega
      rw [hdeq] at hu
      refine empR_of_reachesStar hu ?_
      have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · rw [h0]
        exact empR_of_stepSeg31 rfl (hBounce _)
      · rw [h1]
        cases hZ : List.replicate (d / 2) 1 ++ W with
        | nil => exact empR_of_empty .mAL [(false, 1)]
        | cons z Zs =>
          cases z with
          | zero => exact empR_of_stepSeg31 rfl (hNil23 .mDR Zs (Or.inr rfl))
          | succ k => exact empR_of_stepSeg31 rfl (hNil23 .mAR (k :: Zs) (Or.inl rfl))
    have hF : ∀ d m Z, EmpRReachable (enc31 ⟨m, [(false, d)], Z⟩) := by
      intro d m Z
      cases m with
      | mAL => exact hAlF d Z
      | mAR => exact empR_callF_step (Or.inl rfl) hAlF
      | mDR => exact empR_callF_step (Or.inr rfl) hAlF
    have hAlT : ∀ d W, EmpRReachable (enc31 ⟨.mAL, [(true, d)], W⟩) := by
      intro d W
      let ⟨r, hr⟩ := alTOnEmptyCore d W
      cases r with
      | halt => exact hr
      | empty => exact hr
      | next W' => exact empR_of_reachesStar hr (hBounce W')
    have hT : ∀ d m Z, EmpRReachable (enc31 ⟨m, [(true, d)], Z⟩) := by
      intro d m Z
      cases m with
      | mAL => exact hAlT d Z
      | mAR => exact empR_callT_step (Or.inl rfl) (hAlT d) hAlF
      | mDR => exact empR_callT_step (Or.inr rfl) (hAlT d) hAlF
    exact ⟨hF, hT⟩
  | cons x Ps' ih =>
    rcases ih with ⟨ihF, ihT⟩
    have hAdd3 : ∀ m W, EmpRReachable (enc31 ⟨m, addOnes3 (x :: Ps'), W⟩) := by
      intro m W
      rcases x with ⟨_ | _, d0⟩
      · exact ihF (d0 + 3) m W
      · have h23 := empR_alF_23 (Ps := (false, d0) :: Ps')
          (fun W' => ihF d0 .mAL W') (fun W' => ihF (d0 + 3) .mAR W')
        cases m with
        | mAL => exact h23.1 W
        | mAR =>
          have hsound := callF_sound false W 2 ((false, d0) :: Ps')
          cases hr : callF false W with
          | halt => rw [hr] at hsound; exact hsound
          | empty => rw [hr] at hsound; exact hsound
          | r0 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (h23.1 W')
          | r1 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (h23.2 W')
        | mDR =>
          have hsound := callF_sound true W 2 ((false, d0) :: Ps')
          cases hr : callF true W with
          | halt => rw [hr] at hsound; exact hsound
          | empty => rw [hr] at hsound; exact hsound
          | r0 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (h23.1 W')
          | r1 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (h23.2 W')
    have hAlF : ∀ d W, EmpRReachable (enc31 ⟨.mAL, (false, d) :: x :: Ps', W⟩) := by
      intro d W
      have hu := unwind_false_even (d / 2) (d % 2) (x :: Ps') W
      have hdeq : 2 * (d / 2) + d % 2 = d := by omega
      rw [hdeq] at hu
      refine empR_of_reachesStar hu ?_
      have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · rw [h0]
        refine empR_of_stepSeg31 rfl ?_
        rcases x with ⟨_ | _, d0⟩
        · exact ihF d0 .mAL _
        · exact ihT d0 .mAL _
      · rw [h1]
        cases hZ : List.replicate (d / 2) 1 ++ W with
        | nil => exact empR_of_empty .mAL ((false, 1) :: x :: Ps')
        | cons z Zs =>
          cases z with
          | zero => exact empR_of_stepSeg31 rfl (hAdd3 .mDR Zs)
          | succ k => exact empR_of_stepSeg31 rfl (hAdd3 .mAR (k :: Zs))
    have hF : ∀ d m Z, EmpRReachable (enc31 ⟨m, (false, d) :: x :: Ps', Z⟩) := by
      intro d m Z
      cases m with
      | mAL => exact hAlF d Z
      | mAR => exact empR_callF_step (Or.inl rfl) hAlF
      | mDR => exact empR_callF_step (Or.inr rfl) hAlF
    have hAlT : ∀ d W, EmpRReachable (enc31 ⟨.mAL, (true, d) :: x :: Ps', W⟩) := by
      intro d W
      rcases x with ⟨_ | _, d0⟩
      · have hsound := alTOnF_sound d W d0 Ps'
        cases hr : alTOnF d W with
        | halt => rw [hr] at hsound; exact hsound
        | empty => rw [hr] at hsound; exact hsound
        | r0 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (ihF d0 .mAL W')
        | r1 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (ihF (d0 + 1) .mAL W')
      · have hsound := alTOnT_sound d W d0 Ps'
        cases hr : alTOnT d W with
        | halt => rw [hr] at hsound; exact hsound
        | empty => rw [hr] at hsound; exact hsound
        | rT W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (ihT d0 .mAL W')
        | rF0 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (ihF d0 .mAL W')
        | rF1 W' => rw [hr] at hsound; exact empR_of_reachesStar hsound (ihF (d0 + 1) .mAL W')
    have hT : ∀ d m Z, EmpRReachable (enc31 ⟨m, (true, d) :: x :: Ps', Z⟩) := by
      intro d m Z
      cases m with
      | mAL => exact hAlT d Z
      | mAR => exact empR_callT_step (Or.inl rfl) (hAlT d) hAlF
      | mDR => exact empR_callT_step (Or.inr rfl) (hAlT d) hAlF
    exact ⟨hF, hT⟩

private theorem empR_all (s : SegState31) : EmpRReachable (enc31 s) := by
  rcases s with ⟨m, P, Z⟩
  cases P with
  | nil =>
    have hNil := empR_stack_reaches []
    cases m with
    | mAL => exact bounce_terminates_gb Z
    | mAR =>
      rcases Z with _ | ⟨z, Zs⟩
      · exact empR_of_empty .mAR []
      · rcases z with _ | _ | _ | k
        · exact empR_of_stepSeg31 rfl (bounce_terminates_gb _)
        · rcases Zs with _ | ⟨_ | k2, Zs'⟩
          · exact empR_of_stepSeg31 rfl (empR_of_empty .mAR [(true, 0)])
          · exact empR_of_stepSeg31 rfl (hNil.2 0 .mDR Zs')
          · exact empR_of_stepSeg31 rfl (hNil.2 0 .mAR (k2 :: Zs'))
        · rcases Zs with _ | ⟨_ | k2, Zs'⟩
          · exact empR_of_stepSeg31 rfl (empR_of_empty .mAR [(false, 2)])
          · exact empR_of_stepSeg31 rfl (hNil.1 2 .mDR Zs')
          · exact empR_of_stepSeg31 rfl (hNil.1 2 .mAR (k2 :: Zs'))
        · exact empR_of_stepSeg31 rfl (hNil.1 1 .mAL (0 :: k :: Zs))
    | mDR =>
      rcases Z with _ | ⟨z, Zs⟩
      · exact empR_of_empty .mDR []
      · rcases z with _ | _ | k
        · rcases Zs with _ | ⟨_ | _ | k2, Zs'⟩
          · exact empR_of_stepSeg31 rfl (empR_of_empty .mAR [(false, 2)])
          · exact empR_of_haltSeg31 rfl
          · exact empR_of_stepSeg31 rfl (hNil.1 2 .mDR Zs')
          · exact empR_of_stepSeg31 rfl (hNil.1 2 .mAR (k2 :: Zs'))
        · rcases Zs with _ | ⟨_ | k2, Zs'⟩
          · exact empR_of_stepSeg31 rfl (empR_of_empty .mAR [(false, 2)])
          · exact empR_of_stepSeg31 rfl (hNil.1 2 .mDR Zs')
          · exact empR_of_stepSeg31 rfl (hNil.1 2 .mAR (k2 :: Zs'))
        · exact empR_of_stepSeg31 rfl (hNil.1 1 .mAL (0 :: k :: Zs))
  | cons x Ps =>
    rcases x with ⟨_ | _, d⟩
    · exact (empR_stack_reaches Ps).1 d m Z
    · exact (empR_stack_reaches Ps).2 d m Z

private theorem reachesPlus_trans_star_31 {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : ReachesPlus tm31 c₁ c₂) (h2 : ReachesStar tm31 c₂ c₃) :
    ReachesPlus tm31 c₁ c₃ := by
  rcases h1 with ⟨n1, hpos, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  exact ⟨n1 + n2, by omega, multiStep_trans hn1 hn2⟩

def s₀ : SegState := (.mDRF, 3, [])

theorem init_reaches_segmented_system : ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  rw [target_tm_eq_tm31]
  have h1 : ReachesPlus tm31 (init []) (enc31 start31) := ⟨3, by omega, tm31_entry⟩
  have h2 : ReachesPlus tm31 (enc31 start31) (enc31 ⟨.mDR, [(false, 2)], []⟩) :=
    stepSeg31_reachesPlus (s := start31) (s' := ⟨.mDR, [(false, 2)], []⟩) (dt := 8) rfl
  have heq : enc31 ⟨.mDR, [(false, 2)], []⟩ = evalCfg s₀ :=
    (evalCfg_encodeEmpR .mDR [(false, 2)]).symm
  rw [← heq]
  exact reachesPlus_trans_star_31 h1 (ReachesPlus.to_star h2)

theorem segmented_step_sound (m : SegMode) (d : ℕ) (ts : List LTok) (hv : ValidSeg (m, d, ts)) :
    ∃ cfg', ((evalCfg (m, d, ts)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rw [target_tm_eq_tm31]
  rcases decodeEmpR_exists m d ts hv with ⟨m31, P, heq⟩
  rw [heq]
  have hnotdoor : isDoor31 ⟨m31, P, []⟩ ≠ true := by
    cases m31 <;> simp [isDoor31]
  cases hst : stepSeg31 ⟨m31, P, []⟩ with
  | none =>
    exact False.elim (hnotdoor ((stepSeg31_eq_none_iff _).mp hst))
  | some p =>
    rcases p with ⟨s1, dt⟩
    have hplus : ReachesPlus tm31 (enc31 ⟨m31, P, []⟩) (enc31 s1) :=
      stepSeg31_reachesPlus hst
    rcases empR_all s1 with ⟨m', P', hstar⟩ | ⟨cf, hstar, hnone⟩
    · refine ⟨enc31 ⟨m', P', []⟩, reachesPlus_trans_star_31 hplus hstar,
        Or.inl ⟨encodeEmpR m' P', encodeEmpR_valid m' P', (evalCfg_encodeEmpR m' P').symm⟩⟩
    · refine ⟨cf, reachesPlus_trans_star_31 hplus hstar, Or.inr (by simp [hnone])⟩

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
    ⟨[.mALF, .mALT, .mARF, .mART, .mDRF, .mDRT], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, ⟨trivial, fun h => Nat.noConfusion h, trivial⟩, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD
