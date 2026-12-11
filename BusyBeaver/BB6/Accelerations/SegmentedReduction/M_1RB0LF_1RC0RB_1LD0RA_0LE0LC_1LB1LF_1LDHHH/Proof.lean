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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH.SolutionPart2

/-!
# Busy Beaver Machine `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm_sib_eq_target : tm613 = target_tm := by
  funext q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- Direct 1-hop start-free table isomorphism from core `tm207` (`797:`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`) to `target_tm` (`797:`1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`). -/
theorem tableIso_207_to_target :
    ∀ (q : Fin 6) (a : Fin 2),
      target_tm (sigma207To613 q) a = (tm207 q a).map (Counter.conjOut sigma207To613 true) := by
  rw [← tm_sib_eq_target]
  exact tableIso_207_to_613

/-- Six canonical extremity modes (`≤ 8`): `L_A/L_B/L_D` at `ls = .nil`, `R_B/R_C/R_F` at `rs = .nil`. -/
inductive SegMode where
  | L_A
  | L_B
  | L_D
  | R_B
  | R_C
  | R_F
  deriving DecidableEq

/-- Multi-region extremity state storing leading `[0,1]`-pair run count + `List SideTok` tail. -/
structure SegState where
  mode : SegMode
  leadP : ℕ
  rest : List SideTok

def modeOf (s : SegState) : SegMode := s.mode

def toSide (leadP : ℕ) (rest : List SideTok) : Side :=
  match leadP with
  | 0 => toksToSide rest
  | n + 1 => .tP n (toksToSide rest)

def ofSide : Side → ℕ × List SideTok
  | .tP n rest => (n + 1, sideToToks rest)
  | s => (0, sideToToks s)

private theorem toSide_ofSide (s : Side) : toSide (ofSide s).1 (ofSide s).2 = s := by
  cases s with
  | nil => rfl
  | tP n rest => simp [ofSide, toSide, toksToSide_sideToToks]
  | tO k rest => simp [ofSide, toSide, sideToToks, toksToSide, toksToSide_sideToToks]
  | tZ k rest => simp [ofSide, toSide, sideToToks, toksToSide, toksToSide_sideToToks]

def toksToFrames : List SideTok → List (List (Fin 2) × ℕ)
  | [] => []
  | .kP k :: rest => ([0, 1], k + 1) :: toksToFrames rest
  | .kO k :: rest => ([1], k + 1) :: toksToFrames rest
  | .kZ k :: rest => ([0], k + 1) :: toksToFrames rest

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .L_A | .L_B | .L_D => []
  | .R_B | .R_C | .R_F => [.reg [0, 1] s.leadP, .wordRun (toksToFrames s.rest)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.mode with
  | .L_A | .L_B | .L_D => [.reg [0, 1] s.leadP, .wordRun (toksToFrames s.rest)]
  | .R_B | .R_C | .R_F => []

def toBase (s : SegState) : BaseState :=
  match s.mode with
  | .L_A => ⟨.mFwdA, .nil, toSide s.leadP s.rest⟩
  | .L_B => ⟨.mFwdB, .nil, toSide s.leadP s.rest⟩
  | .L_D => ⟨.mRetD, .nil, toSide s.leadP s.rest⟩
  | .R_B => ⟨.mFwdB, toSide s.leadP s.rest, .nil⟩
  | .R_C => ⟨.mRetC, toSide s.leadP s.rest, .nil⟩
  | .R_F => ⟨.mRetF, toSide s.leadP s.rest, .nil⟩

def ValidSeg (s : SegState) : Prop :=
  NoTrailingZ (toBase s).ls ∧ NoTrailingZ (toBase s).rs ∧
  RetDInv (toBase s) ∧ (stepBase (toBase s)).isSome ∧ Phi (toBase s) ≥ 0

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  Counter.conjCfg sigma207To613 true (encodeBase (toBase s))

private theorem repBit_eq_pow (b : Fin 2) (n : ℕ) : ([b] : List (Fin 2)) ^ n = repBit b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [b] ++ ([b] : List (Fin 2)) ^ n = b :: repBit b n
    rw [ih]; rfl

private theorem repP_eq_pow (n : ℕ) : ([0, 1] : List (Fin 2)) ^ n = repP n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [0, 1] ++ ([0, 1] : List (Fin 2)) ^ n = 0 :: 1 :: repP n
    rw [ih]; rfl

private theorem evalWordRun_toksToFrames (ts : List SideTok) :
    evalSegRegion (.wordRun (toksToFrames ts)) = sideBits (toksToSide ts) := by
  induction ts with
  | nil => simp [toksToFrames, toksToSide, sideBits, evalSegRegion]
  | cons tok rest ih =>
    cases tok with
    | kP k => simp [toksToFrames, toksToSide, sideBits, evalSegRegion, repP_eq_pow, ih]
    | kO k => simp [toksToFrames, toksToSide, sideBits, evalSegRegion, repBit_eq_pow, ih]
    | kZ k => simp [toksToFrames, toksToSide, sideBits, evalSegRegion, repBit_eq_pow, ih]

private theorem evalSegmentedHalf_pair (leadP : ℕ) (rest : List SideTok) :
    evalSegmentedHalf [.reg [0, 1] leadP, .wordRun (toksToFrames rest)] =
      encodeSide (toSide leadP rest) := by
  simp only [evalSegmentedHalf, evalSegRegion, evalWordRun_toksToFrames, repP_eq_pow,
    ← encodeSide_eq_sideBits]
  cases leadP with
  | zero => rfl
  | succ n => rfl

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
  | L_A =>
    refine ⟨0, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inr (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, toBase, encodeBase,
      mkCfgR, sigma207To613, applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      encodeSide]))
  | L_B =>
    refine ⟨1, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inr (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, toBase, encodeBase,
      mkCfgR, sigma207To613, applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      encodeSide]))
  | L_D =>
    refine ⟨3, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inl (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, toBase, encodeBase,
      mkCfgL, sigma207To613, applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      encodeSide]))
  | R_B =>
    refine ⟨1, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inr (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, toBase, encodeBase,
      mkCfgR, sigma207To613, applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      encodeSide]))
  | R_C =>
    refine ⟨2, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inl (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, toBase, encodeBase,
      mkCfgL, sigma207To613, applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      encodeSide]))
  | R_F =>
    refine ⟨5, .id [], .id [], by decide, by decide, fun s _ hm => ?_⟩
    rcases s with ⟨ms, lp, rs⟩; dsimp only [modeOf] at hm; subst hm
    exact Or.inr (Or.inl (by simp [evalCfg, Counter.conjCfg, Counter.mirrorTape, toBase, encodeBase,
      mkCfgL, sigma207To613, applyView, segsL, segsR, evalSegmentedHalf, evalSegmentedHalf_pair,
      encodeSide]))

private theorem nP_eq_sideNP (s : Side) : nP s = sideNP s := by
  induction s with
  | nil => rfl
  | tP k r ih => simp [nP, sideNP, ih]
  | tO k r ih => simp [nP, sideNP, ih]
  | tZ k r ih => simp [nP, sideNP, ih]

private theorem nO_eq_sideNO (s : Side) : nO s = sideNO s := by
  induction s with
  | nil => rfl
  | tP k r ih => simp [nO, sideNO, ih]
  | tO k r ih => simp [nO, sideNO, ih]
  | tZ k r ih => simp [nO, sideNO, ih]

private theorem nZ_eq_sideNZ (s : Side) : nZ s = sideNZ s := by
  induction s with
  | nil => rfl
  | tP k r ih => simp [nZ, sideNZ, ih]
  | tO k r ih => simp [nZ, sideNZ, ih]
  | tZ k r ih => simp [nZ, sideNZ, ih]

private theorem density_of_Phi_left {m : Mode} {side : Side} (h : Phi ⟨m, .nil, side⟩ ≥ 0) :
    sideBitlen side ≤ 3 * sidePopcount side + 3 := by
  have hb := bonusB_le_three m (tag .nil) (tag side)
  simp only [Phi, nP, nO, nZ] at h
  rw [nP_eq_sideNP, nO_eq_sideNO, nZ_eq_sideNZ] at h
  unfold sideBitlen sidePopcount
  omega

private theorem density_of_Phi_right {m : Mode} {side : Side} (h : Phi ⟨m, side, .nil⟩ ≥ 0) :
    sideBitlen side ≤ 3 * sidePopcount side + 3 := by
  have hb := bonusB_le_three m (tag side) (tag .nil)
  simp only [Phi, nP, nO, nZ] at h
  rw [nP_eq_sideNP, nO_eq_sideNO, nZ_eq_sideNZ] at h
  unfold sideBitlen sidePopcount
  omega

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply isNowhereDense_of_side_density ValidSeg
    (fun s => match s.mode with
      | .L_A | .L_B | .L_D => none
      | .R_B | .R_C | .R_F => some (toSide s.leadP s.rest))
    segsL
  · intro s _
    rcases s with ⟨m, lp, rs⟩
    cases m <;> simp [segsL, evalSegmentedHalf, evalSegmentedHalf_pair]
  · intro s side hv hopt
    rcases hv with ⟨_, _, _, _, hPhi⟩
    cases hm : s.mode with
    | L_A => rw [hm] at hopt; cases hopt
    | L_B => rw [hm] at hopt; cases hopt
    | L_D => rw [hm] at hopt; cases hopt
    | R_B =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [toBase, hm] at hPhi; exact density_of_Phi_right hPhi
    | R_C =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [toBase, hm] at hPhi; exact density_of_Phi_right hPhi
    | R_F =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [toBase, hm] at hPhi; exact density_of_Phi_right hPhi

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  apply isNowhereDense_of_side_density ValidSeg
    (fun s => match s.mode with
      | .L_A | .L_B | .L_D => some (toSide s.leadP s.rest)
      | .R_B | .R_C | .R_F => none)
    segsR
  · intro s _
    rcases s with ⟨m, lp, rs⟩
    cases m <;> simp [segsR, evalSegmentedHalf, evalSegmentedHalf_pair]
  · intro s side hv hopt
    rcases hv with ⟨_, _, _, _, hPhi⟩
    cases hm : s.mode with
    | L_A =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [toBase, hm] at hPhi; exact density_of_Phi_left hPhi
    | L_B =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [toBase, hm] at hPhi; exact density_of_Phi_left hPhi
    | L_D =>
      rw [hm] at hopt; simp only [Option.some.injEq] at hopt; subst hopt
      simp only [toBase, hm] at hPhi; exact density_of_Phi_left hPhi
    | R_B => rw [hm] at hopt; cases hopt
    | R_C => rw [hm] at hopt; cases hopt
    | R_F => rw [hm] at hopt; cases hopt

private def ofCanonExtremity (s : BaseState) (hcan : IsCanonExtremity s) :
    { st : SegState // toBase st = s } := by
  rcases s with ⟨m, ls, rs⟩
  by_cases hls : ls = .nil
  · subst hls
    cases m with
    | mFwdA => exact ⟨⟨.L_A, (ofSide rs).1, (ofSide rs).2⟩, by simp [toBase, toSide_ofSide]⟩
    | mFwdB => exact ⟨⟨.L_B, (ofSide rs).1, (ofSide rs).2⟩, by simp [toBase, toSide_ofSide]⟩
    | mRetD => exact ⟨⟨.L_D, (ofSide rs).1, (ofSide rs).2⟩, by simp [toBase, toSide_ofSide]⟩
    | mRetC =>
      cases rs with
      | nil => exact ⟨⟨.R_C, 0, []⟩, rfl⟩
      | _ =>
        exfalso
        rcases hcan with ⟨_, h | h | h⟩ | ⟨hr, _⟩
        · cases h
        · cases h
        · cases h
        · cases hr
    | mRetF =>
      cases rs with
      | nil => exact ⟨⟨.R_F, 0, []⟩, rfl⟩
      | _ =>
        exfalso
        rcases hcan with ⟨_, h | h | h⟩ | ⟨hr, _⟩
        · cases h
        · cases h
        · cases h
        · cases hr
  · by_cases hrs : rs = .nil
    · subst hrs
      cases m with
      | mFwdB => exact ⟨⟨.R_B, (ofSide ls).1, (ofSide ls).2⟩, by simp [toBase, toSide_ofSide]⟩
      | mRetC => exact ⟨⟨.R_C, (ofSide ls).1, (ofSide ls).2⟩, by simp [toBase, toSide_ofSide]⟩
      | mRetF => exact ⟨⟨.R_F, (ofSide ls).1, (ofSide ls).2⟩, by simp [toBase, toSide_ofSide]⟩
      | mFwdA =>
        exfalso
        rcases hcan with ⟨hl, _⟩ | ⟨_, h | h | h⟩
        · exact hls hl
        · cases h
        · cases h
        · cases h
      | mRetD =>
        exfalso
        rcases hcan with ⟨hl, _⟩ | ⟨_, h | h | h⟩
        · exact hls hl
        · cases h
        · cases h
        · cases h
    · exfalso
      rcases hcan with ⟨hl, _⟩ | ⟨hr, _⟩
      · exact hls hl
      · exact hrs hr

def s₀ : SegState := ⟨.L_B, 4, []⟩

private theorem valid_s₀ : ValidSeg s₀ :=
  ⟨trivial, trivial, (fun h => by cases h), rfl, (by decide)⟩

theorem init_reaches_segmented_system :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ evalCfg s₀ := by
  rw [← tm_sib_eq_target]
  exact ReachesIn.to_plus (by omega) entry_613

theorem segmented_step_sound (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases hv with ⟨hL, hR, hret, hnh, hPhi⟩
  rcases step_to_canon_extremity_or_halt_207 (toBase s) hL hR hret hnh hPhi with
    ⟨cfg', hplus, hcase⟩
  refine ⟨Counter.conjCfg sigma207To613 true cfg',
    reachesPlus_conj_of_tableIso tableIso_207_to_target hplus, ?_⟩
  rcases hcase with ⟨s', hL', hR', hret', hnh', hPhi', hcan', hcfg⟩ | hhalt
  · rcases ofCanonExtremity s' hcan' with ⟨st', hst'⟩
    refine Or.inl ⟨st', ?_, ?_⟩
    · simp only [ValidSeg, hst']
      exact ⟨hL', hR', hret', hnh', hPhi'⟩
    · simp only [evalCfg, hst', hcfg]
  · exact Or.inr ((step_isNone_conj_of_tableIso tableIso_207_to_target cfg').trans hhalt)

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
    ⟨[.L_A, .L_B, .L_D, .R_B, .R_C, .R_F], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH
