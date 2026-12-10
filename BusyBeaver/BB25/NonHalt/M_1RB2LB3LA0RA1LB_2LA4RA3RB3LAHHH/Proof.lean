/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Calculi.ProofKit
public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart0
public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart1
public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart2
public import BusyBeaver.BB25.NonHalt.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.SolutionPart3

/-!
# Busy Beaver Machine `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---` — `is_does_not_halt` (`IsNotHalt target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 2 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 0 Dir.right)
  | 0, 4 => some (some 1, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 4 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 3 => some (some 0, Stmt.write 3 Dir.left)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

section
private theorem multiStep_succ_local (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem multiStep_add_local (M : Machine Γ Λ) (c : Cfg Γ Λ) (m n : ℕ) :
    multiStep M c (m + n) = (multiStep M c m).bind (fun c' => multiStep M c' n) := by
  induction n with
  | zero => simp [multiStep]
  | succ n ih =>
    rw [Nat.add_succ, multiStep_succ_local, ih, Option.bind_assoc]
    congr 1; funext c'; exact (multiStep_succ_local M c' n).symm

private def safe (M : Machine Γ Λ) (c : Cfg Γ Λ) (N : ℕ) : Prop :=
  ∀ M' ≤ N, ∀ cfg, multiStep M c M' = some cfg → (step M cfg).isSome

private theorem multiStep_lt_isSome {M : Machine Γ Λ} {c cfg : Cfg Γ Λ} {K M' : ℕ}
    (h : multiStep M c K = some cfg) (hM : M' < K) :
    ∀ cfgM, multiStep M c M' = some cfgM → (step M cfgM).isSome := by
  intro cfgM hcfgM
  have hsplit : K = (M' + 1) + (K - (M' + 1)) := by omega
  rw [hsplit, multiStep_add_local, multiStep_succ_local, hcfgM, Option.bind_some] at h
  cases hstep : step M cfgM with
  | none => rw [hstep, Option.bind_none] at h; contradiction
  | some _ => rfl

private theorem multiStep_ge_drop {M : Machine Γ Λ} {c c' cfg : Cfg Γ Λ} {K M' : ℕ}
    (h1 : multiStep M c K = some c') (h2 : K ≤ M') (h3 : multiStep M c M' = some cfg) :
    multiStep M c' (M' - K) = some cfg := by
  have hsplit : M' = K + (M' - K) := by omega
  rw [hsplit, multiStep_add_local, h1, Option.bind_some] at h3
  exact h3

private theorem safe_ev {M : Machine Γ Λ} {c c' : Cfg Γ Λ} {N : ℕ}
    (hev : c [M]⊢* c') (hs : safe M c' N) : safe M c N := by
  rcases hev with ⟨K, hK⟩
  intro M' hM cfg hcfg
  by_cases hlt : M' < K
  · exact multiStep_lt_isSome hK hlt cfg hcfg
  · exact hs (M' - K) (by omega) cfg (multiStep_ge_drop hK (by omega) hcfg)

private theorem safe_prog {M : Machine Γ Λ} {c c' : Cfg Γ Λ} {N : ℕ}
    (hp : c [M]⊢⁺ c') (hs : safe M c' (N - 1)) : safe M c N := by
  rcases hp with ⟨K, _, hK⟩
  intro M' hM cfg hcfg
  by_cases hlt : M' < K
  · exact multiStep_lt_isSome hK hlt cfg hcfg
  · exact hs (M' - K) (by omega) cfg (multiStep_ge_drop hK (by omega) hcfg)

private theorem safe_prog0 {M : Machine Γ Λ} {c c' : Cfg Γ Λ} (hp : c [M]⊢⁺ c') : safe M c 0 := by
  rcases hp with ⟨K, _, hK⟩
  intro M' hM cfg hcfg
  exact multiStep_lt_isSome hK (by omega) cfg hcfg

private theorem isNotHalt_of_safe_all {M : Machine Γ Λ} {c : Cfg Γ Λ}
    (h0 : (init []) [M]⊢* c) (hall : ∀ N, safe M c N) : IsNotHalt M := by
  intro cfg ⟨K, hK⟩
  exact safe_ev h0 (hall K) K (Nat.le_refl K) cfg hK

private theorem nat_strong_ind {P : ℕ → Prop}
    (h : ∀ n, (∀ m < n, P m) → P n) (n : ℕ) : P n :=
  Nat.strongRecOn (motive := P) n h
end
open scoped BusyBeaver.ProofKit
open Solution

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, zDh5]); rfl) ?_
        <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      ListBlank.cons_zero_default, zDh5, zDt5])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

def lTokSym : LTok → Fin 5
  | .s0 => 0
  | .s1 => 1
  | .s3 => 3
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3

def prependThrees : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (3 : Fin 5) >> prependThrees k t

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokSym t >> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokSym t >> encR ts

theorem encL_pushThreesL : ∀ (k : ℕ) (L : List LTok),
    encL (pushThreesL k L) = prependThrees k (encL L)
  | 0, _ => rfl
  | k + 1, L => congrArg ((3 : Fin 5) >> ·) (encL_pushThreesL k L)

def ValidSeg (s : SegState) : Prop :=
  ∀ lTail : List LTok, ¬ (s.1 = .lB ∧ s.2.1 = 0 ∧ s.2.2.1 = .s4 :: lTail)

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := prependThrees s.2.1 (encL s.2.2.1)
  let Rb := encR s.2.2.2
  match s.1 with
  | .lA => Lb <{{(0 : Fin 2)}} Rb
  | .lB => Lb <{{(1 : Fin 2)}} Rb
  | .rA => Lb {{(0 : Fin 2)}}> Rb
  | .rB => Lb {{(1 : Fin 2)}}> Rb

theorem valid_s₀ : ValidSeg s₀ := by
  rintro lTail ⟨h, _⟩
  cases h

theorem init_reaches_s₀ : (init []) [target_tm]⊢* evalCfg s₀ := by
  refine stepPlus_stepStar ?_
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
      := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependThrees, encL, encR, lTokSym]
  execute

theorem valid_sweepRB : ∀ (R : List RTok) (k : ℕ) (L : List LTok),
    ValidSeg (sweepRB k L R) := by
  intro R
  induction R with
  | nil =>
    intro k L lTail ⟨h, _⟩
    cases h
  | cons r rs ih =>
    intro k L
    cases r with
    | s1 =>
      rintro lTail ⟨h, _⟩
      cases h
    | s2 => exact ih (k + 1) L
    | s3 =>
      rintro lTail ⟨h, _⟩
      cases h

theorem reach_sweepRB (R : List RTok) : ∀ (k : ℕ) (L : List LTok),
    (evalCfg (.rB, k, L, R)) [target_tm]⊢⁺ evalCfg (sweepRB k L R) := by
  induction R with
  | nil =>
    intro k L
    dsimp only [sweepRB, evalCfg, encR, rTokSym]
    execute
  | cons r rs ih =>
    intro k L
    cases r with
    | s1 =>
      dsimp only [sweepRB, evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
      rw [encL_pushThreesL]
      execute
    | s2 =>
      have h1 : (evalCfg (.rB, k, L, .s2 :: rs)) [target_tm]⊢⁺ evalCfg (.rB, k + 1, L, rs) := by
        dsimp only [evalCfg, prependThrees, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (k + 1) L)
    | s3 =>
      dsimp only [sweepRB, evalCfg, encR, rTokSym]
      execute

theorem valid_lB_of_safe (k : ℕ) (L : List LTok) (R : List RTok)
    (h : safeForLB k L = true) : ValidSeg (.lB, k, L, R) := by
  rintro lTail ⟨_, hk, hl⟩
  dsimp only at hk hl
  subst hk hl
  simp [safeForLB, notHeadS4] at h

theorem valid_non_lB {m : SegMode} (hm : m ≠ .lB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro lTail ⟨h, _⟩
  exact hm h

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepRB R k L, reach_sweepRB R k L⟩
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, lTokSym, encR]
      rw [encL_pushThreesL]
      execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro] at h
        cases hs : safeForLB k L
        · rw [hs] at h; simp at h
        · rw [hs] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_lB_of_safe k L (.s2 :: rs) hs, ?_⟩
          dsimp only [evalCfg, encR, rTokSym]
          execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        rw [encL_pushThreesL]
        execute
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, lTokSym]
      rw [encL_pushThreesL]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, lTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym]
          execute
        | s1 =>
          simp only [stepMacro] at h
          cases hls : notHeadS4 ls
          · rw [hls] at h; simp at h
          · rw [hls] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_lB_of_safe 0 ls (.s2 :: R) hls, ?_⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
            execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym]
          execute
        | s4 =>
          simp only [stepMacro] at h
          cases hls : notHeadS4 ls
          · rw [hls] at h; simp at h
          · rw [hls] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_lB_of_safe 0 ls (.s1 :: R) hls, ?_⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
            execute
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encR, rTokSym]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, encR, rTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        | s4 =>
          exfalso
          exact hv ls ⟨rfl, rfl, rfl⟩

theorem segPlus_sound {s s' : SegState} (hv : ValidSeg s) (h : SegPlus s s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  induction h with
  | single hs => exact segmented_step_sound _ _ hv hs
  | tail _ hs ih =>
    rcases ih with ⟨hv₁, hp₁⟩
    rcases segmented_step_sound _ _ hv₁ hs with ⟨hv₂, hp₂⟩
    exact ⟨hv₂, stepPlus_trans hp₁ hp₂⟩

theorem segStar_sound {s s' : SegState} (hv : ValidSeg s) (h : SegStar s s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢* evalCfg s') := by
  induction h with
  | refl => exact ⟨hv, ⟨0, rfl⟩⟩
  | tail _ hs ih =>
    rcases ih with ⟨hv₁, hs₁⟩
    rcases segmented_step_sound _ _ hv₁ hs with ⟨hv₂, hp₂⟩
    exact ⟨hv₂, stepStar_trans hs₁ (stepPlus_stepStar hp₂)⟩

theorem isNotHalt_of_seg_invariant (Inv : SegState → Prop) (s_init : SegState)
    (h_reach : SegStar s₀ s_init) (h_inv0 : Inv s_init)
    (h_step : ∀ s, Inv s → ∃ s', SegPlus s s' ∧ Inv s') :
    IsNotHalt target_tm := by
  rcases segStar_sound valid_s₀ h_reach with ⟨hv_init, htm_init⟩
  have h_start : (init []) [target_tm]⊢* evalCfg s_init :=
    stepStar_trans init_reaches_s₀ htm_init
  refine isNotHalt_of_safe_all h_start ?_
  intro N
  suffices h_all : ∀ s, ValidSeg s → Inv s → safe target_tm (evalCfg s) N from
    h_all s_init hv_init h_inv0
  refine nat_strong_ind (P := fun n => ∀ s, ValidSeg s → Inv s → safe target_tm (evalCfg s) n) ?_ N
  intro n ih s hv hi
  rcases h_step s hi with ⟨s', hplus, hi'⟩
  rcases segPlus_sound hv hplus with ⟨hv', htm_plus⟩
  by_cases hn0 : n = 0
  · subst hn0
    exact safe_prog0 htm_plus
  · exact safe_prog htm_plus (ih (n - 1) (by omega) s' hv' hi')

noncomputable section Cert

-- ============================================================================
-- Part 5: Inductive Soundness of Chain & Odometer Stepping
-- ============================================================================

theorem mem_slCEdges_of_validCEdge {lc u vr : ℕ} (h : validCEdge lc u vr = true) :
    ∃ sl, getSlot lc u = some sl ∧ memNat vr (slCEdges sl) = true := by
  unfold validCEdge at h
  rw [forceNat_eq] at h
  cases hs : ntGet cEdgeMaskTbl (u * 11 + lc) with
  | none => rw [hs] at h; simp at h
  | some mw =>
    rw [hs] at h; dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlc, hu⟩, hbit⟩
    have hchk := ntAll_ntGet cEdgeMaskTbl _ ok_cedges hs
    dsimp only [checkCEdgeMaskEntry] at hchk
    rw [hlc, hu] at hchk
    cases hsl : getSlot lc u with
    | none => rw [hsl] at hchk; simp at hchk
    | some sl =>
      rw [hsl] at hchk; dsimp only at hchk
      simp only [beq_iff_eq] at hchk
      rw [hchk] at hbit
      exact ⟨sl, rfl, memNat_of_orBits_testBit (slCEdges sl) vr hbit⟩

theorem getSlot_ok {lc v sl : ℕ} (h : getSlot lc v = some sl) :
    slLc sl = lc ∧ slV sl = v ∧ checkSlotEntry sl = true := by
  unfold getSlot at h
  rw [forceNat_eq] at h
  cases hs : ntGet slotTbl (v * 11 + lc) with
  | none => rw [hs] at h; simp at h
  | some sl₀ =>
    rw [hs] at h; dsimp only at h
    cases hc : ((slLc sl₀ == lc) && (slV sl₀ == v)) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h; simp only [↓reduceIte] at h
      rw [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1, hc.2, ntAll_ntGet slotTbl (v * 11 + lc) ok_slots hs⟩

theorem getHNode_ok {hid hn : ℕ} (h : getHNode hid = some hn) :
    hnId hn = hid ∧ checkHNode hn = true := by
  unfold getHNode at h
  cases hs : ntGet hTbl hid with
  | none => rw [hs] at h; simp at h
  | some hn₀ =>
    rw [hs] at h; dsimp only at h
    cases hc : (hnId hn₀ == hid) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h; simp only [↓reduceIte] at h
      rw [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hc
      exact ⟨hc, ntAll_ntGet hTbl hid ok_hnodes hs⟩

theorem hasSout_ok {lc v sid : ℕ} (h : hasSout lc v sid = true) :
    ∃ sw, ntGet soutTbl sid = some sw ∧ seLc sw = lc ∧ seV sw = v ∧
      listRTokBeq ((p1Guard lc).take (carryPop (cpCarry (seCp sw))).length)
        (carryPop (cpCarry (seCp sw))) = true := by
  unfold hasSout at h
  cases hsl : getSlot lc v with
  | none => rw [hsl] at h; simp at h
  | some sl =>
    rw [hsl] at h; dsimp only at h
    rcases getSlot_ok hsl with ⟨hlc, hv, hchk⟩
    unfold checkSlotEntry at hchk
    simp only [forceNat_eq, forceListNat_eq] at hchk
    dsimp only [checkSlotEntryCore] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hsout := allNat_of_memNat hchk.1.1.1 h
    cases hsw : ntGet soutTbl sid with
    | none => rw [hsw] at hsout; simp at hsout
    | some sw =>
      rw [hsw] at hsout; dsimp only at hsout
      simp only [checkSoutEntry, Bool.and_eq_true, beq_iff_eq, hlc, hv] at hsout
      rcases hsout with ⟨⟨hseLc, hseV⟩, _, hpop⟩
      rw [hseLc] at hpop
      exact ⟨sw, rfl, hseLc, hseV, hpop⟩

theorem ValidChain_relabel : ∀ (cs : List ℕ) {lc lnew t : ℕ},
    lnew < 11 →
    ValidChain lc cs t = true →
    validRel lc (headVid cs t) lnew = true →
    ValidChain lnew cs t = true
  | [], lc, lnew, t, hlnew, hvc, hrel => by
      simp only [ValidChain] at hvc ⊢
      simp only [headVid, validRel, Bool.or_eq_true, beq_iff_eq] at hrel
      rcases hrel with rfl | hrm
      · exact hvc
      · unfold validT at hvc
        cases hsl : getSlot lc t with
        | none => rw [hsl] at hvc; simp at hvc
        | some sl =>
          rw [hsl] at hvc hrm; dsimp only at hvc hrm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm
          rcases getSlot_ok hsl with ⟨_, hv, hchk⟩
          unfold checkSlotEntry at hchk
          simp only [forceNat_eq, forceListNat_eq] at hchk
          dsimp only [checkSlotEntryCore] at hchk
          simp only [Bool.and_eq_true] at hchk
          have hm := allMask11_spec hchk.1.1.2 hlnew hrm.2
          simp only [forceNat_eq, hvc, ite_true, hv, Bool.and_eq_true] at hm
          exact hm.1
  | u :: rest, lc, lnew, t, hlnew, hvc, hrel => by
      simp only [ValidChain, Bool.and_eq_true] at hvc ⊢
      rcases hvc with ⟨hce, hrest⟩
      simp only [headVid, validRel, Bool.or_eq_true, beq_iff_eq] at hrel
      rcases hrel with rfl | hrm
      · exact ⟨hce, hrest⟩
      · rcases mem_slCEdges_of_validCEdge hce with ⟨sl, hsl, hce⟩
        rw [hsl] at hrm; dsimp only at hrm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm
        rcases getSlot_ok hsl with ⟨hlc, hv, hchk⟩
        unfold checkSlotEntry at hchk
        simp only [forceNat_eq, forceListNat_eq] at hchk
        dsimp only [checkSlotEntryCore] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hm := allMask11_spec hchk.1.1.2 hlnew hrm.2
        simp only [forceNat_eq, Bool.and_eq_true] at hm
        have hvr := allNat_of_memNat hm.2 hce
        simp only [hv, hlc, Bool.and_eq_true] at hvr
        exact ⟨hvr.1, ValidChain_relabel rest (endCtx10_lt (vSeg u) hlnew) hrest hvr.2⟩

theorem stepChain_sound : ∀ (n : ℕ) {cs : List ℕ} {lc tvid : ℕ} (R_rest : List RTok),
    cs.length = n →
    lc < 11 →
    ValidChain lc cs tvid = true →
    stepActive lc (headVid cs tvid) = true →
    ∃ (sid sw : ℕ) (cs' : List ℕ) (tvid' : ℕ),
      ntGet soutTbl sid = some sw ∧
      hasSout lc (headVid cs tvid) sid = true ∧
      cs'.length = cs.length ∧
      headVid cs' tvid' = seVNew sw ∧
      (∀ lnew, seHasPost sw lnew = true → ValidChain lnew cs' tvid' = true) ∧
      SegStar (p1Mode lc, 0, encChain cs tvid, p1Guard lc ++ R_rest)
        (.rA, 0, carryLhd (cpCarry (seCp sw)) ++ enc19 (cpPush (seCp sw)) ++ encChain cs' tvid',
          carryPush (cpCarry (seCp sw)) ++ carryRemGuard lc (cpCarry (seCp sw)) ++ R_rest)
  | 0, cs, lc, tvid, R_rest, hlen, _, hvc, hact => by
      cases cs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [ValidChain] at hvc
        simp only [headVid] at hact ⊢
        unfold validT at hvc
        unfold stepActive at hact
        cases hsl : getSlot lc tvid with
        | none => rw [hsl] at hvc; simp at hvc
        | some sl =>
          rw [hsl] at hvc hact; dsimp only at hvc hact
          rcases getSlot_ok hsl with ⟨hlc_eq, hv_eq, hchk⟩
          unfold checkSlotEntry at hchk
          simp only [forceNat_eq, forceListNat_eq] at hchk
          dsimp only [checkSlotEntryCore] at hchk
          simp only [Bool.and_eq_true] at hchk
          have hokT := hchk.1.2
          simp only [hvc, hact, and_self, ite_true] at hokT
          simp only [Bool.and_eq_true, beq_iff_eq] at hokT
          rcases hokT with ⟨⟨_, hmem⟩, hmatch⟩
          set ptId := slRIds sl &&& 4095
          set sid := slRIds sl >>> 12
          cases hpt : ntGet primTTbl ptId with
          | none => rw [hpt] at hmatch; simp at hmatch
          | some ptw =>
            rw [hpt] at hmatch
            cases hsw : ntGet soutTbl sid with
            | none => rw [hsw] at hmatch; simp at hmatch
            | some sw =>
              rw [hsw] at hmatch; dsimp only at hmatch
              simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              rcases hmatch with ⟨⟨⟨⟨hplc, hpseg⟩, hcpC⟩, hpraw⟩, hpostM⟩
              have hprim := ntAll_ntGet primTTbl ptId ok_primT hpt
              dsimp only [checkPrimTEntry] at hprim
              simp only [Bool.and_eq_true] at hprim
              have hexec := hprim.2
              rw [hplc, hlc_eq, listNat_eq_of_beq hpseg, hv_eq, ← hcpC, listNat_eq_of_beq hpraw,
                  enc19_append] at hexec
              have hstar := checkExecLoc_tf_star (R₂ := R_rest) hexec
              refine ⟨sid, sw, [], seVNew sw, hsw, ?_, rfl, rfl, ?_, ?_⟩
              · simp [hasSout, hsl, hmem]
              · intro lnew hsp
                simp only [seHasPost, Bool.and_eq_true, decide_eq_true_eq] at hsp
                exact allMask11_spec hpostM hsp.1 hsp.2
              · simpa only [encChain, List.append_assoc] using hstar
  | k + 1, cs, lc, tvid, R_rest, hlen, hlc, hvc, hact => by
      cases cs with
      | nil => simp at hlen
      | cons u rest =>
        have hlen' : rest.length = k := Nat.succ.inj hlen
        simp only [ValidChain, Bool.and_eq_true] at hvc
        rcases hvc with ⟨hce, hrest⟩
        simp only [headVid] at hact ⊢
        rcases mem_slCEdges_of_validCEdge hce with ⟨sl₀, hsl₀, hce⟩
        unfold stepActive at hact
        cases hsl : getSlot lc u with
        | none => rw [hsl] at hsl₀; simp at hsl₀
        | some sl =>
          rw [hsl] at hsl₀ hact; injection hsl₀ with hsl_eq; subst hsl_eq; dsimp only at hact
          rcases getSlot_ok hsl with ⟨hlc_eq, hv_eq, hchk⟩
          unfold checkSlotEntry at hchk
          simp only [forceNat_eq, forceListNat_eq] at hchk
          dsimp only [checkSlotEntryCore] at hchk
          simp only [Bool.and_eq_true] at hchk
          have hokC := hchk.2
          have hne : nonEmptyNat (slCEdges sl) = true := nonEmptyNat_of_memNat hce
          simp only [hne, hact, and_self, ite_true] at hokC
          have hrLc_lt : endCtx10 lc (vSeg u) < 11 := endCtx10_lt (vSeg u) hlc
          cases ht2 : (slRTag sl == 2) with
          | true =>
            rw [ht2] at hokC; simp only [↓reduceIte] at hokC
            simp only [Bool.and_eq_true] at hokC
            rcases hokC with ⟨hmem, hmatch⟩
            set ctId := slRIds sl &&& 4095
            set sid := slRIds sl >>> 12
            cases hct : ntGet primCTurnTbl ctId with
            | none => rw [hct] at hmatch; simp at hmatch
            | some ctw =>
              rw [hct] at hmatch
              cases hsw : ntGet soutTbl sid with
              | none => rw [hsw] at hmatch; simp at hmatch
              | some sw =>
                rw [hsw] at hmatch; simp only [forceListNat_eq, forceNat_eq, Bool.and_eq_true,
                    beq_iff_eq] at hmatch
                rcases hmatch with ⟨⟨⟨⟨hplc, hpseg⟩, hcpC⟩, hpraw⟩, hpostM⟩
                have hprim := ntAll_ntGet primCTurnTbl ctId ok_primCTurn hct
                dsimp only [checkPrimCTurnEntry] at hprim
                simp only [Bool.and_eq_true] at hprim
                have hexec := hprim.2
                rw [hplc, hlc_eq, listNat_eq_of_beq hpseg, hv_eq, ← hcpC, listNat_eq_of_beq hpraw,
                    enc19_append] at hexec
                have hstar := checkExecLoc_ff_star (L₂ := encChain rest tvid) (R₂ := R_rest)
                  (notHeadS4_encChain rest tvid) hexec
                refine ⟨sid, sw, seVNew sw :: rest, tvid, hsw, ?_, rfl, rfl, ?_, ?_⟩
                · simp [hasSout, hsl, hmem]
                · intro lnew hsp
                  simp only [seHasPost, Bool.and_eq_true, decide_eq_true_eq] at hsp
                  have hm := allMask11_spec hpostM hsp.1 hsp.2
                  have hvr := allNat_of_memNat hm hce
                  simp only [hlc_eq, hv_eq, Bool.and_eq_true] at hvr
                  simp only [ValidChain, Bool.and_eq_true]
                  exact ⟨hvr.1, ValidChain_relabel rest (endCtx10_lt _ hsp.1) hrest hvr.2⟩
                · simpa only [encChain, List.append_assoc] using hstar
          | false =>
            rw [ht2] at hokC; simp only [Bool.false_eq_true, ↓reduceIte] at hokC
            cases ht3 : (slRTag sl == 3) with
            | true =>
              rw [ht3] at hokC; simp only [↓reduceIte] at hokC
              simp only [forceListNat_eq] at hokC
              set p1Id := slRIds sl
              set cases := decWords 28 0xfffffff (slRCasesW sl)
              cases hp1 : ntGet primP1Tbl p1Id with
              | none => rw [hp1] at hokC; simp at hokC
              | some p1w =>
                rw [hp1] at hokC; dsimp only at hokC
                simp only [Bool.and_eq_true, beq_iff_eq] at hokC
                rcases hokC with ⟨⟨⟨⟨hislA, hrin⟩, hpseg⟩, hlcOut⟩, hprepMatch⟩
                cases hbuild : buildPrepCCs (slLc sl) (p1RmidW p1w) (slSoutIds sl) cases with
                | none => rw [hbuild] at hprepMatch; simp at hprepMatch
                | some pccs =>
                  rw [hbuild] at hprepMatch; dsimp only at hprepMatch
                  have hvr := allNat_of_memNat hprepMatch hce
                  simp only [hlc_eq, hv_eq] at hlcOut hislA hrin hpseg hvr hbuild
                  set rLc := endCtx10 lc (vSeg u)
                  cases hslR : getSlot rLc (headVid rest tvid) with
                  | none => rw [hslR] at hvr; simp at hvr
                  | some slR =>
                    rw [hslR] at hvr; dsimp only at hvr
                    simp only [Bool.and_eq_true] at hvr
                    rcases hvr with ⟨hactR, hallSidR⟩
                    have hprim1 := ntAll_ntGet primP1Tbl p1Id ok_primP1 hp1
                    dsimp only [checkPrimP1Entry] at hprim1
                    simp only [Bool.and_eq_true] at hprim1
                    rcases hprim1 with ⟨hrm_take, hexec1⟩
                    rw [hislA, listRTok_eq_of_beq hrin, listNat_eq_of_beq hpseg, hlcOut] at hexec1
                    rw [hlcOut] at hrm_take
                    have hmode_eq : (if p1ModeIsLA lc then SegMode.lA else SegMode.lB) = p1Mode lc
                        := rfl
                    rw [hmode_eq] at hexec1
                    set rmid := decRToks (p1RmidW p1w)
                    have hstar1 := checkExecLoc_ff_star (L₂ := encChain rest tvid) (R₂ := R_rest)
                      (notHeadS4_encChain rest tvid) hexec1
                    simp only [List.nil_append] at hstar1
                    rw [rmid_split hrm_take] at hstar1
                    have hactR_fn : stepActive rLc (headVid rest tvid) = true :=
                        by simp [stepActive, hslR, hactR]
                    rcases stepChain_sound k (rmid.drop (p1Guard rLc).length ++
                        R_rest) hlen' hrLc_lt hrest hactR_fn with
                      ⟨sidR, swR, rest', tvid', hswR, hhasR, hlenR, hheadR, hpostR, hstar2⟩
                    have hmemR : memNat sidR (slSoutIds slR) = true :=
                        by simpa [hasSout, hslR] using hhasR
                    rcases hasSout_ok hhasR with ⟨swR_chk, hswR_chk, _, _, hpopR⟩
                    rw [hswR] at hswR_chk; injection hswR_chk with hswR_eq; subst hswR_eq
                    have hsidC := allNat_of_memNat hallSidR hmemR
                    rw [hswR] at hsidC; dsimp only at hsidC
                    cases hfc : findPrepCC pccs (seCp swR) with
                    | none => rw [hfc] at hsidC; simp at hsidC
                    | some triple =>
                      rw [hfc] at hsidC; dsimp only at hsidC
                      rcases triple with ⟨u', postS, v11⟩
                      rcases findPrepCC_sound hbuild hfc with
                        ⟨cp2Id, sidSelf, cp2w, swS, hmemS, hcp2, hswS, rfl, rfl, rfl, hcIn, hrmW2,
                        hlcOrig, hcpCS, htoksS⟩
                      have hprim2 := ntAll_ntGet primCP2Tbl cp2Id ok_primCP2 hcp2
                      dsimp only [checkPrimCP2Entry] at hprim2
                      simp only [Bool.and_eq_true] at hprim2
                      have hexec2 := hprim2.2
                      rw [hcIn, hrmW2, hlcOrig, ← hcpCS] at hexec2
                      have hL2_ok : notHeadS4 (enc19 (cpPush (seCp swR)) ++
                        encChain rest' tvid') = true :=
                        notHeadS4_enc19_append _ _ (notHeadS4_encChain rest' tvid')
                      have hstar3 := checkExecLoc_ff_star (L₂ := enc19 (cpPush (seCp swR)) ++
                        encChain rest' tvid')
                        (R₂ := R_rest) hL2_ok hexec2
                      have hR_mid : carryPush (cpCarry (seCp swR)) ++
                          carryRemGuard rLc (cpCarry (seCp swR)) ++
                            (rmid.drop (p1Guard rLc).length ++ R_rest) =
                          (carryPush (cpCarry (seCp swR)) ++
                            rmid.drop (carryPop (cpCarry (seCp swR))).length) ++ R_rest :=
                        rmid_unsplit hrm_take hpopR
                      rw [hR_mid] at hstar2
                      simp only [List.append_assoc] at hstar1 hstar2 hstar3
                      have hL_out : enc19 (decToks (cp2NsW cp2w)) ++
                          (enc19 (cpPush (seCp swR)) ++ encChain rest' tvid') =
                          enc19 (cpPush (seCp swS)) ++ encChain (seVNew swS :: rest') tvid' := by
                        rw [← List.append_assoc, ← enc19_append, listNat_eq_of_beq htoksS,
                          enc19_append]
                        simp only [encChain, List.append_assoc]
                      rw [hL_out] at hstar3
                      refine ⟨sidSelf, swS, seVNew swS :: rest', tvid', hswS, ?_, ?_, rfl, ?_, ?_⟩
                      · simp [hasSout, hsl, hmemS]
                      · simp [hlenR]
                      · intro lnew hspS
                        simp only [seHasPost, Bool.and_eq_true, decide_eq_true_eq] at hspS
                        have hmS := allMask11_spec hsidC hspS.1 hspS.2
                        simp only [Bool.and_eq_true] at hmS
                        rw [getVec11_mkVec11 _ hspS.1] at hmS
                        simp only [ValidChain, Bool.and_eq_true, hheadR]
                        exact ⟨hmS.1, hpostR _ hmS.2⟩
                      · simpa only [encChain, List.append_assoc] using
                          segStar_trans hstar1 (segStar_trans hstar2 hstar3)
            | false =>
              rw [ht3] at hokC; simp only [Bool.false_eq_true, ↓reduceIte] at hokC
              cases ht4 : (slRTag sl == 4) with
              | false => rw [ht4] at hokC; simp at hokC
              | true =>
                rw [ht4] at hokC; simp only [↓reduceIte] at hokC
                simp only [forceListNat_eq] at hokC
                set p1Id := slRIds sl &&& 4095
                set mwId := (slRIds sl >>> 12) &&& 4095
                set cp2Id := slRIds sl >>> 24
                set wCases := decWords 16 0xffff (slRCasesW sl)
                cases hp1 : ntGet primP1Tbl p1Id with
                | none => rw [hp1] at hokC; simp at hokC
                | some p1w =>
                  rw [hp1] at hokC
                  cases hmw : ntGet primMidWTbl mwId with
                  | none => rw [hmw] at hokC; simp at hokC
                  | some mww =>
                    rw [hmw] at hokC
                    cases hcp2 : ntGet primCP2Tbl cp2Id with
                    | none => rw [hcp2] at hokC; simp at hokC
                    | some cp2w =>
                      rw [hcp2] at hokC; dsimp only at hokC
                      simp only [Bool.and_eq_true, beq_iff_eq] at hokC
                      rcases hokC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hislA, hrin⟩, hpseg⟩, hlcOut⟩, hrmWm⟩, hlcMid⟩,
                        hcIn0⟩, hrm2Wc⟩, hlcOrig⟩, hprepWMatch⟩
                      cases hbuildW : buildPrepWCs (cp2COut cp2w) (decToks (cp2NsW cp2w)) (slSoutIds
                        sl) wCases with
                      | none => rw [hbuildW] at hprepWMatch; simp at hprepWMatch
                      | some pwcs =>
                        rw [hbuildW] at hprepWMatch; dsimp only at hprepWMatch
                        have hvr := allNat_of_memNat hprepWMatch hce
                        simp only [hlc_eq, hv_eq] at hislA hrin hpseg hlcOrig hvr
                        simp only [Bool.and_eq_true] at hvr
                        rcases hvr with ⟨hrel0, hvrSlot⟩
                        cases hslR0 : getSlot 0 (headVid rest tvid) with
                        | none => rw [hslR0] at hvrSlot; simp at hvrSlot
                        | some slR0 =>
                          rw [hslR0] at hvrSlot; dsimp only at hvrSlot
                          simp only [Bool.and_eq_true] at hvrSlot
                          rcases hvrSlot with ⟨hactR0, hallSid1⟩
                          have hprim1 := ntAll_ntGet primP1Tbl p1Id ok_primP1 hp1
                          dsimp only [checkPrimP1Entry] at hprim1
                          simp only [Bool.and_eq_true] at hprim1
                          have hexec1 := hprim1.2
                          rw [hislA, listRTok_eq_of_beq hrin, listNat_eq_of_beq hpseg,
                            hlcOut] at hexec1
                          have hmode_eq :
                              (if p1ModeIsLA lc then SegMode.lA else SegMode.lB) =
                                p1Mode lc := rfl
                          rw [hmode_eq] at hexec1
                          set rmid := decRToks (p1RmidW p1w)
                          have hstar1 := checkExecLoc_ff_star (L₂ := encChain rest tvid)
                            (R₂ := R_rest) (notHeadS4_encChain rest tvid) hexec1
                          simp only [List.nil_append] at hstar1
                          have hrest0 : ValidChain 0 rest tvid = true :=
                            ValidChain_relabel rest (by decide) hrest hrel0
                          have hact0_fn : stepActive 0 (headVid rest tvid) = true :=
                            by simp [stepActive, hslR0, hactR0]
                          rcases stepChain_sound k (rmid ++ R_rest)
                              hlen' (by decide) hrest0 hact0_fn with
                            ⟨sidR1, sw1, rest₁, tvid₁, hsw1, hhas1, hlen1, hhead1, hpost1, hstar2⟩
                          simp only [p1Guard, List.nil_append] at hstar2
                          have hmem1 : memNat sidR1 (slSoutIds slR0) = true :=
                            by simpa [hasSout, hslR0] using hhas1
                          have hsid1C := allNat_of_memNat hallSid1 hmem1
                          rw [hsw1] at hsid1C; dsimp only at hsid1C
                          simp only [Bool.and_eq_true, beq_iff_eq] at hsid1C
                          rcases hsid1C with ⟨⟨hcp1, hsp1_0⟩, hsl1Match⟩
                          rw [hcp1] at hstar2
                          simp only [cpCarry, cpPush, enc19, carryLhd, carryPush, carryRemGuard,
                            p1Guard, List.drop_nil, List.nil_append, List.append_nil] at hstar2
                          cases hslR1 : getSlot 0 (seVNew sw1) with
                          | none => rw [hslR1] at hsl1Match; simp at hsl1Match
                          | some slR1 =>
                            rw [hslR1] at hsl1Match; dsimp only at hsl1Match
                            simp only [Bool.and_eq_true] at hsl1Match
                            rcases hsl1Match with ⟨hactR1, hallSid2⟩
                            have hprimMw := ntAll_ntGet primMidWTbl mwId ok_primMidW hmw
                            dsimp only [checkPrimMidWEntry] at hprimMw
                            simp only [Bool.and_eq_true] at hprimMw
                            have hexecMw := hprimMw.2
                            rw [hrmWm, hlcMid] at hexecMw
                            set rmid2 := decRToks (mwRm2W mww)
                            have hstar3 := checkExecLoc_ff_star (L₂ := encChain rest₁ tvid₁)
                              (R₂ := R_rest) (notHeadS4_encChain rest₁ tvid₁) hexecMw
                            simp only [List.nil_append] at hstar3
                            have hrest1_0 : ValidChain 0 rest₁ tvid₁ = true := hpost1 0 hsp1_0
                            have hact1_fn : stepActive 0 (headVid rest₁ tvid₁) = true :=
                              by simp [stepActive, hhead1, hslR1, hactR1]
                            have hlen1_k : rest₁.length = k := hlen1.trans hlen'
                            rcases stepChain_sound k (rmid2 ++ R_rest)
                                hlen1_k (by decide) hrest1_0 hact1_fn with
                              ⟨sidR2, sw2, rest₂, tvid₂, hsw2, hhas2, hlen2, hhead2, hpost2, hstar4⟩
                            simp only [p1Guard, List.nil_append] at hstar4
                            have hmem2 : memNat sidR2 (slSoutIds slR1) = true :=
                              by simpa [hasSout, hhead1, hslR1] using hhas2
                            have hsid2C := allNat_of_memNat hallSid2 hmem2
                            rw [hsw2] at hsid2C; dsimp only at hsid2C
                            simp only [Bool.and_eq_true, beq_iff_eq] at hsid2C
                            rcases hsid2C with ⟨hc2_0, hwMatch⟩
                            rw [hc2_0] at hstar4
                            simp only [carryLhd, carryPush, carryRemGuard, p1Guard, List.drop_nil,
                              List.nil_append] at hstar4
                            cases hfw : findPrepCC pwcs (seCp sw2) with
                            | none => rw [hfw] at hwMatch; simp at hwMatch
                            | some triple =>
                              rw [hfw] at hwMatch; dsimp only at hwMatch
                              rcases triple with ⟨u', postS, v11⟩
                              rcases findPrepWC_sound hbuildW hfw with
                                ⟨sidSelf, swS, hmemS, hswS, rfl, rfl, rfl, hcpCS, htoksS⟩
                              have hprim2 := ntAll_ntGet primCP2Tbl cp2Id ok_primCP2 hcp2
                              dsimp only [checkPrimCP2Entry] at hprim2
                              simp only [Bool.and_eq_true] at hprim2
                              have hexec2 := hprim2.2
                              rw [hcIn0, hrm2Wc, hlcOrig, ← hcpCS] at hexec2
                              change checkExecLoc (cp2St cp2w) false false
                                (.rA, 0, [.s0, .s0, .s0, .s3, .s1], rmid2) _ = true at hexec2
                              have hL2_ok : notHeadS4 (enc19 (cpPush (seCp sw2)) ++
                                  encChain rest₂ tvid₂) = true :=
                                notHeadS4_enc19_append _ _ (notHeadS4_encChain rest₂ tvid₂)
                              have hstar5 := checkExecLoc_ff_star
                                (L₂ := enc19 (cpPush (seCp sw2)) ++ encChain rest₂ tvid₂)
                                (R₂ := R_rest) hL2_ok hexec2
                              simp only [List.append_assoc] at hstar1 hstar2 hstar3 hstar4 hstar5
                              have hL_out : enc19 (decToks (cp2NsW cp2w)) ++
                                  (enc19 (cpPush (seCp sw2)) ++ encChain rest₂ tvid₂) =
                                  enc19 (cpPush (seCp swS)) ++
                                    encChain (seVNew swS :: rest₂) tvid₂ := by
                                rw [← List.append_assoc, ← enc19_append,
                                  listNat_eq_of_beq htoksS, enc19_append]
                                simp only [encChain, List.append_assoc]
                              rw [hL_out] at hstar5
                              refine ⟨sidSelf, swS, seVNew swS :: rest₂, tvid₂, hswS,
                                ?_, ?_, rfl, ?_, ?_⟩
                              · simp [hasSout, hsl, hmemS]
                              · simp [hlen2, hlen1]
                              · intro lnew hspS
                                simp only [seHasPost, Bool.and_eq_true, decide_eq_true_eq] at hspS
                                have hmS := allMask11_spec hwMatch hspS.1 hspS.2
                                simp only [Bool.and_eq_true] at hmS
                                rw [getVec11_mkVec11 _ hspS.1] at hmS
                                simp only [ValidChain, Bool.and_eq_true, hhead2]
                                exact ⟨hmS.1, hpost2 _ hmS.2⟩
                              · simpa only [encChain, List.append_assoc] using
                                  segStar_trans hstar1 (segStar_trans hstar2
                                    (segStar_trans hstar3 (segStar_trans hstar4 hstar5)))

theorem checkHDst_sound {cd : ℕ} {isBor : Bool} {lhsToks : List ℕ} {ncId dst vrNew : ℕ}
    {tailOk : ℕ → Bool} {cs_r : List ℕ} {tvid_r : ℕ}
    (hchk : checkHDst cd isBor lhsToks ncId dst vrNew tailOk = true)
    (hvr : headVid cs_r tvid_r = vrNew)
    (htail : ∀ l, l < 11 → tailOk l = true → ValidChain l cs_r tvid_r = true) :
    ∃ hnDst,
      getHNode dst = some hnDst ∧
      headVid (decNewCells ncId ++ cs_r) tvid_r = hnFirstVid hnDst ∧
      ValidChain (endCtx10 0 (hnSeg hnDst)) (decNewCells ncId ++ cs_r) tvid_r = true ∧
      hnCd hnDst ≤ 2 ∧
      cd + (if isBor then 3 else 0) ≤ hnCd hnDst + 1 ∧
      enc19 lhsToks ++ encChain cs_r tvid_r =
        enc19 (hnTail hnDst) ++ encChain (decNewCells ncId ++ cs_r) tvid_r := by
  unfold checkHDst at hchk
  cases hdst : getHNode dst with
  | none => rw [hdst] at hchk; simp at hchk
  | some hnDst =>
    rw [hdst] at hchk
    simp only [forceListNat_eq, forceNat_eq] at hchk
    dsimp only [checkHDstCore] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hfvid, hnc⟩, htok⟩, hcd_ineq⟩, hlhs⟩
    rcases getHNode_ok hdst with ⟨_, hchkDst⟩
    unfold checkHNode at hchkDst
    simp only [forceNat_eq, forceListNat_eq] at hchkDst
    dsimp only [checkHNodeCore] at hchkDst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkDst
    set ncs := decNewCells ncId
    set lc0 := endCtx10 0 (hnSeg hnDst)
    have hlc0 : lc0 < 11 := endCtx10_lt (hnSeg hnDst) (by decide)
    have hrL : endCtx10 lc0 (flatVSegs ncs) < 11 := endCtx10_lt (flatVSegs ncs) hlc0
    have hvc_r : ValidChain (endCtx10 lc0 (flatVSegs ncs)) cs_r tvid_r = true := htail _ hrL htok
    rw [← hvr] at hnc
    have hvc_all : ValidChain lc0 (ncs ++ cs_r) tvid_r = true :=
        ValidChain_prepend ncs lc0 cs_r tvid_r hnc hvc_r
    have henc : enc19 lhsToks ++ encChain cs_r tvid_r = enc19 (hnTail hnDst) ++ encChain (ncs ++
        cs_r) tvid_r := by
      rw [listNat_eq_of_beq hlhs, enc19_append, List.append_assoc, encChain_prepend]
    refine ⟨hnDst, rfl, ?_, hvc_all, hchkDst.1, hcd_ineq, henc⟩
    rw [headVid_append, hvr, hfvid]

theorem stepH_sound {hid hn : ℕ} {cs : List ℕ} {tvid : ℕ} (R_tail : List RTok)
    (hhn : getHNode hid = some hn)
    (hhead : headVid cs tvid = hnFirstVid hn)
    (hvc : ValidChain (endCtx10 0 (hnSeg hn)) cs tvid = true) :
    ∃ (isBor : Bool) (dst hnDst : ℕ) (cs' : List ℕ) (tvid' : ℕ),
      getHNode dst = some hnDst ∧
      headVid cs' tvid' = hnFirstVid hnDst ∧
      ValidChain (endCtx10 0 (hnSeg hnDst)) cs' tvid' = true ∧
      hnCd hnDst ≤ 2 ∧
      hnCd hn + (if isBor then 3 else 0) ≤ hnCd hnDst + 1 ∧
      SegStar (.lB, 0, enc19 (hnTail hn) ++ encChain cs tvid, bR21 ++ R_tail)
        (.rA, 0, c5 ++ (enc19 (hnTail hnDst) ++ encChain cs' tvid'),
          (if isBor then [] else bR21) ++ R_tail) := by
  rcases getHNode_ok hhn with ⟨_, hchk⟩
  unfold checkHNode at hchk
  simp only [forceNat_eq, forceListNat_eq] at hchk
  dsimp only [checkHNodeCore] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, hruleChk⟩
  set rLc := endCtx10 0 (hnSeg hn)
  have hrLc_lt : rLc < 11 := endCtx10_lt (hnSeg hn) (by decide)
  cases ht0 : (hnRTag hn == 0) with
  | true =>
    rw [ht0] at hruleChk; simp only [↓reduceIte] at hruleChk
    set rFixed := hnRFixed hn
    set htId := rFixed &&& 255
    set isBor := (((rFixed >>> 8) &&& 1) == 1)
    set ncId := (rFixed >>> 9) &&& 3
    set dst := rFixed >>> 11
    cases hht : ntGet primHTurnTbl htId with
    | none => rw [hht] at hruleChk; simp at hruleChk
    | some htw =>
      rw [hht] at hruleChk; dsimp only at hruleChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hruleChk
      rcases hruleChk with ⟨⟨hhd3, hib⟩, hdstChk⟩
      have hprim := ntAll_ntGet primHTurnTbl htId ok_primHTurn hht
      dsimp only [checkPrimHTurnEntry] at hprim
      rw [listNat_eq_of_beq hhd3, hib] at hprim
      have hstar := checkExecLoc_ff_star (L₂ := encChain cs tvid) (R₂ := R_tail)
        (notHeadS4_encChain cs tvid) hprim
      rcases checkHDst_sound hdstChk hhead
        (fun l hl hrel => ValidChain_relabel cs hl hvc (by simpa [hhead] using hrel)) with
        ⟨hnDst, hgetDst, hhead', hvc', hcdDst, hcdIneq, henc⟩
      simp only [List.append_assoc] at hstar
      rw [henc] at hstar
      exact ⟨isBor, dst, hnDst, decNewCells ncId ++
          cs, tvid, hgetDst, hhead', hvc', hcdDst, hcdIneq, hstar⟩
  | false =>
    rw [ht0] at hruleChk; simp only [Bool.false_eq_true, ↓reduceIte] at hruleChk
    cases ht1 : (hnRTag hn == 1) with
    | true =>
      rw [ht1] at hruleChk; simp only [↓reduceIte] at hruleChk
      simp only [forceListNat_eq] at hruleChk
      set p1Id := hnRFixed hn
      set cases := decWords 38 0x3fffffffff (hnRCasesW hn)
      cases hp1 : ntGet primP1Tbl p1Id with
      | none => rw [hp1] at hruleChk; simp at hruleChk
      | some p1w =>
        rw [hp1] at hruleChk
        cases hsl0 : getSlot rLc (hnFirstVid hn) with
        | none => rw [hsl0] at hruleChk; simp at hruleChk
        | some sl0 =>
          rw [hsl0] at hruleChk; dsimp only at hruleChk
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hruleChk
          rcases hruleChk with ⟨⟨⟨⟨⟨hislA, hrin⟩, hpseg⟩, hlcOut⟩, hact0⟩, hallSid⟩
          have hprim1 := ntAll_ntGet primP1Tbl p1Id ok_primP1 hp1
          dsimp only [checkPrimP1Entry] at hprim1
          simp only [Bool.and_eq_true] at hprim1
          rcases hprim1 with ⟨hrm_take, hexec1⟩
          rw [hislA, listRTok_eq_of_beq hrin, listNat_eq_of_beq hpseg, hlcOut] at hexec1
          rw [hlcOut] at hrm_take
          set rmid := decRToks (p1RmidW p1w)
          have hstar1 := checkExecLoc_ff_star (L₂ := encChain cs tvid) (R₂ := R_tail)
            (notHeadS4_encChain cs tvid) hexec1
          simp only [List.nil_append] at hstar1
          rw [rmid_split hrm_take] at hstar1
          have hact0_fn : stepActive rLc (headVid cs tvid) = true :=
              by simp [stepActive, hhead, hsl0, hact0]
          rcases stepChain_sound cs.length (rmid.drop (p1Guard rLc).length ++
              R_tail) rfl hrLc_lt hvc hact0_fn with
            ⟨sidR, swR, cs_r, tvid_r, hswR, hhasR, _, hheadR, hpostR, hstar2⟩
          have hmemR : memNat sidR (slSoutIds sl0) = true :=
              by simpa [hasSout, hhead, hsl0] using hhasR
          rcases hasSout_ok hhasR with ⟨swR_chk, hswR_chk, _, _, hpopR⟩
          rw [hswR] at hswR_chk; injection hswR_chk with hswR_eq; subst hswR_eq
          have hsidC := allNat_of_memNat hallSid hmemR
          rw [hswR] at hsidC
          cases hfc : findHCleanCase cases sidR with
          | none => rw [hfc] at hsidC; simp at hsidC
          | some quad =>
            rw [hfc] at hsidC; dsimp only at hsidC
            rcases quad with ⟨hp2Id, isBor, ncId, dst⟩
            cases hhp2 : ntGet primHP2Tbl hp2Id with
            | none => rw [hhp2] at hsidC; simp at hsidC
            | some hp2w =>
              rw [hhp2] at hsidC; dsimp only at hsidC
              simp only [Bool.and_eq_true, beq_iff_eq] at hsidC
              rcases hsidC with ⟨⟨⟨hcIn, hrmW2⟩, hib⟩, hdstChk⟩
              have hprim2 := ntAll_ntGet primHP2Tbl hp2Id ok_primHP2 hhp2
              dsimp only [checkPrimHP2Entry] at hprim2
              simp only [Bool.and_eq_true] at hprim2
              have hexec2 := hprim2.2
              rw [hcIn, hrmW2, hib] at hexec2
              have hL2_ok : notHeadS4 (enc19 (cpPush (seCp swR)) ++ encChain cs_r tvid_r) = true :=
                notHeadS4_enc19_append _ _ (notHeadS4_encChain cs_r tvid_r)
              have hstar3 := checkExecLoc_ff_star (L₂ := enc19 (cpPush (seCp swR)) ++
                  encChain cs_r tvid_r)
                (R₂ := R_tail) hL2_ok hexec2
              have hR_mid : carryPush (cpCarry (seCp swR)) ++
                  carryRemGuard rLc (cpCarry (seCp swR)) ++
                  (rmid.drop (p1Guard rLc).length ++ R_tail) =
                  (carryPush (cpCarry (seCp swR)) ++
                      rmid.drop (carryPop (cpCarry (seCp swR))).length) ++ R_tail :=
                rmid_unsplit hrm_take hpopR
              rw [hR_mid] at hstar2
              rcases checkHDst_sound hdstChk hheadR (fun l _ hsp => hpostR l hsp) with
                ⟨hnDst, hgetDst, hhead', hvc', hcdDst, hcdIneq, henc⟩
              simp only [List.append_assoc] at hstar1 hstar2 hstar3
              have hL_out : enc19 (decToks (hp2NhtW hp2w)) ++ (enc19 (cpPush (seCp swR)) ++
                  encChain cs_r tvid_r) =
                  enc19 (hnTail hnDst) ++ encChain (decNewCells ncId ++ cs_r) tvid_r := by
                rw [← List.append_assoc, ← enc19_append, henc]
              rw [hL_out] at hstar3
              exact ⟨isBor, dst, hnDst, decNewCells ncId ++
                  cs_r, tvid_r, hgetDst, hhead', hvc', hcdDst, hcdIneq,
                segStar_trans hstar1 (segStar_trans hstar2 hstar3)⟩
    | false =>
      rw [ht1] at hruleChk; simp only [Bool.false_eq_true, ↓reduceIte] at hruleChk
      cases ht2 : (hnRTag hn == 2) with
      | false => rw [ht2] at hruleChk; simp at hruleChk
      | true =>
        rw [ht2] at hruleChk; simp only [↓reduceIte] at hruleChk
        simp only [forceListNat_eq] at hruleChk
        set rFixed := hnRFixed hn
        set lc1 := rFixed &&& 15
        set p1Id := (rFixed >>> 4) &&& 4095
        set mwId := (rFixed >>> 16) &&& 255
        set hp2Id := (rFixed >>> 24) &&& 4095
        set isBor := (((rFixed >>> 36) &&& 1) == 1)
        set pairs := decWords 39 0x7fffffffff (hnRCasesW hn)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hruleChk
        rcases hruleChk with ⟨⟨hlc1_lt, hrel1⟩, hmatch⟩
        cases hp1 : ntGet primP1Tbl p1Id with
        | none => rw [hp1] at hmatch; simp at hmatch
        | some p1w =>
          rw [hp1] at hmatch
          cases hmw : ntGet primMidWTbl mwId with
          | none => rw [hmw] at hmatch; simp at hmatch
          | some mww =>
            rw [hmw] at hmatch
            cases hhp2 : ntGet primHP2Tbl hp2Id with
            | none => rw [hhp2] at hmatch; simp at hmatch
            | some hp2w =>
              rw [hhp2] at hmatch
              cases hsl0 : getSlot lc1 (hnFirstVid hn) with
              | none => rw [hsl0] at hmatch; simp at hmatch
              | some sl0 =>
                rw [hsl0] at hmatch; dsimp only at hmatch
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hmatch
                rcases hmatch with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hislA, hrin⟩, hpseg⟩, hlcOut⟩, hrmWm⟩, hlcMid⟩, hcIn0⟩,
                    hrm2Wh⟩, hib⟩, hact0⟩, hallSid1⟩
                have hprim1 := ntAll_ntGet primP1Tbl p1Id ok_primP1 hp1
                dsimp only [checkPrimP1Entry] at hprim1
                simp only [Bool.and_eq_true] at hprim1
                rcases hprim1 with ⟨hrm_take, hexec1⟩
                rw [hislA, listRTok_eq_of_beq hrin, listNat_eq_of_beq hpseg, hlcOut] at hexec1
                rw [hlcOut] at hrm_take
                set rmid := decRToks (p1RmidW p1w)
                have hstar1 := checkExecLoc_ff_star (L₂ := encChain cs tvid) (R₂ := R_tail)
                  (notHeadS4_encChain cs tvid) hexec1
                simp only [List.nil_append] at hstar1
                have hvc1 : ValidChain lc1 cs tvid = true :=
                  ValidChain_relabel cs hlc1_lt hvc (by simpa [hhead] using hrel1)
                have hact0_fn : stepActive lc1 (headVid cs tvid) = true :=
                    by simp [stepActive, hhead, hsl0, hact0]
                rcases stepChain_sound cs.length (rmid.drop (p1Guard lc1).length ++
                    R_tail) rfl hlc1_lt hvc1 hact0_fn with
                  ⟨sidR1, sw1, cs₁, tvid₁, hsw1, hhas1, _, hhead1, hpost1, hstar2⟩
                have hmem1 : memNat sidR1 (slSoutIds sl0) = true :=
                    by simpa [hasSout, hhead, hsl0] using hhas1
                have hsid1C := allNat_of_memNat hallSid1 hmem1
                rw [hsw1] at hsid1C; dsimp only at hsid1C
                simp only [Bool.and_eq_true, beq_iff_eq] at hsid1C
                rcases hsid1C with ⟨⟨hcp1, hsp1⟩, hsl1Match⟩
                rw [hcp1] at hstar2
                have hpop0 : listRTokBeq ((p1Guard lc1).take (carryPop 0).length) (carryPop 0) =
                    true := rfl
                have hR_mid1 := rmid_unsplit (push := []) (R_tail := R_tail) hrm_take hpop0
                simp only [carryPop, List.length_nil, List.drop_zero, List.nil_append] at hR_mid1
                simp only [cpCarry, cpPush, enc19, carryLhd, carryPush, carryRemGuard, carryPop,
                    List.length_nil, List.drop_zero, List.nil_append, List.append_nil] at hstar2
                rw [hR_mid1] at hstar2
                cases hsl1 : getSlot lc1 (seVNew sw1) with
                | none => rw [hsl1] at hsl1Match; simp at hsl1Match
                | some sl1 =>
                  rw [hsl1] at hsl1Match; dsimp only at hsl1Match
                  simp only [Bool.and_eq_true] at hsl1Match
                  rcases hsl1Match with ⟨hact1, hallSid2⟩
                  have hprimMw := ntAll_ntGet primMidWTbl mwId ok_primMidW hmw
                  dsimp only [checkPrimMidWEntry] at hprimMw
                  simp only [Bool.and_eq_true] at hprimMw
                  rcases hprimMw with ⟨hrm2_take, hexecMw⟩
                  rw [hrmWm, hlcMid] at hexecMw
                  rw [hlcMid] at hrm2_take
                  set rmid2 := decRToks (mwRm2W mww)
                  have hstar3 := checkExecLoc_ff_star (L₂ := encChain cs₁ tvid₁) (R₂ := R_tail)
                    (notHeadS4_encChain cs₁ tvid₁) hexecMw
                  simp only [List.nil_append] at hstar3
                  have hvc2 : ValidChain lc1 cs₁ tvid₁ = true := hpost1 lc1 hsp1
                  have hact1_fn : stepActive lc1 (headVid cs₁ tvid₁) = true :=
                      by simp [stepActive, hhead1, hsl1, hact1]
                  rcases stepChain_sound cs₁.length (rmid2.drop (p1Guard lc1).length ++
                      R_tail) rfl hlc1_lt hvc2 hact1_fn with
                    ⟨sidR2, sw2, cs₂, tvid₂, hsw2, hhas2, _, hhead2, hpost2, hstar4⟩
                  have hmem2 : memNat sidR2 (slSoutIds sl1) = true :=
                      by simpa [hasSout, hhead1, hsl1] using hhas2
                  have hsid2C := allNat_of_memNat hallSid2 hmem2
                  rw [hsw2] at hsid2C
                  cases hfs2 : findHWPair pairs sidR1 sidR2 with
                  | none => rw [hfs2] at hsid2C; simp at hsid2C
                  | some pair2 =>
                    rw [hfs2] at hsid2C; dsimp only at hsid2C
                    rcases pair2 with ⟨ncId, dst⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hsid2C
                    rcases hsid2C with ⟨hcp2, hdstChk⟩
                    rw [hcp2] at hstar4
                    have hR_mid2 := rmid_unsplit (push := []) (R_tail := R_tail) hrm2_take hpop0
                    simp only [carryPop, List.length_nil, List.drop_zero,
                        List.nil_append] at hR_mid2
                    simp only [cpCarry, cpPush, enc19, carryLhd, carryPush, carryRemGuard, carryPop,
                        List.length_nil, List.drop_zero, List.nil_append, List.append_nil] at hstar4
                    rw [hR_mid2] at hstar4
                    have hprim2 := ntAll_ntGet primHP2Tbl hp2Id ok_primHP2 hhp2
                    dsimp only [checkPrimHP2Entry] at hprim2
                    simp only [Bool.and_eq_true] at hprim2
                    have hexec2 := hprim2.2
                    rw [hcIn0, hrm2Wh, hib] at hexec2
                    simp only [carryLhd, carryPop, carryPush, List.length_nil, List.drop_zero,
                        List.nil_append] at hexec2
                    have hstar5 := checkExecLoc_ff_star (L₂ := encChain cs₂ tvid₂) (R₂ := R_tail)
                      (notHeadS4_encChain cs₂ tvid₂) hexec2
                    rcases checkHDst_sound hdstChk hhead2 (fun l _ hsp => hpost2 l hsp) with
                      ⟨hnDst, hgetDst, hhead', hvc', hcdDst, hcdIneq, henc⟩
                    simp only [List.append_assoc] at hstar1 hstar2 hstar3 hstar4 hstar5
                    rw [henc] at hstar5
                    exact ⟨isBor, dst, hnDst, decNewCells ncId ++
                        cs₂, tvid₂, hgetDst, hhead', hvc', hcdDst, hcdIneq,
                      segStar_trans hstar1 (segStar_trans hstar2 (segStar_trans hstar3
                        (segStar_trans hstar4 hstar5)))⟩

def Inv (s : SegState) : Prop :=
  ∃ (hid hn : ℕ) (cs : List ℕ) (tvid n_br p : ℕ),
    p < 3 ∧
    getHNode hid = some hn ∧
    headVid cs tvid = hnFirstVid hn ∧
    ValidChain (endCtx10 0 (hnSeg hn)) cs tvid = true ∧
    hnCd hn ≤ 2 ∧
    8 ≤ 3 * n_br + p + hnCd hn ∧
    s = (.lB, 0, enc19 (hnTail hn) ++ encChain cs tvid, repBR21 n_br ++ rWall p)

theorem inv_b397 : Inv (.lB, 0, cpPref4L, repBR21 133 ++ rWall 1) := by
  have h := ok_init
  unfold checkInitInv at h
  cases hhn : getHNode 1083 with
  | none => rw [hhn] at h; simp at h
  | some hn =>
    rw [hhn] at h; dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hfv, hvc⟩, hcd⟩, h8⟩, hL⟩
    exact ⟨1083, hn, [], 597, 133, 1, by decide, hhn, hfv.symm, hvc, hcd, h8,
      by rw [listLTok_eq_of_beq hL]⟩

theorem seg_nonhalt_witness :
    ∃ (Inv : SegState → Prop) (s_init : SegState),
      SegStar s₀ s_init ∧ Inv s_init ∧
      (∀ s, Inv s → ∃ s', SegPlus s s' ∧ Inv s') := by
  refine ⟨Inv, (.lB, 0, cpPref4L, repBR21 133 ++ rWall 1), reach_b397, inv_b397, ?_⟩
  rintro s ⟨hid, hn, cs, tvid, n_br, p, hp, hhn, hhead, hvc, hcd, h8, rfl⟩
  have h_nbr : 2 ≤ n_br := by omega
  have hn_eq : repBR21 n_br ++ rWall p = bR21 ++ (repBR21 (n_br - 1) ++ rWall p) := by
    cases n_br with
    | zero => omega
    | succ m => simp [repBR21, List.append_assoc]
  rcases stepH_sound (repBR21 (n_br - 1) ++ rWall p) hhn hhead hvc with
    ⟨isBor, dst, hnDst, cs', tvid', hdst, hhead', hvc', hcd', hcdIneq, hstarA⟩
  rw [← hn_eq] at hstarA
  set m := if isBor then n_br - 1 else n_br
  have hm_eq : (if isBor then [] else bR21) ++ (repBR21 (n_br - 1) ++ rWall p) = repBR21 m ++
      rWall p := by
    cases isBor with
    | true => simp [m]
    | false =>
      cases n_br with
      | zero => omega
      | succ k => simp [m, repBR21, List.append_assoc]
  rw [hm_eq] at hstarA
  set L' := enc19 (hnTail hnDst) ++ encChain cs' tvid'
  have hL'_ok : notHeadS4 L' = true :=
    notHeadS4_enc19_append (hnTail hnDst) (encChain cs' tvid') (notHeadS4_encChain cs' tvid')
  have hplusB := partB_bounce m p hp L' hL'_ok
  have hplus : SegPlus (.lB, 0, enc19 (hnTail hn) ++ encChain cs tvid, repBR21 n_br ++ rWall p)
      (.lB, 0, L', repBR21 ((if p == 2 then 1 else 0) + m) ++ rWall (nextP p)) :=
    segStar_segPlus_trans hstarA hplusB
  refine ⟨_, hplus, dst, hnDst, cs', tvid', (if p == 2 then 1 else 0) + m, nextP p, nextP_lt p,
    hdst, hhead', hvc', hcd', ?_, rfl⟩
  cases isBor <;> rcases p with _ | _ | _ | pv <;> simp [m, nextP] at hcdIneq ⊢ <;> omega

end Cert

theorem is_does_not_halt : IsNotHalt target_tm := by
  rcases seg_nonhalt_witness with ⟨Inv, s_init, h_reach, h_inv0, h_step⟩
  exact isNotHalt_of_seg_invariant Inv s_init h_reach h_inv0 h_step

end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
