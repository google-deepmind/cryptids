/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part0
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part1
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part2
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part3
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Busy Beaver Holdout `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => none


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private theorem tm_eq_target_tm : tm = target_tm := by
  funext q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem h_s0_bounce : BR 100 (sysToBase s0) (sysToBase (mkSys .sARB [] s1R)) :=
  s0_reaches_s1_base

/-! ### Base-Tail Alignment Between `SolutionPart4` Word Stacks and `SolutionPart2..3` Bounce
Theorems -/

private theorem tokRToBase_tailM1W_S (k' : ℕ) :
    tokRToBase (NFam.S k').tailM1W = baseT (k' + 2) := by
  have h3 := fibB_ge_three (k' + 2) (by omega)
  simp only [NFam.tailM1W, tokRToBase, baseT, tokRToBase_buildTW,
    show fibB (k' + 2) - 1 + 1 = fibB (k' + 2) by omega]
  rfl

private theorem tokRToBase_tailM1W_M1 (k' : ℕ) :
    tokRToBase (NFam.M1 k').tailM1W = tailM1_m1 k' := by
  have h3 := fibB_ge_three (k' + 2) (by omega)
  simp only [NFam.tailM1W, tailM1_m1, tokRToBase, tokRToBase_buildTW,
    show fibB (k' + 2) - 1 + 1 = fibB (k' + 2) by omega]
  rfl

private theorem tokRToBase_tailM1W_M2 (k' : ℕ) :
    tokRToBase (NFam.M2 k').tailM1W = tailM2_m1 k' := by
  have h3 := fibB_ge_three (k' + 4) (by omega)
  simp only [NFam.tailM1W, tailM2_m1, tokRToBase, tokRToBase_buildTW,
    show fibB (k' + 4) - 2 + 1 = fibB (k' + 4) - 1 by omega]
  rfl

private theorem tokRToBase_tailM1W_M3 (k' : ℕ) :
    tokRToBase (NFam.M3 k').tailM1W = tailM3_m1 k' := by
  have h3 := fibB_ge_three (k' + 3) (by omega)
  simp only [NFam.tailM1W, tailM3_m1, tokRToBase, tokRToBase_buildTW,
    show fibB (k' + 3) - 1 + 1 = fibB (k' + 3) by omega]
  rfl

private theorem tokRToBase_tailW_S (k' : ℕ) :
    tokRToBase (NFam.S k').tailW = .r1 3 :: baseT (k' + 2) := by
  simp only [NFam.tailW, tokRToBase, baseT, tokRToBase_buildTW, repCons]

private theorem tokRToBase_tailW_M1 (k' : ℕ) :
    tokRToBase (NFam.M1 k').tailW = tailM1 k' := by
  simp only [NFam.tailW, tailM1, tokRToBase, tokRToBase_buildTW, repCons]

private theorem tokRToBase_tailW_M2 (k' : ℕ) :
    tokRToBase (NFam.M2 k').tailW = tailM2 k' := by
  have h3 := fibB_ge_three (k' + 4) (by omega)
  simp only [NFam.tailW, tailM2, tokRToBase, tokRToBase_buildTW,
    show fibB (k' + 4) - 1 + 1 = fibB (k' + 4) by omega]
  rfl

private theorem tokRToBase_tailW_M3 (k' : ℕ) :
    tokRToBase (NFam.M3 k').tailW = tailM3 k' := by
  simp only [NFam.tailW, tailM3, tokRToBase, tokRToBase_buildTW, repCons]

private theorem tokRToBase_zTailRestW_Z (k' : ℕ) :
    tokRToBase (ZFam.Z k').tailRestW = .r3 :: baseT (k' + 2) := by
  simp only [ZFam.tailRestW, tokRToBase, tokRToBase_buildTW, repCons]

private theorem tokRToBase_zTailRestW_M1Z (k' : ℕ) :
    tokRToBase (ZFam.M1Z k').tailRestW =
      repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1)) := by
  simp only [ZFam.tailRestW, tokRToBase, tokRToBase_buildTW, repCons]

private theorem tokRToBase_zTailRestW_M2Z (k' : ℕ) :
    tokRToBase (ZFam.M2Z k').tailRestW = .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2) := by
  simp only [ZFam.tailRestW, tokRToBase, tokRToBase_buildTW, repCons]

private theorem tokRToBase_zTailRestW_M3Z (k' : ℕ) :
    tokRToBase (ZFam.M3Z k').tailRestW =
      repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)) := by
  simp only [ZFam.tailRestW, tokRToBase, tokRToBase_buildTW, repCons]

private theorem tokRToBase_zTailW_M1Z (k' : ℕ) :
    tokRToBase (ZFam.M1Z k').tailW = tailM1Z k' := by
  simp only [ZFam.tailW, tokRToBase, tokRToBase_zTailRestW_M1Z, tailM1Z, repCons]

private theorem tokRToBase_zTailW_M2Z (k' : ℕ) :
    tokRToBase (ZFam.M2Z k').tailW = tailM2Z k' := by
  simp only [ZFam.tailW, tokRToBase, tokRToBase_zTailRestW_M2Z, tailM2Z, repCons]

private theorem tokRToBase_zTailW_M3Z (k' : ℕ) :
    tokRToBase (ZFam.M3Z k').tailW = tailM3Z k' := by
  simp only [ZFam.tailW, tokRToBase, tokRToBase_zTailRestW_M3Z, tailM3Z, repCons]

private theorem ap1 {a : ℕ} (ha : 1 ≤ a) : AllPos [a] := ⟨ha, trivial⟩

private theorem apc {a : ℕ} {l : List ℕ} (ha : 1 ≤ a) (hl : AllPos l) : AllPos (a :: l) := ⟨ha, hl⟩

private theorem repCons_eq_cons {α : Type} (x : α) {n : ℕ} (hn : 1 ≤ n) (l : List α) :
    repCons x n l = x :: repCons x (n - 1) l := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem sysToBase_mkNonZ (f : NFam) (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx : 1 ≤ x) :
    sysToBase (mkNonZ f A x) = (.sARB, [], encBlocks A (repP x (tokRToBase f.tailW))) := by
  simp only [sysToBase, tokLToBase, tokRToBase_encNonZPre A hA x hx]

private theorem sysToBase_mkZ (f : ZFam) (A : List ℕ) (hA : AllPos A) (a : ℕ) (ha : 1 ≤ a) :
    sysToBase (mkZ f A a) = (.sARB, [], encBlocks (A ++ [a]) (tokRToBase f.tailW)) := by
  simp only [sysToBase, tokLToBase, ← encBlocksW_append, List.nil_append,
    tokRToBase_encBlocksW (A ++ [a]) (allPos_append hA ⟨ha, trivial⟩)]

/-! ### Complete 46-Case Bounce Soundness Dispatcher (`h_nonZ_bounce` and `h_Z_bounce`) -/

private theorem h_nonZ_bounce (f : NFam) (A : List ℕ) (x : ℕ)
    (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
    BR 40 (.sARA, [], tokRToBase (encSARAR f A x)) (sysToBase (predictBounceNonZ f A x)) := by
  cases f with
  | S1 =>
      have h3 := hS1 rfl
      rw [tokRToBase_encSARAR_ge2 .S1 A hA x (by omega)]
      simp only [predictBounceNonZ]
      rw [sysToBase_mkNonZ (.S 0) _ (apc (by omega) hA) _ (by omega), tokRToBase_tailW_S]
      exact bounce_S1 A hA x h3
  | S k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 := fibB_ge_three (k' + 4) (by omega)
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · rw [tokRToBase_encSARAR_ge2 (.S k') A hA x (by omega), tokRToBase_tailM1W_S]
        rw [sysToBase_mkNonZ (.S (k' + 1)) _ (apc (by omega) hA) _ (by omega), tokRToBase_tailW_S]
        exact bounce_S_gt k' A hA x hgt
      · have hxeq : x = fibB (k' + 2) + 1 := beq_iff_eq.mp heq
        subst hxeq
        rw [tokRToBase_encSARAR_ge2 (.S k') A hA _ (by omega), tokRToBase_tailM1W_S,
          Nat.add_sub_cancel]
        rcases hsl : splitLast A with _ | ⟨A_pre, aLast⟩
        · dsimp only
          have hAnil := splitLast_none hsl
          subst hAnil
          rw [sysToBase_mkZ (zFamOf k') [] trivial _ (by omega), tokRToBase_zFamOf_tailW]
          exact bounce_S_eq_nil k'
        · dsimp only
          have hAeq := splitLast_some hsl
          rw [hAeq] at hA ⊢
          have ⟨hpre, haL, _⟩ := allPos_split_append hA
          rw [sysToBase_mkZ (zFamOf k') _ (apc (by omega) hpre) _ (by omega),
            tokRToBase_zFamOf_tailW]
          exact bounce_S_eq_cons k' A_pre hpre aLast haL
      · rw [tokRToBase_encSARAR_ge2 (.S k') A hA x h2, tokRToBase_tailM1W_S]
        rw [sysToBase_mkNonZ (sFamOf k') _ (apc (by omega) hA) _ (by omega),
          tokRToBase_sFamOf_tailW]
        have hxle : x ≤ fibB (k' + 2) := by
          have hne : x ≠ fibB (k' + 2) + 1 := fun h => heq (beq_iff_eq.mpr h)
          omega
        exact bounce_S_mid k' A hA x h2 hxle
      · have hx1 : x = 1 := by omega
        subst hx1
        rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · dsimp only
          have hAnil := splitLast_none hsl
          subst hAnil
          rw [tokRToBase_encSARAR_x1_nil, tokRToBase_tailM1W_S]
          rw [sysToBase_mkNonZ (sFamOf k') _ (ap1 (by omega)) _ (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_S_x1_nil k'
        · dsimp only
          have hAeq := splitLast_some hsl
          rw [hAeq] at hA ⊢
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          rw [tokRToBase_encSARAR_x1_snoc (.S k') A_pre hpre a ha, tokRToBase_tailM1W_S]
          split_ifs with hagt haeq
          · rw [sysToBase_mkNonZ (.M1 k') _ (apc (by omega) hpre) _ (by omega), tokRToBase_tailW_M1]
            exact bounce_S_x1_gt k' A_pre hpre a hagt
          · have hae : a = fibB (k' + 2) := beq_iff_eq.mp haeq
            subst hae
            rcases hsl2 : splitLast A_pre with _ | ⟨A_pre', aLast⟩
            · dsimp only
              have hnil2 := splitLast_none hsl2
              subst hnil2
              rw [sysToBase_mkZ (.M1Z k') [] trivial _ (by omega), tokRToBase_zTailW_M1Z]
              exact bounce_S_x1_eq_nil k'
            · dsimp only
              have hpreEq := splitLast_some hsl2
              rw [hpreEq] at hpre ⊢
              have ⟨hpre', haL, _⟩ := allPos_split_append hpre
              rw [sysToBase_mkZ (.M1Z k') _ (apc (by omega) hpre') _ (by omega),
                tokRToBase_zTailW_M1Z]
              exact bounce_S_x1_eq_cons k' A_pre' hpre' aLast haL
          · rw [sysToBase_mkNonZ (sFamOf k') _
                (apc (by omega) (allPos_append hpre (ap1 (by omega)))) _ (by omega),
              tokRToBase_sFamOf_tailW]
            have hale : a ≤ fibB (k' + 2) - 1 := by
              have hne : a ≠ fibB (k' + 2) := fun h => haeq (beq_iff_eq.mpr h)
              omega
            exact bounce_S_x1_lt k' A_pre hpre a ha hale
  | M1 k' =>
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 := fibB_ge_three (k' + 4) (by omega)
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · rw [tokRToBase_encSARAR_ge2 (.M1 k') A hA x (by omega), tokRToBase_tailM1W_M1]
        rw [sysToBase_mkNonZ (.M2 k') _ (apc (by omega) hA) _ (by omega), tokRToBase_tailW_M2]
        exact bounce_M1_gt k' A hA x hgt
      · have hxeq : x = fibB (k' + 3) + 1 := beq_iff_eq.mp heq
        subst hxeq
        rw [tokRToBase_encSARAR_ge2 (.M1 k') A hA _ (by omega), tokRToBase_tailM1W_M1,
          Nat.add_sub_cancel]
        rcases hsl : splitLast A with _ | ⟨A_pre, aLast⟩
        · dsimp only
          have hAnil := splitLast_none hsl
          subst hAnil
          rw [sysToBase_mkZ (.M2Z k') [] trivial _ (by omega), tokRToBase_zTailW_M2Z]
          exact bounce_M1_eq_nil k'
        · dsimp only
          have hAeq := splitLast_some hsl
          rw [hAeq] at hA ⊢
          have ⟨hpre, haL, _⟩ := allPos_split_append hA
          rw [sysToBase_mkZ (.M2Z k') _ (apc (by omega) hpre) _ (by omega), tokRToBase_zTailW_M2Z]
          exact bounce_M1_eq_cons k' A_pre hpre aLast haL
      · rw [tokRToBase_encSARAR_ge2 (.M1 k') A hA x h2, tokRToBase_tailM1W_M1]
        rw [sysToBase_mkNonZ (.S k') _ (apc (by omega) (allPos_append hA (ap1 (by omega)))) _ (by
          omega),
          tokRToBase_tailW_S]
        have hxle : x ≤ fibB (k' + 3) := by
          have hne : x ≠ fibB (k' + 3) + 1 := fun h => heq (beq_iff_eq.mpr h)
          omega
        exact bounce_M1_mid k' A hA x h2 hxle
      · have hx1 : x = 1 := by omega
        subst hx1
        rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · dsimp only
          have hAnil := splitLast_none hsl
          subst hAnil
          rw [tokRToBase_encSARAR_x1_nil, tokRToBase_tailM1W_M1]
          rw [sysToBase_mkNonZ (.S k') _ (apc (by omega) (ap1 (by omega))) _ (by omega),
            tokRToBase_tailW_S]
          exact bounce_M1_x1_nil k'
        · dsimp only
          have hAeq := splitLast_some hsl
          rw [hAeq] at hA ⊢
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          rw [tokRToBase_encSARAR_x1_snoc (.M1 k') A_pre hpre a ha, tokRToBase_tailM1W_M1]
          split_ifs with hagt haeq
          · rw [sysToBase_mkNonZ (.M3 k') _ (apc (by omega) hpre) _ (by omega), tokRToBase_tailW_M3]
            exact bounce_M1_x1_gt k' A_pre hpre a hagt
          · have hae : a = fibB (k' + 3) := beq_iff_eq.mp haeq
            subst hae
            rcases hsl2 : splitLast A_pre with _ | ⟨A_pre', aLast⟩
            · dsimp only
              have hnil2 := splitLast_none hsl2
              subst hnil2
              rw [sysToBase_mkZ (.M3Z k') [] trivial _ (by omega), tokRToBase_zTailW_M3Z]
              exact bounce_M1_x1_eq_nil k'
            · dsimp only
              have hpreEq := splitLast_some hsl2
              rw [hpreEq] at hpre ⊢
              have ⟨hpre', haL, _⟩ := allPos_split_append hpre
              rw [sysToBase_mkZ (.M3Z k') _ (apc (by omega) hpre') _ (by omega),
                tokRToBase_zTailW_M3Z]
              exact bounce_M1_x1_eq_cons k' A_pre' hpre' aLast haL
          · rw [sysToBase_mkNonZ (.S k') _
                (apc (by omega) (allPos_append hpre (apc (by omega) (ap1 (by omega))))) _ (by
                  omega),
              tokRToBase_tailW_S]
            have hale : a ≤ fibB (k' + 3) - 1 := by
              have hne : a ≠ fibB (k' + 3) := fun h => haeq (beq_iff_eq.mpr h)
              omega
            exact bounce_M1_x1_lt k' A_pre hpre a ha hale
  | M2 k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 : 6 ≤ fibB (k' + 3) := by
        have : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl; omega
      have hf4 : 11 ≤ fibB (k' + 4) := by
        have : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl; omega
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · rw [tokRToBase_encSARAR_ge2 (.M2 k') A hA x (by omega), tokRToBase_tailM1W_M2]
        refine (bounce_M2_halt_gt k' A hA x hgt).cast_dst ?_
        simp only [sysToBase, tokLToBase, tokLToBase_pushOptQ, tokLToBase_revLW A hA,
          tokRToBase, tokRToBase_buildTailTkM3W, tailTk_m3, repCons,
          show A.sum + x - 3 + 1 = A.sum + x - 2 by omega,
          show 2 * fibB (k' + 4) - 1 + 1 = 2 * fibB (k' + 4) by omega]
      · have hxeq : x = fibB (k' + 4) := beq_iff_eq.mp heq
        subst hxeq
        rw [tokRToBase_encSARAR_ge2 (.M2 k') A hA _ (by omega), tokRToBase_tailM1W_M2]
        rw [sysToBase_mkNonZ (sFamOf k') _
            (apc (by omega) (allPos_append (apc (by omega) (apc (by omega) hA)) (ap1 (by omega)))) _
              (by omega),
          tokRToBase_sFamOf_tailW]
        exact bounce_M2_eq k' A hA
      · rw [tokRToBase_encSARAR_ge2 (.M2 k') A hA x h2, tokRToBase_tailM1W_M2]
        rw [sysToBase_mkNonZ (sFamOf k') _
            (apc (by omega) (allPos_append hA (ap1 (by omega)))) _ (by omega),
          tokRToBase_sFamOf_tailW]
        have hxle : x ≤ fibB (k' + 4) - 1 := by
          have hne : x ≠ fibB (k' + 4) := fun h => heq (beq_iff_eq.mpr h)
          omega
        exact bounce_M2_mid k' A hA x h2 hxle
      · have hx1 : x = 1 := by omega
        subst hx1
        rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · dsimp only
          have hAnil := splitLast_none hsl
          subst hAnil
          rw [tokRToBase_encSARAR_x1_nil, tokRToBase_tailM1W_M2]
          rw [sysToBase_mkNonZ (sFamOf k') _ (apc (by omega) (ap1 (by omega))) _ (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_M2_x1_nil k'
        · dsimp only
          have hAeq := splitLast_some hsl
          rw [hAeq] at hA ⊢
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          rw [tokRToBase_encSARAR_x1_snoc (.M2 k') A_pre hpre a ha, tokRToBase_tailM1W_M2]
          split_ifs with hagt haeq
          · refine (bounce_M2_halt_x1 k' A_pre hpre a hagt).cast_dst ?_
            simp only [sysToBase, tokLToBase, tokLToBase_pushOptQ, tokLToBase_revLW A_pre hpre,
              tokRToBase, tokRToBase_buildTailTkM3W, tailTk_m3, repCons,
              show A_pre.sum + a - 2 + 1 = A_pre.sum + a - 1 by omega,
              show fibB (k' + 4) - 1 + 1 = fibB (k' + 4) by omega]
            rw [repCons_eq_cons (SegR.r1 3) (by omega)]
          · have hae : a = fibB (k' + 4) - 1 := beq_iff_eq.mp haeq
            subst hae
            rw [sysToBase_mkNonZ (sFamOf k') _
                (apc (by omega) (allPos_append (apc (by omega) (apc (by omega) hpre)) (apc (by
                  omega) (ap1 (by omega)))))
                _ (by omega),
              tokRToBase_sFamOf_tailW]
            exact bounce_M2_x1_eq k' A_pre hpre
          · rw [sysToBase_mkNonZ (sFamOf k') _
                (apc (by omega) (allPos_append hpre (apc (by omega) (ap1 (by omega))))) _ (by
                  omega),
              tokRToBase_sFamOf_tailW]
            have hale : a ≤ fibB (k' + 4) - 2 := by
              have hne : a ≠ fibB (k' + 4) - 1 := fun h => haeq (beq_iff_eq.mpr h)
              omega
            exact bounce_M2_x1_lt k' A_pre hpre a ha hale
  | M3 k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 : 6 ≤ fibB (k' + 3) := by
        have : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl; omega
      have hf4 : 11 ≤ fibB (k' + 4) := by
        have : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl; omega
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · rw [tokRToBase_encSARAR_ge2 (.M3 k') A hA x (by omega), tokRToBase_tailM1W_M3]
        refine (bounce_M3_halt_gt k' A hA x hgt).cast_dst ?_
        simp only [sysToBase, tokLToBase, tokLToBase_pushOptQ, tokLToBase_revLW A hA,
          tokRToBase, tokRToBase_buildTailTkM3W, tailTk_m3, repCons,
          show A.sum + x - 3 + 1 = A.sum + x - 2 by omega]
      · have hxeq : x = fibB (k' + 4) := beq_iff_eq.mp heq
        subst hxeq
        rw [tokRToBase_encSARAR_ge2 (.M3 k') A hA _ (by omega), tokRToBase_tailM1W_M3]
        rw [sysToBase_mkNonZ (sFamOf k') _
            (apc (by omega) (allPos_append (apc (by omega) (apc (by omega) hA)) (apc (by
              omega) (ap1 (by omega)))))
            _ (by omega),
          tokRToBase_sFamOf_tailW]
        exact bounce_M3_eq k' A hA
      · rw [tokRToBase_encSARAR_ge2 (.M3 k') A hA x h2, tokRToBase_tailM1W_M3]
        rw [sysToBase_mkNonZ (sFamOf k') _
            (apc (by omega) (allPos_append hA (apc (by omega) (ap1 (by omega))))) _ (by omega),
          tokRToBase_sFamOf_tailW]
        have hxle : x ≤ fibB (k' + 4) - 1 := by
          have hne : x ≠ fibB (k' + 4) := fun h => heq (beq_iff_eq.mpr h)
          omega
        exact bounce_M3_mid k' A hA x h2 hxle
      · have hx1 : x = 1 := by omega
        subst hx1
        rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · dsimp only
          have hAnil := splitLast_none hsl
          subst hAnil
          rw [tokRToBase_encSARAR_x1_nil, tokRToBase_tailM1W_M3]
          rw [sysToBase_mkNonZ (sFamOf k') _ (apc (by omega) (apc (by omega) (ap1 (by omega)))) _
            (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_M3_x1_nil k'
        · dsimp only
          have hAeq := splitLast_some hsl
          rw [hAeq] at hA ⊢
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          rw [tokRToBase_encSARAR_x1_snoc (.M3 k') A_pre hpre a ha, tokRToBase_tailM1W_M3]
          split_ifs with hagt haeq
          · refine (bounce_M3_halt_x1 k' A_pre hpre a hagt).cast_dst ?_
            simp only [sysToBase, tokLToBase, tokLToBase_pushOptQ, tokLToBase_revLW A_pre hpre,
              tokRToBase, tokRToBase_buildTailTkM3W, tailTk_m3, repCons,
              show A_pre.sum + a - 2 + 1 = A_pre.sum + a - 1 by omega,
              show fibB (k' + 4) - 1 + 1 = fibB (k' + 4) by omega]
          · have hae : a = fibB (k' + 4) - 1 := beq_iff_eq.mp haeq
            subst hae
            rw [sysToBase_mkNonZ (sFamOf k') _
                (apc (by omega) (allPos_append (apc (by omega) (apc (by omega) hpre))
                  (apc (by omega) (apc (by omega) (ap1 (by omega))))))
                _ (by omega),
              tokRToBase_sFamOf_tailW]
            exact bounce_M3_x1_eq k' A_pre hpre
          · rw [sysToBase_mkNonZ (sFamOf k') _
                (apc (by omega) (allPos_append hpre (apc (by omega) (apc (by
                  omega) (ap1 (by omega)))))) _ (by omega),
              tokRToBase_sFamOf_tailW]
            have hale : a ≤ fibB (k' + 4) - 2 := by
              have hne : a ≠ fibB (k' + 4) - 1 := fun h => haeq (beq_iff_eq.mpr h)
              omega
            exact bounce_M3_x1_lt k' A_pre hpre a ha hale

private theorem h_Z_bounce (f : ZFam) (A : List ℕ) (a : ℕ)
    (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a) :
    BR 40 (.sARB, (0, 1) :: repQ a (revL A []), repP 1 (tokRToBase f.tailRestW))
      (sysToBase (predictBounceZ f A a)) := by
  cases f with
  | Z1 =>
      have h2 := hZ1 rfl
      cases A with
      | nil =>
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (.S 0) [] trivial a ha, tokRToBase_tailW_S]
          exact bounce_Z1_nil a h2
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (.S 0) _ (apc (by omega) hrest) _ (by omega), tokRToBase_tailW_S]
          exact bounce_Z1_cons a0 A_rest hrest a h2
  | Z k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 := fibB_ge_three (k' + 4) (by omega)
      rw [tokRToBase_zTailRestW_Z]
      dsimp only [predictBounceZ]
      split_ifs with hgt heq
      · cases A with
        | nil =>
            dsimp only
            rw [sysToBase_mkNonZ (.S (k' + 1)) [] trivial _ (by omega), tokRToBase_tailW_S]
            exact bounce_Z_gt_nil k' a hgt
        | cons a0 A_rest =>
            have ⟨ha0, hrest⟩ := hA
            dsimp only
            rw [sysToBase_mkNonZ (.S (k' + 1)) _ (apc (by omega) hrest) _ (by omega),
              tokRToBase_tailW_S]
            exact bounce_Z_gt_cons k' a0 A_rest hrest a hgt
      · have hae : a = fibB (k' + 2) := beq_iff_eq.mp heq
        subst hae
        cases A with
        | nil =>
            dsimp only
            rw [sysToBase_mkNonZ (sFamOf k') [] trivial _ (by omega), tokRToBase_sFamOf_tailW]
            exact bounce_Z_eq_nil k'
        | cons a0 A_rest =>
            have ⟨ha0, hrest⟩ := hA
            dsimp only
            rcases hsl : splitLast A_rest with _ | ⟨A_mid, aLast⟩
            · dsimp only
              have hnil := splitLast_none hsl
              subst hnil
              rw [sysToBase_mkZ (zFamOf k') [] trivial _ (by omega), tokRToBase_zFamOf_tailW]
              exact bounce_Z_eq_single k' a0 ha0
            · dsimp only
              have hrestEq := splitLast_some hsl
              rw [hrestEq] at hrest ⊢
              have ⟨hmid, haL, _⟩ := allPos_split_append hrest
              rw [sysToBase_mkZ (zFamOf k') _ (apc (by omega) hmid) _ (by omega),
                tokRToBase_zFamOf_tailW]
              exact bounce_Z_eq_cons k' a0 aLast haL A_mid hmid
      · have hale : a ≤ fibB (k' + 2) - 1 := by
          have hne : a ≠ fibB (k' + 2) := fun h => heq (beq_iff_eq.mpr h)
          omega
        cases A with
        | nil =>
            dsimp only
            rw [sysToBase_mkNonZ (sFamOf k') [] trivial _ (by omega), tokRToBase_sFamOf_tailW]
            exact bounce_Z_lt_nil k' a ha hale
        | cons a0 A_rest =>
            have ⟨ha0, hrest⟩ := hA
            dsimp only
            rw [sysToBase_mkNonZ (sFamOf k') _ (apc (by omega) hrest) _ (by omega),
              tokRToBase_sFamOf_tailW]
            exact bounce_Z_lt_cons k' a0 A_rest hrest a ha hale
  | M1Z k' =>
      rw [tokRToBase_zTailRestW_M1Z]
      cases A with
      | nil =>
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (.S k') _ (ap1 (by omega)) _ (by omega), tokRToBase_tailW_S]
          exact bounce_M1Z_nil k' a ha
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (.S k') _ (apc (by omega) (allPos_append hrest (ap1 ha))) _ (by
            omega),
            tokRToBase_tailW_S]
          exact bounce_M1Z_cons k' a0 A_rest hrest a ha
  | M2Z k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      rw [tokRToBase_zTailRestW_M2Z]
      cases A with
      | nil =>
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (sFamOf k') _ (ap1 (by omega)) _ (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_M2Z_nil k' a ha
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (sFamOf k') _
              (apc (by omega) (allPos_append hrest (ap1 ha))) _ (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_M2Z_cons k' a0 A_rest hrest a ha
  | M3Z k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hlt := fibB_succ_gt (k' + 1)
      rw [tokRToBase_zTailRestW_M3Z]
      cases A with
      | nil =>
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (sFamOf k') _ (apc (by omega) (ap1 (by omega))) _ (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_M3Z_nil k' a ha
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          simp only [predictBounceZ]
          rw [sysToBase_mkNonZ (sFamOf k') _
              (apc (by omega) (allPos_append hrest (apc ha (ap1 (by omega))))) _ (by omega),
            tokRToBase_sFamOf_tailW]
          exact bounce_M3Z_cons k' a0 A_rest hrest a ha

private theorem word_run_step_sound :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  rcases stepMacro_sound_of_bounces h_s0_bounce h_nonZ_bounce h_Z_bounce s s' hv hsm with
    ⟨hv', n, hp, hr⟩
  rw [tm_eq_target_tm] at hr
  exact ⟨hv', n, hp, hr⟩

private theorem stepMacro_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧
          (step target_tm cfg_h).isNone := by
  intro s hv hsm
  rcases stepMacro_tm_none_halts s hv hsm with ⟨n_h, cfg_h, h1, h32, hr, hh⟩
  rw [tm_eq_target_tm] at hr hh
  exact ⟨n_h, cfg_h, h1, h32, hr, hh⟩

private theorem init_reaches_word_system : ((init []) [target_tm]⊢⁺ evalCfg s0) :=
  ⟨5, by decide, tm_eq_target_tm ▸ init_reaches_s0_tm⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.sARB, .sEL1, .sEL1_10, .sARA], by decide, by decide, by decide, fun m => by
      cases m <;> decide⟩,
    ⟨[.q, .l20, .l01], [.p, .r3, .r2, .r11, .r12, .r13],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .q =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .l20 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .l01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .p =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .r3 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .r2 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .r11 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .r12 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .r13 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩)⟩,
    (fun m => match m with
      | .sARB => ⟨4, .id [0], .id [], by decide, by decide, Or.inl fun _ _ _ _ => rfl⟩
      | .sEL1 => ⟨3, .id [], .id [1], by decide, by decide, Or.inr (Or.inl fun _ _ _ _ => rfl)⟩
      | .sEL1_10 => ⟨3, .id [1, 0], .id [1], by decide, by decide, Or.inl fun _ _ _ _ => rfl⟩
      | .sARA => ⟨4, .id [], .id [0, 1], by decide, by decide, Or.inr (Or.inl fun _ _ _ _ => rfl)⟩),
    (fun s hv => let ⟨hL, hR⟩ := merged_of_valid s hv; ⟨hL, hR, anchoredL_all s.L,
      anchoredR_all s.R⟩),
    nd_L, nd_R,
    word_run_step_sound, stepMacro_none_halts,
    ⟨s_depth, valid_s_depth⟩,
    ⟨s0, valid_s0,
    by decide,
    init_reaches_word_system,
    ⟨64, 82, s64, s82, by decide, by decide, by decide, reach_s64, reach_s82,
      by decide, by decide, by decide, by decide⟩,
    ⟨67, 73, 30, 60, s67, s68, s73, s74,
      by
        decide, by decide, by decide, by decide, by decide, reach_s67, step_s67, reach_s73,
          step_s73,
      Or.inl ⟨rfl, ⟨(.q, 5), rfl⟩, by decide⟩,
      Or.inl ⟨rfl, ⟨(.q, 11), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨67, s67, s68, by decide, by decide, reach_s67, step_s67,
      rfl, ⟨(.q, 5), rfl⟩, by decide⟩),
    (fun _ => ⟨82, s82, s83, by decide, by decide, reach_s82, step_s82,
      rfl, ⟨(.p, 416), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .sARB => ⟨0, s0, by decide, rfl, rfl⟩
      | .sEL1 => ⟨11, s11, by decide, reach_s11, rfl⟩
      | .sEL1_10 => ⟨12, s12, by decide, reach_s12, rfl⟩
      | .sARA => ⟨23, s23, by decide, reach_s23, rfl⟩),
    (fun t => match t with
      | .q => ⟨2, s2, 27, by decide, reach_s2, List.Mem.head _⟩
      | .l20 => ⟨3, s3, 0, by decide, reach_s3, List.Mem.head _⟩
      | .l01 => ⟨1956, s1956, 0, by decide, reach_s1956, List.Mem.head _⟩),
    (fun t => match t with
      | .p => ⟨1, s1, 27, by decide, reach_s1, by decide⟩
      | .r3 => ⟨0, s0, 0, by decide, rfl, by decide⟩
      | .r2 => ⟨1, s1, 0, by decide, reach_s1, by decide⟩
      | .r13 => ⟨1, s1, 1, by decide, reach_s1, by decide⟩
      | .r12 => ⟨1, s1, 0, by decide, reach_s1, by decide⟩
      | .r11 => ⟨11, s11, 0, by decide, reach_s11, by decide⟩),
    Or.inr ⟨.p, s_fam, by decide,
      ⟨1, s1, 27, by decide, reach_s1, by decide, List.Mem.head _⟩,
      fun d => ⟨valid_s_fam d, ⟨d + 2, NFam.S1.tailW, by omega, rfl⟩,
        ⟨mkSys .sARB [(.q, d + 2)] NFam.S1.tailW, step_s_fam d, ⟨(.p, d + 2), rfl⟩,
          bitlen_s_fam d⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH
