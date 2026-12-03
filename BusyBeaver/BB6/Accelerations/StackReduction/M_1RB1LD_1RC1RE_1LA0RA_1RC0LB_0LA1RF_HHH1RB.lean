/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`.

In the **2nd-Order Stride-k Digit-Stack** family, the machine enters a 6-mode (`A`, `B`, `C`, `D`,
`E`, `BR`) single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`), closed
under modular left/right sweeps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 4
private def F : Fin 6 := 5

-- ============================================================================
-- END SLOT 1
-- ============================================================================

-- ============================================================================
-- BEGIN FROZEN REGION 2: Step Composition & Tape Power Lemmas
-- ============================================================================

open BusyBeaver.PairStack Counter

private theorem listblank_append_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (s <+ (([1] : List (Fin 2)) ^ n)) <+ (([1] : List (Fin 2)) ^ m) =
    s <+ (([1] : List (Fin 2)) ^ (n + m)) := by
  rw [listblank_append_append, list_pow_add_comm, ← list_pow_add]

private theorem listblank_right_pow_add (s : ListBlank (Fin 2)) (n m : ℕ) :
    (([1] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ m) +> s) =
    (([1] : List (Fin 2)) ^ (n + m)) +> s := by
  rw [← listblank_append_right_assoc, ← list_pow_add]

-- ============================================================================
-- END FROZEN REGION 2
-- ============================================================================

-- ============================================================================
-- BEGIN SLOT 2: Stack-Cryptid Encodings & Modes
-- ============================================================================

/-- Left digit stack (inside-out order: head `a` is closest to the TM head).
 Each digit `a : ℕ` encodes a separator `0` followed by `1^{a+1}`. -/
private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

/-- Right digit stack (inside-out order: head `d` is closest to the TM head).
 Each digit `d : ℕ` encodes `1^{d+1}` followed by a `0` separator. -/
private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0) := rfl

/-- Increment the head digit of a stack (or push `0` if empty), corresponding to `.cons 1`. -/
private def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

@[simp] private theorem encLeft_cons_one (L : List ℕ) :
    (1 : Fin 2) >> encLeft1 L = encLeft1 (bumpHead L) := by
  cases L with
  | nil => simp [bumpHead, encLeft1]
  | cons b L' => rfl

@[simp] private theorem encRight_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encRight1 R = encRight1 (bumpHead R) := by
  cases R with
  | nil => simp [bumpHead, encRight1]
  | cons d R' => rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
  try rfl))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_E (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 L, encRight1 R⟩⟩

private def cfg_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (encRight1 R)

private inductive StackMode
  | A
  | B
  | C
  | D
  | E
  | BR

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .D, L, R => cfg_D L R
  | .E, L, R => cfg_E L R
  | .BR, L, R => cfg_BR L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

-- ============================================================================
-- END SLOT 2
-- ============================================================================

-- ============================================================================
-- BEGIN FROZEN REGION 3: Hardened 13-Conjunct `IsStackCryptid` Specification
-- ============================================================================

-- ============================================================================
-- END FROZEN REGION 3
-- ============================================================================

-- ============================================================================
-- Section 1: Initial Reachability
-- ============================================================================

-- ============================================================================
-- Section 2: Mode A Rules (2 Rules)
-- ============================================================================

private theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil]
  execute 1

private theorem rule_A_cons (L R : List ℕ) (d : ℕ) :
    (cfg_A L (d :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (d :: R)) := by
  unfold cfg_A cfg_BR
  rw [encRight_cons d R, Nat.add_comm d 1]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

-- ============================================================================
-- Section 3: Mode B Rules (3 Rules)
-- ============================================================================

private theorem rule_B_nil (L : List ℕ) :
    (cfg_B L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) []) := by
  unfold cfg_B cfg_C
  rw [encRight_nil]
  execute 1

private theorem rule_B_zero (L R : List ℕ) :
    (cfg_B L (0 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead L) R) := by
  unfold cfg_B cfg_BR
  rw [encRight_cons 0 R, encLeft_cons 0 (bumpHead L)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_B_succ (L R : List ℕ) (d : ℕ) :
    (cfg_B L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_D (bumpHead L) (d :: R)) := by
  unfold cfg_B cfg_D
  rw [encRight_cons (d + 1) R, encRight_cons d R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- ============================================================================
-- Section 4: Mode D Rules (3 Rules)
-- ============================================================================

private theorem rule_D_nil (L : List ℕ) :
    (cfg_D L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) []) := by
  unfold cfg_D cfg_C
  rw [encRight_nil]
  execute 1

private theorem rule_D_zero (L R : List ℕ) :
    (cfg_D L (0 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead L) R) := by
  unfold cfg_D cfg_BR
  rw [encRight_cons 0 R, encLeft_cons 0 (bumpHead L)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_D_succ (L R : List ℕ) (d : ℕ) :
    (cfg_D L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_D (bumpHead L) (d :: R)) := by
  unfold cfg_D
  rw [encRight_cons (d + 1) R, encRight_cons d R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 1 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- ============================================================================
-- Section 5: Mode BR Rules (4 Rules on `d :: R`, plus `cfg_BR_nil`)
-- ============================================================================

private theorem cfg_BR_nil (L : List ℕ) : cfg_BR L [] = cfg_B L [] := rfl

private theorem rule_BR_zero (L R : List ℕ) :
    (cfg_BR L (0 :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead L) R) := by
  unfold cfg_BR cfg_E
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 1

private def cfg_Halt_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft1 (bumpHead (bumpHead L)), encRight1 R⟩⟩

private theorem rule_BR_one (L R : List ℕ) :
    ((cfg_BR L (1 :: R)) [target_tm]⊢⁺ (cfg_Halt_BR L R)) ∧
    (step target_tm (cfg_Halt_BR L R)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_BR cfg_Halt_BR
  rw [encRight_cons 1 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_BR_two (L R : List ℕ) :
    (cfg_BR L (2 :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) R) := by
  unfold cfg_BR cfg_B
  rw [encRight_cons 2 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

private theorem rule_BR_add_three (L R : List ℕ) (d : ℕ) :
    (cfg_BR L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead (bumpHead L))) (d :: R)) :=
      by
  unfold cfg_BR
  rw [encRight_cons (d + 3) R, encRight_cons d R]
  have hd : d + 3 + 1 = 3 + (d + 1) := by omega
  rw [hd, ← listblank_right_pow_add ((encRight1 R).cons 0) 3 (d + 1)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 3

-- ============================================================================
-- Section 6: Mode C Rules (4 Rules)
-- ============================================================================

private theorem rule_C_nil (R : List ℕ) :
    (cfg_C [] R) [target_tm]⊢⁺ (cfg_A [] (bumpHead R)) := by
  unfold cfg_C cfg_A
  rw [encLeft_nil]
  execute 1

private theorem rule_C_zero (L R : List ℕ) :
    (cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_D L (bumpHead (bumpHead R))) := by
  unfold cfg_C cfg_D
  rw [encLeft_cons 0 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_C_one (L R : List ℕ) :
    (cfg_C (1 :: L) R) [target_tm]⊢⁺ (cfg_C (bumpHead L) (bumpHead (bumpHead R))) := by
  unfold cfg_C
  rw [encLeft_cons 1 L]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_C_add_two (L R : List ℕ) (a : ℕ) :
    (cfg_C ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_E (a :: L) (bumpHead (bumpHead R))) := by
  unfold cfg_C cfg_E
  rw [encLeft_cons (a + 2) L, encLeft_cons a L]
  have ha : a + 2 + 1 = (a + 1) + 2 := by omega
  rw [ha, ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 2]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

-- ============================================================================
-- Section 7: Mode E Rules (4 Rules)
-- ============================================================================

private theorem rule_E_nil (R : List ℕ) :
    (cfg_E [] R) [target_tm]⊢⁺ (cfg_B [0] R) := by
  unfold cfg_E cfg_B
  rw [encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_E_zero (L R : List ℕ) :
    (cfg_E (0 :: L) R) [target_tm]⊢⁺ (cfg_D L (0 :: R)) := by
  unfold cfg_E cfg_D
  rw [encLeft_cons 0 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 2

private theorem rule_E_one (L R : List ℕ) :
    (cfg_E (1 :: L) R) [target_tm]⊢⁺ (cfg_C (bumpHead L) (0 :: R)) := by
  unfold cfg_E cfg_C
  rw [encLeft_cons 1 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem rule_E_add_two (L R : List ℕ) (a : ℕ) :
    (cfg_E ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_E (a :: L) (0 :: R)) := by
  unfold cfg_E
  rw [encLeft_cons (a + 2) L, encLeft_cons a L, encRight_cons 0 R]
  have ha : a + 2 + 1 = (a + 1) + 2 := by omega
  rw [ha, ← listblank_append_pow_add ((encLeft1 L).cons 0) (a + 1) 2]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 4

private theorem bumpHead_ne_nil (L : List ℕ) : bumpHead L ≠ [] := by
  cases L <;> simp [bumpHead]

/-- Iterated `bumpHead` by `k` steps. -/
private def bumpHeadN : ℕ → List ℕ → List ℕ
  | 0, L => L
  | k + 1, L => bumpHeadN k (bumpHead L)

/-- Multi-step unit-stride peel contraction in `cfg_D`:
 `cfg_D L ((d + k) :: R) ⊢* cfg_D (bumpHeadN k L) (d :: R)`. -/
private theorem rule_D_peel_all (k d : ℕ) (L R : List ℕ) :
    (cfg_D L ((d + k) :: R)) [target_tm]⊢*
    (cfg_D (bumpHeadN k L) (d :: R)) := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : d + (k + 1) = (d + k) + 1 := by omega
    rw [h_split]
    exact stepStar_trans (stepPlus_stepStar (rule_D_succ L R (d + k))) (ih (bumpHead L))

/-- Combined multi-step unit-stride peel contraction in `cfg_D` (`k + 1` units):
 `cfg_D L ((d + (k + 1)) :: R) ⊢⁺ cfg_D (bumpHeadN (k + 1) L) (d :: R)`. -/
private theorem rule_D_peel_all_step (k d : ℕ) (L R : List ℕ) :
    (cfg_D L ((d + (k + 1)) :: R)) [target_tm]⊢⁺
    (cfg_D (bumpHeadN (k + 1) L) (d :: R)) := by
  have h_split : d + (k + 1) = (d + k) + 1 := by omega
  rw [h_split]
  have h_step := rule_D_succ L R (d + k)
  refine stepPlus_stepStar_stepPlus h_step ?_
  have h2 := rule_D_peel_all k d (bumpHead L) R
  exact h2

-- ============================================================================
-- Section 8: Complete Stack System Closure
-- ============================================================================

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨m, L, R, rfl⟩ := h
  cases m with
  | A =>
    rcases R with _ | ⟨d, R'⟩
    · exact ⟨cfg_B (bumpHead L) [], rule_A_nil L, Or.inl ⟨.B, bumpHead L, [], rfl⟩⟩
    · exact
        ⟨cfg_BR (bumpHead L) (d :: R'), rule_A_cons L R' d, Or.inl ⟨.BR, bumpHead L, d :: R', rfl⟩⟩
  | B =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_B_nil L, Or.inl ⟨.C, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_BR (0 :: bumpHead L) R', rule_B_zero L R', Or.inl ⟨.BR, 0 :: bumpHead L, R', rfl⟩⟩
    · exact
        ⟨cfg_D (bumpHead L) (d :: R'), rule_B_succ L R' d, Or.inl ⟨.D, bumpHead L, d :: R', rfl⟩⟩
  | C =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_A [] (bumpHead R), rule_C_nil R, Or.inl ⟨.A, [], bumpHead R, rfl⟩⟩
    · exact
        ⟨cfg_D L' (bumpHead (bumpHead R)), rule_C_zero L' R, Or.inl
          ⟨.D, L', bumpHead (bumpHead R), rfl⟩⟩
    · exact
        ⟨cfg_C (bumpHead L') (bumpHead (bumpHead R)), rule_C_one L' R, Or.inl
          ⟨.C, bumpHead L', bumpHead (bumpHead R), rfl⟩⟩
    · exact
        ⟨cfg_E (a :: L') (bumpHead (bumpHead R)), rule_C_add_two L' R a, Or.inl
          ⟨.E, a :: L', bumpHead (bumpHead R), rfl⟩⟩
  | D =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_D_nil L, Or.inl ⟨.C, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_BR (0 :: bumpHead L) R', rule_D_zero L R', Or.inl ⟨.BR, 0 :: bumpHead L, R', rfl⟩⟩
    · exact ⟨_, rule_D_peel_all_step 0 d L R', Or.inl ⟨.D, _, _, rfl⟩⟩
  | E =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_B [0] R, rule_E_nil R, Or.inl ⟨.B, [0], R, rfl⟩⟩
    · exact ⟨cfg_D L' (0 :: R), rule_E_zero L' R, Or.inl ⟨.D, L', 0 :: R, rfl⟩⟩
    · exact ⟨cfg_C (bumpHead L') (0 :: R), rule_E_one L' R, Or.inl ⟨.C, bumpHead L', 0 :: R, rfl⟩⟩
    · exact ⟨cfg_E (a :: L') (0 :: R), rule_E_add_two L' R a, Or.inl ⟨.E, a :: L', 0 :: R, rfl⟩⟩
  | BR =>
    rcases R with _ | ⟨_ | _ | _ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_B_nil L, Or.inl ⟨.C, bumpHead L, [], rfl⟩⟩
    · exact ⟨cfg_E (bumpHead L) R', rule_BR_zero L R', Or.inl ⟨.E, bumpHead L, R', rfl⟩⟩
    · obtain ⟨hstep, hnone⟩ := rule_BR_one L R'
      exact ⟨cfg_Halt_BR L R', hstep, Or.inr hnone⟩
    · exact
        ⟨cfg_B (bumpHead (bumpHead (bumpHead L))) R', rule_BR_two L R', Or.inl
          ⟨.B, bumpHead (bumpHead (bumpHead L)), R', rfl⟩⟩
    · exact
        ⟨cfg_BR (bumpHead (bumpHead (bumpHead L))) (d :: R'), rule_BR_add_three L R' d, Or.inl
          ⟨.BR, bumpHead (bumpHead (bumpHead L)), d :: R', rfl⟩⟩

-- ============================================================================
-- Section 8B: Multi-Step Stride Contractions & Step-Closed Invariant (`ValidStack67`)
-- ============================================================================

/-- Multi-step mod-3 stride peel contraction in `cfg_BR`:
 `cfg_BR L ((d + 3 * k) :: R) ⊢* cfg_BR (bumpHeadN (3 * k) L) (d :: R)`. -/
private theorem rule_BR_mod3_all (k d : ℕ) (L R : List ℕ) :
    (cfg_BR L ((d + 3 * k) :: R)) [target_tm]⊢*
    (cfg_BR (bumpHeadN (3 * k) L) (d :: R)) := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : d + 3 * (k + 1) = (d + 3 * k) + 3 := by omega
    have h_mul : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
    rw [h_split, h_mul]
    simp only [bumpHeadN]
    exact stepStar_trans
      (stepPlus_stepStar (rule_BR_add_three L R (d + 3 * k)))
      (ih (bumpHead (bumpHead (bumpHead L))))

/-- Multi-step mod-2 stride drain contraction in `cfg_E`:
 `cfg_E ((a + 2 * k) :: L) R ⊢* cfg_E (a :: L) (0^k ++ R)`. -/
private theorem rule_E_mod2_all (k a : ℕ) (L R : List ℕ) :
    (cfg_E ((a + 2 * k) :: L) R) [target_tm]⊢*
    (cfg_E (a :: L) (List.replicate k 0 ++ R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : a + 2 * (k + 1) = (a + 2 * k) + 2 := by omega
    rw [h_split]
    refine stepStar_trans (stepPlus_stepStar (rule_E_add_two L R (a + 2 * k))) ?_
    have h_rep : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [← h_rep]
    exact ih (0 :: R)

/-- Step-closed stack invariant (`ValidStack67`):
 - In `A`, `L = [] ∧ R ≠ []` always holds (since `rule_C_nil` is the sole entry to `A`),
 eliminating the vacuous boundary rule `rule_A_nil : cfg_A L []`!
 - In `B` and `BR`, `L ≠ []` always holds. -/
private def ValidStack67 : StackMode → List ℕ → List ℕ → Prop
  | .A, L, R => L = [] ∧ R ≠ []
  | .B, L, _ => L ≠ []
  | .BR, L, _ => L ≠ []
  | .C, _, _ => True
  | .D, _, _ => True
  | .E, _, _ => True

/-- Initial entry `cfg_B [0] []` satisfies `ValidStack67`. -/
private theorem init_reaches_validStack67 : ValidStack67 .B [0] [] :=
  List.cons_ne_nil _ _

/-- In any reachable `ValidStack67` configuration in `A`, `R ≠ []` holds
 (so `rule_A_nil : cfg_A L []` is unreachable). -/
private theorem no_A_nil_in_valid67 {L R : List ℕ} (hv : ValidStack67 .A L R) : R ≠ [] :=
  hv.2

/-- `ValidStack67` is closed under the macro-transition rules of `target_tm`. -/
private theorem validStack67_step_closed (m : StackMode) (L R : List ℕ) (hv : ValidStack67 m L R) :
    ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ m' L' R', cfg' = evalStackCfg1 m' L' R' ∧ ValidStack67 m' L' R') ∨
       (step target_tm cfg').isNone) := by
  cases m with
  | A =>
    rcases R with _ | ⟨d, R'⟩
    · exact False.elim (hv.2 rfl)
    · exact ⟨cfg_BR (bumpHead L) (d :: R'), rule_A_cons L R' d,
        Or.inl ⟨.BR, bumpHead L, d :: R', rfl, bumpHead_ne_nil L⟩⟩
  | B =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_B_nil L, Or.inl ⟨.C, bumpHead L, [], rfl, trivial⟩⟩
    · exact ⟨cfg_BR (0 :: bumpHead L) R', rule_B_zero L R',
        Or.inl ⟨.BR, 0 :: bumpHead L, R', rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_D (bumpHead L) (d :: R'), rule_B_succ L R' d,
        Or.inl ⟨.D, bumpHead L, d :: R', rfl, trivial⟩⟩
  | C =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_A [] (bumpHead R), rule_C_nil R,
        Or.inl ⟨.A, [], bumpHead R, rfl, rfl, bumpHead_ne_nil R⟩⟩
    · exact ⟨cfg_D L' (bumpHead (bumpHead R)), rule_C_zero L' R,
        Or.inl ⟨.D, L', bumpHead (bumpHead R), rfl, trivial⟩⟩
    · exact ⟨cfg_C (bumpHead L') (bumpHead (bumpHead R)), rule_C_one L' R,
        Or.inl ⟨.C, bumpHead L', bumpHead (bumpHead R), rfl, trivial⟩⟩
    · exact ⟨cfg_E (a :: L') (bumpHead (bumpHead R)), rule_C_add_two L' R a,
        Or.inl ⟨.E, a :: L', bumpHead (bumpHead R), rfl, trivial⟩⟩
  | D =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_D_nil L, Or.inl ⟨.C, bumpHead L, [], rfl, trivial⟩⟩
    · exact ⟨cfg_BR (0 :: bumpHead L) R', rule_D_zero L R',
        Or.inl ⟨.BR, 0 :: bumpHead L, R', rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_D (bumpHead L) (d :: R'), rule_D_succ L R' d,
        Or.inl ⟨.D, bumpHead L, d :: R', rfl, trivial⟩⟩
  | E =>
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact ⟨cfg_B [0] R, rule_E_nil R, Or.inl ⟨.B, [0], R, rfl, List.cons_ne_nil _ _⟩⟩
    · exact ⟨cfg_D L' (0 :: R), rule_E_zero L' R, Or.inl ⟨.D, L', 0 :: R, rfl, trivial⟩⟩
    · exact ⟨cfg_C (bumpHead L') (0 :: R), rule_E_one L' R,
        Or.inl ⟨.C, bumpHead L', 0 :: R, rfl, trivial⟩⟩
    · exact ⟨cfg_E (a :: L') (0 :: R), rule_E_add_two L' R a,
        Or.inl ⟨.E, a :: L', 0 :: R, rfl, trivial⟩⟩
  | BR =>
    rcases R with _ | ⟨_ | _ | _ | d, R'⟩
    · exact ⟨cfg_C (bumpHead L) [], rule_B_nil L, Or.inl ⟨.C, bumpHead L, [], rfl, trivial⟩⟩
    · exact ⟨cfg_E (bumpHead L) R', rule_BR_zero L R',
        Or.inl ⟨.E, bumpHead L, R', rfl, trivial⟩⟩
    · obtain ⟨hstep, hnone⟩ := rule_BR_one L R'
      exact ⟨cfg_Halt_BR L R', hstep, Or.inr hnone⟩
    · exact ⟨cfg_B (bumpHead (bumpHead (bumpHead L))) R', rule_BR_two L R',
        Or.inl ⟨.B, bumpHead (bumpHead (bumpHead L)), R', rfl, bumpHead_ne_nil _⟩⟩
    · exact ⟨cfg_BR (bumpHead (bumpHead (bumpHead L))) (d :: R'), rule_BR_add_three L R' d,
        Or.inl ⟨.BR, bumpHead (bumpHead (bumpHead L)), d :: R', rfl, bumpHead_ne_nil _⟩⟩

/-- Mode `A` is 100% halt-free on all `(L, R)`. -/
private theorem mode_A_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_A L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨d, R'⟩
  · exact ⟨.B, bumpHead L, [], rule_A_nil L⟩
  · exact ⟨.BR, bumpHead L, d :: R', rule_A_cons L R' d⟩

/-- Mode `B` is 100% halt-free on all `(L, R)`. -/
private theorem mode_B_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | d, R'⟩
  · exact ⟨.C, bumpHead L, [], rule_B_nil L⟩
  · exact ⟨.BR, 0 :: bumpHead L, R', rule_B_zero L R'⟩
  · exact ⟨.D, bumpHead L, d :: R', rule_B_succ L R' d⟩

/-- Mode `C` is 100% halt-free on all `(L, R)`. -/
private theorem mode_C_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_C L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact ⟨.A, [], bumpHead R, rule_C_nil R⟩
  · exact ⟨.D, L', bumpHead (bumpHead R), rule_C_zero L' R⟩
  · exact ⟨.C, bumpHead L', bumpHead (bumpHead R), rule_C_one L' R⟩
  · exact ⟨.E, a :: L', bumpHead (bumpHead R), rule_C_add_two L' R a⟩

/-- Mode `D` is 100% halt-free on all `(L, R)`. -/
private theorem mode_D_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_D L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | d, R'⟩
  · exact ⟨.C, bumpHead L, [], rule_D_nil L⟩
  · exact ⟨.BR, 0 :: bumpHead L, R', rule_D_zero L R'⟩
  · exact ⟨.D, bumpHead L, d :: R', rule_D_succ L R' d⟩

/-- Mode `E` is 100% halt-free on all `(L, R)`. -/
private theorem mode_E_nonhalting (L R : List ℕ) :
    ∃ m' L' R', (cfg_E L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact ⟨.B, [0], R, rule_E_nil R⟩
  · exact ⟨.D, L', 0 :: R, rule_E_zero L' R⟩
  · exact ⟨.C, bumpHead L', 0 :: R, rule_E_one L' R⟩
  · exact ⟨.E, a :: L', 0 :: R, rule_E_add_two L' R a⟩

/-- Safe right-stack guard for Mode `BR`: the top digit of `R` is not `1`. -/
private def SafeBR67 (R : List ℕ) : Prop := ∀ R', R ≠ 1 :: R'

/-- Mode `BR` is halt-free whenever `SafeBR67 R` holds. -/
private theorem mode_BR_safe_nonhalting (L R : List ℕ) (hsafe : SafeBR67 R) :
    ∃ m' L' R', (cfg_BR L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R' := by
  rcases R with _ | ⟨_ | _ | _ | d, R'⟩
  · exact ⟨.C, bumpHead L, [], rule_B_nil L⟩
  · exact ⟨.E, bumpHead L, R', rule_BR_zero L R'⟩
  · exact False.elim (hsafe R' rfl)
  · exact ⟨.B, bumpHead (bumpHead (bumpHead L)), R', rule_BR_two L R'⟩
  · exact ⟨.BR, bumpHead (bumpHead (bumpHead L)), d :: R', rule_BR_add_three L R' d⟩

/-- 2-step turnaround composition at `L = []` in Mode `C`:
 `cfg_C [] (d :: R') ⊢⁺ cfg_BR [0] ((d + 1) :: R')`. -/
private theorem turnaround_C_nil_A (d : ℕ) (R' : List ℕ) :
    (cfg_C [] (d :: R')) [target_tm]⊢⁺ cfg_BR [0] ((d + 1) :: R') :=
  stepPlus_trans (rule_C_nil (d :: R')) (rule_A_cons [] R' (d + 1))

/-- 2-step turnaround composition at `L = [], R = []` in Mode `E`:
 `cfg_E [] [] ⊢⁺ cfg_C [1] []`. -/
private theorem turnaround_E_nil_B_nil :
    (cfg_E [] []) [target_tm]⊢⁺ cfg_C [1] [] :=
  stepPlus_trans (rule_E_nil []) (rule_B_nil [0])

/-- Explicit 2-step preimage halting from Mode `B` on `R = 0 :: 1 :: R'`:
 `cfg_B L (0 :: 1 :: R')` steps to `cfg_BR (0 :: bumpHead L) (1 :: R')` and halts. -/
private theorem preimage_B_zero_one_halts (L R' : List ℕ) :
    ∃ cfg', ((cfg_B L (0 :: 1 :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_BR_one (0 :: bumpHead L) R'
  exact ⟨cfg_Halt_BR (0 :: bumpHead L) R',
    stepPlus_trans (rule_B_zero L (1 :: R')) hstep, hnone⟩

/-- Explicit 2-step preimage halting from Mode `D` on `R = 0 :: 1 :: R'`:
 `cfg_D L (0 :: 1 :: R')` steps to `cfg_BR (0 :: bumpHead L) (1 :: R')` and halts. -/
private theorem preimage_D_zero_one_halts (L R' : List ℕ) :
    ∃ cfg', ((cfg_D L (0 :: 1 :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_BR_one (0 :: bumpHead L) R'
  exact ⟨cfg_Halt_BR (0 :: bumpHead L) R',
    stepPlus_trans (rule_D_zero L (1 :: R')) hstep, hnone⟩

/-- Explicit 2-step preimage halting from Mode `A` on `R = 1 :: R'`:
 `cfg_A L (1 :: R')` steps to `cfg_BR (bumpHead L) (1 :: R')` and halts. -/
private theorem preimage_A_one_halts (L R' : List ℕ) :
    ∃ cfg', ((cfg_A L (1 :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  obtain ⟨hstep, hnone⟩ := rule_BR_one (bumpHead L) R'
  exact ⟨cfg_Halt_BR (bumpHead L) R',
    stepPlus_trans (rule_A_cons L R' 1) hstep, hnone⟩

/-- Constructive counterexample showing that `ValidStack67` alone does not prevent halting in `BR`:
 `evalStackCfg1 .BR [0] [1]` satisfies `ValidStack67 .BR [0] [1]` and halts. -/
private theorem counterexample_validStack67_BR_one_halts :
    ValidStack67 .BR [0] [1] ∧
    ∃ cfg', ((evalStackCfg1 .BR [0] [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, cfg_Halt_BR [0] [], ?_⟩
  exact rule_BR_one [0] []

/-- Constructive counterexample showing that `ValidStack67` alone does not prevent halting in `B`:
 `evalStackCfg1 .B [0] [0, 1]` satisfies `ValidStack67 .B [0] [0, 1]` and halts. -/
private theorem counterexample_validStack67_B_zero_one_halts :
    ValidStack67 .B [0] [0, 1] ∧
    ∃ cfg', ((evalStackCfg1 .B [0] [0, 1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone :=
  ⟨List.cons_ne_nil _ _, preimage_B_zero_one_halts [0] []⟩

-- ============================================================================
-- Section 9: Top-Level Audit Theorems
-- ============================================================================

private theorem audit_encLeft_head (a : ℕ) (L : List ℕ) : (encLeft1 (a :: L)).head = 1 := by
  rw [encLeft_cons]; simp [list_pow_succ]
private theorem audit_encRight_head (d : ℕ) (R : List ℕ) : (encRight1 (d :: R)).head = 1 := by
  rw [encRight_cons]; simp [list_pow_succ]
private theorem audit_block_encoding :
    ∃ strideL offsetL sepL strideR offsetR sepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧
      (∀ a L,
        encLeft1 (a :: L) = (encLeft1 L <+ (([0] : List (Fin 2)) ^ sepL)) <+
          (([1] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d R,
        encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([0] : List (Fin 2)) ^ sepR) +> encRight1 R)) := by
  refine
    ⟨1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a L; simp
  · intro d R; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List ℕ, encLeft1 L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨_ | a, _ | ⟨b, L'⟩⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
    simp [encLeft1, list_pow_succ] at h1
  · have h1 := congrArg (fun s => s.tail.tail.head) h
    simp [encLeft1, list_pow_succ] at h1
  · have h_split : a + 1 + 1 = 2 + a := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encLeft_cons (a + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1
  · have h_split : a + 1 + 1 = 2 + a := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encLeft_cons (a + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List ℕ, encRight1 R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨_ | d, _ | ⟨e, R'⟩⟩
  · have h1 := congrArg ListBlank.head h
    simp at h1
  · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
    simp [encRight1, list_pow_succ] at h1
  · have h1 := congrArg (fun s => s.tail.tail.head) h
    simp [encRight1, list_pow_succ] at h1
  · have h_split : d + 1 + 1 = 2 + d := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encRight_cons (d + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1
  · have h_split : d + 1 + 1 = 2 + d := by omega
    have h1 := congrArg (fun s => s.tail.head) h
    rw [encRight_cons (d + 1), h_split, list_pow_add, listblank_append_right_assoc] at h1
    simp [list_pow_succ] at h1

private theorem audit_modes_finite :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.A, .B, .C, .D, .E, .BR], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | A => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | B => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | C => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | D => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | E => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩


-- ============================================================================
-- Pair-Stack (`List (ℕ × ℕ)`) Lift of 1-Digit Stack System (`maxSep = 1`)
-- ============================================================================

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.E, [0], [0, 3], ?_, by simp, ⟨3, by simp⟩⟩
  dsimp only [evalStackCfg1]
  unfold init cfg_E
  rw [encLeft_cons 0 [], encLeft_nil, encRight_cons 0 [3], encRight_cons 3 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 33

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f
          R))) ∨
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z ::
          R))) :=
  Or.inl ⟨.E, .D, 0, id, fun R => 0 :: R,
    fun s => by simp, fun z L R => rule_E_zero (z :: L) R⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨ rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

-- ============================================================================
-- Section 10: Anti-Cheat & Non-Vacuity Witnesses
-- ============================================================================

private theorem audit_stack_nonempty : ∃ cfg, IsInStackSystem1 cfg :=
  ⟨cfg_B [0] [], .B, [0], [], rfl⟩

private theorem audit_init_neq_cfg0 : (init ([] : List (Fin 2))) ≠ cfg_B [0] [] := by
  intro h
  have hq : (init ([] : List (Fin 2))).q = (cfg_B [0] []).q :=
    congrArg Cfg.q h
  revert hq; decide

end BusyBeaver.M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB
