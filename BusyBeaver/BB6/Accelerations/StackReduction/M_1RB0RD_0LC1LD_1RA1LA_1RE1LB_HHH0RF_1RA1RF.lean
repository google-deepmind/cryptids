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
# Busy Beaver Holdout `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`.

In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 4-mode (`BR`, `FL`,
`AR`, `FL_0`) single-zero-separated `1`-run digit-stack system in 2 raw steps with a non-empty
left-stack structural invariant.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 1 Dir.right)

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


open BusyBeaver.PairStack Counter

private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
@[simp] private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
@[simp] private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0) := rfl

private theorem encLeft_zero (L : List ℕ) :
    encLeft1 (0 :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft1 L := rfl
private theorem encLeft_succ (a : ℕ) (L : List ℕ) :
    encLeft1 ((a + 1) :: L) = (1 : Fin 2) >> encLeft1 (a :: L) := rfl
private theorem encRight_zero (R : List ℕ) :
    encRight1 (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight1 R := rfl
private theorem encRight_succ (d : ℕ) (R : List ℕ) :
    encRight1 ((d + 1) :: R) = (1 : Fin 2) >> encRight1 (d :: R) := rfl

private def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

private theorem encLeft_bump (L : List ℕ) :
    encLeft1 (bumpHead L) = (1 : Fin 2) >> encLeft1 L := by
  cases L with
  | nil => simp [bumpHead, encLeft1]
  | cons b L' => rfl

private theorem encRight_bump (R : List ℕ) :
    encRight1 (bumpHead R) = (1 : Fin 2) >> encRight1 R := by
  cases R with
  | nil => simp [bumpHead, encRight1]
  | cons d R' => rfl

local macro "prep" : tactic => `(tactic| (
  simp only [encLeft_nil, encLeft_zero, encLeft_succ, encLeft_bump,
    encRight_nil, encRight_zero, encRight_succ, encRight_bump,
    zero_cons_default, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]))
local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail, multiStep_zero]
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
  prep
  iterate $n step
  finish))

private def cfg_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (encRight1 R)

private def cfg_FL (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) <{{F}} (encRight1 R)

private def cfg_AR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{A}}> (encRight1 R)

private inductive StackMode
  | BR
  | FL
  | AR
  | FL_0
  deriving DecidableEq

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => cfg_BR L R
  | .FL, L, R => cfg_FL L R
  | .AR, L, R => cfg_AR L R
  | .FL_0, L, R => cfg_FL (0 :: L) R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R





private def cfg_Halt (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, [1, 0] +> encLeft1 L, default⟩⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.AR, [2, 0], [1], ?_, by decide, ⟨2, by decide, by decide⟩⟩
  change (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_AR [2, 0] [1]
  rw [init_nil]
  unfold cfg_AR
  rw [encLeft_cons 2 [0], encLeft_cons 0 [], encLeft_nil, encRight_cons 1 [], encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  execute 21

-- Mode BR Rules (13 Rules)

private theorem rule_BR_nil_nil :
    (cfg_BR [] []) [target_tm]⊢⁺ (cfg_AR [0] []) := by
  unfold cfg_BR cfg_AR; execute 2

private theorem rule_BR_zero_nil (L : List ℕ) :
    (cfg_BR (0 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [0]) := by
  unfold cfg_BR; execute 3

private theorem rule_BR_one_nil (L : List ℕ) :
    (cfg_BR (1 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) [0]) := by
  unfold cfg_BR; execute 7

private theorem rule_BR_add_two_nil (L : List ℕ) (a : ℕ) :
    (cfg_BR ((a + 2) :: L) []) [target_tm]⊢⁺ (cfg_AR (a :: L) [1]) := by
  unfold cfg_BR cfg_AR; execute 2

private theorem rule_BR_nil_zero (R : List ℕ) :
    (cfg_BR [] (0 :: R)) [target_tm]⊢⁺ (cfg_AR [0, 0] R) := by
  unfold cfg_BR cfg_AR; execute 4

private theorem rule_BR_nil_one (R : List ℕ) :
    (cfg_BR [] (1 :: R)) [target_tm]⊢⁺ (cfg_AR [1, 0] R) := by
  unfold cfg_BR cfg_AR; execute 5

private theorem rule_BR_nil_add_two (R : List ℕ) (d : ℕ) :
    (cfg_BR [] ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_FL [0, 0] (d :: R)) := by
  unfold cfg_BR cfg_FL; execute 3

private theorem rule_BR_zero_only_cons (R : List ℕ) (d : ℕ) :
    (cfg_BR [0] (d :: R)) [target_tm]⊢⁺ (cfg_BR [1] ((d + 1) :: R)) := by
  cases d <;> (unfold cfg_BR; execute 5)

private theorem rule_BR_zero_zero_cons (L R : List ℕ) (d : ℕ) :
    (cfg_BR (0 :: 0 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (0 :: (d + 1) :: R)) := by
  cases d <;> (unfold cfg_BR; execute 5)

private theorem rule_BR_zero_one_cons (L R : List ℕ) (d : ℕ) :
    (cfg_BR (0 :: 1 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (0 :: (d + 1) ::
      R)) := by
  cases d <;> (unfold cfg_BR; execute 9)

private theorem rule_BR_zero_add_two_cons (L R : List ℕ) (a d : ℕ) :
    (cfg_BR (0 :: (a + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_AR (a :: L) (1 :: (d + 1) :: R)) := by
  cases d <;> (unfold cfg_BR cfg_AR; execute 4)

private theorem rule_BR_one_cons (L R : List ℕ) (d : ℕ) :
    (cfg_BR (1 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_FL (0 :: bumpHead L) (d :: R)) := by
  cases d <;> (unfold cfg_BR cfg_FL; execute 5)

private theorem rule_BR_add_two_cons (L R : List ℕ) (a d : ℕ) :
    (cfg_BR ((a + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_BR (a :: L) ((d + 2) :: R)) := by
  cases d <;> (unfold cfg_BR; execute 2)

-- Mode FL Rules (4 Rules)

private theorem rule_FL_nil (R : List ℕ) :
    (cfg_FL [] R) [target_tm]⊢⁺ (cfg_AR [0] R) := by
  unfold cfg_FL cfg_AR; execute 1

private theorem rule_FL_cons_nil (L : List ℕ) (a : ℕ) :
    (cfg_FL (a :: L) []) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) []) := by
  cases a <;> (unfold cfg_FL cfg_AR; execute 2)

private theorem rule_FL_cons_zero (L R : List ℕ) (a : ℕ) :
    (cfg_FL (a :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_AR ((a + 2) :: L) R) := by
  cases a <;> (unfold cfg_FL cfg_AR; execute 3)

private theorem rule_FL_cons_succ (L R : List ℕ) (a d : ℕ) :
    (cfg_FL (a :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_FL ((a + 1) :: L) (d :: R)) := by
  cases a <;> (unfold cfg_FL; execute 1)

-- Mode AR Rules (9 Rules)

private theorem rule_AR_nil (L : List ℕ) :
    (cfg_AR L []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) []) := by
  unfold cfg_AR cfg_BR; execute 1

private theorem rule_AR_zero_nil (L : List ℕ) :
    ((cfg_AR L [0]) [target_tm]⊢⁺ (cfg_Halt L)) ∧
      (step target_tm (cfg_Halt L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_AR cfg_Halt
  simp only [listblank_append_cons, listblank_append_nil]
  execute 2

private theorem rule_AR_zero_zero (L R : List ℕ) :
    (cfg_AR L (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: 0 :: L) R) := by
  unfold cfg_AR; execute 4

private theorem rule_AR_zero_one (L R : List ℕ) :
    (cfg_AR L (0 :: 1 :: R)) [target_tm]⊢⁺ (cfg_AR (1 :: 0 :: L) R) := by
  unfold cfg_AR; execute 5

private theorem rule_AR_zero_add_two (L R : List ℕ) (d : ℕ) :
    (cfg_AR L (0 :: (d + 2) :: R)) [target_tm]⊢⁺ (cfg_FL (0 :: 0 :: L) (d :: R)) := by
  unfold cfg_AR cfg_FL; execute 3

private theorem rule_AR_nil_succ (R : List ℕ) (d : ℕ) :
    (cfg_AR [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR [1] (d :: R)) := by
  cases d <;> (unfold cfg_AR cfg_BR; execute 5)

private theorem rule_AR_zero_succ (L R : List ℕ) (d : ℕ) :
    (cfg_AR (0 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (0 :: d :: R)) := by
  cases d <;> (unfold cfg_AR cfg_BR; execute 5)

private theorem rule_AR_one_succ (L R : List ℕ) (d : ℕ) :
    (cfg_AR (1 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (0 :: d :: R)) :=
      by
  cases d <;> (unfold cfg_AR cfg_BR; execute 9)

private theorem rule_AR_add_two_succ (L R : List ℕ) (a d : ℕ) :
    (cfg_AR ((a + 2) :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_AR (a :: L) (1 :: d :: R)) := by
  cases d <;> (unfold cfg_AR; execute 4)

/-- Multi-step transfer in `cfg_FL`:
 `cfg_FL (a :: L) ((d + k) :: R) ⊢* cfg_FL ((a + k) :: L) (d :: R)`. -/
private theorem rule_FL_transfer_all (L R : List ℕ) (a d k : ℕ) :
    (cfg_FL (a :: L) ((d + k) :: R)) [target_tm]⊢*
    (cfg_FL ((a + k) :: L) (d :: R)) := by
  induction k generalizing a d with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_add : d + (k + 1) = (d + 1) + k := by omega
    rw [h_add]
    have h1 := ih a (d + 1)
    have h2 := stepPlus_stepStar (rule_FL_cons_succ L R (a + k) d)
    have h_add2 : a + k + 1 = a + (k + 1) := by omega
    rw [h_add2] at h2
    exact stepStar_trans h1 h2

/-- Multi-step `BR` stride-2 transfer contraction (`rule_BR_add_two_cons` applied
 `k` times, moving `2k` units from the left head to the right head):
 `cfg_BR ((2k + a) :: L) (d :: R) ⊢* cfg_BR (a :: L) ((d + 2k) :: R)`. -/
private theorem rule_BR_add_two_all (L R : List ℕ) (a d k : ℕ) :
    (cfg_BR ((2 * k + a) :: L) (d :: R)) [target_tm]⊢*
    (cfg_BR (a :: L) ((d + 2 * k) :: R)) := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_eq : 2 * (k + 1) + a = 2 * k + a + 2 := by omega
    have h_eq2 : d + 2 + 2 * k = d + 2 * (k + 1) := by omega
    rw [h_eq]
    refine stepStar_trans (stepPlus_stepStar (rule_BR_add_two_cons L R (2 * k + a) d)) ?_
    rw [← h_eq2]
    exact ih (d + 2)

/-- Multi-block `0`-pair shift contraction in `cfg_AR` (`rule_AR_zero_zero` applied
 `k` times): `cfg_AR L (0^(2k) ++ R) ⊢* cfg_AR (0^(2k) ++ L) R`. -/
private theorem rule_AR_zero_pairs_all (L R : List ℕ) (k : ℕ) :
    (cfg_AR L (List.replicate (2 * k) 0 ++ R)) [target_tm]⊢*
    (cfg_AR (List.replicate (2 * k) 0 ++ L) R) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_eq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h_eq, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    refine stepStar_trans (stepPlus_stepStar (rule_AR_zero_zero L (List.replicate (2 * k) 0 ++ R)))
      ?_
    refine stepStar_trans (ih (0 :: 0 :: L)) ?_
    have h_rep : List.replicate (2 * k) 0 ++ (0 :: 0 :: L) = List.replicate (2 * k + 1 + 1) 0 ++ L
      := by
      simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
    rw [h_rep]
    exact ⟨0, rfl⟩

/-- Full right-head drain in `cfg_FL`:
 `cfg_FL (a :: L) (d :: R) ⊢⁺ cfg_AR ((a + d + 2) :: L) R`. -/
private theorem rule_FL_drain_cons (L R : List ℕ) (a d : ℕ) :
    (cfg_FL (a :: L) (d :: R)) [target_tm]⊢⁺
    (cfg_AR ((a + d + 2) :: L) R) := by
  have hd : d = 0 + d := by omega
  rw [hd]
  refine stepStar_stepPlus_stepPlus (rule_FL_transfer_all L R a 0 d) ?_
  have h1 := rule_FL_cons_zero L R (a + d)
  have ha : a + d + 2 = a + (0 + d) + 2 := by omega
  rwa [← ha]

/-- Complete 2nd-order stack cryptid closure theorem (`stack_system_closed`). -/
private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨m, L, R, rfl⟩ := h
  cases m with
  | BR =>
    rcases R with _ | ⟨d, R'⟩
    · rcases L with _ | ⟨_ | _ | a, L'⟩
      · exact ⟨cfg_AR [0] [], rule_BR_nil_nil, Or.inl ⟨.AR, [0], [], rfl⟩⟩
      · exact ⟨cfg_BR (bumpHead L') [0], rule_BR_zero_nil L', Or.inl ⟨.BR, bumpHead L', [0], rfl⟩⟩
      · exact
          ⟨cfg_BR (bumpHead (bumpHead L')) [0], rule_BR_one_nil L', Or.inl
            ⟨.BR, bumpHead (bumpHead L'), [0], rfl⟩⟩
      · exact ⟨cfg_AR (a :: L') [1], rule_BR_add_two_nil L' a, Or.inl ⟨.AR, a :: L', [1], rfl⟩⟩
    · rcases L with _ | ⟨_ | _ | a, L'⟩
      · rcases d with _ | _ | d'
        · exact ⟨cfg_AR [0, 0] R', rule_BR_nil_zero R', Or.inl ⟨.AR, [0, 0], R', rfl⟩⟩
        · exact ⟨cfg_AR [1, 0] R', rule_BR_nil_one R', Or.inl ⟨.AR, [1, 0], R', rfl⟩⟩
        · exact
            ⟨cfg_FL [0, 0] (d' :: R'), rule_BR_nil_add_two R' d', Or.inl
              ⟨.FL, [0, 0], d' :: R', rfl⟩⟩
      · rcases L' with _ | ⟨_ | _ | a1, L''⟩
        · exact
            ⟨cfg_BR [1] ((d + 1) :: R'), rule_BR_zero_only_cons R' d, Or.inl
              ⟨.BR, [1], (d + 1) :: R', rfl⟩⟩
        · exact
            ⟨cfg_BR (bumpHead L'') (0 :: (d + 1) :: R'), rule_BR_zero_zero_cons L'' R' d, Or.inl
              ⟨.BR, bumpHead L'', 0 :: (d + 1) :: R', rfl⟩⟩
        · exact
            ⟨cfg_BR (bumpHead (bumpHead L'')) (0 :: (d + 1) :: R'), rule_BR_zero_one_cons L'' R' d,
              Or.inl ⟨.BR, bumpHead (bumpHead L''), 0 :: (d + 1) :: R', rfl⟩⟩
        · exact
            ⟨cfg_AR (a1 :: L'') (1 :: (d + 1) :: R'), rule_BR_zero_add_two_cons L'' R' a1 d, Or.inl
              ⟨.AR, a1 :: L'', 1 :: (d + 1) :: R', rfl⟩⟩
      · exact
          ⟨cfg_FL (0 :: bumpHead L') (d :: R'), rule_BR_one_cons L' R' d, Or.inl
            ⟨.FL, 0 :: bumpHead L', d :: R', rfl⟩⟩
      · exact
          ⟨cfg_BR (a :: L') ((d + 2) :: R'), rule_BR_add_two_cons L' R' a d, Or.inl
            ⟨.BR, a :: L', (d + 2) :: R', rfl⟩⟩
  | FL =>
    rcases L with _ | ⟨a, L'⟩
    · exact ⟨cfg_AR [0] R, rule_FL_nil R, Or.inl ⟨.AR, [0], R, rfl⟩⟩
    · rcases R with _ | ⟨d, R'⟩
      · exact
          ⟨cfg_AR ((a + 1) :: L') [], rule_FL_cons_nil L' a, Or.inl ⟨.AR, (a + 1) :: L', [], rfl⟩⟩
      · exact
          ⟨cfg_AR ((a + d + 2) :: L') R', rule_FL_drain_cons L' R' a d, Or.inl
            ⟨.AR, (a + d + 2) :: L', R', rfl⟩⟩
  | AR =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_BR (bumpHead L) [], rule_AR_nil L, Or.inl ⟨.BR, bumpHead L, [], rfl⟩⟩
    · rcases R' with _ | ⟨_ | _ | d1, R''⟩
      · obtain ⟨hstep, hnone⟩ := rule_AR_zero_nil L
        exact ⟨cfg_Halt L, hstep, Or.inr hnone⟩
      · exact
          ⟨cfg_AR (0 :: 0 :: L) R'', rule_AR_zero_zero L R'', Or.inl ⟨.AR, 0 :: 0 :: L, R'', rfl⟩⟩
      · exact
          ⟨cfg_AR (1 :: 0 :: L) R'', rule_AR_zero_one L R'', Or.inl ⟨.AR, 1 :: 0 :: L, R'', rfl⟩⟩
      · exact
          ⟨cfg_FL (0 :: 0 :: L) (d1 :: R''), rule_AR_zero_add_two L R'' d1, Or.inl
            ⟨.FL, 0 :: 0 :: L, d1 :: R'', rfl⟩⟩
    · rcases L with _ | ⟨_ | _ | a, L'⟩
      · exact ⟨cfg_BR [1] (d :: R'), rule_AR_nil_succ R' d, Or.inl ⟨.BR, [1], d :: R', rfl⟩⟩
      · exact
          ⟨cfg_BR (bumpHead L') (0 :: d :: R'), rule_AR_zero_succ L' R' d, Or.inl
            ⟨.BR, bumpHead L', 0 :: d :: R', rfl⟩⟩
      · exact
          ⟨cfg_BR (bumpHead (bumpHead L')) (0 :: d :: R'), rule_AR_one_succ L' R' d, Or.inl
            ⟨.BR, bumpHead (bumpHead L'), 0 :: d :: R', rfl⟩⟩
      · exact
          ⟨cfg_AR (a :: L') (1 :: d :: R'), rule_AR_add_two_succ L' R' a d, Or.inl
            ⟨.AR, a :: L', 1 :: d :: R', rfl⟩⟩
  | FL_0 =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨cfg_AR ((0 + 1) :: L) [], rule_FL_cons_nil L 0, Or.inl ⟨.AR, (0 + 1) :: L, [], rfl⟩⟩
    · exact
        ⟨cfg_AR ((0 + 2) :: L) R', rule_FL_cons_zero L R' 0, Or.inl ⟨.AR, (0 + 2) :: L, R', rfl⟩⟩
    · exact
        ⟨cfg_FL ((0 + 1) :: L) (d :: R'), rule_FL_cons_succ L R' 0 d, Or.inl
          ⟨.FL, (0 + 1) :: L, d :: R', rfl⟩⟩

/-- Structural non-empty left stack invariant for this machine:
 `L ≠ []` across all three stack modes (`BR, FL, AR`). -/
private def ValidStack41 : StackMode → List ℕ → List ℕ → Prop
  | _, L, _ => L ≠ []

private theorem validStack41_init : ValidStack41 .BR [0] [] := by
  simp [ValidStack41]

private theorem bumpHead_ne_nil (L : List ℕ) : bumpHead L ≠ [] := by
  cases L <;> simp [bumpHead]

private theorem validStack41_BR_zero_nil (L : List ℕ) :
    ValidStack41 .BR (bumpHead L) [0] :=
  bumpHead_ne_nil L

private theorem validStack41_BR_one_nil (L : List ℕ) :
    ValidStack41 .BR (bumpHead (bumpHead L)) [0] :=
  bumpHead_ne_nil (bumpHead L)

private theorem validStack41_BR_add_two_nil (L : List ℕ) (a : ℕ) :
    ValidStack41 .AR (a :: L) [1] := by
  simp [ValidStack41]

private theorem validStack41_BR_zero_only_cons (R : List ℕ) (d : ℕ) :
    ValidStack41 .BR [1] ((d + 1) :: R) := by
  simp [ValidStack41]

private theorem validStack41_BR_zero_zero_cons (L R : List ℕ) (d : ℕ) :
    ValidStack41 .BR (bumpHead L) (0 :: (d + 1) :: R) :=
  bumpHead_ne_nil L

private theorem validStack41_BR_zero_one_cons (L R : List ℕ) (d : ℕ) :
    ValidStack41 .BR (bumpHead (bumpHead L)) (0 :: (d + 1) :: R) :=
  bumpHead_ne_nil (bumpHead L)

private theorem validStack41_BR_zero_add_two_cons (L R : List ℕ) (a d : ℕ) :
    ValidStack41 .AR (a :: L) (1 :: (d + 1) :: R) := by
  simp [ValidStack41]

private theorem validStack41_BR_one_cons (L R : List ℕ) (d : ℕ) :
    ValidStack41 .FL (0 :: bumpHead L) (d :: R) := by
  simp [ValidStack41]

private theorem validStack41_BR_add_two_cons (L R : List ℕ) (a d : ℕ) :
    ValidStack41 .BR (a :: L) ((d + 2) :: R) := by
  simp [ValidStack41]

private theorem validStack41_FL_cons_nil (L : List ℕ) (a : ℕ) :
    ValidStack41 .AR ((a + 1) :: L) [] := by
  simp [ValidStack41]

private theorem validStack41_FL_cons_zero (L R : List ℕ) (a : ℕ) :
    ValidStack41 .AR ((a + 2) :: L) R := by
  simp [ValidStack41]

private theorem validStack41_FL_cons_succ (L R : List ℕ) (a d : ℕ) :
    ValidStack41 .FL ((a + 1) :: L) (d :: R) := by
  simp [ValidStack41]

private theorem validStack41_AR_nil (L : List ℕ) :
    ValidStack41 .BR (bumpHead L) [] :=
  bumpHead_ne_nil L

private theorem validStack41_AR_zero_zero (L R : List ℕ) :
    ValidStack41 .AR (0 :: 0 :: L) R := by
  simp [ValidStack41]

private theorem validStack41_AR_zero_one (L R : List ℕ) :
    ValidStack41 .AR (1 :: 0 :: L) R := by
  simp [ValidStack41]

private theorem validStack41_AR_zero_add_two (L R : List ℕ) (d : ℕ) :
    ValidStack41 .FL (0 :: 0 :: L) (d :: R) := by
  simp [ValidStack41]

private theorem validStack41_AR_zero_succ (L R : List ℕ) (d : ℕ) :
    ValidStack41 .BR (bumpHead L) (0 :: d :: R) :=
  bumpHead_ne_nil L

private theorem validStack41_AR_one_succ (L R : List ℕ) (d : ℕ) :
    ValidStack41 .BR (bumpHead (bumpHead L)) (0 :: d :: R) :=
  bumpHead_ne_nil (bumpHead L)

private theorem validStack41_AR_add_two_succ (L R : List ℕ) (a d : ℕ) :
    ValidStack41 .AR (a :: L) (1 :: d :: R) := by
  simp [ValidStack41]

/-- Under `ValidStack41`, all six empty-left-stack rules (`rule_BR_nil_nil`,
 `rule_BR_nil_zero`, `rule_BR_nil_one`, `rule_BR_nil_add_two`, `rule_FL_nil`,
 `rule_AR_nil_succ`) are unconditionally dead. -/
private theorem validStack41_no_empty_L {m : StackMode} {L R : List ℕ} (h : ValidStack41 m L R) :
    L ≠ [] :=
  h

/-- Pair-stack (`List (ℕ × ℕ)`) lift of `ValidStack41`. -/
private def ValidStack41Pair (m : StackMode) (L R : List (ℕ × ℕ)) : Prop :=
  ValidStack41 m (L.map Prod.fst) (R.map Prod.fst)

/-- `ValidStack41` is 100% 1-step inductively closed across all 25 non-halting transitions
 of this machine whenever the halting singleton gate `cfg_AR L [0]` is not taken
 (`m = .AR → R ≠ [0]`). -/
private theorem validStack41_closed (m : StackMode) (L R : List ℕ)
    (hv : ValidStack41 m L R) (h_not_ar_zero_only : m = .AR → R ≠ [0]) :
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' := by
  cases m with
  | BR =>
    rcases R with _ | ⟨d, R'⟩
    · rcases L with _ | ⟨_ | _ | a, L'⟩
      · exact False.elim (hv rfl)
      · exact ⟨.BR, bumpHead L', [0], rule_BR_zero_nil L', validStack41_BR_zero_nil L'⟩
      · exact ⟨.BR, bumpHead (bumpHead L'), [0], rule_BR_one_nil L', validStack41_BR_one_nil L'⟩
      · exact ⟨.AR, a :: L', [1], rule_BR_add_two_nil L' a, validStack41_BR_add_two_nil L' a⟩
    · rcases L with _ | ⟨_ | _ | a, L'⟩
      · exact False.elim (hv rfl)
      · rcases L' with _ | ⟨_ | _ | a1, L''⟩
        · exact
            ⟨.BR, [1], (d + 1) :: R', rule_BR_zero_only_cons R' d,
              validStack41_BR_zero_only_cons R' d⟩
        · exact
            ⟨.BR, bumpHead L'', 0 :: (d + 1) :: R', rule_BR_zero_zero_cons L'' R' d,
              validStack41_BR_zero_zero_cons L'' R' d⟩
        · exact
            ⟨.BR, bumpHead (bumpHead L''), 0 :: (d + 1) :: R', rule_BR_zero_one_cons L'' R' d,
              validStack41_BR_zero_one_cons L'' R' d⟩
        · exact
            ⟨.AR, a1 :: L'', 1 :: (d + 1) :: R', rule_BR_zero_add_two_cons L'' R' a1 d,
              validStack41_BR_zero_add_two_cons L'' R' a1 d⟩
      · exact
          ⟨.FL, 0 :: bumpHead L', d :: R', rule_BR_one_cons L' R' d,
            validStack41_BR_one_cons L' R' d⟩
      · exact
          ⟨.BR, a :: L', (d + 2) :: R', rule_BR_add_two_cons L' R' a d,
            validStack41_BR_add_two_cons L' R' a d⟩
  | FL =>
    rcases L with _ | ⟨a, L'⟩
    · exact False.elim (hv rfl)
    · rcases R with _ | ⟨_ | d, R'⟩
      · exact ⟨.AR, (a + 1) :: L', [], rule_FL_cons_nil L' a, validStack41_FL_cons_nil L' a⟩
      · exact ⟨.AR, (a + 2) :: L', R', rule_FL_cons_zero L' R' a, validStack41_FL_cons_zero L' R' a⟩
      · exact
          ⟨.FL, (a + 1) :: L', d :: R', rule_FL_cons_succ L' R' a d,
            validStack41_FL_cons_succ L' R' a d⟩
  | AR =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨.BR, bumpHead L, [], rule_AR_nil L, validStack41_AR_nil L⟩
    · rcases R' with _ | ⟨_ | _ | d1, R''⟩
      · exact False.elim (h_not_ar_zero_only rfl rfl)
      · exact ⟨.AR, 0 :: 0 :: L, R'', rule_AR_zero_zero L R'', validStack41_AR_zero_zero L R''⟩
      · exact ⟨.AR, 1 :: 0 :: L, R'', rule_AR_zero_one L R'', validStack41_AR_zero_one L R''⟩
      · exact
          ⟨.FL, 0 :: 0 :: L, d1 :: R'', rule_AR_zero_add_two L R'' d1,
            validStack41_AR_zero_add_two L R'' d1⟩
    · rcases L with _ | ⟨_ | _ | a, L'⟩
      · exact False.elim (hv rfl)
      · exact
          ⟨.BR, bumpHead L', 0 :: d :: R', rule_AR_zero_succ L' R' d,
            validStack41_AR_zero_succ L' R' d⟩
      · exact
          ⟨.BR, bumpHead (bumpHead L'), 0 :: d :: R', rule_AR_one_succ L' R' d,
            validStack41_AR_one_succ L' R' d⟩
      · exact
          ⟨.AR, a :: L', 1 :: d :: R', rule_AR_add_two_succ L' R' a d,
            validStack41_AR_add_two_succ L' R' a d⟩
  | FL_0 =>
    rcases R with _ | ⟨_ | d, R'⟩
    · exact ⟨.AR, (0 + 1) :: L, [], rule_FL_cons_nil L 0, validStack41_FL_cons_nil L 0⟩
    · exact ⟨.AR, (0 + 2) :: L, R', rule_FL_cons_zero L R' 0, validStack41_FL_cons_zero L R' 0⟩
    · exact
        ⟨.FL, (0 + 1) :: L, d :: R', rule_FL_cons_succ L R' 0 d, validStack41_FL_cons_succ L R' 0 d⟩

/-- Constant-locked singleton `[1]` turnaround from `cfg_FL (a :: L) [d]`:
 Draining the singleton right stack `[d]` via `rule_FL_drain_cons` reaches
 `cfg_AR ((a + d + 2) :: L) []`, which steps via `rule_AR_nil` to
 `cfg_BR ((a + d + 3) :: L) []` and immediately re-enters `cfg_AR` via
 `rule_BR_add_two_nil` at the constant singleton `[1]` (`⊢⁺`), bypassing `R = [0]`. -/
private theorem turnaround_FL_singleton_to_AR_one (L : List ℕ) (a d : ℕ) :
    (cfg_FL (a :: L) [d]) [target_tm]⊢⁺ (cfg_AR ((a + d + 1) :: L) [1]) := by
  have h1 := rule_FL_drain_cons L [] a d
  have h2 : (cfg_AR ((a + d + 2) :: L) []) [target_tm]⊢⁺
      (cfg_BR ((a + d + 1 + 2) :: L) []) := by
    have ha : a + d + 2 + 1 = a + d + 1 + 2 := by omega
    simpa [bumpHead, ha] using rule_AR_nil ((a + d + 2) :: L)
  have h3 := rule_BR_add_two_nil L (a + d + 1)
  exact stepPlus_trans (stepPlus_trans h1 h2) h3

/-- Multi-step `AR` stride-2 drain at right-head `1` (`rule_AR_drain_one_all`):
 Because `rule_AR_add_two_succ` at `d = 0` (`1 :: R`) pushes `1 :: 0 :: R`, the leading `1`
 remains pinned at the head of `R` while `2 * k` is drained from the head of `L` (`⊢*`). -/
private theorem rule_AR_drain_one_all (L R : List ℕ) (a k : ℕ) :
    (cfg_AR ((a + 2 * k) :: L) (1 :: R)) [target_tm]⊢*
    (cfg_AR (a :: L) (1 :: (List.replicate k 0 ++ R))) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have ha : a + 2 * (k + 1) = (a + 2 * k) + 2 := by omega
    rw [ha]
    refine stepStar_trans (stepPlus_stepStar (rule_AR_add_two_succ L R (a + 2 * k) 0)) ?_
    refine stepStar_trans (ih (0 :: R)) ?_
    have h_rep : List.replicate k 0 ++ (0 :: R) = List.replicate (k + 1) 0 ++ R := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

/-- Complete `AR` right-head `1` sweep for even left-head `2 * k` (`sweep_AR_one_even`, `⊢⁺`). -/
private theorem sweep_AR_one_even (L R : List ℕ) (k : ℕ) :
    (cfg_AR ((2 * k) :: L) (1 :: R)) [target_tm]⊢⁺
    (cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ R)) := by
  have h1 : (cfg_AR ((2 * k) :: L) (1 :: R)) [target_tm]⊢*
      (cfg_AR (0 :: L) (1 :: (List.replicate k 0 ++ R))) := by
    simpa using rule_AR_drain_one_all L R 0 k
  have h2 := rule_AR_zero_succ L (List.replicate k 0 ++ R) 0
  have h12 := stepStar_stepPlus_stepPlus h1 h2
  have h_rep : 0 :: 0 :: (List.replicate k 0 ++ R) = List.replicate (k + 2) 0 ++ R := by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  rwa [h_rep] at h12

/-- Complete `AR` right-head `1` sweep for odd left-head `2 * k + 1` (`sweep_AR_one_odd`, `⊢⁺`). -/
private theorem sweep_AR_one_odd (L R : List ℕ) (k : ℕ) :
    (cfg_AR ((2 * k + 1) :: L) (1 :: R)) [target_tm]⊢⁺
    (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ R)) := by
  have h1 : (cfg_AR ((2 * k + 1) :: L) (1 :: R)) [target_tm]⊢*
      (cfg_AR (1 :: L) (1 :: (List.replicate k 0 ++ R))) := by
    have hk : 2 * k + 1 = 1 + 2 * k := by omega
    rw [hk]
    exact rule_AR_drain_one_all L R 1 k
  have h2 := rule_AR_one_succ L (List.replicate k 0 ++ R) 0
  have h12 := stepStar_stepPlus_stepPlus h1 h2
  have h_rep : 0 :: 0 :: (List.replicate k 0 ++ R) = List.replicate (k + 2) 0 ++ R := by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  rwa [h_rep] at h12

/-- Full singleton `FL -> AR [1] -> BR` cycle when `a + d + 1 = 2 * k` (`⊢⁺`). -/
private theorem full_cycle_FL_singleton_odd_sum (L : List ℕ) (a d k : ℕ) (h : a + d + 1 = 2 * k) :
    ((cfg_FL (a :: L) [d]) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (List.replicate (k + 2) 0))) ∧
    ValidStack41 .BR (bumpHead L) (List.replicate (k + 2) 0) := by
  have h1 := turnaround_FL_singleton_to_AR_one L a d
  rw [h] at h1
  have h2 := sweep_AR_one_even L [] k
  rw [List.append_nil] at h2
  exact ⟨stepPlus_trans h1 h2, bumpHead_ne_nil L⟩

/-- Full singleton `FL -> AR [1] -> BR` cycle when `a + d + 1 = 2 * k + 1` (`⊢⁺`). -/
private theorem full_cycle_FL_singleton_even_sum (L : List ℕ) (a d k : ℕ) (h : a + d + 1 = 2 * k +
  1) :
    ((cfg_FL (a :: L) [d]) [target_tm]⊢⁺
      (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0))) ∧
    ValidStack41 .BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0) := by
  have h1 := turnaround_FL_singleton_to_AR_one L a d
  rw [h] at h1
  have h2 := sweep_AR_one_odd L [] k
  rw [List.append_nil] at h2
  exact ⟨stepPlus_trans h1 h2, bumpHead_ne_nil (bumpHead L)⟩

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
  · intro a L; simp [encLeft_cons]
  · intro d R; simp [encRight_cons]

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
  refine ⟨[.BR, .FL, .AR, .FL_0], by decide, ?_⟩
  intro m; cases m <;> simp

private theorem audit_modes_valid : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m; cases m with
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | FL => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AR => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | FL_0 => exact ⟨F, .id [1, 0], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

-- =
-- Pair-Stack (`List (ℕ × ℕ)`) Lift of 1-Digit Stack System (`maxSep = 1`)
-- ============================================================================

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Wave 4 Section 7B: Mode Non-Halting Shields & Halting Preimages (this machine)
-- ============================================================================

/-- Mode `BR` is unconditionally non-halting under `ValidStack41`. -/
private theorem mode_BR_valid_nonhalting (L R : List ℕ) (hv : ValidStack41 .BR L R) :
    ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' :=
  validStack41_closed .BR L R hv (fun h => by nomatch h)

/-- Mode `FL` is unconditionally non-halting under `ValidStack41`. -/
private theorem mode_FL_valid_nonhalting (L R : List ℕ) (hv : ValidStack41 .FL L R) :
    ∃ m' L' R', ((cfg_FL L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' :=
  validStack41_closed .FL L R hv (fun h => by nomatch h)

/-- Safe right-stack predicate for `AR`: excludes the singleton `[0]` halting gate. -/
private def SafeAR41 (R : List ℕ) : Prop :=
  R ≠ [0]

/-- Under `ValidStack41` and `SafeAR41 R`, mode `AR` steps in `⊢⁺` into `ValidStack41`
 without halting. -/
private theorem mode_AR_safe_valid_nonhalting (L R : List ℕ)
    (hv : ValidStack41 .AR L R) (hs : SafeAR41 R) :
    ∃ m' L' R', ((cfg_AR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' :=
  validStack41_closed .AR L R hv (fun _ => hs)

/-- Direct halting counterexample inside `ValidStack41`:
 `cfg_AR (a :: L) [0]` satisfies `ValidStack41` and halts in 2 TM steps. -/
private theorem counterexample_validStack41_AR_zero_nil_halts (a : ℕ) (L : List ℕ) :
    ValidStack41 .AR (a :: L) [0] ∧
    ∃ cfg', ((cfg_AR (a :: L) [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, cfg_Halt (a :: L), rule_AR_zero_nil (a :: L)⟩

/-- Parametric odd-zero-run halting preimage in `AR` satisfying `SafeAR41` initially:
 `cfg_AR (a :: L) (List.replicate (2 * (k + 1) + 1) 0)` satisfies both `ValidStack41`
 and `SafeAR41`, shifts `2 * (k + 1)` zeros onto `L` via `rule_AR_zero_pairs_all`,
 reaches `cfg_AR (List.replicate (2 * (k + 1)) 0 ++ a :: L) [0]`, and halts. -/
private theorem counterexample_validStack41_AR_odd_zeros_halts (a k : ℕ) (L : List ℕ) :
    ValidStack41 .AR (a :: L) (List.replicate (2 * (k + 1) + 1) 0) ∧
    SafeAR41 (List.replicate (2 * (k + 1) + 1) 0) ∧
    ∃ cfg', ((cfg_AR (a :: L) (List.replicate (2 * (k + 1) + 1) 0)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have hrep : List.replicate (2 * (k + 1) + 1) 0 = List.replicate (2 * (k + 1)) 0 ++ [0] := by
    rw [List.replicate_succ']
  refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_replicate, List.length_singleton] at hlen
    omega
  · rw [hrep]
    have h1 := rule_AR_zero_pairs_all (a :: L) [0] (k + 1)
    obtain ⟨h2, hnone⟩ := rule_AR_zero_nil (List.replicate (2 * (k + 1)) 0 ++ a :: L)
    exact ⟨cfg_Halt (List.replicate (2 * (k + 1)) 0 ++ a :: L),
      stepStar_stepPlus_stepPlus h1 h2, hnone⟩

/-- Multi-mode halting preimage starting in the 100%-halt-free mode `FL`:
 `cfg_FL (a :: L) [d, 0]` satisfies `ValidStack41`, drains `d` via `rule_FL_drain_cons`
 to `cfg_AR ((a + d + 2) :: L) [0]`, and halts. -/
private theorem counterexample_validStack41_FL_d_zero_halts (a d : ℕ) (L : List ℕ) :
    ValidStack41 .FL (a :: L) [d, 0] ∧
    ∃ cfg', ((cfg_FL (a :: L) [d, 0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  have h1 := rule_FL_drain_cons L [0] a d
  obtain ⟨h2, hnone⟩ := rule_AR_zero_nil ((a + d + 2) :: L)
  exact ⟨cfg_Halt ((a + d + 2) :: L), stepPlus_trans h1 h2, hnone⟩

/-- 2-mode halting preimage starting in the 100%-halt-free mode `BR`:
 `cfg_BR (1 :: L) [d, 0]` satisfies `ValidStack41`, steps via `rule_BR_one_cons` to
 `cfg_FL (0 :: bumpHead L) [d, 0]`, drains `d` to `cfg_AR ((d + 2) :: bumpHead L) [0]`,
 and halts. -/
private theorem counterexample_validStack41_BR_one_d_zero_halts (L : List ℕ) (d : ℕ) :
    ValidStack41 .BR (1 :: L) [d, 0] ∧
    ∃ cfg', ((cfg_BR (1 :: L) [d, 0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  have h1 := rule_BR_one_cons L [0] d
  obtain ⟨_, cfg', h2, hnone⟩ := counterexample_validStack41_FL_d_zero_halts 0 d (bumpHead L)
  exact ⟨cfg', stepPlus_trans h1 h2, hnone⟩

-- ============================================================================
-- Section 7C: Right-Boundary `[0, 3]` Turnaround Contractions & Bottom-`[3]` Shield (this machine)
-- ============================================================================

/-- 9-step right-boundary turnaround contraction from `cfg_AR (2 :: 0 :: L) [1]`:
 For every left tail `L : List ℕ`, `cfg_AR (2 :: 0 :: L) [1]` executes 9 macro steps
 across `AR, BR, FL` without halting and reaches `cfg_AR (0 :: bumpHead L) [1, 3]`,
 creating the bottom-of-right-stack `[3]` shield (`⊢⁺`). -/
private theorem turnaround_AR_two_zero_one (L : List ℕ) :
    (cfg_AR (2 :: 0 :: L) [1]) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead L) [1, 3]) := by
  have h1 : (cfg_AR (2 :: 0 :: L) [1]) [target_tm]⊢⁺ (cfg_AR (0 :: 0 :: L) [1, 0]) :=
    rule_AR_add_two_succ (0 :: L) [] 0 0
  have h2 : (cfg_AR (0 :: 0 :: L) [1, 0]) [target_tm]⊢⁺ (cfg_BR (1 :: L) [0, 0, 0]) :=
    rule_AR_zero_succ (0 :: L) [0] 0
  have h3 : (cfg_BR (1 :: L) [0, 0, 0]) [target_tm]⊢⁺ (cfg_FL (0 :: bumpHead L) [0, 0, 0]) :=
    rule_BR_one_cons L [0, 0] 0
  have h4 : (cfg_FL (0 :: bumpHead L) [0, 0, 0]) [target_tm]⊢⁺ (cfg_AR (2 :: bumpHead L) [0, 0]) :=
    rule_FL_cons_zero (bumpHead L) [0, 0] 0
  have h5 : (cfg_AR (2 :: bumpHead L) [0,
    0]) [target_tm]⊢⁺ (cfg_AR (0 :: 0 :: 2 :: bumpHead L) []) :=
    rule_AR_zero_zero (2 :: bumpHead L) []
  have h6 : (cfg_AR (0 :: 0 :: 2 :: bumpHead L) []) [target_tm]⊢⁺ (cfg_BR (1 :: 0 :: 2 :: bumpHead
    L) []) :=
    rule_AR_nil (0 :: 0 :: 2 :: bumpHead L)
  have h7 : (cfg_BR (1 :: 0 :: 2 :: bumpHead L) []) [target_tm]⊢⁺ (cfg_BR (2 :: 2 :: bumpHead L)
    [0]) :=
    rule_BR_one_nil (0 :: 2 :: bumpHead L)
  have h8 : (cfg_BR (2 :: 2 :: bumpHead L) [0]) [target_tm]⊢⁺ (cfg_BR (0 :: 2 :: bumpHead L) [2]) :=
    rule_BR_add_two_cons (2 :: bumpHead L) [] 0 0
  have h9 : (cfg_BR (0 :: 2 :: bumpHead L) [2]) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead L) [1, 3]) :=
    rule_BR_zero_add_two_cons (bumpHead L) [] 0 2
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4
    (stepPlus_trans h5 (stepPlus_trans h6 (stepPlus_trans h7 (stepPlus_trans h8 h9)))))))

/-- Blank-tape trajectory to `cfg_AR [0, 0] [1, 3]`, establishing the bottom-of-right-stack
 `[3]` shield in 9 macro steps after `init_reaches_stack_system` (`⊢⁺`). -/
private theorem init_reaches_AR_zero_zero_one_three :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ (cfg_AR [0, 0] [1, 3]) := by
  have h0 : (init ([] : List (Fin 2))) [target_tm]⊢⁺ (cfg_AR [2, 0] [1]) := by
    rw [init_nil]
    unfold cfg_AR
    rw [encLeft_cons 2 [0], encLeft_cons 0 [], encLeft_nil, encRight_cons 1 [], encRight_nil]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 21
  exact stepPlus_trans h0 (turnaround_AR_two_zero_one [])

/-- Blank-tape trajectory to `cfg_BR [1] [0, 0, 3]`, establishing the `[0, 3]` right-stack
 suffix shield (`⊢⁺`). -/
private theorem init_reaches_BR_one_zero_zero_three :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ (cfg_BR [1] [0, 0, 3]) :=
  stepPlus_trans init_reaches_AR_zero_zero_one_three (rule_AR_zero_succ [0] [3] 0)

/-- 14-step right-boundary turnaround contraction from `cfg_AR L [0, 3]`:
 Whenever `Mode AR` reaches the bottom `[0, 3]` shield on any left stack `L : List ℕ`,
 it executes 14 macro steps without halting and restores the bottom `[3]` shield at
 `cfg_AR (0 :: bumpHead L) [1, 3]` (`⊢⁺`). -/
private theorem turnaround_AR_zero_three (L : List ℕ) :
    (cfg_AR L [0, 3]) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead L) [1, 3]) := by
  have h1 : (cfg_AR L [0, 3]) [target_tm]⊢⁺ (cfg_FL (0 :: 0 :: L) [1]) :=
    rule_AR_zero_add_two L [] 1
  have h2 : (cfg_FL (0 :: 0 :: L) [1]) [target_tm]⊢⁺ (cfg_AR (3 :: 0 :: L) []) :=
    rule_FL_drain_cons (0 :: L) [] 0 1
  have h3 : (cfg_AR (3 :: 0 :: L) []) [target_tm]⊢⁺ (cfg_BR (4 :: 0 :: L) []) :=
    rule_AR_nil (3 :: 0 :: L)
  have h4 : (cfg_BR (4 :: 0 :: L) []) [target_tm]⊢⁺ (cfg_AR (2 :: 0 :: L) [1]) :=
    rule_BR_add_two_nil (0 :: L) 2
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3
    (stepPlus_trans h4 (turnaround_AR_two_zero_one L))))

/-- 16-step right-boundary `[0, 3]` reflection from `cfg_AR (a :: L') [0, 3]` back into `cfg_BR`:
 `cfg_AR (a :: L') [0, 3]` reflects off the right boundary in 16 macro steps and returns
 to `cfg_BR (a :: L') [2, 0, 3]`, preserving `(a :: L')` and `[0, 3]` while pushing `2` (`⊢⁺`). -/
private theorem turnaround_AR_zero_three_to_BR (a : ℕ) (L' : List ℕ) :
    (cfg_AR (a :: L') [0, 3]) [target_tm]⊢⁺ (cfg_BR (a :: L') [2, 0, 3]) := by
  have h1 : (cfg_AR (a :: L') [0, 3]) [target_tm]⊢⁺ (cfg_AR (0 :: (a + 1) :: L') [1, 3]) :=
    turnaround_AR_zero_three (a :: L')
  have h2 : (cfg_AR (0 :: (a + 1) :: L') [1, 3]) [target_tm]⊢⁺ (cfg_BR ((a + 2) :: L') [0, 0, 3]) :=
    rule_AR_zero_succ ((a + 1) :: L') [3] 0
  have h3 : (cfg_BR ((a + 2) :: L') [0, 0, 3]) [target_tm]⊢⁺ (cfg_BR (a :: L') [2, 0, 3]) :=
    rule_BR_add_two_cons L' [0, 3] a 0
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- 19-step contraction from `cfg_AR L [0, d + 2, 0, 3]` across the `[0, 3]` boundary:
 drains `d + 2` onto `L`, reflects off `[0, 3]`, and transfers two stride-2 units to reach
 `cfg_BR (d :: 0 :: L) [4, 0, 3]` (`⊢⁺`). -/
private theorem turnaround_AR_zero_add_two_zero_three (L : List ℕ) (d : ℕ) :
    (cfg_AR L [0, d + 2, 0, 3]) [target_tm]⊢⁺ (cfg_BR (d :: 0 :: L) [4, 0, 3]) := by
  have h1 : (cfg_AR L [0, d + 2, 0, 3]) [target_tm]⊢⁺ (cfg_FL (0 :: 0 :: L) [d, 0, 3]) :=
    rule_AR_zero_add_two L [0, 3] d
  have h2 : (cfg_FL (0 :: 0 :: L) [d, 0, 3]) [target_tm]⊢⁺ (cfg_AR ((d + 2) :: 0 :: L) [0, 3]) := by
    simpa [Nat.zero_add] using rule_FL_drain_cons (0 :: L) [0, 3] 0 d
  have h3 : (cfg_AR ((d + 2) :: 0 :: L) [0, 3]) [target_tm]⊢⁺ (cfg_BR ((d + 2) :: 0 :: L) [2,
    0, 3]) :=
    turnaround_AR_zero_three_to_BR (d + 2) (0 :: L)
  have h4 : (cfg_BR ((d + 2) :: 0 :: L) [2, 0, 3]) [target_tm]⊢⁺ (cfg_BR (d :: 0 :: L) [4, 0, 3]) :=
    rule_BR_add_two_cons (0 :: L) [0, 3] d 2
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))

/-- Bottom-of-right-stack `[3]` shield predicate: `R = P ++ [3]` for some prefix `P`. -/
private def HasRightThreeShield41 (R : List ℕ) : Prop :=
  ∃ P : List ℕ, R = P ++ [3]

/-- Non-empty-prefix bottom-`[3]` shield predicate: `R = d :: (P ++ [3])`. -/
private def HasConsRightThreeShield41 (R : List ℕ) : Prop :=
  ∃ (d : ℕ) (P : List ℕ), R = d :: (P ++ [3])

private theorem hasConsRightThreeShield41_to_hasRightThreeShield41 {R : List ℕ}
    (h : HasConsRightThreeShield41 R) : HasRightThreeShield41 R := by
  rcases h with ⟨d, P, rfl⟩
  exact ⟨d :: P, rfl⟩

/-- Any right stack satisfying `HasRightThreeShield41 R` (`R = P ++ [3]`) cannot equal `[0]`,
 and therefore unconditionally satisfies `SafeAR41 R` (`R ≠ [0]`). -/
private theorem hasRightThreeShield41_implies_safeAR41 {R : List ℕ}
    (h : HasRightThreeShield41 R) : SafeAR41 R := by
  rcases h with ⟨_ | ⟨x, P'⟩, hR⟩
  · intro h0
    rw [List.nil_append] at hR
    rw [hR] at h0
    revert h0; decide
  · intro h0
    have hlen := congrArg List.length (hR.symm.trans h0)
    simp at hlen

/-- Every `Mode BR` transition from a `ValidStack41` configuration with `HasConsRightThreeShield41
  R`
 preserves both `ValidStack41` and `HasConsRightThreeShield41` in 1 macro step (`⊢⁺`). -/
private theorem mode_BR_cons_three_shield_closed (L R : List ℕ)
    (hv : ValidStack41 .BR L R) (hs : HasConsRightThreeShield41 R) :
    ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' ∧ HasConsRightThreeShield41 R' := by
  rcases hs with ⟨d, P, rfl⟩
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · exact False.elim (hv rfl)
  · rcases L' with _ | ⟨_ | _ | a1, L''⟩
    · exact ⟨.BR, [1], (d + 1) :: (P ++ [3]), rule_BR_zero_only_cons (P ++ [3]) d,
        validStack41_BR_zero_only_cons (P ++ [3]) d, ⟨d + 1, P, rfl⟩⟩
    · exact ⟨.BR, bumpHead L'', 0 :: (d + 1) :: (P ++ [3]),
        rule_BR_zero_zero_cons L'' (P ++ [3]) d,
        validStack41_BR_zero_zero_cons L'' (P ++ [3]) d, ⟨0, (d + 1) :: P, rfl⟩⟩
    · exact ⟨.BR, bumpHead (bumpHead L''), 0 :: (d + 1) :: (P ++ [3]),
        rule_BR_zero_one_cons L'' (P ++ [3]) d,
        validStack41_BR_zero_one_cons L'' (P ++ [3]) d, ⟨0, (d + 1) :: P, rfl⟩⟩
    · exact ⟨.AR, a1 :: L'', 1 :: (d + 1) :: (P ++ [3]),
        rule_BR_zero_add_two_cons L'' (P ++ [3]) a1 d,
        validStack41_BR_zero_add_two_cons L'' (P ++ [3]) a1 d, ⟨1, (d + 1) :: P, rfl⟩⟩
  · exact ⟨.FL, 0 :: bumpHead L', d :: (P ++ [3]),
      rule_BR_one_cons L' (P ++ [3]) d,
      validStack41_BR_one_cons L' (P ++ [3]) d, ⟨d, P, rfl⟩⟩
  · exact ⟨.BR, a :: L', (d + 2) :: (P ++ [3]),
      rule_BR_add_two_cons L' (P ++ [3]) a d,
      validStack41_BR_add_two_cons L' (P ++ [3]) a d, ⟨d + 2, P, rfl⟩⟩

/-- Every `Mode FL` configuration with `ValidStack41` and `HasConsRightThreeShield41 R`
 drains its top right block in `⊢⁺` into `Mode AR` while preserving `ValidStack41`
 and `HasRightThreeShield41` (`R' = P ++ [3]`). -/
private theorem mode_FL_cons_three_shield_drain (L R : List ℕ)
    (hv : ValidStack41 .FL L R) (hs : HasConsRightThreeShield41 R) :
    ∃ L' R', ((cfg_FL L R) [target_tm]⊢⁺ (cfg_AR L' R')) ∧
      ValidStack41 .AR L' R' ∧ HasRightThreeShield41 R' := by
  rcases hs with ⟨d, P, rfl⟩
  rcases L with _ | ⟨a, L'⟩
  · exact False.elim (hv rfl)
  · exact ⟨(a + d + 2) :: L', P ++ [3], rule_FL_drain_cons L' (P ++ [3]) a d,
      List.cons_ne_nil _ _, ⟨P, rfl⟩⟩

/-- Every `Mode AR` configuration with `ValidStack41` and `HasConsRightThreeShield41 R`
 (`R = d_top :: (P ++ [3])`) steps in `⊢⁺` (using `turnaround_AR_zero_three` at the `[0, 3]`
 boundary) to a `ValidStack41` configuration satisfying `HasRightThreeShield41`. -/
private theorem mode_AR_cons_three_shield_step (L R : List ℕ)
    (hv : ValidStack41 .AR L R) (hs : HasConsRightThreeShield41 R) :
    ∃ m' L' R', ((cfg_AR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' ∧ HasRightThreeShield41 R' := by
  rcases hs with ⟨_ | d, P, rfl⟩
  · rcases P with _ | ⟨_ | _ | d1, P'⟩ <;> simp only [List.cons_append, List.nil_append]
    · exact ⟨.AR, 0 :: bumpHead L, [1, 3], turnaround_AR_zero_three L,
        List.cons_ne_nil _ _, ⟨[1], rfl⟩⟩
    · exact ⟨.AR, 0 :: 0 :: L, P' ++ [3], rule_AR_zero_zero L (P' ++ [3]),
        validStack41_AR_zero_zero L (P' ++ [3]), ⟨P', rfl⟩⟩
    · exact ⟨.AR, 1 :: 0 :: L, P' ++ [3], rule_AR_zero_one L (P' ++ [3]),
        validStack41_AR_zero_one L (P' ++ [3]), ⟨P', rfl⟩⟩
    · exact ⟨.FL, 0 :: 0 :: L, d1 :: (P' ++ [3]), rule_AR_zero_add_two L (P' ++ [3]) d1,
        validStack41_AR_zero_add_two L (P' ++ [3]) d1, ⟨d1 :: P', rfl⟩⟩
  · rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact False.elim (hv rfl)
    · exact ⟨.BR, bumpHead L', 0 :: d :: (P ++ [3]), rule_AR_zero_succ L' (P ++ [3]) d,
        validStack41_AR_zero_succ L' (P ++ [3]) d, ⟨0 :: d :: P, rfl⟩⟩
    · exact ⟨.BR, bumpHead (bumpHead L'), 0 :: d :: (P ++ [3]), rule_AR_one_succ L' (P ++ [3]) d,
        validStack41_AR_one_succ L' (P ++ [3]) d, ⟨0 :: d :: P, rfl⟩⟩
    · exact ⟨.AR, a :: L', 1 :: d :: (P ++ [3]), rule_AR_add_two_succ L' (P ++ [3]) a d,
        validStack41_AR_add_two_succ L' (P ++ [3]) a d, ⟨1 :: d :: P, rfl⟩⟩

/-- Full 4-mode step closure under `ValidStack41 m L R` and `HasConsRightThreeShield41 R`:
 Every configuration across `.BR`, `.FL`, `.AR`, and `.FL_0` with a non-empty prefix
 above the bottom `[3]` shield (`R = d :: (P ++ [3])`) progresses in `⊢⁺` without halting
 to a `ValidStack41 m' L' R'` configuration preserving `HasRightThreeShield41 R'`. -/
private theorem validStack41_cons_three_shield_step (m : StackMode) (L R : List ℕ)
    (hv : ValidStack41 m L R) (hs : HasConsRightThreeShield41 R) :
    ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' ∧ HasRightThreeShield41 R' := by
  cases m with
  | BR =>
    obtain ⟨m', L', R', hstep, hv', hs'⟩ := mode_BR_cons_three_shield_closed L R hv hs
    exact ⟨m', L', R', hstep, hv', hasConsRightThreeShield41_to_hasRightThreeShield41 hs'⟩
  | FL =>
    obtain ⟨L', R', hstep, hv', hs'⟩ := mode_FL_cons_three_shield_drain L R hv hs
    exact ⟨.AR, L', R', hstep, hv', hs'⟩
  | AR =>
    exact mode_AR_cons_three_shield_step L R hv hs
  | FL_0 =>
    rcases hs with ⟨d, P, rfl⟩
    exact ⟨.AR, (0 + d + 2) :: L, P ++ [3], rule_FL_drain_cons L (P ++ [3]) 0 d,
      List.cons_ne_nil _ _, ⟨P, rfl⟩⟩

/-- Whenever `Mode AR` is entered on `R = 0 :: (d1 + 2) :: (P' ++ [3])`, it drains `d1` in 2 macro
 steps directly back to `Mode AR` on `P' ++ [3]` (`⊢⁺`). -/
private theorem mode_AR_zero_add_two_cons_three_shield_contract (L P' : List ℕ) (d1 : ℕ) :
    (cfg_AR L (0 :: (d1 + 2) :: (P' ++ [3]))) [target_tm]⊢⁺
    (cfg_AR ((d1 + 2) :: 0 :: L) (P' ++ [3])) := by
  have h1 := rule_AR_zero_add_two L (P' ++ [3]) d1
  have h2 : (cfg_FL (0 :: 0 :: L) (d1 :: (P' ++ [3]))) [target_tm]⊢⁺
      (cfg_AR ((d1 + 2) :: 0 :: L) (P' ++ [3])) := by
    simpa [Nat.zero_add] using rule_FL_drain_cons (0 :: L) (P' ++ [3]) 0 d1
  exact stepPlus_trans h1 h2

/-- Parametric odd-zero-run right-boundary turnaround under the bottom `[3]` shield:
 Whereas `cfg_AR (a :: L) (List.replicate (2 * (k + 1) + 1) 0)` halts without the `[3]` shield
 (`counterexample_validStack41_AR_odd_zeros_halts`), appending the bottom `[3]` shield
 causes `cfg_AR L (List.replicate (2 * k + 1) 0 ++ [3])` to shift `2 * k` zeros onto `L`
 and reflect off `[0, 3]` via `turnaround_AR_zero_three` to
 `cfg_AR (0 :: bumpHead (List.replicate (2 * k) 0 ++ L)) [1, 3]` without halting (`⊢⁺`). -/
private theorem turnaround_AR_odd_zeros_three (L : List ℕ) (k : ℕ) :
    (cfg_AR L (List.replicate (2 * k + 1) 0 ++ [3])) [target_tm]⊢⁺
    (cfg_AR (0 :: bumpHead (List.replicate (2 * k) 0 ++ L)) [1, 3]) := by
  have hrep : List.replicate (2 * k + 1) 0 ++ ([3] : List ℕ) =
      List.replicate (2 * k) 0 ++ [0, 3] := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  exact stepStar_stepPlus_stepPlus (rule_AR_zero_pairs_all L [0, 3] k)
    (turnaround_AR_zero_three (List.replicate (2 * k) 0 ++ L))

/-- Parametric odd-zero-run contraction in `Mode AR` above `1 :: (P ++ [3])`:
 `cfg_AR L (List.replicate (2 * k + 1) 0 ++ 1 :: (P ++ [3]))` shifts `2 * k` zeros onto `L`
 and consumes `0 :: 1` via `rule_AR_zero_one` to reach
 `cfg_AR (1 :: 0 :: (List.replicate (2 * k) 0 ++ L)) (P ++ [3])` (`⊢⁺`). -/
private theorem turnaround_AR_odd_zeros_one_three_shield (L P : List ℕ) (k : ℕ) :
    (cfg_AR L (List.replicate (2 * k + 1) 0 ++ 1 :: (P ++ [3]))) [target_tm]⊢⁺
    (cfg_AR (1 :: 0 :: (List.replicate (2 * k) 0 ++ L)) (P ++ [3])) := by
  have hrep : List.replicate (2 * k + 1) 0 ++ (1 :: (P ++ [3])) =
      List.replicate (2 * k) 0 ++ (0 :: 1 :: (P ++ [3])) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  exact stepStar_stepPlus_stepPlus (rule_AR_zero_pairs_all L (0 :: 1 :: (P ++ [3])) k)
    (rule_AR_zero_one (List.replicate (2 * k) 0 ++ L) (P ++ [3]))

/-- Parametric odd-zero-run contraction in `Mode AR` above `(d1 + 2) :: (P ++ [3])`:
 `cfg_AR L (List.replicate (2 * k + 1) 0 ++ (d1 + 2) :: (P ++ [3]))` shifts `2 * k` zeros onto `L`
 and drains `0 :: (d1 + 2)` via `mode_AR_zero_add_two_cons_three_shield_contract` directly to
 `cfg_AR ((d1 + 2) :: 0 :: (List.replicate (2 * k) 0 ++ L)) (P ++ [3])` (`⊢⁺`). -/
private theorem turnaround_AR_odd_zeros_add_two_three_shield (L P : List ℕ) (k d1 : ℕ) :
    (cfg_AR L (List.replicate (2 * k + 1) 0 ++ (d1 + 2) :: (P ++ [3]))) [target_tm]⊢⁺
    (cfg_AR ((d1 + 2) :: 0 :: (List.replicate (2 * k) 0 ++ L)) (P ++ [3])) := by
  have hrep : List.replicate (2 * k + 1) 0 ++ ((d1 + 2) :: (P ++ [3])) =
      List.replicate (2 * k) 0 ++ (0 :: (d1 + 2) :: (P ++ [3])) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  exact stepStar_stepPlus_stepPlus (rule_AR_zero_pairs_all L (0 :: (d1 + 2) :: (P ++ [3])) k)
    (mode_AR_zero_add_two_cons_three_shield_contract (List.replicate (2 * k) 0 ++ L) P d1)

/-- Complete `AR [1, 3]` sweep for even left-head `2 * k` under the bottom `[3]` shield:
 drains `2 * k` onto the right stack as `k + 2` zeros above `[3]`, entering `Mode BR`
 while preserving `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_one_three_even (L : List ℕ) (k : ℕ) :
    ((cfg_AR ((2 * k) :: L) [1, 3]) [target_tm]⊢⁺
      (cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ [3]))) ∧
    ValidStack41 .BR (bumpHead L) (List.replicate (k + 2) 0 ++ [3]) ∧
    HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ [3]) := by
  refine ⟨sweep_AR_one_even L [3] k, bumpHead_ne_nil L, ?_⟩
  refine ⟨0, List.replicate (k + 1) 0, ?_⟩
  rw [List.replicate_succ, List.cons_append]

/-- Complete `AR [1, 3]` sweep for odd left-head `2 * k + 1` under the bottom `[3]` shield:
 drains `2 * k + 1` onto the right stack as `k + 2` zeros above `[3]`, entering `Mode BR`
 while preserving `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_one_three_odd (L : List ℕ) (k : ℕ) :
    ((cfg_AR ((2 * k + 1) :: L) [1, 3]) [target_tm]⊢⁺
      (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ [3]))) ∧
    ValidStack41 .BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ [3]) ∧
    HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ [3]) := by
  refine ⟨sweep_AR_one_odd L [3] k, bumpHead_ne_nil (bumpHead L), ?_⟩
  refine ⟨0, List.replicate (k + 1) 0, ?_⟩
  rw [List.replicate_succ, List.cons_append]

/-- 6-step right-boundary turnaround contraction from `cfg_AR L [0, 0, 3]`:
 consumes `0 :: 0`, reflects off `[3]`, and returns to `cfg_BR (bumpHead (bumpHead L)) [0, 0, 1]`
 without halting (`⊢⁺`). -/
private theorem turnaround_AR_zero_zero_three (L : List ℕ) :
    (cfg_AR L [0, 0, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) [0, 0, 1]) := by
  have h1 : (cfg_AR L [0, 0, 3]) [target_tm]⊢⁺ (cfg_AR (0 :: 0 :: L) [3]) :=
    rule_AR_zero_zero L [3]
  have h2 : (cfg_AR (0 :: 0 :: L) [3]) [target_tm]⊢⁺ (cfg_BR (1 :: L) [0, 2]) :=
    rule_AR_zero_succ (0 :: L) [] 2
  have h3 : (cfg_BR (1 :: L) [0, 2]) [target_tm]⊢⁺ (cfg_FL (0 :: bumpHead L) [0, 2]) :=
    rule_BR_one_cons L [2] 0
  have h4 : (cfg_FL (0 :: bumpHead L) [0, 2]) [target_tm]⊢⁺ (cfg_AR (2 :: bumpHead L) [2]) :=
    rule_FL_cons_zero (bumpHead L) [2] 0
  have h5 : (cfg_AR (2 :: bumpHead L) [2]) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead L) [1, 1]) :=
    rule_AR_add_two_succ (bumpHead L) [] 0 1
  have h6 : (cfg_AR (0 :: bumpHead L) [1, 1]) [target_tm]⊢⁺
      (cfg_BR (bumpHead (bumpHead L)) [0, 0, 1]) :=
    rule_AR_zero_succ (bumpHead L) [1] 0
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3
    (stepPlus_trans h4 (stepPlus_trans h5 h6))))

/-- 3-step right-boundary turnaround contraction from `cfg_AR L [0, 1, 3]`:
 consumes `0 :: 1`, steps on `[3]` to `cfg_BR (2 :: L) [0, 2]`, and transfers `2` to reach
 `cfg_BR (0 :: L) [2, 2]` without halting (`⊢⁺`). -/
private theorem turnaround_AR_zero_one_three (L : List ℕ) :
    (cfg_AR L [0, 1, 3]) [target_tm]⊢⁺ (cfg_BR (0 :: L) [2, 2]) := by
  have h1 : (cfg_AR L [0, 1, 3]) [target_tm]⊢⁺ (cfg_AR (1 :: 0 :: L) [3]) :=
    rule_AR_zero_one L [3]
  have h2 : (cfg_AR (1 :: 0 :: L) [3]) [target_tm]⊢⁺ (cfg_BR (2 :: L) [0, 2]) :=
    rule_AR_one_succ (0 :: L) [] 2
  have h3 : (cfg_BR (2 :: L) [0, 2]) [target_tm]⊢⁺ (cfg_BR (0 :: L) [2, 2]) :=
    rule_BR_add_two_cons L [2] 0 0
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Strengthened `Mode AR` step closure preserving `HasConsRightThreeShield41`:
 For every `R = d :: (P ++ [3])` with `(d = 0 → P ≠ [0] ∧ P ≠ [1])`, `cfg_AR L R` steps in `⊢⁺`
 to a `ValidStack41` configuration that preserves the stronger `HasConsRightThreeShield41 R'`
 (including at `R = [0, 3]` via `turnaround_AR_zero_three`). -/
private theorem mode_AR_cons_three_shield_closed (L P : List ℕ) (d : ℕ)
    (hv : ValidStack41 .AR L (d :: (P ++ [3])))
    (hP : d = 0 → P ≠ [0] ∧ P ≠ [1]) :
    ∃ m' L' R', ((cfg_AR L (d :: (P ++ [3]))) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧
      ValidStack41 m' L' R' ∧ HasConsRightThreeShield41 R' := by
  rcases d with _ | d'
  · rcases P with _ | ⟨_ | _ | d1, P'⟩ <;> simp only [List.cons_append, List.nil_append]
    · exact ⟨.AR, 0 :: bumpHead L, [1, 3], turnaround_AR_zero_three L,
        List.cons_ne_nil _ _, ⟨1, [], rfl⟩⟩
    · rcases P' with _ | ⟨x, P''⟩ <;> simp only [List.cons_append, List.nil_append]
      · exact False.elim ((hP rfl).1 rfl)
      · exact ⟨.AR, 0 :: 0 :: L, x :: (P'' ++ [3]), rule_AR_zero_zero L (x :: (P'' ++ [3])),
          validStack41_AR_zero_zero L (x :: (P'' ++ [3])), ⟨x, P'', rfl⟩⟩
    · rcases P' with _ | ⟨x, P''⟩ <;> simp only [List.cons_append, List.nil_append]
      · exact False.elim ((hP rfl).2 rfl)
      · exact ⟨.AR, 1 :: 0 :: L, x :: (P'' ++ [3]), rule_AR_zero_one L (x :: (P'' ++ [3])),
          validStack41_AR_zero_one L (x :: (P'' ++ [3])), ⟨x, P'', rfl⟩⟩
    · exact ⟨.FL, 0 :: 0 :: L, d1 :: (P' ++ [3]), rule_AR_zero_add_two L (P' ++ [3]) d1,
        validStack41_AR_zero_add_two L (P' ++ [3]) d1, ⟨d1, P', rfl⟩⟩
  · rcases L with _ | ⟨_ | _ | a, L'⟩
    · exact False.elim (hv rfl)
    · exact ⟨.BR, bumpHead L', 0 :: d' :: (P ++ [3]), rule_AR_zero_succ L' (P ++ [3]) d',
        validStack41_AR_zero_succ L' (P ++ [3]) d', ⟨0, d' :: P, rfl⟩⟩
    · exact ⟨.BR, bumpHead (bumpHead L'), 0 :: d' :: (P ++ [3]), rule_AR_one_succ L' (P ++ [3]) d',
        validStack41_AR_one_succ L' (P ++ [3]) d', ⟨0, d' :: P, rfl⟩⟩
    · exact ⟨.AR, a :: L', 1 :: d' :: (P ++ [3]), rule_AR_add_two_succ L' (P ++ [3]) a d',
        validStack41_AR_add_two_succ L' (P ++ [3]) a d', ⟨1, d' :: P, rfl⟩⟩

/-- When `R = d :: d1 :: (P ++ [3])` has at least two elements above `[3]`, `Mode FL`
 drains `d` onto `L` in `⊢⁺` to reach `Mode AR` while preserving both `ValidStack41`
 and the strong `HasConsRightThreeShield41` invariant. -/
private theorem mode_FL_cons_two_three_shield_drain (L P : List ℕ) (d d1 : ℕ)
    (hv : ValidStack41 .FL L (d :: d1 :: (P ++ [3]))) :
    ∃ L' R', ((cfg_FL L (d :: d1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_AR L' R')) ∧
      ValidStack41 .AR L' R' ∧ HasConsRightThreeShield41 R' := by
  rcases L with _ | ⟨a, L'⟩
  · exact False.elim (hv rfl)
  · exact ⟨(a + d + 2) :: L', d1 :: (P ++ [3]),
      rule_FL_drain_cons L' (d1 :: (P ++ [3])) a d,
      List.cons_ne_nil _ _, ⟨d1, P, rfl⟩⟩

/-- 4-step right-boundary turnaround contraction from `cfg_AR (0 :: L') [0, 1, 3]`:
 steps via `turnaround_AR_zero_one_three` to `cfg_BR [0, 0, ...] [2, 2]` and then via
 `rule_BR_zero_zero_cons` to `cfg_BR (bumpHead L') [0, 3, 2]` (`⊢⁺`). -/
private theorem turnaround_AR_zero_one_three_zero (L' : List ℕ) :
    (cfg_AR (0 :: L') [0, 1, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead L') [0, 3, 2]) :=
  stepPlus_trans (turnaround_AR_zero_one_three (0 :: L'))
    (rule_BR_zero_zero_cons L' [2] 2)

/-- 4-step right-boundary turnaround contraction from `cfg_AR (1 :: L') [0, 1, 3]`:
 steps via `turnaround_AR_zero_one_three` to `cfg_BR (0 :: 1 :: L') [2, 2]` and then via
 `rule_BR_zero_one_cons` to `cfg_BR (bumpHead (bumpHead L')) [0, 3, 2]` (`⊢⁺`). -/
private theorem turnaround_AR_zero_one_three_one (L' : List ℕ) :
    (cfg_AR (1 :: L') [0, 1, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L')) [0, 3, 2]) :=
  stepPlus_trans (turnaround_AR_zero_one_three (1 :: L'))
    (rule_BR_zero_one_cons L' [2] 2)

/-- 4-step right-boundary turnaround contraction from `cfg_AR ((a + 2) :: L') [0, 1, 3]`:
 steps via `turnaround_AR_zero_one_three` to `cfg_BR (0 :: (a + 2) :: L') [2, 2]` and then via
 `rule_BR_zero_add_two_cons` to `cfg_AR (a :: L') [1, 3, 2]` (`⊢⁺`). -/
private theorem turnaround_AR_zero_one_three_add_two (a : ℕ) (L' : List ℕ) :
    (cfg_AR ((a + 2) :: L') [0, 1, 3]) [target_tm]⊢⁺ (cfg_AR (a :: L') [1, 3, 2]) :=
  stepPlus_trans (turnaround_AR_zero_one_three ((a + 2) :: L'))
    (rule_BR_zero_add_two_cons L' [2] a 2)

/-- Complete `Mode BR -> Mode FL -> Mode AR` contraction for odd left-head `2 * k + 1`:
 transfers `2 * k` from the left head to `d`, enters `Mode FL`, and immediately drains
 `d + 2 * k` back onto `L'`, reaching `cfg_AR ((d + 2 * k + 2) :: bumpHead L') R'` (`⊢⁺`). -/
private theorem sweep_BR_odd_to_AR (L' R' : List ℕ) (d k : ℕ) :
    (cfg_BR ((2 * k + 1) :: L') (d :: R')) [target_tm]⊢⁺
    (cfg_AR ((d + 2 * k + 2) :: bumpHead L') R') := by
  have h1 := rule_BR_add_two_all L' R' 1 d k
  have h2 := rule_BR_one_cons L' R' (d + 2 * k)
  have h3 := rule_FL_drain_cons (bumpHead L') R' 0 (d + 2 * k)
  simp only [Nat.zero_add] at h3
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_trans h2 h3)

/-- When `R = d :: d1 :: (P ++ [3])` has at least two elements above `[3]`,
 `cfg_BR ((2 * k + 1) :: L') R` contracts across `BR` and `FL` directly to `Mode AR`
 while preserving `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_BR_odd_cons_two_three_shield_to_AR (L' P : List ℕ) (d d1 k : ℕ) :
    ∃ L'' R'',
      ((cfg_BR ((2 * k + 1) :: L') (d :: d1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_AR L'' R'')) ∧
      ValidStack41 .AR L'' R'' ∧ HasConsRightThreeShield41 R'' :=
  ⟨(d + 2 * k + 2) :: bumpHead L', d1 :: (P ++ [3]),
    sweep_BR_odd_to_AR L' (d1 :: (P ++ [3])) d k,
    List.cons_ne_nil _ _, ⟨d1, P, rfl⟩⟩

/-- 7-step right-boundary turnaround contraction from `cfg_AR (a :: L') [0, 0, 3]` into `Mode BR`:
 reflects off `[0, 0, 3]` via `turnaround_AR_zero_zero_three` to `cfg_BR ((a + 2) :: L') [0, 0, 1]`
 and transfers `2` to reach `cfg_BR (a :: L') [2, 0, 1]` (`⊢⁺`). -/
private theorem turnaround_AR_zero_zero_three_cons (a : ℕ) (L' : List ℕ) :
    (cfg_AR (a :: L') [0, 0, 3]) [target_tm]⊢⁺ (cfg_BR (a :: L') [2, 0, 1]) :=
  stepPlus_trans (turnaround_AR_zero_zero_three (a :: L'))
    (rule_BR_add_two_cons L' [0, 1] a 0)

/-- Multi-step `Mode BR` even-head drain:
 `cfg_BR ((2 * k) :: L') (d :: R') ⊢* cfg_BR (0 :: L') ((d + 2 * k) :: R')`. -/
private theorem sweep_BR_even_to_BR_zero (L' R' : List ℕ) (d k : ℕ) :
    (cfg_BR ((2 * k) :: L') (d :: R')) [target_tm]⊢*
    (cfg_BR (0 :: L') ((d + 2 * k) :: R')) := by
  simpa [Nat.add_zero] using rule_BR_add_two_all L' R' 0 d k

/-- Complete `Mode BR` even-head contraction preserving `ValidStack41` and
  `HasConsRightThreeShield41`:
 drains `2 * k` onto `d` and steps `0 :: L'` in `⊢⁺` while preserving
    `HasConsRightThreeShield41`. -/
private theorem sweep_BR_even_cons_three_shield_closed (L' P : List ℕ) (d k : ℕ) :
    ∃ m' L'' R'',
      ((cfg_BR ((2 * k) :: L') (d :: (P ++ [3]))) [target_tm]⊢⁺ (evalStackCfg1 m' L'' R'')) ∧
      ValidStack41 m' L'' R'' ∧ HasConsRightThreeShield41 R'' := by
  have h1 := sweep_BR_even_to_BR_zero L' (P ++ [3]) d k
  obtain ⟨m', L'', R'', h2, hv, hs⟩ :=
    mode_BR_cons_three_shield_closed (0 :: L') ((d + 2 * k) :: (P ++ [3]))
      (List.cons_ne_nil _ _) ⟨d + 2 * k, P, rfl⟩
  exact ⟨m', L'', R'', stepStar_stepPlus_stepPlus h1 h2, hv, hs⟩

/-- Unified multi-step `Mode BR` head-elimination contraction for any `a : ℕ` when
 `R = d :: d1 :: (P ++ [3])` has at least two elements above `[3]`:
 completely drains `a` (either via `sweep_BR_even_cons_three_shield_closed` when `a` is even,
 or across `Mode FL` directly to `Mode AR` via `sweep_BR_odd_cons_two_three_shield_to_AR`
 when `a` is odd), preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_BR_any_cons_two_three_shield_closed (L' P : List ℕ) (a d d1 : ℕ) :
    ∃ m' L'' R'',
      ((cfg_BR (a :: L') (d :: d1 :: (P ++ [3]))) [target_tm]⊢⁺ (evalStackCfg1 m' L'' R'')) ∧
      ValidStack41 m' L'' R'' ∧ HasConsRightThreeShield41 R'' := by
  have hpar : (∃ k, a = 2 * k) ∨ (∃ k, a = 2 * k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exact Or.inl ⟨a / 2, by omega⟩
    · exact Or.inr ⟨a / 2, by omega⟩
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact sweep_BR_even_cons_three_shield_closed L' (d1 :: P) d k
  · obtain ⟨L'', R'', hstep, hv, hs⟩ := sweep_BR_odd_cons_two_three_shield_to_AR L' P d d1 k
    exact ⟨.AR, L'', R'', hstep, hv, hs⟩

/-- Parametric even-zero-run right-boundary turnaround under the bottom `[3]` shield:
 `cfg_AR L (List.replicate (2 * (k + 1)) 0 ++ [3])` shifts `2 * k` zeros onto `L`
 and reflects off `[0, 0, 3]` via `turnaround_AR_zero_zero_three` to reach
 `cfg_BR (bumpHead (bumpHead (List.replicate (2 * k) 0 ++ L))) [0, 0, 1]` (`⊢⁺`). -/
private theorem turnaround_AR_even_zeros_three (L : List ℕ) (k : ℕ) :
    (cfg_AR L (List.replicate (2 * (k + 1)) 0 ++ [3])) [target_tm]⊢⁺
    (cfg_BR (bumpHead (bumpHead (List.replicate (2 * k) 0 ++ L))) [0, 0, 1]) := by
  have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  have hrep : List.replicate (2 * (k + 1)) 0 ++ ([3] : List ℕ) =
      List.replicate (2 * k) 0 ++ [0, 0, 3] := by
    rw [hk, List.replicate_succ', List.append_assoc, List.singleton_append,
      List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  exact stepStar_stepPlus_stepPlus (rule_AR_zero_pairs_all L [0, 0, 3] k)
    (turnaround_AR_zero_zero_three (List.replicate (2 * k) 0 ++ L))

/-- Parametric odd-zero-run right-boundary turnaround above `[1, 3]`:
 `cfg_AR L (List.replicate (2 * k + 1) 0 ++ [1, 3])` shifts `2 * k` zeros onto `L`
 and reflects off `[0, 1, 3]` via `turnaround_AR_zero_one_three` to reach
 `cfg_BR (0 :: (List.replicate (2 * k) 0 ++ L)) [2, 2]` (`⊢⁺`). -/
private theorem turnaround_AR_odd_zeros_one_three_to_BR (L : List ℕ) (k : ℕ) :
    (cfg_AR L (List.replicate (2 * k + 1) 0 ++ [1, 3])) [target_tm]⊢⁺
    (cfg_BR (0 :: (List.replicate (2 * k) 0 ++ L)) [2, 2]) := by
  have hrep : List.replicate (2 * k + 1) 0 ++ ([1, 3] : List ℕ) =
      List.replicate (2 * k) 0 ++ [0, 1, 3] := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  exact stepStar_stepPlus_stepPlus (rule_AR_zero_pairs_all L [0, 1, 3] k)
    (turnaround_AR_zero_one_three (List.replicate (2 * k) 0 ++ L))

/-- Unified `Mode AR` head-elimination sweep on `[1, 3]` for any `a : ℕ`:
 completely drains `a` onto the right stack above `[3]`, entering `Mode BR`
 while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_any_one_three_to_BR (L : List ℕ) (a : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) [1, 3]) [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  have hpar : (∃ k, a = 2 * k) ∨ (∃ k, a = 2 * k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exact Or.inl ⟨a / 2, by omega⟩
    · exact Or.inr ⟨a / 2, by omega⟩
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨_, _, sweep_AR_one_three_even L k⟩
  · exact ⟨_, _, sweep_AR_one_three_odd L k⟩

/-- Complete `AR` right-head `1` sweep for even left-head `2 * k` above `P ++ [3]`:
 drains `2 * k` onto the right stack as `k + 2` zeros above `P ++ [3]`, entering `Mode BR`
 while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_one_even_three_shield (L P : List ℕ) (k : ℕ) :
    ((cfg_AR ((2 * k) :: L) (1 :: (P ++ [3]))) [target_tm]⊢⁺
      (cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ (P ++ [3])))) ∧
    ValidStack41 .BR (bumpHead L) (List.replicate (k + 2) 0 ++ (P ++ [3])) ∧
    HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ (P ++ [3])) := by
  refine ⟨sweep_AR_one_even L (P ++ [3]) k, bumpHead_ne_nil L, ?_⟩
  refine ⟨0, List.replicate (k + 1) 0 ++ P, ?_⟩
  rw [List.replicate_succ, List.cons_append, List.append_assoc]

/-- Complete `AR` right-head `1` sweep for odd left-head `2 * k + 1` above `P ++ [3]`:
 drains `2 * k + 1` onto the right stack as `k + 2` zeros above `P ++ [3]`, entering `Mode BR`
 while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_one_odd_three_shield (L P : List ℕ) (k : ℕ) :
    ((cfg_AR ((2 * k + 1) :: L) (1 :: (P ++ [3]))) [target_tm]⊢⁺
      (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ (P ++ [3])))) ∧
    ValidStack41 .BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ (P ++ [3])) ∧
    HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ (P ++ [3])) := by
  refine ⟨sweep_AR_one_odd L (P ++ [3]) k, bumpHead_ne_nil (bumpHead L), ?_⟩
  refine ⟨0, List.replicate (k + 1) 0 ++ P, ?_⟩
  rw [List.replicate_succ, List.cons_append, List.append_assoc]

/-- Unified `Mode AR` head-elimination sweep on `1 :: (P ++ [3])` for any `a : ℕ`:
 completely drains `a` onto the right stack above `P ++ [3]`, entering `Mode BR`
 while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_any_one_three_shield_to_BR (L P : List ℕ) (a : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  have hpar : (∃ k, a = 2 * k) ∨ (∃ k, a = 2 * k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exact Or.inl ⟨a / 2, by omega⟩
    · exact Or.inr ⟨a / 2, by omega⟩
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨_, _, sweep_AR_one_even_three_shield L P k⟩
  · exact ⟨_, _, sweep_AR_one_odd_three_shield L P k⟩

/-- Complete `AR` positive-right-head `d + 1` sweep for even left-head `2 * k`:
 For every `k, d : ℕ` and `L, R' : List ℕ`, `cfg_AR ((2 * k) :: L) ((d + 1) :: R')`
 drains `2 * k` onto the right stack as `k + 1` zeros above `d :: R'`, entering `Mode BR` (`⊢⁺`). -/
private theorem sweep_AR_succ_even (L R' : List ℕ) (k d : ℕ) :
    (cfg_AR ((2 * k) :: L) ((d + 1) :: R')) [target_tm]⊢⁺
    (cfg_BR (bumpHead L) (List.replicate (k + 1) 0 ++ (d :: R'))) := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero, List.replicate, List.cons_append, List.nil_append]
    exact rule_AR_zero_succ L R' d
  | succ k' =>
    have hk : 2 * (k' + 1) = 2 * k' + 2 := by omega
    rw [hk]
    have h1 := rule_AR_add_two_succ L R' (2 * k') d
    have h2 := sweep_AR_one_even L (d :: R') k'
    exact stepPlus_trans h1 h2

/-- Complete `AR` positive-right-head `d + 1` sweep for odd left-head `2 * k + 1`:
 For every `k, d : ℕ` and `L, R' : List ℕ`, `cfg_AR ((2 * k + 1) :: L) ((d + 1) :: R')`
 drains `2 * k + 1` onto the right stack as `k + 1` zeros above `d :: R'`,
   entering `Mode BR` (`⊢⁺`). -/
private theorem sweep_AR_succ_odd (L R' : List ℕ) (k d : ℕ) :
    (cfg_AR ((2 * k + 1) :: L) ((d + 1) :: R')) [target_tm]⊢⁺
    (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 1) 0 ++ (d :: R'))) := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate, List.cons_append, List.nil_append]
    exact rule_AR_one_succ L R' d
  | succ k' =>
    have hk : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
    rw [hk]
    have h1 := rule_AR_add_two_succ L R' (2 * k' + 1) d
    have h2 := sweep_AR_one_odd L (d :: R') k'
    exact stepPlus_trans h1 h2

/-- Unified `Mode AR` head-elimination sweep on `(d + 1) :: (P ++ [3])` for any `a, d : ℕ`:
 completely drains `a` against any positive right head `d + 1` above `P ++ [3]`, entering
 `Mode BR` while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_any_succ_three_shield_to_BR (L P : List ℕ) (a d : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) ((d + 1) :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  have hpar : (∃ k, a = 2 * k) ∨ (∃ k, a = 2 * k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exact Or.inl ⟨a / 2, by omega⟩
    · exact Or.inr ⟨a / 2, by omega⟩
  have hs : ∀ k : ℕ, HasConsRightThreeShield41 (List.replicate (k + 1) 0 ++ (d :: (P ++ [3]))) := by
    intro k
    refine ⟨0, List.replicate k 0 ++ (d :: P), ?_⟩
    rw [List.replicate_succ, List.cons_append, List.append_assoc, List.cons_append]
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨bumpHead L, List.replicate (k + 1) 0 ++ (d :: (P ++ [3])),
      sweep_AR_succ_even L (P ++ [3]) k d, bumpHead_ne_nil L, hs k⟩
  · exact ⟨bumpHead (bumpHead L), List.replicate (k + 1) 0 ++ (d :: (P ++ [3])),
      sweep_AR_succ_odd L (P ++ [3]) k d, bumpHead_ne_nil (bumpHead L), hs k⟩

/-- Complete `Mode AR` even-zero-run + positive-digit sweep into `Mode BR`:
 For every `m, d, a : ℕ` and `L, P : List ℕ`,
 `cfg_AR (a :: L) (List.replicate (2 * m) 0 ++ (d + 1) :: (P ++ [3]))` shifts all `2 * m`
 leading zeros onto the left stack via `rule_AR_zero_pairs_all` and then drains the resulting
 left head against `d + 1` via `sweep_AR_any_succ_three_shield_to_BR`, entering `Mode BR`
 while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_even_zeros_succ_three_shield_to_BR (L P : List ℕ) (m a d : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate (2 * m) 0 ++ (d + 1) :: (P ++ [3]))) [target_tm]⊢⁺
        (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  have h1 := rule_AR_zero_pairs_all (a :: L) ((d + 1) :: (P ++ [3])) m
  cases m with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append]
    exact sweep_AR_any_succ_three_shield_to_BR L P a d
  | succ m' =>
    have hm : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
    rw [hm, List.replicate_succ, List.cons_append] at h1
    obtain ⟨L', R', h2, hv, hs⟩ :=
      sweep_AR_any_succ_three_shield_to_BR (List.replicate (2 * m' + 1) 0 ++ (a :: L)) P 0 d
    exact ⟨L', R', stepStar_stepPlus_stepPlus h1 h2, hv, hs⟩

/-- 2-step `Mode AR -> Mode FL -> Mode AR` contraction on `0 :: (d1 + 2) :: d2 :: R'`:
 `cfg_AR L (0 :: (d1 + 2) :: d2 :: R')` steps via `rule_AR_zero_add_two` to
 `cfg_FL (0 :: 0 :: L) (d1 :: d2 :: R')` and immediately drains `d1` via `rule_FL_drain_cons`
 to reach `cfg_AR ((d1 + 2) :: 0 :: L) (d2 :: R')` (`⊢⁺`). -/
private theorem sweep_AR_zero_add_two_cons_to_AR (L R' : List ℕ) (d1 d2 : ℕ) :
    (cfg_AR L (0 :: (d1 + 2) :: d2 :: R')) [target_tm]⊢⁺
    (cfg_AR ((d1 + 2) :: 0 :: L) (d2 :: R')) := by
  have h1 := rule_AR_zero_add_two L (d2 :: R') d1
  have h2 := rule_FL_drain_cons (0 :: L) (d2 :: R') 0 d1
  simp only [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

/-- Complete `Mode AR` odd-zero-run + `(d1 + 2)` sweep across `Mode FL` back to `Mode AR`:
 For every `m, d1, d2 : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 2) :: d2 :: (P ++ [3]))` shifts `2 * m`
 leading zeros onto `L` and contracts `0 :: (d1 + 2)` across `Mode FL` directly to
 `cfg_AR ((d1 + 2) :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3]))`,
 preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_add_two_cons_three_shield_to_AR (L P : List ℕ) (m d1 d2 : ℕ) :
    ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 2) :: d2 :: (P ++ [3]))) [target_tm]⊢⁺
      (cfg_AR ((d1 + 2) :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3])))) ∧
    ValidStack41 .AR ((d1 + 2) :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3])) ∧
    HasConsRightThreeShield41 (d2 :: (P ++ [3])) := by
  have hrep : List.replicate (2 * m + 1) 0 ++ (d1 + 2) :: d2 :: (P ++ [3]) =
      List.replicate (2 * m) 0 ++ (0 :: (d1 + 2) :: d2 :: (P ++ [3])) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  have h1 := rule_AR_zero_pairs_all L (0 :: (d1 + 2) :: d2 :: (P ++ [3])) m
  have h2 := sweep_AR_zero_add_two_cons_to_AR (List.replicate (2 * m) 0 ++ L) (P ++ [3]) d1 d2
  exact ⟨stepStar_stepPlus_stepPlus h1 h2, List.cons_ne_nil _ _, ⟨d2, P, rfl⟩⟩

/-- Complete `Mode AR` odd-zero-run + `1` sweep back to `Mode AR`:
 For every `m, d2 : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ 1 :: d2 :: (P ++ [3]))` shifts `2 * m`
 leading zeros onto `L` and consumes `0 :: 1` via `rule_AR_zero_one` to reach
 `cfg_AR (1 :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3]))`,
 preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_one_cons_three_shield_to_AR (L P : List ℕ) (m d2 : ℕ) :
    ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ 1 :: d2 :: (P ++ [3]))) [target_tm]⊢⁺
      (cfg_AR (1 :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3])))) ∧
    ValidStack41 .AR (1 :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3])) ∧
    HasConsRightThreeShield41 (d2 :: (P ++ [3])) := by
  have hrep : List.replicate (2 * m + 1) 0 ++ 1 :: d2 :: (P ++ [3]) =
      List.replicate (2 * m) 0 ++ (0 :: 1 :: d2 :: (P ++ [3])) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hrep]
  have h1 := rule_AR_zero_pairs_all L (0 :: 1 :: d2 :: (P ++ [3])) m
  have h2 := rule_AR_zero_one (List.replicate (2 * m) 0 ++ L) (d2 :: (P ++ [3]))
  exact ⟨stepStar_stepPlus_stepPlus h1 h2, List.cons_ne_nil _ _, ⟨d2, P, rfl⟩⟩

/-- Unified `Mode AR` odd-zero-run + positive-digit `(d1 + 1)` contraction back to `Mode AR`:
 For EVERY `m, d1, d2 : ℕ` (both `d1 = 0`, i.e. `1`, and `d1 = d1' + 1`, i.e. `d1' + 2`)
 and EVERY `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: d2 :: (P ++ [3]))` shifts `2 * m`
 zeros onto `L` and contracts `0 :: (d1 + 1)` directly to the uniform target
 `cfg_AR ((d1 + 1) :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3]))`,
 preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_succ_cons_three_shield_to_AR (L P : List ℕ) (m d1 d2 : ℕ) :
    ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: d2 :: (P ++ [3]))) [target_tm]⊢⁺
      (cfg_AR ((d1 + 1) :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3])))) ∧
    ValidStack41 .AR ((d1 + 1) :: 0 :: (List.replicate (2 * m) 0 ++ L)) (d2 :: (P ++ [3])) ∧
    HasConsRightThreeShield41 (d2 :: (P ++ [3])) := by
  cases d1 with
  | zero => exact sweep_AR_odd_zeros_one_cons_three_shield_to_AR L P m d2
  | succ d1' => exact sweep_AR_odd_zeros_add_two_cons_three_shield_to_AR L P m d1' d2

/-- Complete two-segment `Mode AR` odd-zero-run + `(d1 + 1) :: (d2 + 1)` contraction into `Mode BR`:
 For every `m, d1, d2 : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: (d2 + 1) :: (P ++ [3]))`
 sweeps `2 * m` zeros, contracts `0 :: (d1 + 1)` onto `L` as `d1 + 1`, and immediately drains
 `d1 + 1` against `d2 + 1` via `sweep_AR_any_succ_three_shield_to_BR`, entering `Mode BR`
 while preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_succ_succ_three_shield_to_BR (L P : List ℕ) (m d1 d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: (d2 + 1) :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  obtain ⟨h1, _, _⟩ := sweep_AR_odd_zeros_succ_cons_three_shield_to_AR L P m d1 (d2 + 1)
  obtain ⟨L', R', h2, hv, hs⟩ :=
    sweep_AR_any_succ_three_shield_to_BR (0 :: (List.replicate (2 * m) 0 ++ L)) P (d1 + 1) d2
  exact ⟨L', R', stepPlus_trans h1 h2, hv, hs⟩

/-- Unified parity-independent `Mode AR` zero-run + `(d1 + 1) :: (d2 + 1)` contraction into `Mode
  BR`:
 For EVERY zero-run length `n : ℕ` (both even `n = 2 * m` and odd `n = 2 * m + 1`),
 every `a, d1, d2 : ℕ`, and every `L, P : List ℕ`,
 `cfg_AR (a :: L) (List.replicate n 0 ++ (d1 + 1) :: (d2 + 1) :: (P ++ [3]))`
 sweeps all `n` leading zeros and enters `Mode BR` in `⊢⁺` while preserving both
 `ValidStack41` and `HasConsRightThreeShield41`. -/
private theorem sweep_AR_any_zeros_succ_succ_three_shield_to_BR (L P : List ℕ) (n a d1 d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++ (d1 + 1) :: (d2 + 1) :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  have hpar : (∃ m, n = 2 * m) ∨ (∃ m, n = 2 * m + 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact Or.inl ⟨n / 2, by omega⟩
    · exact Or.inr ⟨n / 2, by omega⟩
  rcases hpar with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact sweep_AR_even_zeros_succ_three_shield_to_BR L ((d2 + 1) :: P) m a d1
  · exact sweep_AR_odd_zeros_succ_succ_three_shield_to_BR (a :: L) P m d1 d2

/-- Complete two-segment `Mode AR` odd-zero-run + `(d1 + 1) :: 1` contraction into `Mode BR`:
 For every `m, d1 : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: 1 :: (P ++ [3]))`
 sweeps `2 * m` zeros, contracts `0 :: (d1 + 1)` onto `L`, and drains `d1 + 1` against `1`
 into `Mode BR`, preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_succ_one_three_shield_to_BR (L P : List ℕ) (m d1 : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: 1 :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_odd_zeros_succ_succ_three_shield_to_BR L P m d1 0

/-- Parity-independent `Mode AR` zero-run + `(d1 + 1) :: 1` contraction into `Mode BR`:
 For every `n, a, d1 : ℕ` and `L, P : List ℕ`,
 `cfg_AR (a :: L) (List.replicate n 0 ++ (d1 + 1) :: 1 :: (P ++ [3]))`
 sweeps all `n` leading zeros and enters `Mode BR` in `⊢⁺` while preserving both
 `ValidStack41` and `HasConsRightThreeShield41`. -/
private theorem sweep_AR_any_zeros_succ_one_three_shield_to_BR (L P : List ℕ) (n a d1 : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++ (d1 + 1) :: 1 :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_any_zeros_succ_succ_three_shield_to_BR L P n a d1 0

/-- Complete two-segment `Mode AR` odd-zero-run + `1 :: (d2 + 1)` contraction into `Mode BR`:
 For every `m, d2 : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ 1 :: (d2 + 1) :: (P ++ [3]))`
 sweeps `2 * m` zeros, contracts `0 :: 1` onto `L`, and drains `1` against `d2 + 1`
 into `Mode BR`, preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_one_succ_three_shield_to_BR (L P : List ℕ) (m d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ 1 :: (d2 + 1) :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_odd_zeros_succ_succ_three_shield_to_BR L P m 0 d2

/-- Parity-independent `Mode AR` zero-run + `1 :: (d2 + 1)` contraction into `Mode BR`:
 For every `n, a, d2 : ℕ` and `L, P : List ℕ`,
 `cfg_AR (a :: L) (List.replicate n 0 ++ 1 :: (d2 + 1) :: (P ++ [3]))`
 sweeps all `n` leading zeros and enters `Mode BR` in `⊢⁺` while preserving both
 `ValidStack41` and `HasConsRightThreeShield41`. -/
private theorem sweep_AR_any_zeros_one_succ_three_shield_to_BR (L P : List ℕ) (n a d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++ 1 :: (d2 + 1) :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_any_zeros_succ_succ_three_shield_to_BR L P n a 0 d2

/-- Complete two-segment `Mode AR` odd-zero-run + `1 :: 1` contraction into `Mode BR`:
 For every `m : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ 1 :: 1 :: (P ++ [3]))`
 sweeps `2 * m` zeros, contracts `0 :: 1` onto `L`, and drains `1` against `1`
 into `Mode BR`, preserving both `ValidStack41` and `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_one_one_three_shield_to_BR (L P : List ℕ) (m : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++ 1 :: 1 :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_odd_zeros_one_succ_three_shield_to_BR L P m 0

/-- Parity-independent `Mode AR` zero-run + `1 :: 1` contraction into `Mode BR`:
 For every `n, a : ℕ` and `L, P : List ℕ`,
 `cfg_AR (a :: L) (List.replicate n 0 ++ 1 :: 1 :: (P ++ [3]))`
 sweeps all `n` leading zeros and enters `Mode BR` in `⊢⁺` while preserving both
 `ValidStack41` and `HasConsRightThreeShield41`. -/
private theorem sweep_AR_any_zeros_one_one_three_shield_to_BR (L P : List ℕ) (n a : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++ 1 :: 1 :: (P ++ [3])))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_any_zeros_one_succ_three_shield_to_BR L P n a 0

/-- Two-parameter `Mode AR` odd-zero-run + `(d1 + 1)` + even-zero-run + `(d2 + 1)` contraction into
  `Mode BR`:
 For every `m, k, d1, d2 : ℕ` and `L, P : List ℕ`,
 `cfg_AR L (List.replicate (2 * m + 1) 0 ++ (d1 + 1) :: (List.replicate (2 * k) 0 ++ (d2 + 1) :: (P
   ++ [3])))`
 sweeps `2 * m` zeros, contracts `0 :: (d1 + 1)` onto `L`, sweeps all `2 * k` intermediate zeros,
 and drains against `d2 + 1` into `Mode BR`, preserving both `ValidStack41` and
 `HasConsRightThreeShield41` (`⊢⁺`). -/
private theorem sweep_AR_odd_zeros_succ_even_zeros_succ_three_shield_to_BR (L P : List ℕ)
    (m k d1 d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++
          (d1 + 1) :: (List.replicate (2 * k) 0 ++ (d2 + 1) :: (P ++ [3]))))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append]
    exact sweep_AR_odd_zeros_succ_succ_three_shield_to_BR L P m d1 d2
  | succ k' =>
    have hrep : List.replicate (2 * (k' + 1)) 0 ++ (d2 + 1) :: (P ++ [3]) =
        0 :: ((List.replicate (2 * k' + 1) 0 ++ (d2 + 1) :: P) ++ [3]) := by
      have hk : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [hk, List.replicate_succ, List.cons_append, List.append_assoc, List.cons_append]
    obtain ⟨h1, _, _⟩ :=
      sweep_AR_odd_zeros_succ_cons_three_shield_to_AR L
        (List.replicate (2 * k' + 1) 0 ++ (d2 + 1) :: P) m d1 0
    rw [← hrep] at h1
    obtain ⟨L', R', h2, hv, hs⟩ :=
      sweep_AR_even_zeros_succ_three_shield_to_BR (0 :: (List.replicate (2 * m) 0 ++ L)) P
        (k' + 1) (d1 + 1) d2
    exact ⟨L', R', stepPlus_trans h1 h2, hv, hs⟩

/-- Parity-independent two-parameter `Mode AR` zero-run + `(d1 + 1)` + even-zero-run + `(d2 + 1)`
 contraction into `Mode BR`:
 For EVERY `n, k, a, d1, d2 : ℕ` (both even `n = 2 * m` and odd `n = 2 * m + 1`) and EVERY
 `L, P : List ℕ`,
 `cfg_AR (a :: L) (List.replicate n 0 ++ (d1 + 1) :: (List.replicate (2 * k) 0 ++ (d2 + 1) :: (P ++
   [3])))`
 sweeps all leading zeros and enters `Mode BR` in `⊢⁺` while preserving both
 `ValidStack41` and `HasConsRightThreeShield41`. -/
private theorem sweep_AR_any_zeros_succ_even_zeros_succ_three_shield_to_BR (L P : List ℕ)
    (n k a d1 d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++
          (d1 + 1) :: (List.replicate (2 * k) 0 ++ (d2 + 1) :: (P ++ [3]))))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' := by
  have hpar : (∃ m, n = 2 * m) ∨ (∃ m, n = 2 * m + 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact Or.inl ⟨n / 2, by omega⟩
    · exact Or.inr ⟨n / 2, by omega⟩
  rcases hpar with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hassoc : List.replicate (2 * k) 0 ++ (d2 + 1) :: (P ++ [3]) =
        (List.replicate (2 * k) 0 ++ (d2 + 1) :: P) ++ [3] := by
      rw [List.append_assoc, List.cons_append]
    rw [hassoc]
    exact sweep_AR_even_zeros_succ_three_shield_to_BR L
      (List.replicate (2 * k) 0 ++ (d2 + 1) :: P) m a d1
  · exact sweep_AR_odd_zeros_succ_even_zeros_succ_three_shield_to_BR (a :: L) P m k d1 d2

/-- Two-parameter `Mode AR` odd-zero-run + `1` + even-zero-run + `(d2 + 1)` contraction into `Mode
  BR`:
 Specializes `sweep_AR_odd_zeros_succ_even_zeros_succ_three_shield_to_BR` to `d1 = 0`. -/
private theorem sweep_AR_odd_zeros_one_even_zeros_succ_three_shield_to_BR (L P : List ℕ)
    (m k d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++
          1 :: (List.replicate (2 * k) 0 ++ (d2 + 1) :: (P ++ [3]))))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_odd_zeros_succ_even_zeros_succ_three_shield_to_BR L P m k 0 d2

/-- Parity-independent two-parameter `Mode AR` zero-run + `1` + even-zero-run + `(d2 + 1)`
 contraction into `Mode BR`:
 Specializes `sweep_AR_any_zeros_succ_even_zeros_succ_three_shield_to_BR` to `d1 = 0`. -/
private theorem sweep_AR_any_zeros_one_even_zeros_succ_three_shield_to_BR (L P : List ℕ)
    (n k a d2 : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++
          1 :: (List.replicate (2 * k) 0 ++ (d2 + 1) :: (P ++ [3]))))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_any_zeros_succ_even_zeros_succ_three_shield_to_BR L P n k a 0 d2

/-- Two-parameter `Mode AR` odd-zero-run + `1` + even-zero-run + `1` contraction into `Mode BR`:
 Specializes `sweep_AR_odd_zeros_one_even_zeros_succ_three_shield_to_BR` to `d2 = 0`. -/
private theorem sweep_AR_odd_zeros_one_even_zeros_one_three_shield_to_BR (L P : List ℕ)
    (m k : ℕ) :
    ∃ L' R',
      ((cfg_AR L (List.replicate (2 * m + 1) 0 ++
          1 :: (List.replicate (2 * k) 0 ++ 1 :: (P ++ [3]))))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_odd_zeros_one_even_zeros_succ_three_shield_to_BR L P m k 0

/-- Parity-independent two-parameter `Mode AR` zero-run + `1` + even-zero-run + `1`
 contraction into `Mode BR`:
 Specializes `sweep_AR_any_zeros_one_even_zeros_succ_three_shield_to_BR` to `d2 = 0`. -/
private theorem sweep_AR_any_zeros_one_even_zeros_one_three_shield_to_BR (L P : List ℕ)
    (n k a : ℕ) :
    ∃ L' R',
      ((cfg_AR (a :: L) (List.replicate n 0 ++
          1 :: (List.replicate (2 * k) 0 ++ 1 :: (P ++ [3]))))
        [target_tm]⊢⁺ (cfg_BR L' R')) ∧
      ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R' :=
  sweep_AR_any_zeros_one_even_zeros_succ_three_shield_to_BR L P n k a 0



-- END EXPLORATORY DEFINITIONS AND LEMMAS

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
  Or.inr ⟨.FL_0, .AR, 0, id, fun L => 2 :: L, fun s => by simp,
    fun z L R => rule_FL_cons_zero L (z :: R) 0⟩

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_finite, audit_modes_valid,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF
