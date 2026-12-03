/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`.

Two-mode bounded-digit (`d <= 5`) stack odometer closed under even-peel and zero-drain
contractions (`peel_D_even`, `drain_D_zeros`, `drain_D_aux_zeros`, `peel_D_aux_even`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 0
private def B : Fin 6 := 4
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 5
private def F : Fin 6 := 1

@[simp] private theorem multiStep_zero (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 0 = some c :=
  rfl
@[simp] private theorem multiStep_one (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 1 = step M c
  := rfl

private theorem multiStep_succ (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  simp only [multiStep, Function.iterate_succ_apply']

private theorem multiStep_add (M : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : ℕ) :
    multiStep M c₁ (n + m) = (multiStep M c₁ n).bind (fun c₂ => multiStep M c₂ m) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Nat.add_succ, multiStep_succ, ih, Option.bind_assoc]
    simp_rw [multiStep_succ]

private theorem multiStep_trans (M : Machine Γ Λ) (c₁ c₂ c₃ : Cfg Γ Λ) (n m : ℕ)
    (h₁ : (c₁) [M]⊢^{n} (c₂)) (h₂ : (c₂) [M]⊢^{m} (c₃)) :
    (c₁) [M]⊢^{n+m} (c₃) := by
  rw [multiStep_add, h₁]; simp [h₂]

@[simp] private theorem pow_zero_list (u : List (Fin 2)) : u ^ (0 : Nat) = [] := rfl
@[simp] private theorem pow_succ_list (u : List (Fin 2)) (n : Nat) : u ^ (n + 1) = u ++ u ^ n := rfl
@[simp] private theorem nil_append_list (l : List (Fin 2)) : ([] : List (Fin 2)) ++ l = l := rfl
@[simp] private theorem cons_append_list (x : Fin 2) (xs ys : List (Fin 2)) : (x :: xs) ++ ys = x
  :: (xs ++ ys) := rfl
@[simp] private theorem append_nil_list (l : List (Fin 2)) : l ++ [] = l := List.append_nil l
@[simp] private theorem listblank_append_nil (b : ListBlank (Fin 2)) : ([] : List (Fin 2)) +>
  b = b := rfl
@[simp] private theorem listblank_append_cons (x : Fin 2) (xs : List (Fin 2)) (b : ListBlank (Fin
  2)) :
    (x :: xs) +> b = x >> (xs +> b) := rfl
@[simp] private theorem zero_cons_default : (0 : Fin 2) >> default = default := by
  apply Turing.ListBlank.ext; intro i; cases i <;> rfl
@[simp] private theorem default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
@[simp] private theorem default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
@[simp] private theorem init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

-- ============================================================================
-- Digit-Stack Encodings (stride = 1, offset = 1, sep = 1)
-- ============================================================================

private def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

private def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

@[simp] private theorem encLeft_nil : encLeft1 [] = default := rfl
private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft1 (a :: L) = ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight1 [] = default := rfl
private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight1 (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0) := rfl

private theorem encLeft_zero (L : List ℕ) :
    encLeft1 (0 :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft1 L := rfl

private theorem encRight_zero (R : List ℕ) :
    encRight1 (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight1 R := rfl

private theorem encLeft_succ (a : ℕ) (L : List ℕ) :
    encLeft1 ((a + 1) :: L) = (1 : Fin 2) >> encLeft1 (a :: L) := rfl

private theorem encRight_succ (d : ℕ) (R : List ℕ) :
    encRight1 ((d + 1) :: R) = (1 : Fin 2) >> encRight1 (d :: R) := rfl

private theorem encRight_nil_tail : (encRight1 []).tail = default := by
  rw [encRight_nil]; exact default_tail

private theorem encRight_cons_tail (d : ℕ) (R : List ℕ) :
    (encRight1 (d :: R)).tail = (([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encRight1 R) := by
  rw [encRight_cons]
  change ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encRight1 R))).tail = _
  exact Turing.ListBlank.tail_cons 1 _

private theorem encRight_zero_tail (R : List ℕ) :
    (encRight1 (0 :: R)).tail = (0 : Fin 2) >> encRight1 R := by
  rw [encRight_zero]; exact Turing.ListBlank.tail_cons 1 _

private theorem encRight_succ_tail (d : ℕ) (R : List ℕ) :
    (encRight1 ((d + 1) :: R)).tail = encRight1 (d :: R) := by
  rw [encRight_succ]; exact Turing.ListBlank.tail_cons 1 _

private def incTop : List ℕ → List ℕ
  | [] => [0]
  | a :: L => (a + 1) :: L

private theorem one_cons_encLeft1 (L : List ℕ) :
    (1 : Fin 2) >> encLeft1 L = encLeft1 (incTop L) := by
  cases L with
  | nil => simp [incTop, encLeft_zero]
  | cons a Lt => rfl

private def addTop : ℕ → List ℕ → List ℕ
  | 0, L => L
  | d + 1, L => incTop (addTop d L)

private theorem ones_append_encLeft1 (d : ℕ) (L : List ℕ) :
    (([1] : List (Fin 2)) ^ d) +> encLeft1 L = encLeft1 (addTop d L) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      encLeft1 L) = encLeft1 (incTop (addTop d L))
    rw [ih, one_cons_encLeft1]

private theorem addTop_cons (d a : ℕ) (L : List ℕ) :
    addTop d (a :: L) = (a + d) :: L := by
  induction d with
  | zero => simp [addTop]
  | succ d ih => simp [addTop, ih, incTop, Nat.add_assoc]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil,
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

-- ============================================================================
-- Stack Modes and Configuration Families (2 Modes)
-- ============================================================================

private inductive StackMode
  | D_left
  | B_right
  deriving DecidableEq

private def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) <{{D}} (encRight1 R)

private def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encLeft1 L) {{C}}> (encRight1 R).tail

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .D_left, L, R => cfg_D L R
  | .B_right, L, R => cfg_B L R

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

private def ReachesStackOrHalt (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((cfg) [target_tm]⊢⁺ (cfg')) ∧
          (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)

private theorem reaches_trans {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h₁ : (c₁) [target_tm]⊢⁺ (c₂))
    (h₂ : ReachesStackOrHalt c₂) : ReachesStackOrHalt c₁ := by
  rcases h₂ with ⟨c₃, h₂₃, h₃⟩
  exact ⟨c₃, stepPlus_trans h₁ h₂₃, h₃⟩

private theorem reaches_of_D {c : Cfg (Fin 2) (Fin 6)} (L R : List ℕ) (h : (c) [target_tm]⊢⁺ (cfg_D
  L R)) :
    ReachesStackOrHalt c :=
  ⟨cfg_D L R, h, Or.inl ⟨.D_left, L, R, rfl⟩⟩

private theorem reaches_of_B {c : Cfg (Fin 2) (Fin 6)} (L R : List ℕ) (h : (c) [target_tm]⊢⁺ (cfg_B
  L R)) :
    ReachesStackOrHalt c :=
  ⟨cfg_B L R, h, Or.inl ⟨.B_right, L, R, rfl⟩⟩

-- ============================================================================
-- Direct Transitions for D_left and B_right Shift
-- ============================================================================

private theorem step_D_left (L R : List ℕ) : ReachesStackOrHalt (cfg_D L R) := by
  rcases L with _ | ⟨a, Lt⟩
  · rcases R with _ | ⟨d, Rt⟩
    · have h_halt : (cfg_D [] []) [target_tm]⊢⁺ ((encLeft1 [0]) {{B}}> default) := by
        unfold cfg_D
        rw [encLeft_nil, encRight_nil, encLeft_zero]
        execute 1
      exact ⟨_, h_halt, Or.inr (by simp [step, B, target_tm])⟩
    · apply reaches_of_B [0] (d :: Rt)
      unfold cfg_D cfg_B
      rw [encLeft_nil, encLeft_zero]
      rcases d with _ | d
      · rw [encRight_zero_tail, encRight_zero]; execute 2
      · rw [encRight_succ_tail, encRight_succ]; execute 2
  · rcases a with _ | _ | a
    · rcases R with _ | ⟨d, Rt⟩
      · apply reaches_of_D Lt [1]
        unfold cfg_D
        rw [encLeft_zero, encRight_nil, encRight_succ 0 [], encRight_zero]
        execute 4
      · apply reaches_of_D Lt ((d + 2) :: Rt)
        unfold cfg_D
        rw [encLeft_zero, encRight_succ (d + 1), encRight_succ d]
        rcases d with _ | d
        · rw [encRight_zero]; execute 4
        · rw [encRight_succ]; execute 4
    · apply reaches_of_B (incTop Lt) (0 :: R)
      unfold cfg_D cfg_B
      rw [encLeft_succ 0 Lt, encLeft_zero Lt, ← one_cons_encLeft1 Lt, encRight_zero_tail R]
      execute 6
    · apply reaches_of_D (a :: Lt) (0 :: R)
      unfold cfg_D
      rw [encLeft_succ (a + 1) Lt, encLeft_succ a Lt, encRight_zero R]
      execute 4

private theorem ones_append_one_cons (d : ℕ) (s : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> s) =
    (([1] : List (Fin 2)) ^ (d + 1)) +> s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> s)) =
           (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> s)
    rw [ih]

private theorem step_B_shift (d : ℕ) (s_left s_right : ListBlank (Fin 2)) :
    (s_left {{B}}> ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> s_right))) [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> s_left)) {{A}}> s_right) := by
  induction d generalizing s_left with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 2
  | succ d ih =>
    change (s_left {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> s_right)))) [target_tm]⊢⁺ _
    have h3 : (s_left {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> s_right))))
        [target_tm]⊢⁺ (((1 : Fin 2) >> s_left) {{B}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> s_right)))) := by
      execute 3
    have h_end := ih ((1 : Fin 2) >> s_left)
    change (((1 : Fin 2) >> s_left) {{B}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> s_right)))) [target_tm]⊢⁺ _ at h_end
    rw [ones_append_one_cons] at h_end
    exact stepPlus_trans h3 h_end

private theorem step_C_shift (d : ℕ) (s_left s_right : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> s_left) {{C}}> ((([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> s_right))) [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> s_left)) {{A}}> s_right) := by
  induction d generalizing s_left with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    execute 1
  | succ d ih =>
    change (((0 : Fin 2) >> s_left) {{C}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> s_right)))) [target_tm]⊢⁺ _
    have h3 : (((0 : Fin 2) >> s_left) {{C}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      ((0 : Fin 2) >> s_right))))
        [target_tm]⊢⁺ (((0 : Fin 2) >> (1 : Fin 2) >> s_left) {{C}}> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> s_right))) := by
      execute 3
    have h_end := ih ((1 : Fin 2) >> s_left)
    rw [ones_append_one_cons] at h_end
    exact stepPlus_trans h3 h_end

-- ============================================================================
-- 00-Drain Auxiliary System (D_aux / B_aux)
-- ============================================================================

private def encEvenRight (d₂ : ℕ) (R₃ : List ℕ) : List ℕ → ListBlank (Fin 2)
  | [] => (0 : Fin 2) >> encRight1 (d₂ :: R₃)
  | e :: Et => (([1] : List (Fin 2)) ^ (2 * e + 1)) +> ((0 : Fin 2) >> encEvenRight d₂ R₃ Et)

private def cfg_D_aux (d₂ : ℕ) (R₃ : List ℕ) (L E : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) <{{D}} (encEvenRight d₂ R₃ E)

private def cfg_B_aux (d₂ : ℕ) (R₃ : List ℕ) (L E : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (encEvenRight d₂ R₃ E)

private theorem encEvenRight_nil (d₂ : ℕ) (R₃ : List ℕ) :
    encEvenRight d₂ R₃ [] = (0 : Fin 2) >> encRight1 (d₂ :: R₃) := rfl

private theorem encEvenRight_zero (d₂ : ℕ) (R₃ : List ℕ) (Et : List ℕ) :
    encEvenRight d₂ R₃ (0 :: Et) = (1 : Fin 2) >> (0 : Fin 2) >> encEvenRight d₂ R₃ Et := rfl

private theorem encEvenRight_succ (d₂ : ℕ) (R₃ : List ℕ) (e : ℕ) (Et : List ℕ) :
    encEvenRight d₂ R₃ ((e + 1) :: Et) = (1 : Fin 2) >> (1 : Fin 2) >> encEvenRight d₂ R₃ (e :: Et)
      := rfl

private theorem step_D_aux_nil_nil (d₂ : ℕ) (R₃ : List ℕ) :
    ReachesStackOrHalt (cfg_D_aux d₂ R₃ [] []) := by
  have h_halt : (cfg_D_aux d₂ R₃ [] []) [target_tm]⊢⁺
      ((encLeft1 [0]) {{B}}> ((0 : Fin 2) >> encRight1 (d₂ :: R₃))) := by
    unfold cfg_D_aux
    rw [encLeft_nil, encEvenRight_nil, encLeft_zero]
    execute 1
  exact ⟨_, h_halt, Or.inr (by simp [step, B, target_tm])⟩

private theorem step_D_aux_nil_cons (d₂ : ℕ) (R₃ : List ℕ) (e : ℕ) (Et : List ℕ) :
    (cfg_D_aux d₂ R₃ [] (e :: Et)) [target_tm]⊢⁺ (cfg_B_aux d₂ R₃ [0] (e :: Et)) := by
  unfold cfg_D_aux cfg_B_aux
  rw [encLeft_nil, encLeft_zero]
  execute 1

private theorem step_D_aux_zero_nil (d₂ : ℕ) (R₃ : List ℕ) (Lt : List ℕ) :
    (cfg_D_aux d₂ R₃ (0 :: Lt) []) [target_tm]⊢⁺ (cfg_D Lt (1 :: d₂ :: R₃)) := by
  unfold cfg_D_aux cfg_D
  rw [encLeft_zero Lt, encEvenRight_nil, encRight_succ 0 (d₂ :: R₃), encRight_zero (d₂ :: R₃)]
  execute 4

private theorem step_D_aux_zero_cons (d₂ : ℕ) (R₃ : List ℕ) (Lt : List ℕ) (e : ℕ) (Et : List ℕ) :
    (cfg_D_aux d₂ R₃ (0 :: Lt) (e :: Et)) [target_tm]⊢⁺ (cfg_D_aux d₂ R₃ Lt ((e + 1) :: Et)) := by
  unfold cfg_D_aux
  rw [encLeft_zero Lt, encEvenRight_succ d₂ R₃ e Et]
  rcases e with _ | e
  · rw [encEvenRight_zero]; execute 4
  · rw [encEvenRight_succ]; execute 4

private theorem step_D_aux_one (d₂ : ℕ) (R₃ : List ℕ) (Lt E : List ℕ) :
    (cfg_D_aux d₂ R₃ (1 :: Lt) E) [target_tm]⊢⁺ (cfg_B_aux d₂ R₃ (incTop Lt) (0 :: E)) := by
  unfold cfg_D_aux cfg_B_aux
  rw [encLeft_succ 0 Lt, encLeft_zero Lt, ← one_cons_encLeft1 Lt, encEvenRight_zero]
  execute 5

private theorem step_D_aux_add_two (d₂ : ℕ) (R₃ : List ℕ) (a : ℕ) (Lt E : List ℕ) :
    (cfg_D_aux d₂ R₃ ((a + 2) :: Lt) E) [target_tm]⊢⁺ (cfg_D_aux d₂ R₃ (a :: Lt) (0 :: E)) := by
  unfold cfg_D_aux
  rw [encLeft_succ (a + 1) Lt, encLeft_succ a Lt, encEvenRight_zero]
  execute 4

private theorem step_B_aux_shift_A (d₂ : ℕ) (R₃ : List ℕ) (a : ℕ) (Lt : List ℕ) (e : ℕ) (Et : List
  ℕ) :
    (cfg_B_aux d₂ R₃ (a :: Lt) (e :: Et)) [target_tm]⊢⁺
    ((encLeft1 (0 :: (a + 2 * e) :: Lt)) {{A}}> (encEvenRight d₂ R₃ Et)) := by
  unfold cfg_B_aux
  change ((encLeft1 (a :: Lt)) {{B}}> ((([1] : List (Fin 2)) ^ (2 * e + 1)) +>
    ((0 : Fin 2) >> encEvenRight d₂ R₃ Et))) [target_tm]⊢⁺ _
  have h1 := step_B_shift (2 * e) (encLeft1 (a :: Lt)) (encEvenRight d₂ R₃ Et)
  rw [ones_append_encLeft1, addTop_cons, ← encLeft_zero] at h1
  exact h1

private theorem step_B_aux_cons_one_nil (d₂ : ℕ) (R₃ : List ℕ) (a : ℕ) (Lt : List ℕ) (e : ℕ) :
    ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e, 1]) := by
  refine ⟨cfg_B_aux d₂ R₃ (4 :: (a + 2 * e) :: Lt) [], ?_,
    Or.inr (by simp [cfg_B_aux, encEvenRight_nil, step, B, target_tm])⟩
  apply stepPlus_trans (step_B_aux_shift_A d₂ R₃ a Lt e [1])
  unfold cfg_B_aux
  rw [encEvenRight_succ d₂ R₃ 0 [], encEvenRight_zero d₂ R₃ []]
  rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
  execute 4

private theorem step_B_aux_cons_zero (d₂ : ℕ) (R₃ : List ℕ) (a : ℕ) (Lt : List ℕ) (e : ℕ) (Et :
  List ℕ) :
    (cfg_B_aux d₂ R₃ (a :: Lt) (e :: 0 :: Et)) [target_tm]⊢⁺
    (cfg_D_aux d₂ R₃ (0 :: (a + 2 * e) :: Lt) (0 :: Et)) := by
  apply stepPlus_trans (step_B_aux_shift_A d₂ R₃ a Lt e (0 :: Et))
  unfold cfg_D_aux
  rw [encEvenRight_zero, encLeft_zero]
  execute 3

private theorem step_B_aux_cons_one (d₂ : ℕ) (R₃ : List ℕ) (a : ℕ) (Lt : List ℕ) (e : ℕ) (Et : List
  ℕ) :
    (cfg_B_aux d₂ R₃ (a :: Lt) (e :: 1 :: Et)) [target_tm]⊢⁺
    (cfg_B_aux d₂ R₃ (4 :: (a + 2 * e) :: Lt) Et) := by
  apply stepPlus_trans (step_B_aux_shift_A d₂ R₃ a Lt e (1 :: Et))
  unfold cfg_B_aux
  rw [encEvenRight_succ d₂ R₃ 0 Et, encEvenRight_zero d₂ R₃ Et]
  rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
  execute 4

private theorem step_B_aux_cons_add_two (d₂ : ℕ) (R₃ : List ℕ) (a : ℕ) (Lt : List ℕ) (e k : ℕ) (Et
  : List ℕ) :
    (cfg_B_aux d₂ R₃ (a :: Lt) (e :: (k + 2) :: Et)) [target_tm]⊢⁺
    (cfg_D_aux d₂ R₃ (4 :: (a + 2 * e) :: Lt) (k :: Et)) := by
  apply stepPlus_trans (step_B_aux_shift_A d₂ R₃ a Lt e ((k + 2) :: Et))
  unfold cfg_D_aux
  rw [encEvenRight_succ d₂ R₃ (k + 1) Et, encEvenRight_succ d₂ R₃ k Et]
  rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
  rcases k with _ | k
  · rw [encEvenRight_zero]; execute 3
  · rw [encEvenRight_succ]; execute 3

-- ============================================================================
-- Cycle Functions and Termination Measures
-- ============================================================================

private def cycleTail : List ℕ → Option (List ℕ)
  | [] => none
  | [_] => none
  | e :: 0 :: Et => some (1 :: 0 :: (List.replicate e 0 ++ (1 :: Et)))
  | e :: 1 :: rest' => (cycleTail rest').map (fun Y => 1 :: 0 :: (List.replicate e 0 ++ Y))
  | e :: (k + 2) :: Et => some (1 :: 0 :: (List.replicate e 0 ++ (1 :: 0 :: k :: Et)))

private def cycleStep (b₀ : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | 0 :: Et => some (1 :: (List.replicate b₀ 0 ++ (1 :: Et)))
  | 1 :: rest' => (cycleTail rest').map (fun Y => 1 :: (List.replicate b₀ 0 ++ Y))
  | (k + 2) :: Et => some (1 :: (List.replicate b₀ 0 ++ (1 :: 0 :: k :: Et)))

private def excess : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x - 1) + excess xs

private def w52 : List ℕ → ℕ
  | [] => 0
  | 0 :: xs => 2 + w52 xs
  | (_ + 1) :: xs => 5 + w52 xs

private def strip01 : List ℕ → List ℕ
  | 0 :: 1 :: xs => strip01 xs
  | xs => xs

private def bonus : List ℕ → ℕ
  | (_ + 1) :: _ => 3
  | _ => 0

private def measureQ (Q : List ℕ) : ℕ := w52 Q + bonus Q

private def measureE : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | _ :: 0 :: Et => measureQ (strip01 Et) + 1
  | _ :: (_ + 1) :: rest' => measureQ (strip01 rest')

private theorem excess_replicate_zero (n : ℕ) (xs : List ℕ) :
    excess (List.replicate n 0 ++ xs) = excess xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, excess, ih]

private theorem strip01_of_not01 (xs : List ℕ) (h : ∀ rt, xs = 0 :: 1 :: rt → False) :
    strip01 xs = xs := by
  cases xs with
  | nil => rfl
  | cons a rt =>
    cases a with
    | zero =>
      cases rt with
      | nil => rfl
      | cons b rt' =>
        cases b with
        | zero => rfl
        | succ b =>
          cases b with
          | zero => exact False.elim (h rt' rfl)
          | succ b => rfl
    | succ a => rfl

private theorem w52_strip01_le (xs : List ℕ) : w52 (strip01 xs) ≤ w52 xs := by
  induction xs using strip01.induct with
  | case1 xs ih => simp only [strip01, w52]; omega
  | case2 xs h => rw [strip01_of_not01 xs h]

private theorem cycleTail_shape {rest Y : List ℕ} (h : cycleTail rest = some Y) :
    ∃ Y_tail, Y = 1 :: 0 :: Y_tail ∧ excess Y ≤ excess rest := by
  induction rest using cycleTail.induct generalizing Y with
  | case1 => simp [cycleTail] at h
  | case2 _ => simp [cycleTail] at h
  | case3 e Et =>
    simp only [cycleTail, Option.some.injEq] at h; subst h
    refine ⟨List.replicate e 0 ++ (1 :: Et), rfl, ?_⟩
    simp [excess, excess_replicate_zero]
  | case4 e rest' ih =>
    simp only [cycleTail, Option.map_eq_some_iff] at h
    rcases h with ⟨Y_sub, hsub, rfl⟩
    rcases ih hsub with ⟨Yt, _, hex⟩
    refine ⟨List.replicate e 0 ++ Y_sub, rfl, ?_⟩
    simp only [excess, excess_replicate_zero]; omega
  | case5 e k Et =>
    simp only [cycleTail, Option.some.injEq] at h; subst h
    refine ⟨List.replicate e 0 ++ (1 :: 0 :: k :: Et), rfl, ?_⟩
    simp only [excess, excess_replicate_zero]; omega

private theorem cycleTail_w52_bound {rest Y : List ℕ} (h : cycleTail rest = some Y)
    (hex : excess Y = excess rest) :
    ∃ Y_tail, Y = 1 :: Y_tail ∧ w52 Y_tail ≤ w52 rest + 3 ∧
      (∀ x rt, rest = (x + 1) :: rt →
        (∃ Z, Y_tail = 0 :: 0 :: Z) ∧ w52 Y_tail ≤ w52 rest + 2) := by
  induction rest using cycleTail.induct generalizing Y with
  | case1 => simp [cycleTail] at h
  | case2 _ => simp [cycleTail] at h
  | case3 e Et =>
    simp only [cycleTail, Option.some.injEq] at h; subst h
    simp only [excess, excess_replicate_zero] at hex
    refine ⟨0 :: (List.replicate e 0 ++ (1 :: Et)), rfl, ?_, ?_⟩
    · rcases e with _ | _ | e
      · simp only [w52, List.replicate, List.nil_append]; omega
      · simp only [w52, List.replicate, List.cons_append, List.nil_append]; omega
      · omega
    · intro x rt hcons; injection hcons with he _; subst he
      rcases x with _ | x
      · refine ⟨⟨1 :: Et, rfl⟩, ?_⟩
        simp only [w52, List.replicate, List.cons_append, List.nil_append]; omega
      · omega
  | case4 e rest' ih =>
    simp only [cycleTail, Option.map_eq_some_iff] at h
    rcases h with ⟨Y_sub, hsub, rfl⟩
    rcases cycleTail_shape hsub with ⟨_, _, hex_sub_le⟩
    simp only [excess, excess_replicate_zero] at hex
    have hex_sub : excess Y_sub = excess rest' := by omega
    rcases ih hsub hex_sub with ⟨Y_sub_tail, rfl, hw_sub, _⟩
    refine ⟨0 :: (List.replicate e 0 ++ (1 :: Y_sub_tail)), rfl, ?_, ?_⟩
    · rcases e with _ | _ | e
      · simp only [w52, List.replicate, List.nil_append] at hw_sub ⊢; omega
      · simp only [w52, List.replicate, List.cons_append, List.nil_append] at hw_sub ⊢; omega
      · omega
    · intro x rt hcons; injection hcons with he _; subst he
      rcases x with _ | x
      · refine ⟨⟨1 :: Y_sub_tail, rfl⟩, ?_⟩
        simp only [w52, List.replicate, List.cons_append, List.nil_append] at hw_sub ⊢; omega
      · omega
  | case5 e k Et =>
    simp only [cycleTail, Option.some.injEq] at h; subst h
    simp only [excess, excess_replicate_zero] at hex
    omega

private theorem bonus_le_three (xs : List ℕ) : bonus xs ≤ 3 := by
  rcases xs with _ | ⟨_ | _, _⟩ <;> simp [bonus]

private theorem measureQ_cycleTail_lt {rest Y : List ℕ} (h : cycleTail rest = some Y)
    (hex : excess Y = excess rest) :
    ∃ Y_tail, Y = 1 :: Y_tail ∧ measureQ (strip01 Y_tail) < measureQ (strip01 rest) := by
  induction rest using strip01.induct generalizing Y with
  | case1 rest' ih =>
    simp only [cycleTail, Option.map_eq_some_iff, List.replicate_zero, List.nil_append] at h
    rcases h with ⟨Y_sub, hsub, rfl⟩
    rcases cycleTail_shape hsub with ⟨_, _, hex_sub_le⟩
    simp only [excess] at hex
    have hex_sub : excess Y_sub = excess rest' := by omega
    rcases ih hsub hex_sub with ⟨Y_sub_tail, rfl, hlt⟩
    refine ⟨0 :: 1 :: Y_sub_tail, rfl, ?_⟩
    simpa [strip01] using hlt
  | case2 rest h_not01 =>
    have h_strip := strip01_of_not01 rest h_not01
    rcases cycleTail_w52_bound h hex with ⟨Y_tail, rfl, hw_le, h_pos⟩
    refine ⟨Y_tail, rfl, ?_⟩
    rw [h_strip]
    rcases rest with _ | ⟨a, rt⟩
    · simp [cycleTail] at h
    · rcases a with _ | a
      · rcases rt with _ | ⟨b, Et⟩
        · simp [cycleTail] at h
        · rcases b with _ | _ | k
          · simp only [cycleTail, Option.some.injEq, List.cons.injEq, true_and, List.replicate_zero,
              List.nil_append] at h;
              subst h
            have h_st : strip01 (0 :: 1 :: Et) = strip01 Et := rfl
            have hb0 : bonus (0 :: 0 :: Et) = 0 := rfl
            have hw_et := w52_strip01_le Et
            have hb_et := bonus_le_three (strip01 Et)
            rw [h_st]
            simp only [measureQ, w52, hb0]
            omega
          · exact False.elim (h_not01 Et rfl)
          · simp only [cycleTail, Option.some.injEq, List.cons.injEq, true_and, List.replicate_zero,
              List.nil_append] at h
            rcases h with rfl
            simp only [excess] at hex
            omega
      · rcases h_pos a rt rfl with ⟨⟨Z, rfl⟩, hw_pos⟩
        have h_st : strip01 (0 :: 0 :: Z) = 0 :: 0 :: Z := rfl
        have hb0 : bonus (0 :: 0 :: Z) = 0 := rfl
        have hba : bonus ((a + 1) :: rt) = 3 := rfl
        rw [h_st]
        simp only [measureQ, hb0, hba]
        omega

private theorem cycleStep_decreases {b₀ : ℕ} {rest E₁ : List ℕ}
    (h : cycleStep b₀ rest = some E₁) :
    (∃ r₁, E₁ = 1 :: r₁) ∧
    (excess E₁ < excess ((b₀ + 1) :: rest) ∨
      (excess E₁ = excess ((b₀ + 1) :: rest) ∧ measureE E₁ < measureE ((b₀ + 1) :: rest))) := by
  rcases rest with _ | ⟨e₁, Et⟩
  · simp [cycleStep] at h
  · rcases e₁ with _ | _ | k
    · simp only [cycleStep, Option.some.injEq] at h; subst h
      refine ⟨⟨List.replicate b₀ 0 ++ (1 :: Et), rfl⟩, ?_⟩
      rcases b₀ with _ | b₀
      · right
        refine ⟨by simp [excess], ?_⟩
        simp [measureE]
      · left
        simp only [excess, excess_replicate_zero]; omega
    · simp only [cycleStep, Option.map_eq_some_iff] at h
      rcases h with ⟨Y, hY, rfl⟩
      rcases cycleTail_shape hY with ⟨Y_tail, hY_eq, hex_Y⟩
      refine ⟨⟨List.replicate b₀ 0 ++ Y, rfl⟩, ?_⟩
      rcases b₀ with _ | b₀
      · rcases Nat.eq_or_lt_of_le hex_Y with hex_eq | hex_lt
        · right
          rcases measureQ_cycleTail_lt hY hex_eq with ⟨Y_tail', rfl, hlt⟩
          refine ⟨by simp [excess, hex_eq], ?_⟩
          simpa [measureE] using hlt
        · left
          simp only [excess, List.replicate, List.nil_append] at hex_lt ⊢; omega
      · left
        simp only [excess, excess_replicate_zero] at hex_Y ⊢; omega
    · simp only [cycleStep, Option.some.injEq] at h; subst h
      refine ⟨⟨List.replicate b₀ 0 ++ (1 :: 0 :: k :: Et), rfl⟩, Or.inl ?_⟩
      simp only [excess, excess_replicate_zero]; omega

-- ============================================================================
-- TM Simulation of Cycles and General D_aux / B_aux
-- ============================================================================

private theorem replicate_zero_append_zero (n : ℕ) (E : List ℕ) :
    List.replicate n 0 ++ (0 :: E) = List.replicate (n + 1) 0 ++ E := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem step_D_even_one (d₂ : ℕ) (R₃ : List ℕ) (b : ℕ) (Lt E : List ℕ) :
    (cfg_D_aux d₂ R₃ ((2 * (b + 1)) :: Lt) E) [target_tm]⊢⁺
    (cfg_D_aux d₂ R₃ Lt (1 :: (List.replicate b 0 ++ E))) := by
  induction b generalizing E with
  | zero =>
    have h1 := step_D_aux_add_two d₂ R₃ 0 Lt E
    have h2 := step_D_aux_zero_cons d₂ R₃ Lt 0 E
    exact stepPlus_trans h1 h2
  | succ b ih =>
    have heq : 2 * (b + 1 + 1) = 2 * (b + 1) + 2 := by omega
    rw [heq]
    have h1 := step_D_aux_add_two d₂ R₃ (2 * (b + 1)) Lt E
    have h2 := ih (0 :: E)
    rw [replicate_zero_append_zero b E] at h2
    exact stepPlus_trans h1 h2

private theorem step_cycleTail (d₂ : ℕ) (R₃ : List ℕ)
    (h_singleton : ∀ a Lt e, ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e]))
    (rest : List ℕ) (b : ℕ) (Lt : List ℕ) :
    (rest ≠ [] → cycleTail rest = none →
      ReachesStackOrHalt (cfg_B_aux d₂ R₃ (4 :: (2 * (b + 1)) :: Lt) rest)) ∧
    (∀ Y, cycleTail rest = some Y →
      (cfg_B_aux d₂ R₃ (4 :: (2 * (b + 1)) :: Lt) rest) [target_tm]⊢⁺
      (cfg_D_aux d₂ R₃ ((2 * (b + 1)) :: Lt) Y)) := by
  induction rest using cycleTail.induct generalizing b Lt with
  | case1 =>
    exact ⟨fun hne _ => False.elim (hne rfl),
      fun _ h => by simp [cycleTail] at h⟩
  | case2 e =>
    exact ⟨fun _ _ => h_singleton 4 ((2 * (b + 1)) :: Lt) e,
      fun _ h => by simp [cycleTail] at h⟩
  | case3 e Et =>
    refine ⟨fun _ h => by simp [cycleTail] at h, fun Y h => ?_⟩
    simp only [cycleTail, Option.some.injEq] at h; subst h
    have h1 := step_B_aux_cons_zero d₂ R₃ 4 ((2 * (b + 1)) :: Lt) e Et
    have h2 := step_D_aux_zero_cons d₂ R₃ ((4 + 2 * e) :: (2 * (b + 1)) :: Lt) 0 Et
    have h12 := stepPlus_trans h1 h2
    have heq : 4 + 2 * e = 2 * ((e + 1) + 1) := by omega
    rw [heq] at h12
    have h3 := step_D_even_one d₂ R₃ (e + 1) ((2 * (b + 1)) :: Lt) (1 :: Et)
    exact stepPlus_trans h12 h3
  | case4 e rest' ih =>
    have ih' := ih (e + 1) ((2 * (b + 1)) :: Lt)
    have heq : 4 + 2 * e = 2 * ((e + 1) + 1) := by omega
    refine ⟨fun _ h => ?_, fun Y h => ?_⟩
    · simp only [cycleTail, Option.map_eq_none_iff] at h
      rcases rest' with _ | ⟨r₀, rt⟩
      · exact step_B_aux_cons_one_nil d₂ R₃ 4 ((2 * (b + 1)) :: Lt) e
      · have h1 := step_B_aux_cons_one d₂ R₃ 4 ((2 * (b + 1)) :: Lt) e (r₀ :: rt)
        rw [heq] at h1
        exact reaches_trans h1 (ih'.1 (by simp) h)
    · simp only [cycleTail, Option.map_eq_some_iff] at h
      rcases h with ⟨Y_sub, hsub, rfl⟩
      have h1 := step_B_aux_cons_one d₂ R₃ 4 ((2 * (b + 1)) :: Lt) e rest'
      rw [heq] at h1
      have h2 := ih'.2 Y_sub hsub
      have h3 := step_D_even_one d₂ R₃ (e + 1) ((2 * (b + 1)) :: Lt) Y_sub
      exact stepPlus_trans (stepPlus_trans h1 h2) h3
  | case5 e k Et =>
    refine ⟨fun _ h => by simp [cycleTail] at h, fun Y h => ?_⟩
    simp only [cycleTail, Option.some.injEq] at h; subst h
    have h1 := step_B_aux_cons_add_two d₂ R₃ 4 ((2 * (b + 1)) :: Lt) e k Et
    have h2 := step_D_even_one d₂ R₃ 1 ((4 + 2 * e) :: (2 * (b + 1)) :: Lt) (k :: Et)
    have h12 := stepPlus_trans h1 h2
    have heq2 : 4 + 2 * e = 2 * ((e + 1) + 1) := by omega
    rw [heq2] at h12
    have h3 := step_D_even_one d₂ R₃ (e + 1) ((2 * (b + 1)) :: Lt) (1 :: 0 :: k :: Et)
    exact stepPlus_trans h12 h3

private theorem step_cycleStep (d₂ : ℕ) (R₃ : List ℕ)
    (h_singleton : ∀ a Lt e, ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e]))
    (b₀ : ℕ) (rest : List ℕ) :
    (cycleStep b₀ rest = none → ReachesStackOrHalt (cfg_D_aux d₂ R₃ [] ((b₀ + 1) :: rest))) ∧
    (∀ E₁, cycleStep b₀ rest = some E₁ →
      (cfg_D_aux d₂ R₃ [] ((b₀ + 1) :: rest)) [target_tm]⊢⁺ (cfg_D_aux d₂ R₃ [] E₁)) := by
  have h0 := step_D_aux_nil_cons d₂ R₃ (b₀ + 1) rest
  rcases rest with _ | ⟨e₁, Et⟩
  · refine ⟨fun _ => reaches_trans h0 (h_singleton 0 [] (b₀ + 1)),
            fun _ h => by simp [cycleStep] at h⟩
  · rcases e₁ with _ | _ | k
    · refine ⟨fun h => by simp [cycleStep] at h, fun E₁ h => ?_⟩
      simp only [cycleStep, Option.some.injEq] at h; subst h
      have h1 := step_B_aux_cons_zero d₂ R₃ 0 [] (b₀ + 1) Et
      have h2 := step_D_aux_zero_cons d₂ R₃ [0 + 2 * (b₀ + 1)] 0 Et
      have h12 := stepPlus_trans h1 h2
      simp only [Nat.zero_add] at h12
      have h3 := step_D_even_one d₂ R₃ b₀ [] (1 :: Et)
      exact stepPlus_trans h0 (stepPlus_trans h12 h3)
    · have ih := step_cycleTail d₂ R₃ h_singleton Et b₀ []
      refine ⟨fun h => ?_, fun E₁ h => ?_⟩
      · simp only [cycleStep, Option.map_eq_none_iff] at h
        rcases Et with _ | ⟨r₀, rt⟩
        · exact reaches_trans h0 (step_B_aux_cons_one_nil d₂ R₃ 0 [] (b₀ + 1))
        · have h1 := step_B_aux_cons_one d₂ R₃ 0 [] (b₀ + 1) (r₀ :: rt)
          simp only [Nat.zero_add] at h1
          exact reaches_trans h0 (reaches_trans h1 (ih.1 (by simp) h))
      · simp only [cycleStep, Option.map_eq_some_iff] at h
        rcases h with ⟨Y, hY, rfl⟩
        have h1 := step_B_aux_cons_one d₂ R₃ 0 [] (b₀ + 1) Et
        simp only [Nat.zero_add] at h1
        have h2 := ih.2 Y hY
        have h3 := step_D_even_one d₂ R₃ b₀ [] Y
        exact stepPlus_trans h0 (stepPlus_trans (stepPlus_trans h1 h2) h3)
    · refine ⟨fun h => by simp [cycleStep] at h, fun E₁ h => ?_⟩
      simp only [cycleStep, Option.some.injEq] at h; subst h
      have h1 := step_B_aux_cons_add_two d₂ R₃ 0 [] (b₀ + 1) k Et
      simp only [Nat.zero_add] at h1
      have h2 := step_D_even_one d₂ R₃ 1 [2 * (b₀ + 1)] (k :: Et)
      have h3 := step_D_even_one d₂ R₃ b₀ [] (1 :: 0 :: k :: Et)
      exact stepPlus_trans h0 (stepPlus_trans (stepPlus_trans h1 h2) h3)

private theorem step_D_aux_cycles (d₂ : ℕ) (R₃ : List ℕ)
    (h_singleton : ∀ a Lt e, ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e])) :
    ∀ (ex : ℕ) (m : ℕ) (b₀ : ℕ) (rest : List ℕ),
      excess ((b₀ + 1) :: rest) = ex →
      measureE ((b₀ + 1) :: rest) = m →
      ReachesStackOrHalt (cfg_D_aux d₂ R₃ [] ((b₀ + 1) :: rest)) := by
  intro ex
  induction ex using Nat.strongRecOn with
  | ind ex ih_ex =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro b₀ rest hex hm
      have hcs := step_cycleStep d₂ R₃ h_singleton b₀ rest
      cases h_eq : cycleStep b₀ rest with
      | none => exact hcs.1 h_eq
      | some E₁ =>
        have h_step := hcs.2 E₁ h_eq
        rcases cycleStep_decreases h_eq with ⟨⟨r₁, rfl⟩, h_lt | ⟨h_ex_eq, h_m_lt⟩⟩
        · rw [hex] at h_lt
          exact reaches_trans h_step (ih_ex (excess (1 :: r₁)) h_lt (measureE (1 :: r₁)) 0 r₁ rfl
            rfl)
        · rw [hex] at h_ex_eq; rw [hm] at h_m_lt
          exact reaches_trans h_step (ih_m (measureE (1 :: r₁)) h_m_lt 0 r₁ h_ex_eq rfl)

-- ============================================================================
-- Odd-Tail Reduction (oddTailLen) and General D_aux / B_aux Closure
-- ============================================================================

private def oddTailLen : List ℕ → ℕ
  | [] => 0
  | a :: L => if a % 2 == 1 then L.length + 1 else oddTailLen L

private def sumPlusLen : List ℕ → ℕ
  | [] => 0
  | a :: L => (a + 1) + sumPlusLen L

private theorem oddTailLen_le_length (L : List ℕ) : oddTailLen L ≤ L.length := by
  induction L with
  | nil => rfl
  | cons a Lt ih =>
    unfold oddTailLen
    split
    · exact le_refl _
    · exact Nat.le_succ_of_le ih

private theorem oddTailLen_incTop_lt (Lt : List ℕ) : oddTailLen (incTop Lt) < oddTailLen (1 :: Lt)
  := by
  have h1 : oddTailLen (1 :: Lt) = Lt.length + 1 := rfl
  rw [h1]
  cases Lt with
  | nil => decide
  | cons b L' =>
    have h2 := oddTailLen_le_length ((b + 1) :: L')
    simpa [incTop] using Nat.lt_succ_of_le h2

private theorem oddTailLen_add_even (a e : ℕ) (Lt : List ℕ) :
    oddTailLen ((a + 2 * e) :: Lt) = oddTailLen (a :: Lt) := by
  simp [oddTailLen, Nat.add_mul_mod_self_left]

private theorem oddTailLen_add_two (a : ℕ) (Lt : List ℕ) :
    oddTailLen ((a + 2) :: Lt) = oddTailLen (a :: Lt) := by
  have h := oddTailLen_add_even a 1 Lt
  simpa using h

private def ValidEvenState (L E : List ℕ) : Prop :=
  (L = [] ∧ (E = [] ∨ ∃ b₀ rest, E = (b₀ + 1) :: rest)) ∨
  (L ≠ [] ∧ (E ≠ [] ∨ ∃ a Lt, L = (a + 1) :: Lt))

private theorem step_D_aux_even_drain (d₂ : ℕ) (R₃ : List ℕ)
    (h_singleton : ∀ a Lt e, ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e])) :
    ∀ (s : ℕ) (L E : List ℕ),
      sumPlusLen L = s →
      oddTailLen L = 0 →
      ValidEvenState L E →
      ReachesStackOrHalt (cfg_D_aux d₂ R₃ L E) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro L E hs hodd hval
    rcases L with _ | ⟨a, Lt⟩
    · rcases hval with ⟨_, rfl | ⟨b₀, rest, rfl⟩⟩ | ⟨hne, _⟩
      · exact step_D_aux_nil_nil d₂ R₃
      · exact step_D_aux_cycles d₂ R₃ h_singleton (excess ((b₀ + 1) :: rest)) (measureE ((b₀ + 1)
          :: rest)) b₀ rest rfl rfl
      · exact False.elim (hne rfl)
    · rcases a with _ | _ | a
      · rcases E with _ | ⟨e, Et⟩
        · exact reaches_of_D Lt (1 :: d₂ :: R₃) (step_D_aux_zero_nil d₂ R₃ Lt)
        · have h1 := step_D_aux_zero_cons d₂ R₃ Lt e Et
          have hs_lt : sumPlusLen Lt < s := by subst hs; simp only [sumPlusLen]; omega
          have hodd' : oddTailLen Lt = 0 := by simpa [oddTailLen] using hodd
          have hval' : ValidEvenState Lt ((e + 1) :: Et) := by
            rcases Lt with _ | ⟨b, Lt'⟩
            · exact Or.inl ⟨rfl, Or.inr ⟨e, Et, rfl⟩⟩
            · exact Or.inr ⟨by simp, Or.inl (by simp)⟩
          exact reaches_trans h1 (ih (sumPlusLen Lt) hs_lt Lt ((e + 1) :: Et) rfl hodd' hval')
      · simp [oddTailLen] at hodd
      · have h1 := step_D_aux_add_two d₂ R₃ a Lt E
        have hs_lt : sumPlusLen (a :: Lt) < s := by subst hs; simp only [sumPlusLen]; omega
        have hodd' : oddTailLen (a :: Lt) = 0 := by rw [← oddTailLen_add_two a Lt]; exact hodd
        have hval' : ValidEvenState (a :: Lt) (0 :: E) :=
          Or.inr ⟨by simp, Or.inl (by simp)⟩
        exact reaches_trans h1 (ih (sumPlusLen (a :: Lt)) hs_lt (a :: Lt) (0 :: E) rfl hodd' hval')

private theorem step_D_aux_odd_to_B (d₂ : ℕ) (R₃ : List ℕ) :
    ∀ (s : ℕ) (L E : List ℕ),
      sumPlusLen L = s →
      oddTailLen L > 0 →
      ReachesStackOrHalt (cfg_D_aux d₂ R₃ L E) ∨
      ∃ L' E', ((cfg_D_aux d₂ R₃ L E) [target_tm]⊢⁺ (cfg_B_aux d₂ R₃ L' E')) ∧
               oddTailLen L' < oddTailLen L ∧ L' ≠ [] ∧ E' ≠ [] := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro L E hs hodd
    rcases L with _ | ⟨a, Lt⟩
    · simp [oddTailLen] at hodd
    · rcases a with _ | _ | a
      · rcases E with _ | ⟨e, Et⟩
        · exact Or.inl (reaches_of_D Lt (1 :: d₂ :: R₃) (step_D_aux_zero_nil d₂ R₃ Lt))
        · have h1 := step_D_aux_zero_cons d₂ R₃ Lt e Et
          have hs_lt : sumPlusLen Lt < s := by subst hs; simp only [sumPlusLen]; omega
          have hodd' : oddTailLen Lt > 0 := by simpa [oddTailLen] using hodd
          rcases ih (sumPlusLen Lt) hs_lt Lt ((e + 1) :: Et) rfl hodd' with hreach |
            ⟨L', E', hstep, hlt, hL', hE'⟩
          · exact Or.inl (reaches_trans h1 hreach)
          · exact Or.inr ⟨L', E', stepPlus_trans h1 hstep, hlt, hL', hE'⟩
      · right
        refine ⟨incTop Lt, 0 :: E, step_D_aux_one d₂ R₃ Lt E, oddTailLen_incTop_lt Lt, ?_, by simp⟩
        cases Lt <;> simp [incTop]
      · have h1 := step_D_aux_add_two d₂ R₃ a Lt E
        have hs_lt : sumPlusLen (a :: Lt) < s := by subst hs; simp only [sumPlusLen]; omega
        have hodd' : oddTailLen (a :: Lt) > 0 := by rw [← oddTailLen_add_two a Lt]; exact hodd
        rcases ih (sumPlusLen (a :: Lt)) hs_lt (a :: Lt) (0 :: E) rfl hodd' with hreach |
          ⟨L', E', hstep, hlt, hL', hE'⟩
        · exact Or.inl (reaches_trans h1 hreach)
        · have hlt' : oddTailLen L' < oddTailLen ((a + 2) :: Lt) := by
            rw [oddTailLen_add_two a Lt]; exact hlt
          exact Or.inr ⟨L', E', stepPlus_trans h1 hstep, hlt', hL', hE'⟩

private theorem step_B_aux_to_D (d₂ : ℕ) (R₃ : List ℕ)
    (h_singleton : ∀ a Lt e, ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e])) :
    ∀ (n : ℕ) (L E : List ℕ),
      E.length = n →
      L ≠ [] →
      E ≠ [] →
      ReachesStackOrHalt (cfg_B_aux d₂ R₃ L E) ∨
      ∃ L' E', ((cfg_B_aux d₂ R₃ L E) [target_tm]⊢⁺ (cfg_D_aux d₂ R₃ L' E')) ∧
               oddTailLen L' = oddTailLen L ∧ ValidEvenState L' E' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L E hn hL hE
    rcases L with _ | ⟨a, Lt⟩
    · exact False.elim (hL rfl)
    · rcases E with _ | ⟨e, Et⟩
      · exact False.elim (hE rfl)
      · rcases Et with _ | ⟨e₁, Et'⟩
        · exact Or.inl (h_singleton a Lt e)
        · rcases e₁ with _ | _ | k
          · right
            refine ⟨0 :: (a + 2 * e) :: Lt, 0 :: Et', step_B_aux_cons_zero d₂ R₃ a Lt e Et', ?_, ?_⟩
            · change oddTailLen ((a + 2 * e) :: Lt) = oddTailLen (a :: Lt)
              exact oddTailLen_add_even a e Lt
            · exact Or.inr ⟨by simp, Or.inl (by simp)⟩
          · rcases Et' with _ | ⟨e₂, Et''⟩
            · exact Or.inl (step_B_aux_cons_one_nil d₂ R₃ a Lt e)
            · have h1 := step_B_aux_cons_one d₂ R₃ a Lt e (e₂ :: Et'')
              have hn_lt : (e₂ :: Et'').length < n := by
                subst hn; simp only [List.length_cons]; omega
              have h_next := ih (e₂ :: Et'').length hn_lt (4 :: (a + 2 * e) :: Lt) (e₂ :: Et'') rfl
                (by simp) (by simp)
              rcases h_next with hreach | ⟨L', E', hstep, hodd_eq, hval⟩
              · exact Or.inl (reaches_trans h1 hreach)
              · refine Or.inr ⟨L', E', stepPlus_trans h1 hstep, ?_, hval⟩
                rw [hodd_eq]
                change oddTailLen ((a + 2 * e) :: Lt) = oddTailLen (a :: Lt)
                exact oddTailLen_add_even a e Lt
          · right
            refine
              ⟨4 :: (a + 2 * e) :: Lt, k :: Et', step_B_aux_cons_add_two d₂ R₃ a Lt e k Et', ?_, ?_⟩
            · change oddTailLen ((a + 2 * e) :: Lt) = oddTailLen (a :: Lt)
              exact oddTailLen_add_even a e Lt
            · exact Or.inr ⟨by simp, Or.inr ⟨3, (a + 2 * e) :: Lt, rfl⟩⟩

private theorem step_D_aux_all_of_singleton (d₂ : ℕ) (R₃ : List ℕ)
    (h_singleton : ∀ a Lt e, ReachesStackOrHalt (cfg_B_aux d₂ R₃ (a :: Lt) [e])) :
    ∀ (k : ℕ) (L E : List ℕ),
      oddTailLen L = k →
      ValidEvenState L E →
      ReachesStackOrHalt (cfg_D_aux d₂ R₃ L E) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L E hk hval
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact step_D_aux_even_drain d₂ R₃ h_singleton (sumPlusLen L) L E rfl hk hval
    · have hk_odd : oddTailLen L > 0 := by omega
      rcases step_D_aux_odd_to_B d₂ R₃ (sumPlusLen L) L E rfl hk_odd with hreach |
        ⟨L_B, E_B, hDB, hlt_B, hLB_ne, hEB_ne⟩
      · exact hreach
      · rcases step_B_aux_to_D d₂ R₃ h_singleton E_B.length L_B E_B rfl hLB_ne hEB_ne with hreachB |
          ⟨L_D, E_D, hBD, hodd_D, hval_D⟩
        · exact reaches_trans hDB hreachB
        · have hlt_D : oddTailLen L_D < k := by omega
          exact reaches_trans (stepPlus_trans hDB hBD) (ih (oddTailLen L_D) hlt_D L_D E_D rfl
            hval_D)

private theorem step_D_aux_all (R₃ : List ℕ) :
    ∀ (d₂ : ℕ) (k : ℕ) (L E : List ℕ),
      oddTailLen L = k →
      ValidEvenState L E →
      ReachesStackOrHalt (cfg_D_aux d₂ R₃ L E) := by
  induction R₃ with
  | nil =>
    intro d₂
    apply step_D_aux_all_of_singleton d₂ []
    intro a Lt e
    apply reaches_trans (step_B_aux_shift_A d₂ [] a Lt e [])
    rcases d₂ with _ | _ | d₂
    · have h_halt : (((encLeft1 (0 :: (a + 2 * e) :: Lt)) {{A}}> (encEvenRight 0 [] []))
        [target_tm]⊢⁺
          ((encLeft1 (3 :: (a + 2 * e) :: Lt)) {{B}}> default)) := by
        rw [encEvenRight_nil, encRight_zero, encRight_nil]
        rw [encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
        execute 3
      exact ⟨_, h_halt, Or.inr (by simp [step, B, target_tm])⟩
    · apply reaches_of_D (1 :: (a + 2 * e) :: Lt) [0]
      unfold cfg_D
      rw [encEvenRight_nil, encRight_succ 0 [], encRight_zero [], encRight_nil]
      rw [encLeft_succ 0 ((a + 2 * e) :: Lt), encLeft_zero ((a + 2 * e) :: Lt)]
      execute 6
    · apply reaches_of_D (1 :: (a + 2 * e) :: Lt) [0, d₂]
      unfold cfg_D
      rw [encEvenRight_nil, encRight_succ (d₂ + 1) [], encRight_succ d₂ []]
      rw [encRight_zero [d₂], encLeft_succ 0 ((a + 2 * e) :: Lt), encLeft_zero ((a + 2 * e) :: Lt)]
      rcases d₂ with _ | d₂
      · rw [encRight_zero []]; execute 6
      · rw [encRight_succ d₂ []]; execute 6
  | cons d₃ R₄ ih =>
    intro d₂
    apply step_D_aux_all_of_singleton d₂ (d₃ :: R₄)
    intro a Lt e
    apply reaches_trans (step_B_aux_shift_A d₂ (d₃ :: R₄) a Lt e [])
    rcases d₂ with _ | _ | d₂
    · apply reaches_of_B (3 :: (a + 2 * e) :: Lt) (d₃ :: R₄)
      unfold cfg_B
      rw [encEvenRight_nil, encRight_zero (d₃ :: R₄)]
      rw [encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
      rcases d₃ with _ | d₃
      · rw [encRight_zero_tail R₄, encRight_zero R₄]; execute 4
      · rw [encRight_succ_tail d₃ R₄, encRight_succ d₃ R₄]; execute 4
    · have h_step : (((encLeft1 (0 :: (a + 2 * e) :: Lt)) {{A}}> (encEvenRight 1 (d₃ :: R₄) []))
        [target_tm]⊢⁺
          (cfg_D_aux d₃ R₄ (1 :: (a + 2 * e) :: Lt) [0])) := by
        unfold cfg_D_aux
        rw [encEvenRight_nil 1 (d₃ :: R₄), encRight_succ 0 (d₃ :: R₄), encRight_zero (d₃ :: R₄)]
        rw [encEvenRight_zero d₃ R₄ [], encEvenRight_nil d₃ R₄]
        rw [encLeft_succ 0 ((a + 2 * e) :: Lt), encLeft_zero ((a + 2 * e) :: Lt)]
        rcases d₃ with _ | d₃
        · rw [encRight_zero R₄]; execute 6
        · rw [encRight_succ d₃ R₄]; execute 6
      have hval : ValidEvenState (1 :: (a + 2 * e) :: Lt) [0] :=
        Or.inr ⟨by simp, Or.inl (by simp)⟩
      exact reaches_trans h_step (ih d₃ (oddTailLen (1 :: (a + 2 * e) :: Lt)) (1 :: (a + 2 * e) ::
        Lt) [0] rfl hval)
    · apply reaches_of_D (1 :: (a + 2 * e) :: Lt) (0 :: d₂ :: d₃ :: R₄)
      unfold cfg_D
      rw [encEvenRight_nil, encRight_succ (d₂ + 1) (d₃ :: R₄), encRight_succ d₂ (d₃ :: R₄)]
      rw [encRight_zero (d₂ :: d₃ :: R₄), encLeft_succ 0 ((a + 2 * e) :: Lt),
        encLeft_zero ((a + 2 * e) :: Lt)]
      rcases d₂ with _ | d₂
      · rw [encRight_zero (d₃ :: R₄)]; execute 6
      · rw [encRight_succ d₂ (d₃ :: R₄)]; execute 6

-- ============================================================================
-- Main B_right Closure and Stack System Closure
-- ============================================================================

private theorem step_B_right (L R : List ℕ) : ReachesStackOrHalt (cfg_B L R) := by
  rcases R with _ | ⟨d, R₁⟩
  · apply reaches_of_D (0 :: L) [1]
    unfold cfg_B cfg_D
    rw [encRight_nil_tail, encLeft_zero L, encRight_succ 0 [], encRight_zero []]
    execute 4
  · have h_shift : (cfg_B L (d :: R₁)) [target_tm]⊢⁺
        ((encLeft1 (0 :: addTop d L)) {{A}}> (encRight1 R₁)) := by
      unfold cfg_B
      rw [encRight_cons_tail d R₁]
      have h1 := step_C_shift d (encLeft1 L) (encRight1 R₁)
      rw [ones_append_encLeft1 d L, ← encLeft_zero (addTop d L)] at h1
      exact h1
    rcases R₁ with _ | ⟨d₁, R₂⟩
    · apply reaches_trans h_shift
      apply reaches_of_D (0 :: addTop d L) [1]
      unfold cfg_D
      rw [encRight_nil, encRight_succ 0 [], encRight_zero [], encLeft_zero (addTop d L)]
      execute 3
    · rcases d₁ with _ | _ | _ | _ | d₂
      · apply reaches_trans h_shift
        apply reaches_of_D (0 :: addTop d L) (0 :: R₂)
        unfold cfg_D
        rw [encRight_zero R₂, encLeft_zero (addTop d L)]
        execute 3
      · rcases R₂ with _ | ⟨d₂, R₃⟩
        · apply reaches_trans h_shift
          apply reaches_of_D (1 :: addTop d L) [1]
          unfold cfg_D
          rw [encRight_succ 0 [], encRight_zero [], encRight_nil, encLeft_succ 0 (addTop d L),
            encLeft_zero (addTop d L)]
          execute 4
        · apply reaches_trans h_shift
          apply reaches_of_D (1 :: addTop d L) ((d₂ + 2) :: R₃)
          unfold cfg_D
          rw [encRight_succ 0 (d₂ :: R₃), encRight_zero (d₂ :: R₃), encRight_succ (d₂ + 1) R₃,
            encRight_succ d₂ R₃, encLeft_succ 0 (addTop d L), encLeft_zero (addTop d L)]
          rcases d₂ with _ | d₂
          · rw [encRight_zero R₃]; execute 4
          · rw [encRight_succ d₂ R₃]; execute 4
      · rcases R₂ with _ | ⟨d₂, R₃⟩
        · apply reaches_trans h_shift
          have h_halt : (((encLeft1 (0 :: addTop d L)) {{A}}> (encRight1 [2])) [target_tm]⊢⁺
              ((encLeft1 (4 :: addTop d L)) {{B}}> default)) := by
            rw [encRight_succ 1 [], encRight_succ 0 [], encRight_zero [], encRight_nil]
            rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
            execute 4
          exact ⟨_, h_halt, Or.inr (by simp [step, B, target_tm])⟩
        · apply reaches_trans h_shift
          apply reaches_of_B (4 :: addTop d L) (d₂ :: R₃)
          unfold cfg_B
          rw [encRight_succ 1 (d₂ :: R₃), encRight_succ 0 (d₂ :: R₃), encRight_zero (d₂ :: R₃)]
          rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
          rcases d₂ with _ | d₂
          · rw [encRight_zero_tail R₃, encRight_zero R₃]; execute 5
          · rw [encRight_succ_tail d₂ R₃, encRight_succ d₂ R₃]; execute 5
      · rcases R₂ with _ | ⟨d₂, R₃⟩
        · apply reaches_trans h_shift
          apply reaches_of_D (4 :: addTop d L) []
          unfold cfg_D
          rw [encRight_succ 2 [], encRight_succ 1 [], encRight_succ 0 [], encRight_zero []]
          rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
          execute 3
        · apply reaches_trans h_shift
          have h_enter : (((encLeft1 (0 :: addTop d L)) {{A}}> (encRight1 (3 :: d₂ :: R₃)))
            [target_tm]⊢⁺
              (cfg_D_aux d₂ R₃ (4 :: addTop d L) [])) := by
            unfold cfg_D_aux
            rw [encEvenRight_nil]
            rw [encRight_succ 2 (d₂ :: R₃), encRight_succ 1 (d₂ :: R₃),
                encRight_succ 0 (d₂ :: R₃), encRight_zero (d₂ :: R₃)]
            rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
            execute 3
          have hval : ValidEvenState (4 :: addTop d L) [] :=
            Or.inr ⟨by simp, Or.inr ⟨3, addTop d L, rfl⟩⟩
          exact reaches_trans h_enter (step_D_aux_all R₃ d₂ (oddTailLen (4 :: addTop d L)) (4 ::
            addTop d L) [] rfl hval)
      · apply reaches_trans h_shift
        apply reaches_of_D (4 :: addTop d L) (d₂ :: R₂)
        unfold cfg_D
        rw [encRight_succ (d₂ + 3) R₂, encRight_succ (d₂ + 2) R₂,
            encRight_succ (d₂ + 1) R₂, encRight_succ d₂ R₂]
        rw [encLeft_succ 3, encLeft_succ 2, encLeft_succ 1, encLeft_succ 0]
        rcases d₂ with _ | d₂
        · rw [encRight_zero R₂]; execute 3
        · rw [encRight_succ d₂ R₂]; execute 3

private theorem stack_system_closed :
    ∀ cfg, IsInStackSystem1 cfg → ReachesStackOrHalt cfg := by
  intro cfg ⟨m, L, R, hcfg⟩
  subst hcfg
  cases m with
  | D_left => exact step_D_left L R
  | B_right => exact step_B_right L R

-- ============================================================================
-- Audit Lemmas and Pair-Stack Lift
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.D_left, [0, 1], [1], ?_, by decide, ⟨1, by simp, by decide⟩⟩
  change (init ([] : List (Fin 2))) [target_tm]⊢⁺ cfg_D [0, 1] [1]
  rw [init_nil]
  unfold cfg_D
  rw [encLeft_zero [1], encLeft_succ 0 [], encLeft_zero [], encLeft_nil,
      encRight_succ 0 [], encRight_zero [], encRight_nil]
  execute 12

private theorem rule_D_one_transfer (Lt R : List ℕ) :
    (cfg_D (1 :: Lt) R) [target_tm]⊢⁺ (cfg_B (incTop Lt) (0 :: R)) := by
  unfold cfg_D cfg_B
  rw [encLeft_succ 0 Lt, encLeft_zero Lt, ← one_cons_encLeft1 Lt, encRight_zero_tail R]
  execute 6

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
  Or.inl ⟨.D_left, .B_right, 1, fun z => z + 1, fun R => 0 :: R, fun _ => by simp,
    fun z L R => rule_D_one_transfer (z :: L) R⟩

private theorem audit_encLeft_head (a : ℕ) (L : List ℕ) : (encLeft1 (a :: L)).head = 1 := by
  cases a with
  | zero => rw [encLeft_zero L]; exact Turing.ListBlank.head_cons 1 _
  | succ a => rw [encLeft_succ a L]; exact Turing.ListBlank.head_cons 1 _

private theorem audit_encRight_head (d : ℕ) (R : List ℕ) : (encRight1 (d :: R)).head = 1 := by
  cases d with
  | zero => rw [encRight_zero R]; exact Turing.ListBlank.head_cons 1 _
  | succ d => rw [encRight_succ d R]; exact Turing.ListBlank.head_cons 1 _

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List ℕ, encLeft1 L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨_ | a, Lt⟩
  · have h0 := congrArg ListBlank.head h; simp at h0
  · rw [encLeft_zero Lt] at h
    have h2 := congrArg (fun s => s.tail.tail.head) h
    have h3 := congrArg (fun s => s.tail.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons] at h2 h3
    rcases Lt with _ | ⟨b, Lt'⟩
    · simp at h3
    · rw [audit_encLeft_head b Lt'] at h2; simp at h2
  · rw [encLeft_succ a Lt] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, audit_encLeft_head a Lt] at h1
    nomatch h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List ℕ, encRight1 R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨_ | d, Rt⟩
  · have h0 := congrArg ListBlank.head h; simp at h0
  · rw [encRight_zero Rt] at h
    have h2 := congrArg (fun s => s.tail.tail.head) h
    have h3 := congrArg (fun s => s.tail.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons] at h2 h3
    rcases Rt with _ | ⟨b, Rt'⟩
    · simp at h3
    · rw [audit_encRight_head b Rt'] at h2; simp at h2
  · rw [encRight_succ d Rt] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, audit_encRight_head d Rt] at h1
    nomatch h1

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

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.D_left, .B_right], by decide, ?_⟩
  intro m
  cases m with
  | D_left => exact List.Mem.head _
  | B_right => exact List.Mem.tail _ (List.Mem.head _)

private theorem audit_valid_stack_modes : IsValidStackModes encLeft1 encRight1 evalStackCfg1 := by
  intro m
  cases m with
  | D_left => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | B_right => exact ⟨C, .id [0], .tail [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encLeft1 (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encRight1 (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R


-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encLeft1 encRight1 evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB
