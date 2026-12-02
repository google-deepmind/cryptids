/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`.

In the **Halving Tower (2-Adic Stack)** family, the tape stores runs of `0`s (`mainDigit = 0`)
separated by `1`-blocks of lengths `{1, 2, 3}` on the left (`b mod 3`) and `{1, 2}` on the right
(`b mod 2`). The proof certifies closure across 3 modes (`MA`, `MF`, `MD`) via generalized
configurations `encGen`/`cfgGen` and a well-founded `P_new` / `Exc2Lt` drain argument.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack Counter

private def sA : Fin 6 := 0
private def sD : Fin 6 := 3
private def sF : Fin 6 := 5

local macro "normalize" : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "normalize_at" h:ident : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one] at $h:ident))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list, cons_append_list,
        ones_append_cons_one, zeros_append_cons_zero, pow_append_pow, zeros_append_default,
          Nat.mul_zero, Nat.mul_add, Nat.mul_one]))

-- ============================================================================
-- 1. Stack Encodings & Modes (Left maxSep = 3, Right maxSep = 2)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    b) :: L =>
      (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 3))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
      (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([0] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private inductive StackMode
  | MA
  | MF
  | MD
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .MA, L, R => (encLeft L) {{sA}}> (encRight R)
  | .MF, L, R => (encLeft L) {{sF}}> (encRight R)
  | .MD, L, R => (encLeft L) <{{sD}} (encRight R)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- 2. Generalized Configurations `encGen` / `cfgGen`
-- ============================================================================

private def encGen : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    m) :: G => (([0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ (m + 1)) +> encGen G)

@[simp] private theorem encGen_nil : encGen [] = default := rfl
@[simp] private theorem encGen_cons (a m : ℕ) (G : List (ℕ × ℕ)) :
    encGen ((a,
      m) :: G) = (([0] : List (Fin 2)) ^ (a + 1)) +>
        ((([1] : List (Fin 2)) ^ (m + 1)) +> encGen G) := rfl

private theorem encGen_succ_a (a m : ℕ) (G : List (ℕ × ℕ)) :
    encGen ((a + 1, m) :: G) = (0 : Fin 2) >> encGen ((a, m) :: G) := by
  simp only [encGen_cons]
  rw [show a + 1 + 1 = 1 + (a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encGen_succ_m (m : ℕ) (G : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ (m + 1)) +>
      encGen G = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> encGen G) := by
  rw [show m + 1 = 1 + m by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encGen_zero_zero (G : List (ℕ × ℕ)) :
    encGen ((0, 0) :: G) = (0 : Fin 2) >> (1 : Fin 2) >> encGen G := rfl

private theorem encGen_zero_one (G : List (ℕ × ℕ)) :
    encGen ((0, 1) :: G) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGen G := rfl

private theorem encGen_one_zero (G : List (ℕ × ℕ)) :
    encGen ((1, 0) :: G) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGen G := rfl

private theorem encGen_one_one (G : List (ℕ × ℕ)) :
    encGen ((1,
      1) :: G) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGen G := rfl

private def bump : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, m) :: G => (a + 1, m) :: G

private def bump3 (G : List (ℕ × ℕ)) : List (ℕ × ℕ) := bump (bump (bump G))

private theorem zero_cons_encGen (G : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encGen G = encGen (bump G) := by
  rcases G with _ | ⟨⟨a, m⟩, G'⟩
  · simp [bump, encGen]
  · exact (encGen_succ_a a m G').symm

private theorem encGen_eq_zero_cons_tail (G : List (ℕ × ℕ)) :
    encGen G = (0 : Fin 2) >> (encGen G).tail := by
  rcases G with _ | ⟨⟨a, m⟩, G'⟩
  · exact zero_cons_default.symm
  · simp only [encGen_cons]; rw [show a + 1 = a + 0 + 1 by omega, pow_succ_list]; normalize

private def push01 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, m) :: G => (0, m + 1) :: G
  | (a + 1, m) :: G => (0, 0) :: (a, m) :: G

private theorem zero_one_cons_tail_encGen (G : List (ℕ × ℕ)) :
    (0 : Fin 2) >> (1 : Fin 2) >> (encGen G).tail = encGen (push01 G) := by
  rcases G with _ | ⟨⟨_ | a, m⟩, G'⟩
  · rfl
  · simp only [push01, encGen_cons]
    rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
        encGen_succ_m (m + 1) G']
    simp only [listblank_append_cons, listblank_append_nil]
  · simp only [push01, encGen_zero_zero]
    rw [encGen_succ_a a m G', Turing.ListBlank.tail_cons]

private def p01 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, m) :: G => (0, m + 1) :: G
  | (1, m) :: G => (0, m + 1) :: G
  | (a + 2, m) :: G => (0, 0) :: (a, m) :: G

private def pa1 (at_sym : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(at_sym, 1)]
  | (0, m) :: G => (at_sym, 1) :: (0, m) :: G
  | (a + 1, m) :: G => (at_sym, 1) :: (a, m) :: G

private def cfgGen : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .MA, gL, GR => (encGen gL) {{sA}}> (encGen GR)
  | .MF, gL, GR => (encGen gL) {{sF}}> (encGen GR)
  | .MD, gL, GR => (encGen gL) <{{sD}} (encGen GR)

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  try simp only [encGen_nil, encLeft_nil, encRight_nil, zero_cons_encGen, multiStep_zero,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  try rfl))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def AllSep3 (G : List (ℕ × ℕ)) : Prop := ∀ p ∈ G, p.2 ≤ 2
private def AllSep2 (G : List (ℕ × ℕ)) : Prop := ∀ p ∈ G, p.2 ≤ 1

private theorem encGen_eq_encLeft {gL : List (ℕ × ℕ)} (h : AllSep3 gL) : encGen gL = encLeft gL :=
  by
  induction gL with
  | nil => rfl
  | cons p G ih =>
    rcases p with ⟨a, b⟩
    have hb : b ≤ 2 := h (a, b) (List.Mem.head _)
    have hG : AllSep3 G := fun q hq => h q (List.Mem.tail _ hq)
    simp only [encGen_cons, encLeft_cons, Nat.one_mul, ih hG]
    have hmod : 1 + b % 3 = b + 1 := by omega
    rw [hmod]

private theorem encGen_eq_encRight {GR : List (ℕ × ℕ)} (h : AllSep2 GR) : encGen GR = encRight GR :=
  by
  induction GR with
  | nil => rfl
  | cons p G ih =>
    rcases p with ⟨d, b⟩
    have hb : b ≤ 1 := h (d, b) (List.Mem.head _)
    have hG : AllSep2 G := fun q hq => h q (List.Mem.tail _ hq)
    simp only [encGen_cons, encRight_cons, Nat.one_mul, ih hG]
    have hmod : 1 + b % 2 = b + 1 := by omega
    rw [hmod]

private theorem cfgGen_mem_system (m : StackMode) {gL GR : List (ℕ × ℕ)}
    (hL : AllSep3 gL) (hR : AllSep2 GR) : IsInStackSystem (cfgGen m gL GR) := by
  refine ⟨m, gL, GR, ?_⟩
  cases m <;> simp [cfgGen, evalStackCfg, encGen_eq_encLeft hL, encGen_eq_encRight hR]

private def normL (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.map (fun p => (p.1, p.2 % 3))
private def normR (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := R.map (fun p => (p.1, p.2 % 2))

private theorem allSep3_normL (L : List (ℕ × ℕ)) : AllSep3 (normL L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  dsimp; omega

private theorem allSep2_normR (R : List (ℕ × ℕ)) : AllSep2 (normR R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  dsimp; omega

private theorem encLeft_eq_encGen_normL (L : List (ℕ × ℕ)) : encLeft L = encGen (normL L) := by
  rw [encGen_eq_encLeft (allSep3_normL L)]
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    simp only [normL, List.map_cons, encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_eq_encGen_normR (R : List (ℕ × ℕ)) : encRight R = encGen (normR R) := by
  rw [encGen_eq_encRight (allSep2_normR R)]
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    simp only [normR, List.map_cons, encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_eq_cfgGen (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m L R = cfgGen m (normL L) (normR R) := by
  cases m <;> simp [evalStackCfg, cfgGen, encLeft_eq_encGen_normL, encRight_eq_encGen_normR]

-- ============================================================================
-- 3. Pure Generalized Macro-Stepper `gstep` & Soundness
-- ============================================================================

private def ones_D : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → StackMode × List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0, gL, GR => (.MD, gL, GR)
  | 1, gL, GR => (.MA, push01 gL, GR)
  | n + 2, gL, GR => ones_D n gL ((0, 0) :: GR)

private theorem ones_D_walk (n : ℕ) : ∀ (gL GR : List (ℕ × ℕ)),
    let res := ones_D n gL GR
    (((([1] : List (Fin 2)) ^ n) +> encGen gL) <{{sD}} (encGen GR)) [target_tm]⊢*
      cfgGen res.1 res.2.1 res.2.2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro gL GR
    rcases n with _ | _ | n'
    · refine ⟨0, ?_⟩; simp [ones_D, cfgGen]
    · apply stepPlus_stepStar
      simp only [ones_D, cfgGen]
      rw [encGen_succ_m 0 gL, pow_zero_list, listblank_append_nil,
          encGen_eq_zero_cons_tail gL, ← zero_one_cons_tail_encGen gL]
      execute 3
    · simp only [ones_D]
      have h1 : (((([1] : List (Fin 2)) ^ (n' + 2)) +> encGen gL) <{{sD}} (encGen GR)) [target_tm]⊢⁺
          (((([1] : List (Fin 2)) ^ n') +> encGen gL) <{{sD}} (encGen ((0, 0) :: GR))) := by
        rw [encGen_succ_m (n' + 1) gL, encGen_succ_m n' gL, encGen_zero_zero GR]
        execute 2
      exact stepStar_trans (stepPlus_stepStar h1) (ih n' (by omega) gL ((0, 0) :: GR))

private def gstep_AM (gL GR : List (ℕ × ℕ)) : Option (StackMode × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  match GR with
  | [] => some (.MD, gL, [(0, 0)])
  | (0, 0) :: GR' => some (.MF, (0, 0) :: gL, GR')
  | (0, 1) :: GR' => some (.MA, (1, 0) :: gL, GR')
  | (0, _ + 2) :: _ => none
  | (1, w) :: GR' => some (.MD, gL, (0, w + 1) :: GR')
  | (d + 2, w) :: GR' => some (.MD, gL, (0, 0) :: (d, w) :: GR')

private def gstep : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Option (StackMode × List (ℕ × ℕ) ×
  List (ℕ × ℕ))
  | .MA, gL, GR => gstep_AM gL GR
  | .MF, gL, GR => gstep_AM gL GR
  | .MD, gL, GR =>
    match gL with
    | (0, 0) :: [] => some (ones_D 1 [] ((0, 0) :: GR))
    | (0, 0) :: (0, m2) :: gL'' => some (ones_D (m2 + 2) gL'' ((0, 0) :: GR))
    | (0, 0) :: (a2 + 1, m2) :: gL'' => some (ones_D 1 ((a2, m2) :: gL'') ((0, 0) :: GR))
    | (0, m + 1) :: gL' => some (ones_D m gL' (bump3 GR))
    | [] =>
      match GR with
      | [] => some (.MA, p01 [], [(0, 0)])
      | (0, 0) :: GR' => some (.MF, pa1 0 [], GR')
      | (0, 1) :: GR' => some (.MA, pa1 1 [], GR')
      | (0, _ + 2) :: _ => none
      | (1, w) :: GR' => some (.MA, p01 [], (0, w + 1) :: GR')
      | (d + 2, w) :: GR' => some (.MA, p01 [], (0, 0) :: (d, w) :: GR')
    | (a + 1, m) :: gL' =>
      match GR with
      | [] => some (.MA, p01 ((a + 1, m) :: gL'), [(0, 0)])
      | (0, 0) :: GR' => some (.MF, pa1 0 ((a + 1, m) :: gL'), GR')
      | (0, 1) :: GR' => some (.MA, pa1 1 ((a + 1, m) :: gL'), GR')
      | (0, _ + 2) :: _ => none
      | (1, w) :: GR' => some (.MA, p01 ((a + 1, m) :: gL'), (0, w + 1) :: GR')
      | (d + 2, w) :: GR' => some (.MA, p01 ((a + 1, m) :: gL'), (0, 0) :: (d, w) :: GR')

private def HaltsFrom (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone

private theorem gstep_MA_sound (gL GR : List (ℕ × ℕ)) :
    match gstep .MA gL GR with
    | none => HaltsFrom (cfgGen .MA gL GR)
    | some (m', gL', GR') => (cfgGen .MA gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR' := by
  rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
  · simp only [gstep, gstep_AM, cfgGen, encGen_nil, encGen_zero_zero]
    execute 3
  · rcases w with _ | _ | w'
    · simp only [gstep, gstep_AM, cfgGen, encGen_zero_zero]
      execute 2
    · simp only [gstep, gstep_AM, cfgGen, encGen_one_zero]
      rw [encGen_zero_one GR']
      execute 3
    · simp only [gstep, gstep_AM]
      refine ⟨⟨some sA, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGen gL,
        (([1] : List (Fin 2)) ^ w') +> encGen GR'⟩⟩, ?_, rfl⟩
      simp only [cfgGen, encGen_cons]
      rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          encGen_succ_m (w' + 2) GR', encGen_succ_m (w' + 1) GR', encGen_succ_m w' GR']
      execute 3
  · simp only [gstep, gstep_AM, cfgGen, encGen_cons]
    rw [show 1 + 1 = 1 + (0 + 1) by rfl, list_pow_add, listblank_append_right_assoc,
        pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        encGen_succ_m (w + 1) GR', encGen_succ_m w GR']
    execute 3
  · simp only [gstep, gstep_AM, cfgGen, encGen_zero_zero]
    rw [encGen_succ_a (d + 1) w GR', encGen_succ_a d w GR',
      encGen_eq_zero_cons_tail ((d, w) :: GR')]
    iterate 3 step
    rw [← encGen_eq_zero_cons_tail ((d, w) :: GR')]
    finish

private theorem gstep_MF_sound (gL GR : List (ℕ × ℕ)) :
    match gstep .MF gL GR with
    | none => HaltsFrom (cfgGen .MF gL GR)
    | some (m', gL', GR') => (cfgGen .MF gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR' := by
  rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
  · simp only [gstep, gstep_AM, cfgGen, encGen_nil, encGen_zero_zero]
    execute 3
  · rcases w with _ | _ | w'
    · simp only [gstep, gstep_AM, cfgGen, encGen_zero_zero]
      execute 2
    · simp only [gstep, gstep_AM, cfgGen, encGen_one_zero]
      rw [encGen_zero_one GR']
      execute 3
    · simp only [gstep, gstep_AM]
      refine ⟨⟨some sA, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGen gL,
        (([1] : List (Fin 2)) ^ w') +> encGen GR'⟩⟩, ?_, rfl⟩
      simp only [cfgGen, encGen_cons]
      rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          encGen_succ_m (w' + 2) GR', encGen_succ_m (w' + 1) GR', encGen_succ_m w' GR']
      execute 3
  · simp only [gstep, gstep_AM, cfgGen, encGen_cons]
    rw [show 1 + 1 = 1 + (0 + 1) by rfl, list_pow_add, listblank_append_right_assoc,
        pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        encGen_succ_m (w + 1) GR', encGen_succ_m w GR']
    execute 3
  · simp only [gstep, gstep_AM, cfgGen, encGen_zero_zero]
    rw [encGen_succ_a (d + 1) w GR', encGen_succ_a d w GR',
      encGen_eq_zero_cons_tail ((d, w) :: GR')]
    iterate 3 step
    rw [← encGen_eq_zero_cons_tail ((d, w) :: GR')]
    finish

private theorem gstep_MD_base_nil (GR : List (ℕ × ℕ)) :
    match gstep .MD [] GR with
    | none => HaltsFrom (cfgGen .MD [] GR)
    | some (m', gL', GR') => (cfgGen .MD [] GR) [target_tm]⊢⁺ cfgGen m' gL' GR' := by
  rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
  · simp only [gstep, p01, cfgGen, encGen_nil, encGen_zero_zero]; execute 9
  · rcases w with _ | _ | w'
    · simp only [gstep, pa1, cfgGen, encGen_nil, encGen_zero_zero, encGen_zero_one]; execute 5
    · simp only [gstep, pa1, cfgGen, encGen_nil, encGen_one_one]; rw [encGen_zero_one GR'];
        execute 6
    · simp only [gstep]
      refine ⟨⟨some sA, ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default,
        (([1] : List (Fin 2)) ^ w') +> encGen GR'⟩⟩, ?_, rfl⟩
      simp only [cfgGen, encGen_nil, encGen_cons]
      rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          encGen_succ_m (w' + 2) GR', encGen_succ_m (w' + 1) GR', encGen_succ_m w' GR']
      execute 6
  · simp only [gstep, p01, cfgGen, encGen_nil, encGen_cons]
    rw [show 1 + 1 = 1 + (0 + 1) by rfl, list_pow_add, listblank_append_right_assoc,
        pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        encGen_succ_m (w + 1) GR', encGen_succ_m w GR']
    execute 9
  · simp only [gstep, p01, cfgGen, encGen_nil, encGen_zero_zero]
    rw [encGen_succ_a (d + 1) w GR', encGen_succ_a d w GR',
      encGen_eq_zero_cons_tail ((d, w) :: GR')]
    iterate 9 step
    rw [← encGen_eq_zero_cons_tail ((d, w) :: GR')]
    finish

private theorem gstep_MD_sound (gL GR : List (ℕ × ℕ)) :
    match gstep .MD gL GR with
    | none => HaltsFrom (cfgGen .MD gL GR)
    | some (m', gL', GR') => (cfgGen .MD gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR' := by
  rcases gL with _ | ⟨⟨_ | a, m⟩, gL'⟩
  · exact gstep_MD_base_nil GR
  · rcases m with _ | m'
    · rcases gL' with _ | ⟨⟨_ | a2, m2⟩, gL''⟩
      · simp only [gstep]
        have h1 : (cfgGen .MD [(0, 0)] GR) [target_tm]⊢⁺
            (((([1] : List (Fin 2)) ^ 1) +> encGen []) <{{sD}} (encGen ((0, 0) :: GR))) := by
          simp only [cfgGen, encGen_zero_zero, encGen_nil]
          rw [encGen_eq_zero_cons_tail GR]
          iterate 6 step
          rw [← encGen_eq_zero_cons_tail GR]
          finish
        exact stepPlus_stepStar_stepPlus h1 (ones_D_walk 1 [] ((0, 0) :: GR))
      · simp only [gstep]
        have h1 : (cfgGen .MD ((0, 0) :: (0, m2) :: gL'') GR) [target_tm]⊢⁺
            (((([1] : List (Fin 2)) ^ (m2 + 2)) +> encGen gL'') <{{sD}} (encGen ((0, 0) :: GR))) :=
              by
          rw [cfgGen, encGen_zero_zero ((0, m2) :: gL''), encGen_zero_zero GR,
              encGen_succ_m (m2 + 1) gL'', encGen_succ_m m2 gL'']
          simp only [encGen_cons]
          rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list,
            nil_append_list,
              encGen_succ_m m2 gL'', encGen_eq_zero_cons_tail GR]
          iterate 6 step
          rw [← encGen_eq_zero_cons_tail GR]
          finish
        exact stepPlus_stepStar_stepPlus h1 (ones_D_walk (m2 + 2) gL'' ((0, 0) :: GR))
      · simp only [gstep]
        have h1 : (cfgGen .MD ((0, 0) :: (a2 + 1, m2) :: gL'') GR) [target_tm]⊢⁺
            (((([1] : List (Fin 2)) ^ 1) +> encGen ((a2, m2) :: gL'')) <{{sD}} (encGen ((0,
              0) :: GR))) := by
          simp only [cfgGen, encGen_zero_zero]
          rw [encGen_succ_a a2 m2 gL'', encGen_eq_zero_cons_tail ((a2, m2) :: gL''),
            encGen_eq_zero_cons_tail GR]
          iterate 6 step
          rw [← encGen_eq_zero_cons_tail ((a2, m2) :: gL''), ← encGen_eq_zero_cons_tail GR]
          finish
        exact stepPlus_stepStar_stepPlus h1 (ones_D_walk 1 ((a2, m2) :: gL'') ((0, 0) :: GR))
    · simp only [gstep]
      have h1 : (cfgGen .MD ((0, m' + 1) :: gL') GR) [target_tm]⊢⁺
          (((([1] : List (Fin 2)) ^ m') +> encGen gL') <{{sD}} (encGen (bump3 GR))) := by
        simp only [cfgGen, encGen_cons, bump3]
        rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            encGen_succ_m (m' + 1) gL', encGen_succ_m m' gL',
            ← zero_cons_encGen (bump (bump GR)), ← zero_cons_encGen (bump GR),
              ← zero_cons_encGen GR]
        execute 3
      exact stepPlus_stepStar_stepPlus h1 (ones_D_walk m' gL' (bump3 GR))
  · -- Case gL = (a + 1, m) :: gL'
    have hp01 : encGen (p01 ((a + 1, m) :: gL')) = (0 : Fin 2) >> (1 : Fin 2) >> (encGen ((a,
      m) :: gL')).tail := by
      rcases a with _ | a'
      · simp only [p01]; exact (zero_one_cons_tail_encGen ((0, m) :: gL')).symm
      · simp only [p01]; exact (zero_one_cons_tail_encGen ((a' + 1, m) :: gL')).symm
    rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
    · simp only [gstep, cfgGen, hp01, encGen_nil, encGen_zero_zero]
      rw [encGen_succ_a a m gL', encGen_eq_zero_cons_tail ((a, m) :: gL')]
      execute 9
    · rcases w with _ | _ | w'
      · simp only [gstep, pa1, cfgGen, encGen_zero_zero, encGen_zero_one]
        rw [encGen_succ_a a m gL', encGen_eq_zero_cons_tail ((a, m) :: gL')]
        iterate 5 step
        rw [← encGen_eq_zero_cons_tail ((a, m) :: gL')]
        finish
      · simp only [gstep, pa1, cfgGen, encGen_one_one]
        rw [encGen_zero_one GR', encGen_succ_a a m gL', encGen_eq_zero_cons_tail ((a, m) :: gL')]
        iterate 6 step
        rw [← encGen_eq_zero_cons_tail ((a, m) :: gL')]
        finish
      · simp only [gstep]
        refine
          ⟨⟨some sA,
            ⟨1, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGen ((a, m) :: gL'),
          (([1] : List (Fin 2)) ^ w') +> encGen GR'⟩⟩, ?_, rfl⟩
        simp only [cfgGen]
        rw [encGen_succ_a a m gL', encGen_eq_zero_cons_tail ((a, m) :: gL'),
            encGen_cons 0 (w' + 1 + 1) GR']
        rw [show 0 + 1 = 1 by rfl, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
            encGen_succ_m (w' + 2) GR', encGen_succ_m (w' + 1) GR', encGen_succ_m w' GR']
        iterate 6 step
        rw [← encGen_eq_zero_cons_tail ((a, m) :: gL')]
        finish
    · simp only [gstep, cfgGen, hp01]
      rw [encGen_succ_a a m gL', encGen_eq_zero_cons_tail ((a, m) :: gL')]
      simp only [encGen_cons]
      rw [show 1 + 1 = 1 + (0 + 1) by rfl, list_pow_add, listblank_append_right_assoc,
          pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          encGen_succ_m (w + 1) GR', encGen_succ_m w GR']
      execute 9
    · simp only [gstep, cfgGen, hp01, encGen_zero_zero]
      rw [encGen_succ_a a m gL', encGen_eq_zero_cons_tail ((a, m) :: gL'),
          encGen_succ_a (d + 1) w GR', encGen_succ_a d w GR',
            encGen_eq_zero_cons_tail ((d, w) :: GR')]
      iterate 9 step
      rw [← encGen_eq_zero_cons_tail ((d, w) :: GR')]
      finish

private theorem gstep_sound (m : StackMode) (gL GR : List (ℕ × ℕ)) :
    match gstep m gL GR with
    | none => HaltsFrom (cfgGen m gL GR)
    | some (m', gL', GR') => (cfgGen m gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR' := by
  cases m with
  | MA => exact gstep_MA_sound gL GR
  | MF => exact gstep_MF_sound gL GR
  | MD => exact gstep_MD_sound gL GR

-- Structural properties of `ones_D` and `md_sweep`
private theorem ones_D_mode_eq (n : ℕ) (gL GR : List (ℕ × ℕ)) :
    (ones_D n gL GR).1 = .MD → (ones_D n gL GR).2.1 = gL := by
  induction n using Nat.strongRecOn generalizing GR with
  | ind n ih =>
    rcases n with _ | _ | n'
    · intro _; rfl
    · simp [ones_D]
    · simp only [ones_D]; exact ih n' (by omega) ((0, 0) :: GR)

private theorem ones_D_not_MF (n : ℕ) (gL GR : List (ℕ × ℕ)) :
    (ones_D n gL GR).1 ≠ .MF := by
  induction n using Nat.strongRecOn generalizing GR with
  | ind n ih =>
    rcases n with _ | _ | n'
    · simp [ones_D]
    · simp [ones_D]
    · simp only [ones_D]; exact ih n' (by omega) ((0, 0) :: GR)

private theorem gstep_MD_shrinks {gL GR gL' GR' : List (ℕ × ℕ)}
    (h : gstep .MD gL GR = some (.MD, gL', GR')) : gL'.length < gL.length := by
  rcases gL with _ | ⟨⟨_ | a, m⟩, GL1⟩
  · rcases GR with _ | ⟨⟨_ | _ | d, _ | _ | w⟩, GR'⟩ <;> simp [gstep] at h
  · rcases m with _ | m'
    · rcases GL1 with _ | ⟨⟨_ | a2, m2⟩, GL2⟩
      · simp [gstep, ones_D] at h
      · simp only [gstep, Option.some.injEq] at h
        have hL : (ones_D (m2 + 2) GL2 ((0, 0) :: GR)).2.1 = GL2 :=
          ones_D_mode_eq (m2 + 2) GL2 ((0, 0) :: GR) (congrArg Prod.fst h)
        have hGL' : gL' = GL2 := by rw [← hL]; exact (congrArg (fun x => x.2.1) h).symm
        subst hGL'; simp
      · simp [gstep, ones_D] at h
    · simp only [gstep, Option.some.injEq] at h
      have hL : (ones_D m' GL1 (bump3 GR)).2.1 = GL1 :=
        ones_D_mode_eq m' GL1 (bump3 GR) (congrArg Prod.fst h)
      have hGL' : gL' = GL1 := by rw [← hL]; exact (congrArg (fun x => x.2.1) h).symm
      subst hGL'; simp
  · rcases GR with _ | ⟨⟨_ | _ | d, _ | _ | w⟩, GR'⟩ <;> simp [gstep] at h

private def md_sweep (gL GR : List (ℕ × ℕ)) : Option (StackMode × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  match h : gstep .MD gL GR with
  | none => none
  | some (.MD, gL', GR') =>
    have : gL'.length < gL.length := gstep_MD_shrinks h
    md_sweep gL' GR'
  | some (.MA, gL', GR') => some (.MA, gL', GR')
  | some (.MF, gL', GR') => some (.MF, gL', GR')
termination_by gL.length

private theorem md_sweep_eq_none {gL GR : List (ℕ × ℕ)} (hg : gstep .MD gL GR = none) :
    md_sweep gL GR = none := by
  rw [md_sweep]; split <;> simp_all

private theorem md_sweep_eq_MD {gL GR gL' GR' : List (ℕ × ℕ)} (hg : gstep .MD gL GR = some (.MD,
  gL', GR')) :
    md_sweep gL GR = md_sweep gL' GR' := by
  rw [md_sweep]; split <;> simp_all

private theorem md_sweep_eq_MA {gL GR gL' GR' : List (ℕ × ℕ)} (hg : gstep .MD gL GR = some (.MA,
  gL', GR')) :
    md_sweep gL GR = some (.MA, gL', GR') := by
  rw [md_sweep]; split <;> simp_all

private theorem md_sweep_eq_MF {gL GR gL' GR' : List (ℕ × ℕ)} (hg : gstep .MD gL GR = some (.MF,
  gL', GR')) :
    md_sweep gL GR = some (.MF, gL', GR') := by
  rw [md_sweep]; split <;> simp_all

private theorem md_sweep_sound (gL GR : List (ℕ × ℕ)) :
    match md_sweep gL GR with
    | none => HaltsFrom (cfgGen .MD gL GR)
    | some (m', gL', GR') =>
      (m' = .MA ∨ m' = .MF) ∧ ((cfgGen .MD gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR') := by
  induction gL using (measure (fun (L : List (ℕ × ℕ)) =>
    L.length)).wf.induction generalizing GR with
  | h gL ih =>
    have hs := gstep_MD_sound gL GR
    rcases hg : gstep .MD gL GR with _ | ⟨m1, gL', GR'⟩
    · rw [hg] at hs; rw [md_sweep_eq_none hg]; exact hs
    · rw [hg] at hs
      cases m1 with
      | MA => rw [md_sweep_eq_MA hg]; exact ⟨Or.inl rfl, hs⟩
      | MF => rw [md_sweep_eq_MF hg]; exact ⟨Or.inr rfl, hs⟩
      | MD =>
        rw [md_sweep_eq_MD hg]
        have hlt : gL'.length < gL.length := gstep_MD_shrinks hg
        have ih_res := ih gL' hlt GR'
        rcases hsw : md_sweep gL' GR' with _ | ⟨m'', gL'', GR''⟩
        · rw [hsw] at ih_res
          rcases ih_res with ⟨cfg_h, hstep2, hnone⟩
          exact ⟨cfg_h, stepPlus_trans hs hstep2, hnone⟩
        · rw [hsw] at ih_res
          exact ⟨ih_res.1, stepPlus_trans hs ih_res.2⟩

-- ============================================================================
-- 4. Initial Reachability, Transfer & Structural Audits
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.MA, [(0, 0)], [(0, 0), (1, 0)], ?_, by decide, ⟨(1, 0), by decide, by decide⟩⟩
  rw [evalStackCfg_eq_cfgGen]
  dsimp only [normL, normR, List.map, cfgGen]
  rw [init_nil, encGen_zero_zero [], encGen_zero_zero [(1, 0)], encGen_one_zero [], encGen_nil]
  execute 23

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
          := by
  refine Or.inr ⟨.MF, .MF, (0, 0), id, fun L => (0, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  simp only [evalStackCfg_eq_cfgGen, normL, normR, List.map_cons, id]
  exact gstep_MF_sound (normL L) ((0, 0) :: (z.1, z.2 % 2) :: normR R)

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 0 := by
  rw [encLeft_eq_encGen_normL]
  simp only [normL, List.map_cons, encGen_cons]
  rw [show a + 1 = a + 0 + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 0 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rw [encLeft_eq_encGen_normL] at h
  rcases hL : normL L with _ | ⟨⟨_ | a, b⟩, G'⟩
  · rw [hL] at h; have h1 := congrArg (fun s => s.tail.head) h; simp at h1
  · have hb : b ≤ 2 := allSep3_normL L (0, b) (hL ▸ List.Mem.head _)
    rw [hL] at h
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · rcases G' with _ | ⟨⟨a', b'⟩, G''⟩
      · have h1 := congrArg (fun s => s.tail.tail.head) h; simp [encGen] at h1
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        simp only [encGen_zero_zero, Turing.ListBlank.tail_cons] at h1
        rw [encGen_eq_zero_cons_tail ((a', b') :: G'')] at h1; simp at h1
    · rcases G' with _ | ⟨⟨a', b'⟩, G''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h; simp [encGen] at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        simp only [encGen_zero_one, Turing.ListBlank.tail_cons] at h1
        rw [encGen_eq_zero_cons_tail ((a', b') :: G'')] at h1; simp at h1
    · have he2 : encGen ((0,
        2) :: G') = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGen G' := rfl
      rw [he2] at h
      rcases G' with _ | ⟨⟨a', b'⟩, G''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h; simp at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp only [Turing.ListBlank.tail_cons] at h1
        rw [encGen_eq_zero_cons_tail ((a', b') :: G'')] at h1; simp at h1
  · rw [hL, encGen_succ_a] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons] at h1
    rw [encGen_eq_zero_cons_tail ((a, b) :: G')] at h1; simp at h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rw [encRight_eq_encGen_normR] at h
  rcases hR : normR R with _ | ⟨⟨_ | d, b⟩, G'⟩
  · rw [hR] at h; have h1 := congrArg (fun s => s.tail.head) h; simp at h1
  · have hb : b ≤ 1 := allSep2_normR R (0, b) (hR ▸ List.Mem.head _)
    rw [hR] at h
    have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl
    · rcases G' with _ | ⟨⟨d', b'⟩, G''⟩
      · have h1 := congrArg (fun s => s.tail.tail.head) h; simp [encGen] at h1
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        simp only [encGen_zero_zero, Turing.ListBlank.tail_cons] at h1
        rw [encGen_eq_zero_cons_tail ((d', b') :: G'')] at h1; simp at h1
    · rcases G' with _ | ⟨⟨d', b'⟩, G''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h; simp [encGen] at h1
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        simp only [encGen_zero_one, Turing.ListBlank.tail_cons] at h1
        rw [encGen_eq_zero_cons_tail ((d', b') :: G'')] at h1; simp at h1
  · rw [hR, encGen_succ_a] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons] at h1
    rw [encGen_eq_zero_cons_tail ((d, b) :: G')] at h1; simp at h1

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | MA => exact ⟨sA, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | MF => exact ⟨sF, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | MD => exact ⟨sD, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(1 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(0 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(0 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(1 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 3, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.MA, .MF, .MD], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- 5. Excursion 2: `cfgGen .MD gL ((0, 2) :: GR)` Always Halts (`exc2_halts`)
-- ============================================================================

private def IsAM (m : StackMode) : Prop := m = .MA ∨ m = .MF

private theorem gstep_AM_sound {m : StackMode} (hm : IsAM m) (gL GR : List (ℕ × ℕ)) :
    match gstep_AM gL GR with
    | none => HaltsFrom (cfgGen m gL GR)
    | some (m', gL', GR') => (cfgGen m gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR' := by
  rcases hm with rfl | rfl
  · exact gstep_MA_sound gL GR
  · exact gstep_MF_sound gL GR

private theorem haltsFrom_of_stepPlus {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h12 : c1 [target_tm]⊢⁺ c2) (h2 : HaltsFrom c2) : HaltsFrom c1 := by
  rcases h2 with ⟨ch, h2h, hnone⟩
  exact ⟨ch, stepPlus_trans h12 h2h, hnone⟩

private theorem haltsFrom_of_stepStar {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h12 : c1 [target_tm]⊢* c2) (h2 : HaltsFrom c2) : HaltsFrom c1 := by
  rcases h2 with ⟨ch, h2h, hnone⟩
  exact ⟨ch, stepStar_stepPlus_stepPlus h12 h2h, hnone⟩

private theorem replicate_add_cons {α : Type*} (n : ℕ) (x : α) (xs : List α) :
    List.replicate n x ++ x :: xs = List.replicate (n + 1) x ++ xs := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem ones_D_even (q : ℕ) (gL GR : List (ℕ × ℕ)) :
    ones_D (2 * q) gL GR = (.MD, gL, List.replicate q (0, 0) ++ GR) := by
  induction q generalizing GR with
  | zero => rfl
  | succ q ih =>
    have h2 : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [h2, ones_D, ih ((0, 0) :: GR), replicate_add_cons]

private theorem ones_D_odd (q : ℕ) (gL GR : List (ℕ × ℕ)) :
    ones_D (2 * q + 1) gL GR = (.MA, push01 gL, List.replicate q (0, 0) ++ GR) := by
  induction q generalizing GR with
  | zero => rfl
  | succ q ih =>
    have h2 : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by omega
    rw [h2, ones_D, ih ((0, 0) :: GR), replicate_add_cons]

private theorem consume_zeros_ex {m : StackMode} (hm : IsAM m) (n : ℕ) (gL GR : List (ℕ × ℕ)) :
    ∃ m', IsAM m' ∧
      (cfgGen m gL (List.replicate n (0, 0) ++ GR)) [target_tm]⊢*
        cfgGen m' (List.replicate n (0, 0) ++ gL) GR := by
  induction n generalizing m gL with
  | zero => exact ⟨m, hm, ⟨0, rfl⟩⟩
  | succ k ih =>
    have h1 : (cfgGen m gL ((0, 0) :: (List.replicate k (0, 0) ++ GR))) [target_tm]⊢⁺
        cfgGen .MF ((0, 0) :: gL) (List.replicate k (0, 0) ++ GR) :=
      gstep_AM_sound hm gL ((0, 0) :: (List.replicate k (0, 0) ++ GR))
    rcases ih (Or.inr rfl) ((0, 0) :: gL) with ⟨m', hm', h2⟩
    refine ⟨m', hm', ?_⟩
    rw [List.replicate_succ, List.cons_append]
    rw [replicate_add_cons] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem peel_pairs_star (r : ℕ) (gL GR : List (ℕ × ℕ)) :
    (cfgGen .MD (List.replicate (2 * r) (0, 0) ++ gL) GR) [target_tm]⊢*
      cfgGen .MD gL (List.replicate (2 * r) (0, 0) ++ GR) := by
  induction r generalizing GR with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    have h1 : (cfgGen .MD ((0, 0) :: (0, 0) :: (List.replicate (2 * r) (0, 0) ++ gL)) GR)
        [target_tm]⊢⁺
        cfgGen .MD (List.replicate (2 * r) (0, 0) ++ gL) ((0, 0) :: (0, 0) :: GR) :=
      gstep_MD_sound ((0, 0) :: (0, 0) :: (List.replicate (2 * r) (0, 0) ++ gL)) GR
    have h2 := ih ((0, 0) :: (0, 0) :: GR)
    have hrep1 : List.replicate (2 * (r + 1)) (0, 0) ++ gL =
        (0, 0) :: (0, 0) :: (List.replicate (2 * r) (0, 0) ++ gL) := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
      rfl
    have hrep2 : List.replicate (2 * r) (0, 0) ++ (0, 0) :: (0, 0) :: GR =
        List.replicate (2 * (r + 1)) (0, 0) ++ GR := by
      rw [replicate_add_cons, replicate_add_cons, show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
    rw [hrep1, ← hrep2]
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem peel_01_star (k : ℕ) (H : List (ℕ × ℕ)) (d w : ℕ) (GR : List (ℕ × ℕ)) :
    (cfgGen .MD (List.replicate k (0, 1) ++ H) ((d, w) :: GR)) [target_tm]⊢*
      cfgGen .MD H ((d + 3 * k, w) :: GR) := by
  induction k generalizing d with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : (cfgGen .MD ((0, 1) :: (List.replicate k (0, 1) ++ H)) ((d, w) :: GR)) [target_tm]⊢⁺
        cfgGen .MD (List.replicate k (0, 1) ++ H) ((d + 3, w) :: GR) :=
      gstep_MD_sound ((0, 1) :: (List.replicate k (0, 1) ++ H)) ((d, w) :: GR)
    have h2 := ih (d + 3)
    rw [show d + 3 + 3 * k = d + 3 * (k + 1) by omega] at h2
    rw [List.replicate_succ, List.cons_append]
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem peel_01_split (L : List (ℕ × ℕ)) :
    ∃ k H, L = List.replicate k (0, 1) ++ H ∧ H.head? ≠ some (0, 1) := by
  induction L with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons p L' ih =>
    rcases ih with ⟨k, H, hL', hH⟩
    by_cases hp : p = (0, 1)
    · subst hp; exact ⟨k + 1, H, by rw [hL', List.replicate_succ, List.cons_append], hH⟩
    · exact ⟨0, p :: L', rfl, by simp [hp]⟩

-- 5.1 Potentials, Zero-Coordinate Lexicographic Order, and Well-Foundedness

private def sum_m : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, m) :: G => m + sum_m G

private def zerosL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: G => a + 1 + zerosL G

private def ptsZ : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (_, m) :: G => ptsZ G ++ List.replicate m (zerosL G)

private def P_new : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_ + 1, m) :: G => 2 * (m + sum_m G) + 1
  | (0, m + 1) :: G => 2 * (m + 1 + sum_m G)
  | [(0, 0)] => 0
  | (0, 0) :: (1, m) :: G => 2 * (m + sum_m G) + 1
  | (0, 0) :: (_ + 2, m) :: G => 2 * (m + sum_m G)
  | (0, 0) :: (0, m + 1) :: G => 2 * (m + 1 + sum_m G) - 1
  | (0, 0) :: (0, 0) :: G => P_new G

private def new_ptZ : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a + 1, _) :: G => a + 1 + zerosL G
  | (0, 0) :: (1, _) :: G => zerosL G
  | (0, 0) :: (0, 0) :: G => new_ptZ G
  | _ => 0

private def stripPairs : List (ℕ × ℕ) → List (ℕ × ℕ)
  | (0, 0) :: (0, 0) :: G => stripPairs G
  | L => L

private def pairCount : List (ℕ × ℕ) → ℕ
  | (0, 0) :: (0, 0) :: G => pairCount G + 1
  | _ => 0

private def NoDouble00 : List (ℕ × ℕ) → Prop
  | (0, 0) :: (0, 0) :: _ => False
  | _ => True

private theorem ptsZ_length (L : List (ℕ × ℕ)) : (ptsZ L).length = sum_m L := by
  induction L with
  | nil => rfl
  | cons p G ih =>
    rcases p with ⟨a, m⟩
    simp [ptsZ, sum_m, ih]; omega

private theorem sum_m_replicate_00 (n : ℕ) (G : List (ℕ × ℕ)) :
    sum_m (List.replicate n (0, 0) ++ G) = sum_m G := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, sum_m, ih]

private theorem zerosL_replicate_00 (n : ℕ) (G : List (ℕ × ℕ)) :
    zerosL (List.replicate n (0, 0) ++ G) = n + zerosL G := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, zerosL, ih]; omega

private theorem ptsZ_replicate_00 (n : ℕ) (G : List (ℕ × ℕ)) :
    ptsZ (List.replicate n (0, 0) ++ G) = ptsZ G := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ptsZ, ih]

private theorem P_new_replicate_2r (r : ℕ) (G : List (ℕ × ℕ)) :
    P_new (List.replicate (2 * r) (0, 0) ++ G) = P_new G := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    exact ih

private theorem P_new_cons_replicate_2r (r : ℕ) (G : List (ℕ × ℕ)) :
    P_new ((0, 0) :: (List.replicate (2 * r) (0, 0) ++ G)) = P_new ((0, 0) :: G) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    exact ih

private theorem new_ptZ_replicate_2r (r : ℕ) (G : List (ℕ × ℕ)) :
    new_ptZ (List.replicate (2 * r) (0, 0) ++ G) = new_ptZ G := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    exact ih

private theorem new_ptZ_cons_replicate_2r (r : ℕ) (G : List (ℕ × ℕ)) :
    new_ptZ ((0, 0) :: (List.replicate (2 * r) (0, 0) ++ G)) = new_ptZ ((0, 0) :: G) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    exact ih

private theorem stripPairs_replicate_2r (r : ℕ) (G : List (ℕ × ℕ)) :
    stripPairs (List.replicate (2 * r) (0, 0) ++ G) = stripPairs G := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    exact ih

private theorem stripPairs_cons_replicate_2r (r : ℕ) (G : List (ℕ × ℕ)) :
    stripPairs ((0, 0) :: (List.replicate (2 * r) (0, 0) ++ G)) = stripPairs ((0, 0) :: G) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    exact ih

private theorem stripPairs_spec (L : List (ℕ × ℕ)) :
    L = List.replicate (2 * pairCount L) (0, 0) ++ stripPairs L ∧
    NoDouble00 (stripPairs L) := by
  match L with
  | (0, 0) :: (0, 0) :: G =>
    rcases stripPairs_spec G with ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    simp only [pairCount, stripPairs]
    rw [show 2 * (pairCount G + 1) = 2 * pairCount G + 1 + 1 by omega,
        List.replicate_succ, List.replicate_succ]
    exact congrArg (fun x => (0, 0) :: (0, 0) :: x) h1
  | [] => exact ⟨rfl, trivial⟩
  | [(0, 0)] => exact ⟨rfl, trivial⟩
  | (0, 0) :: (0, _ + 1) :: _ => exact ⟨rfl, trivial⟩
  | (0, 0) :: (_ + 1, _) :: _ => exact ⟨rfl, trivial⟩
  | (0, _ + 1) :: _ => exact ⟨rfl, trivial⟩
  | (_ + 1, _) :: _ => exact ⟨rfl, trivial⟩
termination_by L.length

private theorem stripPairs_of_noDouble00 {L : List (ℕ × ℕ)} (h : NoDouble00 L) : stripPairs L = L :=
  by
  match L with
  | (0, 0) :: (0, 0) :: _ => exact False.elim h
  | [] => rfl
  | [(0, 0)] => rfl
  | (0, 0) :: (0, _ + 1) :: _ => rfl
  | (0, 0) :: (_ + 1, _) :: _ => rfl
  | (0, _ + 1) :: _ => rfl
  | (_ + 1, _) :: _ => rfl

private theorem zerosL_stripPairs_le (L : List (ℕ × ℕ)) : zerosL (stripPairs L) ≤ zerosL L := by
  have h := (stripPairs_spec L).1
  conv_rhs => rw [h]
  rw [zerosL_replicate_00]; omega

private theorem P_new_stripPairs (L : List (ℕ × ℕ)) : P_new (stripPairs L) = P_new L := by
  have h := (stripPairs_spec L).1
  conv_rhs => rw [h]
  rw [P_new_replicate_2r]

private theorem sum_m_stripPairs (L : List (ℕ × ℕ)) : sum_m (stripPairs L) = sum_m L := by
  have h := (stripPairs_spec L).1
  conv_rhs => rw [h]
  rw [sum_m_replicate_00]

private theorem ptsZ_stripPairs (L : List (ℕ × ℕ)) : ptsZ (stripPairs L) = ptsZ L := by
  have h := (stripPairs_spec L).1
  conv_rhs => rw [h]
  rw [ptsZ_replicate_00]

private theorem new_ptZ_stripPairs (L : List (ℕ × ℕ)) : new_ptZ (stripPairs L) = new_ptZ L := by
  have h := (stripPairs_spec L).1
  conv_rhs => rw [h]
  rw [new_ptZ_replicate_2r]

private theorem P_new_le_two_sum_m_add_one (L : List (ℕ × ℕ)) : P_new L ≤ 2 * sum_m L + 1 := by
  match L with
  | [] => simp [P_new, sum_m]
  | (_ + 1, m) :: G => simp [P_new, sum_m]
  | (0, m + 1) :: G => simp [P_new, sum_m]
  | [(0, 0)] => simp [P_new, sum_m]
  | (0, 0) :: (1, m) :: G => simp [P_new, sum_m]
  | (0, 0) :: (_ + 2, m) :: G => simp [P_new, sum_m]
  | (0, 0) :: (0, m + 1) :: G => simp [P_new, sum_m]; omega
  | (0, 0) :: (0, 0) :: G =>
    have ih := P_new_le_two_sum_m_add_one G
    simp only [P_new, sum_m] at *; omega
termination_by L.length

private theorem two_sum_m_le_P_new_max (L : List (ℕ × ℕ)) :
    2 * sum_m L ≤ max (P_new L) (P_new ((0, 0) :: L)) := by
  match L with
  | [] => simp [P_new, sum_m]
  | (_ + 1, m) :: G => simp [P_new, sum_m]
  | (0, m + 1) :: G => simp [P_new, sum_m]
  | [(0, 0)] => simp [P_new, sum_m]
  | (0, 0) :: (1, m) :: G => simp [P_new, sum_m]
  | (0, 0) :: (_ + 2, m) :: G => simp [P_new, sum_m]
  | (0, 0) :: (0, m + 1) :: G => simp [P_new, sum_m]
  | (0, 0) :: (0, 0) :: G =>
    have ih := two_sum_m_le_P_new_max G
    simp only [P_new, sum_m] at *; omega
termination_by L.length

private theorem two_sum_m_le_of_P_new_bounds {L : List (ℕ × ℕ)} {q : ℕ}
    (h1 : P_new L ≤ q) (h2 : P_new ((0, 0) :: L) ≤ q) : 2 * sum_m L ≤ q :=
  le_trans (two_sum_m_le_P_new_max L) (max_le h1 h2)

private theorem P_new_replicate_00_le {L : List (ℕ × ℕ)} {q : ℕ} (n : ℕ)
    (h1 : P_new L ≤ q) (h2 : P_new ((0, 0) :: L) ≤ q) :
    P_new (List.replicate n (0, 0) ++ L) ≤ q := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hn : n = 2 * r := by omega
    rw [hn, P_new_replicate_2r]; exact h1
  · rw [hr, show 2 * r + 1 = 2 * r + 1 by rfl, List.replicate_succ, List.cons_append,
        P_new_cons_replicate_2r]
    exact h2

private theorem new_ptZ_le_zerosL (L : List (ℕ × ℕ)) : new_ptZ L ≤ zerosL L := by
  match L with
  | [] => simp [new_ptZ, zerosL]
  | (a + 1, _) :: G => simp [new_ptZ, zerosL]
  | (0, 0) :: (1, _) :: G => simp [new_ptZ, zerosL]; omega
  | (0, 0) :: (0, 0) :: G =>
    have ih := new_ptZ_le_zerosL G
    simp only [new_ptZ, zerosL] at *; omega
  | [(0, 0)] => simp [new_ptZ, zerosL]
  | (0, 0) :: (_ + 2, _) :: _ => simp [new_ptZ, zerosL]
  | (0, 0) :: (0, _ + 1) :: _ => simp [new_ptZ, zerosL]
  | (0, _ + 1) :: _ => simp [new_ptZ, zerosL]
termination_by L.length

private theorem new_ptZ_lt_zerosL {L : List (ℕ × ℕ)} (hne : L ≠ []) : new_ptZ L < zerosL L := by
  match L with
  | [] => exact False.elim (hne rfl)
  | (a + 1, _) :: G => simp [new_ptZ, zerosL]
  | (0, 0) :: (1, _) :: G => simp [new_ptZ, zerosL]; omega
  | (0, 0) :: (0, 0) :: G =>
    have hle := new_ptZ_le_zerosL G
    simp only [new_ptZ, zerosL] at *; omega
  | [(0, 0)] => simp [new_ptZ, zerosL]
  | (0, 0) :: (_ + 2, _) :: _ => simp [new_ptZ, zerosL]
  | (0, 0) :: (0, _ + 1) :: _ => simp [new_ptZ, zerosL]
  | (0, _ + 1) :: _ => simp [new_ptZ, zerosL]

private theorem P_new_push01_bounds (G : List (ℕ × ℕ)) :
    P_new (push01 G) ≤ 2 * sum_m G + 2 ∧ P_new ((0, 0) :: push01 G) ≤ 2 * sum_m G + 2 := by
  rcases G with _ | ⟨⟨_ | a, m⟩, G'⟩
  · simp [push01, P_new, sum_m]
  · simp [push01, P_new, sum_m]; omega
  · have h1 := P_new_le_two_sum_m_add_one ((0, 0) :: (a, m) :: G')
    have h2 := P_new_le_two_sum_m_add_one ((0, 0) :: (0, 0) :: (a, m) :: G')
    simp only [push01, sum_m] at h1 h2 ⊢; omega

-- Strict equal-length lexicographic order on `List ℕ`

private inductive LexLt : List ℕ → List ℕ → Prop
  | lt {x y : ℕ} {xs ys : List ℕ} : x < y → xs.length = ys.length → LexLt (x :: xs) (y :: ys)
  | cons {x : ℕ} {xs ys : List ℕ} : LexLt xs ys → LexLt (x :: xs) (x :: ys)

private def LexLe (xs ys : List ℕ) : Prop := LexLt xs ys ∨ xs = ys

private theorem lexLt_len_eq {xs ys : List ℕ} (h : LexLt xs ys) : xs.length = ys.length := by
  induction h with
  | lt _ hlen => simp [hlen]
  | cons _ ih => simp [ih]

private theorem lexLt_trans {xs ys zs : List ℕ} (h1 : LexLt xs ys) (h2 : LexLt ys zs) : LexLt xs zs
  := by
  induction h1 generalizing zs with
  | lt hxy hlen =>
    cases h2 with
    | lt hyz hlen2 => exact LexLt.lt (Nat.lt_trans hxy hyz) (hlen.trans hlen2)
    | cons h2' => exact LexLt.lt hxy (hlen.trans (lexLt_len_eq h2'))
  | cons _ ih =>
    cases h2 with
    | lt hyz hlen2 => exact LexLt.lt hyz ((lexLt_len_eq ‹_›).trans hlen2)
    | cons h2' => exact LexLt.cons (ih h2')

private theorem lexLe_trans {xs ys zs : List ℕ} (h1 : LexLe xs ys) (h2 : LexLe ys zs) : LexLe xs zs
  := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lexLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

private theorem lexLe_lt_trans {xs ys zs : List ℕ} (h1 : LexLe xs ys) (h2 : LexLt ys zs) : LexLt xs
  zs := by
  rcases h1 with h1 | rfl
  · exact lexLt_trans h1 h2
  · exact h2

private theorem lexLt_le_trans {xs ys zs : List ℕ} (h1 : LexLt xs ys) (h2 : LexLe ys zs) : LexLt xs
  zs := by
  rcases h2 with h2 | rfl
  · exact lexLt_trans h1 h2
  · exact h1

private theorem lexLt_append_right {xs ys zs1 zs2 : List ℕ} (h : LexLt xs ys)
    (hl : zs1.length = zs2.length) : LexLt (xs ++ zs1) (ys ++ zs2) := by
  induction h with
  | lt hxy hlen =>
    simp only [List.cons_append]
    exact LexLt.lt hxy (by simp [hlen, hl])
  | cons _ ih =>
    simp only [List.cons_append]
    exact LexLt.cons ih

private theorem lexLt_append_left (p : List ℕ) {xs ys : List ℕ} (h : LexLt xs ys) :
    LexLt (p ++ xs) (p ++ ys) := by
  induction p with
  | nil => exact h
  | cons x p' ih => exact LexLt.cons ih

private theorem lexLt_append_singleton_of_lt (xs : List ℕ) {a b : ℕ} (h : a < b) :
    LexLt (xs ++ [a]) (xs ++ [b]) :=
  lexLt_append_left xs (LexLt.lt h rfl)

private theorem lexLt_snoc {xs ys : List ℕ} {a b : ℕ} (h : LexLt xs ys ∨ (xs = ys ∧ a < b)) :
    LexLt (xs ++ [a]) (ys ++ [b]) := by
  rcases h with hlt | ⟨rfl, hab⟩
  · exact lexLt_append_right hlt rfl
  · exact lexLt_append_singleton_of_lt xs hab

private theorem lexLt_acc_of_len : ∀ (n : ℕ) (xs : List ℕ), xs.length = n → Acc LexLt xs
  | 0, [], _ => Acc.intro [] (fun _ h => nomatch h)
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, x :: xs, h => by
    have hlen : xs.length = n := by simpa using h
    clear h
    induction x using Nat.strongRecOn generalizing xs with
    | ind x ihx =>
      have hacc_xs : Acc LexLt xs := lexLt_acc_of_len n xs hlen
      induction hacc_xs with
      | intro xs _ ihxs =>
        refine Acc.intro (x :: xs) (fun ys hlt => ?_)
        cases hlt with
        | lt hxy hlen2 => exact ihx _ hxy _ (hlen2.trans hlen)
        | cons hlt' => exact ihxs _ hlt' ((lexLt_len_eq hlt').trans hlen)

private theorem lexLt_wf : WellFounded LexLt :=
  ⟨fun xs => lexLt_acc_of_len xs.length xs rfl⟩

private def Exc2Lt (L1 L2 : List (ℕ × ℕ)) : Prop :=
  P_new L1 < P_new L2 ∨ (P_new L1 = P_new L2 ∧ LexLt (ptsZ L1) (ptsZ L2))

private theorem exc2Lt_trans {L1 L2 L3 : List (ℕ × ℕ)} (h1 : Exc2Lt L1 L2) (h2 : Exc2Lt L2 L3) :
    Exc2Lt L1 L3 := by
  rcases h1 with h1 | ⟨hp1, hz1⟩
  · rcases h2 with h2 | ⟨hp2, _⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (hp2 ▸ h1)
  · rcases h2 with h2 | ⟨hp2, hz2⟩
    · exact Or.inl (hp1.symm ▸ h2)
    · exact Or.inr ⟨hp1.trans hp2, lexLt_trans hz1 hz2⟩

private theorem exc2Lt_stripPairs_iff (L1 L2 : List (ℕ × ℕ)) :
    Exc2Lt (stripPairs L1) L2 ↔ Exc2Lt L1 L2 := by
  simp only [Exc2Lt, P_new_stripPairs, ptsZ_stripPairs]

private theorem exc2Lt_acc : ∀ (p : ℕ) (L : List (ℕ × ℕ)), P_new L = p → Acc Exc2Lt L := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ihp =>
    intro L hP
    have hgen : ∀ (zs : List ℕ) (L0 : List (ℕ × ℕ)),
      P_new L0 = p → ptsZ L0 = zs → Acc Exc2Lt L0 := by
      intro zs
      induction zs using lexLt_wf.induction with
      | h zs ihz =>
        intro L0 hP0 hz0
        refine Acc.intro L0 (fun L' hlt => ?_)
        rcases hlt with hPlt | ⟨hPeq, hzlt⟩
        · exact ihp (P_new L') (hP0 ▸ hPlt) L' rfl
        · exact ihz (ptsZ L') (hz0 ▸ hzlt) L' (hPeq.trans hP0) rfl
    exact hgen (ptsZ L) L hP rfl

private theorem exc2Lt_wf : WellFounded Exc2Lt :=
  ⟨fun L => exc2Lt_acc (P_new L) L rfl⟩

-- 5.2 Inductive Specifications (`DrainPost`, `DrainSpec`, `TopPost`, `TopSpec`, `W2Halts`)

private def DrainPost (L L_out : List (ℕ × ℕ)) : Prop :=
  P_new L_out ≤ P_new L + 1 ∧
  P_new ((0, 0) :: L_out) ≤ P_new L + 1 ∧
  (P_new L = 2 * sum_m L + 1 →
    P_new ((0, 0) :: L_out) = P_new L ∧
    sum_m L_out = sum_m L + 1 ∧
    ptsZ L_out = ptsZ L ++ [new_ptZ L]) ∧
  (sum_m L_out = sum_m L →
    LexLt (ptsZ L_out) (ptsZ L) ∨
    (ptsZ L_out = ptsZ L ∧
      (P_new ((0, 0) :: L_out) = 2 * sum_m L_out + 1 →
        new_ptZ ((0, 0) :: L_out) ≤ zerosL (stripPairs L) + 1) ∧
      (P_new L_out = 2 * sum_m L_out + 1 →
        new_ptZ L_out ≤ zerosL (stripPairs L) + 2) ∧
      (P_new ((0, 0) :: L_out) = 2 * sum_m L_out →
        zerosL (stripPairs ((0, 0) :: L_out)) + 1 ≤ zerosL (stripPairs L)))) ∧
  (P_new L + 1 = 2 * sum_m L →
    sum_m L_out + 1 = sum_m L →
    P_new L_out = 2 * sum_m L_out + 1 →
    ∀ pref z, ptsZ L = pref ++ [z] →
      LexLt (ptsZ L_out) pref ∨ (ptsZ L_out = pref ∧ new_ptZ L_out ≤ z))

private def DrainSpec (gL : List (ℕ × ℕ)) : Prop :=
  (∀ GR, HaltsFrom (cfgGen .MD gL ((0, 0) :: GR))) ∨
  ∃ m' L', IsAM m' ∧ DrainPost gL L' ∧
    ∀ GR, (cfgGen .MD gL ((0, 0) :: GR)) [target_tm]⊢⁺ cfgGen m' L' GR

private def TopPost (H H_out : List (ℕ × ℕ)) : Prop :=
  P_new H_out ≤ P_new H + 1 ∧
  P_new ((0, 0) :: H_out) ≤ P_new H + 1 ∧
  (P_new H = 2 * sum_m H + 1 →
    P_new H_out = P_new H ∧
    sum_m H_out = sum_m H + 1 ∧
    ptsZ H_out = ptsZ H ++ [new_ptZ H]) ∧
  (sum_m H_out = sum_m H →
    LexLt (ptsZ H_out) (ptsZ H) ∨
    (ptsZ H_out = ptsZ H ∧
      (P_new H_out = 2 * sum_m H_out + 1 → new_ptZ H_out < zerosL H) ∧
      (P_new H_out = 2 * sum_m H_out → zerosL (stripPairs H_out) + 2 < zerosL H)))

private def TopSpec (H : List (ℕ × ℕ)) : Prop :=
  (∀ GR, HaltsFrom (cfgGen .MD H GR)) ∨
  ∃ m' H', IsAM m' ∧ TopPost H H' ∧
    ∀ GR, (cfgGen .MD H GR) [target_tm]⊢⁺ cfgGen m' H' GR

private def W2Halts (L : List (ℕ × ℕ)) : Prop :=
  ∀ w GR, HaltsFrom (cfgGen .MD L ((0, w + 2) :: GR))

private theorem drainPost_of_strict {L L_out : List (ℕ × ℕ)}
    (h1 : P_new L_out ≤ P_new L + 1)
    (h2 : P_new ((0, 0) :: L_out) ≤ P_new L + 1)
    (hC : P_new L ≠ 2 * sum_m L + 1)
    (hCm1 : P_new L + 1 ≠ 2 * sum_m L)
    (hsub : sum_m L_out < sum_m L ∨ LexLt (ptsZ L_out) (ptsZ L)) :
    DrainPost L L_out := by
  refine ⟨h1, h2, fun h => False.elim (hC h), fun heq => ?_, fun h => False.elim (hCm1 h)⟩
  rcases hsub with hlt | hzlt
  · omega
  · exact Or.inl hzlt

private theorem drainPost_lexLe {L L_out : List (ℕ × ℕ)} (hd : DrainPost L L_out)
    (heq : sum_m L_out = sum_m L) : LexLe (ptsZ L_out) (ptsZ L) := by
  rcases hd.2.2.2.1 heq with hlt | ⟨heqz, _⟩
  · exact Or.inl hlt
  · exact Or.inr heqz

private theorem topPost_lexLe {H H_out : List (ℕ × ℕ)} (ht : TopPost H H_out)
    (heq : sum_m H_out = sum_m H) : LexLe (ptsZ H_out) (ptsZ H) := by
  rcases ht.2.2.2 heq with hlt | ⟨heqz, _⟩
  · exact Or.inl hlt
  · exact Or.inr heqz

private theorem drainPost_prepend_2r (r : ℕ) {L L_out : List (ℕ × ℕ)} (hd : DrainPost L L_out) :
    DrainPost (List.replicate (2 * r) (0, 0) ++ L) (List.replicate (2 * r) (0, 0) ++ L_out) := by
  rcases hd with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [P_new_replicate_2r, P_new_replicate_2r]
  · rwa [P_new_cons_replicate_2r, P_new_replicate_2r]
  · intro hC
    rw [P_new_replicate_2r, sum_m_replicate_00] at hC
    rcases h3 hC with ⟨ha, hb, hc⟩
    rw [P_new_cons_replicate_2r, P_new_replicate_2r, sum_m_replicate_00, sum_m_replicate_00,
        ptsZ_replicate_00, ptsZ_replicate_00, new_ptZ_replicate_2r]
    exact ⟨ha, hb, hc⟩
  · intro heq
    rw [sum_m_replicate_00, sum_m_replicate_00] at heq
    rw [ptsZ_replicate_00, ptsZ_replicate_00, P_new_cons_replicate_2r, P_new_replicate_2r,
        sum_m_replicate_00, new_ptZ_cons_replicate_2r, new_ptZ_replicate_2r,
        stripPairs_replicate_2r, stripPairs_cons_replicate_2r]
    exact h4 heq
  · intro hCm1 hsub1 hCLo pref z hpts
    rw [P_new_replicate_2r, sum_m_replicate_00] at hCm1
    rw [sum_m_replicate_00, sum_m_replicate_00] at hsub1
    rw [P_new_replicate_2r, sum_m_replicate_00] at hCLo
    rw [ptsZ_replicate_00] at hpts
    rw [ptsZ_replicate_00, new_ptZ_replicate_2r]
    exact h5 hCm1 hsub1 hCLo pref z hpts

private theorem drainSpec_of_core {L : List (ℕ × ℕ)} (hc : DrainSpec (stripPairs L)) : DrainSpec L
  := by
  have hspec := (stripPairs_spec L).1
  set r := pairCount L
  set Lc := stripPairs L
  rcases hc with hhalt | ⟨m', L_out, hm', hpost, hreach⟩
  · left; intro GR
    rw [hspec]
    have hp := peel_pairs_star r Lc ((0, 0) :: GR)
    rw [replicate_add_cons] at hp
    have hrep : List.replicate (2 * r + 1) (0, 0) ++ GR =
        (0, 0) :: (List.replicate (2 * r) (0, 0) ++ GR) := rfl
    rw [hrep] at hp
    exact haltsFrom_of_stepStar hp (hhalt (List.replicate (2 * r) (0, 0) ++ GR))
  · right
    rcases consume_zeros_ex hm' (2 * r) L_out [] with ⟨m'', hm'', _⟩
 -- Obtain mode `m''` uniformly across `GR`
    have hm_unif : ∃ m'', IsAM m'' ∧ ∀ GR,
        (cfgGen m' L_out (List.replicate (2 * r) (0, 0) ++ GR)) [target_tm]⊢*
          cfgGen m'' (List.replicate (2 * r) (0, 0) ++ L_out) GR := by
      cases r with
      | zero => exact ⟨m', hm', fun GR => ⟨0, rfl⟩⟩
      | succ r' =>
        refine ⟨.MF, Or.inr rfl, fun GR => ?_⟩
        have hstep1 : (cfgGen m' L_out ((0, 0) :: (List.replicate (2 * r' + 1) (0, 0) ++ GR)))
            [target_tm]⊢⁺ cfgGen .MF ((0, 0) :: L_out) (List.replicate (2 * r' + 1) (0, 0) ++ GR) :=
          gstep_AM_sound hm' L_out ((0, 0) :: (List.replicate (2 * r' + 1) (0, 0) ++ GR))
        have hloop : ∀ k G0 GR0,
            (cfgGen .MF G0 (List.replicate k (0, 0) ++ GR0)) [target_tm]⊢*
              cfgGen .MF (List.replicate k (0, 0) ++ G0) GR0 := by
          intro k
          induction k with
          | zero => intro G0 GR0; exact ⟨0, rfl⟩
          | succ k ih =>
            intro G0 GR0
            have ha := gstep_MF_sound G0 ((0, 0) :: (List.replicate k (0, 0) ++ GR0))
            have hb := ih ((0, 0) :: G0) GR0
            rw [replicate_add_cons] at hb
            rw [List.replicate_succ, List.cons_append]
            exact stepStar_trans (stepPlus_stepStar ha) hb
        have h2 := hloop (2 * r' + 1) ((0, 0) :: L_out) GR
        rw [replicate_add_cons] at h2
        rw [show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega]
        exact stepStar_trans (stepPlus_stepStar hstep1) h2
    rcases hm_unif with ⟨m'', hm'', hcons⟩
    refine ⟨m'', List.replicate (2 * r) (0, 0) ++ L_out, hm'', ?_, ?_⟩
    · rw [hspec]; exact drainPost_prepend_2r r hpost
    · intro GR
      rw [hspec]
      have hp := peel_pairs_star r Lc ((0, 0) :: GR)
      rw [replicate_add_cons] at hp
      have hrep : List.replicate (2 * r + 1) (0, 0) ++ GR =
          (0, 0) :: (List.replicate (2 * r) (0, 0) ++ GR) := rfl
      rw [hrep] at hp
      exact stepStar_stepPlus_stepPlus hp
        (stepPlus_stepStar_stepPlus (hreach (List.replicate (2 * r) (0, 0) ++ GR)) (hcons GR))

private theorem consume_zeros_MF (k : ℕ) (G0 GR0 : List (ℕ × ℕ)) :
    (cfgGen .MF G0 (List.replicate k (0, 0) ++ GR0)) [target_tm]⊢*
      cfgGen .MF (List.replicate k (0, 0) ++ G0) GR0 := by
  induction k generalizing G0 with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have ha := gstep_MF_sound G0 ((0, 0) :: (List.replicate k (0, 0) ++ GR0))
    have hb := ih ((0, 0) :: G0)
    rw [replicate_add_cons] at hb
    rw [List.replicate_succ, List.cons_append]
    exact stepStar_trans (stepPlus_stepStar ha) hb

private theorem consume_zeros_succ {m : StackMode} (hm : IsAM m) (k : ℕ) (G0 GR0 : List (ℕ × ℕ)) :
    (cfgGen m G0 (List.replicate (k + 1) (0, 0) ++ GR0)) [target_tm]⊢⁺
      cfgGen .MF (List.replicate (k + 1) (0, 0) ++ G0) GR0 := by
  have ha : (cfgGen m G0 ((0, 0) :: (List.replicate k (0, 0) ++ GR0))) [target_tm]⊢⁺
      cfgGen .MF ((0, 0) :: G0) (List.replicate k (0, 0) ++ GR0) :=
    gstep_AM_sound hm G0 ((0, 0) :: (List.replicate k (0, 0) ++ GR0))
  have hb := consume_zeros_MF k ((0, 0) :: G0) GR0
  rw [replicate_add_cons] at hb
  rw [List.replicate_succ, List.cons_append]
  exact stepPlus_stepStar_stepPlus ha hb

private theorem w2Halts_of_core {L : List (ℕ × ℕ)} (hd : DrainSpec (stripPairs L))
    (hw : W2Halts (stripPairs L)) : W2Halts L := by
  have hspec := (stripPairs_spec L).1
  set Lc := stripPairs L
  rcases hr : pairCount L with _ | r'
  · rw [hr] at hspec; rw [hspec]; exact hw
  · rw [hr] at hspec
    intro w GR
    rw [hspec]
    have hp := peel_pairs_star (r' + 1) Lc ((0, w + 2) :: GR)
    have hrep : List.replicate (2 * (r' + 1)) (0, 0) ++ ((0, w + 2) :: GR) =
        (0, 0) :: (List.replicate (2 * r' + 1) (0, 0) ++ ((0, w + 2) :: GR)) := by
      rw [show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega]; rfl
    rw [hrep] at hp
    rcases hd with hhalt | ⟨m', L_out, hm', _, hreach⟩
    · exact haltsFrom_of_stepStar hp (hhalt _)
    · have h1 := hreach (List.replicate (2 * r' + 1) (0, 0) ++ ((0, w + 2) :: GR))
      have h2 := consume_zeros_succ hm' (2 * r') L_out ((0, w + 2) :: GR)
      have h3 : HaltsFrom (cfgGen .MF (List.replicate (2 * r' + 1) (0, 0) ++ L_out) ((0,
        w + 2) :: GR)) :=
        gstep_MF_sound _ ((0, w + 2) :: GR)
      exact haltsFrom_of_stepStar hp (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) h3)

-- 5.3 Non-Recursive `top00` from IH + `drain_iter` + `consume_one_10`

private theorem top00_of_ih {bound H : List (ℕ × ℕ)}
    (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L')
    (hhead : H.head? = some (0, 0))
    (hlt : Exc2Lt H bound) : TopSpec H := by
  have hspec := (stripPairs_spec H).1
  have hno := (stripPairs_spec H).2
  set Hc := stripPairs H
  rcases hr : pairCount H with _ | r'
  · rw [hr] at hspec
    have hH_eq : H = Hc := hspec
    rw [hH_eq] at hhead hlt ⊢
    rcases Hc with _ | ⟨⟨a, b⟩, Htail⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      rcases Htail with _ | ⟨⟨_ | _ | a2, m2⟩, G⟩
      · -- H = [(0, 0)]
        right
        refine ⟨.MF, [(0, 0), (0, 0)], Or.inr rfl, ?_, fun GR => ?_⟩
        · refine ⟨by simp [P_new], by simp [P_new], by simp [P_new, sum_m], fun _ => ?_⟩
          right; refine ⟨rfl, fun _ => by simp [new_ptZ, zerosL], fun h => by
            simp [P_new, sum_m] at h⟩
        · have h1 := gstep_MD_sound [(0, 0)] GR
          have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: GR)
          exact stepPlus_trans h1 h2
      · -- H = (0, 0) :: (0, m2) :: G, and `m2 ≥ 1` since `NoDouble00`
        rcases m2 with _ | m2'
        · exact False.elim hno
        · rcases Nat.even_or_odd m2' with ⟨q, hq⟩ | ⟨q, hq⟩
          · -- m2 = 2*q + 1, ones_D (2*q + 3) = (.MA, push01 G, (0,0)^(q+2) ++ GR)
            have hm2 : m2' + 1 + 2 = 2 * (q + 1) + 1 := by omega
            right
            refine ⟨.MF, List.replicate (q + 2) (0, 0) ++ push01 G, Or.inr rfl, ?_, fun GR => ?_⟩
            · have hsum_H : sum_m ((0, 0) :: (0, m2' + 1) :: G) = m2' + 1 + sum_m G := by
                simp [sum_m]
              have hP_H : P_new ((0, 0) :: (0, m2' + 1) :: G) = 2 * (m2' + 1 + sum_m G) - 1 := rfl
              rcases G with _ | ⟨⟨_ | ag, mg⟩, G'⟩
              · -- push01 [] = [(0, 0)]
                refine ⟨?_, ?_, ?_, ?_⟩
                · have hb := P_new_push01_bounds []
                  have hle := P_new_replicate_00_le (q + 2) hb.1 hb.2
                  simp [sum_m] at hle; rw [hP_H]; omega
                · have hb := P_new_push01_bounds []
                  have hle := P_new_replicate_00_le (q + 2 + 1) hb.1 hb.2
                  rw [← List.cons_append, ← List.replicate_succ]
                  simp [sum_m] at hle; rw [hP_H]; omega
                · rw [hP_H, hsum_H]; omega
                · rw [sum_m_replicate_00, hsum_H]; simp [push01, sum_m]
              · -- G = (0, mg) :: G', push01 G = (0, mg + 1) :: G'
                have hb := P_new_push01_bounds ((0, mg) :: G')
                have hPout1 : P_new (List.replicate (q + 2) (0, 0) ++ (0, mg + 1) :: G') ≤
                    2 * (m2' + 1 + sum_m ((0, mg) :: G')) := by
                  have hle := P_new_replicate_00_le (q + 2) hb.1 hb.2
                  simp [push01] at hle; omega
                have hPout2 : P_new ((0,
                  0) :: (List.replicate (q + 2) (0, 0) ++ (0, mg + 1) :: G')) ≤
                    2 * (m2' + 1 + sum_m ((0, mg) :: G')) := by
                  have hle := P_new_replicate_00_le (q + 2 + 1) hb.1 hb.2
                  rw [← List.cons_append, ← List.replicate_succ]
                  simp [push01] at hle; omega
                refine ⟨by rw [hP_H]; simp only [push01]; omega,
                        by rw [hP_H]; simp only [push01]; omega,
                        by rw [hP_H, hsum_H]; omega, fun heq => ?_⟩
                rw [sum_m_replicate_00, hsum_H] at heq
                simp only [push01, sum_m] at heq
                have hq0 : q = 0 := by omega
                have hm2_0 : m2' = 0 := by omega
                subst hm2_0
                left
                rw [ptsZ_replicate_00]
                simp only [push01, ptsZ, zerosL, List.replicate_zero, List.append_nil,
                    List.replicate_succ', List.nil_append, ← List.append_assoc]
                apply lexLt_append_left (ptsZ G' ++ List.replicate mg (zerosL G'))
                exact LexLt.lt (by omega) rfl
              · -- G = (ag + 1, mg) :: G', push01 G = (0, 0) :: (ag, mg) :: G'
                have hsum_out : sum_m (List.replicate (q + 2) (0,
                  0) ++ push01 ((ag + 1, mg) :: G')) =
                    mg + sum_m G' := by simp [sum_m_replicate_00, push01, sum_m]
                have hle1 : P_new (List.replicate (q + 2) (0, 0) ++ push01 ((ag + 1, mg) :: G')) ≤
                    2 * (mg + sum_m G') + 1 := by
                  have := P_new_le_two_sum_m_add_one (List.replicate (q + 2) (0,
                    0) ++ push01 ((ag + 1, mg) :: G'))
                  omega
                have hle2 : P_new ((0,
                  0) :: (List.replicate (q + 2) (0, 0) ++ push01 ((ag + 1, mg) :: G'))) ≤
                    2 * (mg + sum_m G') + 1 := by
                  have := P_new_le_two_sum_m_add_one ((0,
                    0) :: (List.replicate (q + 2) (0, 0) ++ push01 ((ag + 1, mg) :: G')))
                  simp [sum_m] at this; omega
                refine ⟨by rw [hP_H]; simp [sum_m]; omega,
                        by rw [hP_H]; simp [sum_m]; omega,
                        by rw [hP_H, hsum_H]; omega,
                        fun heq => by rw [hsum_out, hsum_H] at heq; simp [sum_m] at heq⟩
            · have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G) GR
              simp only [gstep, hm2, ones_D_odd] at h1
              rw [replicate_add_cons] at h1
              exact stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) (q + 1) (push01 G) GR)
          · -- m2 = 2*q + 2, ones_D (2*q + 4) = (.MD, G, (0,0)^(q+3) ++ GR)
            have hm2 : m2' + 1 + 2 = 2 * (q + 2) := by omega
            have hPG_lt : P_new G < P_new ((0, 0) :: (0, m2' + 1) :: G) := by
              have hle := P_new_le_two_sum_m_add_one G
              simp only [P_new]; omega
            rcases (ih G (exc2Lt_trans (Or.inl hPG_lt) hlt)).1 with hhalt |
              ⟨m', Lg, hm', hpost, hreach⟩
            · left; intro GR
              have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G) GR
              simp only [gstep, hm2, ones_D_even] at h1
              rw [replicate_add_cons, List.replicate_succ, List.cons_append] at h1
              exact haltsFrom_of_stepPlus h1 (hhalt (List.replicate (q + 2) (0, 0) ++ GR))
            · right
              refine ⟨.MF, List.replicate (q + 2) (0, 0) ++ Lg, Or.inr rfl, ?_, fun GR => ?_⟩
              · have hsum_Lg : 2 * sum_m Lg ≤ P_new G + 1 :=
                  two_sum_m_le_of_P_new_bounds hpost.1 hpost.2.1
                have hPG : P_new G ≤ 2 * sum_m G + 1 := P_new_le_two_sum_m_add_one G
                have hsm_le : sum_m Lg ≤ sum_m G + 1 := by omega
                have hP1 : P_new (List.replicate (q + 2) (0, 0) ++ Lg) ≤ 2 * sum_m Lg + 1 := by
                  have := P_new_le_two_sum_m_add_one (List.replicate (q + 2) (0, 0) ++ Lg)
                  rwa [sum_m_replicate_00] at this
                have hP2 : P_new ((0,
                  0) :: (List.replicate (q + 2) (0, 0) ++ Lg)) ≤ 2 * sum_m Lg + 1 := by
                  have := P_new_le_two_sum_m_add_one ((0,
                    0) :: (List.replicate (q + 2) (0, 0) ++ Lg))
                  simp [sum_m, sum_m_replicate_00] at this; omega
                refine ⟨by simp only [P_new]; omega,
                        by simp only [P_new]; omega,
                        by simp only [P_new, sum_m]; omega,
                        fun heq => by
                          rw [sum_m_replicate_00] at heq; simp only [sum_m] at heq; omega⟩
              · have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G) GR
                simp only [gstep, hm2, ones_D_even] at h1
                rw [replicate_add_cons, List.replicate_succ, List.cons_append] at h1
                have h2 := hreach (List.replicate (q + 2) (0, 0) ++ GR)
                exact stepPlus_trans (stepPlus_trans h1 h2) (consume_zeros_succ hm' (q + 1) Lg GR)
      · -- H = (0, 0) :: (1, m2) :: G
        right
        refine ⟨.MF, (0, 0) :: (0, m2 + 1) :: G, Or.inr rfl, ?_, fun GR => ?_⟩
        · refine ⟨by simp [P_new]; omega, by simp [P_new]; omega, ?_, ?_⟩
          · intro _
            refine ⟨by simp [P_new]; omega, by simp [sum_m]; omega, ?_⟩
            simp [ptsZ, new_ptZ, List.replicate_succ', List.append_assoc]
          · intro heq; simp [sum_m] at heq
        · have h1 := gstep_MD_sound ((0, 0) :: (1, m2) :: G) GR
          simp only [gstep, ones_D, push01] at h1
          have h2 := gstep_MA_sound ((0, m2 + 1) :: G) ((0, 0) :: GR)
          exact stepPlus_trans h1 h2
      · -- H = (0, 0) :: (a2 + 2, m2) :: G
        right
        refine ⟨.MF, (0, 0) :: (0, 0) :: (a2, m2) :: G, Or.inr rfl, ?_, fun GR => ?_⟩
        · have hP1 : P_new ((a2, m2) :: G) ≤ 2 * (m2 + sum_m G) + 1 := P_new_le_two_sum_m_add_one _
          have hP2 : P_new ((0, 0) :: (a2, m2) :: G) ≤ 2 * (m2 + sum_m G) + 1 := by
            have := P_new_le_two_sum_m_add_one ((0, 0) :: (a2, m2) :: G)
            simpa [sum_m] using this
          refine ⟨by simpa [P_new] using hP1,
                  by simpa [P_new] using hP2,
                  by simp [P_new, sum_m], fun _ => ?_⟩
          right
          refine ⟨by simp [ptsZ], fun _ => ?_, fun _ => ?_⟩
          · have := new_ptZ_le_zerosL ((a2, m2) :: G)
            simp only [new_ptZ, zerosL] at this ⊢; omega
          · have := zerosL_stripPairs_le ((a2, m2) :: G)
            simp only [stripPairs, zerosL] at this ⊢; omega
        · have h1 := gstep_MD_sound ((0, 0) :: (a2 + 2, m2) :: G) GR
          simp only [gstep, ones_D, push01] at h1
          have h2 := gstep_MA_sound ((0, 0) :: (a2, m2) :: G) ((0, 0) :: GR)
          exact stepPlus_trans h1 h2
  · rw [hr] at hspec
    have hlt_c : Exc2Lt Hc bound := (exc2Lt_stripPairs_iff H bound).mpr hlt
    rcases (ih Hc hlt_c).1 with hhalt | ⟨m', Ld, hm', hpost, hreach⟩
    · left; intro GR
      rw [hspec]
      have hp := peel_pairs_star (r' + 1) Hc GR
      have hrep : List.replicate (2 * (r' + 1)) (0, 0) ++ GR =
          (0, 0) :: (List.replicate (2 * r' + 1) (0, 0) ++ GR) := by
        rw [show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega]; rfl
      rw [hrep] at hp
      exact haltsFrom_of_stepStar hp (hhalt _)
    · right
      refine ⟨.MF, List.replicate (2 * r' + 1) (0, 0) ++ Ld, Or.inr rfl, ?_, ?_⟩
      · have hzH : zerosL H = 2 * (r' + 1) + zerosL Hc := by
          conv_lhs => rw [hspec]; rw [zerosL_replicate_00]
        have hPH : P_new H = P_new Hc := (P_new_stripPairs H).symm
        have hsmH : sum_m H = sum_m Hc := (sum_m_stripPairs H).symm
        have hptsH : ptsZ H = ptsZ Hc := (ptsZ_stripPairs H).symm
        have hnpH : new_ptZ H = new_ptZ Hc := (new_ptZ_stripPairs H).symm
        have hrep_odd : List.replicate (2 * r' + 1) (0, 0) ++ Ld =
            (0, 0) :: (List.replicate (2 * r') (0, 0) ++ Ld) := rfl
        have hP1 : P_new (List.replicate (2 * r' + 1) (0, 0) ++ Ld) = P_new ((0, 0) :: Ld) := by
          rw [hrep_odd, P_new_cons_replicate_2r]
        have hP2 : P_new ((0, 0) :: (List.replicate (2 * r' + 1) (0, 0) ++ Ld)) = P_new Ld := by
          rw [hrep_odd]; simp only [P_new, P_new_replicate_2r]
        have hnp1 : new_ptZ (List.replicate (2 * r' + 1) (0, 0) ++ Ld) = new_ptZ ((0,
          0) :: Ld) := by
          rw [hrep_odd, new_ptZ_cons_replicate_2r]
        have hsp1 : stripPairs (List.replicate (2 * r' + 1) (0, 0) ++ Ld) = stripPairs ((0,
          0) :: Ld) := by
          rw [hrep_odd, stripPairs_cons_replicate_2r]
        have hspHc : stripPairs Hc = Hc := stripPairs_of_noDouble00 hno
        refine ⟨by rw [hP1, hPH]; exact hpost.2.1,
                by rw [hP2, hPH]; exact hpost.1, ?_, ?_⟩
        · intro hC
          rw [hPH, hsmH] at hC
          rcases hpost.2.2.1 hC with ⟨ha, hb, hc⟩
          rw [hP1, hPH, sum_m_replicate_00, hsmH, ptsZ_replicate_00, hptsH, hnpH]
          exact ⟨ha, hb, hc⟩
        · intro heq
          rw [sum_m_replicate_00, hsmH] at heq
          rw [ptsZ_replicate_00, hptsH, hP1, hnp1, hsp1, sum_m_replicate_00]
          rcases hpost.2.2.2.1 heq with hltz | ⟨heqz, hnp0, _, hsp0⟩
          · exact Or.inl hltz
          · right
            refine ⟨heqz, fun hC1 => ?_, fun hC0 => ?_⟩
            · have := hnp0 hC1; rw [hspHc] at this; omega
            · have := hsp0 hC0; rw [hspHc] at this; omega
      · intro GR
        rw [hspec]
        have hp := peel_pairs_star (r' + 1) Hc GR
        have hrep : List.replicate (2 * (r' + 1)) (0, 0) ++ GR =
            (0, 0) :: (List.replicate (2 * r' + 1) (0, 0) ++ GR) := by
          rw [show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega]; rfl
        rw [hrep] at hp
        exact stepStar_stepPlus_stepPlus hp
          (stepPlus_trans (hreach _) (consume_zeros_succ hm' (2 * r') Ld GR))

private theorem drain_iter {bound : List (ℕ × ℕ)}
    (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L')
    (q r w : ℕ) : ∀ (m : StackMode) (L : List (ℕ × ℕ)), IsAM m →
    P_new L + q ≤ P_new bound →
    (∀ GR, HaltsFrom (cfgGen m L ((2 * q + r, w) :: GR))) ∨
    ∃ m' L', IsAM m' ∧
      (q = 0 → L' = L) ∧
      (q > 0 → P_new L' ≤ P_new L + q ∧ P_new ((0, 0) :: L') ≤ P_new L + q) ∧
      P_new L' ≤ P_new L + q ∧
      ∀ GR, (cfgGen m L ((2 * q + r, w) :: GR)) [target_tm]⊢* cfgGen m' L' ((r, w) :: GR) := by
  induction q with
  | zero =>
    intro m L hm _
    right
    exact ⟨m, L, hm, fun _ => rfl, fun h => by omega, by omega, fun GR => ⟨0, by simp⟩⟩
  | succ q ihq =>
    intro m L hm hPb
    have hlt : Exc2Lt L bound := Or.inl (by omega)
    rcases (ih L hlt).1 with hhalt | ⟨m1, L1, hm1, hpost, hreach⟩
    · left; intro GR
      have h1 : (cfgGen m L ((2 * (q + 1) + r, w) :: GR)) [target_tm]⊢⁺
          cfgGen .MD L ((0, 0) :: (2 * q + r, w) :: GR) := by
        rw [show 2 * (q + 1) + r = (2 * q + r) + 2 by omega]
        exact gstep_AM_sound hm L ((2 * q + r + 2, w) :: GR)
      exact haltsFrom_of_stepPlus h1 (hhalt ((2 * q + r, w) :: GR))
    · have hPb1 : P_new L1 + q ≤ P_new bound := by have := hpost.1; omega
      rcases ihq m1 L1 hm1 hPb1 with hhalt2 | ⟨m', L', hm', hq0, hqpos, hPle, hreach2⟩
      · left; intro GR
        have h1 : (cfgGen m L ((2 * (q + 1) + r, w) :: GR)) [target_tm]⊢⁺
            cfgGen .MD L ((0, 0) :: (2 * q + r, w) :: GR) := by
          rw [show 2 * (q + 1) + r = (2 * q + r) + 2 by omega]
          exact gstep_AM_sound hm L ((2 * q + r + 2, w) :: GR)
        exact haltsFrom_of_stepPlus (stepPlus_trans h1 (hreach ((2 * q + r, w) :: GR))) (hhalt2 GR)
      · right
        refine ⟨m', L', hm', fun h => by
          omega, fun _ => ?_, by have := hpost.1; omega, fun GR => ?_⟩
        · cases q with
          | zero =>
            have hL'eq := hq0 rfl; subst hL'eq
            exact ⟨hpost.1, hpost.2.1⟩
          | succ q' =>
            have hqp := hqpos (by omega)
            have := hpost.1
            exact ⟨by omega, by omega⟩
        · have h1 : (cfgGen m L ((2 * (q + 1) + r, w) :: GR)) [target_tm]⊢⁺
              cfgGen .MD L ((0, 0) :: (2 * q + r, w) :: GR) := by
            rw [show 2 * (q + 1) + r = (2 * q + r) + 2 by omega]
            exact gstep_AM_sound hm L ((2 * q + r + 2, w) :: GR)
          exact stepStar_trans (stepPlus_stepStar (stepPlus_trans h1 (hreach ((2 * q + r,
            w) :: GR))))
            (hreach2 GR)

-- Key shared Case H3 step: for `L = (0, 1) :: H` with `H.head? = some (0, 0)`,
-- running `top00 H → L1`, `drain00 L1 → L2` produces `L2` with `Exc2Lt L2 L` and exact `ptsZ`
-- control!
private theorem step_01_00_pair {bound H : List (ℕ × ℕ)}
    (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L')
    (hhead : H.head? = some (0, 0))
    (h_exc : ∀ X, Exc2Lt X ((0, 1) :: H) → Exc2Lt X bound) :
    (∀ w GR, HaltsFrom (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR))) ∨
    ∃ m2 L2, IsAM m2 ∧
      Exc2Lt L2 ((0, 1) :: H) ∧
      (sum_m L2 ≤ sum_m ((0, 1) :: H)) ∧
      (sum_m L2 = sum_m ((0, 1) :: H) →
        P_new L2 ≤ 2 * sum_m L2 ∧ LexLt (ptsZ L2) (ptsZ ((0, 1) :: H))) ∧
      (sum_m L2 + 1 = sum_m ((0, 1) :: H) →
        P_new L2 = 2 * sum_m L2 + 1 →
        LexLt (ptsZ L2) (ptsZ H) ∨ (ptsZ L2 = ptsZ H ∧ new_ptZ L2 < zerosL H)) ∧
      ∀ w GR, (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR)) [target_tm]⊢⁺
        cfgGen m2 L2 ((1, w) :: GR) := by
  set L0 := (0, 1) :: H
  set s := sum_m L0
  have hs : s = sum_m H + 1 := by simp [s, L0, sum_m]; omega
  have hPL0 : P_new L0 = 2 * s := by simp [L0, P_new, s, sum_m]
  have hPH_le : P_new H ≤ 2 * sum_m H + 1 := P_new_le_two_sum_m_add_one H
  have hH_lt : Exc2Lt H L0 := Or.inl (by omega)
  rcases top00_of_ih ih hhead (h_exc H hH_lt) with hhalt1 | ⟨m1, L1, hm1, htop, hreach1⟩
  · left; intro w GR
    have h0 : (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR)) [target_tm]⊢⁺ cfgGen .MD H ((3, w) :: GR) :=
      gstep_MD_sound ((0, 1) :: H) ((0, w) :: GR)
    exact haltsFrom_of_stepPlus h0 (hhalt1 ((3, w) :: GR))
  · have hPL1_lt : P_new L1 < P_new L0 := by
      by_cases hC : P_new H = 2 * sum_m H + 1
      · have := (htop.2.2.1 hC).1; omega
      · have := htop.1; omega
    have hL1_lt : Exc2Lt L1 L0 := Or.inl hPL1_lt
    rcases (ih L1 (h_exc L1 hL1_lt)).1 with hhalt2 | ⟨m2, L2, hm2, hdrain, hreach2⟩
    · left; intro w GR
      have h0 : (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR)) [target_tm]⊢⁺ cfgGen .MD H ((3,
        w) :: GR) :=
        gstep_MD_sound ((0, 1) :: H) ((0, w) :: GR)
      have h1 := hreach1 ((3, w) :: GR)
      have h2 : (cfgGen m1 L1 ((3, w) :: GR)) [target_tm]⊢⁺ cfgGen .MD L1 ((0, 0) :: (1,
        w) :: GR) :=
        gstep_AM_sound hm1 L1 ((3, w) :: GR)
      exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_trans h0 h1) h2) (hhalt2 ((1, w) :: GR))
    · right
      have hPL2_le : P_new L2 ≤ 2 * s := by have := hdrain.1; omega
      have hPL2_0_le : P_new ((0, 0) :: L2) ≤ 2 * s := by have := hdrain.2.1; omega
      have hsm2_le : sum_m L2 ≤ s := by
        have := two_sum_m_le_of_P_new_bounds hPL2_le hPL2_0_le; omega
      have hH_ne : H ≠ [] := by intro he; simp [he] at hhead
      have hptsL0 : ptsZ L0 = ptsZ H ++ [zerosL H] := by simp [L0, ptsZ]
      have hcase_eq : sum_m L2 = s → P_new L2 ≤ 2 * sum_m L2 ∧ LexLt (ptsZ L2) (ptsZ L0) := by
        intro hsm2_eq
        refine ⟨by omega, ?_⟩
        by_cases hCH : P_new H = 2 * sum_m H + 1
        · rcases htop.2.2.1 hCH with ⟨hPL1_eq, hsm1_eq, hpts1_eq⟩
          have hsm1_s : sum_m L1 = s := by omega
          have hle2 := drainPost_lexLe hdrain (by omega)
          have hlt1 : LexLt (ptsZ L1) (ptsZ L0) := by
            rw [hpts1_eq, hptsL0]
            exact lexLt_append_singleton_of_lt (ptsZ H) (new_ptZ_lt_zerosL hH_ne)
          exact lexLe_lt_trans hle2 hlt1
        · have hsm1_le : sum_m L1 ≤ sum_m H := by
            have := two_sum_m_le_of_P_new_bounds htop.1 htop.2.1; omega
          have hPL1_le : P_new L1 ≤ 2 * sum_m L1 + 1 := P_new_le_two_sum_m_add_one L1
          have hsm2_from_1 : 2 * sum_m L2 ≤ P_new L1 + 1 :=
            two_sum_m_le_of_P_new_bounds hdrain.1 hdrain.2.1
          have hsm1_eq : sum_m L1 = sum_m H := by omega
          have hCL1 : P_new L1 = 2 * sum_m L1 + 1 := by omega
          rcases hdrain.2.2.1 hCL1 with ⟨_, _, hpts2_eq⟩
          rw [hpts2_eq, hptsL0]
          rcases htop.2.2.2 hsm1_eq with hlt1 | ⟨heq1, hnp1, _⟩
          · exact lexLt_snoc (Or.inl hlt1)
          · exact lexLt_snoc (Or.inr ⟨heq1, hnp1 hCL1⟩)
      have hcase_sub1 : sum_m L2 + 1 = s → P_new L2 = 2 * sum_m L2 + 1 →
          LexLt (ptsZ L2) (ptsZ H) ∨ (ptsZ L2 = ptsZ H ∧ new_ptZ L2 < zerosL H) := by
        intro hsm2_sub hCL2
        by_cases hCH : P_new H = 2 * sum_m H + 1
        · rcases htop.2.2.1 hCH with ⟨hPL1_eq, hsm1_eq, hpts1_eq⟩
          have hCm1 : P_new L1 + 1 = 2 * sum_m L1 := by omega
          have hsub1 : sum_m L2 + 1 = sum_m L1 := by omega
          rcases hdrain.2.2.2.2 hCm1 hsub1 hCL2 (ptsZ H) (new_ptZ H) hpts1_eq with hlt | ⟨heq, hnp⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, lt_of_le_of_lt hnp (new_ptZ_lt_zerosL hH_ne)⟩
        · have hsm1_le : sum_m L1 ≤ sum_m H := by
            have := two_sum_m_le_of_P_new_bounds htop.1 htop.2.1; omega
          have hPL1_le : P_new L1 ≤ 2 * sum_m L1 + 1 := P_new_le_two_sum_m_add_one L1
          have hPL2_from_1 : P_new L2 ≤ P_new L1 + 1 := hdrain.1
          have hsm1_eq : sum_m L1 = sum_m H := by omega
          have hCL1_ne : P_new L1 ≠ 2 * sum_m L1 + 1 := by
            intro hC1
            have := (hdrain.2.2.1 hC1).2.1; omega
          have hPL1_eq : P_new L1 = 2 * sum_m L1 := by omega
          have hsm2_eq1 : sum_m L2 = sum_m L1 := by omega
          rcases htop.2.2.2 hsm1_eq with hlt1 | ⟨heq1, _, hsp1⟩
          · exact Or.inl (lexLe_lt_trans (drainPost_lexLe hdrain hsm2_eq1) hlt1)
          · rcases hdrain.2.2.2.1 hsm2_eq1 with hlt2 | ⟨heq2, _, hnp2, _⟩
            · exact Or.inl (heq1 ▸ hlt2)
            · right
              refine ⟨heq2.trans heq1, ?_⟩
              have h1 := hnp2 hCL2
              have h2 := hsp1 hPL1_eq
              omega
      have hL2_exc : Exc2Lt L2 L0 := by
        by_cases hPlt : P_new L2 < 2 * s
        · exact Or.inl (by omega)
        · have hPeq : P_new L2 = 2 * s := by omega
          have hsm2_eq : sum_m L2 = s := by
            have := P_new_le_two_sum_m_add_one L2; omega
          exact Or.inr ⟨by omega, (hcase_eq hsm2_eq).2⟩
      refine ⟨m2, L2, hm2, hL2_exc, hsm2_le, hcase_eq, hcase_sub1, fun w GR => ?_⟩
      have h0 : (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR)) [target_tm]⊢⁺ cfgGen .MD H ((3,
        w) :: GR) :=
        gstep_MD_sound ((0, 1) :: H) ((0, w) :: GR)
      have h1 := hreach1 ((3, w) :: GR)
      have h2 : (cfgGen m1 L1 ((3, w) :: GR)) [target_tm]⊢⁺ cfgGen .MD L1 ((0, 0) :: (1,
        w) :: GR) :=
        gstep_AM_sound hm1 L1 ((3, w) :: GR)
      exact stepPlus_trans (stepPlus_trans (stepPlus_trans h0 h1) h2) (hreach2 ((1, w) :: GR))

private theorem chain_top00_3 {H L1 o1 o2 o3 : List (ℕ × ℕ)} (hH_ne : H ≠ [])
    (ht : TopPost H L1) (hd1 : DrainPost L1 o1) (hd2 : DrainPost o1 o2) (hd3 : DrainPost o2 o3)
    (hsm3 : sum_m o3 = sum_m H + 2) :
    LexLt (ptsZ o3) (ptsZ H ++ [zerosL H, zerosL H + 1]) := by
  have hPH : P_new H ≤ 2 * sum_m H + 1 := P_new_le_two_sum_m_add_one H
  have hPL1_le : P_new L1 ≤ 2 * sum_m H + 1 := by
    by_cases hC : P_new H = 2 * sum_m H + 1
    · have := (ht.2.2.1 hC).1; omega
    · have := ht.1; omega
  have h2o3 : 2 * sum_m o3 ≤ P_new o2 + 1 := two_sum_m_le_of_P_new_bounds hd3.1 hd3.2.1
  have ho2_le : P_new o2 ≤ P_new o1 + 1 := hd2.1
  have ho1_le : P_new o1 ≤ P_new L1 + 1 := hd1.1
  have hPL1_eq : P_new L1 = 2 * sum_m H + 1 := by omega
  have hPo1_eq : P_new o1 = 2 * sum_m H + 2 := by omega
  have hPo2_eq : P_new o2 = 2 * sum_m H + 3 := by omega
  have hsm_o1_eq : sum_m o1 = sum_m H + 1 := by
    have h1 := P_new_le_two_sum_m_add_one o1
    have h2 := two_sum_m_le_of_P_new_bounds hd1.1 hd1.2.1
    omega
  have hsm_o2_eq : sum_m o2 = sum_m H + 1 := by
    have h1 := P_new_le_two_sum_m_add_one o2
    have h2 := two_sum_m_le_of_P_new_bounds hd2.1 hd2.2.1
    omega
  have hCo2 : P_new o2 = 2 * sum_m o2 + 1 := by omega
  have hpts_o3 : ptsZ o3 = ptsZ o2 ++ [new_ptZ o2] := (hd3.2.2.1 hCo2).2.2
  have hle_o2_o1 : LexLe (ptsZ o2) (ptsZ o1) := drainPost_lexLe hd2 (by omega)
  have hlt_o1 : LexLt (ptsZ o1) (ptsZ H ++ [zerosL H]) := by
    by_cases hCH : P_new H = 2 * sum_m H + 1
    · rcases ht.2.2.1 hCH with ⟨_, hsm1, hpts1⟩
      have hle_o1_L1 : LexLe (ptsZ o1) (ptsZ L1) := drainPost_lexLe hd1 (by omega)
      have hlt_L1 : LexLt (ptsZ L1) (ptsZ H ++ [zerosL H]) := by
        rw [hpts1]; exact lexLt_append_singleton_of_lt (ptsZ H) (new_ptZ_lt_zerosL hH_ne)
      exact lexLe_lt_trans hle_o1_L1 hlt_L1
    · have hsm1_le : sum_m L1 ≤ sum_m H := by
        have := two_sum_m_le_of_P_new_bounds ht.1 ht.2.1; omega
      have hsm1_eq : sum_m L1 = sum_m H := by
        have := P_new_le_two_sum_m_add_one L1; omega
      have hCL1 : P_new L1 = 2 * sum_m L1 + 1 := by omega
      have hpts_o1 : ptsZ o1 = ptsZ L1 ++ [new_ptZ L1] := (hd1.2.2.1 hCL1).2.2
      rw [hpts_o1]
      rcases ht.2.2.2 hsm1_eq with hlt1 | ⟨heq1, hnp1, _⟩
      · exact lexLt_snoc (Or.inl hlt1)
      · exact lexLt_snoc (Or.inr ⟨heq1, hnp1 hCL1⟩)
  have hlt_o2 : LexLt (ptsZ o2) (ptsZ H ++ [zerosL H]) := lexLe_lt_trans hle_o2_o1 hlt_o1
  rw [hpts_o3,
    show ptsZ H ++ [zerosL H, zerosL H + 1] = (ptsZ H ++ [zerosL H]) ++ [zerosL H + 1] by simp]
  exact lexLt_append_right hlt_o2 rfl

private theorem step_m2_prep {bound G : List (ℕ × ℕ)}
    (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L')
    (m0 : ℕ) (hPG : 2 * sum_m G + 2 < P_new bound) :
    (∀ d w GR, HaltsFrom (cfgGen .MD ((0, m0 + 2) :: G) ((d, w) :: GR))) ∨
    ∃ m1 L1, IsAM m1 ∧
      P_new L1 ≤ 2 * sum_m G + 2 ∧
      P_new ((0, 0) :: L1) ≤ 2 * sum_m G + 2 ∧
      ∀ d w GR, (cfgGen .MD ((0, m0 + 2) :: G) ((d, w) :: GR)) [target_tm]⊢⁺
        cfgGen m1 L1 ((d + 3, w) :: GR) := by
  rcases Nat.even_or_odd m0 with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- m0 + 1 = 2*r + 1
    have hm : m0 + 1 = 2 * r + 1 := by omega
    have hb := P_new_push01_bounds G
    right
    cases r with
    | zero =>
      refine ⟨.MA, push01 G, Or.inl rfl, hb.1, hb.2, fun d w GR => ?_⟩
      have h1 := gstep_MD_sound ((0, m0 + 2) :: G) ((d, w) :: GR)
      simp only [gstep, hm, ones_D_odd, bump3, bump, List.replicate_zero, List.nil_append] at h1
      exact h1
    | succ r' =>
      refine ⟨.MF, List.replicate (r' + 1) (0, 0) ++ push01 G, Or.inr rfl,
              P_new_replicate_00_le (r' + 1) hb.1 hb.2,
              P_new_replicate_00_le (r' + 2) hb.1 hb.2, fun d w GR => ?_⟩
      have h1 := gstep_MD_sound ((0, m0 + 2) :: G) ((d, w) :: GR)
      simp only [gstep, hm, ones_D_odd, bump3, bump] at h1
      exact stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) r' (push01 G) ((d + 3, w) :: GR))
  · -- m0 + 1 = 2*(r + 1)
    have hm : m0 + 1 = 2 * (r + 1) := by omega
    have hPG_lt : P_new G < P_new bound := by
      have := P_new_le_two_sum_m_add_one G; omega
    rcases (ih G (Or.inl hPG_lt)).1 with hhalt | ⟨mg, Lg, hmg, hpost, hreach⟩
    · left; intro d w GR
      have h1 := gstep_MD_sound ((0, m0 + 2) :: G) ((d, w) :: GR)
      simp only [gstep, hm, ones_D_even, bump3, bump] at h1
      rw [List.replicate_succ, List.cons_append] at h1
      exact haltsFrom_of_stepPlus h1 (hhalt (List.replicate r (0, 0) ++ (d + 3, w) :: GR))
    · have hP1 : P_new Lg ≤ 2 * sum_m G + 2 := by
        have := P_new_le_two_sum_m_add_one G; have := hpost.1; omega
      have hP2 : P_new ((0, 0) :: Lg) ≤ 2 * sum_m G + 2 := by
        have := P_new_le_two_sum_m_add_one G; have := hpost.2.1; omega
      right
      cases r with
      | zero =>
        refine ⟨mg, Lg, hmg, hP1, hP2, fun d w GR => ?_⟩
        have h1 := gstep_MD_sound ((0, m0 + 2) :: G) ((d, w) :: GR)
        simp only [gstep, hm, ones_D_even, bump3, bump] at h1
        exact stepPlus_trans h1 (hreach ((d + 3, w) :: GR))
      | succ r' =>
        refine ⟨.MF, List.replicate (r' + 1) (0, 0) ++ Lg, Or.inr rfl,
                P_new_replicate_00_le (r' + 1) hP1 hP2,
                P_new_replicate_00_le (r' + 2) hP1 hP2, fun d w GR => ?_⟩
        have h1 := gstep_MD_sound ((0, m0 + 2) :: G) ((d, w) :: GR)
        simp only [gstep, hm, ones_D_even, bump3, bump] at h1
        rw [List.replicate_succ, List.cons_append] at h1
        exact stepPlus_trans (stepPlus_trans h1 (hreach (List.replicate (r' + 1) (0, 0) ++ (d + 3,
          w) :: GR)))
          (consume_zeros_succ hmg r' Lg ((d + 3, w) :: GR))

private theorem P_new_p01_cons (a m0 : ℕ) (G : List (ℕ × ℕ)) :
    P_new ((0, 0) :: p01 ((a + 1, m0) :: G)) ≤ 2 * (m0 + sum_m G) + 1 := by
  rcases a with _ | a'
  · simp [p01, P_new]; omega
  · have := P_new_le_two_sum_m_add_one ((a', m0) :: G)
    simp only [p01, P_new, sum_m] at this ⊢; omega

private theorem sum_m_replicate_01 (k : ℕ) (H : List (ℕ × ℕ)) :
    sum_m (List.replicate k (0, 1) ++ H) = k + sum_m H := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, sum_m, ih]; omega

private theorem P_new_replicate_01_succ (k : ℕ) (H : List (ℕ × ℕ)) :
    P_new (List.replicate (k + 1) (0, 1) ++ H) = 2 * (k + 1 + sum_m H) := by
  simp only [List.replicate_succ, List.cons_append, P_new, sum_m_replicate_01]
  omega

private theorem consume_one_10 {bound L : List (ℕ × ℕ)} {m : StackMode}
    (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L')
    (hm : IsAM m)
    (hlt : Exc2Lt L bound) :
    (∀ GR, HaltsFrom (cfgGen m L ((1, 0) :: GR))) ∨
    ∃ m' L_out, IsAM m' ∧
      (P_new L = 2 * sum_m L + 1 →
        sum_m L_out = sum_m L + 1 ∧ ptsZ L_out = ptsZ L ++ [new_ptZ L]) ∧
      (P_new L ≤ 2 * sum_m L →
        sum_m L_out ≤ sum_m L ∧
        (sum_m L_out = sum_m L → LexLe (ptsZ L_out) (ptsZ L))) ∧
      ∀ GR, (cfgGen m L ((1, 0) :: GR)) [target_tm]⊢⁺ cfgGen m' L_out GR := by
  have h_exc_L : ∀ X, Exc2Lt X L → Exc2Lt X bound := fun X hX => exc2Lt_trans hX hlt
  have hPL_le_bound : P_new L ≤ P_new bound := by
    rcases hlt with h | ⟨h, _⟩ <;> omega
  rcases peel_01_split L with ⟨k, H, hL_eq, hH_ne01⟩
  cases k with
  | zero =>
    rw [List.replicate_zero, List.nil_append] at hL_eq
    subst hL_eq
    rcases L with _ | ⟨⟨_ | a, m0⟩, G⟩
    · -- L = []
      right
      refine ⟨.MA, [(1, 1)], Or.inl rfl, fun _ => ⟨rfl, rfl⟩,
              fun h => by simp [P_new, sum_m] at h, fun GR => ?_⟩
      exact stepPlus_trans (gstep_AM_sound hm [] ((1, 0) :: GR)) (gstep_MD_sound [] ((0, 1) :: GR))
    · rcases m0 with _ | _ | m0'
      · -- L = (0, 0) :: G
        rcases top00_of_ih ih rfl hlt with hhalt | ⟨m1, L1, hm1, htop, hreach⟩
        · left; intro GR
          exact haltsFrom_of_stepPlus (gstep_AM_sound hm ((0, 0) :: G) ((1, 0) :: GR)) (hhalt ((0,
            1) :: GR))
        · right
          refine ⟨.MA, (1, 0) :: L1, Or.inl rfl, ?_, ?_, fun GR => ?_⟩
          · intro hC
            rcases htop.2.2.1 hC with ⟨_, hsm, hpts⟩
            exact ⟨by simp [sum_m, hsm], by simp [ptsZ, hpts]⟩
          · intro hCle
            have hsm1 : sum_m L1 ≤ sum_m ((0, 0) :: G) := by
              have := two_sum_m_le_of_P_new_bounds htop.1 htop.2.1; omega
            refine ⟨by simp only [sum_m, Nat.zero_add] at hsm1 ⊢; omega, fun heq => ?_⟩
            simp only [sum_m, Nat.zero_add] at heq
            simpa [ptsZ] using topPost_lexLe htop (by simpa [sum_m] using heq)
          · exact stepPlus_trans
              (stepPlus_trans (gstep_AM_sound hm ((0, 0) :: G) ((1, 0) :: GR)) (hreach ((0,
                1) :: GR)))
              (gstep_AM_sound hm1 L1 ((0, 1) :: GR))
      · simp at hH_ne01
      · -- L = (0, m0' + 2) :: G -> HALTS via step_m2_prep + drain00 + W2Halts!
        have hPL : P_new ((0, m0' + 1 + 1) :: G) = 2 * (m0' + 2 + sum_m G) := by simp [P_new]
        have hPL2 : P_new ((0, m0' + 2) :: G) = 2 * (m0' + 2 + sum_m G) := by simp [P_new]
        have hPG : 2 * sum_m G + 2 < P_new bound := by omega
        rcases step_m2_prep ih m0' hPG with hhalt | ⟨m1, L1, hm1, hP1, _, hreach1⟩
        · left; intro GR
          exact haltsFrom_of_stepPlus (gstep_AM_sound hm _ ((1, 0) :: GR)) (hhalt 0 1 GR)
        · have hL1_lt : Exc2Lt L1 ((0, m0' + 2) :: G) := Or.inl (by omega)
          rcases (ih L1 (h_exc_L L1 hL1_lt)).1 with hhalt2 | ⟨m2, L2, hm2, hdrain, hreach2⟩
          · left; intro GR
            have h0 := gstep_AM_sound hm ((0, m0' + 2) :: G) ((1, 0) :: GR)
            have h1 := hreach1 0 1 GR
            have h2 := gstep_AM_sound hm1 L1 ((3, 1) :: GR)
            exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_trans h0 h1) h2) (hhalt2 ((1,
              1) :: GR))
          · left; intro GR
            have hL2_lt : Exc2Lt L2 ((0, m0' + 2) :: G) := Or.inl (by have := hdrain.1; omega)
            have h0 := gstep_AM_sound hm ((0, m0' + 2) :: G) ((1, 0) :: GR)
            have h1 := hreach1 0 1 GR
            have h2 := gstep_AM_sound hm1 L1 ((3, 1) :: GR)
            have h3 := hreach2 ((1, 1) :: GR)
            have h4 := gstep_AM_sound hm2 L2 ((1, 1) :: GR)
            exact haltsFrom_of_stepPlus
              (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans h0 h1) h2) h3) h4)
              ((ih L2 (h_exc_L L2 hL2_lt)).2 0 GR)
    · -- L = (a + 1, m0) :: G
      right
      refine ⟨.MA, (1, 1) :: (a, m0) :: G, Or.inl rfl, ?_, ?_, fun GR => ?_⟩
      · intro _
        refine ⟨by simp [sum_m]; omega, ?_⟩
        simp [ptsZ, new_ptZ, zerosL]
      · intro h; simp [P_new, sum_m] at h
      · exact stepPlus_trans (gstep_AM_sound hm ((a + 1, m0) :: G) ((1, 0) :: GR))
          (gstep_MD_sound ((a + 1, m0) :: G) ((0, 1) :: GR))
  | succ k' =>
 -- L = (0, 1)^(k'+1) ++ H, P_new L = 2 * (k' + 1 + sum_m H)
    set k1 := k' + 1
    have hsmL : sum_m L = k1 + sum_m H := by rw [hL_eq, sum_m_replicate_01]
    have hPL : P_new L = 2 * (k1 + sum_m H) := by rw [hL_eq, P_new_replicate_01_succ]
    rcases H with _ | ⟨⟨_ | a, m0⟩, G⟩
    · -- H = []
      rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- k1 = 2*t (t ≥ 1), 3*k1 - 2 = 2*(3*t - 1)
        have ht1 : t ≥ 1 := by omega
        set q := 3 * t - 1
        have hd_eq : 3 * k1 = 2 * q + 2 := by omega
        have hPb : P_new [(0, 0), (0, 0)] + q ≤ P_new bound := by
          simp only [P_new]; omega
        rcases drain_iter ih q 0 1 .MF [(0, 0), (0, 0)] (Or.inr rfl) hPb with
          hhalt | ⟨m', L', hm', _, hqpos, _, hreach⟩
        · left; intro GR
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 [] 0 1 GR
          have h2 : (cfgGen .MD [] ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 2, 1) :: GR)
          have h3 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q, 1) :: GR)
          exact haltsFrom_of_stepPlus
            (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) (stepPlus_trans h2 h3)) (hhalt GR)
        · right
          have hqp := hqpos (by omega)
          have hsm_lt : sum_m L' < sum_m L := by
            have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
            simp only [P_new] at this; simp only [sum_m] at hsmL; omega
          refine ⟨.MA, (1, 0) :: L', Or.inl rfl, by omega,
                  fun _ => ⟨by simp [sum_m]; omega, fun h => by
                    simp [sum_m] at h; omega⟩, fun GR => ?_⟩
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 [] 0 1 GR
          have h2 : (cfgGen .MD [] ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 2, 1) :: GR)
          have h3 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q, 1) :: GR)
          have h4 := hreach GR
          have h5 := gstep_AM_sound hm' L' ((0, 1) :: GR)
          exact stepPlus_trans
            (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1)
              (stepPlus_trans h2 h3)) h4)
            h5
      · -- k1 = 2*t + 1, 3*k1 - 2 = 2*(3*t) + 1 -> HALTS!
        set q := 3 * t
        have hd_eq : 3 * k1 = (2 * q + 1) + 2 := by omega
        have hPb : P_new [(0, 0), (0, 0)] + q ≤ P_new bound := by
          simp only [P_new]; omega
        rcases drain_iter ih q 1 1 .MF [(0, 0), (0, 0)] (Or.inr rfl) hPb with
          hhalt | ⟨m', L', hm', _, _, hPle, hreach⟩
        · left; intro GR
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 [] 0 1 GR
          have h2 : (cfgGen .MD [] ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q + 1, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 1 + 2, 1) :: GR)
          have h3 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q + 1, 1) :: GR)
          exact haltsFrom_of_stepPlus
            (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) (stepPlus_trans h2 h3)) (hhalt GR)
        · left; intro GR
          have hL'_lt : Exc2Lt L' L := Or.inl (by simp only [P_new, sum_m] at hPle hPL ⊢; omega)
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 [] 0 1 GR
          have h2 : (cfgGen .MD [] ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q + 1, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 1 + 2, 1) :: GR)
          have h3 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q + 1, 1) :: GR)
          have h4 := hreach GR
          have h5 := gstep_AM_sound hm' L' ((1, 1) :: GR)
          exact haltsFrom_of_stepPlus
            (stepPlus_trans
              (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1)
                (stepPlus_trans h2 h3)) h4) h5)
            ((ih L' (h_exc_L L' hL'_lt)).2 0 GR)
    · rcases m0 with _ | _ | m0'
      · -- H = (0, 0) :: G
        set H0 := (0, 0) :: G
        rcases k' with _ | _ | k''
        · -- k1 = 1: L = (0, 1) :: H0 -> HALTS via step_01_00_pair + W2Halts!
          have hL1_eq : L = (0, 1) :: H0 := by simpa [k1] using hL_eq
          rcases step_01_00_pair ih rfl (fun X hX => h_exc_L X (hL1_eq ▸ hX)) with
            hhalt | ⟨m2, L2, hm2, hL2_lt, _, _, _, hreach⟩
          · left; intro GR
            exact haltsFrom_of_stepPlus (gstep_AM_sound hm L ((1, 0) :: GR)) (hL1_eq ▸ hhalt 1 GR)
          · left; intro GR
            have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
            have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢⁺ cfgGen m2 L2 ((1, 1) :: GR) :=
              hL1_eq ▸ hreach 1 GR
            have h2 := gstep_AM_sound hm2 L2 ((1, 1) :: GR)
            exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_trans h0 h1) h2)
              ((ih L2 (h_exc_L L2 (hL1_eq ▸ hL2_lt))).2 0 GR)
        · -- k1 = 2: L = (0, 1) :: (0, 1) :: H0 -> top00 H0, then 3 drain00 calls!
          have hL2_eq : L = (0, 1) :: (0, 1) :: H0 := by simpa [k1] using hL_eq
          have hPH0 : P_new H0 ≤ 2 * sum_m H0 + 1 := P_new_le_two_sum_m_add_one H0
          have hH0_lt : Exc2Lt H0 L := Or.inl (by omega)
          rcases top00_of_ih ih rfl (h_exc_L H0 hH0_lt) with hhalt0 | ⟨m1, L1, hm1, htop, hreach0⟩
          · left; intro GR
            have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
            have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6, 1) :: GR) := by
              rw [hL2_eq]; simpa using peel_01_star 2 H0 0 1 GR
            exact haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus h0 h1) (hhalt0 ((6, 1) :: GR))
          · have hPL1 : P_new L1 ≤ 2 * sum_m H0 + 1 := by
              by_cases hC : P_new H0 = 2 * sum_m H0 + 1
              · have := (htop.2.2.1 hC).1; omega
              · have := htop.1; omega
            have hL1_lt : Exc2Lt L1 L := Or.inl (by omega)
            rcases (ih L1 (h_exc_L L1 hL1_lt)).1 with hhalt1 | ⟨mo1, o1, hmo1, hd1, hreach1⟩
            · left; intro GR
              have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
              have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                1) :: GR) := by
                rw [hL2_eq]; simpa using peel_01_star 2 H0 0 1 GR
              have h2 := hreach0 ((6, 1) :: GR)
              have h3 := gstep_AM_sound hm1 L1 ((6, 1) :: GR)
              exact haltsFrom_of_stepPlus
                (stepPlus_trans (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2) h3) (hhalt1
                  ((4, 1) :: GR))
            · have ho1_lt : Exc2Lt o1 L := Or.inl (by have := hd1.1; omega)
              rcases (ih o1 (h_exc_L o1 ho1_lt)).1 with hhalt2 | ⟨mo2, o2, hmo2, hd2, hreach2⟩
              · left; intro GR
                have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                  1) :: GR) := by
                  rw [hL2_eq]; simpa using peel_01_star 2 H0 0 1 GR
                have h2 := hreach0 ((6, 1) :: GR)
                have h3 := gstep_AM_sound hm1 L1 ((6, 1) :: GR)
                have h4 := hreach1 ((4, 1) :: GR)
                have h5 := gstep_AM_sound hmo1 o1 ((4, 1) :: GR)
                exact haltsFrom_of_stepPlus
                  (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                    (stepPlus_stepStar_stepPlus h0 h1) h2) h3) h4) h5)
                  (hhalt2 ((2, 1) :: GR))
              · have ho2_lt : Exc2Lt o2 L := Or.inl (by have := hd1.1; have := hd2.1; omega)
                rcases (ih o2 (h_exc_L o2 ho2_lt)).1 with hhalt3 | ⟨mo3, o3, hmo3, hd3, hreach3⟩
                · left; intro GR
                  have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                  have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                    1) :: GR) := by
                    rw [hL2_eq]; simpa using peel_01_star 2 H0 0 1 GR
                  have h2 := hreach0 ((6, 1) :: GR)
                  have h3 := gstep_AM_sound hm1 L1 ((6, 1) :: GR)
                  have h4 := hreach1 ((4, 1) :: GR)
                  have h5 := gstep_AM_sound hmo1 o1 ((4, 1) :: GR)
                  have h6 := hreach2 ((2, 1) :: GR)
                  have h7 := gstep_AM_sound hmo2 o2 ((2, 1) :: GR)
                  exact haltsFrom_of_stepPlus
                    (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                      (stepPlus_trans (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2) h3)
                        h4) h5) h6) h7)
                    (hhalt3 ((0, 1) :: GR))
                · right
                  have hsm3_le : sum_m o3 ≤ sum_m L := by
                    have := two_sum_m_le_of_P_new_bounds hd3.1 hd3.2.1
                    have := hd2.1; have := hd1.1; omega
                  refine
                    ⟨.MA, (1, 0) :: o3, Or.inl rfl, by omega, fun _ =>
                      ⟨by simp [sum_m]; omega, fun heq => ?_⟩, fun GR => ?_⟩
                  · simp only [sum_m, Nat.zero_add] at heq
                    have hlt3 := chain_top00_3 (by simp [H0]) htop hd1 hd2 hd3 (by omega)
                    left
                    rw [hL2_eq]
                    have hpts_eq : ptsZ ((0, 1) :: (0, 1) :: H0) = ptsZ H0 ++ [zerosL H0,
                      zerosL H0 + 1] := by
                      simp [ptsZ, zerosL, List.append_assoc, Nat.add_comm]
                    rw [hpts_eq]; simpa [ptsZ] using hlt3
                  · have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                    have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                      1) :: GR) := by
                      rw [hL2_eq]; simpa using peel_01_star 2 H0 0 1 GR
                    have h2 := hreach0 ((6, 1) :: GR)
                    have h3 := gstep_AM_sound hm1 L1 ((6, 1) :: GR)
                    have h4 := hreach1 ((4, 1) :: GR)
                    have h5 := gstep_AM_sound hmo1 o1 ((4, 1) :: GR)
                    have h6 := hreach2 ((2, 1) :: GR)
                    have h7 := gstep_AM_sound hmo2 o2 ((2, 1) :: GR)
                    have h8 := hreach3 ((0, 1) :: GR)
                    have h9 := gstep_AM_sound hmo3 o3 ((0, 1) :: GR)
                    exact stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                      (stepPlus_trans (stepPlus_trans (stepPlus_trans
                        (stepPlus_stepStar_stepPlus h0 h1) h2) h3) h4) h5) h6) h7) (stepPlus_trans
                          h8 h9)
        · -- k1 ≥ 3
          have hPH0 : P_new H0 ≤ 2 * sum_m H0 + 1 := P_new_le_two_sum_m_add_one H0
          have hH0_lt : Exc2Lt H0 L := Or.inl (by omega)
          rcases top00_of_ih ih rfl (h_exc_L H0 hH0_lt) with hhalt0 | ⟨m1, L1, hm1, htop, hreach0⟩
          · left; intro GR
            have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
            have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
              1) :: GR) := by
              rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
            exact haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus h0 h1) (hhalt0 ((3 * k1,
              1) :: GR))
          · have hPL1 : P_new L1 ≤ 2 * sum_m H0 + 1 := by
              by_cases hC : P_new H0 = 2 * sum_m H0 + 1
              · have := (htop.2.2.1 hC).1; omega
              · have := htop.1; omega
            rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
            · -- k1 = 2*t ≥ 4, 3*k1 = 2*(3*t)
              set q := 3 * t
              have hd_eq : 3 * k1 = 2 * q + 0 := by omega
              have hPb : P_new L1 + q ≤ P_new bound := by omega
              rcases drain_iter ih q 0 1 m1 L1 hm1 hPb with
                hhalt | ⟨m', L', hm', _, hqpos, _, hreach⟩
              · left; intro GR
                have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  1) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
                have h2 := hreach0 ((3 * k1, 1) :: GR)
                rw [hd_eq] at h1 h2
                exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2)
                  (hhalt GR)
              · right
                have hqp := hqpos (by omega)
                have hsm_lt : sum_m L' < sum_m L := by
                  have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2; omega
                refine ⟨.MA, (1, 0) :: L', Or.inl rfl, by omega,
                        fun _ => ⟨by simp [sum_m]; omega, fun h => by
                          simp [sum_m] at h; omega⟩, fun GR => ?_⟩
                have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  1) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
                have h2 := hreach0 ((3 * k1, 1) :: GR)
                rw [hd_eq] at h1 h2
                exact stepPlus_trans
                  (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1)
                    h2) (hreach GR))
                  (gstep_AM_sound hm' L' ((0, 1) :: GR))
            · -- k1 = 2*t + 1 ≥ 3, 3*k1 = 2*(3*t + 1) + 1 -> HALTS!
              set q := 3 * t + 1
              have hd_eq : 3 * k1 = 2 * q + 1 := by omega
              have hPb : P_new L1 + q ≤ P_new bound := by omega
              rcases drain_iter ih q 1 1 m1 L1 hm1 hPb with
                hhalt | ⟨m', L', hm', _, _, hPle, hreach⟩
              · left; intro GR
                have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  1) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
                have h2 := hreach0 ((3 * k1, 1) :: GR)
                rw [hd_eq] at h1 h2
                exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2)
                  (hhalt GR)
              · left; intro GR
                have hL'_lt : Exc2Lt L' L := Or.inl (by omega)
                have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
                have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  1) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
                have h2 := hreach0 ((3 * k1, 1) :: GR)
                rw [hd_eq] at h1 h2
                have h3 := stepPlus_trans
                  (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1)
                    h2) (hreach GR))
                  (gstep_AM_sound hm' L' ((1, 1) :: GR))
                exact haltsFrom_of_stepPlus h3 ((ih L' (h_exc_L L' hL'_lt)).2 0 GR)
      · simp at hH_ne01
      · -- H = (0, m0' + 2) :: G
        have hPG : 2 * sum_m G + 2 < P_new bound := by simp [sum_m] at hPL; omega
        rcases step_m2_prep ih m0' hPG with hhalt0 | ⟨m1, L1, hm1, hP1, _, hreach0⟩
        · left; intro GR
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢*
              cfgGen .MD ((0, m0' + 2) :: G) ((3 * k1, 1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: G) 0 1 GR
          exact haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus h0 h1) (hhalt0 (3 * k1) 1 GR)
        · rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
          · -- k1 = 2*t ≥ 2, 3*k1 + 3 = 2*(3*t + 1) + 1 -> HALTS!
            set q := 3 * t + 1
            have hd_eq : 3 * k1 + 3 = 2 * q + 1 := by omega
            have hPb : P_new L1 + q ≤ P_new bound := by simp [sum_m] at hPL; omega
            rcases drain_iter ih q 1 1 m1 L1 hm1 hPb with hhalt | ⟨m', L', hm', _, _, hPle, hreach⟩
            · left; intro GR
              have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
              have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢*
                  cfgGen .MD ((0, m0' + 2) :: G) ((3 * k1, 1) :: GR) := by
                rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: G) 0 1 GR
              have h2 := hreach0 (3 * k1) 1 GR
              rw [hd_eq] at h2
              exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2)
                (hhalt GR)
            · left; intro GR
              have hL'_lt : Exc2Lt L' L := Or.inl (by simp [sum_m] at hPL; omega)
              have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
              have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢*
                  cfgGen .MD ((0, m0' + 2) :: G) ((3 * k1, 1) :: GR) := by
                rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: G) 0 1 GR
              have h2 := hreach0 (3 * k1) 1 GR
              rw [hd_eq] at h2
              have h3 := stepPlus_trans
                (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2)
                  (hreach GR))
                (gstep_AM_sound hm' L' ((1, 1) :: GR))
              exact haltsFrom_of_stepPlus h3 ((ih L' (h_exc_L L' hL'_lt)).2 0 GR)
          · -- k1 = 2*t + 1, 3*k1 + 3 = 2*(3*t + 3)
            set q := 3 * t + 3
            have hd_eq : 3 * k1 + 3 = 2 * q + 0 := by omega
            have hPb : P_new L1 + q ≤ P_new bound := by simp [sum_m] at hPL; omega
            rcases drain_iter ih q 0 1 m1 L1 hm1 hPb with hhalt | ⟨m', L', hm', _, hqpos, _, hreach⟩
            · left; intro GR
              have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
              have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢*
                  cfgGen .MD ((0, m0' + 2) :: G) ((3 * k1, 1) :: GR) := by
                rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: G) 0 1 GR
              have h2 := hreach0 (3 * k1) 1 GR
              rw [hd_eq] at h2
              exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2)
                (hhalt GR)
            · right
              have hqp := hqpos (by omega)
              have hsm_lt : sum_m L' < sum_m L := by
                have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                simp only [sum_m] at hsmL; omega
              refine ⟨.MA, (1, 0) :: L', Or.inl rfl, by omega,
                      fun _ => ⟨by simp [sum_m]; omega, fun h => by
                        simp [sum_m] at h; omega⟩, fun GR => ?_⟩
              have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
              have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢*
                  cfgGen .MD ((0, m0' + 2) :: G) ((3 * k1, 1) :: GR) := by
                rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: G) 0 1 GR
              have h2 := hreach0 (3 * k1) 1 GR
              rw [hd_eq] at h2
              exact stepPlus_trans
                (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) h2)
                  (hreach GR))
                (gstep_AM_sound hm' L' ((0, 1) :: GR))
    · -- H = (a + 1, m0) :: G
      set H0 := (a + 1, m0) :: G
      set L0 := (0, 0) :: p01 H0
      have hPL0 : P_new L0 ≤ 2 * (m0 + sum_m G) + 1 := P_new_p01_cons a m0 G
      rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- k1 = 2*t ≥ 2, 3*k1 - 2 = 2*(3*t - 1)
        set q := 3 * t - 1
        have hd_eq : 3 * k1 = 2 * q + 2 := by omega
        have hPb : P_new L0 + q ≤ P_new bound := by simp [sum_m, H0] at hPL; omega
        rcases drain_iter ih q 0 1 .MF L0 (Or.inr rfl) hPb with hhalt |
          ⟨m', L', hm', _, hqpos, _, hreach⟩
        · left; intro GR
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
          have h2 : (cfgGen .MD H0 ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA (p01 H0) ((0, 0) :: (2 * q, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 2, 1) :: GR)
          have h3 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q, 1) :: GR)
          exact haltsFrom_of_stepPlus
            (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) (stepPlus_trans h2 h3)) (hhalt GR)
        · right
          have hqp := hqpos (by omega)
          have hsm_lt : sum_m L' < sum_m L := by
            have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
            simp only [sum_m, H0] at hsmL; omega
          refine ⟨.MA, (1, 0) :: L', Or.inl rfl, by omega,
                  fun _ => ⟨by simp [sum_m]; omega, fun h => by
                    simp [sum_m] at h; omega⟩, fun GR => ?_⟩
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
          have h2 : (cfgGen .MD H0 ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA (p01 H0) ((0, 0) :: (2 * q, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 2, 1) :: GR)
          have h3 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q, 1) :: GR)
          exact stepPlus_trans
            (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1)
              (stepPlus_trans h2 h3)) (hreach GR))
            (gstep_AM_sound hm' L' ((0, 1) :: GR))
      · -- k1 = 2*t + 1, 3*k1 - 2 = 2*(3*t) + 1 -> HALTS!
        set q := 3 * t
        have hd_eq : 3 * k1 = (2 * q + 1) + 2 := by omega
        have hPb : P_new L0 + q ≤ P_new bound := by simp [sum_m, H0] at hPL; omega
        rcases drain_iter ih q 1 1 .MF L0 (Or.inr rfl) hPb with hhalt |
          ⟨m', L', hm', _, _, hPle, hreach⟩
        · left; intro GR
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
          have h2 : (cfgGen .MD H0 ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA (p01 H0) ((0, 0) :: (2 * q + 1, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 1 + 2, 1) :: GR)
          have h3 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q + 1, 1) :: GR)
          exact haltsFrom_of_stepPlus
            (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1) (stepPlus_trans h2 h3)) (hhalt GR)
        · left; intro GR
          have hL'_lt : Exc2Lt L' L := Or.inl (by simp [sum_m, H0] at hPL; omega)
          have h0 := gstep_AM_sound hm L ((1, 0) :: GR)
          have h1 : (cfgGen .MD L ((0, 1) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
            1) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 H0 0 1 GR
          have h2 : (cfgGen .MD H0 ((3 * k1, 1) :: GR)) [target_tm]⊢⁺
              cfgGen .MA (p01 H0) ((0, 0) :: (2 * q + 1, 1) :: GR) := by
            rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 1 + 2, 1) :: GR)
          have h3 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q + 1, 1) :: GR)
          have h4 := stepPlus_trans
            (stepPlus_stepStar_stepPlus (stepPlus_trans (stepPlus_stepStar_stepPlus h0 h1)
              (stepPlus_trans h2 h3)) (hreach GR))
            (gstep_AM_sound hm' L' ((1, 1) :: GR))
          exact haltsFrom_of_stepPlus h4 ((ih L' (h_exc_L L' hL'_lt)).2 0 GR)

-- 5.4 Main WF Induction Step: `drain00_core`, `w2Halts_core`, `exc2_wf_main`, `exc2_halts`

private theorem drainPost_of_consume_10 {L L_out : List (ℕ × ℕ)}
    (hPL : P_new L = 2 * sum_m L)
    (hsub : sum_m L_out < sum_m L ∨ (sum_m L_out = sum_m L ∧ LexLt (ptsZ L_out) (ptsZ L))) :
    DrainPost L L_out := by
  have hsm_le : sum_m L_out ≤ sum_m L := by rcases hsub with h | ⟨h, _⟩ <;> omega
  have h1 : P_new L_out ≤ P_new L + 1 := by
    have := P_new_le_two_sum_m_add_one L_out; omega
  have h2 : P_new ((0, 0) :: L_out) ≤ P_new L + 1 := by
    have := P_new_le_two_sum_m_add_one ((0, 0) :: L_out); simp [sum_m] at this; omega
  exact drainPost_of_strict h1 h2 (by omega) (by omega)
    (by rcases hsub with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h])

private theorem drain00_core {L : List (ℕ × ℕ)} (hno : NoDouble00 L)
    (ih : ∀ L', Exc2Lt L' L → DrainSpec L' ∧ W2Halts L') : DrainSpec L := by
  rcases L with _ | ⟨⟨_ | a, m⟩, G⟩
  · -- L = []
    right
    refine ⟨.MF, [(0, 1)], Or.inr rfl, ?_, fun GR => gstep_MD_sound [] ((0, 0) :: GR)⟩
    refine
      ⟨by simp [P_new, sum_m], by simp [P_new, sum_m], ?_, by simp [sum_m], by simp [P_new, sum_m]⟩
    intro _; exact ⟨by simp [P_new, sum_m], by simp [sum_m], by simp [ptsZ, new_ptZ, zerosL]⟩
  · rcases m with _ | m'
    · -- L = (0, 0) :: G
      rcases G with _ | ⟨⟨_ | _ | a2, m2⟩, G'⟩
      · -- L = [(0, 0)]
        right
        refine ⟨.MF, [(0, 0), (0, 0), (0, 0)], Or.inr rfl, ?_, fun GR => ?_⟩
        · refine
            ⟨by simp [P_new], by simp [P_new], by simp [P_new, sum_m], fun _ => ?_,
              by simp [P_new, sum_m]⟩
          right
          refine ⟨rfl, fun _ => by simp [new_ptZ, zerosL, stripPairs],
                  fun h => by simp [P_new, sum_m] at h, fun h => by simp [P_new, sum_m] at h⟩
        · have h1 := gstep_MD_sound [(0, 0)] ((0, 0) :: GR)
          simp only [gstep, ones_D, push01] at h1
          exact stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) 1 [(0, 0)] GR)
      · -- L = (0, 0) :: (0, m2) :: G', m2 ≥ 1
        rcases m2 with _ | m2'
        · exact False.elim hno
        · rcases Nat.even_or_odd m2' with ⟨q, hq⟩ | ⟨q, hq⟩
          · -- m2 = 2*q + 1, L_out = (0,0)^(q+3) ++ push01 G'
            have hm2 : m2' + 1 + 2 = 2 * (q + 1) + 1 := by omega
            right
            refine ⟨.MF, List.replicate (q + 3) (0, 0) ++ push01 G', Or.inr rfl, ?_, fun GR => ?_⟩
            · have hPL : P_new ((0, 0) :: (0, m2' + 1) :: G') = 2 * (m2' + 1 + sum_m G') - 1 := rfl
              have hsmL : sum_m ((0, 0) :: (0, m2' + 1) :: G') = m2' + 1 + sum_m G' := by
                simp [sum_m]
              have hb := P_new_push01_bounds G'
              have hP1 : P_new (List.replicate (q + 3) (0,
                0) ++ push01 G') ≤ 2 * (m2' + 1 + sum_m G') := by
                have := P_new_replicate_00_le (q + 3) hb.1 hb.2; omega
              have hP2 : P_new ((0,
                0) :: (List.replicate (q + 3) (0, 0) ++ push01 G')) ≤ 2 * (m2' + 1 + sum_m G') := by
                have := P_new_replicate_00_le (q + 3 + 1) hb.1 hb.2
                rw [← List.cons_append, ← List.replicate_succ]; omega
              refine ⟨by omega, by omega, by omega, ?_, ?_⟩
              · intro heq
                rw [sum_m_replicate_00, hsmL] at heq
                rcases G' with _ | ⟨⟨_ | ag, mg⟩, G''⟩
                · simp [push01, sum_m] at heq
                · simp only [push01, sum_m] at heq
                  have hm0 : m2' = 0 := by omega
                  subst hm0
                  left
                  rw [ptsZ_replicate_00]
                  simp only [push01, ptsZ, zerosL, List.replicate_zero, List.append_nil,
                      List.replicate_succ', List.nil_append, ← List.append_assoc]
                  exact lexLt_append_left (ptsZ G'' ++ List.replicate mg (zerosL G'')) (LexLt.lt (by
                    omega) rfl)
                · simp [push01, sum_m] at heq
              · intro _ hsub1 _ pref z hpts
                rw [sum_m_replicate_00, hsmL] at hsub1
                rcases G' with _ | ⟨⟨_ | ag, mg⟩, G''⟩
                · simp only [push01, sum_m] at hsub1
                  have hq0 : q = 0 := by omega
                  have hm0 : m2' = 0 := by omega
                  subst hq0; subst hm0
                  simp only [ptsZ, zerosL, List.replicate_zero, List.append_nil,
                      List.nil_append] at hpts
                  have hpe : pref = [] ∧ z = 0 := by
                    have hlen := congrArg List.length hpts
                    simp at hlen
                    rcases pref with _ | ⟨_, _⟩
                    · simp at hpts; exact ⟨rfl, hpts.symm⟩
                    · simp at hlen
                  right
                  rw [hpe.1, hpe.2]; exact ⟨by simp [push01, ptsZ], by simp [push01, new_ptZ]⟩
                · simp only [push01, sum_m] at hsub1; omega
                · simp only [push01, sum_m] at hsub1
                  have hq0 : q = 0 := by omega
                  have hm0 : m2' = 0 := by omega
                  subst hq0; subst hm0
                  have hpts_eq : ptsZ ((0, 0) :: (0, 1) :: (ag + 1, mg) :: G'') =
                      ptsZ ((ag + 1, mg) :: G'') ++ [zerosL ((ag + 1, mg) :: G'')] := by
                    simp [ptsZ]
                  rw [hpts_eq] at hpts
                  rcases List.append_inj_right' hpts rfl with hz_eq
                  rcases List.append_inj_left' hpts rfl with hp_eq
                  right
                  refine ⟨by rw [← hp_eq, ptsZ_replicate_00]; simp [push01, ptsZ], ?_⟩
                  have hnp_eq : new_ptZ (List.replicate 3 (0, 0) ++ (0, 0) :: (ag, mg) :: G'') =
                      new_ptZ ((ag, mg) :: G'') := rfl
                  have hz : zerosL ((ag + 1, mg) :: G'') = z := by simpa using hz_eq
                  have hle := new_ptZ_le_zerosL ((ag, mg) :: G'')
                  simp only [push01]
                  rw [hnp_eq, ← hz]
                  simp only [zerosL] at hle ⊢; omega
            · have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G') ((0, 0) :: GR)
              simp only [gstep, hm2, ones_D_odd] at h1
              rw [replicate_add_cons, replicate_add_cons] at h1
              exact stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) (q + 2) (push01 G') GR)
          · -- m2 = 2*q + 2, drain00 G' -> Lg, L_out = (0,0)^(q+3) ++ Lg
            have hm2 : m2' + 1 + 2 = 2 * (q + 2) := by omega
            have hPG_lt : P_new G' < P_new ((0, 0) :: (0, m2' + 1) :: G') := by
              have := P_new_le_two_sum_m_add_one G'; simp only [P_new]; omega
            rcases (ih G' (Or.inl hPG_lt)).1 with hhalt | ⟨mg, Lg, hmg, hpost, hreach⟩
            · left; intro GR
              have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G') ((0, 0) :: GR)
              simp only [gstep, hm2, ones_D_even] at h1
              rw [replicate_add_cons, replicate_add_cons, List.replicate_succ,
                List.cons_append] at h1
              exact haltsFrom_of_stepPlus h1 (hhalt (List.replicate (q + 3) (0, 0) ++ GR))
            · right
              refine ⟨.MF, List.replicate (q + 3) (0, 0) ++ Lg, Or.inr rfl, ?_, fun GR => ?_⟩
              · have hsm_Lg : sum_m Lg ≤ sum_m G' + 1 := by
                  have h1 := two_sum_m_le_of_P_new_bounds hpost.1 hpost.2.1
                  have h2 := P_new_le_two_sum_m_add_one G'; omega
                have hP1 : P_new (List.replicate (q + 3) (0, 0) ++ Lg) ≤ 2 * sum_m Lg + 1 := by
                  have := P_new_le_two_sum_m_add_one (List.replicate (q + 3) (0, 0) ++ Lg)
                  rwa [sum_m_replicate_00] at this
                have hP2 : P_new ((0,
                  0) :: (List.replicate (q + 3) (0, 0) ++ Lg)) ≤ 2 * sum_m Lg + 1 := by
                  have := P_new_le_two_sum_m_add_one ((0,
                    0) :: (List.replicate (q + 3) (0, 0) ++ Lg))
                  simp [sum_m, sum_m_replicate_00] at this; omega
                refine ⟨by simp only [P_new]; omega, by simp only [P_new]; omega,
                        by simp only [P_new, sum_m]; omega,
                        fun heq => by rw [sum_m_replicate_00] at heq; simp [sum_m] at heq; omega,
                        fun _ hsub1 hCLo => ?_⟩
                rw [sum_m_replicate_00] at hsub1 hCLo
                simp only [sum_m] at hsub1
                have hq0 : q = 0 := by omega
                have hsm_eq : sum_m Lg = sum_m G' + 1 := by omega
                have hCG : P_new G' = 2 * sum_m G' + 1 := by
                  have h1 := two_sum_m_le_of_P_new_bounds hpost.1 hpost.2.1
                  have h2 := P_new_le_two_sum_m_add_one G'; omega
                have hP0_Lg : P_new ((0, 0) :: Lg) = P_new G' := (hpost.2.2.1 hCG).1
                subst hq0
                simp only [Nat.zero_add] at hCLo
                have hPout : P_new (List.replicate 3 (0, 0) ++ Lg) = P_new ((0, 0) :: Lg) := rfl
                omega
              · have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G') ((0, 0) :: GR)
                simp only [gstep, hm2, ones_D_even] at h1
                rw [replicate_add_cons, replicate_add_cons, List.replicate_succ,
                  List.cons_append] at h1
                have h2 := hreach (List.replicate (q + 3) (0, 0) ++ GR)
                exact stepPlus_trans (stepPlus_trans h1 h2) (consume_zeros_succ hmg (q + 2) Lg GR)
      · -- L = (0, 0) :: (1, m2) :: G'
        right
        refine ⟨.MF, (0, 0) :: (0, 0) :: (0, m2 + 1) :: G', Or.inr rfl, ?_, fun GR => ?_⟩
        · refine ⟨by simp [P_new]; omega, by simp [P_new]; omega, ?_,
                  by simp [sum_m], by simp [P_new, sum_m]⟩
          intro _
          refine ⟨by simp [P_new]; omega, by simp [sum_m]; omega, ?_⟩
          simp [ptsZ, new_ptZ, List.replicate_succ', List.append_assoc]
        · have h1 := gstep_MD_sound ((0, 0) :: (1, m2) :: G') ((0, 0) :: GR)
          simp only [gstep, ones_D, push01] at h1
          exact stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) 1 ((0, m2 + 1) :: G') GR)
      · -- L = (0, 0) :: (a2 + 2, m2) :: G'
        right
        refine ⟨.MF, (0, 0) :: (0, 0) :: (0, 0) :: (a2, m2) :: G', Or.inr rfl, ?_, fun GR => ?_⟩
        · have hP1 : P_new ((0, 0) :: (a2, m2) :: G') ≤ 2 * (m2 + sum_m G') + 1 := by
            have := P_new_le_two_sum_m_add_one ((0, 0) :: (a2, m2) :: G'); simpa [sum_m] using this
          have hP2 : P_new ((a2, m2) :: G') ≤ 2 * (m2 + sum_m G') + 1 :=
            P_new_le_two_sum_m_add_one ((a2, m2) :: G')
          refine ⟨by simpa [P_new] using hP1, by simpa [P_new] using hP2,
                  by simp [P_new, sum_m], fun _ => ?_, by simp [P_new, sum_m]⟩
          right
          refine ⟨by simp [ptsZ], fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · have := new_ptZ_le_zerosL ((a2, m2) :: G')
            simp only [new_ptZ, stripPairs, zerosL] at this ⊢; omega
          · have := new_ptZ_le_zerosL ((0, 0) :: (a2, m2) :: G')
            simp only [new_ptZ, stripPairs, zerosL] at this ⊢; omega
          · have := zerosL_stripPairs_le ((a2, m2) :: G')
            simp only [stripPairs, zerosL] at this ⊢; omega
        · have h1 := gstep_MD_sound ((0, 0) :: (a2 + 2, m2) :: G') ((0, 0) :: GR)
          simp only [gstep, ones_D, push01] at h1
          exact stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) 1 ((0, 0) :: (a2, m2) :: G') GR)
    · -- L = (0, m' + 1) :: G
      set Lfull := (0, m' + 1) :: G
      have hPL : P_new Lfull = 2 * sum_m Lfull := by simp [Lfull, P_new, sum_m]
      rcases peel_01_split Lfull with ⟨k, H, hL_eq, hH_ne01⟩
      cases k with
      | zero =>
        rw [List.replicate_zero, List.nil_append] at hL_eq
        rcases m' with _ | _ | m''
        · rw [← hL_eq] at hH_ne01; simp [Lfull] at hH_ne01
        · -- Lfull = (0, 2) :: G
          have hsmL : sum_m Lfull = 2 + sum_m G := by simp [Lfull, sum_m]
          have hb := P_new_push01_bounds G
          have hP1_lt : P_new (push01 G) < P_new Lfull := by omega
          rcases (ih (push01 G) (Or.inl hP1_lt)).1 with hhalt1 | ⟨m2, L2, hm2, hd2, hreach2⟩
          · left; intro GR
            have h0 := gstep_MD_sound Lfull ((0, 0) :: GR)
            simp only [Lfull, gstep, ones_D, bump3, bump] at h0
            have h1 := gstep_MA_sound (push01 G) ((3, 0) :: GR)
            exact haltsFrom_of_stepPlus (stepPlus_trans h0 h1) (hhalt1 ((1, 0) :: GR))
          · have hPL2_lt : P_new L2 < P_new Lfull := by have := hd2.1; omega
            rcases consume_one_10 ih hm2 (Or.inl hPL2_lt) with hhalt3 |
              ⟨m3, L3, hm3, hc_eq, hc_le, hreach3⟩
            · left; intro GR
              have h0 := gstep_MD_sound Lfull ((0, 0) :: GR)
              simp only [Lfull, gstep, ones_D, bump3, bump] at h0
              have h1 := gstep_MA_sound (push01 G) ((3, 0) :: GR)
              exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_trans h0 h1) (hreach2 ((1,
                0) :: GR))) (hhalt3 GR)
            · right
              refine ⟨m3, L3, hm3, drainPost_of_consume_10 hPL ?_, fun GR => ?_⟩
              · rcases G with _ | ⟨⟨_ | ag, mg⟩, G'⟩
                · -- G = [], push01 [] = [(0, 0)], P_new = 0
                  have hsm2 : sum_m L2 = 0 := by
                    have := two_sum_m_le_of_P_new_bounds hd2.1 hd2.2.1;
                      simp [push01, P_new] at this; omega
                  have hsm3 : sum_m L3 ≤ 1 := by
                    by_cases hC : P_new L2 = 2 * sum_m L2 + 1
                    · have := (hc_eq hC).1; omega
                    · have := P_new_le_two_sum_m_add_one L2; have := (hc_le (by omega)).1; omega
                  left; simp [Lfull, sum_m]; omega
                · -- G = (0, mg) :: G', push01 G = (0, mg + 1) :: G'
                  have hsm_p : sum_m (push01 ((0, mg) :: G')) = mg + 1 + sum_m G' := by
                    simp [push01, sum_m]
                  have hP_p : P_new (push01 ((0, mg) :: G')) = 2 * (mg + 1 + sum_m G') := by
                    simp [push01, P_new]
                  have hsm2_le : sum_m L2 ≤ mg + 1 + sum_m G' := by
                    have := two_sum_m_le_of_P_new_bounds hd2.1 hd2.2.1; omega
                  by_cases hsm3_lt : sum_m L3 < sum_m Lfull
                  · exact Or.inl hsm3_lt
                  · have hsm2_eq : sum_m L2 = mg + 1 + sum_m G' := by
                      by_cases hC : P_new L2 = 2 * sum_m L2 + 1
                      · have := (hc_eq hC).1; simp only [sum_m] at hsmL; omega
                      · have := P_new_le_two_sum_m_add_one L2
                        have := (hc_le (by omega)).1; simp only [sum_m] at hsmL; omega
                    have hCL2 : P_new L2 = 2 * sum_m L2 + 1 := by
                      by_cases hC : P_new L2 = 2 * sum_m L2 + 1
                      · exact hC
                      · have := P_new_le_two_sum_m_add_one L2
                        have := (hc_le (by omega)).1; simp only [sum_m] at hsmL; omega
                    rcases hc_eq hCL2 with ⟨hsm3_eq, hpts3_eq⟩
                    right
                    refine ⟨by simp only [sum_m] at hsmL; omega, ?_⟩
                    have hle2 := drainPost_lexLe hd2 (by omega)
                    have hlt_p : LexLt (ptsZ (push01 ((0, mg) :: G')))
                        (ptsZ G' ++ List.replicate mg (zerosL G') ++ [zerosL G' + 1]) := by
                      simp only [push01, ptsZ, List.replicate_succ', ← List.append_assoc]
                      exact lexLt_append_left (ptsZ G' ++ List.replicate mg (zerosL G')) (LexLt.lt
                        (by omega) rfl)
                    have hlt2 := lexLe_lt_trans hle2 hlt_p
                    rw [hpts3_eq]
                    have hptsL : ptsZ Lfull =
                        (ptsZ G' ++ List.replicate mg (zerosL G') ++ [zerosL G' + 1]) ++ [zerosL G'
                          + 1] := by
                      simp [Lfull, ptsZ, zerosL, List.replicate_succ', List.append_assoc,
                        Nat.add_comm]
                    rw [hptsL]
                    exact lexLt_append_right hlt2 rfl
                · -- G = (ag + 1, mg) :: G', push01 G = (0, 0) :: (ag, mg) :: G'
                  have hP_p : P_new (push01 ((ag + 1, mg) :: G')) ≤ 2 * (mg + sum_m G') + 1 := by
                    have := P_new_le_two_sum_m_add_one (push01 ((ag + 1, mg) :: G'))
                    simpa [push01, sum_m] using this
                  have hP2_le : P_new L2 ≤ 2 * (mg + sum_m G') + 2 := by have := hd2.1; omega
                  have hP20_le : P_new ((0, 0) :: L2) ≤ 2 * (mg + sum_m G') + 2 := by
                    have := hd2.2.1; omega
                  have hsm2_le : sum_m L2 ≤ mg + sum_m G' + 1 := by
                    have := two_sum_m_le_of_P_new_bounds hP2_le hP20_le; omega
                  left
                  by_cases hC : P_new L2 = 2 * sum_m L2 + 1
                  · have := (hc_eq hC).1; simp only [sum_m] at hsmL; omega
                  · have := P_new_le_two_sum_m_add_one L2
                    have := (hc_le (by omega)).1; simp only [sum_m] at hsmL; omega
              · have h0 := gstep_MD_sound Lfull ((0, 0) :: GR)
                simp only [Lfull, gstep, ones_D, bump3, bump] at h0
                have h1 := gstep_MA_sound (push01 G) ((3, 0) :: GR)
                exact stepPlus_trans (stepPlus_trans (stepPlus_trans h0 h1) (hreach2 ((1,
                  0) :: GR))) (hreach3 GR)
        · -- Lfull = (0, m'' + 3) :: G -> step_m2_prep + drain00 + consume_one_10
          have hsmL : sum_m Lfull = m'' + 3 + sum_m G := by simp [Lfull, sum_m]
          have hPG : 2 * sum_m G + 2 < P_new Lfull := by omega
          rcases step_m2_prep ih (m'' + 1) hPG with hhalt0 | ⟨m1, L1, hm1, hP1, _, hreach0⟩
          · left; intro GR; exact hhalt0 0 0 GR
          · have hL1_lt : Exc2Lt L1 Lfull := Or.inl (by omega)
            rcases (ih L1 hL1_lt).1 with hhalt2 | ⟨m2, L2, hm2, hd2, hreach2⟩
            · left; intro GR
              exact haltsFrom_of_stepPlus (stepPlus_trans (hreach0 0 0 GR) (gstep_AM_sound hm1 L1
                ((3, 0) :: GR)))
                (hhalt2 ((1, 0) :: GR))
            · have hL2_lt : Exc2Lt L2 Lfull := Or.inl (by have := hd2.1; omega)
              rcases consume_one_10 ih hm2 hL2_lt with hhalt3 | ⟨m3, L3, hm3, hc_eq, hc_le, hreach3⟩
              · left; intro GR
                exact haltsFrom_of_stepPlus
                  (stepPlus_trans (stepPlus_trans (hreach0 0 0 GR) (gstep_AM_sound hm1 L1 ((3,
                    0) :: GR)))
                    (hreach2 ((1, 0) :: GR))) (hhalt3 GR)
              · right
                have hsm2 : sum_m L2 ≤ sum_m G + 1 := by
                  have := two_sum_m_le_of_P_new_bounds hd2.1 hd2.2.1; omega
                have hsm3_lt : sum_m L3 < sum_m Lfull := by
                  by_cases hC : P_new L2 = 2 * sum_m L2 + 1
                  · have := (hc_eq hC).1; simp [Lfull, sum_m]; omega
                  · have := P_new_le_two_sum_m_add_one L2
                    have := (hc_le (by omega)).1; simp [Lfull, sum_m]; omega
                refine ⟨m3, L3, hm3, drainPost_of_consume_10 hPL (Or.inl hsm3_lt), fun GR => ?_⟩
                exact stepPlus_trans
                  (stepPlus_trans (stepPlus_trans (hreach0 0 0 GR) (gstep_AM_sound hm1 L1 ((3,
                    0) :: GR)))
                    (hreach2 ((1, 0) :: GR))) (hreach3 GR)
      | succ k' =>
 -- Lfull = (0, 1)^(k'+1) ++ H
        set k1 := k' + 1
        have hsmL : sum_m Lfull = k1 + sum_m H := by rw [hL_eq, sum_m_replicate_01]
        rcases H with _ | ⟨⟨_ | a0, m0⟩, H'⟩
        · -- H = []
          rcases k' with _ | k''
          · -- k1 = 1: Lfull = [(0, 1)] -> explicit [(1, 0), (0, 0), (0, 1)]!
            have hLeq : Lfull = [(0, 1)] := by simpa [k1] using hL_eq
            right
            refine ⟨.MA, [(1, 0), (0, 0), (0, 1)], Or.inl rfl, ?_, fun GR => ?_⟩
            · rw [hLeq]
              refine
                ⟨by simp [P_new, sum_m], by simp [P_new, sum_m], by simp [P_new, sum_m],
                  fun _ => ?_, by simp [P_new, sum_m]⟩
              right
              refine ⟨by simp [ptsZ, zerosL],
                      fun _ => by simp [new_ptZ, zerosL, stripPairs],
                      fun _ => by simp [new_ptZ, zerosL, stripPairs],
                      fun h => by simp [P_new, sum_m] at h⟩
            · rw [hLeq]
              have h0 := gstep_MD_sound [(0, 1)] ((0, 0) :: GR)
              have h1 := gstep_MD_sound [] ((3, 0) :: GR)
              have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (1, 0) :: GR)
              have h3 := gstep_MF_sound [(0, 0), (0, 0)] ((1, 0) :: GR)
              have h4 := gstep_MD_sound [(0, 0), (0, 0)] ((0, 1) :: GR)
              have h5 := gstep_MD_sound [] ((0, 0) :: (0, 0) :: (0, 1) :: GR)
              have h6 := gstep_MF_sound [(0, 1)] ((0, 0) :: (0, 1) :: GR)
              have h7 := gstep_MF_sound [(0, 0), (0, 1)] ((0, 1) :: GR)
              exact stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3
                (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6 h7))))))
          · -- k1 ≥ 2, H = []
            rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
            · -- k1 = 2*t ≥ 2, 3*k1 - 2 = 2*(3*t - 1)
              set q := 3 * t - 1
              have hd_eq : 3 * k1 = 2 * q + 2 := by omega
              have hPb : P_new [(0, 0), (0, 0)] + q ≤ P_new Lfull := by
                simp only [P_new, sum_m] at hsmL ⊢; omega
              rcases drain_iter ih q 0 0 .MF [(0, 0), (0, 0)] (Or.inr rfl) hPb with
                hhalt | ⟨m', L', hm', _, hqpos, _, hreach⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 [] 0 0 GR
                have h1 : (cfgGen .MD [] ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                    cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q, 0) :: GR) := by
                  rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 2, 0) :: GR)
                have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q, 0) :: GR)
                exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt
                  GR))
              · right
                have hqp := hqpos (by omega)
                have hsm_lt : sum_m ((0, 0) :: L') < sum_m Lfull := by
                  have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                  simp only [P_new, sum_m] at this hsmL ⊢; omega
                refine
                  ⟨.MF, (0, 0) :: L', Or.inr rfl, drainPost_of_consume_10 hPL (Or.inl hsm_lt),
                    fun GR => ?_⟩
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 [] 0 0 GR
                have h1 : (cfgGen .MD [] ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                    cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q, 0) :: GR) := by
                  rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 2, 0) :: GR)
                have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q, 0) :: GR)
                exact stepStar_stepPlus_stepPlus h0
                  (stepPlus_trans (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
                    (gstep_AM_sound hm' L' ((0, 0) :: GR)))
            · -- k1 = 2*t + 1 ≥ 3, 3*k1 - 2 = 2*(3*t) + 1
              set q := 3 * t
              have hd_eq : 3 * k1 = (2 * q + 1) + 2 := by omega
              have hPb : P_new [(0, 0), (0, 0)] + q ≤ P_new Lfull := by
                simp only [P_new, sum_m] at hsmL ⊢; omega
              rcases drain_iter ih q 1 0 .MF [(0, 0), (0, 0)] (Or.inr rfl) hPb with
                hhalt | ⟨m', L', hm', _, hqpos, hPle, hreach⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 [] 0 0 GR
                have h1 : (cfgGen .MD [] ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                    cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q + 1, 0) :: GR) := by
                  rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 1 + 2, 0) :: GR)
                have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q + 1, 0) :: GR)
                exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt
                  GR))
              · have hPL'_lt : P_new L' < P_new Lfull := by
                  simp only [P_new, sum_m] at hPle hsmL ⊢; omega
                rcases consume_one_10 ih hm' (Or.inl hPL'_lt) with hhalt2 |
                  ⟨m2, L2, hm2, hc_eq, hc_le, hreach2⟩
                · left; intro GR
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
                    0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 [] 0 0 GR
                  have h1 : (cfgGen .MD [] ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                      cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q + 1, 0) :: GR) := by
                    rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 1 + 2, 0) :: GR)
                  have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q + 1, 0) :: GR)
                  exact haltsFrom_of_stepStar h0
                    (haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2)
                      (hreach GR)) (hhalt2 GR))
                · right
                  have hqp := hqpos (by omega)
                  have h2sm : 2 * sum_m L' ≤ 1 + q := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                  have hsm2_lt : sum_m L2 < sum_m Lfull := by
                    simp only [sum_m] at hsmL
                    by_cases hC : P_new L' = 2 * sum_m L' + 1
                    · have := (hc_eq hC).1; simp only [P_new] at hPle; omega
                    · have := P_new_le_two_sum_m_add_one L'
                      have := (hc_le (by omega)).1; omega
                  refine ⟨m2, L2, hm2, drainPost_of_consume_10 hPL (Or.inl hsm2_lt), fun GR => ?_⟩
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
                    0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 [] 0 0 GR
                  have h1 : (cfgGen .MD [] ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                      cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q + 1, 0) :: GR) := by
                    rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 1 + 2, 0) :: GR)
                  have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q + 1, 0) :: GR)
                  exact stepStar_stepPlus_stepPlus h0
                    (stepPlus_trans (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
                      (hreach2 GR))
        · rcases m0 with _ | _ | m0'
          · -- H = (0, 0) :: H'
            set H0 := (0, 0) :: H'
            rcases k' with _ | _ | _ | k'''
            · -- k1 = 1: Lfull = (0, 1) :: H0 -> step_01_00_pair + consume_one_10!
              have hLeq : Lfull = (0, 1) :: H0 := by simpa [k1] using hL_eq
              rcases step_01_00_pair ih rfl (fun X hX => hLeq ▸ hX) with
                hhalt | ⟨m2, L2, hm2, hL2_lt, hsm2_le, hcase_eq, hcase_sub1, hreach2⟩
              · left; intro GR; exact hLeq ▸ hhalt 0 GR
              · rcases consume_one_10 ih hm2 (hLeq ▸ hL2_lt) with hhalt3 |
                  ⟨m3, L3, hm3, hc_eq, hc_le, hreach3⟩
                · left; intro GR; exact haltsFrom_of_stepPlus (hLeq ▸ hreach2 0 GR) (hhalt3 GR)
                · right
                  refine ⟨m3, L3, hm3, drainPost_of_consume_10 hPL ?_, fun GR => ?_⟩
                  · rw [hLeq]
                    by_cases hsm3_lt : sum_m L3 < sum_m ((0, 1) :: H0)
                    · exact Or.inl hsm3_lt
                    · by_cases hsm2_eq : sum_m L2 = sum_m ((0, 1) :: H0)
                      · rcases hcase_eq hsm2_eq with ⟨hP2_le, hlt2⟩
                        rcases hc_le hP2_le with ⟨hsm3_le, hle3⟩
                        have hsm3_eq : sum_m L3 = sum_m ((0, 1) :: H0) := by omega
                        exact Or.inr ⟨hsm3_eq, lexLe_lt_trans (hle3 (by omega)) hlt2⟩
                      · have hCL2 : P_new L2 = 2 * sum_m L2 + 1 := by
                          by_cases hC : P_new L2 = 2 * sum_m L2 + 1
                          · exact hC
                          · have := P_new_le_two_sum_m_add_one L2
                            have := (hc_le (by omega)).1; omega
                        rcases hc_eq hCL2 with ⟨hsm3_eq, hpts3_eq⟩
                        have hsm2_sub : sum_m L2 + 1 = sum_m ((0, 1) :: H0) := by omega
                        right
                        refine ⟨by omega, ?_⟩
                        rw [hpts3_eq]
                        have hptsL : ptsZ ((0, 1) :: H0) = ptsZ H0 ++ [zerosL H0] := by simp [ptsZ]
                        rw [hptsL]
                        exact lexLt_snoc (hcase_sub1 hsm2_sub hCL2)
                  · exact stepPlus_trans (hLeq ▸ hreach2 0 GR) (hreach3 GR)
            · -- k1 = 2: Lfull = (0, 1) :: (0, 1) :: H0 -> top00 H0 + 3 drain00 + push (0, 0)
              have hLeq : Lfull = (0, 1) :: (0, 1) :: H0 := by simpa [k1] using hL_eq
              have hPH0 : P_new H0 ≤ 2 * sum_m H0 + 1 := P_new_le_two_sum_m_add_one H0
              have hH0_lt : Exc2Lt H0 Lfull := Or.inl (by omega)
              rcases top00_of_ih ih rfl hH0_lt with hhalt0 | ⟨m1, L1, hm1, htop, hreach0⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                  0) :: GR) := by
                  rw [hLeq]; simpa using peel_01_star 2 H0 0 0 GR
                exact haltsFrom_of_stepStar h0 (hhalt0 ((6, 0) :: GR))
              · have hPL1 : P_new L1 ≤ 2 * sum_m H0 + 1 := by
                  by_cases hC : P_new H0 = 2 * sum_m H0 + 1
                  · have := (htop.2.2.1 hC).1; omega
                  · have := htop.1; omega
                rcases (ih L1 (Or.inl (by omega))).1 with hhalt1 | ⟨mo1, o1, hmo1, hd1, hreach1⟩
                · left; intro GR
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                    0) :: GR) := by
                    rw [hLeq]; simpa using peel_01_star 2 H0 0 0 GR
                  exact haltsFrom_of_stepStar h0
                    (haltsFrom_of_stepPlus (stepPlus_trans (hreach0 ((6,
                      0) :: GR)) (gstep_AM_sound hm1 L1 ((6, 0) :: GR)))
                      (hhalt1 ((4, 0) :: GR)))
                · rcases (ih o1 (Or.inl (by
                    have := hd1.1; omega))).1 with hhalt2 | ⟨mo2, o2, hmo2, hd2, hreach2⟩
                  · left; intro GR
                    have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                      0) :: GR) := by
                      rw [hLeq]; simpa using peel_01_star 2 H0 0 0 GR
                    exact haltsFrom_of_stepStar h0
                      (haltsFrom_of_stepPlus
                        (stepPlus_trans (stepPlus_trans (stepPlus_trans (hreach0 ((6, 0) :: GR))
                          (gstep_AM_sound hm1 L1 ((6, 0) :: GR))) (hreach1 ((4, 0) :: GR)))
                          (gstep_AM_sound hmo1 o1 ((4, 0) :: GR))) (hhalt2 ((2, 0) :: GR)))
                  · rcases (ih o2 (Or.inl (by have := hd1.1; have := hd2.1; omega))).1 with
                      hhalt3 | ⟨mo3, o3, hmo3, hd3, hreach3⟩
                    · left; intro GR
                      have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                        0) :: GR) := by
                        rw [hLeq]; simpa using peel_01_star 2 H0 0 0 GR
                      exact haltsFrom_of_stepStar h0
                        (haltsFrom_of_stepPlus
                          (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                            (stepPlus_trans
                            (hreach0 ((6, 0) :: GR)) (gstep_AM_sound hm1 L1 ((6, 0) :: GR)))
                            (hreach1 ((4, 0) :: GR))) (gstep_AM_sound hmo1 o1 ((4, 0) :: GR)))
                            (hreach2 ((2, 0) :: GR))) (gstep_AM_sound hmo2 o2 ((2,
                              0) :: GR))) (hhalt3 ((0, 0) :: GR)))
                    · right
                      have hsm3_le : sum_m o3 ≤ sum_m Lfull := by
                        have := two_sum_m_le_of_P_new_bounds hd3.1 hd3.2.1
                        have := hd2.1; have := hd1.1; omega
                      refine
                        ⟨.MF, (0, 0) :: o3, Or.inr rfl, drainPost_of_consume_10 hPL ?_,
                          fun GR => ?_⟩
                      · by_cases hlt3 : sum_m o3 < sum_m Lfull
                        · exact Or.inl (by simp [sum_m]; omega)
                        · right
                          refine ⟨by simp [sum_m]; omega, ?_⟩
                          have hltz := chain_top00_3 (by simp [H0]) htop hd1 hd2 hd3 (by omega)
                          rw [hLeq]
                          have hpts_eq : ptsZ ((0, 1) :: (0, 1) :: H0) = ptsZ H0 ++ [zerosL H0,
                            zerosL H0 + 1] := by
                            simp [ptsZ, zerosL, List.append_assoc, Nat.add_comm]
                          rw [hpts_eq]; simpa [ptsZ] using hltz
                      · have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((6,
                          0) :: GR) := by
                          rw [hLeq]; simpa using peel_01_star 2 H0 0 0 GR
                        exact stepStar_stepPlus_stepPlus h0
                          (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                            (stepPlus_trans
                            (stepPlus_trans (stepPlus_trans (hreach0 ((6, 0) :: GR))
                              (gstep_AM_sound hm1 L1 ((6, 0) :: GR)))
                            (hreach1 ((4, 0) :: GR))) (gstep_AM_sound hmo1 o1 ((4, 0) :: GR)))
                            (hreach2 ((2, 0) :: GR))) (gstep_AM_sound hmo2 o2 ((2, 0) :: GR)))
                            (hreach3 ((0, 0) :: GR))) (gstep_AM_sound hmo3 o3 ((0, 0) :: GR)))
            · -- k1 = 3: Lfull = (0, 1)^3 ++ H0 -> top00 H0 + 4 drain00 + consume_one_10
              have hLeq : Lfull = (0, 1) :: (0, 1) :: (0, 1) :: H0 := by simpa [k1] using hL_eq
              have hPH0 : P_new H0 ≤ 2 * sum_m H0 + 1 := P_new_le_two_sum_m_add_one H0
              have hH0_lt : Exc2Lt H0 Lfull := Or.inl (by omega)
              rcases top00_of_ih ih rfl hH0_lt with hhalt0 | ⟨m1, L1, hm1, htop, hreach0⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9,
                  0) :: GR) := by
                  rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                exact haltsFrom_of_stepStar h0 (hhalt0 ((9, 0) :: GR))
              · have hPL1 : P_new L1 ≤ 2 * sum_m H0 + 1 := by
                  by_cases hC : P_new H0 = 2 * sum_m H0 + 1
                  · have := (htop.2.2.1 hC).1; omega
                  · have := htop.1; omega
                rcases (ih L1 (Or.inl (by omega))).1 with hhalt1 | ⟨mo1, o1, hmo1, hd1, hreach1⟩
                · left; intro GR
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9,
                    0) :: GR) := by
                    rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                  exact haltsFrom_of_stepStar h0
                    (haltsFrom_of_stepPlus (stepPlus_trans (hreach0 ((9,
                      0) :: GR)) (gstep_AM_sound hm1 L1 ((9, 0) :: GR)))
                      (hhalt1 ((7, 0) :: GR)))
                · rcases (ih o1 (Or.inl (by
                    have := hd1.1; omega))).1 with hhalt2 | ⟨mo2, o2, hmo2, hd2, hreach2⟩
                  · left; intro GR
                    have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9,
                      0) :: GR) := by
                      rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                    exact haltsFrom_of_stepStar h0
                      (haltsFrom_of_stepPlus
                        (stepPlus_trans (stepPlus_trans (stepPlus_trans (hreach0 ((9, 0) :: GR))
                          (gstep_AM_sound hm1 L1 ((9, 0) :: GR))) (hreach1 ((7, 0) :: GR)))
                          (gstep_AM_sound hmo1 o1 ((7, 0) :: GR))) (hhalt2 ((5, 0) :: GR)))
                  · rcases (ih o2 (Or.inl (by have := hd1.1; have := hd2.1; omega))).1 with
                      hhalt3 | ⟨mo3, o3, hmo3, hd3, hreach3⟩
                    · left; intro GR
                      have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9,
                        0) :: GR) := by
                        rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                      exact haltsFrom_of_stepStar h0
                        (haltsFrom_of_stepPlus
                          (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                            (stepPlus_trans
                            (hreach0 ((9, 0) :: GR)) (gstep_AM_sound hm1 L1 ((9, 0) :: GR)))
                            (hreach1 ((7, 0) :: GR))) (gstep_AM_sound hmo1 o1 ((7, 0) :: GR)))
                            (hreach2 ((5, 0) :: GR))) (gstep_AM_sound hmo2 o2 ((5,
                              0) :: GR))) (hhalt3 ((3, 0) :: GR)))
                    · rcases (ih o3 (Or.inl (by
                        have := hd1.1; have := hd2.1; have := hd3.1; omega))).1 with
                        hhalt4 | ⟨mo4, o4, hmo4, hd4, hreach4⟩
                      · left; intro GR
                        have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9,
                          0) :: GR) := by
                          rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                        exact haltsFrom_of_stepStar h0
                          (haltsFrom_of_stepPlus
                            (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                              (stepPlus_trans
                              (stepPlus_trans (stepPlus_trans (hreach0 ((9, 0) :: GR))
                                (gstep_AM_sound hm1 L1 ((9, 0) :: GR)))
                              (hreach1 ((7, 0) :: GR))) (gstep_AM_sound hmo1 o1 ((7, 0) :: GR)))
                              (hreach2 ((5, 0) :: GR))) (gstep_AM_sound hmo2 o2 ((5, 0) :: GR)))
                              (hreach3 ((3, 0) :: GR))) (gstep_AM_sound hmo3 o3 ((3,
                                0) :: GR))) (hhalt4 ((1, 0) :: GR)))
                      · have hPo4_lt : P_new o4 < P_new Lfull := by
                          have := hd1.1; have := hd2.1; have := hd3.1; have := hd4.1; omega
                        rcases consume_one_10 ih hmo4 (Or.inl hPo4_lt) with
                          hhalt5 | ⟨m5, L5, hm5, hc_eq, hc_le, hreach5⟩
                        · left; intro GR
                          have h0 : (cfgGen .MD Lfull ((0,
                            0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9, 0) :: GR) := by
                            rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                          exact haltsFrom_of_stepStar h0
                            (haltsFrom_of_stepPlus
                              (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                                (stepPlus_trans
                                (stepPlus_trans (stepPlus_trans (stepPlus_trans (hreach0 ((9,
                                  0) :: GR))
                                  (gstep_AM_sound hm1 L1 ((9, 0) :: GR)))
                                (hreach1 ((7, 0) :: GR))) (gstep_AM_sound hmo1 o1 ((7, 0) :: GR)))
                                (hreach2 ((5, 0) :: GR))) (gstep_AM_sound hmo2 o2 ((5, 0) :: GR)))
                                (hreach3 ((3, 0) :: GR))) (gstep_AM_sound hmo3 o3 ((3, 0) :: GR)))
                                (hreach4 ((1, 0) :: GR))) (hhalt5 GR))
                        · right
                          refine ⟨m5, L5, hm5, drainPost_of_consume_10 hPL ?_, fun GR => ?_⟩
                          · have hsm4_le : sum_m o4 ≤ sum_m H0 + 2 := by
                              have := two_sum_m_le_of_P_new_bounds hd4.1 hd4.2.1
                              have := hd3.1; have := hd2.1; have := hd1.1; omega
                            by_cases hsm5_lt : sum_m L5 < sum_m Lfull
                            · exact Or.inl hsm5_lt
                            · have hCo4 : P_new o4 = 2 * sum_m o4 + 1 := by
                                by_cases hC : P_new o4 = 2 * sum_m o4 + 1
                                · exact hC
                                · have := P_new_le_two_sum_m_add_one o4
                                  have := (hc_le (by omega)).1; omega
                              rcases hc_eq hCo4 with ⟨hsm5_eq, hpts5_eq⟩
                              have hsm4_eq : sum_m o4 = sum_m H0 + 2 := by omega
                              have hsm3_eq : sum_m o3 = sum_m H0 + 2 := by
                                have h1 := two_sum_m_le_of_P_new_bounds hd3.1 hd3.2.1
                                have h2 := P_new_le_two_sum_m_add_one o3
                                have := hd4.1; have := hd2.1; have := hd1.1; omega
                              have hlt3 := chain_top00_3 (by simp [H0]) htop hd1 hd2 hd3 hsm3_eq
                              have hle4 := drainPost_lexLe hd4 (by omega)
                              have hlt4 := lexLe_lt_trans hle4 hlt3
                              right
                              refine ⟨by omega, ?_⟩
                              rw [hpts5_eq, hLeq]
                              have hpts_eq : ptsZ ((0, 1) :: (0, 1) :: (0, 1) :: H0) =
                                  (ptsZ H0 ++ [zerosL H0, zerosL H0 + 1]) ++ [zerosL H0 + 2] := by
                                simp [ptsZ, zerosL, List.append_assoc]; omega
                              rw [hpts_eq]
                              exact lexLt_append_right hlt4 rfl
                          · have h0 : (cfgGen .MD Lfull ((0,
                              0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((9, 0) :: GR) := by
                              rw [hLeq]; simpa using peel_01_star 3 H0 0 0 GR
                            exact stepStar_stepPlus_stepPlus h0
                              (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                                (stepPlus_trans
                                (stepPlus_trans (stepPlus_trans (stepPlus_trans (stepPlus_trans
                                  (hreach0 ((9, 0) :: GR)) (gstep_AM_sound hm1 L1 ((9, 0) :: GR)))
                                (hreach1 ((7, 0) :: GR))) (gstep_AM_sound hmo1 o1 ((7, 0) :: GR)))
                                (hreach2 ((5, 0) :: GR))) (gstep_AM_sound hmo2 o2 ((5, 0) :: GR)))
                                (hreach3 ((3, 0) :: GR))) (gstep_AM_sound hmo3 o3 ((3, 0) :: GR)))
                                (hreach4 ((1, 0) :: GR))) (hreach5 GR))
            · -- k1 ≥ 4
              have hPH0 : P_new H0 ≤ 2 * sum_m H0 + 1 := P_new_le_two_sum_m_add_one H0
              have hH0_lt : Exc2Lt H0 Lfull := Or.inl (by omega)
              rcases top00_of_ih ih rfl hH0_lt with hhalt0 | ⟨m1, L1, hm1, htop, hreach0⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                exact haltsFrom_of_stepStar h0 (hhalt0 ((3 * k1, 0) :: GR))
              · have hPL1 : P_new L1 ≤ 2 * sum_m H0 + 1 := by
                  by_cases hC : P_new H0 = 2 * sum_m H0 + 1
                  · have := (htop.2.2.1 hC).1; omega
                  · have := htop.1; omega
                rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
                · -- k1 = 2*t ≥ 4, 3*k1 = 2*(3*t)
                  set q := 3 * t
                  have hd_eq : 3 * k1 = 2 * q + 0 := by omega
                  have hPb : P_new L1 + q ≤ P_new Lfull := by omega
                  rcases drain_iter ih q 0 0 m1 L1 hm1 hPb with hhalt |
                    ⟨m', L', hm', _, hqpos, _, hreach⟩
                  · left; intro GR
                    have h0 : (cfgGen .MD Lfull ((0,
                      0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1, 0) :: GR) := by
                      rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                    have h1 := hreach0 ((3 * k1, 0) :: GR)
                    rw [hd_eq] at h0 h1
                    exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
                  · right
                    have hqp := hqpos (by omega)
                    have hsm_lt : sum_m ((0, 0) :: L') < sum_m Lfull := by
                      have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2; simp [sum_m]; omega
                    refine
                      ⟨.MF, (0, 0) :: L', Or.inr rfl, drainPost_of_consume_10 hPL (Or.inl hsm_lt),
                        fun GR => ?_⟩
                    have h0 : (cfgGen .MD Lfull ((0,
                      0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1, 0) :: GR) := by
                      rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                    have h1 := hreach0 ((3 * k1, 0) :: GR)
                    rw [hd_eq] at h0 h1
                    exact stepStar_stepPlus_stepPlus h0
                      (stepPlus_trans (stepPlus_stepStar_stepPlus h1 (hreach GR)) (gstep_AM_sound
                        hm' L' ((0, 0) :: GR)))
                · -- k1 = 2*t + 1 ≥ 5, 3*k1 = 2*(3*t + 1) + 1
                  set q := 3 * t + 1
                  have hd_eq : 3 * k1 = 2 * q + 1 := by omega
                  have hPb : P_new L1 + q ≤ P_new Lfull := by omega
                  rcases drain_iter ih q 1 0 m1 L1 hm1 hPb with hhalt |
                    ⟨m', L', hm', _, hqpos, hPle, hreach⟩
                  · left; intro GR
                    have h0 : (cfgGen .MD Lfull ((0,
                      0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1, 0) :: GR) := by
                      rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                    have h1 := hreach0 ((3 * k1, 0) :: GR)
                    rw [hd_eq] at h0 h1
                    exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
                  · have hL'_lt : Exc2Lt L' Lfull := Or.inl (by omega)
                    rcases consume_one_10 ih hm' hL'_lt with hhalt2 |
                      ⟨m2, L2, hm2, hc_eq, hc_le, hreach2⟩
                    · left; intro GR
                      have h0 : (cfgGen .MD Lfull ((0,
                        0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1, 0) :: GR) := by
                        rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                      have h1 := hreach0 ((3 * k1, 0) :: GR)
                      rw [hd_eq] at h0 h1
                      exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus
                        (stepPlus_stepStar_stepPlus h1 (hreach GR)) (hhalt2 GR))
                    · right
                      have hqp := hqpos (by omega)
                      have h2sm : 2 * sum_m L' ≤ P_new L1 + q :=
                        two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                      have hsm2_lt : sum_m L2 < sum_m Lfull := by
                        by_cases hC : P_new L' = 2 * sum_m L' + 1
                        · have := (hc_eq hC).1; omega
                        · have := P_new_le_two_sum_m_add_one L'
                          have := (hc_le (by omega)).1; omega
                      refine
                        ⟨m2, L2, hm2, drainPost_of_consume_10 hPL (Or.inl hsm2_lt), fun GR => ?_⟩
                      have h0 : (cfgGen .MD Lfull ((0,
                        0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1, 0) :: GR) := by
                        rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                      have h1 := hreach0 ((3 * k1, 0) :: GR)
                      rw [hd_eq] at h0 h1
                      exact stepStar_stepPlus_stepPlus h0
                        (stepPlus_trans (stepPlus_stepStar_stepPlus h1 (hreach GR)) (hreach2 GR))
          · simp at hH_ne01
          · -- H = (0, m0' + 2) :: H'
            have hPG : 2 * sum_m H' + 2 < P_new Lfull := by simp only [sum_m] at hsmL; omega
            rcases step_m2_prep ih m0' hPG with hhalt0 | ⟨m1, L1, hm1, hP1, _, hreach0⟩
            · left; intro GR
              have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢*
                  cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, 0) :: GR) := by
                rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 0 GR
              exact haltsFrom_of_stepStar h0 (hhalt0 (3 * k1) 0 GR)
            · rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
              · -- k1 = 2*t ≥ 2, 3*k1 + 3 = 2*(3*t + 1) + 1
                set q := 3 * t + 1
                have hd_eq : 3 * k1 + 3 = 2 * q + 1 := by omega
                have hPb : P_new L1 + q ≤ P_new Lfull := by simp only [sum_m] at hsmL; omega
                rcases drain_iter ih q 1 0 m1 L1 hm1 hPb with hhalt |
                  ⟨m', L', hm', _, hqpos, hPle, hreach⟩
                · left; intro GR
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢*
                      cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, 0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 0 GR
                  have h1 := hreach0 (3 * k1) 0 GR
                  rw [hd_eq] at h1
                  exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
                · have hL'_lt : Exc2Lt L' Lfull := Or.inl (by simp only [sum_m] at hsmL; omega)
                  rcases consume_one_10 ih hm' hL'_lt with
                    hhalt2 | ⟨m2, L2, hm2, hc_eq, hc_le, hreach2⟩
                  · left; intro GR
                    have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢*
                        cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, 0) :: GR) := by
                      rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 0 GR
                    have h1 := hreach0 (3 * k1) 0 GR
                    rw [hd_eq] at h1
                    exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus
                      (stepPlus_stepStar_stepPlus h1 (hreach GR)) (hhalt2 GR))
                  · right
                    have hqp := hqpos (by omega)
                    have h2sm : 2 * sum_m L' ≤ P_new L1 + q :=
                      two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                    have hsm2_lt : sum_m L2 < sum_m Lfull := by
                      simp only [sum_m] at hsmL
                      by_cases hC : P_new L' = 2 * sum_m L' + 1
                      · have := (hc_eq hC).1; omega
                      · have := P_new_le_two_sum_m_add_one L'
                        have := (hc_le (by omega)).1; omega
                    refine ⟨m2, L2, hm2, drainPost_of_consume_10 hPL (Or.inl hsm2_lt), fun GR => ?_⟩
                    have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢*
                        cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, 0) :: GR) := by
                      rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 0 GR
                    have h1 := hreach0 (3 * k1) 0 GR
                    rw [hd_eq] at h1
                    exact stepStar_stepPlus_stepPlus h0
                      (stepPlus_trans (stepPlus_stepStar_stepPlus h1 (hreach GR)) (hreach2 GR))
              · -- k1 = 2*t + 1, 3*k1 + 3 = 2*(3*t + 3)
                set q := 3 * t + 3
                have hd_eq : 3 * k1 + 3 = 2 * q + 0 := by omega
                have hPb : P_new L1 + q ≤ P_new Lfull := by simp only [sum_m] at hsmL; omega
                rcases drain_iter ih q 0 0 m1 L1 hm1 hPb with hhalt |
                  ⟨m', L', hm', _, hqpos, _, hreach⟩
                · left; intro GR
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢*
                      cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, 0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 0 GR
                  have h1 := hreach0 (3 * k1) 0 GR
                  rw [hd_eq] at h1
                  exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
                · right
                  have hqp := hqpos (by omega)
                  have hsm_lt : sum_m ((0, 0) :: L') < sum_m Lfull := by
                    have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                    simp only [sum_m] at hsmL ⊢; omega
                  refine
                    ⟨.MF, (0, 0) :: L', Or.inr rfl, drainPost_of_consume_10 hPL (Or.inl hsm_lt),
                      fun GR => ?_⟩
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢*
                      cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, 0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 0 GR
                  have h1 := hreach0 (3 * k1) 0 GR
                  rw [hd_eq] at h1
                  exact stepStar_stepPlus_stepPlus h0
                    (stepPlus_trans (stepPlus_stepStar_stepPlus h1 (hreach GR)) (gstep_AM_sound hm'
                      L' ((0, 0) :: GR)))
        · -- H = (a0 + 1, m0) :: H'
          set H0 := (a0 + 1, m0) :: H'
          set L0 := (0, 0) :: p01 H0
          have hPL0 : P_new L0 ≤ 2 * (m0 + sum_m H') + 1 := P_new_p01_cons a0 m0 H'
          rcases k' with _ | k''
          · -- k1 = 1: Lfull = (0, 1) :: H0 -> consume_one_10 L0
            have hLeq : Lfull = (0, 1) :: H0 := by simpa [k1] using hL_eq
            have hPL0_lt : P_new L0 < P_new Lfull := by simp only [sum_m, H0] at hsmL; omega
            rcases consume_one_10 ih (Or.inr rfl) (Or.inl hPL0_lt) with
              hhalt | ⟨m2, L2, hm2, hc_eq, hc_le, hreach2⟩
            · left; intro GR
              have h0' : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢⁺ cfgGen .MD H0 ((3,
                0) :: GR) := by
                rw [hLeq]; exact gstep_MD_sound ((0, 1) :: H0) ((0, 0) :: GR)
              have h1 := gstep_MD_sound H0 ((3, 0) :: GR)
              have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (1, 0) :: GR)
              exact haltsFrom_of_stepPlus (stepPlus_trans (stepPlus_trans h0' h1) h2) (hhalt GR)
            · right
              refine ⟨m2, L2, hm2, drainPost_of_consume_10 hPL ?_, fun GR => ?_⟩
              · rcases a0 with _ | a0'
                · -- H0 = (1, m0) :: H', L0 = (0, 0) :: (0, m0 + 1) :: H'
                  have hsm0 : sum_m L0 = sum_m Lfull := by
                    simp [L0, H0, p01, sum_m] at hsmL ⊢; omega
                  have hP0 : P_new L0 ≤ 2 * sum_m L0 := by simp [L0, H0, p01, P_new, sum_m]
                  rcases hc_le hP0 with ⟨hsm2_le, hle2⟩
                  by_cases hlt : sum_m L2 < sum_m Lfull
                  · exact Or.inl hlt
                  · right
                    refine ⟨by omega, ?_⟩
                    have hlt0 : LexLt (ptsZ L0) (ptsZ Lfull) := by
                      rw [hLeq]
                      simp only [L0, H0, p01, ptsZ, zerosL, List.replicate_zero, List.append_nil,
                          List.replicate_succ', List.nil_append, ← List.append_assoc]
                      exact lexLt_append_left (ptsZ H' ++ List.replicate m0 (zerosL H')) (LexLt.lt
                        (by omega) rfl)
                    exact lexLe_lt_trans (hle2 (by omega)) hlt0
                · -- H0 = (a0' + 2, m0) :: H', L0 = (0, 0) :: (0, 0) :: (a0', m0) :: H'
                  have hsm0 : sum_m L0 + 1 = sum_m Lfull := by
                    simp [L0, H0, p01, sum_m] at hsmL ⊢; omega
                  by_cases hC0 : P_new L0 = 2 * sum_m L0 + 1
                  · rcases hc_eq hC0 with ⟨hsm2_eq, hpts2_eq⟩
                    right
                    refine ⟨by omega, ?_⟩
                    rw [hpts2_eq, hLeq]
                    have hpts_L0 : ptsZ L0 = ptsZ H0 := by simp [L0, H0, p01, ptsZ]
                    have hnp_lt : new_ptZ L0 < zerosL H0 := by
                      have := new_ptZ_le_zerosL ((a0', m0) :: H')
                      simp only [L0, H0, p01, new_ptZ, zerosL] at this ⊢; omega
                    rw [hpts_L0]
                    simp only [ptsZ, List.replicate_one]
                    exact lexLt_append_singleton_of_lt (ptsZ H0) hnp_lt
                  · have := P_new_le_two_sum_m_add_one L0
                    have := (hc_le (by omega)).1
                    exact Or.inl (by omega)
              · have h0' : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢⁺ cfgGen .MD H0 ((3,
                  0) :: GR) := by
                  rw [hLeq]; exact gstep_MD_sound ((0, 1) :: H0) ((0, 0) :: GR)
                have h1 := gstep_MD_sound H0 ((3, 0) :: GR)
                have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (1, 0) :: GR)
                exact stepPlus_trans (stepPlus_trans (stepPlus_trans h0' h1) h2) (hreach2 GR)
          · -- k1 ≥ 2, H = (a0 + 1, m0) :: H'
            rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
            · -- k1 = 2*t ≥ 2, 3*k1 - 2 = 2*(3*t - 1)
              set q := 3 * t - 1
              have hd_eq : 3 * k1 = 2 * q + 2 := by omega
              have hPb : P_new L0 + q ≤ P_new Lfull := by simp only [sum_m, H0] at hsmL; omega
              rcases drain_iter ih q 0 0 .MF L0 (Or.inr rfl) hPb with hhalt |
                ⟨m', L', hm', _, hqpos, _, hreach⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                have h1 : (cfgGen .MD H0 ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                    cfgGen .MA (p01 H0) ((0, 0) :: (2 * q, 0) :: GR) := by
                  rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 2, 0) :: GR)
                have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q, 0) :: GR)
                exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt
                  GR))
              · right
                have hqp := hqpos (by omega)
                have hsm_lt : sum_m ((0, 0) :: L') < sum_m Lfull := by
                  have := two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                  simp only [sum_m, H0] at hsmL ⊢; omega
                refine
                  ⟨.MF, (0, 0) :: L', Or.inr rfl, drainPost_of_consume_10 hPL (Or.inl hsm_lt),
                    fun GR => ?_⟩
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                have h1 : (cfgGen .MD H0 ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                    cfgGen .MA (p01 H0) ((0, 0) :: (2 * q, 0) :: GR) := by
                  rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 2, 0) :: GR)
                have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q, 0) :: GR)
                exact stepStar_stepPlus_stepPlus h0
                  (stepPlus_trans (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
                    (gstep_AM_sound hm' L' ((0, 0) :: GR)))
            · -- k1 = 2*t + 1 ≥ 3, 3*k1 - 2 = 2*(3*t) + 1
              set q := 3 * t
              have hd_eq : 3 * k1 = (2 * q + 1) + 2 := by omega
              have hPb : P_new L0 + q ≤ P_new Lfull := by simp only [sum_m, H0] at hsmL; omega
              rcases drain_iter ih q 1 0 .MF L0 (Or.inr rfl) hPb with hhalt |
                ⟨m', L', hm', _, hqpos, hPle, hreach⟩
              · left; intro GR
                have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                  0) :: GR) := by
                  rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                have h1 : (cfgGen .MD H0 ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                    cfgGen .MA (p01 H0) ((0, 0) :: (2 * q + 1, 0) :: GR) := by
                  rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 1 + 2, 0) :: GR)
                have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q + 1, 0) :: GR)
                exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt
                  GR))
              · have hL'_lt : Exc2Lt L' Lfull := Or.inl (by simp only [sum_m, H0] at hsmL; omega)
                rcases consume_one_10 ih hm' hL'_lt with
                  hhalt2 | ⟨m2, L2, hm2, hc_eq, hc_le, hreach2⟩
                · left; intro GR
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                    0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                  have h1 : (cfgGen .MD H0 ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                      cfgGen .MA (p01 H0) ((0, 0) :: (2 * q + 1, 0) :: GR) := by
                    rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 1 + 2, 0) :: GR)
                  have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q + 1, 0) :: GR)
                  exact haltsFrom_of_stepStar h0
                    (haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2)
                      (hreach GR)) (hhalt2 GR))
                · right
                  have hqp := hqpos (by omega)
                  have h2sm : 2 * sum_m L' ≤ P_new L0 + q :=
                    two_sum_m_le_of_P_new_bounds hqp.1 hqp.2
                  have hsm2_lt : sum_m L2 < sum_m Lfull := by
                    simp only [sum_m, H0] at hsmL
                    by_cases hC : P_new L' = 2 * sum_m L' + 1
                    · have := (hc_eq hC).1; omega
                    · have := P_new_le_two_sum_m_add_one L'
                      have := (hc_le (by omega)).1; omega
                  refine ⟨m2, L2, hm2, drainPost_of_consume_10 hPL (Or.inl hsm2_lt), fun GR => ?_⟩
                  have h0 : (cfgGen .MD Lfull ((0, 0) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
                    0) :: GR) := by
                    rw [hL_eq]; simpa using peel_01_star k1 H0 0 0 GR
                  have h1 : (cfgGen .MD H0 ((3 * k1, 0) :: GR)) [target_tm]⊢⁺
                      cfgGen .MA (p01 H0) ((0, 0) :: (2 * q + 1, 0) :: GR) := by
                    rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 1 + 2, 0) :: GR)
                  have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q + 1, 0) :: GR)
                  exact stepStar_stepPlus_stepPlus h0
                    (stepPlus_trans (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
                      (hreach2 GR))
  · -- L = (a + 1, m) :: G
    right
    refine
      ⟨.MF, (0, 1) :: (a, m) :: G, Or.inr rfl,
        ?_, fun GR => gstep_MD_sound ((a + 1, m) :: G) ((0, 0) :: GR)⟩
    refine ⟨by simp [P_new, sum_m]; omega, by simp [P_new, sum_m]; omega, ?_,
            by simp [sum_m], by simp [P_new, sum_m]⟩
    intro _
    refine ⟨by simp [P_new, sum_m]; omega, by simp [sum_m]; omega, ?_⟩
    simp [ptsZ, new_ptZ, zerosL]

private theorem w2Halts_core {L : List (ℕ × ℕ)} (hno : NoDouble00 L)
    (ih : ∀ L', Exc2Lt L' L → DrainSpec L' ∧ W2Halts L') : W2Halts L := by
  intro w GR
  rcases peel_01_split L with ⟨k, H, hL_eq, hH_ne01⟩
  cases k with
  | zero =>
    rw [List.replicate_zero, List.nil_append] at hL_eq
    subst hL_eq
    rcases L with _ | ⟨⟨_ | a, m⟩, G⟩
    · exact gstep_MD_sound [] ((0, w + 2) :: GR)
    · rcases m with _ | _ | m'
      · -- L = (0, 0) :: G, NoDouble00 L
        rcases G with _ | ⟨⟨_ | _ | a2, m2⟩, G'⟩
        · have h1 := gstep_MD_sound [(0, 0)] ((0, w + 2) :: GR)
          have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (0, w + 2) :: GR)
          exact haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (gstep_MF_sound [(0, 0),
            (0, 0)] ((0, w + 2) :: GR))
        · rcases m2 with _ | m2'
          · exact False.elim hno
          · rcases Nat.even_or_odd m2' with ⟨q, hq⟩ | ⟨q, hq⟩
            · have hm2 : m2' + 1 + 2 = 2 * (q + 1) + 1 := by omega
              have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G') ((0, w + 2) :: GR)
              simp only [gstep, hm2, ones_D_odd] at h1
              rw [replicate_add_cons] at h1
              exact haltsFrom_of_stepPlus
                (stepPlus_trans h1 (consume_zeros_succ (Or.inl rfl) (q + 1) (push01 G') ((0,
                  w + 2) :: GR)))
                (gstep_MF_sound _ ((0, w + 2) :: GR))
            · have hm2 : m2' + 1 + 2 = 2 * (q + 2) := by omega
              have hPG_lt : P_new G' < P_new ((0, 0) :: (0, m2' + 1) :: G') := by
                have := P_new_le_two_sum_m_add_one G'; simp only [P_new]; omega
              have h1 := gstep_MD_sound ((0, 0) :: (0, m2' + 1) :: G') ((0, w + 2) :: GR)
              simp only [gstep, hm2, ones_D_even] at h1
              rw [replicate_add_cons, List.replicate_succ, List.cons_append] at h1
              rcases (ih G' (Or.inl hPG_lt)).1 with hhalt | ⟨mg, Lg, hmg, _, hreach⟩
              · exact haltsFrom_of_stepPlus h1 (hhalt (List.replicate (q + 2) (0, 0) ++ (0,
                  w + 2) :: GR))
              · exact haltsFrom_of_stepPlus
                  (stepPlus_trans (stepPlus_trans h1 (hreach _))
                    (consume_zeros_succ hmg (q + 1) Lg ((0, w + 2) :: GR)))
                  (gstep_MF_sound _ ((0, w + 2) :: GR))
        · have h1 := gstep_MD_sound ((0, 0) :: (1, m2) :: G') ((0, w + 2) :: GR)
          simp only [gstep, ones_D, push01] at h1
          have h2 := gstep_MA_sound ((0, m2 + 1) :: G') ((0, 0) :: (0, w + 2) :: GR)
          exact haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (gstep_MF_sound _ ((0, w + 2) :: GR))
        · have h1 := gstep_MD_sound ((0, 0) :: (a2 + 2, m2) :: G') ((0, w + 2) :: GR)
          simp only [gstep, ones_D, push01] at h1
          have h2 := gstep_MA_sound ((0, 0) :: (a2, m2) :: G') ((0, 0) :: (0, w + 2) :: GR)
          exact haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (gstep_MF_sound _ ((0, w + 2) :: GR))
      · simp at hH_ne01
      · -- L = (0, m' + 2) :: G
        have hPL : P_new ((0, m' + 1 + 1) :: G) = 2 * (m' + 2 + sum_m G) := by simp [P_new]
        have hPL2 : P_new ((0, m' + 2) :: G) = 2 * (m' + 2 + sum_m G) := by simp [P_new]
        have hPG : 2 * sum_m G + 2 < P_new ((0, m' + 1 + 1) :: G) := by omega
        rcases step_m2_prep ih m' hPG with hhalt | ⟨m1, L1, hm1, hP1, _, hreach1⟩
        · exact hhalt 0 (w + 2) GR
        · rcases (ih L1 (Or.inl (by omega))).1 with hhalt2 | ⟨m2, L2, hm2, hd2, hreach2⟩
          · exact haltsFrom_of_stepPlus
              (stepPlus_trans (hreach1 0 (w + 2) GR) (gstep_AM_sound hm1 L1 ((3, w + 2) :: GR)))
              (hhalt2 ((1, w + 2) :: GR))
          · have hL2_lt : Exc2Lt L2 ((0, m' + 1 + 1) :: G) := Or.inl (by have := hd2.1; omega)
            exact haltsFrom_of_stepPlus
              (stepPlus_trans (stepPlus_trans (stepPlus_trans (hreach1 0 (w + 2) GR)
                (gstep_AM_sound hm1 L1 ((3, w + 2) :: GR))) (hreach2 ((1, w + 2) :: GR)))
                (gstep_AM_sound hm2 L2 ((1, w + 2) :: GR)))
              ((ih L2 hL2_lt).2 (w + 1) GR)
    · exact gstep_MD_sound ((a + 1, m) :: G) ((0, w + 2) :: GR)
  | succ k' =>
    set k1 := k' + 1
    have hsmL : sum_m L = k1 + sum_m H := by rw [hL_eq, sum_m_replicate_01]
    have hPL : P_new L = 2 * (k1 + sum_m H) := by rw [hL_eq, P_new_replicate_01_succ]
    rcases H with _ | ⟨⟨_ | a0, m0⟩, H'⟩
    · -- H = []
      rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
      · set q := 3 * t - 1
        have hd_eq : 3 * k1 = 2 * q + 2 := by omega
        have hPb : P_new [(0, 0), (0, 0)] + q ≤ P_new L := by simp [P_new, sum_m] at hPL ⊢; omega
        have h0 : (cfgGen .MD L ((0, w + 2) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
          w + 2) :: GR) := by
          rw [hL_eq]; simpa using peel_01_star k1 [] 0 (w + 2) GR
        have h1 : (cfgGen .MD [] ((3 * k1, w + 2) :: GR)) [target_tm]⊢⁺
            cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q, w + 2) :: GR) := by
          rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 2, w + 2) :: GR)
        have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q, w + 2) :: GR)
        rcases drain_iter ih q 0 (w + 2) .MF [(0, 0), (0, 0)] (Or.inr rfl) hPb with hhalt |
          ⟨m', L', hm', _, _, _, hreach⟩
        · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt GR))
        · exact haltsFrom_of_stepStar h0
            (haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
              (gstep_AM_sound hm' L' ((0, w + 2) :: GR)))
      · set q := 3 * t
        have hd_eq : 3 * k1 = (2 * q + 1) + 2 := by omega
        have hPb : P_new [(0, 0), (0, 0)] + q ≤ P_new L := by simp [P_new, sum_m] at hPL ⊢; omega
        have h0 : (cfgGen .MD L ((0, w + 2) :: GR)) [target_tm]⊢* cfgGen .MD [] ((3 * k1,
          w + 2) :: GR) := by
          rw [hL_eq]; simpa using peel_01_star k1 [] 0 (w + 2) GR
        have h1 : (cfgGen .MD [] ((3 * k1, w + 2) :: GR)) [target_tm]⊢⁺
            cfgGen .MA [(0, 0)] ((0, 0) :: (2 * q + 1, w + 2) :: GR) := by
          rw [hd_eq]; exact gstep_MD_sound [] ((2 * q + 1 + 2, w + 2) :: GR)
        have h2 := gstep_MA_sound [(0, 0)] ((0, 0) :: (2 * q + 1, w + 2) :: GR)
        rcases drain_iter ih q 1 (w + 2) .MF [(0, 0), (0, 0)] (Or.inr rfl) hPb with
          hhalt | ⟨m', L', hm', _, _, hPle, hreach⟩
        · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt GR))
        · have hL'_lt : Exc2Lt L' L := Or.inl (by simp [P_new, sum_m] at hPle hPL ⊢; omega)
          exact haltsFrom_of_stepStar h0
            (haltsFrom_of_stepPlus
              (stepPlus_trans (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
                (gstep_AM_sound hm' L' ((1, w + 2) :: GR)))
              ((ih L' hL'_lt).2 (w + 1) GR))
    · rcases m0 with _ | _ | m0'
      · -- H = (0, 0) :: H'
        set H0 := (0, 0) :: H'
        rcases k' with _ | k''
        · -- k1 = 1: L = (0, 1) :: H0 -> step_01_00_pair + ih.2!
          have hLeq : L = (0, 1) :: H0 := by simpa [k1] using hL_eq
          rcases step_01_00_pair ih rfl (fun X hX => hLeq ▸ hX) with
            hhalt | ⟨m2, L2, hm2, hL2_lt, _, _, _, hreach⟩
          · exact hLeq ▸ hhalt (w + 2) GR
          · exact haltsFrom_of_stepPlus
              (stepPlus_trans (hLeq ▸ hreach (w + 2) GR) (gstep_AM_sound hm2 L2 ((1, w + 2) :: GR)))
              ((ih L2 (hLeq ▸ hL2_lt)).2 (w + 1) GR)
        · -- k1 ≥ 2
          have hPH0 : P_new H0 ≤ 2 * sum_m H0 + 1 := P_new_le_two_sum_m_add_one H0
          have h0 : (cfgGen .MD L ((0, w + 2) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
            w + 2) :: GR) := by
            rw [hL_eq]; simpa using peel_01_star k1 H0 0 (w + 2) GR
          have hH0_lt : Exc2Lt H0 L := Or.inl (by omega)
          rcases top00_of_ih ih rfl hH0_lt with hhalt0 | ⟨m1, L1, hm1, htop, hreach0⟩
          · exact haltsFrom_of_stepStar h0 (hhalt0 ((3 * k1, w + 2) :: GR))
          · have hPL1 : P_new L1 ≤ 2 * sum_m H0 + 1 := by
              by_cases hC : P_new H0 = 2 * sum_m H0 + 1
              · have := (htop.2.2.1 hC).1; omega
              · have := htop.1; omega
            rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
            · set q := 3 * t
              have hd_eq : 3 * k1 = 2 * q + 0 := by omega
              have hPb : P_new L1 + q ≤ P_new L := by omega
              have h1 := hreach0 ((3 * k1, w + 2) :: GR)
              rw [hd_eq] at h0 h1
              rcases drain_iter ih q 0 (w + 2) m1 L1 hm1 hPb with hhalt |
                ⟨m', L', hm', _, _, _, hreach⟩
              · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
              · exact haltsFrom_of_stepStar h0
                  (haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus h1 (hreach GR))
                    (gstep_AM_sound hm' L' ((0, w + 2) :: GR)))
            · set q := 3 * t + 1
              have hd_eq : 3 * k1 = 2 * q + 1 := by omega
              have hPb : P_new L1 + q ≤ P_new L := by omega
              have h1 := hreach0 ((3 * k1, w + 2) :: GR)
              rw [hd_eq] at h0 h1
              rcases drain_iter ih q 1 (w + 2) m1 L1 hm1 hPb with hhalt |
                ⟨m', L', hm', _, _, hPle, hreach⟩
              · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
              · exact haltsFrom_of_stepStar h0
                  (haltsFrom_of_stepPlus
                    (stepPlus_trans (stepPlus_stepStar_stepPlus h1 (hreach GR))
                      (gstep_AM_sound hm' L' ((1, w + 2) :: GR)))
                    ((ih L' (Or.inl (by omega))).2 (w + 1) GR))
      · simp at hH_ne01
      · -- H = (0, m0' + 2) :: H'
        have hPG : 2 * sum_m H' + 2 < P_new L := by simp [sum_m] at hPL; omega
        have h0 : (cfgGen .MD L ((0, w + 2) :: GR)) [target_tm]⊢*
            cfgGen .MD ((0, m0' + 2) :: H') ((3 * k1, w + 2) :: GR) := by
          rw [hL_eq]; simpa using peel_01_star k1 ((0, m0' + 2) :: H') 0 (w + 2) GR
        rcases step_m2_prep ih m0' hPG with hhalt0 | ⟨m1, L1, hm1, hP1, _, hreach0⟩
        · exact haltsFrom_of_stepStar h0 (hhalt0 (3 * k1) (w + 2) GR)
        · rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
          · set q := 3 * t + 1
            have hd_eq : 3 * k1 + 3 = 2 * q + 1 := by omega
            have hPb : P_new L1 + q ≤ P_new L := by simp [sum_m] at hPL; omega
            have h1 := hreach0 (3 * k1) (w + 2) GR
            rw [hd_eq] at h1
            rcases drain_iter ih q 1 (w + 2) m1 L1 hm1 hPb with hhalt |
              ⟨m', L', hm', _, _, hPle, hreach⟩
            · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
            · exact haltsFrom_of_stepStar h0
                (haltsFrom_of_stepPlus
                  (stepPlus_trans (stepPlus_stepStar_stepPlus h1 (hreach GR))
                    (gstep_AM_sound hm' L' ((1, w + 2) :: GR)))
                  ((ih L' (Or.inl (by simp [sum_m] at hPL; omega))).2 (w + 1) GR))
          · set q := 3 * t + 3
            have hd_eq : 3 * k1 + 3 = 2 * q + 0 := by omega
            have hPb : P_new L1 + q ≤ P_new L := by simp [sum_m] at hPL; omega
            have h1 := hreach0 (3 * k1) (w + 2) GR
            rw [hd_eq] at h1
            rcases drain_iter ih q 0 (w + 2) m1 L1 hm1 hPb with hhalt |
              ⟨m', L', hm', _, _, _, hreach⟩
            · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus h1 (hhalt GR))
            · exact haltsFrom_of_stepStar h0
                (haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus h1 (hreach GR))
                  (gstep_AM_sound hm' L' ((0, w + 2) :: GR)))
    · -- H = (a0 + 1, m0) :: H'
      set H0 := (a0 + 1, m0) :: H'
      set L0 := (0, 0) :: p01 H0
      have hPL0 : P_new L0 ≤ 2 * (m0 + sum_m H') + 1 := P_new_p01_cons a0 m0 H'
      have h0 : (cfgGen .MD L ((0, w + 2) :: GR)) [target_tm]⊢* cfgGen .MD H0 ((3 * k1,
        w + 2) :: GR) := by
        rw [hL_eq]; simpa using peel_01_star k1 H0 0 (w + 2) GR
      rcases Nat.even_or_odd k1 with ⟨t, ht⟩ | ⟨t, ht⟩
      · set q := 3 * t - 1
        have hd_eq : 3 * k1 = 2 * q + 2 := by omega
        have hPb : P_new L0 + q ≤ P_new L := by simp [sum_m, H0] at hPL; omega
        have h1 : (cfgGen .MD H0 ((3 * k1, w + 2) :: GR)) [target_tm]⊢⁺
            cfgGen .MA (p01 H0) ((0, 0) :: (2 * q, w + 2) :: GR) := by
          rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 2, w + 2) :: GR)
        have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q, w + 2) :: GR)
        rcases drain_iter ih q 0 (w + 2) .MF L0 (Or.inr rfl) hPb with hhalt |
          ⟨m', L', hm', _, _, _, hreach⟩
        · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt GR))
        · exact haltsFrom_of_stepStar h0
            (haltsFrom_of_stepPlus (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
              (gstep_AM_sound hm' L' ((0, w + 2) :: GR)))
      · set q := 3 * t
        have hd_eq : 3 * k1 = (2 * q + 1) + 2 := by omega
        have hPb : P_new L0 + q ≤ P_new L := by simp [sum_m, H0] at hPL; omega
        have h1 : (cfgGen .MD H0 ((3 * k1, w + 2) :: GR)) [target_tm]⊢⁺
            cfgGen .MA (p01 H0) ((0, 0) :: (2 * q + 1, w + 2) :: GR) := by
          rw [hd_eq]; exact gstep_MD_sound H0 ((2 * q + 1 + 2, w + 2) :: GR)
        have h2 := gstep_MA_sound (p01 H0) ((0, 0) :: (2 * q + 1, w + 2) :: GR)
        rcases drain_iter ih q 1 (w + 2) .MF L0 (Or.inr rfl) hPb with hhalt |
          ⟨m', L', hm', _, _, hPle, hreach⟩
        · exact haltsFrom_of_stepStar h0 (haltsFrom_of_stepPlus (stepPlus_trans h1 h2) (hhalt GR))
        · exact haltsFrom_of_stepStar h0
            (haltsFrom_of_stepPlus
              (stepPlus_trans (stepPlus_stepStar_stepPlus (stepPlus_trans h1 h2) (hreach GR))
                (gstep_AM_sound hm' L' ((1, w + 2) :: GR)))
              ((ih L' (Or.inl (by simp [sum_m, H0] at hPL; omega))).2 (w + 1) GR))

private theorem exc2_wf_main (L : List (ℕ × ℕ)) : DrainSpec L ∧ W2Halts L := by
  induction L using exc2Lt_wf.induction with
  | h L ih =>
    have ih_core : ∀ L', Exc2Lt L' (stripPairs L) → DrainSpec L' ∧ W2Halts L' := by
      intro L' hlt
      exact ih L' (by simpa [Exc2Lt, P_new_stripPairs, ptsZ_stripPairs] using hlt)
    have hd_core : DrainSpec (stripPairs L) := drain00_core (stripPairs_spec L).2 ih_core
    have hw_core : W2Halts (stripPairs L) := w2Halts_core (stripPairs_spec L).2 ih_core
    exact ⟨drainSpec_of_core hd_core, w2Halts_of_core hd_core hw_core⟩

private theorem exc2_halts (gL GR : List (ℕ × ℕ)) :
    HaltsFrom (cfgGen .MD gL ((0, 2) :: GR)) :=
  (exc2_wf_main gL).2 0 GR

-- ============================================================================
-- 6. Excursion 1: Left-Top `b = 3` Closure (`exc1_closes`)
-- ============================================================================

private def ReachesStackOrHalts (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ cfg', (cfg [target_tm]⊢* cfg') ∧ IsInStackSystem cfg') ∨ HaltsFrom cfg

private theorem reachesStackOrHalts_self {cfg : Cfg (Fin 2) (Fin 6)} (h : IsInStackSystem cfg) :
    ReachesStackOrHalts cfg :=
  Or.inl ⟨cfg, ⟨0, rfl⟩, h⟩

private theorem reachesStackOrHalts_of_stepPlus {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : c1 [target_tm]⊢⁺ c2) (hr : ReachesStackOrHalts c2) : ReachesStackOrHalts c1 := by
  rcases hr with ⟨cfg', hs, hsys⟩ | hh
  · exact Or.inl ⟨cfg', stepStar_trans (stepPlus_stepStar h) hs, hsys⟩
  · exact Or.inr (haltsFrom_of_stepPlus h hh)

private theorem reachesPlus_of_stepPlus_reachesStackOrHalts {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : c1 [target_tm]⊢⁺ c2) (hr : ReachesStackOrHalts c2) :
    ∃ cfg', ReachesPlus target_tm c1 cfg' ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases hr with ⟨cfg', hs, hsys⟩ | ⟨cfg', hp, hnone⟩
  · exact ⟨cfg', stepPlus_stepStar_stepPlus h hs, Or.inl hsys⟩
  · exact ⟨cfg', stepPlus_trans h hp, Or.inr hnone⟩

private theorem reachesPlus_of_halts {c : Cfg (Fin 2) (Fin 6)} (h : HaltsFrom c) :
    ∃ cfg', ReachesPlus target_tm c cfg' ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hp, hnone⟩
  exact ⟨cfg', hp, Or.inr hnone⟩

private theorem reachesPlus_of_stepPlus_sys {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h : c1 [target_tm]⊢⁺ c2) (hsys : IsInStackSystem c2) :
    ∃ cfg', ReachesPlus target_tm c1 cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) :=
  ⟨c2, h, Or.inl hsys⟩

private def AllA1 (T : List (ℕ × ℕ)) : Prop := ∀ p ∈ T, p.1 ≤ 1

private theorem allA1_nil : AllA1 [] := fun _ h => nomatch h

private theorem allA1_cons {a b : ℕ} {T : List (ℕ × ℕ)} :
    AllA1 ((a, b) :: T) ↔ a ≤ 1 ∧ AllA1 T := by
  constructor
  · intro h
    exact ⟨h (a, b) (List.Mem.head _), fun p hp => h p (List.Mem.tail _ hp)⟩
  · rintro ⟨ha, hT⟩ p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ha
    · exact hT p hp'

private theorem allSep2_cons {d w : ℕ} {R : List (ℕ × ℕ)} :
    AllSep2 ((d, w) :: R) ↔ w ≤ 1 ∧ AllSep2 R := by
  constructor
  · intro h
    exact ⟨h (d, w) (List.Mem.head _), fun p hp => h p (List.Mem.tail _ hp)⟩
  · rintro ⟨hw, hR⟩ p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hw
    · exact hR p hp'

private theorem allSep3_cons {a b : ℕ} {G : List (ℕ × ℕ)} :
    AllSep3 ((a, b) :: G) ↔ b ≤ 2 ∧ AllSep3 G := by
  constructor
  · intro h
    exact ⟨h (a, b) (List.Mem.head _), fun p hp => h p (List.Mem.tail _ hp)⟩
  · rintro ⟨hb, hG⟩ p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hb
    · exact hG p hp'

private theorem allSep2_bump3 {R : List (ℕ × ℕ)} (hR : AllSep2 R) : AllSep2 (bump3 R) := by
  rcases R with _ | ⟨⟨d, w⟩, R'⟩
  · exact hR
  · rw [allSep2_cons] at hR
    simpa [bump3, bump, allSep2_cons] using hR

private theorem allSep2_replicate_00 (n : ℕ) {R : List (ℕ × ℕ)} (hR : AllSep2 R) :
    AllSep2 (List.replicate n (0, 0) ++ R) := by
  induction n with
  | zero => simpa using hR
  | succ n ih => rw [List.replicate_succ, List.cons_append, allSep2_cons]; exact ⟨by omega, ih⟩

private def Q1L : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: T => a + b + Q1L T

private def Q1R : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, w) :: R => d % 2 + w + Q1R R

private def Q1 (T R : List (ℕ × ℕ)) : ℕ := Q1L T + Q1R R

private theorem Q1R_replicate_00 (n : ℕ) (R : List (ℕ × ℕ)) :
    Q1R (List.replicate n (0, 0) ++ R) = Q1R R := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, Q1R, ih]

private theorem Q1R_bump3_le (R : List (ℕ × ℕ)) : Q1R (bump3 R) ≤ Q1R R + 1 := by
  rcases R with _ | ⟨⟨d, w⟩, R'⟩
  · simp [bump3, bump, Q1R]
  · simp only [bump3, bump, Q1R]; omega

private def ptsL : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | (0, b) :: T => ptsL T ++ List.replicate b (0, zerosL T, 0)
  | (_ + 1, b) :: T => ptsL T ++ List.replicate b (0, zerosL T, 0) ++ [(0, zerosL T + 1, 1)]

private theorem ptsL_length {T : List (ℕ × ℕ)} (hA : AllA1 T) : (ptsL T).length = Q1L T := by
  induction T with
  | nil => rfl
  | cons p T' ih =>
    rcases p with ⟨_ | a, b⟩
    · rw [allA1_cons] at hA
      simp [ptsL, Q1L, ih hA.2]; omega
    · rw [allA1_cons] at hA
      have ha : a = 0 := by omega
      subst ha
      simp [ptsL, Q1L, ih hA.2]; omega

private def pad (T R : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  ptsL T ++ List.replicate (Q1R R) (1, 0, 0)

private theorem pad_length {T R : List (ℕ × ℕ)} (hA : AllA1 T) : (pad T R).length = Q1 T R := by
  simp [pad, Q1, ptsL_length hA]

private def Lt3 (x y : ℕ × ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

private theorem lt3_wf : WellFounded Lt3 := by
  refine ⟨fun ⟨a, b, c⟩ => ?_⟩
  induction a using Nat.strongRecOn generalizing b c with
  | ind a iha =>
    induction b using Nat.strongRecOn generalizing c with
    | ind b ihb =>
      induction c using Nat.strongRecOn with
      | ind c ihc =>
        refine Acc.intro (a, b, c) fun ⟨a', b', c'⟩ h => ?_
        rcases h with ha | ⟨rfl, hb | ⟨rfl, hc⟩⟩
        · exact iha a' ha b' c'
        · exact ihb b' hb c'
        · exact ihc c' hc

private inductive LexLt3 : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Prop
  | lt {x y : ℕ × ℕ × ℕ} {xs ys : List (ℕ × ℕ × ℕ)} :
      Lt3 x y → xs.length = ys.length → LexLt3 (x :: xs) (y :: ys)
  | eq {x : ℕ × ℕ × ℕ} {xs ys : List (ℕ × ℕ × ℕ)} :
      LexLt3 xs ys → LexLt3 (x :: xs) (x :: ys)

private theorem lexLt3_len {xs ys : List (ℕ × ℕ × ℕ)} (h : LexLt3 xs ys) : xs.length = ys.length :=
  by
  induction h with
  | lt _ hl => simp [hl]
  | eq _ ih => simp [ih]

private theorem lexLt3_acc_of_len (n : ℕ) : ∀ xs : List (ℕ × ℕ × ℕ),
  xs.length = n → Acc LexLt3 xs := by
  induction n with
  | zero =>
    intro xs h
    cases xs with
    | nil => exact Acc.intro [] fun _ hlt => nomatch hlt
    | cons _ _ => simp at h
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      induction x using lt3_wf.induction generalizing xs with
      | h x ihx =>
        have hxs : Acc LexLt3 xs := ih xs h
        induction hxs with
        | intro xs _ ihxs =>
          refine Acc.intro (x :: xs) fun ys hlt => ?_
          cases hlt with
          | lt hxy hlen =>
            rename_i y ys'
            exact ihx y hxy ys' (by omega)
          | eq hlt' =>
            exact ihxs _ hlt' (by have := lexLt3_len hlt'; omega)

private theorem lexLt3_wf : WellFounded LexLt3 :=
  ⟨fun xs => lexLt3_acc_of_len xs.length xs rfl⟩

private theorem lexLt3_append_left (p : List (ℕ × ℕ × ℕ)) {xs ys : List (ℕ × ℕ × ℕ)}
    (h : LexLt3 xs ys) : LexLt3 (p ++ xs) (p ++ ys) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact LexLt3.eq ih

private def StrictPrefixLt (xs ys : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ p x y tx ty, xs = p ++ x :: tx ∧ ys = p ++ y :: ty ∧ Lt3 x y

private theorem strictPrefixLt_of_prefix {xs ys zs : List (ℕ × ℕ × ℕ)}
    (h : StrictPrefixLt xs ys) (hp : ys <+: zs) : StrictPrefixLt xs zs := by
  rcases h with ⟨p, x, y, tx, ty, rfl, rfl, hlt⟩
  rcases hp with ⟨s, rfl⟩
  exact ⟨p, x, y, tx, ty ++ s, rfl, by simp [List.append_assoc], hlt⟩

private theorem strictPrefixLt_append_left {xs ys : List (ℕ × ℕ × ℕ)} (s : List (ℕ × ℕ × ℕ))
    (h : StrictPrefixLt xs ys) : StrictPrefixLt (xs ++ s) ys := by
  rcases h with ⟨p, x, y, tx, ty, rfl, rfl, hlt⟩
  exact ⟨p, x, y, tx ++ s, ty, by simp [List.append_assoc], rfl, hlt⟩

private theorem lexLt3_pad_of_strictPrefixLt {T' R' T R : List (ℕ × ℕ)}
    (hA' : AllA1 T') (hA : AllA1 T)
    (hQ : Q1 T' R' = Q1 T R)
    (hsp : StrictPrefixLt (ptsL T') (ptsL T)) :
    LexLt3 (pad T' R') (pad T R) := by
  have h1 : StrictPrefixLt (pad T' R') (pad T R) :=
    strictPrefixLt_of_prefix (strictPrefixLt_append_left _ hsp) (List.prefix_append _ _)
  rcases h1 with ⟨p, x, y, tx, ty, h1, h2, hlt⟩
  have hlen : (pad T' R').length = (pad T R).length := by rw [pad_length hA', pad_length hA, hQ]
  rw [h1, h2] at hlen ⊢
  have htl : tx.length = ty.length := by simp at hlen; omega
  exact lexLt3_append_left p (LexLt3.lt hlt htl)

private def Exc1Lt (p1 p2 : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  Q1 p1.1 p1.2 < Q1 p2.1 p2.2 ∨
  (Q1 p1.1 p1.2 = Q1 p2.1 p2.2 ∧
    (LexLt3 (pad p1.1 p1.2) (pad p2.1 p2.2) ∨
      (pad p1.1 p1.2 = pad p2.1 p2.2 ∧ p1.2.length < p2.2.length)))

private theorem exc1Lt_wf : WellFounded Exc1Lt := by
  have hacc : ∀ q : ℕ, ∀ v : List (ℕ × ℕ × ℕ), ∀ rlen : ℕ,
      ∀ p : List (ℕ × ℕ) × List (ℕ × ℕ),
      Q1 p.1 p.2 = q → pad p.1 p.2 = v → p.2.length = rlen → Acc Exc1Lt p := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ihq =>
      intro v
      induction v using lexLt3_wf.induction with
      | h v ihv =>
        intro rlen
        induction rlen using Nat.strongRecOn with
        | ind rlen ihr =>
          intro p hq hv hr
          refine Acc.intro p fun p' hlt => ?_
          rcases hlt with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
          · exact ihq (Q1 p'.1 p'.2) (by omega) (pad p'.1 p'.2) p'.2.length p' rfl rfl rfl
          · exact ihv (pad p'.1 p'.2) (hv ▸ h2) p'.2.length p' (by omega) rfl rfl
          · exact ihr p'.2.length (by omega) p' (by omega) (by rw [h2, hv]) rfl
  exact ⟨fun p => hacc (Q1 p.1 p.2) (pad p.1 p.2) p.2.length p rfl rfl rfl⟩

private theorem reaches_of_push01_bot {GL_bot R : List (ℕ × ℕ)} {m : StackMode} (hm : IsAM m)
    (hB : AllSep3 GL_bot) (hR : AllSep2 R)
    (h_outer : ∀ GL_bot' : List (ℕ × ℕ), GL_bot'.length < GL_bot.length → AllSep3 GL_bot' →
      ∀ m' T R',
        IsAM m' → AllA1 T → AllSep2 R' → ReachesStackOrHalts (cfgGen m' (T ++ GL_bot') R')) :
    ReachesStackOrHalts (cfgGen m (push01 GL_bot) R) := by
  rcases GL_bot with _ | ⟨⟨_ | a, b⟩, B'⟩
  · exact reachesStackOrHalts_self (cfgGen_mem_system m (by
      simp only [push01, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩) hR)
  · rw [allSep3_cons] at hB
    by_cases hb2 : b ≤ 1
    · exact reachesStackOrHalts_self
        (cfgGen_mem_system m (by simp only [push01, allSep3_cons]; exact ⟨by omega, hB.2⟩) hR)
    · have hb : b = 2 := by omega
      subst hb
      have hA : AllA1 [(0, 3)] := by rw [allA1_cons]; exact ⟨by omega, allA1_nil⟩
      simpa [push01] using h_outer B' (by simp) hB.2 m [(0, 3)] R hm hA hR
  · rw [allSep3_cons] at hB
    exact reachesStackOrHalts_self
      (cfgGen_mem_system m (by simp only [push01, allSep3_cons]; exact ⟨by omega, hB.1, hB.2⟩) hR)

private theorem md_sweep_exc1 {GL_bot T_orig R_orig : List (ℕ × ℕ)}
    (hB : AllSep3 GL_bot) (hAo : AllA1 T_orig)
    (h_outer : ∀ GL_bot' : List (ℕ × ℕ), GL_bot'.length < GL_bot.length → AllSep3 GL_bot' →
      ∀ m' T R', IsAM m' → AllA1 T → AllSep2 R' → ReachesStackOrHalts (cfgGen m' (T ++ GL_bot') R'))
    (h_inner : ∀ T' R', AllA1 T' → AllSep2 R' → Exc1Lt (T', R') (T_orig, R_orig) →
      ∀ m', IsAM m' → ReachesStackOrHalts (cfgGen m' (T' ++ GL_bot) R')) :
    ∀ T R, T ≠ [] → AllA1 T → AllSep2 R →
      (Q1 T R < Q1 T_orig R_orig ∨ (Q1 T R = Q1 T_orig R_orig ∧ ptsL T <+: ptsL T_orig)) →
      ReachesStackOrHalts (cfgGen .MD (T ++ GL_bot) R) := by
  intro T
  induction T using (measure (fun (L : List (ℕ × ℕ)) => L.length)).wf.induction with
  | h T ihT =>
    intro R hTne hAT hR hinv
    have h_call_inner : ∀ (m' : StackMode) (T' R' : List (ℕ × ℕ)),
        IsAM m' → AllA1 T' → AllSep2 R' →
        (Q1 T' R' < Q1 T R ∨ (Q1 T' R' = Q1 T R ∧ StrictPrefixLt (ptsL T') (ptsL T))) →
        ReachesStackOrHalts (cfgGen m' (T' ++ GL_bot) R') := by
      intro m' T' R' hm' hAT' hR' hstep
      apply h_inner T' R' hAT' hR' _ m' hm'
      dsimp only [Exc1Lt]
      rcases hinv with hQlt | ⟨hQeq, hpref⟩
      · rcases hstep with h1 | ⟨h1, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases hstep with h1 | ⟨h1, hsp⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, Or.inl ?_⟩
          exact lexLt3_pad_of_strictPrefixLt hAT' hAo (by
            omega) (strictPrefixLt_of_prefix hsp hpref)
    rcases T with _ | ⟨⟨_ | a, m⟩, T'⟩
    · exact False.elim (hTne rfl)
    · -- a = 0: T = (0, m) :: T'
      rw [allA1_cons] at hAT
      rcases m with _ | m'
      · -- T = (0, 0) :: T'
        rcases T' with _ | ⟨⟨_ | a2, m2⟩, T''⟩
        · -- T = [(0, 0)], hits GL_bot!
          rcases GL_bot with _ | ⟨⟨_ | ab, mb⟩, B'⟩
          · have h1 := gstep_MD_sound [(0, 0)] R
            simp only [gstep, ones_D, push01] at h1
            exact reachesStackOrHalts_of_stepPlus h1
              (reachesStackOrHalts_self (cfgGen_mem_system .MA
                (by rw [allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
                (by rw [allSep2_cons]; exact ⟨by omega, hR⟩)))
          · rw [allSep3_cons] at hB
            have h1 := gstep_MD_sound ((0, 0) :: (0, mb) :: B') R
            simp only [gstep] at h1
            have hmb : mb = 0 ∨ mb = 1 ∨ mb = 2 := by omega
            rcases hmb with rfl | rfl | rfl
            · simp only [ones_D] at h1
              exact reachesStackOrHalts_of_stepPlus h1
                (reachesStackOrHalts_self (cfgGen_mem_system .MD hB.2
                  (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, by omega, hR⟩)))
            · simp only [ones_D] at h1
              have h_outer' : ∀ GL_bot' : List (ℕ × ℕ),
                GL_bot'.length < B'.length → AllSep3 GL_bot' →
                  ∀ m' T R', IsAM m' → AllA1 T → AllSep2 R' →
                    ReachesStackOrHalts (cfgGen m' (T ++ GL_bot') R') :=
                fun G hlen => h_outer G (by simp; omega)
              exact reachesStackOrHalts_of_stepPlus h1
                (reaches_of_push01_bot (Or.inl rfl) hB.2
                  (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, by omega, hR⟩) h_outer')
            · simp only [ones_D] at h1
              exact reachesStackOrHalts_of_stepPlus h1
                (reachesStackOrHalts_self (cfgGen_mem_system .MD hB.2
                  (by rw [allSep2_cons, allSep2_cons, allSep2_cons]; exact
                      ⟨by omega, by omega, by omega, hR⟩)))
          · rw [allSep3_cons] at hB
            have h1 := gstep_MD_sound ((0, 0) :: (ab + 1, mb) :: B') R
            simp only [gstep, ones_D] at h1
            rcases ab with _ | ab'
            · by_cases hmb : mb ≤ 1
              · exact reachesStackOrHalts_of_stepPlus h1
                  (reachesStackOrHalts_self (cfgGen_mem_system .MA
                    (by simp only [push01, allSep3_cons]; exact ⟨by omega, hB.2⟩)
                    (by rw [allSep2_cons]; exact ⟨by omega, hR⟩)))
              · have hmb2 : mb = 2 := by omega
                subst hmb2
                have hA : AllA1 [(0, 3)] := by rw [allA1_cons]; exact ⟨by omega, allA1_nil⟩
                have hcall := h_outer B' (by simp) hB.2 .MA [(0, 3)] ((0, 0) :: R)
                  (Or.inl rfl) hA (by rw [allSep2_cons]; exact ⟨by omega, hR⟩)
                exact reachesStackOrHalts_of_stepPlus h1 (by simpa [push01] using hcall)
            · exact reachesStackOrHalts_of_stepPlus h1
                (reachesStackOrHalts_self (cfgGen_mem_system .MA
                  (by simp only [push01, allSep3_cons]; exact ⟨by omega, hB.1, hB.2⟩)
                  (by rw [allSep2_cons]; exact ⟨by omega, hR⟩)))
        · -- T = (0, 0) :: (0, m2) :: T''
          rw [allA1_cons] at hAT
          rcases Nat.even_or_odd m2 with ⟨q, hq⟩ | ⟨q, hq⟩
          · -- m2 = 2*q
            have hm2 : m2 + 2 = 2 * (q + 1) := by omega
            have h1 := gstep_MD_sound ((0, 0) :: (0, m2) :: (T'' ++ GL_bot)) R
            simp only [gstep, hm2, ones_D_even] at h1
            rw [replicate_add_cons] at h1
            have hRnew : AllSep2 (List.replicate (q + 2) (0,
              0) ++ R) := allSep2_replicate_00 (q + 2) hR
            rcases T'' with _ | ⟨p, T'''⟩
            · exact reachesStackOrHalts_of_stepPlus h1
                (reachesStackOrHalts_self (cfgGen_mem_system .MD hB hRnew))
            · have hQ_le : Q1 (p :: T''') (List.replicate (q + 2) (0, 0) ++ R) ≤
                  Q1 ((0, 0) :: (0, m2) :: p :: T''') R := by
                simp only [Q1, Q1L, Q1R_replicate_00]; omega
              have hinv' : Q1 (p :: T''') (List.replicate (q + 2) (0, 0) ++ R) < Q1 T_orig R_orig ∨
                  (Q1 (p :: T''') (List.replicate (q + 2) (0, 0) ++ R) = Q1 T_orig R_orig ∧
                    ptsL (p :: T''') <+: ptsL T_orig) := by
                rcases hinv with hlt | ⟨heq, hpref⟩
                · exact Or.inl (by omega)
                · by_cases hlt2 : Q1 (p :: T''') (List.replicate (q + 2) (0,
                    0) ++ R) < Q1 T_orig R_orig
                  · exact Or.inl hlt2
                  · refine Or.inr ⟨by omega, ?_⟩
                    have hp1 : ptsL (p :: T''') <+: ptsL ((0, 0) :: (0, m2) :: p :: T''') := by
                      simp only [ptsL, List.replicate_zero, List.append_nil]
                      exact List.prefix_append _ _
                    exact hp1.trans hpref
              have hlen : (p :: T''').length < ((0, 0) :: (0, m2) :: p :: T''').length := by simp
              exact reachesStackOrHalts_of_stepPlus h1
                (ihT (p :: T''') hlen (List.replicate (q + 2) (0, 0) ++ R)
                  (List.cons_ne_nil _ _) hAT.2.2 hRnew hinv')
          · -- m2 = 2*q + 1
            have hm2 : m2 + 2 = 2 * (q + 1) + 1 := by omega
            have h1 := gstep_MD_sound ((0, 0) :: (0, m2) :: (T'' ++ GL_bot)) R
            simp only [gstep, hm2, ones_D_odd] at h1
            rw [replicate_add_cons] at h1
            have hRnew : AllSep2 (List.replicate (q + 2) (0,
              0) ++ R) := allSep2_replicate_00 (q + 2) hR
            rcases T'' with _ | ⟨⟨_ | a3, m3⟩, T'''⟩
            · exact reachesStackOrHalts_of_stepPlus h1
                (reaches_of_push01_bot (Or.inl rfl) hB hRnew h_outer)
            · -- T'' = (0, m3) :: T'''
              rw [allA1_cons] at hAT
              simp only [List.cons_append, push01] at h1
              have hA_out : AllA1 ((0, m3 + 1) :: T''') := by
                rw [allA1_cons]; exact ⟨by omega, hAT.2.2.2⟩
              refine reachesStackOrHalts_of_stepPlus h1
                (h_call_inner .MA ((0, m3 + 1) :: T''') (List.replicate (q + 2) (0, 0) ++ R)
                  (Or.inl rfl) hA_out hRnew ?_)
              by_cases hq0 : q = 0
              · subst hq0
                have hm2_1 : m2 = 1 := by omega
                subst hm2_1
                refine Or.inr ⟨by simp only [Q1, Q1L, Q1R_replicate_00]; omega, ?_⟩
                refine ⟨ptsL T''' ++ List.replicate m3 (0, zerosL T''', 0),
                  (0, zerosL T''', 0), (0, 1 + zerosL T''', 0), [], [], ?_, ?_,
                  Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩
                · simp [ptsL, List.replicate_succ', List.append_assoc]
                · simp [ptsL, zerosL, List.replicate_zero, List.append_nil, List.replicate_one,
                    List.append_assoc]
              · left; simp only [Q1, Q1L, Q1R_replicate_00]; omega
            · -- T'' = (a3 + 1, m3) :: T''' (a3 = 0)
              rw [allA1_cons] at hAT
              have ha3 : a3 = 0 := by omega
              subst ha3
              simp only [List.cons_append, push01] at h1
              have hA_out : AllA1 ((0, 0) :: (0, m3) :: T''') := by
                rw [allA1_cons, allA1_cons]; exact ⟨by omega, by omega, hAT.2.2.2⟩
              exact reachesStackOrHalts_of_stepPlus h1
                (h_call_inner .MA ((0, 0) :: (0, m3) :: T''') (List.replicate (q + 2) (0, 0) ++ R)
                  (Or.inl rfl) hA_out hRnew
                  (Or.inl (by simp only [Q1, Q1L, Q1R_replicate_00]; omega)))
        · -- T = (0, 0) :: (a2 + 1, m2) :: T'' (a2 = 0)
          rw [allA1_cons] at hAT
          have ha2 : a2 = 0 := by omega
          subst ha2
          have h1 := gstep_MD_sound ((0, 0) :: (1, m2) :: (T'' ++ GL_bot)) R
          simp only [gstep, ones_D, push01] at h1
          have hA_out : AllA1 ((0, m2 + 1) :: T'') := by rw [allA1_cons]; exact ⟨by omega, hAT.2.2⟩
          have hR_out : AllSep2 ((0, 0) :: R) := by rw [allSep2_cons]; exact ⟨by omega, hR⟩
          refine reachesStackOrHalts_of_stepPlus h1
            (h_call_inner .MA ((0, m2 + 1) :: T'') ((0, 0) :: R) (Or.inl rfl) hA_out hR_out (Or.inr
              ⟨?_, ?_⟩))
          · simp [Q1, Q1L, Q1R]; omega
          · refine ⟨ptsL T'' ++ List.replicate m2 (0, zerosL T'', 0),
              (0, zerosL T'', 0), (0, zerosL T'' + 1, 1), [], [], ?_, ?_,
              Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩
            · simp [ptsL, List.replicate_succ', List.append_assoc]
            · simp [ptsL, List.replicate_zero, List.append_nil, List.append_assoc]
      · -- T = (0, m' + 1) :: T'
        rcases Nat.even_or_odd m' with ⟨q, hq⟩ | ⟨q, hq⟩
        · -- m' = 2*q
          have hm' : m' = 2 * q := by omega
          subst hm'
          have h1 := gstep_MD_sound ((0, 2 * q + 1) :: (T' ++ GL_bot)) R
          simp only [gstep, ones_D_even] at h1
          have hRnew : AllSep2 (List.replicate q (0, 0) ++ bump3 R) :=
            allSep2_replicate_00 q (allSep2_bump3 hR)
          rcases T' with _ | ⟨p, T''⟩
          · exact reachesStackOrHalts_of_stepPlus h1
              (reachesStackOrHalts_self (cfgGen_mem_system .MD hB hRnew))
          · have hQb : Q1R (bump3 R) ≤ Q1R R + 1 := Q1R_bump3_le R
            have hQ_le : Q1 (p :: T'') (List.replicate q (0, 0) ++ bump3 R) ≤
                Q1 ((0, 2 * q + 1) :: p :: T'') R := by
              simp only [Q1, Q1L, Q1R_replicate_00]; omega
            have hinv' : Q1 (p :: T'') (List.replicate q (0, 0) ++ bump3 R) < Q1 T_orig R_orig ∨
                (Q1 (p :: T'') (List.replicate q (0, 0) ++ bump3 R) = Q1 T_orig R_orig ∧
                  ptsL (p :: T'') <+: ptsL T_orig) := by
              rcases hinv with hlt | ⟨heq, hpref⟩
              · exact Or.inl (by omega)
              · by_cases hlt2 : Q1 (p :: T'') (List.replicate q (0,
                  0) ++ bump3 R) < Q1 T_orig R_orig
                · exact Or.inl hlt2
                · refine Or.inr ⟨by omega, ?_⟩
                  have hp1 : ptsL (p :: T'') <+: ptsL ((0, 2 * q + 1) :: p :: T'') := by
                    simp only [ptsL]; exact List.prefix_append _ _
                  exact hp1.trans hpref
            have hlen : (p :: T'').length < ((0, 2 * q + 1) :: p :: T'').length := by simp
            exact reachesStackOrHalts_of_stepPlus h1
              (ihT (p :: T'') hlen (List.replicate q (0, 0) ++ bump3 R)
                (List.cons_ne_nil _ _) hAT.2 hRnew hinv')
        · -- m' = 2*q + 1
          subst hq
          have h1 := gstep_MD_sound ((0, 2 * q + 1 + 1) :: (T' ++ GL_bot)) R
          simp only [gstep, ones_D_odd] at h1
          have hRnew : AllSep2 (List.replicate q (0, 0) ++ bump3 R) :=
            allSep2_replicate_00 q (allSep2_bump3 hR)
          have hQb : Q1R (bump3 R) ≤ Q1R R + 1 := Q1R_bump3_le R
          rcases T' with _ | ⟨⟨_ | a2, m2⟩, T''⟩
          · exact reachesStackOrHalts_of_stepPlus h1
              (reaches_of_push01_bot (Or.inl rfl) hB hRnew h_outer)
          · -- T' = (0, m2) :: T''
            rw [allA1_cons] at hAT
            simp only [List.cons_append, push01] at h1
            have hA_out : AllA1 ((0, m2 + 1) :: T'') := by
              rw [allA1_cons]; exact ⟨by omega, hAT.2.2⟩
            refine reachesStackOrHalts_of_stepPlus h1
              (h_call_inner .MA ((0, m2 + 1) :: T'') (List.replicate q (0, 0) ++ bump3 R)
                (Or.inl rfl) hA_out hRnew ?_)
            by_cases hQlt : Q1 ((0, m2 + 1) :: T'') (List.replicate q (0, 0) ++ bump3 R) <
                Q1 ((0, 2 * q + 1 + 1) :: (0, m2) :: T'') R
            · exact Or.inl hQlt
            · have hQeq : Q1 ((0, m2 + 1) :: T'') (List.replicate q (0, 0) ++ bump3 R) =
                  Q1 ((0, 2 * q + 1 + 1) :: (0, m2) :: T'') R := by
                simp only [Q1, Q1L, Q1R_replicate_00] at hQlt ⊢; omega
              have hq0 : q = 0 := by simp only [Q1, Q1L, Q1R_replicate_00] at hQeq; omega
              subst hq0
              refine Or.inr ⟨hQeq, ?_⟩
              refine ⟨ptsL T'' ++ List.replicate m2 (0, zerosL T'', 0),
                (0, zerosL T'', 0), (0, 1 + zerosL T'', 0), [], [(0, 1 + zerosL T'', 0)], ?_, ?_,
                Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩
              · simp [ptsL, List.replicate_succ', List.append_assoc]
              · simp [ptsL, zerosL, List.replicate_succ, List.append_assoc]
          · -- T' = (a2 + 1, m2) :: T'' (a2 = 0)
            rw [allA1_cons] at hAT
            have ha2 : a2 = 0 := by omega
            subst ha2
            simp only [List.cons_append, push01] at h1
            have hA_out : AllA1 ((0, 0) :: (0, m2) :: T'') := by
              rw [allA1_cons, allA1_cons]; exact ⟨by omega, by omega, hAT.2.2⟩
            exact reachesStackOrHalts_of_stepPlus h1
              (h_call_inner .MA ((0, 0) :: (0, m2) :: T'') (List.replicate q (0, 0) ++ bump3 R)
                (Or.inl rfl) hA_out hRnew
                (Or.inl (by simp only [Q1, Q1L, Q1R_replicate_00]; omega)))
    · -- a ≥ 1: T = (1, m) :: T'
      rw [allA1_cons] at hAT
      have ha0 : a = 0 := by omega
      subst ha0
      have hsp_m1 : StrictPrefixLt (ptsL ((0, m + 1) :: T')) (ptsL ((1, m) :: T')) := by
        refine ⟨ptsL T' ++ List.replicate m (0, zerosL T', 0),
          (0, zerosL T', 0), (0, zerosL T' + 1, 1), [], [], ?_, ?_,
          Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩
        · simp [ptsL, List.replicate_succ', List.append_assoc]
        · simp [ptsL, List.append_assoc]
      have hA_m1 : AllA1 ((0, m + 1) :: T') := by rw [allA1_cons]; exact ⟨by omega, hAT.2⟩
      rcases R with _ | ⟨⟨_ | _ | d, w⟩, R'⟩
      · have h1 := gstep_MD_sound ((1, m) :: (T' ++ GL_bot)) []
        simp only [gstep, p01] at h1
        exact reachesStackOrHalts_of_stepPlus h1
          (h_call_inner .MA ((0, m + 1) :: T') [(0, 0)] (Or.inl rfl) hA_m1
            (by rw [allSep2_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
            (Or.inr ⟨by simp [Q1, Q1L, Q1R]; omega, hsp_m1⟩))
      · rw [allSep2_cons] at hR
        rcases w with _ | _ | w'
        · -- R = (0, 0) :: R'
          have h1 := gstep_MD_sound ((1, m) :: (T' ++ GL_bot)) ((0, 0) :: R')
          simp only [gstep, pa1] at h1
          have hA_out : AllA1 ((0, 1) :: (0, m) :: T') := by
            rw [allA1_cons, allA1_cons]; exact ⟨by omega, by omega, hAT.2⟩
          refine reachesStackOrHalts_of_stepPlus h1
            (h_call_inner .MF ((0, 1) :: (0, m) :: T') R' (Or.inr rfl) hA_out hR.2 (Or.inr
              ⟨?_, ?_⟩))
          · simp [Q1, Q1L, Q1R]; omega
          · refine ⟨ptsL T' ++ List.replicate m (0, zerosL T', 0),
              (0, zerosL T' + 1, 0), (0, zerosL T' + 1, 1), [], [], ?_, ?_,
              Or.inr ⟨rfl, Or.inr ⟨rfl, by dsimp; omega⟩⟩⟩
            · simp [ptsL, zerosL, List.replicate_one, List.append_assoc, Nat.add_comm]
            · simp [ptsL, List.append_assoc]
        · -- R = (0, 1) :: R'
          have h1 := gstep_MD_sound ((1, m) :: (T' ++ GL_bot)) ((0, 1) :: R')
          simp only [gstep, pa1] at h1
          have hA_out : AllA1 ((1, 1) :: (0, m) :: T') := by
            rw [allA1_cons, allA1_cons]; exact ⟨by omega, by omega, hAT.2⟩
          refine reachesStackOrHalts_of_stepPlus h1
            (h_call_inner .MA ((1, 1) :: (0, m) :: T') R' (Or.inl rfl) hA_out hR.2 (Or.inr
              ⟨?_, ?_⟩))
          · simp [Q1, Q1L, Q1R]; omega
          · refine ⟨ptsL T' ++ List.replicate m (0, zerosL T', 0),
              (0, zerosL T' + 1, 0), (0, zerosL T' + 1, 1), [(0, zerosL T' + 1 + 1, 1)], [], ?_, ?_,
              Or.inr ⟨rfl, Or.inr ⟨rfl, by dsimp; omega⟩⟩⟩
            · simp [ptsL, zerosL, List.replicate_one, List.append_assoc, Nat.add_comm]
            · simp [ptsL, List.append_assoc]
        · omega
      · rw [allSep2_cons] at hR
        rcases w with _ | _ | w'
        · -- R = (1, 0) :: R'
          have h1 := gstep_MD_sound ((1, m) :: (T' ++ GL_bot)) ((1, 0) :: R')
          simp only [gstep, p01] at h1
          exact reachesStackOrHalts_of_stepPlus h1
            (h_call_inner .MA ((0, m + 1) :: T') ((0, 1) :: R') (Or.inl rfl) hA_m1
              (by rw [allSep2_cons]; exact ⟨by omega, hR.2⟩)
              (Or.inr ⟨by simp [Q1, Q1L, Q1R]; omega, hsp_m1⟩))
        · -- R = (1, 1) :: R' -> HALTS in 2 steps!
          have h1 := gstep_MD_sound ((1, m) :: (T' ++ GL_bot)) ((1, 1) :: R')
          simp only [gstep, p01] at h1
          have h2 := gstep_MA_sound ((0, m + 1) :: (T' ++ GL_bot)) ((0, 2) :: R')
          simp only [gstep, gstep_AM] at h2
          exact Or.inr (haltsFrom_of_stepPlus h1 h2)
        · omega
      · -- R = (d + 2, w) :: R'
        rw [allSep2_cons] at hR
        have h1 := gstep_MD_sound ((1, m) :: (T' ++ GL_bot)) ((d + 2, w) :: R')
        simp only [gstep, p01] at h1
        exact reachesStackOrHalts_of_stepPlus h1
          (h_call_inner .MA ((0, m + 1) :: T') ((0, 0) :: (d, w) :: R') (Or.inl rfl) hA_m1
            (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, hR.1, hR.2⟩)
            (Or.inr ⟨by simp [Q1, Q1L, Q1R]; omega, hsp_m1⟩))

private theorem exc1_closes (GL_bot : List (ℕ × ℕ)) :
    AllSep3 GL_bot →
    ∀ m T R, IsAM m → AllA1 T → AllSep2 R →
      ReachesStackOrHalts (cfgGen m (T ++ GL_bot) R) := by
  induction GL_bot using (measure (fun (L : List (ℕ × ℕ)) => L.length)).wf.induction with
  | h GL_bot h_outer =>
    intro hB m T R hm hAT hR
    have h_inner_all : ∀ p : List (ℕ × ℕ) × List (ℕ × ℕ),
        AllA1 p.1 → AllSep2 p.2 → ∀ m', IsAM m' →
          ReachesStackOrHalts (cfgGen m' (p.1 ++ GL_bot) p.2) := by
      intro p
      induction p using exc1Lt_wf.induction with
      | h p ih =>
        rcases p with ⟨T, R⟩
        intro hAT hR m' hm'
        rcases T with _ | ⟨p0, T'⟩
        · exact reachesStackOrHalts_self (cfgGen_mem_system m' hB hR)
        · set Tfull := p0 :: T'
          have hTne : Tfull ≠ [] := List.cons_ne_nil _ _
          have h_inner : ∀ T1 R1, AllA1 T1 → AllSep2 R1 → Exc1Lt (T1, R1) (Tfull, R) →
              ∀ m1, IsAM m1 → ReachesStackOrHalts (cfgGen m1 (T1 ++ GL_bot) R1) :=
            fun T1 R1 hA1 hR1 hlt m1 hm1 => ih (T1, R1) hlt hA1 hR1 m1 hm1
          rcases R with _ | ⟨⟨_ | _ | d, w⟩, R'⟩
          · -- R = []
            have h1 := gstep_AM_sound hm' (Tfull ++ GL_bot) []
            simp only [gstep_AM] at h1
            exact reachesStackOrHalts_of_stepPlus h1
              (md_sweep_exc1 hB hAT h_outer h_inner Tfull [(0, 0)] hTne hAT
                (by rw [allSep2_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
                (Or.inr ⟨by simp [Q1, Q1R], List.prefix_refl _⟩))
          · rw [allSep2_cons] at hR
            rcases w with _ | _ | w'
            · -- R = (0, 0) :: R'
              have h1 := gstep_AM_sound hm' (Tfull ++ GL_bot) ((0, 0) :: R')
              simp only [gstep_AM] at h1
              have hA' : AllA1 ((0, 0) :: Tfull) := by rw [allA1_cons]; exact ⟨by omega, hAT⟩
              have hlt : Exc1Lt ((0, 0) :: Tfull, R') (Tfull, (0, 0) :: R') := by
                refine Or.inr ⟨by simp [Q1, Q1L, Q1R], Or.inr ⟨?_, by simp⟩⟩
                simp [pad, ptsL, Q1R]
              exact reachesStackOrHalts_of_stepPlus h1
                (ih ((0, 0) :: Tfull, R') hlt hA' hR.2 .MF (Or.inr rfl))
            · -- R = (0, 1) :: R'
              have h1 := gstep_AM_sound hm' (Tfull ++ GL_bot) ((0, 1) :: R')
              simp only [gstep_AM] at h1
              have hA' : AllA1 ((1, 0) :: Tfull) := by rw [allA1_cons]; exact ⟨by omega, hAT⟩
              have hlt : Exc1Lt ((1, 0) :: Tfull, R') (Tfull, (0, 1) :: R') := by
                refine Or.inr ⟨by simp [Q1, Q1L, Q1R]; omega, Or.inl ?_⟩
                simp only [pad, ptsL, List.replicate_zero, List.append_nil, Q1R, Nat.zero_mod,
                  Nat.zero_add,
                    List.append_assoc, List.singleton_append]
                rw [show 1 + Q1R R' = Q1R R' + 1 by omega, List.replicate_succ]
                exact lexLt3_append_left (ptsL Tfull) (LexLt3.lt (Or.inl (by omega)) rfl)
              exact reachesStackOrHalts_of_stepPlus h1
                (ih ((1, 0) :: Tfull, R') hlt hA' hR.2 .MA (Or.inl rfl))
            · omega
          · rw [allSep2_cons] at hR
            rcases w with _ | _ | w'
            · -- R = (1, 0) :: R'
              have h1 := gstep_AM_sound hm' (Tfull ++ GL_bot) ((1, 0) :: R')
              simp only [gstep_AM] at h1
              exact reachesStackOrHalts_of_stepPlus h1
                (md_sweep_exc1 hB hAT h_outer h_inner Tfull ((0, 1) :: R') hTne hAT
                  (by rw [allSep2_cons]; exact ⟨by omega, hR.2⟩)
                  (Or.inr ⟨by simp [Q1, Q1R], List.prefix_refl _⟩))
            · -- R = (1, 1) :: R' -> exc2_halts!
              have h1 := gstep_AM_sound hm' (Tfull ++ GL_bot) ((1, 1) :: R')
              simp only [gstep_AM] at h1
              exact Or.inr (haltsFrom_of_stepPlus h1 (exc2_halts (Tfull ++ GL_bot) R'))
            · omega
          · -- R = (d + 2, w) :: R'
            rw [allSep2_cons] at hR
            have h1 := gstep_AM_sound hm' (Tfull ++ GL_bot) ((d + 2, w) :: R')
            simp only [gstep_AM] at h1
            exact reachesStackOrHalts_of_stepPlus h1
              (md_sweep_exc1 hB hAT h_outer h_inner Tfull ((0, 0) :: (d, w) :: R') hTne hAT
                (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, hR.1, hR.2⟩)
                (Or.inr ⟨by simp [Q1, Q1R]; omega, List.prefix_refl _⟩))
    exact h_inner_all (T, R) hAT hR m hm

-- ============================================================================
-- 7. Stack System Closure (`stack_system_closed`) & Main Theorem
-- ============================================================================

private theorem push01_reachesStackOrHalts {gL GR : List (ℕ × ℕ)} (hL : AllSep3 gL) (hR : AllSep2
  GR) :
    ReachesStackOrHalts (cfgGen .MA (push01 gL) GR) := by
  rcases gL with _ | ⟨⟨_ | a, b⟩, G'⟩
  · exact reachesStackOrHalts_self (cfgGen_mem_system .MA
      (by simp only [push01, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩) hR)
  · rw [allSep3_cons] at hL
    by_cases hb : b ≤ 1
    · exact reachesStackOrHalts_self (cfgGen_mem_system .MA
        (by simp only [push01, allSep3_cons]; exact ⟨by omega, hL.2⟩) hR)
    · have hb2 : b = 2 := by omega
      subst hb2
      have hA : AllA1 [(0, 3)] := by rw [allA1_cons]; exact ⟨by omega, allA1_nil⟩
      simpa [push01] using exc1_closes G' hL.2 .MA [(0, 3)] GR (Or.inl rfl) hA hR
  · rw [allSep3_cons] at hL
    exact reachesStackOrHalts_self (cfgGen_mem_system .MA
      (by simp only [push01, allSep3_cons]; exact ⟨by omega, hL.1, hL.2⟩) hR)

private theorem p01_cons_reachesStackOrHalts {a b : ℕ} {G' GR : List (ℕ × ℕ)}
    (hb : b ≤ 2) (hG' : AllSep3 G') (hR : AllSep2 GR) :
    ReachesStackOrHalts (cfgGen .MA (p01 ((a + 1, b) :: G')) GR) := by
  rcases a with _ | a'
  · by_cases hb1 : b ≤ 1
    · exact reachesStackOrHalts_self (cfgGen_mem_system .MA
        (by simp only [p01, allSep3_cons]; exact ⟨by omega, hG'⟩) hR)
    · have hb2 : b = 2 := by omega
      subst hb2
      have hA : AllA1 [(0, 3)] := by rw [allA1_cons]; exact ⟨by omega, allA1_nil⟩
      simpa [p01] using exc1_closes G' hG' .MA [(0, 3)] GR (Or.inl rfl) hA hR
  · exact reachesStackOrHalts_self (cfgGen_mem_system .MA
      (by simp only [p01, allSep3_cons]; exact ⟨by omega, hb, hG'⟩) hR)

private theorem stack_AM_closed {m : StackMode} (hm : IsAM m) {gL GR : List (ℕ × ℕ)}
    (hL : AllSep3 gL) (hR : AllSep2 GR) :
    ∃ cfg', ReachesPlus target_tm (cfgGen m gL GR) cfg' ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
  · exact reachesPlus_of_stepPlus_sys (gstep_AM_sound hm gL [])
      (cfgGen_mem_system .MD hL (by rw [allSep2_cons]; exact ⟨by omega, fun _ h => nomatch h⟩))
  · rw [allSep2_cons] at hR
    rcases w with _ | _ | w'
    · exact reachesPlus_of_stepPlus_sys (gstep_AM_sound hm gL ((0, 0) :: GR'))
        (cfgGen_mem_system .MF (by rw [allSep3_cons]; exact ⟨by omega, hL⟩) hR.2)
    · exact reachesPlus_of_stepPlus_sys (gstep_AM_sound hm gL ((0, 1) :: GR'))
        (cfgGen_mem_system .MA (by rw [allSep3_cons]; exact ⟨by omega, hL⟩) hR.2)
    · omega
  · rw [allSep2_cons] at hR
    rcases w with _ | _ | w'
    · exact reachesPlus_of_stepPlus_sys (gstep_AM_sound hm gL ((1, 0) :: GR'))
        (cfgGen_mem_system .MD hL (by rw [allSep2_cons]; exact ⟨by omega, hR.2⟩))
    · exact reachesPlus_of_halts
        (haltsFrom_of_stepPlus (gstep_AM_sound hm gL ((1, 1) :: GR')) (exc2_halts gL GR'))
    · omega
  · rw [allSep2_cons] at hR
    exact reachesPlus_of_stepPlus_sys (gstep_AM_sound hm gL ((d + 2, w) :: GR'))
      (cfgGen_mem_system .MD hL (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, hR.1, hR.2⟩))

private theorem stack_system_closed :
    ∀ cfg, IsInStackSystem cfg →
      ∃ cfg', ReachesPlus target_tm cfg cfg' ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rintro cfg ⟨m, L, R, rfl⟩
  rw [evalStackCfg_eq_cfgGen]
  set gL := normL L
  set GR := normR R
  have hL : AllSep3 gL := allSep3_normL L
  have hR : AllSep2 GR := allSep2_normR R
  cases m with
  | MA => exact stack_AM_closed (Or.inl rfl) hL hR
  | MF => exact stack_AM_closed (Or.inr rfl) hL hR
  | MD =>
    rcases gL with _ | ⟨⟨_ | a, b⟩, gL'⟩
    · -- gL = []
      rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
      · exact reachesPlus_of_stepPlus_sys (gstep_MD_sound [] [])
          (cfgGen_mem_system .MA
            (by simp only [p01, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
            (by rw [allSep2_cons]; exact ⟨by omega, fun _ h => nomatch h⟩))
      · rw [allSep2_cons] at hR
        rcases w with _ | _ | w'
        · exact reachesPlus_of_stepPlus_sys (gstep_MD_sound [] ((0, 0) :: GR'))
            (cfgGen_mem_system .MF
              (by simp only [pa1, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩) hR.2)
        · exact reachesPlus_of_stepPlus_sys (gstep_MD_sound [] ((0, 1) :: GR'))
            (cfgGen_mem_system .MA
              (by simp only [pa1, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩) hR.2)
        · omega
      · rw [allSep2_cons] at hR
        rcases w with _ | _ | w'
        · exact reachesPlus_of_stepPlus_sys (gstep_MD_sound [] ((1, 0) :: GR'))
            (cfgGen_mem_system .MA
              (by simp only [p01, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
              (by rw [allSep2_cons]; exact ⟨by omega, hR.2⟩))
        · exact reachesPlus_of_halts
            (haltsFrom_of_stepPlus (gstep_MD_sound [] ((1, 1) :: GR'))
              (gstep_MA_sound (p01 []) ((0, 2) :: GR')))
        · omega
      · rw [allSep2_cons] at hR
        exact reachesPlus_of_stepPlus_sys (gstep_MD_sound [] ((d + 2, w) :: GR'))
          (cfgGen_mem_system .MA
            (by simp only [p01, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
            (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, hR.1, hR.2⟩))
    · -- gL = (0, b) :: gL' (b ≤ 2)
      rw [allSep3_cons] at hL
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl
      · -- gL = (0, 0) :: gL'
        rcases gL' with _ | ⟨⟨_ | a2, b2⟩, gL''⟩
        · have h1 := gstep_MD_sound [(0, 0)] GR
          simp only [gstep, ones_D] at h1
          exact reachesPlus_of_stepPlus_sys h1
            (cfgGen_mem_system .MA
              (by simp only [push01, allSep3_cons]; exact ⟨by omega, fun _ h => nomatch h⟩)
              (by rw [allSep2_cons]; exact ⟨by omega, hR⟩))
        · rw [allSep3_cons] at hL
          have hb2 : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 := by omega
          have h1 := gstep_MD_sound ((0, 0) :: (0, b2) :: gL'') GR
          simp only [gstep] at h1
          rcases hb2 with rfl | rfl | rfl
          · simp only [ones_D] at h1
            exact reachesPlus_of_stepPlus_sys h1
              (cfgGen_mem_system .MD hL.2.2
                (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, by omega, hR⟩))
          · simp only [ones_D] at h1
            exact reachesPlus_of_stepPlus_reachesStackOrHalts h1
              (push01_reachesStackOrHalts hL.2.2
                (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, by omega, hR⟩))
          · simp only [ones_D] at h1
            exact reachesPlus_of_stepPlus_sys h1
              (cfgGen_mem_system .MD hL.2.2
                (by rw [allSep2_cons, allSep2_cons, allSep2_cons]; exact
                    ⟨by omega, by omega, by omega, hR⟩))
        · rw [allSep3_cons] at hL
          have h1 := gstep_MD_sound ((0, 0) :: (a2 + 1, b2) :: gL'') GR
          simp only [gstep, ones_D] at h1
          exact reachesPlus_of_stepPlus_reachesStackOrHalts h1
            (push01_reachesStackOrHalts (by rw [allSep3_cons]; exact hL.2)
              (by rw [allSep2_cons]; exact ⟨by omega, hR⟩))
      · -- gL = (0, 1) :: gL'
        have h1 := gstep_MD_sound ((0, 1) :: gL') GR
        simp only [gstep, ones_D] at h1
        exact reachesPlus_of_stepPlus_sys h1 (cfgGen_mem_system .MD hL.2 (allSep2_bump3 hR))
      · -- gL = (0, 2) :: gL'
        have h1 := gstep_MD_sound ((0, 2) :: gL') GR
        simp only [gstep, ones_D] at h1
        exact reachesPlus_of_stepPlus_reachesStackOrHalts h1
          (push01_reachesStackOrHalts hL.2 (allSep2_bump3 hR))
    · -- gL = (a + 1, b) :: gL' (b ≤ 2)
      rw [allSep3_cons] at hL
      rcases GR with _ | ⟨⟨_ | _ | d, w⟩, GR'⟩
      · exact reachesPlus_of_stepPlus_reachesStackOrHalts (gstep_MD_sound ((a + 1, b) :: gL') [])
          (p01_cons_reachesStackOrHalts hL.1 hL.2
            (by rw [allSep2_cons]; exact ⟨by omega, fun _ h => nomatch h⟩))
      · rw [allSep2_cons] at hR
        rcases w with _ | _ | w'
        · exact reachesPlus_of_stepPlus_sys (gstep_MD_sound ((a + 1, b) :: gL') ((0, 0) :: GR'))
            (cfgGen_mem_system .MF (by
              simp only [pa1, allSep3_cons]; exact ⟨by omega, hL.1, hL.2⟩) hR.2)
        · exact reachesPlus_of_stepPlus_sys (gstep_MD_sound ((a + 1, b) :: gL') ((0, 1) :: GR'))
            (cfgGen_mem_system .MA (by
              simp only [pa1, allSep3_cons]; exact ⟨by omega, hL.1, hL.2⟩) hR.2)
        · omega
      · rw [allSep2_cons] at hR
        rcases w with _ | _ | w'
        · exact reachesPlus_of_stepPlus_reachesStackOrHalts (gstep_MD_sound ((a + 1, b) :: gL') ((1,
            0) :: GR'))
            (p01_cons_reachesStackOrHalts hL.1 hL.2 (by rw [allSep2_cons]; exact ⟨by omega, hR.2⟩))
        · exact reachesPlus_of_halts
            (haltsFrom_of_stepPlus (gstep_MD_sound ((a + 1, b) :: gL') ((1, 1) :: GR'))
              (gstep_MA_sound (p01 ((a + 1, b) :: gL')) ((0, 2) :: GR')))
        · omega
      · rw [allSep2_cons] at hR
        exact reachesPlus_of_stepPlus_reachesStackOrHalts (gstep_MD_sound ((a + 1,
          b) :: gL') ((d + 2, w) :: GR'))
          (p01_cons_reachesStackOrHalts hL.1 hL.2
            (by rw [allSep2_cons, allSep2_cons]; exact ⟨by omega, hR.1, hR.2⟩))

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 0, 1, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl,
    audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA
