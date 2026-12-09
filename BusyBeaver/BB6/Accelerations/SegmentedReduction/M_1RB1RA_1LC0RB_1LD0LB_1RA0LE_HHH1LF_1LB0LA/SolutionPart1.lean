/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.SolutionPart0

/-!
# Blank-Tape Initial Reachability (`SolutionPart1`) for `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`

Self-contained cost-free `C`-hub + `drain_4` stepper importing `SolutionPart0`, proving:
- `s₀ : SegState := (.odd, 186, sideToBits initTail225)` (`a = 373`, `tail.length = 65`,
  `tailWeight = 73`, `73 + 100 = 173 ≤ 373`)
- `valid_s₀ : ValidSeg s₀`
- `init_reaches_segmented_system_tm : (init []) [tm]⊢⁺ evalCfg s₀`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA

open BusyBeaver

/-! ### 1. Cost-Free `C`-Hub RLE Stepper (`stepInit`) -/

inductive InitTok : Type
  | b0 | b1
  deriving DecidableEq

def initTokWord : InitTok → List (Fin 2)
  | .b0 => [0]
  | .b1 => [1]

def initTokBit : InitTok → Fin 2
  | .b0 => 0
  | .b1 => 1

inductive InitSide : Type
  | nil : InitSide
  | cons : InitTok → ℕ → InitSide → InitSide
  deriving DecidableEq

abbrev InitRaw : Type := Bool × InitSide × InitSide

def initBitOf : Bool → Fin 2
  | false => 0
  | true => 1

def encInitSide : InitSide → zB
  | .nil => default
  | .cons t k rest => ((initTokWord t) ^ (k + 1)) +> encInitSide rest

def sideToBits : InitSide → List (Fin 2)
  | .nil => []
  | .cons t k rest => List.replicate (k + 1) (initTokBit t) ++ sideToBits rest

def mkInitCfg (q : Fin 6) (h : Fin 2) (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, l, r⟩⟩

def encInitRaw (s : InitRaw) : Cfg (Fin 2) (Fin 6) :=
  mkInitCfg 2 (initBitOf s.1) (encInitSide s.2.1) (encInitSide s.2.2)

def initPushB0 (k : ℕ) : InitSide → InitSide
  | .nil => .nil
  | .cons .b0 k0 rest => .cons .b0 (k + 1 + k0) rest
  | s => .cons .b0 k s

def initPushB1 (k : ℕ) : InitSide → InitSide
  | .nil => .cons .b1 k .nil
  | .cons .b1 k0 rest => .cons .b1 (k + 1 + k0) rest
  | s => .cons .b1 k s

def initPopSide : InitSide → Bool × InitSide
  | .nil => (false, .nil)
  | .cons .b0 0 rest => (false, rest)
  | .cons .b0 (k + 1) rest => (false, .cons .b0 k rest)
  | .cons .b1 0 rest => (true, rest)
  | .cons .b1 (k + 1) rest => (true, .cons .b1 k rest)

def initStripA (l : InitSide) : InitSide → ℕ × InitSide × InitSide
  | .cons .b1 k rest =>
    let sub := initStripA (initPushB1 k l) rest
    (k + 1 + sub.1, sub.2.1, sub.2.2)
  | .nil => (0, l, .nil)
  | .cons .b0 0 rest => (0, l, rest)
  | .cons .b0 (k + 1) rest => (0, l, .cons .b0 k rest)

def initStripB (l : InitSide) : InitSide → ℕ × InitSide × InitSide
  | .cons .b1 k rest =>
    let sub := initStripB (initPushB0 k l) rest
    (k + 1 + sub.1, sub.2.1, sub.2.2)
  | .nil => (0, l, .nil)
  | .cons .b0 0 rest => (0, l, rest)
  | .cons .b0 (k + 1) rest => (0, l, .cons .b0 k rest)

def splitInitL (l r : InitSide) : InitSide × InitSide :=
  match l with
  | .cons .b1 (m0 + 3) rest =>
    let q := m0 / 2 + 1
    let rem := m0 % 2
    (InitSide.cons .b1 (1 + rem) rest, initPushB1 (2 * q - 1) r)
  | _ => (l, r)

def stepInitCHub (h : Bool) (l r : InitSide) : Option InitRaw :=
  if h then
    let p1 := initPopSide l
    if p1.1 then
      some (false, p1.2, initPushB1 0 r)
    else
      let p2 := initPopSide p1.2
      some (p2.1, p2.2, initPushB1 0 (initPushB0 0 r))
  else
    let (l0, r0) := splitInitL l r
    let p1 := initPopSide l0
    if !p1.1 then
      let sA := initStripA (initPushB1 1 p1.2) r0
      let sB := initStripB (initPushB1 0 sA.2.1) sA.2.2
      let ph := initPopSide sB.2.1
      some (ph.1, ph.2, initPushB1 0 sB.2.2)
    else
      let p2 := initPopSide p1.2
      if !p2.1 then
        none
      else
        let p3 := initPopSide p2.2
        let p4 := initPopSide p3.2
        if !p3.1 then
          if !p4.1 then
            let p5 := initPopSide p4.2
            some (p5.1, p5.2, initPushB1 2 (initPushB0 0 (initPushB1 0 r0)))
          else
            some (false, initPushB0 1 p4.2, initPushB1 1 r0)
        else if !p4.1 then
          some (true, p4.2, initPushB1 1 (initPushB0 0 (initPushB1 0 r0)))
        else
          some (false, initPushB1 1 p4.2, initPushB1 1 r0)

def stepInit (s : InitRaw) : Option InitRaw :=
  match s with
  | (false, .cons .b1 a0 (.cons .b0 b0 rest), .cons .b1 rk .nil) =>
    if rk == 1 && decide (4 ≤ a0) && a0 % 2 == 0 && decide (4 ≤ b0) then
      let a := a0 + 1
      let b := b0 + 1
      let k := (b - 1) / 4
      let brem := b - 4 * k
      some (false, .cons .b1 (a + 6 * k - 1) (.cons .b0 (brem - 1) rest), .cons .b1 1 .nil)
    else
      stepInitCHub false (.cons .b1 a0 (.cons .b0 b0 rest)) (.cons .b1 rk .nil)
  | (h, l, r) => stepInitCHub h l r

def stepInitN : ℕ → InitRaw → Option InitRaw
  | 0, s => some s
  | n + 1, s =>
    match stepInit s with
    | none => none
    | some s' => stepInitN n s'

/-! ### 2. Primitive TM Step & Sweep Lemmas -/

private theorem init_pow_add (w : List (Fin 2)) (m n : ℕ) (t : zB) :
    (w ^ (m + n)) +> t = (w ^ m) +> ((w ^ n) +> t) := by
  rw [BusyBeaver.list_pow_add, BusyBeaver.listblank_append_right_assoc]

private theorem init_pow_snoc (b : Fin 2) (k : ℕ) (t : zB) :
    (([b] : List (Fin 2)) ^ (k + 1)) +> t = (([b] : List (Fin 2)) ^ k) +> (b >> t) := by
  rw [init_pow_add [b] k 1 t]; rfl

private theorem init_step_right {q q' : Fin 6} {h a w : Fin 2}
    (hM : tm q h = some (some q', Stmt.write w Dir.right)) (L R : zB) :
    step tm (mkInitCfg q h L (a >> R)) = some (mkInitCfg q' a (w >> L) R) := by
  simp [mkInitCfg, step, hM, Tape.write, Tape.move]

private theorem init_step_left {q q' : Fin 6} {h a w : Fin 2}
    (hM : tm q h = some (some q', Stmt.write w Dir.left)) (L R : zB) :
    step tm (mkInitCfg q h (a >> L) R) = some (mkInitCfg q' a L (w >> R)) := by
  simp [mkInitCfg, step, hM, Tape.write, Tape.move]

private theorem init_star_step {c1 c2 c3 : Cfg (Fin 2) (Fin 6)}
    (hs : step tm c1 = some c2) (hrest : c2 [tm]⊢* c3) : c1 [tm]⊢* c3 :=
  ReachesStar.head hs hrest

private theorem init_plus_step_star {c1 c2 c3 : Cfg (Fin 2) (Fin 6)}
    (hs : step tm c1 = some c2) (hrest : c2 [tm]⊢* c3) : c1 [tm]⊢⁺ c3 :=
  stepPlus_stepStar_stepPlus (step_stepPlus tm c1 c2 hs) hrest

private theorem encInitSide_pushB0 (k : ℕ) (s : InitSide) :
    encInitSide (initPushB0 k s) = (([0] : List (Fin 2)) ^ (k + 1)) +> encInitSide s := by
  cases s with
  | nil =>
    simp only [initPushB0, encInitSide]
    exact (BusyBeaver.zeros_append_default (k + 1)).symm
  | cons t k0 rest =>
    cases t with
    | b0 =>
      simp only [initPushB0, encInitSide, initTokWord]
      rw [← init_pow_add]
      congr 2
    | b1 => rfl

private theorem encInitSide_pushB1 (k : ℕ) (s : InitSide) :
    encInitSide (initPushB1 k s) = (([1] : List (Fin 2)) ^ (k + 1)) +> encInitSide s := by
  cases s with
  | nil => rfl
  | cons t k0 rest =>
    cases t with
    | b0 => rfl
    | b1 =>
      simp only [initPushB1, encInitSide, initTokWord]
      rw [← init_pow_add]
      congr 2

private theorem encInitSide_popSide (s : InitSide) :
    encInitSide s = initBitOf (initPopSide s).1 >> encInitSide (initPopSide s).2 := by
  cases s with
  | nil =>
    simp only [initPopSide, encInitSide, initBitOf]
    exact BusyBeaver.zero_cons_default.symm
  | cons t k rest =>
    cases t <;> cases k <;> (
      simp only [initPopSide, encInitSide, initTokWord, initBitOf, BusyBeaver.pow_succ_list,
        BusyBeaver.pow_zero_list, List.append_nil, BusyBeaver.listblank_append_cons,
        BusyBeaver.listblank_append_nil, List.cons_append, List.nil_append])

private theorem init_sweep_A1 :
    ∀ (m : ℕ) (L R : zB),
      (mkInitCfg 0 1 L ((([1] : List (Fin 2)) ^ m) +> R)) [tm]⊢*
        mkInitCfg 0 1 ((([1] : List (Fin 2)) ^ m) +> L) R
  | 0, L, R => ReachesStar.refl _ _
  | m + 1, L, R => by
    rw [init_pow_snoc 1 m L]
    exact init_star_step (init_step_right rfl _ _) (init_sweep_A1 m ((1 : Fin 2) >> L) R)

private theorem init_sweep_B1 :
    ∀ (n : ℕ) (L R : zB),
      (mkInitCfg 1 1 L ((([1] : List (Fin 2)) ^ n) +> R)) [tm]⊢*
        mkInitCfg 1 1 ((([0] : List (Fin 2)) ^ n) +> L) R
  | 0, L, R => ReachesStar.refl _ _
  | n + 1, L, R => by
    rw [init_pow_snoc 0 n L]
    exact init_star_step (init_step_right rfl _ _) (init_sweep_B1 n ((0 : Fin 2) >> L) R)

private theorem init_reach_L_1111 (L R : zB) :
    (mkInitCfg 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) [tm]⊢⁺
      mkInitCfg 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> R) := by
  refine init_plus_step_star (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem init_sweepL_c0 :
    ∀ (n : ℕ) (L R : zB),
      (mkInitCfg 2 0 ((([1] : List (Fin 2)) ^ (2 * n + 2)) +> L) R) [tm]⊢*
        mkInitCfg 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((([1] : List (Fin 2)) ^ (2 * n)) +> R)
  | 0, L, R => ReachesStar.refl _ _
  | n + 1, L, R => by
    have hin : (([1] : List (Fin 2)) ^ (2 * (n + 1) + 2)) +> L =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * n)) +> L) := by
      rw [show 2 * (n + 1) + 2 = 4 + 2 * n by omega, init_pow_add]; rfl
    have hmid : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * n)) +> L) =
        (([1] : List (Fin 2)) ^ (2 * n + 2)) +> L := by
      rw [show 2 * n + 2 = 2 + 2 * n by omega, init_pow_add]; rfl
    have hout : (([1] : List (Fin 2)) ^ (2 * n)) +> ((1 : Fin 2) >> (1 : Fin 2) >> R) =
        (([1] : List (Fin 2)) ^ (2 * (n + 1))) +> R := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, init_pow_add]; rfl
    rw [hin]
    have ha := (init_reach_L_1111 ((([1] : List (Fin 2)) ^ (2 * n)) +> L) R).to_star
    rw [hmid] at ha
    have hb := init_sweepL_c0 n L ((1 : Fin 2) >> (1 : Fin 2) >> R)
    rw [hout] at hb
    exact ha.trans hb

private theorem init_reach_C1_0 (b : Fin 2) (L R : zB) :
    (mkInitCfg 2 1 ((0 : Fin 2) >> b >> L) R) [tm]⊢⁺
      mkInitCfg 2 b L ((1 : Fin 2) >> (0 : Fin 2) >> R) := by
  refine init_plus_step_star (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem init_reach_C1_1 (L R : zB) :
    (mkInitCfg 2 1 ((1 : Fin 2) >> L) R) [tm]⊢⁺
      mkInitCfg 2 0 L ((1 : Fin 2) >> R) := by
  refine init_plus_step_star (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem init_reach_L_1100 (b : Fin 2) (L R : zB) :
    (mkInitCfg 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> b >> L) R) [tm]⊢⁺
      mkInitCfg 2 b L ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R) := by
  refine init_plus_step_star (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem init_reach_L_1101 (L R : zB) :
    (mkInitCfg 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) R) [tm]⊢⁺
      mkInitCfg 2 0 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> R) := by
  refine init_plus_step_star (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem init_reach_L_1110 (L R : zB) :
    (mkInitCfg 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) R) [tm]⊢⁺
      mkInitCfg 2 1 L ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R) := by
  refine init_plus_step_star (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  refine init_star_step (init_step_right rfl _ _) ?_
  refine init_star_step (init_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem init_reach_R_sweep (m n : ℕ) (L R : zB) :
    (mkInitCfg 2 0 ((0 : Fin 2) >> L)
        ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> R))))) [tm]⊢⁺
      mkInitCfg 2
        (((([0] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ (m + 3)) +> L)).head)
        (((([0] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ (m + 3)) +> L)).tail)
        ((1 : Fin 2) >> R) := by
  have ha : (mkInitCfg 2 0 ((0 : Fin 2) >> L)
      ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> R))))) [tm]⊢⁺
      mkInitCfg 0 1 ((1 : Fin 2) >> L)
        ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> R)))) := by
    refine init_plus_step_star (init_step_left rfl _ _) ?_
    refine init_star_step (init_step_right rfl _ _) ?_
    exact ReachesStar.refl _ _
  have hb := init_sweep_A1 m ((1 : Fin 2) >> L)
    ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> R)))
  rw [← init_pow_snoc 1 m L] at hb
  cases n with
  | zero =>
    simp only [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at ha hb ⊢
    have hc : (mkInitCfg 0 1 ((([1] : List (Fin 2)) ^ (m + 1)) +> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) [tm]⊢*
        mkInitCfg 2 1 ((([1] : List (Fin 2)) ^ (m + 2)) +> L) ((1 : Fin 2) >> R) := by
      have h2 : (([1] : List (Fin 2)) ^ (m + 2)) +> L = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> L) := by
        rw [show m + 2 = 1 + (m + 1) by omega, init_pow_add]; rfl
      rw [h2]
      refine init_star_step (init_step_right rfl _ _) ?_
      refine init_star_step (init_step_right rfl _ _) ?_
      refine init_star_step (init_step_left rfl _ _) ?_
      exact ReachesStar.refl _ _
    have h3 : (([1] : List (Fin 2)) ^ (m + 3)) +> L = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 2)) +> L) := by
      rw [show m + 3 = 1 + (m + 2) by omega, init_pow_add]; rfl
    rw [h3, ListBlank.head_cons, ListBlank.tail_cons]
    exact stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus ha hb) hc
  | succ n' =>
    have hc : (mkInitCfg 0 1 ((([1] : List (Fin 2)) ^ (m + 1)) +> L)
        ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (n' + 1)) +> ((0 : Fin 2) >> R)))) [tm]⊢*
        mkInitCfg 1 1 ((([1] : List (Fin 2)) ^ (m + 3)) +> L)
          ((([1] : List (Fin 2)) ^ n') +> ((0 : Fin 2) >> R)) := by
      have h3 : (([1] : List (Fin 2)) ^ (m + 3)) +> L =
          (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> L) := by
        rw [show m + 3 = 2 + (m + 1) by omega, init_pow_add]; rfl
      rw [h3]
      refine init_star_step (init_step_right rfl _ _) ?_
      refine init_star_step (init_step_right rfl _ _) ?_
      exact ReachesStar.refl _ _
    have hd := init_sweep_B1 n' ((([1] : List (Fin 2)) ^ (m + 3)) +> L) ((0 : Fin 2) >> R)
    have he : (mkInitCfg 1 1 ((([0] : List (Fin 2)) ^ n') +> ((([1] : List (Fin 2)) ^ (m + 3)) +> L)) ((0 : Fin 2) >> R)) [tm]⊢*
        mkInitCfg 2 0 ((([0] : List (Fin 2)) ^ n') +> ((([1] : List (Fin 2)) ^ (m + 3)) +> L)) ((1 : Fin 2) >> R) := by
      refine init_star_step (init_step_right rfl _ _) ?_
      refine init_star_step (init_step_left rfl _ _) ?_
      exact ReachesStar.refl _ _
    have hz : (([0] : List (Fin 2)) ^ (n' + 1)) +> ((([1] : List (Fin 2)) ^ (m + 3)) +> L) =
        (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n') +> ((([1] : List (Fin 2)) ^ (m + 3)) +> L)) := rfl
    rw [hz, ListBlank.head_cons, ListBlank.tail_cons]
    exact stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus ha hb) hc) hd) he

private theorem init_drain_4_one (k : ℕ) (L : zB) :
    (mkInitCfg 2 0 ((([1] : List (Fin 2)) ^ (2 * k + 5)) +> ((([0] : List (Fin 2)) ^ 4) +> L))
        (([1, 1] : List (Fin 2)) +> default)) [tm]⊢⁺
      mkInitCfg 2 0 ((([1] : List (Fin 2)) ^ (2 * k + 11)) +> L)
        (([1, 1] : List (Fin 2)) +> default) := by
  have h1 : (([1] : List (Fin 2)) ^ (2 * k + 5)) +> ((([0] : List (Fin 2)) ^ 4) +> L) =
      (([1] : List (Fin 2)) ^ (2 * (k + 1) + 2)) +> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 4) +> L)) := by
    rw [show 2 * k + 5 = (2 * (k + 1) + 2) + 1 by omega, init_pow_snoc]
  rw [h1]
  have s1 := init_sweepL_c0 (k + 1) ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 4) +> L))
    (([1, 1] : List (Fin 2)) +> default)
  have s2 := init_reach_L_1110 ((([0] : List (Fin 2)) ^ 3) +> L)
    ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +> (([1, 1] : List (Fin 2)) +> default))
  have s3 := init_reach_C1_0 0 ((0 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +> (([1, 1] : List (Fin 2)) +> default)))
  have hr3 : (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +> (([1, 1] : List (Fin 2)) +> (default : zB))) =
      (([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 2) +>
        ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 5)) +> default)))) := by
    have h13 : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +> (([1, 1] : List (Fin 2)) +> (default : zB))) =
        (([1] : List (Fin 2)) ^ (2 * k + 5)) +> default := by
      have h2 : ([1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 2 := rfl
      rw [h2, ← init_pow_add]
      change (([1] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 2)) +> default) = _
      rw [← init_pow_add]; congr 2; omega
    rw [h13]; rfl
  rw [hr3] at s3
  have s4 := init_reach_R_sweep 1 2 L ((([1] : List (Fin 2)) ^ (2 * k + 5)) +> default)
  have hl4 : (([0] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ (1 + 3)) +> L) =
      (0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 4) +> L) := rfl
  have hr4 : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 5)) +> (default : zB)) =
      (([1] : List (Fin 2)) ^ (2 * k + 6)) +> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 0) +> ((0 : Fin 2) >> default))) := by
    have hz : (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) = default := by
      rw [BusyBeaver.zero_cons_default, BusyBeaver.zero_cons_default]
    simp only [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, hz]
    change (([1] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ (2 * k + 5)) +> default) = _
    rw [← init_pow_add]; congr 2; omega
  rw [hl4, ListBlank.head_cons, ListBlank.tail_cons, hr4] at s4
  have s5 := init_reach_R_sweep (2 * k + 6) 0 ((([1] : List (Fin 2)) ^ 4) +> L) default
  have hl5 : (([0] : List (Fin 2)) ^ 0) +> ((([1] : List (Fin 2)) ^ (2 * k + 6 + 3)) +> ((([1] : List (Fin 2)) ^ 4) +> L)) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 12)) +> L) := by
    simp only [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, ← init_pow_add]
    rw [show 2 * k + 6 + 3 + 4 = 1 + (2 * k + 12) by omega, init_pow_add]; rfl
  rw [hl5, ListBlank.head_cons, ListBlank.tail_cons] at s5
  have s6 := init_reach_C1_1 ((([1] : List (Fin 2)) ^ (2 * k + 11)) +> L) ((1 : Fin 2) >> default)
  have hl6 : (([1] : List (Fin 2)) ^ (2 * k + 12)) +> L = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 11)) +> L) := by
    rw [show 2 * k + 12 = 1 + (2 * k + 11) by omega, init_pow_add]; rfl
  rw [hl6] at s5
  exact ((((stepStar_stepPlus_stepPlus s1 s2).trans s3).trans s4).trans s5).trans s6

private theorem init_drain_4 :
    ∀ (m k : ℕ) (L : zB),
      (mkInitCfg 2 0 ((([1] : List (Fin 2)) ^ (2 * k + 5)) +> ((([0] : List (Fin 2)) ^ (4 * m)) +> L))
          (([1, 1] : List (Fin 2)) +> default)) [tm]⊢*
        mkInitCfg 2 0 ((([1] : List (Fin 2)) ^ (2 * (k + 3 * m) + 5)) +> L)
          (([1, 1] : List (Fin 2)) +> default)
  | 0, k, L => ReachesStar.refl _ _
  | m + 1, k, L => by
    have h0 : (([0] : List (Fin 2)) ^ (4 * (m + 1))) +> L =
        (([0] : List (Fin 2)) ^ 4) +> ((([0] : List (Fin 2)) ^ (4 * m)) +> L) := by
      rw [show 4 * (m + 1) = 4 + 4 * m by omega, init_pow_add]
    rw [h0]
    have ha := (init_drain_4_one k ((([0] : List (Fin 2)) ^ (4 * m)) +> L)).to_star
    rw [show 2 * k + 11 = 2 * (k + 3) + 5 by omega] at ha
    have hb := init_drain_4 m (k + 3) L
    rw [show 2 * (k + 3 + 3 * m) + 5 = 2 * (k + 3 * (m + 1)) + 5 by omega] at hb
    exact ha.trans hb

/-! ### 3. Soundness of `stepInit` & Blank-Tape Reachability to `s₀` -/

private theorem initStripA_sound : ∀ (r l : InitSide),
    let s := initStripA l r
    encInitSide r = (([1] : List (Fin 2)) ^ s.1) +> ((0 : Fin 2) >> encInitSide s.2.2) ∧
    encInitSide s.2.1 = (([1] : List (Fin 2)) ^ s.1) +> encInitSide l
  | .nil, l => ⟨BusyBeaver.zero_cons_default.symm, rfl⟩
  | .cons .b0 0 rest, l => ⟨rfl, rfl⟩
  | .cons .b0 (k + 1) rest, l => ⟨rfl, rfl⟩
  | .cons .b1 k rest, l => by
    dsimp only [initStripA]
    have ⟨hr, hl⟩ := initStripA_sound rest (initPushB1 k l)
    constructor
    · dsimp only [encInitSide, initTokWord]
      rw [hr, ← init_pow_add]
    · rw [hl, encInitSide_pushB1, ← init_pow_add]
      congr 2; omega

private theorem initStripB_sound : ∀ (r l : InitSide),
    let s := initStripB l r
    encInitSide r = (([1] : List (Fin 2)) ^ s.1) +> ((0 : Fin 2) >> encInitSide s.2.2) ∧
    encInitSide s.2.1 = (([0] : List (Fin 2)) ^ s.1) +> encInitSide l
  | .nil, l => ⟨BusyBeaver.zero_cons_default.symm, rfl⟩
  | .cons .b0 0 rest, l => ⟨rfl, rfl⟩
  | .cons .b0 (k + 1) rest, l => ⟨rfl, rfl⟩
  | .cons .b1 k rest, l => by
    dsimp only [initStripB]
    have ⟨hr, hl⟩ := initStripB_sound rest (initPushB0 k l)
    constructor
    · dsimp only [encInitSide, initTokWord]
      rw [hr, ← init_pow_add]
    · rw [hl, encInitSide_pushB0, ← init_pow_add]
      congr 2; omega

private theorem splitL_init_sound (l r : InitSide) :
    (mkInitCfg 2 0 (encInitSide l) (encInitSide r)) [tm]⊢*
      mkInitCfg 2 0 (encInitSide (splitInitL l r).1) (encInitSide (splitInitL l r).2) := by
  cases l with
  | nil => exact ReachesStar.refl _ _
  | cons t k rest =>
    cases t with
    | b0 => exact ReachesStar.refl _ _
    | b1 =>
      rcases k with _ | _ | _ | m0
      · exact ReachesStar.refl _ _
      · exact ReachesStar.refl _ _
      · exact ReachesStar.refl _ _
      · dsimp only [splitInitL]
        rw [encInitSide_pushB1]
        have hq : 2 * (m0 / 2 + 1) - 1 + 1 = 2 * (m0 / 2 + 1) := by omega
        rw [hq]
        have hin : encInitSide (.cons .b1 (m0 + 3) rest) =
            (([1] : List (Fin 2)) ^ (2 * (m0 / 2 + 1) + 2)) +>
              ((([1] : List (Fin 2)) ^ (m0 % 2)) +> encInitSide rest) := by
          dsimp only [encInitSide, initTokWord]
          rw [← init_pow_add]; congr 2; omega
        have hout : encInitSide (.cons .b1 (1 + m0 % 2) rest) =
            (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m0 % 2)) +> encInitSide rest) := by
          dsimp only [encInitSide, initTokWord]
          have h2 : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m0 % 2)) +> encInitSide rest) =
              (([1] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ (m0 % 2)) +> encInitSide rest) := rfl
          rw [h2, ← init_pow_add]; congr 2; omega
        rw [hin, hout]
        exact init_sweepL_c0 (m0 / 2 + 1) ((([1] : List (Fin 2)) ^ (m0 % 2)) +> encInitSide rest)
          (encInitSide r)

private theorem stepInitCHub_sound {h : Bool} {l r : InitSide} {s' : InitRaw}
    (hs : stepInitCHub h l r = some s') :
    (encInitRaw (h, l, r)) [tm]⊢⁺ encInitRaw s' := by
  cases h with
  | true =>
    dsimp only [stepInitCHub] at hs
    rcases hp1 : initPopSide l with ⟨b1, l1⟩
    have hL1 := encInitSide_popSide l
    rw [hp1] at hL1 hs
    cases b1 with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hs; subst hs
      dsimp only [encInitRaw, initBitOf]
      rw [hL1, encInitSide_pushB1]
      exact init_reach_C1_1 (encInitSide l1) (encInitSide r)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
      dsimp only [encInitRaw, initBitOf]
      have hL2 := encInitSide_popSide l1
      rw [hL1, hL2, encInitSide_pushB1, encInitSide_pushB0]
      exact init_reach_C1_0 (initBitOf (initPopSide l1).1) (encInitSide (initPopSide l1).2) (encInitSide r)
  | false =>
    dsimp only [stepInitCHub] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have hsp := splitL_init_sound l r
    rcases hsp_eq : splitInitL l r with ⟨l0, r0⟩
    rw [hsp_eq] at hsp hs
    dsimp only at hsp hs
    rcases hp1 : initPopSide l0 with ⟨b1, l1⟩
    have hL1 := encInitSide_popSide l0
    rw [hp1] at hL1 hs
    cases b1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
      dsimp only [encInitRaw, initBitOf] at hsp ⊢
      have ⟨hrA, hlA⟩ := initStripA_sound r0 (initPushB1 1 l1)
      have ⟨hrB, hlB⟩ := initStripB_sound (initStripA (initPushB1 1 l1) r0).2.2
        (initPushB1 0 (initStripA (initPushB1 1 l1) r0).2.1)
      have hsw := init_reach_R_sweep (initStripA (initPushB1 1 l1) r0).1
        (initStripB (initPushB1 0 (initStripA (initPushB1 1 l1) r0).2.1) (initStripA (initPushB1 1 l1) r0).2.2).1
        (encInitSide l1)
        (encInitSide (initStripB (initPushB1 0 (initStripA (initPushB1 1 l1) r0).2.1) (initStripA (initPushB1 1 l1) r0).2.2).2.2)
      rw [hL1, hrA, hrB] at hsp
      have hlB_eq : encInitSide (initStripB (initPushB1 0 (initStripA (initPushB1 1 l1) r0).2.1) (initStripA (initPushB1 1 l1) r0).2.2).2.1 =
          (([0] : List (Fin 2)) ^ (initStripB (initPushB1 0 (initStripA (initPushB1 1 l1) r0).2.1) (initStripA (initPushB1 1 l1) r0).2.2).1) +>
            ((([1] : List (Fin 2)) ^ ((initStripA (initPushB1 1 l1) r0).1 + 3)) +> encInitSide l1) := by
        rw [hlB, encInitSide_pushB1, hlA, encInitSide_pushB1, ← init_pow_add, ← init_pow_add]
        congr 3; omega
      have hpop := encInitSide_popSide
        (initStripB (initPushB1 0 (initStripA (initPushB1 1 l1) r0).2.1) (initStripA (initPushB1 1 l1) r0).2.2).2.1
      rw [← hlB_eq, hpop, ListBlank.head_cons, ListBlank.tail_cons] at hsw
      rw [encInitSide_pushB1]
      exact stepStar_stepPlus_stepPlus hsp hsw
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
      rcases hp2 : initPopSide l1 with ⟨b2, l2⟩
      have hL2 := encInitSide_popSide l1
      rw [hp2] at hL2 hs
      cases b2 with
      | false => simp at hs
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
        rcases hp3 : initPopSide l2 with ⟨b3, l3⟩
        have hL3 := encInitSide_popSide l2
        rw [hp3] at hL3 hs
        rcases hp4 : initPopSide l3 with ⟨b4, l4⟩
        have hL4 := encInitSide_popSide l3
        rw [hp4] at hL4 hs
        dsimp only [encInitRaw, initBitOf] at hsp ⊢
        rw [hL1, hL2, hL3, hL4] at hsp
        cases b3 with
        | false =>
          cases b4 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
            have hL5 := encInitSide_popSide l4
            rw [hL5] at hsp
            rw [encInitSide_pushB1, encInitSide_pushB0, encInitSide_pushB1]
            exact stepStar_stepPlus_stepPlus hsp
              (init_reach_L_1100 (initBitOf (initPopSide l4).1) (encInitSide (initPopSide l4).2) (encInitSide r0))
          | true =>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
            rw [encInitSide_pushB0, encInitSide_pushB1]
            exact stepStar_stepPlus_stepPlus hsp (init_reach_L_1101 (encInitSide l4) (encInitSide r0))
        | true =>
          cases b4 with
          | false =>
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
            rw [encInitSide_pushB1, encInitSide_pushB0, encInitSide_pushB1]
            exact stepStar_stepPlus_stepPlus hsp (init_reach_L_1110 (encInitSide l4) (encInitSide r0))
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
            rw [encInitSide_pushB1, encInitSide_pushB1]
            exact stepStar_stepPlus_stepPlus hsp (init_reach_L_1111 (encInitSide l4) (encInitSide r0))

private theorem stepInit_sound {s s' : InitRaw} (hs : stepInit s = some s') :
    (encInitRaw s) [tm]⊢⁺ encInitRaw s' := by
  rcases s with ⟨h, l, r⟩
  cases h with
  | true => exact stepInitCHub_sound hs
  | false =>
    cases l with
    | nil => exact stepInitCHub_sound hs
    | cons lt1 a0 l1 =>
      cases lt1 with
      | b0 => exact stepInitCHub_sound hs
      | b1 =>
        cases l1 with
        | nil => exact stepInitCHub_sound hs
        | cons lt2 b0 rest =>
          cases lt2 with
          | b1 => exact stepInitCHub_sound hs
          | b0 =>
            cases r with
            | nil => exact stepInitCHub_sound hs
            | cons rt rk rrest =>
              cases rt with
              | b0 => exact stepInitCHub_sound hs
              | b1 =>
                cases rrest with
                | cons _ _ _ => exact stepInitCHub_sound hs
                | nil =>
                  dsimp only [stepInit] at hs
                  cases hcond : ((rk == 1) && decide (4 ≤ a0) && (a0 % 2 == 0) && decide (4 ≤ b0)) with
                  | false =>
                    rw [hcond] at hs
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs
                    exact stepInitCHub_sound hs
                  | true =>
                    rw [hcond] at hs
                    simp only [↓reduceIte, Option.some.injEq] at hs; subst hs
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨⟨rfl, ha4⟩, hae⟩, hb4⟩
                    let a := a0 + 1
                    let b := b0 + 1
                    let k := (b - 1) / 4
                    let ka := (a0 - 4) / 2
                    have hk_pos : 1 ≤ k := by dsimp only [k, b]; omega
                    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                    dsimp only [encInitRaw, initBitOf, encInitSide, initTokWord]
                    have hL_in : (([1] : List (Fin 2)) ^ (a0 + 1)) +> ((([0] : List (Fin 2)) ^ (b0 + 1)) +> encInitSide rest) =
                        (([1] : List (Fin 2)) ^ (2 * ka + 5)) +> ((([0] : List (Fin 2)) ^ 4) +>
                          ((([0] : List (Fin 2)) ^ (4 * k')) +>
                            ((([0] : List (Fin 2)) ^ (b - 4 * k - 1 + 1)) +> encInitSide rest))) := by
                      rw [← init_pow_add, ← init_pow_add]
                      have h1_eq : a0 + 1 = 2 * ka + 5 := by dsimp only [ka]; omega
                      have h0_eq : b0 + 1 = 4 + 4 * k' + (b - 4 * k - 1 + 1) := by dsimp only [k, b] at hk' ⊢; omega
                      rw [h1_eq, h0_eq]
                    have hL_out : (([1] : List (Fin 2)) ^ (a + 6 * k - 1 + 1)) +>
                        ((([0] : List (Fin 2)) ^ (b - 4 * k - 1 + 1)) +> encInitSide rest) =
                        (([1] : List (Fin 2)) ^ (2 * ((ka + 3) + 3 * k') + 5)) +>
                          ((([0] : List (Fin 2)) ^ (b - 4 * k - 1 + 1)) +> encInitSide rest) := by
                      have h1_out : a + 6 * k - 1 + 1 = 2 * ((ka + 3) + 3 * k') + 5 := by
                        dsimp only [a, ka, k, b] at hk' ⊢; omega
                      rw [h1_out]
                    rw [hL_in, hL_out]
                    have s1 := init_drain_4_one ka
                      ((([0] : List (Fin 2)) ^ (4 * k')) +>
                        ((([0] : List (Fin 2)) ^ (b - 4 * k - 1 + 1)) +> encInitSide rest))
                    rw [show 2 * ka + 11 = 2 * (ka + 3) + 5 by omega] at s1
                    have s2 := init_drain_4 k' (ka + 3)
                      ((([0] : List (Fin 2)) ^ (b - 4 * k - 1 + 1)) +> encInitSide rest)
                    exact stepPlus_stepStar_stepPlus s1 s2

private theorem stepInitN_sound :
    ∀ (n : ℕ) (s s' : InitRaw), stepInitN n s = some s' →
      (encInitRaw s) [tm]⊢* encInitRaw s'
  | 0, s, s', h => by
    simp only [stepInitN, Option.some.injEq] at h; subst h
    exact ReachesStar.refl _ _
  | n + 1, s, s', h => by
    simp only [stepInitN] at h
    cases hs : stepInit s with
    | none => rw [hs] at h; simp at h
    | some sm =>
      rw [hs] at h
      exact (stepInit_sound hs).to_star.trans (stepInitN_sound n sm s' h)

private theorem init_to_start :
    (init []) [tm]⊢⁺ encInitRaw (true, .nil, .cons .b1 0 .nil) := by
  have h0 : (init [] : Cfg (Fin 2) (Fin 6)) = mkInitCfg 0 0 default ((0 : Fin 2) >> default) := by
    change mkInitCfg 0 0 default default = _
    rw [BusyBeaver.zero_cons_default]
  rw [h0]
  refine init_plus_step_star (init_step_right rfl default default) ?_
  refine init_star_step (init_step_left rfl default default) ?_
  exact ReachesStar.refl _ _

private theorem replicate_eq_pow (b : Fin 2) (n : ℕ) :
    List.replicate n b = ([b] : List (Fin 2)) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, BusyBeaver.pow_succ_list, ih, List.cons_append, List.nil_append]

private theorem encInitSide_eq_sideToBits (s : InitSide) :
    encInitSide s = sideToBits s +> (default : zB) := by
  induction s with
  | nil => rfl
  | cons t k rest ih =>
    cases t <;> (
      simp only [encInitSide, sideToBits, initTokWord, initTokBit, ih,
        BusyBeaver.listblank_append_right_assoc, replicate_eq_pow])

/-- Concrete tail runs at `m = 225` (`a = 373 = 2 * 186 + 1`, `len = 65`, `tailWeight = 73`). -/
def initTail225 : InitSide :=
  .cons .b0 0 (.cons .b1 25 (.cons .b0 31 (.cons .b1 5 .nil)))

/-- Initial valid dominant-wall state `s₀` reached from the blank tape at `m = 225`. -/
def s₀ : SegState := (.odd, 186, sideToBits initTail225)

theorem valid_s₀ : ValidSeg s₀ := by
  unfold ValidSeg s₀ wallLen tailWStar runs1 runs1Aux
  decide

theorem init_reaches_segmented_system_tm : (init []) [tm]⊢⁺ evalCfg s₀ := by
  have h1 := stepPlus_stepStar_stepPlus init_to_start
    (stepInitN_sound 225 (true, .nil, .cons .b1 0 .nil)
      (false, .cons .b1 372 initTail225, .cons .b1 1 .nil) rfl)
  have heq : encInitRaw (false, .cons .b1 372 initTail225, .cons .b1 1 .nil) = evalCfg s₀ := by
    rw [s₀, evalCfg_eq_cfgHubC0]
    simp only [encInitRaw, mkInitCfg, cfgHubC0, initBitOf, encInitSide, initTokWord, wallLen,
      encInitSide_eq_sideToBits]
    rfl
  rw [heq] at h1
  exact h1

end BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA
