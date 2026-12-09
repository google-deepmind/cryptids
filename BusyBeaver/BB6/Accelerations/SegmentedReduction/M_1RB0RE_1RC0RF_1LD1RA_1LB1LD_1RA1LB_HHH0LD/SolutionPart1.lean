/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.SolutionPart0

/-!
# Busy Beaver Machine `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`: Initial Reachability Engine

Self-contained cost-free RLE + pump stepper for `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`, proving
`(init []) [tm324]⊢⁺ encInitCfg s` for any state `s` reached by `stepInitN (n + 1) initStart = some s`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD


inductive InitMode : Type
  | hub0
  | hub1
  | modeD1
  | halt
  deriving DecidableEq

abbrev InitRList : Type := List (Bool × ℕ)
abbrev InitState : Type := InitMode × InitRList × InitRList

def initStart : InitState := (.hub0, [(true, 0)], [])

def initBitOf (b : Bool) : Fin 2 :=
  if b then 1 else 0

def encInitRuns : InitRList → ListBlank (Fin 2)
  | [] => default
  | (b, k) :: ts => ListBlank.append (List.replicate (k + 1) (initBitOf b)) (encInitRuns ts)

def mkInitCfg (q : Fin 6) (h : Fin 2) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, l, r⟩⟩

def encInitCfg (s : InitState) : Cfg (Fin 2) (Fin 6) :=
  match s with
  | (.hub0, l, r) => mkInitCfg 1 0 (encInitRuns l) (encInitRuns r)
  | (.hub1, l, r) => mkInitCfg 1 1 (encInitRuns l) (encInitRuns r)
  | (.modeD1, l, r) => mkInitCfg 0 1 (encInitRuns l) (encInitRuns r)
  | (.halt, l, r) => mkInitCfg 5 0 (encInitRuns l) (encInitRuns r)

def initPushBits (b : Bool) (count : ℕ) (ts : InitRList) : InitRList :=
  match count with
  | 0 => ts
  | m + 1 =>
    match ts with
    | [] => if b then [(true, m)] else []
    | (b0, k0) :: rest =>
      if b == b0 then (b0, k0 + m + 1) :: rest else (b, m) :: (b0, k0) :: rest

def initPopBit (ts : InitRList) : Bool × InitRList :=
  match ts with
  | [] => (false, [])
  | (b0, 0) :: rest => (b0, rest)
  | (b0, m + 1) :: rest => (b0, (b0, m) :: rest)

def initSplit11 (l r : InitRList) : InitRList × InitRList :=
  match r with
  | (true, k0) :: rest =>
    let k := k0 + 1
    let q := k / 2
    let rOut := if k % 2 == 0 then rest else (true, 0) :: rest
    (initPushBits true (2 * q) l, rOut)
  | _ => (l, r)

def initSplit1L : InitRList → InitRList → InitRList × InitRList
  | (true, k) :: l, r => initSplit1L l (initPushBits true (k + 1) r)
  | l, r => (l, r)

def initSplit1To0L : InitRList → InitRList → InitRList × InitRList
  | (true, k) :: l, r => initSplit1To0L l (initPushBits false (k + 1) r)
  | l, r => (l, r)

def initFinishAt0 (l r : InitRList) : InitState :=
  let p1 := initPopBit r
  if !p1.1 then
    let sw := initSplit1L l (initPushBits true 1 p1.2)
    let l1 := initPopBit sw.1
    let l2 := initPopBit l1.2
    let mOut := if l2.1 then InitMode.hub1 else InitMode.hub0
    (mOut, l2.2, initPushBits true 2 sw.2)
  else
    (.hub0, l, r)

def initStepD1 (ld rd : InitRList) : InitState :=
  let d1 := initPopBit rd
  if d1.1 then
    (.hub0, ld, initPushBits true 1 d1.2)
  else
    let d2 := initPopBit d1.2
    if d2.1 then
      (.modeD1, initPushBits true 1 (initPushBits false 1 ld), d2.2)
    else
      let d3 := initPopBit d2.2
      let lNext := initPushBits true 2 (initPushBits false 1 ld)
      if !d3.1 then
        initFinishAt0 lNext d3.2
      else
        (.hub1, lNext, d3.2)

def initTryPump (l r : InitRList) : Option InitState :=
  match l, r with
  | [], (true, k0) :: (false, 2) :: (true, 3) :: (false, k3) :: rest =>
    if k0 >= 1 && k0 % 2 == 1 && k3 >= 4 then
      let K := k3 / 4
      let rem := k3 - 4 * K
      some (.hub0, [], (true, k0 + 6 * K) :: (false, 2) :: (true, 3) :: (false, rem) :: rest)
    else
      none
  | _, _ => none

def stepInitBase (s : InitState) : Option InitState :=
  match s with
  | (.halt, _, _) => none
  | (.modeD1, l, r) => some (initStepD1 l r)
  | (.hub0, l, r) =>
    let p1 := initPopBit r
    if !p1.1 then
      some (initFinishAt0 l r)
    else
      let sw11 := initSplit11 (initPushBits true 1 l) p1.2
      let l11 := sw11.1
      let r11 := sw11.2
      let r1 := initPopBit r11
      if !r1.1 then
        let r2 := initPopBit r1.2
        let lOut := initPushBits true 2 l11
        if !r2.1 then
          some (initFinishAt0 lOut r2.2)
        else
          some (.hub1, lOut, r2.2)
      else
        let ld0 := initPushBits true 1 l11
        let d1 := initPopBit r1.2
        if d1.1 then
          some (.hub0, ld0, initPushBits true 1 d1.2)
        else
          let d2 := initPopBit d1.2
          if !d2.1 then
            some (initStepD1 ld0 r1.2)
          else
            let ld1 := initPushBits true 1 (initPushBits false 1 ld0)
            some (initStepD1 ld1 d2.2)
  | (.hub1, l, r) =>
    let p1 := initPopBit r
    if !p1.1 then
      some (.halt, initPushBits false 1 l, p1.2)
    else
      let sw := initSplit1To0L l p1.2
      let l1 := initPopBit sw.1
      let r2 := initPopBit sw.2
      let lOut := initPushBits true 3 l1.2
      if !r2.1 then
        some (initFinishAt0 lOut r2.2)
      else
        some (.hub1, lOut, r2.2)

def stepInit (s : InitState) : Option InitState :=
  match s with
  | (.hub0, l, r) =>
    match initTryPump l r with
    | some s' => some s'
    | none => stepInitBase s
  | _ => stepInitBase s

def stepInitN : ℕ → InitState → Option InitState
  | 0, s => some s
  | n + 1, s =>
    match stepInit s with
    | some s' => stepInitN n s'
    | none => none

private theorem init_append_rep_zero_default :
    ∀ n : ℕ, ListBlank.append (List.replicate n (0 : Fin 2)) default = default
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, ListBlank.append_cons, init_append_rep_zero_default n,
      ListBlank.cons_zero_default]

private theorem encInitRuns_pushBits (b : Bool) (count : ℕ) (ts : InitRList) :
    encInitRuns (initPushBits b count ts) =
      ListBlank.append (List.replicate count (initBitOf b)) (encInitRuns ts) := by
  cases count with
  | zero => rfl
  | succ m =>
    cases ts with
    | nil =>
      cases b <;> simp [initPushBits, encInitRuns, initBitOf, init_append_rep_zero_default]
    | cons hd rest =>
      rcases hd with ⟨b0, k0⟩
      by_cases hb : b = b0
      · subst hb
        simp only [initPushBits, beq_self_eq_true, ↓reduceIte, encInitRuns]
        rw [ListBlank.append_append, ← List.replicate_add]
        congr 2
        omega
      · have hbeq : (b == b0) = false := beq_false_of_ne hb
        simp [initPushBits, hbeq, encInitRuns]

private theorem encInitRuns_pushBits_add (b : Bool) (c1 c2 : ℕ) (ts : InitRList) :
    encInitRuns (initPushBits b c1 (initPushBits b c2 ts)) =
      encInitRuns (initPushBits b (c1 + c2) ts) := by
  rw [encInitRuns_pushBits, encInitRuns_pushBits, encInitRuns_pushBits,
    ListBlank.append_append, ← List.replicate_add]

private theorem encInitRuns_popBit (ts : InitRList) :
    encInitRuns ts = ListBlank.cons (initBitOf (initPopBit ts).1) (encInitRuns (initPopBit ts).2) := by
  rcases ts with _ | ⟨⟨b0, _ | m⟩, rest⟩
  · simpa [initPopBit, encInitRuns, initBitOf] using ListBlank.cons_zero_default.symm
  · rfl
  · simp [initPopBit, encInitRuns, List.replicate_succ]

private theorem init_step_lb_right {q q' : Fin 6} {h a w : Fin 2}
    (hM : tm324 q h = some (some q', Stmt.write w Dir.right))
    (L R : ListBlank (Fin 2)) :
    step tm324 (mkInitCfg q h L (ListBlank.cons a R)) =
      some (mkInitCfg q' a (ListBlank.cons w L) R) := by
  simp [mkInitCfg, step, hM, Tape.write, Tape.move]

private theorem init_step_lb_left {q q' : Fin 6} {h a w : Fin 2}
    (hM : tm324 q h = some (some q', Stmt.write w Dir.left))
    (L R : ListBlank (Fin 2)) :
    step tm324 (mkInitCfg q h (ListBlank.cons a L) R) =
      some (mkInitCfg q' a L (ListBlank.cons w R)) := by
  simp [mkInitCfg, step, hM, Tape.write, Tape.move]

private theorem init_step_rle_right {q q' : Fin 6} {h : Fin 2} {wb : Bool}
    (hM : tm324 q h = some (some q', Stmt.write (initBitOf wb) Dir.right)) (l r : InitRList) :
    step tm324 (mkInitCfg q h (encInitRuns l) (encInitRuns r)) =
      some (mkInitCfg q' (initBitOf (initPopBit r).1)
        (encInitRuns (initPushBits wb 1 l)) (encInitRuns (initPopBit r).2)) := by
  rw [encInitRuns_popBit r, encInitRuns_pushBits wb 1 l]
  simp [mkInitCfg, step, hM, Tape.write, Tape.move, List.replicate, ListBlank.append]

private theorem init_step_rle_left {q q' : Fin 6} {h : Fin 2} {wb : Bool}
    (hM : tm324 q h = some (some q', Stmt.write (initBitOf wb) Dir.left)) (l r : InitRList) :
    step tm324 (mkInitCfg q h (encInitRuns l) (encInitRuns r)) =
      some (mkInitCfg q' (initBitOf (initPopBit l).1)
        (encInitRuns (initPopBit l).2) (encInitRuns (initPushBits wb 1 r))) := by
  rw [encInitRuns_popBit l, encInitRuns_pushBits wb 1 r]
  simp [mkInitCfg, step, hM, Tape.write, Tape.move, List.replicate, ListBlank.append]

private theorem init_reach_B1_pairs :
    ∀ (q : ℕ) (L R : ListBlank (Fin 2)),
      (mkInitCfg 2 1 L (ListBlank.append (List.replicate (2 * q) 1) R)) [tm324]⊢*
        (mkInitCfg 2 1 (ListBlank.append (List.replicate (2 * q) 1) L) R)
  | 0, L, R => by
    simp only [Nat.mul_zero, List.replicate_zero, ListBlank.append_nil]
    exact ReachesStar.refl tm324 _
  | q + 1, L, R => by
    have hrepR : ListBlank.append (List.replicate (2 * (q + 1)) (1 : Fin 2)) R =
        ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.append (List.replicate (2 * q) 1) R)) := by
      rw [show 2 * (q + 1) = 2 + 2 * q by omega, List.replicate_add, ← ListBlank.append_append]
      rfl
    have hrepL : ListBlank.append (List.replicate (2 * (q + 1)) (1 : Fin 2)) L =
        ListBlank.append (List.replicate (2 * q) 1) (ListBlank.cons 1 (ListBlank.cons 1 L)) := by
      rw [show 2 * (q + 1) = 2 * q + 2 by omega, List.replicate_add, ← ListBlank.append_append]
      rfl
    rw [hrepR, hrepL]
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    exact init_reach_B1_pairs q _ R

private theorem init_reach_split11 (l r : InitRList) :
    (mkInitCfg 2 1 (encInitRuns l) (encInitRuns r)) [tm324]⊢*
      (mkInitCfg 2 1 (encInitRuns (initSplit11 l r).1) (encInitRuns (initSplit11 l r).2)) := by
  rcases r with _ | ⟨⟨b0, k0⟩, rest⟩
  · exact ReachesStar.refl tm324 _
  · cases b0 with
    | false => exact ReachesStar.refl tm324 _
    | true =>
      simp only [initSplit11]
      set k := k0 + 1
      set q := k / 2
      have hR : encInitRuns ((true, k0) :: rest) =
          ListBlank.append (List.replicate (2 * q) 1)
            (encInitRuns (if k % 2 == 0 then rest else (true, 0) :: rest)) := by
        simp only [encInitRuns, initBitOf, ↓reduceIte]
        change ListBlank.append (List.replicate k 1) (encInitRuns rest) = _
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hmod with hm0 | hm1
        · have hk0 : k = 2 * q := by omega
          have hcond : (k % 2 == 0) = true := by simp [hm0]
          rw [if_pos hcond, hk0]
        · have hk1 : k = 2 * q + 1 := by omega
          have hcond : ¬((k % 2 == 0) = true) := by simp [hm1]
          rw [if_neg hcond, hk1, List.replicate_add, ← ListBlank.append_append]
          rfl
      have hL : encInitRuns (initPushBits true (2 * q) l) =
          ListBlank.append (List.replicate (2 * q) 1) (encInitRuns l) := by
        simpa [initBitOf] using encInitRuns_pushBits true (2 * q) l
      rw [hR, hL]
      exact init_reach_B1_pairs q (encInitRuns l) _

private theorem init_reach_C1_ones :
    ∀ (n : ℕ) (L R : ListBlank (Fin 2)),
      (mkInitCfg 3 1 (ListBlank.append (List.replicate n 1) L) R) [tm324]⊢*
        (mkInitCfg 3 1 L (ListBlank.append (List.replicate n 1) R))
  | 0, L, R => by
    simp only [List.replicate_zero, ListBlank.append_nil]
    exact ReachesStar.refl tm324 _
  | n + 1, L, R => by
    have hL : ListBlank.append (List.replicate (n + 1) (1 : Fin 2)) L =
        ListBlank.cons 1 (ListBlank.append (List.replicate n 1) L) := rfl
    have hR : ListBlank.append (List.replicate (n + 1) (1 : Fin 2)) R =
        ListBlank.append (List.replicate n 1) (ListBlank.cons 1 R) := by
      rw [List.replicate_add, ← ListBlank.append_append]
      rfl
    rw [hL, hR]
    exact ReachesStar.head (init_step_lb_left rfl _ _) (init_reach_C1_ones n L (ListBlank.cons 1 R))

private theorem init_reach_split1L :
    ∀ (l r : InitRList),
      (mkInitCfg 3 1 (encInitRuns l) (encInitRuns r)) [tm324]⊢*
        (mkInitCfg 3 1 (encInitRuns (initSplit1L l r).1) (encInitRuns (initSplit1L l r).2))
  | [], _ => ReachesStar.refl tm324 _
  | (false, _) :: _, _ => ReachesStar.refl tm324 _
  | (true, k) :: l, r => by
    simp only [initSplit1L]
    have h1 : (mkInitCfg 3 1 (encInitRuns ((true, k) :: l)) (encInitRuns r)) [tm324]⊢*
        (mkInitCfg 3 1 (encInitRuns l) (encInitRuns (initPushBits true (k + 1) r))) := by
      simp only [encInitRuns, initBitOf, ↓reduceIte]
      rw [encInitRuns_pushBits true (k + 1) r]
      simpa [initBitOf] using init_reach_C1_ones (k + 1) (encInitRuns l) (encInitRuns r)
    exact h1.trans (init_reach_split1L l (initPushBits true (k + 1) r))

private theorem init_split1L_not_one :
    ∀ (l r : InitRList), (initPopBit (initSplit1L l r).1).1 = false
  | [], _ => rfl
  | (false, k) :: _, _ => by cases k <;> rfl
  | (true, k) :: l, r => by
    simp only [initSplit1L]
    exact init_split1L_not_one l (initPushBits true (k + 1) r)

private theorem init_reach_Hub1_ones :
    ∀ (n : ℕ) (L R : ListBlank (Fin 2)),
      (mkInitCfg 1 1 (ListBlank.append (List.replicate n 1) L) (ListBlank.cons 1 R)) [tm324]⊢*
        (mkInitCfg 1 1 L (ListBlank.cons 1 (ListBlank.append (List.replicate n 0) R)))
  | 0, L, R => by
    simp only [List.replicate_zero, ListBlank.append_nil]
    exact ReachesStar.refl tm324 _
  | n + 1, L, R => by
    have hL : ListBlank.append (List.replicate (n + 1) (1 : Fin 2)) L =
        ListBlank.cons 1 (ListBlank.append (List.replicate n 1) L) := rfl
    have hR : ListBlank.append (List.replicate (n + 1) (0 : Fin 2)) R =
        ListBlank.append (List.replicate n 0) (ListBlank.cons 0 R) := by
      rw [List.replicate_add, ← ListBlank.append_append]
      rfl
    rw [hL, hR]
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    exact init_reach_Hub1_ones n L (ListBlank.cons 0 R)

private theorem init_reach_split1To0L :
    ∀ (l r : InitRList),
      (mkInitCfg 1 1 (encInitRuns l) (ListBlank.cons 1 (encInitRuns r))) [tm324]⊢*
        (mkInitCfg 1 1 (encInitRuns (initSplit1To0L l r).1)
          (ListBlank.cons 1 (encInitRuns (initSplit1To0L l r).2)))
  | [], _ => ReachesStar.refl tm324 _
  | (false, _) :: _, _ => ReachesStar.refl tm324 _
  | (true, k) :: l, r => by
    simp only [initSplit1To0L]
    have h1 : (mkInitCfg 1 1 (encInitRuns ((true, k) :: l)) (ListBlank.cons 1 (encInitRuns r))) [tm324]⊢*
        (mkInitCfg 1 1 (encInitRuns l) (ListBlank.cons 1 (encInitRuns (initPushBits false (k + 1) r)))) := by
      simp only [encInitRuns, initBitOf, ↓reduceIte]
      rw [encInitRuns_pushBits false (k + 1) r]
      simpa [initBitOf] using init_reach_Hub1_ones (k + 1) (encInitRuns l) (encInitRuns r)
    exact h1.trans (init_reach_split1To0L l (initPushBits false (k + 1) r))

private theorem init_split1To0L_not_one :
    ∀ (l r : InitRList), (initPopBit (initSplit1To0L l r).1).1 = false
  | [], _ => rfl
  | (false, k) :: _, _ => by cases k <;> rfl
  | (true, k) :: l, r => by
    simp only [initSplit1To0L]
    exact init_split1To0L_not_one l (initPushBits false (k + 1) r)

private theorem encInitCfg_hubOfBool (b : Bool) (l r : InitRList) :
    encInitCfg ((if b then InitMode.hub1 else InitMode.hub0), l, r) =
      mkInitCfg 1 (initBitOf b) (encInitRuns l) (encInitRuns r) := by
  cases b <;> rfl

private theorem init_reach_R1 (l r : InitRList) (hr : (initPopBit r).1 = false) :
    let sw := initSplit1L l (initPushBits true 1 (initPopBit r).2)
    let l1 := initPopBit sw.1
    let l2 := initPopBit l1.2
    let mOut := if l2.1 then InitMode.hub1 else InitMode.hub0
    (encInitCfg (.hub0, l, r)) [tm324]⊢⁺ (encInitCfg (mOut, l2.2, initPushBits true 2 sw.2)) := by
  intro sw l1 l2 mOut
  have h_in : (encInitCfg (.hub0, l, r)) [tm324]⊢⁺
      (mkInitCfg 3 1 (encInitRuns l) (encInitRuns (initPushBits true 1 (initPopBit r).2))) := by
    dsimp only [encInitCfg]
    refine ReachesPlus.head (init_step_rle_right (wb := true) rfl l r) ?_
    rw [hr]
    change (mkInitCfg 2 0 (encInitRuns (initPushBits true 1 l)) (encInitRuns (initPopBit r).2)) [tm324]⊢* _
    refine ReachesStar.head (init_step_rle_left (wb := true) rfl _ _) ?_
    have hpopL : initPopBit (initPushBits true 1 l) = (true, l) := by
      cases l with
      | nil => rfl
      | cons hd tl =>
        rcases hd with ⟨b0, k0⟩
        cases b0 <;> simp [initPushBits, initPopBit]
    have hpopL1 : (initPopBit (initPushBits true 1 l)).1 = true := by rw [hpopL]
    have hpopL2 : (initPopBit (initPushBits true 1 l)).2 = l := by rw [hpopL]
    rw [hpopL1, hpopL2]
    exact ReachesStar.refl tm324 _
  have h_sw := init_reach_split1L l (initPushBits true 1 (initPopBit r).2)
  have hl1 : l1.1 = false := init_split1L_not_one l (initPushBits true 1 (initPopBit r).2)
  have h_out : (mkInitCfg 3 1 (encInitRuns sw.1) (encInitRuns sw.2)) [tm324]⊢*
      (encInitCfg (mOut, l2.2, initPushBits true 2 sw.2)) := by
    rw [encInitCfg_hubOfBool l2.1 l2.2 (initPushBits true 2 sw.2)]
    refine ReachesStar.head (init_step_rle_left (wb := true) rfl _ _) ?_
    change (mkInitCfg 3 (initBitOf l1.1) (encInitRuns l1.2) (encInitRuns (initPushBits true 1 sw.2))) [tm324]⊢* _
    rw [hl1]
    refine ReachesStar.head (init_step_rle_left (wb := true) rfl _ _) ?_
    rw [encInitRuns_pushBits_add true 1 1 sw.2]
  exact (h_in.trans_star h_sw).trans_star h_out

private theorem init_reach_finishAt0 (l r : InitRList) :
    (encInitCfg (.hub0, l, r)) [tm324]⊢* (encInitCfg (initFinishAt0 l r)) := by
  dsimp only [initFinishAt0]
  cases hp1 : (initPopBit r).1 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact (init_reach_R1 l r hp1).to_star
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ReachesStar.refl tm324 _

private theorem initStepD1_sound (ld rd : InitRList) :
    (encInitCfg (.modeD1, ld, rd)) [tm324]⊢⁺ (encInitCfg (initStepD1 ld rd)) := by
  dsimp only [initStepD1]
  cases hd1 : (initPopBit rd).1 with
  | true =>
    simp only [↓reduceIte]
    dsimp only [encInitCfg]
    refine ReachesPlus.head (init_step_rle_right (wb := false) rfl ld rd) ?_
    rw [hd1]
    change (mkInitCfg 4 1 (encInitRuns (initPushBits false 1 ld)) (encInitRuns (initPopBit rd).2)) [tm324]⊢* _
    refine ReachesStar.head (init_step_rle_left (wb := true) rfl _ _) ?_
    have hpop0 : encInitRuns (initPopBit (initPushBits false 1 ld)).2 = encInitRuns ld ∧
        initBitOf (initPopBit (initPushBits false 1 ld)).1 = 0 := by
      have hcons : encInitRuns (initPushBits false 1 ld) = ListBlank.cons 0 (encInitRuns ld) := by
        rw [encInitRuns_pushBits false 1 ld]
        rfl
      have hcons2 := encInitRuns_popBit (initPushBits false 1 ld)
      rw [hcons] at hcons2
      exact ⟨by simpa using congrArg ListBlank.tail hcons2.symm,
        by simpa using congrArg ListBlank.head hcons2.symm⟩
    rw [hpop0.1, hpop0.2]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd2 : (initPopBit (initPopBit rd).2).1 with
    | true =>
      simp only [↓reduceIte]
      dsimp only [encInitCfg]
      refine ReachesPlus.head (init_step_rle_right (wb := false) rfl ld rd) ?_
      rw [hd1]
      change (mkInitCfg 4 0 (encInitRuns (initPushBits false 1 ld)) (encInitRuns (initPopBit rd).2)) [tm324]⊢* _
      refine ReachesStar.head (init_step_rle_right (wb := true) rfl _ _) ?_
      rw [hd2]
      exact ReachesStar.refl tm324 _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h3 : (encInitCfg (.modeD1, ld, rd)) [tm324]⊢⁺
          (encInitCfg ((if (initPopBit (initPopBit (initPopBit rd).2).2).1 then InitMode.hub1 else InitMode.hub0),
            initPushBits true 2 (initPushBits false 1 ld),
            (initPopBit (initPopBit (initPopBit rd).2).2).2)) := by
        rw [encInitCfg_hubOfBool]
        dsimp only [encInitCfg]
        refine ReachesPlus.head (init_step_rle_right (wb := false) rfl ld rd) ?_
        rw [hd1]
        change (mkInitCfg 4 0 (encInitRuns (initPushBits false 1 ld)) (encInitRuns (initPopBit rd).2)) [tm324]⊢* _
        refine ReachesStar.head (init_step_rle_right (wb := true) rfl _ _) ?_
        rw [hd2]
        change (mkInitCfg 0 0 (encInitRuns (initPushBits true 1 (initPushBits false 1 ld)))
          (encInitRuns (initPopBit (initPopBit rd).2).2)) [tm324]⊢* _
        refine ReachesStar.head (init_step_rle_right (wb := true) rfl _ _) ?_
        rw [encInitRuns_pushBits_add true 1 1 (initPushBits false 1 ld)]
      cases hd3 : (initPopBit (initPopBit (initPopBit rd).2).2).1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [hd3] at h3
        simp only [Bool.false_eq_true, ↓reduceIte] at h3
        exact h3.trans_star (init_reach_finishAt0 _ _)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hd3] at h3
        simp only [↓reduceIte] at h3
        exact h3

private theorem stepInitBase_sound {s s' : InitState}
    (h : stepInitBase s = some s') :
    (encInitCfg s) [tm324]⊢⁺ (encInitCfg s') := by
  rcases s with ⟨m, l, r⟩
  cases m with
  | halt => simp [stepInitBase] at h
  | modeD1 =>
    simp only [stepInitBase, Option.some.injEq] at h
    subst h
    exact initStepD1_sound l r
  | hub0 =>
    simp only [stepInitBase] at h
    cases hp1 : (initPopBit r).1 with
    | false =>
      rw [hp1] at h
      simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
      subst h
      dsimp only [initFinishAt0]
      simp only [hp1, Bool.not_false, ↓reduceIte]
      exact init_reach_R1 l r hp1
    | true =>
      rw [hp1] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have h_in : (encInitCfg (.hub0, l, r)) [tm324]⊢⁺
          (mkInitCfg 2 1 (encInitRuns (initPushBits true 1 l)) (encInitRuns (initPopBit r).2)) := by
        dsimp only [encInitCfg]
        refine ReachesPlus.head (init_step_rle_right (wb := true) rfl l r) ?_
        rw [hp1]
        exact ReachesStar.refl tm324 _
      set sw11 := initSplit11 (initPushBits true 1 l) (initPopBit r).2
      have h_sw11 := init_reach_split11 (initPushBits true 1 l) (initPopBit r).2
      cases hr1 : (initPopBit sw11.2).1 with
      | false =>
        rw [hr1] at h
        simp only [Bool.not_false, ↓reduceIte] at h
        have h_r2 : (mkInitCfg 2 1 (encInitRuns sw11.1) (encInitRuns sw11.2)) [tm324]⊢*
            (encInitCfg ((if (initPopBit (initPopBit sw11.2).2).1 then InitMode.hub1 else InitMode.hub0),
              initPushBits true 2 sw11.1, (initPopBit (initPopBit sw11.2).2).2)) := by
          rw [encInitCfg_hubOfBool]
          refine ReachesStar.head (init_step_rle_right (wb := true) rfl _ _) ?_
          rw [hr1]
          change (mkInitCfg 0 0 (encInitRuns (initPushBits true 1 sw11.1)) (encInitRuns (initPopBit sw11.2).2)) [tm324]⊢* _
          refine ReachesStar.head (init_step_rle_right (wb := true) rfl _ _) ?_
          rw [encInitRuns_pushBits_add true 1 1 sw11.1]
        have h_base := (h_in.trans_star h_sw11).trans_star h_r2
        cases hr2 : (initPopBit (initPopBit sw11.2).2).1 with
        | false =>
          rw [hr2] at h h_base
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h_base
          subst h
          exact h_base.trans_star (init_reach_finishAt0 _ _)
        | true =>
          rw [hr2] at h h_base
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h_base
          subst h
          exact h_base
      | true =>
        rw [hr1] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have h_to_d1 : (encInitCfg (.hub0, l, r)) [tm324]⊢⁺
            (encInitCfg (.modeD1, initPushBits true 1 sw11.1, (initPopBit sw11.2).2)) := by
          have h1 : (mkInitCfg 2 1 (encInitRuns sw11.1) (encInitRuns sw11.2)) [tm324]⊢*
              (encInitCfg (.modeD1, initPushBits true 1 sw11.1, (initPopBit sw11.2).2)) := by
            dsimp only [encInitCfg]
            refine ReachesStar.head (init_step_rle_right (wb := true) rfl _ _) ?_
            rw [hr1]
            exact ReachesStar.refl tm324 _
          exact (h_in.trans_star h_sw11).trans_star h1
        set ld0 := initPushBits true 1 sw11.1
        set rr1 := (initPopBit sw11.2).2
        cases hd1 : (initPopBit rr1).1 with
        | true =>
          rw [hd1] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          have hd_step := initStepD1_sound ld0 rr1
          dsimp only [initStepD1] at hd_step
          simp only [hd1, ↓reduceIte] at hd_step
          exact h_to_d1.trans hd_step
        | false =>
          rw [hd1] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hd2 : (initPopBit (initPopBit rr1).2).1 with
          | false =>
            rw [hd2] at h
            simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact h_to_d1.trans (initStepD1_sound ld0 rr1)
          | true =>
            rw [hd2] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hd_mid := initStepD1_sound ld0 rr1
            dsimp only [initStepD1] at hd_mid
            simp only [hd1, Bool.false_eq_true, hd2, ↓reduceIte] at hd_mid
            exact (h_to_d1.trans hd_mid).trans
              (initStepD1_sound (initPushBits true 1 (initPushBits false 1 ld0)) (initPopBit (initPopBit rr1).2).2)
  | hub1 =>
    simp only [stepInitBase] at h
    cases hp1 : (initPopBit r).1 with
    | false =>
      rw [hp1] at h
      simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
      subst h
      dsimp only [encInitCfg]
      refine ReachesPlus.head (init_step_rle_right (wb := false) rfl l r) ?_
      rw [hp1]
      exact ReachesStar.refl tm324 _
    | true =>
      rw [hp1] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hconsR : encInitRuns r = ListBlank.cons 1 (encInitRuns (initPopBit r).2) := by
        simpa [hp1, initBitOf] using encInitRuns_popBit r
      set sw := initSplit1To0L l (initPopBit r).2
      have h_sw : (encInitCfg (.hub1, l, r)) [tm324]⊢*
          (mkInitCfg 1 1 (encInitRuns sw.1) (ListBlank.cons 1 (encInitRuns sw.2))) := by
        dsimp only [encInitCfg]
        rw [hconsR]
        exact init_reach_split1To0L l (initPopBit r).2
      have hl1 : (initPopBit sw.1).1 = false := init_split1To0L_not_one l (initPopBit r).2
      have h_out : (mkInitCfg 1 1 (encInitRuns sw.1) (ListBlank.cons 1 (encInitRuns sw.2))) [tm324]⊢⁺
          (encInitCfg ((if (initPopBit sw.2).1 then InitMode.hub1 else InitMode.hub0),
            initPushBits true 3 (initPopBit sw.1).2, (initPopBit sw.2).2)) := by
        rw [encInitCfg_hubOfBool]
        have hLcons : encInitRuns sw.1 = ListBlank.cons 0 (encInitRuns (initPopBit sw.1).2) := by
          simpa [hl1, initBitOf] using encInitRuns_popBit sw.1
        have hRcons : encInitRuns sw.2 =
            ListBlank.cons (initBitOf (initPopBit sw.2).1) (encInitRuns (initPopBit sw.2).2) :=
          encInitRuns_popBit sw.2
        have hLout : encInitRuns (initPushBits true 3 (initPopBit sw.1).2) =
            ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (encInitRuns (initPopBit sw.1).2))) := by
          rw [encInitRuns_pushBits true 3 (initPopBit sw.1).2]
          rfl
        rw [hLcons, hLout]
        refine ReachesPlus.head (init_step_lb_right rfl _ _) ?_
        refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
        refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
        refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
        refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
        rw [hRcons]
        refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
        exact ReachesStar.refl tm324 _
      have h_base := h_sw.trans_plus h_out
      cases hr2 : (initPopBit sw.2).1 with
      | false =>
        rw [hr2] at h h_base
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h_base
        subst h
        exact h_base.trans_star (init_reach_finishAt0 _ _)
      | true =>
        rw [hr2] at h h_base
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h_base
        subst h
        exact h_base

private theorem init_reach_pump_one (q m : ℕ) (rest : InitRList) :
    (encInitCfg (.hub0, [], (true, 2 * q + 1) :: (false, 2) :: (true, 3) :: (false, m + 4) :: rest)) [tm324]⊢⁺
      (encInitCfg (.hub0, [], (true, 2 * (q + 3) + 1) :: (false, 2) :: (true, 3) :: (false, m) :: rest)) := by
  dsimp only [encInitCfg]
  simp only [encInitRuns, initBitOf, Bool.false_eq_true, ↓reduceIte]
  set R_rem := ListBlank.append (List.replicate (m + 1) (0 : Fin 2)) (encInitRuns rest)
  have hR_init :
      ListBlank.append (List.replicate (2 * q + 1 + 1) (1 : Fin 2))
        (ListBlank.append (List.replicate (2 + 1) 0)
          (ListBlank.append (List.replicate (3 + 1) 1)
            (ListBlank.append (List.replicate (m + 4 + 1) 0) (encInitRuns rest)))) =
      ListBlank.cons 1 (ListBlank.append (List.replicate (2 * q) 1)
        (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
          (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
            (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 R_rem))))))))))))) := by
    rw [show 2 * q + 1 + 1 = 1 + (2 * q + 1) by omega, List.replicate_add, ← ListBlank.append_append,
        List.replicate_add (m := 2 * q) (n := 1), ← ListBlank.append_append,
        show m + 4 + 1 = 4 + (m + 1) by omega, List.replicate_add (m := 4) (n := m + 1), ← ListBlank.append_append]
    rfl
  rw [hR_init]
  have h1 : (mkInitCfg 1 0 default
      (ListBlank.cons 1 (ListBlank.append (List.replicate (2 * q) 1)
        (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
          (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
            (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 R_rem))))))))))))))) [tm324]⊢⁺
      (mkInitCfg 2 1 (ListBlank.cons 1 default)
        (ListBlank.append (List.replicate (2 * q) 1)
          (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
            (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
              (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 R_rem)))))))))))))) :=
    ReachesPlus.single (init_step_lb_right rfl _ _)
  have h2 := init_reach_B1_pairs q (ListBlank.cons 1 default)
    (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
      (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
        (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 R_rem))))))))))))
  set L_q := ListBlank.append (List.replicate (2 * q) (1 : Fin 2)) (ListBlank.cons 1 default)
  have h42 : (mkInitCfg 2 1 L_q
      (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
        (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
          (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 R_rem))))))))))))) [tm324]⊢*
      (mkInitCfg 3 1
        (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L_q))))
        (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
          (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 R_rem))))))))) := by
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_right rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    exact ReachesStar.refl tm324 _
  have hL_c : ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L_q))) =
      ListBlank.append (List.replicate (2 * q + 5) 1) default := by
    dsimp only [L_q]
    rw [show 2 * q + 5 = 4 + (2 * q + 1) by omega, List.replicate_add, ← ListBlank.append_append,
        List.replicate_add (m := 2 * q) (n := 1), ← ListBlank.append_append]
    rfl
  rw [hL_c] at h42
  set R_c := ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 R_rem)))))))
  have h_swC := init_reach_C1_ones (2 * q + 5) default R_c
  have h_exit : (mkInitCfg 3 1 default (ListBlank.append (List.replicate (2 * q + 5) 1) R_c)) [tm324]⊢*
      (mkInitCfg 1 0 default
        (ListBlank.append (List.replicate (2 * (q + 3) + 1 + 1) 1)
          (ListBlank.append (List.replicate (2 + 1) 0)
            (ListBlank.append (List.replicate (3 + 1) 1) R_rem)))) := by
    have hdef0 : (default : ListBlank (Fin 2)) = ListBlank.cons 0 (ListBlank.cons 0 default) := by
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default]
    have hR_end :
        ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.append (List.replicate (2 * q + 5) 1) R_c)) =
        ListBlank.append (List.replicate (2 * (q + 3) + 1 + 1) 1)
          (ListBlank.append (List.replicate (2 + 1) 0)
            (ListBlank.append (List.replicate (3 + 1) 1) R_rem)) := by
      dsimp only [R_c]
      rw [show 2 * (q + 3) + 1 + 1 = 2 + ((2 * q + 5) + 1) by omega,
          List.replicate_add (m := 2) (n := (2 * q + 5) + 1), ← ListBlank.append_append,
          List.replicate_add (m := 2 * q + 5) (n := 1), ← ListBlank.append_append]
      rfl
    conv_lhs => rw [hdef0]
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    refine ReachesStar.head (init_step_lb_left rfl _ _) ?_
    rw [hR_end]
  exact (((h1.trans_star h2).trans_star h42).trans_star h_swC).trans_star h_exit

private theorem init_reach_pump_iter :
    ∀ (K q rem : ℕ) (rest : InitRList),
      (encInitCfg (.hub0, [], (true, 2 * q + 1) :: (false, 2) :: (true, 3) :: (false, rem + 4 * K) :: rest)) [tm324]⊢*
        (encInitCfg (.hub0, [], (true, 2 * (q + 3 * K) + 1) :: (false, 2) :: (true, 3) :: (false, rem) :: rest))
  | 0, _, _, _ => by
    simp only [Nat.mul_zero, Nat.add_zero]
    exact ReachesStar.refl tm324 _
  | K + 1, q, rem, rest => by
    rw [show rem + 4 * (K + 1) = (rem + 4 * K) + 4 by omega,
        show 2 * (q + 3 * (K + 1)) + 1 = 2 * ((q + 3) + 3 * K) + 1 by omega]
    exact (init_reach_pump_one q (rem + 4 * K) rest).to_star.trans (init_reach_pump_iter K (q + 3) rem rest)

private theorem initTryPump_sound {l r : InitRList} {s' : InitState}
    (h : initTryPump l r = some s') :
    (encInitCfg (.hub0, l, r)) [tm324]⊢⁺ (encInitCfg s') := by
  unfold initTryPump at h
  rcases l with _ | ⟨hdL, tlL⟩
  · rcases r with _ | ⟨⟨b0, k0⟩, _ | ⟨⟨b1, k1⟩, _ | ⟨⟨b2, k2⟩, _ | ⟨⟨b3, k3⟩, rest⟩⟩⟩⟩
    · simp at h
    · simp at h
    · simp at h
    · simp at h
    · cases b0
      · simp at h
      · cases b1
        · rcases k1 with _ | _ | _ | k1'
          · simp at h
          · simp at h
          · cases b2
            · simp at h
            · rcases k2 with _ | _ | _ | _ | k2'
              · simp at h
              · simp at h
              · simp at h
              · cases b3
                · by_cases hcond : (k0 >= 1 && k0 % 2 == 1 && k3 >= 4) = true
                  · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                    rcases hcond with ⟨⟨hk0_ge, hk0_odd⟩, hk3_ge⟩
                    set q := (k0 - 1) / 2
                    set K := k3 / 4
                    set rem := k3 - 4 * K
                    obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
                    have hk0_eq : k0 = 2 * q + 1 := by omega
                    have hk3_eq : k3 = (rem + 4 * K') + 4 := by omega
                    have hk0_out : k0 + 6 * K = 2 * ((q + 3) + 3 * K') + 1 := by omega
                    conv_lhs => rw [hk0_eq, hk3_eq]
                    rw [hk0_out]
                    exact (init_reach_pump_one q (rem + 4 * K') rest).trans_star
                      (init_reach_pump_iter K' (q + 3) rem rest)
                  · simp [hcond] at h
                · simp at h
              · simp at h
          · simp at h
        · simp at h
  · simp at h

theorem stepInit_sound {s s' : InitState} (h : stepInit s = some s') :
    (encInitCfg s) [tm324]⊢⁺ (encInitCfg s') := by
  rcases s with ⟨m, l, r⟩
  cases m with
  | hub0 =>
    simp only [stepInit] at h
    cases hp : initTryPump l r with
    | some sp =>
      rw [hp] at h
      simp only [Option.some.injEq] at h
      subst h
      exact initTryPump_sound hp
    | none =>
      rw [hp] at h
      exact stepInitBase_sound h
  | hub1 => exact stepInitBase_sound h
  | modeD1 => exact stepInitBase_sound h
  | halt => exact stepInitBase_sound h

theorem stepInitN_sound :
    ∀ (n : ℕ) (s s' : InitState), stepInitN n s = some s' →
      (encInitCfg s) [tm324]⊢* (encInitCfg s')
  | 0, s, s', h => by
    simp only [stepInitN, Option.some.injEq] at h
    subst h
    exact ReachesStar.refl tm324 _
  | n + 1, s, s', h => by
    simp only [stepInitN] at h
    cases hs : stepInit s with
    | none => rw [hs] at h; simp at h
    | some sm =>
      rw [hs] at h
      exact (stepInit_sound hs).to_star.trans (stepInitN_sound n sm s' h)

/-- Blank-tape 1-step entry `A0 → 1RB` into `initStart = (.hub0, [(true, 0)], [])`. -/
private theorem init_entry_step :
    step tm324 (init []) = some (encInitCfg initStart) := by
  rfl

/-- Blank-tape reachability for any `n` steps of `stepInitN` from `initStart`. -/
theorem init_reaches_stepInitN (n : ℕ) (s' : InitState)
    (h : stepInitN n initStart = some s') :
    (init []) [tm324]⊢⁺ (encInitCfg s') :=
  ReachesPlus.head init_entry_step (stepInitN_sound n initStart s' h)

def rlistToBits : InitRList → List (Fin 2)
  | [] => []
  | (b, k) :: ts => List.replicate (k + 1) (initBitOf b) ++ rlistToBits ts

private theorem encInitRuns_eq_rlistToBits :
    ∀ ts : InitRList, encInitRuns ts = (rlistToBits ts) +> (default : zB)
  | [] => rfl
  | (b, k) :: ts => by
    simp only [encInitRuns, rlistToBits, encInitRuns_eq_rlistToBits ts, ListBlank.append_append]

private theorem list_replicate_one_eq_pow :
    ∀ n : ℕ, List.replicate n (1 : Fin 2) = ([1] : List (Fin 2)) ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, BusyBeaver.pow_succ_list, List.cons_append, List.nil_append,
      list_replicate_one_eq_pow n]

/-- Concrete tail runs at `m = 119` (`raw = 1,645,514`, `lead1 = 1872 = 2 * 936`, `tail.length = 97`). -/
def initTail119 : InitRList :=
  [(false, 2), (true, 3), (false, 2), (true, 10), (false, 7), (true, 3), (false, 15),
   (true, 3), (false, 17), (true, 7), (false, 9), (true, 7)]

/-- Initial valid dominant-wall state `s₀` reached from the blank tape at `m = 119`. -/
def s₀ : SegState := (.even, 936, rlistToBits initTail119)

theorem valid_s₀ : ValidSeg s₀ := by
  unfold ValidSeg s₀ wallLen
  decide

theorem init_reaches_segmented_system_tm324 : (init []) [tm324]⊢⁺ evalCfg s₀ := by
  have h1 := init_reaches_stepInitN 119 (.hub0, [], (true, 1871) :: initTail119) rfl
  have heq : encInitCfg (.hub0, [], (true, 1871) :: initTail119) = evalCfg s₀ := by
    rw [s₀, evalCfg_eq_hub0_324]
    simp only [encInitCfg, mkInitCfg, encInitRuns, initBitOf, ↓reduceIte,
      wallLen, encInitRuns_eq_rlistToBits, list_replicate_one_eq_pow]
  rw [heq] at h1
  exact h1

end BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD
