/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Core Bit-Stack Transducer, `pushTrim`, `List.rec` Sweep & Global Density `D172` (`SolutionPart0`)

Self-contained baseline module for `797:#232 / 608:#172`
(`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`,
`m_1rb0re_1lc0ra_1ld0lc_0le0lb_1ra1rf_0lchhh`).

Provides:
1. Canonical transition table `tm172`, 6-state raw micro-step `step172` with `pushTrim`
   (normalizing trailing blank `false` at empty half-tapes via `ListBlank.cons_default`),
   and exact raw-TM soundness (`step172_sound`, `step172_reachesPlus`, `step172_halt`).
2. 1-step monotone global flips density potential `D172` (`D172_step_le`) verified over
   all 108 boundary/state contexts (`cD_ok` by kernel `decide`), giving bilateral
   `bs.length ≤ 4 * ones bs + 8` at both `l = []` and `r = []`.
3. Direct structural `List.rec` multi-step `C1` sweep at `r = []` (`sweep_C1_Rempty`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH

/-! ## 1. Canonical Machine & `pushTrim` Micro-Step Transducer -/

/-- Transition table for `797:#232 / 608:#172` (`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`). -/
def tm172 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => none

/-- Six machine control states (nullary constructors only). -/
inductive Q172 where
  | qA
  | qB
  | qC
  | qD
  | qE
  | qF
  deriving DecidableEq

/-- Optional head-adjacent bit (`none` = empty half-tape, `b0` = `false`, `b1` = `true`). -/
inductive OptBit where
  | none
  | b0
  | b1
  deriving DecidableEq

def headOpt : List Bool → OptBit
  | [] => .none
  | false :: _ => .b0
  | true :: _ => .b1

def optToBool : OptBit → Bool
  | .none => false
  | .b0 => false
  | .b1 => true

def qToFin6 : Q172 → Fin 6
  | .qA => 0
  | .qB => 1
  | .qC => 2
  | .qD => 3
  | .qE => 4
  | .qF => 5

/-- Bit-stack configuration of `E1=232` (`hd` head bit, `l` and `r` half-tapes nearest head first). -/
structure State172 where
  q : Q172
  hd : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq

/-- Push a bit onto a half-tape, trimming a `false` pushed onto `[]`. -/
def pushTrim (b : Bool) (xs : List Bool) : List Bool :=
  match b, xs with
  | false, [] => []
  | b, xs => b :: xs

/-- Pop head-nearest bit (`[]` models the infinite blank tail `false`). -/
def popB : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

/-- Transition rule `(write, moveRight, nextQ)` or `none` on halt `(qF, true)`. -/
def rule172 : Q172 → Bool → Option (Bool × Bool × Q172)
  | .qA, false => some (true, true, .qB)
  | .qA, true  => some (false, true, .qE)
  | .qB, false => some (true, false, .qC)
  | .qB, true  => some (false, true, .qA)
  | .qC, false => some (true, false, .qD)
  | .qC, true  => some (false, false, .qC)
  | .qD, false => some (false, false, .qE)
  | .qD, true  => some (false, false, .qB)
  | .qE, false => some (true, true, .qA)
  | .qE, true  => some (true, true, .qF)
  | .qF, false => some (false, false, .qC)
  | .qF, true  => none

/-- One exact micro-step on `State172` with `pushTrim`, returning `none` iff `(qF, true)`. -/
def step172 (s : State172) : Option State172 :=
  match rule172 s.q s.hd with
  | none => none
  | some (w, true, nq) =>
    let (nhd, nr) := popB s.r
    some ⟨nq, nhd, pushTrim w s.l, nr⟩
  | some (w, false, nq) =>
    let (nhd, nl) := popB s.l
    some ⟨nq, nhd, nl, pushTrim w s.r⟩

/-! ## 2. Tape Encoding & Raw-TM Soundness -/

def toBit : Bool → Fin 2
  | false => 0
  | true => 1

def pushBits : List Bool → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], t => t
  | b :: bs, t => ListBlank.cons (toBit b) (pushBits bs t)

def encHalf172 (bs : List Bool) : ListBlank (Fin 2) :=
  pushBits bs default

def enc172 (s : State172) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (qToFin6 s.q), ⟨toBit s.hd, encHalf172 s.l, encHalf172 s.r⟩⟩

def ones : List Bool → ℕ
  | [] => 0
  | false :: rest => ones rest
  | true :: rest => 1 + ones rest

private theorem cons_zero_default :
    ListBlank.cons (0 : Fin 2) (default : ListBlank (Fin 2)) = default := by
  apply ListBlank.ext
  intro i
  cases i with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons, ListBlank.head_default]
  | succ i => simp [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.tail_default]

theorem encHalf172_pushTrim (b : Bool) (xs : List Bool) :
    encHalf172 (pushTrim b xs) = ListBlank.cons (toBit b) (encHalf172 xs) := by
  cases b with
  | false =>
    cases xs with
    | nil => exact cons_zero_default.symm
    | cons x rest => rfl
  | true =>
    cases xs <;> rfl

private theorem head_encHalf172 (l : List Bool) :
    (encHalf172 l).head = toBit (popB l).1 := by
  cases l with
  | nil => rfl
  | cons b bs => exact ListBlank.head_cons (toBit b) (encHalf172 bs)

private theorem tail_encHalf172 (l : List Bool) :
    (encHalf172 l).tail = encHalf172 (popB l).2 := by
  cases l with
  | nil => rfl
  | cons b bs => exact ListBlank.tail_cons (toBit b) (encHalf172 bs)

private theorem step_R_any {q q' : Fin 6} {hd w : Fin 2}
    {l r : ListBlank (Fin 2)} (h : tm172 q hd = some (some q', Stmt.write w Dir.right)) :
    step tm172 ⟨some q, ⟨hd, l, r⟩⟩ = some ⟨some q', ⟨r.head, ListBlank.cons w l, r.tail⟩⟩ := by
  change (tm172 q hd).map _ = _
  rw [h]
  rfl

private theorem step_L_any {q q' : Fin 6} {hd w : Fin 2}
    {l r : ListBlank (Fin 2)} (h : tm172 q hd = some (some q', Stmt.write w Dir.left)) :
    step tm172 ⟨some q, ⟨hd, l, r⟩⟩ = some ⟨some q', ⟨l.head, l.tail, ListBlank.cons w r⟩⟩ := by
  change (tm172 q hd).map _ = _
  rw [h]
  rfl

private theorem rule172_tm172_R {q nq : Q172} {hd w : Bool}
    (h : rule172 q hd = some (w, true, nq)) :
    tm172 (qToFin6 q) (toBit hd) = some (some (qToFin6 nq), Stmt.write (toBit w) Dir.right) := by
  cases q <;> cases hd <;> simp [rule172] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

private theorem rule172_tm172_L {q nq : Q172} {hd w : Bool}
    (h : rule172 q hd = some (w, false, nq)) :
    tm172 (qToFin6 q) (toBit hd) = some (some (qToFin6 nq), Stmt.write (toBit w) Dir.left) := by
  cases q <;> cases hd <;> simp [rule172] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

/-- Every `some s'` arm of `step172` is an exact 1-step raw TM transition on `tm172`. -/
theorem step172_sound (s s' : State172) (h : step172 s = some s') :
    step tm172 (enc172 s) = some (enc172 s') := by
  rcases s with ⟨q, hd, l, r⟩
  unfold step172 at h
  cases hr : rule172 q hd with
  | none => rw [hr] at h; cases h
  | some triple =>
    rcases triple with ⟨w, dir, nq⟩
    rw [hr] at h
    cases dir with
    | false =>
      simp only [Option.some.injEq] at h
      subst h
      have htm := rule172_tm172_L hr
      simp only [enc172]
      rw [step_L_any htm, head_encHalf172, tail_encHalf172, encHalf172_pushTrim]
    | true =>
      simp only [Option.some.injEq] at h
      subst h
      have htm := rule172_tm172_R hr
      simp only [enc172]
      rw [step_R_any htm, head_encHalf172, tail_encHalf172, encHalf172_pushTrim]

theorem step172_reachesPlus {s s' : State172} (h : step172 s = some s') :
    (enc172 s) [tm172]⊢⁺ enc172 s' := by
  have hs := step172_sound s s' h
  have h1 : ReachesIn tm172 1 (enc172 s) (enc172 s') := by
    unfold ReachesIn
    rw [multiStep_of_step hs]
    rfl
  exact ReachesIn.to_plus (by decide) h1

/-- When `step172 s = none`, `enc172 s` is immediately halted (`(qF, true)`). -/
theorem step172_halt (s : State172) (h : step172 s = none) :
    (step tm172 (enc172 s)).isNone := by
  rcases s with ⟨q, hd, l, r⟩
  cases q <;> cases hd <;> simp [step172, rule172] at h
  rfl

/-! ## 3. Global Tape-Flips Potential `D172` & 1-Step Monotonicity -/

def bitDiff (a b : Bool) : ℕ :=
  if a != b then 1 else 0

/-- Adjacent bit transitions from `prev` through `xs` to the trailing blank `false`. -/
def flipsHalf (prev : Bool) : List Bool → ℕ
  | [] => bitDiff prev false
  | b :: rest => bitDiff prev b + flipsHalf b rest

/-- Total adjacent bit flips across the entire infinite tape `...0, l.reverse, hd, r, 0...`. -/
def flipsTot (l : List Bool) (hd : Bool) (r : List Bool) : ℕ :=
  flipsHalf hd l + flipsHalf hd r

def cD : Q172 → OptBit → Bool → OptBit → ℕ
  | .qA, .none, false, .none => 5
  | .qA, .none, false, .b0 => 4
  | .qA, .none, false, .b1 => 4
  | .qA, .none, true, .none => 1
  | .qA, .none, true, .b0 => 1
  | .qA, .none, true, .b1 => 1
  | .qA, .b0, false, .none => 5
  | .qA, .b0, false, .b0 => 4
  | .qA, .b0, false, .b1 => 4
  | .qA, .b0, true, .none => 0
  | .qA, .b0, true, .b0 => 0
  | .qA, .b0, true, .b1 => 0
  | .qA, .b1, false, .none => 3
  | .qA, .b1, false, .b0 => 0
  | .qA, .b1, false, .b1 => 0
  | .qA, .b1, true, .none => 4
  | .qA, .b1, true, .b0 => 4
  | .qA, .b1, true, .b1 => 4
  | .qB, .none, false, .none => 5
  | .qB, .none, false, .b0 => 5
  | .qB, .none, false, .b1 => 1
  | .qB, .none, true, .none => 1
  | .qB, .none, true, .b0 => 1
  | .qB, .none, true, .b1 => 2
  | .qB, .b0, false, .none => 4
  | .qB, .b0, false, .b0 => 4
  | .qB, .b0, false, .b1 => 0
  | .qB, .b0, true, .none => 0
  | .qB, .b0, true, .b0 => 0
  | .qB, .b0, true, .b1 => 0
  | .qB, .b1, false, .none => 4
  | .qB, .b1, false, .b0 => 4
  | .qB, .b1, false, .b1 => 0
  | .qB, .b1, true, .none => 4
  | .qB, .b1, true, .b0 => 4
  | .qB, .b1, true, .b1 => 4
  | .qC, .none, false, .none => 5
  | .qC, .none, false, .b0 => 5
  | .qC, .none, false, .b1 => 2
  | .qC, .none, true, .none => 1
  | .qC, .none, true, .b0 => 0
  | .qC, .none, true, .b1 => 4
  | .qC, .b0, false, .none => 4
  | .qC, .b0, false, .b0 => 4
  | .qC, .b0, false, .b1 => 0
  | .qC, .b0, true, .none => 1
  | .qC, .b0, true, .b0 => 0
  | .qC, .b0, true, .b1 => 4
  | .qC, .b1, false, .none => 4
  | .qC, .b1, false, .b0 => 4
  | .qC, .b1, false, .b1 => 0
  | .qC, .b1, true, .none => 2
  | .qC, .b1, true, .b0 => 0
  | .qC, .b1, true, .b1 => 4
  | .qD, .none, false, .none => 5
  | .qD, .none, false, .b0 => 3
  | .qD, .none, false, .b1 => 3
  | .qD, .none, true, .none => 1
  | .qD, .none, true, .b0 => 0
  | .qD, .none, true, .b1 => 4
  | .qD, .b0, false, .none => 3
  | .qD, .b0, false, .b0 => 0
  | .qD, .b0, false, .b1 => 0
  | .qD, .b0, true, .none => 1
  | .qD, .b0, true, .b0 => 0
  | .qD, .b0, true, .b1 => 4
  | .qD, .b1, false, .none => 2
  | .qD, .b1, false, .b0 => 0
  | .qD, .b1, false, .b1 => 0
  | .qD, .b1, true, .none => 1
  | .qD, .b1, true, .b0 => 0
  | .qD, .b1, true, .b1 => 4
  | .qE, .none, false, .none => 5
  | .qE, .none, false, .b0 => 4
  | .qE, .none, false, .b1 => 4
  | .qE, .none, true, .none => 1
  | .qE, .none, true, .b0 => 0
  | .qE, .none, true, .b1 => 5
  | .qE, .b0, false, .none => 5
  | .qE, .b0, false, .b0 => 4
  | .qE, .b0, false, .b1 => 4
  | .qE, .b0, true, .none => 1
  | .qE, .b0, true, .b0 => 0
  | .qE, .b0, true, .b1 => 5
  | .qE, .b1, false, .none => 2
  | .qE, .b1, false, .b0 => 0
  | .qE, .b1, false, .b1 => 0
  | .qE, .b1, true, .none => 1
  | .qE, .b1, true, .b0 => 0
  | .qE, .b1, true, .b1 => 5
  | .qF, .none, false, .none => 5
  | .qF, .none, false, .b0 => 4
  | .qF, .none, false, .b1 => 4
  | .qF, .none, true, .none => 5
  | .qF, .none, true, .b0 => 5
  | .qF, .none, true, .b1 => 5
  | .qF, .b0, false, .none => 5
  | .qF, .b0, false, .b0 => 4
  | .qF, .b0, false, .b1 => 4
  | .qF, .b0, true, .none => 5
  | .qF, .b0, true, .b0 => 5
  | .qF, .b0, true, .b1 => 5
  | .qF, .b1, false, .none => 2
  | .qF, .b1, false, .b0 => 0
  | .qF, .b1, false, .b1 => 0
  | .qF, .b1, true, .none => 5
  | .qF, .b1, true, .b0 => 5
  | .qF, .b1, true, .b1 => 5

/-- Global bilateral density potential `D172`: `2 * flipsTot + cD - (|l| + 1 + |r|)`. -/
def D172 (s : State172) : ℤ :=
  (2 * flipsTot s.l s.hd s.r : ℤ) + (cD s.q (headOpt s.l) s.hd (headOpt s.r) : ℤ) -
    ((s.l.length + 1 + s.r.length : ℕ) : ℤ)

private theorem flipsHalf_pushTrim (prev w : Bool) (xs : List Bool) :
    flipsHalf prev (pushTrim w xs) = bitDiff prev w + flipsHalf w xs := by
  cases w <;> cases xs with
  | nil => simp [pushTrim, flipsHalf, bitDiff]
  | cons b rest => rfl

private theorem flipsHalf_eq_headOpt (prev : Bool) (xs : List Bool) :
    flipsHalf prev xs = bitDiff prev (optToBool (headOpt xs)) +
      (match xs with | [] => 0 | b :: rest => flipsHalf b rest) := by
  cases xs with
  | nil => simp [headOpt, optToBool, flipsHalf]
  | cons b rest => cases b <;> simp [headOpt, optToBool, flipsHalf]

private theorem headOpt_pushTrim (w : Bool) (xs : List Bool) :
    headOpt (pushTrim w xs) =
      match w, headOpt xs with
      | false, .none => .none
      | false, _ => .b0
      | true, _ => .b1 := by
  cases w <;> cases xs with
  | nil => rfl
  | cons b rest => cases b <;> rfl

private theorem len_pushTrim (w : Bool) (xs : List Bool) :
    (pushTrim w xs).length = xs.length +
      (match w, headOpt xs with
       | false, .none => 0
       | _, _ => 1) := by
  cases w <;> cases xs with
  | nil => rfl
  | cons b rest => cases b <;> simp [pushTrim, headOpt]

/-- Abstract pushTrim headOpt transition for decidable table check. -/
private def pushOpt (w : Bool) (o : OptBit) : OptBit :=
  match w, o with
  | false, .none => .none
  | false, _ => .b0
  | true, _ => .b1

/-- Abstract pushTrim length delta (`0` or `1`). -/
private def pushLen (w : Bool) (o : OptBit) : ℤ :=
  match w, o with
  | false, .none => 0
  | _, _ => 1

/-- Check one abstract `(q, l1, hd, r1)` transition inequality for `D172`. -/
private def cD_edge_ok (q : Q172) (l1 : OptBit) (hd : Bool) (r1 : OptBit) : Bool :=
  match rule172 q hd with
  | none => true
  | some (w, true, nq) =>
    let bl1 := optToBool l1
    let br1 := optToBool r1
    let dflips : ℤ := (bitDiff bl1 w + bitDiff w br1 : ℕ) - (bitDiff bl1 hd + bitDiff hd br1 : ℕ)
    let nl1 := pushOpt w l1
    let dL := pushLen w l1
    match r1 with
    | .none =>
      2 * dflips + (cD nq nl1 false .none : ℤ) - (cD q l1 hd .none : ℤ) - dL ≥ 0
    | _ =>
      let nr0 := br1
      ([OptBit.none, .b0, .b1]).all fun nr1 =>
        2 * dflips + (cD nq nl1 nr0 nr1 : ℤ) - (cD q l1 hd r1 : ℤ) - (dL - 1) ≥ 0
  | some (w, false, nq) =>
    let bl1 := optToBool l1
    let br1 := optToBool r1
    let dflips : ℤ := (bitDiff bl1 w + bitDiff w br1 : ℕ) - (bitDiff bl1 hd + bitDiff hd br1 : ℕ)
    let nr1 := pushOpt w r1
    let dR := pushLen w r1
    match l1 with
    | .none =>
      2 * dflips + (cD nq .none false nr1 : ℤ) - (cD q .none hd r1 : ℤ) - dR ≥ 0
    | _ =>
      let nl0 := bl1
      ([OptBit.none, .b0, .b1]).all fun nl1 =>
        2 * dflips + (cD nq nl1 nl0 nr1 : ℤ) - (cD q l1 hd r1 : ℤ) - (dR - 1) ≥ 0

private def allQ172 : List Q172 := [.qA, .qB, .qC, .qD, .qE, .qF]
private def allOptBit : List OptBit := [.none, .b0, .b1]
private def allBool : List Bool := [false, true]

private theorem cD_all_ok :
    allQ172.all (fun q =>
      allOptBit.all (fun l1 =>
        allBool.all (fun hd =>
          allOptBit.all (fun r1 => cD_edge_ok q l1 hd r1)))) = true := by
  decide

private theorem cD_edge_holds (q : Q172) (l1 : OptBit) (hd : Bool) (r1 : OptBit) :
    cD_edge_ok q l1 hd r1 = true := by
  have h := cD_all_ok
  have hq : q ∈ allQ172 := by cases q <;> decide
  have hl1 : l1 ∈ allOptBit := by cases l1 <;> decide
  have hhd : hd ∈ allBool := by cases hd <;> decide
  have hr1 : r1 ∈ allOptBit := by cases r1 <;> decide
  rw [List.all_eq_true] at h
  have h1 := h q hq
  rw [List.all_eq_true] at h1
  have h2 := h1 l1 hl1
  rw [List.all_eq_true] at h2
  have h3 := h2 hd hhd
  rw [List.all_eq_true] at h3
  exact h3 r1 hr1

private theorem bitDiff_comm (a b : Bool) : bitDiff a b = bitDiff b a := by
  cases a <;> cases b <;> rfl

private theorem flipsTot_step_R (l r : List Bool) (hd w : Bool) :
    (flipsTot (pushTrim w l) (popB r).1 (popB r).2 : ℤ) - (flipsTot l hd r : ℤ) =
      ((bitDiff (optToBool (headOpt l)) w + bitDiff w (optToBool (headOpt r)) : ℕ) : ℤ) -
        ((bitDiff (optToBool (headOpt l)) hd + bitDiff hd (optToBool (headOpt r)) : ℕ) : ℤ) := by
  unfold flipsTot
  rw [flipsHalf_pushTrim, flipsHalf_eq_headOpt w l, flipsHalf_eq_headOpt hd l]
  rw [bitDiff_comm w (optToBool (headOpt l)), bitDiff_comm hd (optToBool (headOpt l))]
  cases r with
  | nil =>
    have h0 : optToBool (headOpt []) = false := rfl
    rw [h0]
    simp only [popB, flipsHalf]
    rw [bitDiff_comm false w]
    have hz : bitDiff false false = 0 := rfl
    omega
  | cons b rest =>
    have hb : optToBool (headOpt (b :: rest)) = b := by cases b <;> rfl
    rw [hb]
    simp only [popB, flipsHalf]
    rw [bitDiff_comm b w]
    omega

private theorem flipsTot_step_L (l r : List Bool) (hd w : Bool) :
    (flipsTot (popB l).2 (popB l).1 (pushTrim w r) : ℤ) - (flipsTot l hd r : ℤ) =
      ((bitDiff (optToBool (headOpt l)) w + bitDiff w (optToBool (headOpt r)) : ℕ) : ℤ) -
        ((bitDiff (optToBool (headOpt l)) hd + bitDiff hd (optToBool (headOpt r)) : ℕ) : ℤ) := by
  unfold flipsTot
  rw [flipsHalf_pushTrim, flipsHalf_eq_headOpt w r, flipsHalf_eq_headOpt hd r]
  cases l with
  | nil =>
    have h0 : optToBool (headOpt []) = false := rfl
    rw [h0]
    simp only [popB, flipsHalf]
    rw [bitDiff_comm hd false]
    have hz : bitDiff false false = 0 := rfl
    omega
  | cons b rest =>
    have hb : optToBool (headOpt (b :: rest)) = b := by cases b <;> rfl
    rw [hb]
    simp only [popB, flipsHalf]
    rw [bitDiff_comm hd b]
    omega

/-- Exact 1-step monotonicity of `D172` on EVERY `step172` transition (interior + extremities). -/
theorem D172_step_le {s s' : State172} (h : step172 s = some s') :
    D172 s ≤ D172 s' := by
  rcases s with ⟨q, hd, l, r⟩
  unfold step172 at h
  cases hr : rule172 q hd with
  | none => rw [hr] at h; cases h
  | some triple =>
    rcases triple with ⟨w, dir, nq⟩
    rw [hr] at h
    have hedge := cD_edge_holds q (headOpt l) hd (headOpt r)
    unfold cD_edge_ok at hedge
    rw [hr] at hedge
    cases dir with
    | true =>
      simp only [Option.some.injEq] at h
      subst h
      have hfl := flipsTot_step_R l r hd w
      have hho : headOpt (pushTrim w l) = pushOpt w (headOpt l) := headOpt_pushTrim w l
      have hlen : ((pushTrim w l).length : ℤ) = (l.length : ℤ) + pushLen w (headOpt l) := by
        have hl := len_pushTrim w l
        cases w <;> cases l with
        | nil => simp [pushTrim, pushLen, headOpt]
        | cons x xs => cases x <;> simp [pushTrim, pushLen, headOpt]
      cases r with
      | nil =>
        have h0 : headOpt ([] : List Bool) = .none := rfl
        rw [h0] at hedge
        dsimp only at hedge
        have hedge' := of_decide_eq_true hedge
        unfold D172
        dsimp only [popB]
        rw [hho, h0]
        rw [h0] at hfl
        simp only [popB, List.length_nil] at hfl ⊢
        omega
      | cons b rest =>
        have hmem : headOpt rest ∈ [OptBit.none, .b0, .b1] := by
          cases headOpt rest <;> decide
        cases b with
        | false =>
          have hb : headOpt (false :: rest) = .b0 := rfl
          rw [hb] at hedge hfl
          dsimp only at hedge
          rw [List.all_eq_true] at hedge
          have hsub := of_decide_eq_true (hedge (headOpt rest) hmem)
          simp only [optToBool] at hsub hfl
          unfold D172
          dsimp only [popB]
          rw [hho, hb]
          simp only [popB, List.length_cons] at hfl ⊢
          omega
        | true =>
          have hb : headOpt (true :: rest) = .b1 := rfl
          rw [hb] at hedge hfl
          dsimp only at hedge
          rw [List.all_eq_true] at hedge
          have hsub := of_decide_eq_true (hedge (headOpt rest) hmem)
          simp only [optToBool] at hsub hfl
          unfold D172
          dsimp only [popB]
          rw [hho, hb]
          simp only [popB, List.length_cons] at hfl ⊢
          omega
    | false =>
      simp only [Option.some.injEq] at h
      subst h
      have hfl := flipsTot_step_L l r hd w
      have hho : headOpt (pushTrim w r) = pushOpt w (headOpt r) := headOpt_pushTrim w r
      have hlen : ((pushTrim w r).length : ℤ) = (r.length : ℤ) + pushLen w (headOpt r) := by
        have hl := len_pushTrim w r
        cases w <;> cases r with
        | nil => simp [pushTrim, pushLen, headOpt]
        | cons x xs => cases x <;> simp [pushTrim, pushLen, headOpt]
      cases l with
      | nil =>
        have h0 : headOpt ([] : List Bool) = .none := rfl
        rw [h0] at hedge
        dsimp only at hedge
        have hedge' := of_decide_eq_true hedge
        unfold D172
        dsimp only [popB]
        rw [hho, h0]
        rw [h0] at hfl
        simp only [popB, List.length_nil] at hfl ⊢
        omega
      | cons b rest =>
        have hmem : headOpt rest ∈ [OptBit.none, .b0, .b1] := by
          cases headOpt rest <;> decide
        cases b with
        | false =>
          have hb : headOpt (false :: rest) = .b0 := rfl
          rw [hb] at hedge hfl
          dsimp only at hedge
          rw [List.all_eq_true] at hedge
          have hsub := of_decide_eq_true (hedge (headOpt rest) hmem)
          simp only [optToBool] at hsub hfl
          unfold D172
          dsimp only [popB]
          rw [hho, hb]
          simp only [popB, List.length_cons] at hfl ⊢
          omega
        | true =>
          have hb : headOpt (true :: rest) = .b1 := rfl
          rw [hb] at hedge hfl
          dsimp only at hedge
          rw [List.all_eq_true] at hedge
          have hsub := of_decide_eq_true (hedge (headOpt rest) hmem)
          simp only [optToBool] at hsub hfl
          unfold D172
          dsimp only [popB]
          rw [hho, hb]
          simp only [popB, List.length_cons] at hfl ⊢
          omega

/-! ## 4. Density Consequences of `D172 ≥ 0` at Both Extremities -/

theorem flipsHalf_le_two_ones (prev : Bool) (xs : List Bool) :
    flipsHalf prev xs ≤ 2 * ones xs + bitDiff prev false := by
  induction xs generalizing prev with
  | nil => simp [flipsHalf, ones]
  | cons b rest ih =>
    have hrec := ih b
    cases prev <;> cases b <;> simp [flipsHalf, ones, bitDiff] at hrec ⊢ <;> omega

private theorem cD_le_five (q : Q172) (l1 : OptBit) (hd : Bool) (r1 : OptBit) :
    cD q l1 hd r1 ≤ 5 := by
  have hall :
      allQ172.all (fun q =>
        allOptBit.all (fun l1 =>
          allBool.all (fun hd =>
            allOptBit.all (fun r1 => decide (cD q l1 hd r1 ≤ 5))))) = true := by
    decide
  have hq : q ∈ allQ172 := by cases q <;> decide
  have hl1 : l1 ∈ allOptBit := by cases l1 <;> decide
  have hhd : hd ∈ allBool := by cases hd <;> decide
  have hr1 : r1 ∈ allOptBit := by cases r1 <;> decide
  rw [List.all_eq_true] at hall
  have h1 := hall q hq; rw [List.all_eq_true] at h1
  have h2 := h1 l1 hl1; rw [List.all_eq_true] at h2
  have h3 := h2 hd hhd; rw [List.all_eq_true] at h3
  exact of_decide_eq_true (h3 r1 hr1)

theorem len_le_of_D172_L (s : State172) (hl : s.l = []) (hD : D172 s ≥ 0) :
    s.r.length ≤ 4 * ones s.r + 8 := by
  rcases s with ⟨q, hd, l, r⟩
  simp only at hl
  subst hl
  unfold D172 flipsTot at hD
  have h1 := flipsHalf_le_two_ones hd r
  have h2 : flipsHalf hd [] = bitDiff hd false := rfl
  have h3 : bitDiff hd false ≤ 1 := by cases hd <;> decide
  have h4 := cD_le_five q (headOpt []) hd (headOpt r)
  dsimp only at hD ⊢
  simp only [List.length_nil] at hD
  omega

theorem len_le_of_D172_R (s : State172) (hr : s.r = []) (hD : D172 s ≥ 0) :
    s.l.length ≤ 4 * ones s.l + 8 := by
  rcases s with ⟨q, hd, l, r⟩
  simp only at hr
  subst hr
  unfold D172 flipsTot at hD
  have h1 := flipsHalf_le_two_ones hd l
  have h2 : flipsHalf hd [] = bitDiff hd false := rfl
  have h3 : bitDiff hd false ≤ 1 := by cases hd <;> decide
  have h4 := cD_le_five q (headOpt l) hd (headOpt [])
  dsimp only at hD ⊢
  simp only [List.length_nil] at hD
  omega

/-! ## 5. Direct Structural `List.rec` Multi-Step `C1` Sweep at `r = []` -/

/-- Structural `List.rec` induction over `l : List Bool`: starting at `(qC, true, l, [])`,
`tm172` executes `C1 → 0LC` (with `pushTrim false [] = []`) across all leading `true`s of `l`,
reaching `(qC, false, l', [])` in `≥ 1` raw micro-steps while preserving `D172`. -/
theorem sweep_C1_Rempty (l : List Bool) :
    ∃ l' : List Bool,
      ((enc172 ⟨.qC, true, l, []⟩) [tm172]⊢⁺ enc172 ⟨.qC, false, l', []⟩) ∧
      D172 ⟨.qC, true, l, []⟩ ≤ D172 ⟨.qC, false, l', []⟩ := by
  induction l with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · exact step172_reachesPlus (s := ⟨.qC, true, [], []⟩) (s' := ⟨.qC, false, [], []⟩) rfl
    · exact D172_step_le (s := ⟨.qC, true, [], []⟩) (s' := ⟨.qC, false, [], []⟩) rfl
  | cons b bs ih =>
    cases b with
    | false =>
      refine ⟨bs, ?_, ?_⟩
      · exact step172_reachesPlus (s := ⟨.qC, true, false :: bs, []⟩) (s' := ⟨.qC, false, bs, []⟩) rfl
      · exact D172_step_le (s := ⟨.qC, true, false :: bs, []⟩) (s' := ⟨.qC, false, bs, []⟩) rfl
    | true =>
      obtain ⟨l', hplus, hD⟩ := ih
      have h1 : (enc172 ⟨.qC, true, true :: bs, []⟩) [tm172]⊢⁺ enc172 ⟨.qC, true, bs, []⟩ :=
        step172_reachesPlus (s := ⟨.qC, true, true :: bs, []⟩) (s' := ⟨.qC, true, bs, []⟩) rfl
      have hD1 : D172 ⟨.qC, true, true :: bs, []⟩ ≤ D172 ⟨.qC, true, bs, []⟩ :=
        D172_step_le (s := ⟨.qC, true, true :: bs, []⟩) (s' := ⟨.qC, true, bs, []⟩) rfl
      exact ⟨l', ReachesPlus.trans h1 hplus, le_trans hD1 hD⟩

end BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH
