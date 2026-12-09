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
# Core Atomic Transducer & `List.rec` Zero-Sweep for `E1=290` (`SolutionPart0`)

Self-contained baseline module for `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`
(`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`,
`m_1rb0le_0rc0ra_1lc1rd_0lb0le_1la0lf_1lehhh`).

Provides:
1. Canonical transition table `tm290` and coupled 3-mode `(mA, mC, mE)` bit-stack transducer
   `step290` over `State290`.
2. Exact raw-TM soundness (`step290_sound`, `step290_reachesPlus`) and 1-step doorway halting
   (`step290_halt`).
3. Direct structural `List.rec` multi-step `C0` zero-run sweep (`sweep_C0_zeros`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH

/-! ## 1. Canonical Machine & Atomic Bit-Stack Transducer -/

/-- Transition table for `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` (`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`). -/
def tm290 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => none

/-- Active modes of `E1=290` (`mA = 0`, `mC = 2`, `mE = 4`). -/
inductive Mode290 where
  | mA
  | mC
  | mE
  deriving DecidableEq

/-- Bit-stack configuration of `E1=290` (`hd` head bit, `l` and `r` half-tapes nearest head first). -/
structure State290 where
  mode : Mode290
  hd : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq

/-- Pop head-nearest bit (`[]` models the infinite blank tail `false`). -/
def popB : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

/-- Exact atomic macro-step of `E1=290`, returning `some (next_state, raw_tm_steps)`, or `none`
exclusively at the doorway `(mE, true, true :: _, _)`. -/
def step290 (s : State290) : Option (State290 × ℕ) :=
  match s.mode, s.hd with
  | .mA, true =>
    let (nhd, nl) := popB s.l
    some (⟨.mE, nhd, nl, false :: s.r⟩, 1)
  | .mA, false =>
    let (r0, r1) := popB s.r
    let (nhd, nr) := popB r1
    if r0 then
      some (⟨.mA, nhd, false :: true :: s.l, nr⟩, 2)
    else
      some (⟨.mC, nhd, false :: true :: s.l, nr⟩, 2)
  | .mC, false =>
    let (nhd, nl) := popB s.l
    some (⟨.mC, nhd, nl, true :: s.r⟩, 1)
  | .mC, true =>
    let (r0, r1) := popB s.r
    if r0 then
      some (⟨.mE, true, s.l, false :: r1⟩, 2)
    else
      some (⟨.mA, false, false :: s.l, r1⟩, 3)
  | .mE, false =>
    let (nhd, nl) := popB s.l
    some (⟨.mA, nhd, nl, true :: s.r⟩, 1)
  | .mE, true =>
    let (l0, l1) := popB s.l
    if !l0 then
      let (nhd, nl) := popB l1
      some (⟨.mE, nhd, nl, true :: false :: s.r⟩, 2)
    else
      none

/-! ## 2. Tape Encoding & Raw-TM Soundness -/

def toBit : Bool → Fin 2
  | false => 0
  | true => 1

def pushBits : List Bool → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], t => t
  | b :: bs, t => ListBlank.cons (toBit b) (pushBits bs t)

def encHalf290 (bs : List Bool) : ListBlank (Fin 2) :=
  pushBits bs default

def modeQ290 : Mode290 → Fin 6
  | .mA => 0
  | .mC => 2
  | .mE => 4

def enc290 (s : State290) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (modeQ290 s.mode), ⟨toBit s.hd, encHalf290 s.l, encHalf290 s.r⟩⟩

def ones : List Bool → ℕ
  | [] => 0
  | false :: rest => ones rest
  | true :: rest => 1 + ones rest

def repTrue : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: repTrue n

private theorem head_encHalf290 (l : List Bool) :
    (encHalf290 l).head = toBit (popB l).1 := by
  cases l with
  | nil => rfl
  | cons b bs => exact ListBlank.head_cons (toBit b) (encHalf290 bs)

private theorem tail_encHalf290 (l : List Bool) :
    (encHalf290 l).tail = encHalf290 (popB l).2 := by
  cases l with
  | nil => rfl
  | cons b bs => exact ListBlank.tail_cons (toBit b) (encHalf290 bs)

private theorem step_ms {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step tm290 c₁ = some c₂) (h2 : ReachesIn tm290 n c₂ c₃) :
    ReachesIn tm290 (n + 1) c₁ c₃ := by
  unfold ReachesIn at *
  rw [multiStep_of_step h1, h2]

private theorem step_R_any {q q' : Fin 6} {hd w : Fin 2}
    {l r : ListBlank (Fin 2)} (h : tm290 q hd = some (some q', Stmt.write w Dir.right)) :
    step tm290 ⟨some q, ⟨hd, l, r⟩⟩ = some ⟨some q', ⟨r.head, ListBlank.cons w l, r.tail⟩⟩ := by
  change (tm290 q hd).map _ = _
  rw [h]
  rfl

private theorem step_L_any {q q' : Fin 6} {hd w : Fin 2}
    {l r : ListBlank (Fin 2)} (h : tm290 q hd = some (some q', Stmt.write w Dir.left)) :
    step tm290 ⟨some q, ⟨hd, l, r⟩⟩ = some ⟨some q', ⟨l.head, l.tail, ListBlank.cons w r⟩⟩ := by
  change (tm290 q hd).map _ = _
  rw [h]
  rfl

private theorem step_R_cons {q q' : Fin 6} {hd w b : Fin 2} {l r : ListBlank (Fin 2)}
    (h : tm290 q hd = some (some q', Stmt.write w Dir.right)) :
    step tm290 ⟨some q, ⟨hd, l, ListBlank.cons b r⟩⟩ =
      some ⟨some q', ⟨b, ListBlank.cons w l, r⟩⟩ := by
  rw [step_R_any h, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_L_cons {q q' : Fin 6} {hd w b : Fin 2} {l r : ListBlank (Fin 2)}
    (h : tm290 q hd = some (some q', Stmt.write w Dir.left)) :
    step tm290 ⟨some q, ⟨hd, ListBlank.cons b l, r⟩⟩ =
      some ⟨some q', ⟨b, l, ListBlank.cons w r⟩⟩ := by
  rw [step_L_any h, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_R_enc {q q' : Fin 6} {hd w : Fin 2} {l : ListBlank (Fin 2)} {r : List Bool}
    (h : tm290 q hd = some (some q', Stmt.write w Dir.right)) :
    step tm290 ⟨some q, ⟨hd, l, encHalf290 r⟩⟩ =
      some ⟨some q', ⟨toBit (popB r).1, ListBlank.cons w l, encHalf290 (popB r).2⟩⟩ := by
  rw [step_R_any h, head_encHalf290, tail_encHalf290]

private theorem step_L_enc {q q' : Fin 6} {hd w : Fin 2} {l : List Bool} {r : ListBlank (Fin 2)}
    (h : tm290 q hd = some (some q', Stmt.write w Dir.left)) :
    step tm290 ⟨some q, ⟨hd, encHalf290 l, r⟩⟩ =
      some ⟨some q', ⟨toBit (popB l).1, encHalf290 (popB l).2, ListBlank.cons w r⟩⟩ := by
  rw [step_L_any h, head_encHalf290, tail_encHalf290]

/-- Every `some (s', dt)` arm of `step290` takes `dt ≥ 1` exact raw TM steps on `tm290`. -/
theorem step290_sound (s s' : State290) (dt : ℕ)
    (h : step290 s = some (s', dt)) :
    0 < dt ∧ ReachesIn tm290 dt (enc290 s) (enc290 s') := by
  rcases s with ⟨m, hd, l, r⟩
  cases m
  · cases hd
    · rcases hpr0 : popB r with ⟨r0, r1⟩
      rcases hpr1 : popB r1 with ⟨nhd, nr⟩
      have s1 : step tm290 ⟨some 0, ⟨0, encHalf290 l, encHalf290 r⟩⟩ =
          some ⟨some 1, ⟨toBit r0, ListBlank.cons 1 (encHalf290 l), encHalf290 r1⟩⟩ := by
        simpa [hpr0] using
          (step_R_enc (q := 0) (q' := 1) (hd := 0) (w := 1) (l := encHalf290 l) (r := r) rfl)
      cases r0
      · simp only [step290, hpr0, hpr1, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 : step tm290 ⟨some 1, ⟨0, ListBlank.cons 1 (encHalf290 l), encHalf290 r1⟩⟩ =
            some ⟨some 2, ⟨toBit nhd, ListBlank.cons 0 (ListBlank.cons 1 (encHalf290 l)),
              encHalf290 nr⟩⟩ := by
          simpa [hpr1] using (step_R_enc (q := 1) (q' := 2) (hd := 0) (w := 0)
            (l := ListBlank.cons 1 (encHalf290 l)) (r := r1) rfl)
        exact step_ms s1 (step_ms s2 (ReachesIn.zero tm290 _))
      · simp only [step290, hpr0, hpr1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 : step tm290 ⟨some 1, ⟨1, ListBlank.cons 1 (encHalf290 l), encHalf290 r1⟩⟩ =
            some ⟨some 0, ⟨toBit nhd, ListBlank.cons 0 (ListBlank.cons 1 (encHalf290 l)),
              encHalf290 nr⟩⟩ := by
          simpa [hpr1] using (step_R_enc (q := 1) (q' := 0) (hd := 1) (w := 0)
            (l := ListBlank.cons 1 (encHalf290 l)) (r := r1) rfl)
        exact step_ms s1 (step_ms s2 (ReachesIn.zero tm290 _))
    · rcases hpl : popB l with ⟨nhd, nl⟩
      simp only [step290, hpl, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have s1 : step tm290 ⟨some 0, ⟨1, encHalf290 l, encHalf290 r⟩⟩ =
          some ⟨some 4, ⟨toBit nhd, encHalf290 nl, ListBlank.cons 0 (encHalf290 r)⟩⟩ := by
        simpa [hpl] using
          (step_L_enc (q := 0) (q' := 4) (hd := 1) (w := 0) (l := l) (r := encHalf290 r) rfl)
      exact step_ms s1 (ReachesIn.zero tm290 _)
  · cases hd
    · rcases hpl : popB l with ⟨nhd, nl⟩
      simp only [step290, hpl, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have s1 : step tm290 ⟨some 2, ⟨0, encHalf290 l, encHalf290 r⟩⟩ =
          some ⟨some 2, ⟨toBit nhd, encHalf290 nl, ListBlank.cons 1 (encHalf290 r)⟩⟩ := by
        simpa [hpl] using
          (step_L_enc (q := 2) (q' := 2) (hd := 0) (w := 1) (l := l) (r := encHalf290 r) rfl)
      exact step_ms s1 (ReachesIn.zero tm290 _)
    · rcases hpr : popB r with ⟨r0, r1⟩
      have s1 : step tm290 ⟨some 2, ⟨1, encHalf290 l, encHalf290 r⟩⟩ =
          some ⟨some 3, ⟨toBit r0, ListBlank.cons 1 (encHalf290 l), encHalf290 r1⟩⟩ := by
        simpa [hpr] using
          (step_R_enc (q := 2) (q' := 3) (hd := 1) (w := 1) (l := encHalf290 l) (r := r) rfl)
      cases r0
      · simp only [step290, hpr, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 := step_L_cons (q := 3) (q' := 1) (hd := 0) (w := 0) (b := 1)
          (l := encHalf290 l) (r := encHalf290 r1) rfl
        have s3 := step_R_cons (q := 1) (q' := 0) (hd := 1) (w := 0) (b := 0)
          (l := encHalf290 l) (r := encHalf290 r1) rfl
        exact step_ms s1 (step_ms s2 (step_ms s3 (ReachesIn.zero tm290 _)))
      · simp only [step290, hpr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 := step_L_cons (q := 3) (q' := 4) (hd := 1) (w := 0) (b := 1)
          (l := encHalf290 l) (r := encHalf290 r1) rfl
        exact step_ms s1 (step_ms s2 (ReachesIn.zero tm290 _))
  · cases hd
    · rcases hpl : popB l with ⟨nhd, nl⟩
      simp only [step290, hpl, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have s1 : step tm290 ⟨some 4, ⟨0, encHalf290 l, encHalf290 r⟩⟩ =
          some ⟨some 0, ⟨toBit nhd, encHalf290 nl, ListBlank.cons 1 (encHalf290 r)⟩⟩ := by
        simpa [hpl] using
          (step_L_enc (q := 4) (q' := 0) (hd := 0) (w := 1) (l := l) (r := encHalf290 r) rfl)
      exact step_ms s1 (ReachesIn.zero tm290 _)
    · rcases hp1 : popB l with ⟨l0, l1⟩
      cases l0
      · rcases hp2 : popB l1 with ⟨nhd, nl⟩
        simp only [step290, hp1, hp2, Bool.not_false, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s1 : step tm290 ⟨some 4, ⟨1, encHalf290 l, encHalf290 r⟩⟩ =
            some ⟨some 5, ⟨0, encHalf290 l1, ListBlank.cons 0 (encHalf290 r)⟩⟩ := by
          simpa [hp1, toBit] using
            (step_L_enc (q := 4) (q' := 5) (hd := 1) (w := 0) (l := l) (r := encHalf290 r) rfl)
        have s2 : step tm290 ⟨some 5, ⟨0, encHalf290 l1, ListBlank.cons 0 (encHalf290 r)⟩⟩ =
            some ⟨some 4, ⟨toBit nhd, encHalf290 nl,
              ListBlank.cons 1 (ListBlank.cons 0 (encHalf290 r))⟩⟩ := by
          simpa [hp2] using (step_L_enc (q := 5) (q' := 4) (hd := 0) (w := 1)
            (l := l1) (r := ListBlank.cons 0 (encHalf290 r)) rfl)
        exact step_ms s1 (step_ms s2 (ReachesIn.zero tm290 _))
      · simp [step290, hp1] at h

theorem step290_reachesPlus {s s' : State290} {dt : ℕ}
    (h : step290 s = some (s', dt)) :
    (enc290 s) [tm290]⊢⁺ enc290 s' := by
  have ⟨hpos, hm⟩ := step290_sound s s' dt h
  exact ReachesIn.to_plus hpos hm

/-- When `step290 s = none`, `tm290` reaches undefined `(5, 1)` in 1 raw TM step. -/
theorem step290_halt (s : State290) (h : step290 s = none) :
    ∃ cfg' : Cfg (Fin 2) (Fin 6),
      ReachesStar tm290 (enc290 s) cfg' ∧ (step tm290 cfg').isNone := by
  rcases s with ⟨m, hd, l, r⟩
  cases m
  · cases hd
    · cases hr : (popB r).1 <;> simp [step290, hr] at h
    · simp [step290] at h
  · cases hd
    · simp [step290] at h
    · cases hr : (popB r).1 <;> simp [step290, hr] at h
  · cases hd
    · simp [step290] at h
    · rcases hp1 : popB l with ⟨l0, l1⟩
      cases l0
      · simp [step290, hp1] at h
      · refine ⟨⟨some 5, ⟨1, encHalf290 l1, ListBlank.cons 0 (encHalf290 r)⟩⟩, ?_, rfl⟩
        have s1 : step tm290 ⟨some 4, ⟨1, encHalf290 l, encHalf290 r⟩⟩ =
            some ⟨some 5, ⟨1, encHalf290 l1, ListBlank.cons 0 (encHalf290 r)⟩⟩ := by
          simpa [hp1, toBit] using
            (step_L_enc (q := 4) (q' := 5) (hd := 1) (w := 0) (l := l) (r := encHalf290 r) rfl)
        exact ReachesIn.to_star (step_ms s1 (ReachesIn.zero tm290 _))

/-! ## 3. Direct Structural `List.rec` Multi-Step `C0` Zero-Sweep -/

theorem repTrue_append_true (n : ℕ) (r : List Bool) :
    repTrue n ++ (true :: r) = true :: (repTrue n ++ r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repTrue, ih]

/-- Multi-step `C0` left-sweep over any `false`-list `zs : List Bool` (direct `List.rec` induction). -/
theorem sweep_C0_zeros (zs l r : List Bool) (hz : ∀ b ∈ zs, b = false) :
    ReachesStar tm290 (enc290 ⟨.mC, false, zs ++ l, r⟩)
      (enc290 ⟨.mC, false, l, repTrue zs.length ++ r⟩) := by
  induction zs generalizing r with
  | nil => exact ReachesIn.to_star (ReachesIn.zero tm290 _)
  | cons b bs ih =>
    have hb : b = false := hz b List.mem_cons_self
    subst hb
    have h1 : ReachesStar tm290 (enc290 ⟨.mC, false, false :: (bs ++ l), r⟩)
        (enc290 ⟨.mC, false, bs ++ l, true :: r⟩) :=
      ReachesIn.to_star (step290_sound ⟨.mC, false, false :: (bs ++ l), r⟩
        ⟨.mC, false, bs ++ l, true :: r⟩ 1 rfl).2
    have h2 := ih (true :: r) (fun x hx => hz x (List.mem_cons_of_mem false hx))
    have hres := ReachesStar.trans h1 h2
    simpa [List.length_cons, repTrue, repTrue_append_true] using hres


/-! ## 4. Exact Mirrored `TableIso` Transport (`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` → `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---`) -/

def tm550 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

def sigma290To550 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | 5 => 5

theorem tableIso_290_to_550 :
    ∀ (q : Fin 6) (a : Fin 2),
      tm550 (sigma290To550 q) a = (tm290 q a).map (Counter.conjOut sigma290To550 true) := by
  intro q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

theorem reachesPlus_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [M_src]⊢⁺ c₂) :
    (Counter.conjCfg σ f c₁) [M_tgt]⊢⁺ (Counter.conjCfg σ f c₂) := by
  rcases h with ⟨k, hk, hms⟩
  refine ⟨k, hk, ?_⟩
  rw [Counter.multiStep_conj_of_tableIso h_iso c₁ k, hms, Option.map_some]

theorem step_isNone_conj_of_tableIso {M_tgt M_src : Machine (Fin 2) (Fin 6)}
    {σ : Fin 6 → Fin 6} {f : Bool}
    (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f))
    (c : Cfg (Fin 2) (Fin 6)) :
    (step M_tgt (Counter.conjCfg σ f c)).isNone = (step M_src c).isNone := by
  rw [Counter.step_conj_of_tableIso h_iso c]
  cases step M_src c <;> rfl

end BusyBeaver.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH
