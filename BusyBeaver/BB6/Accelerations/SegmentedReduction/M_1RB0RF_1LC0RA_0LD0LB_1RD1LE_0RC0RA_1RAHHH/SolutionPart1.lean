/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH.SolutionPart0

/-!
# Exact 2-Layer `(Φ₁, Ψ)` Lyapunov + Global Bigram Density `D` for `E1=290` (`SolutionPart1`)

Self-contained kernel-verified proof on `step290` (`SolutionPart0`) establishing:
1. **Exact 1-Step Global Bigram Density Invariant `D`**:
   `D s = 4 * (ones s.l + ones s.r) - 3 * (pairs11 s.l + pairs11 s.r) - (s.l.length + s.r.length)
          + bonusD s.mode s.hd (tag3 s.l) (tag3 s.r)`
   with `bonusD ∈ [0, 7]`. Unconditionally non-decreasing (`D s' ≥ D s`) on EVERY atomic
   `step290` step (both interior and boundary), and implies `bs.length ≤ 4 * ones bs + 7`
   at both extremities (`l = []` and `r = []`) whenever `D s ≥ 0`.
2. **Exact 2-Layer Strict Interior Lyapunov `(Φ₁, Ψ)`**:
   - Layer 1: `Phi1 s = ones s.l + ones s.r + c1 s.mode s.hd` (`≤ |l| + |r| + 2`), strictly
     increasing on 3/14 interior rules and conserved on 11/14.
   - Layer 2: `Psi s = 2 * moment s + bonusM s.mode s.hd`, strictly decreasing (`ΔΨ ≤ -1`)
     on ALL 11/11 zero-delta interior rules.
3. **Universal Positive-Step Closure (`step_to_canon_290`)**:
   Every `D s ≥ 0` canonical state (`L_A0`, `L_C0`, `R_C0`) reaches in `≥ 1` raw TM steps
   either another `D s' ≥ 0` canonical state or a halting configuration, using `sweep_C0_zeros`
   (`List.rec` on `List Bool`) live inside the interior loop.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH

/-! ## 1. Bigram Density Potential `D` & Unconditional 1-Step Monotonicity -/

inductive Tag3 where
  | nil
  | z
  | o
  deriving DecidableEq

def tag3 : List Bool → Tag3
  | [] => .nil
  | false :: _ => .z
  | true :: _ => .o

def leadOne : List Bool → ℕ
  | true :: _ => 1
  | _ => 0

def pairs11 : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | true :: true :: rest => 1 + pairs11 (true :: rest)
  | _ :: b :: rest => pairs11 (b :: rest)

private theorem pairs11_false_cons (xs : List Bool) : pairs11 (false :: xs) = pairs11 xs := by
  cases xs with
  | nil => rfl
  | cons b rest => cases b <;> rfl

private theorem pairs11_true_cons (xs : List Bool) :
    pairs11 (true :: xs) = leadOne xs + pairs11 xs := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    cases b <;> simp [pairs11, leadOne]

def bonusD (m : Mode290) (hd : Bool) (tL tR : Tag3) : ℤ :=
  match m, hd with
  | .mA, false => (match tL with | .o => 3 | _ => 6) - (match tR with | .nil => 0 | _ => 1)
  | .mA, true  => match tL with | .o => 3 | _ => 6
  | .mC, false =>
    match tL with
    | .nil => 7
    | .z => match tR with | .o => 1 | _ => 4
    | .o => match tR with | .o => 0 | _ => 3
  | .mC, true  => match tR with | .o => 3 | _ => 5
  | .mE, false =>
    match tL with
    | .nil => match tR with | .o => 5 | _ => 7
    | _ => match tR with | .o => 3 | _ => 6
  | .mE, true  => 7

def D (s : State290) : ℤ :=
  4 * ((ones s.l : ℤ) + (ones s.r : ℤ))
    - 3 * ((pairs11 s.l : ℤ) + (pairs11 s.r : ℤ))
    - ((s.l.length : ℤ) + (s.r.length : ℤ))
    + bonusD s.mode s.hd (tag3 s.l) (tag3 s.r)

private theorem bonusD_le_seven (m : Mode290) (hd : Bool) (tL tR : Tag3) :
    bonusD m hd tL tR ≤ 7 := by
  cases m <;> cases hd <;> cases tL <;> cases tR <;> decide

theorem D_bound_right (m : Mode290) (hd : Bool) (r : List Bool)
    (h : D ⟨m, hd, [], r⟩ ≥ 0) : r.length ≤ 4 * ones r + 7 := by
  have hb := bonusD_le_seven m hd (tag3 []) (tag3 r)
  simp only [D, ones, pairs11, List.length_nil] at h
  omega

theorem D_bound_left (m : Mode290) (hd : Bool) (l : List Bool)
    (h : D ⟨m, hd, l, []⟩ ≥ 0) : l.length ≤ 4 * ones l + 7 := by
  have hb := bonusD_le_seven m hd (tag3 l) (tag3 [])
  simp only [D, ones, pairs11, List.length_nil] at h
  omega

private theorem step290_D_mono_A0 (l r : List Bool) (s' : State290) (dt : ℕ)
    (h : step290 ⟨.mA, false, l, r⟩ = some (s', dt)) :
    D s' ≥ D ⟨.mA, false, l, r⟩ := by
  rcases r with _ | ⟨r0, _ | ⟨r1, r2⟩⟩
  · simp only [step290, popB, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases l with _ | ⟨l0, l1⟩
    · simp [D, ones, pairs11, tag3, bonusD]
    · cases l0 <;> simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega
  · rcases l with _ | ⟨l0, l1⟩
    · cases r0 <;> simp only [step290, popB, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [D, ones, pairs11, tag3, bonusD]
    · cases r0 <;> simp only [step290, popB, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;>
        cases l0 <;>
        simp [D, ones, pairs11_false_cons, pairs11_true_cons, pairs11, leadOne, tag3, bonusD] <;> omega
  · cases r0 <;> simp only [step290, popB, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;>
      cases r1 <;>
      (rcases l with _ | ⟨l0, l1⟩ <;> [skip; cases l0]) <;>
      (rcases r2 with _ | ⟨r20, r21⟩ <;> [skip; cases r20]) <;>
      simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega

private theorem step290_D_mono_A1 (l r : List Bool) (s' : State290) (dt : ℕ)
    (h : step290 ⟨.mA, true, l, r⟩ = some (s', dt)) :
    D s' ≥ D ⟨.mA, true, l, r⟩ := by
  rcases l with _ | ⟨l0, l1⟩
  · simp only [step290, popB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases r with _ | ⟨r0, r1⟩
    · simp [D, ones, pairs11, tag3, bonusD]
    · cases r0 <;> simp [D, ones, pairs11_false_cons, tag3, bonusD] <;> omega
  · simp only [step290, popB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases l0 <;>
      (rcases l1 with _ | ⟨l10, l11⟩ <;> [skip; cases l10]) <;>
      (rcases r with _ | ⟨r0, r1⟩ <;> [skip; cases r0]) <;>
      simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega

private theorem step290_D_mono_C0 (l r : List Bool) (s' : State290) (dt : ℕ)
    (h : step290 ⟨.mC, false, l, r⟩ = some (s', dt)) :
    D s' ≥ D ⟨.mC, false, l, r⟩ := by
  rcases l with _ | ⟨l0, l1⟩
  · simp only [step290, popB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases r with _ | ⟨r0, r1⟩
    · simp [D, ones, pairs11, tag3, bonusD]
    · cases r0 <;> simp [D, ones, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega
  · simp only [step290, popB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases l0 <;>
      (rcases l1 with _ | ⟨l10, l11⟩ <;> [skip; cases l10]) <;>
      (rcases r with _ | ⟨r0, r1⟩ <;> [skip; cases r0]) <;>
      simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega

private theorem step290_D_mono_C1 (l r : List Bool) (s' : State290) (dt : ℕ)
    (h : step290 ⟨.mC, true, l, r⟩ = some (s', dt)) :
    D s' ≥ D ⟨.mC, true, l, r⟩ := by
  rcases r with _ | ⟨r0, r1⟩
  · simp only [step290, popB, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases l with _ | ⟨l0, l1⟩
    · simp [D, ones, pairs11, tag3, bonusD]
    · cases l0 <;> simp [D, ones, pairs11_false_cons, tag3, bonusD] <;> omega
  · cases r0 <;> simp only [step290, popB, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;>
      (rcases l with _ | ⟨l0, l1⟩ <;> [skip; cases l0]) <;>
      (rcases r1 with _ | ⟨r10, r11⟩ <;> [skip; cases r10]) <;>
      simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega

private theorem step290_D_mono_E0 (l r : List Bool) (s' : State290) (dt : ℕ)
    (h : step290 ⟨.mE, false, l, r⟩ = some (s', dt)) :
    D s' ≥ D ⟨.mE, false, l, r⟩ := by
  rcases l with _ | ⟨l0, l1⟩
  · simp only [step290, popB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases r with _ | ⟨r0, r1⟩
    · simp [D, ones, pairs11, tag3, bonusD]
    · cases r0 <;> simp [D, ones, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega
  · simp only [step290, popB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases l0 <;>
      (rcases l1 with _ | ⟨l10, l11⟩ <;> [skip; cases l10]) <;>
      (rcases r with _ | ⟨r0, r1⟩ <;> [skip; cases r0]) <;>
      simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega

private theorem step290_D_mono_E1 (l r : List Bool) (s' : State290) (dt : ℕ)
    (h : step290 ⟨.mE, true, l, r⟩ = some (s', dt)) :
    D s' ≥ D ⟨.mE, true, l, r⟩ := by
  rcases l with _ | ⟨l0, _ | ⟨l1, l2⟩⟩
  · simp only [step290, popB, Bool.not_false, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases r with _ | ⟨r0, r1⟩
    · simp [D, ones, pairs11, tag3, bonusD]
    · cases r0 <;> simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega
  · cases l0
    · simp only [step290, popB, Bool.not_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases r with _ | ⟨r0, r1⟩
      · simp [D, ones, pairs11, tag3, bonusD]
      · cases r0 <;> simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega
    · simp [step290, popB] at h
  · cases l0
    · simp only [step290, popB, Bool.not_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      cases l1 <;>
        (rcases l2 with _ | ⟨l20, l21⟩ <;> [skip; cases l20]) <;>
        (rcases r with _ | ⟨r0, r1⟩ <;> [skip; cases r0]) <;>
        simp [D, ones, pairs11_false_cons, pairs11_true_cons, leadOne, tag3, bonusD] <;> omega
    · simp [step290, popB] at h

/-- Global unconditional 1-step monotonicity of `D` across ALL atomic steps of `step290`. -/
theorem step290_D_mono {s s' : State290} {dt : ℕ}
    (h : step290 s = some (s', dt)) : D s' ≥ D s := by
  rcases s with ⟨m, hd, l, r⟩
  cases m
  · cases hd
    · exact step290_D_mono_A0 l r s' dt h
    · exact step290_D_mono_A1 l r s' dt h
  · cases hd
    · exact step290_D_mono_C0 l r s' dt h
    · exact step290_D_mono_C1 l r s' dt h
  · cases hd
    · exact step290_D_mono_E0 l r s' dt h
    · exact step290_D_mono_E1 l r s' dt h

/-! ## 2. Exact 2-Layer Strict Interior Lyapunov `(Φ₁, Ψ)` -/

def c1 (m : Mode290) (hd : Bool) : ℕ :=
  match m, hd with
  | .mA, false => 0
  | .mA, true  => 1
  | .mC, false => 0
  | .mC, true  => 0
  | .mE, false => 1
  | .mE, true  => 2

def bonusM (m : Mode290) (hd : Bool) : ℕ :=
  match m, hd with
  | .mA, false => 0
  | .mA, true  => 1
  | .mC, false => 6
  | .mC, true  => 2
  | .mE, false => 2
  | .mE, true  => 0

def Phi1 (s : State290) : ℕ :=
  ones s.l + ones s.r + c1 s.mode s.hd

def momentL : List Bool → ℕ
  | [] => 0
  | false :: rest => momentL rest
  | true :: rest => rest.length + momentL rest

def momentR : List Bool → ℕ
  | [] => 0
  | false :: rest => ones rest + momentR rest
  | true :: rest => 1 + ones rest + momentR rest

def moment (s : State290) : ℕ :=
  momentL s.l + momentR s.r + (ones s.r + c1 s.mode s.hd) * s.l.length

def Psi (s : State290) : ℕ :=
  2 * moment s + bonusM s.mode s.hd

private theorem ones_le_length (xs : List Bool) : ones xs ≤ xs.length := by
  induction xs with
  | nil => simp [ones]
  | cons b rest ih => cases b <;> simp [ones] <;> omega

private theorem Phi1_le_upper (s : State290) :
    Phi1 s ≤ s.l.length + s.r.length + 2 := by
  rcases s with ⟨m, hd, l, r⟩
  have hl := ones_le_length l
  have hr := ones_le_length r
  cases m <;> cases hd <;> simp [Phi1, c1] <;> omega

def rank1 (s : State290) : ℕ :=
  s.l.length + s.r.length + 2 - Phi1 s

/-! ## 3. Live `sweep_C0_zeros` Invariants & Boundary Exits -/

def splitFalse : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest =>
    let p := splitFalse rest
    (false :: p.1, p.2)
  | true :: rest => ([], true :: rest)

private theorem splitFalse_append (xs : List Bool) :
    (splitFalse xs).1 ++ (splitFalse xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp only [splitFalse, List.cons_append]; exact congrArg (false :: ·) ih
    · rfl

private theorem splitFalse_all_false (xs : List Bool) :
    ∀ b ∈ (splitFalse xs).1, b = false := by
  induction xs with
  | nil => intro b hb; cases hb
  | cons a rest ih =>
    cases a
    · intro b hb
      simp only [splitFalse, List.mem_cons] at hb
      rcases hb with rfl | hrest
      · rfl
      · exact ih b hrest
    · intro b hb; simp [splitFalse] at hb

private theorem sweep_C0_zeros_metrics (zs l r : List Bool) (hz : ∀ b ∈ zs, b = false) :
    let s1 : State290 := ⟨.mC, false, zs ++ l, r⟩
    let s2 : State290 := ⟨.mC, false, l, repTrue zs.length ++ r⟩
    s2.l.length + s2.r.length = s1.l.length + s1.r.length ∧
    Phi1 s2 ≥ Phi1 s1 ∧ D s2 ≥ D s1 := by
  induction zs generalizing r with
  | nil => simp [repTrue]
  | cons b bs ih =>
    have hb : b = false := hz b List.mem_cons_self
    subst hb
    have hD1 : D ⟨.mC, false, bs ++ l, true :: r⟩ ≥ D ⟨.mC, false, false :: (bs ++ l), r⟩ :=
      step290_D_mono (s := ⟨.mC, false, false :: (bs ++ l), r⟩)
        (s' := ⟨.mC, false, bs ++ l, true :: r⟩) (dt := 1) rfl
    have hrest := ih (true :: r) (fun x hx => hz x (List.mem_cons_of_mem false hx))
    dsimp only at hrest ⊢
    rw [List.length_cons, repTrue, List.cons_append, ← repTrue_append_true]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.cons_append, List.length_cons] at hrest ⊢; omega
    · simp only [Phi1, ones, c1, List.cons_append] at hrest ⊢; omega
    · exact le_trans hD1 hrest.2.2

/-- Boundary exits of `step290` (non-interior, non-doorway states). -/
def IsExit290 (s : State290) : Prop :=
  match s.mode, s.hd with
  | .mA, true  => s.l = []
  | .mC, false => s.l = []
  | .mE, false => s.l = []
  | .mE, true  => s.l = [] ∨ s.l = [false]
  | .mC, true  => s.r = []
  | .mA, false => s.r = [] ∨ s.r = [false] ∨ s.r = [true]

/-- The 3 canonical extremity modes (`L_A0`, `L_C0`, `R_C0`), all with `hd = false`. -/
def IsCanon290 (s : State290) : Prop :=
  (s.l = [] ∧ s.hd = false ∧ (s.mode = .mA ∨ s.mode = .mC)) ∨
  (s.r = [] ∧ s.hd = false ∧ s.mode = .mC)

private theorem interior_step_drop {s s' : State290} {dt : ℕ}
    (hstep : step290 s = some (s', dt))
    (hwd : s'.l.length + s'.r.length = s.l.length + s.r.length)
    (hprog : Phi1 s' > Phi1 s ∨ (Phi1 s' = Phi1 s ∧ Psi s' < Psi s))
    (ih1 : ∀ y < rank1 s, ∀ z, ∀ t : State290, rank1 t = y → Psi t = z →
      ∃ cfg', ReachesStar tm290 (enc290 t) cfg' ∧
        ((∃ t', D t' ≥ D t ∧ IsExit290 t' ∧ cfg' = enc290 t') ∨
         (step tm290 cfg').isNone))
    (ih2 : ∀ z < Psi s, ∀ t : State290, rank1 t = rank1 s → Psi t = z →
      ∃ cfg', ReachesStar tm290 (enc290 t) cfg' ∧
        ((∃ t', D t' ≥ D t ∧ IsExit290 t' ∧ cfg' = enc290 t') ∨
         (step tm290 cfg').isNone)) :
    ∃ cfg', ReachesStar tm290 (enc290 s) cfg' ∧
      ((∃ t', D t' ≥ D s ∧ IsExit290 t' ∧ cfg' = enc290 t') ∨
       (step tm290 cfg').isNone) := by
  have h1 : ReachesStar tm290 (enc290 s) (enc290 s') :=
    ReachesIn.to_star (step290_sound s s' dt hstep).2
  have hD1 : D s' ≥ D s := step290_D_mono hstep
  have hup := Phi1_le_upper s
  have hup' := Phi1_le_upper s'
  rcases hprog with hPgt | ⟨hPeq, hPsilt⟩
  · have hr1 : rank1 s' < rank1 s := by unfold rank1; omega
    rcases ih1 (rank1 s') hr1 (Psi s') s' rfl rfl with ⟨cfg', hreach2, hfin⟩
    refine ⟨cfg', ReachesStar.trans h1 hreach2, ?_⟩
    rcases hfin with ⟨t', hDt, hex, hcfg⟩ | hhalt
    · exact Or.inl ⟨t', le_trans hD1 hDt, hex, hcfg⟩
    · exact Or.inr hhalt
  · have hr1 : rank1 s' = rank1 s := by unfold rank1; omega
    rcases ih2 (Psi s') hPsilt s' hr1 rfl with ⟨cfg', hreach2, hfin⟩
    refine ⟨cfg', ReachesStar.trans h1 hreach2, ?_⟩
    rcases hfin with ⟨t', hDt, hex, hcfg⟩ | hhalt
    · exact Or.inl ⟨t', le_trans hD1 hDt, hex, hcfg⟩
    · exact Or.inr hhalt

/-- Universal interior termination: EVERY `State290` reaches in `≥ 0` raw TM steps either
a boundary exit (`IsExit290`) with `D t' ≥ D s`, or a halting configuration.
Calls `sweep_C0_zeros` (`List.rec` on `List Bool`) live on `C0(false :: l, r)`. -/
private theorem interior_reaches_exit_or_halt (s : State290) :
    ∃ cfg' : Cfg (Fin 2) (Fin 6),
      ReachesStar tm290 (enc290 s) cfg' ∧
      ((∃ t' : State290, D t' ≥ D s ∧ IsExit290 t' ∧ cfg' = enc290 t') ∨
       (step tm290 cfg').isNone) := by
  have hmain : ∀ (r1 : ℕ), ∀ (r2 : ℕ), ∀ (s : State290),
      rank1 s = r1 → Psi s = r2 →
      ∃ cfg' : Cfg (Fin 2) (Fin 6),
        ReachesStar tm290 (enc290 s) cfg' ∧
        ((∃ t' : State290, D t' ≥ D s ∧ IsExit290 t' ∧ cfg' = enc290 t') ∨
         (step tm290 cfg').isNone) := by
    intro r1
    induction r1 using Nat.strongRecOn with
    | ind r1 ih1 =>
      intro r2
      induction r2 using Nat.strongRecOn with
      | ind r2 ih2 =>
        intro s hr1 hr2
        subst hr1 hr2
        rcases s with ⟨m, hd, l, r⟩
        cases m
        · -- .mA
          cases hd
          · -- A0
            rcases r with _ | ⟨r0, _ | ⟨r1b, r2b⟩⟩
            · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                Or.inl ⟨_, le_refl _, Or.inl rfl, rfl⟩⟩
            · cases r0
              · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                  Or.inl ⟨_, le_refl _, Or.inr (Or.inl rfl), rfl⟩⟩
              · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                  Or.inl ⟨_, le_refl _, Or.inr (Or.inr rfl), rfl⟩⟩
            · cases r0
              · cases r1b
                · exact interior_step_drop
                    (s := ⟨.mA, false, l, false :: false :: r2b⟩)
                    (s' := ⟨.mC, false, false :: true :: l, r2b⟩) (dt := 2) rfl
                    (by simp; omega)
                    (Or.inl (by simp [Phi1, ones, c1])) ih1 ih2
                · exact interior_step_drop
                    (s := ⟨.mA, false, l, false :: true :: r2b⟩)
                    (s' := ⟨.mC, true, false :: true :: l, r2b⟩) (dt := 2) rfl
                    (by simp; omega)
                    (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                      by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                          List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                         omega⟩) ih1 ih2
              · cases r1b
                · exact interior_step_drop
                    (s := ⟨.mA, false, l, true :: false :: r2b⟩)
                    (s' := ⟨.mA, false, false :: true :: l, r2b⟩) (dt := 2) rfl
                    (by simp; omega)
                    (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                      by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                          List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                         omega⟩) ih1 ih2
                · exact interior_step_drop
                    (s := ⟨.mA, false, l, true :: true :: r2b⟩)
                    (s' := ⟨.mA, true, false :: true :: l, r2b⟩) (dt := 2) rfl
                    (by simp; omega)
                    (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                      by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                          List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                         omega⟩) ih1 ih2
          · -- A1
            rcases l with _ | ⟨l0, l1⟩
            · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                Or.inl ⟨_, le_refl _, rfl, rfl⟩⟩
            · cases l0
              · exact interior_step_drop
                  (s := ⟨.mA, true, false :: l1, r⟩)
                  (s' := ⟨.mE, false, l1, false :: r⟩) (dt := 1) rfl
                  (by simp; omega)
                  (Or.inr ⟨by simp [Phi1, ones, c1],
                    by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                        List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.mul_add]
                       omega⟩) ih1 ih2
              · exact interior_step_drop
                  (s := ⟨.mA, true, true :: l1, r⟩)
                  (s' := ⟨.mE, true, l1, false :: r⟩) (dt := 1) rfl
                  (by simp; omega)
                  (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                    by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                        List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.mul_add]
                       omega⟩) ih1 ih2
        · -- .mC
          cases hd
          · -- C0: calls `sweep_C0_zeros` (`List.rec`) LIVE on `false :: l1`!
            rcases l with _ | ⟨l0, l1⟩
            · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                Or.inl ⟨_, le_refl _, rfl, rfl⟩⟩
            · cases l0
              · let zs := (splitFalse l1).1
                let rest := (splitFalse l1).2
                have hsp : zs ++ rest = l1 := splitFalse_append l1
                have hz : ∀ b ∈ zs, b = false := splitFalse_all_false l1
                let s0 : State290 := ⟨.mC, false, false :: l1, r⟩
                let s1 : State290 := ⟨.mC, false, zs ++ rest, true :: r⟩
                let s2 : State290 := ⟨.mC, false, rest, repTrue zs.length ++ (true :: r)⟩
                have hstep1 : step290 s0 = some (s1, 1) := by
                  simp [s0, s1, step290, popB, hsp]
                have hr_step1 : ReachesStar tm290 (enc290 s0) (enc290 s1) :=
                  ReachesIn.to_star (step290_sound s0 s1 1 hstep1).2
                have hD1 : D s1 ≥ D s0 := step290_D_mono hstep1
                have hr_sweep : ReachesStar tm290 (enc290 s1) (enc290 s2) :=
                  sweep_C0_zeros zs rest (true :: r) hz
                have hm_sweep := sweep_C0_zeros_metrics zs rest (true :: r) hz
                dsimp only at hm_sweep
                have hwd01 : s1.l.length + s1.r.length = s0.l.length + s0.r.length := by
                  simp [s0, s1, hsp]; omega
                have hP01 : Phi1 s1 = Phi1 s0 + 1 := by
                  simp [s0, s1, Phi1, ones, c1, hsp]; omega
                have hup0 := Phi1_le_upper s0
                have hup2 := Phi1_le_upper s2
                have hrank_lt : rank1 s2 < rank1 s0 := by
                  have hw02 : s2.l.length + s2.r.length = s0.l.length + s0.r.length := by
                    simpa [s1, s2] using hm_sweep.1.trans hwd01
                  have hP02 : Phi1 s2 ≥ Phi1 s1 := hm_sweep.2.1
                  unfold rank1; omega
                rcases ih1 (rank1 s2) hrank_lt (Psi s2) s2 rfl rfl with ⟨cfg', hreach3, hfin⟩
                refine ⟨cfg', ReachesStar.trans (ReachesStar.trans hr_step1 hr_sweep) hreach3, ?_⟩
                rcases hfin with ⟨t', hDt, hex, hcfg⟩ | hhalt
                · exact Or.inl ⟨t', le_trans (le_trans hD1 hm_sweep.2.2) hDt, hex, hcfg⟩
                · exact Or.inr hhalt
              · exact interior_step_drop
                  (s := ⟨.mC, false, true :: l1, r⟩)
                  (s' := ⟨.mC, true, l1, true :: r⟩) (dt := 1) rfl
                  (by simp; omega)
                  (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                    by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                        List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                       omega⟩) ih1 ih2
          · -- C1
            rcases r with _ | ⟨r0, r1b⟩
            · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                Or.inl ⟨_, le_refl _, rfl, rfl⟩⟩
            · cases r0
              · exact interior_step_drop
                  (s := ⟨.mC, true, l, false :: r1b⟩)
                  (s' := ⟨.mA, false, false :: l, r1b⟩) (dt := 3) rfl
                  (by simp; omega)
                  (Or.inr ⟨by simp [Phi1, ones, c1],
                    by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                        List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                       omega⟩) ih1 ih2
              · exact interior_step_drop
                  (s := ⟨.mC, true, l, true :: r1b⟩)
                  (s' := ⟨.mE, true, l, false :: r1b⟩) (dt := 2) rfl
                  (by simp)
                  (Or.inl (by simp [Phi1, ones, c1]; omega)) ih1 ih2
        · -- .mE
          cases hd
          · -- E0
            rcases l with _ | ⟨l0, l1⟩
            · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                Or.inl ⟨_, le_refl _, rfl, rfl⟩⟩
            · cases l0
              · exact interior_step_drop
                  (s := ⟨.mE, false, false :: l1, r⟩)
                  (s' := ⟨.mA, false, l1, true :: r⟩) (dt := 1) rfl
                  (by simp; omega)
                  (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                    by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                        List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                       omega⟩) ih1 ih2
              · exact interior_step_drop
                  (s := ⟨.mE, false, true :: l1, r⟩)
                  (s' := ⟨.mA, true, l1, true :: r⟩) (dt := 1) rfl
                  (by simp; omega)
                  (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                    by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                        List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                       omega⟩) ih1 ih2
          · -- E1
            rcases l with _ | ⟨l0, _ | ⟨l1, l2⟩⟩
            · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                Or.inl ⟨_, le_refl _, Or.inl rfl, rfl⟩⟩
            · cases l0
              · exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _),
                  Or.inl ⟨_, le_refl _, Or.inr rfl, rfl⟩⟩
              · rcases step290_halt ⟨.mE, true, [true], r⟩ rfl with ⟨cfg', hr, hhalt⟩
                exact ⟨cfg', hr, Or.inr hhalt⟩
            · cases l0
              · cases l1
                · exact interior_step_drop
                    (s := ⟨.mE, true, false :: false :: l2, r⟩)
                    (s' := ⟨.mE, false, l2, true :: false :: r⟩) (dt := 2) rfl
                    (by simp; omega)
                    (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                      by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                          List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                         omega⟩) ih1 ih2
                · exact interior_step_drop
                    (s := ⟨.mE, true, false :: true :: l2, r⟩)
                    (s' := ⟨.mE, true, l2, true :: false :: r⟩) (dt := 2) rfl
                    (by simp; omega)
                    (Or.inr ⟨by simp [Phi1, ones, c1]; omega,
                      by simp only [Psi, moment, momentL, momentR, ones, c1, bonusM,
                          List.length_cons, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
                         omega⟩) ih1 ih2
              · rcases step290_halt ⟨.mE, true, true :: l1 :: l2, r⟩ rfl with ⟨cfg', hr, hhalt⟩
                exact ⟨cfg', hr, Or.inr hhalt⟩
  exact hmain (rank1 s) (Psi s) s rfl rfl

/-! ## 4. Exact 1-or-2-Step Boundary Turnaround to Canonical Extremities (`L_A0`, `L_C0`, `R_C0`) -/

private theorem turnaround_exit (s : State290) (hex : IsExit290 s) :
    ∃ s' : State290,
      ReachesStar tm290 (enc290 s) (enc290 s') ∧ D s' ≥ D s ∧ IsCanon290 s' := by
  rcases s with ⟨m, hd, l, r⟩
  cases m
  · cases hd
    · -- A0: r = [] ∨ r = [false] ∨ r = [true]
      rcases hex with rfl | rfl | rfl
      · have h1 := step290_sound ⟨.mA, false, l, []⟩ ⟨.mC, false, false :: true :: l, []⟩ 2 rfl
        have hD1 := step290_D_mono (s := ⟨.mA, false, l, []⟩)
          (s' := ⟨.mC, false, false :: true :: l, []⟩) (dt := 2) rfl
        exact ⟨_, ReachesIn.to_star h1.2, hD1, Or.inr ⟨rfl, rfl, rfl⟩⟩
      · have h1 := step290_sound ⟨.mA, false, l, [false]⟩ ⟨.mC, false, false :: true :: l, []⟩ 2 rfl
        have hD1 := step290_D_mono (s := ⟨.mA, false, l, [false]⟩)
          (s' := ⟨.mC, false, false :: true :: l, []⟩) (dt := 2) rfl
        exact ⟨_, ReachesIn.to_star h1.2, hD1, Or.inr ⟨rfl, rfl, rfl⟩⟩
      · have h1 := step290_sound ⟨.mA, false, l, [true]⟩ ⟨.mA, false, false :: true :: l, []⟩ 2 rfl
        have hD1 := step290_D_mono (s := ⟨.mA, false, l, [true]⟩)
          (s' := ⟨.mA, false, false :: true :: l, []⟩) (dt := 2) rfl
        have h2 := step290_sound ⟨.mA, false, false :: true :: l, []⟩
          ⟨.mC, false, false :: true :: false :: true :: l, []⟩ 2 rfl
        have hD2 := step290_D_mono (s := ⟨.mA, false, false :: true :: l, []⟩)
          (s' := ⟨.mC, false, false :: true :: false :: true :: l, []⟩) (dt := 2) rfl
        exact ⟨_, ReachesStar.trans (ReachesIn.to_star h1.2) (ReachesIn.to_star h2.2),
          le_trans hD1 hD2, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · -- A1: l = []
      dsimp only [IsExit290] at hex; subst hex
      have h1 := step290_sound ⟨.mA, true, [], r⟩ ⟨.mE, false, [], false :: r⟩ 1 rfl
      have hD1 := step290_D_mono (s := ⟨.mA, true, [], r⟩)
        (s' := ⟨.mE, false, [], false :: r⟩) (dt := 1) rfl
      have h2 := step290_sound ⟨.mE, false, [], false :: r⟩ ⟨.mA, false, [], true :: false :: r⟩ 1 rfl
      have hD2 := step290_D_mono (s := ⟨.mE, false, [], false :: r⟩)
        (s' := ⟨.mA, false, [], true :: false :: r⟩) (dt := 1) rfl
      exact ⟨_, ReachesStar.trans (ReachesIn.to_star h1.2) (ReachesIn.to_star h2.2),
        le_trans hD1 hD2, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
  · cases hd
    · -- C0: l = [] (already canonical L_C0!)
      dsimp only [IsExit290] at hex; subst hex
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm290 _), le_refl _, Or.inl ⟨rfl, rfl, Or.inr rfl⟩⟩
    · -- C1: r = []
      dsimp only [IsExit290] at hex; subst hex
      have h1 := step290_sound ⟨.mC, true, l, []⟩ ⟨.mA, false, false :: l, []⟩ 3 rfl
      have hD1 := step290_D_mono (s := ⟨.mC, true, l, []⟩)
        (s' := ⟨.mA, false, false :: l, []⟩) (dt := 3) rfl
      have h2 := step290_sound ⟨.mA, false, false :: l, []⟩
        ⟨.mC, false, false :: true :: false :: l, []⟩ 2 rfl
      have hD2 := step290_D_mono (s := ⟨.mA, false, false :: l, []⟩)
        (s' := ⟨.mC, false, false :: true :: false :: l, []⟩) (dt := 2) rfl
      exact ⟨_, ReachesStar.trans (ReachesIn.to_star h1.2) (ReachesIn.to_star h2.2),
        le_trans hD1 hD2, Or.inr ⟨rfl, rfl, rfl⟩⟩
  · cases hd
    · -- E0: l = []
      dsimp only [IsExit290] at hex; subst hex
      have h1 := step290_sound ⟨.mE, false, [], r⟩ ⟨.mA, false, [], true :: r⟩ 1 rfl
      have hD1 := step290_D_mono (s := ⟨.mE, false, [], r⟩)
        (s' := ⟨.mA, false, [], true :: r⟩) (dt := 1) rfl
      exact ⟨_, ReachesIn.to_star h1.2, hD1, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
    · -- E1: l = [] ∨ l = [false]
      rcases hex with rfl | rfl
      · have h1 := step290_sound ⟨.mE, true, [], r⟩ ⟨.mE, false, [], true :: false :: r⟩ 2 rfl
        have hD1 := step290_D_mono (s := ⟨.mE, true, [], r⟩)
          (s' := ⟨.mE, false, [], true :: false :: r⟩) (dt := 2) rfl
        have h2 := step290_sound ⟨.mE, false, [], true :: false :: r⟩
          ⟨.mA, false, [], true :: true :: false :: r⟩ 1 rfl
        have hD2 := step290_D_mono (s := ⟨.mE, false, [], true :: false :: r⟩)
          (s' := ⟨.mA, false, [], true :: true :: false :: r⟩) (dt := 1) rfl
        exact ⟨_, ReachesStar.trans (ReachesIn.to_star h1.2) (ReachesIn.to_star h2.2),
          le_trans hD1 hD2, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
      · have h1 := step290_sound ⟨.mE, true, [false], r⟩ ⟨.mE, false, [], true :: false :: r⟩ 2 rfl
        have hD1 := step290_D_mono (s := ⟨.mE, true, [false], r⟩)
          (s' := ⟨.mE, false, [], true :: false :: r⟩) (dt := 2) rfl
        have h2 := step290_sound ⟨.mE, false, [], true :: false :: r⟩
          ⟨.mA, false, [], true :: true :: false :: r⟩ 1 rfl
        have hD2 := step290_D_mono (s := ⟨.mE, false, [], true :: false :: r⟩)
          (s' := ⟨.mA, false, [], true :: true :: false :: r⟩) (dt := 1) rfl
        exact ⟨_, ReachesStar.trans (ReachesIn.to_star h1.2) (ReachesIn.to_star h2.2),
          le_trans hD1 hD2, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩

private theorem canon_step290_isSome (s : State290) (hcan : IsCanon290 s) :
    ∃ s1 dt, step290 s = some (s1, dt) := by
  rcases hcan with ⟨_, hhd, hm | hm⟩ | ⟨_, hhd, hm⟩
  · rcases s with ⟨m, hd, l, r⟩; dsimp only at hhd hm; subst hhd hm
    rcases h1 : popB r with ⟨r0, r1⟩
    rcases h2 : popB r1 with ⟨nhd, nr⟩
    cases r0
    · exact ⟨⟨.mC, nhd, false :: true :: l, nr⟩, 2, by simp [step290, h1, h2]⟩
    · exact ⟨⟨.mA, nhd, false :: true :: l, nr⟩, 2, by simp [step290, h1, h2]⟩
  · rcases s with ⟨m, hd, l, r⟩; dsimp only at hhd hm; subst hhd hm
    rcases h1 : popB l with ⟨nhd, nl⟩
    exact ⟨⟨.mC, nhd, nl, true :: r⟩, 1, by simp [step290, h1]⟩
  · rcases s with ⟨m, hd, l, r⟩; dsimp only at hhd hm; subst hhd hm
    rcases h1 : popB l with ⟨nhd, nl⟩
    exact ⟨⟨.mC, nhd, nl, true :: r⟩, 1, by simp [step290, h1]⟩

/-- Positive-step (`⊢⁺`) closure of canonical extremities on `tm290`:
from ANY canonical state with `D s ≥ 0`, reaches in `≥ 1` raw TM steps either
another canonical state with `D s' ≥ 0` or a halting configuration. -/
theorem step_to_canon_290 (s : State290) (hcan : IsCanon290 s) (hD : D s ≥ 0) :
    ∃ cfg' : Cfg (Fin 2) (Fin 6),
      ((enc290 s) [tm290]⊢⁺ cfg') ∧
      ((∃ s' : State290, D s' ≥ 0 ∧ IsCanon290 s' ∧ cfg' = enc290 s') ∨
       (step tm290 cfg').isNone) := by
  rcases canon_step290_isSome s hcan with ⟨s1, dt, hstep⟩
  have hplus : (enc290 s) [tm290]⊢⁺ enc290 s1 := step290_reachesPlus hstep
  have hD1 : D s1 ≥ D s := step290_D_mono hstep
  rcases interior_reaches_exit_or_halt s1 with ⟨cfg', hreach2, hfin⟩
  rcases hfin with ⟨t', hDt, hex, hcfg⟩ | hhalt
  · subst hcfg
    rcases turnaround_exit t' hex with ⟨s', hreach3, hDs', hcan'⟩
    exact ⟨enc290 s', ReachesPlus.trans_star hplus (ReachesStar.trans hreach2 hreach3),
      Or.inl ⟨s', by omega, hcan', rfl⟩⟩
  · exact ⟨cfg', ReachesPlus.trans_star hplus hreach2, Or.inr hhalt⟩

end BusyBeaver.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH
