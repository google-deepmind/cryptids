/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# Standard 2-Symbol, 1-Tape Busy Beaver Turing Machines

This module provides a zero-ambiguity formalization of standard 2-symbol, 1-tape Busy Beaver
Turing machines following the canonical Radó / `bbchallenge` convention:

- **States**: `N` active (non-halting) states indexed by `Fin N`, plus a distinct `HALT` state
  represented by `none : Option (Fin N)`. The `HALT` state is **not** counted in `N`.
- **Alphabet**: `Bool` (`false` = `0` = blank, `true` = `1`).
- **Tape**: bi-infinite 1D tape `ℤ → Bool`, initialized to all `false`, with head initially at `0 :
  ℤ`.
- **Start state**: `0 : Fin N` (requiring `[NeZero N]`).
- **Step semantics**: In active state `q : Fin N`, reading `sym := c.tape c.head`, look up
  `t := M.trans q sym`, write `t.write` at `c.head`, move `c.head` by `t.dir.delta` (`L ↦ -1`, `R ↦
  +1`),
  and transition to `t.next` (`some q'` or `none` = `HALT`). Halted configurations (`state = none`)
  stutter unchanged, making `steps` total and halting monotone in the step count.
- **Halting**: `M.Halts` holds iff `∃ k, (M.steps k Config.init).IsHalted`.

In addition to the canonical `ℤ → Bool` semantics, this module provides:
1. Multi-step execution algebra (`steps_add`, `Reaches`, halt-preservation, big-step non-halting,
   and an abstract VM simulation equivalence `haltsFrom_iff_terminates`).
2. Locality, tape-window framing, translation invariance (`Config.shift`), and submachine
   state-agreement lemmas.
3. A finitely-supported `Zipper` tape (`left : List Bool`, `cur : Bool`, `right : List Bool`)
   and `ZConfig` with exact bisimulation `(M.zsteps k zc).toConfig = M.steps k zc.toConfig`,
   trailing-blank canonicalization (`Zipper.trim`), and generalized left/right scan-loop lemmas
   for fast, kernel-checked proofs without `native_decide`.
-/

@[expose] public section

namespace ZfcIndependentTm

/-! ## Core Machine Definitions -/

/-- Head movement direction on a 1D tape (`L` = `-1`, `R` = `+1`). -/
inductive Dir : Type
  | L : Dir
  | R : Dir
  deriving DecidableEq, Repr, Inhabited

namespace Dir

/-- Signed integer displacement of a single head move. -/
@[simp] def delta : Dir → ℤ
  | .L => -1
  | .R => 1

/-- Opposite direction. -/
@[simp] def flip : Dir → Dir
  | .L => .R
  | .R => .L

@[simp] theorem flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

@[simp] theorem delta_flip (d : Dir) : d.flip.delta = -d.delta := by
  cases d <;> rfl

end Dir

/-- A transition entry in an `N`-state, 2-symbol Busy Beaver Turing machine.
- `write`: symbol written to the current tape cell (`false` = `0`, `true` = `1`).
- `dir`: head movement direction (`L` or `R`).
- `next`: `some q` to continue in state `q : Fin N`, or `none` to enter `HALT`
  (the `HALT` state is not counted among the `N` states). -/
structure Transition (N : ℕ) : Type where
  write : Bool
  dir : Dir
  next : Option (Fin N)
  deriving DecidableEq, Repr

namespace Transition

/-- Non-halting transition writing `write`, moving `dir`, and entering state `next`. -/
abbrev go {N : ℕ} (write : Bool) (dir : Dir) (next : Fin N) : Transition N :=
  ⟨write, dir, some next⟩

/-- Halting transition (defaults to canonical `bbchallenge` `1RZ`). -/
abbrev halt {N : ℕ} (write : Bool := true) (dir : Dir := .R) : Transition N :=
  ⟨write, dir, none⟩

end Transition

/-- Standard 2-symbol, 1-tape Busy Beaver Turing machine with `N` non-halting states (`Fin N`). -/
structure TM (N : ℕ) : Type where
  trans : Fin N → Bool → Transition N

/-- Exact Busy Beaver state count (number of non-halting states). -/
@[simp] def TM.numStates {N : ℕ} (_ : TM N) : ℕ := N

/-! ## Canonical Bi-Infinite Tape (`ℤ → Bool`) -/

/-- Bi-infinite binary tape (`false` = `0` = blank, `true` = `1`). -/
abbrev Tape : Type := ℤ → Bool

namespace Tape

/-- All-blank (`false` / `0`) initial tape. -/
def blank : Tape := fun _ => false

@[simp] theorem blank_apply (i : ℤ) : blank i = false := rfl

/-- Update a single tape cell at `pos` to `val`. -/
def write (t : Tape) (pos : ℤ) (val : Bool) : Tape :=
  fun i => if i = pos then val else t i

@[simp] theorem write_self (t : Tape) (pos : ℤ) (val : Bool) :
    write t pos val pos = val := by
  simp [write]

theorem write_ne (t : Tape) {pos i : ℤ} (val : Bool) (h : i ≠ pos) :
    write t pos val i = t i := by
  simp [write, h]

theorem write_eq_self (t : Tape) (pos : ℤ) (val : Bool) (h : t pos = val) :
    write t pos val = t := by
  funext i
  by_cases hi : i = pos
  · subst hi; simp [write, h]
  · simp [write, hi]

theorem write_write_same (t : Tape) (pos : ℤ) (v₁ v₂ : Bool) :
    write (write t pos v₁) pos v₂ = write t pos v₂ := by
  funext i
  by_cases hi : i = pos <;> simp [write, hi]

theorem write_write_comm (t : Tape) {p₁ p₂ : ℤ} (h : p₁ ≠ p₂) (v₁ v₂ : Bool) :
    write (write t p₁ v₁) p₂ v₂ = write (write t p₂ v₂) p₁ v₁ := by
  funext i
  by_cases h1 : i = p₁ <;> by_cases h2 : i = p₂
  · exact absurd (h1.symm.trans h2) h
  · simp [write, h1, h]
  · simp [write, h2, h.symm]
  · simp [write, h1, h2]

/-- Shift a tape right by `d` (new cell `i` equals old cell `i - d`). -/
def shift (t : Tape) (d : ℤ) : Tape := fun i => t (i - d)

@[simp] theorem shift_apply (t : Tape) (d i : ℤ) : shift t d i = t (i - d) := rfl

@[simp] theorem shift_zero (t : Tape) : shift t 0 = t := by
  funext i; simp [shift]

theorem shift_shift (t : Tape) (d₁ d₂ : ℤ) : shift (shift t d₁) d₂ = shift t (d₁ + d₂) := by
  funext i
  simp only [shift]
  congr 1
  omega

theorem shift_write (t : Tape) (pos d : ℤ) (val : Bool) :
    shift (write t pos val) d = write (shift t d) (pos + d) val := by
  funext i
  by_cases h : i = pos + d
  · subst h; simp [shift, write]
  · have h' : i - d ≠ pos := by omega
    simp [shift, write, h, h']

@[simp] theorem shift_blank (d : ℤ) : shift blank d = blank := rfl

/-- Write a contiguous list of bits `bs` left-to-right starting at `start`. -/
def writeList (t : Tape) (start : ℤ) : List Bool → Tape
  | [] => t
  | b :: bs => writeList (write t start b) (start + 1) bs

@[simp] theorem writeList_nil (t : Tape) (start : ℤ) : writeList t start [] = t := rfl

@[simp] theorem writeList_cons (t : Tape) (start : ℤ) (b : Bool) (bs : List Bool) :
    writeList t start (b :: bs) = writeList (write t start b) (start + 1) bs := rfl

theorem writeList_append (t : Tape) (start : ℤ) (bs₁ bs₂ : List Bool) :
    writeList t start (bs₁ ++ bs₂) =
      writeList (writeList t start bs₁) (start + bs₁.length) bs₂ := by
  induction bs₁ generalizing t start with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, writeList_cons, List.length_cons, ih]
    congr 1
    omega

theorem writeList_apply_lt (t : Tape) (start : ℤ) (bs : List Bool) {i : ℤ} (h : i < start) :
    writeList t start bs i = t i := by
  induction bs generalizing t start with
  | nil => rfl
  | cons b bs ih =>
    rw [writeList_cons, ih (write t start b) (start + 1) (by omega)]
    exact write_ne t b (by omega)

theorem writeList_apply_ge (t : Tape) (start : ℤ) (bs : List Bool) {i : ℤ}
    (h : start + bs.length ≤ i) : writeList t start bs i = t i := by
  induction bs generalizing t start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [writeList_cons, ih (write t start b) (start + 1) (by omega)]
    exact write_ne t b (by omega)

theorem writeList_apply_of_lt (t : Tape) (start : ℤ) (bs : List Bool) {k : ℕ}
    (hk : k < bs.length) : writeList t start bs (start + k) = bs[k] := by
  induction bs generalizing t start k with
  | nil => cases hk
  | cons b bs ih =>
    cases k with
    | zero =>
      rw [writeList_cons, Int.ofNat_zero, Int.add_zero]
      rw [writeList_apply_lt (write t start b) (start + 1) bs (by omega)]
      simp
    | succ k' =>
      rw [writeList_cons]
      have hk' : k' < bs.length := by simpa using hk
      have heq : start + (k' + 1 : ℕ) = (start + 1) + (k' : ℕ) := by omega
      rw [heq, ih (write t start b) (start + 1) hk']
      rfl

theorem shift_writeList (t : Tape) (start d : ℤ) (bs : List Bool) :
    shift (writeList t start bs) d = writeList (shift t d) (start + d) bs := by
  induction bs generalizing t start with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeList_cons, ih, shift_write]
    congr 1
    omega

/-- Read `len` consecutive cells starting at `start` (left-to-right). -/
def readWindow (t : Tape) (start : ℤ) (len : ℕ) : List Bool :=
  (List.range len).map (fun (k : ℕ) => t (start + (k : ℤ)))

@[simp] theorem readWindow_length (t : Tape) (start : ℤ) (len : ℕ) :
    (readWindow t start len).length = len := by
  simp [readWindow]

theorem readWindow_getElem (t : Tape) (start : ℤ) (len k : ℕ)
    (hk : k < (readWindow t start len).length) :
    (readWindow t start len)[k] = t (start + k) := by
  simp [readWindow]

theorem readWindow_eq_of_eqOn {t₁ t₂ : Tape} {start : ℤ} {len : ℕ}
    (h : ∀ k : ℕ, k < len → t₁ (start + k) = t₂ (start + k)) :
    readWindow t₁ start len = readWindow t₂ start len := by
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [readWindow_length] at hk
  simp [readWindow, h k hk]

theorem readWindow_writeList (t : Tape) (start : ℤ) (bs : List Bool) :
    readWindow (writeList t start bs) start bs.length = bs := by
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [readWindow_length] at hk
  rw [readWindow_getElem, writeList_apply_of_lt t start bs hk]

end Tape

/-! ## Configurations and Canonical Step Semantics -/

/-- Instantaneous configuration of an `N`-state, 2-symbol Turing machine.
- `state = some q`: running in state `q : Fin N`.
- `state = none`: halted (`HALT`). -/
@[ext] structure Config (N : ℕ) : Type where
  state : Option (Fin N)
  head : ℤ
  tape : Tape

namespace Config

/-- Predicate stating that a configuration is in the `HALT` state. -/
def IsHalted {N : ℕ} (c : Config N) : Prop := c.state = none

instance instDecidableIsHalted {N : ℕ} (c : Config N) : Decidable c.IsHalted :=
  inferInstanceAs (Decidable (c.state = none))

/-- Standard Busy Beaver initial configuration: state `0`, head `0`, all-`false` tape. -/
def init {N : ℕ} [NeZero N] : Config N :=
  ⟨some 0, 0, Tape.blank⟩

@[simp] theorem not_isHalted_init {N : ℕ} [NeZero N] : ¬ (Config.init (N := N)).IsHalted := by
  simp [Config.init, IsHalted]

/-- Translate both the tape and head right by `d`. -/
def shift {N : ℕ} (c : Config N) (d : ℤ) : Config N :=
  ⟨c.state, c.head + d, Tape.shift c.tape d⟩

@[simp] theorem shift_zero {N : ℕ} (c : Config N) : c.shift 0 = c := by
  ext <;> simp [shift]

theorem shift_shift {N : ℕ} (c : Config N) (d₁ d₂ : ℤ) :
    (c.shift d₁).shift d₂ = c.shift (d₁ + d₂) := by
  ext
  · rfl
  · simp [shift]; omega
  · simp [shift, Tape.shift_shift]

@[simp] theorem isHalted_shift {N : ℕ} (c : Config N) (d : ℤ) :
    (c.shift d).IsHalted ↔ c.IsHalted := Iff.rfl

end Config

namespace TM

variable {N : ℕ}

/-- Single step of Turing machine `M`. Halted configurations (`state = none`) stutter unchanged. -/
def step (M : TM N) (c : Config N) : Config N :=
  match c.state with
  | none => c
  | some q =>
    let t := M.trans q (c.tape c.head)
    { state := t.next
      head := c.head + t.dir.delta
      tape := Tape.write c.tape c.head t.write }

/-- Execute `k` steps of `M` starting from configuration `c`. -/
def steps (M : TM N) : ℕ → Config N → Config N
  | 0, c => c
  | k + 1, c => M.steps k (M.step c)

/-- Multi-step reachability: `c₂` is reached from `c₁` in finitely many steps of `M`. -/
def Reaches (M : TM N) (c₁ c₂ : Config N) : Prop :=
  ∃ k : ℕ, M.steps k c₁ = c₂

/-- `M` is halted after `k` steps from configuration `c`. -/
def HaltsIn (M : TM N) (k : ℕ) (c : Config N) : Prop :=
  (M.steps k c).IsHalted

/-- `M` eventually halts when started from configuration `c`. -/
def HaltsFrom (M : TM N) (c : Config N) : Prop :=
  ∃ k : ℕ, (M.steps k c).IsHalted

/-- Standard Busy Beaver halting predicate: `M` halts from the all-blank tape in state `0`. -/
def Halts [NeZero N] (M : TM N) : Prop :=
  M.HaltsFrom Config.init

/-! ### Basic Multi-Step Algebra & Halt Preservation -/

@[simp] theorem step_halted (M : TM N) {c : Config N} (h : c.IsHalted) : M.step c = c := by
  dsimp [Config.IsHalted] at h
  simp [step, h]

theorem step_running (M : TM N) {c : Config N} {q : Fin N} (h : c.state = some q) :
    M.step c =
      let t := M.trans q (c.tape c.head)
      ⟨t.next, c.head + t.dir.delta, Tape.write c.tape c.head t.write⟩ := by
  simp [step, h]

@[simp] theorem steps_zero (M : TM N) (c : Config N) : M.steps 0 c = c := rfl

@[simp] theorem steps_one (M : TM N) (c : Config N) : M.steps 1 c = M.step c := rfl

theorem steps_succ (M : TM N) (k : ℕ) (c : Config N) :
    M.steps (k + 1) c = M.steps k (M.step c) := rfl

theorem steps_add (M : TM N) (a b : ℕ) (c : Config N) :
    M.steps (a + b) c = M.steps b (M.steps a c) := by
  induction a generalizing c with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, steps_succ, ih, steps_succ]

theorem steps_succ' (M : TM N) (k : ℕ) (c : Config N) :
    M.steps (k + 1) c = M.step (M.steps k c) := by
  rw [steps_add, steps_one]

@[simp] theorem steps_halted (M : TM N) {c : Config N} (h : c.IsHalted) (k : ℕ) :
    M.steps k c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, step_halted M h, ih]

theorem steps_eq_of_halted_le (M : TM N) {c : Config N} {m k : ℕ}
    (hm : (M.steps m c).IsHalted) (hle : m ≤ k) :
    M.steps k c = M.steps m c := by
  have hk : k = m + (k - m) := by omega
  rw [hk, steps_add, steps_halted M hm]

theorem isHalted_steps_mono (M : TM N) {c : Config N} {m k : ℕ}
    (hm : (M.steps m c).IsHalted) (hle : m ≤ k) :
    (M.steps k c).IsHalted := by
  rw [steps_eq_of_halted_le M hm hle]
  exact hm

theorem Reaches.refl (M : TM N) (c : Config N) : M.Reaches c c :=
  ⟨0, rfl⟩

theorem Reaches.step (M : TM N) (c : Config N) : M.Reaches c (M.step c) :=
  ⟨1, rfl⟩

theorem Reaches.of_steps (M : TM N) (k : ℕ) (c : Config N) : M.Reaches c (M.steps k c) :=
  ⟨k, rfl⟩

theorem Reaches.trans {M : TM N} {c₁ c₂ c₃ : Config N}
    (h₁ : M.Reaches c₁ c₂) (h₂ : M.Reaches c₂ c₃) : M.Reaches c₁ c₃ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, steps_add M k₁ k₂ c₁⟩

theorem haltsFrom_of_isHalted (M : TM N) {c : Config N} (h : c.IsHalted) : M.HaltsFrom c :=
  ⟨0, h⟩

theorem haltsFrom_iff_of_reaches {M : TM N} {c₁ c₂ : Config N} (h : M.Reaches c₁ c₂) :
    M.HaltsFrom c₁ ↔ M.HaltsFrom c₂ := by
  rcases h with ⟨k, rfl⟩
  constructor
  · rintro ⟨m, hm⟩
    by_cases hkm : k ≤ m
    · refine ⟨m - k, ?_⟩
      have heq : k + (m - k) = m := by omega
      rw [← steps_add, heq]
      exact hm
    · refine ⟨0, ?_⟩
      exact isHalted_steps_mono M (k := k) hm (by omega)
  · rintro ⟨m, hm⟩
    exact ⟨k + m, by rw [steps_add]; exact hm⟩

theorem haltsFrom_step_iff (M : TM N) (c : Config N) :
    M.HaltsFrom c ↔ M.HaltsFrom (M.step c) :=
  haltsFrom_iff_of_reaches (Reaches.step M c)

theorem haltsFrom_steps_iff (M : TM N) (k : ℕ) (c : Config N) :
    M.HaltsFrom c ↔ M.HaltsFrom (M.steps k c) :=
  haltsFrom_iff_of_reaches (Reaches.of_steps M k c)

theorem halts_iff_haltsFrom_of_reaches [NeZero N] {M : TM N} {c : Config N}
    (h : M.Reaches Config.init c) : M.Halts ↔ M.HaltsFrom c :=
  haltsFrom_iff_of_reaches h

/-! ### Translation Invariance -/

theorem step_shift (M : TM N) (c : Config N) (d : ℤ) :
    M.step (c.shift d) = (M.step c).shift d := by
  rcases c with ⟨state, head, tape⟩
  cases state with
  | none => rfl
  | some q =>
    simp only [step, Config.shift, Tape.shift_apply]
    have hsub : head + d - d = head := by omega
    rw [hsub]
    exact Config.ext rfl (by dsimp; omega) (Tape.shift_write tape head d _).symm

theorem steps_shift (M : TM N) (k : ℕ) (c : Config N) (d : ℤ) :
    M.steps k (c.shift d) = (M.steps k c).shift d := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [steps_succ, step_shift, ih, steps_succ]

theorem haltsFrom_shift_iff (M : TM N) (c : Config N) (d : ℤ) :
    M.HaltsFrom (c.shift d) ↔ M.HaltsFrom c := by
  simp only [HaltsFrom, steps_shift, Config.isHalted_shift]

/-! ### Tape Window Framing, Locality, and Submachine Agreement -/

theorem step_tape_eq_of_ne (M : TM N) (c : Config N) {i : ℤ} (h : i ≠ c.head) :
    (M.step c).tape i = c.tape i := by
  cases hst : c.state with
  | none => simp [step, hst]
  | some q => simp [step, hst, Tape.write_ne _ _ h]

/-- **Framing**: if the head stays inside region `P` on every active step before `k`,
then every tape cell outside `P` is untouched after `k` steps. -/
theorem steps_tape_eq_outside (M : TM N) (P : ℤ → Prop) (k : ℕ) (c : Config N)
    (hstay : ∀ j < k, (M.steps j c).state.isSome → P (M.steps j c).head)
    {i : ℤ} (hi : ¬ P i) :
    (M.steps k c).tape i = c.tape i := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [steps_succ]
    have hstep : (M.step c).tape i = c.tape i := by
      cases hst : c.state with
      | none => simp [step, hst]
      | some q =>
        have hP : P c.head := hstay 0 (Nat.zero_lt_succ k) (by simp [steps_zero, hst])
        exact step_tape_eq_of_ne M c (fun heq => hi (heq ▸ hP))
    rw [ih (M.step c) (fun j hj => by
      have := hstay (j + 1) (Nat.succ_lt_succ hj)
      simpa [steps_succ] using this), hstep]

/-- **Locality (Region Congruence)**: if `c₁` and `c₂` share the same state, head, and tape
contents on `P`, and `c₁` keeps its head inside `P` for all active steps `j < k`, then after `k`
steps `c₁` and `c₂` still agree on state, head, and every cell in `P`. -/
theorem steps_eq_on_region (M : TM N) (P : ℤ → Prop) (k : ℕ) (c₁ c₂ : Config N)
    (hstate : c₁.state = c₂.state)
    (hhead : c₁.head = c₂.head)
    (htape : ∀ i, P i → c₁.tape i = c₂.tape i)
    (hstay : ∀ j < k, (M.steps j c₁).state.isSome → P (M.steps j c₁).head) :
    (M.steps k c₁).state = (M.steps k c₂).state ∧
    (M.steps k c₁).head = (M.steps k c₂).head ∧
    (∀ i, P i → (M.steps k c₁).tape i = (M.steps k c₂).tape i) := by
  induction k generalizing c₁ c₂ with
  | zero => exact ⟨hstate, hhead, htape⟩
  | succ k ih =>
    have hstep :
        (M.step c₁).state = (M.step c₂).state ∧
        (M.step c₁).head = (M.step c₂).head ∧
        (∀ i, P i → (M.step c₁).tape i = (M.step c₂).tape i) := by
      cases hst : c₁.state with
      | none =>
        have hst2 : c₂.state = none := hstate.symm.trans hst
        simp only [step, hst, hst2]
        exact ⟨trivial, hhead, htape⟩
      | some q =>
        have hst2 : c₂.state = some q := hstate.symm.trans hst
        have hP : P c₁.head := hstay 0 (Nat.zero_lt_succ k) (by simp [steps_zero, hst])
        have hsym : c₁.tape c₁.head = c₂.tape c₂.head := by
          rw [← hhead]
          exact htape c₁.head hP
        simp only [step, hst, hst2, hsym]
        rw [hhead]
        refine ⟨trivial, rfl, fun i hi => ?_⟩
        by_cases heq : i = c₂.head
        · subst heq; simp [Tape.write]
        · rw [Tape.write_ne _ _ heq, Tape.write_ne _ _ heq]
          exact htape i hi
    rcases hstep with ⟨hs, hh, ht⟩
    rw [steps_succ, steps_succ]
    exact ih (M.step c₁) (M.step c₂) hs hh ht (fun j hj => by
      have := hstay (j + 1) (Nat.succ_lt_succ hj)
      simpa [steps_succ] using this)

/-- **Interval Window Frame Theorem**: combining locality and framing on `[lo, hi)`.
If `c₁` stays inside `[lo, hi)` for `j < k` and `c₂` agrees with `c₁` on state, head, and `[lo,
hi)`,
then after `k` steps `c₂` has the exact same state, head, and `[lo, hi)` window as `c₁`, while
preserving `c₂.tape` everywhere outside `[lo, hi)`. -/
theorem steps_window_frame (M : TM N) (lo hi : ℤ) (k : ℕ) (c₁ c₂ : Config N)
    (hstate : c₁.state = c₂.state)
    (hhead : c₁.head = c₂.head)
    (htape : ∀ i, lo ≤ i → i < hi → c₁.tape i = c₂.tape i)
    (hstay : ∀ j < k, (M.steps j c₁).state.isSome →
      lo ≤ (M.steps j c₁).head ∧ (M.steps j c₁).head < hi) :
    (M.steps k c₁).state = (M.steps k c₂).state ∧
    (M.steps k c₁).head = (M.steps k c₂).head ∧
    (∀ i, lo ≤ i → i < hi → (M.steps k c₁).tape i = (M.steps k c₂).tape i) ∧
    (∀ i, i < lo ∨ hi ≤ i → (M.steps k c₂).tape i = c₂.tape i) := by
  let P : ℤ → Prop := fun i => lo ≤ i ∧ i < hi
  have hloc := steps_eq_on_region M P k c₁ c₂ hstate hhead
    (fun i hP => htape i hP.1 hP.2) hstay
  have hstay₂ : ∀ j < k, (M.steps j c₂).state.isSome → P (M.steps j c₂).head := by
    intro j hj hact
    have hloc_j := steps_eq_on_region M P j c₁ c₂ hstate hhead
      (fun i hP => htape i hP.1 hP.2) (fun j' hj' => hstay j' (Nat.lt_trans hj' hj))
    rw [← hloc_j.2.1]
    exact hstay j hj (by rw [hloc_j.1]; exact hact)
  refine ⟨hloc.1, hloc.2.1, fun i hlo hhi => hloc.2.2 i ⟨hlo, hhi⟩, fun i hout => ?_⟩
  exact steps_tape_eq_outside M P k c₂ hstay₂ (fun hP => by omega)

/-- **Submachine Agreement**: if two machines `M₁, M₂` share identical transitions on every state
in `Q`, and `M₁` only visits states in `Q` during the first `k` steps from `c`, then
`M₁.steps k c = M₂.steps k c`. -/
theorem steps_eq_of_trans_eq (M₁ M₂ : TM N) (Q : Fin N → Prop)
    (hagree : ∀ q b, Q q → M₁.trans q b = M₂.trans q b)
    (k : ℕ) (c : Config N)
    (hvis : ∀ j < k, ∀ q, (M₁.steps j c).state = some q → Q q) :
    M₁.steps k c = M₂.steps k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hstep : M₁.step c = M₂.step c := by
      cases hst : c.state with
      | none => simp [step, hst]
      | some q =>
        have hQ : Q q := hvis 0 (Nat.zero_lt_succ k) q (by simp [steps_zero, hst])
        simp [step, hst, hagree q (c.tape c.head) hQ]
    rw [steps_succ, steps_succ, ← hstep]
    exact ih (M₁.step c) (fun j hj q hq =>
      hvis (j + 1) (Nat.succ_lt_succ hj) q (by simpa [steps_succ] using hq))

/-! ### Non-Halting Invariants & Abstract VM Simulation Equivalence -/

/-- Small-step non-halting invariant. -/
theorem not_haltsFrom_of_invariant (M : TM N) (Inv : Config N → Prop)
    (hnohalt : ∀ c, Inv c → ¬ c.IsHalted)
    (hstep : ∀ c, Inv c → Inv (M.step c))
    {c₀ : Config N} (h₀ : Inv c₀) : ¬ M.HaltsFrom c₀ := by
  have hInv : ∀ k c, Inv c → Inv (M.steps k c) := by
    intro k
    induction k with
    | zero => intro c hc; exact hc
    | succ k ih => intro c hc; exact ih (M.step c) (hstep c hc)
  rintro ⟨k, hk⟩
  exact hnohalt _ (hInv k c₀ h₀) hk

/-- **Big-step non-halting invariant**: if every configuration satisfying `Inv` is non-halted
and reaches another `Inv` configuration in `k > 0` steps, then `M` never halts from any `Inv`
configuration (intermediate steps do not need to be checked thanks to halting stutter!). -/
theorem not_haltsFrom_of_bigStep (M : TM N) (Inv : Config N → Prop)
    (hnohalt : ∀ c, Inv c → ¬ c.IsHalted)
    (hstep : ∀ c, Inv c → ∃ k, 0 < k ∧ Inv (M.steps k c))
    {c₀ : Config N} (h₀ : Inv c₀) : ¬ M.HaltsFrom c₀ := by
  have hreach : ∀ m : ℕ, ∃ t : ℕ, m ≤ t ∧ Inv (M.steps t c₀) := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.le_refl 0, h₀⟩
    | succ m ih =>
      rcases ih with ⟨t, hmt, hInv⟩
      rcases hstep (M.steps t c₀) hInv with ⟨k, hk, hInv'⟩
      refine ⟨t + k, by omega, ?_⟩
      rw [steps_add]
      exact hInv'
  rintro ⟨m, hm⟩
  rcases hreach m with ⟨t, hmt, hInv⟩
  exact hnohalt _ hInv (isHalted_steps_mono M hm hmt)

/-- Inductive termination predicate for an abstract deterministic VM transition `S → Option S`
(`none` = VM halted, `some s'` = next VM state). -/
inductive Terminates {S : Type*} (f : S → Option S) : S → Prop
  | halt {s : S} : f s = none → Terminates f s
  | step {s s' : S} : f s = some s' → Terminates f s' → Terminates f s

/-- **Abstract VM Simulation Equivalence** (constructive, zero `Classical.choice`):
if `Rep s c` relates abstract VM state `s` to a non-halted TM configuration `c`, each VM step
`f s = some s'` is simulated in `k > 0` TM steps, and each halted VM state `f s = none` leads
to TM halting, then `M.HaltsFrom c ↔ Terminates f s`. -/
theorem haltsFrom_iff_terminates {S : Type*} (M : TM N) (f : S → Option S)
    (Rep : S → Config N → Prop)
    (hnohalt : ∀ s c, Rep s c → ¬ c.IsHalted)
    (hhalt : ∀ s c, Rep s c → f s = none → M.HaltsFrom c)
    (hsim : ∀ s s' c, Rep s c → f s = some s' → ∃ k, 0 < k ∧ Rep s' (M.steps k c))
    {s : S} {c : Config N} (hRep : Rep s c) :
    M.HaltsFrom c ↔ Terminates f s := by
  constructor
  · rintro ⟨m, hm⟩
    induction m using Nat.strongRecOn generalizing s c with
    | ind m ih =>
      cases hf : f s with
      | none => exact Terminates.halt hf
      | some s' =>
        rcases hsim s s' c hRep hf with ⟨k, hkpos, hRep'⟩
        have hkm : k ≤ m := by
          by_cases hle : k ≤ m
          · exact hle
          · exfalso
            exact hnohalt s' _ hRep' (isHalted_steps_mono M hm (by omega))
        have hlt : m - k < m := by omega
        have hm' : (M.steps (m - k) (M.steps k c)).IsHalted := by
          rw [← steps_add]
          have heq : k + (m - k) = m := by omega
          rw [heq]
          exact hm
        exact Terminates.step hf (ih (m - k) hlt hRep' hm')
  · intro hTerm
    induction hTerm generalizing c with
    | halt hf => exact hhalt _ _ hRep hf
    | step hf _ ih =>
      rcases hsim _ _ _ hRep hf with ⟨k, _, hRep'⟩
      exact (haltsFrom_steps_iff M k c).mpr (ih hRep')

end TM

/-! ## Zipper Tape & Exact Bisimulation for Fast Kernel-Checked Proofs -/

/-- Drop trailing `false` (blank) symbols from a list of tape cells. -/
def trimFalse : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match trimFalse bs with
    | [] => if b then [true] else []
    | rest => b :: rest

private theorem list_headD_eq_getD_zero (l : List Bool) (d : Bool) :
    l.headD d = l.getD 0 d := by
  cases l <;> rfl

private theorem list_tail_getD (l : List Bool) (k : ℕ) (d : Bool) :
    l.tail.getD k d = l.getD (k + 1) d := by
  cases l <;> simp

theorem getD_trimFalse (l : List Bool) (k : ℕ) :
    (trimFalse l).getD k false = l.getD k false := by
  induction l generalizing k with
  | nil => rfl
  | cons b bs ih =>
    unfold trimFalse
    split
    · next h =>
      have hbs : ∀ n, bs.getD n false = false := fun n => by
        rw [← ih n, h]; rfl
      cases k with
      | zero => cases b <;> rfl
      | succ k' =>
        cases b
        · exact (hbs k').symm
        · exact (hbs k').symm
    · next rest h =>
      cases k with
      | zero => rfl
      | succ k' => simpa [h] using ih k'

theorem trimFalse_eq_nil_iff (l : List Bool) :
    trimFalse l = [] ↔ ∀ k : ℕ, l.getD k false = false := by
  constructor
  · intro h k
    rw [← getD_trimFalse, h]
    rfl
  · intro h
    induction l with
    | nil => rfl
    | cons b bs ih =>
      have hb : b = false := by simpa using h 0
      have hbs : trimFalse bs = [] := ih (fun k => by simpa using h (k + 1))
      subst hb
      simp [trimFalse, hbs]

theorem trimFalse_eq_of_getD_eq {l₁ l₂ : List Bool}
    (h : ∀ k : ℕ, l₁.getD k false = l₂.getD k false) :
    trimFalse l₁ = trimFalse l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    symm
    exact (trimFalse_eq_nil_iff l₂).mpr (fun k => (h k).symm)
  | cons b₁ bs₁ ih =>
    cases l₂ with
    | nil =>
      exact (trimFalse_eq_nil_iff (b₁ :: bs₁)).mpr h
    | cons b₂ bs₂ =>
      have hb : b₁ = b₂ := by simpa using h 0
      have hbs : trimFalse bs₁ = trimFalse bs₂ := ih (fun k => by simpa using h (k + 1))
      subst hb
      simp [trimFalse, hbs]

@[simp] theorem trimFalse_idem (l : List Bool) : trimFalse (trimFalse l) = trimFalse l :=
  trimFalse_eq_of_getD_eq (getD_trimFalse l)

theorem getD_append_replicate_false (l : List Bool) (n k : ℕ) :
    (l ++ List.replicate n false).getD k false = l.getD k false := by
  induction l generalizing k with
  | nil =>
    rw [List.nil_append]
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k' => simpa [List.replicate_succ] using ih k'
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k' => simpa using ih k'

/-- Zipper representation of a finitely-supported bi-infinite binary tape centered at the head.
- `left`: cells strictly left of the head, nearest-first (`left[k]` is at `head - (k + 1)`).
- `cur`: symbol at the head (`head`).
- `right`: cells strictly right of the head, nearest-first (`right[k]` is at `head + (k + 1)`).
Cells past the end of `left` or `right` are implicitly `false` (blank). -/
@[ext] structure Zipper : Type where
  left : List Bool
  cur : Bool
  right : List Bool
  deriving DecidableEq, Repr, Inhabited

namespace Zipper

/-- All-blank zipper tape. -/
def blank : Zipper := ⟨[], false, []⟩

/-- Overwrite the current head cell. -/
@[simp] def write (z : Zipper) (b : Bool) : Zipper :=
  { z with cur := b }

/-- Move the head one cell left (zero case-splits for symbolic proofs). -/
@[simp] def moveLeft (z : Zipper) : Zipper :=
  ⟨z.left.tail, z.left.headD false, z.cur :: z.right⟩

/-- Move the head one cell right (zero case-splits for symbolic proofs). -/
@[simp] def moveRight (z : Zipper) : Zipper :=
  ⟨z.cur :: z.left, z.right.headD false, z.right.tail⟩

/-- Move the head one cell in direction `d`. -/
@[simp] def move (z : Zipper) : Dir → Zipper
  | .L => z.moveLeft
  | .R => z.moveRight

/-- Write `b` and move in direction `d`. -/
@[simp] def step (z : Zipper) (b : Bool) (d : Dir) : Zipper :=
  (z.write b).move d

/-- Strip trailing blank (`false`) cells from both sides of the zipper. -/
def trim (z : Zipper) : Zipper :=
  ⟨trimFalse z.left, z.cur, trimFalse z.right⟩

@[simp] theorem trim_idem (z : Zipper) : z.trim.trim = z.trim := by
  simp [trim]

/-- Interpret a zipper centered at `head` as a canonical bi-infinite `Tape` (`ℤ → Bool`). -/
def toTape (z : Zipper) (head : ℤ) : Tape := fun i =>
  if i = head then z.cur
  else if head < i then z.right.getD (i - head - 1).toNat false
  else z.left.getD (head - i - 1).toNat false

@[simp] theorem toTape_self (z : Zipper) (head : ℤ) : z.toTape head head = z.cur := by
  simp [toTape]

theorem toTape_right (z : Zipper) (head : ℤ) (k : ℕ) :
    z.toTape head (head + (k + 1 : ℕ)) = z.right.getD k false := by
  have h1 : head + (k + 1 : ℕ) ≠ head := by omega
  have h2 : head < head + (k + 1 : ℕ) := by omega
  have h3 : (head + (k + 1 : ℕ) - head - 1).toNat = k := by omega
  simp only [toTape, h1, h2, h3, ↓reduceIte]

theorem toTape_left (z : Zipper) (head : ℤ) (k : ℕ) :
    z.toTape head (head - (k + 1 : ℕ)) = z.left.getD k false := by
  have h1 : head - (k + 1 : ℕ) ≠ head := by omega
  have h2 : ¬ head < head - (k + 1 : ℕ) := by omega
  have h3 : (head - (head - (k + 1 : ℕ)) - 1).toNat = k := by omega
  simp only [toTape, h1, h2, h3, ↓reduceIte]

@[simp] theorem toTape_blank (head : ℤ) : blank.toTape head = Tape.blank := by
  funext i
  unfold blank toTape Tape.blank
  by_cases h1 : i = head
  · simp [h1]
  · by_cases h2 : head < i <;> simp [h1, h2]

theorem toTape_write (z : Zipper) (head : ℤ) (b : Bool) :
    (z.write b).toTape head = Tape.write (z.toTape head) head b := by
  funext i
  by_cases h : i = head
  · subst h; simp [toTape, Tape.write]
  · simp [toTape, Tape.write, h]

theorem toTape_moveRight (z : Zipper) (head : ℤ) :
    z.moveRight.toTape (head + 1) = z.toTape head := by
  funext i
  by_cases h1 : i = head + 1
  · rw [h1]
    have hne : head + 1 ≠ head := by omega
    have hlt : head < head + 1 := by omega
    have h0 : (head + 1 - head - 1).toNat = 0 := by omega
    simp only [toTape, moveRight, hne, hlt, h0, ↓reduceIte, list_headD_eq_getD_zero]
  · by_cases h2 : head + 1 < i
    · have hne : i ≠ head := by omega
      have hlt : head < i := by omega
      have hidx : (i - head - 1).toNat = (i - (head + 1) - 1).toNat + 1 := by omega
      simp only [toTape, moveRight, h1, h2, hne, hlt, hidx, ↓reduceIte, list_tail_getD]
    · by_cases h3 : i = head
      · rw [h3]
        have h1' : head ≠ head + 1 := by omega
        have h2' : ¬ head + 1 < head := by omega
        have h0 : (head + 1 - head - 1).toNat = 0 := by omega
        simp only [toTape, moveRight, h1', h2', h0, ↓reduceIte]
        rfl
      · have hnotlt : ¬ head < i := by omega
        have hidx : (head + 1 - i - 1).toNat = (head - i - 1).toNat + 1 := by omega
        simp only [toTape, moveRight, h1, h2, h3, hnotlt, hidx, ↓reduceIte]
        rfl

theorem toTape_moveLeft (z : Zipper) (head : ℤ) :
    z.moveLeft.toTape (head - 1) = z.toTape head := by
  funext i
  by_cases h1 : i = head - 1
  · rw [h1]
    have hne : head - 1 ≠ head := by omega
    have hnotlt : ¬ head < head - 1 := by omega
    have h0 : (head - (head - 1) - 1).toNat = 0 := by omega
    simp only [toTape, moveLeft, hne, hnotlt, h0, ↓reduceIte, list_headD_eq_getD_zero]
  · by_cases h2 : head - 1 < i
    · by_cases h3 : i = head
      · rw [h3]
        have h1' : head ≠ head - 1 := by omega
        have h2' : head - 1 < head := by omega
        have h0 : (head - (head - 1) - 1).toNat = 0 := by omega
        simp only [toTape, moveLeft, h1', h2', h0, ↓reduceIte]
        rfl
      · have hlt : head < i := by omega
        have hidx : (i - (head - 1) - 1).toNat = (i - head - 1).toNat + 1 := by omega
        simp only [toTape, moveLeft, h1, h2, h3, hlt, hidx, ↓reduceIte]
        rfl
    · have hne : i ≠ head := by omega
      have hnotlt : ¬ head < i := by omega
      have hidx : (head - i - 1).toNat = (head - 1 - i - 1).toNat + 1 := by omega
      simp only [toTape, moveLeft, h1, h2, hne, hnotlt, hidx, ↓reduceIte, list_tail_getD]

theorem toTape_move (z : Zipper) (head : ℤ) (d : Dir) :
    (z.move d).toTape (head + d.delta) = z.toTape head := by
  cases d with
  | L => simpa [Dir.delta, Int.sub_eq_add_neg] using toTape_moveLeft z head
  | R => simpa [Dir.delta] using toTape_moveRight z head

theorem toTape_step (z : Zipper) (head : ℤ) (b : Bool) (d : Dir) :
    (z.step b d).toTape (head + d.delta) = Tape.write (z.toTape head) head b := by
  rw [step, toTape_move, toTape_write]

@[simp] theorem toTape_trim (z : Zipper) (head : ℤ) :
    z.trim.toTape head = z.toTape head := by
  funext i
  unfold trim toTape
  by_cases h1 : i = head
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : head < i
    · simp only [h1, h2, ↓reduceIte, getD_trimFalse]
    · simp only [h1, h2, ↓reduceIte, getD_trimFalse]

/-- Exact decidable characterization of canonical tape equality for zippers:
two zippers centered at the same `head` denote the exact same `ℤ → Bool` tape iff
their trimmed forms are equal. -/
theorem toTape_eq_iff (z₁ z₂ : Zipper) (head : ℤ) :
    z₁.toTape head = z₂.toTape head ↔ z₁.trim = z₂.trim := by
  constructor
  · intro h
    refine Zipper.ext ?_ ?_ ?_
    · apply trimFalse_eq_of_getD_eq
      intro k
      have hk := congrFun h (head - (k + 1 : ℕ))
      rw [toTape_left, toTape_left] at hk
      exact hk
    · have h0 := congrFun h head
      rw [toTape_self, toTape_self] at h0
      exact h0
    · apply trimFalse_eq_of_getD_eq
      intro k
      have hk := congrFun h (head + (k + 1 : ℕ))
      rw [toTape_right, toTape_right] at hk
      exact hk
  · intro h
    rw [← toTape_trim z₁, ← toTape_trim z₂, h]

theorem toTape_append_replicate_false (L R : List Bool) (c : Bool) (m n : ℕ) (head : ℤ) :
    (⟨L ++ List.replicate m false, c, R ++ List.replicate n false⟩ : Zipper).toTape head =
      (⟨L, c, R⟩ : Zipper).toTape head := by
  rw [toTape_eq_iff]
  exact Zipper.ext
    (trimFalse_eq_of_getD_eq (getD_append_replicate_false L m))
    rfl
    (trimFalse_eq_of_getD_eq (getD_append_replicate_false R n))

/-- Express a zipper's canonical tape as a single `Tape.writeList` onto `Tape.blank`. -/
theorem toTape_eq_writeList (z : Zipper) (head : ℤ) :
    z.toTape head =
      Tape.writeList Tape.blank (head - z.left.length) (z.left.reverse ++ z.cur :: z.right) := by
  funext i
  let bs := z.left.reverse ++ z.cur :: z.right
  let start : ℤ := head - z.left.length
  change z.toTape head i = Tape.writeList Tape.blank start bs i
  by_cases hlt : i < start
  · rw [Tape.writeList_apply_lt _ _ _ hlt, Tape.blank_apply]
    have hne : i ≠ head := by omega
    have hnotgt : ¬ head < i := by omega
    have hge : z.left.length ≤ (head - i - 1).toNat := by omega
    simp only [toTape, hne, hnotgt, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none hge]
    rfl
  · by_cases hge : start + bs.length ≤ i
    · rw [Tape.writeList_apply_ge _ _ _ hge, Tape.blank_apply]
      have hlen : bs.length = z.left.length + 1 + z.right.length := by
        simp [bs]; omega
      have hne : i ≠ head := by omega
      have hgt : head < i := by omega
      have hgeR : z.right.length ≤ (i - head - 1).toNat := by omega
      simp only [toTape, hne, hgt, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none hgeR]
      rfl
    · have hk_lt : (i - start).toNat < bs.length := by omega
      have hi_eq : i = start + ((i - start).toNat : ℕ) := by omega
      rw [hi_eq, Tape.writeList_apply_of_lt _ _ _ hk_lt, ← hi_eq]
      by_cases heq : i = head
      · have hk : (head - start).toNat = z.left.length := by omega
        simp only [toTape, heq, ↓reduceIte, hk, bs]
        rw [List.getElem_append_right (by simp)]
        simp
      · by_cases hgt : head < i
        · have hk : (i - start).toNat = z.left.length + 1 + (i - head - 1).toNat := by omega
          have hidxR : (i - head - 1).toNat < z.right.length := by
            simp only [bs, List.length_append, List.length_reverse, List.length_cons] at hk_lt
            omega
          simp only [toTape, heq, hgt, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hidxR, Option.getD_some]
          have hget : bs[(i - start).toNat] = (z.cur :: z.right)[(i - head - 1).toNat +
            1]'(by simp; omega) := by
            simp only [bs]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1
            simp; omega
          rw [hget]
          rfl
        · have hidxL : (head - i - 1).toNat < z.left.length := by omega
          have hkL : (i - start).toNat < z.left.reverse.length := by simp; omega
          simp only [toTape, heq, hgt, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hidxL, Option.getD_some]
          have hget : bs[(i - start).toNat] = z.left.reverse[(i - start).toNat]'hkL := by
            simp only [bs]
            exact List.getElem_append_left hkL
          rw [hget, List.getElem_reverse]
          congr 1
          omega

/-- Place `xs` (left-to-right) starting at the head, followed immediately by `c :: R`. -/
def withRightPrefix (L : List Bool) : List Bool → Bool → List Bool → Zipper
  | [], c, R => ⟨L, c, R⟩
  | x :: xs, c, R => ⟨L, x, xs ++ c :: R⟩

/-- Place `xs` (right-to-left, nearest-to-head first) starting at the head, followed leftwards by `c
:: L`. -/
def withLeftPrefix (R : List Bool) : List Bool → Bool → List Bool → Zipper
  | [], c, L => ⟨L, c, R⟩
  | x :: xs, c, L => ⟨xs ++ c :: L, x, R⟩

@[simp] theorem withRightPrefix_nil (L : List Bool) (c : Bool) (R : List Bool) :
    withRightPrefix L [] c R = ⟨L, c, R⟩ := rfl

@[simp] theorem withRightPrefix_cons (L : List Bool) (x : Bool) (xs : List Bool)
    (c : Bool) (R : List Bool) :
    withRightPrefix L (x :: xs) c R = ⟨L, x, xs ++ c :: R⟩ := rfl

@[simp] theorem withLeftPrefix_nil (R : List Bool) (c : Bool) (L : List Bool) :
    withLeftPrefix R [] c L = ⟨L, c, R⟩ := rfl

@[simp] theorem withLeftPrefix_cons (R : List Bool) (x : Bool) (xs : List Bool)
    (c : Bool) (L : List Bool) :
    withLeftPrefix R (x :: xs) c L = ⟨xs ++ c :: L, x, R⟩ := rfl

end Zipper

/-- Zipper-backed configuration of an `N`-state, 2-symbol Turing machine. -/
@[ext] structure ZConfig (N : ℕ) : Type where
  state : Option (Fin N)
  head : ℤ
  tape : Zipper
  deriving DecidableEq, Repr

namespace ZConfig

/-- Predicate stating that a zipper configuration is halted. -/
def IsHalted {N : ℕ} (zc : ZConfig N) : Prop := zc.state = none

instance instDecidableIsHalted {N : ℕ} (zc : ZConfig N) : Decidable zc.IsHalted :=
  inferInstanceAs (Decidable (zc.state = none))

/-- Standard initial zipper configuration (state `0`, head `0`, all-blank tape). -/
def init {N : ℕ} [NeZero N] : ZConfig N :=
  ⟨some 0, 0, Zipper.blank⟩

/-- Convert a zipper configuration to its canonical `Config N`. -/
def toConfig {N : ℕ} (zc : ZConfig N) : Config N :=
  ⟨zc.state, zc.head, zc.tape.toTape zc.head⟩

/-- Canonicalize trailing blanks in the zipper tape. -/
def trim {N : ℕ} (zc : ZConfig N) : ZConfig N :=
  { zc with tape := zc.tape.trim }

@[simp] theorem init_toConfig {N : ℕ} [NeZero N] :
    (ZConfig.init (N := N)).toConfig = Config.init := by
  simp [ZConfig.init, Config.init, toConfig]

@[simp] theorem isHalted_toConfig {N : ℕ} (zc : ZConfig N) :
    zc.toConfig.IsHalted ↔ zc.IsHalted := Iff.rfl

@[simp] theorem toConfig_trim {N : ℕ} (zc : ZConfig N) :
    zc.trim.toConfig = zc.toConfig := by
  simp [trim, toConfig]

theorem toConfig_eq_iff {N : ℕ} (z₁ z₂ : ZConfig N) :
    z₁.toConfig = z₂.toConfig ↔ z₁.trim = z₂.trim := by
  constructor
  · intro h
    have hs : z₁.state = z₂.state := congrArg Config.state h
    have hh : z₁.head = z₂.head := congrArg Config.head h
    have ht : z₁.tape.toTape z₁.head = z₂.tape.toTape z₂.head := congrArg Config.tape h
    rw [hh] at ht
    exact ZConfig.ext hs hh ((Zipper.toTape_eq_iff z₁.tape z₂.tape z₂.head).mp ht)
  · intro h
    rw [← toConfig_trim z₁, ← toConfig_trim z₂, h]

end ZConfig

namespace TM

variable {N : ℕ}

/-- Single zipper step of `M` (O(1) list operations per step for fast kernel reduction). -/
def zstep (M : TM N) (zc : ZConfig N) : ZConfig N :=
  match zc.state with
  | none => zc
  | some q =>
    let t := M.trans q zc.tape.cur
    { state := t.next
      head := zc.head + t.dir.delta
      tape := zc.tape.step t.write t.dir }

/-- Execute `k` zipper steps of `M`. -/
def zsteps (M : TM N) : ℕ → ZConfig N → ZConfig N
  | 0, zc => zc
  | k + 1, zc => M.zsteps k (M.zstep zc)

@[simp] theorem zstep_halted (M : TM N) {zc : ZConfig N} (h : zc.IsHalted) :
    M.zstep zc = zc := by
  dsimp [ZConfig.IsHalted] at h
  simp [zstep, h]

@[simp] theorem zsteps_zero (M : TM N) (zc : ZConfig N) : M.zsteps 0 zc = zc := rfl

@[simp] theorem zsteps_one (M : TM N) (zc : ZConfig N) : M.zsteps 1 zc = M.zstep zc := rfl

theorem zsteps_succ (M : TM N) (k : ℕ) (zc : ZConfig N) :
    M.zsteps (k + 1) zc = M.zsteps k (M.zstep zc) := rfl

theorem zsteps_add (M : TM N) (a b : ℕ) (zc : ZConfig N) :
    M.zsteps (a + b) zc = M.zsteps b (M.zsteps a zc) := by
  induction a generalizing zc with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, zsteps_succ, ih, zsteps_succ]

theorem zsteps_succ' (M : TM N) (k : ℕ) (zc : ZConfig N) :
    M.zsteps (k + 1) zc = M.zstep (M.zsteps k zc) := by
  rw [zsteps_add, zsteps_one]

@[simp] theorem zsteps_halted (M : TM N) {zc : ZConfig N} (h : zc.IsHalted) (k : ℕ) :
    M.zsteps k zc = zc := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zsteps_succ, zstep_halted M h, ih]

/-- **Exact single-step bisimulation** between `zstep` and canonical `step`. -/
theorem zstep_toConfig (M : TM N) (zc : ZConfig N) :
    (M.zstep zc).toConfig = M.step zc.toConfig := by
  rcases zc with ⟨state, head, tape⟩
  cases state with
  | none => rfl
  | some q =>
    simp only [zstep, step, ZConfig.toConfig, Zipper.toTape_self]
    exact Config.ext rfl rfl (Zipper.toTape_step tape head _ _)

/-- **Exact multi-step bisimulation** between `zsteps` and canonical `steps`. -/
theorem zsteps_toConfig (M : TM N) (k : ℕ) (zc : ZConfig N) :
    (M.zsteps k zc).toConfig = M.steps k zc.toConfig := by
  induction k generalizing zc with
  | zero => rfl
  | succ k ih => rw [zsteps_succ, steps_succ, ih, zstep_toConfig]

theorem reaches_of_zsteps {M : TM N} {k : ℕ} {z₁ z₂ : ZConfig N}
    (h : M.zsteps k z₁ = z₂) : M.Reaches z₁.toConfig z₂.toConfig :=
  ⟨k, by rw [← zsteps_toConfig, h]⟩

theorem reaches_of_zsteps_trim {M : TM N} {k : ℕ} {z₁ z₂ : ZConfig N}
    (h : (M.zsteps k z₁).trim = z₂.trim) : M.Reaches z₁.toConfig z₂.toConfig :=
  ⟨k, by rw [← zsteps_toConfig, ZConfig.toConfig_eq_iff]; exact h⟩

theorem haltsFrom_toConfig_iff (M : TM N) (zc : ZConfig N) :
    M.HaltsFrom zc.toConfig ↔ ∃ k : ℕ, (M.zsteps k zc).IsHalted := by
  simp only [HaltsFrom, ← zsteps_toConfig, ZConfig.isHalted_toConfig]

theorem halts_iff_zsteps [NeZero N] (M : TM N) :
    M.Halts ↔ ∃ k : ℕ, (M.zsteps k ZConfig.init).IsHalted := by
  rw [Halts, ← ZConfig.init_toConfig, haltsFrom_toConfig_iff]

/-! ### Reusable Zipper Scan-Loop Lemmas -/

/-- Generalized right-scan loop on `ZConfig`: if in state `q`, every symbol `x ∈ xs`
writes `f x`, moves `R`, and stays in `q`, then scanning across `xs` (placed immediately
before `nextCur :: R`) takes `xs.length` steps, pushes `(xs.map f).reverse` onto `L`,
advances `head` by `xs.length`, and lands on `nextCur`. -/
theorem zsteps_scanRight (M : TM N) (q : Fin N) (f : Bool → Bool)
    (xs L R : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : ∀ x ∈ xs, M.trans q x = ⟨f x, .R, some q⟩) :
    M.zsteps xs.length ⟨some q, head, Zipper.withRightPrefix L xs nextCur R⟩ =
      ⟨some q, head + xs.length, ⟨(xs.map f).reverse ++ L, nextCur, R⟩⟩ := by
  induction xs generalizing L head with
  | nil => simp
  | cons x xs ih =>
    have hx : M.trans q x = ⟨f x, .R, some q⟩ := hscan x (by simp)
    have hxs : ∀ y ∈ xs, M.trans q y = ⟨f y, .R, some q⟩ :=
      fun y hy => hscan y (by simp [hy])
    have h1 :
        M.zstep ⟨some q, head, Zipper.withRightPrefix L (x :: xs) nextCur R⟩ =
          ⟨some q, head + 1, Zipper.withRightPrefix (f x :: L) xs nextCur R⟩ := by
      cases xs with
      | nil => simp [zstep, hx]
      | cons y ys => simp [zstep, hx]
    rw [List.length_cons, zsteps_succ, h1, ih (f x :: L) (head + 1) hxs]
    ext
    · rfl
    · dsimp; omega
    · simp [List.append_assoc]
    · rfl
    · rfl

/-- Constant-symbol right-scan loop across `n` copies of `b`, overwriting each with `b'`. -/
theorem zsteps_scanRight_replicate (M : TM N) (q : Fin N) (b b' : Bool)
    (n : ℕ) (L R : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : M.trans q b = ⟨b', .R, some q⟩) :
    M.zsteps n ⟨some q, head, Zipper.withRightPrefix L (List.replicate n b) nextCur R⟩ =
      ⟨some q, head + n, ⟨List.replicate n b' ++ L, nextCur, R⟩⟩ := by
  have h := zsteps_scanRight M q (fun _ => b') (List.replicate n b) L R nextCur head
    (fun x hx => by
      have hxb : x = b := List.eq_of_mem_replicate hx
      subst hxb; exact hscan)
  simpa [List.length_replicate, List.map_replicate, List.reverse_replicate] using h

/-- Right-scan loop into empty (blank) right tape for `n` steps. -/
theorem zsteps_scanRight_blank (M : TM N) (q : Fin N) (b' : Bool)
    (n : ℕ) (L : List Bool) (head : ℤ)
    (hscan : M.trans q false = ⟨b', .R, some q⟩) :
    M.zsteps n ⟨some q, head, ⟨L, false, []⟩⟩ =
      ⟨some q, head + n, ⟨List.replicate n b' ++ L, false, []⟩⟩ := by
  induction n generalizing L head with
  | zero => simp
  | succ n ih =>
    have h1 : M.zstep ⟨some q, head, ⟨L, false, []⟩⟩ =
        ⟨some q, head + 1, ⟨b' :: L, false, []⟩⟩ := by
      simp [zstep, hscan]
    rw [zsteps_succ, h1, ih (b' :: L) (head + 1)]
    ext
    · rfl
    · dsimp; omega
    · simp [List.replicate_succ', List.append_assoc]
    · rfl
    · rfl

/-- Generalized left-scan loop on `ZConfig`: if in state `q`, every symbol `x ∈ xs`
writes `f x`, moves `L`, and stays in `q`, then scanning left across `xs` (placed immediately
before `nextCur :: L`) takes `xs.length` steps, pushes `(xs.map f).reverse` onto `R`,
decrements `head` by `xs.length`, and lands on `nextCur`. -/
theorem zsteps_scanLeft (M : TM N) (q : Fin N) (f : Bool → Bool)
    (xs R L : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : ∀ x ∈ xs, M.trans q x = ⟨f x, .L, some q⟩) :
    M.zsteps xs.length ⟨some q, head, Zipper.withLeftPrefix R xs nextCur L⟩ =
      ⟨some q, head - xs.length, ⟨L, nextCur, (xs.map f).reverse ++ R⟩⟩ := by
  induction xs generalizing R head with
  | nil => simp
  | cons x xs ih =>
    have hx : M.trans q x = ⟨f x, .L, some q⟩ := hscan x (by simp)
    have hxs : ∀ y ∈ xs, M.trans q y = ⟨f y, .L, some q⟩ :=
      fun y hy => hscan y (by simp [hy])
    have h1 :
        M.zstep ⟨some q, head, Zipper.withLeftPrefix R (x :: xs) nextCur L⟩ =
          ⟨some q, head - 1, Zipper.withLeftPrefix (f x :: R) xs nextCur L⟩ := by
      cases xs with
      | nil => simp [zstep, hx, Int.sub_eq_add_neg]
      | cons y ys => simp [zstep, hx, Int.sub_eq_add_neg]
    rw [List.length_cons, zsteps_succ, h1, ih (f x :: R) (head - 1) hxs]
    ext
    · rfl
    · dsimp; omega
    · rfl
    · rfl
    · simp [List.append_assoc]

/-- Constant-symbol left-scan loop across `n` copies of `b`, overwriting each with `b'`. -/
theorem zsteps_scanLeft_replicate (M : TM N) (q : Fin N) (b b' : Bool)
    (n : ℕ) (R L : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : M.trans q b = ⟨b', .L, some q⟩) :
    M.zsteps n ⟨some q, head, Zipper.withLeftPrefix R (List.replicate n b) nextCur L⟩ =
      ⟨some q, head - n, ⟨L, nextCur, List.replicate n b' ++ R⟩⟩ := by
  have h := zsteps_scanLeft M q (fun _ => b') (List.replicate n b) R L nextCur head
    (fun x hx => by
      have hxb : x = b := List.eq_of_mem_replicate hx
      subst hxb; exact hscan)
  simpa [List.length_replicate, List.map_replicate, List.reverse_replicate] using h

/-- Left-scan loop into empty (blank) left tape for `n` steps. -/
theorem zsteps_scanLeft_blank (M : TM N) (q : Fin N) (b' : Bool)
    (n : ℕ) (R : List Bool) (head : ℤ)
    (hscan : M.trans q false = ⟨b', .L, some q⟩) :
    M.zsteps n ⟨some q, head, ⟨[], false, R⟩⟩ =
      ⟨some q, head - n, ⟨[], false, List.replicate n b' ++ R⟩⟩ := by
  induction n generalizing R head with
  | zero => simp
  | succ n ih =>
    have h1 : M.zstep ⟨some q, head, ⟨[], false, R⟩⟩ =
        ⟨some q, head - 1, ⟨[], false, b' :: R⟩⟩ := by
      simp [zstep, hscan, Int.sub_eq_add_neg]
    rw [zsteps_succ, h1, ih (b' :: R) (head - 1)]
    ext
    · rfl
    · dsimp; omega
    · rfl
    · rfl
    · simp [List.replicate_succ', List.append_assoc]

end TM

end ZfcIndependentTm
