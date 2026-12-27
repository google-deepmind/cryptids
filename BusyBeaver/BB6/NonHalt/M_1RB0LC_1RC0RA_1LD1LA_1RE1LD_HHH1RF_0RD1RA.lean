/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` does not halt

`is_not_halt` is the machine from the blank tape, `is_not_halt_from_B` the same table started in
state `B`; the second one settles `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, which is this table
with the states renamed.

## Outline

*Words.* The tape left of the head is a word: blocks of `1`s with single `0`s between them. It is
written nearest cell first and without the cell of the head. With `S p = 0 1 p` (one more block),
the two digits are `X0 p = S (S p)` and `X1 p = 1111 p`, and `dig k v U` is `U` with the `k` binary
digits of `v` behind it, the lowest digit nearest to the head.

*Ticks and hits.* A tick takes the head once over the word `V` and leaves `V'`. The two digits make
a binary counter: if `V` ticks to `V'`, then `X0 V` ticks to `X1 V` and `X1 V` to `X0 V'`. Some
words are overflow words, `(2k+1)` and `(2k+1, 2, 4d+1)` as lists of block lengths. Their tick is a
hit: it uses three cells `111` right of the head, and with another tape there the machine can halt.
So the proof has to show that each hit falls in front of `111`.

*Fuel.* Nothing below says that a word reaches its next hit. `Goes m κ m' κ'` says: for `n ≤ m`, if
the machine makes `n - (m - m')` steps from `κ' R`, then it makes `n` steps from `κ R`. With fuel
`m = 0` this holds for all `κ` and `κ'`. The proof is an induction on the fuel `m` and shows for
every `m` that the machine makes `m` steps.

*Frames.* A frame is a base word `V` with one more short block and a block of `4b+1`, `4b+2` or
`4b+3` cells (`Fb`, `Gb`, `Hb`). It runs through `2^(b-1)` or `2^b` ticks of `V`. The cases are:
(F0) no hit, (F1) one hit in `Fb`, (G1) one hit in `Gb`, (F2) two hits in `Fb`. The frame ends in
the next frame, or a new base is born, which is `V'` or its successor with new digits.

*Class words.* These are the words `S (dig k v U)` with `U` one of two roots and `v` not too large.
(Sp) says that a word ticks until it is an overflow word of a known form, at a time within explicit
bounds. The form also gives the time of the second hit, and after that one the word is a counter
with more digits than before. (RUN) is a base with (Sp) in front of groups `1111` and `1110` and
then steps for ever: by these bounds every hit falls in front of `111`. Each new base is a class
word, or the tick of one, with digits `X0` or `X1` (or none) nearest to the head; so it has (Sp)
again, with less fuel. (XM) does the same for the ticks of a frame word, and gives (Sp) for the next
digits.

*Start.* After 527 steps from the blank tape the machine is at `X0 W`, where `W` is `X1` of a class
word; after 62 steps when started in state `B`, where `W` is the single block `1111`. Both `W` have
(Sp), and the tape right of the head gives steps for ever, so (RUN) applies with every fuel.
-/

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA

@[expose] public section

/-- `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"

/-- `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

end

/-! ## The machine and its runs

A tape is split at the head into two streams of cells: `l` lists the cells left of the head, nearest
first, and `r` the cell under the head and the cells right of it.  A lemma for all `l` and `r` holds
for every surrounding tape.  Runs from blank tape are computed on finite lists (`lrun`) and carried
over to streams (`lrun_steps`). -/

/-- One side of the tape, nearest cell first. -/
abbrev Tape := Nat → Bool

/-- The cell `a` in front of `s`. -/
def cons (a : Bool) (s : Tape) : Tape
  | 0 => a
  | n + 1 => s n

/-- `s` without its first cell. -/
def tail (s : Tape) : Tape := fun n => s (n + 1)

/-- Only 0s. -/
def blank : Tape := fun _ => false

@[simp] theorem cons_zero (a : Bool) (s : Tape) : cons a s 0 = a := rfl
@[simp] theorem cons_succ (a : Bool) (s : Tape) (n : Nat) : cons a s (n + 1) = s n := rfl

inductive Dir where
  | L | R
  deriving DecidableEq

/-- A configuration: the tape left of the head, the tape from the head on, the state. -/
structure Cfg (Q : Type) where
  l : Tape
  r : Tape
  st : Q

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- One step, `none` if the table has no entry. -/
def step (c : Cfg Q) : Option (Cfg Q) :=
  match δ c.st (c.r 0) with
  | none => none
  | some (w, .R, q) => some ⟨cons w c.l, tail c.r, q⟩
  | some (w, .L, q) => some ⟨tail c.l, cons (c.l 0) (cons w (tail c.r)), q⟩

/-- `n` steps, `none` if the machine halts before. -/
def steps : Nat → Cfg Q → Option (Cfg Q)
  | 0, c => some c
  | n + 1, c =>
    match step δ c with
    | none => none
    | some d => steps n d

/-- Blank tape, state `q`. -/
def blankCfg (q : Q) : Cfg Q := ⟨blank, blank, q⟩

theorem steps_add (a b : Nat) (c : Cfg Q) : steps δ (a + b) c = (steps δ a c).bind (steps δ b) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [steps]
    cases step δ c with
    | none => rfl
    | some d => exact ih d

theorem steps_seq {a b : Nat} {c d e : Cfg Q} (h : steps δ a c = some d)
    (h' : steps δ b d = some e) :
    steps δ (a + b) c = some e := by
  rw [steps_add, h]; exact h'

theorem steps_le {a b : Nat} {c e : Cfg Q} (h : steps δ (a + b) c = some e) :
    ∃ d, steps δ a c = some d := by
  rw [steps_add] at h
  cases ha : steps δ a c with
  | none => rw [ha] at h; cases h
  | some d => exact ⟨d, rfl⟩

theorem steps_halt {a : Nat} {c d : Cfg Q} (h : steps δ a c = some d) (hd : step δ d = none)
    (b : Nat) :
    steps δ (a + (b + 1)) c = none := by
  rw [steps_add, h]
  simp [steps, hd]

/-! ## Runs on lists -/

/-- The cells of a list, then only 0s. -/
def ofList (w : List Bool) : Tape := w.foldr cons blank

theorem ofList_head (w : List Bool) : ofList w 0 = w.headD false := by cases w <;> rfl
theorem ofList_tail (w : List Bool) : tail (ofList w) = ofList w.tail := by cases w <;> rfl

/-- A configuration with finitely many cells written. -/
structure LCfg (Q : Type) where
  l : List Bool
  r : List Bool
  st : Q
  deriving DecidableEq

def LCfg.cfg (c : LCfg Q) : Cfg Q := ⟨ofList c.l, ofList c.r, c.st⟩

def lstep (c : LCfg Q) : Option (LCfg Q) :=
  match δ c.st (c.r.headD false) with
  | none => none
  | some (w, .R, q) => some ⟨w :: c.l, c.r.tail, q⟩
  | some (w, .L, q) => some ⟨c.l.tail, c.l.headD false :: w :: c.r.tail, q⟩

def lrun : Nat → LCfg Q → Option (LCfg Q)
  | 0, c => some c
  | n + 1, c =>
    match lstep δ c with
    | none => none
    | some d => lrun n d

theorem lstep_step {c d : LCfg Q} (h : lstep δ c = some d) : step δ c.cfg = some d.cfg := by
  unfold lstep at h
  unfold step LCfg.cfg
  simp only [ofList_head, ofList_tail]
  split at h
  · cases h
  · cases h; rfl
  · cases h; rfl

theorem lrun_steps {n : Nat} {c d : LCfg Q} (h : lrun δ n c = some d) :
    steps δ n c.cfg = some d.cfg := by
  induction n generalizing c with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [lrun] at h
    cases e : lstep δ c with
    | none => rw [e] at h; cases h
    | some c' =>
      rw [e] at h
      simp only [steps, lstep_step δ e]
      exact ih h

end

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq

/-- The table of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: symbol to write, move, next state;
`none` halts. -/
def table : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true  => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true  => some (false, .R, .A)
  | .C, false => some (true, .L, .D)
  | .C, true  => some (true, .L, .A)
  | .D, false => some (true, .R, .E)
  | .D, true  => some (true, .L, .D)
  | .E, false => none
  | .E, true  => some (true, .R, .F)
  | .F, false => some (false, .R, .D)
  | .F, true  => some (true, .R, .A)

/-- Blank tape, state A. -/
abbrev init : Cfg St := blankCfg .A

/-! ## Block words of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: runs with fuel, and the machine
rules

A word is a left tape without its last cell (a 1, the cell of the head).  `Goes m κ m' κ'` compares
two families of configurations over all right tapes: for `n ≤ m`, if `κ' R` runs for `n - (m - m')`
steps then `κ R` runs for `n` steps. With no fuel (`m = 0`) everything holds. -/

abbrev Stp := steps table

/-- The machine makes `n` steps from `c`. -/
def Al (n : Nat) (c : Cfg St) : Prop := ∃ c', Stp n c = some c'

theorem Al.mono {n m : Nat} {c : Cfg St} (h : Al n c) (hm : m ≤ n) : Al m c := by
  obtain ⟨c', hc⟩ := h
  have e : n = m + (n - m) := by omega
  rw [e] at hc
  exact steps_le table hc

theorem Al.zero (c : Cfg St) : Al 0 c := ⟨c, rfl⟩

theorem Al.back {s n : Nat} {c c' : Cfg St} (h : Stp s c = some c') (h' : Al (n - s) c') :
    Al n c := by
  by_cases hn : n ≤ s
  · exact Al.mono ⟨c', h⟩ hn
  · obtain ⟨d, hd⟩ := h'
    have e : n = s + (n - s) := by omega
    exact ⟨d, by rw [e]; exact steps_seq table h hd⟩

/-- At least one step from `c` to `c'`. -/
def St1 (c c' : Cfg St) : Prop := ∃ s, 1 ≤ s ∧ Stp s c = some c'

theorem St1.trans {a b c : Cfg St} (h : St1 a b) (h' : St1 b c) : St1 a c := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨t, _, e'⟩ := h'
  exact ⟨s + t, by omega, steps_seq table e e'⟩

theorem St1.of_eq {a b b' : Cfg St} (h : St1 a b) (e : b = b') : St1 a b' := e ▸ h

/-- A family of configurations over the right tape. -/
abbrev Cx := Tape → Cfg St

def Goes (m : Nat) (κ : Cx) (m' : Nat) (κ' : Cx) : Prop :=
  m' ≤ m ∧ ∀ R n, n ≤ m → Al (n - (m - m')) (κ' R) → Al n (κ R)

theorem Goes.trans {m m1 m2 : Nat} {κ κ1 κ2 : Cx} (h : Goes m κ m1 κ1) (h' : Goes m1 κ1 m2 κ2) :
    Goes m κ m2 κ2 := by
  refine ⟨Nat.le_trans h'.1 h.1, fun R n hn ha => ?_⟩
  have h1 := h.1
  have h2 := h'.1
  apply h.2 R n hn
  apply h'.2 R _ (by omega)
  have e : n - (m - m1) - (m1 - m2) = n - (m - m2) := by omega
  rw [e]; exact ha

theorem Goes.comp {m m' : Nat} {κ κ' : Cx} (h : Goes m κ m' κ') (ρ : Tape → Tape) :
    Goes m (fun R => κ (ρ R)) m' (fun R => κ' (ρ R)) :=
  ⟨h.1, fun R n hn ha => h.2 (ρ R) n hn ha⟩

theorem Goes.refl (m : Nat) (κ : Cx) : Goes m κ m κ :=
  ⟨Nat.le_refl _, fun R n _ ha => ha.mono (by omega)⟩

theorem Goes.eqv {m : Nat} {κ κ' : Cx} (h : ∀ R, St1 (κ R) (κ' R)) : Goes m κ m κ' := by
  refine ⟨Nat.le_refl _, fun R n _ ha => ?_⟩
  obtain ⟨s, _, e⟩ := h R
  exact Al.back e (ha.mono (by omega))

theorem Goes.dec {m : Nat} {κ κ' : Cx} (h : ∀ R, St1 (κ R) (κ' R)) : Goes m κ (m - 1) κ' := by
  refine ⟨by omega, fun R n _ ha => ?_⟩
  obtain ⟨s, _, e⟩ := h R
  exact Al.back e (ha.mono (by omega))

theorem Goes.zero {m : Nat} (κ κ' : Cx) (h : m = 0) : Goes m κ 0 κ' := by
  subst h
  refine ⟨Nat.le_refl _, fun R n hn _ => ?_⟩
  have : n = 0 := by omega
  subst this; exact Al.zero _

theorem Goes.al {m : Nat} {κ κ' : Cx} (h : Goes m κ 0 κ') (R : Tape) : Al m (κ R) :=
  h.2 R m (Nat.le_refl _) ((Al.zero _).mono (by omega))

/-! ## Tapes -/

abbrev i0 (X : Tape) : Tape := cons false X
abbrev i1 (X : Tape) : Tape := cons true X
/-- A new block of one cell. -/
abbrev S (p : Tape) : Tape := i0 (i1 p)
abbrev X0 (p : Tape) : Tape := S (S p)
abbrev X1 (p : Tape) : Tape := i1 (i1 (i1 (i1 p)))
/-- The group `1110` of a context (a pop). -/
abbrev P0 (R : Tape) : Tape := i1 (i1 (i1 (i0 R)))
/-- The clock `1010` of a frame that was just entered. -/
abbrev K0 (R : Tape) : Tape := i1 (i0 (i1 (i0 R)))

def x1n : Nat → Tape → Tape
  | 0, p => p
  | n + 1, p => X1 (x1n n p)

def x0n : Nat → Tape → Tape
  | 0, p => p
  | n + 1, p => X0 (x0n n p)

/-- `n` copies of the two cells `a b`. -/
def pw (a b : Bool) : Nat → Tape → Tape
  | 0, X => X
  | n + 1, X => cons a (cons b (pw a b n X))

theorem x1n_comm (n : Nat) (p : Tape) : x1n n (i1 p) = i1 (x1n n p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [x1n, ih]

theorem x1n_succ' (n : Nat) (p : Tape) : x1n (n + 1) p = x1n n (X1 p) := by
  simp only [x1n, x1n_comm]

theorem x1n_add (a b : Nat) (p : Tape) : x1n (a + b) p = x1n a (x1n b p) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; simp only [x1n, ih]

theorem x0n_succ' (n : Nat) (p : Tape) : x0n (n + 1) p = x0n n (X0 p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [x0n, ih]; rfl

theorem x0n_add (a b : Nat) (p : Tape) : x0n (a + b) p = x0n a (x0n b p) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; simp only [x0n, ih]

theorem pw_succ' (a b : Bool) (n : Nat) (X : Tape) :
    pw a b (n + 1) X = pw a b n (cons a (cons b X)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih]; rfl

theorem pw_add (a b : Bool) (n k : Nat) (X : Tape) : pw a b (n + k) X = pw a b n (pw a b k X) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; simp only [pw, ih]

theorem pw_rot (a b : Bool) (n : Nat) (X : Tape) : cons b (pw a b n X) = pw b a n (cons b X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pw, ← ih]

theorem pw11 (n : Nat) (X : Tape) : pw true true (2 * n) X = x1n n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl]; simp only [pw, x1n, ih]

theorem pw11_one (n : Nat) (X : Tape) : pw true true n (i1 X) = i1 (pw true true n X) :=
    (pw_rot true true n X).symm

/-! ## Head configurations -/

/-- In A on the last cell of the word. -/
abbrev Ast (p R : Tape) : Cfg St := ⟨p, i1 R, .A⟩
/-- In B behind the word. -/
abbrev Bst (p R : Tape) : Cfg St := ⟨i1 p, R, .B⟩
/-- In C behind the word. -/
abbrev Cst (p R : Tape) : Cfg St := ⟨i1 p, R, .C⟩

/-! ## Loops -/

theorem lp {c c' : Cfg St} (s : Nat) (h : Stp (s + 1) c = some c') : St1 c c' :=
    ⟨s + 1, by omega, h⟩

/-- Reflexive version, for loops that may be empty. -/
def St0 (c c' : Cfg St) : Prop := ∃ s, Stp s c = some c'

theorem St1.st0 {a b : Cfg St} (h : St1 a b) : St0 a b := by obtain ⟨s, _, e⟩ := h; exact ⟨s, e⟩
theorem St0.refl (a : Cfg St) : St0 a a := ⟨0, rfl⟩
theorem St0.trans {a b c : Cfg St} (h : St0 a b) (h' : St0 b c) : St0 a c := by
  obtain ⟨s, e⟩ := h
  obtain ⟨t, e'⟩ := h'
  exact ⟨s + t, steps_seq table e e'⟩
theorem St1.trans0 {a b c : Cfg St} (h : St1 a b) (h' : St0 b c) : St1 a c := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨t, e'⟩ := h'
  exact ⟨s + t, by omega, steps_seq table e e'⟩
theorem St0.trans1 {a b c : Cfg St} (h : St0 a b) (h' : St1 b c) : St1 a c := by
  obtain ⟨s, e⟩ := h
  obtain ⟨t, ht, e'⟩ := h'
  exact ⟨s + t, by omega, steps_seq table e e'⟩
theorem St0.of_eq {a b b' : Cfg St} (h : St0 a b) (e : b = b') : St0 a b' := e ▸ h

/-- A walks left over pairs of 1s. -/
theorem loopA (n : Nat) (L R : Tape) :
    St0 ⟨pw true true n L, i1 R, .A⟩ ⟨L, i1 (pw true false n R), .A⟩ := by
  induction n generalizing R with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨pw true true (n + 1) L, i1 R, .A⟩ ⟨pw true true n L, i1 (i1 (i0 R)), .A⟩ :=
      lp 1 rfl
    have e := ih (i1 (i0 R))
    rw [← pw_succ'] at e
    exact h.st0.trans e

/-- B and A walk right over `(10)^n`. -/
theorem loopB (n : Nat) (L R : Tape) :
    St0 ⟨L, pw true false n R, .B⟩ ⟨pw true false n L, R, .B⟩ := by
  induction n generalizing L with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨L, pw true false (n + 1) R, .B⟩ ⟨i1 (i0 L), pw true false n R, .B⟩ := lp 1 rfl
    have e := ih (i1 (i0 L))
    rw [← pw_succ'] at e
    exact h.st0.trans e

/-- F, D and E walk right over `(01)^n` and fill it. -/
theorem loopF (n : Nat) (L R : Tape) :
    St0 ⟨i1 L, pw false true n R, .F⟩ ⟨pw true true n (i1 L), R, .F⟩ := by
  induction n generalizing L with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨i1 L, pw false true (n + 1) R, .F⟩ ⟨i1 (i1 (i1 L)), pw false true n R, .F⟩ :=
      lp 3 rfl
    have e := ih (i1 (i1 L))
    rw [← pw_succ'] at e
    exact h.st0.trans e

/-- D walks left over 1s. -/
theorem loopD (n : Nat) (L R : Tape) : St0 ⟨x1n n L, i1 R, .D⟩ ⟨L, i1 (x1n n R), .D⟩ := by
  induction n generalizing R with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨x1n (n + 1) L, i1 R, .D⟩ ⟨x1n n L, i1 (X1 R), .D⟩ := lp 3 rfl
    have e := ih (X1 R)
    rw [← x1n_succ'] at e
    exact h.st0.trans e

/-! ## Frames -/

/-- The word (V, 4b+1, 1). -/
abbrev Fb (b : Nat) (V : Tape) : Tape := S (x1n b (S V))
/-- The word (V, 4b+2, 1). -/
abbrev Gb (b : Nat) (V : Tape) : Tape := S (i1 (x1n b (S V)))
/-- The word (V, 4b+3, 1). -/
abbrev Hb (b : Nat) (V : Tape) : Tape := S (i1 (i1 (x1n b (S V))))

theorem desc_f (b : Nat) (V R : Tape) : St1 (Ast (Fb (b + 1) V) R) (Ast V (K0 (x1n b (P0 R)))) := by
  have h1 : St1 (Ast (Fb (b + 1) V) R) ⟨x1n (b + 1) (S V), i1 (i1 (i0 R)), .D⟩ := lp 1 rfl
  rw [x1n_succ'] at h1
  have h2 := loopD b (X1 (S V)) (i1 (i0 R))
  have h3 : St1 (⟨X1 (S V), i1 (x1n b (i1 (i0 R))), .D⟩ : Cfg St)
    (Ast V (K0 (i1 (i1 (x1n b (i1 (i0 R))))))) := lp 11 rfl
  exact ((h1.trans0 h2).trans h3).of_eq (by simp only [x1n_comm])

theorem desc_g (b : Nat) (V R : Tape) : St1 (Ast (Gb b V) R) (Ast V (K0 (x1n b (i0 R)))) := by
  have h1 : St1 (Ast (Gb b V) R) ⟨i1 (x1n b (S V)), i1 (i1 (i0 R)), .D⟩ := lp 1 rfl
  rw [← x1n_comm] at h1
  have h2 := loopD b (i1 (S V)) (i1 (i0 R))
  rw [x1n_comm b (i0 R)] at h2
  have h3 : St1 (⟨i1 (S V), i1 (i1 (x1n b (i0 R))), .D⟩ : Cfg St) (Ast V (K0 (x1n b (i0 R)))) :=
    lp 8 rfl
  exact (h1.trans0 h2).trans h3

theorem desc_h (b : Nat) (V R : Tape) : St1 (Ast (Hb b V) R) (Ast V (K0 (x1n b (i1 (i0 R))))) := by
  have h1 : St1 (Ast (Hb b V) R) ⟨i1 (i1 (x1n b (S V))), i1 (i1 (i0 R)), .D⟩ := lp 1 rfl
  rw [← x1n_comm, ← x1n_comm] at h1
  have h2 := loopD b (i1 (i1 (S V))) (i1 (i0 R))
  have h3 : St1 (⟨i1 (i1 (S V)), i1 (x1n b (i1 (i0 R))), .D⟩ : Cfg St)
    (Ast V (K0 (x1n b (i1 (i0 R))))) := lp 9 rfl
  exact (h1.trans0 h2).trans h3

theorem r_tick (V Y : Tape) : St1 (Bst V (K0 Y)) (Bst (X0 V) Y) := lp 3 rfl
theorem r_step (p Y : Tape) : St1 (Bst (S p) (X1 Y)) (Ast (S (X1 p)) Y) := lp 8 rfl
theorem r_pop (p Y : Tape) : St1 (Bst (S p) (P0 Y)) (Bst (S (X1 p)) Y) := lp 9 rfl
theorem r_b0 (p Y : Tape) : St1 (Bst p (i0 Y)) (Cst (i1 p) Y) := lp 0 rfl
theorem r_c1 (p Y : Tape) : St1 (Cst (i1 (S p)) (i1 Y)) (Bst (S (i1 p)) (i1 Y)) := lp 5 rfl
theorem r_c0 (p Y : Tape) : St1 (Cst (i1 (S p)) (i0 Y)) (Ast (X1 p) Y) := lp 5 rfl
theorem r_b10 (p Y : Tape) : St1 (Bst p (i1 (i0 Y))) (Bst (S p) Y) := lp 1 rfl
theorem r_d0 (V Y : Tape) : St1 (Ast (X0 V) Y) (Bst (X1 V) Y) := lp 6 rfl
theorem r_d1 (V Y : Tape) : St1 (Ast (X1 V) Y) (Ast V (K0 Y)) := lp 3 rfl

/-- The context of the real run: a step for ever. -/
abbrev Rt : Tape := K0 blank

theorem r_root (p : Tape) : St1 (Bst (S p) Rt) (Ast (S (X1 p)) Rt) := by
  refine ⟨37, by omega, ?_⟩
  refine congrArg some ?_
  refine congr (congr (congrArg Cfg.mk rfl) ?_) rfl
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- (1, 1) ticks to (4), and (4) to (1, 1, 1). -/
theorem r_s1 (Y : Tape) : St1 (Ast (S blank) (i1 Y)) (Bst (i1 (i1 (i1 blank))) (i1 Y)) := by
  refine (lp 6 rfl : St1 (Ast (S blank) (i1 Y)) ⟨X1 (tail blank), i1 Y, .B⟩).of_eq rfl
theorem r_s2 (Y : Tape) : St1 (Ast (i1 (i1 (i1 blank))) (i1 Y)) (Bst (X0 blank) (i1 Y)) := by
  exact lp 8 rfl

/-- After the walk of F: A walks left over the new block and B walks right again. -/
theorem hit_back (n j : Nat) (L0 L1 Y : Tape) (h : j ≤ n + 1)
    (h2 : ∀ X, St1 (⟨L0, i1 X, .A⟩ : Cfg St) ⟨L1, i1 (i0 X), .B⟩) :
    St1 ⟨pw true true n L0, i1 Y, .A⟩ ⟨pw true false j L1, pw true false (n + 1 - j) Y, .B⟩ := by
  have h1 := loopA n L0 Y
  have h3 := loopB j L1 (pw true false (n + 1 - j) Y)
  rw [← pw_add, show j + (n + 1 - j) = n + 1 by omega] at h3
  exact (h1.trans1 (h2 _)).trans0 h3

theorem hit_mid (n : Nat) (L Y : Tape) :
    St1 ⟨i1 (i1 L), pw false true n (i0 (i1 (i1 (i1 Y)))), .F⟩ ⟨pw true true (n + 2) (i1 L), i1 Y,
      .A⟩ := by
  have h3 := loopF n (i1 L) (i0 (i1 (i1 (i1 Y))))
  rw [pw11_one] at h3
  have h4 : St1 (⟨i1 (pw true true n (i1 L)), i0 (i1 (i1 (i1 Y))), .F⟩ : Cfg St)
      ⟨pw true true (n + 2) (i1 L), i1 Y, .A⟩ := lp 4 rfl
  exact h3.trans1 h4

theorem hit_open (n : Nat) (R : Tape) :
    St1 (⟨blank, i1 (pw true false n R), .A⟩ : Cfg St) ⟨i1 (i1 blank), pw false true n (i0 R),
      .F⟩ := by
  have h2 : St1 (⟨blank, i1 (pw true false n R), .A⟩ : Cfg St)
    ⟨i1 (i1 blank), i0 (pw true false n R), .F⟩ := lp 3 rfl
  rw [i0, pw_rot] at h2
  exact h2

/-- The overflow word (2k+1) in front of `1010 (10)^i 111`. -/
theorem hit_one (k i : Nat) (Y : Tape) :
    St1 (Ast (pw true true k blank) (K0 (pw true false i (i1 (i1 (i1 Y))))))
      (Bst (pw false true (k + 3) blank) (K0 (pw true false i Y))) := by
  have h1 := loopA k blank (pw true false (i + 2) (i1 (i1 (i1 Y))))
  rw [← pw_add] at h1
  have h2 := (h1.trans1 (hit_open _ _)).trans (hit_mid _ _ _)
  have h3 := h2.trans (hit_back (k + (i + 2) + 2) (k + 3) (i1 blank) (i1 blank) Y (by omega)
    (fun X => lp 2 rfl))
  rw [show k + (i + 2) + 2 + 1 - (k + 3) = i + 2 by omega, ← pw_rot false true (k + 3) blank] at h3
  exact h3

/-- The overflow word (2k+1, 2, 1) in front of `1010 (10)^i 111`. -/
theorem hit_two (k i : Nat) (Y : Tape) :
    St1 (Ast (Gb 0 (pw true true k blank)) (K0 (pw true false i (i1 (i1 (i1 Y))))))
      (Bst (X0 (pw true true (k + 3) blank)) (K0 (pw true false i Y))) := by
  have h0 : St1 (Ast (Gb 0 (pw true true k blank)) (K0 (pw true false i (i1 (i1 (i1 Y))))))
      ⟨pw true true k blank, i1 (pw true false 2 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y)))))),
        .A⟩ := lp 10 rfl
  have h1 := loopA k blank (pw true false 2 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y))))))
  rw [← pw_add] at h1
  have h2 := (h0.trans0 h1).trans (hit_open _ _)
  have h3 := h2.trans0 (loopF (k + 2) (i1 blank) (i0 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y)))))))
  have h4 : St1
    (⟨pw true true (k + 2) (i1 (i1 blank)), i0 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y))))), .F⟩ :
    Cfg St)
      ⟨i1 (i1 (i0 (pw true true (k + 3) blank))), i0 (pw true false (i + 1) (i1 (i1 (i1 Y)))),
        .F⟩ := by
    rw [← pw_succ']; exact lp 2 rfl
  rw [show i0 (pw true false (i + 1) (i1 (i1 (i1 Y)))) = pw false true (i + 1) (i0 (i1 (i1 (i1 Y))))
    from
    pw_rot true false (i + 1) _] at h4
  have h5 := (h3.trans h4).trans (hit_mid _ _ _)
  have h6 := h5.trans (hit_back (i + 1 + 2) 2 (i1 (i0 (pw true true (k + 3) blank)))
    (i1 (pw true true (k + 3) blank)) Y
    (by omega) (fun X => lp 2 rfl))
  exact h6

/-! ## Frames of a base word with known hit times

`V t` is the base after `t` ticks and `μ t` the fuel that is left then.  A frame (V, 4b+1, 1) that
is entered at age `T` takes `2^(b-1)` ticks of the base; `frame_*` give its exit for no hit, one hit
and two hits (F0, F1, G1, F2 in the outline). -/

/-- A tick of the word `V`, in front of a 1. -/
def TK (V : Tape) (m : Nat) (V' : Tape) (m' : Nat) : Prop :=
  m' ≤ m - 1 ∧ Goes m (fun R => Ast V (i1 R)) m' (fun R => Bst V' (i1 R))

/-- A hit: the overflow word `Z` in front of `1010 (10)^i 111`. -/
def HT (Z : Tape) (m : Nat) (W : Tape) (m' : Nat) : Prop :=
  m' ≤ m - 1 ∧ ∀ i, Goes m (fun R => Ast Z (K0 (pw true false i (i1 (i1 (i1 R)))))) m'
    (fun R => Bst W (K0 (pw true false i R)))

section
variable (V : Nat → Tape) (μ : Nat → Nat)

abbrev OK (t : Nat) : Prop := TK (V t) (μ t) (V (t + 1)) (μ (t + 1))
abbrev HI (t : Nat) : Prop := HT (V t) (μ t) (V (t + 1)) (μ (t + 1))

/-- The base ticks normally at the ages `T ≤ t < U`. -/
abbrev Nor (T U : Nat) : Prop := ∀ t, T ≤ t → t < U → OK V μ t
/-- The same, with one hit at age `h`. -/
abbrev One (T U h : Nat) : Prop := HI V μ h ∧ ∀ t, T ≤ t → t < U → t ≠ h → OK V μ t

variable {V μ}

theorem enter {T : Nat} {κ : Cx} (ρ : Tape → Tape) (h : OK V μ T)
    (hd : ∀ R, St1 (κ R) (Ast (V T) (K0 (ρ R)))) :
    Goes (μ T) κ (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (ρ R)) :=
  ((Goes.eqv hd).trans (h.2.comp fun R => i0 (i1 (i0 (ρ R))))).trans (Goes.eqv fun _ => r_tick _ _)

theorem enter_hit {T : Nat} {κ : Cx} (ρ : Tape → Tape) (h : HI V μ T)
    (hd : ∀ R, St1 (κ R) (Ast (V T) (K0 (i1 (i1 (i1 (ρ R))))))) :
    Goes (μ T) κ (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (ρ R)) :=
  ((Goes.eqv hd).trans ((h.2 0).comp ρ)).trans (Goes.eqv fun _ => r_tick _ _)

theorem enter_f {T : Nat} (b : Nat) (h : OK V μ T) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1)))
      (x1n b (P0 R))) :=
  enter _ h fun _ => desc_f b _ _

theorem enter_f_hit {T : Nat} (b : Nat) (h : HI V μ T) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1)))
      (x1n b (i0 R))) :=
  enter_hit _ h fun R => (desc_f b _ R).of_eq (by simp only [P0, x1n_comm])

theorem enter_g {T : Nat} (b : Nat) (h : OK V μ T) :
    Goes (μ T) (fun R => Ast (Gb b (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1)))
      (x1n b (i0 R))) :=
  enter _ h fun _ => desc_g b _ _

theorem enter_g_hit {T : Nat} (b : Nat) (h : HI V μ T) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1)))
      (x1n b (i1 (i0 R)))) :=
  enter_hit _ h fun R => (desc_g (b + 1) _ R).of_eq (by simp only [x1n, x1n_comm])

theorem enter_h {T : Nat} (b : Nat) (h : OK V μ T) :
    Goes (μ T) (fun R => Ast (Hb b (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1)))
      (x1n b (i1 (i0 R)))) :=
  enter _ h fun _ => desc_h b _ _

/-- `i` steps without a hit. -/
theorem runf (i : Nat) : ∀ T U, U + 1 = T + 2 ^ i → Nor V μ T U →
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n i R)) (μ U) (fun R => Bst (Fb i (V U)) R) := by
  induction i with
  | zero =>
    intro T U hU _
    have : U = T := by simpa using hU
    subst this; exact Goes.refl _ _
  | succ i ih =>
    intro T U hU h
    have p := Nat.two_pow_pos i
    have q : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = T + 2 ^ i := ⟨T + 2 ^ i - 1, by omega⟩
    have h1 := (ih T M hM fun t a b => h t a (by omega)).comp X1
    simp only [← x1n_succ'] at h1
    have h2 := h1.trans (Goes.eqv fun R => r_step _ R)
    have h3 := h2.trans (enter_f i (h M (by omega) (by omega)))
    have h4 := h3.trans ((ih (M + 1) U (by omega) fun t a b => h t (by omega) b).comp P0)
    exact h4.trans (Goes.eqv fun R => r_pop _ R)

theorem frame_f (b T U : Nat) (hU : U = T + 2 ^ b) (h : Nor V μ T U) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ U) (fun R => Bst (Fb (b + 1) (V U)) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_f b (h T (by omega) (by omega))
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h t (by omega) c).comp P0)
  exact h2.trans (Goes.eqv fun R => r_pop _ R)

theorem frame_g (b T U : Nat) (hU : U = T + 2 ^ b) (h : Nor V μ T U) :
    Goes (μ T) (fun R => Ast (Gb b (V T)) R) (μ U) (fun R => Cst (i1 (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_g b (h T (by omega) (by omega))
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h t (by omega) c).comp i0)
  exact h2.trans (Goes.eqv fun R => r_b0 _ R)

theorem frame_h (b T U : Nat) (hU : U = T + 2 ^ b) (h : Nor V μ T U) :
    Goes (μ T) (fun R => Ast (Hb b (V T)) R) (μ U) (fun R => Bst (S (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_h b (h T (by omega) (by omega))
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h t (by omega) c).comp
    fun R => i1 (i0 R))
  exact h2.trans (Goes.eqv fun R => r_b10 _ R)

/-- The first tick of an f-frame is a hit. -/
theorem frame_f0 (b T U : Nat) (hU : U = T + 2 ^ b) (h : One V μ T U T) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ U) (fun R => Cst (i1 (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_f_hit b h.1
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h.2 t (by omega) c (by omega)).comp
    i0)
  exact h2.trans (Goes.eqv fun R => r_b0 _ R)

/-- The first tick of a g-frame is a hit: a push. -/
theorem frame_g0 (b T U : Nat) (hU : U = T + 2 ^ b) (h : One V μ T U T) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) R) (μ U) (fun R => Bst (S (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_g_hit b h.1
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h.2 t (by omega) c (by omega)).comp
    fun R => i1 (i0 R))
  exact h2.trans (Goes.eqv fun R => r_b10 _ R)

theorem c1_g (b : Nat) (W : Tape) {m : Nat} :
    Goes m (fun R => Cst (i1 (Fb b W)) (i1 R)) m (fun R => Bst (Gb b W) (i1 R)) :=
      Goes.eqv fun R => r_c1 _ R

theorem c1_h (b : Nat) (W : Tape) {m : Nat} :
    Goes m (fun R => Cst (i1 (Gb b W)) (i1 R)) m (fun R => Bst (Hb b W) (i1 R)) :=
      Goes.eqv fun R => r_c1 _ R

/-- `i + 1` steps with one hit, in front of a 1. -/
theorem runf1 (i : Nat) :
    ∀ T U h, U + 1 = T + 2 ^ (i + 1) → T ≤ h → h < U → One V μ T U h → Goes (μ T)
      (fun R => Bst (X0 (V T)) (x1n (i + 1) (i1 R))) (μ U) (fun R => Bst (Gb i (V U)) (i1 R)) := by
  induction i with
  | zero =>
    intro T U h hU h1 h2 H
    have e1 : h = T := by simp at hU; omega
    have e2 : U = T + 2 ^ 0 := by simp at hU ⊢; omega
    subst e1
    exact ((Goes.eqv fun R => r_step _ (i1 R)).trans ((frame_f0 0 h U e2 H).comp i1)).trans
      (c1_g 0 _)
  | succ i ih =>
    intro T U h hU h1 h2 H
    have p := Nat.two_pow_pos i
    have q : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    have q' : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = T + 2 ^ (i + 1) := ⟨T + 2 ^ (i + 1) - 1, by omega⟩
    rcases Nat.lt_trichotomy h M with hm | hm | hm
    · have g1 := (ih T M h hM h1 hm ⟨H.1, fun t a b => H.2 t a (by omega)⟩).comp
        fun R => i1 (i1 (i1 (i1 R)))
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
      have g3 :=
        g2.trans ((frame_g (i + 1) M U (by omega) fun t a b => H.2 t (by omega) b (by omega)).comp
          i1)
      have g4 := g3.trans (c1_g _ _)
      simp only [x1n_succ' (i + 1)]
      exact g4
    · subst hm
      have g1 := (runf (i + 1) T h hM fun t a b => H.2 t a (by omega) (by omega)).comp
        fun R => X1 (i1 R)
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
      have g3 :=
        g2.trans ((frame_f0 (i + 1) h U (by omega) ⟨H.1, fun t a b => H.2 t (by omega) b⟩).comp i1)
      have g4 := g3.trans (c1_g _ _)
      simp only [x1n_succ' (i + 1)]
      exact g4
    · have g1 := (runf (i + 1) T M hM fun t a b => H.2 t a (by omega) (by omega)).comp
        fun R => X1 (i1 R)
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
      have g3 := g2.trans ((enter_f (i + 1) (H.2 M (by omega) (by omega) (by omega))).comp i1)
      have g4 :=
        g3.trans
          ((ih (M + 1) U h (by omega) (by omega) h2 ⟨H.1, fun t a b => H.2 t (by omega) b⟩).comp
        fun R => i1 (i1 (i0 (i1 R))))
      have g5 := g4.trans (Goes.eqv fun R => r_pop _ (i1 R))
      simp only [x1n_succ' (i + 1)]
      exact g5

/-- An f-frame with one hit that is not its first tick. -/
theorem frame_f1 (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T < h) (h2 : h < U)
    (H : One V μ T U h) :
    Goes (μ T) (fun R => Ast (Fb (b + 2) (V T)) R) (μ U) (fun R => Bst (Gb (b + 1) (V U)) R) := by
  have g1 := enter_f (b + 1) (H.2 T (by omega) (by omega) (by omega))
  have g2 :=
    g1.trans
      ((runf1 b (T + 1) U h (by omega) (by omega) h2 ⟨H.1, fun t a c => H.2 t (by omega) c⟩).comp
    fun R => i1 (i1 (i0 R)))
  exact g2.trans (Goes.eqv fun R => r_pop _ R)

/-- The rest of a g-frame after its first tick, with one hit in the first half: a call. -/
theorem grun_call (b T U h M : Nat) (hU : U + 1 = T + 2 ^ (b + 1)) (hM : M + 1 = T + 2 ^ b)
    (h1 : T ≤ h) (h2 : h ≤ M) (H : One V μ T U h) :
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) (μ U)
      (fun R => Ast (x1n (b + 1) (S (V U))) R) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have e : (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) =
    (fun R => Bst (X0 (V T)) (x1n b (X1 (i0 R)))) := by
    funext R; rw [x1n_succ']
  rw [e]
  rcases Nat.lt_or_eq_of_le h2 with hm | hm
  · cases b with
    | zero => simp at hM; omega
    | succ b =>
      have g1 := (runf1 b T M h hM h1 hm ⟨H.1, fun t a c => H.2 t a (by omega)⟩).comp
        fun R => i1 (i1 (i1 (i0 R)))
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i0 R))
      have g3 :=
        g2.trans ((frame_g (b + 1) M U (by omega) fun t a c => H.2 t (by omega) c (by omega)).comp
          i0)
      exact g3.trans (Goes.eqv fun R => r_c0 _ R)
  · subst hm
    have g1 := (runf b T h hM fun t a c => H.2 t a (by omega) (by omega)).comp fun R => X1 (i0 R)
    have g2 := g1.trans (Goes.eqv fun R => r_step _ (i0 R))
    have g3 := g2.trans ((frame_f0 b h U (by omega) ⟨H.1, fun t a c => H.2 t (by omega) c⟩).comp i0)
    exact g3.trans (Goes.eqv fun R => r_c0 _ R)

/-- The same with the hit in the second half: late. -/
theorem grun_late (b T U h M : Nat) (hU : U + 1 = T + 2 ^ (b + 1)) (hM : M + 1 = T + 2 ^ b)
    (h1 : M < h) (h2 : h < U) (H : One V μ T U h) :
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) (μ U)
      (fun R => Cst (i1 (Gb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have e : (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) =
    (fun R => Bst (X0 (V T)) (x1n b (X1 (i0 R)))) := by
    funext R; rw [x1n_succ']
  rw [e]
  cases b with
  | zero => simp at hM hU; omega
  | succ b =>
    have g1 := (runf (b + 1) T M hM fun t a c => H.2 t a (by omega) (by omega)).comp
      fun R => X1 (i0 R)
    have g2 := g1.trans (Goes.eqv fun R => r_step _ (i0 R))
    have g3 :=
      g2.trans ((frame_f1 b M U h (by omega) h1 h2 ⟨H.1, fun t a c => H.2 t (by omega) c⟩).comp i0)
    exact g3.trans (Goes.eqv fun R => r_b0 _ R)

theorem frame_g1_call (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T < h) (h2 : h ≤ T + 2 ^ b)
    (H : One V μ T U h) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) R) (μ U)
      (fun R => Ast (x1n (b + 1) (S (V U))) R) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  exact (enter_g (b + 1) (H.2 T (by omega) (by omega) (by omega))).trans
    (grun_call b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) h2
      ⟨H.1, fun t a c => H.2 t (by omega) c⟩)

theorem frame_g1_late (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T + 2 ^ b < h) (h2 : h < U)
    (H : One V μ T U h) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) (i1 R)) (μ U)
      (fun R => Bst (Hb b (V U)) (i1 R)) := by
  have p := Nat.two_pow_pos b
  exact (((enter_g (b + 1) (H.2 T (by omega) (by omega) (by omega))).trans
    (grun_late b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) h2
      ⟨H.1, fun t a c => H.2 t (by omega) c⟩)).comp
      i1).trans (c1_h _ _)

/-! ## Two hits -/

/-- A context: groups `1111` (true, a step) and `1110` (false, a pop) in front of `R`. -/
def ctx : List Bool → Tape → Tape
  | [], R => R
  | true :: gs, R => X1 (ctx gs R)
  | false :: gs, R => P0 (ctx gs R)

theorem ctx_append (a b : List Bool) (R : Tape) : ctx (a ++ b) R = ctx a (ctx b R) := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp only [List.cons_append, ctx, ih]

variable (V μ)

/-- A new base, made of the base of age `I`, with `e` digits, in front of the groups `gs` that are
left of `n`: by a push, or by a call that is still to be made. -/
def Born (m : Nat) (κ : Cx) (n lo hi : Nat) : Prop :=
  ∃ e gs I, e + 2 + gs.length = n ∧ lo < I ∧ I ≤ hi ∧
    (Goes m κ (μ I) (fun R => Bst (X0 (x1n e (S (V I)))) (ctx gs (i1 R))) ∨
     Goes m κ (μ I) (fun R => Ast (x1n (e + 1) (S (V I))) (ctx gs (i1 R))))

variable {V μ}

theorem Born.pre {m m' : Nat} {κ κ' : Cx} {n lo hi hi' : Nat} (g : Goes m κ m' κ')
    (h : Born V μ m' κ' n lo hi) (hh : hi ≤ hi') :
    Born V μ m κ n lo hi' := by
  obtain ⟨e, gs, I, h1, h2, h3, h4⟩ := h
  exact ⟨e, gs, I, h1, h2, by omega, h4.imp g.trans g.trans⟩

theorem Born.step {m : Nat} {κ κ' : Cx} {n lo hi : Nat} (x : Bool) (h : Born V μ m κ n lo hi)
    (e : ∀ R, κ' R = κ (ctx [x] (i1 R) |> tail)) : Born V μ m κ' (n + 1) lo hi := by
  obtain ⟨k, gs, I, h1, h2, h3, h4⟩ := h
  have e' : κ' = fun R => κ (tail (ctx [x] (i1 R))) := funext e
  have t1 : ∀ R, i1 (tail (ctx [x] (i1 R))) = ctx [x] (i1 R) := by
    intro R; cases x <;> (funext j; cases j <;> rfl)
  refine ⟨k, gs ++ [x], I, by simp; omega, h2, h3, ?_⟩
  subst e'
  rcases h4 with g | g
  · refine Or.inl ?_
    have := g.comp fun R => tail (ctx [x] (i1 R))
    simpa only [t1, ctx_append] using this
  · refine Or.inr ?_
    have := g.comp fun R => tail (ctx [x] (i1 R))
    simpa only [t1, ctx_append] using this

/-- An f-frame that starts with a hit and has a second one: a call or late. -/
theorem frame_f0h (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T < h) (h2 : h < U)
    (H0 : HI V μ T) (H1 : HI V μ h) (H : ∀ t, T < t → t < U → t ≠ h → OK V μ t) :
    (h ≤ T + 2 ^ b ∧ Goes (μ T) (fun R => Ast (Fb (b + 2) (V T)) R) (μ U)
      (fun R => Ast (x1n (b + 1) (S (V U))) R)) ∨
      (T + 2 ^ b < h ∧ Goes (μ T) (fun R => Ast (Fb (b + 2) (V T)) (i1 R)) (μ U)
      (fun R => Bst (Hb b (V U)) (i1 R))) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have g1 := enter_f_hit (b + 1) H0
  by_cases hb : h ≤ T + 2 ^ b
  · exact Or.inl ⟨hb, g1.trans (grun_call b (T + 1) U h (T + 2 ^ b) (by omega) (by omega)
      (by omega) hb
      ⟨H1, fun t a c => H t (by omega) c⟩)⟩
  · exact Or.inr
      ⟨by omega, ((g1.trans (grun_late b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) h2
      ⟨H1, fun t a c => H t (by omega) c⟩)).comp i1).trans (c1_h _ _)⟩

/-- `i` steps with two hits. -/
theorem runf2 (i : Nat) :
    ∀ T U h1 h2, U + 1 = T + 2 ^ i → T ≤ h1 → h1 < h2 → h2 < U → HI V μ h1 → HI V μ h2 →
      (∀ t, T ≤ t → t < U → t ≠ h1 → t ≠ h2 → OK V μ t) → (∃ j, i = j + 2 ∧ T + 2 ^ (j + 1) ≤ h2 ∧
      Goes (μ T) (fun R => Bst (X0 (V T)) (x1n i (i1 R))) (μ U)
      (fun R => Bst (Hb j (V U)) (i1 R))) ∨
      Born V μ (μ T) (fun R => Bst (X0 (V T)) (x1n i (i1 R))) i h2 U := by
  induction i with
  | zero => intro T U h1 h2 hU a b c; simp at hU; omega
  | succ i ih =>
    intro T U h1 h2 hU a1 a2 a3 H1 H2 H
    have p := Nat.two_pow_pos i
    have q : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = T + 2 ^ i := ⟨T + 2 ^ i - 1, by omega⟩
    have eq0 : (fun R => Bst (X0 (V T)) (x1n (i + 1) (i1 R))) =
      (fun R => Bst (X0 (V T)) (x1n i (X1 (i1 R)))) := by
      funext R; rw [x1n_succ']
    rw [eq0]
    by_cases c1 : h2 < M
    · -- both hits in the first steps
      rcases ih T M h1 h2 hM a1 a2 c1 H1 H2 (fun t a b => H t a (by omega)) with ⟨j, ej, _, g⟩ | g
      · subst ej
        have q2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
        have g1 := g.comp fun R => i1 (i1 (i1 (i1 R)))
        have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
        have g3 := g2.trans ((frame_h (j + 1) M (M + 2 ^ (j + 1)) rfl
          fun t a b => H t (by omega) (by omega) (by omega) (by omega)).comp i1)
        exact Or.inr ⟨j + 1, [], M + 2 ^ (j + 1), rfl, by omega, by omega, Or.inl g3⟩
      · exact Or.inr ((g.step true fun R => rfl).pre (Goes.refl _ _) (by omega))
    by_cases c2 : h1 < M
    · -- the second hit in the last step
      cases i with
      | zero => simp at hM; omega
      | succ i =>
        have q2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
        have p2 := Nat.two_pow_pos i
        have g1 := (runf1 i T M h1 hM a1 c2 ⟨H1, fun t a b c => H t a (by omega) c (by omega)⟩).comp
          fun R => i1 (i1 (i1 (i1 R)))
        have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
        by_cases c3 : h2 = M
        · subst c3
          have g3 := g2.trans ((frame_g0 i h2 (h2 + 2 ^ i) rfl
            ⟨H2, fun t a b c => H t (by omega) (by omega) (by omega) c⟩).comp i1)
          exact Or.inr ⟨i, [], h2 + 2 ^ i, rfl, by omega, by omega, Or.inl g3⟩
        · by_cases c4 : h2 ≤ M + 2 ^ i
          · have g3 := g2.trans ((frame_g1_call i M U h2 (by omega) (by omega) c4
              ⟨H2, fun t a b c => H t (by omega) (by omega) (by omega) c⟩).comp i1)
            exact Or.inr ⟨i, [], U, rfl, by omega, by omega, Or.inr g3⟩
          · have g3 := g2.trans (frame_g1_late i M U h2 (by omega) (by omega) (by omega)
              ⟨H2, fun t a b c => H t (by omega) (by omega) (by omega) c⟩)
            exact Or.inl ⟨i, rfl, by omega, g3⟩
    have g1 := (runf i T M hM fun t a b => H t a (by omega) (by omega) (by omega)).comp
      fun R => X1 (i1 R)
    have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
    cases i with
    | zero => simp at hM hU; omega
    | succ i =>
      have q2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
      have p2 := Nat.two_pow_pos i
      by_cases c3 : h1 = M
      · -- the last step starts with the first hit
        subst c3
        rcases frame_f0h i h1 U h2 (by omega) a2 a3 H1 H2 (fun t a b c => H t (by omega) b
          (by omega) c) with ⟨_, g⟩ | ⟨_, g⟩
        · exact Or.inr ⟨i, [], U, rfl, by omega, by omega, Or.inr (g2.trans (g.comp i1))⟩
        · exact Or.inl ⟨i, rfl, by omega, g2.trans g⟩
      · -- both hits inside the last step
        have g3 :=
          g2.trans ((enter_f (i + 1) (H M (by omega) (by omega) (by omega) (by omega))).comp i1)
        rcases ih (M + 1) U h1 h2 (by omega) (by omega) a2 a3 H1 H2 (fun t a b => H t (by omega) b)
          with ⟨j, ej, b1, g⟩ | g
        · have ej' : i = j + 1 := by omega
          subst ej'
          have q3 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
          have g4 := g3.trans (g.comp fun R => i1 (i1 (i0 (i1 R))))
          exact Or.inl ⟨j + 1, rfl, by omega, g4.trans (Goes.eqv fun R => r_pop _ (i1 R))⟩
        · exact Or.inr ((g.step false fun R => rfl).pre g3 (Nat.le_refl _))

/-- An f-frame with two hits, both after its first tick. -/
theorem frame_f2 (b T U h1 h2 : Nat) (hU : U = T + 2 ^ b) (a1 : T < h1) (a2 : h1 < h2) (a3 : h2 < U)
    (H1 : HI V μ h1) (H2 : HI V μ h2) (H : ∀ t, T ≤ t → t < U → t ≠ h1 → t ≠ h2 → OK V μ t) :
    (∃ j, b = j + 1 ∧ T + 2 ^ j ≤ h2 ∧ Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) (i1 R)) (μ U)
      (fun R => Bst (Hb j (V U)) (i1 R))) ∨ Born V μ (μ T) (fun R => Ast (Fb (b + 1) (V T)) (i1 R))
      (b + 1) h2 U := by
  have g3 := (enter_f b (H T (by omega) (by omega) (by omega) (by omega))).comp i1
  rcases runf2 b (T + 1) U h1 h2 (by omega) (by omega) a2 a3 H1 H2 (fun t a b => H t (by omega) b)
    with ⟨j, ej, b1, g⟩ | g
  · subst ej
    have g4 := g3.trans (g.comp fun R => i1 (i1 (i0 (i1 R))))
    exact Or.inl ⟨j + 1, rfl, by omega, g4.trans (Goes.eqv fun R => r_pop _ (i1 R))⟩
  · exact Or.inr ((g.step false fun R => rfl).pre g3 (Nat.le_refl _))

end

/-! ## Hit forms, digits and the schedule of a base

`Sp l s m X`: with fuel `m`, the word `X` ticks normally until it is one of the overflow words
`Fm.word`, at a time within the bounds `Bd` ((Sp) in the outline).  `sched` continues the base over
its first two hits (`Bas`), and `Rad` says in which step of a run the second hit falls. -/

/-! ## Ticks and hits of words with digits -/

theorem TK.d0 (V : Tape) (m : Nat) : TK (X0 V) m (X1 V) (m - 1) :=
  ⟨Nat.le_refl _, Goes.dec fun R => r_d0 V (i1 R)⟩

theorem TK.d1 {V V' : Tape} {m m' : Nat} (h : TK V m V' m') : TK (X1 V) m (X0 V') m' :=
  ⟨h.1, ((Goes.eqv fun R => r_d1 V (i1 R)).trans (h.2.comp fun R => i0 (i1 (i0 (i1 R))))).trans
    (Goes.eqv fun R => r_tick V' (i1 R))⟩

theorem HT.d1 {Z W : Tape} {m m' : Nat} (h : HT Z m W m') : HT (X1 Z) m (X0 W) m' :=
  ⟨h.1, fun i => ((Goes.eqv fun R => r_d1 Z (K0 (pw true false i (i1 (i1 (i1 R)))))).trans
    (h.2 (i + 2))).trans
    (Goes.eqv fun R => r_tick W (K0 (pw true false i R)))⟩

theorem HT.dn {Z W : Tape} {m m' : Nat} (h : HT Z m W m') (d : Nat) :
    HT (x1n d Z) m (x0n d W) m' := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.d1

/-- A path of ordinary ticks, with any fuel. -/
def Fr (P : Nat → Tape) (n : Nat) : Prop := ∀ t, t < n → ∀ m, TK (P t) m (P (t + 1)) (m - 1)

/-- One more digit: two ticks for one. -/
def D1 (P : Nat → Tape) (j : Nat) : Tape := if j % 2 = 0 then X0 (P (j / 2)) else X1 (P (j / 2))

def Dn : Nat → (Nat → Tape) → Nat → Tape
  | 0, P => P
  | k + 1, P => D1 (Dn k P)

/-- `U` with the `k` binary digits of `v` behind it. -/
def dig (k v : Nat) (U : Tape) : Tape := Dn k (fun _ => U) v

theorem D1_even (P : Nat → Tape) (j : Nat) : D1 P (2 * j) = X0 (P j) := by
  unfold D1
  rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]

theorem D1_odd (P : Nat → Tape) (j : Nat) : D1 P (2 * j + 1) = X1 (P j) := by
  unfold D1
  rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

theorem Fr.d1 {P : Nat → Tape} {n : Nat} (h : Fr P n) : Fr (D1 P) (2 * n + 1) := by
  intro t ht m
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * j := ⟨t / 2, by omega⟩
    rw [D1_even, D1_odd]; exact TK.d0 _ _
  · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * j + 1 := ⟨t / 2, by omega⟩
    rw [D1_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, D1_even]
    exact (h j (by omega) m).d1

theorem Fr.dn {P : Nat → Tape} {n : Nat} (h : Fr P n) (k : Nat) :
    Fr (Dn k P) (2 ^ k * (n + 1) - 1) := by
  induction k with
  | zero => simpa [Dn] using h
  | succ k ih =>
    have p : 0 < 2 ^ k * (n + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have e : 2 ^ (k + 1) * (n + 1) - 1 = 2 * (2 ^ k * (n + 1) - 1) + 1 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega
    rw [e]; exact ih.d1

theorem Dn_lo (P : Nat → Tape) (k j : Nat) : Dn k P (2 ^ k * j) = x0n k (P j) := by
  induction k with
  | zero => simp [Dn, x0n]
  | succ k ih =>
    rw [show 2 ^ (k + 1) * j = 2 *
      (2 ^ k * j) by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]]
    simp only [Dn, D1_even, ih, x0n]

theorem Dn_hi (P : Nat → Tape) (k j : Nat) : Dn k P (2 ^ k * (j + 1) - 1) = x1n k (P j) := by
  induction k with
  | zero => simp [Dn, x1n]
  | succ k ih =>
    have p : 0 < 2 ^ k * (j + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    rw [show 2 ^ (k + 1) * (j + 1) - 1 = 2 * (2 ^ k * (j + 1) - 1) + 1 by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega]
    simp only [Dn, D1_odd, ih, x1n]

theorem Dn_dig (P : Nat → Tape) (k : Nat) : ∀ v, v < 2 ^ k → Dn k P v = dig k v (P 0) := by
  induction k with
  | zero => intro v hv; have : v = 0 := by simpa using hv
            subst this; rfl
  | succ k ih =>
    intro v hv
    rw [Nat.pow_succ] at hv
    simp only [dig, Dn, D1]
    rw [ih (v / 2) (by omega)]; rfl

theorem dig_even (k v : Nat) (U : Tape) : dig (k + 1) (2 * v) U = X0 (dig k v U) := D1_even _ v
theorem dig_odd (k v : Nat) (U : Tape) : dig (k + 1) (2 * v + 1) U = X1 (dig k v U) := D1_odd _ v

/-! ## The forms of an overflow word -/

/-- `one a` = (4a+1); `two b k d` = (4k+1 or 4k+3, 2, 4d+1). -/
inductive Fm where
  | one (a : Nat)
  | two (b : Bool) (k d : Nat)

/-- (4k+1) or (4k+3). -/
def bk : Bool → Nat → Tape
  | false, k => x1n k blank
  | true, k => i1 (i1 (x1n k blank))

def Fm.word : Fm → Tape
  | .one a => x1n a blank
  | .two b k d => x1n d (Gb 0 (bk b k))

/-- The weight A of the overflow word. -/
def Fm.A : Fm → Nat
  | .one a => a + 1
  | .two _ k d => k + d + 2

/-- The ticks from this hit to the next one. -/
def Fm.gap : Fm → Nat
  | .one a => 2 ^ (a + 3)
  | .two _ _ d => 2 ^ (d + 1)

/-- The root of the base after the second hit: (1, 1) or (1). -/
def Rb : Bool → Tape
  | true => S blank
  | false => blank

def Fm.rt : Fm → Bool
  | .one _ => true
  | .two b _ _ => b

/-- The bounds for a hit at tick `x`. -/
def Bd : Fm → Nat → Nat → Prop
  | .one a, l, x => l + 1 ≤ a ∧ x + 2 ^ l ≤ 4 * 2 ^ a ∧ 2 ^ a + 2 ≤ 2 * x
  | .two _ k d, l, x => l ≤ k + d ∧ x + 2 ^ l ≤ 4 * (2 ^ k * 2 ^ d) ∧ 2 ≤ k

theorem bk_pw (b : Bool) (k : Nat) : bk b k = pw true true (2 * k + b.toNat) blank := by
  cases b
  · exact (pw11 k blank).symm
  · change _ = pw true true (2 * k + 1) blank
    rw [pw, pw11]; rfl

theorem pw01_even (n : Nat) (X : Tape) : pw false true (2 * n) X = x0n n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl]; simp only [pw, x0n, ih]

/-- The hit of a one-block word. -/
theorem HT.block (b : Bool) (k m : Nat) :
    HT (bk b k) m (x0n (k + 1 + b.toNat) (Rb (!b))) (m - 1) := by
  refine ⟨Nat.le_refl _, fun i => ?_⟩
  rw [bk_pw]
  have e : x0n (k + 1 + b.toNat) (Rb (!b)) = pw false true (2 * k + b.toNat + 3) blank := by
    cases b
    · change x0n (k + 1) (S blank) = pw false true (2 * (k + 1) + 1) blank
      rw [pw_succ', pw01_even]
    · change x0n (k + 2) blank = pw false true (2 * (k + 2)) blank
      rw [pw01_even]
  rw [e]
  exact Goes.dec fun R => hit_one _ i R

theorem HT.pair (b : Bool) (k d m : Nat) :
    HT (x1n d (Gb 0 (bk b k))) m (x0n (d + 1) (bk (!b) (k + 1 + b.toNat))) (m - 1) := by
  have h : HT (Gb 0 (bk b k)) m (X0 (bk (!b) (k + 1 + b.toNat))) (m - 1) := by
    refine ⟨Nat.le_refl _, fun i => ?_⟩
    have e : bk (!b) (k + 1 + b.toNat) = pw true true (2 * k + b.toNat + 3) blank := by
      rw [bk_pw]; cases b <;> (congr 1)
    rw [e, bk_pw]
    exact Goes.dec fun R => hit_two _ i R
  rw [x0n_succ']
  exact h.dn d

/-! ## The path after a hit -/

/-- (1, 1), (4), (1, 1, 1), (5). -/
def P4 : Nat → Tape
  | 0 => S blank
  | 1 => i1 (i1 (i1 blank))
  | 2 => X0 blank
  | _ => X1 blank

theorem P4_fr : Fr P4 3 := by
  intro t ht m
  match t, ht with
  | 0, _ => exact ⟨Nat.le_refl _, Goes.dec fun R => r_s1 R⟩
  | 1, _ => exact ⟨Nat.le_refl _, Goes.dec fun R => r_s2 R⟩
  | 2, _ => exact TK.d0 _ _

/-! ## Less fuel, paths of ticks -/

theorem Goes.low {m k m' : Nat} {κ κ' : Cx} (h : Goes m κ m' κ') (hk : k ≤ m) :
    Goes k κ (k - (m - m')) κ' := by
  have h1 := h.1
  exact ⟨by omega, fun R n hn ha => h.2 R n (by omega) (ha.mono (by omega))⟩

theorem TK.low {V V' : Tape} {m k m' : Nat} (h : TK V m V' m') (hk : k ≤ m) :
    TK V k V' (k - (m - m')) := by
  have h1 := h.1
  exact ⟨by omega, h.2.low hk⟩

/-- `n` ticks from `X` to `Y`, with fuel `m` at the start. -/
def Pa : Nat → Nat → Tape → Tape → Prop
  | 0, _, X, Y => X = Y
  | n + 1, m, X, Y => ∃ X' m', TK X m X' m' ∧ Pa n m' X' Y

theorem Pa.low (n : Nat) : ∀ {m k : Nat} {X Y : Tape}, Pa n m X Y → k ≤ m → Pa n k X Y := by
  induction n with
  | zero => intro m k X Y h _; exact h
  | succ n ih =>
    intro m k X Y ⟨X', m', h, h'⟩ hk
    have := h.2.1
    exact ⟨X', _, h.low hk, ih h' (by omega)⟩

theorem Pa.x1 (n : Nat) : ∀ {m : Nat} {X Y : Tape}, Pa n m X Y → Pa (2 * n) m (X1 X) (X1 Y) := by
  induction n with
  | zero => intro m X Y h; exact congrArg X1 h
  | succ n ih =>
    intro m X Y ⟨X', m', h, h'⟩
    exact ⟨X0 X', m', h.d1, X1 X', m' - 1, TK.d0 _ _, ih (h'.low _ (by omega))⟩

theorem Pa.x0 {n m : Nat} {X Y : Tape} (h : Pa n m X Y) : Pa (2 * n + 1) m (X0 X) (X1 Y) :=
  ⟨X1 X, m - 1, TK.d0 _ _, (h.low _ (by omega)).x1⟩

theorem Pa.zero (n : Nat) (X Y : Tape) : Pa (n + 1) 0 X Y := by
  induction n generalizing X with
  | zero => exact ⟨Y, 0, ⟨by omega, Goes.zero _ _ rfl⟩, rfl⟩
  | succ n ih => exact ⟨Y, 0, ⟨by omega, Goes.zero _ _ rfl⟩, ih Y⟩

theorem Pa.sched (n : Nat) : ∀ {m : Nat} {X Y : Tape}, Pa n m X Y →
    ∃ V μ, V 0 = X ∧ μ 0 = m ∧ V n = Y ∧ ∀ t, t < n → OK V μ t := by
  induction n with
  | zero => intro m X Y h; exact ⟨fun _ => X, fun _ => m, rfl, rfl, h, fun t ht => by omega⟩
  | succ n ih =>
    intro m X Y ⟨X', m', h, h'⟩
    obtain ⟨V, μ, h1, h2, h3, h4⟩ := ih h'
    refine ⟨fun t => Nat.casesOn t X V, fun t => Nat.casesOn t m μ, rfl, rfl, h3, fun t ht => ?_⟩
    cases t with
    | zero => subst h1 h2; exact h
    | succ t => exact h4 t (by omega)

/-! ## `Sp`: the first hit of a word is known -/

/-- The word `X` first hits at a form `f`, within the bounds; `s` ticks have gone already. -/
def Sp (l s m : Nat) (X : Tape) : Prop := ∃ f n, Pa n m X (Fm.word f) ∧ Bd f l (n + 1 + s)

/-- The same, and `X` itself is not the hit. -/
def Sp1 (l s m : Nat) (X : Tape) : Prop := ∃ X' m', TK X m X' m' ∧ Sp l (s + 1) m' X'

theorem Sp1.sp {l s m : Nat} {X : Tape} (h : Sp1 l s m X) : Sp l s m X := by
  obtain ⟨X', m', h, f, n, h1, h2⟩ := h
  exact ⟨f, n + 1, ⟨X', m', h, h1⟩, by rw [show n + 1 + 1 + s = n + 1 + (s + 1) by omega]; exact h2⟩

/-- The same form with one more digit 1. -/
def Fm.up : Fm → Fm
  | .one a => .one (a + 1)
  | .two b k d => .two b k (d + 1)

theorem Fm.up_word (f : Fm) : f.up.word = X1 f.word := by cases f <;> rfl

theorem pow_mid (k d : Nat) : 2 ^ k * 2 ^ (d + 1) = 2 * (2 ^ k * 2 ^ d) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

theorem Bd.up {f : Fm} {l x y : Nat} (h : Bd f l x) (h1 : y ≤ 2 * x) (h2 : 2 * x ≤ y + 1) :
    Bd f.up (l + 1) y := by
  cases f with
  | one a =>
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨by omega, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;> omega
  | two b k d =>
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨by omega, ?_, a3⟩
    rw [pow_mid, Nat.pow_succ]; omega

theorem Sp.x1 {l m : Nat} {X : Tape} (h : Sp l 0 m X) : Sp (l + 1) 0 m (X1 X) := by
  obtain ⟨f, n, h1, h2⟩ := h
  exact ⟨f.up, 2 * n, by rw [f.up_word]; exact h1.x1, h2.up (by omega) (by omega)⟩

theorem Sp.x0 {l s m : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) : Sp (l + 1) s m (X0 X) := by
  obtain ⟨f, n, h1, h2⟩ := h
  exact ⟨f.up, 2 * n + 1, by rw [f.up_word]; exact h1.x0, h2.up (by omega) (by omega)⟩

theorem Sp1.x0 {l m : Nat} {X : Tape} (h : Sp1 l 0 m X) : Sp1 (l + 1) 0 m (X0 X) := by
  obtain ⟨f, n, h1, h2⟩ := h.sp
  exact ⟨X1 X, m - 1, TK.d0 _ _, f.up, 2 * n, by rw [f.up_word]; exact (h1.low _ (by omega)).x1,
    h2.up (by omega) (by omega)⟩

theorem Sp.x1n {l m : Nat} {X : Tape} (h : Sp l 0 m X) (e : Nat) : Sp (l + e) 0 m (x1n e X) := by
  induction e with
  | zero => exact h
  | succ e ih => exact ih.x1

theorem Sp.x0n {l s m : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) (e : Nat) :
    Sp (l + e) s m (x0n e X) := by
  induction e with
  | zero => exact h
  | succ e ih => exact ih.x0 hs

theorem TK.dn {V V' : Tape} {m m' : Nat} (h : TK V m V' m') (e : Nat) :
    TK (x1n e V) m (x0n e V') m' := by
  induction e with
  | zero => exact h
  | succ e ih => exact ih.d1

/-- The digit word `X0 X` with any number `q` of ticks that have gone. -/
theorem Sp.x0_free {l s m lam q : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) (h1 : lam + 1 ≤ l)
    (h2 : 1 ≤ q) (h3 : q ≤ 2 ^ l) :
    Sp lam q m (X0 X) := by
  obtain ⟨f, n, g1, g2⟩ := h
  refine ⟨f.up, 2 * n + 1, by rw [f.up_word]; exact g1.x0, ?_⟩
  have p : 2 ^ (lam + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) h1
  rw [Nat.pow_succ] at p
  cases f with
  | one a =>
    obtain ⟨a1, a2, a3⟩ := g2
    refine ⟨by omega, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;> omega
  | two b k d =>
    obtain ⟨a1, a2, a3⟩ := g2
    refine ⟨by omega, ?_, a3⟩
    rw [pow_mid]; omega

theorem Sp.zero (l s : Nat) (X : Tape) : Sp l s 0 X := by
  have p1 : l + s < 2 ^ (l + s) := Nat.lt_two_pow_self
  have p2 : 2 ^ l ≤ 2 ^ (l + s) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 * 2 ^ (l + s) = n + 1 := ⟨2 * 2 ^ (l + s) - 1, by omega⟩
  refine ⟨.one (l + s + 1), n + 1, Pa.zero _ _ _, by omega, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;>
    omega

/-! ## The base over its first two hits -/

/-- A base with hits at the ages `t1 < t2`; after the second hit it is a counter with `A + 2`
digits. -/
structure Bas (V : Nat → Tape) (μ : Nat → Nat) (t1 t2 A : Nat) (r : Bool) : Prop where
  lt : t1 < t2
  h1 : HI V μ t1
  h2 : HI V μ t2
  ok : ∀ t, t < t2 + 2 ^ (A + 2) → t ≠ t1 → t ≠ t2 → OK V μ t
  dg : ∀ v, v < 2 ^ (A + 2) → V (t2 + 1 + v) = dig (A + 2) v (Rb r)
  w2 : ∃ b k, V t2 = bk b k ∧ A ≤ k ∧ 2 ≤ k ∧ t2 + 1 + 2 * 2 ^ A ≤ 4 * 2 ^ k
  up : t2 + 1 ≤ 6 * 2 ^ A
  pos : 1 ≤ A

theorem Bas.dec {V μ t1 t2 A r} (B : Bas V μ t1 t2 A r) (t : Nat) (h : t < t2 + 2 ^ (A + 2)) :
    μ (t + 1) ≤ μ t - 1 := by
  by_cases e1 : t = t1
  · subst e1; exact B.h1.1
  by_cases e2 : t = t2
  · subst e2; exact B.h2.1
  exact (B.ok t h e1 e2).1

/-- Every tick costs fuel. -/
theorem Bas.mu {V μ t1 t2 A r} (B : Bas V μ t1 t2 A r) (T d : Nat)
    (h : T + d + 1 ≤ t2 + 2 ^ (A + 2)) :
    μ (T + d + 1) ≤ μ T - 1 := by
  induction d with
  | zero => exact B.dec T (by omega)
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := B.dec (T + d + 1) (by omega)
    exact Nat.le_trans h2 (by omega)

theorem glue {V0 : Nat → Tape} {μ0 : Nat → Nat} {P1 P2 : Nat → Tape} {n g N : Nat}
    (h0 : ∀ t, t < n → OK V0 μ0 t) (a1 : ∀ m, HT (V0 n) m (P1 0) (m - 1)) (f1 : Fr P1 g)
    (a2 : ∀ m, HT (P1 g) m (P2 0) (m - 1)) (f2 : Fr P2 N) :
    ∃ V μ, V 0 = V0 0 ∧ μ 0 = μ0 0 ∧ HI V μ n ∧ HI V μ (n + (g + 1)) ∧
      (∀ t, t < n + (g + 1) + (N + 1) → t ≠ n → t ≠ n + (g + 1) → OK V μ t) ∧ V (n + (g + 1)) = P1
      g ∧ ∀ v, V (n + (g + 1) + 1 + v) = P2 v := by
  let V : Nat → Tape := fun t => if t ≤ n then V0 t else if t ≤ n + (g + 1) then P1 (t - n - 1) else
    P2 (t - n - g - 2)
  let μ : Nat → Nat := fun t => if t ≤ n then μ0 t else μ0 n - (t - n)
  have v0 : ∀ t, t ≤ n → V t = V0 t := fun t h => by simp only [V, ite_eq_left h]
  have v1 : ∀ j, j ≤ g → V (n + 1 + j) = P1 j := fun j h => by
    simp only [V]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show n + 1 + j - n - 1 = j by omega]
  have v2 : ∀ j, V (n + (g + 1) + 1 + j) = P2 j := fun j => by
    simp only [V]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + (g + 1) + 1 + j - n - g - 2 = j
      by omega]
  have m0 : ∀ t, t ≤ n → μ t = μ0 t := fun t h => by simp only [μ, ite_eq_left h]
  have m1 : ∀ t, n ≤ t → μ (t + 1) = μ t - 1 := fun t h => by
    by_cases e : t = n
    · subst e; simp only [μ]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · simp only [μ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  refine ⟨V, μ, v0 0 (by omega), m0 0 (by omega), ?_, ?_, ?_, ?_, v2⟩
  · change HT (V n) (μ n) (V (n + 1)) (μ (n + 1))
    rw [m1 n (Nat.le_refl _), v0 n (Nat.le_refl _), show V (n + 1) = P1 0 from v1 0 (by omega)]
    exact a1 _
  · change HT (V (n + (g + 1))) (μ (n + (g + 1))) (V (n + (g + 1) + 1)) (μ (n + (g + 1) + 1))
    rw [m1 _ (by omega), show V (n + (g + 1) + 1) = P2 0 from v2 0, show n + (g + 1) = n + 1 + g by
      omega,
      v1 g (Nat.le_refl _)]; exact a2 _
  · intro t h1 h2 h3
    change TK (V t) (μ t) (V (t + 1)) (μ (t + 1))
    by_cases c1 : t < n
    · rw [v0 t (by omega), v0 (t + 1) (by omega), m0 t (by omega), m0 (t + 1) (by omega)]
      exact h0 t c1
    rw [m1 t (by omega)]
    by_cases c2 : t < n + (g + 1)
    · obtain ⟨j, rfl⟩ : ∃ j, t = n + 1 + j := ⟨t - n - 1, by omega⟩
      rw [v1 j (by omega), show n + 1 + j + 1 = n + 1 + (j + 1) by omega, v1 (j + 1) (by omega)]
      exact f1 j (by omega) _
    · obtain ⟨j, rfl⟩ : ∃ j, t = n + (g + 1) + 1 + j := ⟨t - (n + (g + 1) + 1), by omega⟩
      rw [v2 j, show n + (g + 1) + 1 + j + 1 = n + (g + 1) + 1 + (j + 1) by omega, v2 (j + 1)]
      exact f2 j (by omega) _
  · rw [show n + (g + 1) = n + 1 + g by omega]; exact v1 g (Nat.le_refl _)

theorem Fr.const (U : Tape) : Fr (fun _ => U) 0 := fun t h => by omega

/-- What `sched` needs of the first hit. -/
def Ub : Fm → Nat → Prop
  | .one a, n => n + 1 ≤ 4 * 2 ^ a
  | .two _ k d, n => n + 1 ≤ 4 * (2 ^ k * 2 ^ d) ∧ 2 ≤ k

theorem Fr.dig (k : Nat) (U : Tape) : Fr (fun v => dig k v U) (2 ^ k - 1) := by
  have h := (Fr.const U).dn k
  rw [show 2 ^ k * (0 + 1) - 1 = 2 ^ k - 1 by omega] at h
  exact h

theorem dig_zero (k : Nat) (U : Tape) : dig k 0 U = x0n k U := Dn_lo (fun _ => U) k 0

theorem sched {f : Fm} {n m : Nat} {X : Tape} (h : Pa n m X f.word) (u : Ub f n) :
    ∃ V μ, V 0 = X ∧ μ 0 = m ∧ Bas V μ n (n + f.gap) f.A f.rt := by
  obtain ⟨V0, μ0, h1, h2, h3, h4⟩ := h.sched
  subst h1 h2
  cases f with
  | one a =>
    have p := Nat.two_pow_pos a
    have f1 := P4_fr.dn (a + 1)
    have a1 : ∀ m, HT (V0 n) m (Dn (a + 1) P4 0) (m - 1) := fun m => by
      have e := Dn_lo P4 (a + 1) 0
      rw [Nat.mul_zero] at e
      rw [h3, e]; exact HT.block false a m
    have a2 : ∀ m, HT (Dn (a + 1) P4 (2 ^ (a + 1) * (3 + 1) - 1)) m (dig (a + 3) 0 (Rb true))
      (m - 1) := fun m => by
      have e := Dn_hi P4 (a + 1) 3
      rw [e, dig_zero, show x1n (a + 1) (P4 3) = bk false (a + 2) from
        (x1n_succ' (a + 1) blank).symm]
      exact HT.block false (a + 2) m
    obtain ⟨V, μ, b1, b2, b3, b4, b5, b6, b7⟩ := glue h4 a1 f1 a2 (Fr.dig (a + 3) (Rb true))
    have q : 2 ^ (a + 1) * (3 + 1) - 1 + 1 = 2 ^ (a + 3) := by simp only [Nat.pow_succ]; omega
    have q' := Nat.two_pow_pos (a + 3)
    rw [q] at b4 b5 b6 b7
    refine
      ⟨V, μ, b1, b2, ⟨?_, b3, b4, ?_, fun v _ => b7 v, ⟨false, a + 2, ?_, ?_, ?_, ?_⟩, ?_,
      by change 1 ≤ a + 1; omega⟩⟩
    · change n < n + 2 ^ (a + 3); omega
    · intro t c1; refine b5 t ?_
      have c2 : t < n + 2 ^ (a + 3) + 2 ^ (a + 3) := c1
      omega
    · change V (n + 2 ^ (a + 3)) = _
      rw [b6, Dn_hi P4 (a + 1) 3]; exact (x1n_succ' (a + 1) blank).symm
    · change a + 1 ≤ a + 2; omega
    · omega
    · have u' : n + 1 ≤ 4 * 2 ^ a := u
      change n + 2 ^ (a + 3) + 1 + 2 * 2 ^ (a + 1) ≤ 4 * 2 ^ (a + 2)
      simp only [Nat.pow_succ]; omega
    · have u' : n + 1 ≤ 4 * 2 ^ a := u
      change n + 2 ^ (a + 3) + 1 ≤ 6 * 2 ^ (a + 1)
      simp only [Nat.pow_succ]; omega
  | two b k d =>
    obtain ⟨u1, u2⟩ := u
    have p := Nat.two_pow_pos d
    have a1 : ∀ m, HT (V0 n) m (dig (d + 1) 0 (bk (!b) (k + 1 + b.toNat))) (m - 1) := fun m => by
      rw [h3, dig_zero]; exact HT.pair b k d m
    have e2 : dig (d + 1) (2 ^ (d + 1) - 1) (bk (!b) (k + 1 + b.toNat)) = bk (!b)
      (k + d + 2 + b.toNat) := by
      have e := Dn_hi (fun _ => bk (!b) (k + 1 + b.toNat)) (d + 1) 0
      rw [show 2 ^ (d + 1) * (0 + 1) - 1 = 2 ^ (d + 1) - 1 by omega] at e
      refine Eq.trans e ?_
      cases b
      · change x1n (d + 1) (i1 (i1 (x1n (k + 1) blank))) = i1 (i1 (x1n (k + d + 2) blank))
        rw [x1n_comm, x1n_comm, ← x1n_add, show d + 1 + (k + 1) = k + d + 2 by omega]
      · change x1n (d + 1) (x1n (k + 2) blank) = x1n (k + d + 3) blank
        rw [← x1n_add, show d + 1 + (k + 2) = k + d + 3 by omega]
    have a2 : ∀ m, HT (dig (d + 1) (2 ^ (d + 1) - 1) (bk (!b) (k + 1 + b.toNat))) m
        (dig (k + d + 2 + 2) 0 (Rb b)) (m - 1) := fun m => by
      rw [e2, dig_zero]
      have := HT.block (!b) (k + d + 2 + b.toNat) m
      cases b <;> exact this
    obtain ⟨V, μ, b1, b2, b3, b4, b5, b6, b7⟩ := glue h4 a1 (Fr.dig (d + 1) _) a2
      (Fr.dig (k + d + 2 + 2) (Rb b))
    have p' := Nat.two_pow_pos (d + 1)
    have p2 := Nat.two_pow_pos (k + d + 2 + 2)
    rw [show 2 ^ (d + 1) - 1 + 1 = 2 ^ (d + 1) by omega] at b4 b5 b6 b7
    have q1 : 2 ^ (k + d + 2) = 4 * (2 ^ k * 2 ^ d) := by
      simp only [Nat.pow_succ, Nat.pow_add]; omega
    have q2 : 4 * 2 ^ d ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) u2 : 2 ^ 2 ≤ 2 ^ k)
    have q3 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have q4 : 2 ^ (k + d + 2) ≤ 2 ^ (k + d + 2 + b.toNat) := Nat.pow_le_pow_right (by omega)
      (by omega)
    refine
      ⟨V, μ, b1, b2, ⟨?_, b3, b4, ?_, fun v _ => b7 v, ⟨!b, k + d + 2 + b.toNat, ?_, ?_, ?_, ?_⟩,
      ?_, by change 1 ≤ k + d + 2; omega⟩⟩
    · change n < n + 2 ^ (d + 1); omega
    · intro t c1; refine b5 t ?_
      have c2 : t < n + 2 ^ (d + 1) + 2 ^ (k + d + 2 + 2) := c1
      omega
    · change V (n + 2 ^ (d + 1)) = _
      rw [b6]; exact e2
    · change k + d + 2 ≤ _; omega
    · omega
    · change n + 2 ^ (d + 1) + 1 + 2 * 2 ^ (k + d + 2) ≤ _
      omega
    · change n + 2 ^ (d + 1) + 1 ≤ 6 * 2 ^ (k + d + 2)
      omega

/-! ## Bounds of a run -/

/-- The g-frame of length `2 ^ (A + 2)` in which a one-block base has its second hit: a call. -/
def Call (t1 t2 A : Nat) (r : Bool) (T i : Nat) : Prop :=
  i = A + 2 ∧ r = true ∧ t1 < T ∧ T < t2 ∧ t2 ≤ T + 2 ^ (A + 1) ∧ 16 * (T + 2 ^ (A + 2)) ≤ 16 * t2 +
    15 * 2 ^ (A + 2)

/-- The place of the second hit among the steps of a run. -/
def Rad (t1 t2 A : Nat) (r : Bool) (l s : Nat) : Prop :=
  ∀ T i, T + s ≤ 2 ^ i → 2 ^ i ≤ T + 2 ^ l → T ≤ t2 → i ≤ A ∨ (i = A + 1 ∧ T + 2 ^ i ≤ t2) ∨
    Call t1 t2 A r T i

theorem Sp.bas {l s m : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) :
    ∃ V μ t1 t2 A r, V 0 = X ∧ μ 0 = m ∧ Bas V μ t1 t2 A r ∧ l + 2 ≤ A ∧ Rad t1 t2 A r l s := by
  obtain ⟨f, n, h1, h2⟩ := h
  have pl := Nat.two_pow_pos l
  cases f with
  | one a =>
    obtain ⟨a1, a2, a3⟩ := h2
    obtain ⟨V, μ, b1, b2, B⟩ := sched h1 (show n + 1 ≤ 4 * 2 ^ a by omega)
    refine ⟨V, μ, _, _, _, _, b1, b2, B, by change l + 2 ≤ a + 1; omega, fun T i c1 c2 c3 => ?_⟩
    have c4 : T ≤ n + 2 ^ (a + 3) := c3
    change i ≤ a + 1 ∨ (i = a + 1 + 1 ∧ T + 2 ^ i ≤ n + 2 ^ (a + 3)) ∨
      Call n (n + 2 ^ (a + 3)) (a + 1) true T i
    have q : 2 ^ (l + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) a1
    simp only [Nat.pow_succ] at q c4 ⊢
    by_cases e1 : i ≤ a + 1
    · exact Or.inl e1
    by_cases e2 : i = a + 1 + 1
    · subst e2
      simp only [Nat.pow_succ] at c1 c2 ⊢
      exact Or.inr (Or.inl ⟨by trivial, by omega⟩)
    by_cases e3 : i = a + 1 + 2
    · subst e3
      simp only [Nat.pow_succ] at c1 c2
      refine Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩) <;> (try simp only [Nat.pow_succ]) <;> omega
    · have q2 : 2 ^ (a + 4) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.pow_succ] at q2
      omega
  | two b k d =>
    obtain ⟨a1, a2, a3⟩ := h2
    obtain ⟨V, μ, b1, b2, B⟩ := sched h1 (show n + 1 ≤ 4 * (2 ^ k * 2 ^ d) ∧ 2 ≤ k from
      ⟨by omega, a3⟩)
    refine ⟨V, μ, _, _, _, _, b1, b2, B, by change l + 2 ≤ k + d + 2; omega,
      fun T i c1 c2 c3 => Or.inl ?_⟩
    have c4 : T ≤ n + 2 ^ (d + 1) := c3
    change i ≤ k + d + 2
    have p := Nat.two_pow_pos d
    have q2 : 4 * 2 ^ d ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) a3 : 2 ^ 2 ≤ 2 ^ k)
    rw [Nat.pow_succ] at c4
    apply Nat.le_of_not_lt
    intro c
    have q3 : 2 ^ (k + d + 3) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) c
    have q1 : 2 ^ (k + d + 3) = 8 * (2 ^ k * 2 ^ d) := by
      simp only [Nat.pow_succ, Nat.pow_add]; omega
    omega

/-! ## Runs of frames and the class words

`frm`: one frame over a base with known hits.  `run`: a base in front of groups and steps (RUN in
the outline), generic in what is behind them.  `xm`: the ticks of a frame word (XM).  `cl`: the
first hit of every class word ((Sp)). -/

/-- The frame word `w` over the base of age `T` has index `i`; its mode is the number of hits so
far. -/
inductive Sta (V : Nat → Tape) (t1 t2 : Nat) : Nat → Nat → Tape → Prop
  | f {i T : Nat} : T ≤ t1 → Sta V t1 t2 i T (Fb i (V T))
  | g {b T : Nat} : t1 < T → T ≤ t2 → Sta V t1 t2 (b + 1) T (Gb b (V T))
  | h {b T : Nat} : t2 < T → T ≤ t2 + 2 ^ b → Sta V t1 t2 (b + 2) T (Hb b (V T))

/-- The frame word `w` is entered at age `T`; without a hit it takes `2 ^ i` ticks
(mode h: `2 ^ (i - 1)`, and a new base is pushed). -/
inductive Frm (V : Nat → Tape) (t1 t2 A : Nat) : Nat → Nat → Tape → Prop
  | f {i T : Nat} : T ≤ t1 → Frm V t1 t2 A i T (Fb (i + 1) (V T))
  | g {i T : Nat} : t1 < T → T ≤ t2 → Frm V t1 t2 A i T (Gb i (V T))
  | h {b T : Nat} : t2 < T → T + 2 ^ b ≤ t2 + 2 ^ (A + 1) → Frm V t1 t2 A (b + 1) T (Hb b (V T))

theorem ple {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem p2 (a : Nat) : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega

variable {V : Nat → Tape} {μ : Nat → Nat} {t1 t2 A : Nat} {r : Bool}

theorem Sta.frm {i T : Nat} {w : Tape} (h : Sta V t1 t2 (i + 1) T w) (h' : t2 < T → i ≤ A + 1) :
    Frm V t1 t2 A i T w := by
  cases h with
  | f a => exact .f a
  | g a b => exact .g a b
  | @h b _ a c =>
    have := ple (show b + 1 ≤ A + 1 from by have := h' a; omega)
    rw [p2 b] at this
    exact .h a (by omega)

/-- The word of the next frame, after a step; the same word after a pop. -/
theorem Sta.grow {i T : Nat} {w : Tape} (h : Sta V t1 t2 i T w) (h' : t2 < T → i ≤ A + 1) :
    ∃ p, w = S p ∧ Frm V t1 t2 A i T (S (X1 p)) := by
  cases h with
  | f a => exact ⟨_, rfl, .f a⟩
  | g a b => exact ⟨_, rfl, .g a b⟩
  | @h b _ a c =>
    have q := ple (show b + 1 ≤ A from by have := h' a; omega)
    have q1 := p2 b
    have q2 := p2 A
    exact ⟨_, rfl, .h (b := b + 1) a (by omega)⟩

theorem Sta.pop {i T : Nat} {p : Tape} (h : Sta V t1 t2 i T (S p)) :
    Sta V t1 t2 (i + 1) T (S (X1 p)) := by
  generalize e : S p = w at h
  have inj : ∀ q, S p = S q → p = q := fun q h => congrArg (fun x => tail (tail x)) h
  cases h with
  | f a => rw [inj _ e]; exact .f a
  | g a b => rw [inj _ e]; exact .g a b
  | @h b _ a c =>
    have q1 := p2 b
    rw [inj _ e]; exact .h (b := b + 1) a (by omega)

/-- The bound for the age of a new base. -/
def Hb2 (t2 A : Nat) (r : Bool) (I : Nat) : Prop :=
  I ≤ t2 + 2 ^ (A + 1) ∨ (r = true ∧ 16 * I ≤ 16 * t2 + 15 * 2 ^ (A + 2))

/-- One frame: it closes, or a new base is born, or the word is the overflow word. -/
theorem frm {i T : Nat} {w : Tape} (B : Bas V μ t1 t2 A r) (F : Frm V t1 t2 A i T w)
    (ad : T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i) :
    (T ≤ t2 ∧ (t2 < T + 2 ^ i → i ≤ A + 1) ∧ T + 2 ^ i ≤ t2 + 2 ^ (A + 2) ∧ ∃ w', Sta V t1 t2
      (i + 1) (T + 2 ^ i) w' ∧ Goes (μ T) (fun R => Ast w (i1 R)) (μ (T + 2 ^ i))
      (fun R => Bst w' (i1 R))) ∨
      (∃ lo hi, t2 ≤ lo ∧ T ≤ lo ∧ Hb2 t2 A r hi ∧ Born V μ (μ T) (fun R => Ast w (i1 R))
      (i + 1) lo hi) ∨ (i = 0 ∧ T = t2 ∧ w = Gb 0 (V t2)) := by
  have pi := Nat.two_pow_pos i
  have pA := Nat.two_pow_pos A
  have qA := p2 A
  have qA' : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := p2 (A + 1)
  have lt := B.lt
  cases F with
  | f a =>
    have hi : i ≤ A + 1 := by
      rcases ad (by omega) with h | h
      · exact h
      · have := h.2.2.1; omega
    have qi := ple hi
    by_cases c1 : T + 2 ^ i ≤ t1
    · exact Or.inl ⟨by omega, by omega, by omega, _, .f c1,
        (frame_f i T _ rfl fun t x y => B.ok t (by omega) (by omega) (by omega)).comp i1⟩
    by_cases c2 : T + 2 ^ i ≤ t2
    · refine Or.inl ⟨by omega, by omega, by omega, _, .g (by omega) c2, ?_⟩
      by_cases c3 : T = t1
      · subst c3
        exact ((frame_f0 i T _ rfl ⟨B.h1, fun t x y z => B.ok t (by omega) z (by omega)⟩).comp
          i1).trans (c1_g _ _)
      · cases i with
        | zero => simp at c1; omega
        | succ b =>
          exact (frame_f1 b T _ t1 rfl (by omega) (by omega)
            ⟨B.h1, fun t x y z => B.ok t (by omega) z (by omega)⟩).comp i1
    cases i with
    | zero => simp at c1 c2; omega
    | succ b =>
      have qb := p2 b
      have pb := Nat.two_pow_pos b
      by_cases c3 : T = t1
      · subst c3
        rcases frame_f0h b T _ t2 rfl lt (by omega) B.h1 B.h2 (fun t x y z => B.ok t (by omega)
          (by omega) z) with
          ⟨_, g⟩ | ⟨c4, g⟩
        · exact Or.inr
            (Or.inl
            ⟨t2, T + 2 ^ (b + 1), by omega, by omega, Or.inl (by omega), b, [], _, rfl, by omega,
            Nat.le_refl _, Or.inr (g.comp i1)⟩)
        · exact Or.inl ⟨by omega, fun _ => hi, by omega, _, .h (by omega) (by omega), g⟩
      · rcases frame_f2 (b + 1) T _ t1 t2 rfl (by omega) lt (by omega) B.h1 B.h2
          (fun t x y z u => B.ok t (by omega) z u) with ⟨j, ej, c4, g⟩ | g
        · have ej' : b = j := by omega
          subst ej'
          exact Or.inl ⟨by omega, fun _ => hi, by omega, _, .h (by omega) (by omega), g⟩
        · exact Or.inr (Or.inl ⟨t2, _, by omega, by omega, Or.inl (by omega), g⟩)
  | g a a' =>
    have up : T + 2 ^ i ≤ t2 + 2 ^ (A + 2) := by
      rcases ad a' with h | h
      · have := ple h; omega
      · have := h.1; subst this; omega
    by_cases c2 : T + 2 ^ i ≤ t2
    · exact Or.inl ⟨a', by omega, up, _, .g (by omega) c2,
        ((frame_g i T _ rfl fun t x y => B.ok t (by omega) (by omega) (by omega)).comp i1).trans
          (c1_g _ _)⟩
    cases i with
    | zero =>
      have : T = t2 := by simp at c2; omega
      subst this; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | succ b =>
      have qb := p2 b
      have pb := Nat.two_pow_pos b
      have hh : Hb2 t2 A r (T + 2 ^ (b + 1)) := by
        rcases ad a' with h | h
        · have := ple h; exact Or.inl (by omega)
        · obtain ⟨h1, h2, _, _, _, h3⟩ := h
          rw [h1]; exact Or.inr ⟨h2, h3⟩
      by_cases c3 : T = t2
      · subst c3
        have g := frame_g0 b T _ rfl ⟨B.h2, fun t x y z => B.ok t (by omega) (by omega) z⟩
        exact Or.inr (Or.inl ⟨T, T + 2 ^ (b + 1), Nat.le_refl _, Nat.le_refl _, hh, b, [],
          T + 2 ^ b, rfl, by omega,
          by omega, Or.inl (g.comp i1)⟩)
      by_cases c4 : t2 ≤ T + 2 ^ b
      · have g := frame_g1_call b T _ t2 rfl (by omega) c4
          ⟨B.h2, fun t x y z => B.ok t (by omega) (by omega) z⟩
        exact Or.inr (Or.inl ⟨t2, T + 2 ^ (b + 1), Nat.le_refl _, a', hh, b, [], _, rfl,
          by omega, Nat.le_refl _,
          Or.inr (g.comp i1)⟩)
      · have hi : b + 1 ≤ A + 1 := by
          rcases ad a' with h | h
          · exact h
          · obtain ⟨h1, _, _, _, h3, _⟩ := h
            have : b = A + 1 := by omega
            subst this; omega
        have g := frame_g1_late b T _ t2 rfl (by omega) (by omega)
          ⟨B.h2, fun t x y z => B.ok t (by omega) (by omega) z⟩
        exact Or.inl ⟨a', fun _ => hi, up, _, .h (by omega) (by omega), g⟩
  | @h b _ a c =>
    have pb := Nat.two_pow_pos b
    have g := frame_h b T _ rfl fun t x y => B.ok t (by omega) (by omega) (by omega)
    exact Or.inr
      (Or.inl
      ⟨T, T + 2 ^ b, by omega, Nat.le_refl _, Or.inl c, b, [], _, rfl, by omega, Nat.le_refl _,
      Or.inl (g.comp i1)⟩)

/-! ## New bases -/

/-- The digits `v` that can stand behind the root `Rb r`. -/
def good (r : Bool) (k v : Nat) : Prop :=
  v < 2 ^ k ∧ (r = true → 4 ≤ k → 16 * v < 15 * 2 ^ k) ∧ (r = false → 0 < k → 2 * v < 2 ^ k)

/-- The claim (Sp) with fuel `m`. -/
def CL (m : Nat) : Prop := ∀ r k v, good r k v → Sp1 k 0 m (S (dig k v (Rb r)))

theorem i1_tail (R : Tape) (h : R 0 = true) : i1 (tail R) = R := by
  funext n; cases n with
  | zero => exact h.symm
  | succ n => rfl

theorem ctx_one (gs : List Bool) {R : Tape} (h : R 0 = true) : ctx gs R 0 = true := by
  cases gs with
  | nil => exact h
  | cons x gs => cases x <;> rfl

theorem birth {M T n lo hi : Nat} {κ : Cx} (B : Bas V μ t1 t2 A r) (C : ∀ m, m < M → CL m)
    (h0 : 0 < μ T) (hM : μ T ≤ M) (h1 : t2 ≤ lo) (h2 : T ≤ lo) (h3 : Hb2 t2 A r hi)
    (h : Born V μ (μ T) κ n lo hi) :
    ∃ l' s' W' gs m', s' ≤ 1 ∧ m' < μ T ∧ Sp l' s' m' W' ∧ gs.length + l' = A + n ∧ A + 2 ≤ l' ∧
      gs.length + 2 ≤ n ∧ Goes (μ T) κ m' (fun R => Bst (X0 W') (ctx gs (i1 R))) := by
  obtain ⟨e, gs, I, a1, a2, a3, a4⟩ := h
  have pA := Nat.two_pow_pos A
  have qA := p2 A
  have qA' : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := p2 (A + 1)
  have hI : I ≤ t2 + 2 ^ (A + 2) := by
    rcases h3 with h | h
    · omega
    · have := h.2; omega
  have hm := B.mu T (I - T - 1) (by omega)
  rw [show T + (I - T - 1) + 1 = I by omega] at hm
  obtain ⟨v, rfl⟩ : ∃ v, I = t2 + 1 + v := ⟨I - t2 - 1, by omega⟩
  have hv : good r (A + 2) v := by
    refine ⟨by omega, fun _ _ => ?_, fun hr _ => ?_⟩
    · rcases h3 with h | h
      · omega
      · have := h.2; omega
    · rcases h3 with h | h
      · omega
      · rw [hr] at h; exact absurd h.1 (by simp)
  have Q := C (μ (t2 + 1 + v)) (by omega) r (A + 2) v hv
  rw [← B.dg v (by omega)] at Q
  rcases a4 with g | g
  · exact ⟨A + 2 + e, 0, _, gs, _, by omega, by omega, Q.sp.x1n e, by omega, by omega, by omega, g⟩
  · obtain ⟨Q1, m1, q1, q2⟩ := Q
    refine
      ⟨A + 2 + e, 1, _, gs, m1, by omega, ?_, q2.x0n (by omega) e, by omega, by omega, by omega, ?_⟩
    · have := q1.1; omega
    · have g2 := (q1.dn (e + 1)).2.comp fun R => tail (ctx gs (i1 R))
      simp only [i1_tail _ (ctx_one gs (show i1 _ 0 = true from rfl))] at g2
      exact g.trans g2

/-! ## Runs -/

/-- A property of families of configurations that can be pulled back along `Goes`. -/
structure Gd (G : Nat → Cx → Prop) : Prop where
  back : ∀ {m m' : Nat} {κ κ' : Cx}, Goes m κ m' κ' → G m' κ' → G m κ
  zero : ∀ κ, G 0 κ

/-- What is needed at the end of a run. -/
def Ex (G : Nat → Cx → Prop) (ρ : Tape → Tape) (c q M : Nat) : Prop :=
  ∀ V μ t1 t2 A r l s i T w, Bas V μ t1 t2 A r → l + 2 ≤ A → s ≤ 1 → Sp l s (μ 0) (V 0) →
    (i = 0 → T = 0) →
    Sta V t1 t2 i T w → (t2 < T → i ≤ A + 1) → (T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i) →
      c ≤ l + i → q ≤ 2 ^ l →
    μ T ≤ M → G (μ T) (fun R => Bst w (ρ R))

theorem run {G : Nat → Cx → Prop} (gd : Gd G) (st : Nat → Tape → Tape)
    (hs : ∀ J p R, St1 (Bst (S p) (st (J + 1) R)) (Ast (S (X1 p)) (st J R)))
    (h1 : ∀ J R, st J R 0 = true) (c q M : Nat) (C : ∀ m, m < M → CL m) :
    ∀ m, m ≤ M → ∀ l s W gs J, s ≤ 1 → Sp l s m W → gs.length ≤ l → (m ≤ J ∨ Ex G (st 0) c q M) →
      c ≤ l + gs.length + J → q ≤ 2 ^ l → G m (fun R => Bst (X0 W) (ctx gs (st J R))) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro hM l s W gs J hs1 hW hgs hJ hc hq
  obtain ⟨V, μ, t1, t2, A, r, e1, e2, B, lA, rad⟩ := hW.bas hs1
  subst e1 e2
  have key : ∀ n gs J i T w, gs.length + J = n → Sta V t1 t2 i T w → (i = 0 → T = 0) →
    (t2 < T → i ≤ A + 1) →
      T + s ≤ 2 ^ i → 2 ^ i ≤ T + 2 ^ l → (gs = [] ∨ i + gs.length ≤ l) → μ T ≤ μ 0 →
        (μ T ≤ J ∨ Ex G (st 0) c q M) →
      c ≤ l + i + gs.length + J → G (μ T) (fun R => Bst w (ctx gs (st J R))) := by
    intro n
    induction n with
    | zero =>
      intro gs J i T w hn hS h0 hh b1 b2 b3 hm hJ hc
      have g0 : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have j0 : J = 0 := by omega
      subst g0 j0
      rcases hJ with hJ | hJ
      · have : μ T = 0 := by omega
        rw [this]; exact gd.zero _
      · refine hJ V μ t1 t2 A r l s i T w B lA hs1 hW h0 hS hh (fun h => ?_) (by simpa using hc) hq
          (by omega)
        rcases rad T i b1 b2 h with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr h
    | succ n ihn =>
      intro gs J i T w hn hS h0 hh b1 b2 b3 hm hJ hc
      by_cases hz : μ T = 0
      · rw [hz]; exact gd.zero _
      have pi := Nat.two_pow_pos i
      have qi := p2 i
      -- a step, with `gs' J'` behind it
      have step : ∀ gs' J', gs'.length + J' = n → (gs' = [] ∨ i + 1 + gs'.length ≤ l) →
        (μ T ≤ J' + 1 ∨ Ex G (st 0) c q M) →
          c ≤ l + i + 1 + gs'.length + J' →
          (∀ p R, St1 (Bst (S p) (ctx gs (st J R))) (Ast (S (X1 p)) (ctx gs' (st J' R)))) →
          G (μ T) (fun R => Bst w (ctx gs (st J R))) := by
        intro gs' J' hn' b3' hJ' hc' hst
        obtain ⟨p, rfl, F⟩ := hS.grow hh
        refine gd.back (Goes.eqv fun R => hst p R) ?_
        have e : ∀ R, i1 (tail (ctx gs' (st J' R))) = ctx gs' (st J' R) :=
          fun R => i1_tail _ (ctx_one gs' (h1 J' R))
        have ad : T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i := fun h => by
          rcases rad T i b1 b2 h with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr h
        rcases frm B F ad with ⟨c1, c2, c3, w', hS', g⟩ | ⟨lo, hi, c1, c2, c3, c4⟩ | ⟨c1, c2, _⟩
        · have g' := g.comp fun R => tail (ctx gs' (st J' R))
          simp only [e] at g'
          have hm' := B.mu T (2 ^ i - 1) (by omega)
          rw [show T + (2 ^ i - 1) + 1 = T + 2 ^ i by omega] at hm'
          refine gd.back g' (ihn gs' J' (i + 1) (T + 2 ^ i) w' hn' hS' (by omega) (fun h => ?_)
            (by omega) (by omega) b3'
            (by omega) (hJ'.imp (by omega) id) (by omega))
          have hi := c2 h
          rcases rad T i b1 b2 c1 with h' | h' | h'
          · omega
          · omega
          · have := h'.1; omega
        · obtain ⟨l', s', W', gs2, m', d1, d2, d3, d4, d5, d6, d7⟩ := birth B C (by omega)
            (by omega) c1 c2 c3 c4
          have g' := d7.comp fun R => tail (ctx gs' (st J' R))
          simp only [e, ← ctx_append] at g'
          have hi2 : i ≤ A + 2 := by
            by_cases h : T ≤ t2
            · rcases ad h with h | h
              · omega
              · have := h.1; omega
            · have := hh (by omega); omega
          have ql := ple (show l ≤ l' by omega)
          refine gd.back g' (ih m' (by omega) (by omega) l' s' W' (gs2 ++ gs') J' d1 d3 ?_
            (hJ'.imp (by omega) id) ?_
            (by omega))
          · rw [List.length_append]
            rcases b3' with h | h
            · subst h; simp only [List.length_nil]; omega
            · omega
          · rw [List.length_append]; omega
        · have := h0 c1; have := B.lt; omega
      cases gs with
      | nil =>
        cases J with
        | zero => simp at hn
        | succ J => exact step [] J (by simpa using hn) (Or.inl rfl) hJ (by simp at hc ⊢; omega)
                      (fun p R => hs J p R)
      | cons x gs =>
        have b3' : i + 1 + gs.length ≤ l := by
          rcases b3 with h | h
          · cases h
          · simp at h; omega
        cases x with
        | true =>
          exact step gs J (by simp at hn; omega) (Or.inr b3') (hJ.imp (by omega) id)
            (by simp at hc ⊢; omega)
            (fun p R => r_step p _)
        | false =>
          obtain ⟨p, rfl, _⟩ := hS.grow (A := A) hh
          have q := ple (show i + 1 ≤ l by omega)
          exact gd.back (Goes.eqv fun R => r_pop p (ctx gs (st J R)))
            (ihn gs J (i + 1) T _ (by simp at hn; omega) hS.pop (by omega) (fun _ => by omega)
              (by omega) (by omega)
              (Or.inr b3') hm hJ (by simp at hc; omega))
  have pl := Nat.two_pow_pos l
  exact key _ gs J 0 0 (X0 (V 0)) rfl (Sta.f (by omega)) (fun _ => rfl) (fun h => by omega)
    (by simpa using hs1)
    (by simp; omega) (Or.inr (by omega)) (Nat.le_refl _) hJ (by omega)

/-! ## The ticks of a frame word -/

/-- After some more machine steps the word has made a tick, and its first hit is known. -/
def Gx (lam s m : Nat) (κ : Cx) : Prop := ∃ X' m', Goes m κ m' (fun R => Bst X' (i1 R)) ∧ Sp lam
    (s + 1) m' X'

theorem Gx.gd (lam s : Nat) : Gd (Gx lam s) :=
  ⟨fun g ⟨X', m', h1, h2⟩ => ⟨X', m', g.trans h1, h2⟩,
    fun κ => ⟨κ blank |>.l, 0, Goes.zero _ _ rfl, Sp.zero _ _ _⟩⟩

/-- The bounds for the number `s` of ticks that are gone. -/
def Sb (t2 A i T s : Nat) : Prop := (i = 0 → s ≤ T + 2 ^ A) ∧
    (1 ≤ i → 2 * s ≤ T + 2 ^ A ∧ 2 * s ≤ t2 + 2 + 2 ^ A)

/-- From the words that can tick to all words. -/
theorem xmsp {i T lam s : Nat} {w : Tape} (B : Bas V μ t1 t2 A r) (F : Frm V t1 t2 A i T w)
    (hl : lam ≤ A + i) (sb : Sb t2 A i T s) (h : ¬ (i = 0 ∧ T = t2) → Sp1 lam s (μ T) w) :
    Sp lam s (μ T) w := by
  by_cases c : i = 0 ∧ T = t2
  · obtain ⟨rfl, rfl⟩ := c
    obtain ⟨b, k, w1, w2, w3, w4⟩ := B.w2
    have s1 := sb.1 rfl
    have q := ple hl
    have lt := B.lt
    cases F with
    | f a => omega
    | g a a' =>
      refine ⟨.two b k 0, 0, congrArg (Gb 0) w1, by omega, ?_, w3⟩
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at q ⊢
      omega
  · exact (h c).sp

theorem xm (M : Nat) (C : ∀ m, m < M → CL m) :
    ∀ q, q ≤ M → ∀ (V : Nat → Tape) (μ : Nat → Nat) (t1 t2 A : Nat) (r : Bool) (i T : Nat)
      (w : Tape) (lam s : Nat), Bas V μ t1 t2 A r → Frm V t1 t2 A i T w → μ T = q →
      (T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i) → lam ≤ A + i → Sb t2 A i T s → ¬ (i = 0 ∧ T = t2) →
      Sp1 lam s (μ T) w := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
  intro hM V μ t1 t2 A r i T w lam s B F hq ad hl sb hne
  by_cases hz : μ T = 0
  · rw [hz]; exact ⟨w, 0, ⟨by omega, Goes.zero _ _ rfl⟩, Sp.zero _ _ _⟩
  have pi := Nat.two_pow_pos i
  have pA := Nat.two_pow_pos A
  have qA := p2 A
  have qA' : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := p2 (A + 1)
  rcases frm B F ad with ⟨c1, c2, c3, w', hS', g⟩ | ⟨lo, hi, c1, c2, c3, c4⟩ | ⟨c1, c2, _⟩
  · have hm' := B.mu T (2 ^ i - 1) (by omega)
    rw [show T + (2 ^ i - 1) + 1 = T + 2 ^ i by omega] at hm'
    refine ⟨w', _, ⟨hm', g⟩, ?_⟩
    have F' : Frm V t1 t2 A i (T + 2 ^ i) w' := hS'.frm c2
    have sb' : Sb t2 A i (T + 2 ^ i) (s + 1) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := sb.1 h; omega
      · have := sb.2 h
        have := ple h
        simp only [Nat.pow_one] at this
        omega
    refine xmsp B F' hl sb' fun hn => ih _ (by omega) (by omega) V μ t1 t2 A r i _ w' lam
      (s + 1) B F' rfl (fun h => ?_) hl
      sb' hn
    rcases ad c1 with h' | h'
    · exact Or.inl h'
    · obtain ⟨e, _, _, _, h3, _⟩ := h'
      subst e; omega
  · obtain ⟨l', s', W', gs, m', d1, d2, d3, d4, d5, d6, d7⟩ := birth B C (by omega) (by omega) c1 c2
      c3 c4
    have hs2 := sb.2 (by omega)
    have up := B.up
    have pos := ple B.pos
    have ql := ple d5
    have hi2 : i ≤ A + 2 := by
      by_cases h : T ≤ t2
      · rcases ad h with h | h
        · omega
        · have := h.1; omega
      · cases F with
        | f a => have := B.lt; omega
        | g a a' => omega
        | @h b _ a c =>
          have := (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).1
            (show 2 ^ b ≤ 2 ^ (A + 1) by omega)
          omega
    have ex : Ex (Gx lam s) (fun R => i1 R) (lam + 1) (s + 1) m' := by
      intro V μ t1 t2 A r l s1 i T w B lA hs1 hW h0 hS hh ad hc hq2 hm
      have q4 := ple lA
      simp only [Nat.pow_succ] at q4
      have pl := Nat.two_pow_pos l
      cases i with
      | zero =>
        have := h0 rfl
        subst this
        cases hS with
        | f a => exact ⟨_, _, Goes.refl _ _, hW.x0_free hs1 (by omega) (by omega) hq2⟩
      | succ i =>
        have F : Frm V t1 t2 A i T w := hS.frm fun h => by have := hh h; omega
        have sb1 : Sb t2 A i T (s + 1) := ⟨by omega, by omega⟩
        refine ⟨w, _, Goes.refl _ _, xmsp B F (by omega) sb1
          fun hn => ih _ (by omega) (by omega) V μ t1 t2 A r i T w lam
          (s + 1) B F rfl (fun h => Or.inl ?_) (by omega) sb1 hn⟩
        rcases ad h with h | h
        · omega
        · have := h.1; omega
    have := run (Gx.gd lam s) (fun J R => x1n J (i1 R)) (fun J p R => r_step p _)
      (fun J R => by cases J <;> rfl)
      (lam + 1) (s + 1) m' (fun m hm => C m (by omega)) m' (Nat.le_refl _) l' s' W' gs 0 d1 d3
        (by omega) (Or.inr ex)
      (by omega) (by omega)
    obtain ⟨X', m2, g1, g2⟩ := this
    exact ⟨X', m2, ⟨by have := g1.1; omega, d7.trans g1⟩, g2⟩
  · exact absurd ⟨c1, c2⟩ hne

/-! ## Class words -/

/-- `good` for the word with `a` digits 1 behind `dig j w`. -/
def Gc (r : Bool) (j w a : Nat) : Prop :=
  (r = true → 4 ≤ j + a → 16 * (w * 2 ^ a + 2 ^ a) < 15 * (2 ^ j * 2 ^ a) + 16) ∧
  (r = false → 0 < j + a → 2 * (w * 2 ^ a + 2 ^ a) < 2 ^ j * 2 ^ a + 2)

theorem Gc.odd {r : Bool} {j w a : Nat} (h : Gc r (j + 1) (2 * w + 1) a) : Gc r j w (a + 1) := by
  have e1 : (2 * w + 1) * 2 ^ a + 2 ^ a = w * 2 ^ (a + 1) + 2 ^ (a + 1) := by
    rw [p2, Nat.add_mul, Nat.mul_left_comm, Nat.mul_assoc]; omega
  have e2 : 2 ^ (j + 1) * 2 ^ a = 2 ^ j * 2 ^ (a + 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  unfold Gc at h ⊢
  rw [e1, e2] at h
  exact ⟨fun h1 h2 => h.1 h1 (by omega), fun h1 h2 => h.2 h1 (by omega)⟩

theorem Gc.even {r : Bool} {j w a : Nat} (h : Gc r (j + 1) (2 * w) a) : Gc r j w 0 := by
  have pa := Nat.two_pow_pos a
  have e2 : 2 ^ (j + 1) * 2 ^ a = 2 * (2 ^ j * 2 ^ a) := by rw [p2, Nat.mul_assoc]
  unfold Gc at h ⊢
  rw [e2, Nat.mul_assoc] at h
  simp only [Nat.pow_zero, Nat.mul_one]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have := h.1 h1 (by omega)
    apply Nat.lt_of_not_le
    intro c
    have := Nat.mul_le_mul_right (2 ^ a) (show 15 * 2 ^ j ≤ 16 * w by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc] at this
    omega
  · have := h.2 h1 (by omega)
    apply Nat.lt_of_not_le
    intro c
    have := Nat.mul_le_mul_right (2 ^ a) (show 2 ^ j ≤ 2 * w by omega)
    rw [Nat.mul_assoc] at this
    omega

/-- A frame word over a class word: the first tick is a run of `b` steps and a pop. -/
theorem cl_frame {m j b : Nat} {y : Tape} (C : ∀ m', m' < m → CL m') (hy : Sp1 j 0 m y) :
    Sp1 (j + b + 2) 0 m (Fb (b + 1) y) := by
  by_cases hz : m = 0
  · subst hz; exact ⟨y, 0, ⟨by omega, Goes.zero _ _ rfl⟩, Sp.zero _ _ _⟩
  obtain ⟨y', m1, h1, h2⟩ := hy
  have hm := h1.1
  have g :=
    (enter_f (V := fun t => Nat.casesOn t y fun _ => y') (μ := fun t => Nat.casesOn t m fun _ => m1)
      (T := 0) b
    h1).comp i1
  have ex : Ex (Gx (j + b + 2) 0) (fun R => P0 (i1 R)) (j + b) 1 m1 := by
    intro V μ t1 t2 A r l s1 i T w B lA hs1 hW h0 hS hh ad hc hq2 hm
    obtain ⟨p, rfl, F⟩ := hS.grow hh
    have q4 := ple lA
    simp only [Nat.pow_succ] at q4
    have pl := Nat.two_pow_pos l
    have sb1 : Sb t2 A i T 1 := ⟨by omega, by omega⟩
    exact ⟨_, _, Goes.eqv fun R => r_pop p (i1 R), xmsp B F (by omega) sb1 fun hn =>
      xm m1 (fun m' h => C m' (by omega)) _ hm V μ t1 t2 A r i T _ _ 1 B F rfl ad (by omega) sb1 hn⟩
  have := run (Gx.gd (j + b + 2) 0) (fun J R => x1n J (P0 (i1 R))) (fun J p R => r_step p _)
    (fun J R => by cases J <;> rfl) (j + b) 1 m1 (fun m' h => C m' (by omega)) m1 (Nat.le_refl _) j
      1 y' [] b
    (by omega) h2 (by simp) (Or.inr ex) (by simp) (Nat.two_pow_pos j)
  obtain ⟨X', m2, g1, g2⟩ := this
  exact ⟨X', m2, ⟨by have := g1.1; omega, Goes.trans g g1⟩, g2⟩

/-- The words with at most three digits, all 1, over the root (1, 1). -/
theorem cl_ones {m i : Nat} (C : ∀ m', m' < m → CL m') (hi : i ≤ 2) :
    Sp1 (i + 1) 0 m (Fb (i + 1) blank) := by
  obtain ⟨V, μ, e1, e2, B⟩ := sched (f := .one 0) (n := 0) (m := m) (X := blank) rfl
    (by change 0 + 1 ≤ 4 * 2 ^ 0; decide)
  have h := xm m C m (Nat.le_refl _) V μ 0 (0 + 2 ^ 3) 1 true i 0 (Fb (i + 1) (V 0)) (i + 1) 0 B
    (.f (Nat.le_refl _)) e2
    (fun _ => Or.inl (by omega)) (by omega) ⟨by omega, by omega⟩ (by omega)
  rw [e1, e2] at h; exact h

theorem cl_in {m : Nat} (C : ∀ m', m' < m → CL m') (r : Bool) : ∀ j w a, w < 2 ^ j → Gc r j w a →
    Sp1 (j + a) 0 m (S (x1n a (dig j w (Rb r)))) := by
  intro j
  induction j with
  | zero =>
    intro w a hw hg
    have : w = 0 := by simpa using hw
    subst this
    unfold Gc at hg
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.one_mul] at hg ⊢
    cases r with
    | true =>
      cases a with
      | zero => exact ⟨X1 blank, m - 1, TK.d0 _ _, .one 1, 0, rfl, by omega, by decide, by decide⟩
      | succ i =>
        refine cl_ones C (Nat.le_of_not_lt fun h => ?_)
        have h1 := hg.1 rfl (by omega)
        have h2 := ple (show 4 ≤ i + 1 by omega)
        omega
    | false =>
      cases a with
      | zero =>
        exact ⟨_, _, P4_fr 0 (by omega) m, .one 1, 2, ⟨_, _, P4_fr 1 (by omega) _, _, _, P4_fr 2
          (by omega) _, rfl⟩,
          by omega, by decide, by decide⟩
      | succ i =>
        have h1 := hg.2 rfl (by omega)
        have h2 := ple (show 1 ≤ i + 1 by omega)
        omega
  | succ j ih =>
    intro w a hw hg
    rw [p2] at hw
    rcases Nat.mod_two_eq_zero_or_one w with e | e
    · obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' := ⟨w / 2, by omega⟩
      have hy := ih w' 0 (by omega) hg.even
      rw [dig_even]
      cases a with
      | zero => exact hy.x0
      | succ b =>
        have := cl_frame (b := b) C hy
        rw [show j + 1 + (b + 1) = j + 0 + b + 2 by omega]
        exact this
    · obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' + 1 := ⟨w / 2, by omega⟩
      have hy := ih w' (a + 1) (by omega) hg.odd
      rw [dig_odd, ← x1n_succ', show j + 1 + a = j + (a + 1) by omega]
      exact hy

/-- (Sp) for all class words and any fuel. -/
theorem cl (m : Nat) : CL m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro r k v ⟨h1, h2, h3⟩
  have := cl_in ih r k v 0 h1 (by
    unfold Gc
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact ⟨fun a b => by have := h2 a b; omega, fun a b => by have := h3 a b; omega⟩)
  exact this

/-! ## 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA (bbchallenge 133770) does not halt from blank tape

After 527 steps the machine is at `X0 W0` in front of the root context `1010 000..`, which is a step
for ever (`run`); `W0` is a class word with one more digit 1. -/

/-- Every number of steps can be made. -/
theorem al_gd : Gd fun m κ => ∀ R, Al m (κ R) :=
  ⟨fun {m m'} _ _ g h R => g.2 R m (Nat.le_refl _) ((h R).mono (by have := g.1; omega)),
    fun _ _ => Al.zero _⟩

/-- The word of the real run at step 527. -/
abbrev W0 : Tape := x1n 1 (S (dig 4 1 (Rb false)))

theorem run_root (m : Nat) : Al m (Bst (X0 W0) Rt) := by
  have h : Sp 5 0 m W0 := (cl m false 4 1 (by unfold good; decide)).sp.x1n 1
  exact run al_gd (fun _ _ => Rt) (fun _ p _ => r_root p) (fun _ _ => rfl) 0 0 m (fun m' _ => cl m')
    m (Nat.le_refl _)
    5 0 W0 [] m (by omega) h (by simp) (Or.inl (Nat.le_refl _)) (by omega) (by omega) blank

/-- 527 steps from blank tape. -/
theorem start : Stp 527 init = some (Bst (X0 W0) Rt) := by
  have h : lrun table 527 ⟨[], [], .A⟩ = some
      ⟨[true, false, true, false, true, true, true, true, true, false, true, true, true, true, true,
        false,
      true, false, true, false, true, false, true, false, true, false, true],
      [true, false, true, false], .B⟩ := by decide +kernel
  refine (lrun_steps table h).trans (congrArg some ?_)
  refine congr (congr (congrArg Cfg.mk ?_) ?_) rfl
  · rfl
  · rfl

/-- The machine makes any number of steps from blank tape. -/
theorem always (n : Nat) : Al n init := Al.back start (run_root _)

/-! ## The same table started in state B -/

/-- (4) becomes (1, 1, 1) and then the overflow word (5). -/
theorem sp_four (m : Nat) : Sp 0 0 m (i1 (i1 (i1 blank))) :=
  ⟨.one 1, 2, ⟨_, _, P4_fr 1 (by omega) _, _, _, P4_fr 2 (by omega) _, rfl⟩,
    by omega, by decide, by decide⟩

theorem run_root_B (m : Nat) : Al m (Bst (X0 (i1 (i1 (i1 blank)))) Rt) :=
  run al_gd (fun _ _ => Rt) (fun _ p _ => r_root p) (fun _ _ => rfl) 0 0 m (fun m' _ => cl m') m
    (Nat.le_refl _)
    0 0 _ [] m (by omega) (sp_four m) (by simp) (Or.inl (Nat.le_refl _)) (by omega) (by omega) blank

/-- 62 steps from blank tape in state B. -/
theorem start_B : Stp 62 (blankCfg .B) = some (Bst (X0 (i1 (i1 (i1 blank)))) Rt) := by
  have h : lrun table 62 ⟨[], [], .B⟩ = some
      ⟨[true, false, true, false, true, true, true, true], [true, false, true, false], .B⟩ := by
        decide +kernel
  exact lrun_steps table h

theorem always_B (n : Nat) : Al n (blankCfg .B) := Al.back start_B (run_root_B _)

/-! ## The connection with `target`

The proof above uses its own tapes (two streams of cells) and its own table. A configuration of
`target` is related to one of the proof if the states agree and each cell of the tape agrees, and
steps keep this relation. -/

/-- The number of a state in `target`. -/
def num : St → Fin 6
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The symbol of a cell in `target`. -/
def sym (b : Bool) : Fin 2 := if b then 1 else 0

/-- The direction of a move in `target`. -/
def mv : Dir → Turing.Dir
  | .L => .left
  | .R => .right

/-- `target` has the same table. -/
theorem target_table (q : St) (b : Bool) : target (num q) (sym b) =
    (table q b).map fun x => (some (num x.2.2), Stmt.write (sym x.1) (mv x.2.1)) := by
  cases q <;> cases b <;> rfl

/-- The same state and the same tape. -/
structure Rel (c : BusyBeaver.Cfg (Fin 2) (Fin 6)) (d : Cfg St) : Prop where
  st : c.q = some (num d.st)
  left : ∀ n : ℕ, c.tape.nth (-(n : ℤ) - 1) = sym (d.l n)
  right : ∀ n : ℕ, c.tape.nth (n : ℤ) = sym (d.r n)

theorem Rel.step {c : BusyBeaver.Cfg (Fin 2) (Fin 6)} {d d' : Cfg St} (h : Rel c d)
    (e : step table d = some d') : ∃ c', BusyBeaver.step target c = some c' ∧ Rel c' d' := by
  obtain ⟨q, T⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h1
  have h0 : T.head = sym (d.r 0) := by
    rw [← h3 0]; exact (Turing.Tape.nth_zero T).symm
  unfold M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.step at e
  cases ht : table d.st (d.r 0) with
  | none => rw [ht] at e; cases e
  | some x =>
    obtain ⟨w, m, q⟩ := x
    rw [ht] at e
    have hs : BusyBeaver.step target ⟨some (num d.st), T⟩ =
        some ⟨some (num q), (T.write (sym w)).move (mv m)⟩ := by
      simp only [BusyBeaver.step, h0, target_table, ht, Option.map_some]
    refine ⟨_, hs, ?_⟩
    cases m with
    | R =>
      simp only [Option.some.injEq] at e
      subst e
      refine ⟨rfl, fun n => ?_, fun n => ?_⟩
      · simp only [mv, Turing.Tape.move_right_nth, Turing.Tape.write_nth]
        cases n with
        | zero => simp
        | succ n =>
          rw [ite_eq_right (by omega), cons_succ, ← h2]
          congr 1; omega
      · simp only [mv, Turing.Tape.move_right_nth, Turing.Tape.write_nth, tail]
        rw [ite_eq_right (by omega), ← h3]
        congr 1
    | L =>
      simp only [Option.some.injEq] at e
      subst e
      refine ⟨rfl, fun n => ?_, fun n => ?_⟩
      · simp only [mv, Turing.Tape.move_left_nth, Turing.Tape.write_nth, tail]
        rw [ite_eq_right (by omega), ← h2]
        congr 1; omega
      · simp only [mv, Turing.Tape.move_left_nth, Turing.Tape.write_nth]
        match n with
        | 0 =>
          rw [ite_eq_right (by omega), cons_zero, ← h2]
          congr 1
        | 1 => rw [ite_eq_left (by omega), cons_succ, cons_zero]
        | n + 2 =>
          rw [ite_eq_right (by omega), cons_succ, cons_succ, tail, ← h3]
          congr 1; omega

theorem Rel.steps {n : ℕ} {c : BusyBeaver.Cfg (Fin 2) (Fin 6)} {d d' : Cfg St} (h : Rel c d)
    (e : steps table n d = some d') : ∃ c', multiStep target c n = some c' := by
  induction n generalizing c d with
  | zero => exact ⟨c, rfl⟩
  | succ n ih =>
    simp only [M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.steps] at e
    cases hs : M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.step table d with
    | none => rw [hs] at e; cases e
    | some d1 =>
      rw [hs] at e
      obtain ⟨c1, h1, h2⟩ := h.step hs
      rw [multiStep_of_step h1]
      exact ih h2 e

/-- If the machine makes every number of steps, then no reachable configuration halts. -/
theorem never {c : BusyBeaver.Cfg (Fin 2) (Fin 6)} {d : Cfg St} (h : Rel c d)
    (a : ∀ n, Al n d) : NeverHaltsFrom target c := by
  rintro cfg ⟨n, hn⟩
  obtain ⟨d', hd⟩ := a (n + 1)
  obtain ⟨c', hc⟩ := h.steps hd
  rw [multiStep_succ', hn, Option.bind_some] at hc
  rw [hc]; rfl

theorem rel_blank (q : St) :
    Rel ((default : Turing.ListBlank (Fin 2)) {{num q}}> default) (blankCfg q) := by
  refine ⟨rfl, fun n => ?_, fun n => ?_⟩
  · rw [show -(n : ℤ) - 1 = Int.negSucc n by omega]
    exact Turing.ListBlank.nth_mk [] n
  · cases n with
    | zero => rfl
    | succ n => exact Turing.ListBlank.nth_mk [] n

public section

/-- The same table started in state `B` does not halt from the blank tape. -/
theorem is_not_halt_from_B :
    ∀ cfg : BusyBeaver.Cfg (Fin 2) (Fin 6),
      (((default : Turing.ListBlank (Fin 2)) {{1}}> default) [target]⊢* cfg) →
      (BusyBeaver.step target cfg).isSome :=
  never (rel_blank .B) always_B

/-- `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target :=
  never (rel_blank .A) always

end

end BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA
