/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Data.Nat.Digits.Defs
meta import Lean.Elab.Term

/-!
# Cryptids Challenge Specification (`Challenge`)

Self-contained specification module audited against `Cryptids` by `leanprover/comparator`:

- **Zero-axiom gate (`comparator/zero_axioms.json`; `permitted_axioms = []`):**
  Specification definitions (`ListBlank`, `Tape`, `Halts`, `Machine`, `BundledMachine`, `candidate`,
  `reference`, `PAProvable`) are quotient-free and axiom-free (`ListBlank` stores a canonical
  blank-trimmed `List Γ`), and all twenty-one `candidate_fewer_states` theorems together with
  syntactic `PA` consistency (`Semantics.PA.not_paProvable_false`) depend on **zero axioms (`[]`)**.
- **Constructive gate (`comparator/constructive.json`, `goldbach_21.json`,
  `goldbach_19_reduction.json`, `zf_380.json`, `zf_173_constructive.json`, `riemann_104.json`,
  `riemann_95_reduction.json`, `riemann_80_reduction.json`, `brocard_26_reduction.json`,
  `brocard_23_reduction.json`, `brocard_22_reduction.json`, `kurepa_18_reduction.json`,
  `weak_collatz_41_reduction.json`,
  `weak_collatz_27_reduction.json`,
  `weak_collatz_17_reduction.json`, `weak_collatz_16_reduction.json`,
  `weak_collatz_15_reduction.json`, `weak_collatz_13_reduction.json`,
  `lemoine_24_reduction.json`, `catalan_mersenne_16_reduction.json`;
  `permitted_axioms = ["propext", "Quot.sound"]`):**
  Twenty state reductions (`Goldbach21`, `Goldbach19`, `Zf380`, `Zf173`, `Riemann104`,
  `Riemann95`, `Riemann80`, `ErdosTernary14`, `Brocard26`, `Brocard23`, `Brocard22`, `Kurepa18`,
  `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, `WeakCollatz15`,
  `WeakCollatz13`, `Lemoine24`, `CatalanMersenne16`), all ZF
  machine-to-proof-search equivalences
  (`Zf393.halts_zf393_iff_zfInconsistent`, `Zf380.Semantics.halts_candidate_iff_zfInconsistent`,
  `Zf173.Semantics.halts_candidate_iff_zfInconsistent`,
  `Semantics.Zf.halts_zf432_iff_wadeZFInconsistent`), first-order Peano Arithmetic (`PA`)
  consistency and $\Sigma_1^0$ standard-model adequacy (`Semantics.PA.not_paProvable_false`,
  `Semantics.PA.paHalts_holds_iff_halts`, `Semantics.PA.paZFInconsistent_holds_iff_zfInconsistent`),
  the `brocard_27`, `brocard_26`, `brocard_23`, and `brocard_22` equivalences
  `Brocard27.halts_brocard27_iff_exists_square`,
  `Brocard26.Semantics.halts_candidate_iff_exists_square`,
  `Brocard23.Semantics.halts_candidate_iff_exists_square`, and
  `Brocard22.Semantics.halts_candidate_iff_exists_square`, the
  `weak_collatz_75`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`,
  `weak_collatz_15`, and `weak_collatz_13` cycle and Böhm–Sontacchi Diophantine equivalences,
  the `legendre_21` equivalence `Legendre21.halts_legendre21_iff_exists_gap`, the `kurepa_19`
  and `kurepa_18` equivalences `Kurepa19.halts_kurepa19_iff_exists_dvd` and
  `Kurepa18.Semantics.halts_candidate_iff_exists_dvd`, the `oppermann_22` equivalence
  `Oppermann22.halts_oppermann22_iff_exists_gap`, the `legendre_20` and `oppermann_21`
  equivalences `Legendre20.halts_legendre20_iff_exists_gap` and
  `Oppermann21.halts_oppermann21_iff_exists_gap`, the `lemoine_25` and `lemoine_24` equivalences
  `Lemoine25.halts_lemoine25_iff_exists_counterexample` and
  `Lemoine24.Semantics.halts_candidate_iff_exists_counterexample`, the `catalan_mersenne_18`
  equivalence `CatalanMersenne18.halts_catalanMersenne18_iff_exists_composite`, and the
  `odd_perfect_24` equivalence `OddPerfect24.halts_oddPerfect24_iff_exists_divisorSum`
  are verified **without `Classical.choice`**. Because `Zf/Soundness.lean` proves
  `not_zfInconsistent` via `ZFSet.{0}` (`Classical.choice`)—and `CIC + EM` proves `Con(ZF)` without
  choice (`digama0/ConZF`)—disallowing `Classical.choice` blocks classical `Con(ZF)` shortcuts for
  `Halts M ↔ ZFInconsistent`, while deeply embedded `PAProvable` provides a weak first-order
  metatheory that cannot prove `Con(PA)` or `Con(ZF)` (see `Cryptids/Semantics/README.md`).
- **Full gate (`comparator/all.json`; `permitted_axioms = ["propext", "Quot.sound",
  "Classical.choice"]`):**
  Audits all 128 theorems, including classical `PA` and `ZFSet.{0}` soundness/non-halting,
  the `zf_157` state reduction (`Zf157.candidate_equivalent`, proved through first-order `PA`),
  negated-`Π₁⁰` Goldbach (`¬ GoldbachConjecture`, which uses Markov's Principle), analytic
  `RiemannHypothesis` equivalences, the `erdos_ternary_15` and `erdos_ternary_14` equivalences
  with `ErdosTernaryConjecture` (`Nat.digits` uses `Classical.choice`; `¬ ErdosTernaryConjecture`
  also uses Markov's Principle), the `brocard_27`, `brocard_26`, `brocard_23`, and `brocard_22`
  equivalences with `¬ BrocardConjecture`, the
  `weak_collatz_75`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`,
  `weak_collatz_15`, and `weak_collatz_13` equivalences with `¬ WeakCollatzConjecture`,
  the `legendre_21` and `legendre_20` equivalences with `¬ LegendreConjecture`, the `kurepa_19`
  and `kurepa_18` equivalences with `¬ KurepaConjecture`, the `oppermann_22` and `oppermann_21`
  equivalences with
  `¬ OppermannConjecture`, the `lemoine_25` and `lemoine_24` equivalences with
  `¬ LemoineConjecture`, the
  `catalan_mersenne_18` equivalence with `¬ CatalanMersenneConjecture`, and the `odd_perfect_24`
  equivalences with `∃ n, Odd n ∧ Nat.Perfect n` (`Nat.Perfect` uses `Classical.choice`) and with
  `¬ OddPerfectConjecture` (Markov's Principle).
-/

meta section
namespace ConjectureMachines.Machines
open Lean Elab Term

private def parseCellStx (numStates : Nat) (cell : String) : TermElabM (TSyntax `term) := do
  if cell == "---" then `(none)
  else match cell.toList with
    | wChar :: dChar :: rest =>
      if wChar != '0' && wChar != '1' then
        throwError "Invalid write symbol in transition cell: {cell}"
      let some state := (String.ofList rest).toNat?
        | throwError "Invalid destination state in transition cell: {cell}"
      if state >= numStates then
        throwError "Out-of-range destination state in transition cell: {cell}"
      let wLit := Syntax.mkNumLit (String.singleton wChar)
      let dirStx ← match dChar with
        | 'L' => `(Turing.Dir.left) | 'R' => `(Turing.Dir.right)
        | _ => throwError "Invalid direction in transition cell: {cell}"
      `(some ($wLit, $dirStx, $(Syntax.mkNumLit (toString state))))
    | _ => throwError "Malformed transition cell: {cell}"

elab "load_machine_rows% " path:str : term <= expectedType? => do
  let sourceFile := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let sourceDir := sourceFile.parent.getD "."
  let contents ← liftM (m := IO) (IO.FS.readFile (sourceDir / path.getString))
  let lines := (contents.splitOn "\n").filterMap fun rawLine =>
    let line := ((rawLine.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then none else some line
  if lines.isEmpty then throwError "Empty transition table"
  let mut rowStxs : Array (TSyntax `term) := #[]
  for line in lines do
    match (line.splitOn " ").filter (fun s => !s.isEmpty) with
    | [c0, c1] =>
      rowStxs := rowStxs.push (← `([$(← parseCellStx lines.length c0),
        $(← parseCellStx lines.length c1)]))
    | _ => throwError "Expected 2 columns in transition table line: {line}"
  let states := Syntax.mkNumLit (toString lines.length)
  elabTerm (← `(([$rowStxs,*] : List (List (Option (Fin 2 × Turing.Dir × Fin $states))))))
    expectedType?
end ConjectureMachines.Machines
end

@[expose] public section
namespace ConjectureMachines
open Turing (Dir)
open StateTransition
export Turing (Dir)

scoped instance (priority := 10000) instZeroNatConstructive : Zero ℕ := ⟨0⟩
scoped instance (priority := 10000) instLTNatConstructive : LT ℕ := instLTNat
scoped instance (priority := 10000) instLENatConstructive : LE ℕ := instLENat
scoped instance (priority := 10000) instDecidableLTNatConstructive : DecidableLT ℕ :=
  fun a b => Nat.decLt a b
scoped instance (priority := 10000) instDecidableLENatConstructive : DecidableLE ℕ :=
  fun a b => Nat.decLe a b

theorem pos_of_neZero (n : ℕ) [h : NeZero n] : 0 < n :=
  Nat.casesOn (motive := fun k => NeZero k → 0 < k) n
    (fun h0 => False.elim (h0.out rfl))
    (fun k _ => Nat.zero_lt_succ k)
    h

scoped instance (priority := 10000) instNeZeroSuccConstructive (n : ℕ) : NeZero (n + 1) :=
  ⟨fun h => Nat.noConfusion h⟩
scoped instance (priority := 10000) instOfNatFinConstructive (n : ℕ) [NeZero n] (i : ℕ) :
    OfNat (Fin n) i :=
  ⟨⟨i % n, Nat.mod_lt i (pos_of_neZero n)⟩⟩
scoped instance (priority := 10000) instInhabitedFinConstructive (n : ℕ) [NeZero n] :
    Inhabited (Fin n) :=
  ⟨0⟩
scoped instance (priority := 10000) instLTFinConstructive (n : ℕ) : LT (Fin n) := instLTFin
scoped instance (priority := 10000) instLEFinConstructive (n : ℕ) : LE (Fin n) := instLEFin
scoped instance (priority := 10000) instDecidableEqFinConstructive (n : ℕ) : DecidableEq (Fin n) :=
  instDecidableEqFin n
scoped instance (priority := 10000) instDecidableLTFinConstructive (n : ℕ) : DecidableLT (Fin n) :=
  fun a b => Fin.decLt a b
scoped instance (priority := 10000) instDecidableLEFinConstructive (n : ℕ) : DecidableLE (Fin n) :=
  fun a b => Fin.decLe a b
scoped instance (priority := 10000) instLinearOrderFinConstructive (n : ℕ) :
    LinearOrder (Fin n) where
  le := instLEFin.le
  lt := instLTFin.lt
  le_refl := Fin.le_refl
  le_trans := @Fin.le_trans n
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm := @Fin.le_antisymm n
  le_total := @Fin.le_total n
  toDecidableLE := fun a b => Fin.decLe a b
  toDecidableEq := instDecidableEqFin n
  toDecidableLT := fun a b => Fin.decLt a b
  min a b := if a ≤ b then a else b
  max a b := if a ≤ b then b else a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b := compareOfLessAndEq a b
  compare_eq_compareOfLessAndEq _ _ := rfl

/-- Predicate that a `List Γ` has no trailing blank (`default`) symbol. -/
def ListBlank.IsTrimmed {Γ : Type*} [Inhabited Γ] : List Γ → Prop
  | [] => True
  | [a] => a ≠ default
  | _ :: b :: xs => ListBlank.IsTrimmed (b :: xs)

/-- Prepend `a` onto a blank-trimmed `List Γ`, dropping `a` iff `a = default` on `[]`. -/
def ListBlank.trimCons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) : List Γ → List Γ
  | [] => if a = default then [] else [a]
  | b :: xs => a :: b :: xs

/-- Half-tape of a Turing machine, represented concretely as a `List Γ` in canonical blank-trimmed
normal form (no trailing `default` symbols) so `ListBlank`, `Tape`, and `Halts` require zero
axioms (`Quot`, `Quot.sound`, `propext`, and `Classical.choice` are all avoided). -/
structure ListBlank (Γ : Type*) [Inhabited Γ] where
  ofTrimmed ::
  toList : List Γ
  isTrimmed : ListBlank.IsTrimmed toList

instance ListBlank.inhabited {Γ : Type*} [Inhabited Γ] : Inhabited (ListBlank Γ) :=
  ⟨⟨[], trivial⟩⟩

/-- Head symbol of a `ListBlank`. -/
def ListBlank.head {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : Γ :=
  l.toList.headI

theorem ListBlank.isTrimmed_tail {Γ : Type*} [Inhabited Γ] {l : List Γ} :
    ListBlank.IsTrimmed l → ListBlank.IsTrimmed l.tail :=
  List.casesOn (motive := fun xs => ListBlank.IsTrimmed xs → ListBlank.IsTrimmed xs.tail) l
    (fun _ => trivial)
    (fun a tl =>
      List.casesOn (motive := fun ys => ListBlank.IsTrimmed (a :: ys) → ListBlank.IsTrimmed ys) tl
        (fun _ => trivial)
        (fun _ _ h => h))

/-- Tail of a `ListBlank`. -/
def ListBlank.tail {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : ListBlank Γ :=
  ⟨l.toList.tail, ListBlank.isTrimmed_tail l.isTrimmed⟩

theorem ListBlank.isTrimmed_trimCons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    {l : List Γ} : ListBlank.IsTrimmed l → ListBlank.IsTrimmed (ListBlank.trimCons a l) :=
  List.casesOn (motive := fun xs =>
      ListBlank.IsTrimmed xs → ListBlank.IsTrimmed (ListBlank.trimCons a xs)) l
    (fun _ => by
      change ListBlank.IsTrimmed (if a = default then [] else [a])
      by_cases h : a = default
      · rw [ite_eq_left h]; exact trivial
      · rw [ite_eq_right h]; exact h)
    (fun b tl =>
      List.casesOn (motive := fun ys =>
          ListBlank.IsTrimmed (b :: ys) → ListBlank.IsTrimmed (a :: b :: ys)) tl
        (fun h => h)
        (fun _ _ h => h))

/-- Prepend a symbol onto a `ListBlank`. -/
def ListBlank.cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) (l : ListBlank Γ) :
    ListBlank Γ :=
  ⟨ListBlank.trimCons a l.toList, ListBlank.isTrimmed_trimCons a l.isTrimmed⟩

/-- Prepend a finite `List` of symbols onto a `ListBlank`. -/
@[simp]
def ListBlank.append {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] :
    List Γ → ListBlank Γ → ListBlank Γ
  | [], L => L
  | a :: l, L => ListBlank.cons a (ListBlank.append l L)

/-- Canonical map turning a `List Γ` into a `ListBlank Γ` by trimming trailing blanks. -/
def ListBlank.mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) : ListBlank Γ :=
  ListBlank.append l default

/-- Bidirectional Turing machine tape over alphabet `Γ`. -/
structure Tape (Γ : Type*) [Inhabited Γ] where
  head : Γ
  left : ListBlank Γ
  right : ListBlank Γ

instance Tape.inhabited {Γ : Type*} [Inhabited Γ] : Inhabited (Tape Γ) :=
  ⟨⟨default, default, default⟩⟩

/-- Shift the tape in response to a head movement `Dir.left` or `Dir.right`. -/
def Tape.move {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] : Dir → Tape Γ → Tape Γ
  | Dir.left, ⟨a, L, R⟩ => ⟨L.head, L.tail, R.cons a⟩
  | Dir.right, ⟨a, L, R⟩ => ⟨R.head, L.cons a, R.tail⟩

/-- Replace the symbol under the head. -/
def Tape.write {Γ : Type*} [Inhabited Γ] (b : Γ) (T : Tape Γ) : Tape Γ :=
  { T with head := b }

/-- Construct a tape from a left half-tape and an inclusive right half-tape. -/
def Tape.mk' {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) : Tape Γ :=
  ⟨R.head, L, R.tail⟩

/-- Construct a tape from left and inclusive-right `List`s. -/
def Tape.mk₂ {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (L R : List Γ) : Tape Γ :=
  Tape.mk' (ListBlank.mk L) (ListBlank.mk R)

/-- Construct a tape with `l` starting at the head and blanks to the left. -/
def Tape.mk₁ {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) : Tape Γ :=
  Tape.mk₂ [] l

@[simp]
def listGetD {α : Type*} : List α → ℕ → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: xs, n + 1, d => listGetD xs n d

/-- A Turing machine transition table over `states` states and `symbols` symbols. -/
structure Machine (states symbols : ℕ) where
  transition : Fin states → Fin symbols → Option (Fin symbols × Dir × Fin states)

section
variable {states symbols : ℕ} [NeZero states] [NeZero symbols]

/-- A Turing machine configuration: current state and tape. -/
structure Cfg (states symbols : ℕ) [NeZero symbols] where
  state : Fin states
  tape : Tape (Fin symbols)

/-- Single execution step, returning `none` when no transition is defined. -/
def step (M : Machine states symbols) : Cfg states symbols → Option (Cfg states symbols)
  | ⟨q, T⟩ => (M.transition q T.head).map fun ⟨a, d, q'⟩ => ⟨q', (T.write a).move d⟩

/-- Initial configuration in state `0` on the all-blank tape. -/
def init : Cfg states symbols := ⟨0, Tape.mk₁ []⟩

/-- `M` halts when started in state `0` on the all-blank tape. -/
def Halts (M : Machine states symbols) : Prop := (StateTransition.eval (step M) init).Dom

/-- Build a `Machine states symbols` from a list of per-state transition rows. -/
def Machine.ofRows (rows : List (List (Option (Fin symbols × Dir × Fin states)))) :
    Machine states symbols := ⟨fun q a => listGetD (listGetD rows q.val []) a.val none⟩
end

/-- A Turing machine over `symbols` tape symbols bundled with its non-zero state count. -/
structure BundledMachine (symbols : ℕ) where
  states : ℕ
  [neZeroStates : NeZero states]
  toMachine : Machine states symbols

attribute [instance] BundledMachine.neZeroStates

/-- Bundle a `Machine (states + 1) symbols` into a `BundledMachine symbols`. -/
abbrev Machine.bundle {states symbols : ℕ} (M : Machine (states + 1) symbols) :
    BundledMachine symbols :=
  { states := states + 1
    neZeroStates := ⟨fun h => Nat.noConfusion h⟩
    toMachine := M }

/-- `M` halts when started in state `0` on the all-blank tape. -/
abbrev BundledMachine.Halts {symbols : ℕ} [NeZero symbols] (M : BundledMachine symbols) : Prop :=
  ConjectureMachines.Halts M.toMachine

export BundledMachine (Halts)

/-- info: 'ConjectureMachines.BundledMachine.Halts' does not depend on any axioms -/
#guard_msgs in
#print axioms ConjectureMachines.BundledMachine.Halts

namespace Machines
/-- Rows of `goldbach25`. -/ def goldbach25Rows : List (List (Option (Fin 2 × Dir × Fin 25))) :=
  load_machine_rows% "baselines/tables/goldbach_25.txt"
/-- 25-state Goldbach baseline. -/ def goldbach25 : Machine 25 2 := Machine.ofRows goldbach25Rows
/-- Rows of `goldbach21`. -/ def goldbach21Rows : List (List (Option (Fin 2 × Dir × Fin 21))) :=
  load_machine_rows% "artifacts/goldbach_21/machine.txt"
/-- 21-state Goldbach candidate. -/ def goldbach21 : Machine 21 2 := Machine.ofRows goldbach21Rows
/-- Rows of `goldbach19`. -/ def goldbach19Rows : List (List (Option (Fin 2 × Dir × Fin 19))) :=
  load_machine_rows% "artifacts/goldbach_19/machine.txt"
/-- 19-state Goldbach candidate. -/ def goldbach19 : Machine 19 2 := Machine.ofRows goldbach19Rows
/-- Rows of `zf432`. -/ def zf432Rows : List (List (Option (Fin 2 × Dir × Fin 432))) :=
  load_machine_rows% "baselines/tables/zf_432.txt"
/-- 432-state ZF baseline. -/ def zf432 : Machine 432 2 := Machine.ofRows zf432Rows
/-- Rows of `zf393`. -/ def zf393Rows : List (List (Option (Fin 2 × Dir × Fin 393))) :=
  load_machine_rows% "baselines/tables/zf_393.txt"
/-- 393-state ZF machine. -/ def zf393 : Machine 393 2 := Machine.ofRows zf393Rows
/-- Rows of `zf380`. -/ def zf380Rows : List (List (Option (Fin 2 × Dir × Fin 380))) :=
  load_machine_rows% "artifacts/zf_380/machine.txt"
/-- 380-state ZF candidate. -/ def zf380 : Machine 380 2 := Machine.ofRows zf380Rows
/-- Rows of `riemann744`. -/ def riemann744Rows : List (List (Option (Fin 2 × Dir × Fin 744))) :=
  load_machine_rows% "baselines/tables/riemann_744.txt"
/-- 744-state RH baseline. -/ def riemann744 : Machine 744 2 := Machine.ofRows riemann744Rows
/-- Rows of `riemann120`. -/ def riemann120Rows : List (List (Option (Fin 2 × Dir × Fin 120))) :=
  load_machine_rows% "baselines/tables/riemann_120.txt"
/-- 120-state RH machine. -/ def riemann120 : Machine 120 2 := Machine.ofRows riemann120Rows
/-- Rows of `riemann104`. -/ def riemann104Rows : List (List (Option (Fin 2 × Dir × Fin 104))) :=
  load_machine_rows% "artifacts/riemann_104/machine.txt"
/-- 104-state RH candidate. -/ def riemann104 : Machine 104 2 := Machine.ofRows riemann104Rows
/-- Rows of `riemann95`. -/ def riemann95Rows : List (List (Option (Fin 2 × Dir × Fin 95))) :=
  load_machine_rows% "artifacts/riemann_95/machine.txt"
/-- 95-state RH candidate. -/ def riemann95 : Machine 95 2 := Machine.ofRows riemann95Rows
/-- Rows of `riemann80`. -/ def riemann80Rows : List (List (Option (Fin 2 × Dir × Fin 80))) :=
  load_machine_rows% "artifacts/riemann_80/machine.txt"
/-- 80-state RH candidate. -/ def riemann80 : Machine 80 2 := Machine.ofRows riemann80Rows
/-- Rows of `erdosTernary15`. -/
def erdosTernary15Rows : List (List (Option (Fin 2 × Dir × Fin 15))) :=
  load_machine_rows% "baselines/tables/erdos_ternary_15.txt"
/-- 15-state Erdős machine. -/
def erdosTernary15 : Machine 15 2 := Machine.ofRows erdosTernary15Rows
/-- Rows of `erdosTernary14`. -/
def erdosTernary14Rows : List (List (Option (Fin 2 × Dir × Fin 14))) :=
  load_machine_rows% "artifacts/erdos_ternary_14/machine.txt"
/-- 14-state Erdős candidate. -/
def erdosTernary14 : Machine 14 2 := Machine.ofRows erdosTernary14Rows
/-- Rows of `brocard27`. -/
def brocard27Rows : List (List (Option (Fin 2 × Dir × Fin 27))) :=
  load_machine_rows% "artifacts/brocard_27/machine.txt"
/-- 27-state Brocard machine. -/
def brocard27 : Machine 27 2 := Machine.ofRows brocard27Rows
/-- Rows of `brocard26`. -/
def brocard26Rows : List (List (Option (Fin 2 × Dir × Fin 26))) :=
  load_machine_rows% "artifacts/brocard_26/machine.txt"
/-- 26-state Brocard candidate. -/
def brocard26 : Machine 26 2 := Machine.ofRows brocard26Rows
/-- Rows of `brocard23`. -/
def brocard23Rows : List (List (Option (Fin 2 × Dir × Fin 23))) :=
  load_machine_rows% "artifacts/brocard_23/machine.txt"
/-- 23-state Brocard candidate. -/
def brocard23 : Machine 23 2 := Machine.ofRows brocard23Rows
/-- Rows of `brocard22`. -/
def brocard22Rows : List (List (Option (Fin 2 × Dir × Fin 22))) :=
  load_machine_rows% "artifacts/brocard_22/machine.txt"
/-- 22-state Brocard candidate. -/
def brocard22 : Machine 22 2 := Machine.ofRows brocard22Rows
/-- Rows of `weakCollatz75`. -/
def weakCollatz75Rows : List (List (Option (Fin 2 × Dir × Fin 75))) :=
  load_machine_rows% "artifacts/weak_collatz_75/machine.txt"
/-- 75-state Weak Collatz machine. -/
def weakCollatz75 : Machine 75 2 := Machine.ofRows weakCollatz75Rows
/-- Rows of `weakCollatz41`. -/
def weakCollatz41Rows : List (List (Option (Fin 2 × Dir × Fin 41))) :=
  load_machine_rows% "artifacts/weak_collatz_41/machine.txt"
/-- 41-state Weak Collatz candidate. -/
def weakCollatz41 : Machine 41 2 := Machine.ofRows weakCollatz41Rows
/-- Rows of `weakCollatz27`. -/
def weakCollatz27Rows : List (List (Option (Fin 2 × Dir × Fin 27))) :=
  load_machine_rows% "artifacts/weak_collatz_27/machine.txt"
/-- 27-state Weak Collatz candidate. -/
def weakCollatz27 : Machine 27 2 := Machine.ofRows weakCollatz27Rows
/-- Rows of `weakCollatz17`. -/
def weakCollatz17Rows : List (List (Option (Fin 2 × Dir × Fin 17))) :=
  load_machine_rows% "artifacts/weak_collatz_17/machine.txt"
/-- 17-state Weak Collatz candidate. -/
def weakCollatz17 : Machine 17 2 := Machine.ofRows weakCollatz17Rows
/-- Rows of `weakCollatz16`. -/
def weakCollatz16Rows : List (List (Option (Fin 2 × Dir × Fin 16))) :=
  load_machine_rows% "artifacts/weak_collatz_16/machine.txt"
/-- 16-state Weak Collatz candidate. -/
def weakCollatz16 : Machine 16 2 := Machine.ofRows weakCollatz16Rows
/-- Rows of `weakCollatz15`. -/
def weakCollatz15Rows : List (List (Option (Fin 2 × Dir × Fin 15))) :=
  load_machine_rows% "artifacts/weak_collatz_15/machine.txt"
/-- 15-state Weak Collatz candidate. -/
def weakCollatz15 : Machine 15 2 := Machine.ofRows weakCollatz15Rows
/-- Rows of `weakCollatz13`. -/
def weakCollatz13Rows : List (List (Option (Fin 2 × Dir × Fin 13))) :=
  load_machine_rows% "artifacts/weak_collatz_13/machine.txt"
/-- 13-state Weak Collatz candidate. -/
def weakCollatz13 : Machine 13 2 := Machine.ofRows weakCollatz13Rows
/-- Rows of `legendre21`. -/
def legendre21Rows : List (List (Option (Fin 2 × Dir × Fin 21))) :=
  load_machine_rows% "artifacts/legendre_21/machine.txt"
/-- 21-state Legendre machine. -/
def legendre21 : Machine 21 2 := Machine.ofRows legendre21Rows
/-- Rows of `kurepa19`. -/
def kurepa19Rows : List (List (Option (Fin 2 × Dir × Fin 19))) :=
  load_machine_rows% "artifacts/kurepa_19/machine.txt"
/-- 19-state Kurepa machine. -/
def kurepa19 : Machine 19 2 := Machine.ofRows kurepa19Rows
/-- Rows of `kurepa18`. -/
def kurepa18Rows : List (List (Option (Fin 2 × Dir × Fin 18))) :=
  load_machine_rows% "artifacts/kurepa_18/machine.txt"
/-- 18-state Kurepa candidate machine. -/
def kurepa18 : Machine 18 2 := Machine.ofRows kurepa18Rows
/-- Rows of `oppermann22`. -/
def oppermann22Rows : List (List (Option (Fin 2 × Dir × Fin 22))) :=
  load_machine_rows% "artifacts/oppermann_22/machine.txt"
/-- 22-state Oppermann machine. -/
def oppermann22 : Machine 22 2 := Machine.ofRows oppermann22Rows
/-- Rows of `lemoine25`. -/
def lemoine25Rows : List (List (Option (Fin 2 × Dir × Fin 25))) :=
  load_machine_rows% "artifacts/lemoine_25/machine.txt"
/-- 25-state Lemoine machine. -/
def lemoine25 : Machine 25 2 := Machine.ofRows lemoine25Rows
/-- Rows of `lemoine24`. -/
def lemoine24Rows : List (List (Option (Fin 2 × Dir × Fin 24))) :=
  load_machine_rows% "artifacts/lemoine_24/machine.txt"
/-- 24-state Lemoine machine. -/
def lemoine24 : Machine 24 2 := Machine.ofRows lemoine24Rows
/-- Rows of `catalanMersenne18`. -/
def catalanMersenne18Rows : List (List (Option (Fin 2 × Dir × Fin 18))) :=
  load_machine_rows% "artifacts/catalan_mersenne_18/machine.txt"
/-- 18-state Catalan–Mersenne machine. -/
def catalanMersenne18 : Machine 18 2 := Machine.ofRows catalanMersenne18Rows
/-- Rows of `catalanMersenne16`. -/
def catalanMersenne16Rows : List (List (Option (Fin 2 × Dir × Fin 16))) :=
  load_machine_rows% "artifacts/catalan_mersenne_16/machine.txt"
/-- 16-state Catalan–Mersenne candidate machine. -/
def catalanMersenne16 : Machine 16 2 := Machine.ofRows catalanMersenne16Rows
/-- Rows of `zf173`. -/
def zf173Rows : List (List (Option (Fin 2 × Dir × Fin 173))) :=
  load_machine_rows% "third_party/jamesyc_busybeaver/machine.txt"
/-- 173-state ZF candidate. -/
def zf173 : Machine 173 2 := Machine.ofRows zf173Rows
/-- Rows of `zf157`. -/
def zf157Rows : List (List (Option (Fin 2 × Dir × Fin 157))) :=
  load_machine_rows% "third_party/jamesyc_busybeaver/zf_157/machine.txt"
/-- 157-state ZF candidate. -/
def zf157 : Machine 157 2 := Machine.ofRows zf157Rows
/-- Rows of `legendre20`. -/
def legendre20Rows : List (List (Option (Fin 2 × Dir × Fin 20))) :=
  load_machine_rows% "artifacts/legendre_20/machine.txt"
/-- 20-state Legendre machine. -/
def legendre20 : Machine 20 2 := Machine.ofRows legendre20Rows
/-- Rows of `oppermann21`. -/
def oppermann21Rows : List (List (Option (Fin 2 × Dir × Fin 21))) :=
  load_machine_rows% "artifacts/oppermann_21/machine.txt"
/-- 21-state Oppermann machine. -/
def oppermann21 : Machine 21 2 := Machine.ofRows oppermann21Rows
/-- Rows of `oddPerfect24`. -/
def oddPerfect24Rows : List (List (Option (Fin 2 × Dir × Fin 24))) :=
  load_machine_rows% "artifacts/odd_perfect_24/machine.txt"
/-- 24-state odd perfect number machine. -/
def oddPerfect24 : Machine 24 2 := Machine.ofRows oddPerfect24Rows
end Machines

/-- **Goldbach's Conjecture**: every even integer greater than 2 is the sum of two primes. -/
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

/-- Unreduced harmonic numerator `harmNum n = n! * H_n` computed by `riemann.nql`. -/
def harmNum : ℕ → ℕ | 0 => 0 | n + 1 => harmNum n * (n + 1) + n.factorial

/-- Elementary harmonic/LCM counterexample inequality tested at stage `x` by `riemann.nql`. -/
def MatiyasevichRiemannCounterexample (x : ℕ) : Prop :=
  253 < x ∧
  let lcm := (Finset.Icc 1 x).lcm id
  let a := (harmNum lcm - lcm.factorial * x) ^ 2
  let b := lcm.factorial ^ 2
  let c := harmNum x ^ 4 * x
  let d := x.factorial ^ 4
  b * c < a * d

/-- Cantor pairing function `x + (x + y) * (x + y + 1) / 2`. -/
def cantorPair (x y : ℕ) : ℕ := x + (x + y) * (x + y + 1) / 2
/-- Gödel number of $v_x = v_y$. -/ def zfEq (x y : ℕ) : ℕ := cantorPair (cantorPair x y) 0
/-- Gödel number of $v_x \in v_y$. -/ def zfMem (x y : ℕ) : ℕ := cantorPair (cantorPair x y) 1
/-- Gödel number of $\varphi \to \psi$. -/ def zfImp (φ ψ : ℕ) : ℕ := cantorPair (cantorPair φ ψ) 2
/-- Gödel number of $\neg \varphi$. -/ def zfNot (φ : ℕ) : ℕ := cantorPair φ 3
/-- Gödel number of $\forall v_x\, \varphi$. -/ def zfAll (x φ : ℕ) : ℕ :=
  cantorPair (cantorPair x φ) 4
/-- Gödel number of $\exists v_x\, \varphi$. -/ def zfEx (x φ : ℕ) : ℕ := zfNot (zfAll x (zfNot φ))
/-- Gödel number of $\varphi \land \psi$. -/ def zfAnd (φ ψ : ℕ) : ℕ := zfNot (zfImp φ (zfNot ψ))

/-- Well-formed formulas of first-order set theory with variables indexed by `ℕ`. -/
inductive ZFFormula : Type where
  | eq (x y : ℕ) : ZFFormula | mem (x y : ℕ) : ZFFormula | imp (φ ψ : ZFFormula) : ZFFormula
  | not (φ : ZFFormula) : ZFFormula | all (x : ℕ) (φ : ZFFormula) : ZFFormula
  deriving DecidableEq, Repr

/-- Gödel number of a `ZFFormula`. -/
def ZFFormula.code : ZFFormula → ℕ
  | .eq x y => zfEq x y | .mem x y => zfMem x y | .imp φ ψ => zfImp φ.code ψ.code
  | .not φ => zfNot φ.code | .all x φ => zfAll x φ.code

/-- Tarski satisfaction of a `ZFFormula` in `ZFSet.{u}` under assignment `v`. -/
def ZFFormula.Holds (v : ℕ → ZFSet.{u}) : ZFFormula → Prop
  | .eq x y => v x = v y | .mem x y => v x ∈ v y | .imp φ ψ => φ.Holds v → ψ.Holds v
  | .not φ => ¬ φ.Holds v | .all x φ => ∀ s : ZFSet.{u}, φ.Holds (Function.update v x s)

/-- Axiom `B1`. -/ def axB1 (φ ψ χ : ℕ) : ℕ := zfImp (zfImp φ ψ) (zfImp (zfImp ψ χ) (zfImp φ χ))
/-- Axiom `B2`. -/ def axB2 (φ : ℕ) : ℕ := zfImp (zfImp (zfNot φ) φ) φ
/-- Axiom `B3`. -/ def axB3 (φ ψ : ℕ) : ℕ := zfImp φ (zfImp (zfNot φ) ψ)
/-- Axiom `B4`. -/ def axB4 (x φ ψ : ℕ) : ℕ :=
  zfImp (zfAll x (zfImp φ ψ)) (zfImp (zfAll x φ) (zfAll x ψ))
/-- Axiom `B6a`. -/ def axB6a (x y z : ℕ) : ℕ :=
  zfAnd (zfImp (zfEq x y) (zfAll z (zfEq x y))) (zfImp (zfMem x y) (zfAll z (zfMem x y)))
/-- Axiom `B6b`. -/ def axB6b (x y φ : ℕ) : ℕ := zfImp (zfAll x (zfAll y φ)) (zfAll y (zfAll x φ))
/-- Axiom `B6c`. -/ def axB6c (x φ : ℕ) : ℕ := zfImp (zfEx x (zfAll x φ)) φ
/-- Axiom `B7`. -/ def axB7 (x y : ℕ) : ℕ := zfEx x (zfEq x y)
/-- Axiom `B8a`. -/ def axB8a (x y z : ℕ) : ℕ := zfImp (zfEq x y) (zfImp (zfEq x z) (zfEq y z))
/-- Axiom `B8b`. -/ def axB8b (x y z : ℕ) : ℕ := zfImp (zfEq x y) (zfImp (zfMem x z) (zfMem y z))
/-- Axiom `B8c`. -/ def axB8c (x y z : ℕ) : ℕ := zfImp (zfEq x y) (zfImp (zfMem z x) (zfMem z y))
/-- Axiom `EXT`. -/ def axExt : ℕ :=
  zfImp (zfAll 2 (zfAnd (zfImp (zfMem 2 0) (zfMem 2 1)) (zfImp (zfMem 2 1) (zfMem 2 0)))) (zfEq 0 1)
/-- Helper for `axRep`. -/ def axRepRhs (φ : ℕ) : ℕ := zfEx 3 (zfAnd (zfMem 3 0) (zfAll 1 φ))
/-- Axiom scheme `REP`. -/ def axRep (φ : ℕ) : ℕ :=
  zfImp (zfAll 3 (zfEx 1 (zfAll 2 (zfImp (zfAll 1 φ) (zfEq 2 1)))))
    (zfEx 1 (zfAll 2 (zfAnd (zfImp (zfMem 2 1) (axRepRhs φ)) (zfImp (axRepRhs φ) (zfMem 2 1)))))
/-- Axiom `POW`. -/ def axPow : ℕ :=
  zfEx 1 (zfAll 2 (zfImp (zfAll 3 (zfImp (zfMem 3 2) (zfMem 3 0))) (zfMem 2 1)))
/-- Axiom `UNI`. -/ def axUni : ℕ :=
  zfEx 1 (zfAll 2 (zfImp (zfEx 3 (zfAnd (zfMem 2 3) (zfMem 3 0))) (zfMem 2 1)))
/-- Helper formula used in `axInf`. -/ def axInfSingleton : ℕ :=
  zfAll 1 (zfAnd (zfImp (zfMem 1 2) (zfEq 1 0)) (zfImp (zfEq 1 0) (zfMem 1 2)))
/-- Axiom `INF`. -/ def axInf : ℕ :=
  zfEx 1
    (zfAnd (zfMem 0 1) (zfAll 0 (zfImp (zfMem 0 1) (zfEx 2 (zfAnd (zfMem 2 1) axInfSingleton)))))

/-- O'Rear's `zf2.nql` Hilbert system for Zermelo–Fraenkel set theory. -/
inductive ZFProvable : ℕ → Prop where
  | moot : ZFProvable (zfEq 0 0)
  | mp {φ ψ : ℕ} : ZFProvable φ → ZFProvable (zfImp φ ψ) → ZFProvable ψ
  | gen (x : ℕ) {φ : ℕ} : ZFProvable φ → ZFProvable (zfAll x φ)
  | b1 (φ ψ χ : ℕ) : ZFProvable (axB1 φ ψ χ) | b2 (φ : ℕ) : ZFProvable (axB2 φ)
  | b3 (φ ψ : ℕ) : ZFProvable (axB3 φ ψ) | b4 (x φ ψ : ℕ) : ZFProvable (axB4 x φ ψ)
  | b6a (x y z : ℕ) (hxz : x ≠ z) (hzy : z ≠ y) : ZFProvable (axB6a x y z)
  | b6b (x y φ : ℕ) : ZFProvable (axB6b x y φ) | b6c (x φ : ℕ) : ZFProvable (axB6c x φ)
  | b7 (x y : ℕ) : ZFProvable (axB7 x y) | b8a (x y z : ℕ) : ZFProvable (axB8a x y z)
  | b8b (x y z : ℕ) : ZFProvable (axB8b x y z) | b8c (x y z : ℕ) : ZFProvable (axB8c x y z)
  | ext : ZFProvable axExt | rep (φ : ℕ) : ZFProvable (axRep φ) | pow : ZFProvable axPow
  | uni : ZFProvable axUni | inf : ZFProvable axInf

/-- Inconsistency of `ZFProvable` ($v_0 \in v_0$). -/
def ZFInconsistent : Prop := ZFProvable (zfMem 0 0)

/-- Wade's `zf_432_wade.tm` Hilbert system for Zermelo–Fraenkel set theory. -/
inductive WadeZFProvable : ℕ → Prop where
  | moot : WadeZFProvable (zfEq 0 0)
  | mp {φ ψ : ℕ} : WadeZFProvable φ → WadeZFProvable (zfImp φ ψ) → WadeZFProvable ψ
  | gen (x : ℕ) {φ : ℕ} : WadeZFProvable φ → WadeZFProvable (zfAll x φ)
  | b1 (φ ψ χ : ℕ) : WadeZFProvable (axB1 φ ψ χ) | b2 (φ : ℕ) : WadeZFProvable (axB2 φ)
  | b3 (φ ψ : ℕ) : WadeZFProvable (axB3 φ ψ) | b4 (x φ ψ : ℕ) : WadeZFProvable (axB4 x φ ψ)
  | b6a_wade (x y z : ℕ) (hxz : x ≠ z) (hy : y ≠ 0) : WadeZFProvable (axB6a x y z)
  | b6b (x y φ : ℕ) : WadeZFProvable (axB6b x y φ) | b6c (x φ : ℕ) : WadeZFProvable (axB6c x φ)
  | b7 (x y : ℕ) : WadeZFProvable (axB7 x y) | b8a_zero (x y : ℕ) : WadeZFProvable (axB8a x y 0)
  | b8b (x y z : ℕ) : WadeZFProvable (axB8b x y z)
  | b8c_zero (x y : ℕ) : WadeZFProvable (axB8c x y 0)
  | ext : WadeZFProvable axExt | rep (φ : ℕ) : WadeZFProvable (axRep φ) | pow : WadeZFProvable axPow
  | uni : WadeZFProvable axUni | inf : WadeZFProvable axInf

/-- Inconsistency of `WadeZFProvable` ($v_0 \in v_0$). -/
def WadeZFInconsistent : Prop := WadeZFProvable (zfMem 0 0)

/-- First-order terms in the language of Peano Arithmetic
$\mathcal{L}_{\mathrm{PA}} = \{0, S, +, \times\}$. -/
inductive PATerm : Type where
  | var (x : ℕ) : PATerm
  | zero : PATerm
  | succ (t : PATerm) : PATerm
  | add (t₁ t₂ : PATerm) : PATerm
  | mul (t₁ t₂ : PATerm) : PATerm
  deriving DecidableEq, Repr

/-- Standard numeral $\overline{n}$ in $\mathcal{L}_{\mathrm{PA}}$. -/
def PATerm.ofNat : ℕ → PATerm
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

/-- Whether variable `x` occurs in a `PATerm`. -/
def PATerm.hasVar (x : ℕ) : PATerm → Bool
  | .var y => y == x
  | .zero => false
  | .succ t => t.hasVar x
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.hasVar x || t₂.hasVar x

/-- Smallest variable index strictly greater than every variable occurring in a `PATerm`. -/
def PATerm.freshVar : PATerm → ℕ
  | .var x => x + 1
  | .zero => 0
  | .succ t => t.freshVar
  | .add t₁ t₂ | .mul t₁ t₂ => max t₁.freshVar t₂.freshVar

/-- Substitute term `s` for variable `x` in a `PATerm`. -/
def PATerm.subst : PATerm → ℕ → PATerm → PATerm
  | .var y, x, s => if y == x then s else .var y
  | .zero, _, _ => .zero
  | .succ t, x, s => .succ (t.subst x s)
  | .add t₁ t₂, x, s => .add (t₁.subst x s) (t₂.subst x s)
  | .mul t₁ t₂, x, s => .mul (t₁.subst x s) (t₂.subst x s)

/-- Evaluate a `PATerm` in the standard model `ℕ` under assignment `v`. -/
def PATerm.eval (v : ℕ → ℕ) : PATerm → ℕ
  | .var x => v x
  | .zero => 0
  | .succ t => t.eval v + 1
  | .add t₁ t₂ => t₁.eval v + t₂.eval v
  | .mul t₁ t₂ => t₁.eval v * t₂.eval v

/-- First-order formulas of Peano Arithmetic with variables indexed by `ℕ`. -/
inductive PAFormula : Type where
  | bot : PAFormula
  | eq (t₁ t₂ : PATerm) : PAFormula
  | and (φ ψ : PAFormula) : PAFormula
  | or (φ ψ : PAFormula) : PAFormula
  | imp (φ ψ : PAFormula) : PAFormula
  | all (x : ℕ) (φ : PAFormula) : PAFormula
  | ex (x : ℕ) (φ : PAFormula) : PAFormula
  deriving DecidableEq, Repr

/-- Negation $\neg \varphi := \varphi \to \bot$. -/
abbrev PAFormula.not (φ : PAFormula) : PAFormula := .imp φ .bot

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
abbrev PAFormula.iff (φ ψ : PAFormula) : PAFormula := .and (.imp φ ψ) (.imp ψ φ)

/-- Inequality $s \neq t := \neg (s = t)$. -/
abbrev paNe (s t : PATerm) : PAFormula := .not (.eq s t)

/-- Non-strict inequality $a \le b := \exists k,\, a + k = b$ with a fresh witness variable `k`. -/
def paLe (a b : PATerm) : PAFormula :=
  let k := max a.freshVar b.freshVar
  .ex k (.eq (.add a (.var k)) b)

/-- Strict inequality $a < b := S(a) \le b$. -/
def paLt (a b : PATerm) : PAFormula :=
  paLe (.succ a) b

/-- Finite disjunction of a list of `PAFormula`s. -/
def paDisjList : List PAFormula → PAFormula
  | [] => .bot
  | [φ] => φ
  | φ :: rest => .or φ (paDisjList rest)

/-- Whether variable `x` occurs free in a `PAFormula`. -/
def PAFormula.hasFree (x : ℕ) : PAFormula → Bool
  | .bot => false
  | .eq t₁ t₂ => t₁.hasVar x || t₂.hasVar x
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasFree x || ψ.hasFree x
  | .all y φ | .ex y φ => !(y == x) && φ.hasFree x

/-- Whether term `s` is free for `x` in `φ` (no free occurrence of `x` lies under a binder
for any variable occurring in `s`). -/
def PAFormula.freeFor (x : ℕ) (s : PATerm) : PAFormula → Bool
  | .bot | .eq _ _ => true
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.freeFor x s && ψ.freeFor x s
  | .all y φ | .ex y φ => (y == x) || ((!φ.hasFree x || !s.hasVar y) && φ.freeFor x s)

/-- Substitute term `s` for free occurrences of variable `x` in `φ`. -/
def PAFormula.subst (x : ℕ) (s : PATerm) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.subst x s) (t₂.subst x s)
  | .and φ ψ => .and (φ.subst x s) (ψ.subst x s)
  | .or φ ψ => .or (φ.subst x s) (ψ.subst x s)
  | .imp φ ψ => .imp (φ.subst x s) (ψ.subst x s)
  | .all y φ => if y == x then .all y φ else .all y (φ.subst x s)
  | .ex y φ => if y == x then .ex y φ else .ex y (φ.subst x s)

/-- Standard Tarski satisfaction of a `PAFormula` in `ℕ` under variable assignment `v`. -/
def PAFormula.Holds (v : ℕ → ℕ) : PAFormula → Prop
  | .bot => False
  | .eq t₁ t₂ => t₁.eval v = t₂.eval v
  | .and φ ψ => φ.Holds v ∧ ψ.Holds v
  | .or φ ψ => φ.Holds v ∨ ψ.Holds v
  | .imp φ ψ => φ.Holds v → ψ.Holds v
  | .all x φ => ∀ a : ℕ, φ.Holds (Function.update v x a)
  | .ex x φ => ∃ a : ℕ, φ.Holds (Function.update v x a)

/-- Standard Hilbert proof system for first-order Peano Arithmetic ($\mathrm{PA}$), combining
classical first-order logic with equality, the six defining equations of $0, S, +, \times$, and the
full first-order induction schema. -/
inductive PAProvable : PAFormula → Prop where
  | mp {φ ψ : PAFormula} : PAProvable φ → PAProvable (.imp φ ψ) → PAProvable ψ
  | gen (x : ℕ) {φ : PAFormula} : PAProvable φ → PAProvable (.all x φ)
  | imp_k (φ ψ : PAFormula) : PAProvable (.imp φ (.imp ψ φ))
  | imp_s (φ ψ χ : PAFormula) :
      PAProvable (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : PAFormula) : PAProvable (.imp (.not (.not φ)) φ)
  | and_intro (φ ψ : PAFormula) : PAProvable (.imp φ (.imp ψ (.and φ ψ)))
  | and_left (φ ψ : PAFormula) : PAProvable (.imp (.and φ ψ) φ)
  | and_right (φ ψ : PAFormula) : PAProvable (.imp (.and φ ψ) ψ)
  | or_left (φ ψ : PAFormula) : PAProvable (.imp φ (.or φ ψ))
  | or_right (φ ψ : PAFormula) : PAProvable (.imp ψ (.or φ ψ))
  | or_elim (φ ψ χ : PAFormula) :
      PAProvable (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | all_imp (x : ℕ) (φ ψ : PAFormula) :
      PAProvable (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | all_vacuous (x : ℕ) (φ : PAFormula) (h : φ.hasFree x = false) :
      PAProvable (.imp φ (.all x φ))
  | all_elim (x : ℕ) (t : PATerm) (φ : PAFormula) (h : φ.freeFor x t = true) :
      PAProvable (.imp (.all x φ) (φ.subst x t))
  | ex_intro (x : ℕ) (t : PATerm) (φ : PAFormula) (h : φ.freeFor x t = true) :
      PAProvable (.imp (φ.subst x t) (.ex x φ))
  | ex_elim (x : ℕ) (φ ψ : PAFormula) (h : ψ.hasFree x = false) :
      PAProvable (.imp (.all x (.imp φ ψ)) (.imp (.ex x φ) ψ))
  | eq_refl (t : PATerm) : PAProvable (.eq t t)
  | eq_subst (x : ℕ) (s t : PATerm) (φ : PAFormula)
      (hs : φ.freeFor x s = true) (ht : φ.freeFor x t = true) :
      PAProvable (.imp (.eq s t) (.imp (φ.subst x s) (φ.subst x t)))
  | pa_zero_ne_succ : PAProvable (.not (.eq (.succ (.var 0)) .zero))
  | pa_succ_inj :
      PAProvable (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1)))
  | pa_add_zero : PAProvable (.eq (.add (.var 0) .zero) (.var 0))
  | pa_add_succ :
      PAProvable (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))
  | pa_mul_zero : PAProvable (.eq (.mul (.var 0) .zero) .zero)
  | pa_mul_succ :
      PAProvable (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))
  | pa_ind (x : ℕ) (φ : PAFormula) :
      PAProvable (.imp (φ.subst x .zero)
        (.imp (.all x (.imp φ (φ.subst x (.succ (.var x))))) (.all x φ)))

/-- Polynomial characterization $2 z = 2 x + (x + y)(x + y + 1)$ of `z = cantorPair x y`. -/
def paCantorPairEq (x y z : PATerm) : PAFormula :=
  let s := PATerm.add x y
  .eq (.mul (.ofNat 2) z) (.add (.mul (.ofNat 2) x) (.mul s (.succ s)))

/-- Gödel's $\beta$-function graph $\beta(c, d, i) = r$, defined by
$\exists q,\; c = q \cdot (1 + (i + 1) d) + r \land r < 1 + (i + 1) d$. -/
def paBetaEq (c d i r : PATerm) : PAFormula :=
  let m := PATerm.succ (.mul (.succ i) d)
  let q := max (max c.freshVar m.freshVar) r.freshVar
  .ex q (.and (.eq c (.add (.mul (.var q) m) r)) (paLt r m))

/-- Symbolic Cantor-pairing expression over variable indices and small natural constants,
used to arithmetize nested Cantor codes without expanding large numerals. -/
inductive PAZFTerm : Type where
  | var (x : ℕ) : PAZFTerm
  | const (n : ℕ) : PAZFTerm
  | pair (a b : PAZFTerm) : PAZFTerm
  deriving DecidableEq, Repr

/-- Number of fresh existential variables allocated when translating a `PAZFTerm`. -/
def PAZFTerm.numVars : PAZFTerm → ℕ
  | .var _ | .const _ => 0
  | .pair a b => 2 + a.numVars + b.numVars

/-- Translate `out = e` into a `PAFormula`, allocating fresh intermediate variables starting at
`base`. -/
def PAZFTerm.eqFormula : PAZFTerm → PATerm → ℕ → PAFormula
  | .var x, out, _ => .eq out (.var x)
  | .const n, out, _ => .eq out (.ofNat n)
  | .pair a b, out, base =>
    .ex base (.ex (base + 1)
      (.and (paCantorPairEq (.var base) (.var (base + 1)) out)
        (.and (a.eqFormula (.var base) (base + 2))
          (b.eqFormula (.var (base + 1)) (base + 2 + a.numVars)))))

/-- Symbolic Cantor code `(q, (h, (L, R)))` of a binary Turing machine configuration. -/
def pzPackCfg (q h : ℕ) (L R : PAZFTerm) : PAZFTerm :=
  .pair (.const q) (.pair (.const h) (.pair L R))

/-- Single-step relation of a 2-symbol Turing machine `M` between configuration codes `.var 4`
and `.var 5`. -/
def paStep {states : ℕ} (M : Machine states 2) : PAFormula :=
  paDisjList <| (List.finRange states).flatMap fun q =>
    (List.finRange 2).flatMap fun h =>
      match M.transition q h with
      | none => []
      | some (w, .right, q') =>
        [0, 1].map fun h' =>
          .ex 6 (.ex 7 (.ex 8 (.ex 9
            (.and ((pzPackCfg q.val h.val (.var 6) (.var 7)).eqFormula (.var 4) 10)
              (.and ((pzPackCfg q'.val h' (.var 8) (.var 9)).eqFormula (.var 5) 10)
                (.and (.eq (.var 8) (.add (.mul (.ofNat 2) (.var 6)) (.ofNat w.val)))
                  (.eq (.var 7) (.add (.mul (.ofNat 2) (.var 9)) (.ofNat h')))))))))
      | some (w, .left, q') =>
        [0, 1].map fun h' =>
          .ex 6 (.ex 7 (.ex 8 (.ex 9
            (.and ((pzPackCfg q.val h.val (.var 6) (.var 7)).eqFormula (.var 4) 10)
              (.and ((pzPackCfg q'.val h' (.var 8) (.var 9)).eqFormula (.var 5) 10)
                (.and (.eq (.var 6) (.add (.mul (.ofNat 2) (.var 8)) (.ofNat h')))
                  (.eq (.var 9) (.add (.mul (.ofNat 2) (.var 7)) (.ofNat w.val)))))))))

/-- Undefined-transition (halted) predicate for a 2-symbol Turing machine `M` at configuration
code `.var 4`. -/
def paHalted {states : ℕ} (M : Machine states 2) : PAFormula :=
  paDisjList <| (List.finRange states).flatMap fun q =>
    (List.finRange 2).flatMap fun h =>
      match M.transition q h with
      | some _ => []
      | none => [.ex 6 (.ex 7 ((pzPackCfg q.val h.val (.var 6) (.var 7)).eqFormula (.var 4) 10))]

/-- Closed $\Sigma_1^0$ $\mathcal{L}_{\mathrm{PA}}$-sentence asserting that the 2-symbol Turing
machine `M` halts when started in state `0` on the all-blank tape (encoded by `0`). -/
def paHalts {states : ℕ} (M : Machine states 2) : PAFormula :=
  .ex 0 (.ex 1 (.ex 2
    (.and (paBetaEq (.var 1) (.var 2) .zero .zero)
      (.and
        (.all 3 (.imp (paLt (.var 3) (.var 0))
          (.ex 4 (.ex 5
            (.and (paBetaEq (.var 1) (.var 2) (.var 3) (.var 4))
              (.and (paBetaEq (.var 1) (.var 2) (.succ (.var 3)) (.var 5))
                (paStep M)))))))
        (.ex 4
          (.and (paBetaEq (.var 1) (.var 2) (.var 0) (.var 4))
            (paHalted M)))))))

/-- Symbolic `PAZFTerm` constructors mirroring `zfEq..axInf`. -/
def pzEq (x y : PAZFTerm) : PAZFTerm := .pair (.pair x y) (.const 0)
/-- Symbolic `PAZFTerm` for `zfMem`. -/
def pzMem (x y : PAZFTerm) : PAZFTerm := .pair (.pair x y) (.const 1)
/-- Symbolic `PAZFTerm` for `zfImp`. -/
def pzImp (φ ψ : PAZFTerm) : PAZFTerm := .pair (.pair φ ψ) (.const 2)
/-- Symbolic `PAZFTerm` for `zfNot`. -/
def pzNot (φ : PAZFTerm) : PAZFTerm := .pair φ (.const 3)
/-- Symbolic `PAZFTerm` for `zfAll`. -/
def pzAll (x φ : PAZFTerm) : PAZFTerm := .pair (.pair x φ) (.const 4)
/-- Symbolic `PAZFTerm` for `zfEx`. -/
def pzEx (x φ : PAZFTerm) : PAZFTerm := pzNot (pzAll x (pzNot φ))
/-- Symbolic `PAZFTerm` for `zfAnd`. -/
def pzAnd (φ ψ : PAZFTerm) : PAZFTerm := pzNot (pzImp φ (pzNot ψ))
/-- Symbolic `PAZFTerm` for `axB1`. -/
def pzB1 (φ ψ χ : PAZFTerm) : PAZFTerm := pzImp (pzImp φ ψ) (pzImp (pzImp ψ χ) (pzImp φ χ))
/-- Symbolic `PAZFTerm` for `axB2`. -/
def pzB2 (φ : PAZFTerm) : PAZFTerm := pzImp (pzImp (pzNot φ) φ) φ
/-- Symbolic `PAZFTerm` for `axB3`. -/
def pzB3 (φ ψ : PAZFTerm) : PAZFTerm := pzImp φ (pzImp (pzNot φ) ψ)
/-- Symbolic `PAZFTerm` for `axB4`. -/
def pzB4 (x φ ψ : PAZFTerm) : PAZFTerm :=
  pzImp (pzAll x (pzImp φ ψ)) (pzImp (pzAll x φ) (pzAll x ψ))
/-- Symbolic `PAZFTerm` for `axB6a`. -/
def pzB6a (x y z : PAZFTerm) : PAZFTerm :=
  pzAnd (pzImp (pzEq x y) (pzAll z (pzEq x y))) (pzImp (pzMem x y) (pzAll z (pzMem x y)))
/-- Symbolic `PAZFTerm` for `axB6b`. -/
def pzB6b (x y φ : PAZFTerm) : PAZFTerm := pzImp (pzAll x (pzAll y φ)) (pzAll y (pzAll x φ))
/-- Symbolic `PAZFTerm` for `axB6c`. -/
def pzB6c (x φ : PAZFTerm) : PAZFTerm := pzImp (pzEx x (pzAll x φ)) φ
/-- Symbolic `PAZFTerm` for `axB7`. -/
def pzB7 (x y : PAZFTerm) : PAZFTerm := pzEx x (pzEq x y)
/-- Symbolic `PAZFTerm` for `axB8a`. -/
def pzB8a (x y z : PAZFTerm) : PAZFTerm := pzImp (pzEq x y) (pzImp (pzEq x z) (pzEq y z))
/-- Symbolic `PAZFTerm` for `axB8b`. -/
def pzB8b (x y z : PAZFTerm) : PAZFTerm := pzImp (pzEq x y) (pzImp (pzMem x z) (pzMem y z))
/-- Symbolic `PAZFTerm` for `axB8c`. -/
def pzB8c (x y z : PAZFTerm) : PAZFTerm := pzImp (pzEq x y) (pzImp (pzMem z x) (pzMem z y))
/-- Symbolic `PAZFTerm` for `axExt`. -/
def pzExt : PAZFTerm :=
  pzImp
    (pzAll (.const 2)
      (pzAnd (pzImp (pzMem (.const 2) (.const 0)) (pzMem (.const 2) (.const 1)))
        (pzImp (pzMem (.const 2) (.const 1)) (pzMem (.const 2) (.const 0)))))
    (pzEq (.const 0) (.const 1))
/-- Symbolic `PAZFTerm` for `axRepRhs`. -/
def pzRepRhs (φ : PAZFTerm) : PAZFTerm :=
  pzEx (.const 3) (pzAnd (pzMem (.const 3) (.const 0)) (pzAll (.const 1) φ))
/-- Symbolic `PAZFTerm` for `axRep`. -/
def pzRep (φ : PAZFTerm) : PAZFTerm :=
  pzImp
    (pzAll (.const 3)
      (pzEx (.const 1)
        (pzAll (.const 2) (pzImp (pzAll (.const 1) φ) (pzEq (.const 2) (.const 1))))))
    (pzEx (.const 1)
      (pzAll (.const 2)
        (pzAnd (pzImp (pzMem (.const 2) (.const 1)) (pzRepRhs φ))
          (pzImp (pzRepRhs φ) (pzMem (.const 2) (.const 1))))))
/-- Symbolic `PAZFTerm` for `axPow`. -/
def pzPow : PAZFTerm :=
  pzEx (.const 1)
    (pzAll (.const 2)
      (pzImp (pzAll (.const 3) (pzImp (pzMem (.const 3) (.const 2)) (pzMem (.const 3) (.const 0))))
        (pzMem (.const 2) (.const 1))))
/-- Symbolic `PAZFTerm` for `axUni`. -/
def pzUni : PAZFTerm :=
  pzEx (.const 1)
    (pzAll (.const 2)
      (pzImp (pzEx (.const 3) (pzAnd (pzMem (.const 2) (.const 3)) (pzMem (.const 3) (.const 0))))
        (pzMem (.const 2) (.const 1))))
/-- Symbolic `PAZFTerm` for `axInfSingleton`. -/
def pzInfSingleton : PAZFTerm :=
  pzAll (.const 1)
    (pzAnd (pzImp (pzMem (.const 1) (.const 2)) (pzEq (.const 1) (.const 0)))
      (pzImp (pzEq (.const 1) (.const 0)) (pzMem (.const 1) (.const 2))))
/-- Symbolic `PAZFTerm` for `axInf`. -/
def pzInf : PAZFTerm :=
  pzEx (.const 1)
    (pzAnd (pzMem (.const 0) (.const 1))
      (pzAll (.const 0)
        (pzImp (pzMem (.const 0) (.const 1))
          (pzEx (.const 2) (pzAnd (pzMem (.const 2) (.const 1)) pzInfSingleton)))))

/-- Validity of step `i = .var 3` (with formula code `w = .var 4`) in a $\beta$-coded `ZFProvable`
derivation `(c = .var 1, d = .var 2)`. -/
def paIsZFStep : PAFormula :=
  paDisjList
    [ (pzEq (.const 0) (.const 0)).eqFormula (.var 4) 10
    , .ex 5 (.ex 6 (.ex 8 (.ex 9
        (.and (paLt (.var 8) (.var 3))
          (.and (paLt (.var 9) (.var 3))
            (.and (paBetaEq (.var 1) (.var 2) (.var 8) (.var 5))
              (.and (paBetaEq (.var 1) (.var 2) (.var 9) (.var 6))
                ((pzImp (.var 5) (.var 4)).eqFormula (.var 6) 10))))))))
    , .ex 5 (.ex 6 (.ex 8
        (.and (paLt (.var 8) (.var 3))
          (.and (paBetaEq (.var 1) (.var 2) (.var 8) (.var 6))
            ((pzAll (.var 5) (.var 6)).eqFormula (.var 4) 10)))))
    , .ex 5 (.ex 6 (.ex 7 ((pzB1 (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 ((pzB2 (.var 5)).eqFormula (.var 4) 10)
    , .ex 5 (.ex 6 ((pzB3 (.var 5) (.var 6)).eqFormula (.var 4) 10))
    , .ex 5 (.ex 6 (.ex 7 ((pzB4 (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 (.ex 7
        (.and (paNe (.var 5) (.var 7))
          (.and (paNe (.var 7) (.var 6))
            ((pzB6a (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))))
    , .ex 5 (.ex 6 (.ex 7 ((pzB6b (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 ((pzB6c (.var 5) (.var 6)).eqFormula (.var 4) 10))
    , .ex 5 (.ex 6 ((pzB7 (.var 5) (.var 6)).eqFormula (.var 4) 10))
    , .ex 5 (.ex 6 (.ex 7 ((pzB8a (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 (.ex 7 ((pzB8b (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 (.ex 7 ((pzB8c (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , pzExt.eqFormula (.var 4) 10
    , .ex 5 ((pzRep (.var 5)).eqFormula (.var 4) 10)
    , pzPow.eqFormula (.var 4) 10
    , pzUni.eqFormula (.var 4) 10
    , pzInf.eqFormula (.var 4) 10 ]

/-- Closed $\Sigma_1^0$ $\mathcal{L}_{\mathrm{PA}}$-sentence asserting `ZFInconsistent`
($\mathrm{ZF} \vdash v_0 \in v_0$). -/
def paZFInconsistent : PAFormula :=
  .ex 0 (.ex 1 (.ex 2
    (.and
      (.all 3 (.imp (paLe (.var 3) (.var 0))
        (.ex 4 (.and (paBetaEq (.var 1) (.var 2) (.var 3) (.var 4)) paIsZFStep))))
      (.ex 4
        (.and (paBetaEq (.var 1) (.var 2) (.var 0) (.var 4))
          ((pzMem (.const 0) (.const 0)).eqFormula (.var 4) 10))))))

/-- **Erdős's ternary conjecture** (Erdős 1979): for every `n > 8`, the base-3
expansion of `2 ^ n` contains the digit `2`. This is `Arxiv.«2107.12475».CollatzLike` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2107.12475/CollatzLike.lean),
and it implies Erdős Problem 406
([`ErdosProblems/406.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/406.lean)). -/
def ErdosTernaryConjecture : Prop :=
  ∀ n : ℕ, 8 < n → 2 ∈ Nat.digits 3 (2 ^ n)

/-- **Brocard's problem** (Brocard 1876, 1885; Ramanujan 1913): `n! + 1` is a perfect square
only for `n = 4, 5, 7` (`5 ^ 2`, `11 ^ 2`, `71 ^ 2`). Erdős conjectured that there are no other
solutions; none exist for `n ≤ 10 ^ 12` (Matson 2017). -/
def BrocardConjecture : Prop :=
  ∀ n : ℕ, 7 < n → ¬ IsSquare (n.factorial + 1)

/-- **Legendre's conjecture** (one of Landau's four problems, 1912): for every `n ≥ 1` there is
a prime `p` with `n ^ 2 < p < (n + 1) ^ 2`. -/
def LegendreConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The left factorial `!n = 0! + 1! + ⋯ + (n - 1)!`. -/
def leftFactorial : ℕ → ℕ
  | 0 => 0
  | n + 1 => leftFactorial n + n.factorial

/-- **Kurepa's left factorial conjecture** (Đuro Kurepa, 1971): for every `n > 2`, the left
factorial `!n = 0! + 1! + ⋯ + (n - 1)!` is not divisible by `n`. Kurepa stated it as
`gcd (!n, n!) = 2` for `n ≥ 2`; both forms are equivalent to: no odd prime `p` divides `!p`. -/
def KurepaConjecture : Prop :=
  ∀ n : ℕ, 2 < n → ¬ n ∣ leftFactorial n

/-- **Oppermann's conjecture** (Ludvig Oppermann, 1877): for every `n ≥ 2` there is a prime `p`
with `n ^ 2 - n < p < n ^ 2` and a prime `p` with `n ^ 2 < p < n ^ 2 + n`. -/
def OppermannConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ p : ℕ, p.Prime ∧ n ^ 2 - n < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n ^ 2 + n)

/-- **Lemoine's conjecture** (Emile Lemoine, 1895): every odd integer `n ≥ 7` can be written
as `p + 2 * q` with `p` and `q` prime. -/
def LemoineConjecture : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 2 * q

/-- The Catalan–Mersenne sequence `c 0 = 2`, `c (n + 1) = 2 ^ (c n) - 1`. -/
def catalanMersenne : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ catalanMersenne n - 1

/-- **Catalan–Mersenne conjecture** (Eugène Catalan, 1876): every term of the Catalan–Mersenne
sequence `c 0 = 2`, `c (n + 1) = 2 ^ (c n) - 1` is prime (`2, 3, 7, 127, 2 ^ 127 - 1, …`).
Whether `c 5 = 2 ^ (2 ^ 127 - 1) - 1` is prime is open. -/
def CatalanMersenneConjecture : Prop :=
  ∀ n : ℕ, (catalanMersenne n).Prime

/-- The sum of the divisors `d` of `n` with `d < m`, by recursion on `m` (the term `d = 0` adds
`0`). `divisorSumBelow n n` is the sum of the proper divisors of `n`; unlike Mathlib's
`Nat.properDivisors`, this definition does not depend on `Classical.choice`. -/
def divisorSumBelow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => divisorSumBelow n m + if m ∣ n then m else 0

/-- **Odd perfect number conjecture**: every perfect number is even, i.e. there is no odd `n`
whose proper divisors add up to `n` (`Nat.Perfect`). -/
def OddPerfectConjecture : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Even n

/-- **Shortcut Collatz / Terras map** (Terras 1976): `n / 2` for even `n` and `(3 * n + 1) / 2`
for odd `n`. -/
def terras (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- **Weak Collatz Conjecture** (Steiner 1977; Böhm & Sontacchi 1978; Eliahou 1993; Tao 2019;
`ccchallenge.org`): the shortcut Collatz map `terras` admits no positive integer cycle outside the
trivial cycle `{1, 2}` (`1 ↦ 2 ↦ 1`). -/
def WeakCollatzConjecture : Prop :=
  ∀ x k : ℕ, 1 ≤ x → 1 ≤ k → terras^[k] x = x → x = 1 ∨ x = 2

/-- Length-`n` parity word of `terras` starting from `x`. -/
def terrasParityWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (x % 2) :: terrasParityWord n (terras x)

/-- Böhm–Sontacchi (1978) Diophantine cycle numerator `g(v)` for a parity word `v ∈ {0, 1}^*`:
satisfies `2 ^ n * terras^[n] x = 3 ^ v.sum * x + collatzCycleNum v` along
`v = terrasParityWord n x`. -/
def collatzCycleNum : List ℕ → ℕ
  | [] => 0
  | b :: rest =>
    if b = 0 then 2 * collatzCycleNum rest
    else 3 ^ rest.sum + 2 * collatzCycleNum rest

namespace Goldbach21
/-- 25-state Goldbach reference machine (`goldbach_25`, Yao & Leng 2024). -/
abbrev reference : BundledMachine 2 := Machines.goldbach25.bundle
/-- 21-state Goldbach candidate machine (`goldbach_21`). -/
abbrev candidate : BundledMachine 2 := Machines.goldbach21.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_reference_iff_not_goldbach : Halts reference ↔ ¬ GoldbachConjecture := by sorry
theorem halts_candidate_iff_not_goldbach : Halts candidate ↔ ¬ GoldbachConjecture := by sorry
end Semantics
end Goldbach21

namespace Goldbach19
/-- 21-state Goldbach reference machine (`goldbach_21`). -/
abbrev reference : BundledMachine 2 := Machines.goldbach21.bundle
/-- 19-state Goldbach candidate machine (`goldbach_19`). -/
abbrev candidate : BundledMachine 2 := Machines.goldbach19.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_not_goldbach : Halts candidate ↔ ¬ GoldbachConjecture := by sorry
end Semantics
end Goldbach19

namespace Zf393
/-- 393-state ZF consistency machine (`zf_393`, Wade 2026). -/
abbrev zf393 : Machine 393 2 := Machines.zf393
theorem halts_zf393_iff_zfInconsistent : ConjectureMachines.Halts zf393 ↔ ZFInconsistent := by
  sorry
theorem not_halts_zf393 : ¬ ConjectureMachines.Halts zf393 := by sorry
end Zf393

namespace Zf380
/-- 393-state ZF consistency reference machine (`zf_393`, Wade 2026). -/
abbrev reference : BundledMachine 2 := Machines.zf393.bundle
/-- 380-state ZF consistency candidate machine (`zf_380`). -/
abbrev candidate : BundledMachine 2 := Machines.zf380.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent := by sorry
theorem not_halts_candidate : ¬ Halts candidate := by sorry
end Semantics
end Zf380

namespace Zf173
/-- 380-state ZF consistency reference machine (`zf_380`). -/
abbrev reference : BundledMachine 2 := Machines.zf380.bundle
/-- 173-state ZF consistency candidate machine (`zf_173`). -/
abbrev candidate : BundledMachine 2 := Machines.zf173.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent := by sorry
theorem not_halts_candidate : ¬ Halts candidate := by sorry
end Semantics
end Zf173

namespace Zf157
/-- 173-state ZF consistency reference machine (`zf_173`). -/
abbrev reference : BundledMachine 2 := Machines.zf173.bundle
/-- 157-state ZF consistency candidate machine (`zf_157`). -/
abbrev candidate : BundledMachine 2 := Machines.zf157.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent := by sorry
theorem not_halts_candidate : ¬ Halts candidate := by sorry
end Semantics
end Zf157

namespace Semantics.Zf
theorem zfProvable_sound_zfSet (φ : ZFFormula) (h : ZFProvable φ.code)
    (v : ℕ → ZFSet.{0}) : φ.Holds v := by sorry
theorem not_zfInconsistent : ¬ ZFInconsistent := by sorry
theorem halts_zf432_iff_wadeZFInconsistent :
    ConjectureMachines.Halts Machines.zf432 ↔ WadeZFInconsistent := by sorry
end Semantics.Zf

namespace Semantics.PA
theorem not_paProvable_false : ¬ PAProvable .bot := by sorry
theorem paHalts_holds_iff_halts {states : ℕ} [NeZero states] (M : Machine states 2)
    (v : ℕ → ℕ) : (paHalts M).Holds v ↔ ConjectureMachines.Halts M := by sorry
theorem paZFInconsistent_holds_iff_zfInconsistent (v : ℕ → ℕ) :
    paZFInconsistent.Holds v ↔ ZFInconsistent := by sorry
theorem paProvable_sound_nat (φ : PAFormula) (h : PAProvable φ) (v : ℕ → ℕ) :
    φ.Holds v := by sorry
theorem paProvable_halts_zf380_iff_zf393 :
    PAProvable ((paHalts Machines.zf380).iff (paHalts Machines.zf393)) := by sorry
theorem paProvable_halts_zf393_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf393).iff paZFInconsistent) := by sorry
theorem paProvable_halts_zf380_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf380).iff paZFInconsistent) := by sorry
theorem paProvable_halts_zf173_iff_zf380 :
    PAProvable ((paHalts Machines.zf173).iff (paHalts Machines.zf380)) := by sorry
theorem paProvable_halts_zf173_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf173).iff paZFInconsistent) := by sorry
theorem paProvable_halts_zf157_iff_zf173 :
    PAProvable ((paHalts Machines.zf157).iff (paHalts Machines.zf173)) := by sorry
theorem paProvable_halts_zf157_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf157).iff paZFInconsistent) := by sorry
end Semantics.PA

namespace Semantics.Riemann
theorem halts_riemann744_iff_exists_counterexample :
    ConjectureMachines.Halts Machines.riemann744 ↔ ∃ x : ℕ, MatiyasevichRiemannCounterexample x :=
  by sorry
theorem halts_riemann744_iff_not_riemannHypothesis :
    ConjectureMachines.Halts Machines.riemann744 ↔ ¬ RiemannHypothesis := by sorry
end Semantics.Riemann

namespace Riemann120
/-- 120-state Riemann Hypothesis machine (`riemann_120`, Shunia 2026). -/
abbrev riemann120 : Machine 120 2 := Machines.riemann120
theorem halts_riemann120_iff_not_riemannHypothesis :
    ConjectureMachines.Halts riemann120 ↔ ¬ RiemannHypothesis := by sorry
end Riemann120

namespace Riemann104
/-- 120-state Riemann Hypothesis reference machine (`riemann_120`, Shunia 2026). -/
abbrev reference : BundledMachine 2 := Machines.riemann120.bundle
/-- 104-state Riemann Hypothesis candidate machine (`riemann_104`). -/
abbrev candidate : BundledMachine 2 := Machines.riemann104.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts candidate ↔ ¬ RiemannHypothesis := by sorry
end Semantics
end Riemann104

namespace Riemann95
/-- 104-state Riemann Hypothesis reference machine. -/
abbrev reference : BundledMachine 2 := Machines.riemann104.bundle
/-- 95-state Riemann Hypothesis candidate machine. -/
abbrev candidate : BundledMachine 2 := Machines.riemann95.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts candidate ↔ ¬ RiemannHypothesis := by sorry
end Semantics
end Riemann95

namespace Riemann80
/-- 95-state Riemann Hypothesis reference machine. -/
abbrev reference : BundledMachine 2 := Machines.riemann95.bundle
/-- 80-state Riemann Hypothesis candidate machine. -/
abbrev candidate : BundledMachine 2 := Machines.riemann80.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts candidate ↔ ¬ RiemannHypothesis := by sorry
end Semantics
end Riemann80

namespace ErdosTernary15
/-- 15-state Erdős ternary machine (`erdos_ternary_15`, Stérin & Woods 2021). -/
abbrev erdosTernary15 : Machine 15 2 := Machines.erdosTernary15
theorem halts_erdosTernary15_iff_exists_counterexample :
    ConjectureMachines.Halts erdosTernary15 ↔ ∃ n : ℕ, 8 < n ∧ 2 ∉ Nat.digits 3 (2 ^ n) := by sorry
theorem halts_erdosTernary15_iff_not_erdosTernary :
    ConjectureMachines.Halts erdosTernary15 ↔ ¬ ErdosTernaryConjecture := by sorry
end ErdosTernary15

namespace ErdosTernary14
/-- 15-state Erdős ternary reference machine (`erdos_ternary_15`, Stérin & Woods 2021). -/
abbrev reference : BundledMachine 2 := Machines.erdosTernary15.bundle
/-- 14-state Erdős ternary candidate machine (`erdos_ternary_14`, Stérin 2026). -/
abbrev candidate : BundledMachine 2 := Machines.erdosTernary14.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_not_erdosTernary :
    Halts candidate ↔ ¬ ErdosTernaryConjecture := by sorry
end Semantics
end ErdosTernary14

namespace Brocard27
/-- 27-state Brocard machine (`brocard_27`, Veljjanoski 2026). -/
abbrev brocard27 : Machine 27 2 := Machines.brocard27
theorem halts_brocard27_iff_exists_square :
    ConjectureMachines.Halts brocard27 ↔ ∃ n : ℕ, 7 < n ∧ IsSquare (n.factorial + 1) := by sorry
theorem halts_brocard27_iff_not_brocard :
    ConjectureMachines.Halts brocard27 ↔ ¬ BrocardConjecture := by sorry
end Brocard27

namespace Brocard26
/-- 27-state Brocard reference machine (`brocard_27`). -/
abbrev reference : BundledMachine 2 := Machines.brocard27.bundle
/-- 26-state Brocard candidate machine (`brocard_26`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard26.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_square :
    Halts candidate ↔ ∃ n : ℕ, 7 < n ∧ IsSquare (n.factorial + 1) := by sorry
theorem halts_candidate_iff_not_brocard :
    Halts candidate ↔ ¬ BrocardConjecture := by sorry
end Semantics
end Brocard26

namespace Brocard23
/-- 27-state Brocard reference machine (`brocard_27`). -/
abbrev reference : BundledMachine 2 := Machines.brocard27.bundle
/-- 23-state Brocard candidate machine (`brocard_23`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard23.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_square :
    Halts candidate ↔ ∃ n : ℕ, 7 < n ∧ IsSquare (n.factorial + 1) := by sorry
theorem halts_candidate_iff_not_brocard :
    Halts candidate ↔ ¬ BrocardConjecture := by sorry
end Semantics
end Brocard23

namespace Brocard22
/-- 23-state Brocard reference machine (`brocard_23`). -/
abbrev reference : BundledMachine 2 := Machines.brocard23.bundle
/-- 22-state Brocard candidate machine (`brocard_22`). -/
abbrev candidate : BundledMachine 2 := Machines.brocard22.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_square :
    Halts candidate ↔ ∃ n : ℕ, 7 < n ∧ IsSquare (n.factorial + 1) := by sorry
theorem halts_candidate_iff_not_brocard :
    Halts candidate ↔ ¬ BrocardConjecture := by sorry
end Semantics
end Brocard22

namespace WeakCollatz75
/-- 75-state Weak Collatz machine (`weak_collatz_75`), improving on the unverified 124-state
`bbchallenge` wiki machine. -/
abbrev weakCollatz75 : Machine 75 2 := Machines.weakCollatz75
theorem halts_weakCollatz75_iff_exists_cycle :
    ConjectureMachines.Halts weakCollatz75 ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_weakCollatz75_iff_bohmSontacchi :
    ConjectureMachines.Halts weakCollatz75 ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_weakCollatz75_iff_not_weakCollatz :
    ConjectureMachines.Halts weakCollatz75 ↔ ¬ WeakCollatzConjecture := by sorry
end WeakCollatz75

namespace WeakCollatz41
/-- 75-state Weak Collatz reference machine (`weak_collatz_75`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz75.bundle
/-- 41-state Weak Collatz candidate machine (`weak_collatz_41`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz41.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture := by sorry
end Semantics
end WeakCollatz41

namespace WeakCollatz27
/-- 41-state Weak Collatz reference machine (`weak_collatz_41`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz41.bundle
/-- 27-state Weak Collatz candidate machine (`weak_collatz_27`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz27.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture := by sorry
end Semantics
end WeakCollatz27

namespace WeakCollatz17
/-- 27-state Weak Collatz reference machine (`weak_collatz_27`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz27.bundle
/-- 17-state Weak Collatz candidate machine (`weak_collatz_17`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz17.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture := by sorry
end Semantics
end WeakCollatz17

namespace WeakCollatz16
/-- 17-state Weak Collatz reference machine (`weak_collatz_17`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz17.bundle
/-- 16-state Weak Collatz candidate machine (`weak_collatz_16`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz16.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture := by sorry
end Semantics
end WeakCollatz16

namespace WeakCollatz15
/-- 16-state Weak Collatz reference machine (`weak_collatz_16`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz16.bundle
/-- 15-state Weak Collatz candidate machine (`weak_collatz_15`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz15.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture := by sorry
end Semantics
end WeakCollatz15

namespace WeakCollatz13
/-- 15-state Weak Collatz reference machine (`weak_collatz_15`). -/
abbrev reference : BundledMachine 2 := Machines.weakCollatz15.bundle
/-- 13-state Weak Collatz candidate machine (`weak_collatz_13`). -/
abbrev candidate : BundledMachine 2 := Machines.weakCollatz13.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 := by sorry
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) := by sorry
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture := by sorry
end Semantics
end WeakCollatz13

namespace Legendre21
/-- 21-state Legendre machine (`legendre_21`, Veljjanoski 2026). -/
abbrev legendre21 : Machine 21 2 := Machines.legendre21
theorem halts_legendre21_iff_exists_gap :
    ConjectureMachines.Halts legendre21 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2) := by sorry
theorem halts_legendre21_iff_not_legendre :
    ConjectureMachines.Halts legendre21 ↔ ¬ LegendreConjecture := by sorry
end Legendre21

namespace Kurepa19
/-- 19-state Kurepa machine (`kurepa_19`, Veljjanoski 2026). -/
abbrev kurepa19 : Machine 19 2 := Machines.kurepa19
theorem halts_kurepa19_iff_exists_dvd :
    ConjectureMachines.Halts kurepa19 ↔ ∃ n : ℕ, 2 < n ∧ n ∣ leftFactorial n := by sorry
theorem halts_kurepa19_iff_not_kurepa :
    ConjectureMachines.Halts kurepa19 ↔ ¬ KurepaConjecture := by sorry
end Kurepa19

namespace Kurepa18
/-- 19-state Kurepa reference machine (`kurepa_19`). -/
abbrev reference : BundledMachine 2 := Machines.kurepa19.bundle
/-- 18-state Kurepa candidate machine (`kurepa_18`). -/
abbrev candidate : BundledMachine 2 := Machines.kurepa18.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_dvd :
    Halts candidate ↔ ∃ n : ℕ, 2 < n ∧ n ∣ leftFactorial n := by sorry
theorem halts_candidate_iff_not_kurepa :
    Halts candidate ↔ ¬ KurepaConjecture := by sorry
end Semantics
end Kurepa18

namespace Oppermann22
/-- 22-state Oppermann machine (`oppermann_22`, Veljjanoski 2026). -/
abbrev oppermann22 : Machine 22 2 := Machines.oppermann22
theorem halts_oppermann22_iff_exists_gap :
    ConjectureMachines.Halts oppermann22 ↔
      ∃ n : ℕ, 2 ≤ n ∧
        ((∀ p : ℕ, p.Prime → ¬ (n ^ 2 - n < p ∧ p < n ^ 2)) ∨
         (∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < n ^ 2 + n))) := by sorry
theorem halts_oppermann22_iff_not_oppermann :
    ConjectureMachines.Halts oppermann22 ↔ ¬ OppermannConjecture := by sorry
end Oppermann22

namespace Legendre20
/-- 20-state Legendre machine (`legendre_20`, Veljjanoski 2026; primality core adapted from
Teruhashisama's `goldbach_19`). -/
abbrev legendre20 : Machine 20 2 := Machines.legendre20
theorem halts_legendre20_iff_exists_gap :
    ConjectureMachines.Halts legendre20 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2) := by sorry
theorem halts_legendre20_iff_not_legendre :
    ConjectureMachines.Halts legendre20 ↔ ¬ LegendreConjecture := by sorry
end Legendre20

namespace Oppermann21
/-- 21-state Oppermann machine (`oppermann_21`, Veljjanoski 2026; primality core adapted from
Teruhashisama's `goldbach_19`). -/
abbrev oppermann21 : Machine 21 2 := Machines.oppermann21
theorem halts_oppermann21_iff_exists_gap :
    ConjectureMachines.Halts oppermann21 ↔
      ∃ n : ℕ, 2 ≤ n ∧
        ((∀ p : ℕ, p.Prime → ¬ (n ^ 2 - n < p ∧ p < n ^ 2)) ∨
         (∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < n ^ 2 + n))) := by sorry
theorem halts_oppermann21_iff_not_oppermann :
    ConjectureMachines.Halts oppermann21 ↔ ¬ OppermannConjecture := by sorry
end Oppermann21

namespace Lemoine25
/-- 25-state Lemoine machine (`lemoine_25`). -/
abbrev lemoine25 : Machine 25 2 := Machines.lemoine25
theorem halts_lemoine25_iff_exists_counterexample :
    ConjectureMachines.Halts lemoine25 ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧
        ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q := by sorry
theorem halts_lemoine25_iff_not_lemoine :
    ConjectureMachines.Halts lemoine25 ↔ ¬ LemoineConjecture := by sorry
end Lemoine25

namespace Lemoine24
/-- 25-state Lemoine reference machine (`lemoine_25`). -/
abbrev reference : BundledMachine 2 := Machines.lemoine25.bundle
/-- 24-state Lemoine candidate machine (`lemoine_24`). -/
abbrev candidate : BundledMachine 2 := Machines.lemoine24.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_counterexample :
    Halts candidate ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧
        ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q := by sorry
theorem halts_candidate_iff_not_lemoine :
    Halts candidate ↔ ¬ LemoineConjecture := by sorry
end Semantics
end Lemoine24

namespace CatalanMersenne18
/-- 18-state Catalan–Mersenne machine (`catalan_mersenne_18`). -/
abbrev catalanMersenne18 : Machine 18 2 := Machines.catalanMersenne18
theorem halts_catalanMersenne18_iff_exists_composite :
    ConjectureMachines.Halts catalanMersenne18 ↔
      ∃ n : ℕ, ¬ (catalanMersenne n).Prime := by sorry
theorem halts_catalanMersenne18_iff_not_catalanMersenne :
    ConjectureMachines.Halts catalanMersenne18 ↔ ¬ CatalanMersenneConjecture := by sorry
end CatalanMersenne18

namespace CatalanMersenne16
/-- 18-state Catalan–Mersenne reference machine (`catalan_mersenne_18`). -/
abbrev reference : BundledMachine 2 := Machines.catalanMersenne18.bundle
/-- 16-state Catalan–Mersenne candidate machine (`catalan_mersenne_16`). -/
abbrev candidate : BundledMachine 2 := Machines.catalanMersenne16.bundle
theorem candidate_fewer_states : candidate.states < reference.states := by sorry
theorem candidate_equivalent : Halts candidate ↔ Halts reference := by sorry
namespace Semantics
theorem halts_candidate_iff_exists_composite :
    Halts candidate ↔ ∃ n : ℕ, ¬ (catalanMersenne n).Prime := by sorry
theorem halts_candidate_iff_not_catalanMersenne :
    Halts candidate ↔ ¬ CatalanMersenneConjecture := by sorry
end Semantics
end CatalanMersenne16

namespace OddPerfect24
/-- 24-state odd perfect number machine (`odd_perfect_24`, Pascal Ochem 2026). -/
abbrev oddPerfect24 : Machine 24 2 := Machines.oddPerfect24
theorem halts_oddPerfect24_iff_exists_divisorSum :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n : ℕ, Odd n ∧ divisorSumBelow n n = n := by sorry
theorem halts_oddPerfect24_iff_exists_odd_perfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n := by sorry
theorem halts_oddPerfect24_iff_not_oddPerfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ¬ OddPerfectConjecture := by sorry
end OddPerfect24

end ConjectureMachines
