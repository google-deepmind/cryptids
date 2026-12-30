/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
meta import Lean.Elab.Term

/-! # Busy Beaver Challenge Specification (`BusyBeaverChallenge`) -/

@[expose] public section

namespace ConjectureMachines
open Turing

scoped instance (priority := 10000) instZeroNatConstructive : Zero ℕ := ⟨0⟩
scoped instance (priority := 10000) instLTNatConstructive : LT ℕ := instLTNat

theorem pos_of_neZero (n : ℕ) [h : NeZero n] : 0 < n :=
  Nat.casesOn (motive := fun k => NeZero k → 0 < k) n
    (fun h0 => False.elim (h0.out rfl))
    (fun k _ => Nat.zero_lt_succ k)
    h

scoped instance (priority := 10000) instOfNatFinConstructive (n : ℕ) [NeZero n] (i : ℕ) :
    OfNat (Fin n) i :=
  ⟨⟨i % n, Nat.mod_lt i (pos_of_neZero n)⟩⟩
scoped instance (priority := 10000) instInhabitedFinConstructive (n : ℕ) [NeZero n] :
    Inhabited (Fin n) :=
  ⟨0⟩

@[simp]
def listGetD {α : Type*} : List α → ℕ → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: xs, n + 1, d => listGetD xs n d

/-- A Turing machine transition table over `states` states and `symbols` symbols. -/
structure Machine (states symbols : ℕ) where
  transition : Fin states → Fin symbols → Option (Fin symbols × Dir × Fin states)

variable {states symbols : ℕ} [NeZero states] [NeZero symbols]

/-- Build a `Machine states symbols` from a list of per-state transition rows. -/
def Machine.ofRows (rows : List (List (Option (Fin symbols × Dir × Fin states)))) :
    Machine states symbols := ⟨fun q a => listGetD (listGetD rows q.val []) a.val none⟩

end ConjectureMachines
end

meta section
namespace BusyBeaver
open Lean Elab Term

private def parseRleBlock (numStates numSymbols : Nat) (block : String) :
    TermElabM (TSyntax `term) := do
  let chars := block.toList
  if numSymbols == 0 || chars.length != 3 * numSymbols then
    throwError "Invalid RLE state block length: {block}"
  let mut cellStxs : Array (TSyntax `term) := #[]
  for i in [:numSymbols] do
    let wChar := chars[3 * i]!
    let dChar := chars[3 * i + 1]!
    let sChar := chars[3 * i + 2]!
    if (wChar == '-' && dChar == '-' && sChar == '-') ||
       (wChar == 'H' && dChar == 'H' && sChar == 'H') then
      cellStxs := cellStxs.push (← `(none))
    else
      if !wChar.isDigit then
        throwError "Invalid symbol character '{wChar}' in RLE block: {block}"
      if wChar.toNat - '0'.toNat >= numSymbols then
        throwError "Out-of-range symbol in RLE block: {block}"
      let wLit := Syntax.mkNumLit (String.singleton wChar)
      let dirStx ← match dChar with
        | 'L' => `(Turing.Dir.left)
        | 'R' => `(Turing.Dir.right)
        | _ => throwError "Invalid direction '{dChar}' in RLE block: {block}"
      if sChar < 'A' || sChar > 'Z' then
        throwError "Invalid state letter '{sChar}' in RLE block: {block}"
      let stateIdx := sChar.toNat - 'A'.toNat
      if stateIdx >= numStates then
        throwError "Out-of-range state in RLE block: {block}"
      let sLit := Syntax.mkNumLit (toString stateIdx)
      cellStxs := cellStxs.push (← `(some ($wLit, $dirStx, $sLit)))
  `([$cellStxs,*])

private def parseRleRows (rle : String) : TermElabM (TSyntax `term) := do
  let blocks := rle.trimAscii.toString.splitOn "_"
  let numSymbols := (blocks.headD "").length / 3
  let mut rowStxs : Array (TSyntax `term) := #[]
  for b in blocks do
    rowStxs := rowStxs.push (← parseRleBlock blocks.length numSymbols b)
  let states := Syntax.mkNumLit (toString blocks.length)
  let symbols := Syntax.mkNumLit (toString numSymbols)
  `(([$rowStxs,*] : List (List (Option (Fin $symbols × Turing.Dir × Fin $states)))))

elab "load_rle_rows% " rle:str : term <= expectedType? => do
  elabTerm (← parseRleRows rle.getString) expectedType?

elab "load_rle_machine% " rle:str : term <= expectedType? => do
  elabTerm (← `(ConjectureMachines.Machine.ofRows $(← parseRleRows rle.getString))) expectedType?

end BusyBeaver
end

@[expose] public section

namespace BusyBeaver
open Relation Turing

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- A Turing machine statement writing `symbol` and moving the tape head in direction `dir`. -/
structure Stmt (Γ : Type*) where
  /-- Construct a write-and-move statement. -/
  write ::
  /-- Symbol written to the tape cell under the head. -/
  symbol : Γ
  /-- Direction in which the tape head moves after writing. -/
  dir : Dir
  deriving Inhabited

/-- A Post-Turing machine with symbol type `Γ` and state label type `Λ`. -/
@[nolint unusedArguments]
def Machine (Γ Λ : Type*) [Inhabited Λ] :=
  Λ → Γ → Option (Option Λ × Stmt Γ)

omit [Inhabited Γ] in
instance Machine.inhabited : Inhabited (Machine Γ Λ) := by
  unfold Machine; infer_instance

/-- Instantaneous configuration of a Turing machine: optional control state `q` and `tape`. -/
@[ext]
structure Cfg (Γ Λ : Type*) [Inhabited Γ] where
  /-- Current control state (`none` represents an explicit terminal state). -/
  q : Option Λ
  /-- Current doubly-infinite tape centered at the head. -/
  tape : Tape Γ

instance Cfg.inhabited : Inhabited (Cfg Γ Λ) := ⟨⟨default, default⟩⟩

/-- Configuration in state `q` with the tape head reading the first symbol of `r`. -/
@[reducible] def Cfg.headRight {Γ Λ : Type*} [Inhabited Γ] (q : Λ) (l r : ListBlank Γ) : Cfg Γ Λ :=
  ⟨some q, ⟨r.head, l, r.tail⟩⟩

/-- Configuration in state `q` with the tape head reading the first symbol of `l`. -/
@[reducible] def Cfg.headLeft {Γ Λ : Type*} [Inhabited Γ] (q : Λ) (l r : ListBlank Γ) : Cfg Γ Λ :=
  ⟨some q, ⟨l.head, l.tail, r⟩⟩

/-- Single-step execution semantics of a `BusyBeaver.Machine`. -/
def step (M : Machine Γ Λ) : Cfg Γ Λ → Option (Cfg Γ Λ)
  | ⟨none, _⟩ => none
  | ⟨some q, T⟩ =>
    (M q T.1).map fun ⟨q', a⟩ ↦
      ⟨q', match a with | Stmt.write a d => (T.write a).move d⟩

/-- Initial configuration on tape prefix `l` (all-blank tape when `l = []`). -/
def init (l : List Γ) : Cfg Γ Λ := ⟨some default, Tape.mk₁ l⟩

/-- Multi-step execution semantics (`n` steps). -/
def multiStep (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) : Option (Cfg Γ Λ) :=
  (Option.bind · (step M))^[n] config

/-- Exact `n`-step reachability (`multiStep M c₁ n = some c₂`). -/
def ReachesIn (M : Machine Γ Λ) (n : ℕ) (c₁ c₂ : Cfg Γ Λ) : Prop :=
  multiStep M c₁ n = some c₂

/-- Reflexive-transitive multi-step reachability (`∃ n, multiStep M c₁ n = some c₂`). -/
def ReachesStar (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) : Prop :=
  ∃ n, multiStep M c₁ n = some c₂

/-- Non-empty transitive multi-step reachability (`∃ n > 0, multiStep M c₁ n = some c₂`). -/
def ReachesPlus (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) : Prop :=
  ∃ n > 0, multiStep M c₁ n = some c₂

scoped notation3 c₁ " [" M "]⊢ " c₂ => step M c₁ = some c₂
scoped notation3 c₁ " [" M "]⊢^{" n "} " c₂ => multiStep M c₁ n = some c₂
scoped notation3 c₁ " [" M "]⊢* " c₂ => ReachesStar M c₁ c₂
scoped notation3 c₁ " [" M "]⊢⁺ " c₂ => ReachesPlus M c₁ c₂

scoped notation l " {{" s "}} " r => (⟨s, l, r⟩ : Tape _)
scoped notation:67 s:67 " << " a:68 => ListBlank.cons a s
scoped infixr:67 " >> " => ListBlank.cons
scoped notation:67 s:67 " <+ " l:68 => ListBlank.append l s
scoped infixr:67 " +> " => ListBlank.append
scoped notation3 l " {{" q "}}> " r => (⟨some q, ⟨ListBlank.head r, l, ListBlank.tail r⟩⟩ : Cfg _ _)
scoped notation3 l " <{{" q "}} " r => (⟨some q, ⟨ListBlank.head l, ListBlank.tail l, r⟩⟩ : Cfg _ _)

/-- Repeat finite list `l` `n` times (`l ^ n`). -/
instance instHPowListNat : HPow (List Γ) ℕ (List Γ) :=
  ⟨fun l n => (List.replicate n l).flatten⟩

/-- A configuration is halting for `M` if no next transition is defined. -/
def IsHaltingConfiguration (M : Machine Γ Λ) (cfg : Cfg Γ Λ) : Prop :=
  (step M cfg).isNone

/-- `M` eventually reaches a halting configuration when started on the blank tape (`init []`). -/
def IsHalt (M : Machine Γ Λ) : Prop :=
  ∃ cfg : Cfg Γ Λ, ReachesStar M (init []) cfg ∧ (step M cfg).isNone

/-- `M` never halts when started on the blank tape (`init []`). -/
def IsNotHalt (M : Machine Γ Λ) : Prop :=
  ∀ cfg : Cfg Γ Λ, ReachesStar M (init []) cfg → (step M cfg).isSome

/-- Alias for `IsNotHalt`. -/
abbrev IsDoesNotHalt (M : Machine Γ Λ) : Prop := IsNotHalt M



/-- Atomic `NeZero (k + 2)` instance for alphabet size `Fin (k + 2)`.
Ensures `HasStackReduction` and `HasOdometerReduction` synthesize an atomic constant
rather than composite proof `instNeZeroNatHAdd_1 k 2`, avoiding per-module `_proof_1`
auxiliary definitions that break cross-module AST equality in the comparator.
Priority `default + 1` is required because at default priority Lean prioritizes
Mathlib's composite `instNeZeroNatHAdd_1`. -/
instance (priority := default + 1) instNeZeroK2 (k : ℕ) : @NeZero ℕ Zero.ofOfNat0 (k + 2) :=
  ⟨Nat.succ_ne_zero (k + 1)⟩

/-- Atomic `NeZero 2` instance with higher priority than `instNeZeroK2`.
Ensures literal `Fin 2` does not match `instNeZeroK2 0`, which would embed a dependency
on `0` into the typeclass instance and break `generalize 0 = n` in downstream proofs. -/
instance (priority := default + 2) instNeZeroTwoLit : @NeZero ℕ Zero.ofOfNat0 2 :=
  ⟨Nat.succ_ne_zero 1⟩

/-- Parametric regular-expression half-tape expressions for `HasFixedArityReduction`. -/
inductive TapeExpr (Γ : Type*) where
  /-- All-blank tail (`default : ListBlank Γ`). -/
  | default : TapeExpr Γ
  /-- Single symbol `a` followed by `rest`. -/
  | sym (a : Γ) (rest : TapeExpr Γ)
  /-- Finite block `blk` repeated `vars var_idx` times followed by `rest`. -/
  | rep (blk : List Γ) (var_idx : ℕ) (rest : TapeExpr Γ)

/-- Evaluate a `TapeExpr Γ` under variable assignment `vars : ℕ → ℕ`. -/
def evalTapeExpr {Γ : Type*} [Inhabited Γ] : TapeExpr Γ → (ℕ → ℕ) → ListBlank Γ
  | .default, _ => default
  | .sym a rest, vars => ListBlank.cons a (evalTapeExpr rest vars)
  | .rep blk v rest, vars => ListBlank.append (blk ^ vars v) (evalTapeExpr rest vars)

/-- Parametric full-tape configuration pattern. -/
structure TapePattern (Γ Λ : Type*) where
  /-- Left half-tape expression. -/
  left : TapeExpr Γ
  /-- Control state (`some q` or `none`). -/
  head : Option Λ
  /-- Right half-tape expression (whose head is under the tape head). -/
  right : TapeExpr Γ

/-- Evaluate a `TapePattern Γ Λ` under variable assignment `vars : ℕ → ℕ`. -/
def evalTapePattern {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (p : TapePattern Γ Λ) (vars : ℕ → ℕ) : Cfg Γ Λ :=
  let r := evalTapeExpr p.right vars
  ⟨p.head, ⟨r.head, evalTapeExpr p.left vars, r.tail⟩⟩

/-- Guard condition over `ℕ`-valued pattern variables. -/
inductive VarCond where
  /-- `vars idx ≥ val`. -/
  | ge_const (idx : ℕ) (val : ℕ)
  /-- `vars idx1 ≥ vars idx2`. -/
  | ge_var (idx1 idx2 : ℕ)
  /-- Conjunction of conditions. -/
  | and (c1 c2 : VarCond)
  /-- Disjunction of conditions. -/
  | or (c1 c2 : VarCond)
  /-- Negation of a condition. -/
  | not (c : VarCond)
  /-- Trivially satisfied condition. -/
  | true

/-- Evaluate a `VarCond` under variable assignment `vars : ℕ → ℕ`. -/
def evalVarCond : VarCond → (ℕ → ℕ) → Prop
  | .ge_const idx val, vars => vars idx ≥ val
  | .ge_var idx1 idx2, vars => vars idx1 ≥ vars idx2
  | .and c1 c2, vars => evalVarCond c1 vars ∧ evalVarCond c2 vars
  | .or c1 c2, vars => evalVarCond c1 vars ∨ evalVarCond c2 vars
  | .not c, vars => ¬ evalVarCond c vars
  | .true, _ => True

/-- Finite list of guarded tape patterns. -/
abbrev TapePatternSet (Γ Λ : Type*) := List (TapePattern Γ Λ × VarCond)

/-- Membership of configuration `cfg` in a `TapePatternSet`. -/
def IsInPatternSet {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (ps : TapePatternSet Γ Λ) (cfg : Cfg Γ Λ) : Prop :=
  ∃ entry : TapePattern Γ Λ × VarCond, entry ∈ ps ∧
    ∃ vars : ℕ → ℕ, cfg = evalTapePattern entry.1 vars ∧ evalVarCond entry.2 vars

/-- `ps` is a closed accelerated `TapePatternSet` for `M` if `M`'s blank-tape trajectory enters
`ps` and every member configuration of `ps` steps in `ReachesPlus` (`n > 0` steps) either to
another member of `ps` or to a halting configuration. -/
def IsClosedPatternSet (M : Machine Γ Λ) (ps : TapePatternSet Γ Λ) : Prop :=
  (∃ cfg₀, ReachesStar M (init []) cfg₀ ∧ IsInPatternSet ps cfg₀) ∧
  (∀ cfg, IsInPatternSet ps cfg →
    ∃ cfg', ReachesPlus M cfg cfg' ∧
      (IsInPatternSet ps cfg' ∨ (step M cfg').isNone))

/-- `M`'s blank-tape trajectory enters a closed accelerated `TapePatternSet` in which every
member configuration steps in `ReachesPlus` either to another member or to a halting state. -/
def HasFixedArityReduction (M : Machine Γ Λ) : Prop :=
  ∃ ps : TapePatternSet Γ Λ, IsClosedPatternSet M ps


/-- An abstract partial transition system `next : S → Option S` halts from `s₀ : S` if iterating
`next` from `some s₀` eventually produces `none`. -/
def CollatzHalts {S : Type*} (next : S → Option S) (s₀ : S) : Prop :=
  ∃ n : ℕ, ((Option.bind · next)^[n] (some s₀)).isNone

/-- `encode`, `next`, and `start` form a valid Collatz-like acceleration of `M` when:
1. `M` reaches `encode start` from the blank tape (`init []`),
2. Every defined step `next s = some s'` takes `M` from `encode s` to `encode s'` in `ReachesPlus`
   (at least one raw Turing machine step), and
3. Every undefined step `next s = none` means `M` reaches a halting configuration from
   `encode s`. -/
structure IsValidAcceleration (M : Machine Γ Λ) {S : Type*}
    (start : S) (encode : S → Cfg Γ Λ) (next : S → Option S) : Prop where
  /-- `M` reaches `encode start` from the blank tape (`init []`). -/
  init_reaches : ReachesStar M (init []) (encode start)
  /-- Every non-halting accelerated step takes at least one Turing machine step. -/
  step_some : ∀ s s', next s = some s' → ReachesPlus M (encode s) (encode s')
  /-- Every halting accelerated state reaches a halting Turing machine configuration. -/
  step_none : ∀ s, next s = none →
    ∃ cfg', ReachesStar M (encode s) cfg' ∧ (step M cfg').isNone

/-- Parametric half-tape segment for `HasStackedCollatzReduction`: in addition to single symbols
and repeated blocks, a `.word words stack_idx` segment expands a variable-length stack word
`stacks stack_idx : List ℕ` over a finite block vocabulary `words : List (List Γ)`. -/
inductive StackSeg (Γ : Type*) where
  /-- Single symbol `a`. -/
  | sym (a : Γ)
  /-- Finite block `blk` repeated `vars var_idx` times. -/
  | rep (blk : List Γ) (var_idx : ℕ)
  /-- Stack word `stacks stack_idx` expanded over block vocabulary `words`. -/
  | word (words : List (List Γ)) (stack_idx : ℕ)

/-- Whether a `StackSeg Γ` is a `.word` stack segment. -/
def StackSeg.isWord {Γ : Type*} : StackSeg Γ → Bool
  | .word _ _ => true
  | _ => false

/-- A `StackSeg Γ` is well-formed when every repeated block or stack-vocabulary block is non-empty
and contains no blank (`default`) symbols, and every `.word` vocabulary is non-empty. -/
def StackSeg.WellFormed {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] : StackSeg Γ → Bool
  | .sym _ => true
  | .rep blk _ => !blk.isEmpty && blk.all (· != default)
  | .word words _ => !words.isEmpty && words.all (fun w => !w.isEmpty && w.all (· != default))

/-- Parametric stack-word half-tape expression (evaluated from head to blank tail). -/
abbrev StackExpr (Γ : Type*) := List (StackSeg Γ)

/-- Evaluate a single `StackSeg Γ` under counter assignment `vars : ℕ → ℕ` and stack assignment
`stks : ℕ → List ℕ`. -/
def evalStackSeg {Γ : Type*} : StackSeg Γ → (ℕ → ℕ) → (ℕ → List ℕ) → List Γ
  | .sym a, _, _ => [a]
  | .rep blk v, vars, _ => blk ^ vars v
  | .word words s, _, stks => ((stks s).map (fun d => words.getD d [])).flatten

/-- Evaluate a `StackExpr Γ` under counter assignment `vars : ℕ → ℕ` and stack assignment
`stks : ℕ → List ℕ`. -/
def evalStackExpr {Γ : Type*} [Inhabited Γ] :
    StackExpr Γ → (ℕ → ℕ) → (ℕ → List ℕ) → ListBlank Γ
  | [], _, _ => default
  | seg :: rest, vars, stks =>
      ListBlank.append (evalStackSeg seg vars stks) (evalStackExpr rest vars stks)

/-- Parametric stack-word full-tape configuration pattern. -/
structure StackPattern (Γ Λ : Type*) where
  /-- Left half-tape expression. -/
  left : StackExpr Γ
  /-- Control state (`some q` or `none`). -/
  head : Option Λ
  /-- Right half-tape expression (whose head is under the tape head). -/
  right : StackExpr Γ

/-- A `StackPattern Γ Λ` is well-formed when all segments on both half-tapes are well-formed
(non-empty and blank-free blocks), at least one half-tape is empty (single-sided tape boundary),
and at most one `.word` stack segment appears across the pattern. -/
def StackPattern.WellFormed {Γ Λ : Type*} [Inhabited Γ] [DecidableEq Γ]
    (p : StackPattern Γ Λ) : Bool :=
  p.left.all StackSeg.WellFormed &&
  p.right.all StackSeg.WellFormed &&
  (p.left.isEmpty || p.right.isEmpty) &&
  (decide (p.left.countP StackSeg.isWord + p.right.countP StackSeg.isWord ≤ 1))

/-- Evaluate a `StackPattern Γ Λ` under counter assignment `vars : ℕ → ℕ` and stack assignment
`stks : ℕ → List ℕ`. -/
def evalStackPattern {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (p : StackPattern Γ Λ) (vars : ℕ → ℕ) (stks : ℕ → List ℕ) : Cfg Γ Λ :=
  let r := evalStackExpr p.right vars stks
  ⟨p.head, ⟨r.head, evalStackExpr p.left vars stks, r.tail⟩⟩

/-- Finite list of guarded stack-word tape patterns. -/
abbrev StackPatternSet (Γ Λ : Type*) := List (StackPattern Γ Λ × VarCond)

/-- A `StackPatternSet Γ Λ` is well-formed when it is non-empty and every pattern in it is
well-formed (`StackPattern.WellFormed`). -/
def IsWellFormedStackPatternSet {Γ Λ : Type*} [Inhabited Γ] [DecidableEq Γ]
    (ps : StackPatternSet Γ Λ) : Prop :=
  (!ps.isEmpty && ps.all (fun entry => entry.1.WellFormed)) = true

/-- Membership of configuration `cfg` in a `StackPatternSet`. -/
def IsInStackPatternSet {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (ps : StackPatternSet Γ Λ) (cfg : Cfg Γ Λ) : Prop :=
  ∃ entry : StackPattern Γ Λ × VarCond, entry ∈ ps ∧
    ∃ (vars : ℕ → ℕ) (stks : ℕ → List ℕ),
      cfg = evalStackPattern entry.1 vars stks ∧ evalVarCond entry.2 vars

/-- `ps` is a closed accelerated `StackPatternSet` for `M` if `ps` is well-formed
(`IsWellFormedStackPatternSet`), `M`'s blank-tape trajectory enters `ps`, and every member
configuration of `ps` steps in `ReachesPlus` (`n > 0` steps) either to another member of `ps` or
to a halting configuration.

In `BusyBeaverChallenge.lean`, `IsClosedStackPatternSet` pins an explicit `ps` and is always paired
with a concrete Level B finite-state transducer acceleration (`IsValidAcceleration`). -/
def IsClosedStackPatternSet [DecidableEq Γ] (M : Machine Γ Λ) (ps : StackPatternSet Γ Λ) : Prop :=
  IsWellFormedStackPatternSet ps ∧
  (∃ cfg₀, ReachesStar M (init []) cfg₀ ∧ IsInStackPatternSet ps cfg₀) ∧
  (∀ cfg, IsInStackPatternSet ps cfg →
    ∃ cfg', ReachesPlus M cfg cfg' ∧
      (IsInStackPatternSet ps cfg' ∨ (step M cfg').isNone))

/-- `M`'s blank-tape trajectory enters a well-formed closed accelerated `StackPatternSet` in which
every member configuration steps in `ReachesPlus` either to another member or to a halting state.
This existential summary is always paired in `BusyBeaverChallenge.lean` with a concrete `ps`
(`IsClosedStackPatternSet M ps`) and an explicit Level B finite-state transducer acceleration
(`IsValidAcceleration M start encode next`). -/
def HasStackedCollatzReduction [DecidableEq Γ] (M : Machine Γ Λ) : Prop :=
  ∃ ps : StackPatternSet Γ Λ, IsClosedStackPatternSet M ps

/-- Allowed half-tape views in a separator mode: either a fixed prefix in front of the encoded
stack, or a fixed prefix in front of its `.tail`. -/
inductive HalfTapeView (Γ : Type*) where
  /-- Fixed prefix `pfx` directly in front of the encoded stack. -/
  | id (pfx : List Γ)
  /-- Fixed prefix `pfx` in front of the `.tail` of the encoded stack. -/
  | tail (pfx : List Γ)

/-- Apply a `HalfTapeView Γ` to an encoded half-tape `ListBlank Γ`. -/
def applyView {Γ : Type*} [Inhabited Γ] : HalfTapeView Γ → ListBlank Γ → ListBlank Γ
  | .id pfx, s => ListBlank.append pfx s
  | .tail pfx, s => ListBlank.append pfx s.tail

/-- Right-nested `n`-tuple of natural numbers indexed by the machine's symbol count `n`
(`ℕ × ℕ` for 2-symbol machines, `ℕ × ℕ × ℕ` for 3-symbol machines, etc.). -/
@[reducible] def StackTuple (n : ℕ) : Type :=
  Nat.casesOn n Unit (fun m => Nat.rec ℕ (fun _ ih => ℕ × ih) m)

/-- Primary coordinate of a `StackTuple n`. -/
@[reducible, simp] def stackDigit {n : ℕ} : StackTuple n → ℕ :=
  Nat.casesOn (motive := fun n => StackTuple n → ℕ) n
    (fun _ => 0)
    (fun m => Nat.casesOn (motive := fun m => StackTuple (m + 1) → ℕ) m
      (fun a => a)
      (fun _ p => p.1))

/-- Separator run length for the `(n + 1)`-symbol tail of a `StackTuple (n + 2)`. -/
@[reducible, simp] def stackSepLen {n : ℕ} (sep maxSep : ℕ) : StackTuple n → ℕ :=
  Nat.casesOn (motive := fun n => StackTuple n → ℕ) n
    (fun _ => 0)
    (fun m => Nat.casesOn (motive := fun m => StackTuple (m + 1) → ℕ) m
      (fun b => sep + b % maxSep)
      (fun k p => (sep + p.1 % maxSep) * stackDigit (n := k + 1) p.2))

/-- Valid `(dSym, sSym)` symbol polarity for a `(k + 2)`-symbol machine: for 2-symbol machines
(`k = 0`), `(dSym, sSym) ∈ {(1, 0), (0, 1)}`; for `(k + 3)`-symbol machines (`k ≥ 1`), any
distinct `dSym ≠ sSym`. -/
@[reducible] def IsValidStackPolarity : {k : ℕ} → Fin (k + 2) → Fin (k + 2) → Prop
  | 0, dSym, sSym =>
    (dSym = (1 : Fin 2) ∧ sSym = (0 : Fin 2)) ∨ (dSym = (0 : Fin 2) ∧ sSym = (1 : Fin 2))
  | _ + 1, dSym, sSym => dSym ≠ sSym

/-- Every `StackMode` evaluates `(L, R)` as a fixed control state `q` and fixed bounded
`HalfTapeView`s `vL, vR` (`≤ 8`-symbol prefixes) of `encLeft L` and `encRight R` (either scanning
`0` between them or stepping onto the left or right view). -/
def IsValidStackModes {Γ Λ StackMode α : Type*} [Inhabited Γ] [OfNat Γ 0]
    (encLeft encRight : List α → ListBlank Γ)
    (eval : StackMode → List α → List α → Cfg Γ Λ) : Prop :=
  ∀ m : StackMode, ∃ (q : Λ) (vL vR : HalfTapeView Γ),
    (HalfTapeView.casesOn vL List.length List.length) ≤ 8 ∧
    (HalfTapeView.casesOn vR List.length List.length) ≤ 8 ∧
    ((∀ L R, eval m L R =
      ⟨some q, ⟨(0 : Γ), applyView vL (encLeft L), applyView vR (encRight R)⟩⟩) ∨
    (∀ L R, eval m L R = Cfg.headLeft q (applyView vL (encLeft L)) (applyView vR (encRight R))) ∨
    (∀ L R, eval m L R = Cfg.headRight q (applyView vL (encLeft L)) (applyView vR (encRight R))))

/-- The blank-tape trajectory of `M` enters a closed 2nd-order digit-stack configuration family
over `(k + 2)`-symbol tuple stacks `List (StackTuple (k + 2))` with valid symbol polarity,
parametric unary-block stack recurrences (`strideL, offsetL, sepL, strideR, offsetR, sepR > 0`,
`1 ≤ maxSepL, maxSepR ≤ 4`), head-`dSym` non-surjectivity, at most 6 bounded-prefix modes
(`IsValidStackModes`), blank-tape multi-digit stack reachability (`3 ≤ L_g.length + R_g.length`
with a positive digit), an arbitrary-depth stack-frame transfer transition, and closure under
`ReachesPlus` up to halting. -/
def HasStackReduction {k : ℕ} {Λ : Type*} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (StackMode : Type)
    (dSym sSym : Fin (k + 2))
    (encLeft encRight : List (StackTuple (k + 2)) → ListBlank (Fin (k + 2)))
    (evalStackCfg :
      StackMode → List (StackTuple (k + 2)) → List (StackTuple (k + 2)) → Cfg (Fin (k + 2)) Λ)
    (IsInStackSystem : Cfg (Fin (k + 2)) Λ → Prop),
    IsValidStackPolarity dSym sSym ∧
    encLeft [] = default ∧
    encRight [] = default ∧
    (∀ a b L, (encLeft ((a, b) :: L)).head = dSym) ∧
    (∀ d b R, (encRight ((d, b) :: R)).head = dSym) ∧
    (∃ t : ListBlank (Fin (k + 2)),
      t.head = dSym ∧ ∀ L : List (StackTuple (k + 2)), encLeft L ≠ t) ∧
    (∃ t : ListBlank (Fin (k + 2)),
      t.head = dSym ∧ ∀ R : List (StackTuple (k + 2)), encRight R ≠ t) ∧
    (∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        ListBlank.append (([dSym] : List (Fin (k + 2))) ^ (strideL * a + offsetL))
          (ListBlank.append
            (([sSym] : List (Fin (k + 2))) ^ (stackSepLen (n := k + 1) sepL maxSepL b))
            (encLeft L))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        ListBlank.append (([dSym] : List (Fin (k + 2))) ^ (strideR * d + offsetR))
          (ListBlank.append
            (([sSym] : List (Fin (k + 2))) ^ (stackSepLen (n := k + 1) sepR maxSepR b))
            (encRight R)))) ∧
    (∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes) ∧
    IsValidStackModes encLeft encRight evalStackCfg ∧
    (∀ cfg, IsInStackSystem cfg ↔ ∃ m L R, cfg = evalStackCfg m L R) ∧
    (∀ m L R, IsInStackSystem (evalStackCfg m L R)) ∧
    (∃ (m_g : StackMode) (L_g R_g : List (StackTuple (k + 2))),
      ReachesPlus M (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧
      (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)) ∧
    ((∃ (m m' : StackMode) (x : StackTuple (k + 2))
        (g : StackTuple (k + 2) → StackTuple (k + 2))
        (f : List (StackTuple (k + 2)) → List (StackTuple (k + 2))),
        (∀ s, s.length ≤ (f s).length) ∧
        ∀ z L R,
          ReachesPlus M (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨
      (∃ (m m' : StackMode) (x : StackTuple (k + 2))
        (g : StackTuple (k + 2) → StackTuple (k + 2))
        (f : List (StackTuple (k + 2)) → List (StackTuple (k + 2))),
        (∀ s, s.length ≤ (f s).length) ∧
        ∀ z L R,
          ReachesPlus M (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))) ∧
    (∀ cfg, IsInStackSystem cfg →
      ∃ cfg', ReachesPlus M cfg cfg' ∧ (IsInStackSystem cfg' ∨ (step M cfg').isNone))

/-- Tape orientation for a mixed-radix odometer-word system (`HasOdometerReduction`). -/
inductive OdomSide where
  /-- Odometer stack on the left half-tape and active word on the right half-tape. -/
  | leftOdom
  /-- Odometer stack on the right half-tape and active word on the left half-tape. -/
  | rightOdom

/-- Evaluate the outward-facing hub configuration (head at `q_R` facing the active word `w` across
fixed boundary prefix `pfx_R`). -/
@[reducible, simp]
def evalOdomR {Γ Λ : Type*} [Inhabited Γ]
    (side : OdomSide) (q_R : Λ) (pfx_R : List Γ)
    (encOdom : ListBlank Γ) (w : ListBlank Γ) : Cfg Γ Λ :=
  match side with
  | .leftOdom =>
    (⟨some q_R, ⟨(w : ListBlank Γ).head,
      ListBlank.append pfx_R encOdom, (w : ListBlank Γ).tail⟩⟩ : Cfg Γ Λ)
  | .rightOdom =>
    (⟨some q_R, ⟨(w : ListBlank Γ).head,
      (w : ListBlank Γ).tail, ListBlank.append pfx_R encOdom⟩⟩ : Cfg Γ Λ)

/-- Evaluate the inward-facing odometer entry configuration (head at `q_L` facing the odometer
stack `encOdom` across fixed boundary prefix `pfx_L`). -/
@[reducible, simp]
def evalOdomL {Γ Λ : Type*} [Inhabited Γ]
    (side : OdomSide) (q_L : Λ) (pfx_L : List Γ)
    (encOdom : ListBlank Γ) (w : ListBlank Γ) : Cfg Γ Λ :=
  match side with
  | .leftOdom =>
    (⟨some q_L, ⟨(encOdom : ListBlank Γ).head,
      (encOdom : ListBlank Γ).tail, ListBlank.append pfx_L w⟩⟩ : Cfg Γ Λ)
  | .rightOdom =>
    (⟨some q_L, ⟨(encOdom : ListBlank Γ).head,
      ListBlank.append pfx_L w, (encOdom : ListBlank Γ).tail⟩⟩ : Cfg Γ Λ)

/-- Closed mixed-radix odometer-word hub system (`HasOdometerReduction`). -/
def HasOdometerReduction {k : ℕ} {Λ : Type*} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (OdomTok : Type)
    (side : OdomSide)
    (q_R : List OdomTok → Λ)
    (q_L : Λ)
    (pfx_R pfx_L odomBase : List (Fin (k + 2)))
    (odomWord : OdomTok → List (Fin (k + 2)))
    (encOdom : List OdomTok → ListBlank (Fin (k + 2)))
    (cap : List OdomTok → ℕ)
    (dec : List OdomTok → List OdomTok)
    (decPfx : List OdomTok → List (Fin (k + 2)))
    (drain : List OdomTok → List (Fin (k + 2)))
    (IsInOdomSystem : Cfg (Fin (k + 2)) Λ → Prop),
    (∃ toks : List OdomTok, 2 ≤ toks.length ∧ toks.length ≤ 6 ∧ ∀ t : OdomTok, t ∈ toks) ∧
    odomBase ≠ [] ∧
    (∀ t : OdomTok, 2 ≤ (odomWord t).length) ∧
    encOdom [] = ListBlank.append odomBase default ∧
    (∀ t stk, encOdom (t :: stk) = ListBlank.append (odomWord t) (encOdom stk)) ∧
    (∃ t : ListBlank (Fin (k + 2)), ∀ stk : List OdomTok, encOdom stk ≠ t) ∧
    cap [] = 0 ∧
    (∃ (t_inc t_even t_div : OdomTok) (b : ℕ) (blk_inc blk_div : List (Fin (k + 2))),
      2 ≤ b ∧ 2 ≤ blk_inc.length ∧ 2 ≤ blk_div.length ∧
      (∀ stk, cap (t_inc :: stk) = 2 * cap stk + 1) ∧
      (∀ stk, cap (t_even :: stk) = 2 * cap stk) ∧
      (∀ stk, cap (t_div :: stk) = cap stk / b) ∧
      (∀ stk w,
        ReachesPlus M
          (evalOdomR side (q_R stk) pfx_R (encOdom stk) (ListBlank.append blk_inc w))
          (evalOdomR side (q_R (t_inc :: stk)) pfx_R (encOdom (t_inc :: stk)) w)) ∧
      (∀ stk w,
        ReachesPlus M
          (evalOdomR side (q_R stk) pfx_R (encOdom stk) (ListBlank.append blk_div w))
          (evalOdomR side (q_R (t_div :: stk)) pfx_R (encOdom (t_div :: stk)) w))) ∧
    (∀ stk, (dec stk).length = stk.length) ∧
    (∀ stk, cap stk ≥ 1 → cap (dec stk) = cap stk - 1) ∧
    (∀ stk w, cap stk ≥ 1 →
      ReachesPlus M
        (evalOdomL side q_L pfx_L (encOdom stk) w)
        (evalOdomR side (q_R (dec stk)) pfx_R (encOdom (dec stk))
          (ListBlank.append (decPfx stk) w))) ∧
    (∀ stk, cap stk = 0 → drain stk ≠ []) ∧
    (∀ stk w, cap stk = 0 →
      ReachesPlus M
        (evalOdomL side q_L pfx_L (encOdom stk) w)
        (evalOdomR side (q_R []) pfx_R (encOdom []) (ListBlank.append (drain stk) w))) ∧
    (∀ stk w,
      ReachesPlus M
        (evalOdomR side (q_R stk) pfx_R (encOdom stk) (ListBlank.cons (0 : Fin (k + 2)) w))
        (evalOdomL side q_L pfx_L (encOdom stk) (ListBlank.cons (1 : Fin (k + 2)) w))) ∧
    (∀ stk w,
      w.head = 0 ∨ (w.tail.head = 0 ∧ (w.tail.tail.head = 0 ∨ w.tail.tail.tail.head = 0)) →
        (∃ t w',
          ReachesPlus M
            (evalOdomR side (q_R stk) pfx_R (encOdom stk) w)
            (evalOdomR side (q_R (t :: stk)) pfx_R (encOdom (t :: stk)) w')) ∨
        (∃ w',
          ReachesPlus M
            (evalOdomR side (q_R stk) pfx_R (encOdom stk) w)
            (evalOdomL side q_L pfx_L (encOdom stk) w')) ∨
        (∃ cfg',
          ReachesPlus M (evalOdomR side (q_R stk) pfx_R (encOdom stk) w) cfg' ∧
            (step M cfg').isNone)) ∧
    (∀ cfg, IsInOdomSystem cfg ↔
      ∃ stk w, cfg = evalOdomR side (q_R stk) pfx_R (encOdom stk) w) ∧
    (∃ (stk₀ : List OdomTok) (w₀ : ListBlank (Fin (k + 2))),
      ReachesPlus M (init []) (evalOdomR side (q_R stk₀) pfx_R (encOdom stk₀) w₀) ∧
      2 ≤ stk₀.length ∧ 1 ≤ cap stk₀) ∧
    (∀ stk w,
      w.head = 0 ∨ (w.tail.head = 0 ∧ (w.tail.tail.head = 0 ∨ w.tail.tail.tail.head = 0)) →
        ∃ cfg', ReachesPlus M (evalOdomR side (q_R stk) pfx_R (encOdom stk) w) cfg' ∧
          (IsInOdomSystem cfg' ∨ (step M cfg').isNone))

/-- Every `TransducerMode` evaluates `(L, R)` as a fixed control state `q` and fixed bounded
`HalfTapeView`s `vL, vR` (`≤ 8`-symbol prefixes) of `encLeft L` and `encRight R` (either scanning
`0` between them or stepping onto the left or right view). -/
def IsValidTransducerModes {Γ Λ TransducerMode TokL TokR : Type*} [Inhabited Γ] [OfNat Γ 0]
    (encLeft : List TokL → ListBlank Γ)
    (encRight : List TokR → ListBlank Γ)
    (eval : TransducerMode → List TokL → List TokR → Cfg Γ Λ) : Prop :=
  ∀ m : TransducerMode, ∃ (q : Λ) (vL vR : HalfTapeView Γ),
    (match vL with | .id p => p.length ≤ 8 | .tail p => p.length ≤ 8) ∧
    (match vR with | .id p => p.length ≤ 8 | .tail p => p.length ≤ 8) ∧
    ((∀ L R, eval m L R =
      ⟨some q, ⟨(0 : Γ), applyView vL (encLeft L), applyView vR (encRight R)⟩⟩) ∨
    (∀ L R, eval m L R = Cfg.headLeft q (applyView vL (encLeft L)) (applyView vR (encRight R))) ∨
    (∀ L R, eval m L R = Cfg.headRight q (applyView vL (encLeft L)) (applyView vR (encRight R))))

/-- Scaled integer Kraft-McMillan weight `∑_{t ∈ toks} base ^ (maxLen - (word t).length)`. -/
@[reducible, simp]
def kraftSum {Tok Γ : Type*} (base maxLen : ℕ) (word : Tok → List Γ) : List Tok → ℕ
  | [] => 0
  | t :: ts => base ^ (maxLen - (word t).length) + kraftSum base maxLen word ts

/-- Iterate a partial macro-transducer step `stepMacro` for `n` macro-steps. -/
@[reducible, simp]
def iterTransducerMacro {Mode TokL TokR : Type*}
    (stepMacro : Mode → List TokL → List TokR → Option (Mode × List TokL × List TokR)) :
    ℕ → (Mode × List TokL × List TokR) → Option (Mode × List TokL × List TokR)
  | 0, s => some s
  | n + 1, (m, L, R) =>
      match stepMacro m L R with
      | none => none
      | some s' => iterTransducerMacro stepMacro n s'

/-- The blank-tape trajectory of `M` is governed by a closed, full-tape, strict-sub-Kraft
finite-alphabet word-stack transducer (`TransducerMode`, `TokL`, `TokR`, `stepMacro`) with bounded
blank-tape entry, `512..2048`-step stack expansion, full constructor orbit reachability, a single
boundary-closed halting exit gate, and orbit-exercised bidirectional multi-bit block-transduction
sweeps. -/
def HasTransducerReduction {k : ℕ} {Λ : Type*} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (TransducerMode TokL TokR : Type)
    (baseL baseR : List (Fin (k + 2)))
    (wordL : TokL → List (Fin (k + 2)))
    (wordR : TokR → List (Fin (k + 2)))
    (encLeft : List TokL → ListBlank (Fin (k + 2)))
    (encRight : List TokR → ListBlank (Fin (k + 2)))
    (evalTransducerCfg : TransducerMode → List TokL → List TokR → Cfg (Fin (k + 2)) Λ)
    (stepMacro : TransducerMode → List TokL → List TokR →
      Option (TransducerMode × List TokL × List TokR))
    (IsInTransducerSystem : Cfg (Fin (k + 2)) Λ → Prop),
    (∃ modes : List TransducerMode,
      2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : TransducerMode, m ∈ modes) ∧
    (∃ (toksL : List TokL) (maxLenL : ℕ),
      toksL.Nodup ∧ (toksL.map wordL).Nodup ∧ maxLenL ≤ 8 ∧
      2 ≤ toksL.length ∧ toksL.length ≤ 8 ∧ (∀ t : TokL, t ∈ toksL) ∧
      (∀ t : TokL, 1 ≤ (wordL t).length ∧ (wordL t).length ≤ maxLenL) ∧
      kraftSum (k + 2) maxLenL wordL toksL < (k + 2) ^ maxLenL) ∧
    (∃ (toksR : List TokR) (maxLenR : ℕ),
      toksR.Nodup ∧ (toksR.map wordR).Nodup ∧ maxLenR ≤ 8 ∧
      2 ≤ toksR.length ∧ toksR.length ≤ 8 ∧ (∀ t : TokR, t ∈ toksR) ∧
      (∀ t : TokR, 1 ≤ (wordR t).length ∧ (wordR t).length ≤ maxLenR) ∧
      kraftSum (k + 2) maxLenR wordR toksR < (k + 2) ^ maxLenR) ∧
    baseL.length ≤ 8 ∧ baseR.length ≤ 8 ∧
    ((∀ t : TokL, 2 ≤ (wordL t).length) ∨ (∀ t : TokR, 2 ≤ (wordR t).length)) ∧
    (∃ t : TokL, (0 : Fin (k + 2)) ∈ wordL t ∧ ∃ a, a ∈ wordL t ∧ a ≠ 0) ∧
    (∃ t : TokR, (0 : Fin (k + 2)) ∈ wordR t ∧ ∃ a, a ∈ wordR t ∧ a ≠ 0) ∧
    encLeft [] = ListBlank.append baseL default ∧
    (∀ t L, encLeft (t :: L) = ListBlank.append (wordL t) (encLeft L)) ∧
    encRight [] = ListBlank.append baseR default ∧
    (∀ t R, encRight (t :: R) = ListBlank.append (wordR t) (encRight R)) ∧
    (∃ t : ListBlank (Fin (k + 2)), ∀ L : List TokL, encLeft L ≠ t) ∧
    (∃ t : ListBlank (Fin (k + 2)), ∀ R : List TokR, encRight R ≠ t) ∧
    IsValidTransducerModes encLeft encRight evalTransducerCfg ∧
    (∀ cfg, IsInTransducerSystem cfg ↔ ∃ m L R, cfg = evalTransducerCfg m L R) ∧
    (∀ m L R m' L' R',
      stepMacro m L R = some (m', L', R') →
        ReachesPlus M (evalTransducerCfg m L R) (evalTransducerCfg m' L' R')) ∧
    ∃ (m₀ : TransducerMode) (L₀ : List TokL) (R₀ : List TokR),
      L₀.length + R₀.length ≤ 4 ∧
      ReachesPlus M (init []) (evalTransducerCfg m₀ L₀ R₀) ∧
      (∃ (n_grow : ℕ) (m_g : TransducerMode) (L_g : List TokL) (R_g : List TokR),
        512 ≤ n_grow ∧ n_grow ≤ 2048 ∧
        iterTransducerMacro stepMacro n_grow (m₀, L₀, R₀) = some (m_g, L_g, R_g) ∧
        20 ≤ L_g.length + R_g.length) ∧
      (∀ m : TransducerMode, ∃ (n_m : ℕ) (L_m : List TokL) (R_m : List TokR),
        n_m ≤ 256 ∧
        iterTransducerMacro stepMacro n_m (m₀, L₀, R₀) = some (m, L_m, R_m)) ∧
      (∀ t : TokL, ∃ (n_t : ℕ) (m_t : TransducerMode) (L_t : List TokL) (R_t : List TokR),
        n_t ≤ 256 ∧
        iterTransducerMacro stepMacro n_t (m₀, L₀, R₀) = some (m_t, L_t, R_t) ∧
        t ∈ L_t) ∧
      (∀ t : TokR, ∃ (n_t : ℕ) (m_t : TransducerMode) (L_t : List TokL) (R_t : List TokR),
        n_t ≤ 256 ∧
        iterTransducerMacro stepMacro n_t (m₀, L₀, R₀) = some (m_t, L_t, R_t) ∧
        t ∈ R_t) ∧
      ((∃ (m_exit : TransducerMode) (tL_exit : TokL) (exitNext : List TokL),
          exitNext.Nodup ∧ exitNext ≠ [] ∧
          (∀ R : List TokR, (stepMacro m_exit [tL_exit] R).isSome) ∧
          (∀ m L R,
            stepMacro m L R = none ↔
              (m = m_exit ∧ ∃ t₂ L'', t₂ ∈ exitNext ∧ L = tL_exit :: t₂ :: L'')) ∧
          (∀ t₂ ∈ exitNext, ∀ R : List TokR, ∃ cfg_h,
            ReachesPlus M (evalTransducerCfg m_exit [tL_exit, t₂] R) cfg_h ∧
              (step M cfg_h).isNone) ∧
          (∀ t₂ ∈ exitNext, ∃ sfx : List TokL, sfx.length ≤ 2 ∧
            ∀ (L'' : List TokL) (R : List TokR), ∃ cfg_h,
              ReachesPlus M (evalTransducerCfg m_exit (tL_exit :: t₂ :: (sfx ++ L'')) R) cfg_h ∧
                (step M cfg_h).isNone)) ∨
        (∃ (m_exit : TransducerMode) (tR_exit : TokR) (exitNext : List TokR),
          exitNext.Nodup ∧ exitNext ≠ [] ∧
          (∀ L : List TokL, (stepMacro m_exit L [tR_exit]).isSome) ∧
          (∀ m L R,
            stepMacro m L R = none ↔
              (m = m_exit ∧ ∃ t₂ R'', t₂ ∈ exitNext ∧ R = tR_exit :: t₂ :: R'')) ∧
          (∀ t₂ ∈ exitNext, ∀ L : List TokL, ∃ cfg_h,
            ReachesPlus M (evalTransducerCfg m_exit L [tR_exit, t₂]) cfg_h ∧
              (step M cfg_h).isNone) ∧
          (∀ t₂ ∈ exitNext, ∃ sfx : List TokR, sfx.length ≤ 2 ∧
            ∀ (L : List TokL) (R'' : List TokR), ∃ cfg_h,
              ReachesPlus M (evalTransducerCfg m_exit L (tR_exit :: t₂ :: (sfx ++ R''))) cfg_h ∧
                (step M cfg_h).isNone))) ∧
      (∃ (m_lr m_rl : TransducerMode) (tL tL' : TokL) (tR tR' : TokR) (s₁ s₂ s₃ s₄ : ℕ),
        1 ≤ s₁ ∧ s₁ ≤ 4 ∧ 1 ≤ s₂ ∧ s₂ ≤ 4 ∧
        1 ≤ s₃ ∧ s₃ ≤ 4 ∧ 1 ≤ s₄ ∧ s₄ ≤ 4 ∧
        2 ≤ (wordL tL).length ∧ 2 ≤ (wordR tR).length ∧
        2 ≤ (wordL tL').length ∧ 2 ≤ (wordR tR').length ∧
        (((wordL tL) ^ s₁).reverse ≠ (wordR tR) ^ s₂ ∨
          ((wordR tR') ^ s₃).reverse ≠ (wordL tL') ^ s₄) ∧
        (wordL tL ≠ wordL tL' ∨ wordR tR ≠ wordR tR' ∨ s₁ ≠ s₂ ∨ s₃ ≠ s₄) ∧
        (∃ (n_lr : ℕ) (L_lr : List TokL) (R_lr : List TokR),
          n_lr ≤ 256 ∧
          iterTransducerMacro stepMacro n_lr (m₀, L₀, R₀) = some (m_lr, L_lr, R_lr) ∧
          L_lr.take (2 * s₁) = List.replicate (2 * s₁) tL) ∧
        (∃ (n_rl : ℕ) (L_rl : List TokL) (R_rl : List TokR),
          n_rl ≤ 256 ∧
          iterTransducerMacro stepMacro n_rl (m₀, L₀, R₀) = some (m_rl, L_rl, R_rl) ∧
          R_rl.take (2 * s₃) = List.replicate (2 * s₃) tR') ∧
        (∀ (n : ℕ) (L : List TokL) (R : List TokR),
          ReachesPlus M
            (evalTransducerCfg m_lr (List.replicate (s₁ * (n + 1)) tL ++ L) R)
            (evalTransducerCfg m_lr L (List.replicate (s₂ * (n + 1)) tR ++ R))) ∧
        (∀ (n : ℕ) (L : List TokL) (R : List TokR),
          ReachesPlus M
            (evalTransducerCfg m_rl L (List.replicate (s₃ * (n + 1)) tR' ++ R))
            (evalTransducerCfg m_rl (List.replicate (s₄ * (n + 1)) tL' ++ L) R)))

section
universe u v w x y

/-- Specification for one half-tape of a word-run stack with `numRegs` (`≤ 2`) bottom
    accumulator registers. -/
structure WordStackSpec (Γ : Type u) (Tok : Type v) (numRegs : ℕ) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ
  regWord : Fin numRegs → List Γ

/-- Encodes `m` accumulator registers `(rw 0 ^ r 0) +> ... +> tail`. -/
def encRegsAux {Γ : Type u} [Inhabited Γ] :
    (m : ℕ) → (Fin m → List Γ) → (Fin m → ℕ) → ListBlank Γ → ListBlank Γ
  | 0, _, _, tail => tail
  | m + 1, rw, r, tail =>
      ListBlank.append ((rw 0) ^ (r 0))
        (encRegsAux m (fun i => rw i.succ) (fun i => r i.succ) tail)

/-- Encodes the bottom accumulator registers + `base` of a `WordStackSpec`. -/
def encRegs {Γ : Type u} {Tok : Type v} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) : ListBlank Γ :=
  encRegsAux numRegs spec.regWord regs (ListBlank.append spec.base default)

/-- Encodes a word-run stack `List (Tok × ℕ)` on top of `encRegs spec regs`:
    `encHalf spec regs ((t, d) :: rest) =
      ListBlank.append ((word t)^(stride t * d + offset t)) (encHalf spec regs rest)`. -/
def encHalf {Γ : Type u} {Tok : Type v} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) :
    List (Tok × ℕ) → ListBlank Γ
  | [] => encRegs spec regs
  | (t, d) :: rest =>
      ListBlank.append ((spec.word t) ^ (spec.stride t * d + spec.offset t))
        (encHalf spec regs rest)

/-- Exact encoded symbol length of a single word-run frame `(t, d)`. -/
def frameBitLen {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (f : Tok × ℕ) : ℕ :=
  (spec.word f.1).length * (spec.stride f.1 * f.2 + spec.offset f.1)

/-- Encoded symbol length of the active top frame (`0` on empty stack `[]`). -/
def topFrameBitLen {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → ℕ
  | [] => 0
  | f :: _ => frameBitLen spec f

/-- Total encoded symbol length across all frames of `xs`. -/
def stackBitLen {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → ℕ
  | [] => 0
  | f :: rest => frameBitLen spec f + stackBitLen spec rest

/-- Total encoded symbol length of the bottom accumulator registers. -/
def regsBitLenAux {Γ : Type u} : (m : ℕ) → (Fin m → List Γ) → (Fin m → ℕ) → ℕ
  | 0, _, _ => 0
  | m + 1, rw, r => (rw 0).length * r 0 + regsBitLenAux m (fun i => rw i.succ) (fun i => r i.succ)

/-- Prefix length of a `HalfTapeView`. -/
def viewPrefixLen {Γ : Type u} (v : HalfTapeView Γ) : ℕ :=
  HalfTapeView.casesOn (motive := fun _ => ℕ) v List.length List.length

/-- Prefix-extensible non-surjectivity of a family of half-tapes `enc s` (`s` ranging over the
    valid states): every finite window of every valid half-tape extends to a half-tape that no
    valid state encodes, i.e. the image has empty interior in the prefix topology. A
    bounded-prefix restriction such as "the head cell is `0`" never satisfies it, so a family
    certified by it carries a genuine unbounded grammar rather than a renaming of the raw tape. -/
def IsNowhereDenseFamily {Γ : Type u} {S : Type v} [Inhabited Γ]
    (Valid : S → Prop) (enc : S → ListBlank Γ) : Prop :=
  ∀ s, Valid s → ∀ n : ℕ, ∃ bad : ListBlank Γ,
    (∀ i, i < n → bad.nth i = (enc s).nth i) ∧ ∀ s', Valid s' → enc s' ≠ bad

/-- Full symbolic state of a two-sided word-run stack + accumulator system. -/
structure WordSysState (Mode : Type u) (TokL : Type v) (TokR : Type w)
    (numRegsL numRegsR : ℕ) where
  mode : Mode
  regsL : Fin numRegsL → ℕ
  regsR : Fin numRegsR → ℕ
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)

/-- Total active bit-length of both stacks and registers in `s`. -/
def totalSystemBitLen {Γ : Type u} {Mode : Type v} {TokL : Type w} {TokR : Type x}
    {numRegsL numRegsR : ℕ}
    (specL : WordStackSpec Γ TokL numRegsL)
    (specR : WordStackSpec Γ TokR numRegsR)
    (s : WordSysState Mode TokL TokR numRegsL numRegsR) : ℕ :=
  stackBitLen specL s.L + stackBitLen specR s.R +
    regsBitLenAux numRegsL specL.regWord s.regsL +
    regsBitLenAux numRegsR specR.regWord s.regsR

/-- Every `Mode` evaluates `s` as a fixed control state `q` and bounded `HalfTapeView`s
    (`≤ 8`-symbol prefixes) of `encHalf specL s.regsL s.L` and `encHalf specR s.regsR s.R`. -/
def IsValidWordModes {Γ : Type u} {Λ : Type v} {Mode : Type w} {TokL : Type x} {TokR : Type y}
    [Inhabited Γ] [OfNat Γ 0]
    {numRegsL numRegsR : ℕ}
    (specL : WordStackSpec Γ TokL numRegsL)
    (specR : WordStackSpec Γ TokR numRegsR)
    (evalCfg : WordSysState Mode TokL TokR numRegsL numRegsR → Cfg Γ Λ) : Prop :=
  ∀ m : Mode, ∃ (q : Λ) (vL vR : HalfTapeView Γ),
    viewPrefixLen vL ≤ 8 ∧
    viewPrefixLen vR ≤ 8 ∧
    ((∀ rL rR L R,
        evalCfg ⟨m, rL, rR, L, R⟩ =
          ⟨some q, ⟨(0 : Γ), applyView vL (encHalf specL rL L),
            applyView vR (encHalf specR rR R)⟩⟩) ∨
     (∀ rL rR L R,
        evalCfg ⟨m, rL, rR, L, R⟩ =
          Cfg.headLeft q (applyView vL (encHalf specL rL L)) (applyView vR (encHalf specR rR R))) ∨
     (∀ rL rR L R,
        evalCfg ⟨m, rL, rR, L, R⟩ =
          Cfg.headRight q (applyView vL (encHalf specL rL L)) (applyView vR (encHalf specR rR R))))

/-- Iterates a partial macro-transition `stepMacro : S → Option S` for `k` macro-steps. -/
def iterWordMacro {S : Type u} (stepMacro : S → Option S) : ℕ → S → Option S
  | 0, s => some s
  | k + 1, s =>
      match stepMacro s with
      | none => none
      | some s' => iterWordMacro stepMacro k s'

/-- `PreservesOrGrows spec xs xs'` holds when `xs` is NOT net-drained above a shared suffix `rest`:
    `xs = u ++ rest` and `xs' = pfx ++ rest` with `stackBitLen spec u ≤ stackBitLen spec pfx`. -/
def PreservesOrGrows {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (xs xs' : List (Tok × ℕ)) : Prop :=
  ∃ u pfx rest,
    xs = u ++ rest ∧
    xs' = pfx ++ rest ∧
    stackBitLen spec u ≤ stackBitLen spec pfx

/-- `DrainsTop spec xs xs'` holds whenever the transition `xs ↦ xs'` net-drains encoded bits
    from the stack (`¬ PreservesOrGrows spec xs xs'`). -/
def DrainsTop {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (xs xs' : List (Tok × ℕ)) : Prop :=
  ¬ PreservesOrGrows spec xs xs'

/-- `PopsTop xs xs'` holds when the active top frame `f` of `xs = f :: xs'` is
    completely popped. -/
def PopsTop {Tok : Type u} (xs xs' : List (Tok × ℕ)) : Prop :=
  ∃ f, xs = f :: xs'

/-- `DrainsTopFrame spec xs xs'` holds when the active top frame `f` of `xs = f :: rest`
    is popped or replaced by at most an `8`-bit remainder prefix `pfx` (`xs' = pfx ++ rest`). -/
def DrainsTopFrame {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (xs xs' : List (Tok × ℕ)) : Prop :=
  ∃ f pfx rest,
    xs = f :: rest ∧
    xs' = pfx ++ rest ∧
    stackBitLen spec pfx ≤ 8

/-- Strict frame-length progress law over `WordSysState`. -/
def StrictFrameProgress {Γ : Type u} {Mode : Type v} {TokL : Type w} {TokR : Type x}
    {numRegsL numRegsR : ℕ}
    (specL : WordStackSpec Γ TokL numRegsL)
    (specR : WordStackSpec Γ TokR numRegsR)
    (s s' : WordSysState Mode TokL TokR numRegsL numRegsR) (n : ℕ) : Prop :=
  1 ≤ n ∧
  (DrainsTop specL s.L s'.L → 2 ≤ topFrameBitLen specL s.L → 2 ≤ n) ∧
  (DrainsTop specR s.R s'.R → 2 ≤ topFrameBitLen specR s.R → 2 ≤ n) ∧
  (PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n) ∧
  (PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n)

/-- Side selector (`leftSide` vs `rightSide`) for orbit-exercised run-drain witnesses. -/
inductive StackSide
  | leftSide
  | rightSide

/-- Every pair of adjacent frames on the stack has distinct token constructors (`t₁ ≠ t₂`). -/
def AdjacentDistinctTok {Tok : Type u} : List (Tok × ℕ) → Prop
  | [] => True
  | [_] => True
  | (t₁, _) :: (t₂, d₂) :: rest => t₁ ≠ t₂ ∧ AdjacentDistinctTok ((t₂, d₂) :: rest)

/-- Canonical merged word-run frame discipline. -/
def MergedRunFrames {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → Prop
  | [] => True
  | [(t, d)] => spec.stride t = 0 → d = 0
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      (spec.stride t₁ = 0 → d₁ = 0) ∧
      (1 ≤ spec.stride t₁ → t₁ ≠ t₂) ∧
      MergedRunFrames spec ((t₂, d₂) :: rest)

/-- Non-blank bottom-anchor discipline. -/
def AnchoredFrames {k numRegs : ℕ} {Tok : Type u}
    (spec : WordStackSpec (Fin (k + 2)) Tok numRegs) : List (Tok × ℕ) → Prop
  | [] => True
  | [(t, _)] => (∃ x ∈ spec.word t, x ≠ 0) ∨ (∃ x ∈ spec.base, x ≠ 0)
  | _ :: f₂ :: rest => AnchoredFrames spec (f₂ :: rest)

/-- Boundary-aligned H4 run-pair side discipline when `encHalf` is universal (`kraftSum = B^M`). -/
def IsBoundaryAlignedSide {Γ : Type u} {Λ : Type v} {Mode : Type w} {TokL : Type x}
    {TokR : Type y} [Inhabited Γ] [OfNat Γ 0]
    {numRegsL numRegsR : ℕ}
    (side : StackSide)
    (specL : WordStackSpec Γ TokL numRegsL)
    (specR : WordStackSpec Γ TokR numRegsR)
    (ValidState : WordSysState Mode TokL TokR numRegsL numRegsR → Prop)
    (evalCfg : WordSysState Mode TokL TokR numRegsL numRegsR → Cfg Γ Λ) : Prop :=
  match side with
  | .leftSide =>
      numRegsL = 0 ∧
      specL.base = [] ∧
      (∀ t : TokL, (specL.word t).length = 1 ∧ specL.stride t = 1 ∧ specL.offset t = 1) ∧
      (∀ s, ValidState s → AdjacentDistinctTok s.L) ∧
      (∀ m : Mode, ∃ (q : Λ) (vR : HalfTapeView Γ),
        viewPrefixLen vR ≤ 8 ∧
        ((∀ rL rR L R, evalCfg ⟨m, rL, rR, L, R⟩ =
            ⟨some q, ⟨(0 : Γ), encHalf specL rL L, applyView vR (encHalf specR rR R)⟩⟩) ∨
         (∀ rL rR L R, evalCfg ⟨m, rL, rR, L, R⟩ =
            Cfg.headLeft q (encHalf specL rL L) (applyView vR (encHalf specR rR R))) ∨
         (∀ rL rR L R, evalCfg ⟨m, rL, rR, L, R⟩ =
            Cfg.headRight q (encHalf specL rL L) (applyView vR (encHalf specR rR R)))))
  | .rightSide =>
      numRegsR = 0 ∧
      specR.base = [] ∧
      (∀ t : TokR, (specR.word t).length = 1 ∧ specR.stride t = 1 ∧ specR.offset t = 1) ∧
      (∀ s, ValidState s → AdjacentDistinctTok s.R) ∧
      (∀ m : Mode, ∃ (q : Λ) (vL : HalfTapeView Γ),
        viewPrefixLen vL ≤ 8 ∧
        ((∀ rL rR L R, evalCfg ⟨m, rL, rR, L, R⟩ =
            ⟨some q, ⟨(0 : Γ), applyView vL (encHalf specL rL L), encHalf specR rR R⟩⟩) ∨
         (∀ rL rR L R, evalCfg ⟨m, rL, rR, L, R⟩ =
            Cfg.headLeft q (applyView vL (encHalf specL rL L)) (encHalf specR rR R)) ∨
         (∀ rL rR L R, evalCfg ⟨m, rL, rR, L, R⟩ =
            Cfg.headRight q (applyView vL (encHalf specL rL L)) (encHalf specR rR R))))

/-- Closed Invariant-Relative Word-Run Stack Reduction (`HasWordRunReduction`). -/
def HasWordRunReduction {k : ℕ} {Λ : Type u} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (Mode TokL TokR : Type)
    (numRegsL numRegsR : ℕ)
    (specL : WordStackSpec (Fin (k + 2)) TokL numRegsL)
    (specR : WordStackSpec (Fin (k + 2)) TokR numRegsR)
    (ValidState : WordSysState Mode TokL TokR numRegsL numRegsR → Prop)
    (evalCfg : WordSysState Mode TokL TokR numRegsL numRegsR → Cfg (Fin (k + 2)) Λ)
    (stepMacro : WordSysState Mode TokL TokR numRegsL numRegsR →
      Option (WordSysState Mode TokL TokR numRegsL numRegsR)),
    numRegsL ≤ 2 ∧ numRegsR ≤ 2 ∧
    specL.base.length ≤ 8 ∧ specR.base.length ≤ 8 ∧
    Function.Injective specL.word ∧ Function.Injective specR.word ∧
    (∀ i : Fin numRegsL, 1 ≤ (specL.regWord i).length ∧ (specL.regWord i).length ≤ 8 ∧
      (∃ x ∈ specL.regWord i, x ≠ 0)) ∧
    (∀ i : Fin numRegsR, 1 ≤ (specR.regWord i).length ∧ (specR.regWord i).length ≤ 8 ∧
      (∃ x ∈ specR.regWord i, x ≠ 0)) ∧
    (∃ modes : List Mode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : Mode, m ∈ modes) ∧
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        (1 ≤ specL.stride t → ∃ x ∈ specL.word t, x ≠ 0)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        (1 ≤ specR.stride t → ∃ x ∈ specR.word t, x ≠ 0))) ∧
    IsValidWordModes specL specR evalCfg ∧
    (∀ s, ValidState s →
      MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
      AnchoredFrames specL s.L ∧ AnchoredFrames specR s.R) ∧
    IsNowhereDenseFamily ValidState (fun s => encHalf specL s.regsL s.L) ∧
    IsNowhereDenseFamily ValidState (fun s => encHalf specR s.regsR s.R) ∧
    (∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ReachesIn M n (evalCfg s) (evalCfg s')) ∧
    (∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ReachesIn M n_h (evalCfg s) cfg_h ∧ (step M cfg_h).isNone) ∧
    (∃ s_depth : ℕ → WordSysState Mode TokL TokR numRegsL numRegsR,
      ∀ D : ℕ, ValidState (s_depth D) ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length) ∧
    ∃ s₀ : WordSysState Mode TokL TokR numRegsL numRegsR,
      ValidState s₀ ∧
      s₀.L.length + s₀.R.length ≤ 4 ∧
      ReachesPlus M (init []) (evalCfg s₀) ∧
      (∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : WordSysState Mode TokL TokR numRegsL numRegsR),
        64 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 2048 ∧
        iterWordMacro stepMacro n_grow1 s₀ = some s_g1 ∧
        iterWordMacro stepMacro n_grow2 s₀ = some s_g2 ∧
        32 ≤ totalSystemBitLen specL specR s_g1 ∧
        totalSystemBitLen specL specR s_g1 + 32 ≤ totalSystemBitLen specL specR s_g2 ∧
        2 ≤ s_g1.L.length + s_g1.R.length ∧
        4 ≤ s_g1.L.length + s_g1.R.length + numRegsL + numRegsR) ∧
      (∃ (k_d1 k_d2 b₁ b₂ : ℕ)
          (s_d1 s_d1' s_d2 s_d2' : WordSysState Mode TokL TokR numRegsL numRegsR),
        64 ≤ k_d1 ∧ k_d1 < k_d2 ∧ k_d2 ≤ 2048 ∧
        26 ≤ b₁ ∧ b₁ < b₂ ∧
        iterWordMacro stepMacro k_d1 s₀ = some s_d1 ∧ stepMacro s_d1 = some s_d1' ∧
        iterWordMacro stepMacro k_d2 s₀ = some s_d2 ∧ stepMacro s_d2 = some s_d2' ∧
        ((s_d1'.regsL = s_d1.regsL ∧ PopsTop s_d1.L s_d1'.L ∧ b₁ = topFrameBitLen specL s_d1.L) ∨
         (s_d1'.regsR = s_d1.regsR ∧ PopsTop s_d1.R s_d1'.R ∧ b₁ = topFrameBitLen specR s_d1.R)) ∧
        ((s_d2'.regsL = s_d2.regsL ∧ PopsTop s_d2.L s_d2'.L ∧ b₂ = topFrameBitLen specL s_d2.L) ∨
         (s_d2'.regsR = s_d2.regsR ∧ PopsTop s_d2.R s_d2'.R ∧ b₂ = topFrameBitLen specR s_d2.R))) ∧
      (numRegsL = 0 → ∃ (k_L : ℕ) (s_L s_L' : WordSysState Mode TokL TokR numRegsL numRegsR),
        64 ≤ k_L ∧ k_L ≤ 2048 ∧
        iterWordMacro stepMacro k_L s₀ = some s_L ∧ stepMacro s_L = some s_L' ∧
        s_L'.regsL = s_L.regsL ∧ PopsTop s_L.L s_L'.L ∧ 18 ≤ topFrameBitLen specL s_L.L) ∧
      (numRegsR = 0 → ∃ (k_R : ℕ) (s_R s_R' : WordSysState Mode TokL TokR numRegsL numRegsR),
        64 ≤ k_R ∧ k_R ≤ 2048 ∧
        iterWordMacro stepMacro k_R s₀ = some s_R ∧ stepMacro s_R = some s_R' ∧
        s_R'.regsR = s_R.regsR ∧ PopsTop s_R.R s_R'.R ∧ 18 ≤ topFrameBitLen specR s_R.R) ∧
      (∀ i : Fin numRegsL, ∃ (n_reg : ℕ) (s_reg : WordSysState Mode TokL TokR numRegsL numRegsR),
        n_reg ≤ 2048 ∧ iterWordMacro stepMacro n_reg s₀ = some s_reg ∧ 2 ≤ s_reg.regsL i) ∧
      (∀ i : Fin numRegsR, ∃ (n_reg : ℕ) (s_reg : WordSysState Mode TokL TokR numRegsL numRegsR),
        n_reg ≤ 2048 ∧ iterWordMacro stepMacro n_reg s₀ = some s_reg ∧ 2 ≤ s_reg.regsR i) ∧
      (∀ m : Mode, ∃ (n_m : ℕ) (s_m : WordSysState Mode TokL TokR numRegsL numRegsR),
        n_m ≤ 256 ∧ iterWordMacro stepMacro n_m s₀ = some s_m ∧ s_m.mode = m) ∧
      (∀ t : TokL, ∃ (n_t : ℕ) (s_t : WordSysState Mode TokL TokR numRegsL numRegsR) (d : ℕ),
        n_t ≤ 2048 ∧ iterWordMacro stepMacro n_t s₀ = some s_t ∧ (t, d) ∈ s_t.L) ∧
      (∀ t : TokR, ∃ (n_t : ℕ) (s_t : WordSysState Mode TokL TokR numRegsL numRegsR) (d : ℕ),
        n_t ≤ 2048 ∧ iterWordMacro stepMacro n_t s₀ = some s_t ∧ (t, d) ∈ s_t.R) ∧
      ((∃ (t_run : TokL) (s_fam : ℕ → WordSysState Mode TokL TokR numRegsL numRegsR),
          1 ≤ specL.stride t_run ∧
          (∃ n_r s_r d_r, n_r ≤ 2048 ∧ iterWordMacro stepMacro n_r s₀ = some s_r ∧
            1 ≤ d_r ∧ (t_run, d_r) ∈ s_r.L) ∧
          (∀ d : ℕ, ValidState (s_fam d) ∧
            (∃ d₀ rest, d ≤ d₀ ∧ (s_fam d).L = (t_run, d₀) :: rest) ∧
            (∃ s', stepMacro (s_fam d) = some s' ∧ PopsTop (s_fam d).L s'.L ∧
              topFrameBitLen specL (s_fam d).L ≤ totalSystemBitLen specL specR s' + 8))) ∨
       (∃ (t_run : TokR) (s_fam : ℕ → WordSysState Mode TokL TokR numRegsL numRegsR),
          1 ≤ specR.stride t_run ∧
          (∃ n_r s_r d_r, n_r ≤ 2048 ∧ iterWordMacro stepMacro n_r s₀ = some s_r ∧
            1 ≤ d_r ∧ (t_run, d_r) ∈ s_r.R) ∧
          (∀ d : ℕ, ValidState (s_fam d) ∧
            (∃ d₀ rest, d ≤ d₀ ∧ (s_fam d).R = (t_run, d₀) :: rest) ∧
            (∃ s', stepMacro (s_fam d) = some s' ∧ PopsTop (s_fam d).R s'.R ∧
              topFrameBitLen specR (s_fam d).R ≤ totalSystemBitLen specL specR s' + 8))))

end

universe u v

/-- Segmented Half-Tape Region Descriptor (`SegRegionKind`). -/
inductive SegRegionKind (Γ : Type u) where
  | reg (blk : List Γ) (val : ℕ)
  | wordRun (frames : List (List Γ × ℕ))
  | finWord (words : List (List Γ))
  | gadget (w : List Γ)

/-- Evaluates a single `SegRegionKind Γ` into its `List Γ` bit-segment. -/
def evalSegRegion {Γ : Type u} : SegRegionKind Γ → List Γ
  | .reg blk v => blk ^ v
  | .wordRun [] => []
  | .wordRun ((w, m) :: rest) => (w ^ m) ++ evalSegRegion (.wordRun rest)
  | .finWord [] => []
  | .finWord (w :: ws) => w ++ evalSegRegion (.finWord ws)
  | .gadget w => w

/-- Evaluates a `≤ 3`-region segmented half-tape `List (SegRegionKind Γ)` onto `default`. -/
def evalSegmentedHalf {Γ : Type u} [Inhabited Γ] : List (SegRegionKind Γ) → ListBlank Γ
  | [] => default
  | reg :: rest => ListBlank.append (evalSegRegion reg) (evalSegmentedHalf rest)

/-- Structural well-formedness for a `SegRegionKind`: non-empty periodic/word blocks, bounded
    `.gadget` literals (`w.length ≤ 16`), and no full single-symbol raw alphabet wrapping inside
    `.wordRun` / `.finWord`. -/
def SegRegionKind.WellFormed {Γ : Type u} : SegRegionKind Γ → Prop
  | .reg blk _ => blk ≠ []
  | .wordRun frames =>
      (∀ p ∈ frames, p.1 ≠ []) ∧ ¬ ∀ b : Γ, ∃ p ∈ frames, p.1 = [b]
  | .finWord words =>
      (∀ w ∈ words, w ≠ []) ∧ ¬ ∀ b : Γ, [b] ∈ words
  | .gadget w => w.length ≤ 16

/-- `IsNowhereDenseFamily` for the evaluated segmented half-tapes `evalSegmentedHalf (segs s)`. -/
def IsNowhereDenseHalf {Γ : Type u} {S : Type v} [Inhabited Γ]
    (Valid : S → Prop) (segs : S → List (SegRegionKind Γ)) : Prop :=
  IsNowhereDenseFamily Valid (fun s => evalSegmentedHalf (segs s))

/-- Closed `≤ 3`-region segmented transition system on an explicit `(SegState, Mode)` carrier. -/
def IsClosedSegmentedSystem {k : ℕ} {Λ : Type u} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ)
    {SegState Mode : Type}
    (modes : List Mode)
    (ValidSeg : SegState → Prop)
    (modeOf : SegState → Mode)
    (segsL segsR : SegState → List (SegRegionKind (Fin (k + 2))))
    (evalCfg : SegState → Cfg (Fin (k + 2)) Λ) : Prop :=
  1 ≤ modes.length ∧ modes.length ≤ 8 ∧ (∀ m : Mode, m ∈ modes) ∧
  (∀ s, ValidSeg s →
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 ∧
    (∀ r ∈ segsL s, r.WellFormed) ∧ (∀ r ∈ segsR s, r.WellFormed)) ∧
  (∀ m : Mode, ∃ (q : Λ) (vL vR : HalfTapeView (Fin (k + 2))),
    viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
    ∀ s, ValidSeg s → modeOf s = m →
      (evalCfg s = ⟨some q, ⟨(0 : Fin (k + 2)),
        applyView vL (evalSegmentedHalf (segsL s)),
        applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
      (evalCfg s = Cfg.headLeft q (applyView vL (evalSegmentedHalf (segsL s)))
        (applyView vR (evalSegmentedHalf (segsR s)))) ∨
      (evalCfg s = Cfg.headRight q (applyView vL (evalSegmentedHalf (segsL s)))
        (applyView vR (evalSegmentedHalf (segsR s))))) ∧
  (IsNowhereDenseHalf ValidSeg segsL ∨ IsNowhereDenseHalf ValidSeg segsR) ∧
  (IsNowhereDenseHalf ValidSeg segsL ∨
    (∀ s, ValidSeg s → ∃ (q : Λ) (vR : ListBlank (Fin (k + 2))),
      (evalCfg s = ⟨some q, ⟨(0 : Fin (k + 2)), evalSegmentedHalf (segsL s), vR⟩⟩) ∨
      (evalCfg s = Cfg.headLeft q (evalSegmentedHalf (segsL s)) vR) ∨
      (evalCfg s = Cfg.headRight q (evalSegmentedHalf (segsL s)) vR))) ∧
  (IsNowhereDenseHalf ValidSeg segsR ∨
    (∀ s, ValidSeg s → ∃ (q : Λ) (vL : ListBlank (Fin (k + 2))),
      (evalCfg s = ⟨some q, ⟨(0 : Fin (k + 2)), vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = Cfg.headLeft q vL (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = Cfg.headRight q vL (evalSegmentedHalf (segsR s))))) ∧
  (∃ s₀, ValidSeg s₀ ∧ ReachesPlus M (init []) (evalCfg s₀)) ∧
  (∀ s, ValidSeg s →
    ∃ cfg', ReachesPlus M (evalCfg s) cfg' ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step M cfg').isNone))

/-- Unifying `≤ 3`-Region Segmented Schema (`HasSegmentedReduction`). At least one half-tape must
    be `IsNowhereDenseHalf`; a half-tape that is not must be boundary-aligned (no hidden view
    prefix), and all regions must be `SegRegionKind.WellFormed`. -/
def HasSegmentedReduction {k : ℕ} {Λ : Type u} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (SegState Mode : Type)
    (modes : List Mode)
    (ValidSeg : SegState → Prop)
    (modeOf : SegState → Mode)
    (segsL segsR : SegState → List (SegRegionKind (Fin (k + 2))))
    (evalCfg : SegState → Cfg (Fin (k + 2)) Λ),
    IsClosedSegmentedSystem M modes ValidSeg modeOf segsL segsR evalCfg

section
universe u₁ v₁ w₁ x₁ y₁

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def IsTrulyNowhereDenseFamily {Γ : Type u₁} {S : Type v₁} [Inhabited Γ]
    (Valid : S → Prop) (enc : S → ListBlank Γ) : Prop :=
  ∀ s, Valid s → ∀ n : ℕ, ∃ ext : List Γ,
    ext ≠ [] ∧
    ∀ s', Valid s' →
      ¬((∀ i, i < n → (enc s').nth i = (enc s).nth i) ∧
        (∀ j (hj : j < ext.length), (enc s').nth (n + j) = ext[j]))

/-- Specification for one half-tape of a guarded stack over finite token alphabet `Tok`. -/
structure GuardedStackSpec (Γ : Type u₁) (Tok : Type v₁) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ

/-- Encodes a guarded stack `List (Tok × ℕ)` onto `spec.base +> default`:
    `encGuardedHalf spec ((t,
        d) :: rest) = (word t)^(stride t * d + offset t) +> encGuardedHalf spec rest`. -/
def encGuardedHalf {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ListBlank Γ :=
  List.rec (spec.base +> default)
    (fun f _ ih => ((spec.word f.1) ^ (spec.stride f.1 * f.2 + spec.offset f.1)) +> ih) xs

theorem encGuardedHalf_nil {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) :
    encGuardedHalf spec [] = spec.base +> default := rfl

theorem encGuardedHalf_cons {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) :
    encGuardedHalf spec ((t, d) :: rest) =
      ((spec.word t) ^ (spec.stride t * d + spec.offset t)) +> encGuardedHalf spec rest := rfl

/-- Exact encoded symbol length of a single guarded stack frame `(t, d)`. -/
def guardedFrameBitLen {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) : ℕ :=
  (spec.word f.1).length * (spec.stride f.1 * f.2 + spec.offset f.1)

/-- Encoded symbol length of the active top frame (`0` on empty stack `[]`). -/
def guardedTopBitLen {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ℕ :=
  List.casesOn xs 0 (fun f _ => guardedFrameBitLen spec f)

theorem guardedTopBitLen_nil {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : guardedTopBitLen spec [] = 0 := rfl

theorem guardedTopBitLen_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    guardedTopBitLen spec (f :: rest) = guardedFrameBitLen spec f := rfl

/-- Total encoded symbol length across all frames of `xs`. -/
def guardedStackBitLen {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ℕ :=
  List.rec 0 (fun f _ ih => guardedFrameBitLen spec f + ih) xs

theorem guardedStackBitLen_nil {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : guardedStackBitLen spec [] = 0 := rfl

theorem guardedStackBitLen_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    guardedStackBitLen spec (f :: rest) =
      guardedFrameBitLen spec f + guardedStackBitLen spec rest := rfl

/-- Canonical symbolic state of a two-sided guarded stack system (`StackMode`, `L`, `R`). -/
structure GuardedStackState (StackMode : Type u₁) (TokL : Type v₁) (TokR : Type w₁) where
  mode : StackMode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)

/-- Total active bit-length across both stacks of `s`. -/
def guardedTotalBitLen {Γ : Type u₁} {StackMode : Type v₁} {TokL : Type w₁} {TokR : Type x₁}
    (specL : GuardedStackSpec Γ TokL)
    (specR : GuardedStackSpec Γ TokR)
    (s : GuardedStackState StackMode TokL TokR) : ℕ :=
  guardedStackBitLen specL s.L + guardedStackBitLen specR s.R

/-- Strips trailing `0` symbols from a mode view prefix or base `v` so blank-tape zeros
    (`v +> default = default`) cannot fabricate phantom cushion bits against an empty tail. -/
def gsDropTrailingZeros {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0] (xs : List Γ) : List Γ :=
  List.rec [] (fun x _ ih => List.casesOn ih (if x = 0 then [] else [x]) (fun _ _ => x :: ih)) xs

theorem gsDropTrailingZeros_nil {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0] :
    gsDropTrailingZeros ([] : List Γ) = [] := rfl

theorem gsDropTrailingZeros_cons {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0]
    (x : Γ) (xs : List Γ) :
    gsDropTrailingZeros (x :: xs) =
      match gsDropTrailingZeros xs with
      | [] => if x = 0 then [] else [x]
      | y :: ys => x :: y :: ys := by
  change List.casesOn (motive := fun _ => List Γ) (gsDropTrailingZeros xs)
      (if x = 0 then [] else [x]) (fun _ _ => x :: gsDropTrailingZeros xs) = _
  cases gsDropTrailingZeros xs <;> rfl

/-- Observable symbol cushion contributed by mode prefix `pfx : List Γ` and `spec.base` in front of
    stack `X : List (Tok × ℕ)`:
    - When `gsDropTrailingZeros spec.base` is non-empty (`base' ≠ []`), `spec.base` carries a
      non-zero anchor so every cell of `pfx` is observable regardless of `X`
      (`pfx.length + base'.length`);
    - When `spec.base` is all-zero (`gsDropTrailingZeros spec.base = []`),
        `pfx = []` contributes `0`
      definitionally; when `X = []`, trailing zeros of `pfx` merge into `default` so only
      `(gsDropTrailingZeros pfx).length` symbols are observable; when `X ≠ []`
      (`GuardedAnchoredFrames` guarantees a non-zero symbol in `X`), every cell of `pfx` is
      observable (`pfx.length`).
    Equivalently:
    - `gsEffCushionLen spec pfx [] = (gsDropTrailingZeros (pfx ++ spec.base)).length`, and
    - `gsEffCushionLen spec pfx (_ :: _) = pfx.length + (gsDropTrailingZeros spec.base).length`
      (also trimming trailing zeros of `spec.base` so an all-zero or trailing-zero `spec.base`
      cannot fabricate phantom cushion bits when transitioning `[] ↦ _ :: _`). -/
def gsEffCushionLen {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ] [OfNat Γ 0]
    (spec : GuardedStackSpec Γ Tok) (pfx : List Γ) (X : List (Tok × ℕ)) : ℕ :=
  match gsDropTrailingZeros spec.base with
  | [] =>
      match pfx, X with
      | [], _ => 0
      | _, [] => (gsDropTrailingZeros pfx).length
      | _, _ :: _ => pfx.length
  | base' => pfx.length + base'.length

/-- Physical tape-head movement direction `Dir` executed by `M` in a single raw step from `cfg`
    (`none` if `cfg` halts). -/
def gsStepMoveDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) : Option Dir :=
  Cfg.casesOn c fun q T => Option.casesOn q none (fun q => (M q T.1).map fun p => p.2.dir)

theorem gsStepMoveDir_none {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (T : Tape Γ) : gsStepMoveDir M ⟨none, T⟩ = none := rfl

theorem gsStepMoveDir_some {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (q : Λ) (T : Tape Γ) :
    gsStepMoveDir M ⟨some q, T⟩ = (M q T.1).map fun p => p.2.dir := rfl

/-- `GSFinalStepDir M c n d` holds when the final raw transition `(n - 1 → n)` of an `n`-step
    execution from `c` physically moves the tape head in direction `d : Dir`, preventing purely
    unidirectional TMs from spoofing a `dirFlip` bounce via `<{{q}}` vs `{{q}}>` syntax. -/
def GSFinalStepDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) (d : Dir) : Prop :=
  ∃ c_prev, multiStep M c (n - 1) = some c_prev ∧ gsStepMoveDir M c_prev = some d

/-- Every `StackMode` evaluates `⟨m, L, R⟩` as a fixed control state `q` and bounded
    `HalfTapeView.id` prefixes (`≤ 8` symbols) of `encGuardedHalf specL L` and
    `encGuardedHalf specR R`, kernel-tying the head orientation `modeIsRight m : Bool` and
    concrete mode-prefix lists `modePfxL m, modePfxR m : List Γ` directly to `evalStackCfg`
    so `gsEffCushionLen` trims phantom blank-tape trailing zeros:
    - `<{{q}}` fixes `modeIsRight m = false`, `modePfxL m = pfxL`, `modePfxR m = pfxR`;
    - `{{q}}>` fixes `modeIsRight m = true`, `modePfxL m = pfxL`, `modePfxR m = pfxR`;
    - explicit head-bit `⟨some q, ⟨b, ...⟩⟩` modes prepend the head symbol `b` onto the active
      side's prefix (`modePfxR m = b :: pfxR` when `modeIsRight m = true`, or
      `modePfxL m = b :: pfxL` when `modeIsRight m = false`), so a blank head symbol `b = 0`
      against an empty stack (`[0] +> default = default`) collapses to `0` observable cushion bits
      under `gsEffCushionLen` rather than inflating the cushion by `+1`. -/
def IsValidGuardedStackModes {Γ : Type u₁} {Λ : Type v₁} {StackMode : Type w₁}
    {TokL : Type x₁} {TokR : Type y₁} [Inhabited Γ]
    (specL : GuardedStackSpec Γ TokL)
    (specR : GuardedStackSpec Γ TokR)
    (modeIsRight : StackMode → Bool)
    (modePfxL modePfxR : StackMode → List Γ)
    (evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg Γ Λ) : Prop :=
  ∀ m : StackMode, ∃ (q : Λ) (pfxL pfxR : List Γ),
    let vL : HalfTapeView Γ := .id pfxL
    let vR : HalfTapeView Γ := .id pfxR
    pfxL.length ≤ 8 ∧
    pfxR.length ≤ 8 ∧
    ((modeIsRight m = false ∧
        modePfxL m = pfxL ∧ modePfxR m = pfxR ∧
        ∀ L R,
          evalStackCfg ⟨m, L, R⟩ =
            (applyView vL (encGuardedHalf specL L)) <{{q}}
              (applyView vR (encGuardedHalf specR R))) ∨
     (modeIsRight m = true ∧
        modePfxL m = pfxL ∧ modePfxR m = pfxR ∧
        ∀ L R,
          evalStackCfg ⟨m, L, R⟩ =
            (applyView vL (encGuardedHalf specL L)) {{q}}>
              (applyView vR (encGuardedHalf specR R))) ∨
     (∃ b : Γ,
        ((modeIsRight m = true ∧ modePfxL m = pfxL ∧ modePfxR m = b :: pfxR) ∨
         (modeIsRight m = false ∧ modePfxL m = b :: pfxL ∧ modePfxR m = pfxR)) ∧
        ∀ L R,
          evalStackCfg ⟨m, L, R⟩ =
            ⟨some q, ⟨b, applyView vL (encGuardedHalf specL L),
              applyView vR (encGuardedHalf specR R)⟩⟩))

/-- Iterates a partial guarded-stack macro-transition `stepStack : S → Option S` for `k` steps. -/
def iterGuardedStack {S : Type u₁} (stepStack : S → Option S) (k : ℕ) (s : S) : Option S :=
  Nat.rec (fun s => some s)
    (fun _ ih s => Option.casesOn (stepStack s) none ih) k s

/-- Half-side local update (`GS-3`) decomposing `xs ↦ xs'` against an exact shared suffix `rest`:
    - Case A: Full prefix edit / multi-frame sweep (`u ↦ v` above `rest`, `peeledSameTok = false`).
    - Case B: Repeating frame `(t, d)` (`1 ≤ spec.stride t`) preserved above the exact same suffix
      `rest` (`u ++ (t, d) :: rest ↦ v ++ (t, d') :: rest`, supporting `B_PRE` non-empty prefix
      `u ≠ []`), setting `peeledSameTok = decide (d' < d ∧ 2 ≤ d)`.
    Note: `v.length` is unconstrained here because `wrL + wrR ≤ n + 16` in `UnifiedJBLU` bounds
    emitted bits (and hence frames via `1 ≤ |word t|`), supporting genuine multi-record sweeps
    while still blocking `O(1)`-step frame/push unrolling. -/
def HalfUpdate {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs xs' : List (Tok × ℕ))
    (rd wr : ℕ) (peeledSameTok : Bool) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    rd = guardedStackBitLen spec u ∧ wr = guardedStackBitLen spec v ∧
    peeledSameTok = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    rd = guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length ∧
    wr = guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length ∧
    peeledSameTok = decide (d' < d ∧ 2 ≤ d))

/-- Unified joint-budget local-update anti-peeling law (`UnifiedJBLU`, `GS-3`):
    enforces positive raw step count `1 ≤ n`, exact shared-suffix `HalfUpdate` decompositions on
    both stacks with joint read/write bit budgets `rdL + rdR ≤ n + 16` and `wrL + wrR ≤ n + 16`,
    forbids simultaneous two-sided non-growing repeating-frame peels `¬ (shrinkPeelL ∧ shrinkPeelR)`
    (while allowing an active bounce peel on one side paired with passive compound-token absorption
    that strictly grows bits on the other side), enforces causal same-orientation monotonicity when
    `isRight = isRight'` (active side does not peel a repeating frame and passive side does not
    shrink), and requires signed orientation flips for non-growing repeating-frame peels
    (`peelL = true` requires strict `L` growth or `isRight = false ∧ isRight' = true` with total
    cushion-adjusted `L + R` conservation; `peelR = true` requires strict `R` growth or
    `isRight = true ∧ isRight' = false` with total cushion-adjusted `L + R` conservation). -/
def UnifiedJBLU {Γ : Type u₁} {TokL : Type v₁} {TokR : Type w₁}
    (specL : GuardedStackSpec Γ TokL) (specR : GuardedStackSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (n : ℕ) : Prop :=
  1 ≤ n ∧
  ∃ rdL wrL rdR wrR peelL peelR,
    HalfUpdate specL L L' rdL wrL peelL ∧
    HalfUpdate specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ n + 16 ∧
    wrL + wrR ≤ n + 16 ∧
    ¬ ((peelL = true ∧ ¬ (cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L')) ∧
       (peelR = true ∧ ¬ (cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R'))) ∧
    (isRight = isRight' →
      if isRight then
        (L'
            = []
                ∨ cL + guardedStackBitLen specL L ≤ cL' + guardedStackBitLen specL L')
                ∧ peelR = false
      else
        (R'
            = []
                ∨ cR + guardedStackBitLen specR R ≤ cR' + guardedStackBitLen specR R')
                ∧ peelL = false) ∧
    (peelL = true →
      cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L' ∨
      (isRight = false ∧ isRight' = true ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R')) ∧
    (peelR = true →
      cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R' ∨
      (isRight = true ∧ isRight' = false ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R'))

/-- Non-adjacent zero-stride invariant (`NoAdjStride0`): forbids adjacent `stride = 0` frames
    (`spec.stride t₁ = 0 → spec.stride t₂ ≠ 0`), blocking passive-side fixed-block
    micro-stepping. -/
def NoAdjStride0 {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest True (fun f₂ _ => (spec.stride f₁.1 = 0 → spec.stride f₂.1 ≠ 0) ∧ ih)) xs

theorem NoAdjStride0_nil {Γ : Type u₁} {Tok : Type v₁} (spec : GuardedStackSpec Γ Tok) :
    NoAdjStride0 spec [] = True := rfl

theorem NoAdjStride0_singleton {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) :
    NoAdjStride0 spec [f] = True := rfl

theorem NoAdjStride0_cons_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (t₁ t₂ : Tok) (d₁ d₂ : ℕ) (rest : List (Tok × ℕ)) :
    NoAdjStride0 spec ((t₁, d₁) :: (t₂, d₂) :: rest) =
      ((spec.stride t₁ = 0 → spec.stride t₂ ≠ 0) ∧
        NoAdjStride0 spec ((t₂, d₂) :: rest)) := rfl

/-- Forbids 3 consecutive pairwise-commuting frames (`w₁ ++ w₂ = w₂ ++ w₁ ∧ w₂ ++ w₃ = w₃ ++ w₂`),
    blocking power-alias alternation and unary interleaving while allowing bounded 2-frame parity
    caps. -/
def NoTripleCommute {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      ¬ (spec.word t₁ ++ spec.word t₂ = spec.word t₂ ++ spec.word t₁ ∧
         spec.word t₂ ++ spec.word t₃ = spec.word t₃ ++ spec.word t₂) ∧
      NoTripleCommute spec ((t₂, d₂) :: (t₃, d₃) :: rest)

/-- Structurally recursive, kernel-reducible proper-power check (`decide`/`rfl`-friendly):
    returns `true` iff `w = u^m` for some `m ≥ 2` (`1 ≤ |u| < |w|`, `|u| ∣ |w|`, equivalently
    `w` equals a non-trivial cyclic shift `w.drop p ++ w.take p = w`). -/
def gsIsProperPower {Γ : Type u₁} [DecidableEq Γ] (w : List Γ) : Bool :=
  let n := w.length
  if n < 2 then false
  else
    (List.range (n - 1)).any fun i =>
      let p := i + 1
      n % p == 0 && decide (w.drop p ++ w.take p = w)

/-- Adjacent non-commuting proper-power ban (`NoAdjNonPrimRawNonComm`): no two adjacent frames
    `(t₁, d₁) :: (t₂, d₂)` with non-commuting base words
    (`word t₁ ++ word t₂ ≠ word t₂ ++ word t₁`) may expand to a proper power `u^m` (`m ≥ 2`),
    while preserving commuting length-2 parity pairs. -/
def NoAdjNonPrimRawNonComm {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest True (fun f₂ _ =>
      Prod.casesOn f₁ (fun t₁ d₁ =>
        Prod.casesOn f₂ (fun t₂ d₂ =>
          ¬ (spec.word t₁ ++ spec.word t₂ ≠ spec.word t₂ ++ spec.word t₁ ∧
             gsIsProperPower
               (((spec.word t₁) ^ (spec.stride t₁ * d₁ + spec.offset t₁)) ++
                ((spec.word t₂) ^ (spec.stride t₂ * d₂ + spec.offset t₂))) = true) ∧
          ih)))) xs

/-- 3-token distinct multi-cell proper-power ban (`No3DistinctNonPrimGe2`): no 3 consecutive
    distinct multi-cell tokens (`|word| ≥ 2`) may concatenate to a proper power `u^m` (`m ≥ 2`). -/
def No3DistinctNonPrimGe2 {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      ¬ (2 ≤ (spec.word t₁).length ∧ 2 ≤ (spec.word t₂).length ∧ 2 ≤ (spec.word t₃).length ∧
         t₁ ≠ t₂ ∧ t₂ ≠ t₃ ∧ t₁ ≠ t₃ ∧
         gsIsProperPower (spec.word t₁ ++ spec.word t₂ ++ spec.word t₃) = true) ∧
      No3DistinctNonPrimGe2 spec ((t₂, d₂) :: (t₃, d₃) :: rest)

/-- Canonical merged run-frame discipline for `GuardedStackSpec`: zero-stride tokens carry `d = 0`,
    and positive-stride repeating tokens never appear adjacent to the same token constructor. -/
def GuardedMergedFrames {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest (spec.stride f₁.1 = 0 → f₁.2 = 0)
      (fun f₂ _ => (spec.stride f₁.1 = 0 → f₁.2 = 0) ∧
        (1 ≤ spec.stride f₁.1 → f₁.1 ≠ f₂.1) ∧ ih)) xs

theorem GuardedMergedFrames_nil {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : GuardedMergedFrames spec [] = True := rfl

theorem GuardedMergedFrames_singleton {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (t : Tok) (d : ℕ) :
    GuardedMergedFrames spec [(t, d)] = (spec.stride t = 0 → d = 0) := rfl

theorem GuardedMergedFrames_cons_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (t₁ t₂ : Tok) (d₁ d₂ : ℕ) (rest : List (Tok × ℕ)) :
    GuardedMergedFrames spec ((t₁, d₁) :: (t₂, d₂) :: rest) =
      ((spec.stride t₁ = 0 → d₁ = 0) ∧ (1 ≤ spec.stride t₁ → t₁ ≠ t₂) ∧
        GuardedMergedFrames spec ((t₂, d₂) :: rest)) := rfl

/-- Non-blank bottom-anchor discipline: a non-empty stack cannot end in an all-blank bottom frame
    against a blank `spec.base`, preventing redundant blank-tail padding. -/
def GuardedAnchoredFrames {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest ((∃ x ∈ spec.word f₁.1, x ≠ 0) ∨ (∃ x ∈ spec.base, x ≠ 0))
      (fun _ _ => ih)) xs

theorem GuardedAnchoredFrames_nil {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) :
    GuardedAnchoredFrames spec [] = True := rfl

theorem GuardedAnchoredFrames_singleton {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) (t : Tok) (d : ℕ) :
    GuardedAnchoredFrames spec [(t, d)] =
      ((∃ x ∈ spec.word t, x ≠ 0) ∨ (∃ x ∈ spec.base, x ≠ 0)) := rfl

theorem GuardedAnchoredFrames_cons_cons {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) (f₁ f₂ : Tok × ℕ) (rest : List (Tok × ℕ)) :
    GuardedAnchoredFrames spec (f₁ :: f₂ :: rest) =
      GuardedAnchoredFrames spec (f₂ :: rest) := rfl

/-- Flattens up to `fuel` symbols from consecutive frames whose token word differs from
    `spec.word t_w` (of ANY word length, not just single-cell tokens), stopping immediately at
    the first `t_w` frame. -/
def takeNonTwPrefix {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) : List (Tok × ℕ) → ℕ → List Γ
  | _, 0 => []
  | [], _ => []
  | (t, d) :: rest, fuel =>
      if spec.word t ≠ spec.word t_w then
        let chunk := ((spec.word t) ^ (spec.stride t * d + spec.offset t)).take fuel
        chunk ++ takeNonTwPrefix spec t_w rest (fuel - chunk.length)
      else []

/-- Anti-raw-RLE and anti-cofactoring sliding-window coalescing discipline (`GS-2`, `U-1`, `U-2`):
    no contiguous prefix of non-`t_w` frames up to `3 * |word t_w|` symbols may contain
    `(spec.word t_w) ^ 2` as a contiguous factor (`<:+:`), blocking uncoalesced single-cell runs,
    power-alias alternation, and non-commuting primitive co-factoring (`[0,1,0] ++ [1,0,1]`). -/
def GuardedCoalescedWord {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f rest ih =>
    (¬ ((spec.word t_w ^ 2) <:+:
      takeNonTwPrefix spec t_w (f :: rest) (3 * (spec.word t_w).length))) ∧ ih) xs

theorem GuardedCoalescedWord_nil {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) :
    GuardedCoalescedWord spec t_w [] = True := rfl

theorem GuardedCoalescedWord_cons {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    GuardedCoalescedWord spec t_w (f :: rest) =
      ((¬ ((spec.word t_w ^ 2) <:+:
        takeNonTwPrefix spec t_w (f :: rest) (3 * (spec.word t_w).length))) ∧
       GuardedCoalescedWord spec t_w rest) := rfl

/--
Trusted Definition (`HasGuardedStackReduction`):
`M`'s blank-tape trajectory enters an orbit-closed, structurally guarded two-stack macro-system
`(GuardedStackState StackMode TokL TokR, ValidState, evalStackCfg, stepStack)` satisfying:
1. Finite nullary `StackMode` (`1..8`), `TokL` (`1..8`), `TokR` (`1..8`, `2 ≤ |TokL| + |TokR|`),
   with injective non-empty token words (`length ≤ 8`), positive stride on single-cell tokens
   (`|word t| = 1 → 1 ≤ stride t`, permitting interior `[0]^d` runs while `GuardedAnchoredFrames`
   still bans trailing blank `[0]^d` frames), unconditional mixed-symbol multi-cell words
   (`2 ≤ |word t| → ∃ a b ∈ word t, a ≠ b`, including `stride = 0` tokens), and bounded bases
   (`length ≤ 8`).
2. Bounded half-tape views (`IsValidGuardedStackModes` kernel-tying `modeIsRight`, `modePfxL`, and
   `modePfxR` directly to `evalStackCfg` for stack-aware `gsEffCushionLen` blank-tail trimming),
   global injectivity of `evalStackCfg` across `ValidState`,
   control-state macro-elimination (`∃ q_elim, ∀ s,
       ValidState s → (evalStackCfg s).q ≠ some q_elim`),
   and canonical membership characterization `IsInGuardedStackSystem cfg ↔ ∃ s,
       ValidState s ∧ cfg = evalStackCfg s`.
3. Canonical frame hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`,
   `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`), bilateral
   cylinder-exclusion `IsTrulyNowhereDenseFamily` (`int(cl(E)) = ∅`) on both
   `encGuardedHalf specL s.L` and `encGuardedHalf specR s.R`, and bilateral `(w^2)`-factor-excluding
   `GuardedCoalescedWord`
       (`takeNonTwPrefix`) on designated mixed-symbol multi-cell tokens `tL` and `tR`.
4. Guarded
    simulation (`ValidState s
        → stepStack s = some s' → ValidState s' ∧ UnifiedJBLU ∧ GSFinalStepDir ∧ ⊢^{n}`)
   and exit-gate halting soundness (`ValidState s → stepStack s = none → halts within ≤ 64 steps`).
5. Anti-vacuity (`D ≤ L.length + R.length` on `s_depth D`), anti-1-step-unrolling unbounded
   bit-sweep (`s_sweep`), blank-tape entry (`init_valid` + `init [] ⊢⁺ evalStackCfg s₀`),
   bilateral real-orbit word-run sweeps (`orbit_word_sweep_L` on `tL` and `orbit_word_sweep_R`
   on `tR`), orbit growth, and full `StackMode` coverage within `n_m ≤ 2048` macro-steps. -/
def HasGuardedStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (StackMode TokL TokR : Type)
    (specL : GuardedStackSpec (Fin (k + 2)) TokL)
    (specR : GuardedStackSpec (Fin (k + 2)) TokR)
    (ValidState : GuardedStackState StackMode TokL TokR → Prop)
    (evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ)
    (stepStack : GuardedStackState StackMode TokL TokR →
      Option (GuardedStackState StackMode TokL TokR))
    (IsInGuardedStackSystem : Cfg (Fin (k + 2)) Λ → Prop)
    (modeIsRight : StackMode → Bool)
    (modePfxL modePfxR : StackMode → List (Fin (k + 2)))
    (tL : TokL)
    (tR : TokR),
    specL.base.length ≤ 8 ∧ specR.base.length ≤ 8 ∧
    Function.Injective specL.word ∧ Function.Injective specR.word ∧
    (∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : StackMode, m ∈ modes) ∧
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b))) ∧
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg ∧
    (∀ s₁ s₂, ValidState s₁ → ValidState s₂ → evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂) ∧
    (∀ cfg, IsInGuardedStackSystem cfg ↔ ∃ s, ValidState s ∧ cfg = evalStackCfg s) ∧
    (∀ s, ValidState s →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R) ∧
    IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specL s.L) ∧
    IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specR s.R) ∧
    (2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
      (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
      ∀ s, ValidState s → GuardedCoalescedWord specL tL s.L) ∧
    (2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
      (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
      ∀ s, ValidState s → GuardedCoalescedWord specR tR s.R) ∧
    (∃ q_elim : Λ, ∀ s, ValidState s → (evalStackCfg s).q ≠ some q_elim) ∧
    (∀ s s', ValidState s → stepStack s = some s' →
      ValidState s' ∧ ∃ n,
        UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
          (gsEffCushionLen specL (modePfxL s.mode) s.L)
          (gsEffCushionLen specR (modePfxR s.mode) s.R)
          (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
          (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
          s.L s'.L s.R s'.R n ∧
        (modeIsRight s.mode = true → modeIsRight s'.mode = false →
          GSFinalStepDir M (evalStackCfg s) n Dir.left) ∧
        (modeIsRight s.mode = false → modeIsRight s'.mode = true →
          GSFinalStepDir M (evalStackCfg s) n Dir.right) ∧
        ((evalStackCfg s) [M]⊢^{n} evalStackCfg s')) ∧
    (∀ s, ValidState s → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
        n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone) ∧
    (∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, ValidState (s_depth D) ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length) ∧
    (∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, ValidState (s_sweep D) ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg (s_sweep D)) [M]⊢^{n} evalStackCfg s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))) ∧
    ∃ s₀ : GuardedStackState StackMode TokL TokR,
      ValidState s₀ ∧
      s₀.L.length + s₀.R.length ≤ 6 ∧
      ((init []) [M]⊢⁺ evalStackCfg s₀) ∧
      (∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
        8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
        iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
        iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
        12 ≤ guardedTotalBitLen specL specR s_g1 ∧
        guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
        2 ≤ s_g1.L.length + s_g1.R.length) ∧
      (∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
        k_orbL ≤ 16384 ∧
        iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
        stepStack s_orbL = some s_orbL' ∧
        ∃ d rest, s_orbL.L = (tL, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L) ∧
      (∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
        k_orbR ≤ 16384 ∧
        iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
        stepStack s_orbR = some s_orbR' ∧
        ∃ d rest, s_orbR.R = (tR, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R) ∧
      (∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
        n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m)

-- END TRUSTED DEFINITIONS

namespace GuardedStack

/-- Named witness bundle for `HasGuardedStackReduction M`, compiling directly to the canonical
    existential spine while giving every proof obligation a readable field name. -/
structure GuardedStackWitness {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) where
  StackMode : Type
  TokL : Type
  TokR : Type
  specL : GuardedStackSpec (Fin (k + 2)) TokL
  specR : GuardedStackSpec (Fin (k + 2)) TokR
  ValidState : GuardedStackState StackMode TokL TokR → Prop
  evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ
  stepStack : GuardedStackState StackMode TokL TokR →
    Option (GuardedStackState StackMode TokL TokR)
  IsInGuardedStackSystem : Cfg (Fin (k + 2)) Λ → Prop
  modeIsRight : StackMode → Bool
  modePfxL : StackMode → List (Fin (k + 2))
  modePfxR : StackMode → List (Fin (k + 2))
  tL : TokL
  tR : TokR
  baseL_le : specL.base.length ≤ 8
  baseR_le : specR.base.length ≤ 8
  wordL_inj : Function.Injective specL.word
  wordR_inj : Function.Injective specR.word
  modes : List StackMode
  modes_nodup : modes.Nodup
  modes_pos : 1 ≤ modes.length
  modes_le : modes.length ≤ 8
  modes_mem : ∀ m : StackMode, m ∈ modes
  toksL : List TokL
  toksR : List TokR
  toksL_nodup : toksL.Nodup
  toksR_nodup : toksR.Nodup
  toksL_pos : 1 ≤ toksL.length
  toksL_le : toksL.length ≤ 8
  toksR_pos : 1 ≤ toksR.length
  toksR_le : toksR.length ≤ 8
  toks_sum_ge : 2 ≤ toksL.length + toksR.length
  toksL_wf : ∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
    1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
    (specL.stride t = 0 → specL.offset t = 1) ∧
    ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
    (2 ≤ (specL.word t).length →
      ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)
  toksR_wf : ∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
    1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
    (specR.stride t = 0 → specR.offset t = 1) ∧
    ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
    (2 ≤ (specR.word t).length →
      ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)
  valid_modes : IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg
  eval_injective : ∀ s₁ s₂,
      ValidState s₁ → ValidState s₂ → evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂
  in_system_iff : ∀ cfg, IsInGuardedStackSystem cfg ↔ ∃ s, ValidState s ∧ cfg = evalStackCfg s
  valid_frames : ∀ s, ValidState s →
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R
  nowhere_dense_L : IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specL s.L)
  nowhere_dense_R : IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specR s.R)
  coalesced_word_L : 2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
    (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
    ∀ s, ValidState s → GuardedCoalescedWord specL tL s.L
  coalesced_word_R : 2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
    (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
    ∀ s, ValidState s → GuardedCoalescedWord specR tR s.R
  state_eliminated : ∃ q_elim : Λ, ∀ s, ValidState s → (evalStackCfg s).q ≠ some q_elim
  step_sound : ∀ s s', ValidState s → stepStack s = some s' →
    ValidState s' ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir M (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir M (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [M]⊢^{n} evalStackCfg s')
  step_none_halts : ∀ s, ValidState s → stepStack s = none →
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
      n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone
  s_depth : ℕ → GuardedStackState StackMode TokL TokR
  depth_unbounded : ∀ D : ℕ, ValidState (s_depth D) ∧
    D ≤ (s_depth D).L.length + (s_depth D).R.length
  s_sweep : ℕ → GuardedStackState StackMode TokL TokR
  sweep_unbounded : ∀ D : ℕ, ValidState (s_sweep D) ∧
    ∃ s' n,
      stepStack (s_sweep D) = some s' ∧
      D + 1 ≤ n ∧
      UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
        (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
      (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [M]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest,
          (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
          D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest,
          (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
          D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))
  s₀ : GuardedStackState StackMode TokL TokR
  init_valid : ValidState s₀
  init_compact : s₀.L.length + s₀.R.length ≤ 6
  init_reaches : (init []) [M]⊢⁺ evalStackCfg s₀
  orbit_growth : ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
    8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
    iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
    iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
    12 ≤ guardedTotalBitLen specL specR s_g1 ∧
    guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
    2 ≤ s_g1.L.length + s_g1.R.length
  orbit_word_sweep_L : ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
    k_orbL ≤ 16384 ∧
    iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
    stepStack s_orbL = some s_orbL' ∧
    ∃ d rest, s_orbL.L = (tL, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L
  orbit_word_sweep_R : ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
    k_orbR ≤ 16384 ∧
    iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
    stepStack s_orbR = some s_orbR' ∧
    ∃ d rest, s_orbR.R = (tR, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R
  modes_visited : ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
    n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m

/-- Converts a `GuardedStackWitness M` into `HasGuardedStackReduction M`. -/
theorem GuardedStackWitness.toHasGuardedStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M) :
    HasGuardedStackReduction M :=
  ⟨W.StackMode, W.TokL, W.TokR, W.specL, W.specR, W.ValidState, W.evalStackCfg, W.stepStack,
    W.IsInGuardedStackSystem, W.modeIsRight, W.modePfxL, W.modePfxR, W.tL, W.tR,
    W.baseL_le, W.baseR_le, W.wordL_inj, W.wordR_inj,
    ⟨W.modes, W.modes_nodup, W.modes_pos, W.modes_le, W.modes_mem⟩,
    ⟨W.toksL, W.toksR, W.toksL_nodup, W.toksR_nodup, W.toksL_pos, W.toksL_le,
      W.toksR_pos, W.toksR_le, W.toks_sum_ge, W.toksL_wf, W.toksR_wf⟩,
    W.valid_modes, W.eval_injective, W.in_system_iff, W.valid_frames,
    W.nowhere_dense_L, W.nowhere_dense_R,
    W.coalesced_word_L, W.coalesced_word_R, W.state_eliminated,
    W.step_sound, W.step_none_halts,
    ⟨W.s_depth, W.depth_unbounded⟩, ⟨W.s_sweep, W.sweep_unbounded⟩,
    ⟨W.s₀, W.init_valid, W.init_compact, W.init_reaches, W.orbit_growth,
      W.orbit_word_sweep_L, W.orbit_word_sweep_R, W.modes_visited⟩⟩

/-! ### Definitional Bridge from Zero-Register `WordStackSpec` (`numRegs = 0`) -/

/-- Zero-overhead projection of a `WordStackSpec Γ Tok 0` to `GuardedStackSpec Γ Tok`. -/
@[reducible] def ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁} (ws : WordStackSpec Γ Tok 0) :
    GuardedStackSpec Γ Tok where
  word := ws.word
  stride := ws.stride
  offset := ws.offset
  base := ws.base

@[simp] theorem encGuardedHalf_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (ws : WordStackSpec Γ Tok 0) (r : Fin 0 → ℕ) :
    ∀ xs : List (Tok × ℕ), encGuardedHalf (ofWordStackSpec ws) xs = encHalf ws r xs
  | [] => rfl
  | _ :: rest => congrArg (_ +> ·) (encGuardedHalf_ofWordStackSpec ws r rest)

@[simp] theorem guardedFrameBitLen_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) (f : Tok × ℕ) :
    guardedFrameBitLen (ofWordStackSpec ws) f = frameBitLen ws f := rfl

@[simp] theorem guardedTopBitLen_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) (xs : List (Tok × ℕ)) :
    guardedTopBitLen (ofWordStackSpec ws) xs = topFrameBitLen ws xs := by
  cases xs <;> rfl

@[simp] theorem guardedStackBitLen_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) :
    ∀ xs : List (Tok × ℕ), guardedStackBitLen (ofWordStackSpec ws) xs = stackBitLen ws xs
  | [] => rfl
  | _ :: rest => congrArg (_ + ·) (guardedStackBitLen_ofWordStackSpec ws rest)

theorem guardedMergedFrames_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) :
    ∀ xs : List (Tok × ℕ), MergedRunFrames ws xs → GuardedMergedFrames (ofWordStackSpec ws) xs
  | [], _ => trivial
  | [_], h => h
  | _ :: f₂ :: rest, ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, guardedMergedFrames_ofWordStackSpec ws (f₂ :: rest) h3⟩

theorem guardedAnchoredFrames_ofWordStackSpec {k : ℕ} {Tok : Type u₁}
    (ws : WordStackSpec (Fin (k + 2)) Tok 0) :
    ∀ xs : List (Tok × ℕ), AnchoredFrames ws xs → GuardedAnchoredFrames (ofWordStackSpec ws) xs
  | [], _ => trivial
  | [_], h => h
  | _ :: f₂ :: rest, h => guardedAnchoredFrames_ofWordStackSpec ws (f₂ :: rest) h

/-! ### Iteration Algebra & Constructive Soundness Theorems (`IsHalt` / `IsNotHalt`) -/

@[simp] theorem iterGuardedStack_zero {S : Type u₁} (f : S → Option S) (s : S) :
    iterGuardedStack f 0 s = some s := rfl

@[simp] theorem iterGuardedStack_succ {S : Type u₁} (f : S → Option S) (k : ℕ) (s : S) :
    iterGuardedStack f (k + 1) s = (f s).bind (iterGuardedStack f k) := by
  cases h : f s <;> simp [iterGuardedStack, h]

theorem iterGuardedStack_add {S : Type u₁} (f : S → Option S) :
    ∀ (m n : ℕ) (s : S),
      iterGuardedStack f (m + n) s = (iterGuardedStack f m s).bind (iterGuardedStack f n)
  | 0, _, _ => by simp [iterGuardedStack]
  | m + 1, n, s => by
      rw [Nat.succ_add, iterGuardedStack_succ, iterGuardedStack_succ]
      cases f s with
      | none => rfl
      | some s' => exact iterGuardedStack_add f m n s'

theorem iterGuardedStack_one {S : Type u₁} (f : S → Option S) (s : S) :
    iterGuardedStack f 1 s = f s := by
  cases h : f s <;> simp [iterGuardedStack, h]

private theorem multiStep_trans {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} {m n : ℕ}
    (h₁ : c₁ [M]⊢^{m} c₂) (h₂ : c₂ [M]⊢^{n} c₃) :
    c₁ [M]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rcases h : (Option.bind · (step M))^[m] (some c₁) with _ | c'
  · rw [h] at h₁; nomatch h₁
  · rw [h] at h₁; cases h₁; exact h₂

private theorem multiStep_none_of_step_none {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {cfg : Cfg Γ Λ} (hnone : (step M cfg).isNone = true) :
    ∀ r : ℕ, multiStep M cfg (r + 1) = none
  | 0 => by
      unfold multiStep
      cases hs : step M cfg with
      | none => simp [hs]
      | some _ => rw [hs] at hnone; nomatch hnone
  | r + 1 => by
      have ih := multiStep_none_of_step_none hnone r
      unfold multiStep at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      rfl

private theorem multiStep_split_after {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {c₀ cfg : Cfg Γ Λ} {m r : ℕ}
    (hm : multiStep M c₀ m = some cfg) :
    multiStep M c₀ (m + r) = multiStep M cfg r := by
  unfold multiStep at hm ⊢
  rw [Nat.add_comm m r, Function.iterate_add_apply, hm]

/-- Every state reached by `iterGuardedStack` from `s₀` satisfies `ValidState` and is reached
    from `init []` in at least `k + 1` raw TM steps. -/
theorem GuardedStackWitness.iter_valid_and_reaches {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M) :
    ∀ (m : ℕ) {s : GuardedStackState W.StackMode W.TokL W.TokR},
      iterGuardedStack W.stepStack m W.s₀ = some s →
      W.ValidState s ∧ ∃ N, m + 1 ≤ N ∧ ((init []) [M]⊢^{N} W.evalStackCfg s)
  | 0, s, h => by
      simp only [iterGuardedStack_zero, Option.some.injEq] at h
      subst h
      rcases W.init_reaches with ⟨N₀, hN₀, hms₀⟩
      exact ⟨W.init_valid, N₀, by omega, hms₀⟩
  | m + 1, s, h => by
      have hsplit : iterGuardedStack W.stepStack (m + 1) W.s₀ =
          (iterGuardedStack W.stepStack m W.s₀).bind (iterGuardedStack W.stepStack 1) :=
        iterGuardedStack_add W.stepStack m 1 W.s₀
      rw [hsplit] at h
      rcases hm : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
      · rw [hm] at h; nomatch h
      · rw [hm] at h
        change iterGuardedStack W.stepStack 1 s_m = some s at h
        rw [iterGuardedStack_one] at h
        rcases W.iter_valid_and_reaches m hm with ⟨hval_m, N₁, hN₁, hreach_m⟩
        rcases W.step_sound s_m s hval_m h with ⟨hval_s, n₂, hprog, _, _, hstep⟩
        exact ⟨hval_s, N₁ + n₂, by have := hprog.1; omega, multiStep_trans hreach_m hstep⟩

/-- Constructive extraction of the halting macro-step when `iterGuardedStack` returns `none`. -/
theorem extract_iter_none {S : Type u₁} (f : S → Option S) :
    ∀ (m : ℕ) (s₀ : S),
      iterGuardedStack f m s₀ = none →
      ∃ j s, j < m ∧ iterGuardedStack f j s₀ = some s ∧ f s = none
  | 0, _, h => nomatch h
  | m + 1, s₀, h => by
      rw [iterGuardedStack_succ] at h
      cases hfs : f s₀ with
      | none => exact ⟨0, s₀, Nat.zero_lt_succ m, rfl, hfs⟩
      | some s₁ =>
          rw [hfs] at h
          rcases extract_iter_none f m s₁ h with ⟨j, s, hj, hij, hnone⟩
          refine ⟨j + 1, s, Nat.succ_lt_succ hj, ?_, hnone⟩
          simp [iterGuardedStack_succ, hfs, hij]

/-- **Soundness Theorem 1 (Halting Exit)**: if `iterGuardedStack W.stepStack k W.s₀ = none`,
    then `M` genuinely halts from `init []` (`IsHalt M`). -/
theorem GuardedStackWitness.halts_of_iter_none {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M)
    {m : ℕ} (hnone : iterGuardedStack W.stepStack m W.s₀ = none) :
    IsHalt M := by
  rcases extract_iter_none W.stepStack m W.s₀ hnone with ⟨j, s, _, hij, hs_none⟩
  rcases W.iter_valid_and_reaches j hij with ⟨hval, N, _, hreach⟩
  rcases W.step_none_halts s hval hs_none with ⟨n_h, cfg_h, _, hms_h, hhalt⟩
  exact ⟨cfg_h, ⟨N + n_h, multiStep_trans hreach hms_h⟩, hhalt⟩

/-- **Soundness Theorem 2 (Non-Halting Soundness)**: if `iterGuardedStack W.stepStack k W.s₀` is
    `some` for every `k : ℕ`, then `M` never halts on the blank tape (`IsNotHalt M`). -/
theorem GuardedStackWitness.isNotHalt_of_iter_some {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M)
    (htotal_orb : ∀ m : ℕ, (iterGuardedStack W.stepStack m W.s₀).isSome = true) :
    IsNotHalt M := by
  intro cfg ⟨m, hm⟩
  rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
  · have hc := htotal_orb m; rw [hiter] at hc; nomatch hc
  · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
    cases hs : step M cfg with
    | some _ => rfl
    | none =>
        have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
        rw [hsplit, multiStep_split_after hm,
          multiStep_none_of_step_none (by simp [hs])] at hreachN
        nomatch hreachN

/-- Corollary: if `W.stepStack` is total on `W.ValidState`, then `IsNotHalt M`. -/
theorem GuardedStackWitness.isNotHalt_of_total {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M)
    (htotal : ∀ s, W.ValidState s → (W.stepStack s).isSome = true) :
    IsNotHalt M := by
  refine W.isNotHalt_of_iter_some ?_
  intro m
  suffices ∃ s, iterGuardedStack W.stepStack m W.s₀ = some s by
    rcases this with ⟨s, hs⟩; simp [hs]
  induction m with
  | zero => exact ⟨W.s₀, rfl⟩
  | succ m ih =>
      rcases ih with ⟨s_m, hs_m⟩
      rcases W.iter_valid_and_reaches m hs_m with ⟨hval_m, _⟩
      rcases hst : W.stepStack s_m with _ | s'
      · have hc := htotal s_m hval_m; rw [hst] at hc; nomatch hc
      · refine ⟨s', ?_⟩
        rw [show m + 1 = m + 1 from rfl, iterGuardedStack_add W.stepStack m 1 W.s₀, hs_m]
        simp [iterGuardedStack, hst]

/-- **Soundness Theorem 3 (Constructive Biconditional Halting Equivalence)**:
    `M` halts on `init []` if and only if the guarded macro-orbit from `W.s₀` reaches `none`. -/
theorem GuardedStackWitness.isHalt_iff {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M) :
    IsHalt M ↔ ∃ j s, iterGuardedStack W.stepStack j W.s₀ = some s ∧ W.stepStack s = none := by
  constructor
  · rintro ⟨cfg, ⟨m, hm⟩, hnone⟩
    rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
    · rcases extract_iter_none W.stepStack m W.s₀ hiter with ⟨j, s, _, hij, hs_none⟩
      exact ⟨j, s, hij, hs_none⟩
    · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
      have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
      rw [hsplit, multiStep_split_after hm, multiStep_none_of_step_none hnone] at hreachN
      nomatch hreachN
  · rintro ⟨j, s, hij, hs_none⟩
    have hnone_succ : iterGuardedStack W.stepStack (j + 1) W.s₀ = none := by
      rw [iterGuardedStack_add W.stepStack j 1 W.s₀, hij]
      simp [iterGuardedStack, hs_none]
    exact W.halts_of_iter_none hnone_succ

/-- **Anti-Vacuity & Anti-1-Step-Unrolling Theorem**:
    Every `HasGuardedStackReduction M` admits valid states of arbitrarily large encoded bit-length
    and single macro-transitions requiring arbitrarily many raw TM steps (`∀ C, ∃ s s' n,
        C ≤ n`). -/
theorem hasGuardedStackReduction_unbounded {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (h : HasGuardedStackReduction M) :
    ∀ C : ℕ, ∃ (cfg₁ cfg₂ : Cfg (Fin (k + 2)) Λ) (n : ℕ),
      C + 1 ≤ n ∧ (cfg₁ [M]⊢^{n} cfg₂) := by
  rcases h with ⟨StackMode, TokL, TokR, specL, specR, ValidState, evalStackCfg, stepStack,
    IsInGuardedStackSystem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨s_sweep, hsweep⟩, _⟩
  intro C
  rcases hsweep C with ⟨_, s', n, _, hCn, _, _, _, hreach, _⟩
  exact ⟨evalStackCfg (s_sweep C), evalStackCfg s', n, hCn, hreach⟩

end GuardedStack

section TrulyNowhereDenseHelpers

private def takeBlankPrefix {Γ : Type u₁} [Inhabited Γ] : ℕ → ListBlank Γ → List Γ
  | 0, _ => []
  | n + 1, t => t.head :: takeBlankPrefix n t.tail

private theorem nth_cons_zero_aux {Γ : Type u₁} [Inhabited Γ] (a : Γ) (t : ListBlank Γ) :
    (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private theorem nth_cons_succ_aux {Γ : Type u₁} [Inhabited Γ] (a : Γ) (t : ListBlank Γ) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem nth_append_lt_aux {Γ : Type u₁} [Inhabited Γ] :
    ∀ (l : List Γ) (t : ListBlank Γ) (i : ℕ) (hi : i < l.length),
      (l +> t).nth i = l[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, t, 0, _ => nth_cons_zero_aux a (l +> t)
  | a :: l, t, i + 1, hi => by
      change (a >> (l +> t)).nth (i + 1) = l[i]'(Nat.lt_of_succ_lt_succ hi)
      rw [nth_cons_succ_aux]
      exact nth_append_lt_aux l t i (Nat.lt_of_succ_lt_succ hi)

private theorem takeBlankPrefix_length {Γ : Type u₁} [Inhabited Γ] :
    ∀ (n : ℕ) (t : ListBlank Γ), (takeBlankPrefix n t).length = n
  | 0, _ => rfl
  | n + 1, t => congrArg Nat.succ (takeBlankPrefix_length n t.tail)

private theorem nth_takeBlankPrefix_lt {Γ : Type u₁} [Inhabited Γ] :
    ∀ (n : ℕ) (t : ListBlank Γ) (i : ℕ) (hi : i < n),
      (takeBlankPrefix n t)[i]'(by rw [takeBlankPrefix_length]; exact hi) = t.nth i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, t, 0, _ => by
      change t.head = t.nth 0
      exact (ListBlank.nth_zero t).symm
  | n + 1, t, i + 1, hi => by
      have ih := nth_takeBlankPrefix_lt n t.tail i (Nat.lt_of_succ_lt_succ hi)
      rw [ListBlank.nth_succ]
      exact ih

/-- Monotonicity: cylinder-exclusion nowhere-density strictly implies the legacy empty-interior
    predicate `IsNowhereDenseFamily`. -/
theorem IsTrulyNowhereDenseFamily.toIsNowhereDenseFamily {Γ : Type u₁} {S : Type v₁} [Inhabited Γ]
    {Valid : S → Prop} {enc : S → ListBlank Γ}
    (h : IsTrulyNowhereDenseFamily Valid enc) :
    IsNowhereDenseFamily Valid enc := by
  intro s hs n
  rcases h s hs n with ⟨ext, _, hforb⟩
  let pref := takeBlankPrefix n (enc s)
  have hplen : pref.length = n := takeBlankPrefix_length n (enc s)
  refine ⟨(pref ++ ext) +> (default : ListBlank Γ), ?_, ?_⟩
  · intro i hi
    have hi' : i < pref.length := by omega
    have hlt : i < (pref ++ ext).length := by simp [List.length_append]; omega
    rw [nth_append_lt_aux (pref ++ ext) default i hlt]
    rw [List.getElem_append_left hi']
    exact nth_takeBlankPrefix_lt n (enc s) i hi
  · intro s' hs' heq
    apply hforb s' hs'
    constructor
    · intro i hi
      have hi' : i < pref.length := by omega
      have hlt : i < (pref ++ ext).length := by simp [List.length_append]; omega
      rw [heq, nth_append_lt_aux (pref ++ ext) default i hlt, List.getElem_append_left hi']
      exact nth_takeBlankPrefix_lt n (enc s) i hi
    · intro j hj
      have hlt : n + j < (pref ++ ext).length := by simp [List.length_append, hplen]; omega
      rw [heq, nth_append_lt_aux (pref ++ ext) default (n + j) hlt]
      have hge : pref.length ≤ n + j := by omega
      rw [List.getElem_append_right hge]
      congr 1
      omega

/-- One-line constructor: any uniform non-empty forbidden finite factor `pat` directly certifies
    `IsTrulyNowhereDenseFamily` (cylinder exclusion). -/
theorem isTrulyNowhereDenseFamily_of_noFactor {Γ : Type u₁} {S : Type v₁} [Inhabited Γ]
    (Valid : S → Prop) (enc : S → ListBlank Γ) (pat : List Γ) (hne : pat ≠ [])
    (hforb : ∀ s, Valid s → ∀ pos : ℕ,
      ¬∀ j (hj : j < pat.length), (enc s).nth (pos + j) = pat[j]) :
    IsTrulyNowhereDenseFamily Valid enc := by
  intro s _ n
  exact ⟨pat, hne, fun s' hs' ⟨_, hmatch⟩ => hforb s' hs' n hmatch⟩

end TrulyNowhereDenseHelpers

end

section
universe u₁ v₁ w₁ x₁ y₁

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

/-- Specification for one half-tape of a delimited unary-counter list system. -/
structure CounterRecordSpec (Γ : Type u₁) (Tok : Type v₁) where
  delim : Tok → List Γ
  body : Tok → List Γ
  sfx : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ

/-- Evaluates a single counter record `(t, n)` into its `List Γ` bit-segment:
    `(delim t) ++ ((body t) ^ (stride t * n + offset t)) ++ (sfx t)`. -/
def evalCounterRecord {Γ : Type u₁} {Tok : Type v₁}
    (spec : CounterRecordSpec Γ Tok) (r : Tok × ℕ) : List Γ :=
  spec.delim r.1 ++ ((spec.body r.1) ^ (spec.stride r.1 * r.2 + spec.offset r.1)) ++ spec.sfx r.1

/-- Evaluates a list of delimited unary-counter records `List (Tok × ℕ)` onto `default`. -/
def encCounterHalf {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → ListBlank Γ
  | [] => default
  | r :: rs => (evalCounterRecord spec r) +> encCounterHalf spec rs

/-- Symbolic state of a two-sided guarded list-counter system: finite control `mode` plus left
and right stacks of `(token, count)` counter records. -/
structure GLCState (Mode : Type u₁) (TokL : Type v₁) (TokR : Type w₁) where
  mode : Mode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
  deriving DecidableEq, Repr

/-- Machine-independent specification of a guarded two-sided list-counter dynamical system over
tape alphabet `Γ`. Does not reference any TM state type `Λ` or `Machine Γ Λ`. -/
structure GuardedListCounterSys (Γ : Type u₁) (Mode : Type v₁)
    (TokL : Type w₁) (TokR : Type x₁) where
  specL : CounterRecordSpec Γ TokL
  specR : CounterRecordSpec Γ TokR
  validState : GLCState Mode TokL TokR → Bool
  stepMacro : GLCState Mode TokL TokR → Option (GLCState Mode TokL TokR)
  start : GLCState Mode TokL TokR

/-- Tail-recursive `n`-step macro-orbit iteration: returns `some s_n` if `stepMacro` succeeds `n`
consecutive times from `s`, or `none` if an earlier step returned `none`. -/
def iterGuardedMacro {State : Type u₁} (stepMacro : State → Option State) :
    ℕ → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match stepMacro s with
    | none => none
    | some s' => iterGuardedMacro stepMacro n s'

/-- Concrete symbol length of a single counter record `(t, d)`. -/
def recordBitLen {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok) (r : Tok × ℕ) : ℕ :=
  (evalCounterRecord spec r).length

/-- Total concrete symbol length of a stack of counter records. -/
def stackRecordBitLen {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok) :
    List (Tok × ℕ) → ℕ
  | [] => 0
  | r :: rest => recordBitLen spec r + stackRecordBitLen spec rest

/-- Concrete symbol length of the top record of `X` (`0` if `X = []`). -/
def topRecordBitLen {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok) :
    List (Tok × ℕ) → ℕ
  | [] => 0
  | r :: _ => recordBitLen spec r

/-- Total concrete symbol length across both stacks of `s`. -/
def totalRecordBitLen {Γ : Type u₁} {Mode : Type v₁} {TokL : Type w₁} {TokR : Type x₁}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (s : GLCState Mode TokL TokR) : ℕ :=
  stackRecordBitLen specL s.L + stackRecordBitLen specR s.R

/-- Blank-tail canonicalization: if `X` is non-empty, its bottom-most (last) record contains at
least one non-zero symbol (`≠ 0`), forbidding trailing pure-zero records before `default`. -/
def AnchoredCounterSide {Γ : Type u₁} {Tok : Type v₁} [OfNat Γ 0]
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [r] => ∃ x ∈ evalCounterRecord spec r, x ≠ (0 : Γ)
  | _ :: r₂ :: rest => AnchoredCounterSide spec (r₂ :: rest)

/- Canonical merged counter records:
- fixed tokens (`stride = 0`) carry count `d = 0`;
- `NoAdjStride0`: no two adjacent fixed (`stride = 0`) records may appear;
- no two adjacent pure-body repeatable runs (`delim = [] ∧ sfx = []`) share the same `body` word
  (while delimited adjacent records with `sfx ≠ []` remain permitted);
- `NoTripleCommute`: no three consecutive pure-body (`delim = [] ∧ sfx = []`) records may have
  pairwise commuting bodies (`body₁ ++ body₂ = body₂ ++ body₁ ∧ body₂ ++ body₃ = body₃ ++ body₂`),
  while preserving length-2 parity pairs and delimited record triples. -/
def MergedCounterSide {Γ : Type u₁} {Tok : Type v₁}
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [(t, d)] => spec.stride t = 0 → d = 0
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      (spec.stride t₁ = 0 → d₁ = 0) ∧
      (spec.stride t₁ = 0 → spec.stride t₂ ≠ 0) ∧
      ¬(1 ≤ spec.stride t₁ ∧
        spec.delim t₁ = [] ∧ spec.sfx t₁ = [] ∧
        spec.delim t₂ = [] ∧ spec.sfx t₂ = [] ∧
        spec.body t₁ = spec.body t₂) ∧
      (match rest with
       | [] => True
       | (t₃, _) :: _ =>
           ¬(spec.delim t₁ = [] ∧ spec.sfx t₁ = [] ∧
             spec.delim t₂ = [] ∧ spec.sfx t₂ = [] ∧
             spec.delim t₃ = [] ∧ spec.sfx t₃ = [] ∧
             spec.body t₁ ++ spec.body t₂ = spec.body t₂ ++ spec.body t₁ ∧
             spec.body t₂ ++ spec.body t₃ = spec.body t₃ ++ spec.body t₂)) ∧
      MergedCounterSide spec ((t₂, d₂) :: rest)

/-- `ConsumesTopCounter spec X X'`: a single macro-step consumes the entire top record `r` of
`X = r :: rest`, either leaving a bounded cap `cap ++ rest` (`cap.length ≤ 2` and
`stackRecordBitLen
    spec cap ≤ 6`) or merging a bounded `≤ 4`-symbol cap into the next record of `rest`. -/
def ConsumesTopCounter {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok)
    (X X' : List (Tok × ℕ)) : Prop :=
  ∃ r rest, X = r :: rest ∧
    ((∃ cap, cap.length ≤ 2 ∧ stackRecordBitLen spec cap ≤ 6 ∧ X' = cap ++ rest) ∨
     (∃ t₂ d₂ d₂' rest₂,
        rest = (t₂, d₂) :: rest₂ ∧
        X' = (t₂, d₂') :: rest₂ ∧
        recordBitLen spec (t₂, d₂') ≤ recordBitLen spec (t₂, d₂) + 4))

/-- Strips trailing `0` symbols from a mode view prefix `v` so blank-tape zeros (`v +> default =
default`) cannot fabricate phantom cushion bits when the underlying stack is empty. -/
def glcDropTrailingZeros {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0] : List Γ → List Γ
  | [] => []
  | x :: xs =>
      match glcDropTrailingZeros xs with
      | [] => if x = 0 then [] else [x]
      | rest => x :: rest

/-- Observable symbol cushion contributed by mode prefix `v : List Γ` in front of stack `X`:
returns `0` definitionally when `v = []`; when `X ≠ []` (`AnchoredCounterSide` guarantees a
non-zero symbol in `X`), every cell of `v` is observable (`v.length`); when `X = []`, trailing
zeros merge into `default` so only `(glcDropTrailingZeros v).length` symbols are observable. -/
def glcEffCushionLen {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ] [OfNat Γ 0]
    (v : List Γ) (X : List (Tok × ℕ)) : ℕ :=
  match v, X with
  | [], _ => 0
  | _, [] => (glcDropTrailingZeros v).length
  | _, _ :: _ => v.length

/-- Physical tape-head movement direction `Dir` executed by `M` in a single raw step from `cfg`
(`none` if `cfg` halts). -/
def glcStepMoveDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) : Cfg Γ Λ → Option Dir
  | ⟨none, _⟩ => none
  | ⟨some q, T⟩ => (M q T.1).map fun ⟨_, a⟩ => a.dir

/-- `GLCFinalStepDir M c k d` holds when the final raw transition `(k - 1 → k)` of a `k`-step
execution from `c` physically moves the tape head in direction `d : Dir`, preventing purely
unidirectional TMs from spoofing a `dirFlip` bounce via `<{{q}}` vs `{{q}}>` syntax. -/
def GLCFinalStepDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (k : ℕ) (d : Dir) : Prop :=
  ∃ c_prev, multiStep M c (k - 1) = some c_prev ∧ glcStepMoveDir M c_prev = some d

/-- Kernel-tied oriented mode decoding for `HasGuardedListCounterReduction`: binds every mode
`m : Mode` to an explicit head orientation `modeIsRight m : Bool` and bounded prefix lists
`modePfxL m`, `modePfxR m : List Γ` (`length ≤ 8`), tying:
- `modeIsRight
    m = false` ↦ `(modePfxL m +> encCounterHalf specL L) <{{q}} (modePfxR m +> encCounterHalf specR
        R)`
- `modeIsRight
    m = true`  ↦ `(modePfxL m +> encCounterHalf specL L) {{q}}> (modePfxR m +> encCounterHalf specR
        R)`
(Explicit head-bit configurations `⟨some q, ⟨b, encL, encR⟩⟩` are represented identically by
`modeIsRight m = true`, `modePfxR m = [b]`, automatically accounting for the head bit inside
`glcEffCushionLen` without phantom `.tail` offsets.) -/
def IsOrientedListCounterModes {Γ : Type u₁} {Λ : Type v₁} {Mode : Type w₁}
    {TokL : Type x₁} {TokR : Type y₁} [Inhabited Γ]
    (specL : CounterRecordSpec Γ TokL)
    (specR : CounterRecordSpec Γ TokR)
    (evalCfg : GLCState Mode TokL TokR → Cfg Γ Λ)
    (modeIsRight : Mode → Bool)
    (modePfxL modePfxR : Mode → List Γ) : Prop :=
  ∀ m : Mode,
    (modePfxL m).length ≤ 8 ∧
    (modePfxR m).length ≤ 8 ∧
    ∃ q : Λ,
      match modeIsRight m with
      | false =>
          ∀ L R, evalCfg ⟨m, L, R⟩ =
            (modePfxL m +> encCounterHalf specL L) <{{q}}
              (modePfxR m +> encCounterHalf specR R)
      | true =>
          ∀ L R, evalCfg ⟨m, L, R⟩ =
            (modePfxL m +> encCounterHalf specL L) {{q}}>
              (modePfxR m +> encCounterHalf specR R)

/-- Half-side local update decomposing `xs ↦ xs'` against an exact shared suffix `rest`:
- **Case A** (full prefix edit / multi-frame sweep):
  `xs = u ++ rest`, `xs' = v ++ rest`, `rd = stackRecordBitLen spec u`,
  `wr = stackRecordBitLen spec v`, `peeledSameTok = false`.
- **Case B** (deep repeating frame `(t, d)` preserved with exact shared suffix `rest`):
  `xs = u ++ (t, d) :: rest`, `xs' = v ++ (t, d') :: rest`, `1 ≤ spec.stride t`,
  `rd = stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length`,
  `wr = stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length`,
  `peeledSameTok = decide (d' < d ∧ 2 ≤ d)`. -/
def CounterHalfUpdate {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok)
    (xs xs' : List (Tok × ℕ)) (rd wr : ℕ) (peeledSameTok : Bool) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    rd = stackRecordBitLen spec u ∧ wr = stackRecordBitLen spec v ∧
    peeledSameTok = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    rd = stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length ∧
    wr = stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length ∧
    peeledSameTok = decide (d' < d ∧ 2 ≤ d))

/-- Unified Directed Joint Bounded Local Update anti-peeling law (`CounterUnifiedJBLU`, `GLC-2`):
- Requires `1 ≤ k` raw TM steps.
- Decomposes BOTH stacks via `CounterHalfUpdate` with joint budgets `rdL + rdR ≤ k + 16` and
  `wrL + wrR ≤ k + 16`.
- Forbids simultaneous non-growing peels `¬ (shrinkPeelL ∧ shrinkPeelR)`.
- **Directed same-orientation gate:** whenever `isRight = isRight'`, the active side satisfies
  `peel = false`, and the passive side cannot shrink (modulo blank-tail zero absorption to `[]`).
- **Signed orientation bounce:**
  `peelL = true` needs strict `L` growth or `isRight = false ∧ isRight' = true` (bouncing right off
  `L`) with total effective bit conservation; `peelR = true` needs strict `R` growth or
  `isRight = true ∧ isRight' = false` (bouncing left off `R`) with total effective bit conservation.
  Paired with unconditional `GLCFinalStepDir` inside `StrictCounterProgress`. -/
def CounterUnifiedJBLU {Γ : Type u₁} {TokL : Type v₁} {TokR : Type w₁}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (k : ℕ) : Prop :=
  1 ≤ k ∧
  ∃ rdL wrL rdR wrR peelL peelR,
    CounterHalfUpdate specL L L' rdL wrL peelL ∧
    CounterHalfUpdate specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ k + 16 ∧
    wrL + wrR ≤ k + 16 ∧
    ¬ ((peelL = true ∧ ¬ (cL + stackRecordBitLen specL L < cL' + stackRecordBitLen specL L')) ∧
       (peelR = true ∧ ¬ (cR + stackRecordBitLen specR R < cR' + stackRecordBitLen specR R'))) ∧
    (isRight = isRight' →
      if isRight then
        (L' = [] ∨ cL + stackRecordBitLen specL L ≤ cL' + stackRecordBitLen specL L') ∧
        peelR = false
      else
        (R' = [] ∨ cR + stackRecordBitLen specR R ≤ cR' + stackRecordBitLen specR R') ∧
        peelL = false) ∧
    (peelL = true →
      cL + stackRecordBitLen specL L < cL' + stackRecordBitLen specL L' ∨
      (isRight = false ∧ isRight' = true ∧
        cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
          cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R')) ∧
    (peelR = true →
      cR + stackRecordBitLen specR R < cR' + stackRecordBitLen specR R' ∨
      (isRight = true ∧ isRight' = false ∧
        cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
          cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R'))

/-- Per-step progress law (`GLC-2`): ties signed `CounterUnifiedJBLU` directly to the
kernel-verified mode orientation `modeIsRight`, blank-trimmed mode-cushion lengths
`glcEffCushionLen`, and unconditional `GLCFinalStepDir` on every head orientation flip:
- `true → false` MUST end with a physical `Dir.left` transition;
- `false → true` MUST end with a physical `Dir.right` transition. -/
def StrictCounterProgress {Γ : Type u₁} {Λ : Type v₁} {Mode : Type w₁}
    {TokL : Type x₁} {TokR : Type y₁}
    [DecidableEq Γ] [Inhabited Γ] [OfNat Γ 0] [Inhabited Λ]
    (M : Machine Γ Λ)
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (evalCfg : GLCState Mode TokL TokR → Cfg Γ Λ)
    (modeIsRight : Mode → Bool)
    (modePfxL modePfxR : Mode → List Γ)
    (s s' : GLCState Mode TokL TokR) (k : ℕ) : Prop :=
  let cL := glcEffCushionLen (modePfxL s.mode) s.L
  let cR := glcEffCushionLen (modePfxR s.mode) s.R
  let cL' := glcEffCushionLen (modePfxL s'.mode) s'.L
  let cR' := glcEffCushionLen (modePfxR s'.mode) s'.R
  CounterUnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
    cL cR cL' cR' s.L s'.L s.R s'.R k ∧
  (modeIsRight s.mode = true → modeIsRight s'.mode = false →
    GLCFinalStepDir M (evalCfg s) k Dir.left) ∧
  (modeIsRight s.mode = false → modeIsRight s'.mode = true →
    GLCFinalStepDir M (evalCfg s) k Dir.right)

/-- Structural bounds on each record tag in `spec`: `|delim| ≤ 4`, `1 ≤ |body| ≤ 8`,
`|sfx| ≤ 4`, `stride ≤ 8`, `1 ≤ offset ≤ 8`, normalized `offset = 1` for fixed (`stride = 0`)
tags, and `1 ≤ stride` for bare 1-cell tags. -/
def IsValidGuardedRecordSpec {Γ : Type u₁} {Tok : Type v₁}
    (spec : CounterRecordSpec Γ Tok) : Prop :=
  ∀ t : Tok,
    (spec.delim t).length ≤ 4 ∧
    1 ≤ (spec.body t).length ∧ (spec.body t).length ≤ 8 ∧
    (spec.sfx t).length ≤ 4 ∧
    spec.stride t ≤ 8 ∧
    1 ≤ spec.offset t ∧ spec.offset t ≤ 8 ∧
    (spec.stride t = 0 → spec.offset t = 1) ∧
    (spec.delim t = [] ∧ spec.sfx t = [] ∧ (spec.body t).length = 1 → 1 ≤ spec.stride t)

/--
Trusted Definition (`HasGuardedListCounterReduction`):
The blank-tape trajectory of `M` reduces with exact fate equivalence (`IsNotHalt` and `IsHalt`)
to a constructive `Bool`-guarded two-sided list-counter dynamical system `sys`:
1. Finite mode alphabet (`2..8` modes) and distinct record alphabets (`1..8` tags/side,
    `3 ≤ |TokL| + |TokR|`).
2. Bounded record specs (`IsValidGuardedRecordSpec`, `|body| ≤ 8`) allowing interior pure-zero runs
   while forcing bare 1-cell tokens to be repeatable (`1 ≤ stride`).
3. Kernel-tied oriented mode decoding (`IsOrientedListCounterModes`, `|modePfxL|, |modePfxR| ≤ 8`).
4. Canonical valid states: `MergedCounterSide` (including `NoAdjStride0` + pure-body
   `NoTripleCommute`), `AnchoredCounterSide`
   (no trailing pure-zero record at the open blank end),
   and global `evalListCounterCfg` injectivity.
5. **Active-side `IsTrulyNowhereDenseFamily` (`GLC-3`)**: at least one side (`L` or `R`) satisfies
   true Cantor cylinder-exclusion nowhere-density on `ValidState` *and* grows on the blank-tape
   orbit (`≤ 2048` steps) to `≥ 2` records with a `≥ 12`-symbol record.
6. **Control-state macro-elimination (`GLC-4`)**: at least one raw TM control state `q_elim : Λ`
   is absent from `(evalListCounterCfg s).q` across all valid states.
7. **Inductive closure & `StrictCounterProgress` (directed signed `CounterUnifiedJBLU` +
   unconditional `GLCFinalStepDir`, `GLC-2`)**.
8. **Bounded halting branch fidelity (`GLC-1`)**: `stepMacro s = none → ∃ k_halt cfg_h,
    k_halt ≤ 64 ∧ ... (step M cfg_h).isNone`.
9. **Blank-tape entry, blank-tape mode visitation (`modes_visited`, `n_m ≤ 2048`), multi-record
   unit-consistent orbit growth, and on-orbit accelerated sweep (`≤ 2048` steps)**.
10.
    **Unbounded `ValidState` depth and parametric `∀ n : ℕ` single-step counter sweep (`n + 2 ≤
        k`)**.
-/
def HasGuardedListCounterReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (ListCounterMode TokL TokR : Type)
    (_ : DecidableEq ListCounterMode)
    (_ : DecidableEq TokL)
    (_ : DecidableEq TokR)
    (sys : GuardedListCounterSys (Fin (k + 2)) ListCounterMode TokL TokR)
    (evalListCounterCfg : GLCState ListCounterMode TokL TokR → Cfg (Fin (k + 2)) Λ)
    (modeIsRight : ListCounterMode → Bool)
    (modePfxL modePfxR : ListCounterMode → List (Fin (k + 2))),
    -- (1) Finite mode alphabet (2..8 modes)
    (∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes) ∧
    -- (2) Finite distinct record alphabets (1..8 per side, ≥ 3 total)
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR)) ∧
    -- (3) Bounded record specifications
    IsValidGuardedRecordSpec sys.specL ∧
    IsValidGuardedRecordSpec sys.specR ∧
    -- (4) Kernel-tied oriented mode decoding (≤ 8-symbol prefixes)
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR ∧
    -- (5) Canonical merged (`NoAdjStride0` + `NoTripleCommute`) & blank-anchored valid states +
    -- global injectivity
    (∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R) ∧
    (∀ s₁ s₂, sys.validState s₁ = true → sys.validState s₂ = true →
      evalListCounterCfg s₁ = evalListCounterCfg s₂ → s₁ = s₂) ∧
    -- (6) Active-side IsTrulyNowhereDenseFamily (cylinder exclusion, closing GLC-3)
    ((IsTrulyNowhereDenseFamily (fun s => sys.validState s = true)
        (fun s => encCounterHalf sys.specL s.L) ∧
      ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
        2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r) ∨
     (IsTrulyNowhereDenseFamily (fun s => sys.validState s = true)
        (fun s => encCounterHalf sys.specR s.R) ∧
      ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
        2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r)) ∧
    -- (6b) Control-state macro-elimination (`GLC-4`): at least one raw TM state is absent
    (∃ q_elim : Λ, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim) ∧
    -- (7) Inductive ValidState closure & UnifiedJBLU + GLCFinalStepDir simulation (`GLC-2`)
    (∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress M sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep M (evalListCounterCfg s) k_step = some (evalListCounterCfg s')) ∧
    -- (8) Exact bounded halting branch fidelity (`GLC-1`: k_halt ≤ 64)
    (∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep M (evalListCounterCfg s) k_halt = some cfg_h ∧ (step M cfg_h).isNone) ∧
    -- (9) Blank-tape entry, mode visitation (`modes_visited`), orbit growth, and sweep (≤ 2048)
    sys.validState sys.start = true ∧
    sys.start.L.length + sys.start.R.length ≤ 4 ∧
    ReachesPlus M (init []) (evalListCounterCfg sys.start) ∧
    (∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧
      s_m.mode = m) ∧
    (∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length))) ∧
    (∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep M (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))) ∧
    -- (10) Unbounded ValidState stack depth + parametric ∀ n single-step counter sweep
    (∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length) ∧
    (∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (s_fam n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (s_fam n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep M (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨
           (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R)))

-- END TRUSTED DEFINITIONS

end

section
universe u₁ v₁ w₁ x₁ y₁

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

/-- Bounded abstract multiplicity tag `(min d 4, decide (d % 2 = 0))` (`10` distinct values)
    visible to local window checks and the one-sided DFA guard. -/
abbrev WordStackCountTag := Fin 5 × Bool

/-- Maps an unbounded frame count `d : ℕ` to its `10`-value bounded tag. -/
def tagWordStackCount (d : ℕ) : WordStackCountTag :=
  (⟨min d 4, Nat.lt_succ_of_le (Nat.min_le_right d 4)⟩, decide (d % 2 = 0))

/-- Bounded deterministic finite automaton running over one half-tape (`ndSide`), seeded from
    `(mode, dense.take 4 mapped, !(dense.drop 4).isEmpty)`. When `topDown = true`, folds `step`
    top-to-bottom (`List.foldl`); when `topDown = false`, folds bottom-to-top (`List.foldr`)
    from state `0` and validates `(qSeed, qTop)` via `acc`. -/
structure OneSidedWordStackDfa (StackMode : Type u₁) (TokND : Type v₁)
    (TokDense : Type w₁) (ndDfaStates : ℕ) where
  topDown : Bool
  seed : StackMode → List (TokDense × WordStackCountTag) → Bool → Fin (ndDfaStates + 1)
  step : Fin (ndDfaStates + 1) → (TokND × WordStackCountTag) → Fin (ndDfaStates + 1)
  acc : Fin (ndDfaStates + 1) → Fin (ndDfaStates + 1) → Bool

/-- Evaluates a bounded one-sided DFA against `(m, nd,
    dense)` using only bounded `tagWordStackCount`
    frame summaries and at most `4` tagged head frames plus a non-empty tail bit from `dense`. -/
def evalOneSidedDfa {StackMode : Type u₁} {TokND : Type v₁} {TokDense : Type w₁} {ndDfaStates : ℕ}
    (dfa : OneSidedWordStackDfa StackMode TokND TokDense ndDfaStates)
    (m : StackMode) (nd : List (TokND × ℕ)) (dense : List (TokDense × ℕ)) : Bool :=
  let tagDense := (dense.take 4).map fun f => (f.1, tagWordStackCount f.2)
  let hasMoreDense := !(dense.drop 4).isEmpty
  let qSeed := dfa.seed m tagDense hasMoreDense
  if dfa.topDown then
    let qEnd := nd.foldl (fun q f => dfa.step q (f.1, tagWordStackCount f.2)) qSeed
    dfa.acc qSeed qEnd
  else
    let qTop := nd.foldr (fun f q => dfa.step q (f.1, tagWordStackCount f.2))
      ⟨0, Nat.zero_lt_succ ndDfaStates⟩
    dfa.acc qSeed qTop

/-- Disjoint sum selecting which half-tape (`leftSide` or `rightSide`) carries the single
    permitted bounded DFA (and cylinder-exclusion nowhere-density / blank-orbit growth). -/
inductive OneSidedDfaSpec (StackMode : Type u₁) (TokL : Type v₁)
    (TokR : Type w₁) (ndDfaStates : ℕ) where
  | leftSide : OneSidedWordStackDfa StackMode TokL TokR ndDfaStates →
      OneSidedDfaSpec StackMode TokL TokR ndDfaStates
  | rightSide : OneSidedWordStackDfa StackMode TokR TokL ndDfaStates →
      OneSidedDfaSpec StackMode TokL TokR ndDfaStates

/-- Returns the designated nowhere-dense half-tape side (`StackSide`). -/
def OneSidedDfaSpec.side {StackMode : Type u₁} {TokL : Type v₁} {TokR : Type w₁} {ndDfaStates : ℕ} :
    OneSidedDfaSpec StackMode TokL TokR ndDfaStates → StackSide
  | .leftSide _ => .leftSide
  | .rightSide _ => .rightSide

/-- Data-driven structural guard (`Option B`) fixing `ValidState` without arbitrary `Prop` logic:
    both sides are constrained locally by `headOk` (`take 2`), `winOk` (3-frame sliding window),
    and `tailOk` (`last` frame), plus a single bounded DFA restricted to `dfa.side`. -/
structure OneSidedWordStackGuard (StackMode : Type u₁) (TokL : Type v₁)
    (TokR : Type w₁) (ndDfaStates : ℕ) where
  headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  winOkL : (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
    Option (TokL × WordStackCountTag) → Bool
  winOkR : (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
    Option (TokR × WordStackCountTag) → Bool
  tailOkL : (TokL × WordStackCountTag) → Bool
  tailOkR : (TokR × WordStackCountTag) → Bool
  dfa : OneSidedDfaSpec StackMode TokL TokR ndDfaStates

/-- Checks every consecutive 2/3-frame sliding window `(f₁, f₂, Option f₃)` on tagged frames. -/
def checkWordStackWindows {Tok : Type u₁}
    (winOk : (Tok × WordStackCountTag) → (Tok × WordStackCountTag) →
      Option (Tok × WordStackCountTag) → Bool) :
    List (Tok × ℕ) → Bool
  | [] => true
  | [_] => true
  | [(t₁, d₁), (t₂, d₂)] =>
      winOk (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      winOk (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
        (some (t₃, tagWordStackCount d₃)) &&
      checkWordStackWindows winOk ((t₂, d₂) :: (t₃, d₃) :: rest)

/-- Checks the bottom-most tagged frame on a non-empty half-tape (`true` on `[]`). -/
def checkWordStackTail {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) (xs : List (Tok × ℕ)) : Bool :=
  List.rec true
    (fun f rest ih => List.casesOn rest (tailOk (f.1, tagWordStackCount f.2)) (fun _ _ => ih))
    xs

theorem checkWordStackTail_nil {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) :
    checkWordStackTail tailOk [] = true := rfl

theorem checkWordStackTail_singleton {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) (t : Tok) (d : ℕ) :
    checkWordStackTail tailOk [(t, d)] = tailOk (t, tagWordStackCount d) := rfl

theorem checkWordStackTail_cons_cons {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) (f₁ f₂ : Tok × ℕ) (rest : List (Tok × ℕ)) :
    checkWordStackTail tailOk (f₁ :: f₂ :: rest) = checkWordStackTail tailOk (f₂ :: rest) := rfl

/-- Evaluates the hard, data-driven `ValidState` check determined by `g` on `(mode, L, R)`. -/
def evalOneSidedValid {StackMode : Type u₁} {TokL : Type v₁} {TokR : Type w₁} {ndDfaStates : ℕ}
    (g : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates)
    (s : GuardedStackState StackMode TokL TokR) : Bool :=
  let headL := (s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)
  let headR := (s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)
  let dfaOk := match g.dfa with
    | .leftSide dfaL => evalOneSidedDfa dfaL s.mode s.L s.R
    | .rightSide dfaR => evalOneSidedDfa dfaR s.mode s.R s.L
  g.headOkL s.mode headL &&
  g.headOkR s.mode headR &&
  checkWordStackWindows g.winOkL s.L &&
  checkWordStackWindows g.winOkR s.R &&
  checkWordStackTail g.tailOkL s.L &&
  checkWordStackTail g.tailOkR s.R &&
  dfaOk

/--
Trusted Definition (`HasOneSidedWordStackReduction`):
`M`'s blank-tape trajectory enters a structurally guarded one-sided word-stack macro-system
`(GuardedStackState StackMode TokL TokR, guard, evalStackCfg, stepStack)` combining:
1. Finite nullary `StackMode` (`1..6`), `TokL` (`1..5`), `TokR` (`1..5`, `2 ≤ |TokL| + |TokR|`),
   multi-cell word encodings (`1 ≤ |word t| ≤ 8`, `stride ≤ 8`, `1 ≤ offset ≤ 2`,
   `stride = 0 → offset = 1`, `|word| = 1 → 1 ≤ stride`, mixed multi-cell words, `base.length ≤ 8`),
   bounded view prefixes `≤ 8` (`IsValidGuardedStackModes`), global `evalStackCfg` injectivity,
   control-state elimination (`state_eliminated`), canonical frame hygiene (`GuardedMergedFrames`,
   `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`,
   `GuardedAnchoredFrames`), and bilateral `GuardedCoalescedWord` (`tL`, `tR`).
2. One-sided topological nowhere-density: `guard.dfa.side` satisfies cylinder-exclusion
   `IsTrulyNowhereDenseFamily` (`int(cl(E)) = ∅`) and non-trivial blank-orbit stack growth
   (`2 ≤ len` and `≥ 24` bits within `≤ 16384` macro steps), while the dense opposite side
   needs zero DFAs and zero nowhere-density hypotheses.
3. Hard,
    data-driven `ValidState` (`evalOneSidedValid guard s = true`) with bounded `ndDfaStates ≤ 47`
   (`≤ 48` DFA states on `guard.dfa.side` only, `WordStackCountTag := Fin 5 × Bool`), plus
   `UnifiedJBLU`, `GSFinalStepDir`, `step_none_halts` (`≤ 64`), `s_depth`, `s_sweep`,
   blank-tape entry `s₀`, bilateral `orbit_word_sweep_{L,R}`, and `modes_visited ≤ 2048`.
-/
def HasOneSidedWordStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (StackMode TokL TokR : Type)
    (ndDfaStates : ℕ)
    (specL : GuardedStackSpec (Fin (k + 2)) TokL)
    (specR : GuardedStackSpec (Fin (k + 2)) TokR)
    (guard : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates)
    (evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ)
    (stepStack : GuardedStackState StackMode TokL TokR →
      Option (GuardedStackState StackMode TokL TokR))
    (IsInOneSidedWordStackSystem : Cfg (Fin (k + 2)) Λ → Prop)
    (modeIsRight : StackMode → Bool)
    (modePfxL modePfxR : StackMode → List (Fin (k + 2)))
    (tL : TokL)
    (tR : TokR),
    ndDfaStates ≤ 47 ∧
    specL.base.length ≤ 8 ∧ specR.base.length ≤ 8 ∧
    Function.Injective specL.word ∧ Function.Injective specR.word ∧
    (∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes) ∧
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b))) ∧
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg ∧
    (∀ s₁ s₂, evalOneSidedValid guard s₁ = true → evalOneSidedValid guard s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂) ∧
    (∀ cfg, IsInOneSidedWordStackSystem cfg ↔
      ∃ s, evalOneSidedValid guard s = true ∧ cfg = evalStackCfg s) ∧
    (∀ s, evalOneSidedValid guard s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R) ∧
    (StackSide.casesOn (motive := fun _ => Prop) guard.dfa.side
      (IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
        (fun s => encGuardedHalf specL s.L))
      (IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
        (fun s => encGuardedHalf specR s.R))) ∧
    (2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
      (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
      ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specL tL s.L) ∧
    (2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
      (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
      ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specR tR s.R) ∧
    (∃ q_elim : Λ, ∀ s, evalOneSidedValid guard s = true → (evalStackCfg s).q ≠ some q_elim) ∧
    (∀ s s', evalOneSidedValid guard s = true → stepStack s = some s' →
      evalOneSidedValid guard s' = true ∧ ∃ n,
        UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
          (gsEffCushionLen specL (modePfxL s.mode) s.L)
          (gsEffCushionLen specR (modePfxR s.mode) s.R)
          (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
          (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
          s.L s'.L s.R s'.R n ∧
        (modeIsRight s.mode = true → modeIsRight s'.mode = false →
          GSFinalStepDir M (evalStackCfg s) n Dir.left) ∧
        (modeIsRight s.mode = false → modeIsRight s'.mode = true →
          GSFinalStepDir M (evalStackCfg s) n Dir.right) ∧
        ((evalStackCfg s) [M]⊢^{n} evalStackCfg s')) ∧
    (∀ s, evalOneSidedValid guard s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
        n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone) ∧
    (∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guard (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length) ∧
    (∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guard (s_sweep D) = true ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg (s_sweep D)) [M]⊢^{n} evalStackCfg s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))) ∧
    ∃ s₀ : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guard s₀ = true ∧
      s₀.L.length + s₀.R.length ≤ 6 ∧
      ((init []) [M]⊢⁺ evalStackCfg s₀) ∧
      (∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
        8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
        iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
        iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
        12 ≤ guardedTotalBitLen specL specR s_g1 ∧
        guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
        2 ≤ s_g1.L.length + s_g1.R.length) ∧
      (∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
        8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
        iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
        iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
        (StackSide.casesOn (motive := fun _ => Prop) guard.dfa.side
          (2 ≤ s_nd1.L.length ∧
           12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L)
          (2 ≤ s_nd1.R.length ∧
           12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R))) ∧
      (∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
        k_orbL ≤ 16384 ∧
        iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
        stepStack s_orbL = some s_orbL' ∧
        ∃ d rest, s_orbL.L = (tL, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L) ∧
      (∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
        k_orbR ≤ 16384 ∧
        iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
        stepStack s_orbR = some s_orbR' ∧
        ∃ d rest, s_orbR.R = (tR, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R) ∧
      (∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
        n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m)

-- END TRUSTED DEFINITIONS

namespace OneSidedWordStack

/-! ### Local Combinators & `evalOneSidedValid` Decomposition Helpers -/

theorem evalOneSidedValid_iff_parts {StackMode : Type u₁} {TokL : Type v₁}
    {TokR : Type w₁} {ndDfaStates : ℕ}
    (g : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates)
    (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid g s = true ↔
      g.headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      g.headOkR s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      checkWordStackWindows g.winOkL s.L = true ∧
      checkWordStackWindows g.winOkR s.R = true ∧
      checkWordStackTail g.tailOkL s.L = true ∧
      checkWordStackTail g.tailOkR s.R = true ∧
      (match g.dfa with
       | .leftSide dfaL => evalOneSidedDfa dfaL s.mode s.L s.R = true
       | .rightSide dfaR => evalOneSidedDfa dfaR s.mode s.R s.L = true) := by
  unfold evalOneSidedValid
  cases g.dfa <;> simp [Bool.and_eq_true, and_assoc]

theorem checkWordStackWindows_tail {Tok : Type u₁}
    (winOk : (Tok × WordStackCountTag) → (Tok × WordStackCountTag) →
      Option (Tok × WordStackCountTag) → Bool) :
    ∀ {f : Tok × ℕ} {rest : List (Tok × ℕ)},
      checkWordStackWindows winOk (f :: rest) = true →
      checkWordStackWindows winOk rest = true
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | _, _ :: _ :: _, h => (Bool.and_eq_true _ _ |>.mp h).2

theorem checkWordStackTail_tail {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) :
    ∀ {f : Tok × ℕ} {rest : List (Tok × ℕ)},
      rest ≠ [] →
      checkWordStackTail tailOk (f :: rest) = true →
      checkWordStackTail tailOk rest = true
  | _, [], hne, _ => absurd rfl hne
  | _, _ :: _, _, h => h

/-! ### Named Witness Bundle & Constructive Soundness (`IsHalt` / `IsNotHalt`) -/

/-- Named witness bundle for `HasOneSidedWordStackReduction M`, compiling directly to the
    canonical existential spine while giving every obligation a readable field name. -/
structure OneSidedWordStackWitness {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) where
  StackMode : Type
  TokL : Type
  TokR : Type
  ndDfaStates : ℕ
  specL : GuardedStackSpec (Fin (k + 2)) TokL
  specR : GuardedStackSpec (Fin (k + 2)) TokR
  guard : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates
  evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ
  stepStack : GuardedStackState StackMode TokL TokR →
    Option (GuardedStackState StackMode TokL TokR)
  IsInOneSidedWordStackSystem : Cfg (Fin (k + 2)) Λ → Prop
  modeIsRight : StackMode → Bool
  modePfxL : StackMode → List (Fin (k + 2))
  modePfxR : StackMode → List (Fin (k + 2))
  tL : TokL
  tR : TokR
  ndDfaStates_le : ndDfaStates ≤ 47
  baseL_le : specL.base.length ≤ 8
  baseR_le : specR.base.length ≤ 8
  wordL_inj : Function.Injective specL.word
  wordR_inj : Function.Injective specR.word
  modes : List StackMode
  modes_nodup : modes.Nodup
  modes_pos : 1 ≤ modes.length
  modes_le : modes.length ≤ 6
  modes_mem : ∀ m : StackMode, m ∈ modes
  toksL : List TokL
  toksR : List TokR
  toksL_nodup : toksL.Nodup
  toksR_nodup : toksR.Nodup
  toksL_pos : 1 ≤ toksL.length
  toksL_le : toksL.length ≤ 5
  toksR_pos : 1 ≤ toksR.length
  toksR_le : toksR.length ≤ 5
  toks_sum_ge : 2 ≤ toksL.length + toksR.length
  toksL_wf : ∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
    1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
    (specL.stride t = 0 → specL.offset t = 1) ∧
    ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
    (2 ≤ (specL.word t).length →
      ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)
  toksR_wf : ∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
    1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
    (specR.stride t = 0 → specR.offset t = 1) ∧
    ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
    (2 ≤ (specR.word t).length →
      ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)
  valid_modes : IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg
  eval_injective : ∀ s₁ s₂,
    evalOneSidedValid guard s₁ = true →
    evalOneSidedValid guard s₂ = true →
    evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂
  in_system_iff : ∀ cfg, IsInOneSidedWordStackSystem cfg ↔
    ∃ s, evalOneSidedValid guard s = true ∧ cfg = evalStackCfg s
  valid_frames : ∀ s, evalOneSidedValid guard s = true →
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R
  nowhere_dense_nd : match guard.dfa.side with
    | .leftSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
          (fun s => encGuardedHalf specL s.L)
    | .rightSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
          (fun s => encGuardedHalf specR s.R)
  coalesced_word_L : 2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
    (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
    ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specL tL s.L
  coalesced_word_R : 2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
    (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
    ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specR tR s.R
  state_eliminated : ∃ q_elim : Λ, ∀ s,
      evalOneSidedValid guard s = true → (evalStackCfg s).q ≠ some q_elim
  step_sound : ∀ s s', evalOneSidedValid guard s = true → stepStack s = some s' →
    evalOneSidedValid guard s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir M (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir M (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [M]⊢^{n} evalStackCfg s')
  step_none_halts : ∀ s, evalOneSidedValid guard s = true → stepStack s = none →
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
      n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone
  s_depth : ℕ → GuardedStackState StackMode TokL TokR
  depth_unbounded : ∀ D : ℕ, evalOneSidedValid guard (s_depth D) = true ∧
    D ≤ (s_depth D).L.length + (s_depth D).R.length
  s_sweep : ℕ → GuardedStackState StackMode TokL TokR
  sweep_unbounded : ∀ D : ℕ, evalOneSidedValid guard (s_sweep D) = true ∧
    ∃ s' n,
      stepStack (s_sweep D) = some s' ∧
      D + 1 ≤ n ∧
      UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
        (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
      (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [M]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest,
          (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
          D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest,
          (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
          D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))
  s₀ : GuardedStackState StackMode TokL TokR
  init_valid : evalOneSidedValid guard s₀ = true
  init_compact : s₀.L.length + s₀.R.length ≤ 6
  init_reaches : (init []) [M]⊢⁺ evalStackCfg s₀
  orbit_growth : ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
    8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
    iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
    iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
    12 ≤ guardedTotalBitLen specL specR s_g1 ∧
    guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
    2 ≤ s_g1.L.length + s_g1.R.length
  orbit_nd_growth : ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
    8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
    iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
    iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
    (match guard.dfa.side with
     | .leftSide =>
         2 ≤ s_nd1.L.length ∧
         12 ≤ guardedStackBitLen specL s_nd1.L ∧
         guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
     | .rightSide =>
         2 ≤ s_nd1.R.length ∧
         12 ≤ guardedStackBitLen specR s_nd1.R ∧
         guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R)
  orbit_word_sweep_L : ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
    k_orbL ≤ 16384 ∧
    iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
    stepStack s_orbL = some s_orbL' ∧
    ∃ d rest, s_orbL.L = (tL, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L
  orbit_word_sweep_R : ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
    k_orbR ≤ 16384 ∧
    iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
    stepStack s_orbR = some s_orbR' ∧
    ∃ d rest, s_orbR.R = (tR, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R
  modes_visited : ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
    n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m

/-- Converts a `OneSidedWordStackWitness M` into `HasOneSidedWordStackReduction M`. -/
theorem OneSidedWordStackWitness.toHasOneSidedWordStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M) :
    HasOneSidedWordStackReduction M :=
  ⟨W.StackMode, W.TokL, W.TokR, W.ndDfaStates, W.specL, W.specR, W.guard, W.evalStackCfg,
    W.stepStack, W.IsInOneSidedWordStackSystem, W.modeIsRight, W.modePfxL, W.modePfxR, W.tL, W.tR,
    W.ndDfaStates_le, W.baseL_le, W.baseR_le, W.wordL_inj, W.wordR_inj,
    ⟨W.modes, W.modes_nodup, W.modes_pos, W.modes_le, W.modes_mem⟩,
    ⟨W.toksL, W.toksR, W.toksL_nodup, W.toksR_nodup, W.toksL_pos, W.toksL_le,
      W.toksR_pos, W.toksR_le, W.toks_sum_ge, W.toksL_wf, W.toksR_wf⟩,
    W.valid_modes, W.eval_injective, W.in_system_iff, W.valid_frames,
    (by cases hside : W.guard.dfa.side <;> simpa [hside] using W.nowhere_dense_nd),
    W.coalesced_word_L, W.coalesced_word_R, W.state_eliminated,
    W.step_sound, W.step_none_halts,
    ⟨W.s_depth, W.depth_unbounded⟩, ⟨W.s_sweep, W.sweep_unbounded⟩,
    ⟨W.s₀, W.init_valid, W.init_compact, W.init_reaches, W.orbit_growth,
      (by cases hside : W.guard.dfa.side <;> simpa [hside] using W.orbit_nd_growth),
      W.orbit_word_sweep_L, W.orbit_word_sweep_R, W.modes_visited⟩⟩

private theorem multiStep_trans {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} {m n : ℕ}
    (h₁ : c₁ [M]⊢^{m} c₂) (h₂ : c₂ [M]⊢^{n} c₃) :
    c₁ [M]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rcases h : (Option.bind · (step M))^[m] (some c₁) with _ | c'
  · rw [h] at h₁; nomatch h₁
  · rw [h] at h₁; cases h₁; exact h₂

private theorem multiStep_none_of_step_none {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {cfg : Cfg Γ Λ} (hnone : (step M cfg).isNone = true) :
    ∀ r : ℕ, multiStep M cfg (r + 1) = none
  | 0 => by
      unfold multiStep
      cases hs : step M cfg with
      | none => simp [hs]
      | some _ => rw [hs] at hnone; nomatch hnone
  | r + 1 => by
      have ih := multiStep_none_of_step_none hnone r
      unfold multiStep at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      rfl

private theorem multiStep_split_after {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {c₀ cfg : Cfg Γ Λ} {m r : ℕ}
    (hm : multiStep M c₀ m = some cfg) :
    multiStep M c₀ (m + r) = multiStep M cfg r := by
  unfold multiStep at hm ⊢
  rw [Nat.add_comm m r, Function.iterate_add_apply, hm]

/-- Every state reached by `iterGuardedStack` from `s₀` satisfies `evalOneSidedValid guard s = true`
    and is reached from `init []` in at least `m + 1` raw TM steps. -/
theorem OneSidedWordStackWitness.iter_valid_and_reaches {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M) :
    ∀ (m : ℕ) {s : GuardedStackState W.StackMode W.TokL W.TokR},
      iterGuardedStack W.stepStack m W.s₀ = some s →
      evalOneSidedValid W.guard s = true ∧ ∃ N, m + 1 ≤ N ∧ ((init []) [M]⊢^{N} W.evalStackCfg s)
  | 0, s, h => by
      simp only [GuardedStack.iterGuardedStack_zero, Option.some.injEq] at h
      subst h
      rcases W.init_reaches with ⟨N₀, hN₀, hms₀⟩
      exact ⟨W.init_valid, N₀, by omega, hms₀⟩
  | m + 1, s, h => by
      have hsplit : iterGuardedStack W.stepStack (m + 1) W.s₀ =
          (iterGuardedStack W.stepStack m W.s₀).bind (iterGuardedStack W.stepStack 1) :=
        GuardedStack.iterGuardedStack_add W.stepStack m 1 W.s₀
      rw [hsplit] at h
      rcases hm : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
      · rw [hm] at h; nomatch h
      · rw [hm] at h
        change iterGuardedStack W.stepStack 1 s_m = some s at h
        rw [GuardedStack.iterGuardedStack_one] at h
        rcases W.iter_valid_and_reaches m hm with ⟨hval_m, N₁, hN₁, hreach_m⟩
        rcases W.step_sound s_m s hval_m h with ⟨hval_s, n₂, hprog, _, _, hstep⟩
        exact ⟨hval_s, N₁ + n₂, by have := hprog.1; omega, multiStep_trans hreach_m hstep⟩

/-- **Soundness Theorem 1 (Halting Exit)**: if `iterGuardedStack W.stepStack m W.s₀ = none`,
    then `M` genuinely halts from `init []` (`IsHalt M`). -/
theorem OneSidedWordStackWitness.halts_of_iter_none {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M)
    {m : ℕ} (hnone : iterGuardedStack W.stepStack m W.s₀ = none) :
    IsHalt M := by
  rcases GuardedStack.extract_iter_none W.stepStack m W.s₀ hnone with ⟨j, s, _, hij, hs_none⟩
  rcases W.iter_valid_and_reaches j hij with ⟨hval, N, _, hreach⟩
  rcases W.step_none_halts s hval hs_none with ⟨n_h, cfg_h, _, hms_h, hhalt⟩
  exact ⟨cfg_h, ⟨N + n_h, multiStep_trans hreach hms_h⟩, hhalt⟩

/-- **Soundness Theorem 2 (Non-Halting Soundness)**: if `iterGuardedStack W.stepStack m W.s₀` is
    `some` for every `m : ℕ`, then `M` never halts on the blank tape (`IsNotHalt M`). -/
theorem OneSidedWordStackWitness.isNotHalt_of_iter_some {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M)
    (htotal_orb : ∀ m : ℕ, (iterGuardedStack W.stepStack m W.s₀).isSome = true) :
    IsNotHalt M := by
  intro cfg ⟨m, hm⟩
  rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
  · have hc := htotal_orb m; rw [hiter] at hc; nomatch hc
  · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
    cases hs : step M cfg with
    | some _ => rfl
    | none =>
        have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
        rw [hsplit, multiStep_split_after hm,
          multiStep_none_of_step_none (by simp [hs])] at hreachN
        nomatch hreachN

/-- Corollary: if `W.stepStack` is total on valid states, then `IsNotHalt M`. -/
theorem OneSidedWordStackWitness.isNotHalt_of_total {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M)
    (htotal : ∀ s, evalOneSidedValid W.guard s = true → (W.stepStack s).isSome = true) :
    IsNotHalt M := by
  refine W.isNotHalt_of_iter_some ?_
  intro m
  suffices ∃ s, iterGuardedStack W.stepStack m W.s₀ = some s by
    rcases this with ⟨s, hs⟩; simp [hs]
  induction m with
  | zero => exact ⟨W.s₀, rfl⟩
  | succ m ih =>
      rcases ih with ⟨s_m, hs_m⟩
      rcases W.iter_valid_and_reaches m hs_m with ⟨hval_m, _⟩
      rcases hst : W.stepStack s_m with _ | s'
      · have hc := htotal s_m hval_m; rw [hst] at hc; nomatch hc
      · refine ⟨s', ?_⟩
        rw [GuardedStack.iterGuardedStack_add W.stepStack m 1 W.s₀, hs_m]
        simp [iterGuardedStack, hst]

/-- **Soundness Theorem 3 (Constructive Biconditional Halting Equivalence)**:
    `M` halts on `init []` if and only if the guarded macro-orbit from `W.s₀` reaches `none`. -/
theorem OneSidedWordStackWitness.isHalt_iff {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M) :
    IsHalt M ↔ ∃ j s, iterGuardedStack W.stepStack j W.s₀ = some s ∧ W.stepStack s = none := by
  constructor
  · rintro ⟨cfg, ⟨m, hm⟩, hnone⟩
    rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
    · rcases GuardedStack.extract_iter_none W.stepStack m W.s₀ hiter with ⟨j, s, _, hij, hs_none⟩
      exact ⟨j, s, hij, hs_none⟩
    · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
      have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
      rw [hsplit, multiStep_split_after hm, multiStep_none_of_step_none hnone] at hreachN
      nomatch hreachN
  · rintro ⟨j, s, hij, hs_none⟩
    have hnone_succ : iterGuardedStack W.stepStack (j + 1) W.s₀ = none := by
      rw [GuardedStack.iterGuardedStack_add W.stepStack j 1 W.s₀, hij]
      simp [iterGuardedStack, hs_none]
    exact W.halts_of_iter_none hnone_succ

/-- **Anti-Vacuity & Anti-1-Step-Unrolling Theorem**:
    Every `HasOneSidedWordStackReduction M` admits valid states of arbitrarily large stack depth
    and single macro-transitions requiring arbitrarily many raw TM steps (`∀ C, ∃ s s' n,
        C + 1 ≤ n`). -/
theorem hasOneSidedWordStackReduction_unbounded {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (h : HasOneSidedWordStackReduction M) :
    ∀ C : ℕ, ∃ (cfg₁ cfg₂ : Cfg (Fin (k + 2)) Λ) (n : ℕ),
      C + 1 ≤ n ∧ (cfg₁ [M]⊢^{n} cfg₂) := by
  rcases h with ⟨StackMode, TokL, TokR, ndDfaStates, specL, specR, guard, evalStackCfg,
    stepStack, IsInOneSidedWordStackSystem,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨s_sweep, hsweep⟩, _⟩
  intro C
  rcases hsweep C with ⟨_, s', n, _, hCn, _, _, _, hreach, _⟩
  exact ⟨evalStackCfg (s_sweep C), evalStackCfg s', n, hCn, hreach⟩

end OneSidedWordStack

end

namespace SixState

/-- State `A` (`0 : Fin 6`), the initial state. -/
abbrev A : Fin 6 := 0
/-- State `B` (`1 : Fin 6`). -/
abbrev B : Fin 6 := 1
/-- State `C` (`2 : Fin 6`). -/
abbrev C : Fin 6 := 2
/-- State `D` (`3 : Fin 6`). -/
abbrev D : Fin 6 := 3
/-- State `E` (`4 : Fin 6`). -/
abbrev E : Fin 6 := 4
/-- State `F` (`5 : Fin 6`). -/
abbrev F : Fin 6 := 5

end SixState

namespace ThreeState

/-- State `A` (`0 : Fin 3`), the initial state. -/
abbrev A : Fin 3 := 0
/-- State `B` (`1 : Fin 3`). -/
abbrev B : Fin 3 := 1
/-- State `C` (`2 : Fin 3`). -/
abbrev C : Fin 3 := 2

end ThreeState

/-- Canonical `NeZero 2` instance for `(states, 2)` Turing machines. -/
instance (priority := high) instNeZeroTwo : @NeZero ℕ Zero.ofOfNat0 2 := Nat.instNeZeroSucc

/-- Canonical `NeZero 3` instance for `(3, 3)` Turing machines. -/
instance (priority := high) instNeZeroThree : @NeZero ℕ Zero.ofOfNat0 3 := Nat.instNeZeroSucc

/-- Canonical `NeZero 5` instance for `(2, 5)` Turing machines. -/
instance (priority := high) instNeZeroFive : @NeZero ℕ Zero.ofOfNat0 5 := Nat.instNeZeroSucc

/-- Canonical `NeZero 6` instance for `(6, symbols)` Turing machines. -/
instance (priority := high) instNeZeroSix : @NeZero ℕ Zero.ofOfNat0 6 := Nat.instNeZeroSucc

end BusyBeaver

namespace ConjectureMachines
variable {states symbols : ℕ} [NeZero states] [NeZero symbols]

/-- Convert a `ConjectureMachines.Machine states symbols` into a
`BusyBeaver.Machine (Fin symbols) (Fin states)`. -/
def Machine.toBB (M : Machine states symbols) :
    BusyBeaver.Machine (Fin symbols) (Fin states) :=
  fun q s => (M.transition q s).map fun (a, d, q') => (some q', BusyBeaver.Stmt.write a d)

end ConjectureMachines

namespace BusyBeaver
open Turing SixState

namespace M_1RB0LB_1LC0RE_1LA1LD_0LCHHH_0RB0RF_1RE1RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def cfg_S0z (a c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight B (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(c))
      ((ListBlank.append [0, 1] default))))) (ListBlank.append [1, 0, 1] ((ListBlank.append
      (([0, 1] : List (Fin 2))^(a)) ((ListBlank.append [1] default)))))))
def cfg_S0p (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight B (ListBlank.append (([0] : List (Fin 2))^(b)) ((ListBlank.append [1, 0]
      ((ListBlank.append (([1, 0] : List (Fin 2))^(c)) ((ListBlank.append [0, 1] default)))))))
      (ListBlank.append [0, 0, 1] ((ListBlank.append (([0, 1] : List (Fin 2))^(a))
      ((ListBlank.append [1] default)))))))
def cfg_T1 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight F (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(j))
      ((ListBlank.append [1, 0, 0, 1] ((ListBlank.append (([0] : List (Fin 2))^(m))
      ((ListBlank.append [1] default))))))))) (ListBlank.append [1] default)))
def cfg_T0 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight F (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(j))
      ((ListBlank.append [1, 0, 0, 1] ((ListBlank.append (([0] : List (Fin 2))^(m))
      ((ListBlank.append [1, 1] default))))))))) (ListBlank.append [1] default)))
def cfg_T11 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight F (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(j))
      ((ListBlank.append [1, 0, 0, 1] ((ListBlank.append (([0] : List (Fin 2))^(m))
      ((ListBlank.append [1, 0, 1] default))))))))) (ListBlank.append [1] default)))
def cfg_T3 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight F (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(j))
      ((ListBlank.append [1, 0, 0, 1] ((ListBlank.append (([0] : List (Fin 2))^(m))
      ((ListBlank.append [1, 0, 0, 0, 1] default))))))))) (ListBlank.append [1] default)))
def cfg_T10 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight F (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(j))
      ((ListBlank.append [1, 0, 0, 1] ((ListBlank.append (([0] : List (Fin 2))^(m))
      ((ListBlank.append [1, 0, 1, 1] default))))))))) (ListBlank.append [1] default)))
def cfg_Tn (j : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight F (ListBlank.append [0] ((ListBlank.append (([1, 0] : List (Fin 2))^(j))
      ((ListBlank.append [1, 0, 0, 1] default))))) (ListBlank.append [1] default)))
def cfg_Ea (n : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight B (ListBlank.append [1, 0, 0, 0, 0, 1, 0] ((ListBlank.append (([1, 0] : List
      (Fin 2))^(n)) ((ListBlank.append [1, 0, 0, 0, 1, 0, 1] default))))) (ListBlank.append [1]
      default)))
def cfg_Eb (k t : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight B (ListBlank.append [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
      1, 0, 1, 0, 1, 0, 0, 0, 1] ((ListBlank.append (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 1] : List (Fin 2))^(k)) ((ListBlank.append (([0] : List (Fin 2))^(t))
      ((ListBlank.append [1, 1, 0, 1] default))))))) (ListBlank.append [1] default)))
def cfg_Ec (n : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight B (ListBlank.append [1, 0, 0, 0, 0, 1, 0] ((ListBlank.append (([1, 0] : List
      (Fin 2))^(n)) ((ListBlank.append [1] default))))) (ListBlank.append [1] default)))
def cfg_Ed (k t : ℕ) : Cfg (Fin 2) (Fin 6) :=
  ((Cfg.headRight B (ListBlank.append [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
      1, 0, 1, 0, 1, 0, 0, 0, 1] ((ListBlank.append (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 1] : List (Fin 2))^(k)) ((ListBlank.append (([0] : List (Fin 2))^(t))
      ((ListBlank.append [1] default))))))) (ListBlank.append [1] default)))
def pat_B : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [0] 2 (.rep [1, 0] 0 (.rep [1, 0] 3 (.rep [0, 1] 0
      (.rep [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1]
          1
        (.rep [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] 4
          (.rep [0] 5 (.rep [1, 1, 0] 6 (.rep [1] 1 .default))))))))
    head := some B
    right := .rep [0, 0, 1] 0 (.sym 1 .default) }
def cond_B : VarCond :=
  .or (.and (.ge_const 0 1) (.and (.not (.ge_const 0 2)) (.and (.not (.ge_const 1 1))
        (.and (.not (.ge_const 4 1)) (.and (.not (.ge_const 5 1)) (.not (.ge_const 6 1)))))))
      (.and (.not (.ge_const 0 1)) (.and (.ge_const 1 1) (.and (.not (.ge_const 1 2))
        (.and (.not (.ge_const 2 1)) (.and (.not (.ge_const 3 1)) (.not (.ge_const 6 2)))))))
def pat_F : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.rep [1, 0] 1 (.sym 1 (.sym 0 (.sym 0 (.sym 1
      (.rep [0] 2 (.rep [1] 0 .default)))))))
    head := some F
    right := .sym 1 .default }
def cond_F : VarCond :=
  .or (.and (.ge_const 0 1) (.and (.not (.ge_const 0 2)) (.not (.ge_const 1 1))))
      (.and (.not (.ge_const 0 1)) (.not (.ge_const 2 1)))
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_B, cond_B), (pat_F, cond_F)]
inductive State where
  | S0z (a c : ℕ)
  | S0p (a b c : ℕ)
  | T1 (j m : ℕ)
  | T0 (j m : ℕ)
  | T11 (j m : ℕ)
  | T3 (j m : ℕ)
  | T10 (j m : ℕ)
  | Tn (j : ℕ)
  | Ea (n : ℕ)
  | Eb (k t : ℕ)
  | Ec (n : ℕ)
  | Ed (k t : ℕ)
  deriving DecidableEq, Repr
def start : State := .T1 0 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .S0z a c => cfg_S0z a c
  | .S0p a b c => cfg_S0p a b c
  | .T1 j m => cfg_T1 j m
  | .T0 j m => cfg_T0 j m
  | .T11 j m => cfg_T11 j m
  | .T3 j m => cfg_T3 j m
  | .T10 j m => cfg_T10 j m
  | .Tn j => cfg_Tn j
  | .Ea n => cfg_Ea n
  | .Eb k t => cfg_Eb k t
  | .Ec n => cfg_Ec n
  | .Ed k t => cfg_Ed k t
def next : State → Option State
  | .S0z a 0 => some (.T1 0 (2 * a + 3))
  | .S0z a (c + 1) => some (.S0p 0 (2 * a + 4) c)
  | .S0p a 0 c => some (.S0p 0 (2 * a + 1) (c + 4))
  | .S0p a 1 c => some (.S0p (a + 2) 0 (c + 2))
  | .S0p a 2 c => some (.S0z (a + 2) c)
  | .S0p a (b + 3) c => some (.S0p (a + 2) b c)
  | .T1 _ 0 => some (.Tn 0)
  | .T1 j 1 => some (.T11 0 (2 * j + 7))
  | .T1 j 2 => some (.S0p 0 (2 * j + 5) 3)
  | .T1 j (m + 3) => some (.T1 (j + 2) m)
  | .T0 j 0 => some (.S0z (j + 1) 0)
  | .T0 _ 1 => none
  | .T0 j 2 => some (.S0z (j + 2) 0)
  | .T0 j (m + 3) => some (.T0 (j + 2) m)
  | .T11 j 0 => some (.T1 0 (2 * j + 6))
  | .T11 j 1 => some (.T3 0 (2 * j + 7))
  | .T11 j 2 => some (.Ea j)
  | .T11 j (m + 3) => some (.T11 (j + 2) m)
  | .T3 j 0 => some (.T1 0 (2 * j + 8))
  | .T3 j 1 => some (.T10 0 (2 * j + 7))
  | .T3 j 2 => some (.Ec j)
  | .T3 j (m + 3) => some (.T3 (j + 2) m)
  | .T10 j 0 => some (.T0 0 (2 * j + 6))
  | .T10 _ 1 => none
  | .T10 _ 2 => none
  | .T10 j (m + 3) => some (.T10 (j + 2) m)
  | .Tn j => some (.Tn (j + 2))
  | .Ea n => some (.Eb 0 (2 * n + 1))
  | .Eb k t => some (.Eb (k + 1) t)
  | .Ec n => some (.Ed 0 (2 * n + 1))
  | .Ed k t => some (.Ed (k + 1) t)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | S (b c : ℕ)
  | T (m : ℕ)
  | Tn (j : ℕ)
  | Eb (k t : ℕ)
  | Ed (k t : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .T 1
def toState : HighLevelState → State
  | .S b c => .S0p 0 b c
  | .T m => .T1 0 m
  | .Tn j => .Tn j
  | .Eb k t => .Eb k t
  | .Ed k t => .Ed k t
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .S b c =>
    let a := 2 * (b / 3)
    if b % 3 = 0 then some (.S (2 * a + 1) (c + 4))
    else if b % 3 = 1 then some (.S (2 * a + 5) (c + 6))
    else if c = 0 then some (.T (2 * a + 7))
    else some (.S (2 * a + 8) (c - 1))
  | .T m =>
    let j0 := 2 * (m / 3)
    if m % 3 = 0 then some (.Tn 0)
    else if m % 3 = 2 then some (.S (2 * j0 + 5) 3)
    else
      let m1 := 2 * j0 + 7
      let j1 := 2 * (m1 / 3)
      if m1 % 3 = 0 then some (.T (2 * j1 + 6))
      else if m1 % 3 = 2 then some (.Eb 0 (2 * j1 + 1))
      else
        let m2 := 2 * j1 + 7
        let j2 := 2 * (m2 / 3)
        if m2 % 3 = 0 then some (.T (2 * j2 + 8))
        else if m2 % 3 = 2 then some (.Ed 0 (2 * j2 + 1))
        else
          let m3 := 2 * j2 + 7
          let j3 := 2 * (m3 / 3)
          if m3 % 3 ≠ 0 then none
          else
            let m4 := 2 * j3 + 6
            let j4 := 2 * (m4 / 3)
            if m4 % 3 = 1 then none
            else if m4 % 3 = 0 then some (.T (2 * j4 + 5))
            else some (.T (2 * j4 + 7))
  | .Tn j => some (.Tn (j + 2))
  | .Eb k t => some (.Eb (k + 1) t)
  | .Ed k t => some (.Ed (k + 1) t)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LB_1LC0RE_1LA1LD_0LCHHH_0RB0RF_1RE1RB
namespace M_1RB0LC_0LC0RF_1RD1LC_0RA1LE_HHH0LD_1LF1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_H : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some A
    right := .rep [1] 1 (.rep [0, 1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_H, .true)]
inductive State where
  /-- $H(a, b, c) := 0^\infty\,1^a\,\mathrm{A}{>}\,1^b\,(01)^c\,0^\infty$. -/
  | H (a b c : ℕ)
def start : State := .H 0 0 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .H a b c =>
    Cfg.headRight SixState.A
      (ListBlank.append (([1] : List (Fin 2)) ^ a) default)
      (ListBlank.append (([1] : List (Fin 2)) ^ b)
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ c) default))
def next : State → Option State
  | .H 0 b 0 => if b % 2 = 0 then some (.H 0 0 (b / 2 + 1)) else none
  | .H 0 b 1 => some (.H (b + 2) 0 1)
  | .H 0 b (d + 2) => some (.H (b + 3) 0 (d + 1))
  | .H (a + 1) 0 0 => some (.H (a + 1) 0 1)
  | .H (a + 1) 0 1 => some (.H a 4 0)
  | .H (a + 1) 0 (d + 2) => some (.H a 5 d)
  | .H (a + 1) 1 0 => some (.H a 0 1)
  | .H 1 1 (d + 1) => some (.H 2 0 (d + 2))
  | .H (a + 2) 1 (d + 1) => some (.H a 4 (d + 1))
  | .H (a + 1) 2 c => some (.H a 0 (c + 2))
  | .H 1 (m + 3) c => some (.H (m + 4) 0 (c + 1))
  | .H (a + 2) (m + 3) c => some (.H a (m + 6) c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0LC_0LC0RF_1RD1LC_0RA1LE_HHH0LD_1LF1LA
namespace M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left := .rep [1] 0 .default
      head := some SixState.A
      right := .sym 0 (.rep [1, 1] 1 (.sym 0 (.rep [1] 2 .default))) }, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | E (a k c : ℕ)
  | M_1 (a k d : ℕ)
  | M_0 (n z : ℕ)
def start : State := .E 3 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E a k c =>
    Cfg.headRight SixState.A
      (ListBlank.append (([1] : List (Fin 2)) ^ a) default)
      (ListBlank.append [0] (ListBlank.append (([1, 1] : List (Fin 2)) ^ k)
        (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ c) default))))
  | .M_1 a k d =>
    Cfg.headRight SixState.C
      (ListBlank.append [0] (ListBlank.append [1]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ k)
          (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ a) default)))))
      (ListBlank.append (([1] : List (Fin 2)) ^ (d + 1)) default)
  | .M_0 n z =>
    Cfg.headRight SixState.C
      (ListBlank.append [0] (ListBlank.append [1]
        (ListBlank.append (([1] : List (Fin 2)) ^ n) default)))
      (ListBlank.append (([1] : List (Fin 2)) ^ z) default)
def next : State → Option State
  | .E a 0 c => some (.M_0 a c)
  | .E a 1 c =>
    if c % 2 = 0 then some (.E (a + 3) (c / 2) 0)
    else if c = 1 then none
    else some (.M_0 (a + 5) (c - 3))
  | .E a (k + 2) 0 => some (.M_0 (a + 2) (2 * k + 1))
  | .E a (k + 2) (d + 1) => some (.M_1 (a + 3) k d)
  | .M_1 a k d =>
    if d % 2 = 0 then some (.E (a + 3) k (d + 1))
    else if d = 1 then some (.E a 1 (2 * k + 2))
    else some (.E (a + 3) (k + 1) (d - 1))
  | .M_0 n 0 => some (.E 3 0 (n + 2))
  | .M_0 n (d + 1) =>
    if d % 2 = 0 then
      if n % 2 = 0 then some (.E 3 (n / 2) (d + 1))
      else some (.E 4 (n / 2 + 1) (d + 1))
    else if d = 1 then
      if n % 2 = 0 then some (.E 0 1 (n + 2))
      else some (.E 1 1 (n + 3))
    else
      if n % 2 = 0 then some (.E 3 (n / 2 + 1) (d - 1))
      else some (.E 4 (n / 2 + 2) (d - 1))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | E (p : Bool) (k c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .E false 0 2
def toState : HighLevelState → State
  | .E p k c => .E (if p then 4 else 3) k c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .E p k c =>
    if c % 2 = 1 then
      if k % 2 = 0 then some (.E (!p) (3 * (k / 2) + 2) c)
      else if c = 1 then none
      else if c = 3 then some (.E false 0 (6 * (k / 2) + (if p then 11 else 10)))
      else some (.E p (3 * (k / 2) + (if p then 6 else 5)) (c - 5))
    else if c = 2 * k then
      some (.E false 0 (6 * k + (if p then 6 else 5)))
    else if 2 * k = c + 2 then
      some (.E false 0 (6 * k + (if p then 3 else 2)))
    else if 2 * k ≥ c + 4 then
      some (.E (!p) (3 * (c / 2) + 3) (2 * k - c - 3))
    else if k = 0 then
      some (.E (!p) 3 (c - 2))
    else
      some (.E p (3 * k + (if p then 2 else 1)) (c - 2 * k - 1))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA
namespace M_1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_HHH0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 .default)
    head := some C
    right := .sym 0 (.sym 0 (.sym 1 (.sym 1 (.sym 1 (.sym 1
              (.rep [1] 1 (.rep [0, 1] 2
                (.sym 1 (.sym 1 (.sym 1
                  (.rep [0, 1, 1, 1, 1] 3
                    (.sym 0 (.sym 1 (.sym 1 .default)))))))))))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
inductive State where
  /-- $C(a, f, g, d) :=
    0^\infty\,1^{a+1}\,\mathrm{C}{>}\,00\,1^{f+4}\,(01)^g\,1^3\,(01111)^d\,011\,0^\infty$. -/
  | C (a f g d : ℕ)
def start : State := .C 2 0 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a f g d =>
    Cfg.headRight SixState.C
      (ListBlank.append (([1] : List (Fin 2)) ^ (a + 1)) default)
      (ListBlank.append [0, 0]
        (ListBlank.append (([1] : List (Fin 2)) ^ (f + 4))
          (ListBlank.append (([0, 1] : List (Fin 2)) ^ g)
            (ListBlank.append (([1] : List (Fin 2)) ^ 3)
              (ListBlank.append (([0, 1, 1, 1, 1] : List (Fin 2)) ^ d)
                (ListBlank.append [0, 1, 1] default))))))
def next : State → Option State
  | .C 0 f 0 d =>
    if f % 2 = 0 then some (.C 2 0 (f / 2 + 2) d)
    else some (.C 5 0 (f / 2 + 1) d)
  | .C 0 f 1 d =>
    if f = 0 then some (.C 2 0 0 (d + 2))
    else if f % 2 = 0 then some (.C 5 0 (f / 2 - 1) (d + 1))
    else some (.C 2 0 (f / 2 + 1) (d + 1))
  | .C 0 f (g + 2) d => some (.C (f + 3) 3 g d)
  | .C 1 f 0 d =>
    if f % 2 = 0 then some (.C 0 0 (f / 2 + 3) d)
    else none
  | .C 1 f 1 d =>
    if f % 2 = 0 then none
    else some (.C 0 0 (f / 2 + 2) (d + 1))
  | .C 1 f (g + 2) d => some (.C (f + 4) 3 g d)
  | .C (a + 2) f g d => some (.C a (f + 3) g d)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C0 (g d : ℕ)
  | C2 (g d : ℕ)
  | C5 (g d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C2 0 0
def toState : HighLevelState → State
  | .C0 g d => .C 0 0 g d
  | .C2 g d => .C 2 0 g d
  | .C5 g d => .C 5 0 g d
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def scanG (r : Bool) (f g d : ℕ) : Option HighLevelState :=
  if g = 0 then
    if !r then
      if f % 2 = 0 then some (.C2 (f / 2 + 2) d)
      else some (.C5 (f / 2 + 1) d)
    else
      if f % 2 = 0 then some (.C0 (f / 2 + 3) d)
      else none
  else if g = 1 then
    if !r then
      if f = 0 then some (.C2 0 (d + 2))
      else if f % 2 = 0 then some (.C5 (f / 2 - 1) (d + 1))
      else some (.C2 (f / 2 + 1) (d + 1))
    else
      if f % 2 = 0 then none
      else some (.C0 (f / 2 + 2) (d + 1))
  else
    let s := f + 3 + if r then 1 else 0
    scanG (decide (s % 2 = 1)) (3 * (s / 2) + 3) (g - 2) d
termination_by g
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .C0 g d => scanG false 0 g d
  | .C2 g d => scanG false 3 g d
  | .C5 g d => scanG true 6 g d
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_HHH0LE
namespace M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [0] 0 (.sym 1 (.sym 1 (.sym 1 (.sym 1 .default))))
    head := some F
    right := .rep [1, 1, 1] 1 (.sym 0 (.rep [1] 2 (.sym 0 (.sym 1 (.sym 1 .default))))) }
def pat_Q : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some F
    right := .rep [1, 1, 1] 0
      (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1
        (.sym 1 (.sym 1 (.sym 1 (.sym 0 (.sym 1 (.sym 1 .default)))))))))))) }
def pat_R : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some F
    right := .rep [1, 1, 1] 0
      (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1
        (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 .default)))))))))))) }
def pat_U : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.sym 1 (.sym 1 (.sym 1 .default)))
    head := some F
    right := .rep [1, 1, 1] 0
      (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1
        (.sym 1 (.sym 1 (.sym 1 (.sym 0 (.sym 1 (.sym 1 .default)))))))))))) }
def pat_T : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [0, 0, 0] 0
      (.sym 0 (.sym 0 (.sym 0 (.sym 0 (.sym 0 (.sym 0
        (.sym 0 (.sym 0 (.sym 0 (.sym 0 (.sym 0 (.sym 0
          (.sym 1 (.sym 1 (.sym 1 (.sym 1 .default))))))))))))))))
    head := some F
    right := .sym 0 (.sym 1 (.sym 1 (.sym 1 (.sym 1 .default)))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P, .true), (pat_Q, .true), (pat_R, .true), (pat_U, .true), (pat_T, .true)]
inductive State where
  /-- $P(b, k, c) := 0^\infty\,1111\,0^b\,\mathrm{F}{>}\,(111)^k\,0\,1^c\,011\,0^\infty$. -/
  | P (b k c : ℕ)
def start : State := .P 4 0 11
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P b k c =>
    Cfg.headRight SixState.F
      (ListBlank.append (([0] : List (Fin 2)) ^ b)
        (ListBlank.append [1, 1, 1, 1] default))
      (ListBlank.append (([1, 1, 1] : List (Fin 2)) ^ k)
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ c)
            (ListBlank.append [0, 1, 1] default))))
def next : State → Option State
  | .P 0 k c => some (.P (3 * k + 3) 0 (c + 2))
  | .P 1 k 0 => if k = 2 then some (.P 7 2 18) else none
  | .P 1 k 1 => if k = 1 then some (.P 7 2 18) else none
  | .P 1 k (c + 2) => some (.P 0 (k + 1) c)
  | .P (b + 2) k 0 => some (.P b 0 (3 * k + 5))
  | .P (b + 2) k 1 => some (.P b 0 (3 * k + 8))
  | .P (b + 2) k (c + 2) => some (.P (b + 1) (k + 1) c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA
namespace M_1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A2 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.sym 1 (.rep [0, 1] 0 (.sym 1 (.sym 1 (.rep [0, 1] 1 .default)))))
    head := some A
    right := .sym 1 (.rep [1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A2, .true)]
inductive State where
  /-- $A_2(a, b, c) := 0^\infty\,(10)^b\,11\,(10)^{a+1}\,\mathrm{A}{>}\,1^{c+1}\,0^\infty$. -/
  | A2 (a b c : ℕ)
def start : State := .A2 0 1 6
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A2 a b c =>
    Cfg.headRight A
      (ListBlank.cons 0 (ListBlank.cons 1
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ a)
          (ListBlank.cons 1 (ListBlank.cons 1
            (ListBlank.append (([0, 1] : List (Fin 2)) ^ b) default))))))
      (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ c) default))
def next : State → Option State
  | .A2 0 b 0 => some (.A2 0 1 (2 * b + 10))
  | .A2 (a + 1) b 0 => some (.A2 a b 1)
  | .A2 a b 1 => some (.A2 0 1 (4 * a + 2 * b + 14))
  | .A2 _ 0 2 => none
  | .A2 _ 0 3 => none
  | .A2 a 0 4 => some (.A2 0 1 (2 * a + 12))
  | .A2 a 0 5 => some (.A2 0 1 (2 * a + 16))
  | .A2 a 0 (c + 6) => some (.A2 0 (a + 4) c)
  | .A2 a (b + 1) (c + 2) => some (.A2 (a + 2) b c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_HHH0RE
namespace M_1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_HHH1RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left :=
      .sym 1 (.sym 1 (.rep [1, 1] 2 (.sym 0 (.rep [1, 0] 1 (.sym 0 (.rep [1] 0 .default))))))
    head := some B
    right := .default }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true)]
inductive State where
  /-- $A(a, b, c) := 0^\infty\,1^a\,0\,(10)^b\,0\,(11)^{c+1}\,\mathrm{B}{>}\,0^\infty$. -/
  | A (a b c : ℕ)
def start : State := .A 3 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A a b c =>
    Cfg.headRight SixState.B
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ (c + 1))
        (ListBlank.cons 0
          (ListBlank.append (([1, 0] : List (Fin 2)) ^ b)
            (ListBlank.cons 0
              (ListBlank.append (([1] : List (Fin 2)) ^ a) default)))))
      default
def next : State → Option State
  | .A 0 0 _ => none
  | .A (a + 1) 0 c => some (.A a c 2)
  | .A 0 1 c => some (.A (2 * c + 9) 0 0)
  | .A (a + 1) 1 c => some (.A a c 6)
  | .A a (b + 2) c => some (.A a b (c + 3))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_HHH1RE
namespace M_1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def cfg_S0z (a c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    (ListBlank.append
      ([0, 1] : List (Fin 2))
      (ListBlank.append
        (([0, 1] : List (Fin 2)) ^ a)
        (ListBlank.append ([1] : List (Fin 2)) default)))
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ c)
        (ListBlank.append ([0, 1] : List (Fin 2)) default)))
def cfg_S0p (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    (ListBlank.append
      ([0, 1] : List (Fin 2))
      (ListBlank.append
        (([0, 1] : List (Fin 2)) ^ a)
        (ListBlank.append ([1] : List (Fin 2)) default)))
    (ListBlank.append
      ([0] : List (Fin 2))
      (ListBlank.append
        (([0] : List (Fin 2)) ^ b)
        (ListBlank.append
          ([1, 0] : List (Fin 2))
          (ListBlank.append
            (([1, 0] : List (Fin 2)) ^ c)
            (ListBlank.append ([0, 1] : List (Fin 2)) default)))))
def cfg_T1 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1] : List (Fin 2)) default)))))
def cfg_T0 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 1] : List (Fin 2)) default)))))
def cfg_T11 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 0, 1] : List (Fin 2)) default)))))
def cfg_T3 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 0, 0, 0, 1] : List (Fin 2)) default)))))
def cfg_T10 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 0, 1, 1] : List (Fin 2)) default)))))
def cfg_Tn (j : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append ([1, 0, 0, 1] : List (Fin 2)) default)))
def cfg_Ea (n : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ n)
        (ListBlank.append ([1, 0, 0, 0, 1, 0, 1] : List (Fin 2)) default)))
def cfg_Eb (k t : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0,
        1] : List (Fin 2))
      (ListBlank.append
        (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) ^ k)
        (ListBlank.append
          (([0] : List (Fin 2)) ^ t)
          (ListBlank.append ([1, 1, 0, 1] : List (Fin 2)) default))))
def cfg_Ec (n : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ n)
        (ListBlank.append ([1] : List (Fin 2)) default)))
def cfg_Ed (k t : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0,
        1] : List (Fin 2))
      (ListBlank.append
        (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) ^ k)
        (ListBlank.append
          (([0] : List (Fin 2)) ^ t)
          (ListBlank.append ([1] : List (Fin 2)) default))))
def cfg_T1s (b : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    (ListBlank.append
      ([0, 1] : List (Fin 2))
      (ListBlank.append
        (([0, 1] : List (Fin 2)) ^ 2)
        (ListBlank.append ([1] : List (Fin 2)) default)))
    (ListBlank.append
      ([0] : List (Fin 2))
      (ListBlank.append
        (([0] : List (Fin 2)) ^ b)
        (ListBlank.append ([1, 0] : List (Fin 2)) default)))
def cfg_Tns (j : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    (ListBlank.append
      ([0, 1] : List (Fin 2))
      (ListBlank.append
        (([0, 1] : List (Fin 2)) ^ (j + 2))
        (ListBlank.append ([1] : List (Fin 2)) default)))
    default
def pat_S0p_T1 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.sym 1 (.rep [0, 1] 0 (.sym 1 .default)))
    head := some SixState.A
    right := .sym 0 (.rep [0] 1 (.rep [1, 0] 2 (.rep [0, 1] 3 .default))) }
def cond_S0p_T1 : VarCond :=
  .or (.and (.ge_const 3 1) (.and (.not (.ge_const 3 2)) (.ge_const 2 1)))
    (.or
      (.and (.not (.ge_const 3 1))
        (.and (.ge_const 2 1)
          (.and (.not (.ge_const 2 2))
            (.and (.ge_const 0 2) (.not (.ge_const 0 3))))))
      (.and (.not (.ge_const 3 1))
        (.and (.not (.ge_const 2 1))
          (.and (.not (.ge_const 1 1)) (.ge_const 0 2)))))
def pat_Ebd : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some SixState.A
    right :=
      .sym 1
        (.rep
          [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1]
          3
          (.rep [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] 0
            (.rep [0] 1 (.sym 1 (.rep [1, 0, 1] 2 .default))))) }
def cond_Ebd : VarCond :=
  .and (.not (.ge_const 2 2)) (.and (.ge_const 3 1) (.not (.ge_const 3 2)))
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_S0p_T1, cond_S0p_T1), (pat_Ebd, cond_Ebd)]
inductive State where
  | S0p (a b c : ℕ)
  | S0z (a c : ℕ)
  | T1 (j m : ℕ)
  | T0 (j m : ℕ)
  | T11 (j m : ℕ)
  | T3 (j m : ℕ)
  | T10 (j m : ℕ)
  | Tn (j : ℕ)
  | Ea (n : ℕ)
  | Eb (k t : ℕ)
  | Ec (n : ℕ)
  | Ed (k t : ℕ)
def start : State := .S0p 0 1 3
def encode : State → Cfg (Fin 2) (Fin 6)
  | .S0p a b c => cfg_S0p a b c
  | .S0z a c => cfg_S0z a c
  | .T1 j m => cfg_T1 j m
  | .T0 j m => cfg_T0 j m
  | .T11 j m => cfg_T11 j m
  | .T3 j m => cfg_T3 j m
  | .T10 j m => cfg_T10 j m
  | .Tn j => cfg_Tn j
  | .Ea n => cfg_Ea n
  | .Eb k t => cfg_Eb k t
  | .Ec n => cfg_Ec n
  | .Ed k t => cfg_Ed k t
def next : State → Option State
  | .S0p a 0 c => some (.S0p 0 (2 * a + 1) (c + 4))
  | .S0p a 1 c => some (.S0p (a + 2) 0 (c + 2))
  | .S0p a 2 c => some (.S0z (a + 2) c)
  | .S0p a (b + 3) c => some (.S0p (a + 2) b c)
  | .S0z a 0 => some (.T1 0 (2 * a + 3))
  | .S0z a (c + 1) => some (.S0p 0 (2 * a + 4) c)
  | .T1 _ 0 => some (.Tn 0)
  | .T1 j 1 => some (.T11 0 (2 * j + 7))
  | .T1 j 2 => some (.S0p 0 (2 * j + 5) 3)
  | .T1 j (m + 3) => some (.T1 (j + 2) m)
  | .T0 j 0 => some (.S0z (j + 1) 0)
  | .T0 _ 1 => none
  | .T0 j 2 => some (.S0z (j + 2) 0)
  | .T0 j (m + 3) => some (.T0 (j + 2) m)
  | .T11 j 0 => some (.T1 0 (2 * j + 6))
  | .T11 j 1 => some (.T3 0 (2 * j + 7))
  | .T11 j 2 => some (.Ea j)
  | .T11 j (m + 3) => some (.T11 (j + 2) m)
  | .T3 j 0 => some (.T1 0 (2 * j + 8))
  | .T3 j 1 => some (.T10 0 (2 * j + 7))
  | .T3 j 2 => some (.Ec j)
  | .T3 j (m + 3) => some (.T3 (j + 2) m)
  | .T10 j 0 => some (.T0 0 (2 * j + 6))
  | .T10 _ 1 => none
  | .T10 _ 2 => none
  | .T10 j (m + 3) => some (.T10 (j + 2) m)
  | .Tn j => some (.Tn (j + 2))
  | .Ea n => some (.Eb 0 (2 * n + 1))
  | .Eb k t => some (.Eb (k + 1) t)
  | .Ec n => some (.Ed 0 (2 * n + 1))
  | .Ed k t => some (.Ed (k + 1) t)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | S (b c : ℕ)
  | T (m : ℕ)
  | Tn (j : ℕ)
  | Eb (k t : ℕ)
  | Ed (k t : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .S 1 3
def toState : HighLevelState → State
  | .S b c => .S0p 0 b c
  | .T m => .T1 0 m
  | .Tn j => .Tn j
  | .Eb k t => .Eb k t
  | .Ed k t => .Ed k t
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .S b c =>
    let a := 2 * (b / 3)
    if b % 3 = 0 then some (.S (2 * a + 1) (c + 4))
    else if b % 3 = 1 then some (.S (2 * a + 5) (c + 6))
    else if c = 0 then some (.T (2 * a + 7))
    else some (.S (2 * a + 8) (c - 1))
  | .T m =>
    let j0 := 2 * (m / 3)
    if m % 3 = 0 then some (.Tn 0)
    else if m % 3 = 2 then some (.S (2 * j0 + 5) 3)
    else
      let m1 := 2 * j0 + 7
      let j1 := 2 * (m1 / 3)
      if m1 % 3 = 0 then some (.T (2 * j1 + 6))
      else if m1 % 3 = 2 then some (.Eb 0 (2 * j1 + 1))
      else
        let m2 := 2 * j1 + 7
        let j2 := 2 * (m2 / 3)
        if m2 % 3 = 0 then some (.T (2 * j2 + 8))
        else if m2 % 3 = 2 then some (.Ed 0 (2 * j2 + 1))
        else
          let m3 := 2 * j2 + 7
          let j3 := 2 * (m3 / 3)
          if m3 % 3 ≠ 0 then none
          else
            let m4 := 2 * j3 + 6
            let j4 := 2 * (m4 / 3)
            if m4 % 3 = 1 then none
            else if m4 % 3 = 0 then some (.T (2 * j4 + 5))
            else some (.T (2 * j4 + 7))
  | .Tn j => some (.Tn (j + 2))
  | .Eb k t => some (.Eb (k + 1) t)
  | .Ed k t => some (.Ed (k + 1) t)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RBHHH
namespace M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_D : TapePattern (Fin 2) (Fin 6) :=
  { left  := .default
    head  := some D
    right := .rep [1, 0] 0 (.rep [1, 1, 0] 1 (.rep [0] 2 (.rep [1] 3 .default))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_D, .not (.ge_const 2 2))]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
/-! ### Level B: accelerated state machine -/
def D_cfg (a b c d : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight D default
    (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
      (ListBlank.append (([1, 1, 0] : List (Fin 2)) ^ b)
        (ListBlank.append (([0] : List (Fin 2)) ^ c)
          (ListBlank.append (([1] : List (Fin 2)) ^ d) default))))
def H_mid (a b m : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight D
    (ListBlank.append [0] (ListBlank.append (([1, 1, 1] : List (Fin 2)) ^ b)
      (ListBlank.append [1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ a) default))))
    (ListBlank.append (([1] : List (Fin 2)) ^ m) default)
def B_mid (a k b d : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight B
    (ListBlank.append (([1] : List (Fin 2)) ^ k)
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ a) default))
    (ListBlank.append [0, 0] (ListBlank.append (([1, 1, 0] : List (Fin 2)) ^ b)
      (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ d) default))))
def A_rem (a k q m : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headLeft A
    (ListBlank.append (([1] : List (Fin 2)) ^ k)
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ a) default))
    (ListBlank.append (([1, 1, 0] : List (Fin 2)) ^ q)
      (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ m) default)))
inductive State
  | D0 (a b d : ℕ)
  | D1 (a b d : ℕ)
  | H (a b m : ℕ)
  | B (a k b d : ℕ)
  | A_pos (a k q m : ℕ)
  | A_zero (a q m : ℕ)
def start : State := .D0 0 0 4
def encode : State → Cfg (Fin 2) (Fin 6)
  | .D0 a b d => D_cfg a b 0 d
  | .D1 a b d => D_cfg a b 1 d
  | .H a b m => H_mid a (b + 1) (m + 1)
  | .B a k b d => B_mid a (k + 1) b d
  | .A_pos a k q m => A_rem a (k + 1) q m
  | .A_zero a q m => A_rem a 0 (q + 1) m
def next : State → Option State
  | .D1 0 0 d => some (.D1 0 0 (d + 1))
  | .D1 0 (b + 1) d => some (.D1 1 b (d + 2))
  | .D1 (a + 1) b d => some (.B a 0 b d)
  | .D0 a b 0 =>
    Nat.casesOn a
      (Nat.casesOn b (some (.D1 0 0 1)) fun b => some (.D1 1 b 2))
      fun a => some (.B a 0 b 0)
  | .D0 a b 1 =>
    Nat.casesOn b
      (Nat.casesOn a (some (.D0 0 0 4)) fun a => some (.B (a + 1) 0 0 0))
      fun b => some (.D1 (a + 2) b 3)
  | .D0 a b 2 =>
    Nat.casesOn a (some (.D1 1 b 2)) fun a => some (.B a 0 (b + 1) 0)
  | .D0 a b (d + 3) => some (.D0 (a + 2) b (d + 1))
  | .H a b 0 =>
    Nat.casesOn a none fun a =>
    some (.D1 (if a = 0 then 1 else a + 1) (b + 1) 5)
  | .H a b 1 => some (.D1 (a + 2) (b + 1) 2)
  | .H a b (m + 2) =>
    Nat.casesOn a none fun a =>
    Nat.casesOn a
      (Nat.casesOn m (some (.D1 2 (b + 2) 3)) fun m =>
       Nat.casesOn m (some (.D1 1 (b + 3) 2)) fun m =>
       some (.D0 2 (b + 3) (m + 1)))
      fun a => some (.H a (b + 2) m)
  | .B a k (b + 1) d => some (.B a (k + 1) b (d + 2))
  | .B a 0 0 d =>
    Nat.casesOn a (some (.D0 0 0 (d + 4))) fun a =>
    Nat.casesOn a none fun a =>
    Nat.casesOn a
      (Nat.casesOn d (some (.D1 1 2 2)) fun d => some (.D0 2 2 (d + 1)))
      fun a => some (.H a 1 (d + 1))
  | .B a (k + 1) 0 d => some (.A_pos a k 0 (d + 3))
  | .A_zero a q m => some (.D1 (a + 2) q m)
  | .A_pos a 0 q m =>
    Nat.casesOn a none fun a =>
    Nat.casesOn q
      (some (.D1 (if a = 0 then 1 else a + 1) 0 (m + 2)))
      fun q => some (.D1 (if a = 0 then 1 else a + 1) (q + 1) (m + 2))
  | .A_pos a 1 q m =>
    Nat.casesOn a (some (.D1 1 q m)) fun a =>
    some (.A_pos a q 0 (m + 2 * q + 3))
  | .A_pos a 2 q m => some (.A_zero a q m)
  | .A_pos a (k + 3) q m => some (.A_pos a k (q + 1) m)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | D (a d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .D 0 7
def toState : HighLevelState → State
  | .D a d => .D1 (a + 1) 0 d
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalA (a k m : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if k % 3 = 2 then some (a + 1, k / 3, m)
  else if a = 0 then (if k % 3 = 0 then none else some (0, k / 3, m))
  else if k % 3 = 0 then some (a - 1, k / 3, m + 2)
  else evalA (a - 1) (k / 3) (m + 2 * (k / 3) + 3)
termination_by a
decreasing_by omega
def drainB (a b d : ℕ) : Option HighLevelState :=
  if b = 0 then some (.D a d)
  else
    (evalA a (b - 1) (d + 2 * b + 3)).bind fun p =>
      if p.2.1 < b then drainB p.1 p.2.1 p.2.2 else none
termination_by b
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .D a d =>
    if a = 0 then
      if d % 2 = 1 then drainB (d + 1) 2 2 else some (.D d 7)
    else if d % 2 = 1 ∧ a ≥ d + 5 then drainB (a - d - 5) (d + 3) 5
    else if d % 2 = 0 ∧ a ≥ d + 3 then drainB (a - d - 2) (d + 2) 2
    else if a % 2 = 1 then none
    else if a = d + 2 then drainB 0 a 2
    else if d % 2 = 1 then drainB (d + 4 - a) (a - 1) 3
    else (evalA (d + 1 - a) a (2 * a + 5)).bind fun p => drainB p.1 p.2.1 p.2.2
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

namespace M_1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [0, 1] 1 (.rep [1] 0 .default)
    head := some C
    right := .rep [1] 2 .default }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
inductive State where
  /-- $C(m, k, b) := 0^\infty\,1^m\,(10)^k\,\mathrm{C}{>}\,1^b\,0^\infty$. -/
  | C (m k b : ℕ)
def start : State := .C 0 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C m k b =>
    Cfg.headRight SixState.C
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ k)
        (ListBlank.append (([1] : List (Fin 2)) ^ m) default))
      (ListBlank.append (([1] : List (Fin 2)) ^ b) default)
def next : State → Option State
  | .C m k 0 => some (.C (m + 1) 0 (2 * k + 2))
  | .C 0 k 1 => some (.C (2 * k + 3) 0 2)
  | .C 0 k (b + 2) => some (.C (2 * k + 2) 1 b)
  | .C 1 0 (b + 1) => some (.C 0 0 (b + 3))
  | .C 1 (k + 1) 1 => some (.C (2 * k + 7) 0 2)
  | .C 1 (k + 1) (b + 2) => some (.C (2 * k + 6) 1 b)
  | .C 2 0 1 => some (.C 0 1 0)
  | .C 2 0 (_ + 2) => none
  | .C 2 1 (b + 1) => some (.C 0 1 (b + 1))
  | .C 2 (k + 2) 1 => some (.C (2 * k + 7) 0 2)
  | .C 2 (k + 2) (b + 2) => some (.C (2 * k + 6) 1 b)
  | .C (m + 3) k (b + 1) => some (.C m (k + 2) b)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RCHHH
namespace M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some E
    right := .rep [1, 0] 0 (.rep [1] 1 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .ge_const 1 1)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | C (a b : ℕ)
  | P (k n p : ℕ)
def start : State := .C 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b =>
    Cfg.headRight SixState.E default
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
        (ListBlank.append (([1] : List (Fin 2)) ^ (b + 1)) default))
  | .P k n p =>
    Cfg.headLeft SixState.A
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ k) default)
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ n)
        (ListBlank.append (([1] : List (Fin 2)) ^ (p + 1)) default))
def next : State → Option State
  | .C a 0 => some (.C 2 (2 * a + 1))
  | .C _ 1 => none
  | .C a (d + 2) => some (.P a 0 (d + 2))
  | .P 0 n 0 => some (.C (n + 1) 2)
  | .P 0 n 1 => some (.C (n + 1) 0)
  | .P 0 n (p + 2) => some (.C (n + 2) p)
  | .P (k + 1) n 0 => some (.P k (n + 1) 2)
  | .P (k + 1) n 1 => some (.P k (n + 1) 0)
  | .P (k + 1) n (p + 2) => some (.P k (n + 2) p)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- `.C a b` encodes $C(a, b + 1) := 0^\infty\,\mathrm{E}{>}\,(10)^a\,1^{b+1}\,0^\infty$. -/
  | C (a b : ℕ)
/-- Initial state `.C 0 2`, encoding $C(0, 3) = 0^\infty\,\mathrm{E}{>}\,1^3\,0^\infty$. -/
def highLevelStart : HighLevelState := .C 0 2
def toState : HighLevelState → State
  | .C a b => .C a b
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .C a 0 => some (.C 2 (2 * a + 1))
  | .C _ 1 => none
  | .C a (d + 2) =>
    if d ≥ 2 * a then some (.C (2 * a + 2) (d - 2 * a))
    else if d % 2 = 1 then
      some (.C ((6 * a + d + 5) / 4) ((6 * a + d + 5) % 4))
    else
      some (.C ((6 * a + d + 8) / 4) ((6 * a + d + 8) % 4))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA
namespace M_1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_HHH1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_D : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 .default)
    head := some D
    right := .rep [1] 1 (.sym 0 (.rep [1] 2 .default)) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_D, .true)]
inductive State where
  /-- $D(a, b, c) := 0^\infty\,1^{a+1}\,\mathrm{D}{>}\,1^b\,0\,1^c\,0^\infty$. -/
  | D (a b c : ℕ)
def start : State := .D 0 3 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .D a b c =>
    Cfg.headRight SixState.D
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ a) default))
      (ListBlank.append (([1] : List (Fin 2)) ^ b)
        (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ c) default)))
def next : State → Option State
  | .D _ 0 0 => none
  | .D a 0 1 => some (.D 0 (a + 3) 1)
  | .D a 0 2 => some (.D 0 (a + 2) 2)
  | .D a 0 (c + 3) => some (.D (a + 3) 0 c)
  | .D a 1 0 => some (.D (a + 1) 0 1)
  | .D a 1 (c + 1) => some (.D (a + 1) 1 c)
  | .D a 2 c => some (.D 0 a (c + 3))
  | .D a (b + 3) 0 =>
    if b % 3 = 0 then none
    else if b % 3 = 1 then some (.D (a + 1) (b + 2) 1)
    else some (.D (a + 1) b 2)
  | .D a (b + 3) (c + 1) =>
    if b % 3 = 0 then some (.D (a + 1) (b + 1) (c + 2))
    else if b % 3 = 1 then some (.D (a + 1) (b + 3) c)
    else some (.D (a + 1) b (c + 3))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_HHH1LB
namespace M_1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_HHH1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some D
    right := .sym 0 (.rep [1] 1 (.sym 0 (.rep [1] 2 .default))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P, .true)]
inductive State where
  /-- $P(a, b, c) := 0^\infty\,1^a\,\mathrm{D}{>}\,0\,1^b\,0\,1^c\,0^\infty$. -/
  | P (a b c : ℕ)
def start : State := .P 0 0 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P a b c =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ a) default)
      (ListBlank.append [0]
        (ListBlank.append (([1] : List (Fin 2)) ^ b)
          (ListBlank.append [0]
            (ListBlank.append (([1] : List (Fin 2)) ^ c) default))))
def next : State → Option State
  | .P a 0 c =>
    if c % 2 = 0 then some (.P 0 (a + c + 1) 1)
    else some (.P 0 (a + c + 1) 2)
  | .P 0 1 _ => none
  | .P (a + 1) 1 c => some (.P 0 a (c + 3))
  | .P a (b + 2) 0 =>
    if b % 2 = 0 then some (.P (a + 1) b 2)
    else some (.P (a + 1) b 1)
  | .P a (b + 2) (c + 1) =>
    if b % 2 = 0 then some (.P (a + 1) (b + 2) c)
    else some (.P (a + 1) b (c + 2))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_HHH1LC
namespace M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left  := .rep [1] 0 (.rep [0, 1, 1, 1] 1 .default)
    head  := some D
    right := .sym 1 (.sym 1 (.rep [0, 1] 2 (.rep [1] 3 .default))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .not (.ge_const 1 2))]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
/-! ### Level B: accelerated state machine -/
abbrev cfg_A (l : ListBlank (Fin 2)) (k j c : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight D (ListBlank.append (([1] : List (Fin 2)) ^ k) l)
    (ListBlank.append [1, 1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ j)
      (ListBlank.append (([1] : List (Fin 2)) ^ c) default)))
abbrev l_hat : ListBlank (Fin 2) :=
  ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ 3) default)
abbrev l_ones3 : ListBlank (Fin 2) :=
  ListBlank.append (([1] : List (Fin 2)) ^ 3) default
abbrev cfg_C001 (l : ListBlank (Fin 2)) (a b : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight C l
    (ListBlank.append [0, 0, 1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ a)
      (ListBlank.append (([1] : List (Fin 2)) ^ b) default)))
inductive State where
  | S_def (k j c : ℕ)
  | S_hat (k j c : ℕ)
  | C_def (a b : ℕ)
  | C_hat (a b : ℕ)
  | C_ones3 (a b : ℕ)
def start : State := .S_def 2 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .S_def k j c => cfg_A default k j c
  | .S_hat k j c => cfg_A l_hat k j c
  | .C_def a b => cfg_C001 default a b
  | .C_hat a b => cfg_C001 l_hat a b
  | .C_ones3 a b => cfg_C001 l_ones3 a b
def next : State → Option State
  | .S_def 0 0 c => some (.C_def 0 (c + 2))
  | .S_def 0 (j + 1) c => some (.C_hat j c)
  | .S_def 1 j 0 => some (.S_def 0 0 (2 * j + 3))
  | .S_def 1 j (c + 1) => some (.C_def (j + 1) c)
  | .S_def 2 j 0 => some (.S_def 0 0 (2 * j + 5))
  | .S_def 2 j (c + 1) => some (.C_def (j + 2) c)
  | .S_def (k + 3) j 0 => some (.S_def (k + 1) 0 (2 * j + 5))
  | .S_def (k + 3) j (c + 1) => some (.S_def k (j + 2) c)
  | .S_hat 0 0 c => some (.S_def 2 0 (c + 2))
  | .S_hat 0 (j + 1) c => some (.S_def 6 (j + 1) c)
  | .S_hat 1 j 0 => some (.S_def 1 1 (2 * j + 5))
  | .S_hat 1 j (c + 1) => some (.C_ones3 (j + 1) c)
  | .S_hat 2 j 0 => some (.S_hat 0 0 (2 * j + 5))
  | .S_hat 2 j (c + 1) => some (.S_def 1 (j + 3) c)
  | .S_hat (k + 3) j 0 => some (.S_hat (k + 1) 0 (2 * j + 5))
  | .S_hat (k + 3) j (c + 1) => some (.S_hat k (j + 2) c)
  | .C_def a b =>
    if a % 2 = 0 then
      Nat.casesOn b none fun b =>
      Nat.casesOn b (some (.S_def (4 * (a / 2) + 2) 0 0)) fun b =>
      Nat.casesOn b (some (.S_def (4 * (a / 2) + 2) 0 3)) fun c =>
      some (.S_def (4 * (a / 2) + 4) 0 c)
    else
      Nat.casesOn b (some (.S_def (4 * (a / 2) + 4) 0 1)) fun c =>
      some (.S_def (4 * (a / 2) + 3) 0 (c + 1))
  | .C_hat a b =>
    if a % 2 = 0 then
      Nat.casesOn b none fun b =>
      Nat.casesOn b (some (.S_hat (4 * (a / 2) + 2) 0 0)) fun b =>
      Nat.casesOn b (some (.S_hat (4 * (a / 2) + 2) 0 3)) fun c =>
      some (.S_hat (4 * (a / 2) + 4) 0 c)
    else
      Nat.casesOn b (some (.S_hat (4 * (a / 2) + 4) 0 1)) fun c =>
      some (.S_hat (4 * (a / 2) + 3) 0 (c + 1))
  | .C_ones3 a b =>
    if a % 2 = 0 then
      Nat.casesOn b none fun b =>
      Nat.casesOn b (some (.S_def (3 + (4 * (a / 2) + 2)) 0 0)) fun b =>
      Nat.casesOn b (some (.S_def (3 + (4 * (a / 2) + 2)) 0 3)) fun c =>
      some (.S_def (3 + (4 * (a / 2) + 4)) 0 c)
    else
      Nat.casesOn b (some (.S_def (3 + (4 * (a / 2) + 4)) 0 1)) fun c =>
      some (.S_def (3 + (4 * (a / 2) + 3)) 0 (c + 1))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $S(p, k, c) := 0^\infty\,(1110)^p\,1^k\,\mathrm{D}{>}\,11\,1^c\,0^\infty$. -/
  | S (p : Bool) (k c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .S false 2 0
def toState : HighLevelState → State
  | .S false k c => .S_def k 0 c
  | .S true k c => .S_hat k 0 c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .S p k c =>
    let q := k / 3
    let r := k % 3
    if c < q then some (.S p (k - 3 * c - 2) (4 * c + 5))
    else
      let d := c - q
      if p then
        if r = 0 then
          if q = 0 then some (.S false 2 (c + 2))
          else if d = 0 then some (.S false 4 (4 * q + 5))
          else if d = 1 then some (.S false 1 (4 * q + 9))
          else if d = 2 then some (.S true (4 * q + 8) 1)
          else some (.S true (4 * q + 7) (d - 2))
        else if r = 1 then
          if d = 0 then some (.S false 8 (4 * q + 1))
          else if d = 1 then some (.S false (4 * q + 7) 1)
          else some (.S false (4 * q + 6) (d - 1))
        else
          if d = 0 then some (.S true 0 (4 * q + 5))
          else if d = 1 then some (.S false 0 (4 * q + 9))
          else if d = 2 then none
          else if d = 3 then some (.S false (4 * q + 10) 0)
          else if d = 4 then some (.S false (4 * q + 10) 3)
          else some (.S false (4 * q + 12) (d - 5))
      else
        if r = 0 then
          if q = 0 then
            if c = 0 then some (.S false 2 3) else some (.S false 4 (c - 1))
          else if d = 0 then some (.S true (4 * q) 1)
          else some (.S true (4 * q - 1) d)
        else if r = 1 then
          if d = 0 then some (.S false 0 (4 * q + 3))
          else if d = 1 then some (.S false (4 * q + 4) 1)
          else some (.S false (4 * q + 3) (d - 1))
        else
          if d = 0 then some (.S false 0 (4 * q + 5))
          else if d = 1 then none
          else if d = 2 then some (.S false (4 * q + 6) 0)
          else if d = 3 then some (.S false (4 * q + 6) 3)
          else some (.S false (4 * q + 8) (d - 4))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD
namespace M_1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_HHH0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left :=
      .rep [0, 1] 0
        (.sym 0 (.sym 1 (.rep [1] 1 (.rep [0, 1, 1, 1] 2 (.rep [0, 1] 3 .default)))))
    head := some C
    right := .default }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
inductive State where
  /-- $C(c, b, a, d) := 0^\infty\,(10)^d\,(1110)^a\,1^b\,10\,(10)^c\,\mathrm{C}{>}\,0^\infty$. -/
  | C (c b a d : ℕ)
def start : State := .C 0 0 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C c b a d =>
    Cfg.headRight SixState.C
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
        (ListBlank.append [0, 1]
          (ListBlank.append (([1] : List (Fin 2)) ^ b)
            (ListBlank.append (([0, 1, 1, 1] : List (Fin 2)) ^ a)
              (ListBlank.append (([0, 1] : List (Fin 2)) ^ d) default)))))
      default
def next : State → Option State
  | .C c 0 0 d =>
    if (c + d) % 2 = 0 then
      some (.C 0 0 ((c + d) / 2 + 1) 1)
    else
      none
  | .C c 0 1 0 => some (.C 0 (2 * (c + 1) + 5) 0 0)
  | .C c 0 1 (d + 1) => some (.C 0 (2 * (c + 1) + 6) 0 d)
  | .C c 0 (a + 2) d => some (.C 0 (2 * (c + 1) + 8) a d)
  | .C c 1 0 0 => some (.C 0 (2 * c + 5) 0 0)
  | .C c 1 0 (d + 1) => some (.C (c + 3) 0 0 (d + 1))
  | .C c 1 (a + 1) d => some (.C (c + 3) 0 (a + 1) d)
  | .C c 2 0 0 => some (.C 0 (2 * c + 5) 0 0)
  | .C c 2 0 (d + 1) => some (.C 0 (2 * c + 6) 0 d)
  | .C c 2 (a + 1) d => some (.C 0 (2 * c + 8) a d)
  | .C c (b + 3) a d => some (.C (c + 4) b a d)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | L (p : Bool) (b : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .L false 0
def toState : HighLevelState → State
  | .L p b => .C 0 b 0 (if p then 1 else 0)
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def drainA (b a : ℕ) (p : Bool) : HighLevelState :=
  if a = 0 then
    .L p b
  else if a = 1 then
    let q := b / 3
    if b % 3 = 0 then .L false (8 * q + if p then 8 else 7)
    else if b % 3 = 1 then .L false (8 * q + if p then 14 else 13)
    else .L p (8 * q + 8)
  else
    let q := b / 3
    let b' := if b % 3 = 0 then 8 * q + 10 else if b % 3 = 1 then 8 * q + 16 else 8 * q + 8
    drainA b' (a - (2 - b % 3 / 2)) p
termination_by a
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .L false b =>
    let q := b / 3
    if b % 3 = 0 then some (drainA 0 (2 * q + 1) true)
    else some (.L false (8 * q + 5))
  | .L true b =>
    let q := b / 3
    if b % 3 = 0 then none
    else if b % 3 = 1 then some (drainA 0 (2 * q + 3) true)
    else some (.L false (8 * q + 6))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_HHH0RA
namespace M_1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_HHH1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.sym 0 (.sym 1 (.sym 0 (.rep [1, 0, 1, 0, 1, 0] 0 .default))))
    head := some A
    right := .rep [0, 1] 1 .default }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true)]
inductive State where
  /-- $A(n, m) := 0^\infty\,(01)^{3n+2}\,\mathrm{A}{>}\,(01)^m\,0^\infty$. -/
  | A (n m : ℕ)
def start : State := .A 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A n m =>
    Cfg.headRight SixState.A
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ (3 * n + 2)) default)
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ m) default)
def next : State → Option State
  | .A n 0 => some (.A 0 (3 * n + 2))
  | .A n 1 =>
    if n % 2 = 0 then none
    else some (.A (3 * (n / 2) + 2) 0)
  | .A n (m + 2) =>
    if n % 2 = 0 then some (.A (3 * (n / 2) + 1) m)
    else some (.A (3 * (n / 2) + 2) (m + 1))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_HHH1LB
namespace M_1RB0RF_1RC1RF_1LD0LE_HHH1LC_1RA1LE_1LC1RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some E
    right := .sym 0 (.rep [1] 1 (.sym 0 (.rep [1] 2 .default))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P, .true)]
inductive State where
  /-- $P(a, b, c) := 0^\infty\,1^a\,\mathrm{E}{>}\,0\,1^b\,0\,1^c\,0^\infty$. -/
  | P (a b c : ℕ)
def start : State := .P 0 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P a b c =>
    Cfg.headRight SixState.E
      (ListBlank.append (([1] : List (Fin 2)) ^ a) default)
      (ListBlank.append [0]
        (ListBlank.append (([1] : List (Fin 2)) ^ b)
          (ListBlank.append [0]
            (ListBlank.append (([1] : List (Fin 2)) ^ c) default))))
def next : State → Option State
  | .P a 0 c =>
    if c % 2 = 0 then some (.P 0 (a + c + 1) 2)
    else some (.P 0 (a + c + 1) 1)
  | .P 0 1 _ => none
  | .P (a + 1) 1 c => some (.P 0 a (c + 3))
  | .P a (b + 2) c =>
    if b % 2 = 0 then some (.P 0 (a + c + 3 * (b / 2) + 4) 2)
    else some (.P (a + 1) b (c + 1))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0RF_1RC1RF_1LD0LE_HHH1LC_1RA1LE_1LC1RB
namespace M_1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_HHH1LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some E
    right := .sym 1 (.rep [1] 1 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P, .true)]
inductive State where
  /-- $P(m, k) := 0^\infty\,1^m\,\mathrm{E}{>}\,1\,1^k\,0^\infty$. -/
  | P (m k : ℕ)
def start : State := .P 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P m k =>
    Cfg.headRight SixState.E
      (ListBlank.append (([1] : List (Fin 2)) ^ m) default)
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ k) default))
def next : State → Option State
  | .P 0 0 => some (.P 0 2)
  | .P 0 (k + 1) => some (.P 2 k)
  | .P 1 _ => none
  | .P (m + 2) k =>
    if m % 2 = 0 then
      some (.P (3 * (m / 2) + k + 3) 1)
    else
      some (.P (m / 2) (m / 2 + k + 4))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_HHH1LE
namespace M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 (.sym 0 (.rep [1] 1 .default)))
    head := some C
    right := .rep [1] 2 (.sym 0 (.rep [1] 3 .default)) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
inductive State where
  /-- $C(d, k, a, b) := 0^\infty\,1^k\,0\,1^{d+1}\,\mathrm{C}{>}\,1^a\,0\,1^b\,0^\infty$. -/
  | C (d k a b : ℕ)
def start : State := .C 1 0 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C d k a b =>
    Cfg.headRight SixState.C
      (ListBlank.append [1]
        (ListBlank.append (([1] : List (Fin 2)) ^ d)
          (ListBlank.append [0]
            (ListBlank.append (([1] : List (Fin 2)) ^ k) default))))
      (ListBlank.append (([1] : List (Fin 2)) ^ a)
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ b) default)))
def next : State → Option State
  | .C 0 0 0 _ => none
  | .C 0 (k + 1) 0 b => some (.C k 0 0 (b + 2))
  | .C 1 0 0 b => some (.C 1 0 (b + 1) 0)
  | .C 1 (k + 1) 0 b => some (.C k 0 2 (b + 1))
  | .C (d + 2) k 0 b => some (.C d (k + 1) 0 (b + 1))
  | .C 0 0 (a + 1) b => some (.C (a + 2) 0 b 0)
  | .C 0 (k + 1) (a + 1) b => some (.C k 0 (a + 3) b)
  | .C (d + 1) k (a + 1) b => some (.C d (k + 1) (a + 1) b)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | N (d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .N 1
def toState : HighLevelState → State
  | .N d => .C d 0 0 0
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def scanEven (d b : ℕ) : Option HighLevelState :=
  if d % 2 = 0 then
    if d = 0 then none
    else scanEven (d / 2 - 1) (b + d / 2 + 2)
  else if d = 1 then
    some (.N (b + 4))
  else
    some (.N (b + 5 * (d / 2 - 1) + 9))
termination_by d
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .N d => scanEven d 0
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD
namespace M_1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_HHH0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left  := .sym 1 (.rep [1] 0 .default)
      head  := some SixState.C
      right := .sym 0 (.sym 0 (.sym 1 (.sym 1 (.sym 1 (.sym 1
                (.rep [1] 1 (.rep [0, 1] 2
                  (.sym 1 (.sym 1 (.sym 1 (.sym 0 (.sym 1 (.sym 1 .default))))))))))))) }, .true),
   ({ left  := .sym 1 (.rep [1] 0 .default)
      head  := some SixState.C
      right := .sym 0 (.sym 0 (.sym 1 (.sym 1 (.sym 1 (.sym 1
                (.rep [1] 1 (.rep [0, 1] 2
                  (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1
                    (.sym 0 (.sym 1 (.sym 1 .default)))))))))))))))) }, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | C_3 (a b c : ℕ)
  | C_6 (a b c : ℕ)
  | M_3 (a : Bool) (b c : ℕ)
  | M_6_pos (a : Bool) (b c : ℕ)
  | L_3 (a : Bool) (b : ℕ)
  | L_6 (a : Bool) (b : ℕ)
def start : State := .C_3 4 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C_3 a b c =>
    Cfg.headRight SixState.C
      (ListBlank.append (([1] : List (Fin 2)) ^ (a + 1)) default)
      (ListBlank.append [0, 0]
        (ListBlank.append (([1] : List (Fin 2)) ^ (b + 4))
          (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
            (ListBlank.append (([1] : List (Fin 2)) ^ 3)
              (ListBlank.append [0, 1, 1] default)))))
  | .C_6 a b c =>
    Cfg.headRight SixState.C
      (ListBlank.append (([1] : List (Fin 2)) ^ (a + 1)) default)
      (ListBlank.append [0, 0]
        (ListBlank.append (([1] : List (Fin 2)) ^ (b + 4))
          (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
            (ListBlank.append (([1] : List (Fin 2)) ^ 6)
              (ListBlank.append [0, 1, 1] default)))))
  | .M_3 a b c =>
    Cfg.headRight SixState.A
      (ListBlank.append [1] (ListBlank.append [0]
        (ListBlank.append (([1] : List (Fin 2)) ^ ((if a then 1 else 0) + 3)) default)))
      (ListBlank.append [0]
        (ListBlank.append (([1] : List (Fin 2)) ^ (b + 4))
          (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
            (ListBlank.append (([1] : List (Fin 2)) ^ 3)
              (ListBlank.append [0, 1, 1] default)))))
  | .M_6_pos a b c =>
    Cfg.headRight SixState.A
      (ListBlank.append [1] (ListBlank.append [0]
        (ListBlank.append (([1] : List (Fin 2)) ^ ((if a then 1 else 0) + 3)) default)))
      (ListBlank.append [0]
        (ListBlank.append (([1] : List (Fin 2)) ^ (b + 4))
          (ListBlank.append (([0, 1] : List (Fin 2)) ^ (c + 1))
            (ListBlank.append (([1] : List (Fin 2)) ^ 6)
              (ListBlank.append [0, 1, 1] default)))))
  | .L_3 a b =>
    Cfg.headRight SixState.C
      (ListBlank.append (([1] : List (Fin 2)) ^ ((b + 1) + 6))
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ ((if a then 1 else 0) + 3)) default)))
      (ListBlank.append [1]
        (ListBlank.append (([1] : List (Fin 2)) ^ 3)
          (ListBlank.append [0, 1, 1] default)))
  | .L_6 a b =>
    Cfg.headRight SixState.C
      (ListBlank.append (([1] : List (Fin 2)) ^ (b + 6))
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ ((if a then 1 else 0) + 3)) default)))
      (ListBlank.append [1]
        (ListBlank.append (([1] : List (Fin 2)) ^ 6)
          (ListBlank.append [0, 1, 1] default)))
def next : State → Option State
  | .C_3 0 b c => some (.M_3 false b c)
  | .C_3 1 b c => some (.M_3 true b c)
  | .C_3 (a + 2) b c => some (.C_3 a (b + 3) c)
  | .C_6 0 b 0 => some (.M_3 false (b + 3) 0)
  | .C_6 1 b 0 => some (.M_3 true (b + 3) 0)
  | .C_6 0 b (c + 1) => some (.M_6_pos false b c)
  | .C_6 1 b (c + 1) => some (.M_6_pos true b c)
  | .C_6 (a + 2) b c => some (.C_6 a (b + 3) c)
  | .M_3 a b 0 => some (.L_3 a b)
  | .M_3 a b 1 => some (.L_6 a b)
  | .M_3 a b (c + 2) => some (.C_3 (b + 4 + if a then 1 else 0) 3 c)
  | .M_6_pos a b 0 => some (.C_3 (b + 4 + if a then 1 else 0) 0 3)
  | .M_6_pos a b (c + 1) => some (.C_6 (b + 4 + if a then 1 else 0) 3 c)
  | .L_3 a b =>
    if b % 2 = 0 then some (.C_3 (if a then 1 else 0) 0 (b / 2 + 3))
    else if a then some (.C_3 6 3 (b / 2))
    else none
  | .L_6 a b =>
    if b % 2 = 1 then some (.C_6 (if a then 1 else 0) 0 (b / 2 + 3))
    else if !a then none
    else if b = 0 then some (.C_3 6 0 3)
    else some (.C_6 6 3 (b / 2 - 1))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C3_0 (r : Bool) (c : ℕ)
  | C3_12 (c : ℕ)
  | C6_0 (r : Bool) (c : ℕ)
  | C6_12 (c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C3_0 false 6
def toState : HighLevelState → State
  | .C3_0 r c => .C_3 (if r then 1 else 0) 0 c
  | .C3_12 c => .C_3 0 12 c
  | .C6_0 r c => .C_6 (if r then 1 else 0) 0 c
  | .C6_12 c => .C_6 0 12 c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def syracuseScan (r : Bool) (b k : ℕ) : Bool × ℕ :=
  if k = 0 then (r, b)
  else
    let s := b + if r then 1 else 0
    syracuseScan (decide (s % 2 = 1)) (3 * (s / 2) + 9) (k - 1)
termination_by k
decreasing_by omega
def finishC3 (r : Bool) (b rem : ℕ) : Option HighLevelState :=
  if rem = 0 then
    if b % 2 = 0 then some (.C3_0 r (b / 2 + 3))
    else if r then some (.C3_12 (b / 2))
    else none
  else
    if b % 2 = 1 then some (.C6_0 r (b / 2 + 3))
    else if !r then none
    else if b = 0 then some (.C6_0 true 13)
    else some (.C6_12 (b / 2 - 1))
def finishC6 (r : Bool) (b rem : ℕ) : Option HighLevelState :=
  if rem = 0 then
    if b % 2 = 1 then some (.C3_0 r (b / 2 + 5))
    else if r then some (.C3_12 (b / 2 + 1))
    else none
  else
    let s := b + if r then 1 else 0
    let s1 := (3 * (s / 2) + 6) + if s % 2 = 1 then 1 else 0
    finishC3 (decide (s1 % 2 = 1)) (3 * (s1 / 2) + 9) 1
def highLevelNext : HighLevelState → Option HighLevelState
  | .C3_0 r c => let p := syracuseScan r 0 (c / 2); finishC3 p.1 p.2 (c % 2)
  | .C3_12 c => let p := syracuseScan false 12 (c / 2); finishC3 p.1 p.2 (c % 2)
  | .C6_0 r c => let p := syracuseScan r 0 (c / 2); finishC6 p.1 p.2 (c % 2)
  | .C6_12 c => let p := syracuseScan false 12 (c / 2); finishC6 p.1 p.2 (c % 2)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_HHH0LA
namespace M_1RB1LA_1RC1RE_1LD0RB_1LA0LC_0RF0RD_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1RC1RE_1LD0RB_1LA0LC_0RF0RD_0RB---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_61 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 .default)
    head := some B
    right := .sym 1 (.sym 1 (.sym 1 (.rep [1] 1 (.sym 0 (.sym 1 .default))))) }
def pat_270 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 .default)
    head := some D
    right := .sym 1 (.sym 1 (.sym 0 (.rep [1, 0] 1 (.sym 1 (.sym 1 (.sym 1 (.rep [1] 2 (.sym 0
               (.sym 1 .default))))))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_61, .true), (pat_270, .true)]
inductive State where
  /-- $P_{61}(a, c) := 0^\infty\,1^{a+1}\,\mathrm{B}{>}\,1^{c+3}\,01\,0^\infty$. -/
  | P61 (a c : ℕ)
  /-- $P_{270}(a, b,
    c) := 0^\infty\,1^{a+1}\,\mathrm{D}{>}\,110\,(10)^b\,1^{c+3}\,01\,0^\infty$. -/
  | P270 (a b c : ℕ)
def start : State := .P61 0 7
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P61 a c =>
    Cfg.headRight B
      (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ a) default))
      (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
        (ListBlank.append (([1] : List (Fin 2)) ^ c)
          (ListBlank.cons 0 (ListBlank.cons 1 default))))))
  | .P270 a b c =>
    Cfg.headRight D
      (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ a) default))
      (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0
        (ListBlank.append (([1, 0] : List (Fin 2)) ^ b)
          (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
            (ListBlank.append (([1] : List (Fin 2)) ^ c)
              (ListBlank.cons 0 (ListBlank.cons 1 default))))))))))
def next : State → Option State
  | .P61 a 0 => some (.P61 0 (4 * a + 4 * (a / 2) + 15))
  | .P61 a 1 => some (.P61 0 (2 * a + 11))
  | .P61 _ 2 => none
  | .P61 a (c + 3) => some (.P270 a 0 c)
  | .P270 0 _ 0 => none
  | .P270 1 _ 0 => none
  | .P270 (a + 2) b 0 => some (.P61 0 (4 * a + 4 * (a / 2) + 4 * b + 35))
  | .P270 0 _ 1 => none
  | .P270 1 _ 1 => none
  | .P270 (a + 2) b 1 => some (.P61 0 (4 * a + 4 * (a / 2) + 4 * b + 27))
  | .P270 a b 2 => some (.P61 0 (2 * a + 2 * b + 13))
  | .P270 0 b (c + 3) => some (.P61 (2 * b + 8) c)
  | .P270 1 b (c + 3) => some (.P61 (2 * b + 10) c)
  | .P270 (_ + 2) _ 3 => none
  | .P270 (a + 2) b (c + 4) => some (.P270 a (b + 3) c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | P (c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .P 7
def toState : HighLevelState → State
  | .P c => .P61 0 c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def drainP (a c : ℕ) : Option HighLevelState :=
  if c = 0 then some (.P (4 * a + 4 * (a / 2) + 15))
  else if c = 1 then some (.P (2 * a + 11))
  else if c = 2 then none
  else
    let c0 := c - 3
    let k := min (a / 2) (c0 / 4)
    let a1 := a - 2 * k
    let b1 := 3 * k
    let c1 := c0 - 4 * k
    if c1 = 0 then
      if a1 < 2 then none
      else some (.P (4 * (a1 - 2) + 4 * ((a1 - 2) / 2) + 4 * b1 + 35))
    else if c1 = 1 then
      if a1 < 2 then none
      else some (.P (4 * (a1 - 2) + 4 * ((a1 - 2) / 2) + 4 * b1 + 27))
    else if c1 = 2 then
      some (.P (2 * a1 + 2 * b1 + 13))
    else if c1 = 3 then
      if a1 = 0 then some (.P (12 * b1 + 63))
      else if a1 = 1 then some (.P (12 * b1 + 75))
      else none
    else if a1 = 0 then drainP (2 * b1 + 8) (c1 - 3)
    else drainP (2 * b1 + 10) (c1 - 3)
termination_by c
decreasing_by
  all_goals exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) (by omega)
def highLevelNext : HighLevelState → Option HighLevelState
  | .P c => drainP 0 c
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem is_not_halt : IsNotHalt target := by sorry
end M_1RB1LA_1RC1RE_1LD0RB_1LA0LC_0RF0RD_0RBHHH
namespace M_1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_B2 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.sym 1 (.rep [0, 1] 0 (.sym 1 (.sym 1 (.rep [0, 1] 1 .default)))))
    head := some B
    right := .sym 1 (.rep [1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_B2, .true)]
inductive State where
  /-- $B_2(a, b, c) := 0^\infty\,(10)^b\,11\,(10)^{a+1}\,\mathrm{B}{>}\,1^{c+1}\,0^\infty$. -/
  | B2 (a b c : ℕ)
def start : State := .B2 0 1 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .B2 a b c =>
    Cfg.headRight B
      (ListBlank.cons 0 (ListBlank.cons 1
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ a)
          (ListBlank.cons 1 (ListBlank.cons 1
            (ListBlank.append (([0, 1] : List (Fin 2)) ^ b) default))))))
      (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ c) default))
def next : State → Option State
  | .B2 0 b 0 => some (.B2 0 1 (2 * b + 10))
  | .B2 (a + 1) b 0 => some (.B2 a b 1)
  | .B2 a b 1 => some (.B2 0 1 (4 * a + 2 * b + 14))
  | .B2 _ 0 2 => none
  | .B2 _ 0 3 => none
  | .B2 a 0 4 => some (.B2 0 1 (2 * a + 12))
  | .B2 a 0 5 => some (.B2 0 1 (2 * a + 16))
  | .B2 a 0 (c + 6) => some (.B2 0 (a + 4) c)
  | .B2 a (b + 1) (c + 2) => some (.B2 (a + 2) b c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_HHH0RE
namespace M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_Master : TapePattern (Fin 2) (Fin 6) :=
  { left  := .rep [0, 0, 1] 1 (.rep [1] 2 (.rep [0, 0, 1, 1] 0 .default))
    head  := some A
    right := .default }
def cond_Master : VarCond :=
  .or (.and (.ge_const 1 1) (.and (.not (.ge_const 1 2)) (.not (.ge_const 2 1))))
    (.or (.and (.ge_const 1 2) (.and (.not (.ge_const 1 3)) (.not (.ge_const 2 1))))
      (.or (.and (.ge_const 1 1) (.and (.not (.ge_const 1 2)) (.and (.ge_const 2 3) (.not
        (.ge_const 2 4)))))
        (.or (.and (.ge_const 1 3) (.and (.not (.ge_const 1 4)) (.and (.ge_const 2 3) (.not
          (.ge_const 2 4)))))
             (.and (.ge_const 1 3) (.and (.not (.ge_const 1 4)) (.and (.ge_const 2 5) (.not
               (.ge_const 2 6))))))))
def ps : TapePatternSet (Fin 2) (Fin 6) := [(pat_Master, cond_Master)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
/-! ### Level B: accelerated state machine -/
/-- Left stack block `[0, 0, 1, 1]` (representing `1100` from left to right on the tape). -/
abbrev U4 : List (Fin 2) := [0, 0, 1, 1]
/-- Canonical left tape `LA a := [0, 0, 1, 1] ^ a` (blank beyond). -/
def LA (a : Nat) : ListBlank (Fin 2) := ListBlank.append (U4 ^ a) default
def R1_cfg (n : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A (ListBlank.append [0, 0, 1] (LA n)) default
def R2_cfg (n : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A (ListBlank.append [0, 0, 1, 0, 0, 1] (LA n)) default
def Q_cfg (n : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A (ListBlank.append [0, 0, 1, 1, 1, 1] (LA n)) default
def S4_cfg (n : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A (ListBlank.append [0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1] (LA n)) default
def S6_cfg (n : Nat) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A (ListBlank.append [0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1] (LA n)) default
inductive State where
  /-- $R_1(n) := 0^\infty\,(1100)^n\,100\,\mathrm{A}{>}\,0^\infty$. -/
  | R1 (n : ℕ)
  /-- $R_2(n) := 0^\infty\,(1100)^n\,100100\,\mathrm{A}{>}\,0^\infty$. -/
  | R2 (n : ℕ)
  /-- $Q(n) := 0^\infty\,(1100)^n\,111100\,\mathrm{A}{>}\,0^\infty$. -/
  | Q (n : ℕ)
  /-- $S_4(n) := 0^\infty\,(1100)^n\,111100100100\,\mathrm{A}{>}\,0^\infty$. -/
  | S4 (n : ℕ)
  /-- $S_6(n) := 0^\infty\,(1100)^n\,11111100100100\,\mathrm{A}{>}\,0^\infty$. -/
  | S6 (n : ℕ)
def start : State := .S6 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .R1 n => R1_cfg n
  | .R2 n => R2_cfg n
  | .Q n => Q_cfg n
  | .S4 n => S4_cfg n
  | .S6 n => S6_cfg n
/-- `P_cfg n` (`LA n {{A}}> default`): `P 0 ↦ S6 1`, `P 1 ↦ S4 0`, `P (n + 2) ↦ S6 n`. -/
def next_P (n : ℕ) : Option State :=
  Nat.casesOn n (some (.S6 1)) fun n =>
  Nat.casesOn n (some (.S4 0)) fun n' =>
  some (.S6 n')
/-- `R1 0 ↦ R1 4`, `R1 1 ↦ R1 6`, `R1 (n + 2) ↦ R1 (n + 7)`. -/
def next_R1 (n : ℕ) : Option State :=
  Nat.casesOn n (some (.R1 4)) fun n =>
  Nat.casesOn n (some (.R1 6)) fun n' =>
  some (.R1 (n' + 7))
/-- `T1_cfg n`: `T1 0 ↦ R1 7`, `T1 (n + 1) ↦ R1 (n + 8)`. -/
def next_T1 (n : ℕ) : Option State :=
  Nat.casesOn n (some (.R1 7)) fun n' =>
  some (.R1 (n' + 8))
/-- `R3_cfg n`: `R3 0 ↦ T1 4`, `R3 1 ↦ T1 6`, `R3 (n + 2) ↦ T1 (n + 7)`. -/
def next_R3 (n : ℕ) : Option State :=
  Nat.casesOn n (next_T1 4) fun n =>
  Nat.casesOn n (next_T1 6) fun n' =>
  next_T1 (n' + 7)
/-- `HubTail (a + 7) w r_R2`: consume `W8` blocks five at a time (`a ↦ a + 31`), branching on the
remainder `w mod 5`. -/
def next_HubTail_r_R2 : ℕ → ℕ → Option State
  | a, 0 => some (.R1 (a + 8))
  | a, 1 => some (.R2 (a + 11))
  | a, 2 => some (.Q (a + 19))
  | a, 3 => some (.R2 (a + 26))
  | a, 4 => next_R3 (a + 32)
  | a, w' + 5 => next_HubTail_r_R2 (a + 31) w'
/-- `HubTail (a + 7) w r_3`; the remainder `w = 3` halts. -/
def next_HubTail_r_3 : ℕ → ℕ → Option State
  | a, 0 => some (.R1 (a + 10))
  | a, 1 => some (.Q (a + 16))
  | a, 2 => some (.R2 (a + 23))
  | _, 3 => none
  | a, 4 => some (.R2 (a + 37))
  | a, w' + 5 => next_HubTail_r_3 (a + 31) w'
/-- `HubTail (a + 7) w r_4`. -/
def next_HubTail_r_4 : ℕ → ℕ → Option State
  | a, 0 => next_T1 (a + 9)
  | a, 1 => some (.R2 (a + 15))
  | a, 2 => some (.R1 (a + 25))
  | a, 3 => some (.S6 (a + 28))
  | a, 4 => some (.R2 (a + 41))
  | a, w' + 5 => next_HubTail_r_4 (a + 31) w'
/-- `HubTail (a + 7) w r_5`. -/
def next_HubTail_r_5 : ℕ → ℕ → Option State
  | a, 0 => some (.R1 (a + 12))
  | a, 1 => some (.R1 (a + 15))
  | a, 2 => some (.R2 (a + 26))
  | a, 3 => some (.Q (a + 34))
  | a, 4 => next_T1 (a + 38)
  | a, w' + 5 => next_HubTail_r_5 (a + 31) w'
/-- Successor maps of the seven `Scan` prefixes `p0`, `p001010`, `p0010`, `p0010110`, `p00`,
`p010`, `pnil`, each as a function of the offset `a` of `LA (a + 4)`, together with the two carry
components `p0_next`/`p0010_next` giving the `p0`/`p0010` successor maps one `B4` block further
(these let the bundles be defined by plain structural recursion on the block count). -/
structure NextScanBundle where
  p0 : ℕ → Option State
  p001010 : ℕ → Option State
  p0010 : ℕ → Option State
  p0010110 : ℕ → Option State
  p00 : ℕ → Option State
  p010 : ℕ → Option State
  pnil : ℕ → Option State
  p0_next : ℕ → Option State
  p0010_next : ℕ → Option State
/-- `HubW8 (a + 7) w b rend`: consume `W8` blocks five at a time, then hand over to the `Scan`
prefix selected by the remainder `w mod 5`. -/
def next_HubW8 (nb : NextScanBundle) : ℕ → ℕ → Option State
  | a, 0 => nb.p0 (a + 4)
  | a, 1 => nb.p010 (a + 7)
  | a, 2 => nb.p00 (a + 16)
  | a, 3 => nb.p0010 (a + 22)
  | a, 4 => nb.p001010 (a + 28)
  | a, w' + 5 => next_HubW8 nb (a + 31) w'
/-- `Scan (a + 4) b pfx r_Q` successor maps, by recursion on the number `b` of `B4` blocks. -/
def next_ScanBundle_r_Q (b : ℕ) : NextScanBundle :=
  Nat.rec
    { p0 := fun a => some (.R1 (a + 4))
      p001010 := fun a => next_P (a + 8)
      p0010 := fun a => some (.R2 (a + 4))
      p0010110 := fun a => next_P (a + 10)
      p00 := fun a => some (.R1 (a + 4))
      p010 := fun a => next_P (a + 7)
      pnil := fun a => next_P (a + 5)
      p0_next := fun a => some (.S6 (a + 2))
      p0010_next := fun a => some (.R1 (a + 9)) }
    (fun _ nb =>
      { p0 := nb.p0_next
        p001010 := fun a => nb.p0 (a + 6)
        p0010 := nb.p0010_next
        p0010110 := fun a => nb.p00 (a + 9)
        p00 := fun a => nb.p010 (a + 3)
        p010 := fun a => nb.pnil (a + 4)
        pnil := fun a => nb.p0 (a + 3)
        p0_next := fun a => next_HubW8 nb 0 ((a + 3) / 2)
        p0010_next := fun a => nb.p0010110 (a + 5) })
    b
/-- `Scan (a + 4) b pfx r_S6` successor maps; the prefix `p0010110` with `b = 0` halts. -/
def next_ScanBundle_r_S6 (b : ℕ) : NextScanBundle :=
  Nat.rec
    { p0 := fun a => some (.S4 (a + 9))
      p001010 := fun a => next_T1 (a + 11)
      p0010 := fun a => some (.R1 (a + 10))
      p0010110 := fun _ => none
      p00 := fun a => some (.R2 (a + 11))
      p010 := fun a => some (.R1 (a + 14))
      pnil := fun a => next_T1 (a + 8)
      p0_next := fun a => next_HubTail_r_4 0 ((a + 1) / 2 + 1)
      p0010_next := fun a => next_HubTail_r_3 0 ((a + 8) / 2) }
    (fun _ nb =>
      { p0 := nb.p0_next
        p001010 := fun a => nb.p0 (a + 6)
        p0010 := nb.p0010_next
        p0010110 := fun a => nb.p00 (a + 9)
        p00 := fun a => nb.p010 (a + 3)
        p010 := fun a => nb.pnil (a + 4)
        pnil := fun a => nb.p0 (a + 3)
        p0_next := fun a => next_HubW8 nb 0 ((a + 3) / 2)
        p0010_next := fun a => nb.p0010110 (a + 5) })
    b
/-- `Scan (a + 4) b pfx r_S4` successor maps. -/
def next_ScanBundle_r_S4 (b : ℕ) : NextScanBundle :=
  Nat.rec
    { p0 := fun a => some (.R2 (a + 7))
      p001010 := fun a => some (.R1 (a + 9))
      p0010 := fun a => some (.R1 (a + 9))
      p0010110 := fun a => some (.S4 (a + 9))
      p00 := fun a => next_T1 (a + 4)
      p010 := fun a => some (.Q (a + 9))
      pnil := fun a => some (.R1 (a + 6))
      p0_next := fun a => next_HubTail_r_5 0 ((a + 1) / 2 + 1)
      p0010_next := fun a => some (.R1 (a + 13)) }
    (fun _ nb =>
      { p0 := nb.p0_next
        p001010 := fun a => nb.p0 (a + 6)
        p0010 := nb.p0010_next
        p0010110 := fun a => nb.p00 (a + 9)
        p00 := fun a => nb.p010 (a + 3)
        p010 := fun a => nb.pnil (a + 4)
        pnil := fun a => nb.p0 (a + 3)
        p0_next := fun a => next_HubW8 nb 0 ((a + 3) / 2)
        p0010_next := fun a => nb.p0010110 (a + 5) })
    b
/-- `R2 0 ↦ R1 4`; `R2 (n + 1)` drains `n` stack blocks in pairs into `HubTail 7 (n / 2) r_R2`. -/
def next_R2 (n : ℕ) : Option State :=
  Nat.casesOn n (some (.R1 4)) fun n' =>
  next_HubTail_r_R2 0 (n' / 2)
/-- `Q 0 ↦ R1 6`; `Q (n + 1)` sweeps into `Scan 6 n p0010110 r_Q`. -/
def next_Q (n : ℕ) : Option State :=
  Nat.casesOn n (some (.R1 6)) fun n' =>
  (next_ScanBundle_r_Q n').p0010110 2
/-- `S4 0 ↦ R1 10`; `S4 (n + 1)` sweeps into `Scan 6 n p0010110 r_S4`. -/
def next_S4 (n : ℕ) : Option State :=
  Nat.casesOn n (some (.R1 10)) fun n' =>
  (next_ScanBundle_r_S4 n').p0010110 2
/-- `S6 0 ↦ R1 9`; `S6 1` drains into `HubTail 7 2 r_3`; `S6 (n + 2)` sweeps into
`Scan 6 n p0010110 r_S6`. -/
def next_S6 (n : ℕ) : Option State :=
  Nat.casesOn n (some (.R1 9)) fun n =>
  Nat.casesOn n (next_HubTail_r_3 0 2) fun n' =>
  (next_ScanBundle_r_S6 n').p0010110 2
/-- The accelerated Collatz-like transition function on the five core families. -/
def next : State → Option State
  | .R1 n => next_R1 n
  | .R2 n => next_R2 n
  | .Q n => next_Q n
  | .S4 n => next_S4 n
  | .S6 n => next_S6 n
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
abbrev HighLevelState := State
def highLevelStart : HighLevelState := start
def highLevelEncode : HighLevelState → Cfg (Fin 2) (Fin 6) := encode
def highLevelNext : HighLevelState → Option HighLevelState := next
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA
namespace M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left := .rep [0, 1] 1 (.rep [1] 0 .default)
      head := some SixState.A
      right := .rep [0, 1] 2 (.rep [1] 3 .default) }, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | A (a b c d : ℕ)
def start : State := .A 0 0 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A a b c d =>
    Cfg.headRight SixState.A
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ b)
        (ListBlank.append (([1] : List (Fin 2)) ^ a) default))
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
        (ListBlank.append (([1] : List (Fin 2)) ^ d) default))
def next : State → Option State
  | .A a b (c + 1) d => some (.A a (b + 1) c d)
  | .A a b 0 0 => some (.A (a + 1) 0 0 (2 * b + 2))
  | .A (a + 3) b 0 (d + 1) => some (.A a (b + 2) 0 d)
  | .A 2 b 0 (d + 1) => some (.A 0 0 (b + 1) d)
  | .A 1 (b + 1) 0 (d + 1) => some (.A 1 1 (b + 2) d)
  | .A 1 0 0 (d + 1) => some (.A 0 0 0 (d + 3))
  | .A 0 0 0 1 => some (.A 0 0 2 5)
  | .A 0 (b + 1) 0 1 => some (.A 0 0 2 (2 * b + 3))
  | .A 0 b 0 (d + 2) =>
    if b ≥ d + 1 then some (.A (3 * d + 2) 1 2 (2 * b - 2 * d - 1))
    else if d = b then none
    else if d = b + 1 then some (.A (3 * b + 2) 0 0 6)
    else if d = b + 2 then some (.A (3 * b + 4) 0 0 4)
    else some (.A (3 * b + 3) 2 0 (d - b - 3))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C (b d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 0 0
def toState : HighLevelState → State
  | .C b d => .A 0 b 0 d
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def drainA (a b d : ℕ) : HighLevelState :=
  if a = 0 then .C b d
  else if a = 1 then
    if d = 0 then .C 1 (2 * b + 1)
    else if b = 0 then .C 0 (d + 2)
    else .C 1 (2 * b + 4 * d + 1)
  else if a = 2 ∧ d ≠ 0 then .C (b + 1) (d - 1)
  else
    let a1 := a + (1 - d)
    let b1 := if d = 0 then 0 else b
    let d1 := (if d = 0 then 2 * b + 1 else d - 1) + 1
    let k := min (a1 / 3) d1
    drainA (a1 - 3 * k) (b1 + 2 * k) (d1 - k)
termination_by a
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .C b 0 => some (.C 0 (2 * b + 4))
  | .C 0 1 => some (.C 2 5)
  | .C (b + 1) 1 => some (.C 2 (2 * b + 3))
  | .C b (d + 2) =>
    if b ≥ d + 1 then some (drainA (3 * d + 2) 3 (2 * b - 2 * d - 1))
    else if d = b then none
    else if d = b + 1 then some (drainA (3 * b + 2) 0 6)
    else if d = b + 2 then some (drainA (3 * b + 4) 0 4)
    else some (drainA (3 * b + 3) 2 (d - b - 3))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD
namespace M_1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_HHH0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_Q : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some D
    right := .rep [1, 0] 0 (.rep [1, 1, 0] 1 (.sym 1 (.sym 1 .default))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_Q, .true)]
inductive State where
  /-- $Q(a, c) := 0^\infty\,\mathrm{D}{>}\,(10)^a\,(110)^c\,11\,0^\infty$. -/
  | Q (a c : ℕ)
def start : State := .Q 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .Q a c =>
    Cfg.headRight SixState.D default
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
        (ListBlank.append (([1, 1, 0] : List (Fin 2)) ^ c)
          (ListBlank.append [1, 1] default)))
def next : State → Option State
  | .Q a c =>
    if a % 3 = 1 then
      some (.Q (3 * (a / 3)) (c + 2))
    else if a % 3 = 2 then
      some (.Q (4 * (a / 3) + 4) (c + 1))
    else
      match c with
      | c' + 1 => some (.Q (4 * (a / 3) + 3) c')
      | 0 =>
        if a % 9 = 0 then
          some (.Q (12 * (a / 9) + 3) 0)
        else if a % 9 = 3 then
          some (.Q (12 * (a / 9) + 6) 1)
        else
          none
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_HHH0RC
namespace M_1RB1LE_1LB1LC_1RD0LE_HHH0RB_1RF1LA_0RA0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_E : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some E
    right := .sym 0 (.rep [0] 0 (.rep [1] 1 (.sym 0 (.rep [1] 2 (.sym 0 (.rep [1] 3 .default)))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_E, .not (.ge_const 0 2))]
inductive State where
  /-- Canonical hub configuration
  $E(q, a, b, c) := 0^\infty\,\mathrm{E}{>}\,0\,0^q\,1^a\,0\,1^b\,0\,1^c\,0^\infty$
  with $q \in \{0, 1\}$. -/
  | E (q : Bool) (a b c : ℕ)
  /-- Even-block right-sweep configuration
  $F(d, 2k, b, c) := 0^\infty\,1^{d+1}\,\mathrm{F}{>}\,1^{2k}\,0\,1^b\,0\,1^c\,0^\infty$. -/
  | F_even (d k b c : ℕ)
def start : State := .E true 3 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E q a b c =>
    Cfg.headRight SixState.E default
      (ListBlank.append [0]
        (ListBlank.append (([0] : List (Fin 2)) ^ (if q then 1 else 0))
          (ListBlank.append (([1] : List (Fin 2)) ^ a)
            (ListBlank.append [0]
              (ListBlank.append (([1] : List (Fin 2)) ^ b)
                (ListBlank.append [0]
                  (ListBlank.append (([1] : List (Fin 2)) ^ c) default)))))))
  | .F_even d k b c =>
    Cfg.headRight SixState.F
      (ListBlank.append (([1] : List (Fin 2)) ^ (d + 1)) default)
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k))
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ b)
            (ListBlank.append [0]
              (ListBlank.append (([1] : List (Fin 2)) ^ c) default)))))
def mkE (m b c : ℕ) : State :=
  .E (decide (m % 2 = 1)) m b c
def enterF_d0 (a b c : ℕ) : Option State :=
  if a % 2 = 0 then
    some (.F_even 0 (a / 2) b c)
  else if a = 1 then
    none
  else if a = 3 then
    some (mkE (b + 2) (c + 3) 0)
  else
    none
def enterF_d1 (a b c : ℕ) : Option State :=
  if a % 2 = 0 then
    some (.F_even 1 (a / 2) b c)
  else if a = 1 then
    none
  else if a = 3 then
    some (mkE (b + 3) (c + 3) 0)
  else
    some (.E true (a - 2) (b + 6) c)
def enterF_c0 (d a b : ℕ) : Option State :=
  if a % 2 = 0 then
    some (.F_even d (a / 2) b 0)
  else if a = 1 then
    none
  else if a = 3 then
    some (mkE (d + b + 2) 3 0)
  else
    some (mkE (d + 1) (a - 4) (b + 3))
def next : State → Option State
  | .E false a b c => enterF_d0 a b c
  | .E true 0 0 0 => none
  | .E true 0 0 (c + 1) => some (mkE (c + 2) 3 0)
  | .E true 0 (b + 1) c => enterF_c0 2 (b + 1) c
  | .E true (a + 1) b c => enterF_d1 (a + 1) b c
  | .F_even d 0 0 0 => some (mkE (d + 1) 3 0)
  | .F_even d 0 0 (c + 1) => some (.F_even (d + 1) 0 (c + 1) 0)
  | .F_even d 0 (b + 1) c => enterF_c0 (d + 1) (b + 1) c
  | .F_even 0 1 b c => some (mkE (b + 2) (c + 3) 0)
  | .F_even 1 1 b c => some (.E true (b + 4) c 0)
  | .F_even (d + 2) 1 b c => some (mkE (d + 1) (b + 4) c)
  | .F_even d (k + 2) b c => some (.F_even (d + 1) k (b + 3) c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | E (a b c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .E 3 0 0
def toState : HighLevelState → State
  | .E a b c => mkE a b c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalFGe2 (d k b c : ℕ) : Option HighLevelState :=
  if k = 0 then
    if b = 0 then
      if c = 0 then some (.E (d + 3) 3 0)
      else evalFGe2 (d + 1) 0 c 0
    else if b % 2 = 0 then evalFGe2 (d + 1) (b / 2) c 0
    else if b = 1 then none
    else if b = 3 then some (.E (d + c + 5) 3 0)
    else some (.E (d + 4) (b - 4) (c + 3))
  else if k = 1 then
    some (.E (d + 1) (b + 4) c)
  else
    evalFGe2 (d + 1) (k - 2) (b + 3) c
termination_by 5 * k + 3 * b + 4 * c
decreasing_by all_goals omega
def evalF1 (k b c : ℕ) : Option HighLevelState :=
  if k = 0 then
    if b = 0 then
      if c = 0 then some (.E 2 3 0)
      else evalFGe2 0 0 c 0
    else if b % 2 = 0 then evalFGe2 0 (b / 2) c 0
    else if b = 1 then none
    else if b = 3 then some (.E (c + 4) 3 0)
    else some (.E 3 (b - 4) (c + 3))
  else if k = 1 then
    if b % 2 = 1 then some (.E (b + 4) c 0)
    else evalFGe2 0 (b / 2) (c + 3) 0
  else
    evalFGe2 0 (k - 2) (b + 3) c
def evalF0 (k b c : ℕ) : Option HighLevelState :=
  if k = 0 then
    if b = 0 then
      if c = 0 then some (.E 1 3 0)
      else evalF1 0 c 0
    else if b % 2 = 0 then evalF1 (b / 2) c 0
    else if b = 1 then none
    else if b = 3 then some (.E (c + 3) 3 0)
    else some (.E 2 (b - 4) (c + 3))
  else if k = 1 then
    some (.E (b + 2) (c + 3) 0)
  else
    evalF1 (k - 2) (b + 3) c
def highLevelNext : HighLevelState → Option HighLevelState
  | .E a b c =>
    if a % 2 = 0 then evalF0 (a / 2) b c
    else if a = 1 then none
    else some (.E (b + 3 * a - 6) (c + 3) 0)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LE_1LB1LC_1RD0LE_HHH0RB_1RF1LA_0RA0RD
namespace M_1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_HHH1RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some C
    right := .sym 0 (.rep [1, 0] 0 (.sym 1 (.sym 1 (.sym 0 (.rep [1, 0] 1 .default))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true)]
inductive State where
  /-- $A(a, b) := 0^\infty\,{<}\mathrm{C}\,(10)^a\,110\,(10)^b\,0^\infty$. -/
  | A (a b : ℕ)
  /-- $B(a, b, c) := 0^\infty\,{<}\mathrm{C}\,(10)^a\,110\,(10)^b\,110\,(1010)^c\,0^\infty$. -/
  | B (a b c : ℕ)
def start : State := .A 2 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A a b =>
    Cfg.headRight SixState.C default
      (ListBlank.cons 0
        (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
          (ListBlank.cons 1
            (ListBlank.cons 1
              (ListBlank.cons 0
                (ListBlank.append (([1, 0] : List (Fin 2)) ^ b) default))))))
  | .B a b c =>
    Cfg.headRight SixState.C default
      (ListBlank.cons 0
        (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
          (ListBlank.cons 1
            (ListBlank.cons 1
              (ListBlank.cons 0
                (ListBlank.append (([1, 0] : List (Fin 2)) ^ b)
                  (ListBlank.cons 1
                    (ListBlank.cons 1
                      (ListBlank.cons 0
                        (ListBlank.append (([1, 0, 1, 0] : List (Fin 2)) ^ c)
                          default))))))))))
def next : State → Option State
  | .A a b =>
    if a < b then
      some (.A (2 * a + 2) (b - a - 1))
    else if a = b then
      none
    else if (a - b - 1) % 2 = 0 then
      some (.A (2 * ((a - b - 1) / 2) + 2) (2 * b + 2))
    else
      some (.B 2 (2 * ((a - b - 1) / 2) + 1) (b + 1))
  | .B a b c =>
    if a < b then
      some (.B (2 * a + 2) (b - a - 1) c)
    else if a = b then
      some (.A 2 (4 * a + 2 * c + 6))
    else
      some (.A 2 (2 * a + 2 * c + 2))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | A (k b : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .A 0 0
def toState : HighLevelState → State
  | .A k b => .A (2 * k + 2) b
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalB (a b c : ℕ) : HighLevelState :=
  if a < b then evalB (2 * a + 2) (b - a - 1) c
  else if a = b then .A 0 (4 * a + 2 * c + 6)
  else .A 0 (2 * a + 2 * c + 2)
termination_by b
decreasing_by omega
def drainA (k b : ℕ) : Option HighLevelState :=
  let a := 2 * k + 2
  if a < b then drainA (2 * k + 2) (b - a - 1)
  else if a = b then none
  else if (a - b - 1) % 2 = 0 then
    some (.A ((a - b - 1) / 2) (2 * b + 2))
  else
    some (evalB 2 (2 * ((a - b - 1) / 2) + 1) (b + 1))
termination_by b
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .A k b => drainA k b
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_HHH1RC
namespace M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_D : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.sym 1 (.rep [1, 1] 0 (.rep [0, 1] 1 .default)))
    head := some D
    right := .sym 1 (.rep [1] 2 .default) }
def pat_E : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.sym 1 (.rep [1, 1] 0 (.rep [0, 1] 1 .default)))
    head := some E
    right := .sym 1 (.rep [1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_D, .true), (pat_E, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | D (a b c : ℕ)
  | E (a b c : ℕ)
def start : State := .D 1 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .D a b c =>
    evalTapePattern pat_D fun k => match k with | 0 => a | 1 => b | 2 => c | _ => 0
  | .E a b c =>
    evalTapePattern pat_E fun k => match k with | 0 => a | 1 => b | 2 => c | _ => 0
def next : State → Option State
  | .D (a + 1) b c => some (.D a b (c + 2))
  | .D 0 0 0 => some (.D 2 0 0)
  | .D 0 0 (c + 1) => some (.E 1 0 (c + 1))
  | .D 0 1 0 => some (.D 0 2 0)
  | .D 0 1 1 => some (.D 1 2 0)
  | .D 0 1 2 => some (.D 2 2 0)
  | .D 0 1 (c + 3) => some (.E 1 2 (c + 1))
  | .D 0 (b + 2) c => some (.E 1 b (c + 2))
  | .E (a + 1) b 0 => some (.E a b 1)
  | .E 0 0 0 => some (.D 0 0 1)
  | .E 0 (b + 1) 0 => some (.D 1 b 0)
  | .E a 0 1 => some (.D (a + 1) 0 1)
  | .E a 0 2 => some (.D (a + 2) 0 1)
  | .E _ 0 3 => none
  | .E a 0 4 => some (.D 0 (a + 3) 0)
  | .E a 0 5 => some (.D 1 (a + 3) 0)
  | .E a 0 6 => some (.D 2 (a + 3) 0)
  | .E a 0 (c + 7) => some (.E 1 (a + 3) (c + 1))
  | .E a (b + 1) 1 => some (.D (a + 2) b 0)
  | .E a (b + 1) 2 => some (.D (a + 3) b 0)
  | .E a (b + 1) (c + 3) => some (.E (a + 2) b (c + 1))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $E(b, d) := 0^\infty\,(10)^b\,1111\,\mathrm{E}{>}\,1^{d+2}\,0^\infty$. -/
  | E (b d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .E 0 1
def toState : HighLevelState → State
  | .E b d => .E 1 b (d + 1)
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .E b d =>
    let c := d + 1
    let m := d / 2
    if b > m then
      if b = m + 1 then some (.E 0 (2 * c + 3))
      else if b = m + 2 then some (.E 2 (2 * c + 1))
      else some (.E (b - m - 3) (2 * c + 5))
    else
      let rem := c - 2 * b
      if rem ≤ 2 then some (.E 0 (2 * c + 2))
      else if rem = 3 then none
      else if rem ≤ 6 then some (.E (2 * b + 2) (2 * rem - 7))
      else some (.E (2 * b + 4) (rem - 7))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE
namespace M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.sym 1 (.sym 1 .default))
    head := some A
    right := .rep [1, 1] 0 (.sym 0 (.rep [1] 1 .default)) }
def ps : TapePatternSet (Fin 2) (Fin 6) := [(pat_C, .ge_const 1 6)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | C (a b : ℕ)
  | M_3 (a c d : ℕ)
  | M_4 (a b c d : ℕ)
def start : State := .C 0 3
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b =>
    Cfg.headRight SixState.A
      (ListBlank.append [0, 1, 1] default)
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
        (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ (b + 6)) default)))
  | .M_3 a c d =>
    Cfg.headRight SixState.A
      (ListBlank.append [0, 1, 1] default)
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
        (ListBlank.append [0, 1] (ListBlank.append (([1, 1] : List (Fin 2)) ^ c)
          (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ d) default)))))
  | .M_4 a b c d =>
    Cfg.headRight SixState.A
      (ListBlank.append [0, 1, 1]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ (a + 1)) default))
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ b)
        (ListBlank.append [0, 1] (ListBlank.append (([1, 1] : List (Fin 2)) ^ c)
          (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ d) default)))))
def next : State → Option State
  | .C 0 b =>
    if b % 2 = 0 then some (.C (b / 2 + 1) 3)
    else some (.C (b / 2 + 3) 0)
  | .C (a + 1) b =>
    if b % 2 = 0 then some (.M_4 a (b / 2 + 1) 4 0)
    else some (.M_3 a (b / 2 + 2) 6)
  | .M_3 0 0 _ => none
  | .M_3 1 0 _ => none
  | .M_3 (a + 2) 0 d => some (.C (a + 1) (d + 3))
  | .M_3 0 (c + 1) d => some (.C (c + 1) d)
  | .M_3 (a + 1) (c + 1) d => some (.M_3 a c (d + 6))
  | .M_4 a 0 c d => some (.C (a + c + 1) d)
  | .M_4 0 1 0 _ => none
  | .M_4 (a + 1) 1 0 d => some (.C (a + 1) (d + 6))
  | .M_4 a (b + 2) 0 d => some (.M_3 a b (d + 9))
  | .M_4 a (b + 1) (c + 1) d => some (.M_4 a b c (d + 6))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- `.C a b` encodes
    $C(a, b + 6) := 0^\infty\,110\,\mathrm{A}{>}\,(11)^a\,0\,1^{b+6}\,0^\infty$. -/
  | C (a b : ℕ)
/-- Initial state `.C 0 3`, encoding $C(0, 9) = 0^\infty\,110\,\mathrm{A}{>}\,0\,1^9\,0^\infty$. -/
def highLevelStart : HighLevelState := .C 0 3
def toState : HighLevelState → State
  | .C a b => .C a b
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .C 0 b =>
    if b % 2 = 0 then some (.C (b / 2 + 1) 3)
    else some (.C (b / 2 + 3) 0)
  | .C (a + 1) b =>
    if b % 2 = 0 then
      let k := b / 2
      if k ≤ a + 3 then some (.C (a + 4 - k) (6 * k + 6))
      else if k ≤ a + 5 then none
      else some (.C (k - a - 5) (6 * a + 33))
    else
      let k := b / 2 + 2
      if k > a then some (.C (k - a) (6 * a + 6))
      else if a ≤ k + 1 then none
      else some (.C (a - k - 1) (6 * k + 9))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA
namespace M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
abbrev left_bcd (b c d : ℕ) : ListBlank (Fin 2) :=
  ListBlank.append (([1] : List (Fin 2)) ^ b)
    (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
      (ListBlank.append (([1] : List (Fin 2)) ^ d) default))
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 1 (.rep [0, 1] 2 (.rep [1] 3 .default))
    head := some C
    right := .sym 1 (.sym 1 (.sym 0 (.rep [1, 0] 0 (.sym 1 .default)))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
def cfg_C (a b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight C (left_bcd b c d)
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
        (ListBlank.cons 1 default)))))
def cfg_8 (a u b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A
    (ListBlank.cons 0 (ListBlank.append (([1, 0] : List (Fin 2)) ^ u)
      (ListBlank.cons 1 (left_bcd b c d))))
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default)))))
def cfg_57 (a u b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A
    (ListBlank.cons 0 (ListBlank.append (([1, 0] : List (Fin 2)) ^ u)
      (ListBlank.cons 1 (left_bcd b c d))))
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default))))
def cfg_89 (a k b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E (left_bcd b c d)
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
        (ListBlank.cons 1 (ListBlank.cons 0
          (ListBlank.append (([1, 0] : List (Fin 2)) ^ k)
            (ListBlank.cons 1 default))))))))
def cfg_101 (a k u b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    (ListBlank.cons 1 (ListBlank.cons 0
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ u)
        (ListBlank.cons 1 (left_bcd b c d)))))
    (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
        (ListBlank.cons 1 (ListBlank.cons 0
          (ListBlank.append (([1, 0] : List (Fin 2)) ^ k)
            (ListBlank.cons 1 default))))))))
inductive State where
  /-- $C(a, b, c, d) := 0^\infty\,1^d\,(10)^c\,1^b\,\mathrm{C}{>}\,110\,(10)^a\,1\,0^\infty$. -/
  | C (a b c d : ℕ)
  /-- $W(k, b, c, d) := 0^\infty\,1^d\,(10)^c\,1^b\,\mathrm{E}{>}\,11110\,(10)^k\,1\,0^\infty$. -/
  | W (k b c d : ℕ)
  /-- $M(k, u, b, c, d) :=
    0^\infty\,1^d\,(10)^c\,1^{b+1}\,(01)^u\,10\,\mathrm{E}{>}\,01110\,(10)^k\,1\,0^\infty$. -/
  | M (k u b c d : ℕ)
  /-- $S(a, b, c, d) := 0^\infty\,1^d\,(10)^c\,1^{b+1}\,0\,\mathrm{A}{>}\,111\,(11)^a\,0^\infty$. -/
  | S (a b c d : ℕ)
  /-- $R(a, b, c, d) :=
    0^\infty\,1^d\,(10)^c\,1^{b+1}\,0\,\mathrm{A}{>}\,1111\,(11)^a\,0^\infty$. -/
  | R (a b c d : ℕ)
def start : State := .C 0 3 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b c d => cfg_C a b c d
  | .W k b c d => cfg_89 0 k b c d
  | .M k u b c d => cfg_101 0 k u b c d
  | .S a b c d => cfg_57 a 0 b c d
  | .R a b c d => cfg_8 a 0 b c d
def next : State → Option State
  | .C 0 0 0 0 => some (.C 0 3 0 0)
  | .C 1 0 0 0 => some (.S 0 1 0 0)
  | .C (k + 2) 0 0 0 => some (.W k 2 0 0)
  | .C 0 0 0 1 => none
  | .C 0 0 0 (d + 2) => some (.C 2 d 0 0)
  | .C 1 0 0 (d + 1) => some (.S 0 (d + 2) 0 0)
  | .C (k + 2) 0 0 (d + 1) => some (.M k 0 d 0 0)
  | .C 0 0 (c + 1) d => some (.C 0 3 (c + 1) d)
  | .C 1 0 (c + 1) d => some (.S 0 1 (c + 1) d)
  | .C (k + 2) 0 (c + 1) d => some (.W k 2 (c + 1) d)
  | .C 0 1 _ 0 => none
  | .C 0 1 c (d + 1) => some (.C (c + 2) d 0 0)
  | .C 0 (b + 2) c d => some (.C 2 b c d)
  | .C 1 (b + 1) c d => some (.S 0 (b + 2) c d)
  | .C (k + 2) (b + 1) c d => some (.M k 0 b c d)
  | .W 0 b c d => some (.C 2 b c d)
  | .W 1 b c d => some (.S 0 (b + 3) c d)
  | .W (k + 2) b c d => some (.M k 0 (b + 1) c d)
  | .M 0 u b c d => some (.S (u + 2) b c d)
  | .M 1 u 0 c 0 => some (.C 0 0 (u + c + 5) 1)
  | .M 2 u 0 c 0 => some (.C 0 3 (u + c + 5) 1)
  | .M 3 u 0 c 0 => some (.C 0 4 (u + c + 5) 1)
  | .M (k + 4) u 0 c 0 => some (.W k 2 (u + c + 5) 1)
  | .M (k + 1) u 0 c 1 => some (.W k (2 * (u + c) + 6) 0 0)
  | .M (k + 1) u 0 c (d + 2) => some (.M k (u + c + 2) d 0 0)
  | .M (k + 1) u 1 0 0 => some (.W k (2 * u + 6) 0 0)
  | .M (k + 1) u 1 0 (d + 1) => some (.M k (u + 2) d 0 0)
  | .M (k + 1) u 1 (c + 1) d => some (.W k (2 * u + 6) (c + 1) d)
  | .M (k + 1) u (b + 2) c d => some (.M k (u + 2) b c d)
  | .S a 0 c 0 => some (.C (a + c + 2) 0 0 0)
  | .S a 0 c 1 => some (.C 0 (2 * (a + c) + 4) 0 0)
  | .S a 0 c (d + 2) => some (.R (a + c + 1) d 0 0)
  | .S a 1 0 0 => some (.C 0 (2 * a + 4) 0 0)
  | .S a 1 0 (d + 1) => some (.R (a + 1) d 0 0)
  | .S a 1 (c + 1) d => some (.C 0 (2 * a + 4) (c + 1) d)
  | .S a (b + 2) c d => some (.R (a + 1) b c d)
  | .R a 0 c 0 => some (.C 0 (2 * (a + c) + 7) 0 0)
  | .R a 0 c 1 => some (.C 0 (2 * (a + c) + 5) 0 0)
  | .R _ 0 _ 2 => none
  | .R a 0 c (d + 3) => some (.C (a + c + 3) d 0 0)
  | .R a 1 0 0 => some (.C 0 (2 * a + 5) 0 0)
  | .R _ 1 0 1 => none
  | .R a 1 0 (d + 2) => some (.C (a + 3) d 0 0)
  | .R a 1 (c + 1) d => some (.C 0 (2 * a + 5) (c + 1) d)
  | .R _ 2 _ 0 => none
  | .R a 2 c (d + 1) => some (.C (a + c + 3) d 0 0)
  | .R a (b + 3) c d => some (.C (a + 3) b c d)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C0 (a b : ℕ)
  | C1 (a b c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C0 0 3
def toState : HighLevelState → State
  | .C0 a b => .C a b 0 0
  | .C1 a b c => .C a b c 1
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalR (a b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if b = 0 then
    if !d1 then some (.C0 0 (2 * a + 7))
    else some (.C0 0 (2 * (a + c) + 5))
  else if b = 1 then
    if !d1 then some (.C0 0 (2 * a + 5))
    else if c = 0 then none
    else some (.C1 0 (2 * a + 5) c)
  else if b = 2 then
    if !d1 then none
    else some (.C0 (a + c + 3) 0)
  else
    if !d1 then some (.C0 (a + 3) (b - 3))
    else some (.C1 (a + 3) (b - 3) c)
def evalS (a b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if b = 0 then
    if !d1 then some (.C0 (a + 2) 0)
    else some (.C0 0 (2 * (a + c) + 4))
  else if b = 1 then
    if !d1 then some (.C0 0 (2 * a + 4))
    else if c = 0 then evalR (a + 1) 0 0 false
    else some (.C1 0 (2 * a + 4) c)
  else
    evalR (a + 1) (b - 2) c d1
def evalM (k u b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if k = 0 then
    evalS (u + 2) b c d1
  else
    let k' := k - 1
    if b = 0 then
      if !d1 then
        if k = 1 then some (.C1 0 0 (u + 5))
        else if k = 2 then some (.C1 0 3 (u + 5))
        else if k = 3 then some (.C1 0 4 (u + 5))
        else if k = 4 then some (.C1 2 2 (u + 5))
        else if k = 5 then evalS 0 5 (u + 5) true
        else evalM (k - 6) 0 3 (u + 5) true
      else
        if k' = 0 then some (.C0 2 (2 * (u + c) + 6))
        else if k' = 1 then evalS 0 (2 * (u + c) + 9) 0 false
        else evalM (k' - 2) 0 (2 * (u + c) + 7) 0 false
    else if b = 1 then
      if !d1 then
        if k' = 0 then some (.C0 2 (2 * u + 6))
        else if k' = 1 then evalS 0 (2 * u + 9) 0 false
        else evalM (k' - 2) 0 (2 * u + 7) 0 false
      else if c = 0 then
        evalM k' (u + 2) 0 0 false
      else
        if k' = 0 then some (.C1 2 (2 * u + 6) c)
        else if k' = 1 then evalS 0 (2 * u + 9) c true
        else evalM (k' - 2) 0 (2 * u + 7) c true
    else
      evalM k' (u + 2) (b - 2) c d1
termination_by k
decreasing_by all_goals omega
def evalW (k b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if k = 0 then
    if d1 then some (.C1 2 b c) else some (.C0 2 b)
  else if k = 1 then
    evalS 0 (b + 3) c d1
  else
    evalM (k - 2) 0 (b + 1) c d1
def evalCPos (a b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if b = 0 then
    if d1 && c == 0 then
      if a = 1 then evalS 0 2 0 false
      else evalM (a - 2) 0 0 0 false
    else
      if a = 1 then evalS 0 1 c d1
      else evalW (a - 2) 2 c d1
  else
    if a = 1 then evalS 0 (b + 1) c d1
    else evalM (a - 2) 0 (b - 1) c d1
def highLevelNext : HighLevelState → Option HighLevelState
  | .C0 a b =>
    if a = 0 then
      if b = 0 then evalCPos 2 1 0 false
      else if b = 1 then none
      else evalCPos 2 (b - 2) 0 false
    else
      evalCPos a b 0 false
  | .C1 a b c =>
    if a = 0 then
      if b = 0 then
        if c = 0 then none
        else evalCPos 2 1 c true
      else if b = 1 then
        some (.C0 (c + 2) 0)
      else
        evalCPos 2 (b - 2) c true
    else
      evalCPos a b c true
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE
namespace M_1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_HHH1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left  := .rep [1, 1] 1 (.rep [0, 1] 0 .default)
    head  := some C
    right := .rep [1, 1] 2 (.rep [1, 0] 3 (.sym 1 (.sym 1 (.sym 1 (.sym 1 .default))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) := [(pat_A, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State
  /-- $C(a, k, d, c) :=
  0^\infty\,(10)^a\,(11)^k\,\mathrm{C}{>}\,(11)^d\,(10)^c\,1111\,0^\infty$. -/
  | mk (a k d c : ℕ)
def start : State := .mk 0 0 0 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .mk a k d c => evalTapePattern pat_A fun i =>
      if i = 0 then a else if i = 1 then k else if i = 2 then d else if i = 3 then c else 0
def next : State → Option State
  | .mk a (k + 1) d (c + 1) => some (.mk a k (d + 2) c)
  | .mk a (k + 1) d 0       => some (.mk a (k + 1) 0 (d + 1))
  | .mk (a + 1) 0 d (c + 2) => some (.mk a (d + 1) 2 c)
  | .mk (a + 1) 0 d 1       => some (.mk a (d + 2) 0 1)
  | .mk (a + 1) 0 d 0       => some (.mk a (d + 2) 0 0)
  | .mk 0 0 d (c + 1)       => some (.mk (d + 1) 0 0 (c + 1))
  | .mk 0 0 _ 0             => none
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | D (a c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .D 0 1
def toState : HighLevelState → State
  | .D a c => .mk a 0 0 c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalK (k c : ℕ) : ℕ × ℕ :=
  let c1 := max c 1
  if c1 ≤ k then evalK (k - c1) (2 * c1 + 1)
  else (2 * k + 2, c1 - k - 1)
termination_by k
decreasing_by omega
def drainD (a d c : ℕ) : Option HighLevelState :=
  if a = 0 then
    if c = 0 then none else some (.D (d + 1) c)
  else
    let nextDC :=
      if c = 0 then evalK (d + 1) 0
      else if c - 1 ≤ d + 1 then evalK (d + 1 - (c - 1)) (2 * (c - 1) + 1)
      else (2 * d + 4, c - 1 - d - 2)
    drainD (a - 1) nextDC.1 nextDC.2
termination_by a
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .D a c => drainD a 0 c
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_HHH1LC
namespace M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 1 (.sym 0 (.rep [1] 0 .default))
    head := some F
    right := .sym 1 (.rep [1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P, .true)]
inductive State where
  /-- $P(a, b, c) := 0^\infty\,1^a\,0\,1^b\,\mathrm{F}{>}\,1\,1^c\,0^\infty$. -/
  | P (a b c : ℕ)
def start : State := .P 0 3 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P a b c =>
    Cfg.headRight SixState.F
      (ListBlank.append (([1] : List (Fin 2)) ^ b)
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ a) default)))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ c) default))
def next : State → Option State
  | .P 0 0 c => some (.P 0 (c + 3) 1)
  | .P (a + 1) 0 c => some (.P 0 (a + c + 7) 1)
  | .P a 1 c => some (.P (a + 2) (c + 3) 1)
  | .P 0 2 _ => none
  | .P (a + 1) 2 c => some (.P a (c + 4) 1)
  | .P a (b + 3) c => some (.P a (b + 1) (c + 3))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA
namespace M_1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_HHH0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def cfg_D_base (a b : ℕ) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight D
    (ListBlank.append [1, 1]
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default))
    (ListBlank.append [1, 1]
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ b) r))
def cfg_D7 (a b : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b (ListBlank.append [1] default)
def cfg_D74 (a b : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b (ListBlank.append [0, 1, 0, 1] default)
def cfg_D75 (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1, 0, 1] default)))
def cfg_D76 (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 1, 1, 1]
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ c)
        (ListBlank.append [0, 1] default)))
def cfg_D77 (a b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1, 1, 1]
          (ListBlank.append (([1, 1] : List (Fin 2)) ^ d)
            (ListBlank.append [0, 1] default)))))
def cfg_D158 (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 1, 1]
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ c)
        (ListBlank.append [0, 1] default)))
def cfg_D160 (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 1, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1, 0, 1] default)))
def cfg_D162 (a b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 1, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1, 1, 1]
          (ListBlank.append (([1, 1] : List (Fin 2)) ^ d)
            (ListBlank.append [0, 1] default)))))
def cfg_D230 (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1] default)))
def cfg_D231 (a b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1, 1]
          (ListBlank.append (([1, 1] : List (Fin 2)) ^ d)
            (ListBlank.append [0, 1] default)))))
def cfg_D294 (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 1, 0, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1] default)))
def cfg_D296 (a b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  cfg_D_base a b
    (ListBlank.append [0, 1, 0, 0]
      (ListBlank.append (([0, 0] : List (Fin 2)) ^ c)
        (ListBlank.append [1, 1]
          (ListBlank.append (([1, 1] : List (Fin 2)) ^ d)
            (ListBlank.append [0, 1] default)))))
def pat_A_right : TapeExpr (Fin 2) :=
  .sym 1 (.sym 1
    (.rep [1, 1] 1
      (.rep [1] 2
        (.rep [0, 1] 3
          (.rep [0] 4
            (.rep [0, 0] 5
              (.rep [1] 6
                (.rep [1, 1] 7
                  (.rep [0, 1] 8 .default)))))))))
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.sym 1 (.rep [1, 1] 0 .default))
    head := some D
    right := pat_A_right }
def eq_const (idx val : ℕ) : VarCond :=
  .and (.ge_const idx val) (.not (.ge_const idx (val + 1)))
def cond_case_7 : VarCond :=
  .and (eq_const 2 1) (.and (eq_const 3 0) (.and (eq_const 4 0)
    (.and (eq_const 5 0) (.and (eq_const 6 0) (.and (eq_const 7 0) (eq_const 8 0))))))
def cond_case_74 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 0)
    (.and (eq_const 5 0) (.and (eq_const 6 0) (.and (eq_const 7 0) (eq_const 8 1))))))
def cond_case_75 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 0) (.and (eq_const 4 3)
    (.and (eq_const 6 1) (.and (eq_const 7 0) (eq_const 8 1)))))
def cond_case_76 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 0)
    (.and (eq_const 5 0) (.and (eq_const 6 2) (eq_const 8 1)))))
def cond_case_77 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 0) (.and (eq_const 4 3)
    (.and (eq_const 6 3) (eq_const 8 1))))
def cond_case_158 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 0)
    (.and (eq_const 5 0) (.and (eq_const 6 1) (eq_const 8 1)))))
def cond_case_160 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 2)
    (.and (eq_const 6 1) (.and (eq_const 7 0) (eq_const 8 1)))))
def cond_case_162 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 2)
    (.and (eq_const 6 3) (eq_const 8 1))))
def cond_case_230 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 0) (.and (eq_const 4 2)
    (.and (eq_const 6 1) (.and (eq_const 7 0) (eq_const 8 0)))))
def cond_case_231 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 0) (.and (eq_const 4 3)
    (.and (eq_const 6 2) (eq_const 8 1))))
def cond_case_294 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 3)
    (.and (eq_const 6 1) (.and (eq_const 7 0) (eq_const 8 0)))))
def cond_case_296 : VarCond :=
  .and (eq_const 2 0) (.and (eq_const 3 1) (.and (eq_const 4 2)
    (.and (eq_const 6 2) (eq_const 8 1))))
def cond_A : VarCond :=
  .or cond_case_7 (.or cond_case_74 (.or cond_case_75 (.or cond_case_76
    (.or cond_case_77 (.or cond_case_158 (.or cond_case_160 (.or cond_case_162
      (.or cond_case_230 (.or cond_case_231 (.or cond_case_294 cond_case_296))))))))))
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, cond_A)]
inductive State where
  | D7 (a b : ℕ)
  | D74 (a b : ℕ)
  | D75 (a b c : ℕ)
  | D76 (a b c : ℕ)
  | D77 (a b c d : ℕ)
  | D158 (a b c : ℕ)
  | D160 (a b c : ℕ)
  | D162 (a b c d : ℕ)
  | D230 (a b c : ℕ)
  | D231 (a b c d : ℕ)
  | D294 (a b c : ℕ)
  | D296 (a b c d : ℕ)
def start : State := .D7 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .D7 a b => cfg_D7 a b
  | .D74 a b => cfg_D74 a b
  | .D75 a b c => cfg_D75 a b c
  | .D76 a b c => cfg_D76 a b c
  | .D77 a b c d => cfg_D77 a b c d
  | .D158 a b c => cfg_D158 a b c
  | .D160 a b c => cfg_D160 a b c
  | .D162 a b c d => cfg_D162 a b c d
  | .D230 a b c => cfg_D230 a b c
  | .D231 a b c d => cfg_D231 a b c d
  | .D294 a b c => cfg_D294 a b c
  | .D296 a b c d => cfg_D296 a b c d
def next : State → Option State
  | .D7 0 b => some (.D77 0 0 0 (b + 1))
  | .D7 (a + 1) b => some (.D7 a (b + 1))
  | .D74 0 b => some (.D7 (b + 2) 0)
  | .D74 (a + 1) b => some (.D74 a (b + 1))
  | .D75 0 b 0 => some (.D158 (b + 1) 0 0)
  | .D75 0 b (c + 1) => some (.D160 (b + 1) 0 c)
  | .D75 (a + 1) b c => some (.D75 a (b + 1) c)
  | .D76 0 b 0 => some (.D75 0 0 (b + 2))
  | .D76 0 b (c + 1) => some (.D77 0 0 (b + 2) c)
  | .D76 (a + 1) b c => some (.D76 a (b + 1) c)
  | .D77 0 b 0 d => some (.D158 (b + 1) 0 (d + 1))
  | .D77 0 b (c + 1) d => some (.D162 (b + 1) 0 c d)
  | .D77 (a + 1) b c d => some (.D77 a (b + 1) c d)
  | .D158 0 b 0 => some (.D230 0 0 (b + 3))
  | .D158 0 b (c + 1) => some (.D231 0 0 (b + 2) c)
  | .D158 (a + 1) b c => some (.D158 a (b + 1) c)
  | .D160 0 b 0 => some (.D74 (b + 2) 0)
  | .D160 0 b (c + 1) => some (.D75 (b + 2) 0 c)
  | .D160 (a + 1) b c => some (.D160 a (b + 1) c)
  | .D162 0 b 0 d => some (.D76 (b + 2) 0 d)
  | .D162 0 b (c + 1) d => some (.D77 (b + 2) 0 c d)
  | .D162 (a + 1) b c d => some (.D162 a (b + 1) c d)
  | .D230 0 _ 0 => none
  | .D230 0 b 1 => some (.D74 (b + 1) 0)
  | .D230 0 b (c + 2) => some (.D294 (b + 1) 0 c)
  | .D230 (a + 1) b c => some (.D230 a (b + 1) c)
  | .D231 0 b 0 d => some (.D76 (b + 1) 0 d)
  | .D231 0 b (c + 1) d => some (.D296 (b + 1) 0 c d)
  | .D231 (a + 1) b c d => some (.D231 a (b + 1) c d)
  | .D294 0 b c => some (.D230 (b + 2) 0 c)
  | .D294 (a + 1) b c => some (.D294 a (b + 1) c)
  | .D296 0 b 0 d => some (.D158 (b + 2) 0 d)
  | .D296 0 b (c + 1) d => some (.D231 (b + 2) 0 c d)
  | .D296 (a + 1) b c d => some (.D296 a (b + 1) c d)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | D (p : Bool) (x d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .D true 3 1
def toState : HighLevelState → State
  | .D false x d => .D76 0 x d
  | .D true x d => .D231 0 0 x d
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .D false x 0 =>
    let k := (x + 2) / 2
    if x % 2 = 0 then
      if (3 * k + 4) % 2 = 0 then none
      else some (.D true 3 (3 * ((3 * k + 4) / 2) + 4))
    else
      some (.D true 3 (3 * k + 6))
  | .D false x (d + 1) =>
    let k := (x + 2) / 2
    if x % 2 = 0 then some (.D true (3 * k + 3) d)
    else some (.D false (3 * k + 3) d)
  | .D true x d =>
    let k := x / 2
    if x % 2 = 0 then some (.D false (3 * k + 1) d)
    else if d = 0 then
      if (3 * k + 6) % 2 = 0 then none
      else some (.D true 3 (3 * ((3 * k + 6) / 2) + 4))
    else some (.D true (3 * k + 5) (d - 1))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_HHH0LC
namespace M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left := .sym 0 (.rep [1, 1] 1 (.sym 0 (.rep [1, 1] 0 .default)))
      head := some SixState.D
      right := .sym 1 (.rep [1] 2 .default) },
    .and (.ge_const 0 1) (.and (.ge_const 1 1) (.ge_const 2 1)))]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  /-- $C(k, m, f) :=
  0^\infty\,(11)^{k+1}\,0\,(11)^{m+1}\,0\,\mathrm{D}{>}\,1^{f+2}\,0^\infty$. -/
  | C (k m f : ℕ)
def start : State := .C 2 0 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C k m f =>
    Cfg.headRight SixState.D
      (ListBlank.append [0]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ (m + 1))
          (ListBlank.append [0]
            (ListBlank.append (([1, 1] : List (Fin 2)) ^ (k + 1)) default))))
      (ListBlank.append [1]
        (ListBlank.append (([1] : List (Fin 2)) ^ (f + 1)) default))
def next : State → Option State
  | .C 0 0 _ => none
  | .C 0 1 _ => none
  | .C 0 2 f =>
    if f % 2 = 0 then some (.C (f / 2 + 3) 2 4)
    else some (.C (f / 2 + 5) 0 1)
  | .C 0 (m + 3) f =>
    if f % 2 = 0 then some (.C m (f / 2 + 5) 1)
    else some (.C m (f / 2 + 5) 4)
  | .C 1 0 f =>
    if f % 2 = 0 then some (.C (f / 2 + 3) 0 1)
    else some (.C (f / 2 + 2) 2 4)
  | .C (k + 2) 0 f =>
    if f % 2 = 0 then some (.C k (f / 2 + 3) 4)
    else some (.C k (f / 2 + 4) 1)
  | .C (k + 1) (m + 1) f =>
    if k < m then some (.C 0 (m - k) (f + 6 * (k + 1)))
    else if m < k then some (.C (k - m) 0 (f + 6 * (m + 1)))
    else some (.C 0 0 (f + 6 * (k + 1)))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $D_p(a, b) := C(2(a+1), 2(b+1), 2 + 3p)$, i.e. `.C a b (if p then 4 else 1)`. -/
  | C (a b : ℕ) (p : Bool)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 2 0 false
def toState : HighLevelState → State
  | .C a b p => .C a b (if p then 4 else 1)
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .C a b p =>
    let r := if p then 1 else 0
    if a ≥ b + 2 then some (.C (a - b - 2) (3 * b + r + 4) p)
    else if a = b + 1 then
      if p then some (.C (3 * b + 5) 0 false) else some (.C (3 * b + 2) 2 true)
    else if b ≤ a + 1 then none
    else if b = a + 2 then
      if p then some (.C (3 * a + 5) 2 true) else some (.C (3 * a + 5) 0 false)
    else some (.C (b - a - 3) (3 * a + 2 * r + 5) (!p))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE
namespace M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left := .sym 1 (.sym 1 (.rep [1, 1] 0 .default))
      head := some SixState.E
      right := .sym 1 (.sym 1 (.rep [1, 1] 1 (.sym 0 (.sym 1 (.sym 1
        (.rep [1, 1] 2 .default)))))) }, .true),
   ({ left := .sym 1 (.sym 1 (.sym 1 (.rep [1, 1] 0 .default)))
      head := some SixState.E
      right := .sym 1 (.sym 1 (.rep [1, 1] 1 (.sym 0 (.sym 1 (.sym 1
        (.rep [1, 1] 2 .default)))))) }, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | C_0 (a b c : ℕ)
  | C_1 (a b c : ℕ)
def start : State := .C_1 2 2 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C_0 a b c =>
    Cfg.headRight SixState.E
      (ListBlank.append [1, 1]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default))
      (ListBlank.append [1, 1]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ b)
          (ListBlank.append [0, 1, 1]
            (ListBlank.append (([1, 1] : List (Fin 2)) ^ c) default))))
  | .C_1 a b c =>
    Cfg.headRight SixState.E
      (ListBlank.append [1, 1, 1]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default))
      (ListBlank.append [1, 1]
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ b)
          (ListBlank.append [0, 1, 1]
            (ListBlank.append (([1, 1] : List (Fin 2)) ^ c) default))))
def next : State → Option State
  | .C_0 _ 0 0 => none
  | .C_0 a 0 1 => some (.C_1 2 2 (a + 1))
  | .C_0 a 0 (d + 2) => some (.C_0 1 (a + 3) d)
  | .C_0 a (b + 1) 0 => some (.C_1 (a + 1) 0 b)
  | .C_0 a (b + 1) (c + 1) => some (.C_0 (a + 3) b c)
  | .C_1 _ 0 0 => none
  | .C_1 a 0 1 => some (.C_0 1 0 (a + 3))
  | .C_1 a 0 (d + 2) => some (.C_1 2 (a + 3) d)
  | .C_1 a (b + 1) 0 => some (.C_0 (a + 2) 0 b)
  | .C_1 a (b + 1) (c + 1) => some (.C_1 (a + 3) b c)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $C(a, c) := 0^\infty\,1^{a+2}\,\mathrm{E}{>}\,110\,1^{2c+2}\,0^\infty$. -/
  | C (a c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 8 1
def toState : HighLevelState → State
  | .C a c => if a % 2 = 0 then .C_0 (a / 2) 0 c else .C_1 (a / 2) 0 c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .C _ 0 => none
  | .C a 1 =>
    if a % 2 = 1 then some (.C 2 (a / 2 + 3))
    else if a = 0 then some (.C 14 0)
    else some (.C 17 (a / 2 - 1))
  | .C a (d + 2) =>
    let k := a / 2
    if k + 3 ≤ d then some (.C (3 * a + 20) (d - k - 3))
    else some (.C (6 * d + 3 * (a % 2) + 5) (k + 2 - d))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD
namespace M_1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .default
    head := some C
    right := .sym 0 (.sym 1 (.rep [0, 1] 0
      (.sym 1 (.rep [0, 1] 1 (.sym 1 (.rep [0, 1] 2 .default)))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
inductive State where
  /-- $C(a, b, c) := 0^\infty\,{<}\mathrm{C}\,1\,(01)^a\,1\,(01)^b\,1\,(01)^c\,0^\infty$. -/
  | C (a b c : ℕ)
def start : State := .C 1 3 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b c =>
    Cfg.headLeft SixState.C default
      (ListBlank.append [1]
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ a)
          (ListBlank.append [1]
            (ListBlank.append (([0, 1] : List (Fin 2)) ^ b)
              (ListBlank.append [1]
                (ListBlank.append (([0, 1] : List (Fin 2)) ^ c) default))))))
def next : State → Option State
  | .C a 0 0 => if a % 2 = 1 then some (.C 1 (3 * (a / 2) + 6) 1) else none
  | .C a 0 (c + 1) => some (.C 1 (a + 2) c)
  | .C a 1 c => some (.C 1 (a + 2) (c + 2))
  | .C a (b + 2) c => some (.C (a + 3) b c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_HHH1RA
namespace M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left := .default
      head := some SixState.C
      right := .sym 0 (.rep [1] 0 .default) }, .ge_const 0 1),
   ({ left := .sym 1 (.rep [0, 1] 0 .default)
      head := some SixState.C
      right := .sym 0 (.rep [1] 1 .default) }, .ge_const 1 1)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | P_1 (c : ℕ)
  | P_2 (a c : ℕ)
  | D_0_odd (k w : ℕ)
  | D_0_even (k w : ℕ)
  | D_succ_odd (a k w : ℕ)
def start : State := .P_1 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P_1 c =>
    Cfg.headRight SixState.C default
      (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ (c + 1)) default))
  | .P_2 a c =>
    Cfg.headRight SixState.C
      (ListBlank.append [1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ a) default))
      (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ (c + 1)) default))
  | .D_0_odd k w =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k + 1))
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ 0) default))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ w) default))
  | .D_0_even k w =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k + 2))
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ 0) default))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ w) default))
  | .D_succ_odd a k w =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k + 1))
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ (a + 1)) default))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ w) default))
def next : State → Option State
  | .P_1 0 => some (.P_1 2)
  | .P_1 (w + 1) => some (.D_0_odd 0 w)
  | .P_2 a 0 => some (.P_2 a 2)
  | .P_2 a (w + 1) => some (.D_succ_odd a 0 w)
  | .D_0_odd k 0 => some (.P_1 (2 * k + 3))
  | .D_0_odd k 1 => some (.P_1 (2 * k + 5))
  | .D_0_odd k (w + 2) => some (.D_0_even (k + 1) w)
  | .D_0_even _ 0 => none
  | .D_0_even k 1 => some (.P_2 k 2)
  | .D_0_even k 2 => some (.P_2 k 4)
  | .D_0_even k 3 => some (.P_2 k 6)
  | .D_0_even k (w + 4) => some (.D_succ_odd k 2 w)
  | .D_succ_odd 0 k 0 => some (.P_1 (2 * k + 4))
  | .D_succ_odd 0 k 1 => some (.P_1 (2 * k + 6))
  | .D_succ_odd (a + 1) k 0 => some (.P_2 a (2 * k + 4))
  | .D_succ_odd (a + 1) k 1 => some (.P_2 a (2 * k + 6))
  | .D_succ_odd 0 k (w + 2) => some (.D_0_odd (k + 2) w)
  | .D_succ_odd (a + 1) k (w + 2) => some (.D_succ_odd a (k + 2) w)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | D (a w : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .D 0 1
def toState : HighLevelState → State
  | .D 0 w => .D_0_odd 0 w
  | .D (a + 1) w => .D_succ_odd a 0 w
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalK2 (a w : ℕ) : Option HighLevelState :=
  let m := w / 2
  if a > m then some (.D (a - m - 1) (2 * w + 7))
  else if a = m then some (.D 0 (2 * w + 6))
  else if w = 2 * a + 2 then none
  else if w ≤ 2 * a + 5 then some (.D (2 * a + 4) (2 * w - 4 * a - 5))
  else evalK2 (2 * a + 4) (w - 2 * a - 6)
termination_by w
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .D a w =>
    let m := w / 2
    if a > m then some (.D (a - m - 1) (2 * w + 3))
    else if a = m then some (.D 0 (2 * w + 2))
    else if w = 2 * a + 2 then none
    else if w ≤ 2 * a + 5 then some (.D (2 * a + 2) (2 * w - 4 * a - 5))
    else evalK2 (2 * a + 2) (w - 2 * a - 6)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE
namespace M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P1 : TapePattern (Fin 2) (Fin 6) :=
  { left  := .rep [1] 0 .default
    head  := some A
    right := .rep [1] 1 .default }
/-- Hub Pattern 2: `P2(k, m, c) := 0^∞ (10)^(k+1) (11)^m A> 1^c 0^∞` (`k, m, c ∈ ℕ`). -/
def pat_P2 : TapePattern (Fin 2) (Fin 6) :=
  { left  := .rep [1, 1] 1 (.sym 0 (.sym 1 (.rep [0, 1] 0 .default)))
    head  := some A
    right := .rep [1] 2 .default }
/-- The closed 2-hub pattern set `ps`. -/
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P1, .true), (pat_P2, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State
  | P_1 (a c : Nat)
  | P_2 (k m c : Nat)
def start : State := .P_1 2 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P_1 a c => evalTapePattern pat_P1 (fun i => if i = 0 then a else if i = 1 then c else 0)
  | .P_2 k m c => evalTapePattern pat_P2
      (fun i => if i = 0 then k else if i = 1 then m else if i = 2 then c else 0)
def next : State → Option State
  | .P_1 a 0 => some (.P_1 2 (a + 1))
  | .P_1 a 1 => some (.P_1 (a + 2) 0)
  | .P_1 a (c + 2) =>
    if a % 2 = 0 then some (.P_1 (a + 3) c)
    else
      Nat.casesOn c none fun c =>
      Nat.casesOn c (some (.P_2 (a / 2) 1 0)) fun d =>
      some (.P_2 (a / 2) 2 d)
  | .P_2 k m 1 => some (.P_2 k (m + 1) 0)
  | .P_2 0 m 0 => some (.P_1 0 (2 * m + 3))
  | .P_2 (k + 1) m 0 => some (.P_2 k 0 (2 * m + 3))
  | .P_2 0 m (d + 2) => some (.P_1 (2 * m + 4) d)
  | .P_2 (k + 1) m (d + 2) => some (.P_2 k (m + 2) d)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $P_1(a, c) := 0^\infty\,1^a\,\mathrm{A}{>}\,1^c\,0^\infty$. -/
  | P_1 (a c : ℕ)
def highLevelStart : HighLevelState := .P_1 2 1
def toState : HighLevelState → State
  | .P_1 a c => .P_1 a c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalP2 (k c : ℕ) : HighLevelState :=
  if 2 * k ≤ c then
    if c ≤ 2 * k + 1 then .P_1 0 (2 * c + 3) else .P_1 (4 * k + 4) (c - 2 * k - 2)
  else evalP2 (k - c / 2 - 1) (2 * c + 3)
termination_by k
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .P_1 a 0 => some (.P_1 2 (a + 1))
  | .P_1 a 1 => some (.P_1 (a + 2) 0)
  | .P_1 a (c + 2) =>
    if a % 2 = 0 then some (.P_1 (a + 3) c)
    else if c = 0 then none
    else if c = 1 then some (evalP2 (a / 2) 1)
    else some (evalP2 (a / 2 + 1) c)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE
namespace M_1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [({ left := .default
      head := some SixState.C
      right := .sym 0 (.rep [1] 0 .default) }, .ge_const 0 1),
   ({ left := .sym 1 (.rep [0, 1] 0 .default)
      head := some SixState.C
      right := .sym 0 (.rep [1] 1 .default) }, .ge_const 1 1)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | P_1 (c : ℕ)
  | P_2 (a c : ℕ)
  | D_1_0_odd (k w : ℕ)
  | D_1_0_even (k w : ℕ)
  | D_1_succ_odd (a k w : ℕ)
def start : State := .P_1 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P_1 c =>
    Cfg.headRight SixState.C default
      (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ (c + 1)) default))
  | .P_2 a c =>
    Cfg.headRight SixState.C
      (ListBlank.append [1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ a) default))
      (ListBlank.append [0] (ListBlank.append (([1] : List (Fin 2)) ^ (c + 1)) default))
  | .D_1_0_odd k w =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k + 1))
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ 0) default))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ w) default))
  | .D_1_0_even k w =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k + 2))
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ 0) default))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ w) default))
  | .D_1_succ_odd a k w =>
    Cfg.headRight SixState.D
      (ListBlank.append (([1] : List (Fin 2)) ^ (2 * k + 1))
        (ListBlank.append (([0, 1] : List (Fin 2)) ^ (a + 1)) default))
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ w) default))
def next : State → Option State
  | .P_1 0 => some (.P_1 3)
  | .P_1 (w + 1) => some (.D_1_0_even 0 w)
  | .P_2 0 0 => some (.P_1 4)
  | .P_2 (a + 1) 0 => some (.P_2 a 4)
  | .P_2 0 (w + 1) => some (.D_1_0_odd 1 w)
  | .P_2 (a + 1) (w + 1) => some (.D_1_succ_odd a 1 w)
  | .D_1_0_odd k 0 => some (.P_1 (2 * k + 3))
  | .D_1_0_odd k 1 => some (.P_1 (2 * k + 5))
  | .D_1_0_odd k (w + 2) => some (.D_1_0_even (k + 1) w)
  | .D_1_0_even _ 0 => none
  | .D_1_0_even k 1 => some (.P_2 k 2)
  | .D_1_0_even k 2 => some (.P_2 k 4)
  | .D_1_0_even k 3 => some (.P_2 k 6)
  | .D_1_0_even k (w + 4) => some (.D_1_succ_odd k 2 w)
  | .D_1_succ_odd 0 k 0 => some (.P_1 (2 * k + 4))
  | .D_1_succ_odd 0 k 1 => some (.P_1 (2 * k + 6))
  | .D_1_succ_odd (a + 1) k 0 => some (.P_2 a (2 * k + 4))
  | .D_1_succ_odd (a + 1) k 1 => some (.P_2 a (2 * k + 6))
  | .D_1_succ_odd 0 k (w + 2) => some (.D_1_0_odd (k + 2) w)
  | .D_1_succ_odd (a + 1) k (w + 2) => some (.D_1_succ_odd a (k + 2) w)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | D (p : Bool) (a w : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .D false 0 3
def toState : HighLevelState → State
  | .D p 0 w => .D_1_0_odd (if p then 2 else 1) w
  | .D p (a + 1) w => .D_1_succ_odd a (if p then 2 else 1) w
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def drainJ1 (a w : ℕ) : Option HighLevelState :=
  let m := w / 2
  if a ≥ m + 2 then some (.D false (a - m - 2) (2 * w + 7))
  else if a = m + 1 then some (.D true 1 (2 * w + 3))
  else if a = m then some (.D true 1 (2 * w + 2))
  else if w = 2 * a + 2 then none
  else if w ≤ 2 * a + 5 then some (.D false (2 * a + 3) (2 * w - 4 * a - 5))
  else drainJ1 (2 * a + 4) (w - 2 * a - 6)
termination_by w
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .D false a w =>
    let m := w / 2
    if a ≥ m + 2 then some (.D false (a - m - 2) (2 * w + 5))
    else if a = m + 1 then some (.D true 1 (2 * w + 1))
    else if a = m then some (.D true 1 (2 * w))
    else if w = 2 * a + 2 then none
    else if w ≤ 2 * a + 5 then some (.D false (2 * a + 2) (2 * w - 4 * a - 5))
    else drainJ1 (2 * a + 3) (w - 2 * a - 6)
  | .D true a w => drainJ1 a w
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_HHH0RE
namespace M_1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_HHH0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def drainB (b w : ℕ) : Option (ℕ × ℕ) :=
  if b % 2 = 0 then
    if b = 0 then some (w + 1, 0)
    else some (5 * (b / 2 - 1) + w + 6, 0)
  else if b = 1 then some (w + 1, 0)
  else if b = 3 then some (w + 1, 1)
  else if b = 5 then none
  else
    let m := b / 2 - 3
    let q := m / 3
    if m % 3 = 0 then some (6 * q + w + 7, 0)
    else if m % 3 = 1 then some (5 * q + w + 6, q + 2)
    else drainB q (5 * q + w + 12)
termination_by b
def pat_C : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1, 0, 1, 0, 1] 0 .default
    head := some C
    right := .sym 0 (.sym 1 (.sym 0 (.rep [1] 1 (.sym 0 (.rep [1] 2 .default))))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C, .true)]
def cfg_C (k a b : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight C
    (ListBlank.append (([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) default)
    (ListBlank.append [0, 1, 0]
      (ListBlank.append (([1] : List (Fin 2)) ^ a)
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ b) default))))
inductive State where
  /-- $C(k, a, b) := 0^\infty\,(10101)^k\,\mathrm{C}{>}\,0\,1\,0\,1^a\,0\,1^b\,0^\infty$. -/
  | C (k a b : ℕ)
def start : State := .C 0 2 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C k a b => cfg_C k a b
def next : State → Option State
  | .C k a b =>
    if a % 2 = 0 then
      if a = 0 then none
      else if a = 2 then
        if b % 2 = 0 then
          if b = 0 then some (.C 0 (5 * k + 6) 0)
          else if b = 2 then some (.C 0 (5 * k + 6) 1)
          else some (.C (k + 1) (b - 3) 1)
        else some (.C (k + 1) (b + 1) 0)
      else
        match drainB b (a - 3) with
        | some (a', b') => some (.C (k + 1) a' b')
        | none => none
    else if a = 1 then
      if b = 0 then none
      else if b = 1 then none
      else
        match drainB (b - 2) (5 * k + 7) with
        | some (a', b') => some (.C 0 a' b')
        | none => none
    else if a = 3 then some (.C 0 (5 * k + b + 6) 0)
    else if a = 5 then some (.C 0 (5 * k + 6) (b + 1))
    else some (.C (k + 1) (a - 6) (b + 1))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_HHH0RC
namespace M_1RB1RE_1LC0RA_0RD1LB_HHH1RC_1LF1RE_0LB0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.rep [0, 1] 0 .default)
    head := some A
    right := .rep [0, 1] 1 (.rep [1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true)]
inductive State where
  /-- $A(a, b, c) := 0^\infty\,(10)^a\,0\,\mathrm{A}{>}\,(01)^b\,1^c\,0^\infty$. -/
  | A (a b c : ℕ)
def start : State := .A 0 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A a b c =>
    Cfg.headRight SixState.A
      (ListBlank.append [0] (ListBlank.append (([0, 1] : List (Fin 2)) ^ a) default))
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ b)
        (ListBlank.append (([1] : List (Fin 2)) ^ c) default))
def next : State → Option State
  | .A a b 0 => some (.A a 0 (2 * b + 2))
  | .A 0 _ 1 => none
  | .A 0 b (d + 2) => some (.A (b + 2) 0 (d + 1))
  | .A (a + 1) b (d + 1) => some (.A a (b + 2) d)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RE_1LC0RA_0RD1LB_HHH1RC_1LF1RE_0LB0LE
namespace M_1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_HHH0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_C1 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 .default)
    head := some C
    right := .default }
def pat_D : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 0 (.sym 1 (.rep [0, 1] 0 (.rep [1] 1 .default)))
    head := some D
    right := .sym 0 (.sym 1 (.rep [0, 1] 2 .default)) }
def pat_C2 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1] 0 .default)
    head := some C
    right := .sym 1 (.sym 1 (.sym 0 (.sym 1 (.rep [0, 1] 1 .default)))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_C1, .true), (pat_D, .true), (pat_C2, .true)]
def cfg_C1 (a : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight C
    (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ a) default))
    default
def cfg_D (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight D
    (ListBlank.append [0, 1]
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ a)
        (ListBlank.append (([1] : List (Fin 2)) ^ b) default)))
    (ListBlank.append [0, 1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ c) default))
def cfg_C2 (a b : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight C
    (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ a) default))
    (ListBlank.append [1, 1, 0, 1] (ListBlank.append (([0, 1] : List (Fin 2)) ^ b) default))
inductive State where
  /-- $C_1(a) := 0^\infty\,1^{a+1}\,\mathrm{C}{>}\,0^\infty$. -/
  | C1 (a : ℕ)
  /-- $D(a, b, c) := 0^\infty\,1^b\,(10)^{a+1}\,\mathrm{D}{>}\,(01)^{c+1}\,0^\infty$. -/
  | D (a b c : ℕ)
  /-- $C_2(a, b) := 0^\infty\,1^{a+1}\,\mathrm{C}{>}\,1101\,(01)^b\,0^\infty$. -/
  | C2 (a b : ℕ)
def start : State := .C1 3
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C1 a => cfg_C1 a
  | .D a b c => cfg_D a b c
  | .C2 a b => cfg_C2 a b
def next : State → Option State
  | .C1 0 => none
  | .C1 1 => some (.C2 1 0)
  | .C1 (a + 2) => some (.D 0 a 1)
  | .C2 0 b => some (.C1 (2 * b + 7))
  | .C2 1 b => some (.C1 (2 * b + 9))
  | .C2 (a + 2) b => some (.C2 a (b + 2))
  | .D a 0 0 => some (.C2 (2 * a + 1) 1)
  | .D a 1 0 => some (.C2 (2 * a + 3) 0)
  | .D a 2 0 => some (.C2 (2 * a + 5) 0)
  | .D _ 3 0 => none
  | .D _ 4 0 => none
  | .D a 5 0 => some (.C2 1 (a + 3))
  | .D a (b + 6) 0 => some (.D 0 b (a + 4))
  | .D a 0 (c + 1) => some (.C2 (2 * a + 3) c)
  | .D a 1 (c + 1) => some (.D (a + 1) 0 c)
  | .D a (b + 2) (c + 1) => some (.D (a + 2) b c)
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C (a : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 3
def toState : HighLevelState → State
  | .C a => .C1 a
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def evalD0 (b c : ℕ) : Option HighLevelState :=
  let k := min (b / 2) c
  let a1 := 2 * k
  let b1 := b - 2 * k
  let c1 := c - k
  if c1 > 0 then
    if b1 = 0 then some (.C (4 * a1 + 2 * c1 + 11))
    else if c1 = 1 then some (.C (4 * a1 + 15))
    else some (.C (4 * a1 + 2 * c1 + 13))
  else if b1 = 0 then some (.C (4 * a1 + 11))
  else if b1 = 1 then some (.C (4 * a1 + 13))
  else if b1 = 2 then some (.C (4 * a1 + 17))
  else if b1 = 3 ∨ b1 = 4 then none
  else if b1 = 5 then some (.C (2 * a1 + 15))
  else evalD0 (b1 - 6) (a1 + 4)
termination_by b
decreasing_by omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .C 0 => none
  | .C 1 => some (.C 9)
  | .C (a + 2) => evalD0 a 1
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_HHH0LE
namespace M_1RB1RE_1LC1LD_HHH1LA_1LB1LE_0RF0RA_1LD1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [0, 1] 1 (.sym 0 (.sym 1 (.rep [1] 0 .default)))
    head := some A
    right := .default }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true)]
inductive State where
  /-- $A(m, n) := 0^\infty\,1^{m+1}\,(01)^n\,0\,\mathrm{A}{>}\,0^\infty$. -/
  | A (m n : ℕ)
def start : State := .A 0 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A m n =>
    Cfg.headRight SixState.A
      (ListBlank.append (([0, 1] : List (Fin 2)) ^ n)
        (ListBlank.append [0]
          (ListBlank.append (([1] : List (Fin 2)) ^ (m + 1)) default)))
      default
def next : State → Option State
  | .A 0 n =>
    if n % 2 = 0 then none
    else some (.A (6 * (n / 2) + 6) 1)
  | .A 1 _ => none
  | .A 2 n =>
    if n % 2 = 0 then some (.A (6 * (n / 2) + 5) 1)
    else some (.A (6 * (n / 2) + 9) 1)
  | .A 3 n =>
    if n % 2 = 0 then some (.A 0 (3 * (n / 2) + 3))
    else some (.A 0 (3 * (n / 2) + 5))
  | .A (m + 4) n =>
    if n % 2 = 0 then some (.A m (3 * (n / 2) + 4))
    else some (.A m (3 * (n / 2) + 6))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RE_1LC1LD_HHH1LA_1LB1LE_0RF0RA_1LD1RF
namespace M_1RB1RF_0LC0RF_1RD1LC_HHH0LE_0RC1LF_1RA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some A
    right := .sym 1 (.rep [1] 1 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true)]
inductive State where
  /-- $A(a, b) := 0^\infty\,1^a\,\mathrm{A}{>}\,1^{b+1}\,0^\infty$. -/
  | A (a b : ℕ)
def start : State := .A 1 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .A a b =>
    Cfg.headRight SixState.A
      (ListBlank.append (([1] : List (Fin 2)) ^ a) default)
      (ListBlank.append [1] (ListBlank.append (([1] : List (Fin 2)) ^ b) default))
def next : State → Option State
  | .A a b =>
    let k := a / 2
    if a % 2 = 0 then
      match b with
      | 0 => some (.A 3 (2 * k + 1))
      | 1 => some (.A (2 * k + 1) 0)
      | c + 2 => some (.A (2 * k + 3) c)
    else if b ≤ 2 * k then
      if b % 2 = 0 then
        some (.A (4 * (b / 2) + 3) (2 * (k - b / 2) + 2))
      else
        some (.A (4 * (b / 2) + 7) (2 * (k - b / 2 - 1)))
    else if b = 2 * k + 1 then
      some (.A (4 * k + 1) 0)
    else if b = 2 * k + 2 then
      some (.A (4 * k + 7) 0)
    else if b = 2 * k + 3 then
      none
    else if b = 2 * k + 4 then
      some (.A (4 * k + 5) 0)
    else
      some (.A (4 * k + 7) (b - 2 * k - 5))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RF_0LC0RF_1RD1LC_HHH0LE_0RC1LF_1RA0LE
namespace M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_64 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.sym 1 (.sym 1 (.rep [1, 1] 0 (.sym 1 (.sym 0 (.rep [1, 0] 1 (.sym 1
            .default)))))))
    head := some A
    right := .sym 1 (.rep [1] 2 .default) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_64, VarCond.true)]
inductive State where
  /-- $E(a, b, c) := 0^\infty\,1\,(01)^{b+1}\,(11)^a\,111\,\mathrm{A}{>}\,1^{c+1}\,0^\infty$. -/
  | E (a b c : ℕ)
def start : State := .E 0 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E a b c =>
    Cfg.headRight A
      (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
        (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
          (ListBlank.cons 1 (ListBlank.cons 0
            (ListBlank.append (([1, 0] : List (Fin 2)) ^ b)
              (ListBlank.cons 1 default))))))))
      (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ c) default))
def next : State → Option State
  | .E a 0 0 => some (.E 0 0 (2 * a + 5))
  | .E a 0 1 => some (.E 0 0 (2 * a + 3))
  | .E a 0 2 => some (.E 0 0 (2 * a + 9))
  | .E a 0 3 => some (.E 0 0 (2 * a + 7))
  | .E a 0 4 => some (.E 0 0 (2 * a + 12))
  | .E a 0 5 => some (.E 0 0 (2 * a + 10))
  | .E _ 0 6 => none
  | .E a 0 (c + 7) => some (.E 0 (a + 4) (c + 1))
  | .E a 1 0 => some (.E 0 2 (2 * a + 3))
  | .E a 1 1 => some (.E 0 2 (2 * a + 1))
  | .E a (b + 1) (c + 2) => some (.E (a + 2) b c)
  | .E a (b + 2) 0 => some (.E 0 b (2 * a + 7))
  | .E a (b + 2) 1 => some (.E 0 b (2 * a + 5))
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD
namespace M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P1 : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [0, 1] 0 (.rep [1, 0] 1 (.sym 1 .default))
    head := some C
    right := .rep [0, 1] 2 (.sym 1 (.sym 1 (.sym 1 .default))) }
def pat_P2 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [0, 1] 0 (.rep [1, 0] 1 (.sym 1 (.sym 1 .default))))
    head := some D
    right := .rep [1, 0] 2 (.sym 1 (.sym 1 (.sym 1 (.sym 1 .default)))) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P1, .true), (pat_P2, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | P_1 (a b c : ℕ)
  | P_2 (a b c : ℕ)
  deriving DecidableEq, Repr
def start : State := .P_1 1 0 0
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P_1 a b c => evalTapePattern pat_P1
      (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else 0)
  | .P_2 a b c => evalTapePattern pat_P2
      (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else 0)
def next : State → Option State
  | .P_1 0 _ 0 => none
  | .P_1 (a + 1) b 0 => some (.P_2 2 (b + 1) a)
  | .P_1 a 0 1 => some (.P_2 2 0 (a + 1))
  | .P_1 a 0 (c + 2) => some (.P_1 (a + 4) 0 c)
  | .P_1 a (b + 1) (c + 1) => some (.P_1 (a + 2) b c)
  | .P_2 a b 0 => some (.P_1 1 (b + 2) (a + 1))
  | .P_2 a 0 1 => some (.P_2 2 0 (a + 4))
  | .P_2 _ 0 2 => none
  | .P_2 a 0 (c + 3) => some (.P_2 2 (a + 2) c)
  | .P_2 a (b + 1) (c + 1) => some (.P_2 (a + 2) b c)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $P(b, c) := 0^\infty\,11\,(01)^b\,10101\,\mathrm{D}{>}\,(10)^c\,1111\,0^\infty$. -/
  | P (b c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .P 1 0
def toState : HighLevelState → State
  | .P b c => .P_2 2 b c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .P b c =>
    if c ≥ b + 3 then some (.P (2 * b + 4) (c - b - 3))
    else if c = b + 2 then none
    else if c = b + 1 then some (.P 0 (2 * b + 6))
    else if 3 * c + 1 ≤ b then some (.P (b - 3 * c) (4 * c + 6))
    else if (b - c) % 2 = 1 then some (.P 1 (4 * c + 6))
    else some (.P 0 (4 * c + 6))
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB
namespace M_1RBHHH_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def pat_P1 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1, 0] 0 (.rep [1] 1 .default))
    head := some C
    right := .rep [0, 1] 2 (.sym 1 (.rep [0, 1] 3 (.sym 1 .default))) }
def pat_P2 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1, 0] 0 (.rep [1] 1 .default))
    head := some C
    right := .rep [0, 1] 2 (.sym 1 .default) }
def pat_P3 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1, 0] 0 (.rep [1] 1 .default))
    head := some C
    right := .rep [0, 1] 2 .default }
def pat_P4 : TapePattern (Fin 2) (Fin 6) :=
  { left := .sym 1 (.rep [1, 0] 0 (.rep [1] 1 .default))
    head := some C
    right := .rep [0, 1] 2 (.sym 1 (.rep [0, 1] 3 .default)) }
def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_P1, .true), (pat_P2, .true), (pat_P3, .true), (pat_P4, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
inductive State where
  | P_1 (a b c d : ℕ)
  | P_2 (a b c : ℕ)
  | P_3 (a b c : ℕ)
  | P_4 (a b c d : ℕ)
  deriving DecidableEq, Repr
def start : State := .P_2 0 0 2
def encode : State → Cfg (Fin 2) (Fin 6)
  | .P_1 a b c d => evalTapePattern pat_P1 fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else 0
  | .P_2 a b c => evalTapePattern pat_P2 fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else 0
  | .P_3 a b c => evalTapePattern pat_P3 fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else 0
  | .P_4 a b c d => evalTapePattern pat_P4 fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else 0
def next : State → Option State
  | .P_1 0 b c 0 =>
    if b % 2 = 0 then some (.P_2 0 0 (b / 2 + c + 2))
    else some (.P_1 (b / 2 + c) 4 1 2)
  | .P_1 1 0 c 0 => some (.P_1 c 4 1 2)
  | .P_1 1 1 c 0 => some (.P_1 0 0 1 (c + 2))
  | .P_1 1 2 c 0 => some (.P_2 0 2 (c + 3))
  | .P_1 1 (_ + 3) _ 0 => none
  | .P_1 (a + 2) b c 0 => some (.P_1 a b 1 (c + 2))
  | .P_1 0 0 0 (_ + 1) => none
  | .P_1 0 0 (c + 1) (d + 1) => some (.P_4 c 4 1 (d + 2))
  | .P_1 0 (b' + 1) c (d + 1) =>
    if (b' + 1) % 2 = 0 then some (.P_4 (b' / 2 + c) 4 1 (d + 2))
    else some (.P_1 0 0 (b' / 2 + c + 2) d)
  | .P_1 (a + 1) b c (d + 1) => some (.P_1 a b (c + 2) d)
  | .P_2 0 0 0 => none
  | .P_2 0 0 (c + 1) => some (.P_1 c 4 1 1)
  | .P_2 0 (b' + 1) c =>
    if (b' + 1) % 2 = 0 then some (.P_1 (b' / 2 + c) 4 1 1)
    else some (.P_3 0 0 (b' / 2 + c + 2))
  | .P_2 (a + 1) b c => some (.P_3 a b (c + 2))
  | .P_3 0 0 0 => none
  | .P_3 0 0 (c + 1) => some (.P_1 c 4 1 2)
  | .P_3 0 (b' + 1) c =>
    if (b' + 1) % 2 = 0 then some (.P_1 (b' / 2 + c) 4 1 2)
    else some (.P_2 0 0 (b' / 2 + c + 2))
  | .P_3 (a + 1) b c => some (.P_2 a b (c + 2))
  | .P_4 0 0 0 0 => none
  | .P_4 0 0 (c + 1) 0 => some (.P_1 c 4 1 1)
  | .P_4 0 (b' + 1) c 0 =>
    if (b' + 1) % 2 = 0 then some (.P_1 (b' / 2 + c) 4 1 1)
    else some (.P_3 0 0 (b' / 2 + c + 2))
  | .P_4 (a + 1) b c 0 => some (.P_3 a b (c + 2))
  | .P_4 0 0 0 (_ + 1) => none
  | .P_4 0 0 (c + 1) (d + 1) => some (.P_1 c 4 1 (d + 2))
  | .P_4 0 (b' + 1) c (d + 1) =>
    if (b' + 1) % 2 = 0 then some (.P_1 (b' / 2 + c) 4 1 (d + 2))
    else some (.P_4 0 0 (b' / 2 + c + 2) d)
  | .P_4 (a + 1) b c (d + 1) => some (.P_4 a b (c + 2) d)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  /-- $P(a, d) := 0^\infty\,1111\,(01)^a\,1\,\mathrm{C}{>}\,011\,(01)^d\,1\,0^\infty$. -/
  | P (a d : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .P 1 1
def toState : HighLevelState → State
  | .P a d => .P_1 a 4 1 d
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def highLevelNext : HighLevelState → Option HighLevelState
  | .P a d =>
    if a ≥ d + 2 then some (.P (a - d - 2) (2 * d + 3))
    else if a = d + 1 then none
    else if a = d then some (.P (2 * a + 4) 1)
    else if 3 * a + 1 ≤ d then some (.P (4 * a + 6) (d - 3 * a))
    else if (d - a) % 2 = 0 then some (.P (4 * a + 6) 2)
    else some (.P (4 * a + 6) 1)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RBHHH_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD
namespace M_1RB0LB0RC_2LC2LA1RA_1RA1LCHHH
def machine : ConjectureMachines.Machine 3 3 := load_rle_machine% "1RB0LB0RC_2LC2LA1RA_1RA1LC---"
abbrev target : Machine (Fin 3) (Fin 3) := machine.toBB
inductive State where
  | A (a c : ℕ)
  deriving DecidableEq, Repr
def start : State := .A 1 1
def encode : State → Cfg (Fin 3) (Fin 3)
  | .A a c =>
    Cfg.headRight ThreeState.A
      (ListBlank.append (([1, 0] : List (Fin 3)) ^ c) default)
      (ListBlank.append (([1] : List (Fin 3)) ^ a) (ListBlank.cons 2 default))
def next : State → Option State
  | .A a c =>
    if a ≤ c then
      if a % 2 = 0 then
        if c % 2 = 0 then none
        else some (.A 1 (a / 2 + c + 2))
      else if c % 2 = 0 then
        some (.A (3 * a) (c - a + 4))
      else
        some (.A (3 * a + 2) (c - a + 1))
    else if c % 4 = 0 ∨ c % 4 = 2 then
      some (.A (a - c - 1) (3 * (c / 2) + 2))
    else if c % 4 = 1 then
      if a = c + 1 then none
      else some (.A (a - c - 2) (3 * (c / 2) + 5))
    else if a = c + 1 then
      none
    else if a = c + 2 then
      some (.A (3 * c + 8) 1)
    else if a = c + 3 then
      none
    else
      some (.A (a - c - 4) (3 * (c / 2) + 8))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
def pat_A : TapePattern (Fin 3) (Fin 3) :=
  { left := .rep [1, 0] 1 .default
    head := some ThreeState.A
    right := .rep [1] 0 (.sym 2 .default) }
def ps : TapePatternSet (Fin 3) (Fin 3) :=
  [(pat_A, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end M_1RB0LB0RC_2LC2LA1RA_1RA1LCHHH
namespace M_1RB1LB2LC_1LA2RB1RB_HHH0LA2LA
def machine : ConjectureMachines.Machine 3 3 := load_rle_machine% "1RB1LB2LC_1LA2RB1RB_---0LA2LA"
abbrev target : Machine (Fin 3) (Fin 3) := machine.toBB
inductive State where
  | W (w : List Bool)
  deriving DecidableEq, Repr
inductive Carry where
  | ca
  | cb
  | cc
  | cd
  | ce
  | cf
  deriving DecidableEq, Repr
def pass : Carry → List Bool → Option (List Bool)
  | .ca, [] => some [true]
  | .ca, false :: zs => List.cons true <$> pass .cc zs
  | .ca, true :: zs => List.cons false <$> pass .cb zs
  | .cb, [] => some [false, true]
  | .cb, false :: zs => some (true :: zs)
  | .cb, true :: zs => some (false :: zs)
  | .cc, [] => none
  | .cc, false :: zs => List.cons true <$> pass .ca zs
  | .cc, true :: zs => List.cons false <$> pass .cd zs
  | .cd, [] => some [false, false, true]
  | .cd, false :: zs => List.cons false <$> pass .ce zs
  | .cd, true :: zs => List.cons true <$> pass .cf zs
  | .ce, [] => none
  | .ce, false :: zs => List.cons false <$> pass .ca zs
  | .ce, true :: zs => List.cons true <$> pass .cd zs
  | .cf, [] => some [true, false, false, true]
  | .cf, false :: zs => List.cons false <$> pass .cd zs
  | .cf, true :: zs => List.cons true <$> pass .ca zs
def start : State := .W [true]
def encode : State → Cfg (Fin 3) (Fin 3)
  | .W w =>
      Cfg.headRight ThreeState.B
        (ListBlank.append (w.map fun b => if b then 1 else 2) default) default
def next : State → Option State
  | .W w => (fun w' => .W (false :: w')) <$> pass .ca w
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
def pat_W : StackPattern (Fin 3) (Fin 3) :=
  { left := [.word [[2], [1]] 0]
    head := some ThreeState.B
    right := [] }
def ps : StackPatternSet (Fin 3) (Fin 3) :=
  [(pat_W, .true)]
theorem is_closed_stack_pattern_set : IsClosedStackPatternSet target ps := by sorry
theorem has_stacked_collatz_reduction : HasStackedCollatzReduction target := by sorry
end M_1RB1LB2LC_1LA2RB1RB_HHH0LA2LA

namespace WilyCoyote

inductive State where
  | W (w : List Bool)
  deriving DecidableEq, Repr

inductive WilyMode where
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq, Repr

def wilyPass : WilyMode → List Bool → Option (List Bool)
  | .s0, [] => some [false]
  | .s0, false :: xs => List.cons true <$> wilyPass .s1 xs
  | .s0, true :: xs => List.cons false <$> wilyPass .s2 xs
  | .s1, [] => none
  | .s1, false :: xs => List.cons true <$> wilyPass .s3 xs
  | .s1, true :: xs => List.cons false <$> wilyPass .s0 xs
  | .s2, [] => some [true, true, false, false]
  | .s2, false :: xs => List.cons false <$> wilyPass .s2 xs
  | .s2, true :: xs => List.cons true <$> wilyPass .s1 xs
  | .s3, [] => some [false, false]
  | .s3, b :: xs => some ((!b) :: xs)

def start : State := .W [false, false]

def encode : State → Cfg (Fin 3) (Fin 3)
  | .W w =>
      Cfg.headRight ThreeState.A default
        (ListBlank.cons 0 (ListBlank.append (w.map fun b => if b then 1 else 2) default))

def next : State → Option State
  | .W w => (fun w' => .W (false :: w')) <$> wilyPass .s0 w

def pat_W : StackPattern (Fin 3) (Fin 3) :=
  { left := []
    head := some ThreeState.A
    right := [.sym 0, .word [[2], [1]] 0] }

def ps : StackPatternSet (Fin 3) (Fin 3) :=
  [(pat_W, .true)]

end WilyCoyote

namespace M_1RB2LA1LA_2LA0RA2RC_HHH0LC2RA
def machine : ConjectureMachines.Machine 3 3 := load_rle_machine% "1RB2LA1LA_2LA0RA2RC_---0LC2RA"
abbrev target : Machine (Fin 3) (Fin 3) := machine.toBB
abbrev State := WilyCoyote.State
abbrev WilyMode := WilyCoyote.WilyMode
abbrev wilyPass := WilyCoyote.wilyPass
abbrev start : State := WilyCoyote.start
abbrev encode : State → Cfg (Fin 3) (Fin 3) := WilyCoyote.encode
abbrev next : State → Option State := WilyCoyote.next
abbrev pat_W : StackPattern (Fin 3) (Fin 3) := WilyCoyote.pat_W
abbrev ps : StackPatternSet (Fin 3) (Fin 3) := WilyCoyote.ps
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
theorem is_closed_stack_pattern_set : IsClosedStackPatternSet target ps := by sorry
theorem has_stacked_collatz_reduction : HasStackedCollatzReduction target := by sorry
end M_1RB2LA1LA_2LA0RA2RC_HHH0LC2RA
namespace M_1RB2LA1LA_2LA0RA2RC_HHH1RB2RA
def machine : ConjectureMachines.Machine 3 3 := load_rle_machine% "1RB2LA1LA_2LA0RA2RC_---1RB2RA"
abbrev target : Machine (Fin 3) (Fin 3) := machine.toBB
abbrev State := WilyCoyote.State
abbrev WilyMode := WilyCoyote.WilyMode
abbrev wilyPass := WilyCoyote.wilyPass
abbrev start : State := WilyCoyote.start
abbrev encode : State → Cfg (Fin 3) (Fin 3) := WilyCoyote.encode
abbrev next : State → Option State := WilyCoyote.next
abbrev pat_W : StackPattern (Fin 3) (Fin 3) := WilyCoyote.pat_W
abbrev ps : StackPatternSet (Fin 3) (Fin 3) := WilyCoyote.ps
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
theorem is_closed_stack_pattern_set : IsClosedStackPatternSet target ps := by sorry
theorem has_stacked_collatz_reduction : HasStackedCollatzReduction target := by sorry
end M_1RB2LA1LA_2LA0RA2RC_HHH1RB2RA
namespace M_1RB2LC1RC_2LCHHH2RB_2LA0LB0RA
def machine : ConjectureMachines.Machine 3 3 := load_rle_machine% "1RB2LC1RC_2LC---2RB_2LA0LB0RA"
abbrev target : Machine (Fin 3) (Fin 3) := machine.toBB
inductive State where
  | A (a c : ℕ)
  deriving DecidableEq, Repr
def start : State := .A 0 1
def encode : State → Cfg (Fin 3) (Fin 3)
  | .A a c =>
    Cfg.headLeft ThreeState.C
      (ListBlank.append (([2] : List (Fin 3)) ^ a) (ListBlank.append [1] default))
      (ListBlank.append (([2, 0] : List (Fin 3)) ^ c) default)
def next : State → Option State
  | .A a c =>
    if a ≤ c then
      if a % 2 = 0 then
        if c % 2 = 0 then none
        else some (.A 1 (a / 2 + c + 2))
      else if c % 2 = 0 then
        some (.A (3 * a) (c - a + 4))
      else
        some (.A (3 * a + 2) (c - a + 1))
    else if c % 4 = 0 ∨ c % 4 = 2 then
      some (.A (a - c - 1) (3 * (c / 2) + 2))
    else if c % 4 = 1 then
      if a = c + 1 then none
      else some (.A (a - c - 2) (3 * (c / 2) + 5))
    else if a = c + 1 then
      none
    else if a = c + 2 then
      some (.A (3 * c + 8) 1)
    else if a = c + 3 then
      none
    else
      some (.A (a - c - 4) (3 * (c / 2) + 8))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
def pat_A0 : TapePattern (Fin 3) (Fin 3) :=
  { left := .default
    head := some ThreeState.C
    right := .sym 1 (.rep [2, 0] 1 .default) }
def pat_AS : TapePattern (Fin 3) (Fin 3) :=
  { left := .rep [2] 0 (.sym 1 .default)
    head := some ThreeState.C
    right := .sym 2 (.rep [2, 0] 1 .default) }
def ps : TapePatternSet (Fin 3) (Fin 3) :=
  [(pat_A0, .true), (pat_AS, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end M_1RB2LC1RC_2LCHHH2RB_2LA0LB0RA
namespace M_1RB2RA1LC_2LC1RB2RB_HHH2LA1LA
def machine : ConjectureMachines.Machine 3 3 := load_rle_machine% "1RB2RA1LC_2LC1RB2RB_---2LA1LA"
abbrev target : Machine (Fin 3) (Fin 3) := machine.toBB
inductive State where
  | A (a b c : ℕ)
  deriving DecidableEq, Repr
def start : State := .A 2 0 0
def encode : State → Cfg (Fin 3) (Fin 3)
  | .A a b c =>
      Cfg.headLeft ThreeState.A
        (ListBlank.append (([1] : List (Fin 3)) ^ (2 * b + 2))
          (ListBlank.append (([2, 1] : List (Fin 3)) ^ a) default))
        (ListBlank.append (([1] : List (Fin 3)) ^ (2 * (c + 2))) default)
def next : State → Option State
  | .A a b c =>
      let q := b / 6
      let r := b % 6
      if r = 0 then
        some (.A (a + 1) (8 * q + c) 1)
      else if r = 1 then
        match a with
        | 0 => none
        | a' + 1 => some (.A a' (8 * q + c + 4) 0)
      else if r = 2 then
        some (.A a (8 * q + c + 2) 3)
      else if r = 3 then
        some (.A (a + 1) (8 * q + c + 4) 0)
      else if r = 4 then
        some (.A a (8 * q + c + 6) 1)
      else
        some (.A a (8 * q + c + 8) 0)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
def pat_A : TapePattern (Fin 3) (Fin 3) :=
  { left := .sym 1 (.rep [1, 1] 1 (.rep [2, 1] 0 .default))
    head := some ThreeState.A
    right := .sym 1 (.sym 1 (.sym 1 (.sym 1 (.sym 1 (.rep [1, 1] 2 .default))))) }
def ps : TapePatternSet (Fin 3) (Fin 3) :=
  [(pat_A, .true)]
theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end M_1RB2RA1LC_2LC1RB2RB_HHH2LA1LA

namespace Stack
def encStack : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: s => ListBlank.append (([1] : List (Fin 2)) ^ (a + 1)) (ListBlank.cons 0 (encStack s))

def encStack2 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: s =>
    ListBlank.append (([1] : List (Fin 2)) ^ (a + 1))
      (ListBlank.cons 0 (ListBlank.cons 0 (encStack2 s)))

def encRun : List ℕ → ListBlank (Fin 2)
  | [] => default
  | k :: xs => ListBlank.append (([0] : List (Fin 2)) ^ k) (ListBlank.cons 1 (encRun xs))

def incRun : List ℕ → List ℕ
  | [] => []
  | k :: xs => (k + 1) :: xs

def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | a :: s => (a + 1) :: s

def bumpHeadBy : ℕ → List ℕ → List ℕ
  | 0, s => s
  | k + 1, s => bumpHeadBy k (bumpHead s)
end Stack

open Stack

namespace M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD
namespace M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH
namespace M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB

namespace M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive State where
  | C (a : ℕ) (L R : List ℕ)
  deriving DecidableEq, Repr
def transferD (a : ℕ) (L R : List ℕ) : State :=
  let p := R.foldl (fun p d => (d, p.1 :: p.2)) (a, L)
  .C p.1 p.2 [0]
def start : State := .C 0 [0] [1]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a L R => Cfg.headRight C (encStack (a :: L)) (ListBlank.cons 0 (encStack R))
def next : State → Option State
  | .C 0 [] _ => none
  | .C 0 (b :: L) R => some (transferD b L (bumpHead (bumpHead R)))
  | .C 1 [] R => some (.C 0 [] (0 :: R))
  | .C 1 (b :: L) R => some (.C (b + 1) L (0 :: R))
  | .C (a + 2) L R => some (.C a (bumpHead L) (bumpHead R))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C (a : ℕ) (L : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 3 [0]
def toState : HighLevelState → State
  | .C a L => .C a L [0]
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def transferHL (a : ℕ) (L R : List ℕ) : HighLevelState :=
  let p := R.foldl (fun p d => (d, p.1 :: p.2)) (a, L)
  .C p.1 p.2
def stepEpoch (a : ℕ) (L R : List ℕ) : Option HighLevelState :=
  let k := a / 2
  let R₁ := bumpHeadBy k R
  if L = [] then
    if a ≤ 1 then none
    else if a % 2 = 0 then some (transferHL (k - 1) [] (bumpHead (bumpHead R₁)))
    else stepEpoch k [] (0 :: R₁)
  else
    let b := L.headD 0
    let L' := L.tail
    if a % 2 = 0 then some (transferHL (b + k) L' (bumpHead (bumpHead R₁)))
    else stepEpoch (b + k + 1) L' (0 :: R₁)
termination_by (L.length, a)
decreasing_by
  all_goals simp_wf
  · omega
  · cases L with
    | nil => contradiction
    | cons _ _ =>
      apply Prod.Lex.left
      simp +zetaDelta only [List.length_cons]
      omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .C a L => stepEpoch a L [0]
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF

namespace M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive RightMode where
  | ar
  | br
  | cr
  deriving DecidableEq, Repr
inductive State where
  | E (L R : List ℕ)
  deriving DecidableEq, Repr
def sweepElem (stepRt : RightMode → List ℕ → State) :
    ℕ → RightMode → List ℕ → List ℕ → State
  | 0, .ar, L, Rt => .E L (incRun Rt)
  | 0, .br, L, _ => stepRt .ar (incRun L)
  | 0, .cr, L, _ => stepRt .br (0 :: L)
  | d + 1, .ar, L, Rt => sweepElem stepRt d .br (0 :: L) Rt
  | d + 1, .br, L, Rt => sweepElem stepRt d .cr (incRun L) Rt
  | 1, .cr, L, _ => stepRt .br (1 :: L)
  | d + 2, .cr, L, Rt => .E L ((d + 2) :: Rt)
def sweepRight : RightMode → List ℕ → List ℕ → State
  | .ar, L, [] => .E (1 :: L) []
  | .br, L, [] => .E (incRun L) []
  | .cr, L, [] => .E L []
  | m, L, d :: Rt => sweepElem (fun m' L' => sweepRight m' L' Rt) d m L Rt
def sweepFL : List ℕ → List ℕ → State
  | [], R => sweepRight .ar [] (2 :: R)
  | 0 :: Lt, R => sweepFL Lt (0 :: R)
  | 1 :: Lt, R => sweepRight .br (incRun Lt) (0 :: R)
  | 2 :: Lt, R => .E Lt (2 :: R)
  | (a + 3) :: Lt, R => sweepRight .ar (a :: Lt) (2 :: R)
def start : State := .E [1] []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E L R => Cfg.headLeft SixState.E (encRun L) (encRun R)
def next : State → Option State
  | .E [] R => some (sweepFL [] (0 :: R))
  | .E (0 :: _) _ => none
  | .E ((a + 1) :: Lt) R => some (sweepFL (a :: Lt) (0 :: R))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF

namespace M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def bump2 (s : List ℕ) : ℕ × List ℕ :=
  List.casesOn s (1, []) fun b xs => (b + 2, xs)
def d0Out : List ℕ → List ℕ
  | [] => [0]
  | [d] => [d + 1]
  | d :: r :: s => (r + d + 2) :: s
inductive State where
  | C (a : ℕ) (L R : List ℕ)
  deriving DecidableEq, Repr
def scanOnes (a : ℕ) (L : List ℕ) : List ℕ → Option State
  | [] => none
  | [0] =>
    let (b, L') := bump2 L
    some (.C b L' [a + 2, 0])
  | 0 :: r :: R =>
    let (b, L') := bump2 L
    some (.C b L' ((a + r + 3) :: d0Out R))
  | 1 :: R => scanOnes 0 (a :: L) R
  | (r + 2) :: R => some (.C (a + 2) L (r :: d0Out R))
def start : State := .C 1 [] [0, 0]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a L R => Cfg.headRight C (encStack2 (a :: L)) (ListBlank.cons 0 (encStack R))
def next : State → Option State
  | .C a L R => scanOnes a L R
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C (a : ℕ) (L R : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 1 [] [0, 0]
def toState : HighLevelState → State
  | .C a L R => .C a L R
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def d0Iter (k : ℕ) (R : List ℕ) : List ℕ :=
  if k = 0 then R else d0Iter (k - 1) (d0Out R)
termination_by k
decreasing_by omega
def scanEpoch (a : ℕ) (L R : List ℕ) : Option HighLevelState :=
  if R = [] then
    none
  else
    let r₀ := R.headD 0
    let R' := R.tail
    let k := r₀ / 2
    let Rk := d0Iter k R'
    let a₁ := a + 2 * k
    if r₀ % 2 = 0 then
      let p := bump2 L
      List.casesOn Rk (some (.C p.1 p.2 [a₁ + 2, 0])) fun r R'' =>
        some (.C p.1 p.2 ((a₁ + r + 3) :: d0Out R''))
    else if Rk.length - 1 < R'.length ∨
        (R'.length = 0 ∧ Rk.length ≤ 1 ∧ Rk.headD 0 < r₀) then
      scanEpoch 0 (a₁ :: L) Rk
    else
      none
termination_by (R.length - 1, R.headD 0)
decreasing_by
  simp_wf
  cases R with
  | nil => contradiction
  | cons head tail =>
    simp +zetaDelta only [Prod.lex_def, List.headD_eq_head?, List.head?_cons, Option.getD_some,
      List.tail_cons, List.length_cons] at *
    omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .C a L R => scanEpoch a L R
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB

namespace M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive State where
  | C (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ)
  | F (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def start : State := .F 1 0 [] 0 []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b L r R =>
      Cfg.headRight C (encStack ((a + 1) :: b :: L))
        (ListBlank.cons 0
          (ListBlank.append (([1] : List (Fin 2)) ^ r) (ListBlank.cons 0 (encStack R))))
  | .F a b L r R =>
      Cfg.headRight F (encStack (a :: b :: L))
        (ListBlank.cons 0
          (ListBlank.append (([1] : List (Fin 2)) ^ r) (ListBlank.cons 0 (encStack R))))
def next : State → Option State
  | .C 0 0 _ _ _ => none
  | .C 0 (b + 1) L r R =>
      if b % 2 = 0 then
        List.casesOn L (some (.F (b + 3) 0 [] r R))
          fun c L' => some (.F (b + 3) (c + 1) L' r R)
      else
        List.casesOn L (some (.C (2 * (b / 2)) 0 [] 0 ((r + 1) :: R)))
          fun c L' => some (.C (2 * (b / 2)) (c + 1) L' 0 ((r + 1) :: R))
  | .C (a + 1) b L r R => some (.F a b L 0 (r :: R))
  | .F a b L r R =>
      let a' := a + 2 * (r / 2)
      if r % 2 = 0 then
        match R with
        | [] => some (.C (a' + 2) b L 0 [])
        | 0 :: [] => some (.F 0 (b + 1) L a' [])
        | 0 :: e :: R' =>
            if a' % 2 = 0 then
              some (.F (a' + 3) (b + 1) L e R')
            else
              some (.C (2 * (a' / 2)) (b + 1) L 0 ((e + 1) :: R'))
        | (d + 1) :: R' => some (.F 0 (b + 1) L a' (d :: R'))
      else
        List.casesOn R (some (.C a' b L 0 [0]))
          fun e R' => some (.F 0 (a' + 1) (b :: L) e R')
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | F (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .F 1 0 [] 0 []
def toState : HighLevelState → State
  | .F a b L r R => .F a b L r R
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def exitC (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : Option HighLevelState :=
  List.rec
    (fun a b r R =>
      if a ≥ 1 then some (.F (a - 1) b [] 0 (r :: R))
      else if b = 0 then none
      else
        let b' := b - 1
        if b' % 2 = 0 then some (.F (b' + 3) 0 [] r R)
        else if b' = 1 then none
        else some (.F (2 * (b' / 2) - 1) 0 [] 0 (0 :: (r + 1) :: R)))
    (fun c L' ih a b r R =>
      if a ≥ 1 then some (.F (a - 1) b (c :: L') 0 (r :: R))
      else if b = 0 then none
      else
        let b' := b - 1
        if b' % 2 = 0 then some (.F (b' + 3) (c + 1) L' r R)
        else if b' = 1 then ih 0 (c + 1) 0 ((r + 1) :: R)
        else some (.F (2 * (b' / 2) - 1) (c + 1) L' 0 (0 :: (r + 1) :: R)))
    L a b r R
def highLevelNext : HighLevelState → Option HighLevelState
  | .F a b L r R =>
    let a' := a + 2 * (r / 2)
    if r % 2 = 0 then
      List.casesOn R (exitC (a' + 2) b L 0 []) fun d R' =>
        if d = 0 then
          List.casesOn R' (some (.F 0 (b + 1) L a' [])) fun e R'' =>
            if a' % 2 = 0 then
              some (.F (a' + 3) (b + 1) L e R'')
            else
              exitC (2 * (a' / 2)) (b + 1) L 0 ((e + 1) :: R'')
        else
          some (.F 0 (b + 1) L a' ((d - 1) :: R'))
    else
      List.casesOn R (exitC a' b L 0 [0]) fun e R' =>
        some (.F 0 (a' + 1) (b :: L) e R')
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA

namespace M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def encStack : List (ℕ × Bool) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: xs =>
    ListBlank.append (([0] : List (Fin 2)) ^ (a + 1))
      (ListBlank.append (if b then [1, 1] else [1]) (encStack xs))
def incHead : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | (a, b) :: xs => (a + 1, b) :: xs
inductive RetMode where
  | r01
  | r10
  | r11
  | r21
  deriving DecidableEq, Repr
def unwind01 : RetMode × List (ℕ × Bool) → RetMode × List (ℕ × Bool)
  | (.r01, R') => (.r01, (0, false) :: R')
  | (.r10, R') => (.r10, (0, false) :: R')
  | (.r11, R') => (.r10, (0, true) :: R')
  | (.r21, R') => (.r11, (0, false) :: incHead R')
def unwind111 : RetMode × List (ℕ × Bool) → RetMode × List (ℕ × Bool)
  | (.r01, R') => (.r01, (0, true) :: R')
  | (.r10, R') => (.r11, (0, false) :: R')
  | (.r11, R') => (.r11, (0, true) :: R')
  | (.r21, R') => (.r21, (0, true) :: R')
def unwind11 : RetMode × List (ℕ × Bool) → RetMode × List (ℕ × Bool)
  | (.r01, R') => (.r21, R')
  | (.r10, R') => (.r01, (0, false) :: R')
  | (.r11, R') => (.r01, (0, true) :: R')
  | (.r21, R') => (.r11, (0, true) :: R')
def bounceR : List (ℕ × Bool) → Option (RetMode × List (ℕ × Bool))
  | [] => some (.r11, [])
  | (0, false) :: R₁ => unwind01 <$> bounceR R₁
  | (0, true) :: R₁ => some (.r01, incHead R₁)
  | (1, false) :: R₁ => unwind111 <$> bounceR R₁
  | (1, true) :: R₁ => some (.r01, (0, false) :: R₁)
  | (2, false) :: R₁ => (fun p => unwind11 (unwind01 p)) <$> bounceR R₁
  | (2, true) :: R₁ => some (.r21, incHead R₁)
  | (3, _) :: _ => none
  | (d + 4, b) :: R₁ => some (.r11, (d + 1, b) :: R₁)
inductive State where
  | E (L R : List (ℕ × Bool))
  deriving DecidableEq, Repr
def closeRet : List (ℕ × Bool) → RetMode × List (ℕ × Bool) → State
  | L, (.r01, R') => .E L ((0, true) :: R')
  | [], (.r10, R') => .E [(0, false)] ((0, false) :: R')
  | (0, false) :: L₁, (.r10, R') => .E ((0, true) :: L₁) ((0, false) :: R')
  | (0, true) :: L₁, (.r10, R') => .E (incHead L₁) ((0, true) :: (0, false) :: R')
  | (a + 1, bL) :: L₁, (.r10, R') => .E ((0, false) :: (a, bL) :: L₁) ((0, false) :: R')
  | [], (.r11, R') => .E [(0, false)] ((0, true) :: R')
  | (0, false) :: L₁, (.r11, R') => .E ((0, true) :: L₁) ((0, true) :: R')
  | (0, true) :: L₁, (.r11, R') => .E (incHead L₁) ((0, true) :: (0, true) :: R')
  | (a + 1, bL) :: L₁, (.r11, R') => .E ((0, false) :: (a, bL) :: L₁) ((0, true) :: R')
  | [], (.r21, R') => .E [(0, true)] ((0, true) :: R')
  | (0, false) :: L₁, (.r21, R') => .E (incHead L₁) ((0, true) :: (0, true) :: R')
  | (0, true) :: L₁, (.r21, R') => .E ((0, false) :: L₁) ((0, true) :: (0, true) :: R')
  | (a + 1, bL) :: L₁, (.r21, R') => .E ((0, true) :: (a, bL) :: L₁) ((0, true) :: R')
def stepZero : List (ℕ × Bool) → Bool → List (ℕ × Bool) → State
  | [], false, R₁ => .E [] ((1, false) :: incHead R₁)
  | [], true, R₁ => .E [] ((1, false) :: (0, false) :: R₁)
  | (0, false) :: L₁, b, R₁ => .E L₁ ((0, false) :: (0, b) :: R₁)
  | (0, true) :: L₁, b, R₁ => .E L₁ ((1, false) :: (0, b) :: R₁)
  | (1, false) :: L₁, false, R₁ => .E (incHead L₁) ((0, true) :: incHead R₁)
  | (1, false) :: L₁, true, R₁ => .E (incHead L₁) ((0, true) :: (0, false) :: R₁)
  | (1, true) :: L₁, false, R₁ => .E ((0, false) :: L₁) ((0, true) :: incHead R₁)
  | (1, true) :: L₁, true, R₁ => .E ((0, false) :: L₁) ((0, true) :: (0, false) :: R₁)
  | (a + 2, bL) :: L₁, false, R₁ => .E ((a, bL) :: L₁) ((1, false) :: incHead R₁)
  | (a + 2, bL) :: L₁, true, R₁ => .E ((a, bL) :: L₁) ((1, false) :: (0, false) :: R₁)
def start : State := .E [(1, false)] [(0, false)]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E L R => Cfg.headRight SixState.E (encStack L).tail (encStack R).tail
def next : State → Option State
  | .E L [] => some (closeRet L (.r11, []))
  | .E L ((0, b) :: R₁) => some (stepZero L b R₁)
  | .E L ((d + 1, b) :: R₁) => closeRet L <$> bounceR ((d, b) :: R₁)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | E (R : List (ℕ × Bool))
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .E [(0, true)]
def toState : HighLevelState → State
  | .E R => .E [] R
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def exitRet : RetMode × List (ℕ × Bool) → HighLevelState
  | (.r01, R') => .E ((0, true) :: R')
  | (.r10, R') => .E ((0, false) :: (0, false) :: R')
  | (.r11, R') => .E ((0, false) :: (0, true) :: R')
  | (.r21, R') => .E ((1, false) :: (0, true) :: R')
def highLevelNext : HighLevelState → Option HighLevelState
  | .E [] => some (.E [(0, false), (0, true)])
  | .E ((d, b) :: R₁) =>
    Nat.casesOn d
      (some (.E ((1, false) :: (if b then (0, false) :: R₁ else incHead R₁))))
      fun d' => exitRet <$> bounceR ((d', b) :: R₁)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC

namespace M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF

namespace M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH

namespace M_1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def encStack (s : List ℕ) : ListBlank (Fin 2) :=
  List.rec default
    (fun a _ ih =>
      ListBlank.append (([1] : List (Fin 2)) ^ (2 * a + 1)) (ListBlank.cons 0 ih))
    s
def bounceRight : ℕ → List ℕ → List ℕ
  | 0, [] => [0, 0]
  | 0, d :: R => (d + 1) :: R
  | b + 1, R => 0 :: bounceRight b R
inductive State where
  | B (L R : List ℕ)
  deriving DecidableEq, Repr
def scanZeros (a : ℕ) (L : List ℕ) : List ℕ → Option State
  | [] => none
  | [0] => some (.B [] (L.reverse ++ [a + 2, 0]))
  | 0 :: 0 :: R => scanZeros (a + 2) L R
  | 0 :: (b + 1) :: R => some (.B ((a + 2) :: L) (b :: R))
  | (b + 1) :: R => some (.B ((a + 1) :: L) (bounceRight b R))
def start : State := .B [] [0, 1]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .B L R => Cfg.headRight B (ListBlank.cons 0 (encStack L)) (encStack R)
def next : State → Option State
  | .B L [] => some (.B [] (L.reverse ++ [0, 0]))
  | .B L (d :: R) => scanZeros 0 (List.replicate d 0 ++ L) R
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | B (R : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .B [0, 1]
def toState : HighLevelState → State
  | .B R => .B [] R
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def peelZeroPairs (a : ℕ) : List ℕ → ℕ × List ℕ
  | d₁ :: d₂ :: R => if d₁ = 0 ∧ d₂ = 0 then peelZeroPairs (a + 2) R else (a, d₁ :: d₂ :: R)
  | R => (a, R)
def scanEpoch (L R : List ℕ) : Option HighLevelState :=
  if R = [] then
    some (.B (L.reverse ++ [0, 0]))
  else
    let d := R.headD 0
    let R₁ := R.tail
    let L₁ := List.replicate d 0 ++ L
    let p := peelZeroPairs 0 R₁
    List.casesOn (motive := fun _ => Option HighLevelState) p.2 none fun c R₃ =>
      if c = 0 then
        List.casesOn (motive := fun _ => Option HighLevelState) R₃
          (some (.B (L₁.reverse ++ [p.1 + 2, 0]))) fun e R₄ =>
            if ((e - 1) :: R₄).sum + ((e - 1) :: R₄).length <
                (d :: R₁).sum + (d :: R₁).length then
              scanEpoch ((p.1 + 2) :: L₁) ((e - 1) :: R₄)
            else none
      else
        if (bounceRight (c - 1) R₃).sum + (bounceRight (c - 1) R₃).length <
            (d :: R₁).sum + (d :: R₁).length then
          scanEpoch ((p.1 + 1) :: L₁) (bounceRight (c - 1) R₃)
        else none
termination_by R.sum + R.length
decreasing_by
  all_goals simp_wf
  all_goals
    cases R with
    | nil => contradiction
    | cons _ _ =>
      simp +zetaDelta only [List.headD_cons, List.tail_cons, List.sum_cons, List.length_cons] at *
      omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .B R => scanEpoch [] R
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_HHH1RA

namespace M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive State where
  | D (a b : ℕ) (L R : List ℕ)
  | E (a : ℕ) (L R : List ℕ)
  deriving DecidableEq, Repr
def sweepD (a b : ℕ) (L R : List ℕ) : State :=
  let t := R.foldl (fun t d => (d, t.1, t.2.1 :: t.2.2)) (a, b, L)
  .D t.1 t.2.1 t.2.2 []
def start : State := .D 1 0 [] []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .D a b L R =>
    Cfg.headRight D (encStack (a :: b :: L)) (ListBlank.cons 0 (encStack R))
  | .E a L R =>
    Cfg.headLeft E (ListBlank.append [1, 0] (encStack (a :: L))) (encStack R)
def next : State → Option State
  | .D a b L R =>
    let k := a / 2
    if a % 2 = 0 then
      List.casesOn R (some (.E (b + k) L [k]))
        fun d R' => some (.E (b + k) L ((d + k + 1) :: R'))
    else
      List.casesOn R (some (.D k (b + k + 2) (bumpHead L) []))
        fun d R' => some (sweepD (d + k + 1) (b + k + 2) (bumpHead L) R')
  | .E 0 [] _ => none
  | .E 0 (b :: L) R => some (.E b L (0 :: R))
  | .E 1 [] R => some (sweepD 0 1 [0] R)
  | .E 1 (b :: L) R => some (sweepD 0 (b + 2) (bumpHead L) R)
  | .E (a + 2) [] R => some (.D a 0 [] (0 :: R))
  | .E (a + 2) (b :: L) R => some (.D a (b + 1) L (0 :: R))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | D (a b : ℕ) (L : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .D 1 0 []
def toState : HighLevelState → State
  | .D a b L => .D a b L []
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def sweepDHL (a b : ℕ) (L R : List ℕ) : HighLevelState :=
  let t := R.foldl (fun t d => (d, t.1, t.2.1 :: t.2.2)) (a, b, L)
  .D t.1 t.2.1 t.2.2
def runE (a : ℕ) (L : List ℕ) (r₀ : ℕ) (R' : List ℕ) : Option HighLevelState :=
  if L = [] then
    if a = 0 then none
    else if a = 1 then some (sweepDHL 0 1 [0] (r₀ :: R'))
    else
      let a₂ := a - 2
      let k₂ := a₂ / 2
      if a₂ % 2 = 1 then some (sweepDHL (k₂ + 1) (k₂ + 2) [0] (r₀ :: R'))
      else runE k₂ [] (k₂ + 1) (r₀ :: R')
  else
    let b := L.headD 0
    let L' := L.tail
    if a = 0 then runE b L' 0 (r₀ :: R')
    else if a = 1 then some (sweepDHL 0 (b + 2) (bumpHead L') (r₀ :: R'))
    else
      let a₂ := a - 2
      let k₂ := a₂ / 2
      if a₂ % 2 = 1 then some (sweepDHL (k₂ + 1) (b + 1 + k₂ + 2) (bumpHead L') (r₀ :: R'))
      else runE (b + 1 + k₂) L' (k₂ + 1) (r₀ :: R')
termination_by (L.length, a)
decreasing_by
  all_goals simp_wf
  · omega
  · cases L with
    | nil => contradiction
    | cons _ _ =>
      apply Prod.Lex.left
      simp +zetaDelta only [List.length_cons]
      omega
  · cases L with
    | nil => contradiction
    | cons _ _ =>
      apply Prod.Lex.left
      simp +zetaDelta only [List.length_cons]
      omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .D a b L =>
    let k := a / 2
    if a % 2 = 1 then some (.D k (b + k + 2) (bumpHead L))
    else runE (b + k) L k []
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA

namespace M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def encRight (s : List ℕ) : ListBlank (Fin 2) :=
  List.rec default
    (fun d _ ih =>
      ListBlank.append (([1] : List (Fin 2)) ^ (d + 1)) (ListBlank.append [0, 0, 0] ih))
    s
def toLeft : List ℕ → ℕ → List ℕ
  | [], bot => [bot]
  | p :: pre, bot => (p + 1) :: toLeft pre bot
def bumpPosBy (k : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], bot => ([], bot + k)
  | p :: pre, bot => ((p + k) :: pre, bot)
def cOneTail : List ℕ → ℕ → List ℕ × ℕ
  | [], bot => ([bot + 1], 0)
  | p :: pre, bot =>
    let (pre', bot') := bumpPosBy 1 pre bot
    ((p + 2) :: pre', bot')
inductive State where
  | B (pre : List ℕ) (bot : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def drainPos (a : ℕ) (pre : List ℕ) (bot : ℕ) (R : List ℕ) : State :=
  let t := R.foldl
    (fun t r => let p := bumpPosBy 1 t.2.1 t.2.2; (r, t.1 :: p.1, p.2))
    (a, pre, bot)
  .B ((t.1 + 2) :: t.2.1) t.2.2 []
def peelOnes : List ℕ → ℕ → ℕ → List ℕ → Option State
  | [], 2, _, _ => none
  | [], 0, d, R => some (drainPos d [] 0 R)
  | [], 1, 0, R => some (.B [0, 0] 0 R)
  | [], 1, 1, R => some (.B [1, 0] 0 R)
  | [], 1, d + 2, R => some (drainPos d [0] 0 R)
  | [], b + 3, d + 1, R => some (drainPos d [b] 0 R)
  | [], b + 3, 0, R =>
    let m := b / 2
    let R₂ := bumpHeadBy m R
    if b % 2 = 1 then
      some (.B [1, 1] m R₂)
    else
      List.casesOn R₂ (some (.B [1, 0] m [])) fun r₂ R₂' => some (drainPos r₂ [m + 3] 1 R₂')
  | 0 :: pre, bot, 0, R =>
    let (pre₁, bot₁) := cOneTail pre bot
    some (.B (0 :: pre₁) bot₁ R)
  | 0 :: pre, bot, 1, R =>
    let (pre₁, bot₁) := cOneTail pre bot
    some (.B (1 :: pre₁) bot₁ R)
  | 0 :: pre, bot, d + 2, R =>
    let (pre₁, bot₁) := cOneTail pre bot
    some (drainPos d pre₁ bot₁ R)
  | 1 :: pre, bot, d, R => peelOnes pre bot 0 (d :: R)
  | (b + 2) :: pre, bot, d + 1, R =>
    let (pre₁, bot₁) := bumpPosBy 1 pre bot
    some (drainPos d (b :: pre₁) bot₁ R)
  | (b + 2) :: pre, bot, 0, R =>
    let m := b / 2
    let (pre₂, bot₂) := bumpPosBy m pre bot
    let R₂ := bumpHeadBy m R
    if b % 2 = 1 then
      let (pre₃, bot₃) := bumpPosBy 1 pre₂ bot₂
      some (.B (1 :: 1 :: pre₃) bot₃ R₂)
    else
      List.casesOn R₂
        (let (pre₃, bot₃) := bumpPosBy 1 pre₂ bot₂; some (.B (1 :: 0 :: pre₃) bot₃ []))
        fun r₂ R₂' =>
          some (List.casesOn pre₂ (drainPos r₂ [bot₂ + 4] 1 R₂') fun q qs =>
            let (pre₃, bot₃) := bumpPosBy 2 qs bot₂
            drainPos r₂ ((q + 5) :: pre₃) bot₃ R₂')
def start : State := .B [] 0 []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .B pre bot R => Cfg.headRight B (encStack (toLeft pre bot)) (ListBlank.cons 0 (encRight R))
def next : State → Option State
  | .B pre bot [] => peelOnes pre bot 0 []
  | .B pre bot (r :: R) => peelOnes pre bot (r + 1) R
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB

namespace M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF

namespace M_1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_HHH1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive DrainMode where
  | A
  | B
  | BR
  deriving DecidableEq, Repr
inductive State where
  | E (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def bounceBEmpty : ℕ → List ℕ → Option State
  | d, [] =>
    if d % 2 = 1 then none
    else some (.E 0 (List.replicate (d / 2 + 1) 0 ++ [1]) 0 [])
  | d, e :: R =>
    if d % 2 = 1 then some (.E 0 (List.replicate (d / 2) 0 ++ [1]) e R)
    else bounceBEmpty (e + d + 4) R
def drainLeft : DrainMode → List ℕ → ℕ → List ℕ → Option State
  | .A, [], d, R => bounceBEmpty (d + 1) R
  | .B, [], d, R => bounceBEmpty d R
  | .BR, [], d, R => some (.E 1 [] d R)
  | .A, a :: L, d, R =>
    drainLeft (if a % 2 = 0 then .A else .B) L (a + d + 2) R
  | .B, 0 :: L, d, R => drainLeft .BR L (d + 1) R
  | .B, (a + 1) :: L, d, R =>
    drainLeft (if a % 2 = 0 then .A else .B) L a ((d + 1) :: R)
  | .BR, 0 :: L, d, R => drainLeft .BR L 0 (d :: R)
  | .BR, (a + 1) :: L, d, R =>
    drainLeft (if a % 2 = 0 then .A else .B) L a (0 :: d :: R)
def start : State := .E 1 [] 0 []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E a L d R => Cfg.headRight E (encStack (a :: L)) (ListBlank.cons 0 (encStack (d :: R)))
def next : State → Option State
  | .E a L 0 [] =>
    drainLeft (if (a + 3) % 2 = 0 then .A else .B) L (a + 3) [0]
  | .E a L 0 (e :: R) =>
    drainLeft (if a % 2 = 0 then .B else .A) L (a + e + 4) R
  | .E a L (d + 1) R =>
    if d % 2 = 0 then
      List.casesOn R none fun e R' =>
        if d / 2 = 0 then some (.E (a + 3) L e R')
        else some (.E 0 (List.replicate (d / 2 - 1) 0 ++ (a + 3) :: L) e R')
    else
      List.casesOn R
        (drainLeft .A (List.replicate (d / 2) 0 ++ (a + 3) :: L) 0 [0])
        fun e R' => drainLeft .A (List.replicate (d / 2) 0 ++ (a + 3) :: L) (e + 1) R'
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | E (k d : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .E 2 0 []
def toState : HighLevelState → State
  | .E k d R => .E 0 (List.replicate k 0 ++ [1]) d R
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def bounceBHL : ℕ → List ℕ → Option HighLevelState
  | d, [] =>
    if d % 2 = 1 then none
    else some (.E (d / 2 + 1) 0 [])
  | d, e :: R =>
    if d % 2 = 1 then some (.E (d / 2) e R)
    else bounceBHL (e + d + 4) R
def drainPre : DrainMode → List ℕ → ℕ → List ℕ → Option HighLevelState
  | .A, [], d, R => bounceBHL (d + 3) R
  | .B, [], d, R => some (.E 0 (d + 1) R)
  | .BR, [], d, R => some (.E 0 0 (d :: R))
  | .A, x :: Lpre, d, R =>
    drainPre (if x % 2 = 0 then .A else .B) Lpre (x + d + 2) R
  | .B, x :: Lpre, d, R =>
    if x = 0 then drainPre .BR Lpre (d + 1) R
    else drainPre (if (x - 1) % 2 = 0 then .A else .B) Lpre (x - 1) ((d + 1) :: R)
  | .BR, x :: Lpre, d, R =>
    if x = 0 then drainPre .BR Lpre 0 (d :: R)
    else drainPre (if (x - 1) % 2 = 0 then .A else .B) Lpre (x - 1) (0 :: d :: R)
def scanR (a : ℕ) (Lpre : List ℕ) (d : ℕ) (R : List ℕ) : Option HighLevelState :=
  List.rec (motive := fun _ => ℕ → List ℕ → ℕ → Option HighLevelState)
    (fun a Lpre d =>
      if d = 0 then
        drainPre (if (a + 3) % 2 = 0 then .A else .B) Lpre (a + 3) [0]
      else if (d - 1) % 2 = 0 then
        none
      else
        drainPre .A (List.replicate ((d - 1) / 2) 0 ++ (a + 3) :: Lpre) 0 [0])
    (fun e R' ih a Lpre d =>
      if d = 0 then
        drainPre (if a % 2 = 0 then .B else .A) Lpre (a + e + 4) R'
      else if (d - 1) % 2 = 0 then
        if (d - 1) / 2 = 0 then
          ih (a + 3) Lpre e
        else
          ih 0 (List.replicate ((d - 1) / 2 - 1) 0 ++ (a + 3) :: Lpre) e
      else
        drainPre .A (List.replicate ((d - 1) / 2) 0 ++ (a + 3) :: Lpre) (e + 1) R')
    R a Lpre d
def highLevelNext : HighLevelState → Option HighLevelState
  | .E k d R => scanR 0 (List.replicate k 0) d R
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_HHH1RD

namespace M_1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive OdomTok where
  | L0
  | L1
  | L2
  deriving DecidableEq, Repr
@[simp]
def odomWord : OdomTok → List (Fin 2)
  | .L0 => [0, 0, 1, 0]
  | .L1 => [1, 0, 1, 0]
  | .L2 => [1, 1, 0]
@[simp]
def encOdom : List OdomTok → ListBlank (Fin 2)
  | [] => ListBlank.append [1] default
  | t :: l => ListBlank.append (odomWord t) (encOdom l)
@[simp]
def cap : List OdomTok → ℕ
  | [] => 0
  | .L0 :: l => 2 * cap l + 1
  | .L1 :: l => 2 * cap l
  | .L2 :: l => cap l / 2
@[simp]
def decFuel : ℕ → List OdomTok → List OdomTok
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, .L0 :: l => .L1 :: l
  | n + 1, .L1 :: l => .L0 :: decFuel n l
  | n + 1, .L2 :: l => .L2 :: decFuel n (decFuel n l)
def dec (l : List OdomTok) : List OdomTok :=
  decFuel l.length l
@[simp]
def drain : List OdomTok → List (Fin 2)
  | [] => [1, 0]
  | .L0 :: tl => drain tl ++ [1, 0, 1, 0]
  | .L1 :: tl => drain tl ++ [1, 0, 1, 0]
  | .L2 :: tl => drain tl ++ (if cap tl % 2 = 0 then [0, 0, 0] else [1, 0, 0])
abbrev State : Type := List OdomTok × List (Fin 2)
def start : State := ([], [])
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  evalOdomR .leftOdom 2 [0] (encOdom s.1) (ListBlank.append s.2 default)
def stepLWord (l : List OdomTok) (w : List (Fin 2)) : State :=
  if cap l ≥ 1 then (dec l, w) else ([], drain l ++ w)
def popBit : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: w => (b, w)
def next (s : State) : Option State :=
  let (l, w) := s
  let (b₀, w₁) := popBit w
  if b₀ = 0 then
    some (stepLWord l (1 :: w₁))
  else
    let (b₁, w₂) := popBit w₁
    if b₁ = 0 then
      let (b₂, w₃) := popBit w₂
      if b₂ = 0 then
        some (.L2 :: l, w₃)
      else
        let (b₃, w₄) := popBit w₃
        if b₃ = 0 then
          some (.L0 :: l, w₄)
        else
          some (stepLWord l (1 :: 0 :: 0 :: 0 :: w₄))
    else
      let (b₂, w₃) := popBit w₂
      if b₂ = 0 then
        some (.L2 :: l, w₃)
      else
        none
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
theorem has_odometer_reduction : HasOdometerReduction target := by sorry
inductive HighLevelState where
  | W (w : List (Fin 2))
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .W []
def toState : HighLevelState → State
  | .W w => ([], w)
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def runOdom : List OdomTok → List (Fin 2) → Option HighLevelState
  | l, [] =>
    if cap l = 0 then some (.W (drain l ++ [1]))
    else if cap (dec l) < cap l then runOdom (.L2 :: dec l) []
    else none
  | l, b₀ :: w₁ =>
    if b₀ = 0 then
      if cap l = 0 then some (.W (drain l ++ 1 :: w₁))
      else if cap (dec l) < cap l then runOdom (dec l) (1 :: w₁)
      else none
    else
      match w₁ with
      | [] => runOdom (.L2 :: l) []
      | b₁ :: w₂ =>
        if b₁ = 0 then
          match w₂ with
          | [] => runOdom (.L2 :: l) []
          | b₂ :: w₃ =>
            if b₂ = 0 then runOdom (.L2 :: l) w₃
            else
              match w₃ with
              | [] => runOdom (.L0 :: l) []
              | b₃ :: w₄ =>
                if b₃ = 0 then runOdom (.L0 :: l) w₄
                else if cap l = 0 then some (.W (drain l ++ 1 :: 0 :: 0 :: 0 :: w₄))
                else if cap (dec l) < cap l then runOdom (dec l) (1 :: 0 :: 0 :: 0 :: w₄)
                else none
        else
          match w₂ with
          | [] => runOdom (.L2 :: l) []
          | b₂ :: w₃ =>
            if b₂ = 0 then runOdom (.L2 :: l) w₃
            else none
termination_by l w => (w.length, cap l)
decreasing_by
  all_goals simp_wf
  all_goals omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .W w => runOdom [] w
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LDHHH

namespace M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB

namespace M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF

namespace M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB

namespace M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive State where
  | C (a : ℕ) (L R : List ℕ)
  deriving DecidableEq, Repr
def transferB : List ℕ → List ℕ → State
  | [], [] => .C 0 [] []
  | a :: L, [] => .C (a + 1) L []
  | L, d :: R => transferB (d :: bumpHead L) R
def start : State := .C 3 [0] []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a L R => Cfg.headRight C (encStack (a :: L)) (ListBlank.cons 0 (encStack2 R).tail)
def next : State → Option State
  | .C 0 [] _ => none
  | .C 0 (0 :: L) R => some (transferB ((R.headD 0 + 2) :: 0 :: L) R.tail)
  | .C 0 ((b + 1) :: L) R => some (transferB (b :: L) ((R.headD 0 + 2) :: R.tail))
  | .C (a + 1) L R =>
    let k := a / 2
    let r := R.headD 0
    if a % 2 = 0 then
      some (transferB (bumpHead^[k] L) ((r + k + 2) :: R.tail))
    else
      List.casesOn L (some (.C k [] (0 :: (r + k) :: R.tail)))
        fun b L' => some (.C (b + k + 1) L' (0 :: (r + k) :: R.tail))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | C (a : ℕ) (L : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .C 3 [0]
def toState : HighLevelState → State
  | .C a L => .C a L []
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def transferBHL : List ℕ → List ℕ → HighLevelState
  | [], [] => .C 0 []
  | a :: L, [] => .C (a + 1) L
  | L, d :: R => transferBHL (d :: bumpHead L) R
def runEpoch (a : ℕ) (L R : List ℕ) : Option HighLevelState :=
  let r := R.headD 0
  if a = 0 then
    List.casesOn L none fun b L' =>
      if b = 0 then some (transferBHL ((r + 2) :: 0 :: L') R.tail)
      else some (transferBHL ((b - 1) :: L') ((r + 2) :: R.tail))
  else
    let k := (a - 1) / 2
    if (a - 1) % 2 = 0 then
      some (transferBHL (bumpHead^[k] L) ((r + k + 2) :: R.tail))
    else if L = [] then
      runEpoch k [] (0 :: (r + k) :: R.tail)
    else
      runEpoch (L.headD 0 + k + 1) L.tail (0 :: (r + k) :: R.tail)
termination_by (L.length, a)
decreasing_by
  all_goals simp_wf
  · omega
  · cases L with
    | nil => contradiction
    | cons _ _ =>
      apply Prod.Lex.left
      simp +zetaDelta only [List.length_cons]
      omega
def highLevelNext : HighLevelState → Option HighLevelState
  | .C a L => runEpoch a L []
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB

namespace M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF

namespace M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH

namespace M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def sepRight : Fin 3 → List (Fin 2)
  | 0 => [0]
  | 1 => [0, 0]
  | 2 => [0, 0, 0]
def encLeft : List (ℕ × Bool) → ListBlank (Fin 2)
  | [] => default
  | (a, false) :: L =>
    ListBlank.append (([1] : List (Fin 2)) ^ (a + 1)) (ListBlank.cons 0 (encLeft L))
  | (a, true) :: L =>
    ListBlank.append (([1] : List (Fin 2)) ^ (a + 1)) (ListBlank.append [0, 0] (encLeft L))
def encRight : List (ℕ × Fin 3) → ListBlank (Fin 2)
  | [] => default
  | (d, c) :: R =>
    ListBlank.append (([1] : List (Fin 2)) ^ (d + 1)) (ListBlank.append (sepRight c) (encRight R))
def bumpHeadL (s : List (ℕ × Bool)) : List (ℕ × Bool) :=
  List.casesOn s [(0, false)] fun p L => (p.1 + 1, p.2) :: L
def bump2R : List (ℕ × Fin 3) → List (ℕ × Fin 3)
  | [] => [(1, 0)]
  | (d, c) :: R => (d + 2, c) :: R
def push01 (s : List (ℕ × Bool)) : List (ℕ × Bool) :=
  List.casesOn s [(0, false)] fun p L => (0, true) :: (p.1, p.2) :: L
def prepend00 : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | 0, L => L
  | k + 1, L => (0, false) :: prepend00 k L
inductive State where
  | D (L : List (ℕ × Bool)) (R : List (ℕ × Fin 3))
  deriving DecidableEq, Repr
def runB (twoZeros : Bool) :
    ℕ → Bool → List (ℕ × Bool) → List (ℕ × Fin 3) → Option State
  | 0, _, [], R =>
    some (.D [] (if twoZeros then (1, 1) :: R else bump2R R))
  | 0, false, p :: L', R =>
    some (.D (p :: L') (if twoZeros then (1, 1) :: R else bump2R R))
  | 0, true, (a₂, b₂) :: L', R =>
    some (.D ((a₂ + 1, b₂) :: L') ((0, if twoZeros then 2 else 0) :: R))
  | 1, _, [], R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    some (.D [] (bump2R R₁))
  | 1, false, (a₂, b₂) :: L', R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    runB false (a₂ + 1) b₂ L' R₁
  | 1, true, p :: L', R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    some (.D (p :: L') (bump2R R₁))
  | 2, _, [], _ => none
  | 2, false, (a₂, b₂) :: L', R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    runB true a₂ b₂ L' R₁
  | 2, true, _ :: _, _ => none
  | 3, _, [], R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    some (.D [] (bump2R R₁))
  | 3, false, (a₂, b₂) :: L', R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    some (.D ((a₂ + 1, b₂) :: L') ((0, 0) :: R₁))
  | 3, true, p :: L', R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    some (.D ((0, false) :: p :: L') ((0, 0) :: R₁))
  | a + 4, b, L', R =>
    let R₁ := if twoZeros then (1, 1) :: R else bump2R R
    some (.D ((a, b) :: L') (bump2R R₁))
def runBR (k : ℕ) (Lrest : List (ℕ × Bool)) :
    ℕ → Fin 3 → List (ℕ × Fin 3) → Option State
  | 0, _, [] => runB false 0 false (prepend00 k (push01 Lrest)) []
  | 0, c₁, (d₂, c₂) :: R' =>
    if c₁ = 0 then
      runBR (k + 1) Lrest d₂ c₂ R'
    else if c₁ = 1 then
      runB false 0 false (prepend00 k (push01 Lrest)) ((d₂, c₂) :: R')
    else
      some (.D (prepend00 k (push01 Lrest)) ((1, 0) :: (d₂, c₂) :: R'))
  | 1, _, [] => runB false 0 true (prepend00 k (push01 Lrest)) []
  | 1, c₁, (d₂, c₂) :: R' =>
    let L := prepend00 k (push01 Lrest)
    if c₁ = 0 then
      runBR 0 L d₂ c₂ R'
    else if c₁ = 1 then
      runB false 0 true L ((d₂, c₂) :: R')
    else
      some (.D (bumpHeadL L) ((0, 1) :: (d₂, c₂) :: R'))
  | 2, _, [] => some (.D (prepend00 k (push01 Lrest)) [(0, 0)])
  | 2, c₁, (d₂, c₂) :: R' =>
    let L := prepend00 k (push01 Lrest)
    if c₁ = 0 then
      some (.D L ((0, 1) :: (d₂, c₂) :: R'))
    else if c₁ = 1 then
      some (.D L ((0, 2) :: (d₂, c₂) :: R'))
    else
      some (.D (prepend00 k (push01 (bumpHeadL Lrest))) ((1, 1) :: (d₂, c₂) :: R'))
  | d₁ + 3, c₁, R' =>
    some (.D (prepend00 k (push01 Lrest)) ((0, 0) :: (d₁, c₁) :: R'))
def start : State := .D [] [(1, 0)]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .D L R => Cfg.headRight D (encLeft L) (ListBlank.cons 0 (encRight R))
def next : State → Option State
  | .D [] [] => some (.D [(0, false)] [(1, 0)])
  | .D [] ((d₁, c₁) :: R') => runBR 0 [] (d₁ + 1) c₁ R'
  | .D ((a, b) :: L') R =>
    let R₁ := List.replicate (a / 4) (2, (0 : Fin 3)) ++ R
    if a % 4 = 0 then
      match L', b with
      | [], _ => some (.D [] ((0, 0) :: R₁))
      | p :: L'', false => some (.D (p :: L'') ((0, 0) :: R₁))
      | (a₂, b₂) :: L'', true =>
        let Lnext := (a₂ + 1, b₂) :: L''
        match R₁ with
        | [] => runB false 0 true Lnext []
        | (d₁, c₁) :: R₁' => runBR 0 Lnext d₁ c₁ R₁'
    else if a % 4 = 1 then
      match L', b with
      | [], _ => some (.D [] ((2, 0) :: R₁))
      | (a₂, b₂) :: L'', false => runB false (a₂ + 1) b₂ L'' ((0, 0) :: R₁)
      | p :: L'', true => some (.D (p :: L'') ((2, 0) :: R₁))
    else if a % 4 = 2 then
      match L', b with
      | [], _ => none
      | (a₂, b₂) :: L'', false => runB true a₂ b₂ L'' ((0, 0) :: R₁)
      | _ :: _, true => none
    else
      match L', b with
      | [], _ => some (.D [] ((2, 0) :: R₁))
      | (a₂, b₂) :: L'', false => some (.D ((a₂ + 1, b₂) :: L'') ((0, 0) :: (0, 0) :: R₁))
      | p :: L'', true => some (.D ((0, false) :: p :: L'') ((0, 0) :: (0, 0) :: R₁))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB

namespace M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def encRight (E : List ℕ) (c : ℕ) : ListBlank (Fin 2) :=
  List.rec (ListBlank.append (([1] : List (Fin 2)) ^ (c + 1)) default)
    (fun e _ ih =>
      ListBlank.append (([1] : List (Fin 2)) ^ (2 * e + 1)) (ListBlank.cons 0 ih))
    E
inductive State where
  | B (L E : List ℕ) (c : ℕ)
  deriving DecidableEq, Repr
def drainD : List ℕ → List ℕ → ℕ → State
  | [], E, c => .B [0] E c
  | a :: Lt, E, c =>
    if a % 2 = 1 then
      .B (bumpHead Lt) (List.replicate (a / 2 + 1) 0 ++ E) c
    else
      List.casesOn (List.replicate (a / 2) 0 ++ E) (drainD Lt [] (c + 2))
        fun e Et => drainD Lt ((e + 1) :: Et) c
def start : State := .B [0] [] 1
def encode : State → Cfg (Fin 2) (Fin 6)
  | .B L E c => Cfg.headRight B (encStack L) (encRight E c)
def next : State → Option State
  | .B L [] c => some (drainD (bumpHeadBy c L) [] 3)
  | .B L [e₀] 0 => some (drainD (bumpHeadBy (2 * e₀) L) [] 2)
  | .B _ [_] 1 => none
  | .B L [e₀] 2 => some (.B (bumpHead (bumpHeadBy (2 * e₀) L)) [0, 0] 1)
  | .B L [e₀] 3 => some (drainD (bumpHeadBy (2 * e₀) L) [1] 0)
  | .B L [e₀] (c + 4) => some (drainD (bumpHeadBy (2 * e₀) L) [1, 0] c)
  | .B L (e₀ :: 0 :: E₂) c => some (drainD (bumpHeadBy (2 * e₀) L) (1 :: E₂) c)
  | .B L (e₀ :: 1 :: E₂) c => some (.B (4 :: bumpHeadBy (2 * e₀) L) E₂ c)
  | .B L (e₀ :: (e₁ + 2) :: E₂) c => some (drainD (4 :: bumpHeadBy (2 * e₀) L) (e₁ :: E₂) c)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | B (E : List ℕ) (c : ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .B [] 1
def toState : HighLevelState → State
  | .B E c => .B [0] E c
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def drainEven : List ℕ → List ℕ → ℕ → HighLevelState
  | [], E, c => .B E c
  | h :: hs, E, c =>
    List.casesOn (motive := fun _ => HighLevelState) (List.replicate h 0 ++ E)
      (drainEven hs [] (c + 2)) fun e Et => drainEven hs ((e + 1) :: Et) c
def drainOdd : ℕ → List ℕ → List ℕ → ℕ → HighLevelState
  | h₀, [], E, c => .B (List.replicate (h₀ + 1) 0 ++ E) c
  | h₀, h₁ :: hs, E, c => drainOdd h₁ hs (1 :: (List.replicate (h₀ - 1) 0 ++ E)) c
def peelPairs : ℕ → List ℕ → List ℕ → ℕ → Option HighLevelState
  | h₀, hs, [], c =>
    if c % 2 = 0 then some (drainEven ((h₀ + c / 2) :: hs) [] 3)
    else some (drainOdd (h₀ + c / 2) hs [] 3)
  | h₀, hs, [e₀], c =>
    if c = 0 then some (drainEven ((h₀ + e₀) :: hs) [] 2)
    else if c = 1 then none
    else if c = 2 then some (drainOdd (h₀ + e₀) hs [1] 1)
    else if c = 3 then some (drainEven ((h₀ + e₀) :: hs) [1] 0)
    else some (drainEven ((h₀ + e₀) :: hs) [1, 0] (c - 4))
  | h₀, hs, e₀ :: e₁ :: E₂, c =>
    if e₁ = 0 then some (drainEven ((h₀ + e₀) :: hs) (1 :: E₂) c)
    else if e₁ = 1 then peelPairs 2 ((h₀ + e₀) :: hs) E₂ c
    else some (drainEven (2 :: (h₀ + e₀) :: hs) ((e₁ - 2) :: E₂) c)
def highLevelNext : HighLevelState → Option HighLevelState
  | .B E c => peelPairs 0 [] E c
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD

namespace M_1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive State where
  | E (d : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def drainOddB : List ℕ → ℕ → List ℕ → State
  | [], d, R => .E (d + 2) R
  | [j], d, R => .E 1 (List.replicate j 0 ++ (d + 1) :: R)
  | 0 :: j2 :: ks, d, R => drainOddB ks (2 * j2 + d + 6) R
  | (j1 + 1) :: j2 :: ks, d, R =>
    drainOddB ks (2 * j2 + 5) (List.replicate j1 0 ++ (d + 1) :: R)
def scanE : List ℕ → ℕ → List ℕ → Option State
  | ks, d, [] =>
    if d % 2 = 1 then none
    else
      List.casesOn ks (some (.E 1 (List.replicate (d / 2 + 1) 0)))
        fun j2 ks' => some (drainOddB ks' (2 * j2 + 5) (List.replicate (d / 2) 0))
  | ks, d, e :: R =>
    if d % 2 = 1 then scanE ((d / 2) :: ks) e R
    else some (drainOddB ks (d + e + 2) R)
def start : State := .E 0 [0]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E d R => Cfg.headRight E default (ListBlank.cons 0 (encStack (d :: R)))
def next : State → Option State
  | .E d R => scanE [] d R
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_HHH1RA

namespace M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def finishRet (s : List ℕ) : List ℕ :=
  List.casesOn s [] fun r₀ R =>
    Nat.casesOn r₀ (List.casesOn R [] fun r2 R' => 0 :: (r2 + 1) :: R') fun r => r :: R
def retPass : Bool → List Bool → List ℕ → List ℕ
  | false, [], R => finishRet (bumpHead R)
  | true, [], R => finishRet (0 :: bumpHead R)
  | false, false :: bs, R => retPass true bs (bumpHead R)
  | false, true :: bs, R => retPass true bs (bumpHead (bumpHead R))
  | true, false :: bs, R => retPass false bs (0 :: bumpHead R)
  | true, [true], R => finishRet (0 :: 0 :: bumpHead R)
  | true, true :: false :: bs, R => retPass true bs (0 :: 0 :: bumpHead R)
  | true, true :: true :: bs, R => retPass true bs (1 :: 0 :: bumpHead R)
def scanPass : Bool → List Bool → List ℕ → Option (List ℕ)
  | false, bs, [] => some (retPass false bs [0])
  | true, bs, [] => some (retPass true bs [0, 0])
  | false, bs, 0 :: R => some (retPass false (false :: bs) R)
  | false, bs, 1 :: R => some (retPass true (false :: bs) R)
  | false, bs, 2 :: R => scanPass false (false :: false :: bs) R
  | false, bs, 3 :: R => scanPass true (false :: bs) R
  | false, _, (_ + 4) :: _ => none
  | true, bs, 0 :: R => some (retPass false (true :: false :: bs) R)
  | true, bs, 1 :: R => some (retPass true (true :: false :: bs) R)
  | true, bs, 2 :: R => scanPass false (false :: true :: false :: bs) R
  | true, bs, 3 :: R => scanPass true (true :: false :: bs) R
  | true, _, (_ + 4) :: _ => none
inductive State where
  | E (R : List ℕ)
  deriving DecidableEq, Repr
def start : State := .E []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .E R => Cfg.headRight E default (ListBlank.cons 0 (ListBlank.cons 1 (encStack R)))
def next : State → Option State
  | .E [] => some (.E [0, 0])
  | .E (0 :: R) => (scanPass false [false, false] R).map .E
  | .E (1 :: R) => (scanPass true [false] R).map .E
  | .E ((_ + 2) :: _) => none
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | E (R : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .E [0]
def toState : HighLevelState → State
  | .E R => .E (0 :: R)
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def retHL : Bool → List Bool → List ℕ → List ℕ
  | false, [], R => bumpHead (bumpHead R)
  | true, [], R => 3 :: bumpHead R
  | false, false :: bs, R => retHL true bs (bumpHead R)
  | false, true :: bs, R => retHL true bs (bumpHead (bumpHead R))
  | true, false :: bs, R => retHL false bs (0 :: bumpHead R)
  | true, [true], R => 1 :: 0 :: bumpHead R
  | true, true :: false :: bs, R => retHL true bs (0 :: 0 :: bumpHead R)
  | true, true :: true :: bs, R => retHL true bs (1 :: 0 :: bumpHead R)
def scanHL : Bool → List Bool → List ℕ → Option HighLevelState
  | false, bs, [] => some (.E (retHL false bs [0]))
  | true, bs, [] => some (.E (retHL true bs [0, 0]))
  | m, bs, r :: R =>
    let bm := if m then true :: false :: bs else false :: bs
    if r = 0 then some (.E (retHL false bm R))
    else if r = 1 then some (.E (retHL true bm R))
    else if r = 2 then scanHL false (false :: bm) R
    else if r = 3 then scanHL true bm R
    else none
def highLevelNext : HighLevelState → Option HighLevelState
  | .E R => scanHL false [] R
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH

namespace M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def bumpNE (s : List ℕ) : ℕ × List ℕ :=
  List.casesOn s (0, []) fun a xs => (a + 1, xs)
def peelEL (k : ℕ) (R : List ℕ) : List ℕ :=
  ((fun s => 0 :: bumpHead (bumpHead s))^[k]) R
inductive State where
  | EL (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ)
  | E0 (L R : List ℕ)
  deriving DecidableEq, Repr
def runF : List ℕ → List ℕ → State
  | L, [] =>
    let p := bumpNE L
    .EL p.1 p.2 0 []
  | L, [0] =>
    let p := bumpNE L
    .EL p.1 p.2 2 []
  | L, 0 :: e :: R =>
    let p := bumpNE L
    .EL p.1 p.2 0 (e :: R)
  | L, 1 :: R => runF (0 :: bumpHead L) R
  | L, 2 :: R =>
    let pL := bumpNE (bumpHead (bumpHead L))
    let pR := bumpNE (bumpHead R)
    .EL pL.1 pL.2 pR.1 pR.2
  | L, (d + 3) :: R => .E0 (bumpHead L) (d :: R)
def runE0 : List ℕ → List ℕ → State
  | [], R => runF [0, 0] R
  | [0], R => runF [0, 1, 0] R
  | 0 :: a :: L, R => .EL a L 0 (1 :: R)
  | 1 :: L, R => runE0 L (1 :: R)
  | (a + 2) :: L, R => .EL a L 0 (1 :: R)
def start : State := .EL 1 [] 1 []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .EL a L d R => Cfg.headLeft E (encStack (a :: L)) (encStack (d :: R))
  | .E0 L R => Cfg.headRight E (encStack L) (ListBlank.cons 0 (encStack (0 :: R)))
def next : State → Option State
  | .E0 L R => some (runE0 L R)
  | .EL a L d R =>
    let R₁ := peelEL (a / 4) (d :: R)
    if a % 4 = 0 then
      match L with
      | [] => none
      | [0] =>
        let p := bumpNE R₁
        some (.EL 1 [] (p.1 + 2) p.2)
      | 0 :: b :: L' =>
        let p := bumpNE R₁
        some (.EL b L' (p.1 + 3) p.2)
      | [1] =>
        let p := bumpNE R₁
        some (.E0 [] (p.1 :: p.2))
      | 1 :: c :: L' =>
        let p := bumpNE R₁
        some (runF (0 :: (c + 1) :: L') (p.1 :: p.2))
      | (b + 2) :: L' =>
        let p := bumpNE R₁
        some (.E0 (b :: L') (p.1 :: p.2))
    else if a % 4 = 1 then
      some (runF L (bumpHead (bumpHead R₁)))
    else if a % 4 = 2 then
      let R₂ := bumpHead (bumpHead R₁)
      List.casesOn L (some (.E0 [] R₂)) fun b L' => some (.EL b L' 0 R₂)
    else
      some (.E0 L (bumpHead (bumpHead R₁)))
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
inductive HighLevelState where
  | EL (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def highLevelStart : HighLevelState := .EL 1 [] 1 []
def toState : HighLevelState → State
  | .EL a L d R => .EL a L d R
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)
def countOnes (L : List ℕ) : ℕ × List ℕ :=
  List.rec (motive := fun _ => ℕ × List ℕ) (0, [])
    (fun x xs p => if x = 1 then (p.1 + 1, p.2) else (0, x :: xs)) L
def pushZeroBump (k : ℕ) (L : List ℕ) : List ℕ :=
  ((fun s => 0 :: bumpHead s)^[k]) L
def stepFHead (R' : List ℕ) (ih : List ℕ → HighLevelState) : ℕ → List ℕ → HighLevelState
  | 0, L =>
    let p := bumpNE L
    List.casesOn (motive := fun _ => HighLevelState) R' (.EL p.1 p.2 2 []) fun e R'' =>
      .EL p.1 p.2 0 (e :: R'')
  | 1, L => ih (0 :: bumpHead L)
  | 2, L =>
    let pL := bumpNE (bumpHead (bumpHead L))
    let pR := bumpNE (bumpHead R')
    .EL pL.1 pL.2 pR.1 pR.2
  | d + 3, L =>
    let c := countOnes (bumpHead L)
    List.casesOn (motive := fun _ => HighLevelState) c.2
      (stepFHead R' ih d (pushZeroBump c.1 [0, 0])) fun x Lt =>
        if x = 0 then
          List.casesOn (motive := fun _ => HighLevelState) Lt
            (stepFHead R' ih d (pushZeroBump c.1 [0, 1, 0])) fun a Lt' =>
              .EL a Lt' 0 (1 :: (List.replicate c.1 1 ++ (d :: R')))
        else
          .EL (x - 2) Lt 0 (1 :: (List.replicate c.1 1 ++ (d :: R')))
def runFHL (L R : List ℕ) : HighLevelState :=
  List.rec (motive := fun _ => List ℕ → HighLevelState)
    (fun L =>
      let p := bumpNE L
      .EL p.1 p.2 0 [])
    (fun r R' ih L => stepFHead R' ih r L)
    R L
def runE0HL (L R : List ℕ) : HighLevelState :=
  let c := countOnes L
  List.casesOn (motive := fun _ => HighLevelState) c.2
    (runFHL (pushZeroBump c.1 [0, 0]) R) fun x Lt =>
      if x = 0 then
        List.casesOn (motive := fun _ => HighLevelState) Lt
          (runFHL (pushZeroBump c.1 [0, 1, 0]) R) fun a Lt' =>
            .EL a Lt' 0 (1 :: (List.replicate c.1 1 ++ R))
      else
        .EL (x - 2) Lt 0 (1 :: (List.replicate c.1 1 ++ R))
def highLevelNext : HighLevelState → Option HighLevelState
  | .EL a L d R =>
    let R₁ := peelEL (a / 4) (d :: R)
    if a % 4 = 0 then
      List.casesOn (motive := fun _ => Option HighLevelState) L none fun b Lp =>
        let p := bumpNE R₁
        if b = 0 then
          List.casesOn (motive := fun _ => Option HighLevelState) Lp
            (some (.EL 1 [] (p.1 + 2) p.2)) fun b' L'' =>
              some (.EL b' L'' (p.1 + 3) p.2)
        else if b = 1 then
          List.casesOn (motive := fun _ => Option HighLevelState) Lp
            (some (runE0HL [] (p.1 :: p.2))) fun c L'' =>
              some (runFHL (0 :: (c + 1) :: L'') (p.1 :: p.2))
        else
          some (runE0HL ((b - 2) :: Lp) (p.1 :: p.2))
    else
      let R₂ := bumpHead (bumpHead R₁)
      if a % 4 = 1 then
        some (runFHL L R₂)
      else if a % 4 = 2 then
        List.casesOn (motive := fun _ => Option HighLevelState) L
          (some (runE0HL [] R₂)) fun b L' =>
            some (.EL b L' 0 R₂)
      else
        some (runE0HL L R₂)
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by sorry
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart := by sorry
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart := by sorry
end M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD

namespace M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
def bump1 (s : List ℕ) : ℕ × List ℕ :=
  List.casesOn s (0, []) fun r xs => (r + 1, xs)
def bump2 (s : List ℕ) : ℕ × List ℕ :=
  List.casesOn s (1, []) fun c xs => (c + 2, xs)
inductive State where
  | CR (a b : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr
def stepZero (b d : ℕ) (L R : List ℕ) : State :=
  let pL := bump2 L
  if b = 0 then
    let pR := bump1 R
    .CR (d + 1) pL.1 pL.2 pR.1 pR.2
  else if b = 1 then
    .CR 0 pL.1 pL.2 (d + 1) R
  else
    .CR (b - 2) pL.1 pL.2 0 (d :: R)
def stepOne (b : ℕ) (L R : List ℕ) : State :=
  List.casesOn R (.CR 0 (b + 5) L 0 []) fun r₀ R₂ =>
    Nat.casesOn r₀
      (List.casesOn R₂ (.CR 0 (b + 5) L 0 []) fun r₂ R₃ =>
        let pR := bump1 R₃
        .CR (r₂ + 1) (b + 5) L pR.1 pR.2)
      fun e =>
        let pR := bump1 R₂
        .CR e (b + 5) L pR.1 pR.2
def start : State := .CR 0 0 [] 0 []
def encode : State → Cfg (Fin 2) (Fin 6)
  | .CR a b L d R =>
    Cfg.headRight C (encStack (a :: b :: L))
      (ListBlank.cons 0 (ListBlank.append (([1] : List (Fin 2)) ^ d)
        (ListBlank.cons 0 (encStack R))))
def next : State → Option State
  | .CR a b L 0 R =>
    let q := a / 3
    let b₁ := b + 2 * q
    let R₁ := bumpHeadBy q R
    if a % 3 = 0 then
      some (stepZero b₁ 0 L R₁)
    else if a % 3 = 1 then
      some (stepOne b₁ L R₁)
    else
      let pR := bump1 R₁
      some (.CR 0 (b₁ + 2) L (pR.1 + 1) pR.2)
  | .CR 0 b L (d + 1) R => some (stepZero b (d + 1) L R)
  | .CR 1 _ _ (_ + 1) _ => none
  | .CR (a + 2) b L (d + 1) R =>
    let pR := bump1 R
    some (.CR (d + 1) (a + 1) (b :: L) pR.1 pR.2)
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA

namespace M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA

namespace M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem has_stack_reduction : HasStackReduction target := by sorry
end M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD

namespace M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
inductive Sep where
  | s1
  | s2
  | s3
  | s4
  deriving DecidableEq, Repr
def encSep : Sep → List (Fin 2)
  | .s1 => [0]
  | .s2 => [0, 0]
  | .s3 => [0, 0, 0]
  | .s4 => [0, 0, 0, 0]
def encStack : List (ℕ × Sep) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: xs =>
    ListBlank.append (([1] : List (Fin 2)) ^ (a + 1))
      (ListBlank.append (encSep b) (encStack xs))
inductive State where
  | M0 (L R : List (ℕ × Sep))
  deriving DecidableEq, Repr
def bumpHead : List (ℕ × Sep) → List (ℕ × Sep)
  | [] => [(0, .s1)]
  | (a, b) :: xs => (a + 1, b) :: xs
def tailAsRight : List (ℕ × Sep) → List (ℕ × Sep)
  | [] => [(0, .s1)]
  | (a, b) :: xs => (a, b) :: xs
def rightAsTail : List (ℕ × Sep) → List (ℕ × Sep)
  | [] => []
  | (a, b) :: xs => (a + 1, b) :: xs
def pushZeroSep (b : Sep) : List (ℕ × Sep) → List (ℕ × Sep)
  | [] => []
  | (a, b') :: xs => (0, b) :: (a, b') :: xs
def peelSep : Sep → List (ℕ × Sep) → List (ℕ × Sep)
  | _, [] => []
  | .s1, (a, b') :: xs => (a + 1, b') :: xs
  | .s2, (a, b') :: xs => (0, .s1) :: (a, b') :: xs
  | .s3, (a, b') :: xs => (0, .s2) :: (a, b') :: xs
  | .s4, (a, b') :: xs => (0, .s3) :: (a, b') :: xs
def peelInner : Sep → List (ℕ × Sep) → List (ℕ × Sep)
  | _, [] => [(0, .s1)]
  | .s2, (a₂, b₂) :: rs => (a₂ + 1, b₂) :: rs
  | .s3, (a₂, b₂) :: rs => (0, .s1) :: (a₂, b₂) :: rs
  | _, (a₂, b₂) :: rs => (0, .s2) :: (a₂, b₂) :: rs
def popRD : Sep → List (ℕ × Sep) → List (ℕ × Sep)
  | .s1, R => rightAsTail (tailAsRight R)
  | .s2, R => (0, .s1) :: tailAsRight R
  | .s3, R => (0, .s2) :: tailAsRight R
  | .s4, R => (0, .s3) :: tailAsRight R
def sepParity : Sep → ℕ
  | .s1 => 0
  | .s2 => 1
  | .s3 => 0
  | .s4 => 1
def weightR : List (ℕ × Sep) → ℕ
  | [] => 0
  | (a, b) :: rs => if rs.isEmpty then a else a + sepParity b + weightR rs
inductive FState where
  | f00
  | f01
  | f02
  | f03
  | f04
  | f05
  deriving DecidableEq, Repr
inductive Stage3Mode where
  | q0
  | qz
  | qz1
  deriving DecidableEq, Repr
def stepBit0 (runZ1 : List (ℕ × Sep) → Option (FState × List (ℕ × Sep))) :
    FState × List (ℕ × Sep) → Option (FState × List (ℕ × Sep))
  | (.f00, R₁) => some (.f01, R₁)
  | (.f01, R₁) => some (.f02, bumpHead R₁)
  | (.f02, R₁) => runZ1 R₁
  | (.f03, R₁) => some (.f04, R₁)
  | (.f04, R₁) => some (.f00, (0, .s1) :: (0, .s1) :: R₁)
  | (.f05, R₁) => some (.f00, (0, .s1) :: (0, .s1) :: R₁)
def stepBit1 (runZ : List (ℕ × Sep) → Option (FState × List (ℕ × Sep))) :
    FState × List (ℕ × Sep) → Option (FState × List (ℕ × Sep))
  | (.f00, R₁) => runZ R₁
  | (.f01, R₁) => some (.f03, R₁)
  | (.f02, R₁) => some (.f00, (0, .s1) :: R₁)
  | (.f03, R₁) => some (.f05, R₁)
  | (.f04, R₁) => some (.f00, (0, .s3) :: R₁)
  | (.f05, _) => none
def evalQ0Aux
    (runZ runZ1 : List (ℕ × Sep) → Option (FState × List (ℕ × Sep))) :
    List (ℕ × Sep) → Option (FState × List (ℕ × Sep))
  | [] => some (.f00, [(0, .s1)])
  | (0, .s1) :: Rt =>
    if Rt.isEmpty then
      some (.f00, (0, .s1) :: peelInner .s1 [])
    else
      ((evalQ0Aux runZ runZ1 Rt).bind (stepBit0 runZ1)).bind (stepBit1 runZ)
  | (0, .s2) :: Rt => some (.f00, (0, .s1) :: peelInner .s2 Rt)
  | (0, .s3) :: Rt => some (.f00, (0, .s1) :: peelInner .s3 Rt)
  | (0, .s4) :: Rt => some (.f00, (0, .s1) :: peelInner .s4 Rt)
  | (1, .s1) :: Rt =>
    if Rt.isEmpty then
      (runZ1 (peelInner .s1 [])).bind (stepBit1 runZ)
    else
      ((runZ Rt).bind (stepBit0 runZ1)).bind (stepBit1 runZ)
  | (1, .s2) :: Rt => (runZ1 (peelInner .s2 Rt)).bind (stepBit1 runZ)
  | (1, .s3) :: Rt => (runZ1 (peelInner .s3 Rt)).bind (stepBit1 runZ)
  | (1, .s4) :: Rt => (runZ1 (peelInner .s4 Rt)).bind (stepBit1 runZ)
  | (_ + 2, _) :: _ => none
def evalStage3 : ℕ → Stage3Mode → List (ℕ × Sep) → Option (FState × List (ℕ × Sep))
  | 0, _, _ => some (.f00, [(0, .s1)])
  | fuel + 1, m, R =>
    let runZ := evalStage3 fuel .qz
    let runZ1 := evalStage3 fuel .qz1
    let res0 := evalQ0Aux runZ runZ1 R
    match m with
    | .q0 => res0
    | .qz => res0.bind (stepBit0 runZ1)
    | .qz1 => (res0.bind (stepBit0 runZ1)).bind (stepBit1 runZ)
def exitF (L₂ : List (ℕ × Sep)) : FState × List (ℕ × Sep) → State
  | (.f00, R) => .M0 ((0, .s4) :: tailAsRight L₂) ((0, .s1) :: R)
  | (.f01, R) => .M0 ((0, .s1) :: (0, .s3) :: tailAsRight L₂) (rightAsTail (bumpHead R))
  | (.f02, R) => .M0 ((0, .s1) :: (0, .s4) :: tailAsRight L₂) (rightAsTail R)
  | (.f03, R) => .M0 ((0, .s1) :: (0, .s3) :: tailAsRight L₂) ((0, .s2) :: R)
  | (.f04, R) => .M0 ((0, .s1) :: (0, .s4) :: tailAsRight L₂) ((0, .s2) :: R)
  | (.f05, R) => .M0 ((0, .s1) :: (0, .s4) :: tailAsRight L₂) ((0, .s2) :: R)
def stepD : Sep → List (ℕ × Sep) → List (ℕ × Sep) → Option State
  | c, [], R => some (.M0 [(0, .s1), (0, .s1)] (popRD c R))
  | c, (0, .s1) :: [], R => some (.M0 [(0, .s1), (0, .s1)] (popRD c R))
  | c, (0, .s1) :: (0, .s1) :: L₂, R =>
    if L₂.isEmpty then
      some (.M0 [] ((0, .s1) :: (0, c) :: tailAsRight R))
    else
      stepD .s3 L₂ ((0, c) :: tailAsRight R)
  | c, (0, .s1) :: (0, .s2) :: L₂, R =>
    some (.M0 (pushZeroSep .s1 L₂) ((0, .s1) :: (0, c) :: tailAsRight R))
  | c, (0, .s1) :: (0, .s3) :: L₂, R =>
    some (.M0 (pushZeroSep .s2 L₂) ((0, .s1) :: (0, c) :: tailAsRight R))
  | c, (0, .s1) :: (0, .s4) :: L₂, R =>
    some (.M0 (pushZeroSep .s3 L₂) ((0, .s1) :: (0, c) :: tailAsRight R))
  | c, (0, .s1) :: (1, .s1) :: L₂, R =>
    some (.M0 (pushZeroSep .s2 L₂) ((1, c) :: tailAsRight R))
  | c, (0, .s1) :: (1, .s2) :: L₂, R =>
    some (.M0 (pushZeroSep .s3 L₂) ((1, c) :: tailAsRight R))
  | c, (0, .s1) :: (1, .s3) :: L₂, R =>
    some (.M0 (pushZeroSep .s4 L₂) ((1, c) :: tailAsRight R))
  | c, (0, .s1) :: (1, .s4) :: L₂, R =>
    if L₂.isEmpty then
      some (.M0 [] ((1, c) :: tailAsRight R))
    else
      let rP := (0, c) :: tailAsRight R
      exitF L₂ <$> evalStage3 (weightR rP + 1) .q0 rP
  | c, (0, .s1) :: (a₂ + 2, b₂) :: L₂, R =>
    some (.M0 ((0, .s1) :: (a₂, b₂) :: L₂) ((1, c) :: tailAsRight R))
  | c, (0, .s2) :: L₁, R =>
    some (.M0 ((0, .s1) :: peelInner .s2 L₁) (popRD c R))
  | c, (0, .s3) :: L₁, R =>
    some (.M0 ((0, .s1) :: peelInner .s3 L₁) (popRD c R))
  | c, (0, .s4) :: L₁, R =>
    some (.M0 ((0, .s1) :: peelInner .s4 L₁) (popRD c R))
  | c, (1, b₁) :: L₁, R =>
    some (.M0 (peelSep b₁ L₁) ((1, c) :: tailAsRight R))
  | _, (_ + 2, _) :: _, _ => none
def start : State := .M0 [(0, .s1), (0, .s1)] [(1, .s1)]
def encode : State → Cfg (Fin 2) (Fin 6)
  | .M0 L R =>
    Cfg.headRight SixState.A (encStack L).tail (ListBlank.cons 0 (encStack R).tail)
def next : State → Option State
  | .M0 L [] => stepD .s1 L []
  | .M0 L ((0, bR) :: Rt) => stepD .s1 L (peelSep bR Rt)
  | .M0 L ((1, bR) :: Rt) => some (.M0 ((0, .s1) :: tailAsRight L) (peelSep bR Rt))
  | .M0 L ((2, bR) :: Rt) => some (.M0 ((0, .s2) :: tailAsRight L) (peelSep bR Rt))
  | .M0 _ ((_ + 3, _) :: _) => none
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA

namespace BB6.HardnessEvidence
namespace M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA
open BusyBeaver.M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA
theorem halting_state_witness : next (.S6 2) = none := by sorry
theorem halting_state_witness_17 : next (.S6 17) = none := by sorry
theorem halting_state_witness_25 : next (.S6 25) = none := by sorry
theorem halting_residue_class (a k : ℕ) : next_HubTail_r_3 a (5 * k + 3) = none := by sorry
end M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA

namespace M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE
open BusyBeaver.M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE
theorem halting_state_witness : highLevelNext (.P_1 1 2) = none := by sorry
theorem halting_residue_class (k : ℕ) : highLevelNext (.P_1 (2 * k + 1) 2) = none := by sorry
theorem halting_residue_class_iff (a : ℕ) : highLevelNext (.P_1 a 2) = none ↔ a % 2 = 1 := by sorry
end M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE

namespace M_1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_HHH0RE
open BusyBeaver.M_1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_HHH0RE
theorem halting_state_witness : highLevelNext (.D false 0 2) = none := by sorry
theorem halting_residue_class (a : ℕ) : highLevelNext (.D false a (2 * a + 2)) = none := by sorry
theorem halting_residue_class_true (a : ℕ) : highLevelNext (.D true a (2 * a + 2)) = none :=
  by sorry
theorem halting_residue_class_two_step (a : ℕ) :
    highLevelNext (.D true a (6 * a + 16)) = none := by sorry
end M_1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_HHH0RE

namespace M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE
open BusyBeaver.M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE
theorem halting_state_witness : highLevelNext (.D 0 2) = none := by sorry
theorem halting_residue_class (a : ℕ) : highLevelNext (.D a (2 * a + 2)) = none := by sorry
theorem halting_residue_class_two_step (a : ℕ) : highLevelNext (.D a (6 * a + 12)) = none :=
  by sorry
end M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE

namespace M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA
open BusyBeaver.M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA
theorem halting_state_witness : highLevelNext (.C 1 8) = none := by sorry
theorem halting_residue_class (a : ℕ) : highLevelNext (.C (a + 1) (2 * a + 8)) = none := by sorry
theorem halting_residue_class' (a : ℕ) : highLevelNext (.C (a + 1) (2 * a + 10)) = none := by sorry
theorem halting_residue_class_odd (j : ℕ) : highLevelNext (.C (j + 3) (2 * j + 1)) = none :=
  by sorry
theorem halting_residue_class_odd' (j : ℕ) : highLevelNext (.C (j + 4) (2 * j + 1)) = none :=
  by sorry
end M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA

namespace M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE
open BusyBeaver.M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE
theorem halting_state_witness : highLevelNext (.C 0 0 false) = none := by sorry
theorem halting_residue_class (a : ℕ) (p : Bool) : highLevelNext (.C a a p) = none := by sorry
theorem halting_residue_class' (a : ℕ) (p : Bool) : highLevelNext (.C a (a + 1) p) = none :=
  by sorry
end M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE

namespace M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA
open BusyBeaver.M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA
theorem halting_state_witness : highLevelNext (.E false 1 1) = none := by sorry
theorem halting_residue_class (p : Bool) (j : ℕ) : highLevelNext (.E p (2 * j + 1) 1) = none :=
  by sorry
end M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA


namespace M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE
open BusyBeaver.M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE
theorem halting_state_witness : highLevelNext (.C0 0 1) = none := by sorry
theorem halting_state_witness_C1 : highLevelNext (.C1 0 0 0) = none := by sorry
theorem halting_residue_class (k : ℕ) : highLevelNext (.C0 (k + 1) (2 * k + 3)) = none := by sorry
end M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE

namespace M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD
open BusyBeaver.M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD
theorem halting_state_witness : highLevelNext (.C 0 2) = none := by sorry
theorem halting_residue_class (b : ℕ) : highLevelNext (.C b (b + 2)) = none := by sorry
end M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD

namespace M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD
open BusyBeaver.M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD
theorem halting_state_witness : highLevelNext (.S false 2 1) = none := by sorry
theorem halting_residue_class (q : ℕ) : highLevelNext (.S false (3 * q + 2) (q + 1)) = none :=
  by sorry
theorem halting_residue_class_hat (q : ℕ) :
    highLevelNext (.S true (3 * q + 2) (q + 2)) = none := by sorry
end M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD

namespace M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB
open BusyBeaver.M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB
theorem halting_state_witness : highLevelNext (.P 0 2) = none := by sorry
theorem halting_residue_class (b : ℕ) : highLevelNext (.P b (b + 2)) = none := by sorry
theorem halting_residue_class_iff (b c : ℕ) : highLevelNext (.P b c) = none ↔ c = b + 2 := by sorry
end M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB

namespace M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
theorem halting_state_witness : highLevelNext (.D 1 0) = none := by sorry
theorem halting_residue_class (a d : ℕ) (ha : a % 2 = 1) (had : a < d + 3) :
    highLevelNext (.D a d) = none := by sorry
theorem halting_residue_class_diag (k : ℕ) : highLevelNext (.D (2 * k + 1) (2 * k + 1)) = none :=
  by sorry
end M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

namespace M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE
open BusyBeaver.M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE
theorem halting_state_witness : highLevelNext (.E 0 2) = none := by sorry
theorem halting_residue_class (b : ℕ) : highLevelNext (.E b (2 * b + 2)) = none := by sorry
theorem halting_residue_class_iff (b d : ℕ) : highLevelNext (.E b d) = none ↔ d = 2 * b + 2 :=
  by sorry
end M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE

namespace M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD
open BusyBeaver.M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD
theorem halting_state_witness : next (.E 0 0 6) = none := by sorry
theorem halting_residue_class (a : ℕ) : next (.E a 0 6) = none := by sorry
theorem halting_residue_class_multi_step (a b : ℕ) : CollatzHalts next (.E a b (2 * b + 6)) :=
  by sorry
end M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD

namespace M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD
open BusyBeaver.M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD
theorem halting_state_witness : highLevelNext (.C 0 0) = none := by sorry
theorem halting_residue_class (a : ℕ) : highLevelNext (.C a 0) = none := by sorry
theorem halting_residue_class_two_step (a : ℕ) :
    (highLevelNext (.C a (a / 2 + 4))).bind highLevelNext = none := by sorry
end M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD

namespace M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA
open BusyBeaver.M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA
theorem halting_state_witness : highLevelNext (.C 0 1) = none := by sorry
theorem halting_residue_class (a : ℕ) : highLevelNext (.C a 1) = none := by sorry
theorem halting_residue_class_two_step (a : ℕ) :
    (highLevelNext (.C a (2 * a + 3))).bind highLevelNext = none := by sorry
end M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA

namespace M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA
open BusyBeaver.M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA
theorem halting_state_witness : highLevelNext (.D 0 0 []) = none := by sorry
theorem halting_residue_class (m : ℕ) :
    highLevelNext (.D 0 (2 ^ (m + 1) - 2) []) = none := by sorry
end M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA

namespace M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA
open BusyBeaver.M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA
theorem halting_state_witness : highLevelNext (.F 0 0 [] 1 []) = none := by sorry
theorem halting_residue_class (L : List ℕ) : highLevelNext (.F 0 0 L 1 []) = none := by sorry
end M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA

namespace M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF
open BusyBeaver.M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF
theorem halting_state_witness : highLevelNext (.C 0 []) = none := by sorry
theorem halting_residue_class (m : ℕ) : highLevelNext (.C (2 ^ m - 1) []) = none := by sorry
end M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF

namespace M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB
open BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB
theorem halting_state_witness : highLevelNext (.C 0 []) = none := by sorry
theorem halting_residue_class (m : ℕ) : highLevelNext (.C (2 ^ (m + 1) - 2) []) = none := by sorry
end M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB

namespace M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA
open BusyBeaver.M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA
theorem halting_state_witness : next (.CR 1 0 [] 1 []) = none := by sorry
theorem halting_residue_class (b : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) :
    next (.CR 1 b L (d + 1) R) = none := by sorry
theorem halting_residue_class_two_step (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (next (.CR (a + 2) b L 1 (r :: R))).bind next = none := by sorry
end M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA

namespace M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD
open BusyBeaver.M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD
theorem halting_state_witness : highLevelNext (.EL 0 [] 0 []) = none := by sorry
theorem halting_residue_class (k d : ℕ) (R : List ℕ) :
    highLevelNext (.EL (4 * k) [] d R) = none := by sorry
end M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD
end BB6.HardnessEvidence

end BusyBeaver

namespace BusyBeaver.M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH

namespace BusyBeaver.M_1RB0LB_0LC0RE_1LA1LD_0LB1LD_1RA0RF_1RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0LC0RE_1LA1LD_0LB1LD_1RA0RF_1RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LB_0LC0RE_1LA1LD_0LB1LD_1RA0RF_1RAHHH

namespace BusyBeaver.M_1RB0LB_0LC0RE_1LA1LD_0LB1LF_1RA1RD_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0LC0RE_1LA1LD_0LB1LF_1RA1RD_0LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LB_0LC0RE_1LA1LD_0LB1LF_1RA1RD_0LBHHH

namespace BusyBeaver.M_1RB0LB_0LC0RE_1LA1LD_0LB1RF_1RA1RD_HHH1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0LC0RE_1LA1LD_0LB1RF_1RA1RD_HHH1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LB_0LC0RE_1LA1LD_0LB1RF_1RA1RD_HHH1LC

namespace BusyBeaver.M_1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LBHHH

namespace BusyBeaver.M_1RB0LD_1LC0RD_1RE0RA_1LE0RF_1LA1RC_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC0RD_1RE0RA_1LE0RF_1LA1RC_0LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LD_1LC0RD_1RE0RA_1LE0RF_1LA1RC_0LBHHH

namespace BusyBeaver.M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE

namespace BusyBeaver.M_1RB0LE_0RC0RB_1LD0LD_1RA1LC_HHH1LF_1LA0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RB_1LD0LD_1RA1LC_HHH1LF_1LA0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LE_0RC0RB_1LD0LD_1RA1LC_HHH1LF_1LA0LC

namespace BusyBeaver.M_1RB0LF_1RCHHH_1LD0RF_1RA0LE_0LD1LD_0RD0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RCHHH_1LD0RF_1RA0LE_0LD1LD_0RD0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LF_1RCHHH_1LD0RF_1RA0LE_0LD1LD_0RD0RB

namespace BusyBeaver.M_1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0LF_0RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0LF_0RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0LF_0RAHHH

namespace BusyBeaver.M_1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_HHH0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_HHH0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_HHH0RA

namespace BusyBeaver.M_1RB0RC_1LC1RF_1RA1LD_1RD0LE_1LD1LC_0REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RF_1RA1LD_1RD0LE_1LD1LC_0REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC1RF_1RA1LD_1RD0LE_1LD1LC_0REHHH

namespace BusyBeaver.M_1RB0RC_1RC0LD_1LD1RA_1LF0LE_HHH0RD_1LB0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1RC0LD_1LD1RA_1LF0LE_HHH0RD_1LB0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RC_1RC0LD_1LD1RA_1LF0LE_HHH0RD_1LB0LA

namespace BusyBeaver.M_1RB0RD_1LC0RA_HHH1RD_1RA1LE_1RC0LF_1LE0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0RA_HHH1RD_1RA1LE_1RC0LF_1LE0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RD_1LC0RA_HHH1RD_1RA1LE_1RC0LF_1LE0LB

namespace BusyBeaver.M_1RB0RD_1LC1RE_1LA0LD_0RE0RF_1LC1RA_0LEHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC1RE_1LA0LD_0RE0RF_1LC1RA_0LEHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RD_1LC1RE_1LA0LD_0RE0RF_1LC1RA_0LEHHH

namespace BusyBeaver.M_1RB0RD_1RC0LC_1RE1RA_0LD1LA_0LF0LD_0REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RC0LC_1RE1RA_0LD1LA_0LF0LD_0REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RD_1RC0LC_1RE1RA_0LD1LA_0LF0LD_0REHHH

namespace BusyBeaver.M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH

namespace BusyBeaver.M_1RB0RE_1RC0RA_0LD0RB_1LA0LE_1LC1LF_0LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RA_0LD0RB_1LA0LE_1LC1LF_0LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RE_1RC0RA_0LD0RB_1LA0LE_1LC1LF_0LCHHH

namespace BusyBeaver.M_1RB0RF_0RC1RD_0LDHHH_1LE1RA_1LA0LF_0RD0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0RC1RD_0LDHHH_1LE1RA_1LA0LF_0RD0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RF_0RC1RD_0LDHHH_1LE1RA_1LA0LF_0RD0RC

namespace BusyBeaver.M_1RB0RF_1LC1RE_1LD0LC_0LE0RE_1RA1LD_1RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RE_1LD0LC_0LE0RE_1RA1LD_1RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RE_1LD0LC_0LE0RE_1RA1LD_1RBHHH

namespace BusyBeaver.M_1RB0RF_1RC0RB_1LD1RA_1LE0LD_1RB0LA_0LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RB_1LD1RA_1LE0LD_1RB0LA_0LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC0RB_1LD1RA_1LE0LD_1RB0LA_0LDHHH

namespace BusyBeaver.M_1RB1LA_0LB1LC_1RD0LD_0LA0RE_1RC1RF_0LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_0LB1LC_1RD0LD_0LA0RE_1RC1RF_0LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1LA_0LB1LC_1RD0LD_0LA0RE_1RC1RF_0LDHHH

namespace BusyBeaver.M_1RB1LC_1RC1RE_0LF1RD_0RA0LD_HHH1RC_1LA0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1RC1RE_0LF1RD_0RA0LD_HHH1RC_1LA0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1LC_1RC1RE_0LF1RD_0RA0LD_HHH1RC_1LA0LA

namespace BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_1RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_1RCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_1RCHHH

namespace BusyBeaver.M_1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LBHHH

namespace BusyBeaver.M_1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RCHHH_1LD0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RCHHH_1LD0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RCHHH_1LD0RA

namespace BusyBeaver.M_1RB1RC_1LC1RD_1LD0LE_1LA0LD_0LB1RF_HHH0LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC1RD_1LD0LE_1LA0LD_0LB1RF_HHH0LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RC_1LC1RD_1LD0LE_1LA0LD_0LB1RF_HHH0LF

namespace BusyBeaver.M_1RB1RE_1LC0LB_1LD1LC_0RA1RF_1RD1RE_HHH1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0LB_1LD1LC_0RA1RF_1RD1RE_HHH1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RE_1LC0LB_1LD1LC_0RA1RF_1RD1RE_HHH1LB

namespace BusyBeaver.M_1RB1RE_1LC0RC_0RA0LD_1LB1LE_0RC1LF_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RC_0RA0LD_1LB1LE_0RC1LF_HHH1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RE_1LC0RC_0RA0LD_1LB1LE_0RC1LF_HHH1RA

namespace BusyBeaver.M_1RB1RE_1RC1LE_1LD0RA_1LF0LA_1LB0LC_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1RC1LE_1LD0RA_1LF0LA_1LB0LC_HHH1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RE_1RC1LE_1LD0RA_1LF0LA_1LB0LC_HHH1RA

namespace BusyBeaver.M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH

namespace BusyBeaver.M_1RB1RF_1LC0RA_HHH0LD_1RE1LD_0LF0LB_1RA1LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RA_HHH0LD_1RE1LD_0LF0LB_1RA1LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1RF_1LC0RA_HHH0LD_1RE1LD_0LF0LB_1RA1LE

namespace BusyBeaver.M_1RBHHH_1LC1RE_1LA0LD_0RE1LC_1LC1RF_1RB0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC1RE_1LA0LD_0RE1LC_1LC1RF_1RB0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC1RE_1LA0LD_0RE1LC_1LC1RF_1RB0RD

namespace BusyBeaver.M_1RB0LA_0LC0RB_1RA0RD_1LE0LD_1LFHHH_1LA1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0LC0RB_1RA0RD_1LE0LD_1LFHHH_1LA1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LA_0LC0RB_1RA0RD_1LE0LD_1LFHHH_1LA1LC

namespace BusyBeaver.M_1RB0LA_0RC1LE_0RD1RE_1LA1RF_1RB0LD_1RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC1LE_0RD1RE_1LA1RF_1RB0LD_1RCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LA_0RC1LE_0RD1RE_1LA1RF_1RB0LD_1RCHHH

namespace BusyBeaver.M_1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_1RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_1RCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_1RCHHH

namespace BusyBeaver.M_1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_HHH1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_HHH1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_HHH1RD

namespace BusyBeaver.M_1RB0LC_0LC1RE_1LD1LC_1LA1RD_HHH1RF_0RA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0LC1RE_1LD1LC_1LA1RD_HHH1RF_0RA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_0LC1RE_1LD1LC_1LA1RD_HHH1RF_0RA0RF

namespace BusyBeaver.M_1RB0LC_1LA0RE_0RD0LA_1RE1RA_0LD1RF_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA0RE_0RD0LA_1RE1RA_0LD1RF_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LA0RE_0RD0LA_1RE1RA_0LD1RF_0RBHHH

namespace BusyBeaver.M_1RB0LC_1LA0RE_0RD1LF_1LC1LB_0LD0RB_0LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA0RE_0RD1LF_1LC1LB_0LD0RB_0LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LA0RE_0RD1LF_1LC1LB_0LD0RB_0LAHHH

namespace BusyBeaver.M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF

namespace BusyBeaver.M_1RB0LC_1LC0RE_1LA1LD_1LA1LB_0RF1RA_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1LA1LD_1LA1LB_0RF1RA_HHH0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RE_1LA1LD_1LA1LB_0RF1RA_HHH0RE

namespace BusyBeaver.M_1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LCHHH

namespace BusyBeaver.M_1RB0LC_1RC0RA_1RD0RF_0LEHHH_1LB1LA_1LD1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RA_1RD0RF_0LEHHH_1LB1LA_1LD1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1RC0RA_1RD0RF_0LEHHH_1LB1LA_1LD1RA

namespace BusyBeaver.M_1RB0LD_1LC1RB_0LA0LD_1LE0RB_1RF0RE_HHH0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC1RB_0LA0LD_1LE0RB_1RF0RE_HHH0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LD_1LC1RB_0LA0LD_1LE0RB_1RF0RE_HHH0RD

namespace BusyBeaver.M_1RB0LD_1RC0RA_1RD1RF_1LA0LE_1RE1LD_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RA_1RD1RF_1LA0LE_1RE1LD_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RA_1RD1RF_1LA0LE_1RE1LD_0RBHHH

namespace BusyBeaver.M_1RB0LD_1RC0RE_1LD0RE_1LA0LA_1RB1RF_1RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RE_1LD0RE_1LA0LA_1RB1RF_1RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RE_1LD0RE_1LA0LA_1RB1RF_1RBHHH

namespace BusyBeaver.M_1RB0LD_1RC1RF_0RD1RA_1LE1RC_0LA0LD_0RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RF_0RD1RA_1LE1RC_0LA0LD_0RCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LD_1RC1RF_0RD1RA_1LE1RC_0LA0LD_0RCHHH

namespace BusyBeaver.M_1RB0LE_1LC1RA_HHH1LD_0RB1LF_1RD1LA_0LA0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC1RA_HHH1LD_0RB1LF_1RD1LA_0LA0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1LC1RA_HHH1LD_0RB1LF_1RD1LA_0LA0RD

namespace BusyBeaver.M_1RB0LE_1LC1RD_1LA0LC_1RA1RE_0RF0RB_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC1RD_1LA0LC_1RA1RE_0RF0RB_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1LC1RD_1LA0LC_1RA1RE_0RF0RB_1LCHHH

namespace BusyBeaver.M_1RB0LE_1RC0LF_0LD0RC_1RA1LD_1LB0LE_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0LF_0LD0RC_1RA1LD_1LB0LE_HHH0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1RC0LF_0LD0RC_1RA1LD_1LB0LE_HHH0RE

namespace BusyBeaver.M_1RB0LE_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH

namespace BusyBeaver.M_1RB0LE_1RC1LA_1LD1RE_1LB0LD_1RF0RC_1RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC1LA_1LD1RE_1LB0LD_1RF0RC_1RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1RC1LA_1LD1RE_1LB0LD_1RF0RC_1RBHHH

namespace BusyBeaver.M_1RB0LE_1RCHHH_0RD0RB_1RE0LA_1RF0LF_1LD1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RCHHH_0RD0RB_1RE0LA_1RF0LF_1LD1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RB_1RE0LA_1RF0LF_1LD1RF

namespace BusyBeaver.M_1RB0LF_0RCHHH_1RD0RA_1LE0RC_0LA0LE_1LE1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0RCHHH_1RD0RA_1LE0RC_0LA0LE_1LE1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LF_0RCHHH_1RD0RA_1LE0RC_0LA0LE_1LE1LB

namespace BusyBeaver.M_1RB0RA_0LC0LA_1RF1LD_1LE0LD_1LC1LF_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0LC0LA_1RF1LD_1LE0LD_1LC1LF_HHH1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_0LC0LA_1RF1LD_1LE0LD_1LC1LF_HHH1RA

namespace BusyBeaver.M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA

namespace BusyBeaver.M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA

namespace BusyBeaver.M_1RB0RA_0RC0RE_0LDHHH_1LE1LD_1LF0LD_1RA0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0RC0RE_0LDHHH_1LE1LD_1LF0LD_1RA0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_0RC0RE_0LDHHH_1LE1LD_1LF0LD_1RA0RD

namespace BusyBeaver.M_1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF0LA_HHH0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF0LA_HHH0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF0LA_HHH0RA

namespace BusyBeaver.M_1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LB_HHH0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LB_HHH0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LB_HHH0RA

namespace BusyBeaver.M_1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LB_1RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LB_1RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LB_1RAHHH

namespace BusyBeaver.M_1RB0RA_1LC0LF_1LE0LD_1LBHHH_1RA1LB_0LB0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0LF_1LE0LD_1LBHHH_1RA1LB_0LB0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0LF_1LE0LD_1LBHHH_1RA1LB_0LB0RC

namespace BusyBeaver.M_1RB0RA_1LC0LF_1LE0LD_1LBHHH_1RA1LB_0LD0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0LF_1LE0LD_1LBHHH_1RA1LB_0LD0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0LF_1LE0LD_1LBHHH_1RA1LB_0LD0RC

namespace BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_0LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_0LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_0LCHHH

namespace BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LBHHH

namespace BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LCHHH

namespace BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_1LDHHH

namespace BusyBeaver.M_1RB0RA_1LC0RE_0LC0LD_1RD1LB_0RF1RA_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RE_0LC0LD_1RD1LB_0RF1RA_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RE_0LC0LD_1RD1LB_0RF1RA_0RBHHH

namespace BusyBeaver.M_1RB0RA_1LC0RE_1LD0LC_1RA0LB_1RA0RF_1LEHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RE_1LD0LC_1RA0LB_1RA0RF_1LEHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RE_1LD0LC_1RA0LB_1RA0RF_1LEHHH

namespace BusyBeaver.M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH

namespace BusyBeaver.M_1RB0RA_1RC0LE_1LD0RA_HHH1LE_0RE0LF_1LB1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0LE_1LD0RA_HHH1LE_0RE0LF_1LB1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1RC0LE_1LD0RA_HHH1LE_0RE0LF_1LB1LC

namespace BusyBeaver.M_1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_0LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_0LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_0LCHHH

namespace BusyBeaver.M_1RB0RA_1RC0RC_1LD1RF_HHH1LE_1RF0LF_1RA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RC_1LD1RF_HHH1LE_1RF0LF_1RA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RC_1LD1RF_HHH1LE_1RF0LF_1RA0LE

namespace BusyBeaver.M_1RB0RA_1RC0RD_1LD1LE_1LF0LC_0LDHHH_1RA1LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RD_1LD1LE_1LF0LC_0LDHHH_1RA1LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RD_1LD1LE_1LF0LC_0LDHHH_1RA1LD

namespace BusyBeaver.M_1RB0RA_1RC0RE_1RDHHH_1LE1LD_1LF0LD_1RA1LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RE_1RDHHH_1LE1LD_1LF0LD_1RA1LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RE_1RDHHH_1LE1LD_1LF0LD_1RA1LE

namespace BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LAHHH

namespace BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LBHHH

namespace BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_1LEHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_1LEHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_1LEHHH

namespace BusyBeaver.M_1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LD_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LD_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LD_1LCHHH

namespace BusyBeaver.M_1RB0RB_1RC1LC_0LD1RA_1LF1LE_0LA1LC_1LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1RC1LC_0LD1RA_1LF1LE_0LA1LC_1LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RB_1RC1LC_0LD1RA_1LF1LE_0LA1LC_1LBHHH

namespace BusyBeaver.M_1RB0RC_1LC0LD_1RA1RC_1RA1LE_0LB1RE_HHH1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0LD_1RA1RC_1RA1LE_0LB1RE_HHH1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC0LD_1RA1RC_1RA1LE_0LB1RE_HHH1RA

namespace BusyBeaver.M_1RB0RC_1LC1LF_1LD0LB_1RE1LC_1RA0RE_0LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1LF_1LD0LB_1RE1LC_1RA0RE_0LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC1LF_1LD0LB_1RE1LC_1RA0RE_0LCHHH

namespace BusyBeaver.M_1RB0RC_1LC1RA_0RF0LD_1LE0RB_1LB0LD_HHH1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RA_0RF0LD_1LE0RB_1LB0LD_HHH1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC1RA_0RF0LD_1LE0RB_1LB0LD_HHH1RD

namespace BusyBeaver.M_1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_HHH0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_HHH0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_HHH0RB

namespace BusyBeaver.M_1RB0RC_1LC1RD_1RA1LE_1LA0RD_0LE1RF_1LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RD_1RA1LE_1LA0RD_0LE1RF_1LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC1RD_1RA1LE_1LA0RD_0LE1RF_1LBHHH

namespace BusyBeaver.M_1RB0RD_0LC0RA_1LA1LC_1RE0LF_0RA1RF_1LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0LC0RA_1LA1LC_1RE0LF_0RA1RF_1LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_0LC0RA_1LA1LC_1RE0LF_0RA1RF_1LBHHH

namespace BusyBeaver.M_1RB0RD_0LC1RA_0RA1LB_1RE1LB_1LF1LB_HHH1LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0LC1RA_0RA1LB_1RE1LB_1LF1LB_HHH1LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_0LC1RA_0RA1LB_1RE1LB_1LF1LB_HHH1LE

namespace BusyBeaver.M_1RB0RD_0RC0LB_0RD1RD_1LE1RA_1RC1LF_HHH1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0RC0LB_0RD1RD_1LE1RA_1RC1LF_HHH1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_0RC0LB_0RD1RD_1LE1RA_1RC1LF_HHH1LA

namespace BusyBeaver.M_1RB0RD_1RC1RF_1LD0LE_1RA0LC_1RE1LC_0RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RC1RF_1LD0LE_1RA0LC_1RE1LC_0RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_1RC1RF_1LD0LE_1RA0LC_1RE1LC_0RAHHH

namespace BusyBeaver.M_1RB0RD_1RCHHH_1LD1LC_1LE0LC_1RF0RC_1RA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RCHHH_1LD1LC_1LE0LC_1RF0RC_1RA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_1RCHHH_1LD1LC_1LE0LC_1RF0RC_1RA0RF

namespace BusyBeaver.M_1RB0RD_1RCHHH_1LD1LE_1LE0LC_1RF1LD_1RA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RCHHH_1LD1LE_1LE0LC_1RF1LD_1RA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_1RCHHH_1LD1LE_1LE0LC_1RF1LD_1RA0RF

namespace BusyBeaver.M_1RB0RE_1LC0LE_1LD0LC_1RA0LA_1RA1RF_1RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0LE_1LD0LC_1RA0LA_1RA1RF_1RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC0LE_1LD0LC_1RA0LA_1RA1RF_1RAHHH

namespace BusyBeaver.M_1RB0RE_1LC0RA_0RA0LD_1LEHHH_1RF0LF_0LC0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_0RA0LD_1LEHHH_1RF0LF_0LC0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_0RA0LD_1LEHHH_1RF0LF_0LC0RA

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LD0LB_1LA1LF_1LE1RA_0LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_1LD0LB_1LA1LF_1LE1RA_0LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_1LD0LB_1LA1LF_1LE1RA_0LCHHH

namespace BusyBeaver.M_1RB0RE_1LC0RE_1LD0LD_1RA0LC_1RA1RF_1RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RE_1LD0LD_1RA0LC_1RA1RF_1RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RE_1LD0LD_1RA0LC_1RA1RF_1RAHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RAHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RDHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0LBHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0RAHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1RDHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1REHHH

namespace BusyBeaver.M_1RB0RE_1LC1RD_1LD0LC_1RA0RF_1RDHHH_0RD0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RD_1LD0LC_1RA0RF_1RDHHH_0RD0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RD_1LD0LC_1RA0RF_1RDHHH_0RD0LA

namespace BusyBeaver.M_1RB0RE_1LC1RF_HHH0LD_0LE1LB_1LF1LD_1RD0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RF_HHH0LD_0LE1LB_1LF1LD_1RD0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RF_HHH0LD_0LE1LB_1LF1LD_1RD0RA

namespace BusyBeaver.M_1RB0RE_1RC0RB_0RD0RF_0LEHHH_1LF1LE_1LA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RB_0RD0RF_0LEHHH_1LF1LE_1LA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1RC0RB_0RD0RF_0LEHHH_1LF1LE_1LA0LE

namespace BusyBeaver.M_1RB0RE_1RC1LF_0LD0RE_HHH1LE_1RA0LB_1LB0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC1LF_0LD0RE_HHH1LE_1RA0LB_1LB0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1RC1LF_0LD0RE_HHH1LE_1RA0LB_1LB0LC

namespace BusyBeaver.M_1RB0RE_1RC1RE_1LD1RA_1LA0LD_0RA0LF_1LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC1RE_1LD1RA_1LA0LD_0RA0LF_1LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1RC1RE_1LD1RA_1LA0LD_0RA0LF_1LDHHH

namespace BusyBeaver.M_1RB0RE_1RCHHH_0LD1LE_0RE1LD_1RF0LC_0RA1RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RCHHH_0LD1LE_0RE1LD_1RF0LC_0RA1RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1RCHHH_0LD1LE_0RE1LD_1RF0LC_0RA1RE

namespace BusyBeaver.M_1RB0RF_0LCHHH_1LE1LD_1RE0LA_1RA0RD_1LB1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0LCHHH_1LE1LD_1RE0LA_1RA0RD_1LB1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_0LCHHH_1LE1LD_1RE0LA_1RA0RD_1LB1RD

namespace BusyBeaver.M_1RB0RF_1LC0LF_1LD0LC_0LE0LA_1LFHHH_1RA1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0LF_1LD0LC_0LE0LA_1LFHHH_1RA1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC0LF_1LD0LC_0LE0LA_1LFHHH_1RA1RF

namespace BusyBeaver.M_1RB0RF_1LC0RE_0LC0LD_1RD1LB_0RF1RA_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RE_0LC0LD_1RD1LB_0RF1RA_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC0RE_0LC0LD_1RD1LB_0RF1RA_0RBHHH

namespace BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_0LE0LA_0RFHHH_1RA1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RA_1LD0LC_0LE0LA_0RFHHH_1RA1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_0LE0LA_0RFHHH_1RA1RF

namespace BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_0LE0LA_1RFHHH_1RA1RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RA_1LD0LC_0LE0LA_1RFHHH_1RA1RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_0LE0LA_1RFHHH_1RA1RE

namespace BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LFHHH_1RA1RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LFHHH_1RA1RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LFHHH_1RA1RB

namespace BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LFHHH_1RA1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LFHHH_1RA1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LFHHH_1RA1RF

namespace BusyBeaver.M_1RB0RF_1RC0RB_1LD0RA_1LE0LD_1RB0LC_1LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RB_1LD0RA_1LE0LD_1RB0LC_1LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC0RB_1LD0RA_1LE0LD_1RB0LC_1LAHHH

namespace BusyBeaver.M_1RB0RF_1RC0RE_1LD1RA_1LA0LD_1RAHHH_0RA0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RE_1LD1RA_1LA0LD_1RAHHH_0RA0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC0RE_1LD1RA_1LA0LD_1RAHHH_0RA0LB

namespace BusyBeaver.M_1RB0RF_1RC0RE_1LD1RA_1LA0LD_1RAHHH_0RE0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RE_1LD1RA_1LA0LD_1RAHHH_0RE0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC0RE_1LD1RA_1LA0LD_1RAHHH_0RE0LB

namespace BusyBeaver.M_1RB0RF_1RC1RF_1LD0RE_HHH0LE_1LA0LE_0RA0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC1RF_1LD0RE_HHH0LE_1LA0LE_0RA0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC1RF_1LD0RE_HHH0LE_1LA0LE_0RA0LC

namespace BusyBeaver.M_1RB0RF_1RC1RF_1LD1RA_HHH0LE_1LA0LE_0RA0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC1RF_1LD1RA_HHH0LE_1LA0LE_0RA0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC1RF_1LD1RA_HHH0LE_1LA0LE_0RA0LC

namespace BusyBeaver.M_1RB1LA_0RC0RD_1LC1LA_1RE1RD_1LF0LA_HHH0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_0RC0RD_1LC1LA_1RE1RD_1LF0LA_HHH0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LA_0RC0RD_1LC1LA_1RE1RD_1LF0LA_HHH0LE

namespace BusyBeaver.M_1RB1LA_1LA1RC_1RD0RB_1LE0LF_HHH1LD_0LE1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LA1RC_1RD0RB_1LE0LF_HHH1LD_0LE1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LA_1LA1RC_1RD0RB_1LE0LF_HHH1LD_0LE1LA

namespace BusyBeaver.M_1RB1LA_1LC0RA_0LD1RC_HHH0LE_0LF1LE_1RF1LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RA_0LD1RC_HHH0LE_0LF1LE_1RF1LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LA_1LC0RA_0LD1RC_HHH0LE_0LF1LE_1RF1LB

namespace BusyBeaver.M_1RB1LA_1RC0LE_1RD0LF_0LA0RD_1LC0LE_HHH0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1RC0LE_1RD0LF_0LA0RD_1LC0LE_HHH0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LA_1RC0LE_1RD0LF_0LA0RD_1LC0LE_HHH0RE

namespace BusyBeaver.M_1RB1LB_1LC0LF_1LD0RC_1RE0LA_1RE1RC_HHH0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1RE1RC_HHH0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LB_1LC0LF_1LD0RC_1RE0LA_1RE1RC_HHH0LE

namespace BusyBeaver.M_1RB1LB_1LC1RB_1RF1LD_0LE0LC_0RCHHH_1LA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC1RB_1RF1LD_0LE0LC_0RCHHH_1LA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LB_1LC1RB_1RF1LD_0LE0LC_0RCHHH_1LA0RF

namespace BusyBeaver.M_1RB1LB_1RC0LA_1LD1RF_1RB0LE_HHH1LA_1RD0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1RC0LA_1LD1RF_1RB0LE_HHH1LA_1RD0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LB_1RC0LA_1LD1RF_1RB0LE_HHH1LA_1RD0RD

namespace BusyBeaver.M_1RB1LC_1LA1RB_1LD0LA_1RE0RF_HHH1RD_0RE1RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1RB_1LD0LA_1RE0RF_HHH1RD_0RE1RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LC_1LA1RB_1LD0LA_1RE0RF_HHH1RD_0RE1RB

namespace BusyBeaver.M_1RB1LC_1RC1LB_1LD0RB_0LE1RD_HHH0LF_0LA1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1RC1LB_1LD0RB_0LE1RD_HHH0LF_0LA1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LC_1RC1LB_1LD0RB_0LE1RD_HHH0LF_0LA1LF

namespace BusyBeaver.M_1RB1LD_0RC0RB_0LD1RE_0LA1LC_0RB0RF_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC0RB_0LD1RE_0LA1LC_0RB0RF_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_0RC0RB_0LD1RE_0LA1LC_0RB0RF_1LCHHH

namespace BusyBeaver.M_1RB1LD_0RC1RC_1LA1RE_HHH1LE_1RF0RC_0RB0LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC1RC_1LA1RE_HHH1LE_1RF0RC_0RB0LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_0RC1RC_1LA1RE_HHH1LE_1RF0RC_0RB0LF

namespace BusyBeaver.M_1RB1LD_1LC1RA_0LD0LC_0RE1RB_1RD0RF_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC1RA_0LD0LC_0RE1RB_1RD0RF_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1LC1RA_0LD0LC_0RE1RB_1RD0RF_0RBHHH

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA0RE_1LC1LE_1LF0LA_0REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LA0RE_1LC1LE_1LF0LA_0REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LA0RE_1LC1LE_1LF0LA_0REHHH

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA0RD_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA0RD_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA0RD_1LCHHH

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD0LF_1RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD0LF_1RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD0LF_1RDHHH

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_0LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_0LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_0LDHHH

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LAHHH

namespace BusyBeaver.M_1RB1LE_1LC0RF_1LA0RD_1LC1RC_1LB0LB_HHH1RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LC0RF_1LA0RD_1LC1RC_1LB0LB_HHH1RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LE_1LC0RF_1LA0RD_1LC1RC_1LB0LB_HHH1RD

namespace BusyBeaver.M_1RB1LE_1LC1RD_0LA1LA_HHH1RE_1LF0LA_0LC0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LC1RD_0LA1LA_HHH1RE_1LF0LA_0LC0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LE_1LC1RD_0LA1LA_HHH1RE_1LF0LA_0LC0RF

namespace BusyBeaver.M_1RB1LF_0RC0RB_0LD1LA_1LC0LE_0LAHHH_1LA1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_0RC0RB_0LD1LA_1LC0LE_0LAHHH_1LA1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_0RC0RB_0LD1LA_1LC0LE_0LAHHH_1LA1LF

namespace BusyBeaver.M_1RB1LF_0RCHHH_1RD1RF_1LE0LF_1LB0LA_1LD0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_0RCHHH_1RD1RF_1LE0LF_1LB0LA_1LD0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_0RCHHH_1RD1RF_1LE0LF_1LB0LA_1LD0RE

namespace BusyBeaver.M_1RB1LF_1LC1RB_1RE1LD_1LB0LC_1LA0RE_1LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC1RB_1RE1LD_1LB0LC_1LA0RE_1LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_1LC1RB_1RE1LD_1LB0LC_1LA0RE_1LDHHH

namespace BusyBeaver.M_1RB1LF_1RC0RB_1RD0RF_1REHHH_1LF1LA_1LA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC0RB_1RD0RF_1REHHH_1LF1LA_1LA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_1RC0RB_1RD0RF_1REHHH_1LF1LA_1LA0LE

namespace BusyBeaver.M_1RB1LF_1RC0RB_1RD0RF_1REHHH_1LF1LE_1LA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC0RB_1RD0RF_1REHHH_1LF1LE_1LA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_1RC0RB_1RD0RF_1REHHH_1LF1LE_1LA0LE

namespace BusyBeaver.M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD

namespace BusyBeaver.M_1RB1RA_1LC1LE_0LD0LB_0RA0RF_0LC0RA_1RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LE_0LD0LB_0RA0RF_0LC0RA_1RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1LC1LE_0LD0LB_0RA0RF_0LC0RA_1RDHHH

namespace BusyBeaver.M_1RB1RA_1LC1LE_1RF1LD_1RE0LD_0LB0RA_HHH0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LE_1RF1LD_1RE0LD_0LB0RA_HHH0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1LC1LE_1RF1LD_1RE0LD_0LB0RA_HHH0RC

namespace BusyBeaver.M_1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_HHH1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_HHH1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_HHH1LC

namespace BusyBeaver.M_1RB1RA_1RC0RA_1LD0LA_1LE0LD_1LF0LB_1REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC0RA_1LD0LA_1LE0LD_1LF0LB_1REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1RC0RA_1LD0LA_1LE0LD_1LF0LB_1REHHH

namespace BusyBeaver.M_1RB1RA_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LAHHH

namespace BusyBeaver.M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF

namespace BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_1LA0LE_HHH0LF_0RC0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC1LB_1LD0RA_1LA0LE_HHH0LF_0RC0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_1LA0LE_HHH0LF_0RC0LB

namespace BusyBeaver.M_1RB1RC_0LA1RF_1RD0LE_1LC0RB_0RA0LC_0RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_0LA1RF_1RD0LE_1LC0RB_0RA0LC_0RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RC_0LA1RF_1RD0LE_1LC0RB_0RA0LC_0RDHHH

namespace BusyBeaver.M_1RB1RC_1LC0LE_0RA1RD_1RF1LB_1LD0LA_HHH0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0LE_0RA1RD_1RF1LB_1LD0LA_HHH0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RC_1LC0LE_0RA1RD_1RF1LB_1LD0LA_HHH0RC

namespace BusyBeaver.M_1RB1RC_1LC0RA_1RA0LD_0RE0LF_0LBHHH_0RF0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RA_1RA0LD_0RE0LF_0LBHHH_0RF0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RC_1LC0RA_1RA0LD_0RE0LF_0LBHHH_0RF0RE

namespace BusyBeaver.M_1RB1RC_1LC0RF_1RE0LD_1LB0LD_HHH1RF_0LF0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RF_1RE0LD_1LB0LD_HHH1RF_0LF0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RC_1LC0RF_1RE0LD_1LB0LD_HHH1RF_0LF0RA

namespace BusyBeaver.M_1RB1RC_1LC1RE_HHH1LD_0LE0LD_1RA0RF_1LD1RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC1RE_HHH1LD_0LE0LD_1RA0RF_1LD1RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RC_1LC1RE_HHH1LD_0LE0LD_1RA0RF_1LD1RB

namespace BusyBeaver.M_1RB1RC_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RC_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LAHHH

namespace BusyBeaver.M_1RB1RD_1LC0RB_0RD0LC_1LB0LE_1RF0RE_1RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RB_0RD0LC_1LB0LE_1RF0RE_1RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RD_1LC0RB_0RD0LC_1LB0LE_1RF0RE_1RAHHH

namespace BusyBeaver.M_1RB1RE_0RC0RA_0LD0LF_1LA1LD_0RB0LD_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_0RC0RA_0LD0LF_1LA1LD_0RB0LD_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RE_0RC0RA_0LD0LF_1LA1LD_0RB0LD_1LCHHH

namespace BusyBeaver.M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA

namespace BusyBeaver.M_1RB1RE_1LC1RD_1LD0LC_1RA0RF_0RDHHH_0RD0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1RD_1LD0LC_1RA0RF_0RDHHH_0RD0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RE_1LC1RD_1LD0LC_1RA0RF_0RDHHH_0RD0LB

namespace BusyBeaver.M_1RB1RF_0RC1RE_1LD1RB_0LE0LC_1RA0LC_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_0RC1RE_1LD1RB_0LE0LC_1RA0LC_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_0RC1RE_1LD1RB_0LE0LC_1RA0LC_0RBHHH

namespace BusyBeaver.M_1RB1RF_1LC0LE_1RD0LB_1RA0RC_1RE1LB_0RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1RE1LB_0RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1LC0LE_1RD0LB_1RA0RC_1RE1LB_0RDHHH

namespace BusyBeaver.M_1RB1RF_1LC0LF_HHH0LD_0LE1LD_0RF0LB_1RA1RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0LF_HHH0LD_0LE1LD_0RF0LB_1RA1RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1LC0LF_HHH0LD_0LE1LD_0RF0LB_1RA1RE

namespace BusyBeaver.M_1RB1RF_1LC0RD_HHH0LD_1LE0LD_1RA0RF_0RE0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RD_HHH0LD_1LE0LD_1RA0RF_0RE0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1LC0RD_HHH0LD_1LE0LD_1RA0RF_0RE0LB

namespace BusyBeaver.M_1RB1RF_1LC1RE_HHH0LD_1LE0LD_1RA0RF_0RE0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_HHH0LD_1LE0LD_1RA0RF_0RE0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1LC1RE_HHH0LD_1LE0LD_1RA0RF_0RE0LB

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LA0LB_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LA0LB_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LA0LB_0RBHHH

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_0RBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_0RBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_0RBHHH

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_1RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_1RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_1RAHHH

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_1REHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_1REHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_1RB0LB_1REHHH

namespace BusyBeaver.M_1RB1RF_1RC1RA_1LD0LA_HHH0LE_0LF1LE_0RA0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC1RA_1LD0LA_HHH0LE_0LF1LE_0RA0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC1RA_1LD0LA_HHH0LE_0LF1LE_0RA0LC

namespace BusyBeaver.M_1RBHHH_0LC1RF_1LE0RD_0RB1RC_1RD0LE_0RC1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_0LC1RF_1LE0RD_0RB1RC_1RD0LE_0RC1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0LC1RF_1LE0RD_0RB1RC_1RD0LE_0RC1RA

namespace BusyBeaver.M_1RBHHH_0RC0LD_1RD1RC_1LB0LE_1LF0RA_0LD1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_0RC0LD_1RD1RC_1LB0LE_1LF0RA_0LD1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0RC0LD_1RD1RC_1LB0LE_1LF0RA_0LD1LA

namespace BusyBeaver.M_1RBHHH_0RC0RA_1RD1RC_1LE1LF_0LB0LD_0LE0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_0RC0RA_1RD1RC_1LE1LF_0LB0LD_0LE0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0RC0RA_1RD1RC_1LE1LF_0LB0LD_0LE0RC

namespace BusyBeaver.M_1RBHHH_0RC1LF_0RD1RB_1LE1RC_0LB0LE_0LE0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_0RC1LF_0RD1RB_1LE1RC_0LB0LE_0LE0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0RC1LF_0RD1RB_1LE1RC_0LB0LE_0LE0LA

namespace BusyBeaver.M_1RBHHH_0RC1LF_1LC1LD_1RE0RA_0RD1RF_0LD0LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_0RC1LF_1LC1LD_1RE0RA_0RD1RF_0LD0LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0RC1LF_1LC1LD_1RE0RA_0RD1RF_0LD0LF

namespace BusyBeaver.M_1RBHHH_1LC0LA_1LD0LC_1RE0LB_1RF0RE_1LC0RD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC0LA_1LD0LC_1RE0LB_1RF0RE_1LC0RD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC0LA_1LD0LC_1RE0LB_1RF0RE_1LC0RD

namespace BusyBeaver.M_1RBHHH_1LC0LF_1RD1LB_1RE0RD_1LB0RB_1LB0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC0LF_1RD1LB_1RE0RD_1LB0RB_1LB0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC0LF_1RD1LB_1RE0RD_1LB0RB_1LB0LA

namespace BusyBeaver.M_1RBHHH_1LC0RC_0LD0LC_1RE1RA_0RD1LF_0LE0LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC0RC_0LD0LC_1RE1RA_0RD1LF_0LE0LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC0RC_0LD0LC_1RE1RA_0RD1LF_0LE0LF

namespace BusyBeaver.M_1RBHHH_1LC1LB_1LD0LB_1RE1LC_1RF0RE_0RA0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC1LB_1LD0LB_1RE1LC_1RF0RE_0RA0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC1LB_1LD0LB_1RE1LC_1RF0RE_0RA0RC

namespace BusyBeaver.M_1RBHHH_1LC1LB_1LD0LB_1RE1LC_1RF0RE_1RA0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC1LB_1LD0LB_1RE1LC_1RF0RE_1RA0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC1LB_1LD0LB_1RE1LC_1RF0RE_1RA0RC

namespace BusyBeaver.M_1RBHHH_1LC1LD_1LD0LB_1RE1LC_1RF0RE_1RA0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC1LD_1LD0LB_1RE1LC_1RF0RE_1RA0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC1LD_1LD0LB_1RE1LC_1RF0RE_1RA0RC

namespace BusyBeaver.M_1RBHHH_1LC1RE_1LD0LC_1LE1LC_1RF0RE_1RA0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1LC1RE_1LD0LC_1LE1LC_1RF0RE_1RA0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1LC1RE_1LD0LC_1LE1LC_1RF0RE_1RA0RB

namespace BusyBeaver.M_1RBHHH_1RC0LC_1RD0RF_1LE1RC_1LB0LE_1RC1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC0LC_1RD0RF_1LE1RC_1LB0LE_1RC1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC0LC_1RD0RF_1LE1RC_1LB0LE_1RC1RA

namespace BusyBeaver.M_1RBHHH_1RC0RF_1LD1RB_1LE0LD_1RB0LB_1RB1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC0RF_1LD1RB_1LE0LD_1RB0LB_1RB1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC0RF_1LD1RB_1LE0LD_1RB0LB_1RB1RA

namespace BusyBeaver.M_1RBHHH_1RC0RF_1RD0RA_1LE1RB_1LB0LE_0RA0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC0RF_1RD0RA_1LE1RB_1LB0LE_0RA0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC0RF_1RD0RA_1LE1RB_1LB0LE_0RA0LC

namespace BusyBeaver.M_1RBHHH_1RC0RF_1RD0RA_1LE1RB_1LB0LE_0RB0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC0RF_1RD0RA_1LE1RB_1LB0LE_0RB0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC0RF_1RD0RA_1LE1RB_1LB0LE_0RB0LC

namespace BusyBeaver.M_1RBHHH_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1RC0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1RC0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1RC0LE

namespace BusyBeaver.M_1RBHHH_1RC1RA_1RD0RB_1LE1RC_1LF0LE_1RC0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC1RA_1RD0RB_1LE1RC_1LF0LE_1RC0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC1RA_1RD0RB_1LE1RC_1LF0LE_1RC0LC

namespace BusyBeaver.M_1RBHHH_1RC1RE_1LD0RC_0RE0LD_1LC0LF_1RA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RBHHH_1RC1RE_1LD0RC_0RE0LD_1LC0LF_1RA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_1RC1RE_1LD0RC_0RE0LD_1LC0LF_1RA0RF

namespace BusyBeaver.M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LAHHH
open Turing BusyBeaver

/-- `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---"

/-- `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def leftList : SegMode → List ℕ → List ℕ
  | .mD0, L => 1 :: L
  | .mD1, L => 1 :: L
  | _, L => L

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord ((leftList s.1 s.2.1).map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mB0, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mD0, L, R => (applyView (.id []) (encLeft (1 :: L))) {{3}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft (1 :: L))) {{3}}> (applyView (.id [1]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1, 1]) (encRight R))
  | .mCL1, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1]) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LAHHH

namespace BusyBeaver.M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH
open Turing BusyBeaver

/-- `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---"

/-- `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mB0, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mD0, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id [1]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1, 1]) (encRight R))
  | .mCL1, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1]) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH

namespace BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH
open Turing BusyBeaver

/-- `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"

/-- `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH

namespace BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RBHHH
open Turing BusyBeaver

/-- `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---"

/-- `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RBHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0REHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0REHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LBHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LBHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LEHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LEHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LAHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LAHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LCHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LCHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LAHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LAHHH

namespace BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LEHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---"

/-- `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LEHHH

namespace BusyBeaver.M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE
open Turing BusyBeaver

/-- `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"

/-- `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mCL
  | mAR
  | mA0
deriving DecidableEq, Repr

def lWord (p : ℕ × Bool) : List (Fin 2) :=
  Bool.casesOn p.2
    (Nat.rec [1, 0] (fun _ acc => 1 :: acc) p.1)
    (Nat.rec [1, 0, 0] (fun _ acc => 1 :: 1 :: acc) p.1)

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def encLeft (S : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => lWord p +> acc) S

def encRight (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun z _ acc => zWord z +> acc) S

abbrev SegState := SegMode × List (ℕ × Bool) × List ℕ

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

def modes : List SegMode := [.mCL, .mAR, .mA0]

def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encRight R)) {{0}}> (applyView (.id []) (encLeft L))
  | .mAR, L, R => (applyView (.id []) (encRight R)) <{{4}} (applyView (.id []) (encLeft L))
  | .mA0, L, R => (applyView (.id []) (encRight R)) <{{4}} (applyView (.id [0]) (encLeft L))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RAHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---"

/-- `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mCL
  | mAR
  | mA0
deriving DecidableEq, Repr

def lWord (p : ℕ × Bool) : List (Fin 2) :=
  Bool.casesOn p.2
    (Nat.rec [1, 0] (fun _ acc => 1 :: acc) p.1)
    (Nat.rec [1, 0, 0] (fun _ acc => 1 :: 1 :: acc) p.1)

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def encLeft (S : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => lWord p +> acc) S

def encRight (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun z _ acc => zWord z +> acc) S

abbrev SegState := SegMode × List (ℕ × Bool) × List ℕ

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

def modes : List SegMode := [.mCL, .mAR, .mA0]

def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mA0, L, R => (applyView (.id [0]) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RAHHH

namespace BusyBeaver.M_1RB0RE_1RCHHH_0RD0RC_1LE1LF_1LD1RA_1RC0LF
open Turing BusyBeaver

/-- `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF"

/-- `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def leftList : SegMode → List ℕ → List ℕ
  | .mD0, L => 1 :: L
  | .mD1, L => 1 :: L
  | _, L => L

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord ((leftList s.1 s.2.1).map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{5}} (applyView (.id []) (encRight R))
  | .mB0, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mD0, L, R => (applyView (.id []) (encLeft (1 :: L))) {{4}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft (1 :: L))) {{4}}> (applyView (.id [1]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id [1, 1]) (encRight R))
  | .mCL1, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id [1]) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1RCHHH_0RD0RC_1LE1LF_1LD1RA_1RC0LF

namespace BusyBeaver.M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA
open Turing BusyBeaver

/-- `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA"

/-- `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mB0, L, R => (applyView (.id []) (encLeft L)) {{4}}> (applyView (.id []) (encRight R))
  | .mD0, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id [1]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1, 1]) (encRight R))
  | .mCL1, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1]) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA

namespace BusyBeaver.M_1RB0RF_1LCHHH_1RD0LC_0RE0RD_1LF1LC_1LE1RA
open Turing BusyBeaver

/-- `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA"

/-- `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def leftList : SegMode → List ℕ → List ℕ
  | .mD0, L => 1 :: L
  | .mD1, L => 1 :: L
  | _, L => L

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord ((leftList s.1 s.2.1).map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mB0, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mD0, L, R => (applyView (.id []) (encLeft (1 :: L))) {{5}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft (1 :: L))) {{5}}> (applyView (.id [1]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [1, 1]) (encRight R))
  | .mCL1, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [1]) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LCHHH_1RD0LC_0RE0RD_1LF1LC_1LE1RA

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RBHHH
open Turing BusyBeaver

/-- `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---"

/-- `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mCL
  | mAR
  | mA0
deriving DecidableEq, Repr

def lWord (p : ℕ × Bool) : List (Fin 2) :=
  Bool.casesOn p.2
    (Nat.rec [1, 0] (fun _ acc => 1 :: acc) p.1)
    (Nat.rec [1, 0, 0] (fun _ acc => 1 :: 1 :: acc) p.1)

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def encLeft (S : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => lWord p +> acc) S

def encRight (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun z _ acc => zWord z +> acc) S

abbrev SegState := SegMode × List (ℕ × Bool) × List ℕ

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

def modes : List SegMode := [.mCL, .mAR, .mA0]

def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mA0, L, R => (applyView (.id [0]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RBHHH

namespace BusyBeaver.M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD
open Turing BusyBeaver

/-- `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD"

/-- `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def leftList : SegMode → List ℕ → List ℕ
  | .mD0, L => 1 :: L
  | .mD1, L => 1 :: L
  | _, L => L

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord ((leftList s.1 s.2.1).map zWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mB0, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mD0, L, R => (applyView (.id []) (encLeft (1 :: L))) {{3}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft (1 :: L))) {{3}}> (applyView (.id [1]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1, 1]) (encRight R))
  | .mCL1, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [1]) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD

namespace BusyBeaver.M_1RBHHH_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE
open Turing BusyBeaver

/-- `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE"

/-- `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAL
  | mB0
  | mD0
  | mD1
  | mCL
  | mCL1
deriving DecidableEq, Repr

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def oRun (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 1 :: acc) o

def rWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oRun p.2) (fun _ acc => 0 :: acc) p.1

def encLeft (S : List ℕ) : ListBlank (Fin 2) :=
  List.rec default (fun k _ acc => zWord k +> acc) S

def encRight (S : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) S

abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)

def modeOf (s : SegState) : SegMode := s.1

def ValidSeg (_ : SegState) : Prop := True

def leftList : SegMode → List ℕ → List ℕ
  | .mD0, L => 1 :: L
  | .mD1, L => 1 :: L
  | _, L => L

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord ((leftList s.1 s.2.1).map zWord)]

def modes : List SegMode := [.mAL, .mB0, .mD0, .mD1, .mCL, .mCL1]

def evalSegCfg : SegMode → List ℕ → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id []) (encLeft L))
  | .mB0, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mD0, L, R => (applyView (.id []) (encRight R)) <{{4}} (applyView (.id []) (encLeft (1 :: L)))
  | .mD1, L, R => (applyView (.id [1]) (encRight R)) <{{4}} (applyView (.id []) (encLeft (1 :: L)))
  | .mCL, L, R => (applyView (.id [1, 1]) (encRight R)) {{3}}> (applyView (.id []) (encLeft L))
  | .mCL1, L, R => (applyView (.id [1]) (encRight R)) {{3}}> (applyView (.id []) (encLeft L))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE

namespace BusyBeaver.M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA
open Turing BusyBeaver

/-- `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA"

/-- `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA

namespace BusyBeaver.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH
open Turing BusyBeaver

/-- `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---"

/-- `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH

namespace BusyBeaver.M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH
open Turing BusyBeaver

/-- `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---"

/-- `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH

namespace BusyBeaver.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
open Turing BusyBeaver

/-- `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"

/-- `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH

namespace BusyBeaver.M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
open Turing BusyBeaver

/-- `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"

/-- `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH

namespace BusyBeaver.M_1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_HHH1RE
open SixState Turing BusyBeaver

/-- `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE"

/-- `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

def pat_A : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some A
    right := .rep [1, 0] 1 (.sym 1 (.rep [1] 2 .default)) }

def pat_Run : TapePattern (Fin 2) (Fin 6) :=
  { left := .rep [1] 0 .default
    head := some D
    right := .default }

def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat_A, .true), (pat_Run, .true)]

inductive State where
  | A (a c d : ℕ)
  | Run (a : ℕ)
  deriving DecidableEq, Repr

def start : State := .A 2 0 1

def encode : State → Cfg (Fin 2) (Fin 6)
  | .A a c d =>
      Cfg.headRight A (([1] : List (Fin 2)) ^ a +> default)
        (([1, 0] : List (Fin 2)) ^ c +>
          ((1 : Fin 2) >> (([1] : List (Fin 2)) ^ d +> default)))
  | .Run a =>
      Cfg.headRight D (([1] : List (Fin 2)) ^ a +> default) default

def next : State → Option State
  | .Run a => some (.Run (a + 1))
  | .A (a + 2) c d => some (.A a (c + 1) d)
  | .A 0 _ 0 => none
  | .A 0 c 1 => some (.A (2 * c + 1) 0 0)
  | .A 0 c (d + 2) => some (.A (2 * c + 1) 1 d)
  | .A 1 c 0 =>
      if c % 2 = 0 then some (.Run 1) else some (.A 2 0 (3 * c + 4))
  | .A 1 c 1 =>
      if c % 2 = 0 then some (.A 2 0 (3 * c + 6)) else some (.A (3 * c + 5) 0 0)
  | .A 1 c (d + 2) =>
      if c % 2 = 0 then some (.A (3 * c + 7) 0 d) else some (.A (3 * c + 5) 0 (d + 1))

theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end BusyBeaver.M_1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_HHH1RE

namespace BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF

namespace BusyBeaver.M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB

namespace BusyBeaver.M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA

namespace BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF

namespace BusyBeaver.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH

namespace BusyBeaver.M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH

namespace BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD

namespace BusyBeaver.M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB

namespace BusyBeaver.M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC

namespace BusyBeaver.M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE

namespace BusyBeaver.M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC

namespace BusyBeaver.M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB

namespace BusyBeaver.M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA

namespace BusyBeaver.M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC

namespace BusyBeaver.M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH

namespace BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC

namespace BusyBeaver.M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH

namespace BusyBeaver.M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH

namespace BusyBeaver.M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA

namespace BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF

namespace BusyBeaver.M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH

namespace BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA

namespace BusyBeaver.M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF

namespace BusyBeaver.M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_halt : IsHalt target := by sorry
end BusyBeaver.M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF

namespace BusyBeaver.M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF

namespace BusyBeaver.M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA

namespace BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE

namespace BusyBeaver.M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC

namespace BusyBeaver.M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE

namespace BusyBeaver.M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF

namespace BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH

namespace BusyBeaver.M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB

namespace BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH

namespace BusyBeaver.M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA

namespace BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC"
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB
theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC

namespace BusyBeaver.M_1RB1RF_1LC1LB_1RD1LD_1RE0RA_HHH0LB_0LF0RC
open Turing BusyBeaver

/-- `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC"

/-- `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

def teConsList : List (Fin 2) → TapeExpr (Fin 2) → TapeExpr (Fin 2)
  | [], e => e
  | a :: as, e => .sym a (teConsList as e)

def teRep1 (w : List (Fin 2)) (v : ℕ) (rest : TapeExpr (Fin 2)) : TapeExpr (Fin 2) :=
  teConsList w (.rep w v rest)

/-- The 6 closed `C:0` TapePatterns (all unconstrained `VarCond.true`). -/
def pat0 : TapePattern (Fin 2) (Fin 6) where
  left := .default
  head := some 2
  right := .sym 0 (teRep1 [1, 1, 0] 0 (teRep1 [1, 1, 1, 0] 1 (.sym 0 (teRep1 [1, 1, 1,
      0] 2 (.sym 1 .default)))))

def pat1 : TapePattern (Fin 2) (Fin 6) where
  left := .default
  head := some 2
  right := .sym 0 (teRep1 [1, 1, 0] 0 (teRep1 [1, 1, 1, 0] 1 (.sym 0 (teRep1 [1, 1, 1,
      0] 2 (.sym 0 (teRep1 [1, 1, 1, 0] 3 (.sym 1 .default)))))))

def pat2 : TapePattern (Fin 2) (Fin 6) where
  left := .default
  head := some 2
  right := .sym 0 (teRep1 [1, 1, 0] 0 (teRep1 [1, 1, 1, 0] 1 (teConsList [1, 1, 0] (teRep1 [1, 1,
      1, 0] 2 (.sym 0 (teRep1 [1, 1, 1, 0] 3 (.sym 1 .default)))))))

def pat3 : TapePattern (Fin 2) (Fin 6) where
  left := .default
  head := some 2
  right := .sym 0 (teRep1 [1, 1, 0] 0 (teRep1 [1, 1, 1, 0] 1 (.sym 0 (teRep1 [1, 1, 1,
      0] 2 (teConsList [1, 1, 1, 1, 0] (teRep1 [1, 1, 1, 0] 3 (.sym 1 .default)))))))

def pat4 : TapePattern (Fin 2) (Fin 6) where
  left := .sym 1 (teRep1 [0, 0, 1] 0 .default)
  head := some 2
  right := .sym 0 (teRep1 [1, 1, 1, 0] 1 (.sym 1 (teRep1 [1, 1, 1, 0] 2 (teConsList [1, 1, 1, 1,
      0] (teRep1 [1, 1, 1, 0] 3 (.sym 1 .default))))))

def pat5 : TapePattern (Fin 2) (Fin 6) where
  left := .sym 1 (teRep1 [0, 0, 1] 0 .default)
  head := some 2
  right := .sym 0 (teRep1 [1, 1, 1, 0] 1 (.sym 1 (teRep1 [1, 1, 1, 0] 2 (.sym 1 .default))))

def ps : TapePatternSet (Fin 2) (Fin 6) :=
  [(pat0, .true), (pat1, .true), (pat2, .true), (pat3, .true), (pat4, .true), (pat5, .true)]

theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC1LB_1RD1LD_1RE0RA_HHH0LB_0LF0RC

namespace BusyBeaver.M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA
open Turing BusyBeaver

/-- `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA"

/-- `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA

namespace BusyBeaver.M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE
open Turing BusyBeaver

/-- `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE"

/-- `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | Fwd
  | RetF
  | RetB
  deriving DecidableEq

/-- Right half-tape word grammar frames (`[0, 1]`, `[0, 1, 1, 1]`, `0^(z+1) ++ [1, 1]`). -/
inductive LFrame160 where
  | f01
  | f0111
  | f2 (z : ℕ)
  deriving DecidableEq

/-- Left half-tape word grammar frames (`[0] ++ 1^(o+1)`, `[0, 0] ++ 1^(o+1)`, `0^(z+3) ++ [1]`). -/
inductive RFrame160 where
  | z1 (o : ℕ)
  | z2 (o : ℕ)
  | z3 (z : ℕ)
  deriving DecidableEq

def oWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 1 :: acc) k

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def f2Tail (z : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 0 :: acc) z

def wordL : LFrame160 → List (Fin 2)
  | .f01 => [0, 1]
  | .f0111 => [0, 1, 1, 1]
  | .f2 z => 0 :: f2Tail z

def wordR : RFrame160 → List (Fin 2)
  | .z1 o => 0 :: oWord o
  | .z2 o => 0 :: 0 :: oWord o
  | .z3 z => zWord (z + 3)

abbrev SegState := SegMode × List LFrame160 × List RFrame160

def ValidSeg (_ : SegState) : Prop := True

def modeOf (s : SegState) : SegMode := s.1

def encL (L : List LFrame160) : ListBlank (Fin 2) :=
  List.rec ([0, 1] +> default) (fun x _ acc => wordL x +> acc) L

def encR (R : List RFrame160) : ListBlank (Fin 2) :=
  List.rec default (fun x _ acc => wordR x +> acc) R

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map wordR)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map wordL), .gadget [0, 1]]

def evalSegCfg : SegMode → List LFrame160 → List RFrame160 → Cfg (Fin 2) (Fin 6)
  | .Fwd, L, R => (applyView (.id []) (encR R)) <{{2}} (applyView (.id []) (encL L))
  | .RetF, L, R => (applyView (.id []) (encR R)) {{5}}> (applyView (.id []) (encL L))
  | .RetB, L, R => (applyView (.id [0, 0, 1]) (encR R)) <{{3}} (applyView (.id []) (encL L))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

def modes : List SegMode := [.Fwd, .RetF, .RetB]

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE

namespace BusyBeaver.M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC
open Turing BusyBeaver

/-- `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC"

/-- `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | Fwd
  | RetF
  | RetB
  deriving DecidableEq

/-- Left half-tape word grammar frames (`[0, 1]`, `[0, 1, 1, 1]`, `0^(z+1) ++ [1, 1]`). -/
inductive LFrame536 where
  | f01
  | f0111
  | f2 (z : ℕ)
  deriving DecidableEq

/-- Right-tape word grammar frames (`[0] ++ 1^(o+1)`, `[0, 0] ++ 1^(o+1)`, `0^(z+3) ++ [1]`). -/
inductive RFrame536 where
  | z1 (o : ℕ)
  | z2 (o : ℕ)
  | z3 (z : ℕ)
  deriving DecidableEq

def oWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 1 :: acc) k

def zWord (k : ℕ) : List (Fin 2) :=
  Nat.rec [1] (fun _ acc => 0 :: acc) k

def f2Tail (z : ℕ) : List (Fin 2) :=
  Nat.rec [1, 1] (fun _ acc => 0 :: acc) z

def wordL : LFrame536 → List (Fin 2)
  | .f01 => [0, 1]
  | .f0111 => [0, 1, 1, 1]
  | .f2 z => 0 :: f2Tail z

def wordR : RFrame536 → List (Fin 2)
  | .z1 o => 0 :: oWord o
  | .z2 o => 0 :: 0 :: oWord o
  | .z3 z => zWord (z + 3)

abbrev SegState := SegMode × List LFrame536 × List RFrame536

def ValidSeg (_ : SegState) : Prop := True

def modeOf (s : SegState) : SegMode := s.1

def encL (L : List LFrame536) : ListBlank (Fin 2) :=
  List.rec ([0, 1] +> default) (fun x _ acc => wordL x +> acc) L

def encR (R : List RFrame536) : ListBlank (Fin 2) :=
  List.rec default (fun x _ acc => wordR x +> acc) R

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map wordL), .gadget [0, 1]]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map wordR)]

def evalSegCfg : SegMode → List LFrame536 → List RFrame536 → Cfg (Fin 2) (Fin 6)
  | .Fwd, L, R => (applyView (.id []) (encL L)) {{0}}> (applyView (.id []) (encR R))
  | .RetF, L, R => (applyView (.id []) (encL L)) <{{5}} (applyView (.id []) (encR R))
  | .RetB, L, R => (applyView (.id []) (encL L)) {{1}}> (applyView (.id [0, 0, 1]) (encR R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

def modes : List SegMode := [.Fwd, .RetF, .RetB]

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC

namespace BusyBeaver.M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE
open Turing BusyBeaver

/-- `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE"

/-- `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mCL
  | mDL0
  | mDL1
  | mAR
  | mBR
deriving DecidableEq, Repr
def oWord (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 0] (fun _ acc => 1 :: acc) o
def lWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oWord p.2) (fun _ acc => 0 :: acc) p.1
def rWord (p : ℕ × Bool) : List (Fin 2) :=
  Nat.rec (cond p.2 [1, 0, 0] [1, 0]) (fun _ acc => 1 :: acc) p.1
def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => lWord p +> acc) L
def encRight (R : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) R
def fullR (Rs : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) :=
  Rs ++ [(d_bot, false)]
abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × Bool) × ℕ
def modeOf (s : SegState) : SegMode := s.1
def headD (R : List (ℕ × Bool)) : ℕ :=
  List.casesOn R 0 (fun p _ => p.1)
def validLt (Lt : List (ℕ × ℕ)) : Prop :=
  List.rec True (fun p _ acc => p.2 ≤ 6 ∧ acc) Lt
def validR (R : List (ℕ × Bool)) : Prop :=
  List.rec False (fun p tl acc =>
    List.casesOn tl
      (p.2 = false ∧ p.1 ≤ 1)
      (fun q _ =>
        Bool.casesOn p.2
          (p.1 ≤ 5 ∧ (2 ≤ p.1 → q.1 ≤ 1) ∧ (4 ≤ p.1 → q.1 = 0) ∧ acc)
          (p.1 ≤ 1 ∧ q.1 = 0 ∧ acc))) R
def validR_CL (R : List (ℕ × Bool)) : Prop :=
  List.casesOn R False (fun p tl =>
    List.casesOn tl
      (p.2 = false ∧ p.1 ≤ 2)
      (fun q _ =>
        Bool.casesOn p.2
          (p.1 ≤ 6 ∧ (3 ≤ p.1 → q.1 ≤ 1) ∧ (5 ≤ p.1 → q.1 = 0) ∧ validR tl)
          (p.1 ≤ 2 ∧ q.1 = 0 ∧ validR tl)))
def validR_AR (R : List (ℕ × Bool)) : Prop :=
  List.casesOn R False (fun p tl =>
    List.casesOn tl
      (p.2 = false ∧ 1 ≤ p.1 ∧ p.1 ≤ 3)
      (fun q _ =>
        Bool.casesOn p.2
          (1 ≤ p.1 ∧ p.1 ≤ 7 ∧ (4 ≤ p.1 → q.1 ≤ 1) ∧ (6 ≤ p.1 → q.1 = 0) ∧ validR tl)
          (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ q.1 = 0 ∧ validR tl)))
def ValidSeg (s : SegState) : Prop :=
  Prod.casesOn s fun m rest =>
    Prod.casesOn rest fun L rest2 =>
      Prod.casesOn rest2 fun Rs d_bot =>
        match m with
        | .mCL =>
            let R := fullR Rs d_bot
            validR_CL R ∧
            List.casesOn L True (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ o ≤ 6 ∧ (headD R = 0 ∨ (headD R = 1 ∧ 2 ≤ o ∧ o ≤ 4)))
                  (fun z' => Nat.casesOn z'
                    (validLt Lt ∧ o ≤ 8) (fun _ => validLt Lt ∧ o ≤ 6)))
        | .mDL0 =>
            let R := fullR Rs d_bot
            validR R ∧
            List.casesOn L (headD R = 0) (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ o ≤ 5 ∧ (headD R = 0 ∨ (headD R = 1 ∧ 1 ≤ o ∧ o ≤ 3)))
                  (fun z' => Nat.casesOn z'
                    (validLt Lt ∧ o ≤ 6 ∧ headD R ≤ 1)
                    (fun _ => validLt Lt ∧ o ≤ 6 ∧ headD R = 0)))
        | .mDL1 =>
            List.casesOn Rs False (fun hd Rs' =>
              Prod.casesOn hd fun d₀ b₀ =>
                let Rt := fullR Rs' d_bot
                b₀ = false ∧ validR Rt ∧
                List.casesOn L
                  (d₀ ≤ 5 ∧ (2 ≤ d₀ → headD Rt ≤ 1) ∧ (4 ≤ d₀ → headD Rt = 0))
                  (fun p Lt =>
                    Prod.casesOn p fun z o =>
                      Nat.casesOn z
                        (validLt Lt ∧ o ≤ 4 ∧ d₀ = 0 ∧ headD Rt ≤ 1 ∧ (3 ≤ o → headD Rt = 0))
                        (fun _ => validLt Lt ∧ o ≤ 6 ∧ d₀ ≤ 5 ∧
                          (2 ≤ d₀ → headD Rt ≤ 1) ∧ (4 ≤ d₀ → headD Rt = 0))))
        | .mAR =>
            validR_AR (fullR Rs d_bot) ∧
            List.casesOn L True (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z False (fun _ => validLt Lt ∧ o ≤ 6))
        | .mBR =>
            let R := fullR Rs d_bot
            validR R ∧
            List.casesOn L False (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ 2 ≤ o ∧ o ≤ 8 ∧ (7 ≤ o → headD R = 0) ∧
                    (5 ≤ o → headD R ≤ 1))
                  (fun _ => False))
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map rWord), .reg [1] s.2.2.2, .gadget [1, 0]]
def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mDL0, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id [0]) (encRight R))
  | .mDL1, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 (fullR s.2.2.1 s.2.2.2)
def modes : List SegMode := [.mCL, .mDL0, .mDL1, .mAR, .mBR]

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE

namespace BusyBeaver.M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC
open Turing BusyBeaver

/-- `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC"

/-- `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mBR
  | mER0
  | mER1
  | mDL
  | mAL
deriving DecidableEq, Repr
def oWord (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 0] (fun _ acc => 1 :: acc) o
def lWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oWord p.2) (fun _ acc => 0 :: acc) p.1
def rWord (p : ℕ × Bool) : List (Fin 2) :=
  Nat.rec (cond p.2 [1, 0, 0] [1, 0]) (fun _ acc => 1 :: acc) p.1
def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => lWord p +> acc) L
def encRight (R : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) R
def fullR (Rs : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) :=
  Rs ++ [(d_bot, false)]
abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × Bool) × ℕ
def modeOf (s : SegState) : SegMode := s.1
def headD (R : List (ℕ × Bool)) : ℕ :=
  List.casesOn R 0 (fun p _ => p.1)
def validLt (Lt : List (ℕ × ℕ)) : Prop :=
  List.rec True (fun p _ acc => p.2 ≤ 6 ∧ acc) Lt
def validR (R : List (ℕ × Bool)) : Prop :=
  List.rec False (fun p tl acc =>
    List.casesOn tl
      (p.2 = false ∧ p.1 ≤ 1)
      (fun q _ =>
        Bool.casesOn p.2
          (p.1 ≤ 5 ∧ (2 ≤ p.1 → q.1 ≤ 1) ∧ (4 ≤ p.1 → q.1 = 0) ∧ acc)
          (p.1 ≤ 1 ∧ q.1 = 0 ∧ acc))) R
def validR_BR (R : List (ℕ × Bool)) : Prop :=
  List.casesOn R False (fun p tl =>
    List.casesOn tl
      (p.2 = false ∧ p.1 ≤ 2)
      (fun q _ =>
        Bool.casesOn p.2
          (p.1 ≤ 6 ∧ (3 ≤ p.1 → q.1 ≤ 1) ∧ (5 ≤ p.1 → q.1 = 0) ∧ validR tl)
          (p.1 ≤ 2 ∧ q.1 = 0 ∧ validR tl)))
def validR_DL (R : List (ℕ × Bool)) : Prop :=
  List.casesOn R False (fun p tl =>
    List.casesOn tl
      (p.2 = false ∧ 1 ≤ p.1 ∧ p.1 ≤ 3)
      (fun q _ =>
        Bool.casesOn p.2
          (1 ≤ p.1 ∧ p.1 ≤ 7 ∧ (4 ≤ p.1 → q.1 ≤ 1) ∧ (6 ≤ p.1 → q.1 = 0) ∧ validR tl)
          (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ q.1 = 0 ∧ validR tl)))
def ValidSeg (s : SegState) : Prop :=
  Prod.casesOn s fun m rest =>
    Prod.casesOn rest fun L rest2 =>
      Prod.casesOn rest2 fun Rs d_bot =>
        match m with
        | .mBR =>
            let R := fullR Rs d_bot
            validR_BR R ∧
            List.casesOn L True (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ o ≤ 6 ∧ (headD R = 0 ∨ (headD R = 1 ∧ 2 ≤ o ∧ o ≤ 4)))
                  (fun z' => Nat.casesOn z'
                    (validLt Lt ∧ o ≤ 8) (fun _ => validLt Lt ∧ o ≤ 6)))
        | .mER0 =>
            let R := fullR Rs d_bot
            validR R ∧
            List.casesOn L (headD R = 0) (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ o ≤ 5 ∧ (headD R = 0 ∨ (headD R = 1 ∧ 1 ≤ o ∧ o ≤ 3)))
                  (fun z' => Nat.casesOn z'
                    (validLt Lt ∧ o ≤ 6 ∧ headD R ≤ 1)
                    (fun _ => validLt Lt ∧ o ≤ 6 ∧ headD R = 0)))
        | .mER1 =>
            List.casesOn Rs False (fun hd Rs' =>
              Prod.casesOn hd fun d₀ b₀ =>
                let Rt := fullR Rs' d_bot
                b₀ = false ∧ validR Rt ∧
                List.casesOn L
                  (d₀ ≤ 5 ∧ (2 ≤ d₀ → headD Rt ≤ 1) ∧ (4 ≤ d₀ → headD Rt = 0))
                  (fun p Lt =>
                    Prod.casesOn p fun z o =>
                      Nat.casesOn z
                        (validLt Lt ∧ o ≤ 4 ∧ d₀ = 0 ∧ headD Rt ≤ 1 ∧ (3 ≤ o → headD Rt = 0))
                        (fun _ => validLt Lt ∧ o ≤ 6 ∧ d₀ ≤ 5 ∧
                          (2 ≤ d₀ → headD Rt ≤ 1) ∧ (4 ≤ d₀ → headD Rt = 0))))
        | .mDL =>
            validR_DL (fullR Rs d_bot) ∧
            List.casesOn L True (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z False (fun _ => validLt Lt ∧ o ≤ 6))
        | .mAL =>
            let R := fullR Rs d_bot
            validR R ∧
            List.casesOn L False (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ 2 ≤ o ∧ o ≤ 8 ∧ (7 ≤ o → headD R = 0) ∧
                    (5 ≤ o → headD R ≤ 1))
                  (fun _ => False))
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map rWord), .reg [1] s.2.2.2, .gadget [1, 0]]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]
def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id []) (encLeft L))
  | .mER0, L, R => (applyView (.id [0]) (encRight R)) {{4}}> (applyView (.id []) (encLeft L))
  | .mER1, L, R => (applyView (.id []) (encRight R)) {{4}}> (applyView (.id []) (encLeft L))
  | .mDL, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))
  | .mAL, L, R => (applyView (.id []) (encRight R)) <{{0}} (applyView (.id []) (encLeft L))
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 (fullR s.2.2.1 s.2.2.2)
def modes : List SegMode := [.mBR, .mER0, .mER1, .mDL, .mAL]

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC

namespace BusyBeaver.M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB
open Turing BusyBeaver

/-- `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB"

/-- `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

inductive SegMode where
  | mAR
  | mER0
  | mER1
  | mCL
  | mDL
deriving DecidableEq, Repr
def oWord (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 0] (fun _ acc => 1 :: acc) o
def lWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oWord p.2) (fun _ acc => 0 :: acc) p.1
def rWord (p : ℕ × Bool) : List (Fin 2) :=
  Nat.rec (cond p.2 [1, 0, 0] [1, 0]) (fun _ acc => 1 :: acc) p.1
def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => lWord p +> acc) L
def encRight (R : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  List.rec default (fun p _ acc => rWord p +> acc) R
def fullR (Rs : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) :=
  Rs ++ [(d_bot, false)]
abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × Bool) × ℕ
def modeOf (s : SegState) : SegMode := s.1
def headD (R : List (ℕ × Bool)) : ℕ :=
  List.casesOn R 0 (fun p _ => p.1)
def validLt (Lt : List (ℕ × ℕ)) : Prop :=
  List.rec True (fun p _ acc => p.2 ≤ 6 ∧ acc) Lt
def validR (R : List (ℕ × Bool)) : Prop :=
  List.rec False (fun p tl acc =>
    List.casesOn tl
      (p.2 = false ∧ p.1 ≤ 1)
      (fun q _ =>
        Bool.casesOn p.2
          (p.1 ≤ 5 ∧ (2 ≤ p.1 → q.1 ≤ 1) ∧ (4 ≤ p.1 → q.1 = 0) ∧ acc)
          (p.1 ≤ 1 ∧ q.1 = 0 ∧ acc))) R
def validR_AR (R : List (ℕ × Bool)) : Prop :=
  List.casesOn R False (fun p tl =>
    List.casesOn tl
      (p.2 = false ∧ p.1 ≤ 2)
      (fun q _ =>
        Bool.casesOn p.2
          (p.1 ≤ 6 ∧ (3 ≤ p.1 → q.1 ≤ 1) ∧ (5 ≤ p.1 → q.1 = 0) ∧ validR tl)
          (p.1 ≤ 2 ∧ q.1 = 0 ∧ validR tl)))
def validR_CL (R : List (ℕ × Bool)) : Prop :=
  List.casesOn R False (fun p tl =>
    List.casesOn tl
      (p.2 = false ∧ 1 ≤ p.1 ∧ p.1 ≤ 3)
      (fun q _ =>
        Bool.casesOn p.2
          (1 ≤ p.1 ∧ p.1 ≤ 7 ∧ (4 ≤ p.1 → q.1 ≤ 1) ∧ (6 ≤ p.1 → q.1 = 0) ∧ validR tl)
          (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ q.1 = 0 ∧ validR tl)))
def ValidSeg (s : SegState) : Prop :=
  Prod.casesOn s fun m rest =>
    Prod.casesOn rest fun L rest2 =>
      Prod.casesOn rest2 fun Rs d_bot =>
        match m with
        | .mAR =>
            let R := fullR Rs d_bot
            validR_AR R ∧
            List.casesOn L True (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ o ≤ 6 ∧ (headD R = 0 ∨ (headD R = 1 ∧ 2 ≤ o ∧ o ≤ 4)))
                  (fun z' => Nat.casesOn z'
                    (validLt Lt ∧ o ≤ 8) (fun _ => validLt Lt ∧ o ≤ 6)))
        | .mER0 =>
            let R := fullR Rs d_bot
            validR R ∧
            List.casesOn L (headD R = 0) (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ o ≤ 5 ∧ (headD R = 0 ∨ (headD R = 1 ∧ 1 ≤ o ∧ o ≤ 3)))
                  (fun z' => Nat.casesOn z'
                    (validLt Lt ∧ o ≤ 6 ∧ headD R ≤ 1)
                    (fun _ => validLt Lt ∧ o ≤ 6 ∧ headD R = 0)))
        | .mER1 =>
            List.casesOn Rs False (fun hd Rs' =>
              Prod.casesOn hd fun d₀ b₀ =>
                let Rt := fullR Rs' d_bot
                b₀ = false ∧ validR Rt ∧
                List.casesOn L
                  (d₀ ≤ 5 ∧ (2 ≤ d₀ → headD Rt ≤ 1) ∧ (4 ≤ d₀ → headD Rt = 0))
                  (fun p Lt =>
                    Prod.casesOn p fun z o =>
                      Nat.casesOn z
                        (validLt Lt ∧ o ≤ 4 ∧ d₀ = 0 ∧ headD Rt ≤ 1 ∧ (3 ≤ o → headD Rt = 0))
                        (fun _ => validLt Lt ∧ o ≤ 6 ∧ d₀ ≤ 5 ∧
                          (2 ≤ d₀ → headD Rt ≤ 1) ∧ (4 ≤ d₀ → headD Rt = 0))))
        | .mCL =>
            validR_CL (fullR Rs d_bot) ∧
            List.casesOn L True (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z False (fun _ => validLt Lt ∧ o ≤ 6))
        | .mDL =>
            let R := fullR Rs d_bot
            validR R ∧
            List.casesOn L False (fun hd Lt =>
              Prod.casesOn hd fun z o =>
                Nat.casesOn z
                  (validLt Lt ∧ 2 ≤ o ∧ o ≤ 8 ∧ (7 ≤ o → headD R = 0) ∧
                    (5 ≤ o → headD R ≤ 1))
                  (fun _ => False))
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map rWord), .reg [1] s.2.2.2, .gadget [1, 0]]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]
def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (applyView (.id []) (encRight R)) {{0}}> (applyView (.id []) (encLeft L))
  | .mER0, L, R => (applyView (.id [0]) (encRight R)) {{4}}> (applyView (.id []) (encLeft L))
  | .mER1, L, R => (applyView (.id []) (encRight R)) {{4}}> (applyView (.id []) (encLeft L))
  | .mCL, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mDL, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 (fullR s.2.2.1 s.2.2.2)
def modes : List SegMode := [.mAR, .mER0, .mER1, .mCL, .mDL]

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB

namespace BusyBeaver.M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC
open Turing BusyBeaver

/-- `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC"

/-- `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC

namespace BusyBeaver.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB
open Turing BusyBeaver

/-- `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB"

/-- `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB

namespace BusyBeaver.M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH
open Turing BusyBeaver

/-- `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---"

/-- `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH

namespace BusyBeaver.M_1RB0LE_1RC1RB_1RD0RA_0REHHH_1LF1LA_1LA1LF
open Turing BusyBeaver

/-- `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF"

/-- `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC1RB_1RD0RA_0REHHH_1LF1LA_1LA1LF

namespace BusyBeaver.M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF
open Turing BusyBeaver

/-- `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF"

/-- `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF

namespace BusyBeaver.M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB
open Turing BusyBeaver

/-- `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB"

/-- `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB

namespace BusyBeaver.M_1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LFHHH_0LD1LA
open Turing BusyBeaver

/-- `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA"

/-- `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LFHHH_0LD1LA

namespace BusyBeaver.M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC
open Turing BusyBeaver

/-- `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC"

/-- `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC

namespace BusyBeaver.M_1RB0RB_1LCHHH_0LA1LD_1RE0LC_1RF1RE_1RA0RD
open Turing BusyBeaver

/-- `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD"

/-- `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LCHHH_0LA1LD_1RE0LC_1RF1RE_1RA0RD

namespace BusyBeaver.M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF
open Turing BusyBeaver

/-- `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF"

/-- `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF

namespace BusyBeaver.M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC
open Turing BusyBeaver

/-- `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC"

/-- `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC

namespace BusyBeaver.M_1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH
open Turing BusyBeaver

/-- `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---"

/-- `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH

namespace BusyBeaver.M_1RB0RE_1RC0RC_1LDHHH_0LB1LE_1RF0LD_1RA1RF
open Turing BusyBeaver

/-- `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF"

/-- `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1RC0RC_1LDHHH_0LB1LE_1RF0LD_1RA1RF

namespace BusyBeaver.M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC
open Turing BusyBeaver

/-- `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC"

/-- `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC

namespace BusyBeaver.M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA
open Turing BusyBeaver

/-- `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA"

/-- `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA

namespace BusyBeaver.M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB
open Turing BusyBeaver

/-- `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"

/-- `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB

namespace BusyBeaver.M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD
open Turing BusyBeaver

/-- `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD"

/-- `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD

namespace BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB
open Turing BusyBeaver

/-- `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB"

/-- `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB

namespace BusyBeaver.M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB
open Turing BusyBeaver

/-- `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB"

/-- `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB

namespace BusyBeaver.M_1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LBHHH
open Turing BusyBeaver

/-- `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---"

/-- `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LBHHH

namespace BusyBeaver.M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE
open Turing BusyBeaver

/-- `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE"

/-- `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE

namespace BusyBeaver.M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB
open Turing BusyBeaver

/-- `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB"

/-- `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB

namespace BusyBeaver.M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA
open Turing BusyBeaver

/-- `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA"

/-- `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA

namespace BusyBeaver.M_1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH
open Turing BusyBeaver

/-- `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---"

/-- `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH

namespace BusyBeaver.M_1RB1RA_1RC0RF_1RD0RD_1LEHHH_0LC1LF_1RA0LE
open Turing BusyBeaver

/-- `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE"

/-- `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1RC0RF_1RD0RD_1LEHHH_0LC1LF_1RA0LE

namespace BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD
open Turing BusyBeaver

/-- `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD"

/-- `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD

namespace BusyBeaver.M_1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LAHHH
open Turing BusyBeaver

/-- `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---"

/-- `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LAHHH

namespace BusyBeaver.M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC
open Turing BusyBeaver

/-- `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC"

/-- `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC

namespace BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE
open Turing BusyBeaver

/-- `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE"

/-- `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE

namespace BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE
open Turing BusyBeaver

/-- `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE"

/-- `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE

namespace BusyBeaver.M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC
open Turing BusyBeaver

/-- `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC"

/-- `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC

namespace BusyBeaver.M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA
open Turing BusyBeaver

/-- `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA"

/-- `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA

namespace BusyBeaver.M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF
open Turing BusyBeaver

/-- `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF"

/-- `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF

namespace BusyBeaver.M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1RE0RF_1RA0LF
open Turing BusyBeaver

/-- `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF"

/-- `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1RE0RF_1RA0LF

namespace BusyBeaver.M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB
open Turing BusyBeaver

/-- `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB"

/-- `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB

namespace BusyBeaver.M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA
open Turing BusyBeaver

/-- `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA"

/-- `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA

namespace BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC
open Turing BusyBeaver

/-- `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC"

/-- `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC

namespace BusyBeaver.M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH
open Turing BusyBeaver

/-- `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---"

/-- `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH

namespace BusyBeaver.M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD
open Turing BusyBeaver

/-- `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD"

/-- `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD

namespace BusyBeaver.M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA
open Turing BusyBeaver

/-- `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"

/-- `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA

namespace BusyBeaver.M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB
open Turing BusyBeaver

/-- `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB"

/-- `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB

namespace BusyBeaver.M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB
open Turing BusyBeaver

/-- `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB"

/-- `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB

namespace BusyBeaver.M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA
open Turing BusyBeaver

/-- `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA"

/-- `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA

namespace BusyBeaver.M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD
open Turing BusyBeaver

/-- `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD"

/-- `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD

namespace BusyBeaver.M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC
open Turing BusyBeaver

/-- `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC"

/-- `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC

namespace BusyBeaver.M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE
open Turing BusyBeaver

/-- `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"

/-- `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE

namespace BusyBeaver.M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD
open Turing BusyBeaver

/-- `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD"

/-- `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD

namespace BusyBeaver.M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC
open Turing BusyBeaver

/-- `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC"

/-- `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC

namespace BusyBeaver.M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA
open Turing BusyBeaver

/-- `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"

/-- `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA

namespace BusyBeaver.M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB
open Turing BusyBeaver

/-- `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB"

/-- `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB

namespace BusyBeaver.M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH
open Turing BusyBeaver

/-- `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---"

/-- `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH

namespace BusyBeaver.M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA
open Turing BusyBeaver

/-- `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA"

/-- `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA

namespace BusyBeaver.M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD
open Turing BusyBeaver

/-- `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD"

/-- `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD

namespace BusyBeaver.M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH
open Turing BusyBeaver

/-- `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---"

/-- `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH

namespace BusyBeaver.M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA
open Turing BusyBeaver

/-- `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA"

/-- `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA

namespace BusyBeaver.M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH
open Turing BusyBeaver

/-- `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---"

/-- `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH

namespace BusyBeaver.M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB
open Turing BusyBeaver

/-- `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB"

/-- `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB

namespace BusyBeaver.M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH
open Turing BusyBeaver

/-- `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---"

/-- `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH

namespace BusyBeaver.M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD
open Turing BusyBeaver

/-- `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD"

/-- `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD

namespace BusyBeaver.M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---"

/-- `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH

namespace BusyBeaver.M_1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RAHHH
open Turing BusyBeaver

/-- `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---"

/-- `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RAHHH

namespace BusyBeaver.M_1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RAHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---"

/-- `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RAHHH

namespace BusyBeaver.M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC
open Turing BusyBeaver

/-- `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC"

/-- `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC

namespace BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB
open Turing BusyBeaver

/-- `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB"

/-- `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB

namespace BusyBeaver.M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB
open Turing BusyBeaver

/-- `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB"

/-- `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB

namespace BusyBeaver.M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF
open Turing BusyBeaver

/-- `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF"

/-- `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF

namespace BusyBeaver.M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH
open Turing BusyBeaver

/-- `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---"

/-- `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH

namespace BusyBeaver.M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC
open Turing BusyBeaver

/-- `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"

/-- `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC

namespace BusyBeaver.M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD
open Turing BusyBeaver

/-- `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD"

/-- `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD

namespace BusyBeaver.M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD
open Turing BusyBeaver

/-- `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD"

/-- `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD

namespace BusyBeaver.M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB
open Turing BusyBeaver

/-- `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB"

/-- `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB

namespace BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE
open Turing BusyBeaver

/-- `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE"

/-- `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE

namespace BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_HHH1RD
open Turing BusyBeaver

/-- `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD"

/-- `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_HHH1RD

namespace BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE
open Turing BusyBeaver

/-- `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE"

/-- `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE

namespace BusyBeaver.M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC
open Turing BusyBeaver

/-- `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC"

/-- `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC

namespace BusyBeaver.M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH
open Turing BusyBeaver

/-- `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---"

/-- `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH

namespace BusyBeaver.M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH
open Turing BusyBeaver

/-- `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---"

/-- `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH

namespace BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE
open Turing BusyBeaver

/-- `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"

/-- `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE

namespace BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE
open Turing BusyBeaver

/-- `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE"

/-- `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE

namespace BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA
open Turing BusyBeaver

/-- `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA"

/-- `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA

namespace BusyBeaver.M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC
open Turing BusyBeaver

/-- `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC"

/-- `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC

namespace BusyBeaver.M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA
open Turing BusyBeaver

/-- `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA"

/-- `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA

namespace BusyBeaver.M_1RBHHH_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB
open Turing BusyBeaver

/-- `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB"

/-- `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB

namespace BusyBeaver.M_1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0REHHH
open Turing BusyBeaver

/-- `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---"

/-- `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0REHHH

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LAHHH
open Turing BusyBeaver

/-- `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---"

/-- `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LAHHH

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH
open Turing BusyBeaver

/-- `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---"

/-- `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LAHHH
open Turing BusyBeaver

/-- `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---"

/-- `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LAHHH

namespace BusyBeaver.M_1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RAHHH
open Turing BusyBeaver

/-- `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---"

/-- `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RAHHH

namespace BusyBeaver.M_1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LAHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---"

/-- `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LAHHH

namespace BusyBeaver.M_1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RDHHH
open Turing BusyBeaver

/-- `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---"

/-- `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RDHHH

namespace BusyBeaver.M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA
open Turing BusyBeaver

/-- `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA"

/-- `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA

namespace BusyBeaver.M_1RB0RB_0LC0RA_1LE1LD_0LEHHH_1LF0LC_1RA1LB
open Turing BusyBeaver

/-- `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB"

/-- `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RB_0LC0RA_1LE1LD_0LEHHH_1LF0LC_1RA1LB

namespace BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---"

/-- `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LCHHH

namespace BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---"

/-- `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LCHHH

namespace BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---"

/-- `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LCHHH

namespace BusyBeaver.M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RBHHH
open Turing BusyBeaver

/-- `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---"

/-- `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RBHHH

namespace BusyBeaver.M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RBHHH
open Turing BusyBeaver

/-- `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---"

/-- `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RBHHH

namespace BusyBeaver.M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RBHHH
open Turing BusyBeaver

/-- `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---"

/-- `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RBHHH

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE
open Turing BusyBeaver

/-- `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE"

/-- `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE

namespace BusyBeaver.M_1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LBHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---"

/-- `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LBHHH

namespace BusyBeaver.M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA
open Turing BusyBeaver

/-- `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA"

/-- `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA

namespace BusyBeaver.M_1RB0RE_1LCHHH_0RA0LD_1LC1LD_1RF0LA_1RC1RE
open Turing BusyBeaver

/-- `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE"

/-- `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LCHHH_0RA0LD_1LC1LD_1RF0LA_1RC1RE

namespace BusyBeaver.M_1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RCHHH
open Turing BusyBeaver

/-- `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---"

/-- `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RCHHH

namespace BusyBeaver.M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC
open Turing BusyBeaver

/-- `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC"

/-- `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC

namespace BusyBeaver.M_1RB1LC_1LA0RE_0LDHHH_1RE0LF_1RF0RD_1LD0LB
open Turing BusyBeaver

/-- `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB"

/-- `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA0RE_0LDHHH_1RE0LF_1RF0RD_1LD0LB

namespace BusyBeaver.M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD
open Turing BusyBeaver

/-- `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD"

/-- `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD

namespace BusyBeaver.M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH
open Turing BusyBeaver

/-- `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---"

/-- `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH

namespace BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH0RC
open Turing BusyBeaver

/-- `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC"

/-- `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH0RC

namespace BusyBeaver.M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH
open Turing BusyBeaver

/-- `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---"

/-- `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH

namespace BusyBeaver.M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC
open Turing BusyBeaver

/-- `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC"

/-- `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC

namespace BusyBeaver.M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA
open Turing BusyBeaver

/-- `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA"

/-- `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA

namespace BusyBeaver.M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH
open Turing BusyBeaver

/-- `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---"

/-- `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH

namespace BusyBeaver.M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH
open Turing BusyBeaver

/-- `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---"

/-- `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH

namespace BusyBeaver.M_1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RCHHH
open Turing BusyBeaver

/-- `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---"

/-- `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RCHHH

namespace BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE
open Turing BusyBeaver

/-- `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE"

/-- `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE

namespace BusyBeaver.M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD
open Turing BusyBeaver

/-- `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD"

/-- `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_stack_reduction : HasStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD

namespace BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH
open Turing BusyBeaver

/-- `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---"

/-- `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH

namespace BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA
open Turing BusyBeaver

/-- `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA"

/-- `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA

namespace BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA
open Turing BusyBeaver

/-- `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA"

/-- `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA

namespace BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD
open Turing BusyBeaver

/-- `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD"

/-- `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD

namespace BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH
open Turing BusyBeaver

/-- `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---"

/-- `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH

namespace BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC
open Turing BusyBeaver

/-- `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC"

/-- `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC

namespace BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH
open Turing BusyBeaver

/-- `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---"

/-- `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH

namespace BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH
open Turing BusyBeaver

/-- `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---"

/-- `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH

namespace BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH
open Turing BusyBeaver

/-- `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---"

/-- `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH

namespace BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH
open Turing BusyBeaver

/-- `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---"

/-- `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH

namespace BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC
open Turing BusyBeaver

/-- `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC"

/-- `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC

namespace BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB
open Turing BusyBeaver

/-- `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB"

/-- `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH
open Turing BusyBeaver

/-- `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---"

/-- `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH
open Turing BusyBeaver

/-- `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---"

/-- `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH

namespace BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE
open Turing BusyBeaver

/-- `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE"

/-- `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

namespace BusyBeaver.M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA
open Turing BusyBeaver

/-- `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA"

/-- `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA

namespace BusyBeaver.M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH
open Turing BusyBeaver

/-- `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---"

/-- `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH

namespace BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB
open Turing BusyBeaver

/-- `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB"

/-- `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH
open Turing BusyBeaver

/-- `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---"

/-- `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH
open Turing BusyBeaver

/-- `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---"

/-- `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH
open Turing BusyBeaver

/-- `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---"

/-- `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH

namespace BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA
open Turing BusyBeaver

/-- `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA"

/-- `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA

namespace BusyBeaver.M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD
open Turing BusyBeaver

/-- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD"

/-- `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_word_run_reduction : HasWordRunReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---"

/-- `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH

namespace BusyBeaver.M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA
open Turing BusyBeaver

/-- `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA"

/-- `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA

namespace BusyBeaver.M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA
open Turing BusyBeaver

/-- `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA"

/-- `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA

namespace BusyBeaver.M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH
open Turing BusyBeaver

/-- `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---"

/-- `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH

namespace BusyBeaver.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC
open Turing BusyBeaver

/-- `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC"

/-- `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC

namespace BusyBeaver.M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH
open Turing BusyBeaver

/-- `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---"

/-- `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH

namespace BusyBeaver.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH
open Turing BusyBeaver

/-- `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---"

/-- `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH

namespace BusyBeaver.M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD
open Turing BusyBeaver

/-- `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD"

/-- `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD

namespace BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA
open Turing BusyBeaver

/-- `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA"

/-- `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA

namespace BusyBeaver.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD
open Turing BusyBeaver

/-- `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD"

/-- `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD

namespace BusyBeaver.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH
open Turing BusyBeaver

/-- `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---"

/-- `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH

namespace BusyBeaver.M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH
open Turing BusyBeaver

/-- `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---"

/-- `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH

namespace BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RA1LB
open Turing BusyBeaver

/-- `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB"

/-- `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RA1LB

namespace BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB
open Turing BusyBeaver

/-- `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB"

/-- `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB

namespace BusyBeaver.M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA
open Turing BusyBeaver

/-- `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA"

/-- `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA

namespace BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---"

/-- `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH

namespace BusyBeaver.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---"

/-- `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH

namespace BusyBeaver.M_1RB1LB_1LC0LD_HHH1LD_1RE0LA_0RF1RD_1RA1RE
open Turing BusyBeaver

/-- `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE"

/-- `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1LB_1LC0LD_HHH1LD_1RE0LA_0RF1RD_1RA1RE

namespace BusyBeaver.M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC
open Turing BusyBeaver

/-- `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC"

/-- `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC

namespace BusyBeaver.M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB
open Turing BusyBeaver

/-- `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB"

/-- `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB

namespace BusyBeaver.M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA
open Turing BusyBeaver

/-- `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA"

/-- `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA

namespace BusyBeaver.M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA
open Turing BusyBeaver

/-- `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA"

/-- `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA

namespace BusyBeaver.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE
open Turing BusyBeaver

/-- `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE"

/-- `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE

namespace BusyBeaver.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC
open Turing BusyBeaver

/-- `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC"

/-- `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC

namespace BusyBeaver.M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD
open Turing BusyBeaver

/-- `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD"

/-- `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD

namespace BusyBeaver.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB
open Turing BusyBeaver

/-- `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB"

/-- `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB

namespace BusyBeaver.M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA
open Turing BusyBeaver

/-- `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA"

/-- `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA

namespace BusyBeaver.M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE
open Turing BusyBeaver

/-- `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE"

/-- `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE

namespace BusyBeaver.M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC
open Turing BusyBeaver

/-- `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC"

/-- `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC

namespace BusyBeaver.M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH
open Turing BusyBeaver

/-- `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---"

/-- `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH

namespace BusyBeaver.M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA1RF
open Turing BusyBeaver

/-- `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF"

/-- `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA1RF

namespace BusyBeaver.M_1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_HHH0RE
open Turing BusyBeaver

/-- `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE"

/-- `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_HHH0RE

namespace BusyBeaver.M_1RB0LD_1RCHHH_0RD0RE_1LE0RF_0LA0LD_1RD0RB
open Turing BusyBeaver

/-- `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB"

/-- `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RCHHH_0RD0RE_1LE0RF_0LA0LD_1RD0RB

namespace BusyBeaver.M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC
open Turing BusyBeaver

/-- `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"

/-- `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC

namespace BusyBeaver.M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC
open Turing BusyBeaver

/-- `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"

/-- `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC

namespace BusyBeaver.M_1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_HHH0RD
open Turing BusyBeaver

/-- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD"

/-- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_HHH0RD

namespace BusyBeaver.M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---"

/-- `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH

namespace BusyBeaver.M_1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RFHHH_0RB0RC
open Turing BusyBeaver

/-- `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC"

/-- `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RFHHH_0RB0RC

namespace BusyBeaver.M_1RB0RF_0LCHHH_1LD1LC_1RE0LA_1RA1RD_0RD1RF
open Turing BusyBeaver

/-- `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF"

/-- `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_0LCHHH_1LD1LC_1RE0LA_1RA1RD_0RD1RF

namespace BusyBeaver.M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF
open Turing BusyBeaver

/-- `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF"

/-- `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF

namespace BusyBeaver.M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF
open Turing BusyBeaver

/-- `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF"

/-- `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF

namespace BusyBeaver.M_1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RFHHH_1RA1LA
open Turing BusyBeaver

/-- `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA"

/-- `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RFHHH_1RA1LA

namespace BusyBeaver.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB
open Turing BusyBeaver

/-- `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"

/-- `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB

namespace BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB1LF
open Turing BusyBeaver

/-- `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF"

/-- `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB1LF

namespace BusyBeaver.M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB
open Turing BusyBeaver

/-- `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB"

/-- `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB

namespace BusyBeaver.M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE1RF
open Turing BusyBeaver

/-- `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF"

/-- `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE1RF

namespace BusyBeaver.M_1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_HHH0RC
open Turing BusyBeaver

/-- `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC"

/-- `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_HHH0RC

namespace BusyBeaver.M_1RBHHH_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA
open Turing BusyBeaver

/-- `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA"

/-- `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA

namespace BusyBeaver.M_1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_HHH1LA
open Turing BusyBeaver

/-- `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA"

/-- `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_HHH1LA

namespace BusyBeaver.M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_1RA0RE
open Turing BusyBeaver

/-- `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE"

/-- `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_1RA0RE

namespace BusyBeaver.M_1RB0LA_0RCHHH_1RD0LE_0LC0RE_1RF0RB_1LA1RD
open Turing BusyBeaver

/-- `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD"

/-- `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RCHHH_1RD0LE_0LC0RE_1RF0RB_1LA1RD

namespace BusyBeaver.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE
open Turing BusyBeaver

/-- `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE"

/-- `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE

namespace BusyBeaver.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA
open Turing BusyBeaver

/-- `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA"

/-- `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_HHH0RA

namespace BusyBeaver.M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH
open Turing BusyBeaver

/-- `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---"

/-- `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH

namespace BusyBeaver.M_1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LCHHH_1LD0LA
open Turing BusyBeaver

/-- `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA"

/-- `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LCHHH_1LD0LA

namespace BusyBeaver.M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH
open Turing BusyBeaver

/-- `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---"

/-- `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH

namespace BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD
open Turing BusyBeaver

/-- `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD"

/-- `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD

namespace BusyBeaver.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH
open Turing BusyBeaver

/-- `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---"

/-- `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RAHHH

namespace BusyBeaver.M_1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1REHHH
open Turing BusyBeaver

/-- `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---"

/-- `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1REHHH

namespace BusyBeaver.M_1RB1RC_1LC0RC_0RA0LD_0LEHHH_0LF1LD_1LC1LE
open Turing BusyBeaver

/-- `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE"

/-- `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RC_1LC0RC_0RA0LD_0LEHHH_0LF1LD_1LC1LE

namespace BusyBeaver.M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH
open Turing BusyBeaver

/-- `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---"

/-- `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH

namespace BusyBeaver.M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB
open Turing BusyBeaver

/-- `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB"

/-- `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB

namespace BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA
open Turing BusyBeaver

/-- `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA"

/-- `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA

namespace BusyBeaver.M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD
open Turing BusyBeaver

/-- `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD"

/-- `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD

namespace BusyBeaver.M_1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LEHHH
open Turing BusyBeaver

/-- `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---"

/-- `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LEHHH

namespace BusyBeaver.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH
open Turing BusyBeaver

/-- `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---"

/-- `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH

namespace BusyBeaver.M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC
open Turing BusyBeaver

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC"

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC

namespace BusyBeaver.M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA
open Turing BusyBeaver

/-- `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA"

/-- `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---"

/-- `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH

namespace BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA
open Turing BusyBeaver

/-- `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA"

/-- `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA

namespace BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE
open Turing BusyBeaver

/-- `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE"

/-- `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE

namespace BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB
open Turing BusyBeaver

/-- `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB"

/-- `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB

namespace BusyBeaver.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD
open Turing BusyBeaver

/-- `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD"

/-- `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD

namespace BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH
open Turing BusyBeaver

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---"

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH

namespace BusyBeaver.M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD
open Turing BusyBeaver

/-- `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD"

/-- `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD

namespace BusyBeaver.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH
open Turing BusyBeaver

/-- `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---"

/-- `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH

namespace BusyBeaver.M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE
open Turing BusyBeaver

/-- `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE"

/-- `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE

namespace BusyBeaver.M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD
open Turing BusyBeaver

/-- `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD"

/-- `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD

namespace BusyBeaver.M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB
open Turing BusyBeaver

/-- `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB"

/-- `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH
open Turing BusyBeaver

/-- `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---"

/-- `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH

namespace BusyBeaver.M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH
open Turing BusyBeaver

/-- `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---"

/-- `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH

namespace BusyBeaver.M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC
open Turing BusyBeaver

/-- `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC"

/-- `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC

namespace BusyBeaver.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB
open Turing BusyBeaver

/-- `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB"

/-- `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB

namespace BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
open Turing BusyBeaver

/-- `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE"

/-- `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE

namespace BusyBeaver.M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_0RA0LA
open Turing BusyBeaver

/-- `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA"

/-- `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_0RA0LA

namespace BusyBeaver.M_1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LAHHH
open Turing BusyBeaver

/-- `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---"

/-- `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LAHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LEHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LEHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RBHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0REHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0REHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LEHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LEHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RCHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RCHHH

namespace BusyBeaver.M_1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LCHHH
open Turing BusyBeaver

/-- `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---"

/-- `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LCHHH

namespace BusyBeaver.M_1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RBHHH
open Turing BusyBeaver

/-- `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---"

/-- `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RBHHH

namespace BusyBeaver.M_1RB0LD_0LB1RC_0RDHHH_1RE0RF_1LF0RA_0LA0LF
open Turing BusyBeaver

/-- `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF"

/-- `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_0LB1RC_0RDHHH_1RE0RF_1LF0RA_0LA0LF

namespace BusyBeaver.M_1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RCHHH
open Turing BusyBeaver

/-- `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---"

/-- `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RCHHH

namespace BusyBeaver.M_1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RAHHH
open Turing BusyBeaver

/-- `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---"

/-- `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RAHHH

namespace BusyBeaver.M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF
open Turing BusyBeaver

/-- `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF"

/-- `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF

namespace BusyBeaver.M_1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_HHH0LB
open Turing BusyBeaver

/-- `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB"

/-- `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_HHH0LB

namespace BusyBeaver.M_1RB0RA_1RC0RF_1RD1LE_1REHHH_1LF1LE_1RA0LE
open Turing BusyBeaver

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE"

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RF_1RD1LE_1REHHH_1LF1LE_1RA0LE

namespace BusyBeaver.M_1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RAHHH_1LA1RE
open Turing BusyBeaver

/-- `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE"

/-- `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RAHHH_1LA1RE

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RAHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RAHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LCHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RAHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RAHHH

namespace BusyBeaver.M_1RB0RC_1RC1RA_1LD0RA_0LE1RA_HHH1LF_1RB0LF
open Turing BusyBeaver

/-- `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF"

/-- `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1RC1RA_1LD0RA_0LE1RA_HHH1LF_1RB0LF

namespace BusyBeaver.M_1RB0RD_0LC0LF_1RD1LB_0REHHH_1RA0LC_0LA1LF
open Turing BusyBeaver

/-- `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF"

/-- `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RD_0LC0LF_1RD1LB_0REHHH_1RA0LC_0LA1LF

namespace BusyBeaver.M_1RB0RD_1RC1LE_1LDHHH_1RF0LE_1LD1LE_1RA0RF
open Turing BusyBeaver

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF"

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RD_1RC1LE_1LDHHH_1RF0LE_1LD1LE_1RA0RF

namespace BusyBeaver.M_1RB0RE_1LC0LE_HHH1LD_1LE1LB_1RA0LF_0RD1LA
open Turing BusyBeaver

/-- `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA"

/-- `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0LE_HHH1LD_1LE1LB_1RA0LF_0RD1LA

namespace BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LDHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"

/-- `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LDHHH

namespace BusyBeaver.M_1RB0RF_1LC0RA_1LD1LB_0LEHHH_1LA0LA_1RE1LD
open Turing BusyBeaver

/-- `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD"

/-- `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC0RA_1LD1LB_0LEHHH_1LA0LA_1RE1LD

namespace BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH
open Turing BusyBeaver

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---"

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH

namespace BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RAHHH
open Turing BusyBeaver

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---"

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RAHHH

namespace BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RAHHH
open Turing BusyBeaver

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---"

/-- `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RAHHH

namespace BusyBeaver.M_1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LAHHH
open Turing BusyBeaver

/-- `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---"

/-- `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LAHHH

namespace BusyBeaver.M_1RB1LC_1LC0RF_0LF1LD_0LEHHH_1RF1LC_1LE0RA
open Turing BusyBeaver

/-- `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA"

/-- `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LC_1LC0RF_0LF1LD_0LEHHH_1RF1LC_1LE0RA

namespace BusyBeaver.M_1RB1LC_1RCHHH_1LD1LC_1RE0LC_1RF0RE_1RA0RD
open Turing BusyBeaver

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD"

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LC_1RCHHH_1LD1LC_1RE0LC_1RF0RE_1RA0RD

namespace BusyBeaver.M_1RB1LD_1LCHHH_1RE0LD_1LC1LD_1RF0RE_1RA0RC
open Turing BusyBeaver

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC"

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_1LCHHH_1RE0LD_1LC1LD_1RF0RE_1RA0RC

namespace BusyBeaver.M_1RB1LE_0RCHHH_1RD0LA_1RE0RB_0LA0LF_0LD1LF
open Turing BusyBeaver

/-- `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF"

/-- `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LE_0RCHHH_1RD0LA_1RE0RB_0LA0LF_0LD1LF

namespace BusyBeaver.M_1RB1RD_1LC0RD_0LE1RD_1RA0RB_HHH1LF_1RA0LF
open Turing BusyBeaver

/-- `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF"

/-- `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0RD_0LE1RD_1RA0RB_HHH1LF_1RA0LF

namespace BusyBeaver.M_1RB1RD_1LC0RF_1LD0LB_1RE0RB_HHH1RA_0LA1RC
open Turing BusyBeaver

/-- `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC"

/-- `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0RF_1LD0LB_1RE0RB_HHH1RA_0LA1RC

namespace BusyBeaver.M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB
open Turing BusyBeaver

/-- `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB"

/-- `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB

namespace BusyBeaver.M_1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RAHHH
open Turing BusyBeaver

/-- `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---"

/-- `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RAHHH

namespace BusyBeaver.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC
open Turing BusyBeaver

/-- `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"

/-- `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC

namespace BusyBeaver.M_1RBHHH_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD
open Turing BusyBeaver

/-- `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD"

/-- `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD

namespace BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RB0RE_0RF0LD_1LF0LA
open Turing BusyBeaver

/-- `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA"

/-- `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RB0RE_0RF0LD_1LF0LA

namespace BusyBeaver.M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC
open Turing BusyBeaver

/-- `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC"

/-- `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC

namespace BusyBeaver.M_1RB0LB_1RC0LA_1RDHHH_0RE1LD_1LF0RF_1LA1RB
open Turing BusyBeaver

/-- `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB"

/-- `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC0LA_1RDHHH_0RE1LD_1LF0RF_1LA1RB

namespace BusyBeaver.M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH
open Turing BusyBeaver

/-- `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---"

/-- `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH

namespace BusyBeaver.M_1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LFHHH_0LA1RF
open Turing BusyBeaver

/-- `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF"

/-- `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LFHHH_0LA1RF

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LCHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LCHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LDHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LDHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LBHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LDHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LDHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RAHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RAHHH

namespace BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---"

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RBHHH

namespace BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---"

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RBHHH

namespace BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1REHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---"

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1REHHH

namespace BusyBeaver.M_1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH
open Turing BusyBeaver

/-- `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---"

/-- `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH

namespace BusyBeaver.M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA0RF
open Turing BusyBeaver

/-- `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF"

/-- `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA0RF

namespace BusyBeaver.M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA1LD
open Turing BusyBeaver

/-- `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD"

/-- `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA1LD

namespace BusyBeaver.M_1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LCHHH
open Turing BusyBeaver

/-- `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---"

/-- `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LCHHH

namespace BusyBeaver.M_1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RFHHH_1LA1LF
open Turing BusyBeaver

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF"

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RFHHH_1LA1LF

namespace BusyBeaver.M_1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LEHHH
open Turing BusyBeaver

/-- `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---"

/-- `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LEHHH

namespace BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_HHH1LA
open Turing BusyBeaver

/-- `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA"

/-- `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_HHH1LA

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RDHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RDHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0REHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0REHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1REHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1REHHH

namespace BusyBeaver.M_1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RAHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---"

/-- `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RAHHH

namespace BusyBeaver.M_1RB0RF_0LCHHH_1LD1LC_1RE0LA_1RA1RD_0RD0RF
open Turing BusyBeaver

/-- `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF"

/-- `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_0LCHHH_1LD1LC_1RE0LA_1RA1RD_0RD0RF

namespace BusyBeaver.M_1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RCHHH
open Turing BusyBeaver

/-- `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---"

/-- `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RCHHH

namespace BusyBeaver.M_1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_HHH1LB
open Turing BusyBeaver

/-- `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB"

/-- `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_HHH1LB

namespace BusyBeaver.M_1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LBHHH
open Turing BusyBeaver

/-- `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---"

/-- `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LBHHH

namespace BusyBeaver.M_1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LAHHH
open Turing BusyBeaver

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---"

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LAHHH

namespace BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF
open Turing BusyBeaver

/-- `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF"

/-- `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF

namespace BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB1RE
open Turing BusyBeaver

/-- `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE"

/-- `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB1RE

namespace BusyBeaver.M_1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LDHHH
open Turing BusyBeaver

/-- `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---"

/-- `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LDHHH

namespace BusyBeaver.M_1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_HHH1RB
open Turing BusyBeaver

/-- `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB"

/-- `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_HHH1RB

namespace BusyBeaver.M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC
open Turing BusyBeaver

/-- `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC"

/-- `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC

namespace BusyBeaver.M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE0RF
open Turing BusyBeaver

/-- `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF"

/-- `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE0RF

namespace BusyBeaver.M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE1LC
open Turing BusyBeaver

/-- `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC"

/-- `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE1LC

namespace BusyBeaver.M_1RB1RF_1LC0LA_HHH0LD_1LE1RB_0RA0LB_1RE0RE
open Turing BusyBeaver

/-- `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE"

/-- `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RF_1LC0LA_HHH0LD_1LE1RB_0RA0LB_1RE0RE

namespace BusyBeaver.M_1RBHHH_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA
open Turing BusyBeaver

/-- `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA"

/-- `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA

namespace BusyBeaver.M_1RBHHH_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF
open Turing BusyBeaver

/-- `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF"

/-- `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LDHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LDHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LBHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RAHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RAHHH

namespace BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
open Turing BusyBeaver

/-- `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA"

/-- `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA

namespace BusyBeaver.M_1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RAHHH
open Turing BusyBeaver

/-- `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---"

/-- `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RAHHH

namespace BusyBeaver.M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH
open Turing BusyBeaver

/-- `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---"

/-- `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH

namespace BusyBeaver.M_1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LFHHH_1LA1LF
open Turing BusyBeaver

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF"

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LFHHH_1LA1LF

namespace BusyBeaver.M_1RB0RA_1LC0RA_0LF0LD_1LEHHH_0LC0LB_1LA0RE
open Turing BusyBeaver

/-- `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE"

/-- `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_1LC0RA_0LF0LD_1LEHHH_0LC0LB_1LA0RE

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RCHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RCHHH

namespace BusyBeaver.M_1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RDHHH
open Turing BusyBeaver

/-- `1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---"

/-- `1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RDHHH

namespace BusyBeaver.M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB
open Turing BusyBeaver

/-- `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB"

/-- `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB

namespace BusyBeaver.M_1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RAHHH
open Turing BusyBeaver

/-- `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---"

/-- `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RAHHH

namespace BusyBeaver.M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA
open Turing BusyBeaver

/-- `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"

/-- `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA

namespace BusyBeaver.M_1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_HHH1LB
open Turing BusyBeaver

/-- `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB"

/-- `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_HHH1LB

namespace BusyBeaver.M_1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0REHHH
open Turing BusyBeaver

/-- `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---"

/-- `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0REHHH

namespace BusyBeaver.M_1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LFHHH_1LA0LA
open Turing BusyBeaver

/-- `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA"

/-- `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LFHHH_1LA0LA

namespace BusyBeaver.M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC
open Turing BusyBeaver

/-- `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC"

/-- `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC

namespace BusyBeaver.M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE
open Turing BusyBeaver

/-- `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE"

/-- `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE

namespace BusyBeaver.M_1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RDHHH_1RA1RD
open Turing BusyBeaver

/-- `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD"

/-- `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RDHHH_1RA1RD

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LBHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LCHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LCHHH

namespace BusyBeaver.M_1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RBHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---"

/-- `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RBHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1REHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1REHHH

namespace BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0REHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---"

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0REHHH

namespace BusyBeaver.M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH
open Turing BusyBeaver

/-- `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---"

/-- `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH

namespace BusyBeaver.M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE
open Turing BusyBeaver

/-- `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE"

/-- `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE

namespace BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
open Turing BusyBeaver

/-- `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD"

/-- `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD

namespace BusyBeaver.M_1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RDHHH
open Turing BusyBeaver

/-- `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---"

/-- `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RDHHH

namespace BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA
open Turing BusyBeaver

/-- `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA"

/-- `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RDHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RDHHH

namespace BusyBeaver.M_1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RCHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---"

/-- `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RCHHH

namespace BusyBeaver.M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB
open Turing BusyBeaver

/-- `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB"

/-- `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB

namespace BusyBeaver.M_1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LBHHH
open Turing BusyBeaver

/-- `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---"

/-- `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LBHHH

namespace BusyBeaver.M_1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LBHHH
open Turing BusyBeaver

/-- `1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---"

/-- `1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LBHHH

namespace BusyBeaver.M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE
open Turing BusyBeaver

/-- `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE"

/-- `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE

namespace BusyBeaver.M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF
open Turing BusyBeaver

/-- `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF"

/-- `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF

namespace BusyBeaver.M_1RBHHH_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA
open Turing BusyBeaver

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA"

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RAHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RAHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RAHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---"

/-- `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RAHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---"

/-- `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH

namespace BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LAHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---"

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LAHHH

namespace BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH
open Turing BusyBeaver

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---"

/-- `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LAHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LAHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LBHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LBHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LBHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LBHHH

namespace BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LDHHH
open Turing BusyBeaver

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---"

/-- `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_transducer_reduction : HasTransducerReduction target := by sorry
end BusyBeaver.M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LDHHH

namespace BusyBeaver.M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC
open Turing BusyBeaver

/-- `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC"

/-- `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC

namespace BusyBeaver.M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA
open Turing BusyBeaver

/-- `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA"

/-- `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA

namespace BusyBeaver.M_1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_HHH0LD
open Turing BusyBeaver

/-- `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD"

/-- `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target := by sorry
end BusyBeaver.M_1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_HHH0LD

namespace BusyBeaver.M_1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RFHHH_0LC0LF
open Turing BusyBeaver

/-- `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF"

/-- `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RFHHH_0LC0LF

namespace BusyBeaver.M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF
open Turing BusyBeaver

/-- `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF"

/-- `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF

namespace BusyBeaver.M_1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RCHHH
open Turing BusyBeaver

/-- `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---"

/-- `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RCHHH

namespace BusyBeaver.M_1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LCHHH
open Turing BusyBeaver

/-- `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---"

/-- `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LCHHH

namespace BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LBHHH
open Turing BusyBeaver

/-- `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---"

/-- `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LBHHH

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RAHHH
open Turing BusyBeaver

/-- `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---"

/-- `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RAHHH

namespace BusyBeaver.M_1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH
open Turing BusyBeaver

/-- `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---"

/-- `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

theorem has_odometer_reduction : HasOdometerReduction target := by sorry
end BusyBeaver.M_1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RBHHH

namespace BusyBeaver.M_1RB3LA1LA1RA3RA_2LB2RAHHH4RB1LB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LA1LA1RA3RA_2LB2RA---4RB1LB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

def pat_A0 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 .default) }

def pat_A1 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 .default)) }

def pat_A2 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 (.sym 1 .default))) }

def pat_C0 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .default
    head  := some (0 : Fin 2)
    right := .sym 1 (.rep [3] 0 (.rep [1] 1 (.sym 2 .default))) }

def pat_C1 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.rep [1] 2 (.sym 2 .default))) }

def ps : TapePatternSet (Fin 5) (Fin 2) :=
  [(pat_A0, .true), (pat_A1, .true), (pat_A2, .true), (pat_C0, .true), (pat_C1, .true)]

theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end BusyBeaver.M_1RB3LA1LA1RA3RA_2LB2RAHHH4RB1LB

namespace BusyBeaver.M_1RB3LA1LA1RA1RA_2LB2RAHHH4RB1LB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LA1LA1RA1RA_2LB2RA---4RB1LB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

def bVal (k : ℕ) : ℕ :=
  2 ^ (k + 1) - k - 7

def sVal (k : ℕ) : ℕ :=
  2 ^ (k + 1) - 2 * k - 10

def findK (b rem k₀ : ℕ) : ℕ :=
  Nat.rec (fun k => k)
    (fun _ rec k => if b ≤ bVal k then k else rec (k + 1)) rem k₀

inductive State where
  | A1 (x b : ℕ)
  | A2 (x b : ℕ)
  deriving DecidableEq, Repr

def start : State := .A2 1 4

@[simp]
def encode : State → Cfg (Fin 5) (Fin 2)
  | .A1 x b =>
      { q := some (0 : Fin 2)
        tape :=
          { head := (4 : Fin 5)
            left := ListBlank.append (([4] : List (Fin 5)) ^ x) (ListBlank.cons 1 default)
            right := ListBlank.append (([3] : List (Fin 5)) ^ b) (ListBlank.cons 1 default) } }
  | .A2 x b =>
      { q := some (0 : Fin 2)
        tape :=
          { head := (4 : Fin 5)
            left := ListBlank.append (([4] : List (Fin 5)) ^ x) (ListBlank.cons 1 default)
            right :=
              ListBlank.append (([3] : List (Fin 5)) ^ b)
                (ListBlank.cons 1 (ListBlank.cons 1 default)) } }

def next : State → Option State
  | .A1 x b =>
      if x = 0 then
        let k := findK b b 3
        if 2 * b = sVal k then none
        else if b = bVal k then some (.A2 (2 * b - sVal k - 1) 2)
        else some (.A1 (bVal k - b - 1) (2 * b - sVal k))
      else if x = 1 then
        some (.A2 (b + 1) 4)
      else
        some (.A2 (x - 2) (b + 3))
  | .A2 x b =>
      if x = 0 then
        some (.A2 (b + 1) 2)
      else
        some (.A1 (x - 1) (b + 2))

theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry

def pat_A1 : TapePattern (Fin 5) (Fin 2) :=
  { left := .rep [4] 0 (.sym 1 .default)
    head := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 .default)) }

def pat_A2 : TapePattern (Fin 5) (Fin 2) :=
  { left := .rep [4] 0 (.sym 1 .default)
    head := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 (.sym 1 .default))) }

def ps : TapePatternSet (Fin 5) (Fin 2) :=
  [(pat_A1, .true), (pat_A2, .true)]

theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end BusyBeaver.M_1RB3LA1LA1RA1RA_2LB2RAHHH4RB1LB

namespace BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA
open Turing BusyBeaver
local infixr:67 (priority := high) " >> " => ListBlank.cons

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RB---3LA1RA_2LA3RA4LB0LB0LA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

inductive State where
  | C (a b : ℕ)
  deriving DecidableEq, Repr

def start : State := .C 3 0

@[simp]
def encode : State → Cfg (Fin 5) (Fin 2)
  | .C a b =>
      Cfg.headRight (0 : Fin 2) default
        ((0 : Fin 5) >> (2 : Fin 5) >>
          ((([0] : List (Fin 5)) ^ a) +>
            ((([3] : List (Fin 5)) ^ b) +> ((2 : Fin 5) >> default))))

def next : State → Option State
  | .C a b =>
      if a % 2 = 0 then
        if b = 0 then none
        else some (.C (3 * (a / 2) + 3) (b - 1))
      else
        some (.C (3 * (a / 2) + 3) (b + 2))

theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry

def pat_C : TapePattern (Fin 5) (Fin 2) :=
  { left := .default
    head := some (0 : Fin 2)
    right := .sym 0 (.sym 2 (.rep [0] 0 (.rep [3] 1 (.sym 2 .default)))) }

def ps : TapePatternSet (Fin 5) (Fin 2) :=
  [(pat_C, .true)]

theorem has_fixed_arity_reduction : HasFixedArityReduction target := by sorry
end BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA

namespace BusyBeaver.M_1RB2LA0RB0LB3LB_2LA4RB3RA0RAHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA0RB0LB3LB_2LA4RB3RA0RA---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA0RB0LB3LB_2LA4RB3RA0RAHHH

namespace BusyBeaver.M_1RB2LA0RB4LB1RA_1LA3RA1RAHHH0LA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA0RB4LB1RA_1LA3RA1RA---0LA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA0RB4LB1RA_1LA3RA1RAHHH0LA

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA1LA4RA2LA_0LA3RB3LB2RB---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH

namespace BusyBeaver.M_1RB2LA3LA4RA1LA_0LA3LB3RB1RBHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA3LA4RA1LA_0LA3LB3RB1RB---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA3LA4RA1LA_0LA3LB3RB1RBHHH

namespace BusyBeaver.M_1RB2LA4LA1RA1LA_2LB3RB4RBHHH2RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA4LA1RA1LA_2LB3RB4RB---2RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA4LA1RA1LA_2LB3RB4RBHHH2RA

namespace BusyBeaver.M_1RB2LA4RA1LA3LA_0LA2RB3RB2LBHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA4RA1LA3LA_0LA2RB3RB2LB---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA4RA1LA3LA_0LA2RB3RB2LBHHH

namespace BusyBeaver.M_1RB2LA4RA1LA3LA_0LA3RB3LB2RBHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LA4RA1LA3LA_0LA3RB3LB2RB---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2LA4RA1LA3LA_0LA3RB3LB2RBHHH

namespace BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LA4LA2RB_2LA3RA---0RA1LA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA

namespace BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RBHHH0RA1LA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LA4LA2RB_2LA3RB---0RA1LA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RBHHH0RA1LA

namespace BusyBeaver.M_1RB2RA3LA4LA2RB_2LAHHH3LB1RA3RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LA4LA2RB_2LA---3LB1RA3RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA3LA4LA2RB_2LAHHH3LB1RA3RA

namespace BusyBeaver.M_1RB2RA3LAHHH2LB_2LA4RA4RB0RB0LA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LA---2LB_2LA4RA4RB0RB0LA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA3LAHHH2LB_2LA4RA4RB0RB0LA

namespace BusyBeaver.M_1RB2RA3LB4LAHHH_2LA0RB1LA2RB0RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LB4LA---_2LA0RB1LA2RB0RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA3LB4LAHHH_2LA0RB1LA2RB0RA

namespace BusyBeaver.M_1RB2RA3LBHHH2LB_2LA0LA4RB0RB1LA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA3LB---2LB_2LA0LA4RB0RB1LA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA3LBHHH2LB_2LA0LA4RB0RB1LA

namespace BusyBeaver.M_1RB2RA4LA1RB4RB_1LB2LA3RAHHH0LB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RA4LA1RB4RB_1LB2LA3RA---0LB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RA4LA1RB4RB_1LB2LA3RAHHH0LB

namespace BusyBeaver.M_1RB2RB3LA4LA1LA_2LB3RAHHH4RA1RB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RB3LA4LA1LA_2LB3RA---4RA1RB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RB3LA4LA1LA_2LB3RAHHH4RA1RB

namespace BusyBeaver.M_1RB2RB4LA2RA1LA_2LA4RA3LAHHH3RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2RB4LA2RA1LA_2LA4RA3LA---3RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB2RB4LA2RA1LA_2LA4RA3LAHHH3RA

namespace BusyBeaver.M_1RB3LA1LA2RB2RA_2LA4RA3LB1RAHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LA1LA2RB2RA_2LA4RA3LB1RA---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3LA1LA2RB2RA_2LA4RA3LB1RAHHH

namespace BusyBeaver.M_1RB3LA3LB0RB0LA_2LA4RB1LB1RAHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LA3LB0RB0LA_2LA4RB1LB1RA---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3LA3LB0RB0LA_2LA4RB1LB1RAHHH

namespace BusyBeaver.M_1RB3LB4LA0LBHHH_2LA0LA1RB0RA3RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LB4LA0LB---_2LA0LA1RB0RA3RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3LB4LA0LBHHH_2LA0LA1RB0RA3RA

namespace BusyBeaver.M_1RB3LBHHH4LA1RB_2LA4LA4LB3RB1RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LB---4LA1RB_2LA4LA4LB3RB1RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3LBHHH4LA1RB_2LA4LA4LB3RB1RA

namespace BusyBeaver.M_1RB3RA3RB4LA1LA_1LB2LA1LAHHH1RB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RA3RB4LA1LA_1LB2LA1LA---1RB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3RA3RB4LA1LA_1LB2LA1LAHHH1RB

namespace BusyBeaver.M_1RB3RB1LA2LA3RA_1LB2RA4RB0LAHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RB1LA2LA3RA_1LB2RA4RB0LA---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3RB1LA2LA3RA_1LB2RA4RB0LAHHH

namespace BusyBeaver.M_1RB3RB1LB2RAHHH_2LA2RB1LA4LB0RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RB1LB2RA---_2LA2RB1LA4LB0RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3RB1LB2RAHHH_2LA2RB1LA4LB0RA

namespace BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RB---3LA1RA_2LA3RA4LB0LB1LB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB

namespace BusyBeaver.M_1RB3RBHHH4RA2RA_2LA2RA3LB4LB1LB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RB---4RA2RA_2LA2RA3LB4LB1LB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB3RBHHH4RA2RA_2LA2RA3LB4LB1LB

namespace BusyBeaver.M_1RB4LA1RA1RB1LA_2LB3LAHHH4RA2RB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB4LA1RA1RB1LA_2LB3LA---4RA2RB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB4LA1RA1RB1LA_2LB3LAHHH4RA2RB

namespace BusyBeaver.M_1RB4RB4RA1LA3LA_1LB2LA3RB2RBHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB4RB4RA1LA3LA_1LB2LA3RB2RB---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RB4RB4RA1LA3LA_1LB2LA3RB2RBHHH

namespace BusyBeaver.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---0RB0LA2RA_2LB2LA3RA4LB0LB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB

namespace BusyBeaver.M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---3LB4RB0LA_2LB3LA3RB4RA0RA"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA

namespace BusyBeaver.M_1RBHHH4LB0LA4RA_2LB2LA3RA4LB0RB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---4LB0LA4RA_2LB2LA3RA4LB0RB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH4LB0LA4RA_2LB2LA3RA4LB0RB

namespace BusyBeaver.M_1RBHHH4LB1RA4RA_2LB2LA3RA4LB0RB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---4LB1RA4RA_2LB2LA3RA4LB0RB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH4LB1RA4RA_2LB2LA3RA4LB0RB

namespace BusyBeaver.M_1RBHHH4RB2RB4LA_2LB3LA3LB0RA0RB
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---4RB2RB4LA_2LB3LA3LB0RA0RB"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem has_segmented_reduction : HasSegmentedReduction target := by sorry
end BusyBeaver.M_1RBHHH4RB2RB4LA_2LB3LA3LB0RA0RB

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB2LB3LA0RA1LB_2LA4RA3RB3LA---"

abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

theorem is_not_halt : IsNotHalt target := by sorry
end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

namespace BusyBeaver.M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD
open Turing BusyBeaver

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-! ## Pure Mixed-Radix Bi-Stack System -/

/-- Computes `(d, 3 ^ d)` with `d = ⌈log_3(n)⌉` (taking `d = 0` for `n ≤ 1`). -/
def ceilLog3 (n : ℕ) : ℕ × ℕ :=
  if n ≤ 1 then
    (0, 1)
  else
    let r := ceilLog3 ((n + 2) / 3)
    (r.1 + 1, 3 * r.2)
termination_by n
decreasing_by omega

/-- Shifted balanced-ternary encoding of `c ≥ 1`: returns `(d, (3^d - 1) / 2 + c)` where
`d = ⌈log_3(2c)⌉`. Digit `1` represents balanced-ternary `0` (blank right-tape block `0000`). -/
def balancedTernShift (c : ℕ) : ℕ × ℕ :=
  let dp := ceilLog3 (2 * c)
  (dp.1, (dp.2 - 1) / 2 + c)

/-- Left-stack tokens (0-indexed positive widths: `m1` denotes `m1 + 1` units). -/
inductive ElemL where
  /-- Packed `(m1 + 1)`-bit LSB-first binary integer `0 ≤ v < 2^(m1 + 1)`. -/
  | bin (m1 v : ℕ)
  /-- `(k + 1)` ternary division slots (`÷ 3^(k + 1)`). -/
  | tri (k : ℕ)
  /-- `(k + 1)` boundary zero bits. -/
  | b0 (k : ℕ)
  /-- `(k + 1)` boundary one bits. -/
  | b1 (k : ℕ)

/-- Right-stack tokens (0-indexed positive widths). -/
inductive ElemR where
  /-- `(k + 1)` binary doubling gates (`× 2^(k + 1)`). -/
  | dbl (k : ℕ)
  /-- Packed `(d1 + 1)`-trit LSB-first shifted balanced-ternary integer `0 ≤ x < 3^(d1 + 1)`. -/
  | tern (d1 x : ℕ)
  /-- `(k + 1)` boundary zero bits. -/
  | b0 (k : ℕ)
  /-- `(k + 1)` boundary one bits. -/
  | b1 (k : ℕ)

/-- Capacity-annotated right-stack node (`isBlank = true` iff no `.b0`/`.b1` defect lies below). -/
structure RNode where
  elem : ElemR
  cap : ℕ
  isBlank : Bool

def topCap : List RNode → ℕ
  | [] => 0
  | nd :: _ => nd.cap

def topBlank : List RNode → Bool
  | [] => true
  | nd :: _ => nd.isBlank

/-- Exact excursion-absorption capacity recurrence across alternating base-2 and base-3 gates. -/
def stepCap (e : ElemR) (pc : ℕ) (pb : Bool) : ℕ × Bool :=
  match e with
  | .b0 _ => (0, false)
  | .b1 _ => (0, false)
  | .dbl k => if pb then (0, true) else (pc / 2 ^ (k + 1), false)
  | .tern d1 x =>
    if pb then (0, true)
    else
      let p3 := 3 ^ (d1 + 1)
      (p3 * pc + (p3 - 1 - x), false)

def mkRNode (e : ElemR) (rest : List RNode) : RNode :=
  let cb := stepCap e (topCap rest) (topBlank rest)
  ⟨e, cb.1, cb.2⟩

/-- Raw symbolic bi-stack control state (`halt` is the unique doorway). -/
inductive BaseState where
  | init
  | fwd (l : List ElemL) (r : List RNode)
  | rev (l : List ElemL) (r : List RNode)
  | halt (l : List ElemL) (r : List RNode)

def pushBinL (m1 v : ℕ) : List ElemL → List ElemL
  | [] => [.bin m1 v]
  | .bin m0 v0 :: rest => .bin (m1 + m0 + 1) (v + v0 * 2 ^ (m1 + 1)) :: rest
  | .tri k :: rest => .bin m1 v :: .tri k :: rest
  | .b0 k :: rest => .bin m1 v :: .b0 k :: rest
  | .b1 k :: rest => .bin m1 v :: .b1 k :: rest

def pushTriL (k : ℕ) : List ElemL → List ElemL
  | [] => [.tri k]
  | .bin m0 v0 :: rest => .tri k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .tri (k + k0 + 1) :: rest
  | .b0 k0 :: rest => .tri k :: .b0 k0 :: rest
  | .b1 k0 :: rest => .tri k :: .b1 k0 :: rest

def pushB0L (k : ℕ) : List ElemL → List ElemL
  | [] => []
  | .bin m0 v0 :: rest => .b0 k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .b0 k :: .tri k0 :: rest
  | .b0 k0 :: rest => .b0 (k + k0 + 1) :: rest
  | .b1 k0 :: rest => .b0 k :: .b1 k0 :: rest

def pushB1L (k : ℕ) : List ElemL → List ElemL
  | [] => [.b1 k]
  | .bin m0 v0 :: rest => .b1 k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .b1 k :: .tri k0 :: rest
  | .b0 k0 :: rest => .b1 k :: .b0 k0 :: rest
  | .b1 k0 :: rest => .b1 (k + k0 + 1) :: rest

def pushBitL (b : Bool) (es : List ElemL) : List ElemL :=
  if b then
    pushB1L 0 es
  else
    match es with
    | [] => []
    | .bin m0 v0 :: rest => .b0 0 :: .bin m0 v0 :: rest
    | .tri k0 :: rest => .b0 0 :: .tri k0 :: rest
    | .b0 0 :: [] => [.b0 1]
    | .b0 0 :: .bin m0 v0 :: rest => .b0 1 :: .bin m0 v0 :: rest
    | .b0 0 :: .tri 0 :: rest => pushBinL 0 1 rest
    | .b0 0 :: .tri (kw + 1) :: rest => pushBinL 0 1 (.tri kw :: rest)
    | .b0 0 :: .b0 k0 :: rest => .b0 1 :: .b0 k0 :: rest
    | .b0 0 :: .b1 k0 :: rest => .b0 1 :: .b1 k0 :: rest
    | .b0 (k + 1) :: rest => .b0 (k + 2) :: rest
    | .b1 0 :: [] => [.b0 0, .b1 0]
    | .b1 0 :: .bin m0 v0 :: rest => .b0 0 :: .b1 0 :: .bin m0 v0 :: rest
    | .b1 0 :: .tri 0 :: rest => pushBinL 0 0 rest
    | .b1 0 :: .tri (kw + 1) :: rest => pushBinL 0 0 (.tri kw :: rest)
    | .b1 0 :: .b0 k0 :: rest => .b0 0 :: .b1 0 :: .b0 k0 :: rest
    | .b1 0 :: .b1 k0 :: rest => .b0 0 :: .b1 0 :: .b1 k0 :: rest
    | .b1 1 :: [] => pushTriL 0 []
    | .b1 1 :: .bin m0 v0 :: rest => .b0 0 :: .b1 1 :: .bin m0 v0 :: rest
    | .b1 1 :: .tri k0 :: rest => .b0 0 :: .b1 1 :: .tri k0 :: rest
    | .b1 1 :: .b0 0 :: rest => pushTriL 0 rest
    | .b1 1 :: .b0 (kb + 1) :: rest => pushTriL 0 (.b0 kb :: rest)
    | .b1 1 :: .b1 k0 :: rest => .b0 0 :: .b1 1 :: .b1 k0 :: rest
    | .b1 (k + 2) :: rest => .b0 0 :: .b1 (k + 2) :: rest

def pushZerosL : ℕ → List ElemL → List ElemL
  | 0, l => pushBitL false l
  | 1, l => pushBitL false (pushBitL false l)
  | k + 2, l => pushB0L k (pushBitL false (pushBitL false l))

def popBitL : List ElemL → Bool × List ElemL
  | [] => (false, [])
  | .b0 0 :: rest => (false, rest)
  | .b0 (k + 1) :: rest => (false, .b0 k :: rest)
  | .b1 0 :: rest => (true, rest)
  | .b1 (k + 1) :: rest => (true, .b1 k :: rest)
  | .tri 0 :: rest => (false, pushBitL true (pushBitL true (pushBitL false rest)))
  | .tri (k + 1) :: rest =>
    (false, pushBitL true (pushBitL true (pushBitL false (.tri k :: rest))))
  | .bin 0 v :: rest => (false, pushBitL (v % 2 == 0) (pushTriL 0 rest))
  | .bin (m1 + 1) v :: rest =>
    (false, pushBitL (v % 2 == 0) (pushTriL 0 (.bin m1 (v / 2) :: rest)))

def pushDblR (k : ℕ) : List RNode → List RNode
  | [] => [mkRNode (.dbl k) []]
  | ⟨.dbl k0, _, _⟩ :: rest => mkRNode (.dbl (k + k0 + 1)) rest :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest =>
    let ns := ⟨.tern d0 x0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns
  | ⟨.b0 k0, c, b⟩ :: rest =>
    let ns := ⟨.b0 k0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns
  | ⟨.b1 k0, c, b⟩ :: rest =>
    let ns := ⟨.b1 k0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns

def pushTernR (d1 x : ℕ) : List RNode → List RNode
  | [] => if d1 == 0 && x == 1 then [] else [⟨.tern d1 x, 0, true⟩]
  | ⟨.dbl k0, c, b⟩ :: rest =>
    let ns := ⟨.dbl k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns
  | ⟨.tern d0 x0, _, _⟩ :: rest =>
    mkRNode (.tern (d1 + d0 + 1) (x + x0 * 3 ^ (d1 + 1))) rest :: rest
  | ⟨.b0 k0, c, b⟩ :: rest =>
    let ns := ⟨.b0 k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns
  | ⟨.b1 k0, c, b⟩ :: rest =>
    let ns := ⟨.b1 k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns

def pushB1R (k : ℕ) : List RNode → List RNode
  | [] => [⟨.b1 k, 0, false⟩]
  | ⟨.dbl k0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.dbl k0, c, b⟩ :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.tern d0 x0, c, b⟩ :: rest
  | ⟨.b0 k0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.b0 k0, c, b⟩ :: rest
  | ⟨.b1 k0, _, _⟩ :: rest => ⟨.b1 (k + k0 + 1), 0, false⟩ :: rest

def pushZeroR : List RNode → List RNode
  | [] => []
  | ⟨.dbl k0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.dbl k0, c, b⟩ :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.tern d0 x0, c, b⟩ :: rest
  | ⟨.b0 0, _, _⟩ :: rest => ⟨.b0 1, 0, false⟩ :: rest
  | ⟨.b0 1, _, _⟩ :: rest => ⟨.b0 2, 0, false⟩ :: rest
  | ⟨.b0 2, _, _⟩ :: rest => pushTernR 0 1 rest
  | ⟨.b0 (k + 3), _, _⟩ :: rest => ⟨.b0 (k + 4), 0, false⟩ :: rest
  | ⟨.b1 k0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.b1 k0, c, b⟩ :: rest

/-- Prepends the half-doubler defect `H = [0, 1, 1]` onto `R`, commuting past `.dbl` blocks. -/
def push011R : List RNode → List RNode
  | [] => pushTernR 0 2 []
  | ⟨.dbl k, _, _⟩ :: rest => pushDblR k (push011R rest)
  | ⟨.b0 0, _, _⟩ :: rest => pushTernR 0 2 rest
  | ⟨.b0 (k + 1), _, _⟩ :: rest => pushTernR 0 2 (⟨.b0 k, 0, false⟩ :: rest)
  | ⟨.b1 0, _, _⟩ :: rest => pushTernR 0 0 rest
  | ⟨.b1 (k + 1), _, _⟩ :: rest => pushTernR 0 0 (⟨.b1 k, 0, false⟩ :: rest)
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)
    if x % 3 = 0 then
      pushDblR 0 (pushB1R 0 tail)
    else if x % 3 = 1 then
      pushTernR 0 2 (pushZeroR (pushZeroR (pushZeroR tail)))
    else
      pushDblR 0 (pushZeroR tail)

def pushBitR (b : Bool) (ns : List RNode) : List RNode :=
  if b then
    pushB1R 0 ns
  else
    match ns with
    | [] => []
    | ⟨.dbl k0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.dbl k0, c, b0⟩ :: rest
    | ⟨.tern d0 x0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.tern d0 x0, c, b0⟩ :: rest
    | ⟨.b0 0, _, _⟩ :: rest => ⟨.b0 1, 0, false⟩ :: rest
    | ⟨.b0 1, _, _⟩ :: rest => ⟨.b0 2, 0, false⟩ :: rest
    | ⟨.b0 2, _, _⟩ :: rest => pushTernR 0 1 rest
    | ⟨.b0 (k + 3), _, _⟩ :: rest => ⟨.b0 (k + 4), 0, false⟩ :: rest
    | ⟨.b1 0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.b1 0, c, b0⟩ :: rest
    | ⟨.b1 1, _, _⟩ :: rest => push011R rest
    | ⟨.b1 2, _, _⟩ :: rest => pushTernR 0 0 rest
    | ⟨.b1 (k + 3), _, _⟩ :: rest => pushTernR 0 0 (⟨.b1 k, 0, false⟩ :: rest)

def popBitR : List RNode → Bool × List RNode
  | [] => (false, [])
  | ⟨.b0 0, _, _⟩ :: rest => (false, rest)
  | ⟨.b0 (k + 1), _, _⟩ :: rest => (false, ⟨.b0 k, 0, false⟩ :: rest)
  | ⟨.b1 0, _, _⟩ :: rest => (true, rest)
  | ⟨.b1 (k + 1), _, _⟩ :: rest => (true, ⟨.b1 k, 0, false⟩ :: rest)
  | ⟨.dbl k, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn k rest (fun k0 => mkRNode (.dbl k0) rest :: rest)
    (false, pushB1R 1 (pushBitR false (pushB1R 1 tail)))
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)
    if x % 3 = 0 then
      (false, pushB1R 2 tail)
    else if x % 3 = 1 then
      (false, pushZeroR (pushZeroR (pushZeroR tail)))
    else
      (false, pushB1R 1 (pushZeroR tail))

def pushRevElemR : List ElemR → List RNode → List RNode
  | [], r => r
  | .dbl k :: rest, r => pushRevElemR rest (pushDblR k r)
  | .tern d1 x :: rest, r => pushRevElemR rest (pushTernR d1 x r)
  | .b0 _ :: rest, r => pushRevElemR rest r
  | .b1 k :: rest, r => pushRevElemR rest (pushB1R k r)

/-- Drains `cur` right-excursions into empty blank tape (`0^∞ = Z4^∞`), emitting the shifted
balanced-ternary expansion of `cur`. -/
def drainBlank (c : ℕ) : List RNode :=
  Nat.casesOn c [] fun c0 =>
    let res := balancedTernShift (c0 + 1)
    pushTernR (res.1 - 1) res.2 []

/-- Injects `cur` rightward excursions into `r`, doubling across `.dbl` gates, carry-adding in
base `3` across `.tern` blocks, and expanding blank tape via `drainBlank`. Returns `none` iff
the carry hits a `.b0`/`.b1` defect. -/
def applyCarry : ℕ → List RNode → Option (List RNode)
  | 0, ns => some ns
  | c + 1, [] => some (drainBlank (c + 1))
  | c + 1, ⟨.dbl k, _, _⟩ :: rest =>
    match applyCarry (2 ^ (k + 1) * (c + 1)) rest with
    | none => none
    | some r' => some (pushDblR k r')
  | c + 1, ⟨.tern d1 x, _, _⟩ :: rest =>
    let p3 := 3 ^ (d1 + 1)
    let tot := x + (c + 1)
    match applyCarry (tot / p3) rest with
    | none => none
    | some r' => some (pushTernR d1 (tot % p3) r')
  | _ + 1, ⟨.b0 _, _, _⟩ :: _ => none
  | _ + 1, ⟨.b1 _, _, _⟩ :: _ => none

/-- Evaluates a pure left chain of `{bin, tri}` elements into `(M, revPushed)`, where `M` is the
total rightward carry emitted and `revPushed` holds the dual `{dbl, tern}` tokens. -/
def evalLeftChain : List ElemL → ℕ × List ElemR
  | [] => (0, [])
  | .bin m1 v :: rest =>
    let sub := evalLeftChain rest
    (2 ^ (m1 + 1) * sub.1 + v, .dbl m1 :: sub.2)
  | .tri k :: rest =>
    let sub := evalLeftChain rest
    let p3 := 3 ^ (k + 1)
    (sub.1 / p3, .tern k (sub.1 % p3) :: sub.2)
  | .b0 _ :: rest => evalLeftChain rest
  | .b1 _ :: rest => evalLeftChain rest

def fitWordLen (v cap : ℕ) : ℕ :=
  if v = 0 then
    0
  else if v % 2 == 1 then
    if cap == 0 then 0
    else 1 + fitWordLen (v / 2) ((cap - 1) / 2)
  else
    1 + fitWordLen (v / 2) (cap / 2)
termination_by v
decreasing_by all_goals omega

def takeAllL : List ElemL → List ElemL × List ElemL
  | [] => ([], [])
  | .bin m1 v :: rest => let r := takeAllL rest; (.bin m1 v :: r.1, r.2)
  | .tri k :: rest => let r := takeAllL rest; (.tri k :: r.1, r.2)
  | .b0 k :: rest => ([], .b0 k :: rest)
  | .b1 k :: rest => ([], .b1 k :: rest)

def takeFitL : List ElemL → ℕ → List ElemL × List ElemL
  | [], _ => ([], [])
  | .tri k :: rest, cap =>
    let p3 := 3 ^ (k + 1)
    let r := takeFitL rest (p3 * cap + (p3 - 1))
    (.tri k :: r.1, r.2)
  | .bin m1 v :: rest, cap =>
    let m := m1 + 1
    if v ≤ cap then
      let r := takeFitL rest ((cap - v) / 2 ^ m)
      (.bin m1 v :: r.1, r.2)
    else
      let fit := fitWordLen v cap
      if fit == 0 then
        ([], .bin m1 v :: rest)
      else
        let p2f := 2 ^ fit
        ([.bin (fit - 1) (v % p2f)], .bin (m - fit - 1) (v / p2f) :: rest)
  | .b0 k :: rest, _ => ([], .b0 k :: rest)
  | .b1 k :: rest, _ => ([], .b1 k :: rest)

/-- Single-pass capacity-overflow inversion across a non-blank `{dbl, tern}` prefix of `R`:
exhausts the exact capacity of each node and writes its inverted `{bin, tri}` dual onto `L`. -/
def driveB (l : List ElemL) : List RNode → List ElemL × List RNode
  | [] => (l, [])
  | ⟨.dbl k, _, false⟩ :: rest =>
    let co := topCap rest
    let p2 := 2 ^ (k + 1)
    driveB (pushBinL k (p2 - 1 - co % p2) l) rest
  | ⟨.dbl k, c, true⟩ :: rest => (l, ⟨.dbl k, c, true⟩ :: rest)
  | ⟨.tern d1 _, _, false⟩ :: rest =>
    driveB (pushTriL d1 l) rest
  | ⟨.tern d1 x, c, true⟩ :: rest => (l, ⟨.tern d1 x, c, true⟩ :: rest)
  | ⟨.b0 k, c, b⟩ :: rest => (l, ⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, c, b⟩ :: rest => (l, ⟨.b1 k, c, b⟩ :: rest)

def sweepB1 (l : List ElemL) : List RNode → List ElemL × List RNode
  | [] => (l, [])
  | ⟨.dbl k, c, b⟩ :: rest => (l, ⟨.dbl k, c, b⟩ :: rest)
  | ⟨.tern d1 x, c, b⟩ :: rest => (l, ⟨.tern d1 x, c, b⟩ :: rest)
  | ⟨.b0 k, c, b⟩ :: rest => (l, ⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, _, _⟩ :: rest => (pushZerosL k l, rest)

def singleStepB (l : List ElemL) (r : List RNode) : BaseState :=
  let sw := sweepB1 l r
  let l1 := sw.1
  let r1 := sw.2
  let p0 := popBitR r1
  if p0.1 then
    .fwd (pushBitL false l1) p0.2
  else
    let p1 := popBitR p0.2
    let p2 := popBitR p1.2
    if !p1.1 then
      .rev l1 (push011R p2.2)
    else if !p2.1 then
      .halt l1 p2.2
    else
      let p3 := popBitR p2.2
      if !p3.1 then
        .fwd (pushTriL 0 l1) p3.2
      else
        .rev l1 (pushTernR 0 1 p3.2)

def singleStepD (l : List ElemL) (r : List RNode) : BaseState :=
  let p0 := popBitL l
  let p1 := popBitL p0.2
  if !p0.1 then
    if !p1.1 then
      .fwd (pushBitL false (pushBitL true p1.2)) r
    else
      let p2 := popBitL p1.2
      if !p2.1 then
        .rev p2.2 (push011R r)
      else
        let p3 := popBitL p2.2
        if !p3.1 then
          .rev p3.2 (pushTernR 0 0 r)
        else
          let pr := popBitR r
          if !pr.1 then
            .fwd (pushBitL true (pushBitL true (pushBitL false (pushBitL false p3.2))))
              (pushBitR true pr.2)
          else
            .rev (pushBitL true (pushBitL false (pushBitL false p3.2)))
              (pushBitR false (pushBitR false pr.2))
  else
    if !p1.1 then
      .rev p1.2 (pushBitR false (pushBitR false r))
    else
      let p2 := popBitL p1.2
      if !p2.1 then
        .rev p2.2 (push011R r)
      else
        let pr := popBitR r
        .rev (pushBitL false p2.2) (push011R pr.2)

def stepModeB (l : List ElemL) (r : List RNode) : BaseState :=
  match r with
  | [] => singleStepB l []
  | ⟨.dbl k, c, b⟩ :: rest =>
    let r0 := ⟨.dbl k, c, b⟩ :: rest
    if b || 0 < c then
      match applyCarry 1 r0 with
      | some r' => .rev l r'
      | none => singleStepB l r0
    else
      let dr := driveB l r0
      singleStepB dr.1 dr.2
  | ⟨.tern d1 x, c, b⟩ :: rest =>
    let r0 := ⟨.tern d1 x, c, b⟩ :: rest
    if b || 0 < c then
      match applyCarry 1 r0 with
      | some r' => .rev l r'
      | none => singleStepB l r0
    else
      let dr := driveB l r0
      singleStepB dr.1 dr.2
  | ⟨.b0 k, c, b⟩ :: rest => singleStepB l (⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, c, b⟩ :: rest => singleStepB l (⟨.b1 k, c, b⟩ :: rest)

def runLeftDrain (taken lRem : List ElemL) (r : List RNode) : Option BaseState :=
  match taken with
  | [] => none
  | _ :: _ =>
    let ev := evalLeftChain taken
    match applyCarry ev.1 r with
    | none => none
    | some r1 => some (.rev lRem (pushRevElemR ev.2 r1))

def stepModeD (l : List ElemL) (r : List RNode) : BaseState :=
  match l with
  | [] => singleStepD [] r
  | .bin m1 v :: rest =>
    let l0 := .bin m1 v :: rest
    if topBlank r then
      let sp := takeAllL l0
      match runLeftDrain sp.1 sp.2 r with
      | some bs' => bs'
      | none => singleStepD l0 r
    else
      let cap := topCap r
      let sp := takeFitL l0 cap
      match sp.1 with
      | _ :: _ =>
        match runLeftDrain sp.1 sp.2 r with
        | some bs' => bs'
        | none => singleStepD l0 r
      | [] =>
        if v % 2 == 1 && cap == 0 then
          let dr := driveB (.bin m1 (v - 1) :: rest) r
          singleStepB dr.1 dr.2
        else
          singleStepD l0 r
  | .tri k :: rest =>
    let l0 := .tri k :: rest
    let sp := if topBlank r then takeAllL l0 else takeFitL l0 (topCap r)
    match runLeftDrain sp.1 sp.2 r with
    | some bs' => bs'
    | none => singleStepD l0 r
  | .b0 k :: rest => singleStepD (.b0 k :: rest) r
  | .b1 k :: rest => singleStepD (.b1 k :: rest) r

/-- Totalized 1-step mixed-radix transition fixing `.halt` states. -/
def stepTotBase : BaseState → BaseState
  | .init => .fwd [.b1 0] []
  | .fwd l r => stepModeB l r
  | .rev l r => stepModeD l r
  | .halt l r => .halt l r

def buildR : List ElemR → List RNode
  | [] => []
  | e :: rest =>
    let tail := buildR rest
    mkRNode e tail :: tail

def popFin (l : List (Fin 2)) : Fin 2 × List (Fin 2) :=
  List.casesOn l (0, []) fun b xs => (b, xs)

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

def encB (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg 1 (popFin r).1 l (popFin r).2

def encD (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg 3 (popFin l).1 (popFin l).2 r

def repBits (u : List (Fin 2)) (k : ℕ) : List (Fin 2) :=
  Nat.rec [] (fun _ ih => u ++ ih) k

def wordBitBits (b : ℕ) : List (Fin 2) :=
  if b % 2 == 1 then [0, 0, 0, 1, 1, 0] else [0, 1, 0, 1, 1, 0]

def wordBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | m + 1, v => wordBitBits v ++ wordBits m (v / 2)

def digit3Bits (dg : ℕ) : List (Fin 2) :=
  match dg % 3 with
  | 0 => [0, 1, 1, 1]
  | 1 => [0, 0, 0, 0]
  | _ => [0, 1, 1, 0]

def ternBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | d + 1, x => digit3Bits x ++ ternBits d (x / 3)

def elemLBits : ElemL → List (Fin 2)
  | .bin m1 v => wordBits (m1 + 1) v
  | .tri k => repBits [0, 1, 1, 0] (k + 1)
  | .b0 k => repBits [0] (k + 1)
  | .b1 k => repBits [1] (k + 1)

def toListL : List ElemL → List (Fin 2)
  | [] => []
  | e :: rest => elemLBits e ++ toListL rest

def elemRBits : ElemR → List (Fin 2)
  | .dbl k => repBits [0, 1, 1, 0, 1, 1] (k + 1)
  | .tern d1 x => ternBits (d1 + 1) x
  | .b0 k => repBits [0] (k + 1)
  | .b1 k => repBits [1] (k + 1)

def toListR : List RNode → List (Fin 2)
  | [] => []
  | nd :: rest => elemRBits nd.elem ++ toListR rest

/-- Canonical encoding from `BaseState` into `Cfg (Fin 2) (Fin 6)`. -/
def encodeBase : BaseState → Cfg (Fin 2) (Fin 6)
  | .init => init []
  | .fwd l r => encB (toListL l) (toListR r)
  | .rev l r => encD (toListL l) (toListR r)
  | .halt l r => mkCfg 5 0 (1 :: 0 :: toListL l) (toListR r)

/-- Normalize a left-stack token so `.bin m1 v` satisfies `v < 2^(m1 + 1)`. -/
def normElemL : ElemL → ElemL
  | .bin m1 v => .bin m1 (v % 2 ^ (m1 + 1))
  | .tri k => .tri k
  | .b0 k => .b0 k
  | .b1 k => .b1 k

/-- Normalize a right-stack token so `.tern d1 x` satisfies `x < 3^(d1 + 1)`. -/
def normElemR : ElemR → ElemR
  | .dbl k => .dbl k
  | .tern d1 x => .tern d1 (x % 3 ^ (d1 + 1))
  | .b0 k => .b0 k
  | .b1 k => .b1 k

/-- Pure bilateral base-2 / balanced-base-3 state space (without cached capacities). -/
inductive State where
  | init
  | fwd (l : List ElemL) (r : List ElemR)
  | rev (l : List ElemL) (r : List ElemR)
  | halt (l : List ElemL) (r : List ElemR)

/-- Lift a pure `State` to a capacity-annotated, normalized `BaseState`. -/
def toBaseState : State → BaseState
  | .init => .init
  | .fwd l r => .fwd (l.map normElemL) (buildR (r.map normElemR))
  | .rev l r => .rev (l.map normElemL) (buildR (r.map normElemR))
  | .halt l r => .halt (l.map normElemL) (buildR (r.map normElemR))

/-- Project a `BaseState` back to `State` by forgetting cached right-stack capacities. -/
def fromBaseState : BaseState → State
  | .init => .init
  | .fwd l r => .fwd l (r.map RNode.elem)
  | .rev l r => .rev l (r.map RNode.elem)
  | .halt l r => .halt l (r.map RNode.elem)

/-- Initial blank-tape state of the bilateral mixed-radix system. -/
def start : State := .init

/-- Decode a symbolic `State` into a concrete Turing machine configuration. -/
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  encodeBase (toBaseState s)

/-- Accelerated transition function for the bilateral base-2 / balanced-base-3 system. -/
def next : State → Option State
  | .init => some (fromBaseState (stepTotBase (toBaseState .init)))
  | .fwd l r => some (fromBaseState (stepTotBase (toBaseState (.fwd l r))))
  | .rev l r => some (fromBaseState (stepTotBase (toBaseState (.rev l r))))
  | .halt _ _ => none

theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry

theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry

theorem drain_mersenne_into_blank (m : ℕ) :
    let bs := balancedTernShift (2 ^ (m + 1) - 1)
    next (.rev [.bin m (2 ^ (m + 1) - 1)] []) =
      some (.rev [] [.dbl m, .tern (bs.1 - 1) bs.2]) := by sorry

theorem halting_dbl_cone (k : ℕ) (l : List ElemL) :
    CollatzHalts next (.fwd l [.dbl k, .b0 0, .b1 0, .b0 0]) := by sorry
end BusyBeaver.M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD

namespace BusyBeaver.M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH
open SixState Turing

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-- Encode a left stack `L` as `1^a 0 ...` from the tape head outward. -/
def encLeft (L : List ℕ) : ListBlank (Fin 2) :=
  List.rec default
    (fun a _ ih => ListBlank.append (([1] : List (Fin 2)) ^ a) (ListBlank.cons 0 ih))
    L

/-- Encode a right stack `R` of `(k, s)` pairs as `(001)^k 0 1^s ...` from the head outward. -/
def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (k, s) :: R =>
    ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ k)
      (ListBlank.cons 0 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight R)))

/-- Prepend `d` ones onto the head-adjacent end of `encLeft L`. -/
def incL (d : ℕ) (L : List ℕ) : List ℕ :=
  List.casesOn L [d] fun a L' => (a + d) :: L'

/-- Prepend `q` copies of `(001)` onto the head-adjacent end of `encRight R`. -/
def addT : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | q + 1, [] => [(q + 1, 0)]
  | q + 1, (k, s) :: R => (k + (q + 1), s) :: R

/-- Symbolic state space for the 4-mode two-sided stack reduction of `target`. -/
inductive State where
  | LD (L : List ℕ) (R : List (ℕ × ℕ))
  | D0 (L : List ℕ) (R : List (ℕ × ℕ))
  | A (L : List ℕ) (R : List (ℕ × ℕ))
  | F (L : List ℕ) (R : List (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Initial blank-tape state `A [] []` (0 raw steps from `init []`). -/
def start : State := .A [] []

/-- Decode a symbolic `State` into a concrete Turing machine configuration. -/
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  State.casesOn s
    (fun L R => Cfg.headLeft D (encLeft L) (encRight R))
    (fun L R => Cfg.headRight D (encLeft L) (ListBlank.cons 0 (encRight R)))
    (fun L R => Cfg.headRight A (encLeft L) (encRight R))
    (fun L R => Cfg.headRight F (encLeft L) (encRight R))

/-- One macro-step from mode `D0`. -/
def stepD0 (L : List ℕ) : List (ℕ × ℕ) → Option State
  | [] => some (.A (incL 3 L) [])
  | (k + 1, s) :: Rp => some (.F (incL 4 L) ((k, s) :: Rp))
  | (0, 1) :: Rp => some (.A (1 :: incL 1 L) Rp)
  | (0, 2) :: Rp => some (.F (2 :: incL 1 L) Rp)
  | (0, _ + 3) :: _ => none
  | (0, 0) :: [] => some (.A (incL 3 L) [])
  | (0, 0) :: (k2 + 1, s2) :: Rpp => some (.LD (incL 4 L) ((0, 0) :: (k2, s2) :: Rpp))
  | (0, 0) :: (0, 0) :: Rpp => some (.A (incL 3 L) Rpp)
  | (0, 0) :: (0, 1) :: Rpp => some (.F (incL 4 L) Rpp)
  | (0, 0) :: (0, _ + 2) :: _ => none

/-- One macro-step from mode `A`. -/
def stepA (L : List ℕ) : List (ℕ × ℕ) → Option State
  | [] => some (.LD (incL 1 L) [(0, 1)])
  | (k + 1, s) :: Rp => some (.A (incL (3 * (k + 1)) L) ((0, s) :: Rp))
  | (0, s + 1) :: Rp => some (.LD (incL 1 L) ((0, s) :: Rp))
  | (0, 0) :: [] => some (.LD (incL 1 L) [(0, 1)])
  | (0, 0) :: (k2 + 1, s2) :: Rpp => some (.LD (incL 1 L) ((0, 2) :: (k2, s2) :: Rpp))
  | (0, 0) :: (0, 1) :: Rpp => some (.A (incL 3 L) Rpp)
  | (0, 0) :: (0, 2) :: Rpp => some (.F (incL 4 L) Rpp)
  | (0, 0) :: (0, _ + 3) :: _ => none
  | (0, 0) :: (0, 0) :: [] => some (.LD (incL 1 L) [(0, 1)])
  | (0, 0) :: (0, 0) :: (k3 + 1, s3) :: Rppp =>
    some (.LD (incL 1 L) ((0, 1) :: (0, 1) :: (k3, s3) :: Rppp))
  | (0, 0) :: (0, 0) :: (0, s3) :: Rppp => some (.LD (incL 1 L) ((0, s3 + 1) :: Rppp))

/-- One macro-step from mode `F`. -/
def stepF (L : List ℕ) : List (ℕ × ℕ) → Option State
  | [] => some (.D0 L [(0, 1)])
  | (k + 1, s) :: Rp => some (.A (2 :: L) ((k, s) :: Rp))
  | (0, 1) :: Rp => some (.D0 L ((0, 0) :: Rp))
  | (0, 2) :: Rp => some (.A (1 :: incL 1 L) Rp)
  | (0, 3) :: Rp => some (.F (2 :: incL 1 L) Rp)
  | (0, _ + 4) :: _ => none
  | (0, 0) :: [] => some (.D0 L [(0, 1)])
  | (0, 0) :: (k2 + 1, s2) :: Rpp => some (.D0 L ((0, 2) :: (k2, s2) :: Rpp))
  | (0, 0) :: (0, 1) :: Rpp => some (.A (2 :: L) Rpp)
  | (0, 0) :: (0, 2) :: Rpp => some (.F (3 :: L) Rpp)
  | (0, 0) :: (0, _ + 3) :: _ => none
  | (0, 0) :: (0, 0) :: [] => some (.D0 L [(0, 1)])
  | (0, 0) :: (0, 0) :: (k3 + 1, s3) :: Rppp =>
    some (.D0 L ((0, 1) :: (0, 1) :: (k3, s3) :: Rppp))
  | (0, 0) :: (0, 0) :: (0, s3) :: Rppp => some (.D0 L ((0, s3 + 1) :: Rppp))

/-- One macro-step from mode `LD`. -/
def stepLD : List ℕ → List (ℕ × ℕ) → Option State
  | [], R => stepD0 [] R
  | 0 :: L, R => stepD0 L R
  | (a + 1) :: L, R =>
    let q := (a + 1) / 3
    let r := (a + 1) % 3
    if r = 0 then
      some (.D0 L (addT q R))
    else if r = 1 then
      some (.A ((a + 1) :: L) R)
    else
      some (.LD L ((0, 2) :: addT q R))

/-- Accelerated transition function (`none` indicates halting at `F` reading `1`). -/
def next : State → Option State
  | .LD L R => stepLD L R
  | .D0 L R => stepD0 L R
  | .A L R => stepA L R
  | .F L R => stepF L R

theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry

theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry

theorem halting_state_witness : next (.D0 [] [(0, 3)]) = none := by sorry

theorem halting_family_mod9_1 (q : ℕ) :
    CollatzHalts next (.F [3 * q + 1, 9 * q + 1] []) := by sorry

theorem halting_family_mod9_5 (q : ℕ) :
    CollatzHalts next (.F [3 * q + 1, 9 * q + 5] []) := by sorry

theorem halting_family_mod9_6 (q : ℕ) :
    CollatzHalts next (.F [3 * q + 1, 9 * q + 6] []) := by sorry
end BusyBeaver.M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH

namespace BusyBeaver.M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH
open SixState Turing
open M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH (State encLeft encRight)

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---"

abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

def start : State := .D0 [] []

def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  State.casesOn s
    (fun L R => Cfg.headLeft A (encLeft L) (encRight R))
    (fun L R => Cfg.headRight A (encLeft L) (ListBlank.cons 0 (encRight R)))
    (fun L R => Cfg.headRight E (encLeft L) (encRight R))
    (fun L R => Cfg.headRight F (encLeft L) (encRight R))

abbrev next : State → Option State :=
  M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.next

theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry

theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end BusyBeaver.M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH

namespace BusyBeaver.M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH
open SixState Turing
open M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH (State encLeft encRight)

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---"

abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

def start : State := .A [2] []

def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  State.casesOn s
    (fun L R => Cfg.headRight D (encRight R) (encLeft L))
    (fun L R => Cfg.headLeft D (ListBlank.cons 0 (encRight R)) (encLeft L))
    (fun L R => Cfg.headLeft C (encRight R) (encLeft L))
    (fun L R => Cfg.headLeft F (encRight R) (encLeft L))

abbrev next : State → Option State :=
  M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.next

theorem is_valid_acceleration : IsValidAcceleration target start encode next := by sorry

theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start := by sorry
end BusyBeaver.M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH
