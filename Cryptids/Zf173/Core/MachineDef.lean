/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
meta import Lean.Elab.Term

/-!
# Compile-Time Balanced BST Loader for the 173-State ZF Consistency Turing Machine (`zf_173`)

Loads the 173-state, 2-symbol, 1-tape standard Busy Beaver Turing machine transition table from
`third_party/jamesyc_busybeaver/machine.txt` at elaboration time and synthesizes a balanced
binary-search dispatch tree (`O(log N)` pure-kernel reduction, zero axioms).

## Provenance & Lineage
- **Machine artifact (`third_party/jamesyc_busybeaver/machine.txt`, MIT-derived):**
  Modified in place from James Chang's 192-state `ZF192` (`jamesyc/BusyBeaver`, commit
  `bd3f7575b2277addb6c043201b0404d6016564be`, `PALOMAR-2026-11-23-000016` on
  https://palomar-registry.org, MIT license),
  within the `Yedidia & Aaronson → O'Rear → Riebel → Ridenour → Wade → Faldor & Firsching →
  Ketchersid → Mira & Ketchersid (m254) → Reshetnikov (244/243) → Glazer (K230) → Reshetnikov
  (K215) → Patel (K211) → Chang (ZF192)` lineage.
- **Reduction (`192 → 173`, `-19` states):** Retains `ZF192`'s 7-state leftward-shifting unary
  arithmetic core, 20-state register selectors, `0 1^6 0` mod-3 `GO_HOME`/return protocol (with
  1-slot tweaks), `ic_2`/`brk_1` path mechanism, 9-register `SHIFT/MP/AX` enumerator skeleton,
  and `EQ7`, while introducing a new 5-axiom `{→, ∀, ∉, ≠}` Theory-K calculus (`C_NEQ + G_B2`),
  compressed balanced `MUL4P4` / `PAIR_CORE_5` / `P0_5` / `GATE_EQ` gadgets (`2,626` live sites),
  CP-SAT/LNS contextual decoder crushing (`-17` decoder states), `cnt_1` elimination (`-1` path
  state), and a 0-boot-state self-bootstrap (`7,334` steps to site `12`, pad `0`, reaching
  canonical site `21` with registers `[2, 0, 0, 0, 0, 0, 0, 0, 0]` in `762` RM steps; `-1` boot
  state, all `346/346` transition slots used by `live ∪ boot`).
- **This module:** Authored from scratch by Google LLC under Apache 2.0 (compile-time table loader;
  contains zero literal third-party transition data).
-/

meta section
namespace ZfcIndependentTm.MachineLoader
open Lean Elab Term

private def parseTmCell (numStates : Nat) (cell : String) : TermElabM (TSyntax `term) := do
  if cell == "---" then
    `(ZfcIndependentTm.Transition.halt false ZfcIndependentTm.Dir.L)
  else
    match cell.toList with
    | wChar :: dChar :: rest =>
      let wStx ← match wChar with
        | '0' => `(false)
        | '1' => `(true)
        | _ => throwError "Invalid write symbol in transition cell: {cell}"
      let dStx ← match dChar with
        | 'L' => `(ZfcIndependentTm.Dir.L)
        | 'R' => `(ZfcIndependentTm.Dir.R)
        | _ => throwError "Invalid direction in transition cell: {cell}"
      let some q := (String.ofList rest).toNat?
        | throwError "Invalid destination state in transition cell: {cell}"
      if q >= numStates then
        throwError "Out-of-range destination state in transition cell: {cell}"
      let qLit := Syntax.mkNumLit (toString q)
      `(ZfcIndependentTm.Transition.go $wStx $dStx ⟨$qLit, by decide⟩)
    | _ => throwError "Malformed transition cell: {cell}"

private def buildBst (rows : Array (TSyntax `term × TSyntax `term))
    (s b : Ident) : Nat → Nat → Nat → TermElabM (TSyntax `term)
  | 0, _, _ => throwError "BST elaboration fuel exhausted"
  | fuel + 1, lo, hi => do
    if lo + 1 ≥ hi then
      match rows[lo]? with
      | some (t0, t1) => `(if $b then $t1 else $t0)
      | none => throwError "Transition table row out of bounds: {lo}"
    else
      let mid := (lo + hi) / 2
      let midLit := Syntax.mkNumLit (toString mid)
      let leftStx ← buildBst rows s b fuel lo mid
      let rightStx ← buildBst rows s b fuel mid hi
      `(if ($s).val < $midLit then $leftStx else $rightStx)

private def resolveProjectFile (rel : String) : Nat → System.FilePath → IO System.FilePath
  | 0, _ => return System.FilePath.mk rel
  | fuel + 1, dir => do
    let candidate := dir / rel
    if ← candidate.pathExists then
      return candidate
    match dir.parent with
    | some parent =>
      if parent == dir then return System.FilePath.mk rel
      else resolveProjectFile rel fuel parent
    | none => return System.FilePath.mk rel

scoped elab "load_tm_bst% " path:str : term <= expectedType? => do
  let sourceFile := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let sourceDir := sourceFile.parent.getD "."
  let filePath ← liftM (m := IO) (resolveProjectFile path.getString 16 sourceDir)
  let contents ← liftM (m := IO) (IO.FS.readFile filePath)
  let lines := (contents.splitOn "\n").filterMap fun rawLine =>
    let line := ((rawLine.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then none else some line
  if lines.isEmpty then throwError "Empty transition table"
  let numStates := lines.length
  let mut rows : Array (TSyntax `term × TSyntax `term) := #[]
  for line in lines do
    match (line.splitOn " ").filter (fun s => !s.isEmpty) with
    | [c0, c1] =>
      let t0 ← parseTmCell numStates c0
      let t1 ← parseTmCell numStates c1
      rows := rows.push (t0, t1)
    | _ => throwError "Expected 2 columns in transition table line: {line}"
  let sIdent := mkIdent `s
  let bIdent := mkIdent `b
  let body ← buildBst rows sIdent bIdent (numStates + 1) 0 numStates
  let nLit := Syntax.mkNumLit (toString numStates)
  elabTerm (← `(({ trans := fun $sIdent $bIdent => $body } : ZfcIndependentTm.TM $nLit)))
    expectedType?

end ZfcIndependentTm.MachineLoader
end

@[expose] public section

namespace ZfcIndependentTm

/-- Exact Busy Beaver state count of `recordMachine`. -/
abbrev recordNumStates : ℕ := 173

instance : NeZero recordNumStates := ⟨by decide⟩

open scoped ZfcIndependentTm.MachineLoader in
/-- The 173-state, 2-symbol standard Busy Beaver Turing machine loaded from
`third_party/jamesyc_busybeaver/machine.txt` into a balanced `O(log N)` BST. -/
def recordMachine : TM recordNumStates :=
  load_tm_bst% "third_party/jamesyc_busybeaver/machine.txt"

theorem recordMachine_numStates : recordMachine.numStates = 173 := rfl

/-- Strictly fewer states than the 192-state `ZF192` record (`[]` axioms). -/
theorem recordMachine_beats_record : recordMachine.numStates < 192 := by decide

end ZfcIndependentTm
