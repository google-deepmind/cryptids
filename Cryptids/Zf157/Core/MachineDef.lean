/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
meta import Lean.Elab.Term

/-!
# Loader for the 157-state table (`third_party/jamesyc_busybeaver/zf_157/machine.txt`)

Same balanced binary-search loader as `Cryptids.Zf173.Core.MachineDef`, reading
`third_party/jamesyc_busybeaver/zf_157/machine.txt`.
-/

meta section
namespace ZfcIndependentTm.Z157MachineLoader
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

scoped elab "load_z157_bst% " path:str : term <= expectedType? => do
  let contents ← liftM (m := IO) (IO.FS.readFile path.getString)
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

end ZfcIndependentTm.Z157MachineLoader
end

@[expose] public section

namespace ZfcIndependentTm

/-- State count of the 157-state table. -/
abbrev z157NumStates : ℕ := 157

instance : NeZero z157NumStates := ⟨by decide⟩

open scoped ZfcIndependentTm.Z157MachineLoader in
/-- The 157-state table loaded from `third_party/jamesyc_busybeaver/zf_157/machine.txt`. -/
def z157Machine : TM z157NumStates :=
  load_z157_bst% "third_party/jamesyc_busybeaver/zf_157/machine.txt"

theorem z157Machine_numStates : z157Machine.numStates = 157 := rfl

end ZfcIndependentTm
