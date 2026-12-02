/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/Support/ZF192Support/Machine/RegisterProgram/Tree.lean` in James
Chang's MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.RMDefs

/-!
# Parametric Binary-Tree Program Resolver (`ZfThirdParty.Tree`)

Parametric generalization of James Chang's `ZF192` `TreeSource` program representation
(`DAGPrim`, `DAGTree`, `nthSite`, `locate`, `resolveSite`, `sitePath`, `toRMProg`,
`toRMProgInline`) extended with fused `incContinue`, `incBreak`, and `clrDec` macros.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

/-! ## 1. Parametric Binary-Tree Program Resolver (`DAGTree`) -/

/-- Primitive leaf instruction in a structured Binary-Tree DAG program
(supports fused `incContinue`, `incBreak`, and `clrDec` macros!). -/
inductive DAGPrim (R : ℕ) : Type where
  | inc (reg : Fin R)
  | dec (reg : Fin R)
  | clrDec (reg : Fin R)
  | breakTo (depth : ℕ)
  | continueTo (depth : ℕ)
  | incContinue (reg : Fin R) (depth : ℕ)
  | incBreak (reg : Fin R) (depth : ℕ)
  | decCont1 (reg : Fin R)
  | jmpSib
  | jmpLR
  | jmpRZ
  | halt
  deriving DecidableEq, Repr

/-- Binary-Tree DAG program with cached leaf counts (checked by `wellFormed`). -/
inductive DAGTree (R : ℕ) : Type where
  | leaf (op : DAGPrim R)
  | node (leafCount : ℕ) (left right : DAGTree R)
  deriving Repr

namespace DAGTree

def size {R : ℕ} : DAGTree R → ℕ
  | .leaf _ => 1
  | .node n _ _ => n

def primValid {R : ℕ} : DAGPrim R → Bool
  | .inc _ | .dec _ | .clrDec _ | .decCont1 _ | .jmpSib | .jmpLR | .jmpRZ | .halt => true
  | .breakTo d | .continueTo d | .incContinue _ d | .incBreak _ d => 0 < d

def wellFormed {R : ℕ} : DAGTree R → Bool
  | .leaf op => primValid op
  | .node n l r => (n == l.size + r.size) && l.wellFormed && r.wellFormed

def nthSiteAux {R : ℕ} (t : DAGTree R) (i : ℕ) (revPre : List Bool) :
    Option (List Bool × DAGPrim R) :=
  match t with
  | .leaf op => if i = 0 then some (revPre.reverse, op) else none
  | .node _ l r =>
    if i < l.size then l.nthSiteAux i (false :: revPre)
    else r.nthSiteAux (i - l.size) (true :: revPre)

def nthSite {R : ℕ} (t : DAGTree R) (i : ℕ) : Option (List Bool × DAGPrim R) :=
  t.nthSiteAux i []

def locate {R : ℕ} (t : DAGTree R) (path : List Bool) (base : ℕ := 0) : Option ℕ :=
  match path, t with
  | [], _ => some base
  | _, .leaf _ => if path.all (!·) then some base else none
  | false :: p, .node _ l _ => l.locate p base
  | true :: p, .node _ l r => r.locate p (base + l.size)

def succPathRev : List Bool → Option (List Bool)
  | [] => none
  | false :: p => some (true :: p)
  | true :: p => (succPathRev p).map (false :: ·)

def succPath (path : List Bool) : Option (List Bool) :=
  (succPathRev path.reverse).map List.reverse

def cutPathRev (edge : Bool) : ℕ → List Bool → Option (List Bool)
  | 0, p => some p
  | _ + 1, [] => none
  | d + 1, b :: p => if b = edge then cutPathRev edge d p else cutPathRev edge (d + 1) p

def cutPath (path : List Bool) (edge : Bool) (depth : ℕ) : Option (List Bool) :=
  (cutPathRev edge depth path.reverse).map List.reverse

def afterPath {R : ℕ} (t : DAGTree R) (path : List Bool) : Option ℕ :=
  (succPath path).bind (t.locate ·)

/-- Resolve site `i < t.size` of `t` into a concrete `RMInstr R t.size` (with `physReg` mapping). -/
def resolveSite {R : ℕ} (t : DAGTree R) (physReg : Fin R → Fin R)
    (site : List Bool × DAGPrim R) : Option (RMInstr R t.size) :=
  let (path, op) := site
  let mkFin (k : ℕ) : Option (Fin t.size) := if h : k < t.size then some ⟨k, h⟩ else none
  match op with
  | .inc r => (t.afterPath path).bind fun k => (mkFin k).map (.inc (physReg r))
  | .dec r =>
    (cutPath path false 1).bind fun scope =>
    (t.afterPath scope).bind fun z =>
    (t.afterPath path).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .clrDec r =>
    (t.afterPath path).bind fun z =>
    (t.locate path).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .breakTo d =>
    (cutPath path false d).bind fun scope =>
    (t.afterPath scope).bind fun k => (mkFin k).map .jmp
  | .continueTo d =>
    (cutPath path true d).bind fun scope =>
    (t.locate scope).bind fun k => (mkFin k).map .jmp
  | .incContinue r d =>
    (cutPath path true d).bind fun scope =>
    (t.locate scope).bind fun k => (mkFin k).map (.inc (physReg r))
  | .incBreak r d =>
    (cutPath path false d).bind fun scope =>
    (t.afterPath scope).bind fun k => (mkFin k).map (.inc (physReg r))
  | .decCont1 r =>
    (cutPath path true 2).bind fun zScope =>
    (t.afterPath zScope).bind fun z =>
    (cutPath path true 1).bind fun nzScope =>
    (t.locate nzScope).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .jmpSib =>
    if path.getLast? == some false then
      (t.locate (path.dropLast ++ [true])).bind fun k => (mkFin k).map .jmp
    else none
  | .jmpLR =>
    if !path.isEmpty then
      (t.locate (path.dropLast ++ [false, true])).bind fun k => (mkFin k).map .jmp
    else none
  | .jmpRZ =>
    if path.getLast? == some true then
      (cutPath path.dropLast true 1).bind fun scope =>
      (t.afterPath scope).bind fun k => (mkFin k).map .jmp
    else none
  | .halt => some .halt

/-- Extract the binary tree path of site `pc : Fin t.size`. -/
def sitePath {R : ℕ} (t : DAGTree R) (pc : Fin t.size) : List Bool :=
  ((t.nthSite pc.val).map Prod.fst).getD []

/-- Resolve all sites of `t` into an `RMProg R t.size` (defaulting unresolved dead sites to
`.halt`). -/
def toRMProg {R : ℕ} (t : DAGTree R) (physReg : Fin R → Fin R) : RMProg R t.size :=
  fun pc => ((t.nthSite pc.val).bind (t.resolveSite physReg)).getD .halt

/-- Inline `CLR` variant of `toRMProg`: when `.continueTo 1` is the right sibling of `.dec r`,
shortcut the jump to `.dec r`'s body. -/
def toRMProgInline {R : ℕ} (t : DAGTree R) (physReg : Fin R → Fin R) : RMProg R t.size :=
  fun pc =>
    let ins := t.toRMProg physReg pc
    match ins with
    | .jmp i =>
      if _h : i.val + 1 = pc.val then
        match t.nthSite i.val, t.nthSite pc.val with
        | some (p0, .dec _), some (p1, .continueTo 1) =>
          if p0.length == p1.length && p0.dropLast == p1.dropLast &&
              p0.getLast? == some false && p1.getLast? == some true then
            t.toRMProg physReg i
          else ins
        | _, _ => ins
      else ins
    | _ => ins

end DAGTree

end ZfcIndependentTm.VMCorrectness
