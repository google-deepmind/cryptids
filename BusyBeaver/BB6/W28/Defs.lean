module

public import BusyBeaver.Bridge
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

@[expose] public section

namespace BusyBeaver.BB6.W28

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---"

def machine₂ : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---"

def machine₃ : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---"

abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

abbrev target₂ : Machine (Fin 2) (Fin 6) := machine₂.toBB

abbrev target₃ : Machine (Fin 2) (Fin 6) := machine₃.toBB

def pow2 (n : ℤ) : ℤ := if 0 ≤ n then 2 ^ n.toNat else 0

inductive Mark where
  | blank
  | S
  | H
  deriving DecidableEq

structure ReadingStart where
  M : ℤ
  A : ℤ
  h : Mark
  p : ℤ
  aux : Bool
  deriving DecidableEq

inductive QDigit where
  | one
  | two
  | three
  deriving DecidableEq

abbrev Segment : Type := ℤ × QDigit

def parsePos (n : ℕ) (z : ℤ) : Option (List Segment × ℤ) :=
  if n = 0 then none
  else if n % 4 = 0 then parsePos (n / 4) (z + 2)
  else if n % 4 = 1 then (parsePos (n / 4) 0).map fun r ↦ ((z + 2, .one) :: r.1, r.2)
  else if n % 4 = 2 then some ([(z + 2, .two)], ((n / 4 : ℕ) : ℤ))
  else some ([(z + 2, .three)], ((n / 4 : ℕ) : ℤ))

def parse (a : ℤ) : Option (List Segment × ℤ) := parsePos a.toNat 0

def segLen (l : List Segment) : ℤ := (l.map Prod.fst).sum

def segK (s : Segment) : ℤ :=
  s.1 - 1 + match s.2 with
    | .two => 1
    | _ => 0

def segSum (c : ℤ) : List Segment → ℤ
  | [] => 0
  | s :: t => pow2 (3 * segLen (s :: t) / 2) * (pow2 (segK s + 2) - c) + segSum 1 t

def segEta (l : List Segment) : ℤ :=
  match (l.getLastD (0, .one)).2 with
  | .two => 1
  | .three => 4
  | .one => 0

def readD (M : ℤ) (l : List Segment) : ℤ := M + 3 * segLen l / 2 + 1

def readE (l : List Segment) : ℤ := segEta l + segSum 3 l

def carryJ (k : ℤ) : ℤ := (3 * k + 1) / 2

def carryD (k d : ℤ) : ℤ := d + carryJ k + 1

def carryV (k v : ℤ) : ℤ := (2 * v - 1) * pow2 (carryJ k) + 1

def addV (first : Bool) (k v : ℤ) : ℤ :=
  if first then pow2 (k + 1) - 1 else v + 2 * (pow2 k - 1)

def readFits (first : Bool) (d v : ℤ) : List Segment → Bool
  | [] => v ≤ pow2 d
  | s :: t =>
    let k := segK s
    let w := addV first k v
    let d' := carryD k d
    let v' := carryV k w
    decide (w ≤ pow2 d) && decide (v' + 2 < pow2 d') &&
      match s.2 with
      | .one => readFits false d' (v' + 1) t
      | .two => readFits false d' v' t
      | .three => readFits false (d' + 1) (2 * v' + 2) t

structure ReadResult where
  q : ℤ
  u : ℤ
  D : ℤ
  e : ℤ
  deriving DecidableEq

def read (z : ReadingStart) : Option ReadResult :=
  match parse z.A with
  | some (l, u) =>
    let q := segLen l
    if readFits true z.M 0 l ∧ q < z.p ∧ 0 < u ∧ u < pow2 (z.p - q) then
      some ⟨q, u, readD z.M l, readE l⟩
    else none
  | none => none

def retJ (a : ℤ) : ℤ := a / 2

def retBeta (a : ℤ) : ℤ := a % 2

def retN (d a : ℤ) : ℤ := d + retJ a + 1

def retT (v a : ℤ) : ℤ := (2 * v - 1) * pow2 (retJ a) + 2 - retBeta a

def retStart (d v a : ℤ) : ReadingStart :=
  let M' := retN d a + retBeta a
  ⟨M', pow2 (retJ a - 1) * (pow2 (d + 1) - 2 * v + 1),
    if retBeta a = 1 then .S else .blank, M' - 1, false⟩

def ret (d v a : ℤ) : Option ReadingStart :=
  if 0 < v ∧ v ≤ pow2 d ∧ 1 ≤ retJ a ∧ retT v a ≤ pow2 (retN d a) ∧
      0 < (retStart d v a).A ∧ (retStart d v a).A < pow2 (retN d a - 1) then
    some (retStart d v a)
  else none

def startInRange (z : ReadingStart) : Bool := decide (0 < z.A) && decide (z.A < pow2 z.p)

def startOk (z : ReadingStart) : Bool :=
  startInRange z &&
    decide (z.p = z.M - 2 ∨ z.p = z.M - 1) &&
    if z.aux then decide (z.h ≠ .blank) else decide (z.p = z.M - 1) && decide (z.h ≠ .H)

def blankY (D u e : ℤ) : ℤ := pow2 (D - 1) + u - (e + 1) / 2

def nextRaw (z : ReadingStart) (o : ReadResult) : Option ReadingStart :=
  let q := o.q
  let u := o.u
  let D := o.D
  let e := o.e
  let l := z.p - q
  match z.h with
  | .S => ret D (e + 2 * (3 * pow2 l - u - 1)) (3 * (l + 1) + 1)
  | .H =>
    if pow2 (l - 1) < u then ret D (e + 2 * (pow2 l - u - 1)) (3 * l)
    else none
  | .blank =>
    let Y := blankY D u e
    let f : ℤ := Nat.log2 Y.toNat
    if 0 < Y ∧ u < pow2 f ∧ (f = D - 2 ∨ f = D - 1) then
      if e % 2 = 0 then some ⟨D, Y + 1 - pow2 f, .S, f, true⟩
      else if f = D - 1 then some ⟨D + 1, Y + 1, .H, D, true⟩
      else ret (D + 1) (2 * (pow2 D - Y - 1)) (3 * (D - 1) + 1)
    else none

def next (z : ReadingStart) : Option ReadingStart :=
  if startOk z then (read z).bind fun o ↦ (nextRaw z o).filter startInRange
  else none

def firstStart : ReadingStart := ⟨6, 6, .S, 5, false⟩

def readingFromFirst : ℕ → Option ReadingStart
  | 0 => some firstStart
  | n + 1 => (readingFromFirst n).bind next

def origin : ℕ := 80

def reading (i : ℕ) : Option ReadingStart := readingFromFirst (origin + i)

def nu2 (a : ℤ) : ℤ := padicValNat 2 a.toNat

def stK (z : ReadingStart) : ℤ := 1 + nu2 z.A

def stL (z : ReadingStart) : ℤ := z.M - stK z

def stX (z : ReadingStart) : ℤ := if z.aux then z.A else z.A / pow2 (stK z - 1)

def stQ (z : ReadingStart) : Option ℤ := (parse z.A).map fun o ↦ segLen o.1

def stR (z : ReadingStart) : Option ℤ :=
  (stQ z).map fun q ↦ if z.aux then q else q - stK z + 1

def stJ (z' : ReadingStart) : ℤ := if z'.aux then 0 else 2

def posC : ℕ → Option ℤ
  | 0 => some 0
  | i + 1 =>
    match posC i, reading i, reading (i + 1) with
    | some c, some z, some z' => (stR z).map fun r ↦ c + r - stJ z'
    | _, _, _ => none

def posB (i : ℕ) : Option ℤ :=
  match posC i, reading i with
  | some c, some z => (stR z).map (c + ·)
  | _, _ => none

def posJ (i : ℕ) : Option ℤ := (reading (i + 1)).map stJ

def posC' (i : ℕ) : Option ℤ := posC (i + 1)

def ones (a : ℤ) : ℤ := (Nat.digits 2 a.toNat).sum

def piT (t W : ℤ) : ℤ := if t ≤ 0 then 0 else ones (W % pow2 t)

end BusyBeaver.BB6.W28
