module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation

@[expose] public section

namespace BusyBeaver.StackLadder

inductive Mode where
  | A
  | B
  | C
  | E
  deriving DecidableEq

structure StackCfg where
  mode : Mode
  left : List ℕ
  right : List ℕ
  deriving DecidableEq

def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | a :: L => (a + 1) :: L

def next : StackCfg → Option StackCfg
  | ⟨.A, L, []⟩ => some ⟨.B, bumpHead L, []⟩
  | ⟨.A, L, 0 :: R⟩ => some ⟨.E, bumpHead (bumpHead L), R⟩
  | ⟨.A, L, (d + 1) :: R⟩ => some ⟨.C, bumpHead L, d :: R⟩
  | ⟨.B, [], R⟩ => some ⟨.C, [], bumpHead R⟩
  | ⟨.B, a :: L, []⟩ => some ⟨.C, L, [a + 1]⟩
  | ⟨.B, a :: L, d :: R⟩ => some ⟨.C, L, (a + d + 2) :: R⟩
  | ⟨.C, [], R⟩ => some ⟨.E, [0], R⟩
  | ⟨.C, 0 :: L, R⟩ => some ⟨.B, L, 0 :: R⟩
  | ⟨.C, 1 :: L, R⟩ => some ⟨.E, bumpHead L, 0 :: R⟩
  | ⟨.C, (a + 2) :: L, R⟩ => some ⟨.C, a :: L, 0 :: R⟩
  | ⟨.E, _, []⟩ => none
  | ⟨.E, L, d :: R⟩ =>
    if d % 2 = 0 then
      some ⟨.A, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), R⟩
    else
      some ⟨.E, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), bumpHead R⟩

def Step (s t : StackCfg) : Prop :=
  next s = some t

def decodeAux : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: w => ((decodeAux w).1 + 1, (decodeAux w).2)
  | true :: w => (0, (2 * (decodeAux w).1) :: (decodeAux w).2)

def stackOf : List Bool → List ℕ
  | false :: w => 1 :: (decodeAux w).2
  | w => (decodeAux w).2

def conf (w : List Bool) : StackCfg :=
  ⟨.E, [0], stackOf w⟩

def J : List Bool → List Bool
  | [] => []
  | b :: w => decide ((b :: w).count false % 2 = 0) :: J w

def normTail : Bool → List Bool → List Bool
  | true, false :: w => true :: true :: normTail true w
  | p, true :: w => true :: normTail (!p) w
  | false, w => w
  | true, [] => []

def N : List Bool → List Bool
  | true :: false :: false :: w => true :: false :: false :: normTail false w
  | w => w

inductive Blocks : List Bool → Prop where
  | nil : Blocks []
  | zero {q : List Bool} : Blocks q → Blocks (false :: q)
  | one {q : List Bool} : Blocks q → Blocks (true :: true :: q)

inductive Tree where
  | leaf (n : ℕ)
  | node (l r : Tree)

def Tree.get : Tree → ℕ → ℕ
  | .leaf n, _ => n
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

structure Dfa where
  start : ℕ
  table : Tree

def Dfa.entry (A : Dfa) (s : ℕ) : ℕ :=
  (A.table.get (s / 8) >>> (32 * (s % 8))) % 4294967296

def Dfa.step (A : Dfa) (s : ℕ) (b : Bool) : ℕ :=
  if b then A.entry s / 32768 % 32768 else A.entry s % 32768

def Dfa.good (A : Dfa) (s : ℕ) : Bool :=
  (A.entry s).testBit 30

def Dfa.accepts (A : Dfa) (w : List Bool) : Bool :=
  A.good (w.foldl A.step A.start)

end BusyBeaver.StackLadder

end
