/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic

/-!
# Register programs over named registers

Programs are functions from sites to instructions over the eight registers
`W, Y, T, L, A, D, H, X`; the blocks of the register program of the 157-state machine are
recognised by Boolean checks of their sites.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.RM

inductive Reg where
  | W | Y | T | L | A | D | H | X
  deriving DecidableEq, Repr

inductive NI where
  | inc (r : Reg) (q : ℕ)
  | dec (r : Reg) (z nz : ℕ)
  | jmp (q : ℕ)
  | halt
  deriving DecidableEq, Repr

abbrev NProg := ℕ → NI

def chk (p : NProg) (n : ℕ) (i : NI) : Bool := decide (p n = i)

/-- The eight-site push: `W := C T W`, `T := 0`, continuing at `b + 10`. -/
def checkPush (p : NProg) (b : ℕ) : Bool :=
  chk p b (.dec .W (b + 2) (b + 1)) && chk p (b + 1) (.inc .X b) &&
  chk p (b + 2) (.inc .T (b + 3)) && chk p (b + 3) (.dec .X (b + 5) (b + 4)) &&
  chk p (b + 4) (.inc .W (b + 2)) && chk p (b + 5) (.dec .T (b + 7) (b + 6)) &&
  chk p (b + 6) (.inc .X (b + 5)) && chk p (b + 7) (.dec .X (b + 10) (b + 3))

/-- The five-site copy of register `r` into `T`. -/
def checkLoad (p : NProg) (r : Reg) (c : ℕ) : Bool :=
  chk p c (.dec r (c + 3) (c + 1)) && chk p (c + 1) (.inc .T (c + 2)) &&
  chk p (c + 2) (.inc .X c) && chk p (c + 3) (.dec .X (c + 5) (c + 4)) &&
  chk p (c + 4) (.inc r (c + 3))

/-- The eight-site pop of `W` into `X`. -/
def checkPopW (p : NProg) (b : ℕ) : Bool :=
  chk p b (.dec .W (b + 6) (b + 1)) && chk p (b + 1) (.dec .X (b + 3) (b + 2)) &&
  chk p (b + 2) (.inc .Y b) && chk p (b + 3) (.dec .Y (b + 5) (b + 4)) &&
  chk p (b + 4) (.inc .X (b + 3)) && chk p (b + 5) (.inc .X b) &&
  chk p (b + 6) (.dec .Y (b + 8) (b + 7)) && chk p (b + 7) (.inc .W (b + 6))

/-- The six-site triangular accumulation into `Y` followed by the five-site `4 * (Y + 1)`. -/
def checkTriMul (p : NProg) (b : ℕ) : Bool :=
  chk p b (.inc .T (b + 1)) && chk p (b + 1) (.dec .X (b + 3) (b + 2)) &&
  chk p (b + 2) (.inc .Y b) && chk p (b + 3) (.dec .T (b + 5) (b + 4)) &&
  chk p (b + 4) (.inc .X (b + 3)) && chk p (b + 5) (.dec .X (b + 6) (b + 1)) &&
  chk p (b + 6) (.inc .T (b + 7)) && chk p (b + 7) (.inc .T (b + 8)) &&
  chk p (b + 8) (.inc .T (b + 9)) && chk p (b + 9) (.inc .T (b + 10)) &&
  chk p (b + 10) (.dec .Y (b + 11) (b + 6))

/-- The ten-site cursor walk adding its first coordinate to register `r`. -/
def checkUnpair (p : NProg) (r : Reg) (b : ℕ) : Bool :=
  chk p b (.dec .L (b + 6) (b + 1)) && chk p (b + 1) (.dec .X (b + 3) (b + 2)) &&
  chk p (b + 2) (.inc .Y b) && chk p (b + 3) (.dec .Y (b + 5) (b + 4)) &&
  chk p (b + 4) (.inc .X (b + 3)) && chk p (b + 5) (.inc .X b) &&
  chk p (b + 6) (.dec .Y (b + 8) (b + 7)) && chk p (b + 7) (.inc .L (b + 6)) &&
  chk p (b + 8) (.dec .X (b + 10) (b + 9)) && chk p (b + 9) (.inc r (b + 8))

/-- The four-site transfer: `D` into `H`, then `Y` into `X`, continuing at `e`. -/
def checkTransfer (p : NProg) (b e : ℕ) : Bool :=
  chk p b (.dec .D (b + 2) (b + 1)) && chk p (b + 1) (.inc .H b) &&
  chk p (b + 2) (.dec .Y e (b + 3)) && chk p (b + 3) (.inc .X (b + 2))

inductive Letter where
  | a | d | h | P | plus | I | D | R
  deriving DecidableEq, Repr

def width : Letter → ℕ
  | .a | .d | .h => 15
  | .I => 19
  | .D | .P => 10
  | .R => 4
  | .plus => 1

def checkLetter (p : NProg) : Letter → ℕ → Bool
  | .a, b => checkPush p b && checkLoad p .A (b + 10)
  | .d, b => checkPush p b && checkLoad p .D (b + 10)
  | .h, b => checkPush p b && checkLoad p .H (b + 10)
  | .P, b => checkPush p b
  | .plus, b => chk p b (.inc .T (b + 1))
  | .I, b => checkPopW p b && checkTriMul p (b + 8)
  | .D, b => checkUnpair p .D b
  | .R, b => checkTransfer p b (b + 4)

def checkWord (p : NProg) : List Letter → ℕ → Bool
  | [], _ => true
  | c :: r, b => checkLetter p c b && checkWord p r (b + width c)

def wsum : List Letter → ℕ
  | [] => 0
  | c :: r => width c + wsum r

end ConjectureMachines.Zf157.RM
