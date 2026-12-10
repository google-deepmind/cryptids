/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter
open BusyBeaver

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Two directed boundary modes of `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`: `<F` and `C>`. -/
inductive SegMode where
  | mF
  | mC
deriving DecidableEq, Repr

/-- Prefix-free token alphabet (`[1]`, `[0, 1]`, `[0, 0, 1]`), avoiding `[0, 0, 0, 1]`. -/
inductive RTok where
  | tA
  | tB
  | tC
deriving DecidableEq, Repr

/-- Strict CBV universal quantifier check over `k < n`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => match f n with | true => allBelow f n | false => false

theorem allBelow_sound (f : ℕ → Bool) :
    ∀ n, allBelow f n = true → ∀ k, k < n → f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    cases hfn : f n with
    | false => simp [allBelow, hfn] at h
    | true =>
      simp only [allBelow, hfn] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact allBelow_sound f n h k hlt
      · exact hfn

/-- Bit-stack codeword (`false ↦ [0]`, `true ↦ [1]` outward from the head). -/
def lWord : Bool → List (Fin 2)
  | false => [0]
  | true => [1]

/-- Token-stack codeword (`tA ↦ [1]`, `tB ↦ [0, 1]`, `tC ↦ [0, 0, 1]` outward from the head). -/
def rWord : RTok → List (Fin 2)
  | .tA => [1]
  | .tB => [0, 1]
  | .tC => [0, 0, 1]

/-- Prepends `k` leading `tA` (`[1]`) tokens onto a token list. -/
def oneRuns : ℕ → List RTok → List RTok
  | 0, Rs => Rs
  | k + 1, Rs => .tA :: oneRuns k Rs

/-- Prepends `k` leading `true` (`1`) bits onto a bit list. -/
def oneRunsL : ℕ → List Bool → List Bool
  | 0, Ls => Ls
  | k + 1, Ls => oneRunsL k (true :: Ls)

/-- Encodes a bit list onto `ListBlank (Fin 2)`. -/
def encL : List Bool → zB
  | [] => default
  | false :: rest => (0 : Fin 2) >> encL rest
  | true :: rest => (1 : Fin 2) >> encL rest

/-- Encodes an `RTok` list onto `ListBlank (Fin 2)`. -/
def encR : List RTok → zB
  | [] => default
  | .tA :: rest => (1 : Fin 2) >> encR rest
  | .tB :: rest => (0 : Fin 2) >> (1 : Fin 2) >> encR rest
  | .tC :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR rest

-- Minimized 229-state bottom-up token-side Moore automaton (`0 = empty`, `1 = dead`)
-- and 385-state head-to-tail bit-side PDA `Post*` DFA (`0 = dead`, `703` inclusion pairs)

def rPushA_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 132 | 1 => 1 | 2 => 97 | 3 => 1 | 4 => 31 | 5 => 1 | 6 => 3 | _ => 4
  | 1 => match r % 8 with | 0 => 178 | 1 => 10 | 2 => 31 | 3 => 146 | 4 => 135 | 5 => 130 | 6 => 121 | _ => 117
  | 2 => match r % 8 with | 0 => 97 | 1 => 20 | 2 => 158 | 3 => 203 | 4 => 1 | 5 => 77 | 6 => 31 | _ => 5
  | 3 => match r % 8 with | 0 => 26 | 1 => 58 | 2 => 58 | 3 => 31 | 4 => 20 | 5 => 17 | 6 => 17 | _ => 1
  | 4 => match r % 8 with | 0 => 2 | 1 => 97 | 2 => 95 | 3 => 97 | 4 => 161 | 5 => 198 | 6 => 134 | _ => 103
  | 5 => match r % 8 with | 0 => 26 | 1 => 1 | 2 => 47 | 3 => 48 | 4 => 74 | 5 => 199 | 6 => 28 | _ => 101
  | 6 => match r % 8 with | 0 => 101 | 1 => 156 | 2 => 150 | 3 => 1 | 4 => 153 | 5 => 79 | 6 => 3 | _ => 32
  | _ => match r % 8 with | 0 => 108 | 1 => 195 | 2 => 47 | 3 => 224 | 4 => 145 | 5 => 183 | 6 => 129 | _ => 129
def rPushA_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 75 | 1 => 211 | 2 => 156 | 3 => 156 | 4 => 75 | 5 => 59 | 6 => 1 | _ => 224
  | 1 => match r % 8 with | 0 => 143 | 1 => 180 | 2 => 145 | 3 => 48 | 4 => 108 | 5 => 2 | 6 => 33 | _ => 150
  | 2 => match r % 8 with | 0 => 121 | 1 => 196 | 2 => 22 | 3 => 133 | 4 => 216 | 5 => 217 | 6 => 191 | _ => 184
  | 3 => match r % 8 with | 0 => 107 | 1 => 113 | 2 => 105 | 3 => 202 | 4 => 136 | 5 => 228 | 6 => 94 | _ => 94
  | 4 => match r % 8 with | 0 => 94 | 1 => 94 | 2 => 96 | 3 => 94 | 4 => 94 | 5 => 94 | 6 => 215 | _ => 16
  | 5 => match r % 8 with | 0 => 25 | 1 => 31 | 2 => 124 | 3 => 31 | 4 => 2 | 5 => 16 | 6 => 66 | _ => 173
  | 6 => match r % 8 with | 0 => 16 | 1 => 31 | 2 => 49 | 3 => 174 | 4 => 63 | 5 => 42 | 6 => 42 | _ => 62
  | _ => match r % 8 with | 0 => 60 | 1 => 58 | 2 => 139 | 3 => 134 | 4 => 43 | 5 => 67 | 6 => 174 | _ => 175
def rPushA_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 205 | 1 => 48 | 2 => 31 | 3 => 25 | 4 => 169 | 5 => 31 | 6 => 16 | _ => 31
  | 1 => match r % 8 with | 0 => 31 | 1 => 117 | 2 => 227 | 3 => 58 | 4 => 121 | 5 => 42 | 6 => 42 | _ => 31
  | 2 => match r % 8 with | 0 => 215 | 1 => 48 | 2 => 31 | 3 => 26 | 4 => 1 | 5 => 129 | 6 => 48 | _ => 49
  | 3 => match r % 8 with | 0 => 121 | 1 => 35 | 2 => 109 | 3 => 134 | 4 => 99 | 5 => 68 | 6 => 150 | _ => 74
  | 4 => match r % 8 with | 0 => 203 | 1 => 75 | 2 => 129 | 3 => 71 | 4 => 34 | 5 => 173 | 6 => 3 | _ => 142
  | 5 => match r % 8 with | 0 => 203 | 1 => 98 | 2 => 64 | 3 => 112 | 4 => 50 | 5 => 156 | 6 => 156 | _ => 99
  | 6 => match r % 8 with | 0 => 25 | 1 => 41 | 2 => 48 | 3 => 93 | 4 => 1 | 5 => 174 | 6 => 78 | _ => 75
  | _ => match r % 8 with | 0 => 31 | 1 => 95 | 2 => 121 | 3 => 118 | 4 => 67 | 5 => 212 | 6 => 164 | _ => 31
def rPushA_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 162 | 1 => 1 | 2 => 121 | 3 => 185 | 4 => 31 | 5 => 121 | 6 => 16 | _ => 129
  | 1 => match r % 8 with | 0 => 27 | 1 => 121 | 2 => 31 | 3 => 150 | 4 => 121 | 5 => 58 | 6 => 127 | _ => 74
  | 2 => match r % 8 with | 0 => 173 | 1 => 74 | 2 => 8 | 3 => 1 | 4 => 129 | 5 => 139 | 6 => 31 | _ => 145
  | 3 => match r % 8 with | 0 => 31 | 1 => 31 | 2 => 141 | 3 => 149 | 4 => 121 | 5 => 214 | 6 => 174 | _ => 25
  | 4 => match r % 8 with | 0 => 48 | 1 => 121 | 2 => 121 | 3 => 75 | 4 => 100 | 5 => 1 | 6 => 1 | _ => 1
  | 5 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | 6 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | _ => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
def rPushA (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => rPushA_c0 (q % 64)
  | 1 => rPushA_c1 (q % 64)
  | 2 => rPushA_c2 (q % 64)
  | 3 => rPushA_c3 (q % 64)
  | _ => 1

def rPushB_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 179 | 1 => 1 | 2 => 85 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 51 | _ => 166
  | 1 => match r % 8 with | 0 => 9 | 1 => 6 | 2 => 1 | 3 => 6 | 4 => 6 | 5 => 6 | 6 => 222 | _ => 110
  | 2 => match r % 8 with | 0 => 90 | 1 => 1 | 2 => 176 | 3 => 223 | 4 => 1 | 5 => 56 | 6 => 1 | _ => 148
  | 3 => match r % 8 with | 0 => 208 | 1 => 82 | 2 => 91 | 3 => 1 | 4 => 1 | 5 => 137 | 6 => 128 | _ => 1
  | 4 => match r % 8 with | 0 => 37 | 1 => 85 | 2 => 11 | 3 => 13 | 4 => 186 | 5 => 7 | 6 => 7 | _ => 7
  | 5 => match r % 8 with | 0 => 208 | 1 => 1 | 2 => 83 | 3 => 11 | 4 => 147 | 5 => 197 | 6 => 15 | _ => 89
  | 6 => match r % 8 with | 0 => 87 | 1 => 155 | 2 => 9 | 3 => 1 | 4 => 182 | 5 => 131 | 6 => 51 | _ => 76
  | _ => match r % 8 with | 0 => 76 | 1 => 52 | 2 => 83 | 3 => 9 | 4 => 9 | 5 => 80 | 6 => 9 | _ => 9
def rPushB_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 9 | 1 => 193 | 2 => 123 | 3 => 155 | 4 => 9 | 5 => 122 | 6 => 1 | _ => 9
  | 1 => match r % 8 with | 0 => 6 | 1 => 70 | 2 => 9 | 3 => 11 | 4 => 76 | 5 => 37 | 6 => 37 | _ => 9
  | 2 => match r % 8 with | 0 => 114 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 6 | 6 => 6 | _ => 6
  | 3 => match r % 8 with | 0 => 6 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 171 | 6 => 81 | _ => 87
  | 4 => match r % 8 with | 0 => 86 | 1 => 89 | 2 => 92 | 3 => 89 | 4 => 88 | 5 => 81 | 6 => 40 | _ => 154
  | 5 => match r % 8 with | 0 => 151 | 1 => 1 | 2 => 218 | 3 => 1 | 4 => 37 | 5 => 154 | 6 => 55 | _ => 55
  | 6 => match r % 8 with | 0 => 39 | 1 => 1 | 2 => 55 | 3 => 55 | 4 => 226 | 5 => 91 | 6 => 82 | _ => 152
  | _ => match r % 8 with | 0 => 24 | 1 => 82 | 2 => 165 | 3 => 7 | 4 => 9 | 5 => 55 | 6 => 55 | _ => 38
def rPushB_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 111 | 1 => 11 | 2 => 1 | 3 => 151 | 4 => 72 | 5 => 1 | 6 => 154 | _ => 1
  | 1 => match r % 8 with | 0 => 1 | 1 => 110 | 2 => 14 | 3 => 91 | 4 => 181 | 5 => 82 | 6 => 12 | _ => 1
  | 2 => match r % 8 with | 0 => 40 | 1 => 11 | 2 => 1 | 3 => 208 | 4 => 1 | 5 => 9 | 6 => 11 | _ => 55
  | 3 => match r % 8 with | 0 => 126 | 1 => 12 | 2 => 7 | 3 => 7 | 4 => 85 | 5 => 204 | 6 => 9 | _ => 147
  | 4 => match r % 8 with | 0 => 223 | 1 => 9 | 2 => 9 | 3 => 213 | 4 => 9 | 5 => 55 | 6 => 51 | _ => 206
  | 5 => match r % 8 with | 0 => 223 | 1 => 221 | 2 => 225 | 3 => 7 | 4 => 104 | 5 => 123 | 6 => 155 | _ => 85
  | 6 => match r % 8 with | 0 => 151 | 1 => 220 | 2 => 11 | 3 => 200 | 4 => 1 | 5 => 55 | 6 => 21 | _ => 9
  | _ => match r % 8 with | 0 => 1 | 1 => 11 | 2 => 222 | 3 => 188 | 4 => 55 | 5 => 194 | 6 => 167 | _ => 1
def rPushB_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 201 | 1 => 1 | 2 => 181 | 3 => 9 | 4 => 1 | 5 => 181 | 6 => 154 | _ => 9
  | 1 => match r % 8 with | 0 => 54 | 1 => 115 | 2 => 1 | 3 => 9 | 4 => 114 | 5 => 91 | 6 => 56 | _ => 147
  | 2 => match r % 8 with | 0 => 55 | 1 => 147 | 2 => 187 | 3 => 1 | 4 => 9 | 5 => 165 | 6 => 1 | _ => 9
  | 3 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 125 | 3 => 140 | 4 => 181 | 5 => 6 | 6 => 55 | _ => 151
  | 4 => match r % 8 with | 0 => 11 | 1 => 222 | 2 => 181 | 3 => 9 | 4 => 84 | 5 => 1 | 6 => 1 | _ => 1
  | 5 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | 6 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | _ => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
def rPushB (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => rPushB_c0 (q % 64)
  | 1 => rPushB_c1 (q % 64)
  | 2 => rPushB_c2 (q % 64)
  | 3 => rPushB_c3 (q % 64)
  | _ => 1

def rPushC_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 57 | 1 => 1 | 2 => 36 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | 1 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 209 | _ => 69
  | 2 => match r % 8 with | 0 => 138 | 1 => 1 | 2 => 9 | 3 => 9 | 4 => 1 | 5 => 29 | 6 => 1 | _ => 1
  | 3 => match r % 8 with | 0 => 163 | 1 => 61 | 2 => 157 | 3 => 1 | 4 => 1 | 5 => 9 | 6 => 9 | _ => 1
  | 4 => match r % 8 with | 0 => 53 | 1 => 36 | 2 => 23 | 3 => 65 | 4 => 9 | 5 => 1 | 6 => 1 | _ => 1
  | 5 => match r % 8 with | 0 => 163 | 1 => 1 | 2 => 170 | 3 => 23 | 4 => 9 | 5 => 9 | 6 => 9 | _ => 45
  | 6 => match r % 8 with | 0 => 177 | 1 => 168 | 2 => 1 | 3 => 1 | 4 => 29 | 5 => 9 | 6 => 1 | _ => 29
  | _ => match r % 8 with | 0 => 29 | 1 => 1 | 2 => 170 | 3 => 1 | 4 => 1 | 5 => 9 | 6 => 1 | _ => 1
def rPushC_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 19 | 3 => 168 | 4 => 1 | 5 => 9 | 6 => 1 | _ => 1
  | 1 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 23 | 4 => 29 | 5 => 53 | 6 => 53 | _ => 1
  | 2 => match r % 8 with | 0 => 144 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | 3 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 210 | 6 => 116 | _ => 177
  | 4 => match r % 8 with | 0 => 189 | 1 => 45 | 2 => 192 | 3 => 45 | 4 => 219 | 5 => 116 | 6 => 9 | _ => 18
  | 5 => match r % 8 with | 0 => 102 | 1 => 1 | 2 => 9 | 3 => 1 | 4 => 53 | 5 => 18 | 6 => 46 | _ => 46
  | 6 => match r % 8 with | 0 => 172 | 1 => 1 | 2 => 46 | 3 => 46 | 4 => 9 | 5 => 157 | 6 => 61 | _ => 9
  | _ => match r % 8 with | 0 => 9 | 1 => 61 | 2 => 163 | 3 => 1 | 4 => 1 | 5 => 46 | 6 => 46 | _ => 160
def rPushC_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 163 | 1 => 23 | 2 => 1 | 3 => 102 | 4 => 190 | 5 => 1 | 6 => 18 | _ => 1
  | 1 => match r % 8 with | 0 => 1 | 1 => 69 | 2 => 9 | 3 => 157 | 4 => 44 | 5 => 61 | 6 => 73 | _ => 1
  | 2 => match r % 8 with | 0 => 9 | 1 => 23 | 2 => 1 | 3 => 163 | 4 => 1 | 5 => 1 | 6 => 23 | _ => 46
  | 3 => match r % 8 with | 0 => 159 | 1 => 73 | 2 => 1 | 3 => 1 | 4 => 36 | 5 => 9 | 6 => 1 | _ => 9
  | 4 => match r % 8 with | 0 => 9 | 1 => 1 | 2 => 1 | 3 => 9 | 4 => 1 | 5 => 46 | 6 => 1 | _ => 30
  | 5 => match r % 8 with | 0 => 9 | 1 => 106 | 2 => 9 | 3 => 1 | 4 => 9 | 5 => 19 | 6 => 168 | _ => 36
  | 6 => match r % 8 with | 0 => 102 | 1 => 9 | 2 => 23 | 3 => 1 | 4 => 1 | 5 => 46 | 6 => 29 | _ => 1
  | _ => match r % 8 with | 0 => 1 | 1 => 23 | 2 => 209 | 3 => 120 | 4 => 46 | 5 => 9 | 6 => 1 | _ => 1
def rPushC_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 9 | 1 => 1 | 2 => 44 | 3 => 1 | 4 => 1 | 5 => 44 | 6 => 18 | _ => 1
  | 1 => match r % 8 with | 0 => 1 | 1 => 207 | 2 => 1 | 3 => 1 | 4 => 144 | 5 => 157 | 6 => 29 | _ => 9
  | 2 => match r % 8 with | 0 => 46 | 1 => 9 | 2 => 9 | 3 => 1 | 4 => 1 | 5 => 163 | 6 => 1 | _ => 1
  | 3 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 120 | 3 => 9 | 4 => 44 | 5 => 1 | 6 => 46 | _ => 102
  | 4 => match r % 8 with | 0 => 23 | 1 => 209 | 2 => 44 | 3 => 1 | 4 => 119 | 5 => 1 | 6 => 1 | _ => 1
  | 5 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | 6 => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  | _ => match r % 8 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
def rPushC (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => rPushC_c0 (q % 64)
  | 1 => rPushC_c1 (q % 64)
  | 2 => rPushC_c2 (q % 64)
  | 3 => rPushC_c3 (q % 64)
  | _ => 1

def rStartB_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 71 | 1 => 0 | 2 => 241 | 3 => 298 | 4 => 298 | 5 => 346 | 6 => 269 | _ => 269
  | 1 => match r % 8 with | 0 => 320 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 190 | _ => 293
  | 2 => match r % 8 with | 0 => 241 | 1 => 278 | 2 => 205 | 3 => 215 | 4 => 0 | 5 => 249 | 6 => 0 | _ => 308
  | 3 => match r % 8 with | 0 => 213 | 1 => 175 | 2 => 175 | 3 => 260 | 4 => 347 | 5 => 263 | 6 => 263 | _ => 0
  | 4 => match r % 8 with | 0 => 299 | 1 => 241 | 2 => 241 | 3 => 241 | 4 => 355 | 5 => 275 | 6 => 275 | _ => 275
  | 5 => match r % 8 with | 0 => 213 | 1 => 358 | 2 => 197 | 3 => 197 | 4 => 361 | 5 => 353 | 6 => 307 | _ => 129
  | 6 => match r % 8 with | 0 => 129 | 1 => 166 | 2 => 142 | 3 => 0 | 4 => 254 | 5 => 188 | 6 => 269 | _ => 270
  | _ => match r % 8 with | 0 => 270 | 1 => 243 | 2 => 92 | 3 => 319 | 4 => 143 | 5 => 349 | 6 => 332 | _ => 370
def rStartB_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 373 | 1 => 309 | 2 => 166 | 3 => 166 | 4 => 357 | 5 => 286 | 6 => 0 | _ => 342
  | 1 => match r % 8 with | 0 => 251 | 1 => 272 | 2 => 374 | 3 => 197 | 4 => 270 | 5 => 258 | 6 => 258 | _ => 137
  | 2 => match r % 8 with | 0 => 190 | 1 => 273 | 2 => 273 | 3 => 273 | 4 => 273 | 5 => 273 | 6 => 273 | _ => 273
  | 3 => match r % 8 with | 0 => 273 | 1 => 273 | 2 => 273 | 3 => 273 | 4 => 273 | 5 => 196 | 6 => 241 | _ => 241
  | 4 => match r % 8 with | 0 => 241 | 1 => 241 | 2 => 241 | 3 => 72 | 4 => 72 | 5 => 72 | 6 => 206 | _ => 241
  | 5 => match r % 8 with | 0 => 213 | 1 => 0 | 2 => 288 | 3 => 0 | 4 => 299 | 5 => 241 | 6 => 218 | _ => 218
  | 6 => match r % 8 with | 0 => 241 | 1 => 0 | 2 => 217 | 3 => 217 | 4 => 354 | 5 => 330 | 6 => 330 | _ => 295
  | _ => match r % 8 with | 0 => 192 | 1 => 139 | 2 => 185 | 3 => 277 | 4 => 318 | 5 => 216 | 6 => 216 | _ => 198
def rStartB_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 186 | 1 => 197 | 2 => 0 | 3 => 213 | 4 => 245 | 5 => 0 | 6 => 241 | _ => 0
  | 1 => match r % 8 with | 0 => 0 | 1 => 293 | 2 => 350 | 3 => 134 | 4 => 190 | 5 => 315 | 6 => 315 | _ => 0
  | 2 => match r % 8 with | 0 => 206 | 1 => 92 | 2 => 0 | 3 => 213 | 4 => 0 | 5 => 344 | 6 => 92 | _ => 216
  | 3 => match r % 8 with | 0 => 190 | 1 => 261 | 2 => 345 | 3 => 345 | 4 => 103 | 5 => 352 | 6 => 154 | _ => 361
  | 4 => match r % 8 with | 0 => 215 | 1 => 369 | 2 => 333 | 3 => 304 | 4 => 259 | 5 => 218 | 6 => 269 | _ => 289
  | 5 => match r % 8 with | 0 => 215 | 1 => 241 | 2 => 356 | 3 => 252 | 4 => 193 | 5 => 166 | 6 => 166 | _ => 129
  | 6 => match r % 8 with | 0 => 213 | 1 => 351 | 2 => 197 | 3 => 316 | 4 => 302 | 5 => 227 | 6 => 249 | _ => 360
  | _ => match r % 8 with | 0 => 0 | 1 => 241 | 2 => 190 | 3 => 293 | 4 => 216 | 5 => 305 | 6 => 256 | _ => 0
def rStartB_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 296 | 1 => 0 | 2 => 190 | 3 => 244 | 4 => 0 | 5 => 190 | 6 => 241 | _ => 372
  | 1 => match r % 8 with | 0 => 255 | 1 => 190 | 2 => 0 | 3 => 181 | 4 => 190 | 5 => 135 | 6 => 321 | _ => 361
  | 2 => match r % 8 with | 0 => 218 | 1 => 361 | 2 => 287 | 3 => 348 | 4 => 343 | 5 => 185 | 6 => 0 | _ => 155
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 290 | 3 => 306 | 4 => 190 | 5 => 250 | 6 => 228 | _ => 213
  | 4 => match r % 8 with | 0 => 197 | 1 => 190 | 2 => 190 | 3 => 359 | 4 => 129 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | _ => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
def rStartB (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => rStartB_c0 (q % 64)
  | 1 => rStartB_c1 (q % 64)
  | 2 => rStartB_c2 (q % 64)
  | 3 => rStartB_c3 (q % 64)
  | _ => 0

def rStartC_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 274 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 1 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 177 | _ => 190
  | 2 => match r % 8 with | 0 => 273 | 1 => 0 | 2 => 14 | 3 => 239 | 4 => 275 | 5 => 239 | 6 => 374 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 273
  | 4 => match r % 8 with | 0 => 298 | 1 => 240 | 2 => 240 | 3 => 240 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 14 | 1 => 0 | 2 => 240 | 3 => 240 | 4 => 16 | 5 => 0 | 6 => 0 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 90 | 2 => 0 | 3 => 323 | 4 => 246 | 5 => 0 | 6 => 281 | _ => 239
  | _ => match r % 8 with | 0 => 239 | 1 => 0 | 2 => 4 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
def rStartC_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 334 | _ => 0
  | 1 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 36 | 4 => 326 | 5 => 0 | 6 => 0 | _ => 0
  | 2 => match r % 8 with | 0 => 41 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 0 | _ => 0
  | 4 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 261
  | 5 => match r % 8 with | 0 => 294 | 1 => 154 | 2 => 0 | 3 => 332 | 4 => 0 | 5 => 119 | 6 => 340 | _ => 340
  | 6 => match r % 8 with | 0 => 195 | 1 => 369 | 2 => 239 | 3 => 239 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | _ => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 239 | 6 => 239 | _ => 0
def rStartC_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 130 | 2 => 303 | 3 => 334 | 4 => 0 | 5 => 360 | 6 => 124 | _ => 278
  | 1 => match r % 8 with | 0 => 318 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 223 | 5 => 0 | 6 => 0 | _ => 244
  | 2 => match r % 8 with | 0 => 239 | 1 => 58 | 2 => 298 | 3 => 48 | 4 => 190 | 5 => 0 | 6 => 100 | _ => 34
  | 3 => match r % 8 with | 0 => 336 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 274 | 5 => 0 | 6 => 0 | _ => 0
  | 4 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 338 | 6 => 323 | _ => 257
  | 5 => match r % 8 with | 0 => 14 | 1 => 251 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 234 | 6 => 70 | _ => 274
  | 6 => match r % 8 with | 0 => 18 | 1 => 0 | 2 => 74 | 3 => 0 | 4 => 0 | 5 => 239 | 6 => 279 | _ => 0
  | _ => match r % 8 with | 0 => 346 | 1 => 253 | 2 => 111 | 3 => 292 | 4 => 8 | 5 => 0 | 6 => 0 | _ => 333
def rStartC_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 220 | 2 => 226 | 3 => 0 | 4 => 371 | 5 => 69 | 6 => 278 | _ => 0
  | 1 => match r % 8 with | 0 => 280 | 1 => 337 | 2 => 342 | 3 => 0 | 4 => 145 | 5 => 0 | 6 => 239 | _ => 239
  | 2 => match r % 8 with | 0 => 34 | 1 => 14 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 187 | 6 => 259 | _ => 0
  | 3 => match r % 8 with | 0 => 320 | 1 => 181 | 2 => 291 | 3 => 0 | 4 => 140 | 5 => 0 | 6 => 239 | _ => 28
  | 4 => match r % 8 with | 0 => 276 | 1 => 122 | 2 => 62 | 3 => 0 | 4 => 250 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | _ => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
def rStartC (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => rStartC_c0 (q % 64)
  | 1 => rStartC_c1 (q % 64)
  | 2 => rStartC_c2 (q % 64)
  | 3 => rStartC_c3 (q % 64)
  | _ => 0

def lStep0_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 6 | 2 => 5 | 3 => 5 | 4 => 3 | 5 => 5 | 6 => 5 | _ => 8
  | 1 => match r % 8 with | 0 => 5 | 1 => 5 | 2 => 5 | 3 => 5 | 4 => 5 | 5 => 5 | 6 => 5 | _ => 5
  | 2 => match r % 8 with | 0 => 5 | 1 => 5 | 2 => 5 | 3 => 5 | 4 => 18 | 5 => 12 | 6 => 11 | _ => 10
  | 3 => match r % 8 with | 0 => 11 | 1 => 11 | 2 => 9 | 3 => 3 | 4 => 3 | 5 => 12 | 6 => 3 | _ => 14
  | 4 => match r % 8 with | 0 => 13 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 14 | 6 => 14 | _ => 15
  | 5 => match r % 8 with | 0 => 14 | 1 => 14 | 2 => 19 | 3 => 18 | 4 => 14 | 5 => 28 | 6 => 3 | _ => 34
  | 6 => match r % 8 with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 17 | 4 => 12 | 5 => 12 | 6 => 12 | _ => 2
  | _ => match r % 8 with | 0 => 3 | 1 => 13 | 2 => 3 | 3 => 33 | 4 => 35 | 5 => 35 | 6 => 27 | _ => 33
def lStep0_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 35 | 1 => 19 | 2 => 48 | 3 => 50 | 4 => 50 | 5 => 50 | 6 => 49 | _ => 0
  | 1 => match r % 8 with | 0 => 0 | 1 => 239 | 2 => 239 | 3 => 271 | 4 => 271 | 5 => 271 | 6 => 271 | _ => 189
  | 2 => match r % 8 with | 0 => 211 | 1 => 212 | 2 => 187 | 3 => 219 | 4 => 271 | 5 => 271 | 6 => 271 | _ => 271
  | 3 => match r % 8 with | 0 => 189 | 1 => 189 | 2 => 271 | 3 => 271 | 4 => 0 | 5 => 341 | 6 => 334 | _ => 189
  | 4 => match r % 8 with | 0 => 189 | 1 => 189 | 2 => 177 | 3 => 147 | 4 => 239 | 5 => 271 | 6 => 239 | _ => 0
  | 5 => match r % 8 with | 0 => 189 | 1 => 339 | 2 => 271 | 3 => 271 | 4 => 339 | 5 => 339 | 6 => 189 | _ => 271
  | 6 => match r % 8 with | 0 => 271 | 1 => 271 | 2 => 189 | 3 => 150 | 4 => 151 | 5 => 77 | 6 => 78 | _ => 78
  | _ => match r % 8 with | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 78 | 5 => 111 | 6 => 77 | _ => 78
def lStep0_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 271 | 1 => 0 | 2 => 239 | 3 => 292 | 4 => 239 | 5 => 239 | 6 => 0 | _ => 0
  | 1 => match r % 8 with | 0 => 239 | 1 => 0 | 2 => 239 | 3 => 0 | 4 => 239 | 5 => 239 | 6 => 0 | _ => 0
  | 2 => match r % 8 with | 0 => 239 | 1 => 239 | 2 => 239 | 3 => 239 | 4 => 239 | 5 => 239 | 6 => 239 | _ => 239
  | 3 => match r % 8 with | 0 => 194 | 1 => 191 | 2 => 0 | 3 => 0 | 4 => 324 | 5 => 324 | 6 => 339 | _ => 339
  | 4 => match r % 8 with | 0 => 239 | 1 => 239 | 2 => 338 | 3 => 339 | 4 => 340 | 5 => 324 | 6 => 0 | _ => 225
  | 5 => match r % 8 with | 0 => 212 | 1 => 225 | 2 => 225 | 3 => 239 | 4 => 239 | 5 => 239 | 6 => 239 | _ => 0
  | 6 => match r % 8 with | 0 => 239 | 1 => 239 | 2 => 191 | 3 => 194 | 4 => 191 | 5 => 0 | 6 => 151 | _ => 149
  | _ => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
def lStep0_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 247 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 271
  | 1 => match r % 8 with | 0 => 334 | 1 => 337 | 2 => 336 | 3 => 325 | 4 => 328 | 5 => 0 | 6 => 0 | _ => 0
  | 2 => match r % 8 with | 0 => 271 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 271 | 6 => 271 | _ => 271
  | 4 => match r % 8 with | 0 => 328 | 1 => 0 | 2 => 328 | 3 => 0 | 4 => 0 | 5 => 226 | 6 => 223 | _ => 214
  | 5 => match r % 8 with | 0 => 212 | 1 => 214 | 2 => 194 | 3 => 187 | 4 => 190 | 5 => 218 | 6 => 220 | _ => 0
  | 6 => match r % 8 with | 0 => 239 | 1 => 0 | 2 => 246 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | _ => match r % 8 with | 0 => 257 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 239 | 6 => 0 | _ => 0
def lStep0_c4 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 1 => match r % 8 with | 0 => 279 | 1 => 281 | 2 => 280 | 3 => 279 | 4 => 271 | 5 => 0 | 6 => 0 | _ => 0
  | 2 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 239 | 3 => 0 | 4 => 239 | 5 => 0 | 6 => 0 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 291 | 3 => 290 | 4 => 297 | 5 => 294 | 6 => 0 | _ => 0
  | 4 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 279 | 5 => 0 | 6 => 0 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 323 | _ => 326
  | _ => match r % 8 with | 0 => 338 | 1 => 340 | 2 => 334 | 3 => 0 | 4 => 0 | 5 => 239 | 6 => 0 | _ => 0
def lStep0_c5 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 297
  | 1 => match r % 8 with | 0 => 0 | 1 => 239 | 2 => 0 | 3 => 239 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 239
  | 2 => match r % 8 with | 0 => 0 | 1 => 297 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 239 | 6 => 0 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 4 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 145 | 3 => 170 | 4 => 159 | 5 => 140 | 6 => 149 | _ => 148
  | 6 => match r % 8 with | 0 => 156 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 97
  | _ => match r % 8 with | 0 => 87 | 1 => 123 | 2 => 122 | 3 => 25 | 4 => 62 | 5 => 61 | 6 => 54 | _ => 69
def lStep0_c6 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 41 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 1 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 2 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 4 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | _ => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
def lStep0 (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => lStep0_c0 (q % 64)
  | 1 => lStep0_c1 (q % 64)
  | 2 => lStep0_c2 (q % 64)
  | 3 => lStep0_c3 (q % 64)
  | 4 => lStep0_c4 (q % 64)
  | 5 => lStep0_c5 (q % 64)
  | 6 => lStep0_c6 (q % 64)
  | _ => 0

def lStep1_c0 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 0 | 1 => 242 | 2 => 301 | 3 => 269 | 4 => 240 | 5 => 0 | 6 => 316 | _ => 240
  | 1 => match r % 8 with | 0 => 213 | 1 => 185 | 2 => 161 | 3 => 160 | 4 => 171 | 5 => 132 | 6 => 141 | _ => 146
  | 2 => match r % 8 with | 0 => 144 | 1 => 180 | 2 => 173 | 3 => 176 | 4 => 102 | 5 => 101 | 6 => 101 | _ => 101
  | 3 => match r % 8 with | 0 => 105 | 1 => 109 | 2 => 101 | 3 => 110 | 4 => 113 | 5 => 115 | 6 => 116 | _ => 73
  | 4 => match r % 8 with | 0 => 73 | 1 => 76 | 2 => 75 | 3 => 89 | 4 => 73 | 5 => 118 | 6 => 117 | _ => 117
  | 5 => match r % 8 with | 0 => 119 | 1 => 121 | 2 => 126 | 3 => 126 | 4 => 127 | 5 => 102 | 6 => 4 | _ => 4
  | 6 => match r % 8 with | 0 => 37 | 1 => 40 | 2 => 44 | 3 => 56 | 4 => 55 | 5 => 63 | 6 => 59 | _ => 46
  | _ => match r % 8 with | 0 => 46 | 1 => 46 | 2 => 47 | 3 => 64 | 4 => 64 | 5 => 60 | 6 => 60 | _ => 55
def lStep1_c1 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 55 | 1 => 66 | 2 => 56 | 3 => 57 | 4 => 52 | 5 => 53 | 6 => 66 | _ => 1
  | 1 => match r % 8 with | 0 => 4 | 1 => 4 | 2 => 7 | 3 => 38 | 4 => 39 | 5 => 37 | 6 => 40 | _ => 32
  | 2 => match r % 8 with | 0 => 36 | 1 => 36 | 2 => 36 | 3 => 36 | 4 => 20 | 5 => 23 | 6 => 26 | _ => 30
  | 3 => match r % 8 with | 0 => 43 | 1 => 42 | 2 => 31 | 3 => 36 | 4 => 36 | 5 => 36 | 6 => 36 | _ => 20
  | 4 => match r % 8 with | 0 => 22 | 1 => 24 | 2 => 36 | 3 => 36 | 4 => 47 | 5 => 46 | 6 => 46 | _ => 46
  | 5 => match r % 8 with | 0 => 51 | 1 => 55 | 2 => 56 | 3 => 51 | 4 => 64 | 5 => 63 | 6 => 65 | _ => 68
  | 6 => match r % 8 with | 0 => 66 | 1 => 67 | 2 => 66 | 3 => 55 | 4 => 55 | 5 => 36 | 6 => 32 | _ => 20
  | _ => match r % 8 with | 0 => 21 | 1 => 22 | 2 => 24 | 3 => 29 | 4 => 45 | 5 => 36 | 6 => 56 | _ => 51
def lStep1_c2 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 79 | 5 => 80 | 6 => 80 | _ => 81
  | 1 => match r % 8 with | 0 => 81 | 1 => 83 | 2 => 82 | 3 => 91 | 4 => 91 | 5 => 90 | 6 => 93 | _ => 94
  | 2 => match r % 8 with | 0 => 95 | 1 => 96 | 2 => 84 | 3 => 85 | 4 => 86 | 5 => 75 | 6 => 76 | _ => 88
  | 3 => match r % 8 with | 0 => 81 | 1 => 73 | 2 => 98 | 3 => 99 | 4 => 106 | 5 => 105 | 6 => 105 | _ => 108
  | 4 => match r % 8 with | 0 => 104 | 1 => 107 | 2 => 101 | 3 => 101 | 4 => 101 | 5 => 101 | 6 => 101 | _ => 101
  | 5 => match r % 8 with | 0 => 102 | 1 => 105 | 2 => 108 | 3 => 114 | 4 => 112 | 5 => 118 | 6 => 117 | _ => 117
  | 6 => match r % 8 with | 0 => 119 | 1 => 120 | 2 => 117 | 3 => 117 | 4 => 118 | 5 => 125 | 6 => 101 | _ => 101
  | _ => match r % 8 with | 0 => 138 | 1 => 133 | 2 => 136 | 3 => 132 | 4 => 137 | 5 => 144 | 6 => 140 | _ => 141
def lStep1_c3 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 143 | 1 => 142 | 2 => 146 | 3 => 131 | 4 => 131 | 5 => 130 | 6 => 128 | _ => 130
  | 1 => match r % 8 with | 0 => 130 | 1 => 130 | 2 => 130 | 3 => 128 | 4 => 128 | 5 => 154 | 6 => 155 | _ => 152
  | 2 => match r % 8 with | 0 => 153 | 1 => 179 | 2 => 178 | 3 => 180 | 4 => 173 | 5 => 174 | 6 => 176 | _ => 181
  | 3 => match r % 8 with | 0 => 164 | 1 => 162 | 2 => 165 | 3 => 157 | 4 => 156 | 5 => 167 | 6 => 168 | _ => 169
  | 4 => match r % 8 with | 0 => 163 | 1 => 172 | 2 => 158 | 3 => 182 | 4 => 183 | 5 => 130 | 6 => 130 | _ => 128
  | 5 => match r % 8 with | 0 => 130 | 1 => 163 | 2 => 235 | 3 => 240 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 269
  | 6 => match r % 8 with | 0 => 240 | 1 => 240 | 2 => 240 | 3 => 244 | 4 => 248 | 5 => 242 | 6 => 255 | _ => 254
  | _ => match r % 8 with | 0 => 240 | 1 => 267 | 2 => 265 | 3 => 266 | 4 => 264 | 5 => 264 | 6 => 261 | _ => 260
def lStep1_c4 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 259 | 1 => 262 | 2 => 268 | 3 => 282 | 4 => 283 | 5 => 285 | 6 => 284 | _ => 278
  | 1 => match r % 8 with | 0 => 240 | 1 => 0 | 2 => 0 | 3 => 268 | 4 => 240 | 5 => 298 | 6 => 300 | _ => 301
  | 2 => match r % 8 with | 0 => 302 | 1 => 310 | 2 => 311 | 3 => 313 | 4 => 312 | 5 => 312 | 6 => 314 | _ => 293
  | 3 => match r % 8 with | 0 => 289 | 1 => 290 | 2 => 240 | 3 => 0 | 4 => 268 | 5 => 240 | 6 => 319 | _ => 320
  | 4 => match r % 8 with | 0 => 318 | 1 => 315 | 2 => 317 | 3 => 327 | 4 => 322 | 5 => 329 | 6 => 331 | _ => 332
  | 5 => match r % 8 with | 0 => 333 | 1 => 335 | 2 => 236 | 3 => 235 | 4 => 235 | 5 => 234 | 6 => 237 | _ => 238
  | 6 => match r % 8 with | 0 => 342 | 1 => 343 | 2 => 344 | 3 => 347 | 4 => 346 | 5 => 348 | 6 => 0 | _ => 240
  | _ => match r % 8 with | 0 => 240 | 1 => 240 | 2 => 0 | 3 => 199 | 4 => 195 | 5 => 199 | 6 => 201 | _ => 200
def lStep1_c5 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 202 | 1 => 203 | 2 => 208 | 3 => 190 | 4 => 185 | 5 => 186 | 6 => 184 | _ => 204
  | 1 => match r % 8 with | 0 => 207 | 1 => 232 | 2 => 232 | 3 => 231 | 4 => 230 | 5 => 229 | 6 => 218 | _ => 222
  | 2 => match r % 8 with | 0 => 221 | 1 => 224 | 2 => 210 | 3 => 209 | 4 => 213 | 5 => 233 | 6 => 362 | _ => 364
  | 3 => match r % 8 with | 0 => 363 | 1 => 366 | 2 => 365 | 3 => 367 | 4 => 368 | 5 => 360 | 6 => 359 | _ => 358
  | 4 => match r % 8 with | 0 => 357 | 1 => 372 | 2 => 370 | 3 => 369 | 4 => 373 | 5 => 375 | 6 => 376 | _ => 377
  | 5 => match r % 8 with | 0 => 378 | 1 => 374 | 2 => 130 | 3 => 130 | 4 => 130 | 5 => 0 | 6 => 240 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 383 | 2 => 381 | 3 => 380 | 4 => 382 | 5 => 379 | 6 => 384 | _ => 130
  | _ => match r % 8 with | 0 => 0 | 1 => 130 | 2 => 130 | 3 => 130 | 4 => 130 | 5 => 130 | 6 => 130 | _ => 130
def lStep1_c6 (r : ℕ) : ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => 36 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 1 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 2 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 3 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 4 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 5 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 6 => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | _ => match r % 8 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
def lStep1 (q : ℕ) : ℕ :=
  match q / 64 with
  | 0 => lStep1_c0 (q % 64)
  | 1 => lStep1_c1 (q % 64)
  | 2 => lStep1_c2 (q % 64)
  | 3 => lStep1_c3 (q % 64)
  | 4 => lStep1_c4 (q % 64)
  | 5 => lStep1_c5 (q % 64)
  | 6 => lStep1_c6 (q % 64)
  | _ => 0

def lAcc_c0 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => false | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | 1 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | 2 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | 3 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | 4 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | 5 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | 6 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
  | _ => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => true
def lAcc_c1 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => true | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => false
  | 1 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 2 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 3 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 4 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 5 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 6 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | _ => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
def lAcc_c2 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 1 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 2 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 3 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 4 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 5 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 6 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | _ => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
def lAcc_c3 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 1 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 2 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 3 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 4 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 5 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 6 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | _ => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
def lAcc_c4 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 1 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 2 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 3 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 4 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 5 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 6 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | _ => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
def lAcc_c5 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 1 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 2 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 3 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 4 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 5 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 6 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | _ => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
def lAcc_c6 (r : ℕ) : Bool :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 1 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 2 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 3 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 4 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 5 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | 6 => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
  | _ => match r % 8 with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | _ => false
def lAcc (q : ℕ) : Bool :=
  match q / 64 with
  | 0 => lAcc_c0 (q % 64)
  | 1 => lAcc_c1 (q % 64)
  | 2 => lAcc_c2 (q % 64)
  | 3 => lAcc_c3 (q % 64)
  | 4 => lAcc_c4 (q % 64)
  | 5 => lAcc_c5 (q % 64)
  | 6 => lAcc_c6 (q % 64)
  | _ => false

def lSubList_c0 (r : ℕ) : List ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 2 => [33,35] | 3 => [2,8,9,13,14,18,33,34,35] | 4 => [7,36,46,47,55] | 5 => [2,3,4,36,46] | _ => []
  | 1 => match r % 8 with | 1 => [50] | 2 => [11] | 3 => [50] | 4 => [27] | 5 => [11,12,17,18,48] | 6 => [10,13,15,16,17,18,48] | 7 => [19] | _ => []
  | 2 => match r % 8 with | 1 => [48] | 2 => [17,19,28,48] | 3 => [49] | 4 => [43,45,51,66] | 5 => [29] | 6 => [24] | 7 => [22] | _ => []
  | 3 => match r % 8 with | 0 => [25] | 1 => [69] | 2 => [67] | 5 => [53] | 6 => [60] | 7 => [20,23,32,38,51,66] | _ => []
  | 4 => match r % 8 with | 0 => [20,21,22,51,57,66] | 1 => [35] | 3 => [27] | 4 => [20,26,30,31,32,55,56] | 5 => [40,41] | 6 => [37,39] | 7 => [42] | _ => []
  | 5 => match r % 8 with | 0 => [44] | 2 => [65] | 3 => [42] | 6 => [47,55,56] | _ => []
  | 6 => match r % 8 with | 3 => [66] | 4 => [53] | 5 => [54] | 6 => [62] | 7 => [63,64] | _ => []
  | 7 => match r % 8 with | 0 => [58,63] | 1 => [52] | 3 => [60] | 4 => [61] | 5 => [62] | 7 => [59] | _ => []
  | _ => []
def lSubList_c1 (r : ℕ) : List ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => [60] | 1 => [70] | 3 => [68] | 4 => [69] | _ => []
  | 1 => match r % 8 with | 0 => [46,73] | 1 => [46,56,58,74,101,102,116,117] | 3 => [76,77] | 4 => [89] | 5 => [48,78] | 6 => [49,50] | 7 => [67,95,96,104,114,118] | _ => []
  | 2 => match r % 8 with | 0 => [51] | 1 => [66] | 2 => [79] | 3 => [125] | 4 => [95,119,124] | 5 => [121] | 6 => [113] | 7 => [62] | _ => []
  | 3 => match r % 8 with | 0 => [89] | 1 => [110] | 2 => [75,79,84,85,95,107,112,118] | 3 => [52,79,82,84,86,87,90,105,106,118] | 4 => [80,81,83,91,93,94,98,99,117,125,384] | 5 => [98] | 6 => [384] | 7 => [88,119,127] | _ => []
  | 4 => match r % 8 with | 0 => [97] | 1 => [122] | 3 => [384] | 5 => [55,57,105,106,115] | 6 => [56,100,126] | 7 => [101] | _ => []
  | 5 => match r % 8 with | 0 => [127] | 1 => [52,108,109] | 2 => [53] | 3 => [104] | 4 => [60] | 5 => [53] | _ => []
  | 6 => match r % 8 with | 0 => [65] | 1 => [111] | 2 => [65] | 3 => [63] | 4 => [64] | 5 => [66,118,126] | 6 => [67,119,120,121] | 7 => [70,124,127] | _ => []
  | 7 => match r % 8 with | 0 => [123] | 1 => [122] | 3 => [69] | 6 => [66] | 7 => [70] | _ => []
  | _ => []
def lSubList_c2 (r : ℕ) : List ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 0 => [163] | 1 => [36,128,130,131] | 2 => [36,102,128,153,168] | 4 => [37,113,144,145,160,171,173,180] | 5 => [104,107,127] | 6 => [133] | 7 => [136] | _ => []
  | 1 => match r % 8 with | 0 => [152] | 1 => [181] | 2 => [132] | 3 => [140] | 4 => [24,37,68,132,138,141,146,148,156,173,180] | 5 => [37,132,144,146,147,149,161,172,173,180] | 6 => [154] | 7 => [374] | _ => []
  | 2 => match r % 8 with | 0 => [40,44,151,176] | 2 => [40,144,176] | 3 => [41] | 4 => [28] | 5 => [33,34,150] | 6 => [33] | 7 => [35] | _ => []
  | 3 => match r % 8 with | 0 => [70] | 1 => [167] | 3 => [374] | 4 => [69] | 5 => [68] | 6 => [159] | 7 => [62] | _ => []
  | 4 => match r % 8 with | 0 => [44] | 1 => [160] | 2 => [105] | 3 => [21,158] | 4 => [21,52,105,163,167] | 5 => [22,23,24,26,67,156,157] | 6 => [162,164,165,182,183] | 7 => [169] | _ => []
  | 5 => match r % 8 with | 0 => [66] | 1 => [170] | 2 => [62] | 3 => [110] | 4 => [110] | 5 => [37,113,176,177,180] | 6 => [38,43,112,114,173,178,179] | 7 => [174] | _ => []
  | 6 => match r % 8 with | 0 => [40] | 2 => [179,180] | 3 => [42,65,114] | 4 => [37] | 6 => [64,116] | 7 => [63,115] | _ => []
  | 7 => match r % 8 with | 0 => [187] | 1 => [44,160,161] | 2 => [207] | 3 => [13,18,28,48,77,189,212] | 5 => [16,19,50,78] | 6 => [13,14,17,18,48,77,111,122,184,187,191,194,211,212,220] | 7 => [14,194,225] | _ => []
  | _ => []
def lSubList_c3 (r : ℕ) : List ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 2 => [15,19,49,78,189] | 4 => [195] | 5 => [199,200,201,202,229,230,232,362,363,364,375,377,378,379,381,382,383] | 6 => [203] | 7 => [208,222] | _ => []
  | 1 => match r % 8 with | 0 => [362] | 3 => [204] | 4 => [224] | _ => []
  | 2 => match r % 8 with | 0 => [221] | 1 => [89,110,171] | 2 => [209,211] | 3 => [17] | 4 => [18,48,214] | 5 => [75,88,171,172,209,210,212] | 6 => [78] | _ => []
  | 3 => match r % 8 with | 0 => [68,120,157,169,221,224,233] | 1 => [24,158] | 2 => [85,86,96,113,121,122,219,220] | 3 => [111] | 5 => [223] | 6 => [70] | _ => []
  | 4 => match r % 8 with | 0 => [226] | 1 => [27] | 3 => [30,59,60,108] | 4 => [29,53,109] | 7 => [233] | _ => []
  | 5 => match r % 8 with | 0 => [20,168,231] | 1 => [120] | 2 => [39,42,65,70,79,95,114,119,124,152,179] | 3 => [20,32,45,66,81,117,126] | 4 => [20,31,32,51,66,80,82,117,125,126,153,178,232,234,235,238,378] | 5 => [238,378] | 7 => [3,11,14,18,34,50,77,78,151,189,191,194,212,271,279,324,326,338] | _ => []
  | 6 => match r % 8 with | 0 => [4,36,46,47,56,73,100,102,128,253,264,274,276,311,312] | 1 => [4,235,240,242,248,264,268,282,285,312,313,366] | 5 => [1] | _ => []
  | 7 => match r % 8 with | 1 => [262,331] | 4 => [253] | 7 => [257] | _ => []
  | _ => []
def lSubList_c4 (r : ℕ) : List ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 2 => [267] | 4 => [262] | 6 => [291] | _ => []
  | 1 => match r % 8 with | 3 => [231,284] | 4 => [128,204] | 5 => [37,40,44,75,76,88,89,132,141,144,146,160,173,184,185,210,213,271,293,301,322,338] | 6 => [37,132,173,180,301] | 7 => [2,12,13,19,27,49,78,150,187,189,328,339] | _ => []
  | 2 => match r % 8 with | 1 => [274] | 3 => [74] | 5 => [276] | 6 => [124] | 7 => [78,189,194,214,297] | _ => []
  | 3 => match r % 8 with | 3 => [284] | 4 => [327] | _ => []
  | 4 => match r % 8 with | 1 => [292] | 2 => [297] | 5 => [40,144,146,176,294,335] | _ => []
  | 5 => match r % 8 with | 2 => [38,39,42,43,70,79,84,90,95,104,118,119,127,133,138,174,178,181,208,210,234,301,303,329,360] | 3 => [300] | 4 => [79,118,234] | 5 => [40,76,89,110,132,144,171,176,207,209] | 6 => [303,360] | _ => []
  | 6 => match r % 8 with | 6 => [311] | _ => []
  | 7 => match r % 8 with | 1 => [7] | 2 => [45] | 3 => [317,322] | 5 => [335] | 7 => [342] | _ => []
  | _ => []
def lSubList_c5 (r : ℕ) : List ℕ :=
  match r / 8 with
  | 0 => match r % 8 with | 1 => [327] | 2 => [336] | 3 => [326] | 4 => [9,10,11,50] | 5 => [328] | 7 => [337] | _ => []
  | 1 => match r % 8 with | 1 => [84,95,119,222,331] | 2 => [329] | 3 => [341] | 6 => [28,41,145] | _ => []
  | 2 => match r % 8 with | 2 => [339] | 3 => [12,27,35] | 4 => [8,12,225,339] | 5 => [177] | 7 => [371] | _ => []
  | 3 => match r % 8 with | 0 => [371] | 1 => [58,100] | 3 => [124] | 4 => [369] | _ => []
  | 4 => match r % 8 with | 5 => [360] | 6 => [371] | 7 => [369] | _ => []
  | 5 => match r % 8 with | 3 => [380] | 4 => [380] | 6 => [47] | 7 => [45] | _ => []
  | 6 => match r % 8 with | 0 => [383] | 2 => [371] | 4 => [371] | 5 => [369] | 7 => [378] | _ => []
  | 7 => match r % 8 with | 0 => [380] | 1 => [383] | 3 => [383] | 5 => [380] | 6 => [380] | _ => []
  | _ => []
def lSubList_c6 (r : ℕ) : List ℕ :=
  match r / 8 with
  | _ => []
def lSubList (q : ℕ) : List ℕ :=
  match q / 64 with
  | 0 => lSubList_c0 (q % 64)
  | 1 => lSubList_c1 (q % 64)
  | 2 => lSubList_c2 (q % 64)
  | 3 => lSubList_c3 (q % 64)
  | 4 => lSubList_c4 (q % 64)
  | 5 => lSubList_c5 (q % 64)
  | 6 => lSubList_c6 (q % 64)
  | _ => []

/-- Evaluates the 229-state bottom-up token-side Moore automaton tail-to-head over `List RTok`. -/
def rState : List RTok → ℕ
  | [] => 0
  | .tA :: rest => rPushA (rState rest)
  | .tB :: rest => rPushB (rState rest)
  | .tC :: rest => rPushC (rState rest)

/-- Runs the 385-state bit-side DFA head-to-tail over a bit list. -/
def lRun : ℕ → List Bool → ℕ
  | q, [] => q
  | q, false :: rest => lRun (lStep0 q) rest
  | q, true :: rest => lRun (lStep1 q) rest

/-- Sound language-inclusion certificate `L(u) ⊆ L(v)` on `QL` (`703` non-diagonal pairs). -/
def lSubBool (u v : ℕ) : Bool :=
  (u == v) || (u == 0) || (lSubList u).contains v

/-- Single-state validity check on `QL` (`q < 385`). -/
def lStateCheck (q : ℕ) : Bool :=
  (lStep0 q < 385) && (lStep1 q < 385) &&
  (!lAcc q || lAcc (lStep0 q)) &&
  (lRun q [false, false, false, false, true] == 0) &&
  (lSubList q).all (fun v =>
    (v < 385) && (!lAcc q || lAcc v) &&
    lSubBool (lStep0 q) (lStep0 v) &&
    lSubBool (lStep1 q) (lStep1 v))

theorem lAll_ok : allBelow lStateCheck 385 = true := by decide +kernel

theorem lState_props (q : ℕ) (hq : q < 385) :
    lStep0 q < 385 ∧ lStep1 q < 385 ∧
    (lAcc q = true → lAcc (lStep0 q) = true) ∧
    lRun q [false, false, false, false, true] = 0 ∧
    (∀ v ∈ lSubList q, v < 385 ∧ (lAcc q = true → lAcc v = true) ∧
      lSubBool (lStep0 q) (lStep0 v) = true ∧ lSubBool (lStep1 q) (lStep1 v) = true) := by
  have h := allBelow_sound lStateCheck 385 lAll_ok q hq
  simp only [lStateCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, ?_, h.1.2, ?_⟩
  · intro ha
    rcases h.1.1.2 with hf | ht
    · rw [ha] at hf; cases hf
    · exact ht
  · intro v hv
    have hv' := h.2 v hv
    refine ⟨hv'.1.1.1, ?_, hv'.1.2, hv'.2⟩
    intro ha
    rcases hv'.1.1.2 with hf | ht
    · rw [ha] at hf; cases hf
    · exact ht

theorem lRun_zero : ∀ Ls : List Bool, lRun 0 Ls = 0
  | [] => rfl
  | false :: rest => lRun_zero rest
  | true :: rest => lRun_zero rest

theorem lRun_lt (q : ℕ) (Ls : List Bool) (hq : q < 385) : lRun q Ls < 385 := by
  induction Ls generalizing q with
  | nil => exact hq
  | cons b rest ih =>
    cases b with
    | false => exact ih (lStep0 q) (lState_props q hq).1
    | true => exact ih (lStep1 q) (lState_props q hq).2.1

theorem lAcc_of_sub (u v : ℕ) (Ls : List Bool) (hu : u < 385)
    (hsub : lSubBool u v = true) (ha : lAcc (lRun u Ls) = true) :
    lAcc (lRun v Ls) = true := by
  induction Ls generalizing u v with
  | nil =>
    simp only [lSubBool, Bool.or_eq_true, beq_iff_eq] at hsub
    rcases hsub with (rfl | rfl) | hm
    · exact ha
    · cases ha
    · exact ((lState_props u hu).2.2.2.2 v (List.contains_iff_mem.mp hm)).2.1 ha
  | cons b rest ih =>
    simp only [lSubBool, Bool.or_eq_true, beq_iff_eq] at hsub
    rcases hsub with (rfl | rfl) | hm
    · exact ha
    · rw [lRun_zero] at ha; cases ha
    · have hp := (lState_props u hu).2.2.2.2 v (List.contains_iff_mem.mp hm)
      cases b with
      | false => exact ih (lStep0 u) (lStep0 v) (lState_props u hu).1 hp.2.2.1 ha
      | true => exact ih (lStep1 u) (lStep1 v) (lState_props u hu).2.1 hp.2.2.2 ha

/-- Bounds check on `QR` (`qt < 229`). -/
def rBoundsCheck (qt : ℕ) : Bool :=
  (rPushA qt < 229) && (rPushB qt < 229) && (rPushC qt < 229) &&
  (rStartB qt < 385) && (rStartC qt < 385)

theorem rBounds_all : allBelow rBoundsCheck 229 = true := by decide +kernel

theorem rBounds_props (qt : ℕ) (hqt : qt < 229) :
    rPushA qt < 229 ∧ rPushB qt < 229 ∧ rPushC qt < 229 ∧
    rStartB qt < 385 ∧ rStartC qt < 385 := by
  have h := allBelow_sound rBoundsCheck 229 rBounds_all qt hqt
  simp only [rBoundsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem rState_lt : ∀ Rs : List RTok, rState Rs < 229
  | [] => by decide
  | .tA :: rest => (rBounds_props _ (rState_lt rest)).1
  | .tB :: rest => (rBounds_props _ (rState_lt rest)).2.1
  | .tC :: rest => (rBounds_props _ (rState_lt rest)).2.2.1

theorem rStartB_lt (Rs : List RTok) : rStartB (rState Rs) < 385 :=
  (rBounds_props _ (rState_lt Rs)).2.2.2.1

/-- Sweep-mode non-exact transition closure checks (`qt < 229`). -/
def rCheckB (qt : ℕ) : Bool :=
  lSubBool (rStartB (rPushA qt)) (lStep1 (rStartB qt)) &&
  lSubBool (lStep0 (rStartB (rPushC qt))) (rStartC (rPushC (rPushA qt))) &&
  lSubBool (lStep1 (rStartB (rPushC qt))) (rStartC (rPushA (rPushB (rPushA qt)))) &&
  lSubBool (rStartB (rPushB (rPushB qt))) (lRun (rStartB (rPushA qt)) [true, false, true]) &&
  lSubBool (rStartB (rPushB (rPushC qt))) (lRun (rStartB (rPushB qt)) [true, false, true]) &&
  lSubBool (rStartB (rPushB (rPushA (rPushA qt)))) (rStartC (rPushA (rPushA (rPushB qt)))) &&
  lSubBool (rStartB (rPushB (rPushA (rPushB qt)))) (rStartC (rPushA (rPushA (rPushC qt)))) &&
  (rStartB (rPushB (rPushA (rPushC qt))) == 0)

theorem rCheckB_all : allBelow rCheckB 229 = true := by decide +kernel

theorem rCheckB_props (qt : ℕ) (hqt : qt < 229) :
    lSubBool (rStartB (rPushA qt)) (lStep1 (rStartB qt)) = true ∧
    lSubBool (lStep0 (rStartB (rPushC qt))) (rStartC (rPushC (rPushA qt))) = true ∧
    lSubBool (lStep1 (rStartB (rPushC qt))) (rStartC (rPushA (rPushB (rPushA qt)))) = true ∧
    lSubBool (rStartB (rPushB (rPushB qt))) (lRun (rStartB (rPushA qt)) [true, false, true]) = true ∧
    lSubBool (rStartB (rPushB (rPushC qt))) (lRun (rStartB (rPushB qt)) [true, false, true]) = true ∧
    lSubBool (rStartB (rPushB (rPushA (rPushA qt)))) (rStartC (rPushA (rPushA (rPushB qt)))) = true ∧
    lSubBool (rStartB (rPushB (rPushA (rPushB qt)))) (rStartC (rPushA (rPushA (rPushC qt)))) = true ∧
    rStartB (rPushB (rPushA (rPushC qt))) = 0 := by
  have h := allBelow_sound rCheckB 229 rCheckB_all qt hqt
  simp only [rCheckB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Return-mode bit-0 branch transition closure checks (`qt < 229`). -/
def rCheckC0 (qt : ℕ) : Bool :=
  lSubBool (lRun (rStartC qt) [false, false, false]) (lStep1 (rStartB (rPushA (rPushA qt)))) &&
  lSubBool (lRun (rStartC qt) [false, false, true, false, false]) (rStartC (rPushB (rPushB (rPushA qt)))) &&
  lSubBool (lRun (rStartC qt) [false, false, true, false, true]) (rStartC (rPushA (rPushA (rPushB (rPushA qt))))) &&
  lSubBool (lRun (rStartC qt) [false, true, false]) (rStartC (rPushC qt)) &&
  lSubBool (lRun (rStartC qt) [false, true, true]) (rStartC (rPushA (rPushB qt)))

theorem rCheckC0_all : allBelow rCheckC0 229 = true := by decide +kernel

theorem rCheckC0_props (qt : ℕ) (hqt : qt < 229) :
    lSubBool (lRun (rStartC qt) [false, false, false]) (lStep1 (rStartB (rPushA (rPushA qt)))) = true ∧
    lSubBool (lRun (rStartC qt) [false, false, true, false, false]) (rStartC (rPushB (rPushB (rPushA qt)))) = true ∧
    lSubBool (lRun (rStartC qt) [false, false, true, false, true]) (rStartC (rPushA (rPushA (rPushB (rPushA qt))))) = true ∧
    lSubBool (lRun (rStartC qt) [false, true, false]) (rStartC (rPushC qt)) = true ∧
    lSubBool (lRun (rStartC qt) [false, true, true]) (rStartC (rPushA (rPushB qt))) = true := by
  have h := allBelow_sound rCheckC0 229 rCheckC0_all qt hqt
  simp only [rCheckC0, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Return-mode bit-1 branch transition closure checks (`qt < 229`). -/
def rCheckC1 (qt : ℕ) : Bool :=
  lSubBool (lStep1 (rStartC (rPushB qt))) (lRun (rStartB (rPushA qt)) [true, false]) &&
  lSubBool (lStep1 (rStartC (rPushC qt))) (lRun (rStartB (rPushB qt)) [true, false]) &&
  lSubBool (lRun (rStartC (rPushA (rPushA qt))) [true, false]) (rStartC (rPushB (rPushB qt))) &&
  lSubBool (lRun (rStartC (rPushA (rPushB qt))) [true, false]) (rStartC (rPushB (rPushC qt))) &&
  (lRun (rStartC (rPushA (rPushC qt))) [true, false] == 0) &&
  lSubBool (lRun (rStartC (rPushA (rPushA qt))) [true, true]) (rStartC (rPushA (rPushA (rPushB qt)))) &&
  lSubBool (lRun (rStartC (rPushA (rPushB qt))) [true, true]) (rStartC (rPushA (rPushA (rPushC qt)))) &&
  (lRun (rStartC (rPushA (rPushC qt))) [true, true] == 0)

theorem rCheckC1_all : allBelow rCheckC1 229 = true := by decide +kernel

theorem rCheckC1_props (qt : ℕ) (hqt : qt < 229) :
    lSubBool (lStep1 (rStartC (rPushB qt))) (lRun (rStartB (rPushA qt)) [true, false]) = true ∧
    lSubBool (lStep1 (rStartC (rPushC qt))) (lRun (rStartB (rPushB qt)) [true, false]) = true ∧
    lSubBool (lRun (rStartC (rPushA (rPushA qt))) [true, false]) (rStartC (rPushB (rPushB qt))) = true ∧
    lSubBool (lRun (rStartC (rPushA (rPushB qt))) [true, false]) (rStartC (rPushB (rPushC qt))) = true ∧
    lRun (rStartC (rPushA (rPushC qt))) [true, false] = 0 ∧
    lSubBool (lRun (rStartC (rPushA (rPushA qt))) [true, true]) (rStartC (rPushA (rPushA (rPushB qt)))) = true ∧
    lSubBool (lRun (rStartC (rPushA (rPushB qt))) [true, true]) (rStartC (rPushA (rPushA (rPushC qt)))) = true ∧
    lRun (rStartC (rPushA (rPushC qt))) [true, true] = 0 := by
  have h := allBelow_sound rCheckC1 229 rCheckC1_all qt hqt
  simp only [rCheckC1, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem rExact_ok :
    lSubBool (lStep0 (rStartB 0)) (rStartC (rPushC 0)) = true ∧
    lSubBool (lStep1 (rStartB 0)) (rStartC (rPushA (rPushB 0))) = true ∧
    lSubBool (rStartB (rPushB 0)) (lRun (rStartB 0) [true, false, true]) = true ∧
    lSubBool (rStartB (rPushB (rPushA 0))) (rStartC (rPushA (rPushA 0))) = true ∧
    lSubBool (lStep1 (rStartC 0)) (lRun (rStartB 0) [true, false]) = true ∧
    lSubBool (lRun (rStartC (rPushA 0)) [true, false]) (rStartC (rPushB 0)) = true ∧
    lSubBool (lRun (rStartC (rPushA 0)) [true, true]) (rStartC (rPushA (rPushA 0))) = true := by
  decide +kernel

abbrev SegState := SegMode × ℕ × List Bool × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Closed bilateral segmented validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mF, k, Ls, Rs) => lAcc (lRun (rStartB (rState (oneRuns k Rs))) Ls) = true
  | (.mC, k, Ls, Rs) => k = 0 ∧ lAcc (lRun (rStartC (rState Rs)) Ls) = true

/-- Two-region left half-tape: leading `[1]^k` sweep run `.reg` plus `{[1], [0, 1], [0, 0, 1]}` stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.2.map rWord)]

/-- Right half-tape: single `.finWord` bit stack (avoiding `[0, 0, 0, 0, 1]` under `ValidSeg`). -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map lWord)]

theorem one_pow_encR :
    ∀ (k : ℕ) (Rs : List RTok), (([1] : List (Fin 2)) ^ k) +> encR Rs = encR (oneRuns k Rs)
  | 0, Rs => by simp [oneRuns]
  | k + 1, Rs => by
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc, one_pow_encR k Rs]
    rfl

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List Bool, evalSegmentedHalf [.finWord (Ls.map lWord)] = encL Ls
  | [] => by simp [encL, evalSegmentedHalf, evalSegRegion]
  | b :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases b <;> rfl

theorem evalSegmentedHalf_rWord :
    ∀ Rs : List RTok, evalSegmentedHalf [.finWord (Rs.map rWord)] = encR Rs
  | [] => by simp [encR, evalSegmentedHalf, evalSegRegion]
  | r :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases r <;> rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encR (oneRuns s.2.1 s.2.2.2) := by
  rcases s with ⟨_, k, _, Rs⟩
  have h1 := evalSegmentedHalf_rWord Rs
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, one_pow_encR]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encL s.2.2.1 := by
  rcases s with ⟨_, _, Ls, _⟩
  exact evalSegmentedHalf_lWord Ls

theorem noFactor_00001_of_lAcc (Ls : List Bool) (q : ℕ) (hq : q < 385)
    (h : lAcc (lRun q Ls) = true) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (encL Ls) := by
  induction Ls generalizing q with
  | nil => exact WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | cons b0 rest ih =>
    cases b0 with
    | true =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _
        (ih (lStep1 q) (lState_props q hq).2.1 h) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | false =>
      have htail := ih (lStep0 q) (lState_props q hq).1 h
      rcases rest with _ | ⟨b1, rest1⟩
      · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 4 (by decide)
          (by rw [WordRunStack.nth_cons_succ]; simp [encL])
      · cases b1 with
        | true =>
          exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 1 (by decide)
            (by rw [WordRunStack.nth_cons_one]; simp [encL, WordRunStack.nth_cons_zero])
        | false =>
          rcases rest1 with _ | ⟨b2, rest2⟩
          · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 4 (by decide)
              (by rw [WordRunStack.nth_cons_succ]; simp only [encL]; rw [WordRunStack.nth_cons_succ]; simp)
          · cases b2 with
            | true =>
              exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 2 (by decide)
                (by rw [WordRunStack.nth_cons_succ]; simp only [encL]; rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
            | false =>
              rcases rest2 with _ | ⟨b3, rest3⟩
              · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 4 (by decide)
                  (by rw [WordRunStack.nth_cons_succ]; simp only [encL]; rw [WordRunStack.nth_cons_succ]; simp only [WordRunStack.nth_cons_succ]; simp)
              · cases b3 with
                | true =>
                  exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 3 (by decide)
                    (by rw [WordRunStack.nth_cons_succ]; simp only [encL]; rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
                | false =>
                  rcases rest3 with _ | ⟨b4, rest4⟩
                  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 4 (by decide)
                      (by rw [WordRunStack.nth_cons_succ]; simp only [encL]; rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one]; decide)
                  · cases b4 with
                    | false =>
                      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ htail 4 (by decide)
                        (by rw [WordRunStack.nth_cons_succ]; simp only [encL]; rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
                    | true =>
                      exfalso
                      have hdead := (lState_props q hq).2.2.2.1
                      have hr : lRun q (false :: false :: false :: false :: true :: rest4) =
                          lRun (lRun q [false, false, false, false, true]) rest4 := rfl
                      rw [hr, hdead, lRun_zero] at h
                      cases h

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsR]
      rcases s with ⟨m, k, Ls, Rs⟩
      cases m with
      | mF => exact noFactor_00001_of_lAcc Ls _ (rBounds_props _ (rState_lt _)).2.2.2.1 hv
      | mC => exact noFactor_00001_of_lAcc Ls _ (rBounds_props _ (rState_lt _)).2.2.2.2 hv.2)

theorem noFactor_0001_encR :
    ∀ Rs : List RTok, WordRunStack.NoFactor [0, 0, 0, 1] (encR Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | .tA :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ (noFactor_0001_encR rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .tB :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ (noFactor_0001_encR rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .tC :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ (noFactor_0001_encR rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h2 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h2 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_encR (oneRuns s.2.1 s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete mirrored machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encR (oneRuns s.2.1 s.2.2.2)
  let Rb := encL s.2.2.1
  match s.1 with
  | .mF => Lb <{{(5 : Fin 6)}} Rb
  | .mC => Lb {{(2 : Fin 6)}}> Rb

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mF =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mC =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

/-- Initial segmented state reached at step `24` from the blank tape. -/
def s₀ : SegState := (.mF, 4, [true], [.tC, .tA, .tB])

theorem valid_s₀ : ValidSeg s₀ := rfl

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, oneRuns, encL, encR]
  execute

-- Atomic multi-step machine rules (14 rules, 1..5 raw steps each, independent of `Lb` / `Rb`)

theorem raw_B_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Rb) <{{(5 : Fin 6)}} Lb) [target_tm]⊢⁺
      (Rb <{{(5 : Fin 6)}} ((1 : Fin 2) >> Lb)) := by
  execute

theorem raw_B_0_00 (Lb Rb : zB) :
    (((0 : Fin 2) >> ((0 : Fin 2) >> Rb)) <{{(5 : Fin 6)}} ((0 : Fin 2) >> Lb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_B_1_00 (Lb Rb : zB) :
    (((0 : Fin 2) >> ((0 : Fin 2) >> Rb)) <{{(5 : Fin 6)}} ((1 : Fin 2) >> Lb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_B_010 (Lb Rb : zB) :
    (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> Rb))) <{{(5 : Fin 6)}} Lb) [target_tm]⊢⁺
      (Rb <{{(5 : Fin 6)}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> Lb)))) := by
  execute

theorem raw_B_011 (Lb Rb : zB) :
    (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Rb))) <{{(5 : Fin 6)}} Lb) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_C_000 (Lb Rb : zB) :
    (Rb {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> Lb)))) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((1 : Fin 2) >> Rb)) <{{(5 : Fin 6)}} ((1 : Fin 2) >> Lb)) := by
  execute

theorem raw_C_00100 (Lb Rb : zB) :
    (Rb {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> Lb)))))) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Rb))))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_C_00101 (Lb Rb : zB) :
    (Rb {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> Lb)))))) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Rb))))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_C_0011_halt (Lb Rb : zB) :
    (Rb {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))))) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Rb))) {{(0 : Fin 6)}}> ((1 : Fin 2) >> Lb)) := by
  execute

theorem raw_C_010 (Lb Rb : zB) :
    (Rb {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> Lb)))) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_C_011 (Lb Rb : zB) :
    (Rb {{(2 : Fin 6)}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb)))) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_C_1_0 (Lb Rb : zB) :
    (((0 : Fin 2) >> Rb) {{(2 : Fin 6)}}> ((1 : Fin 2) >> Lb)) [target_tm]⊢⁺
      (Rb <{{(5 : Fin 6)}} ((1 : Fin 2) >> ((0 : Fin 2) >> Lb))) := by
  execute

theorem raw_C_10_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Rb) {{(2 : Fin 6)}}> ((1 : Fin 2) >> ((0 : Fin 2) >> Lb))) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

theorem raw_C_11_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Rb) {{(2 : Fin 6)}}> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) [target_tm]⊢⁺
      (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> Rb))) {{(2 : Fin 6)}}> Lb) := by
  execute

/-- `Nat`-inductive sweep absorbing `.reg [1] k` onto the bit stack in sweep mode. -/
theorem reach_B_ones (k : ℕ) (Ls : List Bool) (Rs : List RTok)
    (h : lAcc (lRun (rStartB (rState (oneRuns k Rs))) Ls) = true) :
    lAcc (lRun (rStartB (rState Rs)) (oneRunsL k Ls)) = true ∧
      ((evalCfg (.mF, k, Ls, Rs)) [target_tm]⊢* evalCfg (.mF, 0, oneRunsL k Ls, Rs)) := by
  induction k generalizing Ls with
  | zero => exact ⟨h, stepStar_refl target_tm _⟩
  | succ k ih =>
    have hsub := (rCheckB_props (rState (oneRuns k Rs)) (rState_lt _)).1
    have hnext : lAcc (lRun (rStartB (rState (oneRuns k Rs))) (true :: Ls)) = true :=
      lAcc_of_sub _ _ Ls (rStartB_lt (.tA :: oneRuns k Rs)) hsub h
    rcases ih (true :: Ls) hnext with ⟨hacc', hstar⟩
    refine ⟨hacc', stepStar_trans (stepPlus_stepStar ?_) hstar⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_B_1 (encL Ls) (encR (oneRuns k Rs))

/-- Inductive sweep over `Rs : List RTok` (consuming leading `.tA = [1]` tokens onto the bit stack). -/
def stepBLoop (Ls : List Bool) : List RTok → SegState
  | [] => match Ls with | true :: l => (.mC, 0, l, [.tA, .tB]) | _ => (.mC, 0, Ls.tail, [.tC])
  | .tA :: Rs' => stepBLoop (true :: Ls) Rs'
  | [.tB] => (.mF, 0, true :: false :: true :: Ls, [])
  | .tB :: .tB :: Rs' => (.mF, 1, true :: false :: true :: Ls, Rs')
  | .tB :: .tC :: Rs' => (.mF, 0, true :: false :: true :: Ls, .tB :: Rs')
  | [.tB, .tA] => (.mC, 0, Ls, [.tA, .tA])
  | .tB :: .tA :: .tA :: Rs' => (.mC, 0, Ls, .tA :: .tA :: .tB :: Rs')
  | .tB :: .tA :: .tB :: Rs' => (.mC, 0, Ls, .tA :: .tA :: .tC :: Rs')
  | .tB :: .tA :: .tC :: _ => (.mC, 0, [], [])
  | .tC :: Rs' => match Ls with | true :: l => (.mC, 0, l, .tA :: .tB :: .tA :: Rs') | _ => (.mC, 0, Ls.tail, .tC :: .tA :: Rs')

theorem reach_B_sweep (Rs : List RTok) (Ls : List Bool)
    (h : lAcc (lRun (rStartB (rState Rs)) Ls) = true) :
    ValidSeg (stepBLoop Ls Rs) ∧
      ((evalCfg (.mF, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBLoop Ls Rs)) := by
  induction Rs generalizing Ls with
  | nil =>
    have hlt := (rBounds_props 0 (rState_lt [])).2.2.2.1
    rcases Ls with _ | ⟨b, l⟩
    · have h0 : lAcc (lStep0 (rStartB 0)) = true := (lState_props _ hlt).2.2.1 h
      refine ⟨⟨rfl, lAcc_of_sub _ _ [] (lState_props _ hlt).1 rExact_ok.1 h0⟩, ?_⟩
      dsimp only [stepBLoop, List.tail, evalCfg, oneRuns, encL, encR]
      simpa only [zero_cons_default] using raw_B_0_00 default default
    · cases b with
      | false =>
        refine ⟨⟨rfl, lAcc_of_sub _ _ l (lState_props _ hlt).1 rExact_ok.1 h⟩, ?_⟩
        dsimp only [stepBLoop, List.tail, evalCfg, oneRuns, encL, encR]
        simpa only [zero_cons_default] using raw_B_0_00 (encL l) default
      | true =>
        refine ⟨⟨rfl, lAcc_of_sub _ _ l (lState_props _ hlt).2.1 rExact_ok.2.1 h⟩, ?_⟩
        dsimp only [stepBLoop, List.tail, evalCfg, oneRuns, encL, encR]
        simpa only [zero_cons_default] using raw_B_1_00 (encL l) default
  | cons t0 Rs1 ih =>
    cases t0 with
    | tA =>
      have hsub := (rCheckB_props (rState Rs1) (rState_lt Rs1)).1
      have hnext : lAcc (lRun (rStartB (rState Rs1)) (true :: Ls)) = true :=
        lAcc_of_sub _ _ Ls (rStartB_lt (.tA :: Rs1)) hsub h
      rcases ih (true :: Ls) hnext with ⟨hv', hstep'⟩
      refine ⟨hv', stepPlus_trans ?_ hstep'⟩
      dsimp only [evalCfg, oneRuns, encL, encR]
      exact raw_B_1 (encL Ls) (encR Rs1)
    | tB =>
      rcases Rs1 with _ | ⟨t1, Rs2⟩
      · refine ⟨lAcc_of_sub _ _ Ls (rStartB_lt [.tB]) rExact_ok.2.2.1 h, ?_⟩
        dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
        simpa only [zero_cons_default] using raw_B_010 (encL Ls) default
      · cases t1 with
        | tB =>
          have hsub := (rCheckB_props (rState Rs2) (rState_lt Rs2)).2.2.2.1
          refine ⟨lAcc_of_sub _ _ Ls (rStartB_lt (.tB :: .tB :: Rs2)) hsub h, ?_⟩
          dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
          exact raw_B_010 (encL Ls) ((1 : Fin 2) >> encR Rs2)
        | tC =>
          have hsub := (rCheckB_props (rState Rs2) (rState_lt Rs2)).2.2.2.2.1
          refine ⟨lAcc_of_sub _ _ Ls (rStartB_lt (.tB :: .tC :: Rs2)) hsub h, ?_⟩
          dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
          exact raw_B_010 (encL Ls) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rs2)
        | tA =>
          rcases Rs2 with _ | ⟨t2, Rs3⟩
          · refine ⟨⟨rfl, lAcc_of_sub _ _ Ls (rStartB_lt [.tB, .tA]) rExact_ok.2.2.2.1 h⟩, ?_⟩
            dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
            simpa only [zero_cons_default] using raw_B_011 (encL Ls) default
          · cases t2 with
            | tA =>
              have hsub := (rCheckB_props (rState Rs3) (rState_lt Rs3)).2.2.2.2.2.1
              refine ⟨⟨rfl, lAcc_of_sub _ _ Ls (rStartB_lt (.tB :: .tA :: .tA :: Rs3)) hsub h⟩, ?_⟩
              dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
              exact raw_B_011 (encL Ls) ((1 : Fin 2) >> encR Rs3)
            | tB =>
              have hsub := (rCheckB_props (rState Rs3) (rState_lt Rs3)).2.2.2.2.2.2.1
              refine ⟨⟨rfl, lAcc_of_sub _ _ Ls (rStartB_lt (.tB :: .tA :: .tB :: Rs3)) hsub h⟩, ?_⟩
              dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
              exact raw_B_011 (encL Ls) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rs3)
            | tC =>
              exfalso
              have hdead := (rCheckB_props (rState Rs3) (rState_lt Rs3)).2.2.2.2.2.2.2
              dsimp only [rState] at h
              rw [hdead, lRun_zero] at h
              cases h
    | tC =>
      have hlt := (rBounds_props _ (rState_lt (.tC :: Rs1))).2.2.2.1
      rcases Ls with _ | ⟨b, l⟩
      · have h0 : lAcc (lStep0 (rStartB (rState (.tC :: Rs1)))) = true := (lState_props _ hlt).2.2.1 h
        have hsub := (rCheckB_props (rState Rs1) (rState_lt Rs1)).2.1
        refine ⟨⟨rfl, lAcc_of_sub _ _ [] (lState_props _ hlt).1 hsub h0⟩, ?_⟩
        dsimp only [stepBLoop, List.tail, evalCfg, oneRuns, encL, encR]
        simpa only [zero_cons_default] using raw_B_0_00 default ((1 : Fin 2) >> encR Rs1)
      · cases b with
        | false =>
          have hsub := (rCheckB_props (rState Rs1) (rState_lt Rs1)).2.1
          refine ⟨⟨rfl, lAcc_of_sub _ _ l (lState_props _ hlt).1 hsub h⟩, ?_⟩
          dsimp only [stepBLoop, List.tail, evalCfg, oneRuns, encL, encR]
          exact raw_B_0_00 (encL l) ((1 : Fin 2) >> encR Rs1)
        | true =>
          have hsub := (rCheckB_props (rState Rs1) (rState_lt Rs1)).2.2.1
          refine ⟨⟨rfl, lAcc_of_sub _ _ l (lState_props _ hlt).2.1 hsub h⟩, ?_⟩
          dsimp only [stepBLoop, evalCfg, oneRuns, encL, encR]
          exact raw_B_1_00 (encL l) ((1 : Fin 2) >> encR Rs1)

theorem step_B_sound (k : ℕ) (Ls : List Bool) (Rs : List RTok) (hv : ValidSeg (.mF, k, Ls, Rs)) :
    ValidSeg (stepBLoop (oneRunsL k Ls) Rs) ∧
      ((evalCfg (.mF, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBLoop (oneRunsL k Ls) Rs)) := by
  rcases reach_B_ones k Ls Rs hv with ⟨hacc, hstar⟩
  rcases reach_B_sweep Rs (oneRunsL k Ls) hacc with ⟨hv', hplus⟩
  exact ⟨hv', stepStar_stepPlus_stepPlus hstar hplus⟩

/-- Sub-dispatch for return mode with bit prefix `[1, 0]` and token prefix `[1]`. -/
def stepC_10_A (l2 : List Bool) : List RTok → Option SegState
  | [] => some (.mC, 0, l2, [.tB])
  | .tA :: r' => some (.mC, 0, l2, .tB :: .tB :: r')
  | .tB :: r' => some (.mC, 0, l2, .tB :: .tC :: r')
  | .tC :: _ => some (.mC, 0, [], [])

/-- Macro-step from return mode (`none` iff `Ls` starts with `[0, 0, 1, 1]`, halting in 3+1 raw steps). -/
def stepC (Ls : List Bool) (Rs : List RTok) : Option SegState :=
  match Ls with
  | [] | [false] | [false, false] => some (.mF, 2, [true], Rs)
  | false :: false :: false :: l => some (.mF, 2, true :: l, Rs)
  | [false, false, true] | [false, false, true, false] => some (.mC, 0, [], .tB :: .tB :: .tA :: Rs)
  | false :: false :: true :: false :: false :: l => some (.mC, 0, l, .tB :: .tB :: .tA :: Rs)
  | false :: false :: true :: false :: true :: l => some (.mC, 0, l, .tA :: .tA :: .tB :: .tA :: Rs)
  | false :: false :: true :: true :: _ => none
  | [false, true] => some (.mC, 0, [], .tC :: Rs)
  | false :: true :: false :: l => some (.mC, 0, l, .tC :: Rs)
  | false :: true :: true :: l => some (.mC, 0, l, .tA :: .tB :: Rs)
  | true :: l =>
    match Rs with
    | [] => some (.mF, 0, true :: false :: l, [])
    | .tB :: r => some (.mF, 1, true :: false :: l, r)
    | .tC :: r => some (.mF, 0, true :: false :: l, .tB :: r)
    | .tA :: r =>
      match l with
      | [] => stepC_10_A [] r
      | false :: l2 => stepC_10_A l2 r
      | true :: l2 =>
        match r with
        | [] => some (.mC, 0, l2, [.tA, .tA])
        | .tA :: r' => some (.mC, 0, l2, .tA :: .tA :: .tB :: r')
        | .tB :: r' => some (.mC, 0, l2, .tA :: .tA :: .tC :: r')
        | .tC :: _ => some (.mC, 0, [], [])

theorem step_C_000_aux (l : List Bool) (Rs : List RTok)
    (ha : lAcc (lRun (lRun (rStartC (rState Rs)) [false, false, false]) l) = true) :
    ValidSeg (.mF, 2, true :: l, Rs) ∧
      ((encR Rs {{(2 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encL l)) [target_tm]⊢⁺ evalCfg (.mF, 2, true :: l, Rs)) := by
  have hsub := (rCheckC0_props (rState Rs) (rState_lt Rs)).1
  have hlt := lRun_lt (rStartC (rState Rs)) [false, false, false] (rBounds_props _ (rState_lt _)).2.2.2.2
  refine ⟨lAcc_of_sub _ _ l hlt hsub ha, ?_⟩
  dsimp only [evalCfg, oneRuns, encL, encR]
  exact raw_C_000 (encL l) (encR Rs)

theorem step_C_00100_aux (l : List Bool) (Rs : List RTok)
    (ha : lAcc (lRun (lRun (rStartC (rState Rs)) [false, false, true, false, false]) l) = true) :
    ValidSeg (.mC, 0, l, .tB :: .tB :: .tA :: Rs) ∧
      ((encR Rs {{(2 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encL l)) [target_tm]⊢⁺ evalCfg (.mC, 0, l, .tB :: .tB :: .tA :: Rs)) := by
  have hsub := (rCheckC0_props (rState Rs) (rState_lt Rs)).2.1
  have hlt := lRun_lt (rStartC (rState Rs)) [false, false, true, false, false] (rBounds_props _ (rState_lt _)).2.2.2.2
  refine ⟨⟨rfl, lAcc_of_sub _ _ l hlt hsub ha⟩, ?_⟩
  dsimp only [evalCfg, oneRuns, encL, encR]
  exact raw_C_00100 (encL l) (encR Rs)

theorem step_C_10_A_aux (l2 : List Bool) (r : List RTok) (s' : SegState)
    (ha : lAcc (lRun (lRun (rStartC (rState (.tA :: r))) [true, false]) l2) = true)
    (h : stepC_10_A l2 r = some s') :
    ValidSeg s' ∧ ((encR (.tA :: r) {{(2 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> encL l2)) [target_tm]⊢⁺ evalCfg s') := by
  rcases r with _ | ⟨t1, r'⟩
  · simp only [stepC_10_A, Option.some.injEq] at h; subst h
    have hlt := lRun_lt (rStartC (rState [.tA])) [true, false] (rBounds_props _ (rState_lt _)).2.2.2.2
    refine ⟨⟨rfl, lAcc_of_sub _ _ l2 hlt rExact_ok.2.2.2.2.2.1 ha⟩, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    simpa only [zero_cons_default] using raw_C_10_1 (encL l2) default
  · cases t1 with
    | tA =>
      simp only [stepC_10_A, Option.some.injEq] at h; subst h
      have hsub := (rCheckC1_props (rState r') (rState_lt r')).2.2.1
      have hlt := lRun_lt (rStartC (rState (.tA :: .tA :: r'))) [true, false] (rBounds_props _ (rState_lt _)).2.2.2.2
      refine ⟨⟨rfl, lAcc_of_sub _ _ l2 hlt hsub ha⟩, ?_⟩
      dsimp only [evalCfg, oneRuns, encL, encR]
      exact raw_C_10_1 (encL l2) ((1 : Fin 2) >> encR r')
    | tB =>
      simp only [stepC_10_A, Option.some.injEq] at h; subst h
      have hsub := (rCheckC1_props (rState r') (rState_lt r')).2.2.2.1
      have hlt := lRun_lt (rStartC (rState (.tA :: .tB :: r'))) [true, false] (rBounds_props _ (rState_lt _)).2.2.2.2
      refine ⟨⟨rfl, lAcc_of_sub _ _ l2 hlt hsub ha⟩, ?_⟩
      dsimp only [evalCfg, oneRuns, encL, encR]
      exact raw_C_10_1 (encL l2) ((0 : Fin 2) >> (1 : Fin 2) >> encR r')
    | tC =>
      exfalso
      have hdead := (rCheckC1_props (rState r') (rState_lt r')).2.2.2.2.1
      dsimp only [rState] at ha
      rw [hdead, lRun_zero] at ha
      cases ha

theorem step_C_sound (k : ℕ) (Ls : List Bool) (Rs : List RTok) (s' : SegState)
    (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨rfl, ha⟩
  have hlt0 : rStartC (rState Rs) < 385 := (rBounds_props _ (rState_lt _)).2.2.2.2
  rcases Ls with _ | ⟨b0, Ls1⟩
  · simp only [stepC, Option.some.injEq] at h; subst h
    have h1 := (lState_props _ hlt0).2.2.1 ha
    have h2 := (lState_props _ (lState_props _ hlt0).1).2.2.1 h1
    have h3 := (lState_props _ (lState_props _ (lState_props _ hlt0).1).1).2.2.1 h2
    rcases step_C_000_aux [] Rs h3 with ⟨hv', hst⟩
    refine ⟨hv', ?_⟩
    dsimp only [evalCfg, oneRuns, encL] at hst ⊢
    simpa only [zero_cons_default] using hst
  · cases b0 with
    | true =>
      rcases Rs with _ | ⟨t0, r⟩
      · simp only [stepC, Option.some.injEq] at h; subst h
        refine ⟨lAcc_of_sub _ _ Ls1 (lState_props _ hlt0).2.1 rExact_ok.2.2.2.2.1 ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]
        simpa only [zero_cons_default] using raw_C_1_0 (encL Ls1) default
      · cases t0 with
        | tB =>
          simp only [stepC, Option.some.injEq] at h; subst h
          have hsub := (rCheckC1_props (rState r) (rState_lt r)).1
          refine ⟨lAcc_of_sub _ _ Ls1 (lState_props _ hlt0).2.1 hsub ha, ?_⟩
          dsimp only [evalCfg, oneRuns, encL, encR]
          exact raw_C_1_0 (encL Ls1) ((1 : Fin 2) >> encR r)
        | tC =>
          simp only [stepC, Option.some.injEq] at h; subst h
          have hsub := (rCheckC1_props (rState r) (rState_lt r)).2.1
          refine ⟨lAcc_of_sub _ _ Ls1 (lState_props _ hlt0).2.1 hsub ha, ?_⟩
          dsimp only [evalCfg, oneRuns, encL, encR]
          exact raw_C_1_0 (encL Ls1) ((0 : Fin 2) >> (1 : Fin 2) >> encR r)
        | tA =>
          rcases Ls1 with _ | ⟨b1, Ls2⟩
          · dsimp only [stepC] at h
            have ha0 : lAcc (lRun (lRun (rStartC (rState (.tA :: r))) [true, false]) []) = true :=
              (lState_props _ (lState_props _ hlt0).2.1).2.2.1 ha
            rcases step_C_10_A_aux [] r s' ha0 h with ⟨hv', hst⟩
            refine ⟨hv', ?_⟩
            dsimp only [evalCfg, oneRuns, encL] at hst ⊢
            simpa only [zero_cons_default] using hst
          · cases b1 with
            | false =>
              dsimp only [stepC] at h
              exact step_C_10_A_aux Ls2 r s' ha h
            | true =>
              rcases r with _ | ⟨t1, r'⟩
              · simp only [stepC, Option.some.injEq] at h; subst h
                have hlt2 := lRun_lt (rStartC (rState [.tA])) [true, true] hlt0
                refine ⟨⟨rfl, lAcc_of_sub _ _ Ls2 hlt2 rExact_ok.2.2.2.2.2.2 ha⟩, ?_⟩
                dsimp only [evalCfg, oneRuns, encL, encR]
                simpa only [zero_cons_default] using raw_C_11_1 (encL Ls2) default
              · cases t1 with
                | tA =>
                  simp only [stepC, Option.some.injEq] at h; subst h
                  have hsub := (rCheckC1_props (rState r') (rState_lt r')).2.2.2.2.2.1
                  have hlt2 := lRun_lt (rStartC (rState (.tA :: .tA :: r'))) [true, true] hlt0
                  refine ⟨⟨rfl, lAcc_of_sub _ _ Ls2 hlt2 hsub ha⟩, ?_⟩
                  dsimp only [evalCfg, oneRuns, encL, encR]
                  exact raw_C_11_1 (encL Ls2) ((1 : Fin 2) >> encR r')
                | tB =>
                  simp only [stepC, Option.some.injEq] at h; subst h
                  have hsub := (rCheckC1_props (rState r') (rState_lt r')).2.2.2.2.2.2.1
                  have hlt2 := lRun_lt (rStartC (rState (.tA :: .tB :: r'))) [true, true] hlt0
                  refine ⟨⟨rfl, lAcc_of_sub _ _ Ls2 hlt2 hsub ha⟩, ?_⟩
                  dsimp only [evalCfg, oneRuns, encL, encR]
                  exact raw_C_11_1 (encL Ls2) ((0 : Fin 2) >> (1 : Fin 2) >> encR r')
                | tC =>
                  exfalso
                  have hdead := (rCheckC1_props (rState r') (rState_lt r')).2.2.2.2.2.2.2
                  have hr : lRun (rStartC (rState (.tA :: .tC :: r'))) (true :: true :: Ls2) =
                      lRun (lRun (rStartC (rState (.tA :: .tC :: r'))) [true, true]) Ls2 := rfl
                  rw [hr] at ha
                  dsimp only [rState] at ha
                  rw [hdead, lRun_zero] at ha
                  cases ha
    | false =>
      rcases Ls1 with _ | ⟨b1, Ls2⟩
      · simp only [stepC, Option.some.injEq] at h; subst h
        have h2 := (lState_props _ (lState_props _ hlt0).1).2.2.1 ha
        have h3 := (lState_props _ (lState_props _ (lState_props _ hlt0).1).1).2.2.1 h2
        rcases step_C_000_aux [] Rs h3 with ⟨hv', hst⟩
        refine ⟨hv', ?_⟩
        dsimp only [evalCfg, oneRuns, encL] at hst ⊢
        simpa only [zero_cons_default] using hst
      · cases b1 with
        | false =>
          rcases Ls2 with _ | ⟨b2, Ls3⟩
          · simp only [stepC, Option.some.injEq] at h; subst h
            have h3 := (lState_props _ (lState_props _ (lState_props _ hlt0).1).1).2.2.1 ha
            rcases step_C_000_aux [] Rs h3 with ⟨hv', hst⟩
            refine ⟨hv', ?_⟩
            dsimp only [evalCfg, oneRuns, encL] at hst ⊢
            simpa only [zero_cons_default] using hst
          · cases b2 with
            | false =>
              simp only [stepC, Option.some.injEq] at h; subst h
              exact step_C_000_aux Ls3 Rs ha
            | true =>
              rcases Ls3 with _ | ⟨b3, Ls4⟩
              · simp only [stepC, Option.some.injEq] at h; subst h
                have hlt3 := lRun_lt (rStartC (rState Rs)) [false, false, true] hlt0
                have h4 := (lState_props _ hlt3).2.2.1 ha
                have h5 := (lState_props _ (lState_props _ hlt3).1).2.2.1 h4
                rcases step_C_00100_aux [] Rs h5 with ⟨hv', hst⟩
                refine ⟨hv', ?_⟩
                dsimp only [evalCfg, oneRuns, encL] at hst ⊢
                simpa only [zero_cons_default] using hst
              · cases b3 with
                | true => simp [stepC] at h
                | false =>
                  rcases Ls4 with _ | ⟨b4, Ls5⟩
                  · simp only [stepC, Option.some.injEq] at h; subst h
                    have hlt4 := lRun_lt (rStartC (rState Rs)) [false, false, true, false] hlt0
                    have h5 := (lState_props _ hlt4).2.2.1 ha
                    rcases step_C_00100_aux [] Rs h5 with ⟨hv', hst⟩
                    refine ⟨hv', ?_⟩
                    dsimp only [evalCfg, oneRuns, encL] at hst ⊢
                    simpa only [zero_cons_default] using hst
                  · cases b4 with
                    | false =>
                      simp only [stepC, Option.some.injEq] at h; subst h
                      exact step_C_00100_aux Ls5 Rs ha
                    | true =>
                      simp only [stepC, Option.some.injEq] at h; subst h
                      have hsub := (rCheckC0_props (rState Rs) (rState_lt Rs)).2.2.1
                      have hlt5 := lRun_lt (rStartC (rState Rs)) [false, false, true, false, true] hlt0
                      refine ⟨⟨rfl, lAcc_of_sub _ _ Ls5 hlt5 hsub ha⟩, ?_⟩
                      dsimp only [evalCfg, oneRuns, encL, encR]
                      exact raw_C_00101 (encL Ls5) (encR Rs)
        | true =>
          rcases Ls2 with _ | ⟨b2, Ls3⟩
          · simp only [stepC, Option.some.injEq] at h; subst h
            have hlt2 := lRun_lt (rStartC (rState Rs)) [false, true] hlt0
            have h3 := (lState_props _ hlt2).2.2.1 ha
            have hsub := (rCheckC0_props (rState Rs) (rState_lt Rs)).2.2.2.1
            refine ⟨⟨rfl, lAcc_of_sub _ _ [] (lState_props _ hlt2).1 hsub h3⟩, ?_⟩
            dsimp only [evalCfg, oneRuns, encL, encR]
            simpa only [zero_cons_default] using raw_C_010 default (encR Rs)
          · cases b2 with
            | false =>
              simp only [stepC, Option.some.injEq] at h; subst h
              have hsub := (rCheckC0_props (rState Rs) (rState_lt Rs)).2.2.2.1
              have hlt3 := lRun_lt (rStartC (rState Rs)) [false, true, false] hlt0
              refine ⟨⟨rfl, lAcc_of_sub _ _ Ls3 hlt3 hsub ha⟩, ?_⟩
              dsimp only [evalCfg, oneRuns, encL, encR]
              exact raw_C_010 (encL Ls3) (encR Rs)
            | true =>
              simp only [stepC, Option.some.injEq] at h; subst h
              have hsub := (rCheckC0_props (rState Rs) (rState_lt Rs)).2.2.2.2
              have hlt3 := lRun_lt (rStartC (rState Rs)) [false, true, true] hlt0
              refine ⟨⟨rfl, lAcc_of_sub _ _ Ls3 hlt3 hsub ha⟩, ?_⟩
              dsimp only [evalCfg, oneRuns, encL, encR]
              exact raw_C_011 (encL Ls3) (encR Rs)

theorem step_C_halts (k : ℕ) (Ls : List Bool) (Rs : List RTok)
    (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨rfl, _⟩
  match Ls with
  | [] | [false] | [false, false] | false :: false :: false :: _
  | [false, false, true] | [false, false, true, false]
  | false :: false :: true :: false :: false :: _
  | false :: false :: true :: false :: true :: _
  | [false, true] | false :: true :: false :: _ | false :: true :: true :: _ =>
    simp [stepC] at h
  | true :: l =>
    cases Rs with
    | nil => simp [stepC] at h
    | cons t0 r =>
      cases t0 with
      | tB | tC => simp [stepC] at h
      | tA =>
        cases l with
        | nil =>
          rcases r with _ | ⟨t1, _⟩
          · simp [stepC, stepC_10_A] at h
          · cases t1 <;> simp [stepC, stepC_10_A] at h
        | cons b1 l2 =>
          cases b1 with
          | false =>
            rcases r with _ | ⟨t1, _⟩
            · simp [stepC, stepC_10_A] at h
            · cases t1 <;> simp [stepC, stepC_10_A] at h
          | true =>
            cases r with
            | nil => simp [stepC] at h
            | cons t1 _ => cases t1 <;> simp [stepC] at h
  | false :: false :: true :: true :: Ls4 =>
    refine ⟨(((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encR Rs) {{(0 : Fin 6)}}> ((1 : Fin 2) >> encL Ls4)), ?_, ?_⟩
    · dsimp only [evalCfg, oneRuns, encL]
      exact raw_C_0011_halt (encL Ls4) (encR Rs)
    · simp [step, target_tm]

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mF => some (stepBLoop (oneRunsL s.2.1 s.2.2.1) s.2.2.2)
  | .mC => stepC s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mF =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_B_sound k Ls Rs hv
  | mC => exact step_C_sound k Ls Rs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, k, Ls, Rs⟩
    cases m with
    | mF => simp [stepMacro] at hsm
    | mC =>
      rcases step_C_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mF, .mC], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF
