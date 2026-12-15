/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.Boot

/-!
# Busy Beaver Machine `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` — `is_does_not_halt`
(`IsNotHalt target_tm`)

This file defines `target_tm` for `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---`. Do not modify the trusted
definitions section or the goal theorem signature.

`ThirtySix` is the zipper model of this machine (`Core.lean`). `commute` shows that one zipper step
is exactly one `BusyBeaver.step target_tm` under the tape encoding `embed`, and `embed_blank`
identifies the zipper's blank configuration with `init []`. Since every finite zipper run from blank
is defined (`ThirtySix.total_run`), `target_tm` never halts.
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 1 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 4 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 1, 3 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

namespace ThirtySix

open D

/-- Tape symbol of a zipper letter. -/
private def sym : D → Fin 5
  | z => 0
  | u => 1
  | d => 2
  | t => 3
  | f => 4

/-- A nearest-first zipper stack as a blank-padded half tape. -/
private def enc (w : List D) : ListBlank (Fin 5) := (w.map sym) +> default

/-- The machine configuration represented by a zipper configuration. -/
private def embed : C → Cfg (Fin 5) (Fin 2)
  | ⟨.ar, l, r⟩ => Cfg.headRight 0 (enc l) (enc r)
  | ⟨.br, l, r⟩ => Cfg.headRight 1 (enc l) (enc r)
  | ⟨.al, l, r⟩ => Cfg.headLeft 0 (enc l) (enc r)
  | ⟨.bl, l, r⟩ => Cfg.headLeft 1 (enc l) (enc r)

private theorem embed_blank : embed blank = init [] := rfl

private theorem enc_put0 (r : List D) : enc (put0 r) = ListBlank.cons 0 (enc r) := by
  cases r with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons => rfl

/-- One zipper step is one machine step. -/
private theorem commute (c : C) :
    BusyBeaver.step target_tm (embed c) = (ThirtySix.step c).map embed := by
  rcases c with ⟨m, l, r⟩
  cases m with
  | ar =>
    cases r with
    | nil => rfl
    | cons x xs =>
      simp only [embed, Cfg.headRight, enc, List.map_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]
      cases x <;> rfl
  | br =>
    cases r with
    | nil =>
      change _ = some (Cfg.headLeft 0 (enc l) (enc (put0 [])))
      rw [enc_put0]; rfl
    | cons x xs =>
      simp only [embed, Cfg.headRight, enc, List.map_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]
      cases x with
      | z =>
        change _ = some (Cfg.headLeft 0 (enc l) (enc (put0 xs)))
        rw [enc_put0]; rfl
      | _ => rfl
  | al =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [embed, Cfg.headLeft, enc, List.map_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]
      cases x <;> rfl
  | bl =>
    cases l with
    | nil =>
      change _ = some (Cfg.headLeft 0 (enc []) (enc (put0 r)))
      rw [enc_put0]; rfl
    | cons x xs =>
      simp only [embed, Cfg.headLeft, enc, List.map_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]
      cases x with
      | z =>
        change _ = some (Cfg.headLeft 0 (enc xs) (enc (put0 r)))
        rw [enc_put0]; rfl
      | _ => rfl

/-- Finite zipper runs and machine runs agree step for step. -/
private theorem runs (x : C) (n : Nat) :
    multiStep target_tm (embed x) n = (ThirtySix.run x n).map embed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [multiStep_succ', ih, ThirtySix.run]
    cases ThirtySix.run x n with
    | none => rfl
    | some c => exact commute c

end ThirtySix

/-- `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` does not halt from the blank tape. -/
theorem is_does_not_halt : IsNotHalt target_tm := by
  rintro c ⟨n, hn⟩
  obtain ⟨y, hy⟩ := ThirtySix.total_run (n + 1)
  have h := ThirtySix.runs ThirtySix.blank (n + 1)
  rw [ThirtySix.embed_blank, multiStep_succ', hn, hy] at h
  change BusyBeaver.step target_tm c = some (ThirtySix.embed y) at h
  rw [h]; rfl

end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH
