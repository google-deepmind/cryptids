/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
public import Cryptids.Chess.LegacyMachine

/-! Translate the upstream tape representation to the one used by the chess proofs. -/

@[expose] public section
namespace ChessTM

open StateTransition

variable {states : Nat}

/-- Reuse exactly the same transition function in the upstream machine model. -/
def Machine.toUpstream (M : Machine states 2) : ConjectureMachines.Machine states 2 :=
  ⟨M.transition⟩

private def toLegacyCfg (c : ConjectureMachines.Cfg states 2) : Cfg states 2 :=
  ⟨c.state, c.tape.toTuring⟩

private theorem step_toLegacy (M : Machine states 2) (c : ConjectureMachines.Cfg states 2) :
    (ConjectureMachines.step M.toUpstream c).map toLegacyCfg = step M (toLegacyCfg c) := by
  obtain ⟨q, T⟩ := c
  simp only [ConjectureMachines.step, Machine.toUpstream, step, toLegacyCfg, Option.map_map,
    ConjectureMachines.Tape.toTuring]
  rcases M.transition q T.head with _ | ⟨a, d, q'⟩
  · rfl
  · cases d <;>
      simp [toLegacyCfg, ConjectureMachines.Tape.move, ConjectureMachines.Tape.write,
        Turing.Tape.move, Turing.Tape.write, ConjectureMachines.Tape.toTuring]

/-- Every upstream step matches one legacy step, including the missing transition at halt. -/
theorem Machine.halts_toUpstream [NeZero states] (M : Machine states 2) :
    ConjectureMachines.Halts M.toUpstream ↔ ChessTM.Halts M := by
  have sim : Respects (ConjectureMachines.step M.toUpstream) (step M)
      (fun upstream legacy ↦ toLegacyCfg upstream = legacy) := by
    intro upstream legacy h
    subst legacy
    have he := step_toLegacy M upstream
    cases hstep : ConjectureMachines.step M.toUpstream upstream with
    | none => simpa [hstep] using he.symm
    | some next =>
      refine ⟨toLegacyCfg next, rfl, .single ?_⟩
      simpa [hstep, Option.mem_def] using he.symm
  exact (tr_eval_dom sim (show toLegacyCfg ConjectureMachines.init = init from rfl)).symm

end ChessTM
