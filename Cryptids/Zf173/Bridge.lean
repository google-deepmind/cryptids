/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Cryptids.Zf173.Core.VMCorrectness

/-!
# Zero-Axiom State Comparison & Constructive TM Bridge (`Cryptids.Zf173.Bridge`)

1. Proves `ConjectureMachines.Zf173.candidate_fewer_states_bridge` (`173 < 380`) and
   `ConjectureMachines.Zf173.candidate_fewer_states_192_bridge` (`173 < 192`) with **zero axioms
   (`[]`)**.
2. Proves constructively (`["propext", "Quot.sound"]`, zero `Classical.choice`) that
   `ConjectureMachines.BundledMachine.Halts ConjectureMachines.Zf173.candidate` is equivalent to
   `ZfcIndependentTm.recordMachine.Halts` and to
   `ZfcIndependentTm.VMCorrectness.RMHalts recordLogicalProg recordCanonicalState`.
-/

@[expose] public section

namespace ConjectureMachines.Zf173

open ConjectureMachines
open ZfcIndependentTm
open ZfcIndependentTm.VMCorrectness

/-- 380-state ZF consistency reference machine (`zf_380`, `google-deepmind/cryptids`). -/
abbrev reference : BundledMachine 2 := Machines.zf380.bundle

/-- 173-state ZF consistency candidate machine (`zf_173`). -/
abbrev candidate : BundledMachine 2 := Machines.zf173.bundle

theorem candidate_fewer_states_bridge : candidate.states < reference.states := by
  decide

theorem candidate_fewer_states_192_bridge : candidate.states < 192 := by
  decide

/-- info: 'ConjectureMachines.Zf173.candidate_fewer_states_bridge' does not depend on any axioms -/
#guard_msgs in
#print axioms candidate_fewer_states_bridge

/-- info: 'ConjectureMachines.Zf173.candidate_fewer_states_192_bridge' does not depend on any axioms -/
#guard_msgs in
#print axioms candidate_fewer_states_192_bridge

/-! ## 1. Constructive `StateTransition.eval` ↔ `TM.Terminates` Equivalence -/

private theorem terminates_of_reaches {σ : Type*} {f : σ → Option σ} {a b : σ}
    (hr : StateTransition.Reaches f a b) (hn : f b = none) :
    ZfcIndependentTm.TM.Terminates f a := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ZfcIndependentTm.TM.Terminates.halt hn
  | head hstep _ ih => exact ZfcIndependentTm.TM.Terminates.step hstep ih

theorem eval_dom_iff_terminates {σ : Type*} {f : σ → Option σ} {a : σ} :
    (StateTransition.eval f a).Dom ↔ ZfcIndependentTm.TM.Terminates f a := by
  constructor
  · intro hdom
    have hmem : (StateTransition.eval f a).get hdom ∈ StateTransition.eval f a :=
      ⟨hdom, rfl⟩
    obtain ⟨hreach, hnone⟩ := ConjectureMachines.mem_eval'.mp hmem
    exact terminates_of_reaches hreach hnone
  · intro hterm
    have hex : ∃ b, StateTransition.Reaches f a b ∧ f b = none := by
      induction hterm with
      | @halt s hnone => exact ⟨s, Relation.ReflTransGen.refl, hnone⟩
      | @step s s' hstep _ ih =>
        obtain ⟨b, hr, hn⟩ := ih
        exact ⟨b, Relation.ReflTransGen.head hstep hr, hn⟩
    obtain ⟨b, hr, hn⟩ := hex
    exact (ConjectureMachines.mem_eval'.mpr ⟨hr, hn⟩).1

/-! ## 2. Exact Transition Table Correspondence (`zf173` ↔ `recordMachine`) -/

def fin2ToBool : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

def turingToDir : Turing.Dir → ZfcIndependentTm.Dir
  | .left => .L
  | .right => .R

def checkTransEq (q : Fin 173) (s : Fin 2) : Bool :=
  let t := ZfcIndependentTm.recordMachine.trans q (fin2ToBool s)
  match ConjectureMachines.Machines.zf173.transition q s with
  | none => t.next.isNone
  | some (w, d, q') =>
    (t.write == fin2ToBool w) && (t.dir == turingToDir d) && (t.next == some q')

def checkAllTransEq : Bool :=
  (List.finRange 173).all fun q => checkTransEq q ⟨0, by decide⟩ && checkTransEq q ⟨1, by decide⟩

theorem zf173_trans_eq_all : checkAllTransEq = true := by
  decide +kernel

theorem zf173_trans_eq (q : Fin 173) (s : Fin 2) : checkTransEq q s = true := by
  have hall := List.all_eq_true.mp zf173_trans_eq_all q (List.mem_finRange q)
  simp only [Bool.and_eq_true] at hall
  rcases s with ⟨v, hv⟩
  match v with
  | 0 => exact hall.1
  | 1 => exact hall.2

/-! ## 3. Constructive Tape Bisimulation (`ConjectureMachines.Tape` ↔ `ZfcIndependentTm.Tape`) -/

def tapeToZipper (T : ConjectureMachines.Tape (Fin 2)) : ZfcIndependentTm.Zipper :=
  ⟨T.left.toList.map fin2ToBool, fin2ToBool T.head, T.right.toList.map fin2ToBool⟩

private theorem listBlank_head_fin2 (l : ConjectureMachines.ListBlank (Fin 2)) :
    fin2ToBool l.head = (l.toList.map fin2ToBool).getD 0 false := by
  rcases l with ⟨_ | ⟨a, xs⟩, _⟩ <;> rfl

private theorem listBlank_tail_getD (l : ConjectureMachines.ListBlank (Fin 2)) (k : ℕ) :
    (l.tail.toList.map fin2ToBool).getD k false =
      (l.toList.map fin2ToBool).getD (k + 1) false := by
  rcases l with ⟨_ | ⟨a, xs⟩, _⟩ <;> rfl

private theorem listBlank_cons_getD (a : Fin 2) (l : ConjectureMachines.ListBlank (Fin 2))
    (k : ℕ) :
    ((l.cons a).toList.map fin2ToBool).getD k false =
      (fin2ToBool a :: l.toList.map fin2ToBool).getD k false := by
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · rcases a with ⟨v, hv⟩
    match v with
    | 0 =>
      have h0 : (⟨0, hv⟩ : Fin 2) = default := rfl
      change ((if (⟨0, hv⟩ : Fin 2) = default then [] else [⟨0, hv⟩]).map fin2ToBool).getD k false =
        (false :: []).getD k false
      rw [ite_eq_left h0]
      cases k <;> rfl
    | 1 =>
      have h1 : (⟨1, hv⟩ : Fin 2) ≠ default := fun h => by cases h
      change ((if (⟨1, hv⟩ : Fin 2) = default then [] else [⟨1, hv⟩]).map fin2ToBool).getD k false =
        (true :: []).getD k false
      rw [ite_eq_right h1]
      rfl
  · rfl

private theorem tapeToZipper_write_move (T : ConjectureMachines.Tape (Fin 2))
    (w : Fin 2) (d : Turing.Dir) (pos : ℤ) :
    (tapeToZipper ((T.write w).move d)).toTape (pos + (turingToDir d).delta) =
      ZfcIndependentTm.Tape.write ((tapeToZipper T).toTape pos) pos (fin2ToBool w) := by
  funext i
  cases d with
  | left =>
    have hdelta : (turingToDir Turing.Dir.left).delta = -1 := rfl
    rw [hdelta]
    unfold ZfcIndependentTm.Tape.write ZfcIndependentTm.Zipper.toTape tapeToZipper
      ConjectureMachines.Tape.move ConjectureMachines.Tape.write
    dsimp only
    by_cases h1 : i = pos + -1
    · subst h1
      have hne : pos + -1 ≠ pos := by omega
      have hnlt : ¬ (pos < pos + -1) := by omega
      have hidx : (pos - (pos + -1) - 1).toNat = 0 := by omega
      simp only [↓reduceIte, hne, hnlt, hidx]
      exact listBlank_head_fin2 T.left
    · by_cases h2 : pos + -1 < i
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = pos
        · rw [h3]
          have hidx : (pos - (pos + -1) - 1).toNat = 0 := by omega
          simp only [↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.right 0
        · have hlt : pos < i := by omega
          have hidx : (i - (pos + -1) - 1).toNat = (i - pos - 1).toNat + 1 := by omega
          simp only [h3, hlt, ↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.right ((i - pos - 1).toNat + 1)
      · have hne : i ≠ pos := by omega
        have hnlt : ¬ (pos < i) := by omega
        have hidx : (pos - i - 1).toNat = (pos + -1 - i - 1).toNat + 1 := by omega
        simp only [h1, h2, hne, hnlt, ↓reduceIte, hidx]
        exact listBlank_tail_getD T.left (pos + -1 - i - 1).toNat
  | right =>
    have hdelta : (turingToDir Turing.Dir.right).delta = 1 := rfl
    rw [hdelta]
    unfold ZfcIndependentTm.Tape.write ZfcIndependentTm.Zipper.toTape tapeToZipper
      ConjectureMachines.Tape.move ConjectureMachines.Tape.write
    dsimp only
    by_cases h1 : i = pos + 1
    · subst h1
      have hne : pos + 1 ≠ pos := by omega
      have hlt : pos < pos + 1 := by omega
      have hidx : (pos + 1 - pos - 1).toNat = 0 := by omega
      simp only [↓reduceIte, hne, hlt, hidx]
      exact listBlank_head_fin2 T.right
    · by_cases h2 : pos + 1 < i
      · have hne : i ≠ pos := by omega
        have hlt : pos < i := by omega
        have hidx : (i - pos - 1).toNat = (i - (pos + 1) - 1).toNat + 1 := by omega
        simp only [h1, h2, hne, hlt, ↓reduceIte, hidx]
        exact listBlank_tail_getD T.right (i - (pos + 1) - 1).toNat
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = pos
        · rw [h3]
          have hidx : (pos + 1 - pos - 1).toNat = 0 := by omega
          simp only [↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.left 0
        · have hnlt : ¬ (pos < i) := by omega
          have hidx : (pos + 1 - i - 1).toNat = (pos - i - 1).toNat + 1 := by omega
          simp only [h3, hnlt, ↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.left ((pos - i - 1).toNat + 1)

private def CfgRep (c : ConjectureMachines.Cfg 173 2) (cfg : ZfcIndependentTm.Config 173) : Prop :=
  ∃ pos : ℤ, cfg = { state := some c.state, head := pos, tape := (tapeToZipper c.tape).toTape pos }

theorem halts_candidate_iff_recordMachine_halts :
    Halts candidate ↔ ZfcIndependentTm.recordMachine.Halts := by
  have hinit : CfgRep (ConjectureMachines.init : ConjectureMachines.Cfg 173 2)
      (ZfcIndependentTm.Config.init : ZfcIndependentTm.Config 173) := by
    refine ⟨0, ?_⟩
    change ({ state := some ⟨0, by decide⟩, head := 0, tape := ZfcIndependentTm.Tape.blank } :
        ZfcIndependentTm.Config 173) =
      { state := some 0, head := 0,
        tape := (tapeToZipper (ConjectureMachines.Tape.mk₁ [])).toTape 0 }
    have ht : (tapeToZipper (ConjectureMachines.Tape.mk₁ [])).toTape 0 =
        ZfcIndependentTm.Tape.blank :=
      ZfcIndependentTm.Zipper.toTape_blank 0
    rw [ht]
    rfl
  have hsim := ZfcIndependentTm.TM.haltsFrom_iff_terminates
    ZfcIndependentTm.recordMachine
    (ConjectureMachines.step ConjectureMachines.Machines.zf173)
    CfgRep
    (fun s cfg ⟨pos, hcfg⟩ => by
      subst hcfg
      simp [ZfcIndependentTm.Config.IsHalted])
    (fun s cfg ⟨pos, hcfg⟩ hnone => by
      subst hcfg
      rcases s with ⟨q, T⟩
      refine ⟨1, ?_⟩
      have htr := zf173_trans_eq q T.head
      unfold ConjectureMachines.step at hnone
      dsimp only at hnone
      cases hq : ConjectureMachines.Machines.zf173.transition q T.head with
      | none =>
        simp only [checkTransEq, hq, Option.isNone_iff_eq_none] at htr
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Config.IsHalted, ZfcIndependentTm.Zipper.toTape_self]
        exact htr
      | some val =>
        rw [hq] at hnone
        cases hnone)
    (fun s s' cfg ⟨pos, hcfg⟩ hsome => by
      subst hcfg
      rcases s with ⟨q, T⟩
      have htr := zf173_trans_eq q T.head
      unfold ConjectureMachines.step at hsome
      dsimp only at hsome
      cases hq : ConjectureMachines.Machines.zf173.transition q T.head with
      | none => rw [hq] at hsome; cases hsome
      | some val =>
        rcases val with ⟨w, d, q'⟩
        rw [hq] at hsome
        simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        simp only [checkTransEq, hq, Bool.and_eq_true, beq_iff_eq] at htr
        rcases htr with ⟨⟨hw, hd⟩, hnx⟩
        refine ⟨1, Nat.zero_lt_one, pos + (turingToDir d).delta, ?_⟩
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Zipper.toTape_self]
        have hstep_eq :
            ZfcIndependentTm.recordMachine.trans q (fin2ToBool T.head) =
              ⟨fin2ToBool w, turingToDir d, some q'⟩ := by
          cases ht : ZfcIndependentTm.recordMachine.trans q (fin2ToBool T.head) with
          | mk tw td tnx =>
            rw [ht] at hw hd hnx
            dsimp only at hw hd hnx
            rw [hw, hd, hnx]
        have hcur : (tapeToZipper T).cur = fin2ToBool T.head := rfl
        rw [hcur, hstep_eq]
        dsimp only
        rw [tapeToZipper_write_move])
    hinit
  exact eval_dom_iff_terminates.trans hsim.symm

theorem halts_candidate_iff_rmHalts :
    Halts candidate ↔ RMHalts recordLogicalProg recordCanonicalState :=
  halts_candidate_iff_recordMachine_halts.trans recordMachine_halts_iff

/-- info: 'ConjectureMachines.Zf173.halts_candidate_iff_recordMachine_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halts_candidate_iff_recordMachine_halts

/-- info: 'ConjectureMachines.Zf173.halts_candidate_iff_rmHalts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halts_candidate_iff_rmHalts

end ConjectureMachines.Zf173
