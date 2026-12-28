module

public import BusyBeaver.BB6.NonHalt.StackLadder.Return
public import BusyBeaver.BB6.NonHalt.StackLadder.CertS
public import BusyBeaver.BB6.NonHalt.StackLadder.CertXX
public import BusyBeaver.BB6.NonHalt.StackLadder.CertXY
public import BusyBeaver.BB6.NonHalt.StackLadder.CertYX
public import BusyBeaver.BB6.NonHalt.StackLadder.CertYY
import Mathlib.Tactic.Common

@[expose] public section

namespace BusyBeaver.StackLadder

open Relation

def Mem (w : List Bool) : Prop :=
  dfaX.accepts w = true ∨ dfaY.accepts w = true

def Closed (w : List Bool) : Prop :=
  dfaX.accepts w = true ∨
    ((∃ v, w = true :: false :: false :: v) ∧ dfaY.accepts (N w) = true)

theorem dead_X : Dead dfaX 7927 :=
  dead_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dead_Y : Dead dfaY 20012 :=
  dead_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem final_normTail (E : Dfa) (w : List Bool) (j : ℕ) :
    (final E (w.foldl (put E) (j, 1)) = true →
        E.good ((normTail false w).foldl E.step j) = true) ∧
      (final E (w.foldl (put E) (j, 2)) = true →
        E.good ((normTail true w).foldl E.step j) = true) := by
  induction w generalizing j with
  | nil =>
    constructor <;> intro h <;> simp only [final, List.foldl_nil, Bool.and_eq_true] at h <;>
      exact h.1
  | cons c w ih =>
    cases c
    · constructor
      · intro h
        change final E (w.foldl (put E) (E.step j false, 0)) = true at h
        rw [foldl_put_copy] at h
        simp only [final, Bool.and_eq_true] at h
        exact h.1
      · intro h
        exact (ih _).2 h
    · constructor
      · intro h
        exact (ih _).2 h
      · intro h
        exact (ih _).1 h

theorem closed_of_X (r : List Bool)
    (h : final dfaX (r.foldl (put dfaX)
      (dfaX.step (dfaX.step dfaX.start false) true, 0)) = true) :
    Closed (false :: true :: r) := by
  rw [foldl_put_copy] at h
  simp only [final, Bool.and_eq_true] at h
  exact Or.inl h.1

theorem closed_of_Y (r : List Bool)
    (h : final dfaY (r.foldl (put dfaY)
      (dfaY.step (dfaY.step dfaY.start true) false, 3)) = true) :
    Closed (true :: false :: r) := by
  match r with
  | [] =>
    simp only [final, List.foldl_nil, Bool.and_eq_true] at h
    exact absurd h.2 (by decide)
  | true :: r =>
    have h4 : ∀ (v : List Bool) (j : ℕ), v.foldl (put dfaY) (j, 4) = (j, 4) := by
      intro v
      induction v with
      | nil => intro j; rfl
      | cons c v ih => exact ih
    rw [List.foldl_cons,
      show put dfaY (dfaY.step (dfaY.step dfaY.start true) false, 3) true =
        (dfaY.step (dfaY.step dfaY.start true) false, 4) from rfl, h4] at h
    simp only [final, Bool.and_eq_true] at h
    exact absurd h.2 (by decide)
  | false :: r =>
    exact Or.inr ⟨⟨r, rfl⟩, (final_normTail dfaY r _).1 h⟩

theorem shape_X (w : List Bool) (h : dfaX.accepts w = true) :
    ∃ u, w = false :: u ∧ (u = [] ∨ u.head? = some true) := by
  change dfaX.good (w.foldl dfaX.step dfaX.start) = true at h
  have h0 : dfaX.good dfaX.start = false := by decide +kernel
  have h1 : dfaX.step dfaX.start true = 7927 := by decide +kernel
  have h2 : dfaX.step (dfaX.step dfaX.start false) false = 7927 := by decide +kernel
  match w with
  | [] => exact absurd (h0.symm.trans h) Bool.false_ne_true
  | true :: w =>
    rw [List.foldl_cons, h1, dead_X] at h
    exact absurd h Bool.false_ne_true
  | [false] => exact ⟨[], rfl, Or.inl rfl⟩
  | false :: true :: w => exact ⟨true :: w, rfl, Or.inr rfl⟩
  | false :: false :: w =>
    rw [List.foldl_cons, List.foldl_cons, h2, dead_X] at h
    exact absurd h Bool.false_ne_true

theorem blocks_split {p : List Bool} (h : Blocks p) :
    (∃ k, p = List.replicate (2 * k) true) ∨
      ∃ q k, Blocks q ∧ p = q ++ false :: List.replicate (2 * k) true := by
  induction h with
  | nil => exact Or.inl ⟨0, rfl⟩
  | @zero p hp ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨q, k, hq, rfl⟩
    · exact Or.inr ⟨[], k, .nil, rfl⟩
    · exact Or.inr ⟨false :: q, k, .zero hq, rfl⟩
  | @one p hp ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨q, k, hq, rfl⟩
    · exact Or.inl ⟨k + 1, rfl⟩
    · exact Or.inr ⟨true :: true :: q, k, .one hq, rfl⟩

theorem shape_Y (w : List Bool) (h : dfaY.accepts w = true) :
    ∃ q d k, Blocks q ∧
      w = true :: q ++ false :: List.replicate (2 * k + 1) true ++ false :: d := by
  change dfaY.good (w.foldl dfaY.step dfaY.start) = true at h
  have h0 : dfaY.good dfaY.start = false := by decide +kernel
  have h1 : dfaY.step dfaY.start false = 20012 := by decide +kernel
  have h2 : dfaY.good (dfaY.step dfaY.start true) = false := by decide +kernel
  have h3 : dfaY.step (dfaY.step dfaY.start true) true = 20012 := by decide +kernel
  have h4 : dfaY.good (dfaY.step (dfaY.step dfaY.start true) false) = false := by
    decide +kernel
  have h5 : dfaY.step (dfaY.step (dfaY.step dfaY.start true) false) true = 20012 := by
    decide +kernel
  have hS : certS.has (dfaY.step dfaY.start true) = true := by decide +kernel
  obtain ⟨v, rfl⟩ : ∃ v, w = true :: false :: false :: v := by
    match w with
    | [] => exact absurd (h0.symm.trans h) Bool.false_ne_true
    | false :: w =>
      rw [List.foldl_cons, h1, dead_Y] at h
      exact absurd h Bool.false_ne_true
    | [true] => exact absurd (h2.symm.trans h) Bool.false_ne_true
    | true :: true :: w =>
      rw [List.foldl_cons, List.foldl_cons, h3, dead_Y] at h
      exact absurd h Bool.false_ne_true
    | [true, false] => exact absurd (h4.symm.trans h) Bool.false_ne_true
    | true :: false :: true :: w =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, h5, dead_Y] at h
      exact absurd h Bool.false_ne_true
    | true :: false :: false :: v => exact ⟨v, rfl⟩
  rw [List.foldl_cons] at h
  obtain ⟨p, d, hp, e⟩ := run_S all_certS _ (false :: false :: v) _ rfl hS h
  rcases blocks_split hp with ⟨k, rfl⟩ | ⟨q, k, hq, rfl⟩
  · cases k with
    | zero => exact absurd (List.cons.inj e).1 Bool.false_ne_true
    | succ k => exact absurd (List.cons.inj e).1 Bool.false_ne_true
  · refine ⟨q, d, k, hq, ?_⟩
    rw [e, List.replicate_succ']
    simp

theorem closed_X (u : List Bool) (h : dfaX.accepts (false :: u) = true) :
    Closed (J (false :: true :: u ++ [true, false])) := by
  change dfaX.good (u.foldl dfaX.step (dfaX.step dfaX.start false)) = true at h
  have e : J (false :: true :: u ++ [true, false]) =
      (!par (u ++ [true, false])) :: par (u ++ [true, false]) :: J (u ++ [true, false]) := by
    change par (false :: true :: (u ++ [true, false])) :: par (true :: (u ++ [true, false])) ::
      J (u ++ [true, false]) = _
    rw [par_cons, par_cons, Bool.cond_false, Bool.cond_true]
  rw [e]
  cases hb : par (u ++ [true, false])
  · refine closed_of_Y _ (run_X dead_X all_certXY u _ _ h ?_)
    rw [hb]
    decide +kernel
  · refine closed_of_X _ (run_X dead_X all_certXX u _ _ h ?_)
    rw [hb]
    decide +kernel

theorem closed_Y (q d : List Bool) (k : ℕ) (hq : Blocks q)
    (h : dfaY.accepts
      (true :: q ++ false :: List.replicate (2 * k + 1) true ++ false :: d) = true) :
    Closed (J (false :: true :: q) ++ List.replicate (2 * k + 3) true ++ d) := by
  change dfaY.good ((true :: q ++ false :: List.replicate (2 * k + 1) true ++ false :: d).foldl
    dfaY.step dfaY.start) = true at h
  rw [List.append_assoc, List.cons_append, List.foldl_cons, List.cons_append] at h
  have e : J (false :: true :: q) = (!par q) :: par q :: J q := by
    rw [J_cons, J_cons, par_cons, par_cons, Bool.cond_false, Bool.cond_true]
  rw [e, List.append_assoc, List.cons_append, List.cons_append]
  cases hb : par q
  · refine closed_of_Y _ (run_Y1 dead_Y (fun _ => rfl) all_certYY d k hq _ _ h ?_)
    rw [hb]
    decide +kernel
  · refine closed_of_X _
      (run_Y1 dead_Y (fun h => absurd h Bool.false_ne_true) all_certYX d k hq _ _ h ?_)
    rw [hb]
    decide +kernel

theorem mem_of_closed {s : StackCfg} {v : List Bool} (h : TransGen Step s (conf v))
    (hv : Closed v) : ∃ w', TransGen Step s (conf w') ∧ Mem w' := by
  rcases hv with hv | ⟨⟨r, rfl⟩, hv⟩
  · exact ⟨v, h, Or.inl hv⟩
  · exact ⟨_, TransGen.trans_left h (return_norm r), Or.inr hv⟩

theorem mem_return (w : List Bool) (h : Mem w) :
    ∃ w', TransGen Step (conf w) (conf w') ∧ Mem w' := by
  rcases h with h | h
  · obtain ⟨u, rfl, hu⟩ := shape_X w h
    exact mem_of_closed (return_zero u hu) (closed_X u h)
  · obtain ⟨q, d, k, hq, rfl⟩ := shape_Y w h
    exact mem_of_closed (return_odd q d k hq) (closed_Y q d k hq h)

end BusyBeaver.StackLadder

end
