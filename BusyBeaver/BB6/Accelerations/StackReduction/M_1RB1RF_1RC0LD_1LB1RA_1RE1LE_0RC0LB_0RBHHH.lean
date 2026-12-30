/-
Copyright (c) 2026 Yijun Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`

Formal `IsValidAcceleration` equivalence proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` (one of the `open_ended` holdouts on the active
`BB(6)` frontier, together with its isomorphic siblings
`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` and
`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`).

## Two-Sided Stack Model

* **Left stack (`L : List ℕ`):** `0`-separated blocks of `1`s, ordered from the tape head outward:
  `encLeft [] = 0^∞`, `encLeft (a :: L) = 1^a · 0 · encLeft L`.
* **Right stack (`R : List (ℕ × ℕ)`):** pairs `(k, s)` encoding `(001)^k · 0 · 1^s`, ordered from
  the tape head outward: `encRight [] = 0^∞`,
  `encRight ((k, s) :: R) = (001)^k · 0 · 1^s · encRight R`.
* **Four totally-closed checkpoint modes** (`LD`, `D0`, `A`, `F`):
  - `LD L R`: `encLeft L <D encRight R`
  - `D0 L R`: `encLeft L [D:0] encRight R`
  - `A L R`:  `encLeft L A> encRight R`
  - `F L R`:  `encLeft L F> encRight R`
* **Zero-step entry:** `init []` is definitionally `encode (.A [] [])`.
* **Parametric halting families:** Beyond one-step halting witnesses such as `D0 [] [(0, 3)]`,
  three infinite families of right-end era checkpoints halt for every `q : ℕ`:
  `F [3q + 1, 9q + 1] []`, `F [3q + 1, 9q + 5] []`, and `F [3q + 1, 9q + 6] []`.
-/

@[expose] public section

namespace BusyBeaver.M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH

open SixState Turing

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-- Encode a left stack `L` as `1^a 0 ...` from the tape head outward. -/
def encLeft (L : List ℕ) : ListBlank (Fin 2) :=
  List.rec default
    (fun a _ ih => ListBlank.append (([1] : List (Fin 2)) ^ a) (ListBlank.cons 0 ih))
    L

/-- Encode a right stack `R` of `(k, s)` pairs as `(001)^k 0 1^s ...` from the head outward. -/
def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (k, s) :: R =>
    ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ k)
      (ListBlank.cons 0 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight R)))

/-- Prepend `d` ones onto the head-adjacent end of `encLeft L`. -/
def incL (d : ℕ) (L : List ℕ) : List ℕ :=
  List.casesOn L [d] fun a L' => (a + d) :: L'

/-- Prepend `q` copies of `(001)` onto the head-adjacent end of `encRight R`. -/
def addT : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | q + 1, [] => [(q + 1, 0)]
  | q + 1, (k, s) :: R => (k + (q + 1), s) :: R

/-- Symbolic state space for the 4-mode two-sided stack reduction of `target`. -/
inductive State where
  /-- `LD L R`: state `D` facing left on `encLeft L`, with `encRight R` to the right. -/
  | LD (L : List ℕ) (R : List (ℕ × ℕ))
  /-- `D0 L R`: state `D` reading an explicit separator `0` between `encLeft L` and `encRight R`. -/
  | D0 (L : List ℕ) (R : List (ℕ × ℕ))
  /-- `A L R`: state `A` facing right on `encRight R`, with `encLeft L` to the left. -/
  | A (L : List ℕ) (R : List (ℕ × ℕ))
  /-- `F L R`: state `F` facing right on `encRight R`, with `encLeft L` to the left. -/
  | F (L : List ℕ) (R : List (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Initial blank-tape state `A [] []` (0 raw steps from `init []`). -/
def start : State := .A [] []

/-- Decode a symbolic `State` into a concrete Turing machine configuration. -/
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  State.casesOn s
    (fun L R => Cfg.headLeft D (encLeft L) (encRight R))
    (fun L R => Cfg.headRight D (encLeft L) (ListBlank.cons 0 (encRight R)))
    (fun L R => Cfg.headRight A (encLeft L) (encRight R))
    (fun L R => Cfg.headRight F (encLeft L) (encRight R))

/-- One macro-step from mode `D0`. -/
def stepD0 (L : List ℕ) : List (ℕ × ℕ) → Option State
  | [] => some (.A (incL 3 L) [])
  | (k + 1, s) :: Rp => some (.F (incL 4 L) ((k, s) :: Rp))
  | (0, 1) :: Rp => some (.A (1 :: incL 1 L) Rp)
  | (0, 2) :: Rp => some (.F (2 :: incL 1 L) Rp)
  | (0, _ + 3) :: _ => none
  | (0, 0) :: [] => some (.A (incL 3 L) [])
  | (0, 0) :: (k2 + 1, s2) :: Rpp => some (.LD (incL 4 L) ((0, 0) :: (k2, s2) :: Rpp))
  | (0, 0) :: (0, 0) :: Rpp => some (.A (incL 3 L) Rpp)
  | (0, 0) :: (0, 1) :: Rpp => some (.F (incL 4 L) Rpp)
  | (0, 0) :: (0, _ + 2) :: _ => none

/-- One macro-step from mode `A`. -/
def stepA (L : List ℕ) : List (ℕ × ℕ) → Option State
  | [] => some (.LD (incL 1 L) [(0, 1)])
  | (k + 1, s) :: Rp => some (.A (incL (3 * (k + 1)) L) ((0, s) :: Rp))
  | (0, s + 1) :: Rp => some (.LD (incL 1 L) ((0, s) :: Rp))
  | (0, 0) :: [] => some (.LD (incL 1 L) [(0, 1)])
  | (0, 0) :: (k2 + 1, s2) :: Rpp => some (.LD (incL 1 L) ((0, 2) :: (k2, s2) :: Rpp))
  | (0, 0) :: (0, 1) :: Rpp => some (.A (incL 3 L) Rpp)
  | (0, 0) :: (0, 2) :: Rpp => some (.F (incL 4 L) Rpp)
  | (0, 0) :: (0, _ + 3) :: _ => none
  | (0, 0) :: (0, 0) :: [] => some (.LD (incL 1 L) [(0, 1)])
  | (0, 0) :: (0, 0) :: (k3 + 1, s3) :: Rppp =>
    some (.LD (incL 1 L) ((0, 1) :: (0, 1) :: (k3, s3) :: Rppp))
  | (0, 0) :: (0, 0) :: (0, s3) :: Rppp => some (.LD (incL 1 L) ((0, s3 + 1) :: Rppp))

/-- One macro-step from mode `F`. -/
def stepF (L : List ℕ) : List (ℕ × ℕ) → Option State
  | [] => some (.D0 L [(0, 1)])
  | (k + 1, s) :: Rp => some (.A (2 :: L) ((k, s) :: Rp))
  | (0, 1) :: Rp => some (.D0 L ((0, 0) :: Rp))
  | (0, 2) :: Rp => some (.A (1 :: incL 1 L) Rp)
  | (0, 3) :: Rp => some (.F (2 :: incL 1 L) Rp)
  | (0, _ + 4) :: _ => none
  | (0, 0) :: [] => some (.D0 L [(0, 1)])
  | (0, 0) :: (k2 + 1, s2) :: Rpp => some (.D0 L ((0, 2) :: (k2, s2) :: Rpp))
  | (0, 0) :: (0, 1) :: Rpp => some (.A (2 :: L) Rpp)
  | (0, 0) :: (0, 2) :: Rpp => some (.F (3 :: L) Rpp)
  | (0, 0) :: (0, _ + 3) :: _ => none
  | (0, 0) :: (0, 0) :: [] => some (.D0 L [(0, 1)])
  | (0, 0) :: (0, 0) :: (k3 + 1, s3) :: Rppp =>
    some (.D0 L ((0, 1) :: (0, 1) :: (k3, s3) :: Rppp))
  | (0, 0) :: (0, 0) :: (0, s3) :: Rppp => some (.D0 L ((0, s3 + 1) :: Rppp))

/-- One macro-step from mode `LD`. -/
def stepLD : List ℕ → List (ℕ × ℕ) → Option State
  | [], R => stepD0 [] R
  | 0 :: L, R => stepD0 L R
  | (a + 1) :: L, R =>
    let q := (a + 1) / 3
    let r := (a + 1) % 3
    if r = 0 then
      some (.D0 L (addT q R))
    else if r = 1 then
      some (.A ((a + 1) :: L) R)
    else
      some (.LD L ((0, 2) :: addT q R))

/-- Accelerated transition function (`none` indicates halting at `F` reading `1`). -/
def next : State → Option State
  | .LD L R => stepLD L R
  | .D0 L R => stepD0 L R
  | .A L R => stepA L R
  | .F L R => stepF L R

/-! ## Encoding Identities and Core Shift Lemmas -/

private theorem encLeft_nil : encLeft [] = default := rfl

private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft (a :: L) = ListBlank.append (([1] : List (Fin 2)) ^ a) (ListBlank.cons 0 (encLeft L)) :=
  rfl

private theorem encLeft_incL (d : ℕ) (L : List ℕ) :
    encLeft (incL d L) = ListBlank.append (([1] : List (Fin 2)) ^ d) (encLeft L) := by
  cases L with
  | nil =>
    simp [incL, encLeft_nil, encLeft_cons]
  | cons a L' =>
    simp only [incL, encLeft_cons]
    rw [Nat.add_comm a d, ListBlank.append_pow_add]

private theorem encRight_addT (q : ℕ) (R : List (ℕ × ℕ)) :
    encRight (addT q R) = ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ q) (encRight R) := by
  cases q with
  | zero =>
    simp [addT]
  | succ q =>
    cases R with
    | nil =>
      simp [addT, encRight]
    | cons ks R' =>
      rcases ks with ⟨k, s⟩
      simp only [addT, encRight]
      rw [Nat.add_comm k (q + 1), ListBlank.append_pow_add]

private theorem walk_A_001 (k : ℕ) (l r : ListBlank (Fin 2)) :
    (Cfg.headRight A l (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ k) r)) [target]⊢*
      (Cfg.headRight A (ListBlank.append (([1] : List (Fin 2)) ^ (3 * k)) l) r) := by
  induction k generalizing l r with
  | zero =>
    simp only [Nat.mul_zero, list_pow_zero, ListBlank.append_nil]
    bb_refl
  | succ k ih =>
    have h1 :
        (Cfg.headRight A l (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) r)) [target]⊢⁺
          (Cfg.headRight A (ListBlank.append (([1] : List (Fin 2)) ^ 3) l)
            (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ k) r)) := by
      rw [ListBlank.append_pow_succ]
      simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
      bb_steps
    have h2 := ih (ListBlank.append (([1] : List (Fin 2)) ^ 3) l) r
    rw [← ListBlank.append_pow_add, show 3 * k + 3 = 3 * (k + 1) by omega] at h2
    exact (h1.trans_star h2).to_star

private theorem walk_A_001_plus (k : ℕ) (l r : ListBlank (Fin 2)) :
    (Cfg.headRight A l (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) r)) [target]⊢⁺
      (Cfg.headRight A (ListBlank.append (([1] : List (Fin 2)) ^ (3 * (k + 1))) l) r) := by
  have h1 :
      (Cfg.headRight A l (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) r)) [target]⊢⁺
        (Cfg.headRight A (ListBlank.append (([1] : List (Fin 2)) ^ 3) l)
          (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ k) r)) := by
    rw [ListBlank.append_pow_succ]
    simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
    bb_steps
  have h2 := walk_A_001 k (ListBlank.append (([1] : List (Fin 2)) ^ 3) l) r
  rw [← ListBlank.append_pow_add, show 3 * k + 3 = 3 * (k + 1) by omega] at h2
  exact h1.trans_star h2

private theorem walk_D_111 (q : ℕ) (l r : ListBlank (Fin 2)) :
    (Cfg.headLeft D (ListBlank.append (([1] : List (Fin 2)) ^ (3 * q)) l) r) [target]⊢*
      (Cfg.headLeft D l (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ q) r)) := by
  induction q generalizing l r with
  | zero =>
    simp only [Nat.mul_zero, list_pow_zero, ListBlank.append_nil]
    bb_refl
  | succ q ih =>
    have h1 :
        (Cfg.headLeft D (ListBlank.append (([1] : List (Fin 2)) ^ (3 * (q + 1))) l) r) [target]⊢⁺
          (Cfg.headLeft D (ListBlank.append (([1] : List (Fin 2)) ^ (3 * q)) l)
            (ListBlank.append [0, 0, 1] r)) := by
      rw [show 3 * (q + 1) = 3 + 3 * q by omega, ListBlank.append_pow_add]
      simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
      bb_steps
    have h2 := ih l (ListBlank.append [0, 0, 1] r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

private theorem walk_D_111_plus (q : ℕ) (l r : ListBlank (Fin 2)) :
    (Cfg.headLeft D (ListBlank.append (([1] : List (Fin 2)) ^ (3 * (q + 1))) l) r) [target]⊢⁺
      (Cfg.headLeft D l (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ (q + 1)) r)) := by
  have h1 :
      (Cfg.headLeft D (ListBlank.append (([1] : List (Fin 2)) ^ (3 * (q + 1))) l) r) [target]⊢⁺
        (Cfg.headLeft D (ListBlank.append (([1] : List (Fin 2)) ^ (3 * q)) l)
          (ListBlank.append [0, 0, 1] r)) := by
    rw [show 3 * (q + 1) = 3 + 3 * q by omega, ListBlank.append_pow_add]
    simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
    bb_steps
  have h2 := walk_D_111 q l (ListBlank.append [0, 0, 1] r)
  rw [ListBlank.append_pow_succ'] at h2
  exact h1.trans_star h2

/-! ## Local Rule Verification for Each Mode -/

private theorem stepD0_valid (L : List ℕ) (R : List (ℕ × ℕ)) :
    match stepD0 L R with
    | some s' => ReachesPlus target (encode (.D0 L R)) (encode s')
    | none => ∃ cfg', ReachesStar target (encode (.D0 L R)) cfg' ∧
        (step target cfg').isNone := by
  rcases R with _ | ⟨⟨k, s⟩, Rp⟩
  · simp only [stepD0, encode, encLeft_incL, encRight]
    simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
    bb_steps
  · rcases k with _ | k
    · rcases s with _ | _ | _ | s
      · rcases Rp with _ | ⟨⟨k2, s2⟩, Rpp⟩
        · simp only [stepD0, encode, encLeft_incL, encRight]
          simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
          bb_steps
        · rcases k2 with _ | k2
          · rcases s2 with _ | _ | s2
            · simp only [stepD0, encode, encLeft_incL, encRight]
              simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
              bb_steps
            · simp only [stepD0, encode, encLeft_incL, encRight]
              simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
              bb_steps
            · simp only [stepD0]
              refine ⟨Cfg.headRight F (ListBlank.append [1, 1, 1, 1] (encLeft L))
                (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s2) (encRight Rpp))),
                ?_, by bb_halt⟩
              have h :
                  (encode (.D0 L ((0, 0) :: (0, s2 + 2) :: Rpp))) [target]⊢⁺
                    Cfg.headRight F (ListBlank.append [1, 1, 1, 1] (encLeft L))
                      (ListBlank.cons 1
                        (ListBlank.append (([1] : List (Fin 2)) ^ s2) (encRight Rpp))) := by
                simp only [encode, encRight]
                rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) (s2 + 1),
                  ListBlank.append_pow_succ ([1] : List (Fin 2)) s2]
                simp only [list_pow_zero, ListBlank.append_nil, ListBlank.append_cons]
                bb_steps
              exact h.to_star
          · simp only [stepD0, encode, encLeft_incL, encRight]
            rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k2]
            simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
            bb_steps
      · simp only [stepD0, encode, encLeft_cons, encLeft_incL, encRight]
        simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
        bb_steps
      · simp only [stepD0, encode, encLeft_cons, encLeft_incL, encRight]
        simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
        bb_steps
      · simp only [stepD0]
        refine ⟨Cfg.headRight F (ListBlank.append [1, 1, 0, 1] (encLeft L))
          (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight Rp))),
          ?_, by bb_halt⟩
        have h :
            (encode (.D0 L ((0, s + 3) :: Rp))) [target]⊢⁺
              Cfg.headRight F (ListBlank.append [1, 1, 0, 1] (encLeft L))
                (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight Rp))) := by
          simp only [encode, encRight]
          rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) (s + 2),
            ListBlank.append_pow_succ ([1] : List (Fin 2)) (s + 1),
            ListBlank.append_pow_succ ([1] : List (Fin 2)) s]
          simp only [list_pow_zero, ListBlank.append_nil, ListBlank.append_cons]
          bb_steps
        exact h.to_star
    · simp only [stepD0, encode, encLeft_incL, encRight]
      rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k]
      simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
      bb_steps

private theorem stepA_valid (L : List ℕ) (R : List (ℕ × ℕ)) :
    match stepA L R with
    | some s' => ReachesPlus target (encode (.A L R)) (encode s')
    | none => ∃ cfg', ReachesStar target (encode (.A L R)) cfg' ∧
        (step target cfg').isNone := by
  rcases R with _ | ⟨⟨k, s⟩, Rp⟩
  · simp only [stepA, encode, encLeft_incL, encRight]
    simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
    bb_steps
  · rcases k with _ | k
    · rcases s with _ | s
      · rcases Rp with _ | ⟨⟨k2, s2⟩, Rpp⟩
        · simp only [stepA, encode, encLeft_incL, encRight]
          simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
          bb_steps
        · rcases k2 with _ | k2
          · rcases s2 with _ | _ | _ | s2
            · rcases Rpp with _ | ⟨⟨k3, s3⟩, Rppp⟩
              · simp only [stepA, encode, encLeft_incL, encRight]
                simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
                bb_steps
              · rcases k3 with _ | k3
                · simp only [stepA, encode, encLeft_incL, encRight]
                  rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) s3]
                  simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
                  bb_steps
                · simp only [stepA, encode, encLeft_incL, encRight]
                  rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k3]
                  simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
                  bb_steps
            · simp only [stepA, encode, encLeft_incL, encRight]
              simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
              bb_steps
            · simp only [stepA, encode, encLeft_incL, encRight]
              simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
              bb_steps
            · simp only [stepA]
              refine ⟨Cfg.headRight F (ListBlank.append [1, 1, 1, 1] (encLeft L))
                (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s2) (encRight Rpp))),
                ?_, by bb_halt⟩
              have h :
                  (encode (.A L ((0, 0) :: (0, s2 + 3) :: Rpp))) [target]⊢⁺
                    Cfg.headRight F (ListBlank.append [1, 1, 1, 1] (encLeft L))
                      (ListBlank.cons 1
                        (ListBlank.append (([1] : List (Fin 2)) ^ s2) (encRight Rpp))) := by
                simp only [encode, encRight]
                rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) (s2 + 2),
                  ListBlank.append_pow_succ ([1] : List (Fin 2)) (s2 + 1),
                  ListBlank.append_pow_succ ([1] : List (Fin 2)) s2]
                simp only [list_pow_zero, ListBlank.append_nil, ListBlank.append_cons]
                bb_steps
              exact h.to_star
          · simp only [stepA, encode, encLeft_incL, encRight]
            rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k2]
            simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
            bb_steps
      · simp only [stepA, encode, encLeft_incL, encRight]
        rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) s]
        simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
        bb_steps
    · simp only [stepA, encode, encLeft_incL, encRight, list_pow_zero, ListBlank.append_nil]
      exact walk_A_001_plus k (encLeft L)
        (ListBlank.cons 0 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight Rp)))

private theorem stepF_valid (L : List ℕ) (R : List (ℕ × ℕ)) :
    match stepF L R with
    | some s' => ReachesPlus target (encode (.F L R)) (encode s')
    | none => ∃ cfg', ReachesStar target (encode (.F L R)) cfg' ∧
        (step target cfg').isNone := by
  rcases R with _ | ⟨⟨k, s⟩, Rp⟩
  · simp only [stepF, encode, encRight]
    simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
    bb_steps
  · rcases k with _ | k
    · rcases s with _ | _ | _ | _ | s
      · rcases Rp with _ | ⟨⟨k2, s2⟩, Rpp⟩
        · simp only [stepF, encode, encRight]
          simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
          bb_steps
        · rcases k2 with _ | k2
          · rcases s2 with _ | _ | _ | s2
            · rcases Rpp with _ | ⟨⟨k3, s3⟩, Rppp⟩
              · simp only [stepF, encode, encRight]
                simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
                bb_steps
              · rcases k3 with _ | k3
                · simp only [stepF, encode, encRight]
                  rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) s3]
                  simp only [list_pow_zero]
                  bb_steps
                · simp only [stepF, encode, encRight]
                  rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k3]
                  simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
                  bb_steps
            · simp only [stepF, encode, encLeft_cons, encRight]
              simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
              bb_steps
            · simp only [stepF, encode, encLeft_cons, encRight]
              simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
              bb_steps
            · simp only [stepF]
              refine ⟨Cfg.headRight F (ListBlank.append [1, 1, 1, 0] (encLeft L))
                (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s2) (encRight Rpp))),
                ?_, by bb_halt⟩
              have h :
                  (encode (.F L ((0, 0) :: (0, s2 + 3) :: Rpp))) [target]⊢⁺
                    Cfg.headRight F (ListBlank.append [1, 1, 1, 0] (encLeft L))
                      (ListBlank.cons 1
                        (ListBlank.append (([1] : List (Fin 2)) ^ s2) (encRight Rpp))) := by
                simp only [encode, encRight]
                rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) (s2 + 2),
                  ListBlank.append_pow_succ ([1] : List (Fin 2)) (s2 + 1),
                  ListBlank.append_pow_succ ([1] : List (Fin 2)) s2]
                simp only [list_pow_zero, ListBlank.append_nil, ListBlank.append_cons]
                bb_steps
              exact h.to_star
          · simp only [stepF, encode, encRight]
            rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k2]
            simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
            bb_steps
      · simp only [stepF, encode, encRight]
        simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
        bb_steps
      · simp only [stepF, encode, encLeft_cons, encLeft_incL, encRight]
        simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
        bb_steps
      · simp only [stepF, encode, encLeft_cons, encLeft_incL, encRight]
        simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
        bb_steps
      · simp only [stepF]
        refine ⟨Cfg.headRight F (ListBlank.append [1, 1, 0, 1] (encLeft L))
          (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight Rp))),
          ?_, by bb_halt⟩
        have h :
            (encode (.F L ((0, s + 4) :: Rp))) [target]⊢⁺
              Cfg.headRight F (ListBlank.append [1, 1, 0, 1] (encLeft L))
                (ListBlank.cons 1 (ListBlank.append (([1] : List (Fin 2)) ^ s) (encRight Rp))) := by
          simp only [encode, encRight]
          rw [ListBlank.append_pow_succ ([1] : List (Fin 2)) (s + 3),
            ListBlank.append_pow_succ ([1] : List (Fin 2)) (s + 2),
            ListBlank.append_pow_succ ([1] : List (Fin 2)) (s + 1),
            ListBlank.append_pow_succ ([1] : List (Fin 2)) s]
          simp only [list_pow_zero, ListBlank.append_nil, ListBlank.append_cons]
          bb_steps
        exact h.to_star
    · simp only [stepF, encode, encLeft_cons, encRight]
      rw [ListBlank.append_pow_succ ([0, 0, 1] : List (Fin 2)) k]
      simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
      bb_steps

private theorem stepLD_valid (L : List ℕ) (R : List (ℕ × ℕ)) :
    match stepLD L R with
    | some s' => ReachesPlus target (encode (.LD L R)) (encode s')
    | none => ∃ cfg', ReachesStar target (encode (.LD L R)) cfg' ∧
        (step target cfg').isNone := by
  rcases L with _ | ⟨a, L'⟩
  · have hEq : encode (.LD [] R) = encode (.D0 [] R) := by
      simp [encode, encLeft_nil, Cfg.headLeft, Cfg.headRight]
    rw [hEq]
    exact stepD0_valid [] R
  · rcases a with _ | a
    · have hEq : encode (.LD (0 :: L') R) = encode (.D0 L' R) := by
        simp [encode, encLeft_cons, Cfg.headLeft, Cfg.headRight]
      rw [hEq]
      exact stepD0_valid L' R
    · have hmod : (a + 1) % 3 = 0 ∨ (a + 1) % 3 = 1 ∨ (a + 1) % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp only [stepLD, h0, ↓reduceIte]
        have hq : ∃ q', (a + 1) / 3 = q' + 1 := ⟨(a + 1) / 3 - 1, by omega⟩
        rcases hq with ⟨q', hq'⟩
        have ha : a + 1 = 3 * (q' + 1) := by omega
        simp only [encode, encLeft_cons, ha, encRight_addT]
        have hwalk := walk_D_111_plus q' (ListBlank.cons 0 (encLeft L')) (encRight R)
        simpa [Cfg.headLeft_cons] using hwalk
      · simp only [stepLD, h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        set q := (a + 1) / 3
        have ha : a + 1 = 3 * q + 1 := by omega
        simp only [encode, encLeft_cons, ha]
        rw [ListBlank.append_pow_add ([1] : List (Fin 2)) (3 * q) 1, list_pow_one]
        have h1s := walk_D_111 q
          (ListBlank.append [1] (ListBlank.cons 0 (encLeft L'))) (encRight R)
        have hmid :
            (Cfg.headLeft D (ListBlank.append [1] (ListBlank.cons 0 (encLeft L')))
              (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ q) (encRight R))) [target]⊢⁺
            (Cfg.headRight A (ListBlank.append [1] (ListBlank.cons 0 (encLeft L')))
              (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ q) (encRight R))) := by
          bb_steps
        have h2s := walk_A_001 q
          (ListBlank.append [1] (ListBlank.cons 0 (encLeft L'))) (encRight R)
        exact h1s.trans_plus (hmid.trans_star h2s)
      · simp only [stepLD, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        set q := (a + 1) / 3
        have ha : a + 1 = 3 * q + 2 := by omega
        simp only [encode, encLeft_cons, ha, encRight, encRight_addT]
        rw [ListBlank.append_pow_add ([1] : List (Fin 2)) (3 * q) 2]
        have h1s := walk_D_111 q
          (ListBlank.append (([1] : List (Fin 2)) ^ 2) (ListBlank.cons 0 (encLeft L')))
          (encRight R)
        have hmid :
            (Cfg.headLeft D
              (ListBlank.append (([1] : List (Fin 2)) ^ 2) (ListBlank.cons 0 (encLeft L')))
              (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ q) (encRight R))) [target]⊢⁺
            (Cfg.headLeft D (encLeft L')
              (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ 0)
                (ListBlank.cons 0
                  (ListBlank.append (([1] : List (Fin 2)) ^ 2)
                    (ListBlank.append (([0, 0, 1] : List (Fin 2)) ^ q) (encRight R)))))) := by
          simp only [list_pow_succ, list_pow_zero, List.nil_append, List.cons_append]
          bb_steps
        exact h1s.trans_plus hmid

/-! ## Main Acceleration Theorems -/

/-- Every state `s` either advances in `ReachesPlus` to `encode s'` or reaches a halting
configuration of `target`. -/
theorem step_accel (s : State) :
    match next s with
    | some s' => ReachesPlus target (encode s) (encode s')
    | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone := by
  cases s with
  | LD L R => exact stepLD_valid L R
  | D0 L R => exact stepD0_valid L R
  | A L R => exact stepA_valid L R
  | F L R => exact stepF_valid L R

/-- `next` is a valid accelerated transition function for `target` from `start` (0 entry steps). -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next :=
  IsValidAcceleration.of_step (ReachesStar.refl target (init [])) fun s => by
    cases h : next s <;> simpa [h] using step_accel s

/-- `target` halts from the blank tape iff iterating `next` from `start` reaches `none`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

/-! ## Live Halting Witness and Three Infinite Right-End Halting Families -/

/-- Concrete one-step halting witness: `D0 [] [(0, 3)]` halts in 4 raw TM steps. -/
theorem halting_state_witness : next (.D0 [] [(0, 3)]) = none :=
  rfl

private theorem collatzHalts_of_star {s₁ s₂ : State}
    (h1 : CollatzReachesStar next s₁ s₂) (h2 : CollatzHalts next s₂) :
    CollatzHalts next s₁ :=
  CollatzStepsTo.of_reachesStar (res := none) h1 h2

private theorem q2_cycle_step (a r m : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    CollatzReachesStar next
      (.D0 (a :: L) ((r + 5, 2) :: (m + 1, 2) :: R))
      (.D0 ((a + 12) :: L) ((r + 2, 2) :: (m, 2) :: R)) := by
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  have h1 : next (.LD ((2 + 3 * (r + 3) + 1) :: (a + 4) :: L) ((0, 1) :: (m + 1, 2) :: R)) =
      some (.D0 ((a + 4) :: L) ((r + 4, 1) :: (m + 1, 2) :: R)) := by
    have hm : (2 + 3 * (r + 3) + 1) % 3 = 0 := by omega
    have hd : (2 + 3 * (r + 3) + 1) / 3 = r + 4 := by omega
    simp [next, stepLD, hm, hd, addT]
  refine CollatzReachesStar.head h1 ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  have h2 : next (.LD ((2 + 3 * (r + 2) + 1) :: (a + 4 + 4) :: L) ((0, 0) :: (m + 1, 2) :: R)) =
      some (.D0 ((a + 8) :: L) ((r + 3, 0) :: (m + 1, 2) :: R)) := by
    have hm : (2 + 3 * (r + 2) + 1) % 3 = 0 := by omega
    have hd : (2 + 3 * (r + 2) + 1) / 3 = r + 3 := by omega
    simp [next, stepLD, hm, hd, addT, show a + 4 + 4 = a + 8 by omega]
  refine CollatzReachesStar.head h2 ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  refine CollatzReachesStar.head (by rfl) ?_
  have h3 : next (.LD ((2 + 3 * (r + 1) + 1) :: (a + 8 + 4) :: L) ((0, 2) :: (m, 2) :: R)) =
      some (.D0 ((a + 12) :: L) ((r + 2, 2) :: (m, 2) :: R)) := by
    have hm : (2 + 3 * (r + 1) + 1) % 3 = 0 := by omega
    have hd : (2 + 3 * (r + 1) + 1) / 3 = r + 2 := by omega
    simp [next, stepLD, hm, hd, addT, show a + 8 + 4 = a + 12 by omega]
  exact CollatzReachesStar.single h3

private theorem drain_Q2 (t a r m : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    CollatzReachesStar next
      (.D0 (a :: L) ((3 * t + r + 2, 2) :: (t + m, 2) :: R))
      (.D0 ((a + 12 * t) :: L) ((r + 2, 2) :: (m, 2) :: R)) := by
  induction t generalizing a with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact CollatzReachesStar.refl _ _
  | succ t ih =>
    have hstep := q2_cycle_step a (3 * t + r) (t + m) L R
    have hnext := ih (a + 12)
    rw [show 3 * (t + 1) + r + 2 = (3 * t + r) + 5 by omega,
      show (t + 1) + m = (t + m) + 1 by omega,
      show a + 12 * (t + 1) = (a + 12) + 12 * t by omega]
    have htrans : ∀ {x y z : State},
        CollatzReachesStar next x y → CollatzReachesStar next y z →
        CollatzReachesStar next x z := by
      intro x y z ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      unfold CollatzReachesIn at *
      rw [Nat.add_comm, Function.iterate_add_apply, hn₁, hn₂]
    exact htrans hstep hnext

private theorem terminal_Q2_halts (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    CollatzHalts next (.D0 (a :: L) ((2, 2) :: (0, 2) :: R)) := by
  refine CollatzHalts.of_next_eq_some (by rfl) ?_
  refine CollatzHalts.of_next_eq_some (by rfl) ?_
  refine CollatzHalts.of_next_eq_some (by rfl) ?_
  refine CollatzHalts.of_next_eq_some (by rfl) ?_
  refine CollatzHalts.of_next_eq_some (by rfl) ?_
  refine CollatzHalts.of_next_eq_some (by rfl) ?_
  exact CollatzHalts.of_next_eq_none (by rfl)

private theorem q2_tail_halts (t a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) :
    CollatzHalts next (.D0 (a :: L) ((3 * t + 2, 2) :: (t, 2) :: R)) := by
  have h := drain_Q2 t a 0 0 L R
  simp only [Nat.add_zero] at h
  exact collatzHalts_of_star h (terminal_Q2_halts (a + 12 * t) L R)

/-- First infinite right-end halting family: `F [3q + 1, 9q + 1] []` halts for every `q : ℕ`.
At `q = 8`, this yields `F [25, 73] []` on the reachable blank-tape prefix `[73]`. -/
theorem halting_family_mod9_1 (q : ℕ) :
    CollatzHalts next (.F [3 * q + 1, 9 * q + 1] []) := by
  rcases q with _ | t
  · refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    exact CollatzHalts.of_next_eq_none (by rfl)
  · refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h4 : next (.LD [3 * (t + 1) + 1 + 1, 9 * (t + 1) + 1] [(0, 2), (0, 1)]) =
        some (.LD [9 * (t + 1) + 1] [(0, 2), (t + 1, 2), (0, 1)]) := by
      have hm : (3 * (t + 1) + 1 + 1) % 3 = 2 := by omega
      have hd : (3 * (t + 1) + 1 + 1) / 3 = t + 1 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h4 ?_
    have h5 : next (.LD [9 * (t + 1) + 1] [(0, 2), (t + 1, 2), (0, 1)]) =
        some (.A [9 * (t + 1) + 1] [(0, 2), (t + 1, 2), (0, 1)]) := by
      have hm : (9 * (t + 1) + 1) % 3 = 1 := by omega
      simp [next, stepLD, hm]
    refine CollatzHalts.of_next_eq_some h5 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h7 : next (.LD [9 * (t + 1) + 1 + 1] [(0, 1), (t + 1, 2), (0, 1)]) =
        some (.LD [] [(0, 2), (3 * t + 3, 1), (t + 1, 2), (0, 1)]) := by
      have hm : (9 * (t + 1) + 1 + 1) % 3 = 2 := by omega
      have hd : (9 * (t + 1) + 1 + 1) / 3 = 3 * t + 3 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h7 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h12 : next (.LD [2 + 3 * (3 * t + 2) + 1, 2, 1] [(0, 0), (t + 1, 2), (0, 1)]) =
        some (.D0 [2, 1] [(3 * t + 3, 0), (t + 1, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 2) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 2) + 1) / 3 = 3 * t + 3 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h12 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h17 : next (.LD [2 + 3 * (3 * t + 1) + 1, 6, 1] [(0, 2), (t, 2), (0, 1)]) =
        some (.D0 [6, 1] [(3 * t + 2, 2), (t, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 1) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 1) + 1) / 3 = 3 * t + 2 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h17 ?_
    exact q2_tail_halts t 6 [1] [(0, 1)]

/-- Second infinite right-end halting family: `F [3q + 1, 9q + 5] []` halts for every `q : ℕ`. -/
theorem halting_family_mod9_5 (q : ℕ) :
    CollatzHalts next (.F [3 * q + 1, 9 * q + 5] []) := by
  rcases q with _ | t
  · refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    exact CollatzHalts.of_next_eq_none (by rfl)
  · refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h4 : next (.LD [3 * (t + 1) + 1 + 1, 9 * (t + 1) + 5] [(0, 2), (0, 1)]) =
        some (.LD [9 * (t + 1) + 5] [(0, 2), (t + 1, 2), (0, 1)]) := by
      have hm : (3 * (t + 1) + 1 + 1) % 3 = 2 := by omega
      have hd : (3 * (t + 1) + 1 + 1) / 3 = t + 1 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h4 ?_
    have h5 : next (.LD [9 * (t + 1) + 5] [(0, 2), (t + 1, 2), (0, 1)]) =
        some (.LD [] [(0, 2), (3 * t + 4, 2), (t + 1, 2), (0, 1)]) := by
      have hm : (9 * (t + 1) + 5) % 3 = 2 := by omega
      have hd : (9 * (t + 1) + 5) / 3 = 3 * t + 4 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h5 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h10 : next (.LD [2 + 3 * (3 * t + 3) + 1, 2, 1] [(0, 1), (t + 1, 2), (0, 1)]) =
        some (.D0 [2, 1] [(3 * t + 4, 1), (t + 1, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 3) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 3) + 1) / 3 = 3 * t + 4 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h10 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h15 : next (.LD [2 + 3 * (3 * t + 2) + 1, 6, 1] [(0, 0), (t + 1, 2), (0, 1)]) =
        some (.D0 [6, 1] [(3 * t + 3, 0), (t + 1, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 2) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 2) + 1) / 3 = 3 * t + 3 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h15 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h20 : next (.LD [2 + 3 * (3 * t + 1) + 1, 10, 1] [(0, 2), (t, 2), (0, 1)]) =
        some (.D0 [10, 1] [(3 * t + 2, 2), (t, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 1) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 1) + 1) / 3 = 3 * t + 2 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h20 ?_
    exact q2_tail_halts t 10 [1] [(0, 1)]

/-- Third infinite right-end halting family: `F [3q + 1, 9q + 6] []` halts for every `q : ℕ`. -/
theorem halting_family_mod9_6 (q : ℕ) :
    CollatzHalts next (.F [3 * q + 1, 9 * q + 6] []) := by
  rcases q with _ | t
  · refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    exact CollatzHalts.of_next_eq_none (by rfl)
  · refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h4 : next (.LD [3 * (t + 1) + 1 + 1, 9 * (t + 1) + 6] [(0, 2), (0, 1)]) =
        some (.LD [9 * (t + 1) + 6] [(0, 2), (t + 1, 2), (0, 1)]) := by
      have hm : (3 * (t + 1) + 1 + 1) % 3 = 2 := by omega
      have hd : (3 * (t + 1) + 1 + 1) / 3 = t + 1 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h4 ?_
    have h5 : next (.LD [9 * (t + 1) + 6] [(0, 2), (t + 1, 2), (0, 1)]) =
        some (.D0 [] [(3 * t + 5, 2), (t + 1, 2), (0, 1)]) := by
      have hm : (9 * (t + 1) + 6) % 3 = 0 := by omega
      have hd : (9 * (t + 1) + 6) / 3 = 3 * t + 5 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h5 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h10 : next (.LD [2 + 3 * (3 * t + 3) + 1, 4] [(0, 1), (t + 1, 2), (0, 1)]) =
        some (.D0 [4] [(3 * t + 4, 1), (t + 1, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 3) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 3) + 1) / 3 = 3 * t + 4 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h10 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h15 : next (.LD [2 + 3 * (3 * t + 2) + 1, 8] [(0, 0), (t + 1, 2), (0, 1)]) =
        some (.D0 [8] [(3 * t + 3, 0), (t + 1, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 2) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 2) + 1) / 3 = 3 * t + 3 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h15 ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    refine CollatzHalts.of_next_eq_some (by rfl) ?_
    have h20 : next (.LD [2 + 3 * (3 * t + 1) + 1, 12] [(0, 2), (t, 2), (0, 1)]) =
        some (.D0 [12] [(3 * t + 2, 2), (t, 2), (0, 1)]) := by
      have hm : (2 + 3 * (3 * t + 1) + 1) % 3 = 0 := by omega
      have hd : (2 + 3 * (3 * t + 1) + 1) / 3 = 3 * t + 2 := by omega
      simp [next, stepLD, hm, hd, addT]
    refine CollatzHalts.of_next_eq_some h20 ?_
    exact q2_tail_halts t 12 [] [(0, 1)]

end BusyBeaver.M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH
