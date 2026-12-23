/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`

Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`.

Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
reaches $F(1, 0, [], 0, [])$ in 16 raw steps, where:
- $C(a, b, L, r, R)$ has state `C` reading `0` between `(a + 1) :: b :: L` and `1^r 0` + `R`.
- $F(a, b, L, r, R)$ has state `F` reading `0` between `a :: b :: L` and `1^r 0` + `R`.

## Accelerated Transition Rules

```text
C(0, 0, L, r, R)                  -> Halt
C(0, 2k + 1, [], r, R)            -> F(2k + 3, 0, [], r, R)
C(0, 2k + 1, c :: L, r, R)        -> F(2k + 3, c + 1, L, r, R)
C(0, 2k + 2, [], r, R)            -> C(2k, 0, [], 0, (r + 1) :: R)
C(0, 2k + 2, c :: L, r, R)        -> C(2k, c + 1, L, 0, (r + 1) :: R)
C(a + 1, b, L, r, R)              -> F(a, b, L, 0, r :: R)

a' := a + 2 * (r / 2)
F(a, b, L, 2m, [])                -> C(a' + 2, b, L, 0, [])
F(a, b, L, 2m, [0])               -> F(0, b + 1, L, a', [])
F(a, b, L, 2m, 0 :: e :: R)       -> F(a' + 3, b + 1, L, e, R)           (a' even)
F(a, b, L, 2m, 0 :: e :: R)       -> C(2 * (a' / 2), b + 1, L, 0, (e + 1) :: R) (a' odd)
F(a, b, L, 2m, (d + 1) :: R)      -> F(0, b + 1, L, a', d :: R)
F(a, b, L, 2m + 1, [])            -> C(a', b, L, 0, [0])
F(a, b, L, 2m + 1, e :: R)        -> F(0, a' + 1, b :: L, e, R)

Start: F(1, 0, [], 0, []), reached after 16 raw TM steps
```

Contracting every intermediate $C$-chain via structural recursion on $L$ (`exitC`) eliminates
state $C$ completely, yielding a single-constructor high-level transition system
$F_{\mathrm{HL}}(a, b, L, r, R)$ starting at $F_{\mathrm{HL}}(1, 0, [], 0, [])$.

## Hardness

*Hardness class:* Problem S3 — trigger **EQ (depth-two gate)**, growth —, shield partial
(unreachable states include $\mathrm{CR}\,[]\,R$ and all $0::0::L$ configurations).

*Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
non-halting (weak race).

*Hazard:* 232 depth-two visits in $10^7$ steps, $a\in\lbrace 3,4,7,9,11,15 \rbrace$ on 8 of them
($a=1$ halts); $\approx2$ expected halts, 0 observed

*Simulated horizon:* $10^7$ macro-steps (exact)

*Why it is hard:* two-mode halving sweeper; halts iff $L$ drains to $[1,0]$ in $\mathrm{CR}$

See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.
-/

@[expose] public section

namespace BusyBeaver.M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA

open SixState Turing Stack

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-- Symbolic state space for the accelerated transition system of `target`. -/
inductive State where
  /-- State `C` on `0` with left stack `(a + 1) :: b :: L` and right run `1^r 0` + `R`. -/
  | C (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ)
  /-- State `F` on `0` with left stack `a :: b :: L` and right run `1^r 0` + `R`. -/
  | F (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr

/-- Initial symbolic state `F(1, 0, [], 0, [])`, reached from `init []` in 16 raw steps. -/
def start : State := .F 1 0 [] 0 []

/-- Decode a symbolic `State` into a concrete Turing machine configuration. -/
def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b L r R =>
      Cfg.headRight C (encStack ((a + 1) :: b :: L))
        (ListBlank.cons 0
          (ListBlank.append (([1] : List (Fin 2)) ^ r) (ListBlank.cons 0 (encStack R))))
  | .F a b L r R =>
      Cfg.headRight F (encStack (a :: b :: L))
        (ListBlank.cons 0
          (ListBlank.append (([1] : List (Fin 2)) ^ r) (ListBlank.cons 0 (encStack R))))

/-- Accelerated step function (`none` indicates halting, reached only at `C(0, 0, L, r, R)`). -/
def next : State → Option State
  | .C 0 0 _ _ _ => none
  | .C 0 (b + 1) L r R =>
      if b % 2 = 0 then
        List.casesOn L (some (.F (b + 3) 0 [] r R))
          fun c L' => some (.F (b + 3) (c + 1) L' r R)
      else
        List.casesOn L (some (.C (2 * (b / 2)) 0 [] 0 ((r + 1) :: R)))
          fun c L' => some (.C (2 * (b / 2)) (c + 1) L' 0 ((r + 1) :: R))
  | .C (a + 1) b L r R => some (.F a b L 0 (r :: R))
  | .F a b L r R =>
      let a' := a + 2 * (r / 2)
      if r % 2 = 0 then
        match R with
        | [] => some (.C (a' + 2) b L 0 [])
        | 0 :: [] => some (.F 0 (b + 1) L a' [])
        | 0 :: e :: R' =>
            if a' % 2 = 0 then
              some (.F (a' + 3) (b + 1) L e R')
            else
              some (.C (2 * (a' / 2)) (b + 1) L 0 ((e + 1) :: R'))
        | (d + 1) :: R' => some (.F 0 (b + 1) L a' (d :: R'))
      else
        List.casesOn R (some (.C a' b L 0 [0]))
          fun e R' => some (.F 0 (a' + 1) (b :: L) e R')

/-! ## Stack Encoding Helpers -/

private def encRightTail (r : ℕ) (R : List ℕ) : ListBlank (Fin 2) :=
  ListBlank.append (([1] : List (Fin 2)) ^ r) (ListBlank.cons 0 (encStack R))

private theorem encStack_cons_one (L : List ℕ) :
    ListBlank.cons 1 (encStack L) = encStack (bumpHead L) := by
  cases L with
  | nil => simp [bumpHead, encStack]
  | cons c L' =>
    simp only [bumpHead, encStack, ListBlank.append_pow_succ,
      ListBlank.append_cons, ListBlank.append_nil]

private theorem cons_one_encRightTail (r : ℕ) (R : List ℕ) :
    ListBlank.cons 1 (encRightTail r R) = encStack (r :: R) := by
  simp only [encRightTail, encStack, ListBlank.append_pow_succ,
    ListBlank.append_cons, ListBlank.append_nil]

private theorem encStack_zero_cons (R : List ℕ) :
    encStack (0 :: R) = ListBlank.cons 1 (ListBlank.cons 0 (encStack R)) := by
  simp [encStack]

private theorem encStack_succ_cons (d : ℕ) (R : List ℕ) :
    encStack ((d + 1) :: R) = ListBlank.cons 1 (encStack (d :: R)) := by
  simp [encStack, ListBlank.append_pow_succ]

/-! ## Inductive Walk and Peel Loops -/

private theorem walk_E (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1] : List (Fin 2)) ^ k)) <{{E}} r) [target]⊢*
      (l <{{E}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 :
        ((l <+ (([1] : List (Fin 2)) ^ (k + 1))) <{{E}} r) [target]⊢⁺
          ((l <+ (([1] : List (Fin 2)) ^ k)) <{{E}} ([1] +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l ([1] +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star

private theorem loop_F_peel_two (k a : ℕ) (L : List ℕ) (m : ℕ) (r : ListBlank (Fin 2)) :
    (Cfg.headRight F (encStack (a :: L))
      (ListBlank.cons 0 ((([1] : List (Fin 2)) ^ (2 * k + m)) +> r))) [target]⊢*
      (Cfg.headRight F (encStack ((a + 2 * k) :: L))
        (ListBlank.cons 0 ((([1] : List (Fin 2)) ^ m) +> r))) := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    bb_refl
  | succ k ih =>
    rw [show 2 * (k + 1) + m = 2 + (2 * k + m) by omega,
      ListBlank.append_pow_add [1] 2 (2 * k + m) r]
    have h1 :
        (Cfg.headRight F (encStack (a :: L))
          (ListBlank.cons 0 (([1] : List (Fin 2)) ^ 2 +>
            ((([1] : List (Fin 2)) ^ (2 * k + m)) +> r)))) [target]⊢⁺
          (Cfg.headRight F (encStack ((a + 2) :: L))
            (ListBlank.cons 0 ((([1] : List (Fin 2)) ^ (2 * k + m)) +> r))) := by
      simp only [encStack]
      rw [show a + 2 + 1 = 2 + (a + 1) by omega, ListBlank.append_pow_add _ 2 (a + 1)]
      change (Cfg.headRight F _ (ListBlank.cons 0 ([1, 1] +> _))) [target]⊢⁺
        Cfg.headRight F ([1, 1] +> _) _
      bb_steps
    have h2 := ih (a + 2)
    rw [show a + 2 + 2 * k = a + 2 * (k + 1) by omega] at h2
    exact (h1.trans_star h2).to_star

/-! ## Shared Block-Shift and Parity-Peel Lemmas -/

private theorem f_zero_one_gen (a : ℕ) (L : List ℕ) (r_tail : ListBlank (Fin 2)) :
    (Cfg.headRight F (encStack (a :: L))
      (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 r_tail)))) [target]⊢⁺
      (Cfg.headRight F (encStack (0 :: bumpHead L))
        (ListBlank.cons 0 ((([1] : List (Fin 2)) ^ a) +> (ListBlank.cons 0 r_tail)))) := by
  have h_pre :
      (Cfg.headRight F (encStack (a :: L))
        (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 r_tail)))) [target]⊢⁺
        ((((encStack L).cons 0) <+ (([1] : List (Fin 2)) ^ (2 + (a + 1)))) <{{E}}
          (ListBlank.cons 0 r_tail)) := by
    simp only [encStack]
    rw [ListBlank.append_pow_add _ 2 (a + 1)]
    change _ [target]⊢⁺ (([1, 1] +> _) <{{E}} _)
    bb_steps
  have h_walk := walk_E (2 + (a + 1)) ((encStack L).cons 0) (ListBlank.cons 0 r_tail)
  have h_post :
      (((encStack L).cons 0) <{{E}}
        ((([1] : List (Fin 2)) ^ (2 + (a + 1))) +> (ListBlank.cons 0 r_tail))) [target]⊢⁺
        (Cfg.headRight F (encStack (0 :: bumpHead L))
          (ListBlank.cons 0 ((([1] : List (Fin 2)) ^ a) +> (ListBlank.cons 0 r_tail)))) := by
    rw [show 2 + (a + 1) = 3 + a by omega, ListBlank.append_pow_add _ 3 a]
    simp only [encStack, Nat.zero_add, list_pow_one]
    rw [← encStack_cons_one L]
    change (_ <{{E}} ([1, 1, 1] +> _)) [target]⊢⁺ _
    bb_steps
  exact (h_pre.trans_star h_walk).trans h_post

private theorem a_zero_to_f_peel (a : ℕ) (L R_rest : List ℕ) :
    (Cfg.headRight A (encStack ((a + 1) :: L))
      (ListBlank.cons 0 (encStack (0 :: R_rest)))) [target]⊢⁺
      (Cfg.headRight F (encStack (0 :: bumpHead L))
        (ListBlank.cons 0
          ((([1] : List (Fin 2)) ^ a) +>
            (ListBlank.cons 0 (ListBlank.cons 0 (encStack R_rest)))))) := by
  have h_pre :
      (Cfg.headRight A (encStack ((a + 1) :: L))
        (ListBlank.cons 0 (encStack (0 :: R_rest)))) [target]⊢⁺
        ((((encStack L).cons 0) <+ (([1] : List (Fin 2)) ^ (1 + (a + 2)))) <{{E}}
          (ListBlank.cons 0 (ListBlank.cons 0 (encStack R_rest)))) := by
    simp only [encStack, Nat.zero_add, list_pow_one]
    rw [ListBlank.append_pow_add _ 1 (a + 2)]
    change _ [target]⊢⁺ (([1] +> _) <{{E}} _)
    bb_steps
  have h_walk :=
    walk_E (1 + (a + 2)) ((encStack L).cons 0)
      (ListBlank.cons 0 (ListBlank.cons 0 (encStack R_rest)))
  have h_post :
      (((encStack L).cons 0) <{{E}}
        ((([1] : List (Fin 2)) ^ (1 + (a + 2))) +>
          (ListBlank.cons 0 (ListBlank.cons 0 (encStack R_rest))))) [target]⊢⁺
        (Cfg.headRight F (encStack (0 :: bumpHead L))
          (ListBlank.cons 0
            ((([1] : List (Fin 2)) ^ a) +>
              (ListBlank.cons 0 (ListBlank.cons 0 (encStack R_rest)))))) := by
    rw [show 1 + (a + 2) = 3 + a by omega, ListBlank.append_pow_add _ 3 a]
    simp only [encStack, Nat.zero_add, list_pow_one]
    rw [← encStack_cons_one L]
    change (_ <{{E}} ([1, 1, 1] +> _)) [target]⊢⁺ _
    bb_steps
  exact (h_pre.trans_star h_walk).trans h_post

private theorem a_zero_peel_even (k e : ℕ) (L R : List ℕ) :
    (Cfg.headRight A (encStack ((2 * k + 1) :: L))
      (ListBlank.cons 0 (encStack (0 :: e :: R)))) [target]⊢⁺
      (Cfg.headRight F (encStack ((2 * k + 3) :: bumpHead L))
        (ListBlank.cons 0 (encRightTail e R))) := by
  have h1 := a_zero_to_f_peel (2 * k) L (e :: R)
  have h2 :=
    loop_F_peel_two k 0 (bumpHead L) 0
      (ListBlank.cons 0 (ListBlank.cons 0 (encStack (e :: R))))
  simp only [Nat.zero_add, list_pow_zero, ListBlank.append_nil] at h2
  have h3 :
      (Cfg.headRight F (encStack ((2 * k) :: bumpHead L))
        (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (encStack (e :: R)))))) [target]⊢⁺
        (Cfg.headRight F (encStack ((2 * k + 3) :: bumpHead L))
          (ListBlank.cons 0 (encRightTail e R))) := by
    rw [← cons_one_encRightTail e R]
    simp only [encStack]
    rw [show 2 * k + 3 + 1 = 3 + (2 * k + 1) by omega,
      ListBlank.append_pow_add _ 3 (2 * k + 1)]
    change _ [target]⊢⁺ Cfg.headRight F ([1, 1, 1] +> _) _
    bb_steps
  exact (h1.trans_star h2).trans h3

private theorem a_zero_peel_odd_shift (k e : ℕ) (L R : List ℕ) :
    (Cfg.headRight A (encStack ((2 * k + 2) :: L))
      (ListBlank.cons 0 (encStack (0 :: e :: R)))) [target]⊢⁺
      (Cfg.headRight C (encStack ((2 * k + 1) :: bumpHead L))
        (ListBlank.cons 0 (encRightTail 0 ((e + 1) :: R)))) := by
  have h1 := a_zero_to_f_peel (2 * k + 1) L (e :: R)
  have h2 :=
    loop_F_peel_two k 0 (bumpHead L) 1
      (ListBlank.cons 0 (ListBlank.cons 0 (encStack (e :: R))))
  simp only [Nat.zero_add, list_pow_one] at h2
  have h3 :
      (Cfg.headRight F (encStack ((2 * k) :: bumpHead L))
        (ListBlank.cons 0
          ([1] +> (ListBlank.cons 0 (ListBlank.cons 0 (encStack (e :: R))))))) [target]⊢⁺
        (Cfg.headRight C (encStack ((2 * k + 1) :: bumpHead L))
          (ListBlank.cons 0 (encRightTail 0 ((e + 1) :: R)))) := by
    simp only [encRightTail, list_pow_zero, ListBlank.append_nil, encStack_succ_cons]
    simp only [encStack, ListBlank.append_pow_succ]
    bb_steps
  exact (h1.trans_star h2).trans h3

/-! ## Local Mode Rules -/

private theorem halt_C_zero_zero (L : List ℕ) (r : ℕ) (R : List ℕ) :
    ∃ cfg', ReachesStar target (encode (.C 0 0 L r R)) cfg' ∧ (step target cfg').isNone := by
  refine ⟨Cfg.headRight D (encStack (bumpHead L))
    (ListBlank.cons 0 ([1, 0, 1, 1] +> encRightTail r R)), ?_, ?_⟩
  · have h :
        ReachesPlus target (encode (.C 0 0 L r R))
          (Cfg.headRight D (encStack (bumpHead L))
            (ListBlank.cons 0 ([1, 0, 1, 1] +> encRightTail r R))) := by
      change (Cfg.headRight C (encStack (1 :: 0 :: L))
        (ListBlank.cons 0 (encRightTail r R))) [target]⊢⁺ _
      simp only [encStack, Nat.zero_add, list_pow_succ, list_pow_zero]
      rw [← encStack_cons_one L]
      bb_steps
    exact h.to_star
  · bb_halt

private theorem rule_C_zero_even (k : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (encode (.C 0 (2 * k + 1) L r R)) [target]⊢⁺
      (Cfg.headRight F (encStack ((2 * k + 3) :: bumpHead L))
        (ListBlank.cons 0 (encRightTail r R))) := by
  have h1 :
      (encode (.C 0 (2 * k + 1) L r R)) [target]⊢⁺
        (Cfg.headRight A (encStack ((2 * k + 1) :: L))
          (ListBlank.cons 0 (encStack (0 :: r :: R)))) := by
    change (Cfg.headRight C (encStack (1 :: (2 * k + 1) :: L))
      (ListBlank.cons 0 (encRightTail r R))) [target]⊢⁺ _
    rw [encStack_zero_cons, ← cons_one_encRightTail r R]
    simp only [encStack, list_pow_succ, list_pow_zero]
    bb_steps
  exact h1.trans (a_zero_peel_even k r L R)

private theorem rule_C_zero_odd (k : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (encode (.C 0 (2 * k + 2) L r R)) [target]⊢⁺
      (Cfg.headRight C (encStack ((2 * k + 1) :: bumpHead L))
        (ListBlank.cons 0 (encRightTail 0 ((r + 1) :: R)))) := by
  have h1 :
      (encode (.C 0 (2 * k + 2) L r R)) [target]⊢⁺
        (Cfg.headRight A (encStack ((2 * k + 2) :: L))
          (ListBlank.cons 0 (encStack (0 :: r :: R)))) := by
    change (Cfg.headRight C (encStack (1 :: (2 * k + 2) :: L))
      (ListBlank.cons 0 (encRightTail r R))) [target]⊢⁺ _
    rw [encStack_zero_cons, ← cons_one_encRightTail r R]
    simp only [encStack, list_pow_succ, list_pow_zero]
    bb_steps
  exact h1.trans (a_zero_peel_odd_shift k r L R)

private theorem rule_C_succ (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) :
    (encode (.C (a + 1) b L r R)) [target]⊢⁺ (encode (.F a b L 0 (r :: R))) := by
  change (Cfg.headRight C (encStack ((a + 2) :: b :: L))
    (ListBlank.cons 0 (encRightTail r R))) [target]⊢⁺
    Cfg.headRight F (encStack (a :: b :: L))
      (ListBlank.cons 0 (encRightTail 0 (r :: R)))
  simp only [encRightTail, list_pow_zero, ListBlank.append_nil]
  rw [← cons_one_encRightTail r R]
  simp only [encStack]
  rw [show a + 2 + 1 = 3 + a by omega, ListBlank.append_pow_add [1] 3 a,
    ListBlank.append_pow_succ [1] a]
  change (Cfg.headRight C ([1, 1, 1] +> _) _) [target]⊢⁺ _
  bb_steps

private theorem rule_F_zero_nil (a b : ℕ) (L : List ℕ) :
    (encode (.F a b L 0 [])) [target]⊢⁺ (encode (.C (a + 2) b L 0 [])) := by
  simp only [encode, list_pow_zero, ListBlank.append_nil, encStack]
  rw [show a + 2 + 1 + 1 = 3 + (a + 1) by omega, ListBlank.append_pow_add [1] 3 (a + 1)]
  change _ [target]⊢⁺ Cfg.headRight C ([1, 1, 1] +> _) _
  bb_steps

private theorem rule_F_zero_zero_nil (a b : ℕ) (L : List ℕ) :
    (encode (.F a b L 0 [0])) [target]⊢⁺ (encode (.F 0 (b + 1) L a [])) := by
  have h0 : encStack [0] = ListBlank.cons 1 default := by simp [encStack]
  change (Cfg.headRight F (encStack (a :: b :: L))
    (ListBlank.cons 0 (ListBlank.append ([] : List (Fin 2))
      (ListBlank.cons 0 (encStack [0]))))) [target]⊢⁺
    Cfg.headRight F (encStack (0 :: bumpHead (b :: L)))
      (ListBlank.cons 0 ((([1] : List (Fin 2)) ^ a) +> (ListBlank.cons 0 default)))
  rw [ListBlank.append_nil, h0]
  exact f_zero_one_gen a (b :: L) default

private theorem rule_F_zero_zero_cons_even (k b e : ℕ) (L R : List ℕ) :
    (encode (.F (2 * k) b L 0 (0 :: e :: R))) [target]⊢⁺
      (encode (.F (2 * k + 3) (b + 1) L e R)) := by
  have h1 :
      (encode (.F (2 * k) b L 0 (0 :: e :: R))) [target]⊢⁺
        (Cfg.headRight A (encStack ((2 * k + 1) :: b :: L))
          (ListBlank.cons 0 (encStack (0 :: e :: R)))) := by
    change (Cfg.headRight F (encStack ((2 * k) :: b :: L))
      (ListBlank.cons 0 (encRightTail 0 (0 :: e :: R)))) [target]⊢⁺ _
    simp only [encRightTail, list_pow_zero, ListBlank.append_nil, encStack,
      Nat.zero_add, list_pow_one, ListBlank.append_pow_succ]
    bb_steps
  exact h1.trans (a_zero_peel_even k e (b :: L) R)

private theorem rule_F_zero_zero_cons_odd (k b e : ℕ) (L R : List ℕ) :
    (encode (.F (2 * k + 1) b L 0 (0 :: e :: R))) [target]⊢⁺
      (encode (.C (2 * k) (b + 1) L 0 ((e + 1) :: R))) := by
  have h1 :
      (encode (.F (2 * k + 1) b L 0 (0 :: e :: R))) [target]⊢⁺
        (Cfg.headRight A (encStack ((2 * k + 2) :: b :: L))
          (ListBlank.cons 0 (encStack (0 :: e :: R)))) := by
    change (Cfg.headRight F (encStack ((2 * k + 1) :: b :: L))
      (ListBlank.cons 0 (encRightTail 0 (0 :: e :: R)))) [target]⊢⁺ _
    simp only [encRightTail, list_pow_zero, ListBlank.append_nil, encStack,
      Nat.zero_add, list_pow_one, ListBlank.append_pow_succ]
    bb_steps
  exact h1.trans (a_zero_peel_odd_shift k e (b :: L) R)

private theorem rule_F_zero_succ (a b d : ℕ) (L R : List ℕ) :
    (encode (.F a b L 0 ((d + 1) :: R))) [target]⊢⁺
      (encode (.F 0 (b + 1) L a (d :: R))) := by
  change (Cfg.headRight F (encStack (a :: b :: L))
    (ListBlank.cons 0 (encRightTail 0 ((d + 1) :: R)))) [target]⊢⁺
    Cfg.headRight F (encStack (0 :: bumpHead (b :: L)))
      (ListBlank.cons 0 (encRightTail a (d :: R)))
  simp only [encRightTail, list_pow_zero, ListBlank.append_nil, encStack_succ_cons]
  exact f_zero_one_gen a (b :: L) (encStack (d :: R))

private theorem rule_F_one_nil (a b : ℕ) (L : List ℕ) :
    (encode (.F a b L 1 [])) [target]⊢⁺ (encode (.C a b L 0 [0])) := by
  simp only [encode, list_pow_one, list_pow_zero, ListBlank.append_nil,
    encStack, Nat.zero_add]
  bb_steps

private theorem rule_F_one_cons (a b e : ℕ) (L R : List ℕ) :
    (encode (.F a b L 1 (e :: R))) [target]⊢⁺
      (encode (.F 0 (a + 1) (b :: L) e R)) := by
  change (Cfg.headRight F (encStack (a :: b :: L))
    (ListBlank.cons 0 (encRightTail 1 (e :: R)))) [target]⊢⁺
    Cfg.headRight F (encStack (0 :: (a + 1) :: b :: L))
      (ListBlank.cons 0 (encRightTail e R))
  simp only [encRightTail, list_pow_one]
  rw [← cons_one_encRightTail e R]
  simp only [encRightTail, encStack, Nat.zero_add, list_pow_one, ListBlank.append_pow_succ]
  bb_steps

/-! ## Accelerated Step Verification -/

private theorem init_reaches_start : ReachesStar target (init []) (encode start) := by
  have h : ReachesPlus target (init []) (encode start) := by
    simp only [start, encode, encStack, list_pow_succ, list_pow_zero]
    bb_steps
  exact h.to_star

/-- `next` is a valid accelerated transition function for `target` from `start`. -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by
  refine IsValidAcceleration.of_step init_reaches_start fun s => ?_
  rcases s with ⟨_ | a, b, L, r, R⟩ | ⟨a, b, L, r, R⟩
  · rcases b with _ | b
    · exact halt_C_zero_zero L r R
    · by_cases hb : b % 2 = 0
      · have hbe : b + 1 = 2 * (b / 2) + 1 := by omega
        have h1 := rule_C_zero_even (b / 2) L r R
        rw [← hbe, show 2 * (b / 2) + 3 = b + 3 by omega] at h1
        rcases L with _ | ⟨c, L'⟩
        · simpa only [next, hb, ↓reduceIte, bumpHead, encode, encRightTail] using h1
        · simpa only [next, hb, ↓reduceIte, bumpHead, encode, encRightTail] using h1
      · have hbo : b + 1 = 2 * (b / 2) + 2 := by omega
        have h1 := rule_C_zero_odd (b / 2) L r R
        rw [← hbo] at h1
        rcases L with _ | ⟨c, L'⟩
        · simpa only [next, hb, ↓reduceIte, bumpHead, encode, encRightTail] using h1
        · simpa only [next, hb, ↓reduceIte, bumpHead, encode, encRightTail] using h1
  · simp only [next]
    exact rule_C_succ a b L r R
  · by_cases hr : r % 2 = 0
    · have hre : r = 2 * (r / 2) + 0 := by omega
      have h_peel :
          ReachesStar target (encode (.F a b L r R))
            (encode (.F (a + 2 * (r / 2)) b L 0 R)) := by
        simpa only [encode, ← hre] using
          loop_F_peel_two (r / 2) a (b :: L) 0 (ListBlank.cons 0 (encStack R))
      rcases R with _ | ⟨_ | d, R'⟩
      · simp only [next, hr, ↓reduceIte]
        exact h_peel.trans_plus (rule_F_zero_nil (a + 2 * (r / 2)) b L)
      · rcases R' with _ | ⟨e, R''⟩
        · simp only [next, hr, ↓reduceIte]
          exact h_peel.trans_plus (rule_F_zero_zero_nil (a + 2 * (r / 2)) b L)
        · by_cases ha : (a + 2 * (r / 2)) % 2 = 0
          · have hae : a + 2 * (r / 2) = 2 * ((a + 2 * (r / 2)) / 2) := by omega
            simp only [next, hr, ha, ↓reduceIte]
            have h2 := rule_F_zero_zero_cons_even ((a + 2 * (r / 2)) / 2) b e L R''
            rw [← hae] at h2
            exact h_peel.trans_plus h2
          · have hao : a + 2 * (r / 2) = 2 * ((a + 2 * (r / 2)) / 2) + 1 := by omega
            simp only [next, hr, ha, ↓reduceIte]
            have h2 := rule_F_zero_zero_cons_odd ((a + 2 * (r / 2)) / 2) b e L R''
            rw [← hao] at h2
            exact h_peel.trans_plus h2
      · simp only [next, hr, ↓reduceIte]
        exact h_peel.trans_plus (rule_F_zero_succ (a + 2 * (r / 2)) b d L R')
    · have hro : r = 2 * (r / 2) + 1 := by omega
      have h_peel :
          ReachesStar target (encode (.F a b L r R))
            (encode (.F (a + 2 * (r / 2)) b L 1 R)) := by
        simpa only [encode, ← hro] using
          loop_F_peel_two (r / 2) a (b :: L) 1 (ListBlank.cons 0 (encStack R))
      rcases R with _ | ⟨e, R'⟩
      · simp only [next, hr, ↓reduceIte]
        exact h_peel.trans_plus (rule_F_one_nil (a + 2 * (r / 2)) b L)
      · simp only [next, hr, ↓reduceIte]
        exact h_peel.trans_plus (rule_F_one_cons (a + 2 * (r / 2)) b e L R')

/-- `target` halts from the blank tape iff iterating `next` from `start` reaches `none`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

/-! ## High-Level Acceleration -/

/-- Reduced single-constructor state space $F_{\mathrm{HL}}(a, b, L, r, R)$ eliminating state
`C`. -/
inductive HighLevelState where
  /-- State `F` on `0` with left stack `a :: b :: L` and right run `1^r 0` + `R`. -/
  | F (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ)
  deriving DecidableEq, Repr

/-- Initial high-level state $F_{\mathrm{HL}}(1, 0, [], 0, [])$. -/
def highLevelStart : HighLevelState := .F 1 0 [] 0 []

/-- Embed a `HighLevelState` into `State`. -/
def toState : HighLevelState → State
  | .F a b L r R => .F a b L r R

/-- Decode a `HighLevelState` into a concrete Turing machine configuration. -/
def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)

/-- Contract intermediate `C(a, b, L, r, R)` steps until re-entering `F` or halting. -/
def exitC (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : Option HighLevelState :=
  List.rec
    (fun a b r R =>
      if a ≥ 1 then some (.F (a - 1) b [] 0 (r :: R))
      else if b = 0 then none
      else
        let b' := b - 1
        if b' % 2 = 0 then some (.F (b' + 3) 0 [] r R)
        else if b' = 1 then none
        else some (.F (2 * (b' / 2) - 1) 0 [] 0 (0 :: (r + 1) :: R)))
    (fun c L' ih a b r R =>
      if a ≥ 1 then some (.F (a - 1) b (c :: L') 0 (r :: R))
      else if b = 0 then none
      else
        let b' := b - 1
        if b' % 2 = 0 then some (.F (b' + 3) (c + 1) L' r R)
        else if b' = 1 then ih 0 (c + 1) 0 ((r + 1) :: R)
        else some (.F (2 * (b' / 2) - 1) (c + 1) L' 0 (0 :: (r + 1) :: R)))
    L a b r R

/-- High-level accelerated transition function on $F_{\mathrm{HL}}(a, b, L, r, R)$. -/
def highLevelNext : HighLevelState → Option HighLevelState
  | .F a b L r R =>
    let a' := a + 2 * (r / 2)
    if r % 2 = 0 then
      List.casesOn R (exitC (a' + 2) b L 0 []) fun d R' =>
        if d = 0 then
          List.casesOn R' (some (.F 0 (b + 1) L a' [])) fun e R'' =>
            if a' % 2 = 0 then
              some (.F (a' + 3) (b + 1) L e R'')
            else
              exitC (2 * (a' / 2)) (b + 1) L 0 ((e + 1) :: R'')
        else
          some (.F 0 (b + 1) L a' ((d - 1) :: R'))
    else
      List.casesOn R (exitC a' b L 0 [0]) fun e R' =>
        some (.F 0 (a' + 1) (b :: L) e R')

private theorem stepsTo_exitC (L : List ℕ) :
    ∀ (a b r : ℕ) (R : List ℕ),
      CollatzStepsTo next (.C a b L r R) ((exitC a b L r R).map toState) := by
  induction L with
  | nil =>
    intro a b r R
    unfold exitC
    by_cases ha : a ≥ 1
    · simp only [ha, ↓reduceIte, Option.map_some, toState]
      refine CollatzStepsTo.of_eq ?_
      rw [show a = (a - 1) + 1 by omega]
      rfl
    · have ha0 : a = 0 := by omega
      subst ha0
      simp only [ha, ↓reduceIte]
      rcases b with _ | b'
      · exact CollatzStepsTo.of_eq rfl
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hb0 : b' % 2 = 0
        · simp only [hb0, ↓reduceIte, Option.map_some, toState]
          exact CollatzStepsTo.of_eq (by simp [next, hb0])
        · by_cases hb1 : b' = 1
          · subst hb1
            simp only [hb0, ↓reduceIte, Option.map_none]
            exact CollatzStepsTo.head rfl (CollatzStepsTo.of_eq rfl)
          · simp only [hb0, hb1, ↓reduceIte, Option.map_some, toState]
            have hstep1 : next (.C 0 (b' + 1) [] r R) =
                some (.C (2 * (b' / 2)) 0 [] 0 ((r + 1) :: R)) := by
              simp [next, hb0]
            have hstep2 : next (.C (2 * (b' / 2)) 0 [] 0 ((r + 1) :: R)) =
                some (.F (2 * (b' / 2) - 1) 0 [] 0 (0 :: (r + 1) :: R)) := by
              rw [show 2 * (b' / 2) = (2 * (b' / 2) - 1) + 1 by omega]
              rfl
            exact CollatzStepsTo.head hstep1 (CollatzStepsTo.of_eq hstep2)
  | cons c L' ihL =>
    intro a b r R
    unfold exitC
    by_cases ha : a ≥ 1
    · simp only [ha, ↓reduceIte, Option.map_some, toState]
      refine CollatzStepsTo.of_eq ?_
      rw [show a = (a - 1) + 1 by omega]
      rfl
    · have ha0 : a = 0 := by omega
      subst ha0
      simp only [ha, ↓reduceIte]
      rcases b with _ | b'
      · exact CollatzStepsTo.of_eq rfl
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hb0 : b' % 2 = 0
        · simp only [hb0, ↓reduceIte, Option.map_some, toState]
          exact CollatzStepsTo.of_eq (by simp [next, hb0])
        · by_cases hb1 : b' = 1
          · subst hb1
            simp only [hb0, ↓reduceIte]
            exact CollatzStepsTo.head rfl (ihL 0 (c + 1) 0 ((r + 1) :: R))
          · simp only [hb0, hb1, ↓reduceIte, Option.map_some, toState]
            have hstep1 : next (.C 0 (b' + 1) (c :: L') r R) =
                some (.C (2 * (b' / 2)) (c + 1) L' 0 ((r + 1) :: R)) := by
              simp [next, hb0]
            have hstep2 : next (.C (2 * (b' / 2)) (c + 1) L' 0 ((r + 1) :: R)) =
                some (.F (2 * (b' / 2) - 1) (c + 1) L' 0 (0 :: (r + 1) :: R)) := by
              rw [show 2 * (b' / 2) = (2 * (b' / 2) - 1) + 1 by omega]
              rfl
            exact CollatzStepsTo.head hstep1 (CollatzStepsTo.of_eq hstep2)

/-- `highLevelStart`, `highLevelEncode`, and `highLevelNext` form a valid acceleration of
`target`. -/
theorem is_valid_highLevel_acceleration :
    IsValidAcceleration target highLevelStart highLevelEncode highLevelNext := by
  refine is_valid_acceleration.of_collatz (embed := toState)
    (CollatzReachesStar.refl next start) ?_
  rintro ⟨a, b, L, r, R⟩
  simp only [toState, highLevelNext]
  by_cases hr : r % 2 = 0
  · simp only [hr, ↓reduceIte]
    rcases R with _ | ⟨_ | d, R'⟩
    · exact CollatzStepsTo.head (by simp [next, hr]) (stepsTo_exitC L _ b 0 [])
    · rcases R' with _ | ⟨e, R''⟩
      · exact CollatzStepsTo.of_eq (by simp [next, hr, toState])
      · by_cases ha' : (a + 2 * (r / 2)) % 2 = 0
        · simp only [↓reduceIte, ha', Option.map_some, toState]
          exact CollatzStepsTo.of_eq (by simp [next, hr, ha'])
        · simp only [↓reduceIte, ha']
          exact CollatzStepsTo.head (by simp [next, hr]; omega)
            (stepsTo_exitC L (2 * ((a + 2 * (r / 2)) / 2)) (b + 1) 0 ((e + 1) :: R''))
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Option.map_some, toState]
      exact CollatzStepsTo.of_eq (by simp [next, hr])
  · simp only [hr, ↓reduceIte]
    rcases R with _ | ⟨e, R'⟩
    · exact CollatzStepsTo.head (by simp [next, hr]) (stepsTo_exitC L _ b 0 [0])
    · exact CollatzStepsTo.of_eq (by simp [next, hr, toState])

/-- `target` halts from the blank tape iff `highLevelNext` halts from `highLevelStart`. -/
theorem isHalt_iff_highLevel_acceleration :
    IsHalt target ↔ CollatzHalts highLevelNext highLevelStart :=
  is_valid_highLevel_acceleration.isHalt_iff

/-- The initial acceleration `next` halts from `start` iff `highLevelNext` halts from
`highLevelStart`. -/
theorem acceleration_iff_highLevel_acceleration :
    CollatzHalts next start ↔ CollatzHalts highLevelNext highLevelStart :=
  is_valid_acceleration.collatzHalts_iff is_valid_highLevel_acceleration

/-! ## Cycle-Level Acceleration

Every drain of the left stack starts at a configuration $C(0, 2, L, 0, [0])$, and on such
configurations every entry of $L$ is odd. One *cycle* runs from one of them to the next:

1. **Cascade.** From $B_0 = 2$, while $B$ is even, pop $c$ from $L$, push $B / 2$ onto the right
   stack, and continue from $c + B / 2$ (once $L$ is empty, $c = -1$: continue from $B / 2 - 1$).
   The machine halts if $B$ reaches $0$.
2. **Exit.** At the first odd $B$ the machine moves to $F(B + 2, b, L', 0, R)$, where $b$ is the
   next popped entry plus one, or $0$.
3. **Sweep.** Every register value met by the sweep is odd, so it is a pure shift that writes the
   pushed values back onto $L$ in reverse order, with the last one decremented.

With $c_i = L[i]$ (and $c_i = -1$ past the end), $B_{i+1} = c_i + B_i / 2$, and $J$ the first
index with $B_{J+1}$ odd, the next left stack is
$[B_1 / 2, \dots, B_{J-1} / 2, B_J / 2 - 1, B_{J+1} + 2, c_{J+1} + 2, c_{J+2}, \dots]$.

Writing $V(L) = \sum_i c_i 2^i + 2^{|L|}$ (`cycleValue`), each cascade step halves
$B + 2 V(L)$, so the machine halts during the cycle exactly when $1 + V(L)$ is a power of two
(`cycleNext_eq_none_iff`). The first chain start, $L = [5, 5, 1]$, is reached after 44 accelerated
steps, so `target` halts iff the orbit of $[5, 5, 1]$ under `cycleNext` contains a stack with
$1 + V(L)$ a power of two (`isHalt_iff_exists_pow_two`).
-/

/-- The cascade once the left stack is empty: $B \mapsto B / 2 - 1$ while $B$ is even. Returns
`none` when the machine halts ($B \le 2$ even). -/
def cycleCascadeNil (B : ℕ) (R : List ℕ) : Option (ℕ × List ℕ × List ℕ) :=
  if B % 2 = 1 then some (B, [], R)
  else if h : B ≤ 2 then none
  else cycleCascadeNil (B / 2 - 1) (B / 2 :: R)
termination_by B
decreasing_by omega

/-- The cascade from $C(0, B, L, 0, R)$: while $B$ is even, pop $c$ from $L$, push $B / 2$ onto
$R$, and continue from $c + B / 2$. Returns the first $C(0, B', L', 0, R')$ with $B'$ odd, or
`none` if the machine halts first. -/
def cycleCascade : ℕ → List ℕ → List ℕ → Option (ℕ × List ℕ × List ℕ)
  | B, [], R => cycleCascadeNil B R
  | B, c :: L, R =>
    if B % 2 = 1 then some (B, c :: L, R) else cycleCascade (c + B / 2) L (B / 2 :: R)

/-- The value the exit step places in `b`: the next popped entry plus one, or `0`. -/
def cycleExitB : List ℕ → ℕ
  | [] => 0
  | c :: _ => c + 1

/-- The sweep as a shift register: $F(0, b, L, r, e :: R) \to F(0, r, b :: L, e, R)$ while $r$ is
odd. Returns the final `(b, L, r)` once `R` is empty. -/
def cycleShift : ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × ℕ
  | b, r, [], L => (b, L, r)
  | b, r, e :: R, L => cycleShift r e R (b :: L)

/-- Every register value the sweep meets before the last entry of `R` is odd. -/
def CycleShiftOK : ℕ → List ℕ → Prop
  | _, [] => True
  | r, e :: R => r % 2 = 1 ∧ CycleShiftOK e R

/-- The left stack at the next chain start, or `none` if the machine halts during the cycle. -/
def cycleList (L : List ℕ) : Option (List ℕ) :=
  match cycleCascade 2 L [0] with
  | none => none
  | some (_, _, []) => none
  | some (B, Lr, h :: R) =>
    some (cycleShift (cycleExitB Lr + 1) (B + 2) ((h - 1) :: R) Lr.tail).2.1

/-- $V(L) = \sum_i c_i 2^i + 2^{|L|}$ for $L = [c_0, c_1, \dots]$. -/
def cycleValue : List ℕ → ℕ
  | [] => 1
  | c :: L => c + 2 * cycleValue L

/-- Left stacks of chain starts: every entry is odd. -/
abbrev CycleStack := {L : List ℕ // ∀ x ∈ L, x % 2 = 1}

/-- The chain start $C(0, 2, L, 0, [0])$. -/
def cycleStart (u : CycleStack) : State := .C 0 2 u.1 0 [0]

/-- The first chain start, $L = [5, 5, 1]$, reached from `start` after 44 accelerated steps. -/
def cycleInit : CycleStack := ⟨[5, 5, 1], by decide⟩

example : cycleList [5, 5, 1] = some [3, 3, 7, 1] := by
  simp [cycleList, cycleCascade, cycleCascadeNil, cycleShift, cycleExitB]

example : cycleList [1, 1, 19, 5] = some [1, 1, 9, 17, 1] := by
  simp [cycleList, cycleCascade, cycleCascadeNil, cycleShift, cycleExitB]

/-! ### Machine steps of a cycle -/

private theorem cycle_reachesStar_trans {s₁ s₂ s₃ : State}
    (h₁ : CollatzReachesStar next s₁ s₂) (h₂ : CollatzReachesStar next s₂ s₃) :
    CollatzReachesStar next s₁ s₃ := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  refine ⟨n + m, ?_⟩
  unfold CollatzReachesIn at *
  rw [Function.iterate_add_apply, hm, hn]

/-- $C(2y, b, L, 0, h :: R)$ reaches $C(0, b + y, L, 0, (h + y) :: R)$. -/
private theorem cycle_halving (y : ℕ) : ∀ (b : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ),
    CollatzReachesStar next (.C (2 * y) b L 0 (h :: R)) (.C 0 (b + y) L 0 ((h + y) :: R)) := by
  induction y with
  | zero =>
    intro b L h R
    simpa using CollatzReachesStar.refl next (.C 0 b L 0 (h :: R))
  | succ y ih =>
    intro b L h R
    have h1 : next (.C (2 * (y + 1)) b L 0 (h :: R)) =
        some (.F (2 * y + 1) b L 0 (0 :: h :: R)) := by
      rw [show 2 * (y + 1) = (2 * y + 1) + 1 by omega]
      rfl
    have h2 : next (.F (2 * y + 1) b L 0 (0 :: h :: R)) =
        some (.C (2 * y) (b + 1) L 0 ((h + 1) :: R)) := by
      have hm : (2 * y + 1) % 2 = 1 := by omega
      have hd : 2 * ((2 * y + 1) / 2) = 2 * y := by omega
      simp [next, hm, hd]
    have h3 := ih (b + 1) L (h + 1) R
    rw [show b + 1 + y = b + (y + 1) by omega, show h + 1 + y = h + (y + 1) by omega] at h3
    exact CollatzReachesStar.head h1 (CollatzReachesStar.head h2 h3)

/-- One cascade step that pops an entry of `L`. -/
private theorem cycle_cascade_cons (B c : ℕ) (L R : List ℕ) (hB : B % 2 = 0) (h2 : 2 ≤ B) :
    CollatzReachesStar next (.C 0 B (c :: L) 0 R) (.C 0 (c + B / 2) L 0 (B / 2 :: R)) := by
  obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k + 2 := ⟨B / 2 - 1, by omega⟩
  have h1 : next (.C 0 (2 * k + 2) (c :: L) 0 R) = some (.C (2 * k) (c + 1) L 0 (1 :: R)) := by
    have hb : (2 * k + 1) % 2 = 1 := by omega
    have hd : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
    simp [next, hb, hd]
  have h3 := cycle_halving k (c + 1) L 1 R
  rw [show (2 * k + 2) / 2 = 1 + k by omega, show c + (1 + k) = c + 1 + k by omega]
  exact CollatzReachesStar.head h1 h3

/-- One cascade step once `L` is empty ($c = -1$). -/
private theorem cycle_cascade_nil (B : ℕ) (R : List ℕ) (hB : B % 2 = 0) (h4 : 4 ≤ B) :
    CollatzReachesStar next (.C 0 B [] 0 R) (.C 0 (B / 2 - 1) [] 0 (B / 2 :: R)) := by
  obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k + 2 := ⟨B / 2 - 1, by omega⟩
  have h1 : next (.C 0 (2 * k + 2) [] 0 R) = some (.C (2 * k) 0 [] 0 (1 :: R)) := by
    have hb : (2 * k + 1) % 2 = 1 := by omega
    have hd : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
    simp [next, hb, hd]
  have h3 := cycle_halving k 0 [] 1 R
  rw [show (2 * k + 2) / 2 = 1 + k by omega, show 1 + k - 1 = 0 + k by omega]
  exact CollatzReachesStar.head h1 h3

/-- What the machine does from `s` according to a cascade result. -/
private def CycleCascadeSpec (s : State) : Option (ℕ × List ℕ × List ℕ) → Prop
  | some (B, L, R) => CollatzReachesStar next s (.C 0 B L 0 R)
  | none => CollatzHalts next s

private theorem cycleCascadeSpec_head {s₁ s₂ : State} {res : Option (ℕ × List ℕ × List ℕ)}
    (h₁ : CollatzReachesStar next s₁ s₂) (h₂ : CycleCascadeSpec s₂ res) :
    CycleCascadeSpec s₁ res := by
  rcases res with _ | ⟨B, L, R⟩
  · exact CollatzStepsTo.of_reachesStar (res := none) h₁ h₂
  · exact cycle_reachesStar_trans h₁ h₂

private theorem cycleCascadeNil_spec (B : ℕ) :
    ∀ R, CycleCascadeSpec (.C 0 B [] 0 R) (cycleCascadeNil B R) := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro R
    rw [cycleCascadeNil]
    split_ifs with hodd hle
    · exact CollatzReachesStar.refl next _
    · rcases (show B = 0 ∨ B = 2 by omega) with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · exact cycleCascadeSpec_head (cycle_cascade_nil B R (by omega) (by omega))
        (ih (B / 2 - 1) (by omega) (B / 2 :: R))

private theorem cycleCascade_spec (L : List ℕ) : ∀ (B : ℕ) (R : List ℕ), 1 ≤ B →
    CycleCascadeSpec (.C 0 B L 0 R) (cycleCascade B L R) := by
  induction L with
  | nil => intro B R _; exact cycleCascadeNil_spec B R
  | cons c L ih =>
    intro B R hB
    simp only [cycleCascade]
    split_ifs with hodd
    · exact CollatzReachesStar.refl next _
    · exact cycleCascadeSpec_head (cycle_cascade_cons B c L R (by omega) (by omega))
        (ih (c + B / 2) (B / 2 :: R) (by omega))

private theorem cycle_next_exit (B : ℕ) (Lr R : List ℕ) (hB : B % 2 = 1) :
    next (.C 0 B Lr 0 R) = some (.F (B + 2) (cycleExitB Lr) Lr.tail 0 R) := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have hb : b % 2 = 0 := by omega
  rw [show b + 1 + 2 = b + 3 by omega]
  cases Lr with
  | nil => simp [next, hb, cycleExitB]
  | cons c L => simp [next, hb, cycleExitB]

private theorem cycle_next_sweep (A b : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (hh : 1 ≤ h) :
    next (.F A b L 0 (h :: R)) = some (.F 0 (b + 1) L A ((h - 1) :: R)) := by
  obtain ⟨d, rfl⟩ : ∃ d, h = d + 1 := ⟨h - 1, by omega⟩
  simp [next]

private theorem cycle_sweep (R : List ℕ) : ∀ (b r : ℕ) (L : List ℕ), CycleShiftOK r R →
    CollatzReachesStar next (.F 0 b L r R)
      (.F 0 (cycleShift b r R L).1 (cycleShift b r R L).2.1 (cycleShift b r R L).2.2 []) := by
  induction R with
  | nil => intro b r L _; exact CollatzReachesStar.refl next _
  | cons e R ih =>
    intro b r L hok
    obtain ⟨hr, hok⟩ := hok
    have h1 : next (.F 0 b L r (e :: R)) = some (.F 0 r (b :: L) e R) := by
      have hr' : 2 * (r / 2) + 1 = r := by omega
      simp [next, hr, hr']
    exact CollatzReachesStar.head h1 (ih r e (b :: L) hok)

private theorem cycle_return (L : List ℕ) :
    CollatzReachesPlus next (.F 0 1 L 0 []) (.C 0 2 L 0 [0]) :=
  CollatzReachesPlus.head (s₂ := .C 2 1 L 0 []) rfl <|
    CollatzReachesStar.head (s₂ := .F 1 1 L 0 [0]) rfl <|
      CollatzReachesStar.head (s₂ := .F 0 2 L 1 []) rfl <| CollatzReachesStar.single rfl

/-! ### Shape of a cascade -/

private theorem cycleCascade_odd (B : ℕ) (L R : List ℕ) (hodd : B % 2 = 1) :
    cycleCascade B L R = some (B, L, R) := by
  cases L with
  | nil => simp only [cycleCascade]; rw [cycleCascadeNil]; simp [hodd]
  | cons c L => simp [cycleCascade, hodd]

private theorem cycleCascadeNil_shape (B : ℕ) : ∀ (R : List ℕ) (B' : ℕ) (L' R' : List ℕ),
    cycleCascadeNil B R = some (B', L', R') → B % 2 = 0 → 2 ≤ B →
    B' % 2 = 1 ∧ L' = [] ∧
      ∃ h Y, R' = h :: (Y ++ R) ∧ h % 2 = 0 ∧ 2 ≤ h ∧ ∀ y ∈ Y, y % 2 = 1 := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro R B' L' R' hsome hB h2
    rw [cycleCascadeNil] at hsome
    split_ifs at hsome with hodd hle
    · omega
    · by_cases h1 : (B / 2 - 1) % 2 = 1
      · rw [cycleCascadeNil] at hsome
        simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl, rfl⟩ := hsome
        exact ⟨h1, rfl, B / 2, [], by simp, by omega, by omega, by simp⟩
      · obtain ⟨hB', hL', h, Y, hR', hh, hh2, hY⟩ :=
          ih (B / 2 - 1) (by omega) (B / 2 :: R) B' L' R' hsome (by omega) (by omega)
        refine ⟨hB', hL', h, Y ++ [B / 2], by rw [hR']; simp, hh, hh2, ?_⟩
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hY y hy
        · simp only [List.mem_singleton] at hy
          omega

private theorem cycleCascade_shape (L : List ℕ) :
    ∀ (B : ℕ) (R : List ℕ) (B' : ℕ) (L' R' : List ℕ),
    cycleCascade B L R = some (B', L', R') → B % 2 = 0 → 2 ≤ B → (∀ c ∈ L, c % 2 = 1) →
    B' % 2 = 1 ∧ (∀ c ∈ L', c % 2 = 1) ∧
      ∃ h Y, R' = h :: (Y ++ R) ∧ h % 2 = 0 ∧ 2 ≤ h ∧ ∀ y ∈ Y, y % 2 = 1 := by
  induction L with
  | nil =>
    intro B R B' L' R' hsome hB h2 _
    obtain ⟨h1, rfl, h3⟩ := cycleCascadeNil_shape B R B' L' R' hsome hB h2
    exact ⟨h1, by simp, h3⟩
  | cons c L ih =>
    intro B R B' L' R' hsome hB h2 hL
    have hc : c % 2 = 1 := hL c (by simp)
    have hL' : ∀ x ∈ L, x % 2 = 1 := fun x hx => hL x (by simp [hx])
    simp only [cycleCascade, show ¬B % 2 = 1 by omega, ↓reduceIte] at hsome
    by_cases h1 : (c + B / 2) % 2 = 1
    · rw [cycleCascade_odd _ _ _ h1] at hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨rfl, rfl, rfl⟩ := hsome
      exact ⟨h1, hL', B / 2, [], by simp, by omega, by omega, by simp⟩
    · obtain ⟨hB', hLr, h, Y, hR', hh, hh2, hY⟩ :=
        ih (c + B / 2) (B / 2 :: R) B' L' R' hsome (by omega) (by omega) hL'
      refine ⟨hB', hLr, h, Y ++ [B / 2], by rw [hR']; simp, hh, hh2, ?_⟩
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hY y hy
      · simp only [List.mem_singleton] at hy
        omega

/-! ### The sweep -/

private theorem cycleShift_snoc (R : List ℕ) : ∀ (b r x y : ℕ) (L : List ℕ),
    (cycleShift b r (R ++ [x, y]) L).1 = x ∧ (cycleShift b r (R ++ [x, y]) L).2.2 = y := by
  induction R with
  | nil => intro b r x y L; simp [cycleShift]
  | cons e R ih => intro b r x y L; exact ih r e x y (b :: L)

private theorem cycleShift_odd (R : List ℕ) : ∀ (b r : ℕ) (L : List ℕ),
    (∀ z ∈ L, z % 2 = 1) → b % 2 = 1 → CycleShiftOK r R →
    ∀ z ∈ (cycleShift b r R L).2.1, z % 2 = 1 := by
  induction R with
  | nil => intro b r L hL _ _; simpa [cycleShift] using hL
  | cons e R ih =>
    intro b r L hL hb hok
    obtain ⟨hr, hok⟩ := hok
    refine ih r e (b :: L) ?_ hr hok
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hb
    · exact hL z hz

private theorem cycleShiftOK_append (X : List ℕ) : ∀ r, r % 2 = 1 → (∀ x ∈ X, x % 2 = 1) →
    CycleShiftOK r (X ++ [1, 0]) := by
  induction X with
  | nil => intro r hr _; exact ⟨hr, by decide, trivial⟩
  | cons x X ih =>
    intro r hr hX
    exact ⟨hr, ih x (hX x (by simp)) (fun y hy => hX y (by simp [hy]))⟩

/-! ### One cycle -/

/-- On a chain start with an all-odd stack, the cascade produces the shape the sweep needs. -/
private theorem cycleCascade_chain {c : ℕ} {L Lr R : List ℕ} {B : ℕ}
    (hL : ∀ x ∈ c :: L, x % 2 = 1) (hc : cycleCascade 2 (c :: L) [0] = some (B, Lr, R)) :
    B % 2 = 1 ∧ (∀ x ∈ Lr, x % 2 = 1) ∧
      ∃ h Y, R = h :: (Y ++ [1, 0]) ∧ h % 2 = 0 ∧ 2 ≤ h ∧ ∀ y ∈ Y, y % 2 = 1 := by
  have hc1 : c % 2 = 1 := hL c (by simp)
  have hc' : cycleCascade (c + 1) L [1, 0] = some (B, Lr, R) := by
    simpa [cycleCascade] using hc
  exact cycleCascade_shape L (c + 1) [1, 0] B Lr R hc' (by omega) (by omega)
    (fun x hx => hL x (by simp [hx]))

theorem cycleList_odd (L : List ℕ) (hL : ∀ x ∈ L, x % 2 = 1) (L' : List ℕ)
    (h : cycleList L = some L') : ∀ x ∈ L', x % 2 = 1 := by
  unfold cycleList at h
  rcases hc : cycleCascade 2 L [0] with _ | ⟨B, Lr, R⟩
  · simp [hc] at h
  · cases L with
    | nil => simp [cycleCascade, cycleCascadeNil] at hc
    | cons c L =>
      obtain ⟨hB, hLr, hh, Y, rfl, hhe, hh2, hY⟩ := cycleCascade_chain hL hc
      simp only [hc, Option.some.injEq] at h
      subst h
      refine cycleShift_odd _ _ _ _ ?_ ?_ ?_
      · intro z hz
        cases Lr with
        | nil => simp at hz
        | cons d Lr => exact hLr z (List.mem_cons_of_mem d (by simpa using hz))
      · cases Lr with
        | nil => simp [cycleExitB]
        | cons d Lr =>
          have := hLr d (by simp)
          simp only [cycleExitB]
          omega
      · refine cycleShiftOK_append ((hh - 1) :: Y) (B + 2) (by omega) ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hY x hx

/-- One cycle: from $C(0, 2, L, 0, [0])$ the machine reaches $C(0, 2, L', 0, [0])$ when
`cycleList L = some L'`, and halts when `cycleList L = none`. -/
theorem cycle_stepsTo (L : List ℕ) (hL : ∀ x ∈ L, x % 2 = 1) :
    CollatzStepsTo next (.C 0 2 L 0 [0]) ((cycleList L).map fun L' => .C 0 2 L' 0 [0]) := by
  have hspec := cycleCascade_spec L 2 [0] (by omega)
  unfold cycleList
  rcases hc : cycleCascade 2 L [0] with _ | ⟨B, Lr, R⟩
  · rw [hc] at hspec
    exact hspec
  · rw [hc] at hspec
    cases L with
    | nil => simp [cycleCascade, cycleCascadeNil] at hc
    | cons c L =>
      obtain ⟨hB, hLr, h, Y, rfl, hhe, hh2, hY⟩ := cycleCascade_chain hL hc
      simp only [Option.map_some]
      have hok : CycleShiftOK (B + 2) ((h - 1) :: Y ++ [1, 0]) := by
        refine cycleShiftOK_append ((h - 1) :: Y) (B + 2) (by omega) ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hY x hx
      have hsweep := cycle_sweep ((h - 1) :: Y ++ [1, 0]) (cycleExitB Lr + 1) (B + 2) Lr.tail hok
      obtain ⟨hb1, hr0⟩ := cycleShift_snoc ((h - 1) :: Y) (cycleExitB Lr + 1) (B + 2) 1 0 Lr.tail
      rw [hb1, hr0] at hsweep
      exact CollatzStepsTo.of_reachesStar hspec <|
        CollatzStepsTo.head (cycle_next_exit B Lr _ hB) <|
          CollatzStepsTo.head (cycle_next_sweep (B + 2) _ Lr.tail h _ (by omega)) <|
            CollatzStepsTo.of_reachesStar hsweep (cycle_return _)

/-! ### The cycle map and its halting criterion -/

/-- The cycle map on chain starts (`none` when the machine halts during the cycle). -/
def cycleNext (u : CycleStack) : Option CycleStack :=
  match h : cycleList u.1 with
  | none => none
  | some L' => some ⟨L', cycleList_odd u.1 u.2 L' h⟩

theorem cycleNext_map_val (u : CycleStack) : (cycleNext u).map Subtype.val = cycleList u.1 := by
  unfold cycleNext
  split <;> simp_all

/-- `cycleInit`, `cycleStart`, and `cycleNext` form a valid acceleration of `target`. -/
theorem is_valid_cycle_acceleration :
    IsValidAcceleration target cycleInit (fun u => encode (cycleStart u)) cycleNext := by
  refine is_valid_acceleration.of_collatz (embed := cycleStart) ⟨44, rfl⟩ ?_
  intro u
  have h : (cycleNext u).map cycleStart = (cycleList u.1).map fun L' => .C 0 2 L' 0 [0] := by
    rw [← cycleNext_map_val, Option.map_map]
    rfl
  rw [h]
  exact cycle_stepsTo u.1 u.2

/-- `target` halts from the blank tape iff `cycleNext` halts from `cycleInit`. -/
theorem isHalt_iff_cycle_acceleration : IsHalt target ↔ CollatzHalts cycleNext cycleInit :=
  is_valid_cycle_acceleration.isHalt_iff

private theorem cycleValue_pos (L : List ℕ) : 1 ≤ cycleValue L := by
  induction L with
  | nil => simp [cycleValue]
  | cons c L ih => simp only [cycleValue]; omega

private theorem cycle_two_mul_pow (X : ℕ) : (∃ k, 2 * X = 2 ^ k) ↔ ∃ k, X = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => rw [pow_zero] at hk; omega
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ]; ring⟩

private theorem cycle_not_pow_of_odd {n : ℕ} (hodd : n % 2 = 1) (h3 : 3 ≤ n) :
    ¬∃ k, n = 2 ^ k := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => simp at h3
  | succ k => rw [pow_succ] at hodd; omega

private theorem cycleCascadeNil_eq_none_iff (B : ℕ) : ∀ R, 1 ≤ B →
    (cycleCascadeNil B R = none ↔ ∃ k, B + 2 = 2 ^ k) := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro R hB
    rw [cycleCascadeNil]
    split_ifs with hodd hle
    · simp only [false_iff]
      exact cycle_not_pow_of_odd (by omega) (by omega)
    · obtain rfl : B = 2 := by omega
      exact iff_of_true rfl ⟨2, rfl⟩
    · rw [ih (B / 2 - 1) (by omega) (B / 2 :: R) (by omega),
        show B + 2 = 2 * (B / 2 - 1 + 2) by omega, cycle_two_mul_pow]

private theorem cycleCascade_eq_none_iff (L : List ℕ) : ∀ (B : ℕ) (R : List ℕ), 1 ≤ B →
    (cycleCascade B L R = none ↔ ∃ k, B + 2 * cycleValue L = 2 ^ k) := by
  induction L with
  | nil =>
    intro B R hB
    simpa [cycleCascade, cycleValue] using cycleCascadeNil_eq_none_iff B R hB
  | cons c L ih =>
    intro B R hB
    have hv := cycleValue_pos L
    simp only [cycleCascade, cycleValue]
    split_ifs with hodd
    · simp only [false_iff]
      exact cycle_not_pow_of_odd (by omega) (by omega)
    · rw [ih (c + B / 2) (B / 2 :: R) (by omega),
        show B + 2 * (c + 2 * cycleValue L) = 2 * (c + B / 2 + 2 * cycleValue L) by omega,
        cycle_two_mul_pow]

/-- A cycle halts exactly when $1 + V(L)$ is a power of two. -/
theorem cycleList_eq_none_iff (L : List ℕ) (hL : ∀ x ∈ L, x % 2 = 1) :
    cycleList L = none ↔ ∃ k, 1 + cycleValue L = 2 ^ k := by
  rw [← cycle_two_mul_pow, show 2 * (1 + cycleValue L) = 2 + 2 * cycleValue L by ring,
    ← cycleCascade_eq_none_iff L 2 [0] (by omega)]
  unfold cycleList
  rcases hc : cycleCascade 2 L [0] with _ | ⟨B, Lr, R⟩
  · simp
  · cases L with
    | nil => simp [cycleCascade, cycleCascadeNil] at hc
    | cons c L =>
      obtain ⟨-, -, h, Y, rfl, -⟩ := cycleCascade_chain hL hc
      simp

/-- The cycle map halts on a chain start exactly when $1 + V(L)$ is a power of two. -/
theorem cycleNext_eq_none_iff (u : CycleStack) :
    cycleNext u = none ↔ ∃ k, 1 + cycleValue u.1 = 2 ^ k := by
  rw [← cycleList_eq_none_iff u.1 u.2, ← cycleNext_map_val, Option.map_eq_none_iff]

private theorem cycle_collatzHalts_iff {S : Type*} (f : S → Option S) (s : S) :
    CollatzHalts f s ↔ ∃ n u, CollatzReachesIn f n s u ∧ f u = none := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing s with
    | zero => simp at hn
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      rcases hf : f s with _ | s'
      · exact ⟨0, s, rfl, hf⟩
      · have hn' : ((Option.bind · f)^[n] (some s')).isNone := by simpa [hf] using hn
        obtain ⟨m, u, hm, hu⟩ := ih s' hn'
        refine ⟨m + 1, u, ?_, hu⟩
        unfold CollatzReachesIn at hm ⊢
        rw [Function.iterate_succ_apply]
        simpa [hf] using hm
  · rintro ⟨n, u, hn, hu⟩
    refine ⟨n + 1, ?_⟩
    unfold CollatzReachesIn at hn
    rw [Function.iterate_succ_apply', hn]
    simp [hu]

/-- `target` halts iff some stack in the orbit of $[5, 5, 1]$ under `cycleNext` has $1 + V(L)$
equal to a power of two. -/
theorem isHalt_iff_exists_pow_two :
    IsHalt target ↔ ∃ n u, CollatzReachesIn cycleNext n cycleInit u ∧
      ∃ k, 1 + cycleValue u.1 = 2 ^ k := by
  rw [isHalt_iff_cycle_acceleration, cycle_collatzHalts_iff]
  simp only [cycleNext_eq_none_iff]

end BusyBeaver.M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA
