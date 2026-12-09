/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB3LA1LA1RA1RA_2LB2RA---4RB1LB`

Formal `IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`, and `IsValidAcceleration`
proofs for the 2-state, 5-symbol Busy Beaver holdout `1RB3LA1LA1RA1RA_2LB2RA---4RB1LB`
(see <https://wiki.bbchallenge.org/wiki/1RB3LA1LA1RA1RA_2LB2RA---4RB1LB>).

Starting from the blank tape (`init []`), the trajectory enters the canonical configuration family
$$A(a, b, c) := 0^\infty\,1\,4^a\,{<}\mathrm{A}\,3^b\,1^c\,0^\infty
  \quad (a \ge 1,\; b \ge 0,\; c \in \{1, 2\})$$
at $A(2, 4, 2)$ in 49 raw Turing machine steps. Letting $B_k := 2^{k+1} - k - 7$,
$S_k := 2^{k+1} - 2k - 10$, and letting $k \ge 3$ be least with $b \le B_k$, the accelerated system
advances in `ReachesPlus` according to the seven rules `R1`–`R7`:
- `A(1, b, 2) -> A(b + 2, 2, 2)` (`R1`)
- `A(a, b, 2) -> A(a - 1, b + 2, 1)` for `a > 1` (`R2`)
- `A(1, b, 1) -> A(2b - S_k, 2, 2)` for `b = B_k` (`R3`)
- `A(1, b, 1) -> A(B_k - b, 2b - S_k, 1)` for `b < B_k` and `2b > S_k` (`R4`)
- `A(1, b, 1) -> Halt` for `b < B_k` and `2b = S_k` (`R5`)
- `A(2, b, 1) -> A(b + 2, 4, 2)` (`R6`)
- `A(a, b, 1) -> A(a - 2, b + 3, 2)` for `a > 2` (`R7`)
-/

@[expose] public section

namespace BusyBeaver.M_1RB3LA1LA1RA1RA_2LB2RAHHH4RB1LB

open Turing

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LA1LA1RA1RA_2LB2RA---4RB1LB"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

/-! ## Level B: Collatz-like Acceleration (`State`, `start`, `encode`, `next`) -/

/-- Upper threshold sequence $B_k := 2^{k+1} - k - 7$. -/
def bVal (k : ℕ) : ℕ :=
  2 ^ (k + 1) - k - 7

/-- Subtracted lower sequence $S_k := 2^{k+1} - 2k - 10$. -/
def sVal (k : ℕ) : ℕ :=
  2 ^ (k + 1) - 2 * k - 10

/-- Bounded search for the least $k \ge k_0$ satisfying $b \le B_k$. -/
def findK (b rem k₀ : ℕ) : ℕ :=
  Nat.rec (fun k => k)
    (fun _ rec k => if b ≤ bVal k then k else rec (k + 1)) rem k₀

/-- Canonical configuration family $A(x + 1, b, c)$ for $c \in \{1, 2\}$. -/
inductive State where
  | A1 (x b : ℕ)
  | A2 (x b : ℕ)
  deriving DecidableEq, Repr

/-- Initial accelerated state $A(2, 4, 2)$, reached from `init []` in 49 steps. -/
def start : State := .A2 1 4

/-- Decode an accelerated `State` into its concrete Turing machine configuration. -/
@[simp]
def encode : State → Cfg (Fin 5) (Fin 2)
  | .A1 x b =>
      { q := some (0 : Fin 2)
        tape :=
          { head := (4 : Fin 5)
            left := ListBlank.append (([4] : List (Fin 5)) ^ x) (ListBlank.cons 1 default)
            right := ListBlank.append (([3] : List (Fin 5)) ^ b) (ListBlank.cons 1 default) } }
  | .A2 x b =>
      { q := some (0 : Fin 2)
        tape :=
          { head := (4 : Fin 5)
            left := ListBlank.append (([4] : List (Fin 5)) ^ x) (ListBlank.cons 1 default)
            right :=
              ListBlank.append (([3] : List (Fin 5)) ^ b)
                (ListBlank.cons 1 (ListBlank.cons 1 default)) } }

/-- Total Collatz-like acceleration step for `1RB3LA1LA1RA1RA_2LB2RA---4RB1LB`. -/
def next : State → Option State
  | .A1 x b =>
      if x = 0 then
        let k := findK b b 3
        if 2 * b = sVal k then none
        else if b = bVal k then some (.A2 (2 * b - sVal k - 1) 2)
        else some (.A1 (bVal k - b - 1) (2 * b - sVal k))
      else if x = 1 then
        some (.A2 (b + 1) 4)
      else
        some (.A2 (x - 2) (b + 3))
  | .A2 x b =>
      if x = 0 then
        some (.A2 (b + 1) 2)
      else
        some (.A1 (x - 1) (b + 2))

/-! ## Internal Transition Rules (`R1`–`R7`, `RClosure`) -/

private def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 1 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 1 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 1, 2 => none
  | 1, 3 => some (some 1, Stmt.write 4 Dir.right)
  | 1, 4 => some (some 1, Stmt.write 1 Dir.left)

private theorem target_eq_table : target = target_tm := by
  funext q a
  fin_cases q <;> fin_cases a <;> rfl

local infixr:67 (priority := high) " >> " => ListBlank.cons
private abbrev A : Fin 2 := 0
private abbrev B : Fin 2 := 1

private def Config_A (a b c : ℕ) : Cfg (Fin 5) (Fin 2) :=
  (default << (1 : Fin 5) <+ ([4] : List (Fin 5)) ^ a)
    <{{A}} (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ c +> default)

private def is_smallest_k (b k : ℕ) : Prop :=
  3 ≤ k ∧ b ≤ bVal k ∧ ∀ j, 3 ≤ j → j < k → bVal j < b

private def haltsIn
    (m : Machine (Fin 5) (Fin 2)) (c : Cfg (Fin 5) (Fin 2)) (n : ℕ) : Prop :=
  ∃ c' : Cfg (Fin 5) (Fin 2), (c [m]⊢^{n} c') ∧ (step m c').isNone

private def halts (m : Machine (Fin 5) (Fin 2)) (c : Cfg (Fin 5) (Fin 2)) : Prop :=
  ∃ n : ℕ, haltsIn m c n

private def stepNat
    (tm : Machine (Fin 5) (Fin 2)) (n : ℕ) (c : Cfg (Fin 5) (Fin 2)) :
    Option (Cfg (Fin 5) (Fin 2)) :=
  n.repeat (fun oc => oc.bind (step tm)) (some c)

private theorem stepNat_eq_multiStep
    (tm : Machine (Fin 5) (Fin 2)) (c : Cfg (Fin 5) (Fin 2)) (n : ℕ) :
    stepNat tm n c = multiStep tm c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold stepNat at *
    rw [multiStep_succ']
    dsimp [Nat.repeat]
    rw [ih]

private theorem stepNat_stepStar
    (tm : Machine (Fin 5) (Fin 2)) (c₁ c₂ : Cfg (Fin 5) (Fin 2)) (n : ℕ)
    (h : stepNat tm n c₁ = some c₂) :
    c₁ [tm]⊢* c₂ :=
  ⟨n, by rw [← stepNat_eq_multiStep]; exact h⟩

private theorem stepStar_halts
    (tm : Machine (Fin 5) (Fin 2)) (c₁ c₂ : Cfg (Fin 5) (Fin 2))
    (h₁ : c₁ [tm]⊢* c₂) (h₂ : halts tm c₂) : halts tm c₁ := by
  obtain ⟨n, c₃, hn, hnone⟩ := h₂
  obtain ⟨m, hm⟩ := h₁
  exact ⟨m + n, c₃, multiStep_trans hm hn, hnone⟩

private theorem list_pow_one_rev {α : Type*} (l : List α) : l = l ^ (1 : ℕ) :=
  (list_pow_one l).symm

private theorem listblank_append_comm_of_comm {Γ : Type*} [Inhabited Γ]
    (s : ListBlank Γ) (l₁ l₂ : List Γ) (h_comm : l₁ ++ l₂ = l₂ ++ l₁) :
    (s <+ l₁) <+ l₂ = (s <+ l₂) <+ l₁ :=
  ListBlank.append_comm_of_comm h_comm s

local macro "bb_finish" : tactic =>
  `(tactic| exists 0 <;> fail)
local macro "bb_step_one" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons,
        ListBlank.append_cons, ListBlank.append_nil]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, ListBlank.append_cons, ListBlank.append_nil, Tape.write])
local macro "execute" : tactic =>
  `(tactic| repeat (any_goals (first | bb_finish | bb_step_one)))

namespace R1


-- Informal Proof
-- \section{Rule 1: $A(1, b, 2) \rightarrow A(b + 2, 2, 2)$}
-- \subsection*{Proof}
-- Starting from the initial configuration $A(1, b, 2) = 0^\infty\ 1\ 4\ {<}\text{A}\ 3^b\ 1^2\
-- 0^\infty$, we trace the execution step by step:
-- \begin{align*}
-- 0^\infty\ 1\ 4\ {<}\text{A}\ 3^b\ 1^2\ 0^\infty &\xrightarrow{1} 0^\infty\ 1^2\ \text{A}{>}\ 3^b\
-- 1^2\ 0^\infty & (\texttt{A4} \to \texttt{1RA}) \\
-- &\xrightarrow{b} 0^\infty\ 1^{b+2}\ \text{A}{>}\ 1^2\ 0^\infty & (\text{Shift Rule 1}) \\
-- &\xrightarrow{1} 0^\infty\ 1^{b+2}\ {<}\text{A}\ 3\ 1\ 0^\infty & (\texttt{A1} \to \texttt{3LA})
-- \\
-- &\xrightarrow{b+2} 0^\infty\ {<}\text{A}\ 3^{b+3}\ 1\ 0^\infty & (\text{Shift Rule 2}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ \text{B}{>}\ 3^{b+3}\ 1\ 0^\infty & (\texttt{A0} \to \texttt{1RB})
-- \\
-- &\xrightarrow{b+3} 0^\infty\ 1\ 4^{b+3}\ \text{B}{>}\ 1\ 0^\infty & (\text{Shift Rule 3}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 2\ \text{A}{>}\ 0^\infty & (\texttt{B1} \to \texttt{2RA})
-- \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 2\ 1\ \text{B}{>}\ 0^\infty & (\texttt{A0} \to
-- \texttt{1RB}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 2\ 1\ {<}\text{B}\ 2\ 0^\infty & (\texttt{B0} \to
-- \texttt{2LB}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 2\ 2\ \text{A}{>}\ 2\ 0^\infty & (\texttt{B1} \to
-- \texttt{2RA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 2\ 2\ {<}\text{A}\ 1\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 2\ {<}\text{A}\ 1^2\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ {<}\text{A}\ 1^3\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &= 0^\infty\ 1\ 4^{b+2}\ 4\ {<}\text{A}\ 1^3\ 0^\infty & (\text{Expand } 4^{b+3}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1\ \text{A}{>}\ 1^3\ 0^\infty & (\texttt{A4} \to
-- \texttt{1RA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1\ {<}\text{A}\ 3\ 1^2\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ {<}\text{A}\ 3^2\ 1^2\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA})
-- \end{align*}

-- This final configuration perfectly matches the definition of $A(b + 2, 2, 2)$.

-- In summary, we have proven:
-- \begin{align*}
-- A(1, b, 2) &\xrightarrow{3b+18} A(b + 2, 2, 2)
-- \end{align*}



/-- Appending an empty list to a ListBlank does nothing. -/
private theorem listblank_append_nil {Γ} [Inhabited Γ] (r : ListBlank Γ) : ([] : List Γ) +>
    r = r := rfl

/-- Consing onto a list before appending equals consing after appending. -/
private theorem listblank_append_cons {Γ} [Inhabited Γ] (a : Γ) (l : List Γ) (r : ListBlank Γ) :
  ((a :: l) +> r) = a >> (l +> r) := rfl

/-- Shift Rule 1: `A> 3^s \to 1^s A>` (derived from `A3 \to 1RA`) -/
/- The machine in state A reading 3 changes it to 1, moves right,
    and stays in state A. By induction, it processes a sequence of `s` 3s into 1s,
    shifting right by `s` cells. -/
private theorem shift_rule_1 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((l <+ ([1] : List (Fin 5)) ^ s) {{A}}> r) := by
  induction s generalizing l r with
  | zero =>
    use 0
    change (l {{A}}> ([] +> r)) [target_tm]⊢^{0} (([] +> l) {{A}}> r)
    rw [listblank_append_nil, listblank_append_nil]
    rfl
  | succ s' ih =>
    have h1 : (l {{A}}> (([3] : List (Fin 5)) ^ (s' + 1) +> r)) [target_tm]⊢
        ((l <+ ([1] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s' +> r)) := by
      change step target_tm (l {{A}}> ((([3] : List (Fin 5)) ++ ([3]:List (Fin 5)) ^ s') +>
          r)) = some ((l <+ ([1] : List (Fin 5))) {{A}}> (([3]:List (Fin 5)) ^ s' +> r))
      rw [← listblank_append_append]
      rw [listblank_append_cons, listblank_append_nil]
      simp only [A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      rfl
    have h2 := ih (l <+ ([1] : List (Fin 5))) r
    have h3 := step_stepStar_stepPlus h1 h2
    have h4 := stepPlus_stepStar h3
    have h_pow : ((l <+ ([1] : List (Fin 5))) <+ ([1] : List (Fin 5)) ^ s') =
        (l <+ ([1] : List (Fin 5)) ^ (s' + 1)) := by
      have hrw : ([1] : List (Fin 5)) ^ s' +> (([1] : List (Fin 5)) +>
          l) = (([1] : List (Fin 5)) ^ s' ++ ([1] : List (Fin 5))) +> l := by
        exact listblank_append_append l ([1] : List (Fin 5)) (([1] : List (Fin 5)) ^ s')
      rw [hrw]
      congr 1
      have hcomm := list_pow_add_comm ([1] : List (Fin 5)) s' 1
      change ([1] : List (Fin 5)) ^ s' ++ ([1] : List (Fin 5)) =
          ([1] : List (Fin 5)) ^ 1 ++ ([1] : List (Fin 5)) ^ s' at hcomm
      rw [hcomm]
      rfl
    rwa [h_pow] at h4

/-- Shift Rule 2: `1^s <A \to <A 3^s` (derived from `A1 \to 3LA`) -/
/- The machine in state A reading 1 changes it to 3, moves left,
    and stays in state A. By induction, it sweeps left through `s` 1s, changing them to 3s. -/
private theorem shift_rule_2 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((l <+ ([1] : List (Fin 5)) ^ s) <{{A}} r) [target_tm]⊢*
      (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  induction s generalizing l r with
  | zero =>
    use 0
    change (([] +> l) <{{A}} r) [target_tm]⊢^{0} (l <{{A}} ([] +> r))
    rw [listblank_append_nil, listblank_append_nil]
    rfl
  | succ s' ih =>
    have h1 : (((l <+ ([1] : List (Fin 5)) ^ s') <+ ([1] : List (Fin 5))) <{{A}} r) [target_tm]⊢
        ((l <+ ([1] : List (Fin 5)) ^ s') <{{A}} (([3] : List (Fin 5)) +> r)) := by
      rw [listblank_append_cons, listblank_append_nil]
      simp only [A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      rfl
    have h_pow_l : (l <+ ([1] : List (Fin 5)) ^ (s' + 1)) =
        ((l <+ ([1] : List (Fin 5)) ^ s') <+ ([1] : List (Fin 5))) := by
      have hrw : ([1] : List (Fin 5)) +> (([1] : List (Fin 5)) ^ s' +>
          l) = (([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ s') +> l := by
        exact listblank_append_append l (([1] : List (Fin 5)) ^ s') ([1] : List (Fin 5))
      rw [hrw]
      congr 1
    have h_pow_r : (([3] : List (Fin 5)) ^ (s' + 1) +> r) = (([3] : List (Fin 5)) ^ s' +>
        (([3] : List (Fin 5)) +> r)) := by
      have hrw : ([3] : List (Fin 5)) ^ s' +> (([3] : List (Fin 5)) +>
          r) = (([3] : List (Fin 5)) ^ s' ++ ([3] : List (Fin 5))) +> r := by
        exact listblank_append_append r ([3] : List (Fin 5)) (([3] : List (Fin 5)) ^ s')
      rw [hrw]
      congr 1
      have hcomm := list_pow_add_comm ([3] : List (Fin 5)) s' 1
      change ([3] : List (Fin 5)) ^ s' ++ ([3] : List (Fin 5)) =
          ([3] : List (Fin 5)) ^ 1 ++ ([3] : List (Fin 5)) ^ s' at hcomm
      rw [hcomm]
      rfl
    rw [h_pow_l, h_pow_r]
    have h2 := ih l (([3] : List (Fin 5)) +> r)
    have h3 := step_stepStar_stepPlus h1 h2
    exact stepPlus_stepStar h3

/-- Shift Rule 3: `B> 3^s \to 4^s B>` (derived from `B3 \to 4RB`) -/
/- The machine in state B reading 3 changes it to 4, moves right,
    and stays in state B. By induction, it processes `s` 3s into 4s, shifting right by `s` cells. -/
private theorem shift_rule_3 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((l <+ ([4] : List (Fin 5)) ^ s) {{B}}> r) := by
  induction s generalizing l r with
  | zero =>
    use 0
    change (l {{B}}> ([] +> r)) [target_tm]⊢^{0} (([] +> l) {{B}}> r)
    rw [listblank_append_nil, listblank_append_nil]
    rfl
  | succ s' ih =>
    have h1 : (l {{B}}> (([3] : List (Fin 5)) ^ (s' + 1) +> r)) [target_tm]⊢
        ((l <+ ([4] : List (Fin 5))) {{B}}> (([3] : List (Fin 5)) ^ s' +> r)) := by
      change step target_tm (l {{B}}> ((([3] : List (Fin 5)) ++ ([3]:List (Fin 5)) ^ s') +>
          r)) = some ((l <+ ([4] : List (Fin 5))) {{B}}> (([3]:List (Fin 5)) ^ s' +> r))
      rw [← listblank_append_append]
      rw [listblank_append_cons, listblank_append_nil]
      simp only [B, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      rfl
    have h2 := ih (l <+ ([4] : List (Fin 5))) r
    have h3 := step_stepStar_stepPlus h1 h2
    have h4 := stepPlus_stepStar h3
    have h_pow : ((l <+ ([4] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ s') =
        (l <+ ([4] : List (Fin 5)) ^ (s' + 1)) := by
      have hrw : ([4] : List (Fin 5)) ^ s' +> (([4] : List (Fin 5)) +>
          l) = (([4] : List (Fin 5)) ^ s' ++ ([4] : List (Fin 5))) +> l := by
        exact listblank_append_append l ([4] : List (Fin 5)) (([4] : List (Fin 5)) ^ s')
      rw [hrw]
      congr 1
      have hcomm := list_pow_add_comm ([4] : List (Fin 5)) s' 1
      change ([4] : List (Fin 5)) ^ s' ++ ([4] : List (Fin 5)) =
          ([4] : List (Fin 5)) ^ 1 ++ ([4] : List (Fin 5)) ^ s' at hcomm
      rw [hcomm]
      rfl
    rwa [h_pow] at h4

/-- Rule 1: $A(1, b, 2) \to A(b + 2, 2, 2)$ -/
/- The machine simulates the progression from $A(1, b, 2)$ to $A(b + 2, 2,
    2)$ through a series of shifts and single steps, effectively copying and incrementing blocks. -/
private theorem rule_1 (b : Nat) :
  (Config_A 1 b 2) [target_tm]⊢* (Config_A (b + 2) 2 2) := by
  unfold Config_A
  change ((([4] : List (Fin 5)) +> ([1] : List (Fin 5)) +>
      default) <{{A}} (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ 2 +>
          default)) [target_tm]⊢* _
  -- step: A4 -> 1RA
  have h1 : ((([4] : List (Fin 5)) +> ([1] : List (Fin 5)) +>
      default) <{{A}} (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ 2 +>
          default)) [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ 2 +> default) {{A}}> (([3] : List (Fin 5)) ^ b +>
      ([1] : List (Fin 5)) ^ 2 +> default)) := by
    refine step_stepStar target_tm _ _ ?_
    simp only [A, listblank_append_cons, listblank_append_nil]
    rfl
  -- shift_rule_1
  have h2 := shift_rule_1 b (([1] : List (Fin 5)) ^ 2 +> default) (([1] : List (Fin 5)) ^ 2 +>
      default)
  have h_pow2 : ((([1] : List (Fin 5)) ^ 2 +>
      default) <+ ([1] : List (Fin 5)) ^ b) = (([1] : List (Fin 5)) ^ (b + 2) +> default) := by
    have hrw : ([1] : List (Fin 5)) ^ b +> (([1] : List (Fin 5)) ^ 2 +>
        default) = (([1] : List (Fin 5)) ^ b ++ ([1] : List (Fin 5)) ^ 2) +> default := by
      exact listblank_append_append default (([1] : List (Fin 5)) ^ 2) (([1] : List (Fin 5)) ^ b)
    rw [hrw]
    congr 1
    have hcomm := list_pow_add_comm ([1] : List (Fin 5)) b 2
    change ([1] : List (Fin 5)) ^ b ++ ([1] : List (Fin 5)) ^ 2 =
        ([1] : List (Fin 5)) ^ 2 ++ ([1] : List (Fin 5)) ^ b at hcomm
    rw [hcomm]
    rw [← list_pow_add]
    congr 1
    rw [Nat.add_comm 2 b]
  rw [h_pow2] at h2
  -- step: A1 -> 3LA
  have h3 : ((([1] : List (Fin 5)) ^ (b + 2) +> default) {{A}}> (([1] : List (Fin 5)) ^ 2 +>
      default)) [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ (b + 2) +> default) <{{A}} (([3] : List (Fin 5)) +>
      ([1] : List (Fin 5)) +> default)) := by
    refine step_stepStar target_tm _ _ ?_
    simp only [A, listblank_append_cons, listblank_append_nil]
    rfl
  have h_trans1 := stepStar_trans h1 h2
  have h_trans2 := stepStar_trans h_trans1 h3
  -- shift_rule_2
  have h4 := shift_rule_2 (b + 2) default (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) +> default)
  have h_pow4 : (default <+ ([1] : List (Fin 5)) ^ (b + 2)) = (([1] : List (Fin 5)) ^ (b + 2) +>
      default) := rfl
  have h_pow4_r : (([3] : List (Fin 5)) ^ (b + 2) +> (([3] : List (Fin 5)) +>
      ([1] : List (Fin 5)) +>
      default)) = (([3] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +> default) := by
    have hrw : ([3] : List (Fin 5)) ^ (b + 2) +> (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) +>
        default) = (([3] : List (Fin 5)) ^ (b + 2) ++ ([3] : List (Fin 5))) +>
        ([1] : List (Fin 5)) +> default := by
      exact listblank_append_append (([1] : List (Fin 5)) +>
          default) ([3] : List (Fin 5)) (([3] : List (Fin 5)) ^ (b + 2))
    rw [hrw]
    congr 1
    have hcomm := list_pow_add_comm ([3] : List (Fin 5)) (b + 2) 1
    change ([3] : List (Fin 5)) ^ (b + 2) ++ ([3] : List (Fin 5)) ^ 1 =
        ([3] : List (Fin 5)) ^ 1 ++ ([3] : List (Fin 5)) ^ (b + 2) at hcomm
    change ([3] : List (Fin 5)) ^ (b + 2) ++
        ([3] : List (Fin 5)) ^ 1 = ([3] : List (Fin 5)) ^ (b + 3)
    rw [hcomm]
    rw [← list_pow_add]
    congr 1
    rw [Nat.add_comm 1 (b + 2)]
  rw [h_pow4, h_pow4_r] at h4
  have h_trans3 := stepStar_trans h_trans2 h4
  -- step: A0 -> 1RB
  have h5 : (default <{{A}} (([3] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +>
      default)) [target_tm]⊢*
      ((([1] : List (Fin 5)) +> default) {{B}}> (([3] : List (Fin 5)) ^ (b + 3) +>
      ([1] : List (Fin 5)) +> default)) := by
    refine step_stepStar target_tm _ _ ?_
    change step target_tm (((0 : Fin 5) >> default) <{{A}} (([3] : List (Fin 5)) ^ (b + 3) +>
        ([1] : List (Fin 5)) +> default)) = _
    simp only [A, B, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listblank_append_cons,
        listblank_append_nil]
    rfl
  have h_trans4 := stepStar_trans h_trans3 h5
  -- shift_rule_3
  have h6 :=
      shift_rule_3 (b + 3) (([1] : List (Fin 5)) +> default) (([1] : List (Fin 5)) +> default)
  have h_pow6 : ((([1] : List (Fin 5)) +>
      default) <+ ([4] : List (Fin 5)) ^ (b + 3)) = (([4] : List (Fin 5)) ^ (b + 3) +>
      ([1] : List (Fin 5)) +> default) := rfl
  rw [h_pow6] at h6
  have h_trans5 := stepStar_trans h_trans4 h6
  -- step: B1 -> 2RA
  have h7 : ((([4] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +>
      default) {{B}}> (([1] : List (Fin 5)) +> default)) [target_tm]⊢*
      ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +>
      default) {{A}}> default) := by
    refine step_stepStar target_tm _ _ ?_
    change step target_tm ((([4] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +>
        default) {{B}}> ((1 : Fin 5) >> default)) = _
    simp only [A, B, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listblank_append_cons,
        listblank_append_nil]
    rfl
  have h_trans6 := stepStar_trans h_trans5 h7
  -- step: A0 -> 1RB
  have h8 : ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +>
      default) {{A}}> default) [target_tm]⊢*
      ((([1] : List (Fin 5)) +> ([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (b + 3) +>
      ([1] : List (Fin 5)) +> default) {{B}}> default) := by
    refine step_stepStar target_tm _ _ ?_
    change step target_tm ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (b + 3) +>
        ([1] : List (Fin 5)) +> default) {{A}}> ((0 : Fin 5) >> default)) = _
    simp only [A, B, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listblank_append_cons,
        listblank_append_nil]
    rfl
  have h_trans7 := stepStar_trans h_trans6 h8
  refine stepStar_trans h_trans7 ?_
  -- use execute!
  have h_split : ([4] : List (Fin 5)) ^ (b + 3) =
      ([4] : List (Fin 5)) ++ ([4] : List (Fin 5)) ^ (b + 2) := by
    have hh1 := list_pow_add ([4] : List (Fin 5)) 1 (b + 2)
    have hh2 : 1 + (b + 2) = b + 3 := by omega
    rw [hh2] at hh1
    exact hh1
  have h_pow_b3 : (([4] : List (Fin 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +>
      default) = ((4 : Fin 5) >> (([4] : List (Fin 5)) ^ (b + 2) +> ([1] : List (Fin 5)) +>
      default)) := by
    rw [h_split]
    rw [← listblank_append_append]
    rfl
  -- wait, the LHS of the goal is ((([1] : List (Fin 5)) +> ([2] : List (Fin 5)) +> ([4] : List (Fin
  -- 5)) ^ (b + 3) +> ([1] : List (Fin 5)) +> default) {{B}}> default)
  -- so we can rewrite h_pow_b3!
  rw [h_pow_b3]
  have h_pow_res : (([3] : List (Fin 5)) ^ 2 +> ([1] : List (Fin 5)) ^ 2 +>
      default) = ((3 : Fin 5) >> (3 : Fin 5) >> (1 : Fin 5) >> (1 : Fin 5) >> default) := by rfl
  rw [h_pow_res]
  have h_pow_res2 : (([4] : List (Fin 5)) ^ (b + 2) +> ([1] : List (Fin 5)) +>
      default) = (([4] : List (Fin 5)) ^ (b + 2) +> ((1 : Fin 5) >> default)) := by rfl
  rw [h_pow_res2]
  -- wait, the goal also has [1] +> [2] +> ... which needs to be 1 >> 2 >> ...
  have h_pow_start : (([1] : List (Fin 5)) +> ([2] : List (Fin 5)) +>
      ((4 : Fin 5) >> (([4] : List (Fin 5)) ^ (b + 2) +>
      ((1 : Fin 5) >> default)))) =
      ((1 : Fin 5) >> (2 : Fin 5) >> (4 : Fin 5) >> (([4] : List (Fin 5)) ^ (b + 2) +>
      ((1 : Fin 5) >> default))) := by rfl
  rw [h_pow_start]
  execute

end R1

namespace R2


-- Informal Proof
-- \section{Rule 2: $A(a, b, 2) \rightarrow A(a - 1, b + 2, 1)$ if $a > 1$}
-- \subsection*{Proof}
-- Consider the configuration $A(a, b, 2) = 0^\infty\ 1\ 4^a\ {<}\text{A}\ 3^b\ 1^2\ 0^\infty$.
-- Since $a > 1$, we can rewrite $4^a$ as $4^{a-1}\ 4$ to explicitly show the symbol being read by
-- the machine. We can then apply the transitions and shift rules step by step:

-- \begin{align*}
-- 0^\infty\ 1\ 4^{a-1}\ 4\ {<}\text{A}\ 3^b\ 1^2\ 0^\infty &\xrightarrow{1} 0^\infty\ 1\ 4^{a-1}\
-- 1\ \text{A}{>}\ 3^b\ 1^2\ 0^\infty & (\texttt{A4} \to \texttt{1RA}) \\
-- &\xrightarrow{b} 0^\infty\ 1\ 4^{a-1}\ 1^{b+1}\ \text{A}{>}\ 1^2\ 0^\infty & (\text{Shift Rule
-- 1}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-1}\ 1^{b+1}\ {<}\text{A}\ 3\ 1\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA}) \\
-- &\xrightarrow{b+1} 0^\infty\ 1\ 4^{a-1}\ {<}\text{A}\ 3^{b+1}\ 3\ 1\ 0^\infty & (\text{Shift Rule
-- 2}) \\
-- &= 0^\infty\ 1\ 4^{a-1}\ {<}\text{A}\ 3^{b+2}\ 1\ 0^\infty & (\text{simplifying})
-- \end{align*}

-- The final configuration exactly matches the definition of $A(a - 1, b + 2, 1)$. Summing the steps
-- taken gives a total of $1 + b + 1 + (b + 1) = 2b + 3$.

-- In summary, we have proven:
-- \begin{align*}
-- A(a, b, 2) &\xrightarrow{2b+3} A(a - 1, b + 2, 1)
-- \end{align*}

/--
\textbf{Shift Rule 1}: $\text{A}{>}\ 3^s \xrightarrow{s} 1^s\ \text{A}{>}$
-/
private theorem shift_rule_1_step (l r : ListBlank (Fin 5)) :
  (l {{0}}> (3:Fin 5) >> r) [target_tm]⊢ (((1:Fin 5) >> l) {{0}}> r) := by
  -- Proof outline: Follows from the machine definition for reading 3 in state 0.
  simp [step, target_tm, Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write]

/--
\textbf{Shift Rule 1}: $\text{A}{>}\ 3^s \xrightarrow{s} 1^s\ \text{A}{>}$
-/
private theorem shift_rule_1 (b : Nat) (l r : ListBlank (Fin 5)) :
  (l {{0}}> ([3] : List (Fin 5)) ^ b +> r) [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ b +> l) {{0}}> r) := by
  -- Proof outline: Induction on b, using `shift_rule_1_step` repeatedly.
  induction b generalizing l with
  | zero =>
    exact ⟨0, rfl⟩
  | succ b ih =>
    have h_pow_3 : ([3] : List (Fin 5)) ^ (b + 1) = [3] ++ ([3] : List (Fin 5)) ^ b := by
      rw [add_comm, list_pow_add]; rfl
    have h_pow_1 : ([1] : List (Fin 5)) ^ (b + 1) = ([1] : List (Fin 5)) ^ b ++ [1] := by
      rw [list_pow_add]; rfl
    rw [h_pow_3, h_pow_1]
    rw [Turing.ListBlank.append_assoc, Turing.ListBlank.append_assoc]
    change (l {{0}}> (3:Fin 5) >> (([3] : List (Fin 5)) ^ b +> r)) [target_tm]⊢*
        (([1] : List (Fin 5)) ^ b +> (1:Fin 5) >> l) {{0}}> r
    have step_1 := shift_rule_1_step l (([3] : List (Fin 5)) ^ b +> r)
    have step_rest := ih ((1 : Fin 5) >> l)
    exact stepStar_trans (step_stepStar _ _ _ step_1) step_rest

/--
\textbf{Shift Rule 2}: $1^s\ {<}\text{A} \xrightarrow{s} {<}\text{A}\ 3^s$
-/
private theorem shift_rule_2_step (l r : ListBlank (Fin 5)) :
  (((1:Fin 5) >> l) <{{0}} r) [target_tm]⊢ (l <{{0}} ((3:Fin 5) >> r)) := by
  -- Proof outline: Follows from the machine definition for reading 1 in state 0.
  simp [step, target_tm, Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write]

/--
\textbf{Shift Rule 2}: $1^s\ {<}\text{A} \xrightarrow{s} {<}\text{A}\ 3^s$
-/
private theorem shift_rule_2 (b : Nat) (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ b +> l) <{{0}} r) [target_tm]⊢*
      (l <{{0}} (([3] : List (Fin 5)) ^ b +> r)) := by
  -- Proof outline: Induction on b, using `shift_rule_2_step` repeatedly.
  induction b generalizing r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ b ih =>
    have h_pow_1 : ([1] : List (Fin 5)) ^ (b + 1) = [1] ++ ([1] : List (Fin 5)) ^ b := by
      rw [add_comm, list_pow_add]; rfl
    have h_pow_3 : ([3] : List (Fin 5)) ^ (b + 1) = ([3] : List (Fin 5)) ^ b ++ [3] := by
      rw [list_pow_add]; rfl
    rw [h_pow_1, h_pow_3]
    rw [Turing.ListBlank.append_assoc, Turing.ListBlank.append_assoc]
    change (((1:Fin 5) >> (([1] : List (Fin 5)) ^ b +> l)) <{{0}} r) [target_tm]⊢*
        (l <{{0}} (([3] : List (Fin 5)) ^ b +> (3:Fin 5) >> r))
    have step_1 := shift_rule_2_step (([1] : List (Fin 5)) ^ b +> l) r
    have step_rest := ih ((3 : Fin 5) >> r)
    exact stepStar_trans (step_stepStar _ _ _ step_1) step_rest

/--
Step 1 of Rule 2: $4\ {<}\text{A} \to 1\ \text{A}{>}$
-/
private theorem rule_2_step1 (a b : Nat) :
  (((4:Fin 5) >> ([4] : List (Fin 5)) ^ a +> (1:Fin 5) >>
      default) <{{0}} (([3] : List (Fin 5)) ^ b +>
      ([1] : List (Fin 5)) ^ 2 +> default))
  [target_tm]⊢ (((1:Fin 5) >> ([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) {{0}}> (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ 2 +>
      default)) := by
  -- Proof outline: Evaluate the transition for reading 4 in state A.
  simp [step, target_tm, Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write]

/--
Step 3 of Rule 2: $\text{A}{>}\ 1 \to {<}\text{A}\ 3$
-/
private theorem rule_2_step3 (l r : ListBlank (Fin 5)) :
  (l {{0}}> (1:Fin 5) >> r) [target_tm]⊢ (l <{{0}} ((3:Fin 5) >> r)) := by
  -- Proof outline: Evaluate the transition for reading 1 in state A.
  simp [step, target_tm, Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write]

/--
Rule 2: $A(a, b, 2) \rightarrow A(a - 1, b + 2, 1)$ if $a > 1$
-/
private theorem rule_2 (a b : Nat) :
  (Config_A (a + 1) b 2) [target_tm]⊢* (Config_A a (b + 2) 1) := by
  -- Proof outline: We execute step 1, then apply Shift Rule 1 b times, then execute step 3, then
  -- apply Shift Rule 2 b+1 times.
  unfold Config_A
  have h_pow_4 : ([4] : List (Fin 5)) ^ (a + 1) = [4] ++ ([4] : List (Fin 5)) ^ a := by
    rw [add_comm, list_pow_add]; rfl
  have h_l : ((([4] : List (Fin 5)) ^ (a + 1) +> (1:Fin 5) >> default) : ListBlank (Fin 5)) =
             (4:Fin 5) >> ([4] : List (Fin 5)) ^ a +> (1:Fin 5) >> default := by
    rw [h_pow_4, Turing.ListBlank.append_assoc]; rfl
  dsimp [A]
  rw [h_l]
  have step1 := step_stepStar _ _ _ (rule_2_step1 a b)
  have step2 :=
      shift_rule_1 b ((1:Fin 5) >> ([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) (([1] : List (Fin 5)) ^ 2 +> default)
  have step3 :=
      step_stepStar _ _ _ (rule_2_step3 (([1] : List (Fin 5)) ^ b +>
      (1:Fin 5) >> ([4] : List (Fin 5)) ^ a +> (1:Fin 5) >> default) ((1:Fin 5) >> default))
  have step_12 := stepStar_trans step1 step2
  change _ [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ b +> (1:Fin 5) >> ([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) {{0}}> (1:Fin 5) >> (1:Fin 5) >> default) at step_12
  have step_123 := stepStar_trans step_12 step3
  have h_l2 : ((([1] : List (Fin 5)) ^ b +> (1:Fin 5) >> ([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) : ListBlank (Fin 5)) =
              (([1] : List (Fin 5)) ^ (b + 1) +> ([4] : List (Fin 5)) ^ a +> (1:Fin 5) >>
                  default) := by
    have h_pow_1 : ([1] : List (Fin 5)) ^ (b + 1) = ([1] : List (Fin 5)) ^ b ++ [1] := by
      rw [list_pow_add]; rfl
    rw [h_pow_1, Turing.ListBlank.append_assoc]
    rfl
  have step_123' : (((4:Fin 5) >> ([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) <{{0}} (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ 2 +>
      default)) [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ (b + 1) +> ([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) <{{0}} ((3:Fin 5) >> (1:Fin 5) >> default)) := by
    obtain ⟨n, hn⟩ := step_123
    use n
    rw [← h_l2]
    exact hn
  have step4 :=
      shift_rule_2 (b + 1) (([4] : List (Fin 5)) ^ a +>
      (1:Fin 5) >> default) ((3:Fin 5) >> (1:Fin 5) >> default)
  have step_1234 := stepStar_trans step_123' step4
  have h_r2 : ((([3] : List (Fin 5)) ^ (b + 1) +>
      (3:Fin 5) >> (1:Fin 5) >> default) : ListBlank (Fin 5)) =
              (([3] : List (Fin 5)) ^ (b + 2) +> ([1] : List (Fin 5)) ^ 1 +> default) := by
    have h_pow_3 : ([3] : List (Fin 5)) ^ (b + 2) = ([3] : List (Fin 5)) ^ (b + 1) ++ [3] := by
      have h : b + 2 = b + 1 + 1 := by omega
      rw [h, list_pow_add]; rfl
    have h_pow_1 : ([1] : List (Fin 5)) ^ 1 = [1] := by rfl
    rw [h_pow_3, h_pow_1, Turing.ListBlank.append_assoc]
    rfl
  obtain ⟨n, hn⟩ := step_1234
  use n
  rw [← h_r2]
  exact hn

end R2

namespace R3


/--
Given a list of `s` repeated elements `a`,
    appending it to `a >> l` is the same as prepending `a` to `[a]^s +> l`.
-/
private theorem list_pow_append_one {Γ : Type*} [Inhabited Γ] (s : Nat) (a : Γ) (l : ListBlank Γ) :
  ([a]^s) +> (a >> l) = a >> ([a]^s +> l) := by
  -- We prove this by induction on the count `s`. The base case is trivial, and the inductive step
  -- just shifts the cons operator outside.
  induction s generalizing l with
  | zero => rfl
  | succ s ih =>
    change a >> ([a]^s +> (a >> l)) = a >> (a >> ([a]^s +> l))
    rw [ih]

/--
**Shift Rule 1**: $\text{A}{>}\ 3^s \xrightarrow{s} 1^s\ \text{A}{>}$
-/
private theorem shift_rule_1 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
  ((l <+ ([1] : List (Fin 5)) ^ s) {{A}}> r) := by
  -- We prove Shift Rule 1 by induction on s. The base case s=0 is trivial (0 steps). In the
  -- inductive step s+1, the machine reads 3, writes 1, and moves right, which corresponds to
  -- prepending 1 to the left side and continuing the induction hypothesis on the remaining s
  -- elements.
  induction s generalizing l with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    change (l {{A}}> ((3:Fin 5) >> ([3]^s +> r))) [target_tm]⊢*
        (((1:Fin 5) >> (l <+ [1]^s)) {{A}}> r)
    rw [←list_pow_append_one s (1:Fin 5) l]
    refine stepStar_trans (step_stepStar _ _ _ ?_) (ih ((1:Fin 5) >> l))
    dsimp [step, target_tm]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl


/--
**Shift Rule 2**: $1^s\ {<}\text{A} \xrightarrow{s} {<}\text{A}\ 3^s$
-/
private theorem shift_rule_2 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ s +> l) <{{A}} r) [target_tm]⊢*
  (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  -- We prove Shift Rule 2 by induction on s. The base case s=0 is trivial (0 steps). In the
  -- inductive step s+1, the machine reads 1, writes 3, and moves left, prepending 3 to the right
  -- side and recursively calling the induction hypothesis for s elements.
  induction s generalizing r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    change (((1:Fin 5) >> ([1]^s +> l)) <{{A}} r) [target_tm]⊢*
        (l <{{A}} ((3:Fin 5) >> ([3]^s +> r)))
    rw [←list_pow_append_one s (3:Fin 5) r]
    refine stepStar_trans (step_stepStar _ _ _ ?_) (ih ((3:Fin 5) >> r))
    dsimp [step, target_tm]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl

/--
**Shift Rule 3**: $\text{B}{>}\ 3^s \xrightarrow{s} 4^s\ \text{B}{>}$
-/
private theorem shift_rule_3 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
  ((l <+ ([4] : List (Fin 5)) ^ s) {{B}}> r) := by
  -- We prove Shift Rule 3 by induction on s. The base case s=0 is trivial (0 steps). In the
  -- inductive step s+1, B reads 3, writes 4, and moves right, which corresponds to prepending 4 to
  -- the left side and continuing the induction hypothesis on the remaining s elements.
  induction s generalizing l with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    change (l {{B}}> ((3:Fin 5) >> ([3]^s +> r))) [target_tm]⊢*
        (((4:Fin 5) >> (l <+ [4]^s)) {{B}}> r)
    rw [←list_pow_append_one s (4:Fin 5) l]
    refine stepStar_trans (step_stepStar _ _ _ ?_) (ih ((4:Fin 5) >> l))
    dsimp [step, target_tm]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl

/--
**Shift Rule 4**: $4^s\ {<}\text{B} \xrightarrow{s} {<}\text{B}\ 1^s$
-/
private theorem shift_rule_4 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([4] : List (Fin 5)) ^ s +> l) <{{B}} r) [target_tm]⊢*
  (l <{{B}} (([1] : List (Fin 5)) ^ s +> r)) := by
  -- We prove Shift Rule 4 by induction on s. The base case s=0 is trivial (0 steps). In the
  -- inductive step s+1, B reads 4, writes 1, and moves left, prepending 1 to the right side and
  -- recursively calling the induction hypothesis for s elements.
  induction s generalizing r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    change (((4:Fin 5) >> ([4]^s +> l)) <{{B}} r) [target_tm]⊢*
        (l <{{B}} ((1:Fin 5) >> ([1]^s +> r)))
    rw [←list_pow_append_one s (1:Fin 5) r]
    refine stepStar_trans (step_stepStar _ _ _ ?_) (ih ((1:Fin 5) >> r))
    dsimp [step, target_tm]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl



/--
The intermediate configuration $C(x, y, z) := 0^\infty\ 1\ 4^x\ {<}\text{A}\ 3^y\ 1^z\ 2\ 0^\infty$.
-/
private def Config_C (x y z : Nat) :=
  (default << 1 <+ ([4] : List (Fin 5)) ^ x)
    <{{A}} (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ z +> [2] +> default)

/--
**Lemma 1 (Shift Lemma):** For $x > 0$ and $z > 0$, $C(x, y, z) \xrightarrow{2y+3} C(x - 1, y + 2,
    z - 1)$.
-/
private theorem shift_lemma (x y z : Nat) :
  (Config_C (x + 1) y (z + 1)) [target_tm]⊢* (Config_C x (y + 2) z) := by
  -- We prove the Shift Lemma by executing: A reads 4 and writes 1 (1 step), Shift Rule 1 shifts A
  -- right over 3s (y steps), A reads 1 and writes 3 (1 step), Shift Rule 2 shifts A left over 1s
  -- (y+1 steps). The total sequence translates C(x+1, y, z+1) to C(x, y+2, z).
  dsimp [Config_C]
  change (((4 : Fin 5) >> (default << 1 <+ ([4] : List (Fin 5)) ^ x)) <{{A}} _) [target_tm]⊢* _
  -- Step 1: A reads 4, writes 1, moves right
  have h1 : (((4 : Fin 5) >> (default << 1 <+
      ([4] : List (Fin 5)) ^ x)) <{{A}} (([3]:List (Fin 5)) ^ y +> [1]^(z+1) +> 2 >>
      default)) [target_tm]⊢
             ((default << 1 <+ ([4] : List (Fin 5)) ^ x) <+
                 [(1:Fin 5)]) {{A}}> (([3]:List (Fin 5)) ^ y +> [1]^(z+1) +> 2 >> default) := by
    dsimp [step, target_tm]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl
  -- Step 2: Shift Rule 1
  have h2 :=
      shift_rule_1 y ((default << 1 <+ ([4] : List (Fin 5)) ^ x) <+
          [(1:Fin 5)]) (([1] : List (Fin 5)) ^ (z+1) +> [2] +> default)
  -- Step 3: Rearrange lists to expose 1 for step 4
  have H1z : ([1] : List (Fin 5)) ^ (z+1) +> [2] +> default = (1:Fin 5) >> ([1]^z +> [2] +>
      default) := rfl
  have Hleft : ((default << 1 <+ ([4] : List (Fin 5)) ^ x) <+ [(1:Fin 5)]) <+
      ([1]:List (Fin 5)) ^ y = (default << 1 <+ ([4] : List (Fin 5)) ^ x) <+
      ([1]:List (Fin 5)) ^ (y+1) := by
    change ([1]:List (Fin 5)) ^ y +> (1:Fin 5) >> (default << 1 <+ ([4] : List (Fin 5)) ^ x) = _
    rw [list_pow_append_one]
    rfl
  rw [H1z, Hleft] at h2
  -- Step 4: A reads 1, writes 3, moves left
  have h3 : (((default << 1 <+ ([4] : List (Fin 5)) ^ x) <+
      ([1]:List (Fin 5)) ^ (y+1)) {{A}}> ((1:Fin 5) >> ([1]^z +> 2 >> default))) [target_tm]⊢
            (((default << 1 <+ ([4] : List (Fin 5)) ^ x) <+
                ([1]:List (Fin 5)) ^ (y+1)) <{{A}} ((3:Fin 5) >> ([1]^z +> 2 >> default))) := by
    dsimp [step, target_tm]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl
  -- Step 5: Shift Rule 2
  have h4 :=
      shift_rule_2 (y+1) (default << 1 <+ ([4] : List (Fin 5)) ^ x) ((3:Fin 5) >> ([1]^z +> [2] +>
      default))
  have H3 : ([3]:List (Fin 5)) ^ (y+1) +> (3:Fin 5) >> ([1]^z +> [2] +>
      default) = ([3]:List (Fin 5)) ^ (y+2) +> ([1]^z +> [2] +> default) := by
    rw [list_pow_append_one]
    rfl
  rw [H3] at h4
  -- Combine all steps
  refine stepStar_trans (step_stepStar _ _ _ h1) ?_
  refine stepStar_trans h2 ?_
  refine stepStar_trans (step_stepStar _ _ _ h3) h4



/--
**Lemma 2 (Reset Lemma):** For $y \ge 0$ and $z \ge 2$, $C(0, y, z) \xrightarrow{y+9} C(y, 3,
    z - 2)$.
-/
private theorem reset_lemma (y z : Nat) :
  (Config_C 0 y (z + 2)) [target_tm]⊢* (Config_C y 3 z) := by
  -- We prove the Reset Lemma by simulating 9 individual steps and 1 macro step (Shift Rule 3) over
  -- y+1 elements. A reads 0, writes 1, goes left to A reading 1, writes 3, goes left. B reads 0,
  -- Shift Rule 3 applies. B reads 1, writes 2. A reads 1, writes 3, goes left, etc., perfectly
  -- resolving into C(y, 3, z - 2).
  dsimp [Config_C]
  -- Step 1
  have h1 : ((default << 1) <{{A}} (([3]:List (Fin 5)) ^ y +> [1]^(z+2) +> [2] +>
      default)) [target_tm]⊢
            (default <{{A}} ((3:Fin 5) >> ([3]:List (Fin 5)) ^ y +> [1]^(z+2) +> [2] +> default)) :=
                by
    simp [step, target_tm, A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  -- Step 2
  have h2 : (default <{{A}} ((3:Fin 5) >> ([3]:List (Fin 5)) ^ y +> [1]^(z+2) +> [2] +>
      default)) [target_tm]⊢
            ((1:Fin 5) >> default) {{B}}> ((3:Fin 5) >> ([3]:List (Fin 5)) ^ y +> [1]^(z+2) +>
                [2] +>
                default) := by
    simp [step, target_tm, A, B, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  -- Step 3: Shift Rule 3
  have H3 : (3:Fin 5) >> ([3]:List (Fin 5)) ^ y +> [1]^(z+2) +> [2] +>
      default = ([3]:List (Fin 5)) ^ (y+1) +> [1]^(z+2) +> [2] +> default := rfl
  have h3_raw :=
      shift_rule_3 (y+1) ((1:Fin 5) >> default) (([1] : List (Fin 5)) ^ (z+2) +> [2] +> default)
  have h3 : (((1:Fin 5) >> default) {{B}}> ((3:Fin 5) >> ([3]:List (Fin 5)) ^ y +> [1]^(z+2) +>
      [2] +> default)) [target_tm]⊢*
            ((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) {{B}}> ((1:Fin 5) >>
                ([1]:List (Fin 5)) ^ (z+1) +> [2] +> default)) := by
    have H1z : ([1]:List (Fin 5)) ^ (z+2) +> [2] +>
        default = (1:Fin 5) >> ([1]:List (Fin 5)) ^ (z+1) +> [2] +> default := rfl
    rw [H3, H1z]
    exact h3_raw
  -- Step 4
  have h4 : ((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) {{B}}> ((1:Fin 5) >>
      ([1]:List (Fin 5)) ^ (z+1) +> [2] +> default)) [target_tm]⊢
            ((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) <+
                [(2:Fin 5)]) {{A}}> ((1:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default) := by
    have H1z : ([1]:List (Fin 5)) ^ (z+1) +> [2] +> default = (1:Fin 5) >> ([1]:List (Fin 5)) ^ z +>
        [2] +> default := rfl
    change _ [target_tm]⊢ _
    rw [H1z]
    dsimp [step, target_tm, A, B, Option.map]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move]
  -- Step 5
  have h5 : (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) <+
      [(2:Fin 5)]) {{A}}> ((1:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default)) [target_tm]⊢
            (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) <+
                [(2:Fin 5)]) <{{A}} ((3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default)) := by
    simp [step, target_tm, A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  -- Step 6
  have h6 : (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) <+
      [(2:Fin 5)]) <{{A}} ((3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default)) [target_tm]⊢
            ((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) <{{A}} ((1:Fin 5) >>
                (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default)) := by
    simp [step, target_tm, A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  -- Step 7
  have h7 : ((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) <{{A}} ((1:Fin 5) >>
      (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default)) [target_tm]⊢
            (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ y) <+
                [(1:Fin 5)]) {{A}}> ((1:Fin 5) >> (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +>
                default)) := by
    have H : (((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ (y+1)) =
        (4:Fin 5) >> (((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ y) := rfl
    change _ [target_tm]⊢ _
    rw [H]
    simp [step, target_tm, A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  -- Step 8
  have h8 : (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ y) <+
      [(1:Fin 5)]) {{A}}> ((1:Fin 5) >> (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +>
      default)) [target_tm]⊢
            (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ y) <+
                [(1:Fin 5)]) <{{A}} ((3:Fin 5) >> (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +>
                default)) := by
    simp [step, target_tm, A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  -- Step 9
  have h9 : (((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ y) <+
      [(1:Fin 5)]) <{{A}} ((3:Fin 5) >> (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +>
      default)) [target_tm]⊢
            ((((1:Fin 5) >> default) <+ ([4]:List (Fin 5)) ^ y) <{{A}} ((3:Fin 5) >> (3:Fin 5) >>
                (3:Fin 5) >> ([1]:List (Fin 5)) ^ z +> [2] +> default)) := by
    simp [step, target_tm, A, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        Turing.Tape.move]
  refine stepStar_trans (step_stepStar _ _ _ h1) ?_
  refine stepStar_trans (step_stepStar _ _ _ h2) ?_
  refine stepStar_trans h3 ?_
  refine stepStar_trans (step_stepStar _ _ _ h4) ?_
  refine stepStar_trans (step_stepStar _ _ _ h5) ?_
  refine stepStar_trans (step_stepStar _ _ _ h6) ?_
  refine stepStar_trans (step_stepStar _ _ _ h7) ?_
  refine stepStar_trans (step_stepStar _ _ _ h8) ?_
  exact step_stepStar _ _ _ h9



/--
**Macro-Step Lemma:** For $z \ge x + 2$, $C(x, y, z) \to C(y + 2x, 3, z - x - 2)$.
-/
private theorem macro_step_lemma (x y z : Nat) :
  (Config_C x y (z + x + 2)) [target_tm]⊢* (Config_C (y + 2 * x) 3 z) := by
  -- We prove the Macro-Step Lemma by induction on x. The base case x=0 is exactly the Reset Lemma.
  -- For the inductive step x+1, we first apply the Shift Lemma to reduce x by 1 and transform
  -- C(x+1, y, z+x+1+2) to C(x, y+2, z+x+2), and then apply the inductive hypothesis on x and y+2 to
  -- reach the final configuration.
  induction x generalizing y with
  | zero =>
    have h := reset_lemma y z
    exact h
  | succ x ih =>
    have h1 : z + (x + 1) + 2 = (z + x + 2) + 1 := by omega
    have h2 : y + 2 * (x + 1) = (y + 2) + 2 * x := by omega
    rw [h1]
    have h_shift := shift_lemma x y (z + x + 2)
    have h_ih := ih (y + 2)
    rw [h2]
    exact stepStar_trans h_shift h_ih



/--
**Lemma 3 (Startup Lemma):** $A(1, b, 1) \to C(5, 3, b - 2)$ for $b \ge 2$.
-/
private theorem startup_lemma (b : Nat) :
  (Config_A 1 (b + 2) 1) [target_tm]⊢* (Config_C 5 3 b) := by
  -- We prove the Startup Lemma by unrolling the initial 9 steps, then Shift Rule 1, Shift Rule 2,
  -- Shift Rule 3, Shift Rule 4, and another 30 step-by-step unrolled transitions. This accurately
  -- models the first 4b+48 steps to transform A(1, b, 1) to C(5, 3, b-2).
  dsimp [Config_A, Config_C]
  change (((4:Fin 5) >> 1 >> default) <{{A}} _) [target_tm]⊢* _
  execute
  refine stepStar_trans (shift_rule_1 (b+2) _ _) ?_
  change (_ {{A}}> (1:Fin 5) >> default) [target_tm]⊢* _
  execute
  have h_left : ([1] : List (Fin 5)) ^ (b + 2) +>
      (1:Fin 5) >> (1:Fin 5) >> default = ([1] : List (Fin 5)) ^ (b + 4) +> default := by
    have H1 : (1:Fin 5) >> (1:Fin 5) >> default = ([1]:List (Fin 5)) ^ 2 +> default := rfl
    rw [H1, listblank_append_append, ←list_pow_add]
  rw [h_left]
  refine stepStar_trans (shift_rule_2 (b+4) _ _) ?_
  execute
  have h_tail : (default : ListBlank (Fin 5)).tail = default := rfl
  rw [h_tail]
  have h_right : ([3] : List (Fin 5)) ^ (b + 4) +>
      (3:Fin 5) >> default = ([3] : List (Fin 5)) ^ (b + 5) +> default := by
    have H3 : (3:Fin 5) >> default = ([3]:List (Fin 5)) ^ 1 +> default := rfl
    rw [H3, listblank_append_append, ←list_pow_add]
  rw [h_right]
  refine stepStar_trans (shift_rule_3 (b+5) _ _) ?_
  execute
  refine stepStar_trans (shift_rule_4 (b+5) _ _) ?_
  have h_unpack1 : ([1]:List (Fin 5)) ^ (b+5) +>
      (2:Fin 5) >> (default : ListBlank (Fin 5)).tail =
      (1:Fin 5) >> (1:Fin 5) >> ([1]:List (Fin 5)) ^ (b+3) +> (2:Fin 5) >> default := by
    rw [h_tail]
    have H1 : b + 5 = 2 + (b + 3) := by omega
    rw [H1, list_pow_add, ←listblank_append_append]
    rfl
  rw [h_unpack1]
  execute
  have h_unpack2 : ([1]:List (Fin 5)) ^ (b+3) +>
      (2:Fin 5) >> default = (1:Fin 5) >> (1:Fin 5) >> (1:Fin 5) >> ([1]:List (Fin 5)) ^ b +>
      (2:Fin 5) >> default := by
    have H2 : b + 3 = 3 + b := by omega
    rw [H2, list_pow_add, ←listblank_append_append]
    rfl
  rw [h_unpack2]
  execute



private theorem endgame_shift_loop (x : Nat) (y : Nat) :
  (Config_C (x + 1) y x) [target_tm]⊢* (Config_C 1 (y + 2 * x) 0) := by
  induction x generalizing y with
  | zero =>
    change (Config_C 1 y 0) [target_tm]⊢* (Config_C 1 y 0)
    exact ⟨0, rfl⟩
  | succ x ih =>
    have h1 : y + 2 * (x + 1) = y + 2 + 2 * x := by omega
    rw [h1]
    have hs := shift_lemma (x+1) y x
    refine stepStar_trans hs (ih (y+2))

/--
**Lemma 4 (Endgame Lemma):** If $z = x - 1$, $C(x, 3, x - 1) \xrightarrow{2x^2 + 9x + 15} A(2x + 2,
    2, 2)$.
-/
private theorem endgame_lemma (x : Nat) :
  (Config_C (x+1) 3 x) [target_tm]⊢* (Config_A (2 * x + 4) 2 2) := by
  -- We prove the Endgame Lemma by first applying the Shift Lemma x times to reach C(0, 3+2x, 0).
  -- From there, the machine evaluates a series of operations involving Shift Rule 1, Shift Rule 2,
  -- Shift Rule 3, and several individual steps to finally output A(2x+2, 2, 2).
  have h_loop := endgame_shift_loop x 3
  refine stepStar_trans h_loop ?_
  dsimp [Config_C, Config_A]
  change (((4:Fin 5) >> 1 >> default) <{{A}} _) [target_tm]⊢* _
  execute
  have H : 3 + 2 * x + 2 = 2 * x + 5 := by omega
  refine stepStar_trans (shift_rule_1 (3 + 2 * x) _ _) ?_
  execute
  have h_left : ([1] : List (Fin 5)) ^ (3 + 2 * x) +>
      (1:Fin 5) >> (1:Fin 5) >> default = ([1] : List (Fin 5)) ^ (2 * x + 5) +> default := by
    have H1 : (1:Fin 5) >> (1:Fin 5) >> default = ([1]:List (Fin 5)) ^ 2 +> default := rfl
    rw [H1, listblank_append_append, ←list_pow_add, H]
  rw [h_left]
  refine stepStar_trans (shift_rule_2 (2 * x + 5) _ _) ?_
  execute
  have h_tail : (default : ListBlank (Fin 5)).tail = default := rfl
  rw [h_tail]
  refine stepStar_trans (shift_rule_3 (2 * x + 5) _ _) ?_
  -- Now B is reading 1!
  execute
  simp only [ListBlank.tail_default]
  have h_unpack : ([4]:List (Fin 5)) ^ (2*x+5) +>
      (1:Fin 5) >> default = (4:Fin 5) >> ([4]:List (Fin 5)) ^ (2*x+4) +> (1:Fin 5) >> default := by
    have H4 : 2 * x + 5 = 1 + (2 * x + 4) := by omega
    rw [H4, list_pow_add, ←listblank_append_append]
    rfl
  rw [h_unpack]
  execute



private theorem pow_bound (n : Nat) : n + 12 ≤ 2 ^ (n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2^(n+1+4) = 2 * 2 ^ (n + 4) := by
      have H : n+1+4 = (n+4)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    omega

private theorem pow_bound_8 (n : Nat) : n + 8 ≤ 2 ^ (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2^(n+1+3) = 2 * 2 ^ (n + 3) := by
      have H : n+1+3 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    omega

/--
**Lemma 5 (Macro-Step Loop)**
-/
private theorem macro_step_loop (n : Nat) (b : Nat) (h_z : 2 ^ (n + 3) - n - 8 ≤ b - 2) :
  (Config_C 5 3 (b - 2)) [target_tm]⊢*
      (Config_C (2 ^ (n + 3) - 3) 3 (b - (2 ^ (n + 3) - n - 6))) := by
  induction n with
  | zero =>
    have h1 : 2^(0+3) - 3 = 5 := rfl
    have h2 : b - (2^(0+3) - 0 - 6) = b - 2 := rfl
    rw [h1, h2]
  | succ n ih =>
    have hbnd := pow_bound_8 n
    have hbnd2 := pow_bound_8 (n+1)
    have h1 : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by
      have H : n+4 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    have h1_sub : 2^(n+1+3) = 2 * 2 ^ (n + 3) := by
      have H : n+1+3 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    rw [h1_sub] at h_z
    have hn_le : 2 ^ (n + 3) - n - 8 ≤ b - 2 := by omega
    have h_prev := ih hn_le
    have h_step := macro_step_lemma (2 ^ (n + 3) - 3) 3 (b - (2 * 2 ^ (n + 3) - (n+1) - 6))
    have h_rewrite_z : b - (2 ^ (n + 3) - n - 6) =
        (b - (2 * 2 ^ (n + 3) - (n+1) - 6)) + (2 ^ (n + 3) - 3) + 2 := by omega
    have h_rewrite_x : 3 + 2 * (2 ^ (n + 3) - 3) = 2 * 2 ^ (n + 3) - 3 := by omega
    rw [h_rewrite_z] at h_prev
    rw [h_rewrite_x] at h_step
    have h_final : b - (2^(n+1+3) - (n+1) - 6) = b - (2 * 2 ^ (n + 3) - (n+1) - 6) := by rw [h1_sub]
    have h_final_x : 2^(n+1+3) - 3 = 2 * 2 ^ (n + 3) - 3 := by rw [h1_sub]
    rw [h_final, h_final_x]
    exact stepStar_trans h_prev h_step

-- Main proof
/-- Natural language claim: The main sequence of steps proving that A(1, b,
    1) evaluates to A(2*b - S_k, 2, 2). -/
private theorem rule_3 (b k : Nat) (hk : is_smallest_k b k) (h_eq : b = bVal k) :
  (Config_A 1 b 1) [target_tm]⊢* (Config_A (2 * b - sVal k  : ℕ) 2 2) := by
  have hk_ge : 3 ≤ k := hk.left
  set n := k - 3
  have hk_sub : k = n + 3 := by omega
  have hb_val : b = 2 ^ (n + 4) - n - 10 := by
    dsimp [bVal] at h_eq
    rw [hk_sub] at h_eq
    have H : n + 3 + 1 = n + 4 := by omega
    rw [H] at h_eq
    have H2 : 2 ^ (n + 4) - (n + 3) - 7 = 2 ^ (n + 4) - n - 10 := by
      have hbnd := pow_bound n
      omega
    rw [H2] at h_eq
    exact h_eq
  have hb_ge : 2 ≤ b := by
    rw [hb_val]
    have hbnd := pow_bound n
    omega
  have h1 := startup_lemma (b - 2)
  have hb_rewrite : (b - 2) + 2 = b := by omega
  rw [hb_rewrite] at h1
  have h_z : 2 ^ (n + 3) - n - 8 ≤ b - 2 := by
    rw [hb_val]
    have hbnd := pow_bound n
    have H_pow : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by
      have H : n+4 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    omega
  have h2 := macro_step_loop n b h_z
  have h_end_cond : b - (2 ^ (n + 3) - n - 6) = 2 ^ (n + 3) - 4 := by
    rw [hb_val]
    have hbnd := pow_bound n
    have hbnd2 := pow_bound_8 n
    have H_pow : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by
      have H : n+4 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    omega
  rw [h_end_cond] at h2
  have h3 := endgame_lemma (2 ^ (n + 3) - 4)
  have h_end_rewrite : (2 ^ (n + 3) - 4) + 1 = 2 ^ (n + 3) - 3 := by
    have hbnd := pow_bound_8 n
    omega
  rw [h_end_rewrite] at h3
  have h_final_rewrite : 2 * (2 ^ (n + 3) - 4) + 4 = 2 * b - sVal k := by
    dsimp [sVal]
    rw [hk_sub, hb_val]
    have hbnd := pow_bound n
    have hbnd2 := pow_bound_8 n
    have H_pow : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by
      have H : n+4 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    have H_pow2 : 2^(n+3+1) = 2 * 2 ^ (n + 3) := by
      have H : n+3+1 = (n+3)+1 := by omega
      rw [H, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    omega
  rw [h_final_rewrite] at h3
  exact stepStar_trans (stepStar_trans h1 h2) h3

end R3

namespace R4


/-- Natural language statement: Right-associative list blank append. -/
private theorem listblank_append_append_right {Γ : Type*} [Inhabited Γ] (s : ListBlank Γ) (l₁ l₂ :
    List Γ) :
    l₂ +> (l₁ +> s) = (l₂ ++ l₁) +> s := by
  -- Proof Outline: Uses the left-associative definition equivalence.
  exact listblank_append_append s l₁ l₂

/-- Natural language statement: Definition of intermediate configuration C(x, y, z). -/
private def Config_C (x y z : Nat) :=
  (default << (1 : Fin 5) <+ ([4] : List (Fin 5)) ^ x)
    <{{A}} (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ z +> [(2 : Fin 5)] +> default)



/--
Natural language statement: Shift Rule 1: A> 3^s -> 1^s A> step.
-/
private theorem shift_rule_1_step (l r : ListBlank (Fin 5)) :
  (l {{A}}> ([3] +> r)) [target_tm]⊢ (([1] +> l) {{A}}> r) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
Natural language statement: Shift Rule 1: A> 3^s -> 1^s A>.
-/
private theorem shift_rule_1 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
  ((([1] : List (Fin 5)) ^ s +> l) {{A}}> r) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step : (l {{A}}> (([3] : List (Fin 5)) ^ (s+1) +> r)) [target_tm]⊢
                  ((([1] : List (Fin 5)) +> l) {{A}}> (([3] : List (Fin 5)) ^ s +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
      have : ([3] : List (Fin 5)) ^ (s+1) +> r = ([3] : List (Fin 5)) +>
          (([3] : List (Fin 5)) ^ s +>
          r) := rfl
      rw [this]
      exact shift_rule_1_step l _
    have h_star := ih (([1] : List (Fin 5)) +> l) r
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_star
    have h_eq : ([1] : List (Fin 5)) ^ s +> (([1] : List (Fin 5)) +>
        l) = ([1] : List (Fin 5)) ^ (s+1) +> l := by
  -- Proof Outline: Follows by symbolic execution or induction.
      rw [listblank_append_append_right]
      have : ([1] : List (Fin 5)) ^ s ++ [1] = [1] ++ ([1] : List (Fin 5)) ^ s :=
          list_pow_add_comm [1] s 1
      rw [this]
      rfl
    rw [h_eq] at h_trans
    exact h_trans

/--
Natural language statement: Shift Rule 2: 1^s <A -> <A 3^s step.
-/
private theorem shift_rule_2_step (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) +> l) <{{A}} r) [target_tm]⊢ (l <{{A}} (([3] : List (Fin 5)) +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
Natural language statement: Shift Rule 2: 1^s <A -> <A 3^s.
-/
private theorem shift_rule_2 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ s +> l) <{{A}} r) [target_tm]⊢*
  (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step : ((([1] : List (Fin 5)) ^ (s+1) +> l) <{{A}} r) [target_tm]⊢
                  ((([1] : List (Fin 5)) ^ s +> l) <{{A}} (([3] : List (Fin 5)) +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
      have : ([1] : List (Fin 5)) ^ (s+1) +> l = ([1] : List (Fin 5)) +>
          (([1] : List (Fin 5)) ^ s +>
          l) := rfl
      rw [this]
      exact shift_rule_2_step _ _
    have h_star := ih l (([3] : List (Fin 5)) +> r)
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_star
    have h_eq : ([3] : List (Fin 5)) ^ s +> (([3] : List (Fin 5)) +>
        r) = ([3] : List (Fin 5)) ^ (s+1) +> r := by
  -- Proof Outline: Follows by symbolic execution or induction.
      rw [listblank_append_append_right]
      have : ([3] : List (Fin 5)) ^ s ++ [3] = [3] ++ ([3] : List (Fin 5)) ^ s :=
          list_pow_add_comm [3] s 1
      rw [this]
      rfl
    rw [h_eq] at h_trans
    exact h_trans

/--
Natural language statement: Shift Rule 3: B> 3^s -> 4^s B> step.
-/
private theorem shift_rule_3_step (l r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) +> r)) [target_tm]⊢ ((([4] : List (Fin 5)) +> l) {{B}}> r) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [B]

/--
Natural language statement: Shift Rule 3: B> 3^s -> 4^s B>.
-/
private theorem shift_rule_3 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
  ((([4] : List (Fin 5)) ^ s +> l) {{B}}> r) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step : (l {{B}}> (([3] : List (Fin 5)) ^ (s+1) +> r)) [target_tm]⊢
                  ((([4] : List (Fin 5)) +> l) {{B}}> (([3] : List (Fin 5)) ^ s +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
      have : ([3] : List (Fin 5)) ^ (s+1) +> r = ([3] : List (Fin 5)) +>
          (([3] : List (Fin 5)) ^ s +>
          r) := rfl
      rw [this]
      exact shift_rule_3_step l _
    have h_star := ih (([4] : List (Fin 5)) +> l) r
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_star
    have h_eq : ([4] : List (Fin 5)) ^ s +> (([4] : List (Fin 5)) +>
        l) = ([4] : List (Fin 5)) ^ (s+1) +> l := by
  -- Proof Outline: Follows by symbolic execution or induction.
      rw [listblank_append_append_right]
      have : ([4] : List (Fin 5)) ^ s ++ [4] = [4] ++ ([4] : List (Fin 5)) ^ s :=
          list_pow_add_comm [4] s 1
      rw [this]
      rfl
    rw [h_eq] at h_trans
    exact h_trans

/--
Natural language statement: Shift Rule 4: 4^s <B -> <B 1^s step.
-/
private theorem shift_rule_4_step (l r : ListBlank (Fin 5)) :
  ((([4] : List (Fin 5)) +> l) <{{B}} r) [target_tm]⊢ (l <{{B}} (([1] : List (Fin 5)) +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [B]

/--
Natural language statement: Shift Rule 4: 4^s <B -> <B 1^s.
-/
private theorem shift_rule_4 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([4] : List (Fin 5)) ^ s +> l) <{{B}} r) [target_tm]⊢*
  (l <{{B}} (([1] : List (Fin 5)) ^ s +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step : ((([4] : List (Fin 5)) ^ (s+1) +> l) <{{B}} r) [target_tm]⊢
                  ((([4] : List (Fin 5)) ^ s +> l) <{{B}} (([1] : List (Fin 5)) +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
      have : ([4] : List (Fin 5)) ^ (s+1) +> l = ([4] : List (Fin 5)) +>
          (([4] : List (Fin 5)) ^ s +>
          l) := rfl
      rw [this]
      exact shift_rule_4_step _ _
    have h_star := ih l (([1] : List (Fin 5)) +> r)
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_star
    have h_eq : ([1] : List (Fin 5)) ^ s +> (([1] : List (Fin 5)) +>
        r) = ([1] : List (Fin 5)) ^ (s+1) +> r := by
  -- Proof Outline: Follows by symbolic execution or induction.
      rw [listblank_append_append_right]
      have : ([1] : List (Fin 5)) ^ s ++ [1] = [1] ++ ([1] : List (Fin 5)) ^ s :=
          list_pow_add_comm [1] s 1
      rw [this]
      rfl
    rw [h_eq] at h_trans
    exact h_trans



/-- Natural language statement: Intermediate step 1 for Lemma 1. -/
private theorem lemma_1_step1 (x' y z' : Nat) :
  ((([4] : List (Fin 5)) ^ (x' + 1) +> 1 >> default) <{{A}} (([3] : List (Fin 5)) ^ y +>
      ([1] : List (Fin 5)) ^ (z' + 1) +> 2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ (z' + 1) +>
      2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h : ([4] : List (Fin 5)) ^ (x' + 1) +> 1 >> default = ([4] : List (Fin 5)) +>
      (([4] : List (Fin 5)) ^ x' +> 1 >> default) := rfl
  rw [h]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Natural language statement: Intermediate step 2 for Lemma 1. -/
private theorem lemma_1_step2 (x' y z' : Nat) :
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ (z' + 1) +>
      2 >> default)) [target_tm]⊢*
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (([1] : List (Fin 5)) ^ (z' + 1) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  exact shift_rule_1 y _ _

/-- Natural language statement: Intermediate step 3 for Lemma 1. -/
private theorem lemma_1_step3 (x' y z' : Nat) :
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (([1] : List (Fin 5)) ^ (z' + 1) +> 2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) <{{A}} (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default)) :=
          by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h : ([1] : List (Fin 5)) ^ (z' + 1) +> 2 >> default = ([1] : List (Fin 5)) +>
      (([1] : List (Fin 5)) ^ z' +> 2 >> default) := rfl
  rw [h]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Natural language statement: Intermediate step 4 for Lemma 1. -/
private theorem lemma_1_step4 (x' y z' : Nat) :
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) <{{A}} (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +>
      2 >> default)) [target_tm]⊢*
  ((([4] : List (Fin 5)) ^ x' +> 1 >> default) <{{A}} (([3] : List (Fin 5)) ^ (y+2) +>
      ([1] : List (Fin 5)) ^ z' +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default =
                ([1] : List (Fin 5)) ^ (y+1) +> (([4] : List (Fin 5)) ^ x' +> 1 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    calc ([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +> 1 >>
        default
      _ = (([1] : List (Fin 5)) ^ y ++ [1]) +> (([4] : List (Fin 5)) ^ x' +> 1 >> default) :=
          listblank_append_append_right _ _ _
      _ = ([1] : List (Fin 5)) ^ (y+1) +> (([4] : List (Fin 5)) ^ x' +> 1 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([1] : List (Fin 5)) ^ y ++ [1] = ([1] : List (Fin 5)) ^ (y+1) :=
            list_pow_add_comm [1] y 1
        rw [this]
  have h_right : ([3] : List (Fin 5)) ^ (y+2) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default =
                 ([3] : List (Fin 5)) ^ (y+1) +> (([3] : List (Fin 5)) +>
                     ([1] : List (Fin 5)) ^ z' +>
                     2 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    symm
    calc ([3] : List (Fin 5)) ^ (y+1) +> (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +>
        2 >> default)
      _ = (([3] : List (Fin 5)) ^ (y+1) ++ [3]) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default :=
          listblank_append_append_right _ _ _
      _ = ([3] : List (Fin 5)) ^ (y+2) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([3] : List (Fin 5)) ^ (y+1) ++ [3] = ([3] : List (Fin 5)) ^ (y+2) :=
            list_pow_add_comm [3] (y+1) 1
        rw [this]
  rw [h_left, h_right]
  exact shift_rule_2 (y+1) _ _

/--
**Lemma 1 (Shift Lemma):** For $x > 0$ and $z > 0$, $C(x, y, z) \to C(x - 1, y + 2, z - 1)$.
-/
private theorem lemma_1 (x' y z' : Nat) :
  (Config_C (x' + 1) y (z' + 1)) [target_tm]⊢* (Config_C x' (y + 2) z') := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [Config_C]
  have s1 := lemma_1_step1 x' y z'
  have s2 := lemma_1_step2 x' y z'
  have s3 := lemma_1_step3 x' y z'
  have s4 := lemma_1_step4 x' y z'
  have t1 := stepStar_trans (step_stepStar target_tm _ _ s1) s2
  have t2 := stepStar_trans t1 (step_stepStar target_tm _ _ s3)
  have t3 := stepStar_trans t2 s4
  exact t3



/--
Natural language statement: A specific intermediate step 1 for Lemma 2.
-/
private theorem lemma_2_step1 (y' z' : Nat) :
  ((1 >> default) <{{A}} (([3] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) [target_tm]⊢
  (default <{{A}} (([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  unfold step
  simp only [A, target_tm, Tape.write, Tape.move]
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  have h_right : ([3] : List (Fin 5)) ^ (y'+2) +> ([1] : List (Fin 5)) ^ (z'+2) +> 2 >> default =
                 ([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ (y'+1) +>
                     ([1] : List (Fin 5)) ^ (z'+2) +> 2 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    symm
    calc ([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ (y'+1) +> ([1] : List (Fin 5)) ^ (z'+2) +>
        2 >> default)
      _ = ([3] ++ ([3] : List (Fin 5)) ^ (y'+1)) +> ([1] : List (Fin 5)) ^ (z'+2) +> 2 >> default :=
          listblank_append_append_right _ _ _
      _ = ([3] : List (Fin 5)) ^ (y'+2) +> ([1] : List (Fin 5)) ^ (z'+2) +> 2 >> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : [3] ++ ([3] : List (Fin 5)) ^ (y'+1) = ([3] : List (Fin 5)) ^ (y'+2) := by
  -- Proof Outline: Follows by symbolic execution or induction.
          have h1 : ([3] : List (Fin 5)) ^ 1 ++ ([3] : List (Fin 5)) ^ (y'+1) =
              ([3] : List (Fin 5)) ^ (y'+2) := by
  -- Proof Outline: Follows by symbolic execution or induction.
            rw [← list_pow_add]
            congr 1
            omega
          exact h1
        rw [this]
  rw [h_right]
  rfl

/--
Natural language statement: A specific intermediate step 2 for Lemma 2.
-/
private theorem lemma_2_step2 (y' z' : Nat) :
  (default <{{A}} (([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) [target_tm]⊢
  ((1 >> default) {{B}}> (([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  simp [step, Tape.write, Tape.move, target_tm, A, B]

/--
Natural language statement: A specific intermediate step 3 for Lemma 2.
-/
private theorem lemma_2_step3 (y' z' : Nat) :
  ((1 >> default) {{B}}> (([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) [target_tm]⊢*
  ((([4] : List (Fin 5)) ^ (y' + 2) +> 1 >> default) {{B}}> (([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  exact shift_rule_3 (y'+2) _ _

/--
Natural language statement: A specific intermediate step 4 for Lemma 2.
-/
private theorem lemma_2_step4 (y' z' : Nat) :
  ((([4] : List (Fin 5)) ^ (y' + 2) +> 1 >> default) {{B}}> (([1] : List (Fin 5)) ^ (z' + 2) +>
      2 >> default)) [target_tm]⊢
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +>
      1 >> default) {{A}}> (([1] : List (Fin 5)) ^ (z' + 1) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_right : ([1] : List (Fin 5)) ^ (z'+2) +> 2 >> default = ([1] : List (Fin 5)) +>
      (([1] : List (Fin 5)) ^ (z'+1) +> 2 >> default) := rfl
  rw [h_right]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A, B]

/--
Natural language statement: A specific intermediate step 5 for Lemma 2.
-/
private theorem lemma_2_step5 (y' z' : Nat) :
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +>
      1 >> default) {{A}}> (([1] : List (Fin 5)) ^ (z' + 1) +> 2 >> default)) [target_tm]⊢
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +>
      1 >> default) <{{A}} (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default)) :=
          by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_right : ([1] : List (Fin 5)) ^ (z'+1) +> 2 >> default = ([1] : List (Fin 5)) +>
      (([1] : List (Fin 5)) ^ z' +> 2 >> default) := rfl
  rw [h_right]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
Natural language statement: A specific intermediate step 6 for Lemma 2.
-/
private theorem lemma_2_step6 (y' z' : Nat) :
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +>
      1 >> default) <{{A}} (([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +>
      2 >> default)) [target_tm]⊢
  ((([4] : List (Fin 5)) ^ (y' + 2) +> 1 >> default) <{{A}} (([1] : List (Fin 5)) +>
      ([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
Natural language statement: A specific intermediate step 7 for Lemma 2.
-/
private theorem lemma_2_step7 (y' z' : Nat) :
  ((([4] : List (Fin 5)) ^ (y' + 2) +> 1 >> default) <{{A}} (([1] : List (Fin 5)) +>
      ([3] : List (Fin 5)) +> ([1] : List (Fin 5)) ^ z' +> 2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 1) +>
      1 >> default) {{A}}> (([1] : List (Fin 5)) +> ([3] : List (Fin 5)) +>
      ([1] : List (Fin 5)) ^ z' +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([4] : List (Fin 5)) ^ (y'+2) +> 1 >> default = ([4] : List (Fin 5)) +>
      (([4] : List (Fin 5)) ^ (y'+1) +> 1 >> default) := rfl
  rw [h_left]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
Natural language statement: A specific intermediate step 8.1 for Lemma 2.
-/
private theorem lemma_2_step8_1 (y' z' : Nat) :
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 1) +>
      1 >> default) {{A}}> (([1] : List (Fin 5)) +> ([3] : List (Fin 5)) +>
      ([1] : List (Fin 5)) ^ z' +> 2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 1) +>
      1 >> default) <{{A}} (([3] : List (Fin 5)) +> ([3] : List (Fin 5)) +>
      ([1] : List (Fin 5)) ^ z' +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
Natural language statement: A specific intermediate step 8.2 for Lemma 2.
-/
private theorem lemma_2_step8_2 (y' z' : Nat) :
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 1) +>
      1 >> default) <{{A}} (([3] : List (Fin 5)) +> ([3] : List (Fin 5)) +>
      ([1] : List (Fin 5)) ^ z' +> 2 >> default)) [target_tm]⊢
  (Config_C (y' + 1) 3 z') := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [Config_C]
  have h_right : ([3] : List (Fin 5)) ^ 3 +> ([1] : List (Fin 5)) ^ z' +> 2 >> default =
                 ([3] : List (Fin 5)) +> ([3] : List (Fin 5)) +> ([3] : List (Fin 5)) +>
                     ([1] : List (Fin 5)) ^ z' +> 2 >> default := rfl
  rw [h_right]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/--
**Lemma 2 (Reset Lemma):** For $y \ge 1$ and $z \ge 2$, $C(0, y, z)   o C(y, 3, z - 2)$
-/
private theorem lemma_2 (y' z' : Nat) :
  (Config_C 0 (y' + 1) (z' + 2)) [target_tm]⊢* (Config_C (y' + 1) 3 z') := by
  -- Proof Outline: By chaining intermediate steps
  dsimp [Config_C]
  have s1 := lemma_2_step1 y' z'
  have s2 := lemma_2_step2 y' z'
  have s3 := lemma_2_step3 y' z'
  have s4 := lemma_2_step4 y' z'
  have s5 := lemma_2_step5 y' z'
  have s6 := lemma_2_step6 y' z'
  have s7 := lemma_2_step7 y' z'
  have s8_1 := lemma_2_step8_1 y' z'
  have s8_2 := lemma_2_step8_2 y' z'
  have t1 := stepStar_trans (step_stepStar target_tm _ _ s1) (step_stepStar target_tm _ _ s2)
  have t2 := stepStar_trans t1 s3
  have t3 := stepStar_trans t2 (step_stepStar target_tm _ _ s4)
  have t4 := stepStar_trans t3 (step_stepStar target_tm _ _ s5)
  have t5 := stepStar_trans t4 (step_stepStar target_tm _ _ s6)
  have t6 := stepStar_trans t5 (step_stepStar target_tm _ _ s7)
  have t7 := stepStar_trans t6 (step_stepStar target_tm _ _ s8_1)
  have t8 := stepStar_trans t7 (step_stepStar target_tm _ _ s8_2)
  exact t8



/-- Natural language statement: The tail of default ListBlank is default. -/
@[simp] private theorem default_tail_eq : (default : ListBlank (Fin 5)).tail = default := by
  -- Proof Outline: definition
  rfl

/-- Natural language statement: Intermediate step 1 for Lemma 3. -/
private theorem lemma_3_step1 (b' : Nat) :
  (Config_A 1 (b' + 2) 1) [target_tm]⊢
  ((([1] : List (Fin 5)) +> 1 >> default) {{A}}> (([3] : List (Fin 5)) ^ (b' + 2) +>
      1 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [Config_A]
  have h_left : default << 1 <+ ([4] : List (Fin 5)) ^ 1 = ([4] : List (Fin 5)) +> 1 >> default :=
      rfl
  have h_right : ([1] : List (Fin 5)) ^ 1 +> default = 1 >> default := rfl
  rw [h_left, h_right]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Natural language statement: Intermediate step 2 for Lemma 3. -/
private theorem lemma_3_step2 (b' : Nat) :
  ((([1] : List (Fin 5)) +> 1 >> default) {{A}}> (([3] : List (Fin 5)) ^ (b' + 2) +>
      1 >> default)) [target_tm]⊢*
  ((([1] : List (Fin 5)) ^ (b' + 2) +> ([1] : List (Fin 5)) +>
      1 >> default) {{A}}> (1 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  exact shift_rule_1 (b'+2) _ _

/-- Natural language statement: Intermediate step 3 for Lemma 3. -/
private theorem lemma_3_step3 (b' : Nat) :
  ((([1] : List (Fin 5)) ^ (b' + 2) +> ([1] : List (Fin 5)) +>
      1 >> default) {{A}}> (1 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) ^ (b' + 2) +> ([1] : List (Fin 5)) +>
      1 >> default) <{{A}} (3 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Natural language statement: Intermediate step 4 for Lemma 3. -/
private theorem lemma_3_step4 (b' : Nat) :
  ((([1] : List (Fin 5)) ^ (b' + 2) +> ([1] : List (Fin 5)) +>
      1 >> default) <{{A}} (3 >> default)) [target_tm]⊢*
  (default <{{A}} (([3] : List (Fin 5)) ^ (b' + 4) +> 3 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([1] : List (Fin 5)) ^ (b' + 2) +> ([1] : List (Fin 5)) +> 1 >> default =
                ([1] : List (Fin 5)) ^ (b' + 4) +> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
    have h1 : 1 >> default = ([1] : List (Fin 5)) +> default := rfl
    rw [h1]
    calc ([1] : List (Fin 5)) ^ (b' + 2) +> ([1] : List (Fin 5)) +> ([1] : List (Fin 5)) +> default
      _ = (([1] : List (Fin 5)) ^ (b' + 2) ++ [1]) +> ([1] : List (Fin 5)) +> default :=
          listblank_append_append_right _ _ _
      _ = ([1] : List (Fin 5)) ^ (b' + 3) +> ([1] : List (Fin 5)) +> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([1] : List (Fin 5)) ^ (b' + 2) ++ [1] = ([1] : List (Fin 5)) ^ (b' + 3) :=
            list_pow_add_comm [1] (b' + 2) 1
        rw [this]
      _ = (([1] : List (Fin 5)) ^ (b' + 3) ++ [1]) +> default := listblank_append_append_right _ _ _
      _ = ([1] : List (Fin 5)) ^ (b' + 4) +> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([1] : List (Fin 5)) ^ (b' + 3) ++ [1] = ([1] : List (Fin 5)) ^ (b' + 4) :=
            list_pow_add_comm [1] (b' + 3) 1
        rw [this]
  rw [h_left]
  exact shift_rule_2 (b'+4) _ _

/-- Natural language statement: Intermediate step 5 for Lemma 3. -/
private theorem lemma_3_step5 (b' : Nat) :
  (default <{{A}} (([3] : List (Fin 5)) ^ (b' + 4) +> 3 >> default)) [target_tm]⊢
  ((1 >> default) {{B}}> (([3] : List (Fin 5)) ^ (b' + 4) +> 3 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  simp [step, Tape.write, Tape.move, target_tm, A, B]

/-- Natural language statement: Intermediate step 6 for Lemma 3. -/
private theorem lemma_3_step6 (b' : Nat) :
  ((1 >> default) {{B}}> (([3] : List (Fin 5)) ^ (b' + 4) +> 3 >> default)) [target_tm]⊢*
  ((([4] : List (Fin 5)) ^ (b' + 5) +> 1 >> default) {{B}}> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_right : ([3] : List (Fin 5)) ^ (b' + 4) +> 3 >>
      default = ([3] : List (Fin 5)) ^ (b' + 5) +>
      default := by
  -- Proof Outline: Follows by symbolic execution or induction.
    have h1 : 3 >> default = ([3] : List (Fin 5)) +> default := rfl
    rw [h1]
    calc ([3] : List (Fin 5)) ^ (b' + 4) +> ([3] : List (Fin 5)) +> default
      _ = (([3] : List (Fin 5)) ^ (b' + 4) ++ [3]) +> default := listblank_append_append_right _ _ _
      _ = ([3] : List (Fin 5)) ^ (b' + 5) +> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([3] : List (Fin 5)) ^ (b' + 4) ++ [3] = ([3] : List (Fin 5)) ^ (b' + 5) :=
            list_pow_add_comm [3] (b' + 4) 1
        rw [this]
  rw [h_right]
  exact shift_rule_3 (b'+5) _ _

/-- Natural language statement: Intermediate step 7 for Lemma 3. -/
private theorem lemma_3_step7 (b' : Nat) :
  ((([4] : List (Fin 5)) ^ (b' + 5) +> 1 >> default) {{B}}> default) [target_tm]⊢
  ((([4] : List (Fin 5)) ^ (b' + 5) +> 1 >> default) <{{B}} (2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  simp [step, Tape.write, Tape.move, target_tm, B]

/-- Natural language statement: Intermediate step 8 for Lemma 3. -/
private theorem lemma_3_step8 (b' : Nat) :
  ((([4] : List (Fin 5)) ^ (b' + 5) +> 1 >> default) <{{B}} (2 >> default)) [target_tm]⊢*
  ((1 >> default) <{{B}} (([1] : List (Fin 5)) ^ (b' + 5) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  exact shift_rule_4 (b'+5) _ _

/-- Natural language statement: Intermediate step 9 for Lemma 3. -/
private theorem lemma_3_step9 (b' : Nat) :
  ((1 >> default) <{{B}} (([1] : List (Fin 5)) ^ (b' + 5) +> 2 >> default)) [target_tm]⊢
  ((2 >> default) {{A}}> (([1] : List (Fin 5)) ^ (b' + 5) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A, B]

/-- Natural language statement: Intermediate step 10 for Lemma 3. -/
private theorem lemma_3_step10 (b' : Nat) :
  ((2 >> default) {{A}}> (([1] : List (Fin 5)) ^ (b' + 5) +> 2 >> default)) [target_tm]⊢*
  (Config_C 5 3 b') := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([1] : List (Fin 5)) ^ (b'+5) +> 2 >> default = ([1] : List (Fin 5)) +>
      ([1] : List (Fin 5)) +> ([1] : List (Fin 5)) +> ([1] : List (Fin 5)) +>
      ([1] : List (Fin 5)) +> (([1] : List (Fin 5)) ^ b' +> 2 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    have : ([1] : List (Fin 5)) ^ (b'+5) = [1, 1, 1, 1, 1] ++ ([1] : List (Fin 5)) ^ b' := by
  -- Proof Outline: Follows by symbolic execution or induction.
      have h1 : b' + 5 = 5 + b' := by omega
  -- Proof Outline: Follows by symbolic execution or induction.
      rw [h1, list_pow_add]
      rfl
    rw [this, ← listblank_append_append_right]
    rfl
  rw [h_left]
  dsimp [Config_C]
  have h_right : ([3] : List (Fin 5)) ^ 3 +> ([1] : List (Fin 5)) ^ b' +>
      2 >> default = ([3] : List (Fin 5)) +> ([3] : List (Fin 5)) +> ([3] : List (Fin 5)) +>
      (([1] : List (Fin 5)) ^ b' +> 2 >> default) := rfl
  rw [h_right]
  use 35
  dsimp [multiStep]
  repeat (
    dsimp [step, Option.bind, Option.map, Tape.write, Tape.move, target_tm, A, B]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_tail_eq]
  )
  rfl

/--
**Lemma 3 (Startup Lemma):** For $b \ge 2$, $A(1, b, 1)   o C(5, 3, b - 2)$.
-/
private theorem lemma_3 (b' : Nat) :
  (Config_A 1 (b' + 2) 1) [target_tm]⊢* (Config_C 5 3 b') := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have s1 := lemma_3_step1 b'
  have s2 := lemma_3_step2 b'
  have s3 := lemma_3_step3 b'
  have s4 := lemma_3_step4 b'
  have s5 := lemma_3_step5 b'
  have s6 := lemma_3_step6 b'
  have s7 := lemma_3_step7 b'
  have s8 := lemma_3_step8 b'
  have s9 := lemma_3_step9 b'
  have s10 := lemma_3_step10 b'
  have t1 := stepStar_trans (step_stepStar target_tm _ _ s1) s2
  have t2 := stepStar_trans t1 (step_stepStar target_tm _ _ s3)
  have t3 := stepStar_trans t2 s4
  have t4 := stepStar_trans t3 (step_stepStar target_tm _ _ s5)
  have t5 := stepStar_trans t4 s6
  have t6 := stepStar_trans t5 (step_stepStar target_tm _ _ s7)
  have t7 := stepStar_trans t6 s8
  have t8 := stepStar_trans t7 (step_stepStar target_tm _ _ s9)
  have t9 := stepStar_trans t8 s10
  exact t9



/-- Properties and definitions for lemma_4_step1. -/
private theorem lemma_4_step1 (x' y : Nat) :
  ((([4] : List (Fin 5)) ^ (x' + 1) +> 1 >> default) <{{A}} (([3] : List (Fin 5)) ^ y +>
      2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (([3] : List (Fin 5)) ^ y +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h : ([4] : List (Fin 5)) ^ (x' + 1) +> 1 >> default = ([4] : List (Fin 5)) +>
      (([4] : List (Fin 5)) ^ x' +> 1 >> default) := rfl
  rw [h]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Properties and definitions for lemma_4_step2. -/
private theorem lemma_4_step2 (x' y : Nat) :
  ((([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (([3] : List (Fin 5)) ^ y +> 2 >> default)) [target_tm]⊢*
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  exact shift_rule_1 y _ _

/-- Properties and definitions for lemma_4_step3. -/
private theorem lemma_4_step3 (x' y : Nat) :
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) {{A}}> (2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) <{{A}} (1 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Properties and definitions for lemma_4_step4. -/
private theorem lemma_4_step4 (x' y : Nat) :
  ((([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default) <{{A}} (1 >> default)) [target_tm]⊢*
  ((([4] : List (Fin 5)) ^ x' +> 1 >> default) <{{A}} (([3] : List (Fin 5)) ^ (y+1) +>
      1 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +>
      1 >> default =
                ([1] : List (Fin 5)) ^ (y+1) +> (([4] : List (Fin 5)) ^ x' +> 1 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    calc ([1] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ x' +> 1 >>
        default
      _ = (([1] : List (Fin 5)) ^ y ++ [1]) +> (([4] : List (Fin 5)) ^ x' +> 1 >> default) :=
          listblank_append_append_right _ _ _
      _ = ([1] : List (Fin 5)) ^ (y+1) +> (([4] : List (Fin 5)) ^ x' +> 1 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([1] : List (Fin 5)) ^ y ++ [1] = ([1] : List (Fin 5)) ^ (y+1) :=
            list_pow_add_comm [1] y 1
        rw [this]
  rw [h_left]
  exact shift_rule_2 (y+1) _ _

/-- Properties and definitions for lemma_4. -/
private theorem lemma_4 (x' y : Nat) :
  (Config_C (x' + 1) y 0) [target_tm]⊢* (Config_A x' (y + 1) 1) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  simp only [Config_C, Config_A]
  simp only [ListBlank.append_cons, ListBlank.append_nil]
  have h_c : ([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ 0 +>
      2 >> default = ([3] : List (Fin 5)) ^ y +> 2 >> default := rfl
  have h_a : ([3] : List (Fin 5)) ^ (y + 1) +> ([1] : List (Fin 5)) ^ 1 +>
      default = ([3] : List (Fin 5)) ^ (y + 1) +> 1 >> default := rfl
  rw [h_c, h_a]
  have s1 := lemma_4_step1 x' y
  have s2 := lemma_4_step2 x' y
  have s3 := lemma_4_step3 x' y
  have s4 := lemma_4_step4 x' y
  exact stepStar_trans (stepStar_trans (stepStar_trans (step_stepStar target_tm _ _ s1) s2)
      (step_stepStar target_tm _ _ s3)) s4



/-- Properties and definitions for lemma_5_macro_step. -/
private theorem lemma_5_macro_step (k : Nat) (l r : ListBlank (Fin 5)) :
  ((([4] : List (Fin 5)) +> l) <{{A}} (([3] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +>
      r)) [target_tm]⊢*
  (l <{{A}} (([3] : List (Fin 5)) ^ (k+2) +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have s1 : ((([4] : List (Fin 5)) +> l) <{{A}} (([3] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +>
      r)) [target_tm]⊢
            ((([1] : List (Fin 5)) +> l) {{A}}> (([3] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +>
                r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    have hl : ([4] : List (Fin 5)) +> l = (4 : Fin 5) >> l := rfl
    rw [hl]
    dsimp [step, Tape.write, Tape.move, target_tm]
    simp [A]
  have s2 : ((([1] : List (Fin 5)) +> l) {{A}}> (([3] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +>
      r)) [target_tm]⊢*
            ((([1] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +> l) {{A}}> (([1] : List (Fin 5)) +>
                r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    exact shift_rule_1 k _ _
  have s3 : ((([1] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +> l) {{A}}> (([1] : List (Fin 5)) +>
      r)) [target_tm]⊢
            ((([1] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +> l) <{{A}} (([3] : List (Fin 5)) +>
                r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    have hr : ([1] : List (Fin 5)) +> r = (1 : Fin 5) >> r := rfl
    rw [hr]
    dsimp [step, Tape.write, Tape.move, target_tm]
    simp [A]
  have s4 : ((([1] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +> l) <{{A}} (([3] : List (Fin 5)) +>
      r)) [target_tm]⊢*
            (l <{{A}} (([3] : List (Fin 5)) ^ (k+2) +> r)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    have h_left : ([1] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +>
        l = ([1] : List (Fin 5)) ^ (k+1) +> l := by
  -- Proof Outline: Follows by symbolic execution or induction.
      calc ([1] : List (Fin 5)) ^ k +> ([1] : List (Fin 5)) +> l
        _ = (([1] : List (Fin 5)) ^ k ++ [1]) +> l := listblank_append_append_right _ _ _
        _ = ([1] : List (Fin 5)) ^ (k+1) +> l := by
  -- Proof Outline: Follows by symbolic execution or induction.
          have : ([1] : List (Fin 5)) ^ k ++ [1] = ([1] : List (Fin 5)) ^ (k+1) :=
              list_pow_add_comm [1] k 1
          rw [this]
    have h_right : ([3] : List (Fin 5)) ^ (k+2) +> r = ([3] : List (Fin 5)) ^ (k+1) +>
        (([3] : List (Fin 5)) +> r) := by
  -- Proof Outline: Follows by symbolic execution or induction.
      symm
      calc ([3] : List (Fin 5)) ^ (k+1) +> (([3] : List (Fin 5)) +> r)
        _ = (([3] : List (Fin 5)) ^ (k+1) ++ [3]) +> r := listblank_append_append_right _ _ _
        _ = ([3] : List (Fin 5)) ^ (k+2) +> r := by
  -- Proof Outline: Follows by symbolic execution or induction.
          have : ([3] : List (Fin 5)) ^ (k+1) ++ [3] = ([3] : List (Fin 5)) ^ (k+2) :=
              list_pow_add_comm [3] (k+1) 1
          rw [this]
    rw [h_left, h_right]
    exact shift_rule_2 (k+1) _ _
  exact stepStar_trans (stepStar_trans (stepStar_trans (step_stepStar target_tm _ _ s1) s2)
      (step_stepStar target_tm _ _ s3)) s4

/-- Properties and definitions for lemma_5_step1. -/
private theorem lemma_5_step1 (y' : Nat) :
  ((([1] : List (Fin 5)) +> default) <{{A}} (([3] : List (Fin 5)) ^ (y' + 1) +>
      ([1] : List (Fin 5)) +> 2 >> default)) [target_tm]⊢
  (default <{{A}} (([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([1] : List (Fin 5)) +> default = (1 : Fin 5) >> default := rfl
  have h_right : ([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +> 2 >> default =
                 ([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) +>
                     2 >> default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    calc ([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +> 2 >> default
      _ = (([3] : List (Fin 5)) ++ ([3] : List (Fin 5)) ^ (y' + 1)) +> ([1] : List (Fin 5)) +>
          2 >> default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([3] : List (Fin 5)) ^ (y' + 2) =
            ([3] : List (Fin 5)) ^ 1 ++ ([3] : List (Fin 5)) ^ (y' + 1) := by
  -- Proof Outline: Follows by symbolic execution or induction.
          rw [← list_pow_add]
          congr 1
          omega
        rw [this]
        rfl
      _ = ([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) +>
          2 >> default) := rfl
  rw [h_left, h_right]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Properties and definitions for lemma_5_step2. -/
private theorem lemma_5_step2 (y' : Nat) :
  (default <{{A}} (([3] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      2 >> default)) [target_tm]⊢
  ((([1] : List (Fin 5)) +> default) {{B}}> (([3] : List (Fin 5)) ^ (y' + 2) +>
      ([1] : List (Fin 5)) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([1] : List (Fin 5)) +> default = (1 : Fin 5) >> default := rfl
  rw [h_left]
  simp [step, Tape.write, Tape.move, target_tm, A, B]

/-- Properties and definitions for lemma_5_step3. -/
private theorem lemma_5_step3 (y' : Nat) :
  ((([1] : List (Fin 5)) +> default) {{B}}> (([3] : List (Fin 5)) ^ (y' + 2) +>
      ([1] : List (Fin 5)) +> 2 >> default)) [target_tm]⊢*
  ((([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) {{B}}> (([1] : List (Fin 5)) +> 2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  exact shift_rule_3 (y' + 2) _ _

/-- Properties and definitions for lemma_5_step4. -/
private theorem lemma_5_step4 (y' : Nat) :
  ((([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) {{B}}> (([1] : List (Fin 5)) +> 2 >> default)) [target_tm]⊢
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) {{A}}> (2 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_right : ([1] : List (Fin 5)) +> 2 >> default = (1 : Fin 5) >> 2 >> default := rfl
  have h_left : ([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default =
                (2 : Fin 5) >> (([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
                    default) := rfl
  rw [h_right, h_left]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A, B]

/-- Properties and definitions for lemma_5_step5. -/
private theorem lemma_5_step5 (y' : Nat) :
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) {{A}}> (2 >> default)) [target_tm]⊢
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) <{{A}} (1 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Properties and definitions for lemma_5_step6. -/
private theorem lemma_5_step6 (y' : Nat) :
  ((([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) <{{A}} (1 >> default)) [target_tm]⊢
  ((([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default) <{{A}} (([1] : List (Fin 5)) +> 1 >> default)) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  have h_left : ([2] : List (Fin 5)) +> ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
      default =
                (2 : Fin 5) >> (([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +>
                    default) := rfl
  have h_right : ([1] : List (Fin 5)) +> 1 >> default = (1 : Fin 5) >> 1 >> default := rfl
  rw [h_left, h_right]
  dsimp [step, Tape.write, Tape.move, target_tm]
  simp [A]

/-- Properties and definitions for lemma_5. -/
private theorem lemma_5 (y' : Nat) :
  (Config_C 0 (y' + 1) 1) [target_tm]⊢* (Config_A (y' + 1) 2 1) := by
  -- Proof Outline: Follows by symbolic execution or induction.
  simp only [Config_C, Config_A]
  simp only [ListBlank.append_cons, ListBlank.append_nil]
  have h_c_left : ([4] : List (Fin 5)) ^ 0 +> 1 >> default = 1 >> default := rfl
  have h_c_right : ([3] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) ^ 1 +> 2 >> default =
                   ([3] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) +> 2 >> default := rfl
  have h_a_left : ([4] : List (Fin 5)) ^ (y' + 1) +> 1 >>
      default = ([4] : List (Fin 5)) ^ (y' + 1) +>
      ([1] : List (Fin 5)) +> default := rfl
  have h_a_right : ([3] : List (Fin 5)) ^ 2 +> ([1] : List (Fin 5)) ^ 1 +> default =
                   ([3] : List (Fin 5)) ^ 2 +> ([1] : List (Fin 5)) +> default := rfl
  rw [h_c_left, h_c_right, h_a_left, h_a_right]
  have h_1 : (1 >> default : ListBlank (Fin 5)) = ([1] : List (Fin 5)) +> default := rfl
  rw [h_1]
  have s1 := lemma_5_step1 y'
  have s2 := lemma_5_step2 y'
  have s3 := lemma_5_step3 y'
  have s4 := lemma_5_step4 y'
  have s5 := lemma_5_step5 y'
  have s6 := lemma_5_step6 y'
  have t1 := stepStar_trans (step_stepStar target_tm _ _ s1) (step_stepStar target_tm _ _ s2)
  have t2 := stepStar_trans t1 s3
  have t3 := stepStar_trans t2 (step_stepStar target_tm _ _ s4)
  have t4 := stepStar_trans t3 (step_stepStar target_tm _ _ s5)
  have t5 := stepStar_trans t4 (step_stepStar target_tm _ _ s6)
  have h_4 : ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +> default =
             ([4] : List (Fin 5)) +> (([4] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) +>
                 default) := by
  -- Proof Outline: Follows by symbolic execution or induction.
    calc ([4] : List (Fin 5)) ^ (y' + 2) +> ([1] : List (Fin 5)) +> default
      _ = (([4] : List (Fin 5)) ++ ([4] : List (Fin 5)) ^ (y' + 1)) +> ([1] : List (Fin 5)) +>
          default := by
  -- Proof Outline: Follows by symbolic execution or induction.
        have : ([4] : List (Fin 5)) ^ (y' + 2) =
            ([4] : List (Fin 5)) ^ 1 ++ ([4] : List (Fin 5)) ^ (y' + 1) := by
  -- Proof Outline: Follows by symbolic execution or induction.
          rw [← list_pow_add]
          congr 1
          omega
        rw [this]
        rfl
      _ = ([4] : List (Fin 5)) +> (([4] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) +>
          default) := rfl
  rw [h_4] at t5
  have h_3 : ([3] : List (Fin 5)) ^ 0 +> ([1] : List (Fin 5)) +> (1 >>
      default : ListBlank (Fin 5)) =
             ([1] : List (Fin 5)) +> 1 >> default := rfl
  rw [← h_3] at t5
  have s7 :=
      lemma_5_macro_step 0 (([4] : List (Fin 5)) ^ (y' + 1) +> ([1] : List (Fin 5)) +>
      default) (1 >> default)
  have h_02 : 0 + 2 = 2 := rfl
  rw [h_02] at s7
  have h_end : ([3] : List (Fin 5)) ^ 2 +>
      (1 >> default : ListBlank (Fin 5)) = ([3] : List (Fin 5)) ^ 2 +> ([1] : List (Fin 5)) +>
      default := rfl
  rw [h_end] at s7
  exact stepStar_trans t5 s7



/-- Properties and definitions for lemma_1_repeat. -/
private theorem lemma_1_repeat (x y z s : Nat) (hx : s ≤ x) (hz : s ≤ z) :
  (Config_C x y z) [target_tm]⊢* (Config_C (x - s) (y + 2 * s) (z - s)) := by
  -- Proof Outline: Induction on s.
  induction s with
  | zero =>
    have h1 : x - 0 = x := by omega
  -- Proof Outline: Follows from standard properties.
    have h2 : y + 2 * 0 = y := by omega
  -- Proof Outline: Follows from standard properties.
    have h3 : z - 0 = z := by omega
  -- Proof Outline: Follows from standard properties.
    rw [h1, h2, h3]
  | succ s ih =>
    have hxs : s ≤ x := by omega
  -- Proof Outline: Follows from standard properties.
    have hzs : s ≤ z := by omega
  -- Proof Outline: Follows from standard properties.
    have step1 := ih hxs hzs
    have h4 : x - s = (x - (s + 1)) + 1 := by omega
  -- Proof Outline: Follows from standard properties.
    have h5 : z - s = (z - (s + 1)) + 1 := by omega
  -- Proof Outline: Follows from standard properties.
    have h6 : y + 2 * (s + 1) = (y + 2 * s) + 2 := by omega
  -- Proof Outline: Follows from standard properties.
    have step2 := lemma_1 (x - (s + 1)) (y + 2 * s) (z - (s + 1))
    rw [← h4, ← h5] at step2
    rw [h6]
    exact stepStar_trans step1 step2

/-- Properties and definitions for macro_step. -/
private theorem macro_step (x' y z' : Nat) :
  (Config_C (x' + 1) (y + 1) (x' + 1 + 2 + z')) [target_tm]⊢*
      (Config_C (y + 1 + 2 * (x' + 1)) 3 z') := by
  -- Proof Outline: Combine lemma_1_repeat with s = x' + 1 and lemma_2.
  have step1 := lemma_1_repeat (x' + 1) (y + 1) (x' + 1 + 2 + z') (x' + 1) (by omega) (by omega)
  have h1 : (x' + 1) - (x' + 1) = 0 := by omega
  -- Proof Outline: Follows from standard properties.
  have h2 : (x' + 1 + 2 + z') - (x' + 1) = z' + 2 := by omega
  -- Proof Outline: Follows from standard properties.
  rw [h1, h2] at step1
  have step2 := lemma_2 (y + 2 * (x' + 1)) z'
  have h3 : y + 2 * (x' + 1) + 1 = y + 1 + 2 * (x' + 1) := by omega
  -- Proof Outline: Follows from standard properties.
  rw [h3] at step2
  exact stepStar_trans step1 step2

/--
Natural language statement: Declaration of x_seq.
-/
private def x_seq (n : Nat) := 2 ^ (n + 3) - 3
/--
Natural language statement: Declaration of y_seq.
-/
private def y_seq (_n : Nat) := 3
/--
Natural language statement: Declaration of z_seq.
-/
private def z_seq (b n : Nat) := b + n + 6 - 2 ^ (n + 3)

/--
Natural language statement: Declaration of x_seq_ge_5.
-/
private theorem x_seq_ge_5 (n : Nat) : x_seq n ≥ 5 := by
  -- Proof Outline: Follows from standard properties.
  unfold x_seq
  have : 2 ^ (n + 3) ≥ 8 := by
  -- Proof Outline: Follows from standard properties.
    induction n with
    | zero => decide
    | succ n ih =>
      have h_eq : n + 1 + 3 = n + 3 + 1 := by omega
  -- Proof Outline: Follows from standard properties.
      rw [h_eq, Nat.pow_succ]
      omega
  omega

/--
Natural language statement: Declaration of pow_succ_eq.
-/
private theorem pow_succ_eq (n : Nat) : 2^(n+1+3) = 2 ^ (n + 3) * 2 := by
  -- Proof Outline: Follows from standard properties.
  have h_eq : n + 1 + 3 = n + 3 + 1 := by omega
  -- Proof Outline: Follows from standard properties.
  rw [h_eq, Nat.pow_succ]

/--
Natural language statement: Declaration of x_seq_succ.
-/
private theorem x_seq_succ (n : Nat) : x_seq (n + 1) = 2 * x_seq n + 3 := by
  -- Proof Outline: Follows from standard properties.
  unfold x_seq
  rw [pow_succ_eq]
  have hz : 2 ^ (n + 3) ≥ 8 := by
  -- Proof Outline: Follows from standard properties.
    induction n with
    | zero => decide
    | succ n ih =>
      have h_eq : n + 1 + 3 = n + 3 + 1 := by omega
  -- Proof Outline: Follows from standard properties.
      rw [h_eq, Nat.pow_succ]
      omega
  generalize 2 ^ (n + 3) = P at *
  omega

/--
Natural language statement: Declaration of z_seq_succ.
-/
private theorem z_seq_succ (b n : Nat) (hz : x_seq n + 2 ≤ z_seq b n) : z_seq b (n + 1) =
    z_seq b n - x_seq n - 2 := by
  -- Proof Outline: Follows from standard properties.
  unfold z_seq x_seq at hz ⊢
  rw [pow_succ_eq]
  have hz_pow : 2 ^ (n + 3) ≥ 8 := by
  -- Proof Outline: Follows from standard properties.
    induction n with
    | zero => decide
    | succ n ih =>
      have h_eq : n + 1 + 3 = n + 3 + 1 := by omega
  -- Proof Outline: Follows from standard properties.
      rw [h_eq, Nat.pow_succ]
      omega
  generalize 2 ^ (n + 3) = P at *
  omega

/--
Natural language statement: Declaration of config_c_eq.
-/
private theorem config_c_eq (x1 y1 z1 x2 y2 z2 : Nat) (hx : x1 = x2) (hy : y1 = y2) (hz : z1 = z2) :
  Config_C x1 y1 z1 = Config_C x2 y2 z2 := by
  -- Proof Outline: Follows from standard properties.
  rw [hx, hy, hz]

/--
Natural language statement: Declaration of macro_step_induction.
-/
private theorem macro_step_induction (b n : Nat) (hz : x_seq n + 2 ≤ z_seq b n) :
  (Config_C (x_seq n) (y_seq n) (z_seq b n)) [target_tm]⊢*
      (Config_C (x_seq (n+1)) (y_seq (n+1)) (z_seq b (n+1))) := by
  -- Proof Outline: Follows from standard properties.
  have step := macro_step (x_seq n - 1) 2 (z_seq b n - x_seq n - 2)
  have h_c1 : Config_C (x_seq n) (y_seq n) (z_seq b n) =
      Config_C (x_seq n - 1 + 1) (2 + 1) (x_seq n - 1 + 1 + 2 + (z_seq b n - x_seq n - 2)) := by
  -- Proof Outline: Follows from standard properties.
    apply config_c_eq
    · have := x_seq_ge_5 n; omega
    · unfold y_seq; rfl
    · have := x_seq_ge_5 n; omega
  rw [h_c1]
  have h_c2 : Config_C (2 + 1 + 2 * (x_seq n - 1 + 1)) 3 (z_seq b n - x_seq n - 2) =
      Config_C (x_seq (n+1)) (y_seq (n+1)) (z_seq b (n+1)) := by
  -- Proof Outline: Follows from standard properties.
    apply config_c_eq
    · have := x_seq_ge_5 n; have := x_seq_succ n; omega
    · unfold y_seq; rfl
    · exact (z_seq_succ b n hz).symm
  rw [h_c2] at step
  exact step

/--
Natural language statement: Declaration of macro_step_N.
-/
private theorem macro_step_N (b n : Nat) (hz : ∀ m, m < n → x_seq m + 2 ≤ z_seq b m) :
  (Config_C (x_seq 0) (y_seq 0) (z_seq b 0)) [target_tm]⊢*
      (Config_C (x_seq n) (y_seq n) (z_seq b n)) := by
  -- Proof Outline: Follows from standard properties.
  induction n with
  | zero =>
    exact ⟨0, rfl⟩
  | succ n ih =>
    have hz_ih : ∀ m < n, x_seq m + 2 ≤ z_seq b m := fun m hm => hz m (by omega)
    have step1 := ih hz_ih
    have step2 := macro_step_induction b n (hz n (by omega))
    exact stepStar_trans step1 step2


/-- Natural language statement: 2^p >= p + 1. -/
private theorem pow_ge_plus_one_zero (p : Nat) : 2^p ≥ p + 1 := by
  -- Proof Outline: By induction on p.
  induction p with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Natural language statement: 2^(m+3) >= 8. -/
private theorem pow_ge_8 (m : Nat) : 2^(m+3) ≥ 8 := by
  -- Proof Outline: By induction on m.
  induction m with
  | zero => decide
  | succ n ih =>
    have h1 : 2 ^ (n + 3) * 2 = 2 ^ (n + 4) := pow_succ_eq n
    rw [← h1]
    omega

/-- Natural language statement: Condition for Case 1 macro steps. -/
private theorem hz_case1 (b k m : Nat) (hk : k ≥ 4) (hb : b = 2 ^ k - k - 4) (hm : m < k - 4) :
  x_seq m + 2 ≤ z_seq b m := by
  -- Proof Outline: Unfold sequences and use exponential lower bounds to solve the arithmetic.
  unfold x_seq z_seq
  rw [hb]
  have h3 : 2 ^ k = 2^(m+3) * 2 * 2^(k - m - 4) := by
    have h1 : 2^(m+3) * 2 = 2^(m+4) := pow_succ_eq m
    rw [h1]
    have : k = m + 4 + (k - m - 4) := by omega
    nth_rw 1 [this]
    rw [Nat.pow_add]
  rw [h3]
  have h4 : 2^(k - m - 4) ≥ k - m - 4 + 1 := pow_ge_plus_one_zero (k - m - 4)
  have hz_pow : 2^(m+3) ≥ 8 := pow_ge_8 m
  generalize hk_m : k - m - 4 = r at *
  generalize hP : 2^(m+3) = P at *
  generalize hQ : 2^r = Q at *
  have h_P_Q : P * 2 * Q ≥ P * 2 * r + P * 2 := by
    calc P * 2 * Q ≥ P * 2 * (r + 1) := Nat.mul_le_mul_left (P * 2) h4
      _ = P * 2 * r + P * 2 := by rw [Nat.mul_add, Nat.mul_one]
  have h_P_R : P * 2 * r ≥ 16 * r := Nat.mul_le_mul_right r (by omega)
  generalize hf : P * 2 * Q = f at *
  generalize hg : P * 2 * r = g at *
  have hk_eq : k = m + 4 + r := by omega
  rw [hk_eq]
  omega

/-- Natural language statement: Condition for Case 2 macro steps. -/
private theorem hz_case2 (b k m : Nat) (hk : k ≥ 3) (hb : b ≥ 2 ^ k - k - 3) (hm : m < k - 3) :
  x_seq m + 2 ≤ z_seq b m := by
  -- Proof Outline: Unfold sequences and use exponential lower bounds to solve the arithmetic.
  unfold x_seq z_seq
  have h3 : 2 ^ k = 2^(m+3) * 2 * 2^(k - m - 4) := by
    have h1 : 2^(m+3) * 2 = 2^(m+4) := pow_succ_eq m
    rw [h1]
    have : k = m + 4 + (k - m - 4) := by omega
    nth_rw 1 [this]
    rw [Nat.pow_add]
  rw [h3] at hb
  have h4 : 2^(k - m - 4) ≥ k - m - 4 + 1 := pow_ge_plus_one_zero (k - m - 4)
  have hz_pow : 2^(m+3) ≥ 8 := pow_ge_8 m
  generalize hk_m : k - m - 4 = r at *
  generalize hP : 2^(m+3) = P at *
  generalize hQ : 2^r = Q at *
  have h_P_Q : P * 2 * Q ≥ P * 2 * r + P * 2 := by
    calc P * 2 * Q ≥ P * 2 * (r + 1) := Nat.mul_le_mul_left (P * 2) h4
      _ = P * 2 * r + P * 2 := by rw [Nat.mul_add, Nat.mul_one]
  have h_P_R : P * 2 * r ≥ 16 * r := Nat.mul_le_mul_right r (by omega)
  generalize hf : P * 2 * Q = f at *
  generalize hg : P * 2 * r = g at *
  have hk_eq : k = m + 4 + r := by omega
  rw [hk_eq] at hb
  omega



/-- Natural language statement: 2^(p+3) >= 8. -/
private theorem pow_ge_8_p (p : Nat) : 2^(p+3) ≥ 8 := by
  -- Proof Outline: By induction on p.
  induction p with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Natural language statement: 2 ^ k >= k + 4 for k >= 3. -/
private theorem two_pow_ge (k : Nat) (hk : k ≥ 3) : 2 ^ k ≥ k + 4 := by
  -- Proof Outline: By case analysis and induction.
  match k with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => decide
  | k + 4 =>
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega

/-- Natural language statement: Exact values for x and z after k - 4 macro steps in Case 1. -/
private theorem case1_x_z (b k : Nat) (hk : k ≥ 4) (hb : b = 2 ^ k - k - 4) :
  x_seq (k - 4) = 2 ^ (k - 1) - 3 ∧
  z_seq b (k - 4) = 2 ^ (k - 1) - 2 := by
  -- Proof Outline: Unfold sequences, use properties of powers of 2, and simplify arithmetic.
  unfold x_seq z_seq
  have h1 : k - 4 + 3 = k - 1 := by omega
  rw [h1]
  rw [hb]
  have h_ge : 2 ^ k ≥ k + 4 := two_pow_ge k (by omega)
  have h2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
    have : k = k - 1 + 1 := by omega
    nth_rw 1 [this]
    rw [Nat.pow_add]
  rw [h2]
  rw [h2] at h_ge
  have h3 : 2 ^ (k - 1) ≥ 8 := by
    have : k - 1 ≥ 3 := by omega
    obtain ⟨p, hp⟩ : ∃ p, k - 1 = p + 3 := ⟨k - 1 - 3, by omega⟩
    rw [hp]
    exact pow_ge_8_p p
  generalize 2 ^ (k - 1) = P at *
  omega

/-- Natural language statement: Exact values for x and z after k - 3 macro steps in Case 2. -/
private theorem case2_x_z (b k : Nat) (hk : k ≥ 3) (_hb : b ≥ 2 ^ k - k - 3) :
  x_seq (k - 3) = 2 ^ k - 3 ∧
  z_seq b (k - 3) = b + k + 3 - 2 ^ k := by
  -- Proof Outline: Unfold sequences and simplify.
  unfold x_seq z_seq
  have h1 : k - 3 + 3 = k := by omega
  rw [h1]
  omega


/-- Natural language statement: If b >= 2 and b = 2 ^ k - k - 4, then k >= 4. -/
private theorem case1_k_ge_4 (k : Nat) : ∀ b, b ≥ 2 → b = 2 ^ k - k - 4 → k ≥ 4 := by
  -- Proof Outline: By case analysis on k.
  match k with
  | 0 => intro b _hb h; omega
  | 1 => intro b _hb h; omega
  | 2 => intro b _hb h; omega
  | 3 => intro b _hb h; omega
  | n + 4 => intro b _hb h; omega



private theorem two_pow_ge_k_plus_6 (k : Nat) (hk : k ≥ 4) : 2 ^ k ≥ k + 6 := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  subst hm
  induction m with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem two_pow_ge_k_plus_5 (k : Nat) (hk : k ≥ 3) : 2 ^ k ≥ k + 5 := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  subst hm
  induction m with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Natural language statement: Prove y sequence matches after k-4 macro steps in Case 1. -/
private theorem case1_y_eq (k : Nat) (hk : k ≥ 4) :
  3 + 2 * (2 ^ (k - 1) - 3) = 2 ^ k - 4 + 1 := by
  -- Proof Outline: Expand powers of 2 and apply algebra.
  have h1 : 2 ^ k = 2 ^ (k - 1) * 2 := by
    have : k = k - 1 + 1 := by omega
    nth_rw 1 [this]
    rw [Nat.pow_add]
  rw [h1]
  have h3 : 2 ^ (k - 1) ≥ 8 := by
    have : k - 1 = k - 4 + 3 := by omega
    rw [this]
    exact pow_ge_8_p (k - 4)
  generalize 2 ^ (k - 1) = P at *
  omega

/-- Natural language statement: Equate sequence variables to explicit bounds for Case 1 endgame. -/
private theorem case1_bk (b k : Nat) (hk : k ≥ 4) (hb : b = 2 ^ k - k - 4) :
  2^(k+1) - k - 7 - b = 2 ^ k - 4 + 1 ∧
  2 * b - (2^(k+1) - 2 * k - 10) = 2 := by
  -- Proof Outline: Rewrite 2^(k+1) as 2 * 2 ^ k and resolve arithmetic bounds.
  have h2 : 2^(k+1) = 2 ^ k * 2 := by
    have : k + 1 = k + 1 := by omega
    nth_rw 1 [this]
    rw [Nat.pow_add]
  rw [h2]
  have h_ge : 2 ^ k ≥ 16 := by
    have : k = k - 4 + 4 := by omega
    rw [this, Nat.pow_add]
    have : 2^(k-4) ≥ 1 := by
      induction (k-4) with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    omega
  have h_k4 : 2 ^ k ≥ k + 4 := two_pow_ge k (by omega)
  have h_k5 : 2 ^ k ≥ k + 5 := by
    have : k = 4 ∨ k ≥ 5 := by omega
    cases this with
    | inl h => subst h; decide
    | inr h =>
      clear hb h2 h_ge h_k4
      obtain ⟨m, hm⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
      subst hm
      have : 2^(m+5) ≥ m + 10 := by
        induction m with
        | zero => decide
        | succ n ih => rw [Nat.pow_succ]; omega
      exact this
  generalize 2 ^ k = P at *
  omega

/-- Natural language statement: Equate sequence variables to explicit bounds for Case 2 endgame. -/
private theorem case2_bk (b k : Nat) (hk : k ≥ 3) (hb : b ≥ 2 ^ k - k - 3) :
  2^(k+1) - k - 7 - b = (2 ^ k - 3) - (b + k + 3 - 2 ^ k) - 1 ∧
  2 * b - (2^(k+1) - 2 * k - 10) = 3 + 2 * (b + k + 3 - 2 ^ k) + 1 := by
  -- Proof Outline: Extract 2 ^ k and evaluate terms explicitly for Case 2.
  have h2 : 2^(k+1) = 2 ^ k * 2 := by
    have : k + 1 = k + 1 := by omega
    nth_rw 1 [this]
    rw [Nat.pow_add]
  rw [h2]
  have h_ge : 2 ^ k ≥ 8 := by
    have : k = k - 3 + 3 := by omega
    rw [this, Nat.pow_add]
    have : 2^(k-3) ≥ 1 := by
      induction (k-3) with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    omega
  have h_k4 : 2 ^ k ≥ k + 4 := two_pow_ge k hk
  have h_k5 : 2 ^ k ≥ k + 5 := by
    have : k = 3 ∨ k = 4 ∨ k ≥ 5 := by omega
    cases this with
    | inl h => subst h; decide
    | inr h =>
      cases h with
      | inl h => subst h; decide
      | inr h =>
        clear hb h2 h_ge h_k4
        obtain ⟨m, hm⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
        subst hm
        have : 2^(m+5) ≥ m + 10 := by
          induction m with
          | zero => decide
          | succ n ih => rw [Nat.pow_succ]; omega
        exact this
  generalize 2 ^ k = P at *
  omega

/-- Natural language statement: Proof of Rule 4 Case 1 endgame transitions. -/
private theorem prove_case1 (b k : Nat) (hk4 : k ≥ 4) (h_case1 : b = 2 ^ k - k - 4) :
  (Config_A 1 b 1) [target_tm]⊢* (Config_A (bVal k - b : ℕ) (2 * b - sVal k  : ℕ) 1) := by
  -- Proof Outline: Formally trace through k-4 macro steps, concluding with lemma 5.
  have h_b_ge : b ≥ 2 := by
    have : 2 ^ k ≥ k + 6 := two_pow_ge_k_plus_6 k hk4
    omega
  have step1 := lemma_3 (b - 2)
  have hb_eq : b = b - 2 + 2 := by
    omega
  rw [← hb_eq] at step1
  have hb_z : b - 2 = z_seq b 0 := by
    unfold z_seq; rfl
  have hx0 : 5 = x_seq 0 := by unfold x_seq; rfl
  have hy0 : 3 = y_seq 0 := by unfold y_seq; rfl
  have h_c_eq : Config_C 5 3 (b - 2) = Config_C (x_seq 0) (y_seq 0) (z_seq b 0) := by
    apply config_c_eq
    · exact hx0
    · exact hy0
    · exact hb_z
  rw [h_c_eq] at step1
  have step2 := macro_step_N b (k - 4) (fun m hm => hz_case1 b k m hk4 h_case1 hm)
  have hxz := case1_x_z b k hk4 h_case1
  have h_c_eq2 : Config_C (x_seq (k - 4)) (y_seq (k - 4)) (z_seq b (k - 4)) =
      Config_C (2 ^ (k - 1) - 3) 3 (2 ^ (k - 1) - 2) := by
    apply config_c_eq
    · exact hxz.1
    · unfold y_seq; rfl
    · exact hxz.2
  rw [h_c_eq2] at step2
  have step3 :=
      lemma_1_repeat (2 ^ (k - 1) - 3) 3 (2 ^ (k - 1) - 2) (2 ^ (k - 1) - 3) (by omega) (by omega)
  have hxz1 : 2 ^ (k - 1) - 3 - (2 ^ (k - 1) - 3) = 0 := by
    have : 2 ^ (k - 1) ≥ 8 := by
      obtain ⟨p, hp⟩ : ∃ p, k - 1 = p + 3 := ⟨k - 4, by omega⟩
      rw [hp]
      exact pow_ge_8_p p
    generalize 2 ^ (k - 1) = P at *
    omega
  have hxz2 : 2 ^ (k - 1) - 2 - (2 ^ (k - 1) - 3) = 1 := by
    have : 2 ^ (k - 1) ≥ 8 := by
      obtain ⟨p, hp⟩ : ∃ p, k - 1 = p + 3 := ⟨k - 4, by omega⟩
      rw [hp]
      exact pow_ge_8_p p
    generalize 2 ^ (k - 1) = P at *
    omega
  have h_c_eq3 : Config_C (2 ^ (k - 1) - 3 - (2 ^ (k - 1) - 3)) (3 + 2 * (2 ^ (k - 1) - 3)) (2 ^ (k
      - 1) - 2 - (2 ^ (k - 1) - 3)) = Config_C 0 (2 ^ k - 4 + 1) 1 := by
    apply config_c_eq
    · exact hxz1
    · exact case1_y_eq k hk4
    · exact hxz2
  rw [h_c_eq3] at step3
  have step4 := lemma_5 (2 ^ k - 4)
  have t1 := stepStar_trans step1 step2
  have t2 := stepStar_trans t1 step3
  have t3 := stepStar_trans t2 step4
  have h_bk := case1_bk b k hk4 h_case1
  unfold bVal sVal
  rw [h_bk.1, h_bk.2]
  exact t3

/-- Natural language statement: Proof of Rule 4 Case 2 endgame transitions. -/
private theorem prove_case2 (b k : Nat) (hk3 : k ≥ 3) (h_case2 : b ≥ 2 ^ k - k - 3)
    (hb_lt : b < bVal
    k) :
  (Config_A 1 b 1) [target_tm]⊢* (Config_A (bVal k - b : ℕ) (2 * b - sVal k  : ℕ) 1) := by
  -- Proof Outline: Formally trace through k-3 macro steps, concluding with lemma 4.
  have h_b_ge : b ≥ 2 := by
    have : 2 ^ k ≥ k + 5 := two_pow_ge_k_plus_5 k hk3
    omega
  have step1 := lemma_3 (b - 2)
  have hb_eq : b = b - 2 + 2 := by
    omega
  rw [← hb_eq] at step1
  have hb_z : b - 2 = z_seq b 0 := by
    unfold z_seq; rfl
  have hx0 : 5 = x_seq 0 := by unfold x_seq; rfl
  have hy0 : 3 = y_seq 0 := by unfold y_seq; rfl
  have h_c_eq : Config_C 5 3 (b - 2) = Config_C (x_seq 0) (y_seq 0) (z_seq b 0) := by
    apply config_c_eq
    · exact hx0
    · exact hy0
    · exact hb_z
  rw [h_c_eq] at step1
  have step2 := macro_step_N b (k - 3) (fun m hm => hz_case2 b k m hk3 h_case2 hm)
  have hxz := case2_x_z b k hk3 h_case2
  have h_c_eq2 : Config_C (x_seq (k - 3)) (y_seq (k - 3)) (z_seq b (k - 3)) =
      Config_C (2 ^ k - 3) 3 (b + k + 3 - 2 ^ k) := by
    apply config_c_eq
    · exact hxz.1
    · unfold y_seq; rfl
    · exact hxz.2
  rw [h_c_eq2] at step2
  have hz_ge_0 : b + k + 3 - 2 ^ k ≥ 0 := by
    omega
  have h_sz : b + k + 3 - 2 ^ k ≤ b + k + 3 - 2 ^ k := by
    omega
  have hs_le_x : b + k + 3 - 2 ^ k ≤ 2 ^ k - 3 := by
    unfold bVal at hb_lt
    have h2 : 2^(k+1) = 2 ^ k * 2 := by
      have : k + 1 = k + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.pow_add]
    rw [h2] at hb_lt
    generalize 2 ^ k = P at *
    omega
  have step3 := lemma_1_repeat (2 ^ k - 3) 3 (b + k + 3 - 2 ^ k) (b + k + 3 - 2 ^ k) hs_le_x h_sz
  have hz_sub : b + k + 3 - 2 ^ k - (b + k + 3 - 2 ^ k) = 0 := by
    omega
  have h_case2_arithmetic :
    3 + 2 * (b + k + 3 - 2 ^ k) = 2 * b + 2 * k + 9 - 2 * 2 ^ k ∧
    2 ^ k - 3 - (b + k + 3 - 2 ^ k) = 2 * 2 ^ k - b - k - 6 ∧
    2 * 2 ^ k - b - k - 7 + 1 = 2 * 2 ^ k - b - k - 6 ∧
    2^(k+1) - k - 7 - b = 2 * 2 ^ k - b - k - 7 ∧
    2 * b - (2^(k+1) - 2 * k - 10) = 2 * b + 2 * k + 9 - 2 * 2 ^ k + 1 := by
    unfold bVal at hb_lt
    have h2 : 2^(k+1) = 2 ^ k * 2 := by
      have : k + 1 = k + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.pow_add]
    rw [h2] at hb_lt
    have h2_eq : 2^(k+1) = 2 ^ k * 2 := h2
    rw [h2_eq]
    have : 2 ^ k ≥ k + 5 := two_pow_ge_k_plus_5 k hk3
    generalize 2 ^ k = P at *
    omega
  have hy_add : 3 + 2 * (b + k + 3 - 2 ^ k) = 2 * b + 2 * k + 9 - 2 * 2 ^ k := h_case2_arithmetic.1
  have hx_sub : 2 ^ k - 3 - (b + k + 3 - 2 ^ k) = 2 * 2 ^ k - b - k - 6 := h_case2_arithmetic.2.1
  have h_c_eq3 : Config_C (2 ^ k - 3 - (b + k + 3 - 2 ^ k)) (3 + 2 * (b + k + 3 - 2 ^ k)) (b + k + 3
      - 2 ^ k - (b + k + 3 - 2 ^ k)) =
      Config_C (2 * 2 ^ k - b - k - 6) (2 * b + 2 * k + 9 - 2 * 2 ^ k)
      0 := by
    apply config_c_eq
    · exact hx_sub
    · exact hy_add
    · exact hz_sub
  rw [h_c_eq3] at step3
  have step4 := lemma_4 (2 * 2 ^ k - b - k - 7) (2 * b + 2 * k + 9 - 2 * 2 ^ k)
  have hx_sub2 : 2 * 2 ^ k - b - k - 7 + 1 = 2 * 2 ^ k - b - k - 6 := h_case2_arithmetic.2.2.1
  have h_c_eq4 : Config_C (2 * 2 ^ k - b - k - 7 + 1) (2 * b + 2 * k + 9 - 2 * 2 ^ k) 0 =
      Config_C (2 * 2 ^ k - b - k - 6) (2 * b + 2 * k + 9 - 2 * 2 ^ k) 0 := by
    apply config_c_eq
    · exact hx_sub2
    · rfl
    · rfl
  rw [h_c_eq4] at step4
  have t1 := stepStar_trans step1 step2
  have t2 := stepStar_trans t1 step3
  have t3 := stepStar_trans t2 step4
  have h_bk := case2_bk b k hk3 h_case2
  unfold bVal sVal
  have h_b_eq1 : 2^(k+1) - k - 7 - b = 2 * 2 ^ k - b - k - 7 := h_case2_arithmetic.2.2.2.1
  have h_b_eq2 : 2 * b - (2^(k+1) - 2 * k - 10) = 2 * b + 2 * k + 9 - 2 * 2 ^ k + 1 :=
      h_case2_arithmetic.2.2.2.2
  have h_a_eq : Config_A (2 * 2 ^ k - b - k - 7) (2 * b + 2 * k + 9 - 2 * 2 ^ k + 1) 1 =
      Config_A (2 ^ (k + 1) - k - 7 - b) (2 * b - (2 ^ (k + 1) - 2 * k - 10)) 1 := by
    rw [h_b_eq1, h_b_eq2]
  rw [← h_a_eq]
  exact t3



/-- Natural language statement: If b = 1 is the smallest b for k, then k = 3. -/
private theorem b_eq_1_implies_k_eq_3 (k : Nat) (hk : is_smallest_k 1 k) : k = 3 := by
  -- Proof Outline: Follows from the definition of is_smallest_k and bVal 3 = 6.
  have h1 : 3 ≤ k := hk.left
  have h2 : ∀ j, 3 ≤ j → j < k → bVal j < 1 := hk.right.right
  by_contra h_neq
  have h_gt : 3 < k := by omega
  have h3 := h2 3 (by omega) h_gt
  have h_B3 : bVal 3 = 6 := by decide
  omega

/-- Natural language statement: Base case edge step for k=3. -/
private theorem lemma_3_edge : (Config_A 1 1 1) [target_tm]⊢* (Config_A 5 2 1) := by
  -- Proof Outline: Execute step by step.
  dsimp [Config_A]
  execute

/-- Natural language statement: Main theorem: Rule 4. -/
private theorem rule_4 (b k : Nat) (hk : is_smallest_k b k) (h_lt : b < bVal k) (h_gt : sVal k < 2 *
    b) :
  (Config_A 1 b 1) [target_tm]⊢* (Config_A (bVal k - b : ℕ) (2 * b - sVal k  : ℕ) 1) := by
  -- Proof Outline: Follows by applying macro steps iteratively based on k and invoking Lemma 4 or 5
  -- at the end.
  rcases Nat.eq_zero_or_pos (b - 1) with h_b_eq_1 | h_b_gt_1
  · have h_b : b = 1 := by omega
    subst h_b
    have h_k : k = 3 := b_eq_1_implies_k_eq_3 k hk
    subst h_k
    have h_edge := lemma_3_edge
    have h1 : bVal 3 - 1 = 5 := by rfl
    have h2 : 2 * 1 - sVal 3 = 2 := by rfl
    rw [h1, h2]
    exact h_edge
  · have h_b : b ≥ 2 := by omega
    have h_k : k ≥ 3 := hk.left
    have h_gt_unfold : 2^(k+1) - 2 * k - 10 < 2 * b := h_gt
    have h_case : b = 2 ^ k - k - 4 ∨ b ≥ 2 ^ k - k - 3 := by
      have h2 : 2^(k+1) = 2 ^ k * 2 := by
        have : k + 1 = k + 1 := by omega
        nth_rw 1 [this]
        rw [Nat.pow_add]
      rw [h2] at h_gt_unfold
      have h_ge : 2 ^ k ≥ 8 := by
        have : k = k - 3 + 3 := by omega
        rw [this, Nat.pow_add]
        have : 2^(k-3) ≥ 1 := by
          induction (k-3) with
          | zero => decide
          | succ n ih => rw [Nat.pow_succ]; omega
        omega
      generalize 2 ^ k = P at *
      omega
    cases h_case with
    | inl h_case1 =>
      have hk4 : k ≥ 4 := case1_k_ge_4 k b h_b h_case1
      exact prove_case1 b k hk4 h_case1
    | inr h_case2 =>
      exact prove_case2 b k h_k h_case2 h_lt

end R4

namespace R5


/--
Helper lemma: appending a sequence of elements and then a single element is equivalent
to appending a sequence of one more element.
-/
private theorem append_cons (s : Nat) (x : Fin 5) (l : ListBlank (Fin 5)) :
  ([x] : List (Fin 5)) ^ s +> (x >> l) = ([x] : List (Fin 5)) ^ (s + 1) +> l := by
  /-
  Natural language proof outline:
  By induction on the sequence length s. The base case s=0 is trivial.
  For the inductive step, we unravel the list exponents and use the inductive hypothesis.
  -/
  -- Follows by induction on the sequence length s.
  induction s with
  | zero => rfl
  | succ s ih =>
    have h1 : ([x] : List (Fin 5)) ^ (s + 1) = x :: ([x] : List (Fin 5)) ^ s := rfl
    have h2 : ([x] : List (Fin 5)) ^ (s + 1 + 1) = x :: ([x] : List (Fin 5)) ^ (s + 1) := rfl
    rw [h1, h2]
    change x >> (([x] : List (Fin 5)) ^ s +> (x >> l)) = x >> (([x] : List (Fin 5)) ^ (s + 1) +> l)
    rw [ih]

/--
Shift Rule 1: A> 3^s -> 1^s A>
A single step of Shift Rule 1.
-/
private theorem shift_rule_1_step (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ (s + 1) +> r)) [target_tm]⊢
      (((1 : Fin 5) >> l) {{A}}> (([3] : List (Fin 5)) ^ s +> r)) := by
  /-
  Natural language proof outline:
  Using the definition of the Turing machine, reading a 3 in state A causes it
  to write a 1, stay in state A, and move right.
  -/
  -- Evaluate the Turing machine transition `A3 -> 1RA`.
  have h1 : ([3] : List (Fin 5)) ^ (s + 1) = [3] ++ ([3] : List (Fin 5)) ^ s := rfl
  rw [h1]
  change step target_tm (l {{A}}> ((3 : Fin 5) >> (([3] : List (Fin 5)) ^ s +> r))) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/--
Shift Rule 1: A> 3^s -> 1^s A>
Repeatedly applying Shift Rule 1 over a block of length s.
-/
private theorem shift_rule_1 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((l <+ ([1] : List (Fin 5)) ^ s) {{A}}> r) := by
  /-
  Natural language proof outline:
  By induction on s. In each step, we apply `shift_rule_1_step` to process
  one symbol, and use the inductive hypothesis to process the remaining s-1 symbols.
  -/
  -- Follows by induction on s.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step := shift_rule_1_step s l r
    have h_ih := ih ((1 : Fin 5) >> l) r
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_ih
    have h_eq : ((1 : Fin 5) >> l) <+ ([1] : List (Fin 5)) ^ s = l <+
        ([1] : List (Fin 5)) ^ (s + 1) :=
        append_cons s 1 l
    rw [h_eq] at h_trans
    exact h_trans

/--
Shift Rule 2: 1^s <A -> <A 3^s
A single step of Shift Rule 2.
-/
private theorem shift_rule_2_step (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ (s + 1) +> l) <{{A}} r) [target_tm]⊢
      ((([1] : List (Fin 5)) ^ s +> l) <{{A}} ((3 : Fin 5) >> r)) := by
  /-
  Natural language proof outline:
  Using the definition of the Turing machine, reading a 1 in state A causes it
  to write a 3, stay in state A, and move left.
  -/
  -- Evaluate the Turing machine transition `A1 -> 3LA`.
  have h1 : ([1] : List (Fin 5)) ^ (s + 1) = [1] ++ ([1] : List (Fin 5)) ^ s := rfl
  rw [h1]
  change step target_tm (((1 : Fin 5) >> (([1] : List (Fin 5)) ^ s +> l)) <{{A}} r) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/--
Shift Rule 2: 1^s <A -> <A 3^s
Repeatedly applying Shift Rule 2 over a block of length s.
-/
private theorem shift_rule_2 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ s +> l) <{{A}} r) [target_tm]⊢*
      (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  /-
  Natural language proof outline:
  By induction on s. In each step, we apply `shift_rule_2_step` to process
  one symbol, and use the inductive hypothesis to process the remaining s-1 symbols.
  -/
  -- Follows by induction on s.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step := shift_rule_2_step s l r
    have h_ih := ih l ((3 : Fin 5) >> r)
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_ih
    have h_eq : (3 : Fin 5) >> (([3] : List (Fin 5)) ^ s +> r) = ([3] : List (Fin 5)) ^ (s + 1) +>
        r :=
        rfl
    -- wait, the target in h_ih is ([3]^s +> 3 >> r). We need to rewrite it to [3]^(s+1) +> r.
    -- append_cons applies for the right side as well!
    have h_eq2 : ([3] : List (Fin 5)) ^ s +> ((3 : Fin 5) >> r) = ([3] : List (Fin 5)) ^ (s + 1) +>
        r := append_cons s 3 r
    rw [h_eq2] at h_trans
    exact h_trans

/--
Shift Rule 3: B> 3^s -> 4^s B>
A single step of Shift Rule 3.
-/
private theorem shift_rule_3_step (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) ^ (s + 1) +> r)) [target_tm]⊢
      (((4 : Fin 5) >> l) {{B}}> (([3] : List (Fin 5)) ^ s +> r)) := by
  /-
  Natural language proof outline:
  Using the definition of the Turing machine, reading a 3 in state B causes it
  to write a 4, stay in state B, and move right.
  -/
  -- Evaluate the Turing machine transition `B3 -> 4RB`.
  have h1 : ([3] : List (Fin 5)) ^ (s + 1) = [3] ++ ([3] : List (Fin 5)) ^ s := rfl
  rw [h1]
  change step target_tm (l {{B}}> ((3 : Fin 5) >> (([3] : List (Fin 5)) ^ s +> r))) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/--
Shift Rule 3: B> 3^s -> 4^s B>
Repeatedly applying Shift Rule 3 over a block of length s.
-/
private theorem shift_rule_3 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((l <+ ([4] : List (Fin 5)) ^ s) {{B}}> r) := by
  /-
  Natural language proof outline:
  By induction on s. In each step, we apply `shift_rule_3_step` to process
  one symbol, and use the inductive hypothesis to process the remaining s-1 symbols.
  -/
  -- Follows by induction on s.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step := shift_rule_3_step s l r
    have h_ih := ih ((4 : Fin 5) >> l) r
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_ih
    have h_eq : ((4 : Fin 5) >> l) <+ ([4] : List (Fin 5)) ^ s = l <+
        ([4] : List (Fin 5)) ^ (s + 1) :=
        append_cons s 4 l
    rw [h_eq] at h_trans
    exact h_trans

/--
Shift Rule 4: 4^s <B -> <B 1^s
A single step of Shift Rule 4.
-/
private theorem shift_rule_4_step (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([4] : List (Fin 5)) ^ (s + 1) +> l) <{{B}} r) [target_tm]⊢
      ((([4] : List (Fin 5)) ^ s +> l) <{{B}} ((1 : Fin 5) >> r)) := by
  /-
  Natural language proof outline:
  Using the definition of the Turing machine, reading a 4 in state B causes it
  to write a 1, stay in state B, and move left.
  -/
  -- Evaluate the Turing machine transition `B4 -> 1LB`.
  have h1 : ([4] : List (Fin 5)) ^ (s + 1) = [4] ++ ([4] : List (Fin 5)) ^ s := rfl
  rw [h1]
  change step target_tm (((4 : Fin 5) >> (([4] : List (Fin 5)) ^ s +> l)) <{{B}} r) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/--
Shift Rule 4: 4^s <B -> <B 1^s
Repeatedly applying Shift Rule 4 over a block of length s.
-/
private theorem shift_rule_4 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([4] : List (Fin 5)) ^ s +> l) <{{B}} r) [target_tm]⊢*
      (l <{{B}} (([1] : List (Fin 5)) ^ s +> r)) := by
  /-
  Natural language proof outline:
  By induction on s. In each step, we apply `shift_rule_4_step` to process
  one symbol, and use the inductive hypothesis to process the remaining s-1 symbols.
  -/
  -- Follows by induction on s.
  induction s generalizing l r with
  | zero =>
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h_step := shift_rule_4_step s l r
    have h_ih := ih l ((1 : Fin 5) >> r)
    have h_trans := stepStar_trans (step_stepStar target_tm _ _ h_step) h_ih
    have h_eq : ([1] : List (Fin 5)) ^ s +> ((1 : Fin 5) >> r) = ([1] : List (Fin 5)) ^ (s + 1) +>
        r :=
        append_cons s 1 r
    rw [h_eq] at h_trans
    exact h_trans



/--
Configuration C(x, y, z) = 0^\infty 1 4^x <A 3^y 1^z 2 0^\infty.
-/
private def Config_C (x y z : Nat) : Cfg (Fin 5) (Fin 2) :=
  ((default << 1 <+ ([4] : List (Fin 5)) ^ x)
    <{{A}} (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ z +> 2 >> default))

/--
First step of Lemma 1: The machine reads a 4 and moves right, entering state 1 (B) and writing a 1.
Wait, no, the rule is `A4 -> 1RA`. So it stays in state A (0), writes 1, and moves right.
-/
private theorem lemma_1_step_1 (x y z : Nat) (hx : x > 0) :
  (Config_C x y z) [target_tm]⊢
      (((1 : Fin 5) >> (default << 1 <+
          ([4] : List (Fin 5)) ^ (x - 1))) {{A}}> (([3] : List (Fin 5)) ^ y +>
          ([1] : List (Fin 5)) ^ z +> 2 >> default)) := by
  /-
  Natural language proof outline:
  Unfold the definition of Config_C. Since x > 0, the first symbol read to the right is a 4.
  The machine is in state A. The rule is A4 -> 1RA, meaning write 1, stay in A, and move right.
  -/
  -- We use the definition of the Turing machine transitions.
  have h1 : x = (x - 1) + 1 := Nat.eq_add_of_sub_eq hx rfl
  have h2 : ([4] : List (Fin 5)) ^ x = [4] ++ ([4] : List (Fin 5)) ^ (x - 1) := by
    rw [h1]
    rfl
  unfold Config_C
  rw [h2]
  change step target_tm (((4 : Fin 5) >> (default << 1 <+
      ([4] : List (Fin 5)) ^ (x - 1))) <{{A}} (([3] : List (Fin 5)) ^ y +>
      ([1] : List (Fin 5)) ^ z +> 2 >> default)) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/--
Second step of Lemma 1: The machine reads a 1 in state A, writes a 3, and moves left (`A1 -> 3LA`).
-/
private theorem lemma_1_step_2 (z : Nat) (hz : z > 0) (l : ListBlank (Fin 5)) :
  (l {{A}}> (([1] : List (Fin 5)) ^ z +> 2 >> default)) [target_tm]⊢
      (l <{{A}} ((3 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 1) +> 2 >> default))) := by
  /-
  Natural language proof outline:
  Here the machine reads a 1 in state A. We unfold the exponent z > 0 to expose a 1.
  The transition rule is A1 -> 3LA, writing a 3 and moving left.
  -/
  -- We evaluate the step using the Turing machine transitions.
  have h1 : z = (z - 1) + 1 := Nat.eq_add_of_sub_eq hz rfl
  have h2 : ([1] : List (Fin 5)) ^ z = [1] ++ ([1] : List (Fin 5)) ^ (z - 1) := by
    rw [h1]
    rfl
  rw [h2]
  change step target_tm (l {{A}}> ((1 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 1) +>
      2 >> default))) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/--
Lemma 1 (Shift Lemma): For $x > 0$ and $z > 0$, $C(x, y, z) \to C(x - 1, y + 2, z - 1)$.
This uses the shift rules to sweep across the intermediate block of 3s and 1s.
-/
private theorem lemma_1 (x y z : Nat) (hx : x > 0) (hz : z > 0) :
  (Config_C x y z) [target_tm]⊢* (Config_C (x - 1) (y + 2) (z - 1)) := by
  /-
  Natural language proof outline:
  1. Use lemma_1_step_1 to replace a 4 with a 1 and move right.
  2. Use Shift Rule 1 to skip over the block of 3s.
  3. Use lemma_1_step_2 to replace a 1 with a 3 and move left.
  4. Use Shift Rule 2 to skip back over the block of 3s.
  We then rewrite the expressions to exactly match Config_C(x-1, y+2, z-1).
  -/
  -- We chain the individual steps and shift rules using stepStar_trans.
  have h1 := lemma_1_step_1 x y z hx
  have h2 :=
      shift_rule_1 y ((1 : Fin 5) >> (default << 1 <+
          ([4] : List (Fin 5)) ^ (x - 1))) (([1] : List (Fin 5)) ^ z +> 2 >> default)
  have h3 :=
      lemma_1_step_2 z hz (((1 : Fin 5) >> (default << 1 <+ ([4] : List (Fin 5)) ^ (x - 1))) <+
          ([1] : List (Fin 5)) ^ y)
  have h4 :=
      shift_rule_2 (y + 1) (default << 1 <+ ([4] : List (Fin 5)) ^ (x - 1)) ((3 : Fin 5) >>
          (([1] : List (Fin 5)) ^ (z - 1) +> 2 >> default))
  have t1 := stepStar_trans (step_stepStar target_tm _ _ h1) h2
  have t2 := stepStar_trans t1 (step_stepStar target_tm _ _ h3)
  have h_eq : (((1 : Fin 5) >> (default << 1 <+ ([4] : List (Fin 5)) ^ (x - 1))) <+
      ([1] : List (Fin 5)) ^ y) = ((default << 1 <+ ([4] : List (Fin 5)) ^ (x - 1)) <+
      ([1] : List (Fin 5)) ^ (y + 1)) := append_cons y 1 (default << 1 <+
      ([4] : List (Fin 5)) ^ (x - 1))
  rw [h_eq] at t2
  have t3 := stepStar_trans t2 h4
  have h_final : ((default << 1 <+
      ([4] : List (Fin 5)) ^ (x - 1)) <{{A}} (([3] : List (Fin 5)) ^ (y + 1) +> (3 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 1) +> 2 >> default))) = Config_C (x - 1) (y + 2) (z - 1) := by
    unfold Config_C
    have h_app := append_cons (y + 1) 3 (([1] : List (Fin 5)) ^ (z - 1) +> 2 >> default)
    rw [h_app]
  rw [h_final] at t3
  exact t3



/-- Step 1: A1 -> 3LA (implicit shift preparation) -/
private theorem lemma_2_step_1 (y z : Nat) :
  (Config_C 0 y z) [target_tm]⊢
      (default <{{A}} (([3] : List (Fin 5)) ^ (y + 1) +> ([1] : List (Fin 5)) ^ z +> 2 >>
          default)) :=
      by
  unfold Config_C
  have h_eq : (3 : Fin 5) >> (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ z +>
      2 >> default) = (([3] : List (Fin 5)) ^ (y+1) +> ([1] : List (Fin 5)) ^ z +> 2 >> default) :=
          by
    rfl
  rw [← h_eq]
  rfl

/-- Step 2: A0 -> 1RB -/
private theorem lemma_2_step_2 (y z : Nat) :
  (default <{{A}} (([3] : List (Fin 5)) ^ (y + 1) +> ([1] : List (Fin 5)) ^ z +>
      2 >> default)) [target_tm]⊢
      ((default << 1) {{B}}> (([3] : List (Fin 5)) ^ (y + 1) +> ([1] : List (Fin 5)) ^ z +>
      2 >> default)) := by
  rfl

/-- Step 3: Shift Rule 3 -/
private theorem lemma_2_step_3 (y z : Nat) :
  ((default << 1) {{B}}> (([3] : List (Fin 5)) ^ (y + 1) +> ([1] : List (Fin 5)) ^ z +>
      2 >> default)) [target_tm]⊢*
      (((default << 1) <+ ([4] : List (Fin 5)) ^ (y + 1)) {{B}}> (([1] : List (Fin 5)) ^ z +>
      2 >> default)) := by
  apply shift_rule_3

/-- Step 4: B1 -> 2RA -/
private theorem lemma_2_step_4 (y z : Nat) (hz : z > 0) :
  (((default << 1) <+ ([4] : List (Fin 5)) ^ (y + 1)) {{B}}> (([1] : List (Fin 5)) ^ z +>
      2 >> default)) [target_tm]⊢
      (((2 : Fin 5) >> ((default << 1) <+
          ([4] : List (Fin 5)) ^ (y + 1))) {{A}}> (([1] : List (Fin 5)) ^ (z - 1) +> 2 >>
          default)) := by
  have h1 : z = (z - 1) + 1 := Nat.eq_add_of_sub_eq hz rfl
  have h2 : ([1] : List (Fin 5)) ^ z = [1] ++ ([1] : List (Fin 5)) ^ (z - 1) := by
    rw [h1]; rfl
  rw [h2]
  change step target_tm ((((default << 1) <+ ([4] : List (Fin 5)) ^ (y + 1)) {{B}}> ((1 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 1) +> 2 >> default)))) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm]
  rfl

/-- Step 5: A1 -> 3LA -/
private theorem lemma_2_step_5 (y z : Nat) (hz : z > 1) :
  (((2 : Fin 5) >> ((default << 1) <+
      ([4] : List (Fin 5)) ^ (y + 1))) {{A}}> (([1] : List (Fin 5)) ^ (z - 1) +> 2 >>
      default)) [target_tm]⊢ (((2 : Fin 5) >> ((default << 1) <+
      ([4] : List (Fin 5)) ^ (y + 1))) <{{A}} ((3 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 2) +>
      2 >> default))) := by
  have h1 : z - 1 = (z - 2) + 1 := Nat.eq_add_of_sub_eq (by omega) rfl
  have h2 : ([1] : List (Fin 5)) ^ (z - 1) = [1] ++ ([1] : List (Fin 5)) ^ (z - 2) := by
    rw [h1]; rfl
  rw [h2]
  change step target_tm (((2 : Fin 5) >> ((default << 1) <+
      ([4] : List (Fin 5)) ^ (y + 1))) {{A}}> ((1 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 2) +>
      2 >> default))) = some _
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm, A, Option.map]

/-- Step 6: A2 -> 1LA -/
private theorem lemma_2_step_6 (y z : Nat) :
  (((2 : Fin 5) >> ((default << 1) <+ ([4] : List (Fin 5)) ^ (y + 1))) <{{A}} ((3 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 2) +> 2 >> default))) [target_tm]⊢ (((default << 1) <+
      ([4] : List (Fin 5)) ^ (y + 1)) <{{A}} ((1 : Fin 5) >> (3 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 2) +> 2 >> default))) := by
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm, A, Option.map]

/-- Step 7: A4 -> 1RA -/
private theorem lemma_2_step_7 (y z : Nat) :
  (((default << 1) <+ ([4] : List (Fin 5)) ^ (y + 1)) <{{A}} ((1 : Fin 5) >> (3 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 2) +> 2 >> default))) [target_tm]⊢ (((1 : Fin 5) >>
      ((default << 1) <+ ([4] : List (Fin 5)) ^ y)) {{A}}> ((1 : Fin 5) >> (3 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 2) +> 2 >> default))) := by
  have h_y : ([4] : List (Fin 5)) ^ (y + 1) = 4 :: ([4] : List (Fin 5)) ^ y := rfl
  rw [h_y]
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm, A, Option.map, ListBlank.append]

/-- Step 8: A1 -> 3LA -/
private theorem lemma_2_step_8 (y z : Nat) :
  (((1 : Fin 5) >> ((default << 1) <+ ([4] : List (Fin 5)) ^ y)) {{A}}> ((1 : Fin 5) >>
      (3 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 2) +> 2 >>
      default))) [target_tm]⊢ (((1 : Fin 5) >> ((default << 1) <+
      ([4] : List (Fin 5)) ^ y)) <{{A}} ((3 : Fin 5) >> (3 : Fin 5) >>
      (([1] : List (Fin 5)) ^ (z - 2) +> 2 >> default))) := by
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm, A, Option.map]

/-- Step 9: A1 -> 3LA to complete Macro Step initialization -/
private theorem lemma_2_step_9 (y z : Nat) :
  (((1 : Fin 5) >> ((default << 1) <+ ([4] : List (Fin 5)) ^ y)) <{{A}} ((3 : Fin 5) >>
      (3 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 2) +> 2 >>
      default))) [target_tm]⊢ (Config_C y 3 (z - 2)) := by
  unfold Config_C
  have h_eq : ([3] : List (Fin 5)) ^ 3 +> ([1] : List (Fin 5)) ^ (z - 2) +>
      2 >> default = (3 : Fin 5) >> (3 : Fin 5) >> (3 : Fin 5) >> (([1] : List (Fin 5)) ^ (z - 2) +>
      2 >> default) := rfl
  rw [h_eq]
  simp only [step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.move,
      Tape.write, target_tm, A, Option.map]

/--
Lemma 2 (Reset Lemma): For $y \ge 0$ and $z \ge 2$, $C(0, y, z) \to C(y, 3, z - 2)$.
-/
private theorem lemma_2 (y z : Nat) (hz : z ≥ 2) :
  (Config_C 0 y z) [target_tm]⊢* (Config_C y 3 (z - 2)) := by
  have hz1 : z > 0 := by omega
  have hz2 : z > 1 := by omega
  have h1 := step_stepStar target_tm _ _ (lemma_2_step_1 y z)
  have h2 := step_stepStar target_tm _ _ (lemma_2_step_2 y z)
  have h3 := lemma_2_step_3 y z
  have h4 := step_stepStar target_tm _ _ (lemma_2_step_4 y z hz1)
  have h5 := step_stepStar target_tm _ _ (lemma_2_step_5 y z hz2)
  have h6 := step_stepStar target_tm _ _ (lemma_2_step_6 y z)
  have h7 := step_stepStar target_tm _ _ (lemma_2_step_7 y z)
  have h8 := step_stepStar target_tm _ _ (lemma_2_step_8 y z)
  have h9 := step_stepStar target_tm _ _ (lemma_2_step_9 y z)
  have t1 := stepStar_trans h1 h2
  have t2 := stepStar_trans t1 h3
  have t3 := stepStar_trans t2 h4
  have t4 := stepStar_trans t3 h5
  have t5 := stepStar_trans t4 h6
  have t6 := stepStar_trans t5 h7
  have t7 := stepStar_trans t6 h8
  exact stepStar_trans t7 h9


private theorem lemma_5 :
  halts target_tm (Config_A 1 0 1) := by
  refine ⟨42, ⟨some 1, ⟨(2 : Fin 5),
      (4:Fin 5) >> (4:Fin 5) >> (4:Fin 5) >> (4:Fin 5) >> (4:Fin 5) >> (4:Fin 5) >> (1:Fin 5) >>
          default, default⟩⟩, rfl, rfl⟩




private theorem default_head_eq : ListBlank.head (Inhabited.default : ListBlank (Fin 5)) = 0 := rfl
private theorem default_tail_eq : ListBlank.tail (Inhabited.default : ListBlank (Fin 5)) =
    Inhabited.default := rfl

/-- Tail execution for Lemma 3, tracing exactly 35 steps. -/
private theorem lemma_3_tail (b : Nat) (hb : b ≥ 2) :
  (stepNat target_tm 35 (((2 : Fin 5) >> default) {{A}}> (([1] : List (Fin 5)) ^ (b + 3) +>
      2 >> default))) = some (Config_C 5 3 (b - 2)) := by
  have h1 : b + 3 = 5 + (b - 2) := by omega
  have h2 : ([1] : List (Fin 5)) ^ (b + 3) = 1 :: 1 :: 1 :: 1 :: 1 :: ([1] : List (Fin 5)) ^ (b - 2)
      :=
      by
    rw [h1]
    have h_add := list_pow_add ([1] : List (Fin 5)) 5 (b - 2)
    rw [h_add]
    rfl
  rw [h2]
  have h3 : (1 :: 1 :: 1 :: 1 :: 1 :: ([1] : List (Fin 5)) ^ (b - 2)) +>
      2 >> default =
      (1 : Fin 5) >> (1 : Fin 5) >> (1 : Fin 5) >> (1 : Fin 5) >> (1 : Fin 5) >>
          (([1] : List (Fin 5)) ^ (b - 2) +> 2 >> default) := rfl
  rw [h3]
  unfold Config_C stepNat
  simp only [Nat.repeat, Option.bind, step, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Turing.Tape.move, Tape.write, target_tm, Option.map, A, default_head_eq, default_tail_eq]
  rfl

/-- Helper equality for appending to `ListBlank`. -/
private theorem lemma_3_h_eq (b : Nat) : (((1 : Fin 5) >> (1 : Fin 5) >> default) <+
    ([1] : List (Fin 5)) ^ b) = ([1] : List (Fin 5)) ^ (b + 2) +> default := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (1 : Fin 5) >> (((1 : Fin 5) >> (1 : Fin 5) >> default) <+ ([1] : List (Fin 5)) ^ b) =
        (1 : Fin 5) >> (([1] : List (Fin 5)) ^ (b + 2) +> default)
    rw [ih]

/-- Helper equality for shifting threes. -/
private theorem lemma_3_h_eq2 (b : Nat) : (([3] : List (Fin 5)) ^ (b + 3) +>
    default) = (([3] : List (Fin 5)) ^ (b + 2) +> (3 : Fin 5) >> default) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (3 : Fin 5) >> (([3] : List (Fin 5)) ^ (b + 3) +>
        default) = (3 : Fin 5) >> (([3] : List (Fin 5)) ^ (b + 2) +> (3 : Fin 5) >> default)
    rw [ih]

/-- Step 1: A4 -> 1RA -/
private theorem lemma_3_step_1 (b : Nat) :
  (Config_A 1 b 1) [target_tm]⊢
      (((1 : Fin 5) >> (1 : Fin 5) >> default) {{A}}> (([3] : List (Fin 5)) ^ b +> 1 >> default)) :=
      by
  unfold Config_A
  rfl

/-- Step 2: Shift Rule 1 -/
private theorem lemma_3_step_2 (b : Nat) :
  (((1 : Fin 5) >> (1 : Fin 5) >> default) {{A}}> (([3] : List (Fin 5)) ^ b +>
      1 >> default)) [target_tm]⊢*
      ((((1 : Fin 5) >> (1 : Fin 5) >> default) <+ ([1] : List (Fin 5)) ^ b) {{A}}> (1 >>
          default)) := by
  apply shift_rule_1

/-- Step 3: A1 -> 3LA -/
private theorem lemma_3_step_3 (b : Nat) :
  ((((1 : Fin 5) >> (1 : Fin 5) >> default) <+ ([1] : List (Fin 5)) ^ b) {{A}}> (1 >>
      default)) [target_tm]⊢ ((((1 : Fin 5) >> (1 : Fin 5) >> default) <+
      ([1] : List (Fin 5)) ^ b) <{{A}} ((3 : Fin 5) >> default)) := by
  rfl

/-- Step 4: Shift Rule 2 -/
private theorem lemma_3_step_4 (b : Nat) :
  ((((1 : Fin 5) >> (1 : Fin 5) >> default) <+ ([1] : List (Fin 5)) ^ b) <{{A}} ((3 : Fin 5) >>
      default)) [target_tm]⊢* (default <{{A}} (([3] : List (Fin 5)) ^ (b + 3) +> default)) := by
  rw [lemma_3_h_eq b, lemma_3_h_eq2 b]
  apply shift_rule_2 (b + 2) default ((3 : Fin 5) >> default)

/-- Step 5: A0 -> 1RB -/
private theorem lemma_3_step_5 (b : Nat) :
  (default <{{A}} (([3] : List (Fin 5)) ^ (b + 3) +> default)) [target_tm]⊢
      ((default << 1) {{B}}> (([3] : List (Fin 5)) ^ (b + 3) +> default)) := by
  rfl

/-- Step 6: Shift Rule 3 -/
private theorem lemma_3_step_6 (b : Nat) :
  ((default << 1) {{B}}> (([3] : List (Fin 5)) ^ (b + 3) +> default)) [target_tm]⊢*
      (((default << 1) <+ ([4] : List (Fin 5)) ^ (b + 3)) {{B}}> default) := by
  apply shift_rule_3

/-- Step 7: B0 -> 2LB -/
private theorem lemma_3_step_7 (b : Nat) :
  (((default << 1) <+ ([4] : List (Fin 5)) ^ (b + 3)) {{B}}> default) [target_tm]⊢
      (((default << 1) <+ ([4] : List (Fin 5)) ^ (b + 3)) <{{B}} ((2 : Fin 5) >> default)) := by
  rfl

/-- Step 8: Shift Rule 4 -/
private theorem lemma_3_step_8 (b : Nat) :
  (((default << 1) <+ ([4] : List (Fin 5)) ^ (b + 3)) <{{B}} ((2 : Fin 5) >> default)) [target_tm]⊢*
      ((default << 1) <{{B}} (([1] : List (Fin 5)) ^ (b + 3) +> 2 >> default)) := by
  apply shift_rule_4

/-- Step 9: B1 -> 2RA -/
private theorem lemma_3_step_9 (b : Nat) :
  ((default << 1) <{{B}} (([1] : List (Fin 5)) ^ (b + 3) +> 2 >> default)) [target_tm]⊢
      (((2 : Fin 5) >> default) {{A}}> (([1] : List (Fin 5)) ^ (b + 3) +> 2 >> default)) := by
  rfl

/-- Lemma 3 (Startup Lemma): For $b \ge 2$, $A(1, b, 1) \to C(5, 3,
    b - 2)$ in exactly $4b + 48$ steps. -/
private theorem lemma_3 (b : Nat) (hb : b ≥ 2) :
  (Config_A 1 b 1) [target_tm]⊢* (Config_C 5 3 (b - 2)) := by
  have h1 := step_stepStar target_tm _ _ (lemma_3_step_1 b)
  have h2 := lemma_3_step_2 b
  have h3 := step_stepStar target_tm _ _ (lemma_3_step_3 b)
  have h4 := lemma_3_step_4 b
  have h5 := step_stepStar target_tm _ _ (lemma_3_step_5 b)
  have h6 := lemma_3_step_6 b
  have h7 := step_stepStar target_tm _ _ (lemma_3_step_7 b)
  have h8 := lemma_3_step_8 b
  have h9 := step_stepStar target_tm _ _ (lemma_3_step_9 b)
  have t1 := stepStar_trans h1 h2
  have t2 := stepStar_trans t1 h3
  have t3 := stepStar_trans t2 h4
  have t4 := stepStar_trans t3 h5
  have t5 := stepStar_trans t4 h6
  have t6 := stepStar_trans t5 h7
  have t7 := stepStar_trans t6 h8
  have t8 := stepStar_trans t7 h9
  -- Now we just need to stitch stepNat 35
  have h_tail := lemma_3_tail b hb
  -- We know stepNat target_tm 35 c = some c' means c ⊢* c'
  -- wait, stepNat_stepStar is not defined!
  have t9 := stepNat_stepStar target_tm _ _ 35 h_tail
  exact stepStar_trans t8 t9


private theorem lemma_4_step_1 (y : Nat) :
  (Config_C 0 y 0) [target_tm]⊢
      (default <{{A}} (([3] : List (Fin 5)) ^ (y + 1) +> 2 >> default)) := by
  unfold Config_C
  have h_eq : (3 : Fin 5) >> (([3] : List (Fin 5)) ^ y +> ([1] : List (Fin 5)) ^ 0 +>
      2 >> default) = (([3] : List (Fin 5)) ^ (y+1) +> 2 >> default) := rfl
  rw [← h_eq]
  rfl

private theorem lemma_4_step_2 (y : Nat) :
  (default <{{A}} (([3] : List (Fin 5)) ^ (y + 1) +> 2 >> default)) [target_tm]⊢
      ((default << 1) {{B}}> (([3] : List (Fin 5)) ^ (y + 1) +> 2 >> default)) := by
  rfl

private theorem lemma_4_step_3 (y : Nat) :
  ((default << 1) {{B}}> (([3] : List (Fin 5)) ^ (y + 1) +> 2 >> default)) [target_tm]⊢*
      (((default << 1) <+ ([4] : List (Fin 5)) ^ (y + 1)) {{B}}> (2 >> default)) := by
  exact shift_rule_3 (y + 1) (default << 1) (2 >> default)

private theorem lemma_4 (y : Nat) :
  halts target_tm (Config_C 0 y 0) := by
  have h1 := step_stepStar target_tm _ _ (lemma_4_step_1 y)
  have h2 := step_stepStar target_tm _ _ (lemma_4_step_2 y)
  have h3 := lemma_4_step_3 y
  have t1 := stepStar_trans h1 h2
  have t2 := stepStar_trans t1 h3
  obtain ⟨n, hn⟩ := t2
  refine ⟨n, _, hn, ?_⟩
  simp only [step, B, target_tm, Turing.ListBlank.head_cons, Option.map, Option.isNone]






/--
Iterative application of Lemma 1 for $x$ steps.
$C(x, y, z) \to C(0, y + 2x, z - x)$ for $z \ge x$.
-/
private theorem lemma_1_iter (x y z : Nat) (hz : z ≥ x) :
  (Config_C x y z) [target_tm]⊢* (Config_C 0 (y + 2 * x) (z - x)) := by
  -- We prove this by induction on `x`.
  -- Base case `x = 0`: the configuration doesn't change, we take 0 steps.
  -- Inductive step: we apply `lemma_1` once, then use the inductive hypothesis.
  induction x generalizing y z with
  | zero =>
    have h1 : y + 2 * 0 = y := by omega
    have h2 : z - 0 = z := by omega
    rw [h1, h2]
  | succ x ih =>
    have h_step := lemma_1 (x + 1) y z (by omega) (by omega)
    have h_ih := ih (y + 2) (z - 1) (by omega)
    have h_eq1 : (x + 1) - 1 = x := rfl
    rw [h_eq1] at h_step
    have t1 := stepStar_trans h_step h_ih
    have h_y : y + 2 + 2 * x = y + 2 * (x + 1) := by omega
    have h_z : z - 1 - x = z - (x + 1) := by omega
    rw [h_y, h_z] at t1
    exact t1

/--
The Macro-Step: $C(x, y, z) \to C(y + 2x, 3, z - x - 2)$ for $z \ge x + 2$.
This chains `lemma_1_iter` and `lemma_2`.
-/
private theorem macro_step (x y z : Nat) (hz : z ≥ x + 2) :
  (Config_C x y z) [target_tm]⊢* (Config_C (y + 2 * x) 3 (z - x - 2)) := by
  -- We first apply `lemma_1_iter` to reduce `x` to 0.
  -- Then we apply `lemma_2` to reset the configuration.
  have h1 := lemma_1_iter x y z (by omega)
  have h2 := lemma_2 (y + 2 * x) (z - x) (by omega)
  exact stepStar_trans h1 h2

/--
The closed form solution for the length of the 4's block after $n$ macro steps.
-/
private def x_val (n : Nat) : Nat := 2 ^ (n + 3) - 3

/--
The closed form solution for the length of the 1's block after $n$ macro steps.
-/
private def z_val (b n : Nat) : Nat := b + n + 6 - 2 ^ (n + 3)

/--
Helper lemma for powers of 2.
-/
private theorem pow_succ_eq (n : Nat) : 2^(n + 1 + 3) = 2 * 2 ^ (n + 3) := by
  -- We rewrite using basic properties of exponents.
  have h : n + 1 + 3 = (n + 3) + 1 := by omega
  rw [h]
  rw [Nat.pow_succ, Nat.mul_comm]

/--
Helper lemma for inequalities involving powers of 2.
-/
private theorem base_pow_ge (n : Nat) : 2 * 2 ^ (n + 3) ≥ n + 16 := by
  -- We proceed by induction on n.
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      2 * 2^(n + 1 + 3) = 2 * (2 * 2 ^ (n + 3)) := by
        have h : n + 1 + 3 = (n + 3) + 1 := by omega
        rw [h, Nat.pow_succ]
        omega
      _ ≥ 2 * (n + 16) := by omega
      _ ≥ n + 1 + 16 := by omega

/--
Helper lemma for base power bound.
-/
private theorem base_pow_ge_8 (n : Nat) : 2 ^ (n + 3) ≥ 8 := by
  -- We compute the base case and use monotonicity.
  have h1 : 2^3 = 8 := rfl
  have h2 : 2^3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/--
Recurrence relation for `x_val`.
-/
private theorem x_val_succ (n : Nat) : x_val (n + 1) = 3 + 2 * x_val n := by
  -- We expand the definition and use basic arithmetic.
  unfold x_val
  have h := pow_succ_eq n
  have h_base := base_pow_ge_8 n
  omega

/--
Recurrence relation for `z_val`.
-/
private theorem z_val_succ (b n : Nat) (h_pow : 2 ^ (n + 1 + 3) ≤ b + n + 1 + 6) :
  z_val b (n + 1) = z_val b n - x_val n - 2 := by
  -- We expand the definition and use basic arithmetic.
  unfold z_val x_val
  have h := pow_succ_eq n
  have h_base := base_pow_ge_8 n
  omega

/--
Iterative macro-step loop, executing `macro_step` $n$ times.
-/
private theorem macro_step_iter (b n : Nat) (hz : 2 ^ (n + 3) ≤ b + n + 6) :
  (Config_C (x_val 0) 3 (z_val b 0)) [target_tm]⊢* (Config_C (x_val n) 3 (z_val b n)) := by
  -- We proceed by induction on n, applying macro_step at each step.
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    have h_pow_n : 2 ^ (n + 3) ≤ b + n + 6 := by
      have h_succ := pow_succ_eq n
      omega
    have h_ih := ih h_pow_n
    have hz_macro : z_val b n ≥ x_val n + 2 := by
      unfold z_val x_val
      have h_succ := pow_succ_eq n
      have h_base := base_pow_ge_8 n
      omega
    have h_step := macro_step (x_val n) 3 (z_val b n) hz_macro
    have h_x := x_val_succ n
    have h_z := z_val_succ b n hz
    have h_y : 3 + 2 * x_val n = x_val (n + 1) := h_x.symm
    have h_z_eq : z_val b n - x_val n - 2 = z_val b (n + 1) := h_z.symm
    rw [h_y, h_z_eq] at h_step
    exact stepStar_trans h_ih h_step

/--
Proof of Rule 5 for the general case $k \ge 4$.
-/
private theorem rule_5_k_ge_4 (b k : Nat) (hk : k ≥ 4) (h_eq : 2 * b = sVal k) :
  halts target_tm (Config_A 1 b 1) := by
  -- We apply Lemma 3, iterate macro_step, then apply Lemma 1 and Lemma 4.
  set N := k - 4
  have h_b_val : b = 2 * 2 ^ (N + 3) - N - 9 := by
    unfold sVal at h_eq
    have h_k_sub : k = N + 4 := by omega
    have hk_pow : 2^(k + 1) = 4 * 2 ^ (N + 3) := by
      have h1 : k + 1 = N + 3 + 2 := by omega
      rw [h1, Nat.pow_add 2 (N + 3) 2]
      omega
    have h_base := base_pow_ge N
    omega
  have h_b_ge_2 : b ≥ 2 := by
    have h_base := base_pow_ge N
    omega
  have step1 := lemma_3 b h_b_ge_2
  have h_c0 : Config_C 5 3 (b - 2) = Config_C (x_val 0) 3 (z_val b 0) := by
    unfold x_val z_val
    have h : b + 0 + 6 - 2^(0 + 3) = b - 2 := by rfl
    have h2 : 2^(0 + 3) - 3 = 5 := rfl
    rw [h, h2]
  rw [h_c0] at step1
  have h_pow : 2 ^ (N + 3) ≤ b + N + 6 := by
    have h_base := base_pow_ge N
    omega
  have step2 := macro_step_iter b N h_pow
  have h_eq_xn_zn : x_val N = z_val b N := by
    unfold x_val z_val
    have h_base := base_pow_ge N
    have h_base_8 := base_pow_ge_8 N
    have h1 : b + N + 6 = 2 * 2 ^ (N + 3) - 3 := by omega
    rw [h1]
    omega
  rw [← h_eq_xn_zn] at step2
  have step3 := lemma_1_iter (x_val N) 3 (x_val N) (by omega)
  have h_zero : x_val N - x_val N = 0 := Nat.sub_self _
  rw [h_zero] at step3
  have step4 := lemma_4 (3 + 2 * x_val N)
  have t1 := stepStar_trans step1 step2
  have t2 := stepStar_trans t1 step3
  exact stepStar_halts target_tm _ _ t2 step4

/--
Proof of Rule 5 for the base case $k = 3$.
-/
private theorem rule_5_k_eq_3 (b : Nat) (h_eq : 2 * b = sVal 3) :
  halts target_tm (Config_A 1 b 1) := by
  -- We show $b=0$ and apply Lemma 5.
  have h_b_zero : b = 0 := by
    unfold sVal at h_eq
    change 2 * b = 0 at h_eq
    omega
  rw [h_b_zero]
  exact lemma_5

/--
Rule 5: $A(1, b, 1)   o \mathtt{halt}$ if $b < B_k$ and $2b = S_k$ for $k \ge 3$.
-/
private theorem rule_5 (b k : Nat) (hk : is_smallest_k b k) (_h_lt : b < bVal k) (h_eq : 2 * b =
    sVal k) :
  halts target_tm (Config_A 1 b 1) := by
  /-
  Natural language proof outline:
  If k=3, then mathematically b=0, and we use Lemma 5 to show it halts.
  If k>3, Lemma 3 sets up the macro-step configuration C. Lemmas 1 and 2 apply
  until we reach C(0, y, 0) for some y. Then Lemma 4 guarantees it halts.
  -/
  obtain hk3 | hk4 := eq_or_lt_of_le hk.left
  · rw [← hk3] at h_eq
    exact rule_5_k_eq_3 b h_eq
  · exact rule_5_k_ge_4 b k hk4 h_eq

end R5

namespace R6


-- Informal Proof
-- \section{Rule 6: $A(2, b, 1) \rightarrow A(b + 2, 4, 2)$}
-- \subsection*{Proof}
-- Consider the configuration $A(2, b, 1) = 0^\infty\ 1\ 4^2\ {<}\text{A}\ 3^b\ 1\ 0^\infty$.
-- We explicitly expand the $4^2$ segment as $4\ 4$:
-- \[
-- 0^\infty\ 1\ 4\ 4\ {<}\text{A}\ 3^b\ 1\ 0^\infty
-- \]

-- We follow the execution sequence starting from the initial configuration:
-- \begin{align*}
-- 0^\infty\ 1\ 4\ 4\ {<}\text{A}\ 3^b\ 1\ 0^\infty &\xrightarrow{1} 0^\infty\ 1\ 4\ 1\ \text{A}{>}\
-- 3^b\ 1\ 0^\infty & (\texttt{A4} \to \texttt{1RA}) \\
-- &\xrightarrow{b} 0^\infty\ 1\ 4\ 1^{b+1}\ \text{A}{>}\ 1\ 0^\infty & (\text{Shift Rule 1}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4\ 1^{b+1}\ {<}\text{A}\ 3\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA}) \\
-- &\xrightarrow{b+1} 0^\infty\ 1\ 4\ {<}\text{A}\ 3^{b+2}\ 0^\infty & (\text{Shift Rule 2}) \\
-- &\xrightarrow{1} 0^\infty\ 1^2\ \text{A}{>}\ 3^{b+2}\ 0^\infty & (\texttt{A4} \to \texttt{1RA})
-- \\
-- &\xrightarrow{b+2} 0^\infty\ 1^{b+4}\ \text{A}{>}\ 0^\infty & (\text{Shift Rule 1}) \\
-- &\xrightarrow{1} 0^\infty\ 1^{b+5}\ \text{B}{>}\ 0^\infty & (\texttt{A0} \to \texttt{1RB}) \\
-- &\xrightarrow{1} 0^\infty\ 1^{b+5}\ {<}\text{B}\ 2\ 0^\infty & (\texttt{B0} \to \texttt{2LB}) \\
-- &\xrightarrow{1} 0^\infty\ 1^{b+4}\ 2\ \text{A}{>}\ 2\ 0^\infty & (\texttt{B1} \to \texttt{2RA})
-- \\
-- &\xrightarrow{1} 0^\infty\ 1^{b+4}\ 2\ {<}\text{A}\ 1\ 0^\infty & (\texttt{A2} \to \texttt{1LA})
-- \\
-- &\xrightarrow{1} 0^\infty\ 1^{b+4}\ {<}\text{A}\ 1^2\ 0^\infty & (\texttt{A2} \to \texttt{1LA})
-- \\
-- &\xrightarrow{b+4} 0^\infty\ {<}\text{A}\ 3^{b+4}\ 1^2\ 0^\infty & (\text{Shift Rule 2}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ \text{B}{>}\ 3^{b+4}\ 1^2\ 0^\infty & (\texttt{A0} \to
-- \texttt{1RB}) \\
-- &\xrightarrow{b+4} 0^\infty\ 1\ 4^{b+4}\ \text{B}{>}\ 1^2\ 0^\infty & (\text{Shift Rule 3})
-- \end{align*}

-- We now expand the right end of the $4^{b+4}$ block as $4^{b+3}\ 4$:
-- \begin{align*}
-- 0^\infty\ 1\ 4^{b+3}\ 4\ \text{B}{>}\ 1^2\ 0^\infty &\xrightarrow{1} 0^\infty\ 1\ 4^{b+4}\ 2\
-- \text{A}{>}\ 1\ 0^\infty & (\texttt{B1} \to \texttt{2RA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+4}\ 2\ {<}\text{A}\ 3\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 4\ {<}\text{A}\ 1\ 3\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 1\ \text{A}{>}\ 1\ 3\ 0^\infty & (\texttt{A4} \to
-- \texttt{1RA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ 1\ {<}\text{A}\ 3^2\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+3}\ {<}\text{A}\ 3^3\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA})
-- \end{align*}

-- We expand the block again as $4^{b+2}\ 4$:
-- \begin{align*}
-- 0^\infty\ 1\ 4^{b+2}\ 4\ {<}\text{A}\ 3^3\ 0^\infty &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1\
-- \text{A}{>}\ 3^3\ 0^\infty & (\texttt{A4} \to \texttt{1RA}) \\
-- &\xrightarrow{3} 0^\infty\ 1\ 4^{b+2}\ 1^4\ \text{A}{>}\ 0^\infty & (\text{Shift Rule 1}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1^5\ \text{B}{>}\ 0^\infty & (\texttt{A0} \to
-- \texttt{1RB}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1^5\ {<}\text{B}\ 2\ 0^\infty & (\texttt{B0} \to
-- \texttt{2LB}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1^4\ 2\ \text{A}{>}\ 2\ 0^\infty & (\texttt{B1} \to
-- \texttt{2RA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1^4\ 2\ {<}\text{A}\ 1\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{b+2}\ 1^4\ {<}\text{A}\ 1^2\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{4} 0^\infty\ 1\ 4^{b+2}\ {<}\text{A}\ 3^4\ 1^2\ 0^\infty & (\text{Shift Rule 2})
-- \end{align*}

-- This final configuration perfectly matches the definition of $A(b + 2, 4, 2)$.

-- In summary, we have proven:
-- \begin{align*}
-- A(2, b, 1) &\xrightarrow{5b+39} A(b + 2, 4, 2)
-- \end{align*}




private theorem listblank_append_cons {Γ : Type*} [Inhabited Γ] (lst : List Γ) (a : Γ) (l :
    ListBlank Γ) :
  lst +> (a >> l) = (lst ++ [a]) +> l := by
  induction lst with
  | nil => rfl
  | cons h t ih =>
    change h >> (t +> (a >> l)) = h >> ((t ++ [a]) +> l)
    rw [ih]

private theorem shift_rule_1 (s : Nat) (l : ListBlank (Fin 5)) (r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((l <+ ([1] : List (Fin 5)) ^ s) {{A}}> r) := by
  induction s generalizing l with
  | zero =>
    change (l {{A}}> r) [target_tm]⊢* (l {{A}}> r)
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : ([3] : List (Fin 5)) ^ (s + 1) = [3] ++ ([3] : List (Fin 5)) ^ s := rfl
    have h2 : ([1] : List (Fin 5)) ^ (s + 1) = [1] ++ ([1] : List (Fin 5)) ^ s := rfl
    rw [h1, h2]
    change (l {{A}}> ((3 : Fin 5) >> ([3] ^ s +> r))) [target_tm]⊢*
        (((1 : Fin 5) >> ([1] ^ s +> l)) {{A}}> r)
    have h_eq : ((1 : Fin 5) >> ([1] ^ s +> l)) = ([1] ^ s +> ((1 : Fin 5) >> l)) := by
      have h3 : ((1 : Fin 5) >> ([1] ^ s +>
          l)) = (([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ s) +> l := rfl
      have h4 : ([1] ^ s +> ((1 : Fin 5) >> l)) = (([1] : List (Fin 5)) ^ s ++ [1]) +> l :=
          listblank_append_cons _ _ _
      have h5 : ([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ s = ([1] : List (Fin 5)) ^ s ++
          [1] := by
        have h6 : ([1] : List (Fin 5)) = ([1] : List (Fin 5)) ^ 1 := list_pow_one_rev _
        nth_rw 1 [h6]
        nth_rw 3 [h6]
        exact list_pow_add_comm _ 1 s
      rw [h3, h4, h5]
    rw [h_eq]
    refine stepStar_trans ?_ (ih ((1 : Fin 5) >> l))
    execute

private theorem shift_rule_2 (s : Nat) (l : ListBlank (Fin 5)) (r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ s +> l) <{{A}} r) [target_tm]⊢*
      (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  induction s generalizing r with
  | zero =>
    change (l <{{A}} r) [target_tm]⊢* (l <{{A}} r)
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : ([1] : List (Fin 5)) ^ (s + 1) = [1] ++ ([1] : List (Fin 5)) ^ s := rfl
    have h2 : ([3] : List (Fin 5)) ^ (s + 1) = [3] ++ ([3] : List (Fin 5)) ^ s := rfl
    rw [h1, h2]
    change (((1 : Fin 5) >> ([1] ^ s +> l)) <{{A}} r) [target_tm]⊢*
        (l <{{A}} ((3 : Fin 5) >> ([3] ^ s +> r)))
    have h_eq : ((3 : Fin 5) >> ([3] ^ s +> r)) = ([3] ^ s +> ((3 : Fin 5) >> r)) := by
      have h3 : ((3 : Fin 5) >> ([3] ^ s +>
          r)) = (([3] : List (Fin 5)) ++ ([3] : List (Fin 5)) ^ s) +> r := rfl
      have h4 : ([3] ^ s +> ((3 : Fin 5) >> r)) = (([3] : List (Fin 5)) ^ s ++ [3]) +> r :=
          listblank_append_cons _ _ _
      have h5 : ([3] : List (Fin 5)) ++ ([3] : List (Fin 5)) ^ s = ([3] : List (Fin 5)) ^ s ++
          [3] := by
        have h6 : ([3] : List (Fin 5)) = ([3] : List (Fin 5)) ^ 1 := list_pow_one_rev _
        nth_rw 1 [h6]
        nth_rw 3 [h6]
        exact list_pow_add_comm _ 1 s
      rw [h3, h4, h5]
    rw [h_eq]
    refine stepStar_trans ?_ (ih ((3 : Fin 5) >> r))
    execute

private theorem shift_rule_3 (s : Nat) (l : ListBlank (Fin 5)) (r : ListBlank (Fin 5)) :
  (l {{B}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((l <+ ([4] : List (Fin 5)) ^ s) {{B}}> r) := by
  induction s generalizing l with
  | zero =>
    change (l {{B}}> r) [target_tm]⊢* (l {{B}}> r)
    exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : ([3] : List (Fin 5)) ^ (s + 1) = [3] ++ ([3] : List (Fin 5)) ^ s := rfl
    have h2 : ([4] : List (Fin 5)) ^ (s + 1) = [4] ++ ([4] : List (Fin 5)) ^ s := rfl
    rw [h1, h2]
    change (l {{B}}> ((3 : Fin 5) >> ([3] ^ s +> r))) [target_tm]⊢*
        (((4 : Fin 5) >> ([4] ^ s +> l)) {{B}}> r)
    have h_eq : ((4 : Fin 5) >> ([4] ^ s +> l)) = ([4] ^ s +> ((4 : Fin 5) >> l)) := by
      have h3 : ((4 : Fin 5) >> ([4] ^ s +>
          l)) = (([4] : List (Fin 5)) ++ ([4] : List (Fin 5)) ^ s) +> l := rfl
      have h4 : ([4] ^ s +> ((4 : Fin 5) >> l)) = (([4] : List (Fin 5)) ^ s ++ [4]) +> l :=
          listblank_append_cons _ _ _
      have h5 : ([4] : List (Fin 5)) ++ ([4] : List (Fin 5)) ^ s = ([4] : List (Fin 5)) ^ s ++
          [4] := by
        have h6 : ([4] : List (Fin 5)) = ([4] : List (Fin 5)) ^ 1 := list_pow_one_rev _
        nth_rw 1 [h6]
        nth_rw 3 [h6]
        exact list_pow_add_comm _ 1 s
      rw [h3, h4, h5]
    rw [h_eq]
    refine stepStar_trans ?_ (ih ((4 : Fin 5) >> l))
    execute

private theorem rule_6 (b : Nat) :
  (Config_A 2 b 1) [target_tm]⊢* (Config_A (b + 2) 4 2) := by
  unfold Config_A
  have h_left : (default << 1 <+ ([4] : List (Fin 5)) ^ 2) =
      (4 : Fin 5) >> (4 : Fin 5) >> (1 : Fin 5) >> default := rfl
  have h_right : (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ 1 +>
      default) = ([3] : List (Fin 5)) ^ b +> (1 : Fin 5) >> default := rfl
  rw [h_left, h_right]
  execute
  refine stepStar_trans (shift_rule_1 b _ _) ?_
  execute
  have h_shift_2 : ([1] : List (Fin 5)) ^ b +>
      (1 : Fin 5) >> (4 : Fin 5) >> (1 : Fin 5) >> default = ([1] : List (Fin 5)) ^ (b + 1) +>
      (4 : Fin 5) >> (1 : Fin 5) >> default := by
    have h1 : ([1] : List (Fin 5)) ^ (b + 1) = [1] ++ ([1] : List (Fin 5)) ^ b := rfl
    rw [h1]
    have h2 : ([1] : List (Fin 5)) ^ b +>
        (1 : Fin 5) >> (4 : Fin 5) >> (1 : Fin 5) >> default = (([1] : List (Fin 5)) ^ b ++ [1]) +>
        (4 : Fin 5) >> (1 : Fin 5) >> default := listblank_append_cons _ _ _
    rw [h2]
    have h3 : ([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ b = ([1] : List (Fin 5)) ^ b ++ [1] :=
        by
      have h4 : ([1] : List (Fin 5)) = ([1] : List (Fin 5)) ^ 1 := list_pow_one_rev _
      nth_rw 1 [h4]
      nth_rw 3 [h4]
      exact list_pow_add_comm _ 1 b
    rw [h3]
  rw [h_shift_2]
  refine stepStar_trans (shift_rule_2 (b + 1) _ _) ?_
  execute
  have h_shift_3 : ([3] : List (Fin 5)) ^ (b + 1) +>
      (3 : Fin 5) >> default = ([3] : List (Fin 5)) ^ (b + 2) +> default := by
    have h1 : ([3] : List (Fin 5)) ^ (b + 2) = [3] ++ ([3] : List (Fin 5)) ^ (b + 1) := rfl
    rw [h1]
    have h2 : ([3] : List (Fin 5)) ^ (b + 1) +>
        (3 : Fin 5) >> default = (([3] : List (Fin 5)) ^ (b + 1) ++ [3]) +> default :=
        listblank_append_cons _ _ _
    rw [h2]
    have h3 : ([3] : List (Fin 5)) ++ ([3] : List (Fin 5)) ^ (b + 1) =
        ([3] : List (Fin 5)) ^ (b + 1) ++ [3] := by
      have h4 : ([3] : List (Fin 5)) = ([3] : List (Fin 5)) ^ 1 := list_pow_one_rev _
      nth_rw 1 [h4]
      nth_rw 3 [h4]
      exact list_pow_add_comm _ 1 (b + 1)
    rw [h3]
  rw [h_shift_3]
  refine stepStar_trans (shift_rule_1 (b + 2) _ _) ?_
  execute
  have h_default : (1 : Fin 5) >> (1 : Fin 5) >> (default : ListBlank (Fin 5)).tail.tail =
      (1 : Fin 5) >> (1 : Fin 5) >> default := by
    change (1 : Fin 5) >> (1 : Fin 5) >> default = (1 : Fin 5) >> (1 : Fin 5) >> default
    rfl
  rw [h_default]
  have h_shift_4 : ([1] : List (Fin 5)) ^ (b + 2) +>
      (1 : Fin 5) >> (1 : Fin 5) >> default = ([1] : List (Fin 5)) ^ (b + 4) +> default := by
    -- [1]^(b+2) +> 1 >> 1 >> default = [1]^(b+4) +> default
    have h1 : ([1] : List (Fin 5)) ^ (b + 4) = [1, 1] ++ ([1] : List (Fin 5)) ^ (b + 2) := rfl
    rw [h1]
    have h2 : ([1] : List (Fin 5)) ^ (b + 2) +>
        (1 : Fin 5) >> (1 : Fin 5) >> default = (([1] : List (Fin 5)) ^ (b + 2) ++ [1,
        1]) +> default := by
      have h2a : ([1] : List (Fin 5)) ^ (b + 2) +>
          (1 : Fin 5) >> (1 : Fin 5) >> default = (([1] : List (Fin 5)) ^ (b + 2) ++ [1]) +>
          (1 : Fin 5) >> default := listblank_append_cons _ _ _
      rw [h2a]
      have h2b : (([1] : List (Fin 5)) ^ (b + 2) ++ [1]) +>
          (1 : Fin 5) >> default = ((([1] : List (Fin 5)) ^ (b + 2) ++ [1]) ++ [1]) +> default :=
          listblank_append_cons _ _ _
      rw [h2b, List.append_assoc]
      rfl
    rw [h2]
    have h3 : ([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ (b + 2) =
        ([1] : List (Fin 5)) ^ (b + 2) ++ [1] := by
      have h4 : ([1] : List (Fin 5)) = ([1] : List (Fin 5)) ^ 1 := list_pow_one_rev _
      nth_rw 1 [h4]
      nth_rw 3 [h4]
      exact list_pow_add_comm _ 1 (b + 2)
    have h5 : [1, 1] ++ ([1] : List (Fin 5)) ^ (b + 2) = ([1] : List (Fin 5)) ^ (b + 2) ++ [1, 1] :=
        by
      have h5a : ([1, 1] : List (Fin 5)) = [1] ++ [1] := rfl
      rw [h5a, List.append_assoc, h3, ← List.append_assoc, h3, List.append_assoc]
    rw [h5]
  rw [h_shift_4]
  refine stepStar_trans (shift_rule_2 (b + 4) _ _) ?_
  execute
  have h_default2 : (default : ListBlank (Fin 5)).tail = default := rfl
  rw [h_default2]
  refine stepStar_trans (shift_rule_3 (b + 4) _ _) ?_
  have h_4 : ([4] : List (Fin 5)) ^ (b + 4) +>
      (1 : Fin 5) >> default = (4 : Fin 5) >> ([4] : List (Fin 5)) ^ (b + 3) +>
      (1 : Fin 5) >> default := by
    have h1 : ([4] : List (Fin 5)) ^ (b + 4) = [4] ++ ([4] : List (Fin 5)) ^ (b + 3) := rfl
    rw [h1]
    rfl
  rw [h_4]
  execute
  have h_4_b3 : ([4] : List (Fin 5)) ^ (b + 3) +>
      (1 : Fin 5) >> default = (4 : Fin 5) >> ([4] : List (Fin 5)) ^ (b + 2) +>
      (1 : Fin 5) >> default := by
    have h1 : ([4] : List (Fin 5)) ^ (b + 3) = [4] ++ ([4] : List (Fin 5)) ^ (b + 2) := rfl
    rw [h1]
    rfl
  rw [h_4_b3]
  execute

end R6

namespace R7


-- Informal Proof
-- \section{Rule 7: $A(a, b, 1) \rightarrow A(a - 2, b + 3, 2)$ if $a > 2$}
-- \subsection*{Proof}
-- Consider the configuration $A(a, b, 1) = 0^\infty\ 1\ 4^a\ {<}\text{A}\ 3^b\ 1\ 0^\infty$. Since
-- $a \ge 2$, we can explicitly expand the rightmost two `4`s to obtain:
-- \[
-- 0^\infty\ 1\ 4^{a-2}\ 4\ 4\ {<}\text{A}\ 3^b\ 1\ 0^\infty
-- \]
--
-- We apply the machine transitions and shift rules step by step:
-- \begin{align*}
-- 0^\infty\ 1\ 4^{a-2}\ 4\ 4\ {<}\text{A}\ 3^b\ 1\ 0^\infty
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 4\ 1\ \text{A}{>}\ 3^b\ 1\ 0^\infty & (\texttt{A4} \to
-- \texttt{1RA}) \\
-- &\xrightarrow{b} 0^\infty\ 1\ 4^{a-2}\ 4\ 1^{b+1}\ \text{A}{>}\ 1\ 0^\infty & (\text{Shift Rule
-- 1}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 4\ 1^{b+1}\ {<}\text{A}\ 3\ 0^\infty & (\texttt{A1} \to
-- \texttt{3LA}) \\
-- &\xrightarrow{b+1} 0^\infty\ 1\ 4^{a-2}\ 4\ {<}\text{A}\ 3^{b+2}\ 0^\infty & (\text{Shift Rule
-- 2}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 1\ \text{A}{>}\ 3^{b+2}\ 0^\infty & (\texttt{A4} \to
-- \texttt{1RA}) \\
-- &\xrightarrow{b+2} 0^\infty\ 1\ 4^{a-2}\ 1^{b+3}\ \text{A}{>}\ 0^\infty & (\text{Shift Rule 1})
-- \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 1^{b+4}\ \text{B}{>}\ 0^\infty & (\texttt{A0} \to
-- \texttt{1RB}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 1^{b+4}\ {<}\text{B}\ 2\ 0^\infty & (\texttt{B0} \to
-- \texttt{2LB}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 1^{b+3}\ 2\ \text{A}{>}\ 2\ 0^\infty & (\texttt{B1} \to
-- \texttt{2RA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 1^{b+3}\ 2\ {<}\text{A}\ 1\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{1} 0^\infty\ 1\ 4^{a-2}\ 1^{b+3}\ {<}\text{A}\ 1^2\ 0^\infty & (\texttt{A2} \to
-- \texttt{1LA}) \\
-- &\xrightarrow{b+3} 0^\infty\ 1\ 4^{a-2}\ {<}\text{A}\ 3^{b+3}\ 1^2\ 0^\infty & (\text{Shift Rule
-- 2})
-- \end{align*}


/--
Shift Rule 1 (Step):
When the machine is at state A, reading 3, it writes 1, moves right, and stays in state A.
-/
private theorem shift_rule_1_step (l r : ListBlank (Fin 5)) :
  (l {{A}}> (ListBlank.cons 3 r)) [target_tm]⊢* ((ListBlank.cons 1 l) {{A}}> r) := by
  -- We just apply the execution steps directly.
  execute

/--
Appending $1^{s+1}$ to a left tape is the same as appending $1^s$ and then a single 1.
-/
private theorem shift_rule_1_append_eq (s : Nat) (l : ListBlank (Fin 5)) :
  (([1] : List (Fin 5)) ^ (s + 1) +> l) = (([1] : List (Fin 5)) ^ s +> ListBlank.cons 1 l) := by
  -- We expand the powers of 1 and use the associativity and commutativity of appending.
  change (([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ s) +> l = _
  rw [← listblank_append_append]
  have h_comm : ([1] : List (Fin 5)) ^ s ++ [1] = [1] ++ ([1] : List (Fin 5)) ^ s := by
    change ([1] : List (Fin 5)) ^ s ++ ([1] : List (Fin 5)) ^ 1 =
        ([1] : List (Fin 5)) ^ 1 ++ ([1] : List (Fin 5)) ^ s
    rw [list_pow_add_comm]
  rw [listblank_append_comm_of_comm _ _ _ h_comm]
  rfl

/--
Appending $3^{s+1}$ to a right tape is the same as prepending a single 3 to the tape with $3^s$
    appended.
-/
private theorem shift_rule_1_append_3_eq (s : Nat) (r : ListBlank (Fin 5)) :
  (([3] : List (Fin 5)) ^ (s + 1) +> r) = ListBlank.cons 3 (([3] : List (Fin 5)) ^ s +> r) := by
  -- We expand the powers of 3 and use associativity.
  change (([3] : List (Fin 5)) ++ ([3] : List (Fin 5)) ^ s) +> r = _
  rw [← listblank_append_append]
  rfl

/--
Shift Rule 1: $\text{A}{>}\ 3^s \xrightarrow{s} 1^s\ \text{A}{>}$.
The machine reads a sequence of $s$ 3s, converting them to 1s, and moving right.
-/
private theorem shift_rule_1 (s : Nat) (l r : ListBlank (Fin 5)) :
  (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ s +> l) {{A}}> r) := by
  -- We proceed by induction on $s$. The base case is trivial.
  -- For the inductive step, we apply `shift_rule_1_step` once, and then use the inductive
  -- hypothesis.
  induction s generalizing l with
  | zero =>
    exists 0
  | succ s ih =>
    rw [shift_rule_1_append_3_eq s r]
    have h1 := shift_rule_1_step l (([3] : List (Fin 5)) ^ s +> r)
    have h2 := ih (ListBlank.cons 1 l)
    have h3 := stepStar_trans h1 h2
    rw [shift_rule_1_append_eq s l]
    exact h3

/--
Shift Rule 2 (Step):
When the machine is at state A, facing left and reading 1, it writes 3, moves left,
    and stays in state A.
-/
private theorem shift_rule_2_step (l r : ListBlank (Fin 5)) :
  ((ListBlank.cons 1 l) <{{A}} r) [target_tm]⊢* (l <{{A}} (ListBlank.cons 3 r)) := by
  -- We apply the execution step directly.
  execute

/--
Appending $1^{s+1}$ to a left tape is the same as prepending a single 1 to the tape with $1^s$
    appended.
-/
private theorem shift_rule_2_append_1_eq (s : Nat) (l : ListBlank (Fin 5)) :
  (([1] : List (Fin 5)) ^ (s + 1) +> l) = ListBlank.cons 1 (([1] : List (Fin 5)) ^ s +> l) := by
  -- We expand the powers of 1 and use associativity.
  change (([1] : List (Fin 5)) ++ ([1] : List (Fin 5)) ^ s) +> l = _
  rw [← listblank_append_append]
  rfl

/--
Appending $3^{s+1}$ to a right tape is the same as appending $3^s$ and then a single 3.
-/
private theorem shift_rule_2_append_3_eq (s : Nat) (r : ListBlank (Fin 5)) :
  (([3] : List (Fin 5)) ^ (s + 1) +> r) = (([3] : List (Fin 5)) ^ s +> ListBlank.cons 3 r) := by
  -- We expand the powers of 3 and use associativity and commutativity.
  change (([3] : List (Fin 5)) ++ ([3] : List (Fin 5)) ^ s) +> r = _
  rw [← listblank_append_append]
  have h_comm : ([3] : List (Fin 5)) ^ s ++ [3] = [3] ++ ([3] : List (Fin 5)) ^ s := by
    change ([3] : List (Fin 5)) ^ s ++ ([3] : List (Fin 5)) ^ 1 =
        ([3] : List (Fin 5)) ^ 1 ++ ([3] : List (Fin 5)) ^ s
    rw [list_pow_add_comm]
  rw [listblank_append_comm_of_comm _ _ _ h_comm]
  rfl

/--
Shift Rule 2: $1^s\ {<}\text{A} \xrightarrow{s} {<}\text{A}\ 3^s$.
The machine facing left reads a sequence of $s$ 1s, converting them to 3s, and moving left.
-/
private theorem shift_rule_2 (s : Nat) (l r : ListBlank (Fin 5)) :
  ((([1] : List (Fin 5)) ^ s +> l) <{{A}} r) [target_tm]⊢*
      (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  -- We proceed by induction on $s$. The base case is trivial.
  -- For the inductive step, we apply `shift_rule_2_step` once, and then use the inductive
  -- hypothesis.
  induction s generalizing r with
  | zero =>
    exists 0
  | succ s ih =>
    rw [shift_rule_2_append_1_eq s l]
    have h1 := shift_rule_2_step (([1] : List (Fin 5)) ^ s +> l) r
    have h2 := ih (ListBlank.cons 3 r)
    have h3 := stepStar_trans h1 h2
    rw [shift_rule_2_append_3_eq s r]
    exact h3

/--
Step 1 for Rule 7: $4\ 4\ {<}\text{A} \xrightarrow{1} 4\ 1\ \text{A}{>}$.
-/
private theorem rule_7_step_1 (l r : ListBlank (Fin 5)) :
  ((ListBlank.cons 4 (ListBlank.cons 4 l)) <{{A}} r) [target_tm]⊢*
      ((ListBlank.cons 1 (ListBlank.cons 4 l)) {{A}}> r) := by
  -- We just apply the execution steps directly.
  execute

/--
Step 3 for Rule 7: $\text{A}{>}\ 1 \xrightarrow{1} {<}\text{A}\ 3$.
-/
private theorem rule_7_step_3 (l r : ListBlank (Fin 5)) :
  (l {{A}}> (ListBlank.cons 1 r)) [target_tm]⊢* (l <{{A}} (ListBlank.cons 3 r)) := by
  -- We just apply the execution steps directly.
  execute

/--
Step 5 for Rule 7: $4\ {<}\text{A} \xrightarrow{1} 1\ \text{A}{>}$.
-/
private theorem rule_7_step_5 (l r : ListBlank (Fin 5)) :
  ((ListBlank.cons 4 l) <{{A}} r) [target_tm]⊢* ((ListBlank.cons 1 l) {{A}}> r) := by
  -- We just apply the execution steps directly.
  execute

/--
Steps 7 to 11 for Rule 7: $\text{A}{>}\ 0 \xrightarrow{5} {<}\text{A}\ 1^2\ 0$.
-/
private theorem rule_7_steps_7_to_11 (l : ListBlank (Fin 5)) :
  (l {{A}}> default) [target_tm]⊢* (l <{{A}} (ListBlank.cons 1 (ListBlank.cons 1 default))) := by
  -- We just apply the execution steps directly.
  execute

/--
Appending $1^b$ to a list starting with 1 gives a list starting with $1^{b+1}$.
-/
private theorem rule_7_append_1_b (b : Nat) (l : ListBlank (Fin 5)) :
  (([1] : List (Fin 5)) ^ b +> ListBlank.cons 1 l) = (([1] : List (Fin 5)) ^ (b+1) +> l) := by
  -- We apply the generalized append equality lemma.
  exact (shift_rule_1_append_eq b l).symm

/--
Appending $3^b$ to a list starting with 3 gives a list starting with $3^{b+1}$.
-/
private theorem rule_7_append_3_b (b : Nat) (r : ListBlank (Fin 5)) :
  (([3] : List (Fin 5)) ^ b +> ListBlank.cons 3 r) = (([3] : List (Fin 5)) ^ (b+1) +> r) := by
  -- We apply the generalized append equality lemma.
  exact (shift_rule_2_append_3_eq b r).symm

/--
Rule 7: $A(a, b, 1) \rightarrow A(a - 2, b + 3, 2)$ if $a > 2$.
The machine processes the tape by shifting through $3$s and $1$s,
    expanding the homogeneous sections.
-/
private theorem rule_7 (a b : Nat) :
  (Config_A (a + 2) b 1) [target_tm]⊢* (Config_A a (b + 3) 2) := by
  -- We explicitly expand the configurations to match the steps of the machine.
  -- First, we expand the `a + 2` part of `Config_A` to extract the two 4s.
  -- Then, we apply `rule_7_step_1` to process the first 4.
  -- We use `shift_rule_1` to shift through the `3^b`.
  -- We rewrite the tape and apply `rule_7_step_3`.
  -- We apply `shift_rule_2` to shift through the `1^{b+1}`.
  -- We apply `rule_7_step_5` to process the second 4.
  -- We apply `shift_rule_1` to shift through the `3^{b+2}`.
  -- We rewrite the tape and apply `rule_7_steps_7_to_11` for the end condition.
  -- Finally, we apply `shift_rule_2` to shift back through the `1^{b+3}` to reach the target
  -- configuration.
  change (((default << (1:Fin 5) <+
      ([4] : List (Fin 5)) ^ a) << (4:Fin 5) << (4:Fin 5)) <{{A}} (([3] : List (Fin 5)) ^ b +>
      ([1] : List (Fin 5)) ^ 1 +> default)) [target_tm]⊢* _
  change _ [target_tm]⊢*
      (((default << (1:Fin 5) <+ ([4] : List (Fin 5)) ^ a)) <{{A}} (([3] : List (Fin 5)) ^ (b+3) +>
      ([1] : List (Fin 5)) ^ 2 +> default))
  let l_orig := default << (1:Fin 5) <+ ([4] : List (Fin 5)) ^ a
  have h1 := rule_7_step_1 l_orig (([3] : List (Fin 5)) ^ b +> ([1] : List (Fin 5)) ^ 1 +> default)
  have h2 :=
      shift_rule_1 b (ListBlank.cons 1 (ListBlank.cons 4 l_orig)) (([1] : List (Fin 5)) ^ 1 +>
      default)
  have h_12 := stepStar_trans h1 h2
  change _ [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ b +>
      ListBlank.cons 1 (ListBlank.cons 4 l_orig)) {{A}}> (([1] : List (Fin 5)) ^ 1 +>
      default)) at h_12
  rw [rule_7_append_1_b b (ListBlank.cons 4 l_orig)] at h_12
  change _ [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ (b+1) +>
      ListBlank.cons 4 l_orig) {{A}}> (ListBlank.cons 1 default)) at h_12
  have h3 := rule_7_step_3 (([1] : List (Fin 5)) ^ (b+1) +> ListBlank.cons 4 l_orig) default
  have h_123 := stepStar_trans h_12 h3
  have h4 := shift_rule_2 (b+1) (ListBlank.cons 4 l_orig) (ListBlank.cons 3 default)
  have h_1234 := stepStar_trans h_123 h4
  change _ [target_tm]⊢*
      ((ListBlank.cons 4 l_orig) <{{A}} (([3] : List (Fin 5)) ^ (b+1) +>
      ListBlank.cons 3 default)) at h_1234
  rw [rule_7_append_3_b (b+1) default] at h_1234
  have h5 := rule_7_step_5 l_orig (([3] : List (Fin 5)) ^ (b+2) +> default)
  have h_12345 := stepStar_trans h_1234 h5
  have h6 := shift_rule_1 (b+2) (ListBlank.cons 1 l_orig) default
  have h_123456 := stepStar_trans h_12345 h6
  change _ [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ (b+2) +> ListBlank.cons 1 l_orig) {{A}}> default) at h_123456
  rw [rule_7_append_1_b (b+2) l_orig] at h_123456
  have h7 := rule_7_steps_7_to_11 (([1] : List (Fin 5)) ^ (b+3) +> l_orig)
  have h_1234567 := stepStar_trans h_123456 h7
  change _ [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ (b+3) +>
      l_orig) <{{A}} (ListBlank.cons 1 (ListBlank.cons 1 default))) at h_1234567
  change _ [target_tm]⊢*
      ((([1] : List (Fin 5)) ^ (b+3) +> l_orig) <{{A}} (([1] : List (Fin 5)) ^ 2 +>
      default)) at h_1234567
  have h8 := shift_rule_2 (b+3) l_orig (([1] : List (Fin 5)) ^ 2 +> default)
  have h_12345678 := stepStar_trans h_1234567 h8
  exact h_12345678

end R7

namespace RClosure

private theorem two_pow_gt : ∀ (x : ℕ), 2 ≤ x → x + 2 ≤ 2 ^ x
  | 0, h => by contradiction
  | 1, h => by contradiction
  | 2, _ => by decide
  | x + 3, _ => by
    have ih := two_pow_gt (x + 2) (by omega)
    have : 2 ^ (x + 3) = 2 ^ (x + 2) * 2 := by rw [Nat.pow_succ]
    omega

private theorem two_pow_ge_k_plus_6 : ∀ k, 4 ≤ k → k + 6 ≤ 2 ^ k
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := two_pow_ge_k_plus_6 (k + 4) (by omega)
    have : 2 ^ (k + 5) = 2 ^ (k + 4) * 2 := by rw [Nat.pow_succ]
    omega

private theorem two_mul_b_ge_S_val (b k : ℕ) (hk : is_smallest_k b k) : sVal k ≤ 2 * b := by
  rcases hk with ⟨hk3, _, h_min⟩
  rcases eq_or_lt_of_le hk3 with rfl | hk_gt_3
  · dsimp [sVal]
    omega
  · have h_prev := h_min (k - 1) (by omega) (by omega)
    dsimp [bVal] at h_prev
    have h_pow := two_pow_ge_k_plus_6 k (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at h_prev
    dsimp [sVal]
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    omega

private theorem k_plus_7_le_two_pow (k : ℕ) (hk : 3 ≤ k) : k + 7 ≤ 2 ^ (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · decide
  · have := two_pow_ge_k_plus_6 k hk
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    omega

private theorem two_k_plus_10_le_two_pow (k : ℕ) (hk : 3 ≤ k) : 2 * k + 10 ≤ 2 ^ (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · decide
  · have := two_pow_ge_k_plus_6 k hk
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    omega

end RClosure


private theorem pow_head_inj (s : Fin 5) (hs : s ≠ 1) (a a' : Nat) (l l' : ListBlank (Fin 5))
    (hl : l.head = 1) (hl' : l'.head = 1)
    (h : ([s] : List (Fin 5)) ^ a +> l = ([s] : List (Fin 5)) ^ a' +> l') :
    a = a' ∧ l = l' := by
  induction a generalizing a' with
  | zero =>
    cases a' with
    | zero => exact ⟨rfl, h⟩
    | succ a' =>
      have h_head := congrArg ListBlank.head h
      change l.head = (s >> (([s] : List (Fin 5)) ^ a' +> l')).head at h_head
      simp only [Turing.ListBlank.head_cons] at h_head
      rw [hl] at h_head
      exact False.elim (hs h_head.symm)
  | succ a ih =>
    cases a' with
    | zero =>
      have h_head := congrArg ListBlank.head h
      change (s >> (([s] : List (Fin 5)) ^ a +> l)).head = l'.head at h_head
      simp only [Turing.ListBlank.head_cons] at h_head
      rw [hl'] at h_head
      exact False.elim (hs h_head)
    | succ a' =>
      have h_tail := congrArg ListBlank.tail h
      change (s >> (([s] : List (Fin 5)) ^ a +> l)).tail = (s >> (([s] : List (Fin 5)) ^ a' +>
          l')).tail at h_tail
      simp only [Turing.ListBlank.tail_cons] at h_tail
      obtain ⟨ha, hl_eq⟩ := ih a' h_tail
      exact ⟨congrArg Nat.succ ha, hl_eq⟩

private theorem Config_A_inj {x b c x' b' c' : Nat} (hc : c = 1 ∨ c = 2) (hc' : c' = 1 ∨ c' = 2)
    (h : Config_A (x + 1) b c = Config_A (x' + 1) b' c') : x + 1 = x' + 1 ∧ b = b' ∧ c = c' := by
  let l0 : ListBlank (Fin 5) := (1 : Fin 5) >> default
  have h_left : ([4] : List (Fin 5)) ^ x +> l0 = ([4] : List (Fin 5)) ^ x' +> l0 := by
    have hl := congrArg (fun cfg => cfg.tape.left) h
    change ((4 : Fin 5) >> (([4] : List (Fin 5)) ^ x +>
        l0)).tail = ((4 : Fin 5) >> (([4] : List (Fin 5)) ^ x' +> l0)).tail at hl
    simp only [Turing.ListBlank.tail_cons] at hl
    exact hl
  have hx := (pow_head_inj 4 (by decide) x x' l0 l0 rfl rfl h_left).1
  have h_right : ([3] : List (Fin 5)) ^ b +> (([1] : List (Fin 5)) ^ c +> default) =
                 ([3] : List (Fin 5)) ^ b' +> (([1] : List (Fin 5)) ^ c' +> default) :=
    congrArg (fun cfg => cfg.tape.right) h
  have hc_head : (([1] : List (Fin 5)) ^ c +> default).head = 1 := by
    rcases hc with rfl | rfl <;> rfl
  have hc'_head : (([1] : List (Fin 5)) ^ c' +> default).head = 1 := by
    rcases hc' with rfl | rfl <;> rfl
  obtain ⟨hb, hc_eq⟩ := pow_head_inj 3 (by decide) b b' _ _ hc_head hc'_head h_right
  have hc_val : c = c' := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · rfl
    · have h_th := congrArg (fun l => l.tail.head) hc_eq
      change ((1 : Fin 5) >> default).tail.head =
          ((1 : Fin 5) >> (1 : Fin 5) >> default).tail.head at h_th
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h_th
      have h0 : (default : ListBlank (Fin 5)).head = 0 := rfl
      rw [h0] at h_th
      nomatch h_th
    · have h_th := congrArg (fun l => l.tail.head) hc_eq
      change ((1 : Fin 5) >> (1 : Fin 5) >> default).tail.head =
          ((1 : Fin 5) >> default).tail.head at h_th
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h_th
      have h0 : (default : ListBlank (Fin 5)).head = 0 := rfl
      rw [h0] at h_th
      nomatch h_th
    · rfl
  exact ⟨congrArg (· + 1) hx, hb, hc_val⟩


private theorem eval_Config_A1 (x b : ℕ) :
    encode (.A1 x b) = Config_A (x + 1) b 1 := by
  simp only [encode, Config_A, list_pow_succ, list_pow_zero,
    List.singleton_append, ListBlank.append_cons, ListBlank.append_nil,
    ListBlank.head_cons, ListBlank.tail_cons]

private theorem eval_Config_A2 (x b : ℕ) :
    encode (.A2 x b) = Config_A (x + 1) b 2 := by
  simp only [encode, Config_A, list_pow_succ, list_pow_zero,
    List.singleton_append, ListBlank.append_cons, ListBlank.append_nil,
    ListBlank.head_cons, ListBlank.tail_cons]

private theorem findK_zero (b k : ℕ) : findK b 0 k = k :=
  rfl

private theorem findK_succ (b rem k : ℕ) :
    findK b (rem + 1) k = if b ≤ bVal k then k else findK b rem (k + 1) :=
  rfl

private theorem findK_is_smallest_aux (b rem k₀ : ℕ) (hk₀ : 3 ≤ k₀)
    (hb : b ≤ bVal (k₀ + rem))
    (hmin : ∀ j, 3 ≤ j → j < k₀ → bVal j < b) :
    is_smallest_k b (findK b rem k₀) := by
  induction rem generalizing k₀ with
  | zero =>
    rw [findK_zero]
    exact ⟨hk₀, hb, hmin⟩
  | succ rem ih =>
    rw [findK_succ]
    by_cases hle : b ≤ bVal k₀
    · simp only [hle, ↓reduceIte]
      exact ⟨hk₀, hle, hmin⟩
    · simp only [hle, ↓reduceIte]
      refine ih (k₀ + 1) (by omega) ?_ ?_
      · have heq : k₀ + 1 + rem = k₀ + (rem + 1) := by omega
        rw [heq]
        exact hb
      · intro j hj3 hjlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjlt) with hlt | rfl
        · exact hmin j hj3 hlt
        · omega

private theorem findK_is_smallest (b : ℕ) :
    is_smallest_k b (findK b b 3) := by
  refine findK_is_smallest_aux b b 3 (by omega) ?_ (fun _ _ h => by omega)
  dsimp [bVal]
  have hpow2 : b + 3 + 2 ≤ 2 ^ (b + 3) := RClosure.two_pow_gt (b + 3) (by omega)
  have hsucc : 2 ^ (3 + b + 1) = 2 ^ (b + 3) * 2 := by
    have heq : 3 + b + 1 = b + 3 + 1 := by omega
    rw [heq, Nat.pow_succ]
  omega

private theorem init_reaches_start :
    (init ([] : List (Fin 5))) [target]⊢* encode start := by
  rw [target_eq_table]
  unfold init encode start
  execute

private theorem step_state_plus (s : State) :
    match next s with
    | some s' => (encode s) [target]⊢⁺ (encode s')
    | none =>
        ∃ cfg', ((encode s) [target]⊢⁺ cfg') ∧ (step target cfg').isNone := by
  rw [target_eq_table]
  cases s with
  | A1 x b =>
    rw [eval_Config_A1]
    dsimp only [next]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte]
      set k := findK b b 3
      have hk : is_smallest_k b k := findK_is_smallest b
      have hk1 : k + 7 ≤ 2 ^ (k + 1) := RClosure.k_plus_7_le_two_pow k hk.1
      have hk2 : 2 * k + 10 ≤ 2 ^ (k + 1) := RClosure.two_k_plus_10_le_two_pow k hk.1
      have hSk_le : sVal k ≤ 2 * b := RClosure.two_mul_b_ge_S_val b k hk
      by_cases hSk_eq : 2 * b = sVal k
      · simp only [hSk_eq, ↓reduceIte]
        have hlt : b < bVal k := by
          dsimp [bVal, sVal] at *; omega
        obtain ⟨n, c', hn_step, hn_halt⟩ := R5.rule_5 b k hk hlt hSk_eq
        cases n with
        | zero =>
          have heq : Config_A 1 b 1 = c' := Option.some.inj hn_step
          subst heq
          have hf : (step target_tm (Config_A 1 b 1)).isNone = false := by
            simp [Config_A, target_tm, A, step, ListBlank.head_cons]
          rw [hf] at hn_halt
          cases hn_halt
        | succ m =>
          exact ⟨c', ⟨m + 1, Nat.succ_pos m, hn_step⟩, hn_halt⟩
      · simp only [hSk_eq, ↓reduceIte]
        have hSk_lt : sVal k < 2 * b := by
          dsimp [sVal] at *; omega
        by_cases hb_eq : b = bVal k
        · simp only [hb_eq, ↓reduceIte]
          rw [eval_Config_A2]
          have h_r3 := R3.rule_3 b k hk hb_eq
          have h_sub : (2 * b - sVal k - 1) + 1 = 2 * b - sVal k := by
            dsimp [sVal] at *; omega
          rw [← hb_eq, h_sub]
          refine ReachesPlus.of_star_ne h_r3 (fun heq => ?_)
          rw [← h_sub] at heq
          have hinj := Config_A_inj (Or.inl rfl) (Or.inr rfl) heq
          omega
        · simp only [hb_eq, ↓reduceIte]
          rw [eval_Config_A1]
          have hb_lt : b < bVal k := by
            have := hk.2.1; dsimp [bVal] at *; omega
          have h_r4 := R4.rule_4 b k hk hb_lt hSk_lt
          have h_sub : (bVal k - b - 1) + 1 = bVal k - b := by
            dsimp [bVal] at *; omega
          rw [h_sub]
          refine ReachesPlus.of_star_ne h_r4 (fun heq => ?_)
          rw [← h_sub] at heq
          obtain ⟨ha, hb_eq', _⟩ := Config_A_inj (Or.inl rfl) (Or.inl rfl) heq
          have hk3 : 3 ≤ k := hk.1
          dsimp [bVal, sVal] at *
          omega
    · simp only [hx0, ↓reduceIte]
      by_cases hx1 : x = 1
      · subst hx1
        simp only [↓reduceIte]
        rw [eval_Config_A2]
        have h_r6 := R6.rule_6 b
        refine ReachesPlus.of_star_ne h_r6 (fun heq => ?_)
        have hinj := Config_A_inj (Or.inl rfl) (Or.inr rfl) heq
        omega
      · simp only [hx1, ↓reduceIte]
        rw [eval_Config_A2]
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 2 := ⟨x - 2, by omega⟩
        have h_eq : x' + 2 - 2 + 1 = x' + 1 := by omega
        rw [h_eq]
        have h_r7 := R7.rule_7 (x' + 1) b
        refine ReachesPlus.of_star_ne h_r7 (fun heq => ?_)
        have hinj := Config_A_inj (Or.inl rfl) (Or.inr rfl) heq
        omega
  | A2 x b =>
    rw [eval_Config_A2]
    dsimp only [next]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte]
      rw [eval_Config_A2]
      have h_r1 := R1.rule_1 b
      refine ReachesPlus.of_star_ne h_r1 (fun heq => ?_)
      have hinj := Config_A_inj (Or.inr rfl) (Or.inr rfl) heq
      omega
    · simp only [hx0, ↓reduceIte]
      rw [eval_Config_A1]
      obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      have h_eq : x' + 1 - 1 + 1 = x' + 1 := by omega
      rw [h_eq]
      have h_r2 := R2.rule_2 (x' + 1) b
      refine ReachesPlus.of_star_ne h_r2 (fun heq => ?_)
      have hinj := Config_A_inj (Or.inr rfl) (Or.inl rfl) heq
      omega

/-- `next` is a valid Collatz-like acceleration of `target`. -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by
  refine IsValidAcceleration.of_step init_reaches_start (fun s => ?_)
  have hs := step_state_plus s
  rcases hnext : next s with _ | s'
  · rw [hnext] at hs
    obtain ⟨cfg', hplus, hnone⟩ := hs
    exact ⟨cfg', hplus.to_star, hnone⟩
  · rw [hnext] at hs
    exact hs

/-- `target` halts iff the accelerated transition function `next` halts from `start`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

/-! ## Level A: Closed `TapePatternSet` (`HasCollatzReduction`, `IsCryptid`) -/

/-- Tape pattern for $A(x + 1, b, 1)$. -/
def pat_A1 : TapePattern (Fin 5) (Fin 2) :=
  { left := .rep [4] 0 (.sym 1 .default)
    head := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 .default)) }

/-- Tape pattern for $A(x + 1, b, 2)$. -/
def pat_A2 : TapePattern (Fin 5) (Fin 2) :=
  { left := .rep [4] 0 (.sym 1 .default)
    head := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 (.sym 1 .default))) }

/-- Full `TapePatternSet` for `1RB3LA1LA1RA1RA_2LB2RA---4RB1LB`. -/
def ps : TapePatternSet (Fin 5) (Fin 2) :=
  [(pat_A1, .true), (pat_A2, .true)]

private theorem eval_pat_A1 (vars : ℕ → ℕ) :
    evalTapePattern pat_A1 vars = encode (.A1 (vars 0) (vars 1)) := by
  simp only [evalTapePattern, evalTapeExpr, pat_A1, encode,
    ListBlank.head_cons, ListBlank.tail_cons]

private theorem eval_pat_A2 (vars : ℕ → ℕ) :
    evalTapePattern pat_A2 vars = encode (.A2 (vars 0) (vars 1)) := by
  simp only [evalTapePattern, evalTapeExpr, pat_A2, encode,
    ListBlank.head_cons, ListBlank.tail_cons]

private theorem mem_encode (s : State) : IsInPatternSet ps (encode s) := by
  cases s with
  | A1 x b =>
    let vars : ℕ → ℕ := fun i => match i with | 0 => x | 1 => b | _ => 0
    exact ⟨(pat_A1, .true), List.Mem.head _, vars, (eval_pat_A1 vars).symm, trivial⟩
  | A2 x b =>
    let vars : ℕ → ℕ := fun i => match i with | 0 => x | 1 => b | _ => 0
    exact ⟨(pat_A2, .true), List.Mem.tail _ (List.Mem.head _), vars,
      (eval_pat_A2 vars).symm, trivial⟩

private theorem encode_of_mem (cfg : Cfg (Fin 5) (Fin 2))
    (h : IsInPatternSet ps cfg) : ∃ s : State, cfg = encode s := by
  rcases h with ⟨entry, hentry, vars, rfl, _⟩
  rcases List.mem_cons.mp hentry with rfl | hentry'
  · exact ⟨.A1 (vars 0) (vars 1), eval_pat_A1 vars⟩
  · rcases List.mem_singleton.mp hentry' with rfl
    exact ⟨.A2 (vars 0) (vars 1), eval_pat_A2 vars⟩

/-- `ps` is a closed pattern set for `target`. -/
theorem is_closed_pattern_set : IsClosedPatternSet target ps := by
  refine is_valid_acceleration.isClosedPatternSet mem_encode encode_of_mem (fun s hnext => ?_)
  have hs := step_state_plus s
  rw [hnext] at hs
  exact hs

/-- `target` has a Collatz-like reduction via `ps`. -/
theorem has_collatz_reduction : HasCollatzReduction target :=
  ⟨ps, is_closed_pattern_set⟩

/-- `target` admits a compact closed `TapePatternSet` cryptid certificate (`ps.length ≤ 16`). -/
theorem is_cryptid : IsCryptid target :=
  ⟨ps, by decide, is_closed_pattern_set⟩

end BusyBeaver.M_1RB3LA1LA1RA1RA_2LB2RAHHH4RB1LB
