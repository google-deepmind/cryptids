/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart0

/-!
# Shard 4 (`SolutionPart4`) — 39-State DFA Guard Preservation & Cantor Nowhere-Density
for `797:#794 / 608:#605` (`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`).

Owned by `w4-m794-sweep-b`. Strict `SolutionPart0` star contract:
- Lifts `guardSpec`'s 39-state bottom-up `.leftSide` DFA (`ndDfaStates = 38 ≤ 47`) and
  `tagBitAtR`/`rTrie_*` seed classifier onto raw `ListBlank (Fin 2)` tapes via a 109-node
  deduplicated DAG prefix trie (`evalTrieBlank`).
- Proves raw 1-step TM invariance (`step_preserves_dirInv`, all 22 transitions by `rfl`),
  multi-step preservation (`evalOneSidedDfa_of_multiStep`, `evalOneSidedValid_of_step`),
  and true Cantor nowhere-density (`left_truly_nowhere_dense` via `NoFactor [1,1,1,1,1,1]`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD

private abbrev SState := GuardedStackState StackMode TokL TokR
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encGuardedHalf specL L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encGuardedHalf specR R

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

private theorem allPow2_iff : ∀ (d lo : ℕ) (p : ℕ → Bool),
    allPow2 d lo p = true ↔ ∀ i, lo ≤ i → i < lo + 2 ^ d → p i = true
  | 0, lo, p => by
    simp only [allPow2, Nat.pow_zero]
    constructor
    · intro h i h1 h2; have : i = lo := by omega
      subst this; exact h
    · intro h; exact h lo (Nat.le_refl lo) (by omega)
  | d + 1, lo, p => by
    simp only [allPow2, Bool.and_eq_true, allPow2_iff d lo p, allPow2_iff d (lo + 2 ^ d) p]
    constructor
    · rintro ⟨h1, h2⟩ i hlo hhi
      by_cases hmid : i < lo + 2 ^ d
      · exact h1 i hlo hmid
      · have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        exact h2 i (by omega) (by omega)
    · intro h
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      exact ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

private def allLt (d n : ℕ) (p : ℕ → Bool) : Bool :=
  allPow2 d 0 (fun i => !(Nat.blt i n) || p i)

private theorem allLt_iff (d n : ℕ) (hn : n ≤ 2 ^ d) (p : ℕ → Bool) :
    allLt d n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allLt; rw [allPow2_iff]
  constructor
  · intro h i hi
    have h1 := h i (Nat.zero_le i) (by omega)
    simp only [Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or] at h1; exact h1
  · intro h i _ _
    by_cases hi : i < n
    · simp only [Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or]; exact h i hi
    · have hb : Nat.blt i n = false := by
        cases h0 : Nat.blt i n with | false => rfl | true => rw [Nat.blt_eq] at h0; omega
      simp only [hb, Bool.not_false, Bool.true_or]

private theorem blt_false_of_le {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with | false => rfl | true => rw [Nat.blt_eq] at hb; omega

private theorem boolEq_eq_true_iff (a b : Bool) : (if a then b else !b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem lb_append_nil (t : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> t = t := rfl
private theorem lb_append_cons (a : Fin 2) (u : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a :: u) +> t = a >> (u +> t) := rfl
private theorem default_head_eq : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_eq : (default : ListBlank (Fin 2)).tail = default := by
  have h := congrArg ListBlank.tail zero_cons_default_lb
  simpa [ListBlank.tail_cons] using h.symm
private theorem default_nth_zero (i : ℕ) : (default : ListBlank (Fin 2)).nth i = 0 := by
  induction i with | zero => rfl | succ _ ih => rw [ListBlank.nth_succ, default_tail_eq]; exact ih

-- Section A: 39-State Bottom-Up Left DFA & `ListBlank` Lifting
private def stepLWord : TokL → ℕ → ℕ
  | .L0, s => stepL0Nat s | .L1, s => stepL1Nat s | .L01, s => stepL01Nat s

private def stepLNat (s : ℕ) (b : Fin 2) : ℕ :=
  match b with | 0 => stepL0Nat s | 1 => stepL1Nat s

private def stepLNatNat (s b : ℕ) : ℕ :=
  match b with | 0 => stepL0Nat s | _ => stepL1Nat s

private theorem stepLNatNat_eq (s : ℕ) (b : Fin 2) : stepLNatNat s b.val = stepLNat s b := by
  match b with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem stepL0_lt {s : ℕ} (hs : s < 39) : stepL0Nat s < 39 := stepL0Nat_lt ⟨s, hs⟩
private theorem stepL1_lt {s : ℕ} (hs : s < 39) : stepL1Nat s < 39 := stepL1Nat_lt ⟨s, hs⟩
private theorem stepLNat_lt {s : ℕ} (hs : s < 39) (b : Fin 2) : stepLNat s b < 39 := by
  match b with | ⟨0, _⟩ => exact stepL0_lt hs | ⟨1, _⟩ => exact stepL1_lt hs
private theorem stepLWord_lt (t : TokL) {s : ℕ} (hs : s < 39) : stepLWord t s < 39 := by
  cases t with
  | L0 => exact stepL0_lt hs | L1 => exact stepL1_lt hs | L01 => exact stepL0_lt (stepL1_lt hs)
private theorem iterNat_stepLWord_lt (t : TokL) (k : ℕ) {s : ℕ} (hs : s < 39) :
    iterNat (stepLWord t) k s < 39 := by
  induction k with | zero => exact hs | succ _ ih => exact stepLWord_lt t ih
private theorem stepLWord_L0_eq : stepLWord .L0 = stepL0Nat := funext (fun _ => rfl)
private theorem stepLWord_L1_eq : stepLWord .L1 = stepL1Nat := funext (fun _ => rfl)
private theorem stepLWord_L01_eq : stepLWord .L01 = stepL01Nat := funext (fun _ => rfl)

private theorem iterL_L0_idem_chk :
    allLt 6 39 (fun s => Nat.beq (stepL0Nat (iterNat stepL0Nat 3 s)) (iterNat stepL0Nat 3 s)) = true := rfl
private theorem iterL_L01_idem_chk :
    allLt 6 39 (fun s => Nat.beq (stepL01Nat (iterNat stepL01Nat 5 s)) (iterNat stepL01Nat 5 s)) = true := rfl

private theorem iterNat_idem {f : ℕ → ℕ} {p s : ℕ}
    (hf : f (iterNat f p s) = iterNat f p s) : ∀ k : ℕ, iterNat f (p + k) s = iterNat f p s
  | 0 => rfl
  | k + 1 => by
    rw [Nat.add_succ]; change f (iterNat f (p + k) s) = _
    rw [iterNat_idem hf k]; exact hf

private theorem dfaStepLNat_dead : ∀ f, dfaStepLNat 19 f = 19 := by
  rintro ⟨t, ⟨⟨c, hc⟩, e⟩⟩
  cases t <;> cases e <;> (match c, hc with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl)

private theorem dfaStepLNat_lt {q : ℕ} (hq : q < 39) (f : TokL × WordStackCountTag) :
    dfaStepLNat q f < 39 := by
  rcases f with ⟨t, ⟨⟨c, hc⟩, _⟩⟩
  cases t with
  | L0 => simpa [dfaStepLNat, stepLWord_L0_eq] using iterNat_stepLWord_lt .L0 (if Nat.blt c 1 then 2 else 3) hq
  | L01 => simpa [dfaStepLNat, stepLWord_L01_eq] using iterNat_stepLWord_lt .L01 (c + 1) hq
  | L1 =>
    change (if Nat.blt c 4 then iterNat stepL1Nat (c + 1) q else 19) < 39
    by_cases h : Nat.blt c 4 = true
    · rw [if_pos h]; simpa [stepLWord_L1_eq] using iterNat_stepLWord_lt .L1 (c + 1) hq
    · rw [if_neg h]; decide

private def foldBitsL (xs : List (Fin 2)) : ℕ := xs.foldr (fun b s => stepLNat s b) 0
private theorem foldBitsL_rep_zero : ∀ n : ℕ, foldBitsL (List.replicate n (0 : Fin 2)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [foldBitsL, List.replicate_succ, List.foldr_cons]
    change stepL0Nat (foldBitsL (List.replicate n 0)) = 0
    rw [foldBitsL_rep_zero n]; rfl
private theorem foldBitsL_ext (a b : List (Fin 2)) (h : BlankExtends a b) : foldBitsL a = foldBitsL b := by
  rcases h with ⟨n, rfl⟩
  induction a with
  | nil => simp only [List.nil_append]; exact (foldBitsL_rep_zero n).symm
  | cons x _ ih => simp only [foldBitsL, List.cons_append, List.foldr_cons] at ih ⊢; exact congrArg (fun s => stepLNat s x) ih
private def evalBlankL (t : ListBlank (Fin 2)) : ℕ := ListBlank.liftOn t foldBitsL foldBitsL_ext
private theorem evalBlankL_cons (b : Fin 2) (t : ListBlank (Fin 2)) :
    evalBlankL (b >> t) = stepLNat (evalBlankL t) b := by
  refine ListBlank.induction_on t (fun xs => ?_); rw [ListBlank.cons_mk]; rfl
private theorem evalBlankL_lt (t : ListBlank (Fin 2)) : evalBlankL t < 39 := by
  refine ListBlank.induction_on t (fun xs => ?_)
  induction xs with
  | nil => decide
  | cons x _ ih => change stepLNat (foldBitsL _) x < 39; exact stepLNat_lt ih x
private theorem evalBlankL_append_pow_word (t : TokL) (k : ℕ) (u : ListBlank (Fin 2)) :
    evalBlankL ((specL.word t ^ k) +> u) = iterNat (stepLWord t) k (evalBlankL u) := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [list_pow_succ_left, append_assoc_lb]
    cases t <;> simp only [specL, lb_append_cons, lb_append_nil, evalBlankL_cons] at ih ⊢ <;> (rw [ih]; rfl)

private def noBigL1 : List (TokL × ℕ) → Prop
  | [] => True
  | (.L1, d) :: rest => d < 4 ∧ noBigL1 rest
  | _ :: rest => noBigL1 rest

private theorem dfaStepLNat_eq_iter (t : TokL) (d : ℕ) {s : ℕ} (hs : s < 39) (h1 : t = .L1 → d < 4) :
    dfaStepLNat s (t, tagWordStackCount d) =
      iterNat (stepLWord t) (specL.stride t * d + specL.offset t) s := by
  cases t with
  | L0 =>
    have hf : stepL0Nat (iterNat stepL0Nat 3 s) = iterNat stepL0Nat 3 s :=
      Nat.eq_of_beq_eq_true ((allLt_iff 6 39 (by decide) _).mp iterL_L0_idem_chk s hs)
    rw [stepLWord_L0_eq]; change iterNat stepL0Nat (if Nat.blt (min d 4) 1 then 2 else 3) s = iterNat stepL0Nat (1 * d + 2) s
    rw [Nat.one_mul]
    cases d with
    | zero => rfl
    | succ d' =>
      have hblt : Nat.blt (min (d' + 1) 4) 1 = false := blt_false_of_le (by omega)
      rw [hblt, if_neg Bool.false_ne_true]
      have hk : d' + 1 + 2 = 3 + d' := by omega
      rw [hk]; exact (iterNat_idem hf d').symm
  | L1 =>
    have hd : d < 4 := h1 rfl
    have hmin : min d 4 = d := Nat.min_eq_left (by omega)
    have hblt : Nat.blt (min d 4) 4 = true := Nat.blt_eq.mpr (by omega)
    rw [stepLWord_L1_eq]
    change (if Nat.blt (min d 4) 4 then iterNat stepL1Nat (min d 4 + 1) s else 19) = iterNat stepL1Nat (1 * d + 1) s
    rw [hblt, if_pos rfl, hmin, Nat.one_mul]
  | L01 =>
    have hf : stepL01Nat (iterNat stepL01Nat 5 s) = iterNat stepL01Nat 5 s :=
      Nat.eq_of_beq_eq_true ((allLt_iff 6 39 (by decide) _).mp iterL_L01_idem_chk s hs)
    rw [stepLWord_L01_eq]
    change iterNat stepL01Nat (min d 4 + 1) s = iterNat stepL01Nat (1 * d + 1) s
    rw [Nat.one_mul]
    by_cases hd : d ≤ 4
    · rw [Nat.min_eq_left hd]
    · rw [Nat.min_eq_right (by omega : 4 ≤ d)]
      have hk : d + 1 = 5 + (d - 4) := by omega
      rw [hk]; exact (iterNat_idem hf (d - 4)).symm

private theorem dfaL_foldr_val_of_noBigL1 (L : List (TokL × ℕ)) (hL : noBigL1 L) :
    (L.foldr (fun f q => dfaL.step q (f.1, tagWordStackCount f.2)) (0 : Fin 39)).val = evalBlankL (eL L) := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨t, d⟩
    have hrest : noBigL1 rest := by cases t <;> [exact hL; exact hL; exact hL.2]
    have h1 : t = .L1 → d < 4 := by intro ht; subst ht; exact hL.1
    simp only [List.foldr_cons]
    set q := rest.foldr (fun f q => dfaL.step q (f.1, tagWordStackCount f.2)) (0 : Fin 39)
    change (toFin39 (dfaStepLNat q.val (t, tagWordStackCount d))).val = _
    rw [toFin39_val (dfaStepLNat_lt q.isLt _), dfaStepLNat_eq_iter t d q.isLt h1, ih hrest]
    change _ = evalBlankL ((specL.word t ^ (specL.stride t * d + specL.offset t)) +> eL rest)
    rw [evalBlankL_append_pow_word]

private theorem dfaL_foldr_dead_of_not_noBigL1 (L : List (TokL × ℕ)) (hL : ¬ noBigL1 L) :
    (L.foldr (fun f q => dfaL.step q (f.1, tagWordStackCount f.2)) (0 : Fin 39)).val = 19 := by
  induction L with
  | nil => exact (hL trivial).elim
  | cons f rest ih =>
    rcases f with ⟨t, d⟩
    simp only [List.foldr_cons]
    by_cases hr : noBigL1 rest
    · cases t with
      | L0 => exact (hL hr).elim
      | L01 => exact (hL hr).elim
      | L1 =>
        have hnotlt : ¬ (d < 4) := fun hd => hL ⟨hd, hr⟩
        have hblt : Nat.blt (min d 4) 4 = false := blt_false_of_le (by omega)
        change (toFin39 (if Nat.blt (min d 4) 4 then _ else 19)).val = 19
        rw [hblt]; rfl
    · have ih' := ih hr
      change (toFin39 (dfaStepLNat (rest.foldr (fun f q => dfaL.step q (f.1, tagWordStackCount f.2)) (0 : Fin 39)).val
        (t, tagWordStackCount d))).val = 19
      rw [ih', dfaStepLNat_dead]; rfl

private theorem dfa_dead_loop0 : stepL0Nat 19 = 19 := rfl
private theorem dfa_dead_loop1 : stepL1Nat 19 = 19 := rfl
private theorem evalBlankL_dead_append (p : List (Fin 2)) (rest : ListBlank (Fin 2))
    (h : evalBlankL rest = 19) : evalBlankL (p +> rest) = 19 := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    rw [lb_append_cons, evalBlankL_cons, ih]
    match a with | ⟨0, _⟩ => exact dfa_dead_loop0 | ⟨1, _⟩ => exact dfa_dead_loop1
private theorem evalBlankL_dead_cons (f : TokL × ℕ) (rest : List (TokL × ℕ))
    (h : evalBlankL (eL rest) = 19) : evalBlankL (eL (f :: rest)) = 19 := by
  rcases f with ⟨t, d⟩
  change evalBlankL ((specL.word t ^ (specL.stride t * d + specL.offset t)) +> eL rest) = 19
  exact evalBlankL_dead_append _ _ h

private theorem iterL_f1_6_dead_chk :
    allLt 6 39 (fun s => Nat.beq (iterNat stepL1Nat 6 s) 19) = true := rfl
private theorem iterL_f0_2_f1_5_dead_chk :
    allLt 6 39 (fun s => Nat.beq (stepL0Nat (stepL0Nat (iterNat stepL1Nat 5 s))) 19) = true := rfl
private theorem iterL_f01_f1_5_dead_chk :
    allLt 6 39 (fun s => Nat.beq (stepL01Nat (iterNat stepL1Nat 5 s)) 19) = true := rfl

private theorem iter_stepL1_ge6 (m s : ℕ) (hs : s < 39) : iterNat stepL1Nat (m + 6) s = 19 := by
  induction m with
  | zero => exact Nat.eq_of_beq_eq_true ((allLt_iff 6 39 (by decide) _).mp iterL_f1_6_dead_chk s hs)
  | succ k ih => rw [Nat.succ_add]; change stepL1Nat (iterNat stepL1Nat (k + 6) s) = 19; rw [ih]; exact dfa_dead_loop1
private theorem iter_stepL0_f1_5 (m s : ℕ) (hs : s < 39) : iterNat stepL0Nat (m + 2) (iterNat stepL1Nat 5 s) = 19 := by
  induction m with
  | zero => exact Nat.eq_of_beq_eq_true ((allLt_iff 6 39 (by decide) _).mp iterL_f0_2_f1_5_dead_chk s hs)
  | succ k ih => rw [Nat.succ_add]; change stepL0Nat (iterNat stepL0Nat (k + 2) _) = 19; rw [ih]; exact dfa_dead_loop0
private theorem iter_stepL01_f1_5 (m s : ℕ) (hs : s < 39) : iterNat stepL01Nat (m + 1) (iterNat stepL1Nat 5 s) = 19 := by
  induction m with
  | zero => exact Nat.eq_of_beq_eq_true ((allLt_iff 6 39 (by decide) _).mp iterL_f01_f1_5_dead_chk s hs)
  | succ k ih => rw [Nat.succ_add]; change stepL0Nat (stepL1Nat (iterNat stepL01Nat (k + 1) _)) = 19; rw [ih, dfa_dead_loop1, dfa_dead_loop0]

private theorem evalBlankL_L1_ge5_dead {d : ℕ} (hd : 5 ≤ d) (rest : List (TokL × ℕ)) :
    evalBlankL (eL ((.L1, d) :: rest)) = 19 := by
  change evalBlankL ((specL.word .L1 ^ (1 * d + 1)) +> eL rest) = 19
  rw [evalBlankL_append_pow_word .L1, stepLWord_L1_eq]
  have hk : 1 * d + 1 = (d - 5) + 6 := by omega
  rw [hk]; exact iter_stepL1_ge6 (d - 5) _ (evalBlankL_lt _)

private theorem evalBlankL_buried_L1_ge4_dead (L : List (TokL × ℕ))
    (hv : validCanonL L = true) (hnot : ¬ noBigL1 L) :
    evalBlankL (eL L) = 19 ∨ ∃ rest, L = (.L1, 4) :: rest := by
  induction L with
  | nil => exact (hnot trivial).elim
  | cons f rest ih =>
    rcases f with ⟨t, d⟩
    by_cases hr : noBigL1 rest
    · cases t with
      | L0 => exact (hnot hr).elim
      | L01 => exact (hnot hr).elim
      | L1 =>
        have hnotlt : ¬ (d < 4) := fun hd => hnot ⟨hd, hr⟩
        have hge : 4 ≤ d := by omega
        rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · exact Or.inr ⟨rest, rfl⟩
        · exact Or.inl (evalBlankL_L1_ge5_dead (by omega) rest)
    · rcases ih (validCanonL_tail hv) hr with hdead | ⟨r2, hrest_eq⟩
      · exact Or.inl (evalBlankL_dead_cons (t, d) rest hdead)
      · subst hrest_eq
        cases t with
        | L1 => simp [validCanonL] at hv
        | L0 =>
          left
          change evalBlankL ((specL.word .L0 ^ (1 * d + 2)) +> eL ((.L1, 4) :: r2)) = 19
          rw [evalBlankL_append_pow_word .L0, stepLWord_L0_eq]
          change iterNat stepL0Nat (1 * d + 2) (evalBlankL ((specL.word .L1 ^ 5) +> eL r2)) = 19
          rw [evalBlankL_append_pow_word .L1, stepLWord_L1_eq, Nat.one_mul]
          exact iter_stepL0_f1_5 d _ (evalBlankL_lt _)
        | L01 =>
          left
          change evalBlankL ((specL.word .L01 ^ (1 * d + 1)) +> eL ((.L1, 4) :: r2)) = 19
          rw [evalBlankL_append_pow_word .L01, stepLWord_L01_eq]
          change iterNat stepL01Nat (1 * d + 1) (evalBlankL ((specL.word .L1 ^ 5) +> eL r2)) = 19
          rw [evalBlankL_append_pow_word .L1, stepLWord_L1_eq, Nat.one_mul]
          exact iter_stepL01_f1_5 d _ (evalBlankL_lt _)

-- Section B: 109-Node DAG Prefix Trie & Exact Bridge to `SolutionPart0.modeSeedMaskNat`
private def trieLeft (u : ℕ) : ℕ :=
  if Nat.blt u 59 then u else let idx := u - 59; if Nat.blt idx 109 then (if Nat.blt idx 55 then (if Nat.blt idx 28 then (if Nat.blt idx 14 then (if Nat.blt idx 7 then (if Nat.blt idx 4 then (if Nat.blt idx 2 then (if Nat.blt idx 1 then 6 else 5) else (if Nat.blt idx 3 then 58 else 3)) else (if Nat.blt idx 6 then (if Nat.blt idx 5 then 3 else 62) else 3)) else (if Nat.blt idx 11 then (if Nat.blt idx 9 then (if Nat.blt idx 8 then 3 else 8) else (if Nat.blt idx 10 then 67 else 8)) else (if Nat.blt idx 13 then (if Nat.blt idx 12 then 69 else 8) else 8))) else (if Nat.blt idx 21 then (if Nat.blt idx 18 then (if Nat.blt idx 16 then (if Nat.blt idx 15 then 71 else 8) else (if Nat.blt idx 17 then 8 else 70)) else (if Nat.blt idx 20 then (if Nat.blt idx 19 then 46 else 48) else 50)) else (if Nat.blt idx 25 then (if Nat.blt idx 23 then (if Nat.blt idx 22 then 49 else 80) else (if Nat.blt idx 24 then 81 else 79)) else (if Nat.blt idx 27 then (if Nat.blt idx 26 then 48 else 84) else 83)))) else (if Nat.blt idx 42 then (if Nat.blt idx 35 then (if Nat.blt idx 32 then (if Nat.blt idx 30 then (if Nat.blt idx 29 then 78 else 52) else (if Nat.blt idx 31 then 88 else 87)) else (if Nat.blt idx 34 then (if Nat.blt idx 33 then 77 else 91) else 58)) else (if Nat.blt idx 39 then (if Nat.blt idx 37 then (if Nat.blt idx 36 then 35 else 37) else (if Nat.blt idx 38 then 39 else 41)) else (if Nat.blt idx 41 then (if Nat.blt idx 40 then 97 else 98) else 96))) else (if Nat.blt idx 49 then (if Nat.blt idx 46 then (if Nat.blt idx 44 then (if Nat.blt idx 43 then 37 else 101) else (if Nat.blt idx 45 then 100 else 95)) else (if Nat.blt idx 48 then (if Nat.blt idx 47 then 42 else 105) else 104)) else (if Nat.blt idx 52 then (if Nat.blt idx 51 then (if Nat.blt idx 50 then 94 else 108) else 0) else (if Nat.blt idx 54 then (if Nat.blt idx 53 then 110 else 0) else 112))))) else (if Nat.blt idx 82 then (if Nat.blt idx 69 then (if Nat.blt idx 62 then (if Nat.blt idx 59 then (if Nat.blt idx 57 then (if Nat.blt idx 56 then 16 else 16) else (if Nat.blt idx 58 then 16 else 16)) else (if Nat.blt idx 61 then (if Nat.blt idx 60 then 114 else 113) else 1)) else (if Nat.blt idx 66 then (if Nat.blt idx 64 then (if Nat.blt idx 63 then 120 else 1) else (if Nat.blt idx 65 then 122 else 24)) else (if Nat.blt idx 68 then (if Nat.blt idx 67 then 124 else 23) else 26))) else (if Nat.blt idx 76 then (if Nat.blt idx 73 then (if Nat.blt idx 71 then (if Nat.blt idx 70 then 25 else 27) else (if Nat.blt idx 72 then 29 else 130)) else (if Nat.blt idx 75 then (if Nat.blt idx 74 then 131 else 129) else 130)) else (if Nat.blt idx 79 then (if Nat.blt idx 78 then (if Nat.blt idx 77 then 133 else 128) else 28) else (if Nat.blt idx 81 then (if Nat.blt idx 80 then 137 else 136) else 127)))) else (if Nat.blt idx 96 then (if Nat.blt idx 89 then (if Nat.blt idx 86 then (if Nat.blt idx 84 then (if Nat.blt idx 83 then 32 else 28) else (if Nat.blt idx 85 then 141 else 140)) else (if Nat.blt idx 88 then (if Nat.blt idx 87 then 126 else 11) else 146)) else (if Nat.blt idx 93 then (if Nat.blt idx 91 then (if Nat.blt idx 90 then 10 else 12) else (if Nat.blt idx 92 then 11 else 13)) else (if Nat.blt idx 95 then (if Nat.blt idx 94 then 151 else 152) else 150))) else (if Nat.blt idx 103 then (if Nat.blt idx 100 then (if Nat.blt idx 98 then (if Nat.blt idx 97 then 151 else 154) else (if Nat.blt idx 99 then 149 else 15)) else (if Nat.blt idx 102 then (if Nat.blt idx 101 then 158 else 157) else 148)) else (if Nat.blt idx 106 then (if Nat.blt idx 105 then (if Nat.blt idx 104 then 18 else 21) else 163) else (if Nat.blt idx 108 then (if Nat.blt idx 107 then 20 else 162) else 161)))))) else 58
private def trieRight (u : ℕ) : ℕ :=
  if Nat.blt u 59 then u else let idx := u - 59; if Nat.blt idx 109 then (if Nat.blt idx 55 then (if Nat.blt idx 28 then (if Nat.blt idx 14 then (if Nat.blt idx 7 then (if Nat.blt idx 4 then (if Nat.blt idx 2 then (if Nat.blt idx 1 then 7 else 59) else (if Nat.blt idx 3 then 60 else 55)) else (if Nat.blt idx 6 then (if Nat.blt idx 5 then 4 else 63) else 64)) else (if Nat.blt idx 11 then (if Nat.blt idx 9 then (if Nat.blt idx 8 then 65 else 56) else (if Nat.blt idx 10 then 8 else 68)) else (if Nat.blt idx 13 then (if Nat.blt idx 12 then 8 else 57) else 9))) else (if Nat.blt idx 21 then (if Nat.blt idx 18 then (if Nat.blt idx 16 then (if Nat.blt idx 15 then 72 else 73) else (if Nat.blt idx 17 then 74 else 75)) else (if Nat.blt idx 20 then (if Nat.blt idx 19 then 47 else 49) else 51)) else (if Nat.blt idx 25 then (if Nat.blt idx 23 then (if Nat.blt idx 22 then 51 else 51) else (if Nat.blt idx 24 then 51 else 82)) else (if Nat.blt idx 27 then (if Nat.blt idx 26 then 51 else 48) else 85)))) else (if Nat.blt idx 42 then (if Nat.blt idx 35 then (if Nat.blt idx 32 then (if Nat.blt idx 30 then (if Nat.blt idx 29 then 86 else 51) else (if Nat.blt idx 31 then 52 else 89)) else (if Nat.blt idx 34 then (if Nat.blt idx 33 then 90 else 58) else 92)) else (if Nat.blt idx 39 then (if Nat.blt idx 37 then (if Nat.blt idx 36 then 36 else 38) else (if Nat.blt idx 38 then 40 else 40)) else (if Nat.blt idx 41 then (if Nat.blt idx 40 then 40 else 40) else 99))) else (if Nat.blt idx 49 then (if Nat.blt idx 46 then (if Nat.blt idx 44 then (if Nat.blt idx 43 then 40 else 37) else (if Nat.blt idx 45 then 102 else 103)) else (if Nat.blt idx 48 then (if Nat.blt idx 47 then 54 else 42) else 106)) else (if Nat.blt idx 52 then (if Nat.blt idx 51 then (if Nat.blt idx 50 then 107 else 58) else 43) else (if Nat.blt idx 54 then (if Nat.blt idx 53 then 0 else 111) else 0))))) else (if Nat.blt idx 82 then (if Nat.blt idx 69 then (if Nat.blt idx 62 then (if Nat.blt idx 59 then (if Nat.blt idx 57 then (if Nat.blt idx 56 then 17 else 22) else (if Nat.blt idx 58 then 115 else 116)) else (if Nat.blt idx 61 then (if Nat.blt idx 60 then 117 else 118) else 53)) else (if Nat.blt idx 66 then (if Nat.blt idx 64 then (if Nat.blt idx 63 then 1 else 121) else (if Nat.blt idx 65 then 2 else 34)) else (if Nat.blt idx 68 then (if Nat.blt idx 67 then 24 else 125) else 27))) else (if Nat.blt idx 76 then (if Nat.blt idx 73 then (if Nat.blt idx 71 then (if Nat.blt idx 70 then 29 else 30) else (if Nat.blt idx 72 then 30 else 30)) else (if Nat.blt idx 75 then (if Nat.blt idx 74 then 30 else 132) else 29)) else (if Nat.blt idx 79 then (if Nat.blt idx 78 then (if Nat.blt idx 77 then 134 else 135) else 30) else (if Nat.blt idx 81 then (if Nat.blt idx 80 then 28 else 138) else 139)))) else (if Nat.blt idx 96 then (if Nat.blt idx 89 then (if Nat.blt idx 86 then (if Nat.blt idx 84 then (if Nat.blt idx 83 then 31 else 33) else (if Nat.blt idx 85 then 142 else 143)) else (if Nat.blt idx 88 then (if Nat.blt idx 87 then 144 else 44) else 11)) else (if Nat.blt idx 93 then (if Nat.blt idx 91 then (if Nat.blt idx 90 then 147 else 13) else (if Nat.blt idx 92 then 14 else 14)) else (if Nat.blt idx 95 then (if Nat.blt idx 94 then 14 else 14) else 153))) else (if Nat.blt idx 103 then (if Nat.blt idx 100 then (if Nat.blt idx 98 then (if Nat.blt idx 97 then 13 else 155) else (if Nat.blt idx 99 then 156 else 14)) else (if Nat.blt idx 102 then (if Nat.blt idx 101 then 15 else 159) else 160)) else (if Nat.blt idx 106 then (if Nat.blt idx 105 then (if Nat.blt idx 104 then 19 else 45) else 21) else (if Nat.blt idx 108 then (if Nat.blt idx 107 then 164 else 165) else 166)))))) else 58
private def trieStepZeros : ℕ → ℕ → ℕ | 0, u => u | k + 1, u => trieStepZeros k (trieLeft u)
private def trieStepOnes  : ℕ → ℕ → ℕ | 0, u => u | k + 1, u => trieStepOnes k (trieRight u)
private def trieStep01s   : ℕ → ℕ → ℕ | 0, u => u | k + 1, u => trieStep01s k (trieRight (trieLeft u))
private def trieStepTagFrame (u : ℕ) (f : TokR × WordStackCountTag) : ℕ :=
  match f.1, f.2 with
  | .R0, (c, _) => trieStepZeros (c.val + 2) u
  | .R1, (c, _) => trieStepOnes (c.val + 1) u
  | .R01, (c, _) => trieStep01s (c.val + 1) u
private def evalTrieTags : ℕ → List (TokR × WordStackCountTag) → ℕ
  | u, [] => trieStepZeros 10 u
  | u, f :: rest => evalTrieTags (trieStepTagFrame u f) rest
private def modeRoot : StackMode → ℕ
  | .mDR0 => 145 | .mDR1 => 145 | .mER => 167
  | .mBL => 61 | .mCL => 66 | .mFL => 109
private def piToSeed0 (pi : ℕ) : ℕ := if Nat.blt pi 59 then (if Nat.blt pi 30 then (if Nat.blt pi 15 then (if Nat.blt pi 8 then (if Nat.blt pi 4 then (if Nat.blt pi 2 then (if Nat.blt pi 1 then 32 else 29) else (if Nat.blt pi 3 then 29 else 36)) else (if Nat.blt pi 6 then (if Nat.blt pi 5 then 36 else 29) else (if Nat.blt pi 7 then 30 else 31))) else (if Nat.blt pi 12 then (if Nat.blt pi 10 then (if Nat.blt pi 9 then 32 else 33) else (if Nat.blt pi 11 then 12 else 13)) else (if Nat.blt pi 14 then (if Nat.blt pi 13 then 23 else 24) else 20))) else (if Nat.blt pi 23 then (if Nat.blt pi 19 then (if Nat.blt pi 17 then (if Nat.blt pi 16 then 21 else 36) else (if Nat.blt pi 18 then 36 else 25)) else (if Nat.blt pi 21 then (if Nat.blt pi 20 then 26 else 21) else (if Nat.blt pi 22 then 27 else 36))) else (if Nat.blt pi 27 then (if Nat.blt pi 25 then (if Nat.blt pi 24 then 0 else 1) else (if Nat.blt pi 26 then 2 else 3)) else (if Nat.blt pi 29 then (if Nat.blt pi 28 then 4 else 5) else 6)))) else (if Nat.blt pi 45 then (if Nat.blt pi 38 then (if Nat.blt pi 34 then (if Nat.blt pi 32 then (if Nat.blt pi 31 then 7 else 8) else (if Nat.blt pi 33 then 9 else 10)) else (if Nat.blt pi 36 then (if Nat.blt pi 35 then 11 else 25) else (if Nat.blt pi 37 then 26 else 21))) else (if Nat.blt pi 42 then (if Nat.blt pi 40 then (if Nat.blt pi 39 then 20 else 17) else (if Nat.blt pi 41 then 19 else 35)) else (if Nat.blt pi 44 then (if Nat.blt pi 43 then 27 else 34) else 22))) else (if Nat.blt pi 52 then (if Nat.blt pi 49 then (if Nat.blt pi 47 then (if Nat.blt pi 46 then 28 else 36) else (if Nat.blt pi 48 then 36 else 36)) else (if Nat.blt pi 51 then (if Nat.blt pi 50 then 36 else 36) else 36)) else (if Nat.blt pi 56 then (if Nat.blt pi 54 then (if Nat.blt pi 53 then 36 else 36) else (if Nat.blt pi 55 then 28 else 36)) else (if Nat.blt pi 58 then (if Nat.blt pi 57 then 36 else 34) else 36))))) else 36
private def piToSeed1 (pi : ℕ) : ℕ := if Nat.blt pi 59 then (if Nat.blt pi 30 then (if Nat.blt pi 15 then (if Nat.blt pi 8 then (if Nat.blt pi 4 then (if Nat.blt pi 2 then (if Nat.blt pi 1 then 36 else 32) else (if Nat.blt pi 3 then 32 else 32)) else (if Nat.blt pi 6 then (if Nat.blt pi 5 then 33 else 32) else (if Nat.blt pi 7 then 36 else 36))) else (if Nat.blt pi 12 then (if Nat.blt pi 10 then (if Nat.blt pi 9 then 36 else 36) else (if Nat.blt pi 11 then 36 else 36)) else (if Nat.blt pi 14 then (if Nat.blt pi 13 then 36 else 36) else 36))) else (if Nat.blt pi 23 then (if Nat.blt pi 19 then (if Nat.blt pi 17 then (if Nat.blt pi 16 then 36 else 36) else (if Nat.blt pi 18 then 36 else 36)) else (if Nat.blt pi 21 then (if Nat.blt pi 20 then 36 else 36) else (if Nat.blt pi 22 then 36 else 36))) else (if Nat.blt pi 27 then (if Nat.blt pi 25 then (if Nat.blt pi 24 then 12 else 13) else (if Nat.blt pi 26 then 14 else 15)) else (if Nat.blt pi 29 then (if Nat.blt pi 28 then 16 else 17) else 18)))) else (if Nat.blt pi 45 then (if Nat.blt pi 38 then (if Nat.blt pi 34 then (if Nat.blt pi 32 then (if Nat.blt pi 31 then 19 else 20) else (if Nat.blt pi 33 then 21 else 21)) else (if Nat.blt pi 36 then (if Nat.blt pi 35 then 22 else 36) else (if Nat.blt pi 37 then 36 else 36))) else (if Nat.blt pi 42 then (if Nat.blt pi 40 then (if Nat.blt pi 39 then 36 else 36) else (if Nat.blt pi 41 then 36 else 36)) else (if Nat.blt pi 44 then (if Nat.blt pi 43 then 36 else 36) else 36))) else (if Nat.blt pi 52 then (if Nat.blt pi 49 then (if Nat.blt pi 47 then (if Nat.blt pi 46 then 36 else 21) else (if Nat.blt pi 48 then 20 else 17)) else (if Nat.blt pi 51 then (if Nat.blt pi 50 then 19 else 35) else 19)) else (if Nat.blt pi 56 then (if Nat.blt pi 54 then (if Nat.blt pi 53 then 21 else 34) else (if Nat.blt pi 55 then 36 else 34)) else (if Nat.blt pi 58 then (if Nat.blt pi 57 then 36 else 36) else 36))))) else 36
private def modeSeedOfPi : StackMode → ℕ → ℕ
  | .mDR0, pi => piToSeed0 pi | .mDR1, pi => piToSeed1 pi | .mER, pi => piToSeed0 pi
  | .mBL, pi => piToSeed0 pi | .mCL, pi => piToSeed1 pi | .mFL, pi => piToSeed0 pi

private def evalTrieBlank : ℕ → ℕ → ListBlank (Fin 2) → ℕ
  | 0, u, _ => u
  | fuel + 1, u, r =>
    if Nat.blt u 59 then u
    else match r.head with
      | 0 => evalTrieBlank fuel (trieLeft u) r.tail
      | 1 => evalTrieBlank fuel (trieRight u) r.tail

private theorem evalTrieBlank_leaf {fuel u : ℕ} (hu : u < 59) (r : ListBlank (Fin 2)) :
    evalTrieBlank fuel u r = u := by
  cases fuel with | zero => rfl | succ _ => conv_lhs => unfold evalTrieBlank; rw [if_pos (Nat.blt_eq.mpr hu)]
private theorem trieLeft_leaf {u : ℕ} (hu : u < 59) : trieLeft u = u := by
  unfold trieLeft; rw [if_pos (Nat.blt_eq.mpr hu)]
private theorem trieRight_leaf {u : ℕ} (hu : u < 59) : trieRight u = u := by
  unfold trieRight; rw [if_pos (Nat.blt_eq.mpr hu)]
private theorem evalTrieBlank_cons_0 {fuel u : ℕ} (r : ListBlank (Fin 2)) :
    evalTrieBlank (fuel + 1) u ((0 : Fin 2) >> r) = evalTrieBlank fuel (trieLeft u) r := by
  conv_lhs => unfold evalTrieBlank
  by_cases hu : Nat.blt u 59 = true
  · rw [if_pos hu, trieLeft_leaf (Nat.blt_eq.mp hu), evalTrieBlank_leaf (Nat.blt_eq.mp hu)]
  · rw [if_neg hu, ListBlank.head_cons, ListBlank.tail_cons]
private theorem evalTrieBlank_cons_1 {fuel u : ℕ} (r : ListBlank (Fin 2)) :
    evalTrieBlank (fuel + 1) u ((1 : Fin 2) >> r) = evalTrieBlank fuel (trieRight u) r := by
  conv_lhs => unfold evalTrieBlank
  by_cases hu : Nat.blt u 59 = true
  · rw [if_pos hu, trieRight_leaf (Nat.blt_eq.mp hu), evalTrieBlank_leaf (Nat.blt_eq.mp hu)]
  · rw [if_neg hu, ListBlank.head_cons, ListBlank.tail_cons]
private theorem trieStepZeros_leaf {u : ℕ} (hu : u < 59) : ∀ k, trieStepZeros k u = u
  | 0 => rfl | k + 1 => by change trieStepZeros k (trieLeft u) = u; rw [trieLeft_leaf hu, trieStepZeros_leaf hu k]
private theorem trieStepOnes_leaf {u : ℕ} (hu : u < 59) : ∀ k, trieStepOnes k u = u
  | 0 => rfl | k + 1 => by change trieStepOnes k (trieRight u) = u; rw [trieRight_leaf hu, trieStepOnes_leaf hu k]
private theorem trieStep01s_leaf {u : ℕ} (hu : u < 59) : ∀ k, trieStep01s k u = u
  | 0 => rfl | k + 1 => by change trieStep01s k (trieRight (trieLeft u)) = u; rw [trieLeft_leaf hu, trieRight_leaf hu, trieStep01s_leaf hu k]
private theorem evalTrieBlank_default (u : ℕ) :
    ∀ fuel : ℕ, evalTrieBlank fuel u (default : ListBlank (Fin 2)) = trieStepZeros fuel u
  | 0 => rfl
  | fuel + 1 => by
    conv_lhs => unfold evalTrieBlank
    conv_rhs => unfold trieStepZeros
    by_cases hu : Nat.blt u 59 = true
    · rw [if_pos hu, trieLeft_leaf (Nat.blt_eq.mp hu), trieStepZeros_leaf (Nat.blt_eq.mp hu)]
    · rw [if_neg hu, default_head_eq, default_tail_eq, evalTrieBlank_default (trieLeft u) fuel]

private def trieDepthOk : ℕ → ℕ → Bool
  | 0, u => Nat.blt u 59
  | k + 1, u => if Nat.blt u 59 then true else trieDepthOk k (trieLeft u) && trieDepthOk k (trieRight u)
private theorem trie_depth_le_10_chk : allLt 8 168 (fun u => trieDepthOk 10 u) = true := rfl
private theorem evalTrieBlank_fuel_ge_gen :
    ∀ (fuel u : ℕ) (r : ListBlank (Fin 2)), trieDepthOk fuel u = true →
      ∀ k, evalTrieBlank (fuel + k) u r = evalTrieBlank fuel u r := by
  intro fuel; induction fuel with
  | zero => intro u r hgo k; have hu := Nat.blt_eq.mp hgo; rw [evalTrieBlank_leaf hu, evalTrieBlank_leaf hu]
  | succ f ih =>
    intro u r hgo k
    by_cases hu : Nat.blt u 59 = true
    · have hlt := Nat.blt_eq.mp hu; rw [evalTrieBlank_leaf hlt, evalTrieBlank_leaf hlt]
    · unfold trieDepthOk at hgo; rw [if_neg hu, Bool.and_eq_true] at hgo
      rw [Nat.succ_add]
      conv_lhs => unfold evalTrieBlank
      conv_rhs => unfold evalTrieBlank
      rw [if_neg hu, if_neg hu]
      match r.head with | ⟨0, _⟩ => exact ih (trieLeft u) r.tail hgo.1 k | ⟨1, _⟩ => exact ih (trieRight u) r.tail hgo.2 k
private theorem evalTrieBlank_fuel_ge_10 (k u : ℕ) (r : ListBlank (Fin 2)) (hu : u < 168) :
    evalTrieBlank (10 + k) u r = evalTrieBlank 10 u r :=
  evalTrieBlank_fuel_ge_gen 10 u r ((allLt_iff 8 168 (by decide) _).mp trie_depth_le_10_chk u hu) k
private theorem trie_child_lt_chk :
    allLt 8 168 (fun u => Nat.blt (trieLeft u) 168 && Nat.blt (trieRight u) 168) = true := rfl
private theorem trieLeft_lt {u : ℕ} (hu : u < 168) : trieLeft u < 168 := by
  have h := (allLt_iff 8 168 (by decide) _).mp trie_child_lt_chk u hu; simp only [Bool.and_eq_true, Nat.blt_eq] at h; exact h.1
private theorem trieRight_lt {u : ℕ} (hu : u < 168) : trieRight u < 168 := by
  have h := (allLt_iff 8 168 (by decide) _).mp trie_child_lt_chk u hu; simp only [Bool.and_eq_true, Nat.blt_eq] at h; exact h.2
private theorem evalTrieBlank_10_cons_0 {u : ℕ} (hu : u < 168) (r : ListBlank (Fin 2)) :
    evalTrieBlank 10 u ((0 : Fin 2) >> r) = evalTrieBlank 10 (trieLeft u) r := by
  rw [← evalTrieBlank_fuel_ge_10 1 u ((0 : Fin 2) >> r) hu]; exact evalTrieBlank_cons_0 r
private theorem evalTrieBlank_10_cons_1 {u : ℕ} (hu : u < 168) (r : ListBlank (Fin 2)) :
    evalTrieBlank 10 u ((1 : Fin 2) >> r) = evalTrieBlank 10 (trieRight u) r := by
  rw [← evalTrieBlank_fuel_ge_10 1 u ((1 : Fin 2) >> r) hu]; exact evalTrieBlank_cons_1 r
private theorem trieStepZeros_lt (k : ℕ) {u : ℕ} (hu : u < 168) : trieStepZeros k u < 168 := by
  induction k generalizing u with | zero => exact hu | succ _ ih => exact ih (trieLeft_lt hu)
private theorem trieStepOnes_lt (k : ℕ) {u : ℕ} (hu : u < 168) : trieStepOnes k u < 168 := by
  induction k generalizing u with | zero => exact hu | succ _ ih => exact ih (trieRight_lt hu)
private theorem trieStep01s_lt (k : ℕ) {u : ℕ} (hu : u < 168) : trieStep01s k u < 168 := by
  induction k generalizing u with | zero => exact hu | succ _ ih => exact ih (trieRight_lt (trieLeft_lt hu))
private theorem evalTrieBlank_10_zeros (k : ℕ) {u : ℕ} (hu : u < 168) (r : ListBlank (Fin 2)) :
    evalTrieBlank 10 u ((([0] : List (Fin 2)) ^ k) +> r) = evalTrieBlank 10 (trieStepZeros k u) r := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [list_pow_succ_left, append_assoc_lb, lb_append_cons]
    change evalTrieBlank 10 u ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ k) +> r)) = _
    rw [evalTrieBlank_10_cons_0 hu, ih (trieLeft_lt hu)]; rfl
private theorem evalTrieBlank_10_ones (k : ℕ) {u : ℕ} (hu : u < 168) (r : ListBlank (Fin 2)) :
    evalTrieBlank 10 u ((([1] : List (Fin 2)) ^ k) +> r) = evalTrieBlank 10 (trieStepOnes k u) r := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [list_pow_succ_left, append_assoc_lb, lb_append_cons]
    change evalTrieBlank 10 u ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> r)) = _
    rw [evalTrieBlank_10_cons_1 hu, ih (trieRight_lt hu)]; rfl
private theorem evalTrieBlank_10_01s (k : ℕ) {u : ℕ} (hu : u < 168) (r : ListBlank (Fin 2)) :
    evalTrieBlank 10 u ((([0, 1] : List (Fin 2)) ^ k) +> r) = evalTrieBlank 10 (trieStep01s k u) r := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [list_pow_succ_left, append_assoc_lb, lb_append_cons, lb_append_cons]
    change evalTrieBlank 10 u ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> r)) = _
    rw [evalTrieBlank_10_cons_0 hu, evalTrieBlank_10_cons_1 (trieLeft_lt hu), ih (trieRight_lt (trieLeft_lt hu))]; rfl

private theorem trie_stable_d4_chk :
    allLt 8 168 (fun u => Nat.blt (trieStepZeros 6 u) 59 && Nat.blt (trieStepOnes 5 u) 59 && Nat.blt (trieStep01s 5 u) 59) = true := rfl
private theorem trieStepZeros_add : ∀ a b x, trieStepZeros (a + b) x = trieStepZeros b (trieStepZeros a x)
  | 0, _, _ => by simp [trieStepZeros]
  | a + 1, b, x => by rw [Nat.succ_add]; exact trieStepZeros_add a b (trieLeft x)
private theorem trieStepOnes_add : ∀ a b x, trieStepOnes (a + b) x = trieStepOnes b (trieStepOnes a x)
  | 0, _, _ => by simp [trieStepOnes]
  | a + 1, b, x => by rw [Nat.succ_add]; exact trieStepOnes_add a b (trieRight x)
private theorem trieStep01s_add : ∀ a b x, trieStep01s (a + b) x = trieStep01s b (trieStep01s a x)
  | 0, _, _ => by simp [trieStep01s]
  | a + 1, b, x => by rw [Nat.succ_add]; exact trieStep01s_add a b (trieRight (trieLeft x))
private theorem trieStepZeros_ge6 {u : ℕ} (hu : u < 168) (k : ℕ) : trieStepZeros (6 + k) u = trieStepZeros 6 u := by
  have h := (allLt_iff 8 168 (by decide) _).mp trie_stable_d4_chk u hu; simp only [Bool.and_eq_true, Nat.blt_eq] at h
  rw [trieStepZeros_add 6 k u, trieStepZeros_leaf h.1.1 k]
private theorem trieStepOnes_ge5 {u : ℕ} (hu : u < 168) (k : ℕ) : trieStepOnes (5 + k) u = trieStepOnes 5 u := by
  have h := (allLt_iff 8 168 (by decide) _).mp trie_stable_d4_chk u hu; simp only [Bool.and_eq_true, Nat.blt_eq] at h
  rw [trieStepOnes_add 5 k u, trieStepOnes_leaf h.1.2 k]
private theorem trieStep01s_ge5 {u : ℕ} (hu : u < 168) (k : ℕ) : trieStep01s (5 + k) u = trieStep01s 5 u := by
  have h := (allLt_iff 8 168 (by decide) _).mp trie_stable_d4_chk u hu; simp only [Bool.and_eq_true, Nat.blt_eq] at h
  rw [trieStep01s_add 5 k u, trieStep01s_leaf h.2 k]

private theorem evalTrieBlank_10_frame (t : TokR) (d : ℕ) {u : ℕ} (hu : u < 168) (rest : List (TokR × ℕ)) :
    evalTrieBlank 10 u (eR ((t, d) :: rest)) = evalTrieBlank 10 (trieStepTagFrame u (t, tagWordStackCount d)) (eR rest) := by
  cases t with
  | R0 =>
    change evalTrieBlank 10 u ((([0] : List (Fin 2)) ^ (1 * d + 2)) +> eR rest) = evalTrieBlank 10 (trieStepZeros (min d 4 + 2) u) (eR rest)
    rw [Nat.one_mul, evalTrieBlank_10_zeros (d + 2) hu]
    by_cases hd : d ≤ 4
    · rw [Nat.min_eq_left hd]
    · rw [Nat.min_eq_right (by omega : 4 ≤ d), show d + 2 = 6 + (d - 4) by omega, trieStepZeros_ge6 hu]
  | R1 =>
    change evalTrieBlank 10 u ((([1] : List (Fin 2)) ^ (1 * d + 1)) +> eR rest) = evalTrieBlank 10 (trieStepOnes (min d 4 + 1) u) (eR rest)
    rw [Nat.one_mul, evalTrieBlank_10_ones (d + 1) hu]
    by_cases hd : d ≤ 4
    · rw [Nat.min_eq_left hd]
    · rw [Nat.min_eq_right (by omega : 4 ≤ d), show d + 1 = 5 + (d - 4) by omega, trieStepOnes_ge5 hu]
  | R01 =>
    change evalTrieBlank 10 u ((([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> eR rest) = evalTrieBlank 10 (trieStep01s (min d 4 + 1) u) (eR rest)
    rw [Nat.one_mul, evalTrieBlank_10_01s (d + 1) hu]
    by_cases hd : d ≤ 4
    · rw [Nat.min_eq_left hd]
    · rw [Nat.min_eq_right (by omega : 4 ≤ d), show d + 1 = 5 + (d - 4) by omega, trieStep01s_ge5 hu]

private theorem trieStepTagFrame_lt {u : ℕ} (hu : u < 168) (f : TokR × WordStackCountTag) : trieStepTagFrame u f < 168 := by
  rcases f with ⟨t, ⟨c, _⟩⟩; cases t with
  | R0 => exact trieStepZeros_lt _ hu | R1 => exact trieStepOnes_lt _ hu | R01 => exact trieStep01s_lt _ hu

private def tokRCode : TokR → ℕ | .R0 => 0 | .R1 => 1 | .R01 => 2
private def headNePrev : List (TokR × ℕ) → ℕ → Prop | [], _ => True | (t, _) :: _, prev => tokRCode t ≠ prev
private def hitLeafRec : ℕ → ℕ → ℕ → Bool
  | 0, u, _ => Nat.blt u 59
  | k + 1, u, prev =>
    if Nat.blt u 59 then true
    else
      (Nat.beq prev 0 || allLt 3 5 (fun c => hitLeafRec k (trieStepZeros (c + 2) u) 0)) &&
      (Nat.beq prev 1 || allLt 3 5 (fun c => hitLeafRec k (trieStepOnes (c + 1) u) 1)) &&
      (Nat.beq prev 2 || allLt 3 5 (fun c => hitLeafRec k (trieStep01s (c + 1) u) 2))
private theorem hitLeafRec_modes_chk :
    hitLeafRec 4 145 3 && hitLeafRec 4 167 3 &&
    hitLeafRec 4 61 3 && hitLeafRec 4 66 3 && hitLeafRec 4 109 3 = true := rfl
private theorem evalTrieTags_leaf {u : ℕ} (hu : u < 59) (tags : List (TokR × WordStackCountTag)) :
    evalTrieTags u tags = u := by
  induction tags with
  | nil => exact trieStepZeros_leaf hu 10
  | cons f rest ih =>
    rcases f with ⟨t, ⟨c, e⟩⟩
    have hstep : trieStepTagFrame u (t, (c, e)) = u := by
      cases t with | R0 => exact trieStepZeros_leaf hu _ | R1 => exact trieStepOnes_leaf hu _ | R01 => exact trieStep01s_leaf hu _
    simp only [evalTrieTags, hstep]; exact ih

private theorem evalTrieTags_eq_evalTrieBlank_gen :
    ∀ (k u prev : ℕ) (R : List (TokR × ℕ)), u < 168 → hitLeafRec k u prev = true →
      validCanonR R = true → headNePrev R prev →
      evalTrieTags u ((R.take k).map fun f => (f.1, tagWordStackCount f.2)) = evalTrieBlank 10 u (eR R) := by
  intro k; induction k with
  | zero => intro u prev R _ hhit _ _; have hu := Nat.blt_eq.mp hhit; simp only [List.take_zero, List.map_nil]; rw [evalTrieTags_leaf hu, evalTrieBlank_leaf hu]
  | succ k ih =>
    intro u prev R hu hhit hv hprev
    by_cases hleaf : Nat.blt u 59 = true
    · have hlt := Nat.blt_eq.mp hleaf; rw [evalTrieTags_leaf hlt, evalTrieBlank_leaf hlt]
    · cases R with
      | nil => simp only [List.take_nil, List.map_nil, evalTrieTags]; exact (evalTrieBlank_default u 10).symm
      | cons f rest =>
        rcases f with ⟨t, d⟩
        simp only [List.take_succ_cons, List.map_cons, evalTrieTags]
        rw [evalTrieBlank_10_frame t d hu rest]
        unfold hitLeafRec at hhit; rw [if_neg hleaf, Bool.and_eq_true, Bool.and_eq_true] at hhit
        have hv_rest : validCanonR rest = true := validCanonR_tail hv
        have hprev_rest : headNePrev rest (tokRCode t) := by
          cases rest with | nil => trivial | cons f2 _ => rcases f2 with ⟨t2, _⟩; cases t <;> cases t2 <;> simp [validCanonR, headNePrev, tokRCode] at hv ⊢
        have hc_lt : (tagWordStackCount d).1.val < 5 := (tagWordStackCount d).1.isLt
        have hhit_next : hitLeafRec k (trieStepTagFrame u (t, tagWordStackCount d)) (tokRCode t) = true := by
          cases t with
          | R0 =>
            have hne : Nat.beq prev 0 = false := by cases hb : Nat.beq prev 0 with | false => rfl | true => exact (hprev (Nat.eq_of_beq_eq_true hb).symm).elim
            have h0 := hhit.1.1; rw [hne, Bool.false_or] at h0; exact (allLt_iff 3 5 (by decide) _).mp h0 _ hc_lt
          | R1 =>
            have hne : Nat.beq prev 1 = false := by cases hb : Nat.beq prev 1 with | false => rfl | true => exact (hprev (Nat.eq_of_beq_eq_true hb).symm).elim
            have h1 := hhit.1.2; rw [hne, Bool.false_or] at h1; exact (allLt_iff 3 5 (by decide) _).mp h1 _ hc_lt
          | R01 =>
            have hne : Nat.beq prev 2 = false := by cases hb : Nat.beq prev 2 with | false => rfl | true => exact (hprev (Nat.eq_of_beq_eq_true hb).symm).elim
            have h2 := hhit.2; rw [hne, Bool.false_or] at h2; exact (allLt_iff 3 5 (by decide) _).mp h2 _ hc_lt
        exact ih _ (tokRCode t) rest (trieStepTagFrame_lt hu _) hhit_next hv_rest hprev_rest

private theorem evalTrieTags_eq_modeRoot (m : StackMode) (R : List (TokR × ℕ)) (hvR : validCanonR R = true) :
    evalTrieTags (modeRoot m) ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) = evalTrieBlank 10 (modeRoot m) (eR R) := by
  have hm := hitLeafRec_modes_chk; simp only [Bool.and_eq_true] at hm
  have hprev : headNePrev R 3 := by cases R with | nil => trivial | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [headNePrev, tokRCode]
  cases m with
  | mDR0 => exact evalTrieTags_eq_evalTrieBlank_gen 4 _ 3 R (by decide) hm.1.1.1.1 hvR hprev
  | mDR1 => exact evalTrieTags_eq_evalTrieBlank_gen 4 _ 3 R (by decide) hm.1.1.1.1 hvR hprev
  | mER  => exact evalTrieTags_eq_evalTrieBlank_gen 4 _ 3 R (by decide) hm.1.1.1.2 hvR hprev
  | mBL  => exact evalTrieTags_eq_evalTrieBlank_gen 4 _ 3 R (by decide) hm.1.1.2 hvR hprev
  | mCL  => exact evalTrieTags_eq_evalTrieBlank_gen 4 _ 3 R (by decide) hm.1.2 hvR hprev
  | mFL  => exact evalTrieTags_eq_evalTrieBlank_gen 4 _ 3 R (by decide) hm.2 hvR hprev

-- Bridge `SolutionPart0.tagBitAtR` + `modeSeedMaskNat` ↔ `evalTrieTags` + `modeSeedOfPi`!
private def encTagsR : List (TokR × WordStackCountTag) → ListBlank (Fin 2)
  | [] => default
  | (.R0, (c, _)) :: rest => (([0] : List (Fin 2)) ^ (c.val + 2)) +> encTagsR rest
  | (.R1, (c, _)) :: rest => (([1] : List (Fin 2)) ^ (c.val + 1)) +> encTagsR rest
  | (.R01, (c, _)) :: rest => (([0, 1] : List (Fin 2)) ^ (c.val + 1)) +> encTagsR rest

private theorem lb_pow_singleton_nth (b : Fin 2) :
    ∀ (n i : ℕ) (t : ListBlank (Fin 2)),
      ((([b] : List (Fin 2)) ^ n) +> t).nth i = if i < n then b else t.nth (i - n)
  | 0, i, t => by simp [list_pow_zero]
  | n + 1, 0, t => by rw [list_pow_succ_left, append_assoc_lb, lb_append_cons, lb_append_nil, ListBlank.nth_zero, ListBlank.head_cons]; simp
  | n + 1, i + 1, t => by
    rw [list_pow_succ_left, append_assoc_lb, lb_append_cons, lb_append_nil, ListBlank.nth_succ, ListBlank.tail_cons, lb_pow_singleton_nth b n i t]
    by_cases h : i < n
    · simp [h, show i + 1 < n + 1 by omega]
    · simp [h, show ¬ (i + 1 < n + 1) by omega, show i + 1 - (n + 1) = i - n by omega]

private theorem lb_pow_01_nth :
    ∀ (n i : ℕ) (t : ListBlank (Fin 2)),
      ((([0, 1] : List (Fin 2)) ^ n) +> t).nth i =
        if i < 2 * n then (if i % 2 = 1 then (1 : Fin 2) else 0) else t.nth (i - 2 * n)
  | 0, i, t => by simp [list_pow_zero]
  | n + 1, 0, t => by rw [list_pow_succ_left, append_assoc_lb, lb_append_cons, lb_append_cons, lb_append_nil, ListBlank.nth_zero, ListBlank.head_cons]; simp
  | n + 1, 1, t => by
    rw [list_pow_succ_left, append_assoc_lb, lb_append_cons, lb_append_cons, lb_append_nil, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero, ListBlank.head_cons]
    have h1 : 1 < 2 * (n + 1) := by omega
    simp [h1]
  | n + 1, i + 2, t => by
    rw [list_pow_succ_left, append_assoc_lb, lb_append_cons, lb_append_cons, lb_append_nil,
      ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons, lb_pow_01_nth n i t]
    by_cases h : i < 2 * n
    · have h1 : i + 2 < 2 * (n + 1) := by omega
      have hmod : (i + 2) % 2 = i % 2 := by omega
      simp [h, h1, hmod]
    · simp [h, show ¬ (i + 2 < 2 * (n + 1)) by omega, show i + 2 - 2 * (n + 1) = i - 2 * n by omega]

private theorem tagBitAtR_eq_encTagsR :
    ∀ (tags : List (TokR × WordStackCountTag)) (i : ℕ),
      tagBitAtR tags i = decide ((encTagsR tags).nth i = 1)
  | [], i => by simp [tagBitAtR, encTagsR, default_nth_zero]
  | (.R0, (c, _)) :: rest, i => by
    simp only [tagBitAtR, encTagsR, lb_pow_singleton_nth]
    by_cases hi : i < c.val + 2
    · simp [Nat.blt_eq.mpr hi, hi]
    · simp [blt_false_of_le (by omega : c.val + 2 ≤ i), hi, tagBitAtR_eq_encTagsR rest]
  | (.R1, (c, _)) :: rest, i => by
    simp only [tagBitAtR, encTagsR, lb_pow_singleton_nth]
    by_cases hi : i < c.val + 1
    · simp [Nat.blt_eq.mpr hi, hi]
    · simp [blt_false_of_le (by omega : c.val + 1 ≤ i), hi, tagBitAtR_eq_encTagsR rest]
  | (.R01, (c, _)) :: rest, i => by
    simp only [tagBitAtR, encTagsR, lb_pow_01_nth]
    by_cases hi : i < 2 * (c.val + 1)
    · simp only [Nat.blt_eq.mpr hi, ↓reduceIte, hi]
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · change Nat.beq (i % 2) 1 = decide ((if i % 2 = 1 then (1 : Fin 2) else 0) = 1); rw [h0]; rfl
      · change Nat.beq (i % 2) 1 = decide ((if i % 2 = 1 then (1 : Fin 2) else 0) = 1); rw [h1]; rfl
    · simp [blt_false_of_le (by omega : 2 * (c.val + 1) ≤ i), hi, tagBitAtR_eq_encTagsR rest]

private theorem evalTrieBlank_encTagsR :
    ∀ (tags : List (TokR × WordStackCountTag)) (u : ℕ), u < 168 →
      evalTrieBlank 10 u (encTagsR tags) = evalTrieTags u tags
  | [], u, _ => evalTrieBlank_default u 10
  | (.R0, (c, e)) :: rest, u, hu => by
    simp only [encTagsR, evalTrieTags, trieStepTagFrame]
    rw [evalTrieBlank_10_zeros (c.val + 2) hu]
    exact evalTrieBlank_encTagsR rest _ (trieStepZeros_lt _ hu)
  | (.R1, (c, e)) :: rest, u, hu => by
    simp only [encTagsR, evalTrieTags, trieStepTagFrame]
    rw [evalTrieBlank_10_ones (c.val + 1) hu]
    exact evalTrieBlank_encTagsR rest _ (trieStepOnes_lt _ hu)
  | (.R01, (c, e)) :: rest, u, hu => by
    simp only [encTagsR, evalTrieTags, trieStepTagFrame]
    rw [evalTrieBlank_10_01s (c.val + 1) hu]
    exact evalTrieBlank_encTagsR rest _ (trieStep01s_lt _ hu)

private def bitAt10 (bits i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div bits (pow2_20 i)) 2) 1
private def evalTrieBits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, u, _ => u
  | fuel + 1, i, u, bits =>
    if Nat.blt u 59 then u
    else if bitAt10 bits i then evalTrieBits fuel (i + 1) (trieRight u) bits
    else evalTrieBits fuel (i + 1) (trieLeft u) bits

private def r10Blank (r : ListBlank (Fin 2)) : ℕ :=
  (r.nth 0).val + 2 * (r.nth 1).val + 4 * (r.nth 2).val + 8 * (r.nth 3).val + 16 * (r.nth 4).val +
  32 * (r.nth 5).val + 64 * (r.nth 6).val + 128 * (r.nth 7).val + 256 * (r.nth 8).val + 512 * (r.nth 9).val

private theorem r10Blank_lt (r : ListBlank (Fin 2)) : r10Blank r < 1024 := by
  have h0 := (r.nth 0).isLt; have h1 := (r.nth 1).isLt; have h2 := (r.nth 2).isLt; have h3 := (r.nth 3).isLt
  have h4 := (r.nth 4).isLt; have h5 := (r.nth 5).isLt; have h6 := (r.nth 6).isLt; have h7 := (r.nth 7).isLt
  have h8 := (r.nth 8).isLt; have h9 := (r.nth 9).isLt
  unfold r10Blank; omega

private theorem bitAt10_r10Blank (r : ListBlank (Fin 2)) {i : ℕ} (hi : i < 10) :
    bitAt10 (r10Blank r) i = decide (r.nth i = 1) := by
  have h0 := (r.nth 0).isLt; have h1 := (r.nth 1).isLt; have h2 := (r.nth 2).isLt; have h3 := (r.nth 3).isLt
  have h4 := (r.nth 4).isLt; have h5 := (r.nth 5).isLt; have h6 := (r.nth 6).isLt; have h7 := (r.nth 7).isLt
  have h8 := (r.nth 8).isLt; have h9 := (r.nth 9).isLt
  have hv : ∀ (x : Fin 2), Nat.beq x.val 1 = decide (x = 1) := by rintro ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
  match i, hi with
  | 0, _ => rw [← hv (r.nth 0)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 1) % 2) 1 = _; congr 1; omega
  | 1, _ => rw [← hv (r.nth 1)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 2) % 2) 1 = _; congr 1; omega
  | 2, _ => rw [← hv (r.nth 2)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 4) % 2) 1 = _; congr 1; omega
  | 3, _ => rw [← hv (r.nth 3)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 8) % 2) 1 = _; congr 1; omega
  | 4, _ => rw [← hv (r.nth 4)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 16) % 2) 1 = _; congr 1; omega
  | 5, _ => rw [← hv (r.nth 5)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 32) % 2) 1 = _; congr 1; omega
  | 6, _ => rw [← hv (r.nth 6)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 64) % 2) 1 = _; congr 1; omega
  | 7, _ => rw [← hv (r.nth 7)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 128) % 2) 1 = _; congr 1; omega
  | 8, _ => rw [← hv (r.nth 8)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 256) % 2) 1 = _; congr 1; omega
  | 9, _ => rw [← hv (r.nth 9)]; unfold bitAt10 r10Blank; change Nat.beq ((_ / 512) % 2) 1 = _; congr 1; omega

private theorem evalTrieBlank_eq_evalTrieBits (r0 : ListBlank (Fin 2)) :
    ∀ (fuel i u : ℕ) (r : ListBlank (Fin 2)), fuel + i ≤ 10 →
      (∀ k, r.nth k = r0.nth (i + k)) →
      evalTrieBlank fuel u r = evalTrieBits fuel i u (r10Blank r0) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ f ih =>
    intro i u r hfi hnth
    conv_lhs => unfold evalTrieBlank
    conv_rhs => unfold evalTrieBits
    by_cases hu : Nat.blt u 59 = true
    · rw [if_pos hu, if_pos hu]
    · rw [if_neg hu, if_neg hu, bitAt10_r10Blank r0 (by omega : i < 10)]
      have hh : r0.nth i = r.head := by rw [← ListBlank.nth_zero, hnth 0, Nat.add_zero]
      rw [hh]
      have htail : ∀ k, r.tail.nth k = r0.nth (i + 1 + k) := by
        intro k; rw [← ListBlank.nth_succ, hnth (k + 1)]; congr 1; omega
      match r.head with
      | ⟨0, _⟩ => simp only [show decide ((⟨0, by decide⟩ : Fin 2) = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (trieLeft u) r.tail (by omega) htail
      | ⟨1, _⟩ => simp only [show decide ((⟨1, by decide⟩ : Fin 2) = 1) = true from rfl, ↓reduceIte]; exact ih (i + 1) (trieRight u) r.tail (by omega) htail

private theorem modeSeed_eq_r10 (m : StackMode) (r : ListBlank (Fin 2)) :
    modeSeedMaskNat m (fun i => decide (r.nth i = 1)) = modeSeedMaskNat m (bitAt10 (r10Blank r)) := by
  have h0 := (bitAt10_r10Blank r (by decide : 0 < 10)).symm
  have h1 := (bitAt10_r10Blank r (by decide : 1 < 10)).symm
  have h2 := (bitAt10_r10Blank r (by decide : 2 < 10)).symm
  have h3 := (bitAt10_r10Blank r (by decide : 3 < 10)).symm
  have h4 := (bitAt10_r10Blank r (by decide : 4 < 10)).symm
  have h5 := (bitAt10_r10Blank r (by decide : 5 < 10)).symm
  have h6 := (bitAt10_r10Blank r (by decide : 6 < 10)).symm
  have h7 := (bitAt10_r10Blank r (by decide : 7 < 10)).symm
  have h8 := (bitAt10_r10Blank r (by decide : 8 < 10)).symm
  have h9 := (bitAt10_r10Blank r (by decide : 9 < 10)).symm
  cases m <;> simp only [modeSeedMaskNat, rTrie_13, rTrie_14, rTrie_01, rTrie_02, rTrie_05,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private def chkModeVsDag (m : StackMode) : Bool :=
  allPow2 10 0 (fun bits => Nat.beq (modeSeedMaskNat m (bitAt10 bits)) (modeSeedOfPi m (evalTrieBits 10 0 (modeRoot m) bits)))

private theorem modeVsDag_mDR0 : chkModeVsDag .mDR0 = true := rfl
private theorem modeVsDag_mDR1 : chkModeVsDag .mDR1 = true := rfl
private theorem modeVsDag_mER  : chkModeVsDag .mER  = true := rfl
private theorem modeVsDag_mBL  : chkModeVsDag .mBL  = true := rfl
private theorem modeVsDag_mCL  : chkModeVsDag .mCL  = true := rfl
private theorem modeVsDag_mFL  : chkModeVsDag .mFL  = true := rfl

private theorem modeSeedMaskNat_eq_modeSeedOfPi (m : StackMode) (r : ListBlank (Fin 2)) :
    modeSeedMaskNat m (fun i => decide (r.nth i = 1)) = modeSeedOfPi m (evalTrieBlank 10 (modeRoot m) r) := by
  rw [modeSeed_eq_r10, evalTrieBlank_eq_evalTrieBits r 10 0 (modeRoot m) r (by decide) (fun k => by simp)]
  have hlt := r10Blank_lt r
  cases m with
  | mDR0 => exact Nat.eq_of_beq_eq_true ((allPow2_iff 10 0 _).mp modeVsDag_mDR0 _ (Nat.zero_le _) hlt)
  | mDR1 => exact Nat.eq_of_beq_eq_true ((allPow2_iff 10 0 _).mp modeVsDag_mDR1 _ (Nat.zero_le _) hlt)
  | mER  => exact Nat.eq_of_beq_eq_true ((allPow2_iff 10 0 _).mp modeVsDag_mER  _ (Nat.zero_le _) hlt)
  | mBL  => exact Nat.eq_of_beq_eq_true ((allPow2_iff 10 0 _).mp modeVsDag_mBL  _ (Nat.zero_le _) hlt)
  | mCL  => exact Nat.eq_of_beq_eq_true ((allPow2_iff 10 0 _).mp modeVsDag_mCL  _ (Nat.zero_le _) hlt)
  | mFL  => exact Nat.eq_of_beq_eq_true ((allPow2_iff 10 0 _).mp modeVsDag_mFL  _ (Nat.zero_le _) hlt)

private theorem modeRoot_lt (m : StackMode) : modeRoot m < 168 := by cases m <;> decide

private theorem dfaSeedL_val_eq (m : StackMode) (R : List (TokR × ℕ)) (hvR : validCanonR R = true) :
    (dfaL.seed m ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(R.drop 4).isEmpty)).val =
      modeSeedOfPi m (evalTrieBlank 10 (modeRoot m) (eR R)) := by
  have hpi_lt : evalTrieBlank 10 (modeRoot m) (eR R) < 59 := by
    have hgo : ∀ fuel u (r : ListBlank (Fin 2)), trieDepthOk fuel u = true → evalTrieBlank fuel u r < 59 := by
      intro fuel; induction fuel with
      | zero => intro u r h; exact Nat.blt_eq.mp h
      | succ f ih =>
        intro u r h
        by_cases hu : Nat.blt u 59 = true
        · rw [evalTrieBlank_leaf (Nat.blt_eq.mp hu)]; exact Nat.blt_eq.mp hu
        · unfold trieDepthOk at h; rw [if_neg hu, Bool.and_eq_true] at h
          conv_lhs => unfold evalTrieBlank; rw [if_neg hu]
          match r.head with | ⟨0, _⟩ => exact ih (trieLeft u) r.tail h.1 | ⟨1, _⟩ => exact ih (trieRight u) r.tail h.2
    exact hgo 10 (modeRoot m) (eR R) ((allLt_iff 8 168 (by decide) _).mp trie_depth_le_10_chk _ (modeRoot_lt m))
  have hseed_lt_chk : allLt 6 59 (fun pi => Nat.blt (piToSeed0 pi) 37 && Nat.blt (piToSeed1 pi) 37) = true := rfl
  have hseed_lt : modeSeedOfPi m (evalTrieBlank 10 (modeRoot m) (eR R)) < 37 := by
    have h := (allLt_iff 6 59 (by decide) _).mp hseed_lt_chk _ hpi_lt
    simp only [Bool.and_eq_true, Nat.blt_eq] at h; cases m <;> first | exact h.1 | exact h.2
  have hfun : tagBitAtR ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) =
      fun i => decide ((encTagsR ((R.take 4).map fun f => (f.1, tagWordStackCount f.2))).nth i = 1) :=
    funext (tagBitAtR_eq_encTagsR _)
  change (toFin39 (modeSeedMaskNat m (tagBitAtR ((R.take 4).map fun f => (f.1, tagWordStackCount f.2))))).val = _
  rw [hfun, modeSeedMaskNat_eq_modeSeedOfPi, evalTrieBlank_encTagsR _ _ (modeRoot_lt m),
    evalTrieTags_eq_modeRoot m R hvR, toFin39_val (by omega)]

-- Section C: Raw 12-Mode Acceptance, 1-Step TM Soundness & `multiStep_preserves_dirInv`
private def accPLo  (s : ℕ) : ℕ := if Nat.blt s 39 then (if Nat.blt s 20 then (if Nat.blt s 10 then (if Nat.blt s 5 then (if Nat.blt s 3 then (if Nat.blt s 2 then (if Nat.blt s 1 then 851929 else 197631) else 851600) else (if Nat.blt s 4 then 197631 else 197585)) else (if Nat.blt s 8 then (if Nat.blt s 7 then (if Nat.blt s 6 then 65168 else 254) else 65152) else (if Nat.blt s 9 then 0 else 0))) else (if Nat.blt s 15 then (if Nat.blt s 13 then (if Nat.blt s 12 then (if Nat.blt s 11 then 656 else 49152) else 0) else (if Nat.blt s 14 then 0 else 0)) else (if Nat.blt s 18 then (if Nat.blt s 17 then (if Nat.blt s 16 then 197585 else 0) else 0) else (if Nat.blt s 19 then 49152 else 0)))) else (if Nat.blt s 30 then (if Nat.blt s 25 then (if Nat.blt s 23 then (if Nat.blt s 22 then (if Nat.blt s 21 then 16384 else 131072) else 843776) else (if Nat.blt s 24 then 0 else 0)) else (if Nat.blt s 28 then (if Nat.blt s 27 then (if Nat.blt s 26 then 49664 else 0) else 0) else (if Nat.blt s 29 then 548864 else 197136))) else (if Nat.blt s 35 then (if Nat.blt s 33 then (if Nat.blt s 32 then (if Nat.blt s 31 then 845824 else 0) else 0) else (if Nat.blt s 34 then 16 else 512)) else (if Nat.blt s 37 then (if Nat.blt s 36 then 583680 else 850432) else (if Nat.blt s 38 then 197136 else 528))))) else 0
private def accPMid (s : ℕ) : ℕ := if Nat.blt s 39 then (if Nat.blt s 20 then (if Nat.blt s 10 then (if Nat.blt s 5 then (if Nat.blt s 3 then (if Nat.blt s 2 then (if Nat.blt s 1 then 1015811 else 557052) else 1048571) else (if Nat.blt s 4 then 526308 else 557052)) else (if Nat.blt s 8 then (if Nat.blt s 7 then (if Nat.blt s 6 then 950265 else 526308) else 925697) else (if Nat.blt s 9 then 525572 else 2))) else (if Nat.blt s 15 then (if Nat.blt s 13 then (if Nat.blt s 12 then (if Nat.blt s 11 then 557048 else 925697) else 1280) else (if Nat.blt s 14 then 0 else 541696)) else (if Nat.blt s 18 then (if Nat.blt s 17 then (if Nat.blt s 16 then 526308 else 2) else 16128) else (if Nat.blt s 19 then 917505 else 0)))) else (if Nat.blt s 30 then (if Nat.blt s 25 then (if Nat.blt s 23 then (if Nat.blt s 22 then (if Nat.blt s 21 then 262144 else 525568) else 1015811) else (if Nat.blt s 24 then 0 else 544256)) else (if Nat.blt s 28 then (if Nat.blt s 27 then (if Nat.blt s 26 then 933905 else 540544) else 0) else (if Nat.blt s 29 then 851968 else 540420))) else (if Nat.blt s 35 then (if Nat.blt s 33 then (if Nat.blt s 32 then (if Nat.blt s 31 then 1015811 else 1280) else 544640) else (if Nat.blt s 34 then 526308 else 556976)) else (if Nat.blt s 37 then (if Nat.blt s 36 then 983041 else 1015811) else (if Nat.blt s 38 then 526308 else 557040))))) else 0
private def accPHi  (s : ℕ) : ℕ := if Nat.blt s 39 then (if Nat.blt s 20 then (if Nat.blt s 10 then (if Nat.blt s 5 then (if Nat.blt s 3 then (if Nat.blt s 2 then (if Nat.blt s 1 then 90103 else 204747) else 90103) else (if Nat.blt s 4 then 241419 else 204747)) else (if Nat.blt s 8 then (if Nat.blt s 7 then (if Nat.blt s 6 then 90099 else 241419) else 88115) else (if Nat.blt s 9 then 175883 else 84021))) else (if Nat.blt s 15 then (if Nat.blt s 13 then (if Nat.blt s 12 then (if Nat.blt s 11 then 204747 else 6147) else 44800) else (if Nat.blt s 14 then 84017 else 199179)) else (if Nat.blt s 18 then (if Nat.blt s 17 then (if Nat.blt s 16 then 241419 else 16420) else 8128) else (if Nat.blt s 19 then 3 else 0)))) else (if Nat.blt s 30 then (if Nat.blt s 25 then (if Nat.blt s 23 then (if Nat.blt s 22 then (if Nat.blt s 21 then 84019 else 241419) else 81959) else (if Nat.blt s 24 then 131080 else 200331)) else (if Nat.blt s 28 then (if Nat.blt s 27 then (if Nat.blt s 26 then 88099 else 8131) else 40960) else (if Nat.blt s 29 then 84019 else 204747))) else (if Nat.blt s 35 then (if Nat.blt s 33 then (if Nat.blt s 32 then (if Nat.blt s 31 then 88119 else 134920) else 200587) else (if Nat.blt s 34 then 241419 else 204747)) else (if Nat.blt s 37 then (if Nat.blt s 36 then 88115 else 88119) else (if Nat.blt s 38 then 241419 else 204747))))) else 0
private def hasRawPi (lq pi : ℕ) : Bool :=
  if Nat.blt pi 20 then Nat.beq (Nat.mod (Nat.div (accPLo lq) (pow2_20 pi)) 2) 1
  else if Nat.blt pi 40 then Nat.beq (Nat.mod (Nat.div (accPMid lq) (pow2_20 (pi - 20))) 2) 1
  else Nat.beq (Nat.mod (Nat.div (accPHi lq) (pow2_20 (pi - 40))) 2) 1

private def rawRoot : Bool → ℕ → ℕ
  | false, 0 => 58 | false, 1 => 61 | false, 2 => 66
  | false, 3 => 76 | false, 4 => 93 | false, 5 => 109
  | true,  0 => 119 | true,  1 => 123 | true,  2 => 58
  | true,  3 => 145 | true,  4 => 167 | true,  5 => 58
  | _, _ => 58

private def chkTrieImp : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | 0, u1, u2, pred => Nat.blt u1 59 && Nat.blt u2 59 && pred u1 u2
  | fuel + 1, u1, u2, pred =>
    if Nat.blt u1 59 then
      if Nat.blt u2 59 then pred u1 u2
      else chkTrieImp fuel u1 (trieLeft u2) pred && chkTrieImp fuel u1 (trieRight u2) pred
    else if Nat.blt u2 59 then
      chkTrieImp fuel (trieLeft u1) u2 pred && chkTrieImp fuel (trieRight u1) u2 pred
    else
      chkTrieImp fuel (trieLeft u1) (trieLeft u2) pred && chkTrieImp fuel (trieRight u1) (trieRight u2) pred

private theorem chkTrieImp_sound : ∀ fuel u1 u2 pred (r : ListBlank (Fin 2)),
    chkTrieImp fuel u1 u2 pred = true → pred (evalTrieBlank fuel u1 r) (evalTrieBlank fuel u2 r) = true := by
  intro fuel; induction fuel with
  | zero => intro u1 u2 pred r h; simp only [chkTrieImp, Bool.and_eq_true] at h; exact h.2
  | succ f ih =>
    intro u1 u2 pred r h; unfold chkTrieImp at h
    by_cases h1 : Nat.blt u1 59 = true
    · rw [if_pos h1] at h; have hu1 := Nat.blt_eq.mp h1; rw [evalTrieBlank_leaf hu1]
      by_cases h2 : Nat.blt u2 59 = true
      · rw [if_pos h2] at h; rw [evalTrieBlank_leaf (Nat.blt_eq.mp h2)]; exact h
      · rw [if_neg h2, Bool.and_eq_true] at h; conv_lhs => arg 2; unfold evalTrieBlank
        rw [if_neg h2]
        match r.head with
        | ⟨0, _⟩ => simpa [evalTrieBlank_leaf hu1] using ih u1 (trieLeft u2) pred r.tail h.1
        | ⟨1, _⟩ => simpa [evalTrieBlank_leaf hu1] using ih u1 (trieRight u2) pred r.tail h.2
    · rw [if_neg h1] at h
      by_cases h2 : Nat.blt u2 59 = true
      · rw [if_pos h2, Bool.and_eq_true] at h; have hu2 := Nat.blt_eq.mp h2; rw [evalTrieBlank_leaf hu2]
        conv_lhs => arg 1; unfold evalTrieBlank; rw [if_neg h1]
        match r.head with
        | ⟨0, _⟩ => simpa [evalTrieBlank_leaf hu2] using ih (trieLeft u1) u2 pred r.tail h.1
        | ⟨1, _⟩ => simpa [evalTrieBlank_leaf hu2] using ih (trieRight u1) u2 pred r.tail h.2
      · rw [if_neg h2, Bool.and_eq_true] at h
        conv_lhs => arg 1; unfold evalTrieBlank
        conv_lhs => arg 2; unfold evalTrieBlank
        rw [if_neg h1, if_neg h2]
        match r.head with
        | ⟨0, _⟩ => exact ih (trieLeft u1) (trieLeft u2) pred r.tail h.1
        | ⟨1, _⟩ => exact ih (trieRight u1) (trieRight u2) pred r.tail h.2

private def chkStepTrie (d : Bool) (b w : ℕ) (isRight : Bool) (u1 u2 : ℕ) : Bool :=
  chkTrieImp 10 u1 u2 (fun pi1 pi2 =>
    allLt 6 39 (fun lq =>
      !(hasRawPi (if d then lq else stepLNatNat lq b) pi1) ||
        hasRawPi (if isRight then stepLNatNat lq w else lq) pi2))

private theorem snd0_0 : chkStepTrie false 0 1 true 58 123 = true := rfl
private theorem snd0_1 : chkStepTrie false 1 0 true 58 145 = true := rfl
private theorem snd0_2 : chkStepTrie false 0 1 false 61 65 = true := rfl
private theorem snd0_3 : chkStepTrie false 1 1 false 61 60 = true := rfl
private theorem snd0_4 : chkStepTrie false 1 1 false 66 75 = true := rfl
private theorem snd0_5 : chkStepTrie false 0 1 true 76 119 = true := rfl
private theorem snd0_6 : chkStepTrie false 1 0 true 76 167 = true := rfl
private theorem snd0_7 : chkStepTrie false 0 1 true 93 145 = true := rfl
private theorem snd0_8 : chkStepTrie false 1 0 false 93 108 = true := rfl
private theorem snd0_9 : chkStepTrie false 0 1 false 109 92 = true := rfl
private theorem snd0_10 : chkStepTrie false 1 0 false 109 70 = true := rfl
private theorem snd1_0 : chkStepTrie true 0 1 true 113 123 = true := rfl
private theorem snd1_1 : chkStepTrie true 1 0 true 118 145 = true := rfl
private theorem snd1_2 : chkStepTrie true 0 1 false 122 65 = true := rfl
private theorem snd1_3 : chkStepTrie true 1 1 false 2 60 = true := rfl
private theorem snd1_4 : chkStepTrie true 1 1 false 58 75 = true := rfl
private theorem snd1_5 : chkStepTrie true 0 1 true 126 119 = true := rfl
private theorem snd1_6 : chkStepTrie true 1 0 true 144 167 = true := rfl
private theorem snd1_7 : chkStepTrie true 0 1 true 161 145 = true := rfl
private theorem snd1_8 : chkStepTrie true 1 0 false 166 108 = true := rfl
private theorem snd1_9 : chkStepTrie true 0 1 false 58 92 = true := rfl
private theorem snd1_10 : chkStepTrie true 1 0 false 58 70 = true := rfl

private def dirInv (isRight : Bool) (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  match c.q with
  | none => False
  | some q =>
    if isRight then hasRawPi (evalBlankL c.tape.left) (evalTrieBlank 10 (rawRoot true q.val) (c.tape.head >> c.tape.right)) = true
    else hasRawPi (stepLNat (evalBlankL c.tape.left) c.tape.head) (evalTrieBlank 10 (rawRoot false q.val) c.tape.right) = true

private theorem use_step_trie {d isRight : Bool} {b w : Fin 2} {u1 u2 : ℕ}
    (hchk : chkStepTrie d b.val w.val isRight u1 u2 = true)
    (lq : ℕ) (hlq : lq < 39) (r : ListBlank (Fin 2))
    (h1 : hasRawPi (if d then lq else stepLNat lq b) (evalTrieBlank 10 u1 r) = true) :
    hasRawPi (if isRight then stepLNat lq w else lq) (evalTrieBlank 10 u2 r) = true := by
  have hq := (allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 u1 u2 _ r hchk) lq hlq
  rw [stepLNatNat_eq lq b, stepLNatNat_eq lq w] at hq
  simp only [h1, Bool.not_true, Bool.false_or] at hq; exact hq

private theorem step_preserves_dirInv {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)}
    (hinv : dirInv d c) (hstep : step tm794 c = some c') :
    ∃ d' : Bool, dirInv d' c' ∧ gsStepMoveDir tm794 c = some (if d' then Dir.right else Dir.left) := by
  rcases c with ⟨mq, ⟨b, l, r⟩⟩
  cases mq with
  | none => exact False.elim hinv
  | some q =>
    cases d with
    | false =>
      simp only [dirInv, Bool.false_eq_true, ↓reduceIte] at hinv
      match q, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        exact use_step_trie (d := false) (isRight := true) (b := 0) (w := 1) snd0_0 (evalBlankL l) (evalBlankL_lt l) r hinv
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        exact use_step_trie (d := false) (isRight := true) (b := 1) (w := 0) snd0_1 (evalBlankL l) (evalBlankL_lt l) r hinv
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have h2 := use_step_trie (d := false) (isRight := false) (b := 0) (w := 1) snd0_2 (evalBlankL l) (evalBlankL_lt l) r hinv
        have hch : trieRight 66 = 65 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 66 < 168), hch] using h2
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have h2 := use_step_trie (d := false) (isRight := false) (b := 1) (w := 1) snd0_3 (evalBlankL l) (evalBlankL_lt l) r hinv
        have hch : trieRight 61 = 60 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 61 < 168), hch] using h2
      | ⟨2, _⟩, ⟨0, _⟩ => simp [step, tm794] at hstep
      | ⟨2, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have h2 := use_step_trie (d := false) (isRight := false) (b := 1) (w := 1) snd0_4 (evalBlankL l) (evalBlankL_lt l) r hinv
        have hch : trieRight 76 = 75 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 76 < 168), hch] using h2
      | ⟨3, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        exact use_step_trie (d := false) (isRight := true) (b := 0) (w := 1) snd0_5 (evalBlankL l) (evalBlankL_lt l) r hinv
      | ⟨3, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        exact use_step_trie (d := false) (isRight := true) (b := 1) (w := 0) snd0_6 (evalBlankL l) (evalBlankL_lt l) r hinv
      | ⟨4, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        exact use_step_trie (d := false) (isRight := true) (b := 0) (w := 1) snd0_7 (evalBlankL l) (evalBlankL_lt l) r hinv
      | ⟨4, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have h2 := use_step_trie (d := false) (isRight := false) (b := 1) (w := 0) snd0_8 (evalBlankL l) (evalBlankL_lt l) r hinv
        have hch : trieLeft 109 = 108 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_0 (by decide : 109 < 168), hch] using h2
      | ⟨5, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have h2 := use_step_trie (d := false) (isRight := false) (b := 0) (w := 1) snd0_9 (evalBlankL l) (evalBlankL_lt l) r hinv
        have hch : trieRight 93 = 92 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 93 < 168), hch] using h2
      | ⟨5, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have h2 := use_step_trie (d := false) (isRight := false) (b := 1) (w := 0) snd0_10 (evalBlankL l) (evalBlankL_lt l) r hinv
        have hch : trieLeft 76 = 70 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_0 (by decide : 76 < 168), hch] using h2
    | true =>
      simp only [dirInv, ↓reduceIte] at hinv
      match q, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieLeft 119 = 113 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 113 r) = true := by
          simpa [rawRoot, show (⟨0, by decide⟩ : Fin 2) = (0 : Fin 2) from rfl, evalTrieBlank_10_cons_0 (by decide : 119 < 168), hch1] using hinv
        exact use_step_trie (d := true) (isRight := true) (b := 0) (w := 1) snd1_0 (evalBlankL l) (evalBlankL_lt l) r hinv'
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieRight 119 = 118 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 118 r) = true := by
          simpa [rawRoot, show (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) from rfl, evalTrieBlank_10_cons_1 (by decide : 119 < 168), hch1] using hinv
        exact use_step_trie (d := true) (isRight := true) (b := 1) (w := 0) snd1_1 (evalBlankL l) (evalBlankL_lt l) r hinv'
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieLeft 123 = 122 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 122 r) = true := by
          simpa [rawRoot, show (⟨0, by decide⟩ : Fin 2) = (0 : Fin 2) from rfl, evalTrieBlank_10_cons_0 (by decide : 123 < 168), hch1] using hinv
        have h2 := use_step_trie (d := true) (isRight := false) (b := 0) (w := 1) snd1_2 (evalBlankL l) (evalBlankL_lt l) r hinv'
        have hch2 : trieRight 66 = 65 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 66 < 168), hch2] using h2
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieRight 123 = 2 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 2 r) = true := by
          simpa [rawRoot, show (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) from rfl, evalTrieBlank_10_cons_1 (by decide : 123 < 168), hch1] using hinv
        have h2 := use_step_trie (d := true) (isRight := false) (b := 1) (w := 1) snd1_3 (evalBlankL l) (evalBlankL_lt l) r hinv'
        have hch2 : trieRight 61 = 60 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 61 < 168), hch2] using h2
      | ⟨2, _⟩, ⟨0, _⟩ => simp [step, tm794] at hstep
      | ⟨2, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieRight 58 = 58 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 58 r) = true := by
          simpa [rawRoot, show (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) from rfl, evalTrieBlank_10_cons_1 (by decide : 58 < 168), hch1] using hinv
        have h2 := use_step_trie (d := true) (isRight := false) (b := 1) (w := 1) snd1_4 (evalBlankL l) (evalBlankL_lt l) r hinv'
        have hch2 : trieRight 76 = 75 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 76 < 168), hch2] using h2
      | ⟨3, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieLeft 145 = 126 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 126 r) = true := by
          simpa [rawRoot, show (⟨0, by decide⟩ : Fin 2) = (0 : Fin 2) from rfl, evalTrieBlank_10_cons_0 (by decide : 145 < 168), hch1] using hinv
        exact use_step_trie (d := true) (isRight := true) (b := 0) (w := 1) snd1_5 (evalBlankL l) (evalBlankL_lt l) r hinv'
      | ⟨3, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieRight 145 = 144 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 144 r) = true := by
          simpa [rawRoot, show (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) from rfl, evalTrieBlank_10_cons_1 (by decide : 145 < 168), hch1] using hinv
        exact use_step_trie (d := true) (isRight := true) (b := 1) (w := 0) snd1_6 (evalBlankL l) (evalBlankL_lt l) r hinv'
      | ⟨4, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte, evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieLeft 167 = 161 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 161 r) = true := by
          simpa [rawRoot, show (⟨0, by decide⟩ : Fin 2) = (0 : Fin 2) from rfl, evalTrieBlank_10_cons_0 (by decide : 167 < 168), hch1] using hinv
        exact use_step_trie (d := true) (isRight := true) (b := 0) (w := 1) snd1_7 (evalBlankL l) (evalBlankL_lt l) r hinv'
      | ⟨4, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieRight 167 = 166 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 166 r) = true := by
          simpa [rawRoot, show (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) from rfl, evalTrieBlank_10_cons_1 (by decide : 167 < 168), hch1] using hinv
        have h2 := use_step_trie (d := true) (isRight := false) (b := 1) (w := 0) snd1_8 (evalBlankL l) (evalBlankL_lt l) r hinv'
        have hch2 : trieLeft 109 = 108 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_0 (by decide : 109 < 168), hch2] using h2
      | ⟨5, _⟩, ⟨0, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieLeft 58 = 58 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 58 r) = true := by
          simpa [rawRoot, show (⟨0, by decide⟩ : Fin 2) = (0 : Fin 2) from rfl, evalTrieBlank_10_cons_0 (by decide : 58 < 168), hch1] using hinv
        have h2 := use_step_trie (d := true) (isRight := false) (b := 0) (w := 1) snd1_9 (evalBlankL l) (evalBlankL_lt l) r hinv'
        have hch2 : trieRight 93 = 92 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_1 (by decide : 93 < 168), hch2] using h2
      | ⟨5, _⟩, ⟨1, _⟩ =>
        simp only [step, tm794, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]
        have hch1 : trieRight 58 = 58 := rfl
        have hinv' : hasRawPi (evalBlankL l) (evalTrieBlank 10 58 r) = true := by
          simpa [rawRoot, show (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) from rfl, evalTrieBlank_10_cons_1 (by decide : 58 < 168), hch1] using hinv
        have h2 := use_step_trie (d := true) (isRight := false) (b := 1) (w := 0) snd1_10 (evalBlankL l) (evalBlankL_lt l) r hinv'
        have hch2 : trieLeft 76 = 70 := rfl
        simpa [rawRoot, evalTrieBlank_10_cons_0 (by decide : 76 < 168), hch2] using h2

private theorem bind_step_iter_none : ∀ k : ℕ, (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step tm794))^[k] none = none
  | 0 => rfl | k + 1 => by rw [Function.iterate_succ_apply]; exact bind_step_iter_none k
private theorem multiStep_succ_left (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) :
    multiStep tm794 c (k + 1) = match step tm794 c with | none => none | some c1 => multiStep tm794 c1 k := by
  change (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step tm794))^[k + 1] (some c) = _
  rw [Function.iterate_succ_apply]
  change (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step tm794))^[k] (step tm794 c) = _
  cases step tm794 c with | none => exact bind_step_iter_none k | some _ => rfl
private theorem multiStep_succ_split {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h : multiStep tm794 c (k + 1) = some c') :
    ∃ c_mid, multiStep tm794 c k = some c_mid ∧ step tm794 c_mid = some c' := by
  induction k generalizing c with
  | zero => exact ⟨c, rfl, by simpa [multiStep_succ_left, multiStep] using h⟩
  | succ _ ih =>
    rw [multiStep_succ_left] at h
    cases hs : step tm794 c with
    | none => simp only [hs] at h; cases h
    | some _ => rw [hs] at h; rcases ih h with ⟨c_mid, h1, h2⟩; exact ⟨c_mid, by rw [multiStep_succ_left, hs]; exact h1, h2⟩
private theorem multiStep_exists_dirInv : ∀ {k : ℕ} {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)},
    dirInv d c → multiStep tm794 c k = some c' → ∃ d', dirInv d' c'
  | 0, d, _, _, hinv, h => by simp [multiStep] at h; subst h; exact ⟨d, hinv⟩
  | _ + 1, _, c, _, hinv, h => by
    rw [multiStep_succ_left] at h
    cases hs : step tm794 c with
    | none => simp only [hs] at h; cases h
    | some _ => rw [hs] at h; rcases step_preserves_dirInv hinv hs with ⟨_, hinv1, _⟩; exact multiStep_exists_dirInv hinv1 h
private theorem multiStep_preserves_dirInv {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hinv : dirInv d c) (hms : multiStep tm794 c k = some c')
    (d_final : Bool) (hdir : GSFinalStepDir tm794 c k (if d_final then Dir.right else Dir.left)) :
    dirInv d_final c' := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq] at hms; rcases multiStep_succ_split hms with ⟨c_prev, hprev, hstep⟩
  rcases hdir with ⟨c_prev2, hprev2, hmove⟩
  have heq : c_prev2 = c_prev := Option.some.inj (hprev2.symm.trans hprev); subst heq
  rcases multiStep_exists_dirInv hinv hprev with ⟨_, hinv_prev⟩
  rcases step_preserves_dirInv hinv_prev hstep with ⟨d', hinv', hmove'⟩
  have hdeq : (if d' then Dir.right else Dir.left) = (if d_final then Dir.right else Dir.left) :=
    Option.some.inj (hmove'.symm.trans hmove)
  cases d' <;> cases d_final <;> first | exact hinv' | simp at hdeq

-- Section D: Exact Bridge `evalOneSidedDfa ↔ dirInv` & `evalOneSidedValid_of_step`
private def chkModeSeedEq (m : StackMode) (shift1 : Bool) : Bool :=
  chkTrieImp 10 (modeRoot m) (modeRoot m) (fun pi _ =>
    allLt 6 39 (fun q =>
      let idx := modeSeedOfPi m pi
      let a := bitAt39 (accMaskLo idx) (accMaskHi idx) q
      let b := hasRawPi (if shift1 then stepL1Nat q else q) pi
      if a then b else !b))

private theorem seed_eq_mDR0 : chkModeSeedEq .mDR0 false = true := rfl
private theorem seed_eq_mDR1 : chkModeSeedEq .mDR1 true  = true := rfl
private theorem seed_eq_mER  : chkModeSeedEq .mER  false = true := rfl
private theorem seed_eq_mBL  : chkModeSeedEq .mBL  false = true := rfl
private theorem seed_eq_mCL  : chkModeSeedEq .mCL  true  = true := rfl
private theorem seed_eq_mFL  : chkModeSeedEq .mFL  false = true := rfl
private theorem mask_dead_false_chk : allLt 6 37 (fun idx => !(bitAt39 (accMaskLo idx) (accMaskHi idx) 19)) = true := rfl
private theorem raw_dead_false_chk : allLt 6 59 (fun pi => !(hasRawPi 19 pi)) = true := rfl
private theorem hasRawPi_dead_false {pi : ℕ} (hpi : pi < 59) : hasRawPi 19 pi = false := by
  have h := (allLt_iff 6 59 (by decide) _).mp raw_dead_false_chk pi hpi
  cases hb : hasRawPi 19 pi with | false => rfl | true => rw [hb] at h; cases h
private theorem evalTrieBlank_lt_59 (u : ℕ) (r : ListBlank (Fin 2)) (hu : u < 168) : evalTrieBlank 10 u r < 59 := by
  have hgo : ∀ fuel u (r : ListBlank (Fin 2)), trieDepthOk fuel u = true → evalTrieBlank fuel u r < 59 := by
    intro fuel; induction fuel with
    | zero => intro u r h; exact Nat.blt_eq.mp h
    | succ f ih =>
      intro u r h
      by_cases hu : Nat.blt u 59 = true
      · rw [evalTrieBlank_leaf (Nat.blt_eq.mp hu)]; exact Nat.blt_eq.mp hu
      · unfold trieDepthOk at h; rw [if_neg hu, Bool.and_eq_true] at h
        conv_lhs => unfold evalTrieBlank; rw [if_neg hu]
        match r.head with | ⟨0, _⟩ => exact ih (trieLeft u) r.tail h.1 | ⟨1, _⟩ => exact ih (trieRight u) r.tail h.2
  exact hgo 10 u r ((allLt_iff 8 168 (by decide) _).mp trie_depth_le_10_chk u hu)

private theorem f1_5_rej_mDR1 : chkTrieImp 10 (modeRoot .mDR1) (modeRoot .mDR1) (fun pi _ => allLt 6 39 (fun q => !(hasRawPi (stepL1Nat (iterNat stepL1Nat 5 q)) pi))) = true := rfl
private theorem f1_5_rej_mER  : chkTrieImp 10 (modeRoot .mER)  (modeRoot .mER)  (fun pi _ => allLt 6 39 (fun q => !(hasRawPi (iterNat stepL1Nat 5 q) pi))) = true := rfl
private theorem f1_5_rej_mBL  : chkTrieImp 10 (modeRoot .mBL)  (modeRoot .mBL)  (fun pi _ => allLt 6 39 (fun q => !(hasRawPi (iterNat stepL1Nat 5 q) pi))) = true := rfl
private theorem f1_5_rej_mCL  : chkTrieImp 10 (modeRoot .mCL)  (modeRoot .mCL)  (fun pi _ => allLt 6 39 (fun q => !(hasRawPi (stepL1Nat (iterNat stepL1Nat 5 q)) pi))) = true := rfl
private theorem f1_5_rej_mFL  : chkTrieImp 10 (modeRoot .mFL)  (modeRoot .mFL)  (fun pi _ => allLt 6 39 (fun q => !(hasRawPi (iterNat stepL1Nat 5 q) pi))) = true := rfl

private theorem dirInv_evalCfg_eq_raw (s : SState) :
    dirInv (modeIsRight s.mode) (evalStackCfg s) ↔
      hasRawPi (match s.mode with | .mDR1 | .mCL => stepL1Nat (evalBlankL (eL s.L)) | _ => evalBlankL (eL s.L))
        (evalTrieBlank 10 (modeRoot s.mode) (eR s.R)) = true := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mDR0 => simp only [dirInv, modeIsRight, evalStackCfg, ↓reduceIte, modeRoot]; rw [ListBlank.cons_head_tail]; rfl
  | mDR1 => simp only [dirInv, modeIsRight, evalStackCfg, ↓reduceIte, modeRoot, lb_append_cons, lb_append_nil, evalBlankL_cons]; rw [ListBlank.cons_head_tail]; rfl
  | mER  => simp only [dirInv, modeIsRight, evalStackCfg, ↓reduceIte, modeRoot]; rw [ListBlank.cons_head_tail]; rfl
  | mBL  => simp only [dirInv, modeIsRight, evalStackCfg, Bool.false_eq_true, ↓reduceIte, modeRoot]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]; rfl
  | mCL  => simp only [dirInv, modeIsRight, evalStackCfg, Bool.false_eq_true, ↓reduceIte, modeRoot, lb_append_cons, lb_append_nil]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
  | mFL  => simp only [dirInv, modeIsRight, evalStackCfg, Bool.false_eq_true, ↓reduceIte, modeRoot]; rw [← evalBlankL_cons, ListBlank.cons_head_tail]; rfl

private theorem dfaL_eq_raw_of_noBigL1 (s : SState) (hvR : validCanonR s.R = true) (hL : noBigL1 s.L) :
    evalOneSidedDfa dfaL s.mode s.L s.R =
      hasRawPi (match s.mode with | .mDR1 | .mCL => stepL1Nat (evalBlankL (eL s.L)) | _ => evalBlankL (eL s.L))
        (evalTrieBlank 10 (modeRoot s.mode) (eR s.R)) := by
  rcases s with ⟨m, L, R⟩
  have hseed := dfaSeedL_val_eq m R hvR
  change bitAt39 (accMaskLo (dfaL.seed m ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(R.drop 4).isEmpty)).val)
    (accMaskHi (dfaL.seed m ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(R.drop 4).isEmpty)).val)
    (L.foldr (fun f q => dfaL.step q (f.1, tagWordStackCount f.2)) (0 : Fin 39)).val = _
  rw [hseed, dfaL_foldr_val_of_noBigL1 L hL]
  have hq := evalBlankL_lt (eL L)
  cases m with
  | mDR0 => exact (boolEq_eq_true_iff _ _).mp ((allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) seed_eq_mDR0) _ hq)
  | mDR1 => exact (boolEq_eq_true_iff _ _).mp ((allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) seed_eq_mDR1) _ hq)
  | mER  => exact (boolEq_eq_true_iff _ _).mp ((allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) seed_eq_mER)  _ hq)
  | mBL  => exact (boolEq_eq_true_iff _ _).mp ((allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) seed_eq_mBL)  _ hq)
  | mCL  => exact (boolEq_eq_true_iff _ _).mp ((allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) seed_eq_mCL)  _ hq)
  | mFL  => exact (boolEq_eq_true_iff _ _).mp ((allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) seed_eq_mFL)  _ hq)

private theorem dirInv_of_dfaL {s : SState} (hvR : validCanonR s.R = true)
    (hdfa : evalOneSidedDfa dfaL s.mode s.L s.R = true) : dirInv (modeIsRight s.mode) (evalStackCfg s) := by
  by_cases hL : noBigL1 s.L
  · rw [dirInv_evalCfg_eq_raw, ← dfaL_eq_raw_of_noBigL1 s hvR hL]; exact hdfa
  · exfalso
    have hdead := dfaL_foldr_dead_of_not_noBigL1 s.L hL
    have hpi_lt := evalTrieBlank_lt_59 _ (eR s.R) (modeRoot_lt s.mode)
    have hseed_lt_chk : allLt 6 59 (fun pi => Nat.blt (piToSeed0 pi) 37 && Nat.blt (piToSeed1 pi) 37) = true := rfl
    have hseed_lt : modeSeedOfPi s.mode (evalTrieBlank 10 (modeRoot s.mode) (eR s.R)) < 37 := by
      have h := (allLt_iff 6 59 (by decide) _).mp hseed_lt_chk _ hpi_lt
      simp only [Bool.and_eq_true, Nat.blt_eq] at h; cases hm : s.mode <;> rw [hm] at h <;> first | exact h.1 | exact h.2
    have hseed := dfaSeedL_val_eq s.mode s.R hvR
    change bitAt39 (accMaskLo (dfaL.seed s.mode ((s.R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(s.R.drop 4).isEmpty)).val)
      (accMaskHi (dfaL.seed s.mode ((s.R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(s.R.drop 4).isEmpty)).val)
      (s.L.foldr (fun f q => dfaL.step q (f.1, tagWordStackCount f.2)) (0 : Fin 39)).val = true at hdfa
    rw [hseed, hdead] at hdfa
    have hfalse := (allLt_iff 6 37 (by decide) _).mp mask_dead_false_chk _ hseed_lt
    rw [hdfa] at hfalse; cases hfalse

private theorem dfaL_of_dirInv {s : SState}
    (hvL : validCanonL s.L = true) (hvR : validCanonR s.R = true)
    (hheadL : headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hinv : dirInv (modeIsRight s.mode) (evalStackCfg s)) : evalOneSidedDfa dfaL s.mode s.L s.R = true := by
  by_cases hL : noBigL1 s.L
  · rw [dfaL_eq_raw_of_noBigL1 s hvR hL]; exact (dirInv_evalCfg_eq_raw s).mp hinv
  · exfalso
    have hraw := (dirInv_evalCfg_eq_raw s).mp hinv
    have hpi_lt := evalTrieBlank_lt_59 _ (eR s.R) (modeRoot_lt s.mode)
    rcases evalBlankL_buried_L1_ge4_dead s.L hvL hL with hdead | ⟨rest, hLeq⟩
    · rw [hdead] at hraw
      cases hm : s.mode <;> rw [hm] at hraw hpi_lt <;> dsimp only at hraw
      · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
      · rw [dfa_dead_loop1, hasRawPi_dead_false hpi_lt] at hraw; cases hraw
      · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
      · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
      · rw [dfa_dead_loop1, hasRawPi_dead_false hpi_lt] at hraw; cases hraw
      · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
    · rcases s with ⟨m, L, R⟩; dsimp only at hLeq hheadL hraw; subst hLeq
      have hf5 : evalBlankL (eL ((.L1, 4) :: rest)) = iterNat stepL1Nat 5 (evalBlankL (eL rest)) := by
        change evalBlankL ((specL.word .L1 ^ 5) +> eL rest) = _; rw [evalBlankL_append_pow_word .L1, stepLWord_L1_eq]
      rw [hf5] at hraw
      cases m with
      | mDR0 => simp [headOkL] at hheadL
      | mDR1 => have h := (allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) f1_5_rej_mDR1) _ (evalBlankL_lt (eL rest)); rw [hraw] at h; cases h
      | mER  => have h := (allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) f1_5_rej_mER)  _ (evalBlankL_lt (eL rest)); rw [hraw] at h; cases h
      | mBL  => have h := (allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) f1_5_rej_mBL)  _ (evalBlankL_lt (eL rest)); rw [hraw] at h; cases h
      | mCL  => have h := (allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) f1_5_rej_mCL)  _ (evalBlankL_lt (eL rest)); rw [hraw] at h; cases h
      | mFL  => have h := (allLt_iff 6 39 (by decide) _).mp (chkTrieImp_sound 10 _ _ _ (eR R) f1_5_rej_mFL)  _ (evalBlankL_lt (eL rest)); rw [hraw] at h; cases h

theorem evalOneSidedDfa_of_multiStep {s s' : GuardedStackState StackMode TokL TokR} {k : ℕ}
    (hk : 1 ≤ k) (hvR : validCanonR s.R = true) (hdfa : evalOneSidedDfa dfaL s.mode s.L s.R = true)
    (hms : multiStep tm794 (evalStackCfg s) k = some (evalStackCfg s'))
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k (if modeIsRight s'.mode then Dir.right else Dir.left))
    (hvL' : validCanonL s'.L = true) (hvR' : validCanonR s'.R = true)
    (hheadL' : headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) :
    evalOneSidedDfa dfaL s'.mode s'.L s'.R = true :=
  dfaL_of_dirInv hvL' hvR' hheadL' (multiStep_preserves_dirInv hk (dirInv_of_dfaL hvR hdfa) hms (modeIsRight s'.mode) hdir)

theorem evalOneSidedValid_of_step {s s' : GuardedStackState StackMode TokL TokR} {k : ℕ}
    (hv : evalOneSidedValid guardSpec s = true) (hk : 1 ≤ k)
    (hms : multiStep tm794 (evalStackCfg s) k = some (evalStackCfg s'))
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k (if modeIsRight s'.mode then Dir.right else Dir.left))
    (hvL' : validCanonL s'.L = true) (hvR' : validCanonR s'.R = true)
    (hhL' : headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hhR' : headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) :
    evalOneSidedValid guardSpec s' = true :=
  evalOneSidedValid_of_parts hhL' hhR' hvL' hvR'
    (evalOneSidedDfa_of_multiStep hk (validCanonR_of_evalOneSidedValid hv) (dfaOk_of_evalOneSidedValid hv) hms hdir hvL' hvR' hhL')

-- Section E: True Cantor Nowhere-Density (`IsTrulyNowhereDenseFamily`, `NoFactor [1,1,1,1,1,1]`)
private theorem lb_split_at (t : ListBlank (Fin 2)) : ∀ n : ℕ,
    ∃ (p : List (Fin 2)) (rest : ListBlank (Fin 2)),
      p.length = n ∧ p +> rest = t ∧ ∀ j : ℕ, rest.nth j = t.nth (n + j)
  | 0 => ⟨[], t, rfl, rfl, fun j => by simp⟩
  | n + 1 => by
    rcases lb_split_at t.tail n with ⟨p, rest, hp, htail, hnth⟩
    refine ⟨t.head :: p, rest, by simp [hp], ?_, ?_⟩
    · rw [lb_append_cons, htail, ListBlank.cons_head_tail]
    · intro j; rw [hnth j, Nat.succ_add, ListBlank.nth_succ]

theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GuardedStackState StackMode TokL TokR => evalOneSidedValid guardSpec s = true)
      (fun s : GuardedStackState StackMode TokL TokR => encGuardedHalf specL s.L) := by
  intro _ _ n
  refine ⟨[1, 1, 1, 1, 1, 1], by decide, fun s' hv' ⟨_, hext⟩ => ?_⟩
  dsimp only at hv' hext
  have hvR := validCanonR_of_evalOneSidedValid hv'
  have hdfa := dfaOk_of_evalOneSidedValid hv'
  have hraw := (dirInv_evalCfg_eq_raw s').mp (dirInv_of_dfaL hvR hdfa)
  have hpi_lt := evalTrieBlank_lt_59 _ (eR s'.R) (modeRoot_lt s'.mode)
  have hne : evalBlankL (eL s'.L) ≠ 19 := by
    intro heq; rw [heq] at hraw
    cases hm : s'.mode <;> rw [hm] at hraw hpi_lt <;> dsimp only at hraw
    · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
    · rw [dfa_dead_loop1, hasRawPi_dead_false hpi_lt] at hraw; cases hraw
    · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
    · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
    · rw [dfa_dead_loop1, hasRawPi_dead_false hpi_lt] at hraw; cases hraw
    · rw [hasRawPi_dead_false hpi_lt] at hraw; cases hraw
  rcases lb_split_at (eL s'.L) n with ⟨p, rest, _, hsplit, hnth⟩
  have h0 : rest.head = 1 := by rw [← ListBlank.nth_zero, hnth 0]; exact hext 0 (by decide)
  have h1 : rest.tail.head = 1 := by rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, hnth 1]; exact hext 1 (by decide)
  have h2 : rest.tail.tail.head = 1 := by rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 2]; exact hext 2 (by decide)
  have h3 : rest.tail.tail.tail.head = 1 := by rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 3]; exact hext 3 (by decide)
  have h4 : rest.tail.tail.tail.tail.head = 1 := by rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 4]; exact hext 4 (by decide)
  have h5 : rest.tail.tail.tail.tail.tail.head = 1 := by rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 5]; exact hext 5 (by decide)
  set tail6 := rest.tail.tail.tail.tail.tail.tail
  have hrest : rest = ListBlank.cons (1 : Fin 2) (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 tail6))))) := by
    have c0 := (ListBlank.cons_head_tail rest).symm
    have c1 := (ListBlank.cons_head_tail rest.tail).symm
    have c2 := (ListBlank.cons_head_tail rest.tail.tail).symm
    have c3 := (ListBlank.cons_head_tail rest.tail.tail.tail).symm
    have c4 := (ListBlank.cons_head_tail rest.tail.tail.tail.tail).symm
    have c5 := (ListBlank.cons_head_tail rest.tail.tail.tail.tail.tail).symm
    rw [h0] at c0; rw [h1] at c1; rw [h2] at c2; rw [h3] at c3; rw [h4] at c4; rw [h5] at c5
    rw [c0, c1, c2, c3, c4, c5]
  have hev_rest : evalBlankL rest = 19 := by
    rw [hrest]; simp only [evalBlankL_cons]
    exact Nat.eq_of_beq_eq_true ((allLt_iff 6 39 (by decide) _).mp iterL_f1_6_dead_chk (evalBlankL tail6) (evalBlankL_lt tail6))
  exact hne (by rw [← hsplit]; exact evalBlankL_dead_append p rest hev_rest)

end BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD
