/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Word-Run Stack Reduction Lemmas (`WordRunReduction.Common`)

Shared word-run stack encoding identities, Kraft–McMillan nowhere-density
theorems, frame-progress lemmas, and ratio walk helpers used by `BB(6)`
`HasWordRunReduction` proofs.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.WordRunReduction

@[scoped simp]
theorem encRegs_zero {Γ Tok : Type*} [Inhabited Γ]
    (spec : WordStackSpec Γ Tok 0) (regs : Fin 0 → ℕ) :
    encRegs spec regs = spec.base +> default := rfl

@[scoped simp]
theorem encHalf_nil {Γ Tok : Type*} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) :
    encHalf spec regs [] = encRegs spec regs := rfl

@[scoped simp]
theorem encHalf_cons {Γ Tok : Type*} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ)
    (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) :
    encHalf spec regs ((t, d) :: rest) =
      ((spec.word t) ^ (spec.stride t * d + spec.offset t)) +> encHalf spec regs rest := rfl

@[scoped simp]
theorem iterWordMacro_zero {S : Type*} (stepMacro : S → Option S) (s : S) :
    iterWordMacro stepMacro 0 s = some s := rfl

@[scoped simp]
theorem iterWordMacro_succ {S : Type*} (stepMacro : S → Option S) (k : ℕ) (s : S) :
    iterWordMacro stepMacro (k + 1) s = (stepMacro s).bind (iterWordMacro stepMacro k) := by
  cases h : stepMacro s <;> simp [iterWordMacro, h]

theorem iterWordMacro_add {S : Type*} (stepMacro : S → Option S) :
    ∀ (m n : ℕ) (s : S),
      iterWordMacro stepMacro (m + n) s =
        (iterWordMacro stepMacro m s).bind (iterWordMacro stepMacro n)
  | 0, n, s => by simp [iterWordMacro]
  | m + 1, n, s => by
      rw [Nat.succ_add, iterWordMacro, iterWordMacro]
      cases stepMacro s with
      | none => rfl
      | some s' => exact iterWordMacro_add stepMacro m n s'

-- ============================================================================
-- 2. Kernel Anti-Tautology Theorem 1a: Kraft–McMillan Strict Non-Surjectivity
-- ============================================================================

section KraftNonSurjective

private theorem takeBlank_eq_take {Γ : Type*} [Inhabited Γ] :
    ∀ (m n : ℕ) (lb : ListBlank Γ), m ≤ n →
      WordRunStack.takeBlank m lb = (WordRunStack.takeBlank n lb).take m
  | 0, _, _, _ => rfl
  | m + 1, 0, _, h => nomatch h
  | m + 1, n + 1, lb, h => by
      simp only [WordRunStack.takeBlank, List.take_succ_cons]
      rw [takeBlank_eq_take m n lb.tail (Nat.le_of_succ_le_succ h)]

private theorem takeBlank_congr_of_le {Γ : Type*} [Inhabited Γ]
    {m n : ℕ} {lb₁ lb₂ : ListBlank Γ} (hmn : m ≤ n)
    (heq : WordRunStack.takeBlank n lb₁ = WordRunStack.takeBlank n lb₂) :
    WordRunStack.takeBlank m lb₁ = WordRunStack.takeBlank m lb₂ := by
  rw [takeBlank_eq_take m n lb₁ hmn, takeBlank_eq_take m n lb₂ hmn, heq]

private theorem takeBlank_append_of_le {Γ : Type*} [Inhabited Γ] :
    ∀ (u : List Γ) (n : ℕ) (lb : ListBlank Γ),
      n ≤ u.length → WordRunStack.takeBlank n (u +> lb) = u.take n
  | _, 0, _, _ => rfl
  | [], _ + 1, _, h => nomatch h
  | a :: us, n + 1, lb, h => by
      simp only [List.length_cons] at h
      simp only [ListBlank.append, WordRunStack.takeBlank, ListBlank.head_cons, ListBlank.tail_cons,
        List.take_succ_cons]
      rw [takeBlank_append_of_le us n lb (Nat.le_of_succ_le_succ h)]

private theorem takeBlank_append_of_ge {Γ : Type*} [Inhabited Γ] :
    ∀ (u : List Γ) (n : ℕ) (lb : ListBlank Γ),
      u.length ≤ n →
        WordRunStack.takeBlank n (u +> lb) = u ++ WordRunStack.takeBlank (n - u.length) lb
  | [], n, lb, _ => by simp [ListBlank.append]
  | a :: us, 0, _, h => nomatch h
  | a :: us, n + 1, lb, h => by
      simp only [List.length_cons] at h
      have hle : us.length ≤ n := Nat.le_of_succ_le_succ h
      have hsub : n + 1 - (us.length + 1) = n - us.length :=
        Nat.succ_sub_succ_eq_sub n us.length
      simp only [ListBlank.append, WordRunStack.takeBlank, ListBlank.head_cons, ListBlank.tail_cons,
        List.cons_append, List.length_cons, hsub]
      rw [takeBlank_append_of_ge us n lb hle]

@[scoped simp]
theorem pow_one_list {Γ : Type*} (w : List Γ) : w ^ 1 = w := by
  change w ++ [] = w
  exact List.append_nil w

theorem list_pow_length {Γ : Type*} (w : List Γ) :
    ∀ r : ℕ, (w ^ r).length = w.length * r
  | 0 => rfl
  | r + 1 => by
      change (w ++ (w ^ r)).length = w.length * (r + 1)
      rw [List.length_append, list_pow_length w r]
      ring

theorem list_pow_split {Γ : Type*} (w : List Γ) :
    ∀ m k : ℕ, w ^ (m + k) = w ^ m ++ w ^ k
  | 0, k => by rw [Nat.zero_add]; rfl
  | m + 1, k => by
      rw [Nat.succ_add]
      change w ++ (w ^ (m + k)) = (w ++ (w ^ m)) ++ (w ^ k)
      rw [list_pow_split w m k, List.append_assoc]

theorem list_pow_mul {Γ : Type*} (w : List Γ) (a : ℕ) :
    ∀ k : ℕ, (w ^ a) ^ k = w ^ (a * k)
  | 0 => by simp
  | k + 1 => by
      rw [Counter.pow_succ_list, list_pow_mul w a k,
        show a * (k + 1) = a + a * k by ring, list_pow_split]


private theorem takeBlank_pow_clamp {Γ : Type*} [Inhabited Γ]
    (w : List Γ) (hw : 1 ≤ w.length) (r n : ℕ) (lb₁ lb₂ : ListBlank Γ)
    (htail : WordRunStack.takeBlank n lb₁ = WordRunStack.takeBlank n lb₂) :
    WordRunStack.takeBlank n ((w ^ r) +> lb₁) =
      WordRunStack.takeBlank n ((w ^ min r n) +> lb₂) := by
  by_cases hrn : n ≤ r
  · have hmin : min r n = n := Nat.min_eq_right hrn
    rw [hmin]
    have hsplit : r = n + (r - n) := (Nat.add_sub_of_le hrn).symm
    have hlen : n ≤ (w ^ n).length := by
      rw [list_pow_length]
      nlinarith
    rw [hsplit, list_pow_split, WordRunStack.append_assoc_blank,
      takeBlank_append_of_le (w ^ n) n _ hlen,
      takeBlank_append_of_le (w ^ n) n _ hlen]
  · have hlt : r < n := Nat.lt_of_not_ge hrn
    have hmin : min r n = r := Nat.min_eq_left (Nat.le_of_lt hlt)
    rw [hmin]
    by_cases hlen : n ≤ (w ^ r).length
    · rw [takeBlank_append_of_le (w ^ r) n lb₁ hlen,
        takeBlank_append_of_le (w ^ r) n lb₂ hlen]
    · have hge : (w ^ r).length ≤ n := Nat.le_of_not_ge hlen
      rw [takeBlank_append_of_ge (w ^ r) n lb₁ hge,
        takeBlank_append_of_ge (w ^ r) n lb₂ hge]
      rw [takeBlank_congr_of_le (Nat.sub_le n (w ^ r).length) htail]

private theorem takeBlank_encRegsAux_clamp {Γ : Type*} [Inhabited Γ] :
    ∀ (m : ℕ) (rw : Fin m → List Γ) (_hpos : ∀ i, 1 ≤ (rw i).length)
      (r : Fin m → ℕ) (n : ℕ) (tail : ListBlank Γ),
      WordRunStack.takeBlank n (encRegsAux m rw r tail) =
        WordRunStack.takeBlank n (encRegsAux m rw (fun i => min (r i) n) tail)
  | 0, _, _, _, _, _ => rfl
  | m + 1, rw, hpos, r, n, tail => by
      simp only [encRegsAux]
      exact takeBlank_pow_clamp (rw 0) (hpos 0) (r 0) n _ _
        (takeBlank_encRegsAux_clamp m (fun i => rw i.succ) (fun i => hpos i.succ)
          (fun i => r i.succ) n tail)

/-- Finite enumeration of all clamped `encRegs` tails (`regs i ∈ 0..N`) for `numRegs ≤ 2`. -/
private def enumClampedRegs {Γ : Type*} [Inhabited Γ] :
    (m : ℕ) → (Fin m → List Γ) → ℕ → ListBlank Γ → List (ListBlank Γ)
  | 0, _, _, tail => [tail]
  | m + 1, rw, N, tail =>
      (List.range (N + 1)).flatMap fun v =>
        (enumClampedRegs m (fun i => rw i.succ) N tail).map fun sub =>
          ((rw 0) ^ v) +> sub

private theorem mem_enumClampedRegs {Γ : Type*} [Inhabited Γ] :
    ∀ (m : ℕ) (rw : Fin m → List Γ) (N : ℕ) (tail : ListBlank Γ) (r : Fin m → ℕ),
      (∀ i, r i ≤ N) → encRegsAux m rw r tail ∈ enumClampedRegs m rw N tail
  | 0, _, _, _, _, _ => List.Mem.head _
  | m + 1, rw, N, tail, r, hr => by
      simp only [encRegsAux, enumClampedRegs, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨r 0, Nat.lt_succ_of_le (hr 0),
        encRegsAux m (fun i => rw i.succ) (fun i => r i.succ) tail,
        mem_enumClampedRegs m _ N tail _ (fun i => hr i.succ), rfl⟩

private theorem length_flatMap_le {α β : Type*} (f : α → List β) (B : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx : (f x).length ≤ B := h x (List.Mem.head _)
      have hxs : (xs.flatMap f).length ≤ xs.length * B :=
        length_flatMap_le f B xs (fun y hy => h y (List.Mem.tail _ hy))
      nlinarith

private theorem length_enumClampedRegs_le {Γ : Type*} [Inhabited Γ] :
    ∀ (m : ℕ) (_hm : m ≤ 2) (rw : Fin m → List Γ) (N : ℕ) (tail : ListBlank Γ),
      (enumClampedRegs m rw N tail).length ≤ (N + 1) ^ 2
  | 0, _, _, N, _ => by
      simp only [enumClampedRegs, List.length_singleton]
      calc 1 ≤ (N + 1) * (N + 1) := by nlinarith
        _ = (N + 1) ^ 2 := by ring
  | 1, _, rw, N, tail => by
      have h1 : (enumClampedRegs 1 rw N tail).length ≤ (List.range (N + 1)).length * 1 := by
        apply length_flatMap_le
        intro v _
        simp [enumClampedRegs]
      rw [List.length_range] at h1
      calc (enumClampedRegs 1 rw N tail).length
          ≤ (N + 1) * 1 := h1
        _ ≤ (N + 1) * (N + 1) := by nlinarith
        _ = (N + 1) ^ 2 := by ring
  | 2, _, rw, N, tail => by
      have h2 : (enumClampedRegs 2 rw N tail).length ≤ (List.range (N + 1)).length * (N + 1) := by
        apply length_flatMap_le
        intro v _
        simp only [List.length_map]
        have hsub : (enumClampedRegs 1 (fun i => rw i.succ) N tail).length ≤
            (List.range (N + 1)).length * 1 := by
          apply length_flatMap_le
          intro u _
          simp [enumClampedRegs]
        rw [List.length_range] at hsub
        omega
      rw [List.length_range] at h2
      calc (enumClampedRegs 2 rw N tail).length
          ≤ (N + 1) * (N + 1) := h2
        _ = (N + 1) ^ 2 := by ring
  | m + 3, hm, _, _, _ => by omega

/-- Concatenates a list of words. -/
private def concatWords {Γ : Type*} : List (List Γ) → List Γ
  | [] => []
  | w :: ws => w ++ concatWords ws

private theorem concatWords_append {Γ : Type*} :
    ∀ (ws₁ ws₂ : List (List Γ)), concatWords (ws₁ ++ ws₂) = concatWords ws₁ ++ concatWords ws₂
  | [], _ => rfl
  | w :: ws₁, ws₂ => by
      simp only [List.cons_append, concatWords, List.append_assoc]
      exact congrArg (w ++ ·) (concatWords_append ws₁ ws₂)

private theorem concatWords_replicate {Γ : Type*} (w : List Γ) :
    ∀ m : ℕ, concatWords (List.replicate m w) = w ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [List.replicate_succ, concatWords, pow_succ_list]
      exact congrArg (w ++ ·) (concatWords_replicate w m)

private def expandFrameWords {Γ Tok : Type*} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → List (List Γ)
  | [] => []
  | (t, d) :: rest =>
      List.replicate (spec.stride t * d + spec.offset t) (spec.word t) ++
        expandFrameWords spec rest

private theorem encHalf_eq_concatWords {Γ Tok : Type*} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) :
    ∀ xs : List (Tok × ℕ),
      encHalf spec regs xs = concatWords (expandFrameWords spec xs) +> encRegs spec regs
  | [] => rfl
  | (t, d) :: rest => by
      simp only [encHalf, expandFrameWords, concatWords_append, concatWords_replicate]
      rw [encHalf_eq_concatWords spec regs rest, WordRunStack.append_assoc_blank]

private theorem mem_expandFrameWords {Γ Tok : Type*} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (toks : List Tok) (h_cover : ∀ t, t ∈ toks) :
    ∀ (xs : List (Tok × ℕ)) (w : List Γ),
      w ∈ expandFrameWords spec xs → w ∈ toks.map spec.word
  | [], _, hw => nomatch hw
  | (t, d) :: rest, w, hw => by
      rw [expandFrameWords, List.mem_append] at hw
      rcases hw with hrep | hrest
      · rw [List.mem_replicate] at hrep
        rcases hrep with ⟨_, rfl⟩
        exact List.mem_map.mpr ⟨t, h_cover t, rfl⟩
      · exact mem_expandFrameWords spec toks h_cover rest w hrest

/-- Takes words from `ws` until cumulative symbol length reaches `≥ rem` (or `ws` ends). -/
private def takeWordsUpTo {Γ : Type*} : ℕ → List (List Γ) → List (List Γ)
  | 0, _ => []
  | _ + 1, [] => []
  | rem + 1, w :: ws =>
      if rem + 1 ≤ w.length then [w]
      else w :: takeWordsUpTo (rem + 1 - w.length) ws

private theorem takeWordsUpTo_spec {Γ : Type*} {M : ℕ} (hM : 1 ≤ M) :
    ∀ (ws : List (List Γ)) (rem : ℕ),
      (∀ w ∈ ws, 1 ≤ w.length ∧ w.length ≤ M) →
      (∃ ws₂, ws = takeWordsUpTo rem ws ++ ws₂) ∧
      (∀ w ∈ takeWordsUpTo rem ws, w ∈ ws) ∧
      (takeWordsUpTo rem ws).length ≤ (concatWords (takeWordsUpTo rem ws)).length ∧
      (concatWords (takeWordsUpTo rem ws)).length < rem + M ∧
      (ws = takeWordsUpTo rem ws ∨ rem ≤ (concatWords (takeWordsUpTo rem ws)).length)
  | ws, 0, _ => by
      cases ws <;>
        exact ⟨⟨_, rfl⟩, (fun _ h => nomatch h), le_rfl,
          by simp only [takeWordsUpTo, concatWords, List.length_nil]; omega,
          Or.inr (Nat.zero_le _)⟩
  | [], rem + 1, _ =>
      ⟨⟨[], rfl⟩, (fun _ h => nomatch h), le_rfl,
        by simp only [takeWordsUpTo, concatWords, List.length_nil]; omega,
        Or.inl rfl⟩
  | w :: ws, rem + 1, hws => by
      have hw : 1 ≤ w.length ∧ w.length ≤ M := hws w (List.Mem.head _)
      have hrest : ∀ u ∈ ws, 1 ≤ u.length ∧ u.length ≤ M :=
        fun u hu => hws u (List.Mem.tail _ hu)
      dsimp only [takeWordsUpTo]
      split_ifs with hge
      · refine ⟨⟨ws, rfl⟩, ?_, ?_, ?_, Or.inr ?_⟩
        · intro u hu
          simp only [List.mem_singleton] at hu
          subst hu
          exact List.Mem.head _
        · simp only [List.length_singleton, concatWords, List.append_nil]
          exact hw.1
        · simp only [concatWords, List.append_nil]
          omega
        · simp only [concatWords, List.append_nil]
          exact hge
      · rcases takeWordsUpTo_spec hM ws (rem + 1 - w.length) hrest with
          ⟨⟨ws₂, hsplit⟩, hsub, hlen_ws, hlt_len, hor⟩
        refine ⟨⟨ws₂, congrArg (w :: ·) hsplit⟩, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.Mem.head _
          · exact List.Mem.tail _ (hsub u hu')
        · simp only [List.length_cons, concatWords, List.length_append]
          omega
        · simp only [concatWords, List.length_append]
          omega
        · rcases hor with heq | hrem_le
          · exact Or.inl (congrArg (w :: ·) heq)
          · right
            simp only [concatWords, List.length_append]
            omega

/-- All concatenations of `≤ fuel` words from `W` having exact symbol length `n`. -/
private def wordConcatExact {Γ : Type*} (W : List (List Γ)) : ℕ → ℕ → List (List Γ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 =>
      W.flatMap fun w =>
        if w.length ≤ n + 1 then
          (wordConcatExact W fuel (n + 1 - w.length)).map (w ++ ·)
        else []

private theorem mem_wordConcatExact {Γ : Type*} (W : List (List Γ)) :
    ∀ (ws : List (List Γ)) (fuel n : ℕ),
      (∀ w ∈ ws, w ∈ W ∧ 1 ≤ w.length) →
      ws.length ≤ fuel →
      (concatWords ws).length = n →
      concatWords ws ∈ wordConcatExact W fuel n
  | [], fuel, 0, _, _, _ => by cases fuel <;> exact List.Mem.head _
  | [], _, _ + 1, _, _, hlen => nomatch hlen
  | w :: ws, 0, _, _, hfuel, _ => nomatch hfuel
  | w :: ws, fuel + 1, 0, hws, _, hlen => by
      have hw := (hws w (List.Mem.head _)).2
      simp only [concatWords, List.length_append] at hlen
      omega
  | w :: ws, fuel + 1, n + 1, hws, hfuel, hlen => by
      rcases hws w (List.Mem.head _) with ⟨hwW, hw1⟩
      simp only [concatWords, List.length_append] at hlen
      have hwle : w.length ≤ n + 1 := by omega
      simp only [wordConcatExact, List.mem_flatMap]
      refine ⟨w, hwW, ?_⟩
      simp only [hwle, ↓reduceIte, List.mem_map]
      refine ⟨concatWords ws, mem_wordConcatExact W ws fuel (n + 1 - w.length)
        (fun u hu => hws u (List.Mem.tail _ hu))
        (Nat.le_of_succ_le_succ hfuel) (by omega), rfl⟩

/-- Scaled integer Kraft weight `∑_{w ∈ W} b ^ |w| * a ^ (M - |w|)`. -/
private def scaledWeight {Γ : Type*} (a b M : ℕ) : List (List Γ) → ℕ
  | [] => 0
  | w :: ws => b ^ w.length * a ^ (M - w.length) + scaledWeight a b M ws

private theorem scaledWeight_le_kraft_mul {Tok Γ : Type*} (B a b M : ℕ)
    (hab : a ≤ B * b) (word : Tok → List Γ) :
    ∀ (ts : List Tok), (∀ t ∈ ts, (word t).length ≤ M) →
      scaledWeight a b M (ts.map word) ≤ kraftSum B M word ts * b ^ M
  | [], _ => by simp [scaledWeight, kraftSum]
  | t :: ts, hlen => by
      have ht : (word t).length ≤ M := hlen t (List.Mem.head _)
      have ih := scaledWeight_le_kraft_mul B a b M hab word ts
        (fun u hu => hlen u (List.Mem.tail _ hu))
      simp only [List.map_cons, scaledWeight, kraftSum, Nat.add_mul]
      have hpow : a ^ (M - (word t).length) ≤ (B * b) ^ (M - (word t).length) :=
        Nat.pow_le_pow_left hab _
      rw [Nat.mul_pow] at hpow
      have hterm : b ^ (word t).length * a ^ (M - (word t).length) ≤
          B ^ (M - (word t).length) * b ^ M := by
        calc b ^ (word t).length * a ^ (M - (word t).length)
            ≤ b ^ (word t).length * (B ^ (M - (word t).length) * b ^ (M - (word t).length)) :=
              Nat.mul_le_mul_left _ hpow
          _ = B ^ (M - (word t).length) * (b ^ (word t).length * b ^ (M - (word t).length)) := by
              ring
          _ = B ^ (M - (word t).length) * b ^ M := by
              rw [← Nat.pow_add, Nat.add_sub_of_le ht]
      omega

private theorem pow_succ_le_pow_add_mul (x : ℕ) :
    ∀ m : ℕ, 1 ≤ m → (x + 1) ^ m ≤ x ^ m + m * (x + 1) ^ (m - 1)
  | 0, hm => nomatch hm
  | 1, _ => by simp
  | m + 2, _ => by
      have ih := pow_succ_le_pow_add_mul x (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hstep : (x + 1) ^ (m + 2) = (x + 1) ^ (m + 1) * x + (x + 1) ^ (m + 1) := by ring
      have hmul : (m + 1) * (x + 1) ^ m * x ≤ (m + 1) * (x + 1) ^ (m + 1) := by
        have hxle : x ≤ x + 1 := Nat.le_succ x
        calc (m + 1) * (x + 1) ^ m * x
            ≤ (m + 1) * (x + 1) ^ m * (x + 1) := Nat.mul_le_mul_left _ hxle
          _ = (m + 1) * (x + 1) ^ (m + 1) := by ring
      calc (x + 1) ^ (m + 2)
          = (x + 1) ^ (m + 1) * x + (x + 1) ^ (m + 1) := hstep
        _ ≤ (x ^ (m + 1) + (m + 1) * (x + 1) ^ m) * x + (x + 1) ^ (m + 1) := by
            nlinarith
        _ = x ^ (m + 2) + (m + 1) * (x + 1) ^ m * x + (x + 1) ^ (m + 1) := by ring
        _ ≤ x ^ (m + 2) + (m + 1) * (x + 1) ^ (m + 1) + (x + 1) ^ (m + 1) := by linarith
        _ = x ^ (m + 2) + (m + 2) * (x + 1) ^ (m + 1) := by ring

private theorem scaledWeight_le_pow_of_kraft {Tok Γ : Type*} {B M : ℕ}
    (hB : 2 ≤ B) (hM : 1 ≤ M) (word : Tok → List Γ) (toks : List Tok)
    (hlen : ∀ t ∈ toks, (word t).length ≤ M)
    (hkraft : kraftSum B M word toks < B ^ M) :
    let b := M * B ^ M
    let a := B * b - 1
    scaledWeight a b M (toks.map word) ≤ a ^ M := by
  intro b a
  have hBM_pos : 2 ≤ B ^ M := by
    rcases Nat.exists_eq_add_of_le' hM with ⟨m, rfl⟩
    calc 2 ≤ B ^ 1 := by simp [hB]
      _ ≤ B ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb_ge : 2 ≤ b := by dsimp [b]; nlinarith
  have ha_succ : a + 1 = B * b := by
    dsimp [a]
    have hBb : 4 ≤ B * b := by nlinarith
    omega
  have h1 : scaledWeight a b M (toks.map word) ≤ kraftSum B M word toks * b ^ M :=
    scaledWeight_le_kraft_mul B a b M (by omega) word toks hlen
  have h2 : (kraftSum B M word toks + 1) * b ^ M ≤ B ^ M * b ^ M :=
    Nat.mul_le_mul_right (b ^ M) hkraft
  have h3 : B ^ M * b ^ M = (a + 1) ^ M := by
    rw [← Nat.mul_pow, ha_succ]
  have h4 : (a + 1) ^ M ≤ a ^ M + M * (a + 1) ^ (M - 1) :=
    pow_succ_le_pow_add_mul a M hM
  have h5 : M * (a + 1) ^ (M - 1) ≤ b ^ M := by
    rw [ha_succ, Nat.mul_pow]
    have hMB : M * B ^ (M - 1) ≤ b := by
      dsimp [b]
      have hpow : B ^ (M - 1) ≤ B ^ M := Nat.pow_le_pow_right (by omega) (Nat.sub_le M 1)
      exact Nat.mul_le_mul_left M hpow
    calc M * (B ^ (M - 1) * b ^ (M - 1))
        = (M * B ^ (M - 1)) * b ^ (M - 1) := by ring
      _ ≤ b * b ^ (M - 1) := Nat.mul_le_mul_right _ hMB
      _ = b ^ 1 * b ^ (M - 1) := by simp
      _ = b ^ M := by rw [← Nat.pow_add, Nat.add_comm, Nat.sub_add_cancel hM]
  nlinarith

private theorem wordConcatExact_weighted_bound {Γ : Type*} (a b M : ℕ)
    (ha_pos : 1 ≤ a) (W : List (List Γ))
    (hW : ∀ w ∈ W, 1 ≤ w.length ∧ w.length ≤ M)
    (hweight : scaledWeight a b M W ≤ a ^ M) :
    ∀ (fuel n : ℕ), (wordConcatExact W fuel n).length * b ^ n ≤ a ^ n
  | 0, 0 => by simp [wordConcatExact]
  | 0, _ + 1 => by simp [wordConcatExact]
  | fuel + 1, 0 => by simp [wordConcatExact]
  | fuel + 1, n + 1 => by
      have ih := wordConcatExact_weighted_bound a b M ha_pos W hW hweight fuel
      have hflat : ∀ (ws : List (List Γ)),
          (∀ w ∈ ws, 1 ≤ w.length ∧ w.length ≤ M) →
          (ws.flatMap fun w =>
            if w.length ≤ n + 1 then
              (wordConcatExact W fuel (n + 1 - w.length)).map (w ++ ·)
            else []).length * b ^ (n + 1) * a ^ M ≤
              scaledWeight a b M ws * a ^ (n + 1) := by
        intro ws hws_sub
        induction ws with
        | nil => simp [scaledWeight]
        | cons w ws ih_ws =>
          rcases hws_sub w (List.Mem.head _) with ⟨hw1, hwM⟩
          have hsub' := ih_ws (fun u hu => hws_sub u (List.Mem.tail _ hu))
          simp only [List.flatMap_cons, List.length_append, scaledWeight]
          have hterm :
              (if w.length ≤ n + 1 then
                ((wordConcatExact W fuel (n + 1 - w.length)).map (w ++ ·)).length
              else 0) * b ^ (n + 1) * a ^ M ≤
                (b ^ w.length * a ^ (M - w.length)) * a ^ (n + 1) := by
            split_ifs with hwle
            · simp only [List.length_map]
              have hrec := ih (n + 1 - w.length)
              have hb_split : b ^ (n + 1) = b ^ (n + 1 - w.length) * b ^ w.length := by
                rw [← Nat.pow_add, Nat.sub_add_cancel hwle]
              have ha_split : a ^ M = a ^ (M - w.length) * a ^ w.length := by
                rw [← Nat.pow_add, Nat.sub_add_cancel hwM]
              have ha_comb : a ^ (n + 1 - w.length) * a ^ w.length = a ^ (n + 1) := by
                rw [← Nat.pow_add, Nat.sub_add_cancel hwle]
              calc (wordConcatExact W fuel (n + 1 - w.length)).length * b ^ (n + 1) * a ^ M
                  = ((wordConcatExact W fuel (n + 1 - w.length)).length * b ^ (n + 1 - w.length)) *
                      (b ^ w.length * a ^ (M - w.length) * a ^ w.length) := by
                        rw [hb_split, ha_split]; ring
                _ ≤ a ^ (n + 1 - w.length) *
                      (b ^ w.length * a ^ (M - w.length) * a ^ w.length) :=
                      Nat.mul_le_mul_right _ hrec
                _ = (b ^ w.length * a ^ (M - w.length)) *
                      (a ^ (n + 1 - w.length) * a ^ w.length) := by ring
                _ = (b ^ w.length * a ^ (M - w.length)) * a ^ (n + 1) := by rw [ha_comb]
            · simp
          have hsplit_len :
              ((if w.length ≤ n + 1 then
                  (wordConcatExact W fuel (n + 1 - w.length)).map (w ++ ·)
                else []).length +
               (ws.flatMap fun u =>
                  if u.length ≤ n + 1 then
                    (wordConcatExact W fuel (n + 1 - u.length)).map (u ++ ·)
                  else []).length) * b ^ (n + 1) * a ^ M =
              (if w.length ≤ n + 1 then
                  ((wordConcatExact W fuel (n + 1 - w.length)).map (w ++ ·)).length
                else 0) * b ^ (n + 1) * a ^ M +
              (ws.flatMap fun u =>
                  if u.length ≤ n + 1 then
                    (wordConcatExact W fuel (n + 1 - u.length)).map (u ++ ·)
                  else []).length * b ^ (n + 1) * a ^ M := by
            split_ifs <;> simp [Nat.add_mul]
          linarith
      have hmain : (wordConcatExact W (fuel + 1) (n + 1)).length * b ^ (n + 1) * a ^ M ≤
          scaledWeight a b M W * a ^ (n + 1) := by
        dsimp only [wordConcatExact]
        exact hflat W hW
      have hbound : scaledWeight a b M W * a ^ (n + 1) ≤ a ^ (n + 1) * a ^ M := by
        calc scaledWeight a b M W * a ^ (n + 1)
            ≤ a ^ M * a ^ (n + 1) := Nat.mul_le_mul_right _ hweight
          _ = a ^ (n + 1) * a ^ M := Nat.mul_comm _ _
      have haM_pos : 0 < a ^ M := Nat.pow_pos ha_pos
      exact Nat.le_of_mul_le_mul_right (le_trans hmain hbound) haM_pos

/-- Sum of `(wordConcatExact W m m).length` over `m < K` times `b ^ (K - 1)` is `≤ a ^ K`
    whenever `b + 1 ≤ a`. -/
private def sumConcatLengths {Γ : Type*} (W : List (List Γ)) : ℕ → ℕ
  | 0 => 0
  | K + 1 => sumConcatLengths W K + (wordConcatExact W K K).length

private theorem length_range_flatMap_eq {Γ : Type*} (W : List (List Γ)) :
    ∀ K : ℕ, ((List.range K).flatMap fun m => wordConcatExact W m m).length =
      sumConcatLengths W K
  | 0 => rfl
  | K + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append,
        length_range_flatMap_eq W K]
      simp [sumConcatLengths]

private theorem sumConcatLengths_bound {Γ : Type*} (a b : ℕ) (hab : b + 1 ≤ a)
    (W : List (List Γ)) (hstep : ∀ m, (wordConcatExact W m m).length * b ^ m ≤ a ^ m) :
    ∀ K : ℕ, 1 ≤ K → sumConcatLengths W K * b ^ (K - 1) ≤ a ^ K
  | 0, hK => nomatch hK
  | 1, _ => by
      simp only [sumConcatLengths, Nat.sub_self, Nat.pow_zero, Nat.zero_add, Nat.mul_one,
        Nat.pow_one]
      have h0 := hstep 0
      simp only [Nat.pow_zero, Nat.mul_one] at h0
      exact le_trans h0 (by omega)
  | K + 2, _ => by
      have ih := sumConcatLengths_bound a b hab W hstep (K + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have htop := hstep (K + 1)
      have hb_le : b ≤ a - 1 := by omega
      calc sumConcatLengths W (K + 2) * b ^ (K + 1)
          = (sumConcatLengths W (K + 1) * b ^ K) * b +
              (wordConcatExact W (K + 1) (K + 1)).length * b ^ (K + 1) := by
                simp only [sumConcatLengths]; ring
        _ ≤ a ^ (K + 1) * b + a ^ (K + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right b ih) htop
        _ ≤ a ^ (K + 1) * (a - 1) + a ^ (K + 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hb_le) _
        _ = a ^ (K + 1) * ((a - 1) + 1) := by ring
        _ = a ^ (K + 2) := by
            have ha1 : (a - 1) + 1 = a := by omega
            rw [ha1]; ring

private theorem linear_pow_le_succ_pow (a : ℕ) :
    ∀ L : ℕ, 1 ≤ L → a ^ (L - 1) * L ≤ (a + 1) ^ L
  | 0, hL => nomatch hL
  | 1, _ => by simp
  | L + 2, _ => by
      have ih := linear_pow_le_succ_pow a (L + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hale : a ^ (L + 1) ≤ (a + 1) ^ (L + 1) :=
        Nat.pow_le_pow_left (Nat.le_succ a) (L + 1)
      calc a ^ (L + 1) * (L + 2)
          = a * (a ^ L * (L + 1)) + a ^ (L + 1) := by ring
        _ ≤ a * (a + 1) ^ (L + 1) + (a + 1) ^ (L + 1) := by nlinarith
        _ = (a + 1) ^ (L + 2) := by ring

/-- Explicit enumeration of `Fin B` elements using only `Init`. -/
private def allFinElems : (B : ℕ) → List (Fin B)
  | 0 => []
  | B + 1 => (0 : Fin (B + 1)) :: (allFinElems B).map Fin.succ

private theorem length_allFinElems : ∀ B : ℕ, (allFinElems B).length = B
  | 0 => rfl
  | B + 1 => by simp [allFinElems, length_allFinElems B]

private theorem nodup_map_of_injective {α β : Type*} (f : α → β)
    (hinj : Function.Injective f) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx hxs => by
      refine List.Pairwise.cons ?_ (nodup_map_of_injective f hinj hxs)
      intro y hy hfeq
      rcases List.mem_map.mp hy with ⟨x', hx', rfl⟩
      exact hx x' hx' (hinj hfeq)

private theorem nodup_allFinElems : ∀ B : ℕ, (allFinElems B).Nodup
  | 0 => List.Pairwise.nil
  | B + 1 => by
      refine List.Pairwise.cons ?_ (nodup_map_of_injective Fin.succ
        (fun i j h => Fin.ext (by
          have hv : (Fin.succ i).val = (Fin.succ j).val := congrArg Fin.val h
          simpa using hv)) (nodup_allFinElems B))
      intro y hy h0
      rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      have hv : (0 : Fin (B + 1)).val = (Fin.succ i).val := congrArg Fin.val h0
      simp at hv

/-- Explicit enumeration of all length-`n` words over `Fin B`. -/
private def allFinWords (B : ℕ) : ℕ → List (List (Fin B))
  | 0 => [[]]
  | n + 1 => (allFinElems B).flatMap fun c => (allFinWords B n).map (c :: ·)

private theorem length_flatMap_const {α β : Type*} (f : α → List β) (C : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = C) → (xs.flatMap f).length = xs.length * C
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [h x (List.Mem.head _),
        length_flatMap_const f C xs (fun y hy => h y (List.Mem.tail _ hy))]
      ring

private theorem length_allFinWords (B : ℕ) :
    ∀ n : ℕ, (allFinWords B n).length = B ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allFinWords]
      rw [length_flatMap_const _ (B ^ n)]
      · rw [length_allFinElems, Nat.pow_succ']
      · intro c _
        simp [length_allFinWords B n]

private theorem length_mem_allFinWords (B : ℕ) :
    ∀ (n : ℕ) (w : List (Fin B)), w ∈ allFinWords B n → w.length = n
  | 0, w, hw => by
      simp only [allFinWords, List.mem_singleton] at hw
      subst hw; rfl
  | n + 1, w, hw => by
      simp only [allFinWords, List.mem_flatMap, List.mem_map] at hw
      rcases hw with ⟨c, _, u, hu, rfl⟩
      simp [length_mem_allFinWords B n u hu]

private theorem nodup_append_disjoint {α : Type*} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) →
      (xs ++ ys).Nodup
  | [], _, _, hys, _ => hys
  | x :: xs, ys, List.Pairwise.cons hx hxs, hys, hdisj => by
      refine List.Pairwise.cons ?_
        (nodup_append_disjoint hxs hys (fun a ha b hb => hdisj a (List.Mem.tail _ ha) b hb))
      intro z hz
      rcases List.mem_append.mp hz with hzx | hzy
      · exact hx z hzx
      · exact hdisj x (List.Mem.head _) z hzy

private theorem nodup_flatMap_cons {α : Type*} :
    ∀ {cs : List α} {uss : List (List α)}, cs.Nodup → uss.Nodup →
      (cs.flatMap fun c => uss.map (c :: ·)).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | c :: cs, uss, List.Pairwise.cons hc hcs, huss => by
      simp only [List.flatMap_cons]
      refine nodup_append_disjoint
        (nodup_map_of_injective (c :: ·) (fun _ _ h => by injection h) huss)
        (nodup_flatMap_cons hcs huss) ?_
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨u₁, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨c₂, hc₂, hy₂⟩
      rcases List.mem_map.mp hy₂ with ⟨u₂, _, rfl⟩
      injection hxy with hcc _
      exact hc c₂ hc₂ hcc

private theorem nodup_allFinWords (B : ℕ) :
    ∀ n : ℕ, (allFinWords B n).Nodup
  | 0 => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | n + 1 => nodup_flatMap_cons (nodup_allFinElems B) (nodup_allFinWords B n)

/-- Constructive `DecidableEq` pigeonhole principle (zero `Classical.em` / `Classical.choice`). -/
private def eraseFirst {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: bs => if b = a then bs else b :: eraseFirst a bs

private theorem eraseFirst_length_succ {α : Type*} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => nomatch h
  | b :: bs, h => by
      dsimp only [eraseFirst]
      split_ifs with hba
      · rfl
      · rcases List.mem_cons.mp h with rfl | hbs
        · exact absurd rfl hba
        · simp only [List.length_cons]
          exact congrArg (· + 1) (eraseFirst_length_succ a hbs)

private theorem mem_eraseFirst_of_ne {α : Type*} [DecidableEq α] {x a : α} (hne : x ≠ a) :
    ∀ {ys : List α}, x ∈ ys → x ∈ eraseFirst a ys
  | [], h => nomatch h
  | b :: bs, h => by
      dsimp only [eraseFirst]
      split_ifs with hba
      · rcases List.mem_cons.mp h with rfl | hbs
        · exact absurd hba hne
        · exact hbs
      · rcases List.mem_cons.mp h with rfl | hbs
        · exact List.Mem.head _
        · exact List.Mem.tail _ (mem_eraseFirst_of_ne hne hbs)

private theorem nodup_length_le_of_subset {α : Type*} :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | _, _, hnd, hsub => hnd.length_le_of_subset hsub

private def findMissing {α : Type*} [DecidableEq α] (ys : List α) : List α → Option α
  | [] => none
  | x :: xs => if x ∈ ys then findMissing ys xs else some x

private theorem findMissing_some_spec {α : Type*} [DecidableEq α] (ys : List α) :
    ∀ {xs : List α} {w : α}, findMissing ys xs = some w → w ∈ xs ∧ w ∉ ys
  | [], _, h => nomatch h
  | x :: xs, w, h => by
      dsimp only [findMissing] at h
      split_ifs at h with hxy
      · rcases findMissing_some_spec ys h with ⟨hwx, hwy⟩
        exact ⟨List.Mem.tail _ hwx, hwy⟩
      · injection h with hxw
        subst hxw
        exact ⟨List.Mem.head _, hxy⟩

private theorem findMissing_none_subset {α : Type*} [DecidableEq α] (ys : List α) :
    ∀ {xs : List α}, findMissing ys xs = none → ∀ x ∈ xs, x ∈ ys
  | [], _, _, hx => nomatch hx
  | a :: xs, h, x, hx => by
      dsimp only [findMissing] at h
      split_ifs at h with hay
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hay
      · exact findMissing_none_subset ys h x hxs

private theorem exists_mem_not_mem_of_nodup_lt {α : Type*}
    {xs ys : List α} (hnodup : xs.Nodup) (hlt : ys.length < xs.length) :
    ∃ w ∈ xs, w ∉ ys := by
  classical
  cases hfind : findMissing ys xs with
  | some w =>
      rcases findMissing_some_spec ys hfind with ⟨hwx, hwy⟩
      exact ⟨w, hwx, hwy⟩
  | none =>
      have hle := nodup_length_le_of_subset hnodup (findMissing_none_subset ys hfind)
      omega

/--
**Kernel Anti-Tautology Theorem 1a (`encHalf_not_surjective_of_kraft`)**:
Whenever a `WordStackSpec` over `Fin (k + 2)` has `numRegs ≤ 2` non-empty register words and
strict Kraft–McMillan sum `kraftSum (k + 2) maxLen spec.word toks < (k + 2) ^ maxLen`, there
exists an explicit `bad : ListBlank (Fin (k + 2))` outside the image of `encHalf spec regs xs`
for **all** `regs` and **all** word-run stacks `xs : List (Tok × ℕ)`.
-/
theorem encHalf_not_surjective_of_kraft {k numRegs : ℕ} {Tok : Type*}
    (spec : WordStackSpec (Fin (k + 2)) Tok numRegs)
    (toks : List Tok) (maxLen : ℕ)
    (h_regs_le : numRegs ≤ 2)
    (h_reg_pos : ∀ i : Fin numRegs, 1 ≤ (spec.regWord i).length)
    (h_cover : ∀ t : Tok, t ∈ toks)
    (h_max_pos : 1 ≤ maxLen)
    (h_len : ∀ t : Tok, 1 ≤ (spec.word t).length ∧ (spec.word t).length ≤ maxLen)
    (h_kraft : kraftSum (k + 2) maxLen spec.word toks < (k + 2) ^ maxLen) :
    ∃ bad : ListBlank (Fin (k + 2)),
      ∀ (regs : Fin numRegs → ℕ) (xs : List (Tok × ℕ)), encHalf spec regs xs ≠ bad := by
  let B := k + 2
  have hB : 2 ≤ B := by omega
  let b := maxLen * B ^ maxLen
  let a := B * b - 1
  have hBM : 2 ≤ B ^ maxLen := by
    rcases Nat.exists_eq_add_of_le' h_max_pos with ⟨m, rfl⟩
    calc 2 ≤ B ^ 1 := by simp [hB]
      _ ≤ B ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb_ge : 2 ≤ b := by dsimp [b]; nlinarith
  have ha_succ : a + 1 = B * b := by
    dsimp [a]
    have hBb : 4 ≤ B * b := by nlinarith
    omega
  have hab : b + 1 ≤ a := by nlinarith
  have ha_pos : 1 ≤ a := by omega
  let W := toks.map spec.word
  have hW : ∀ w ∈ W, 1 ≤ w.length ∧ w.length ≤ maxLen := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
    exact h_len t
  have hweight : scaledWeight a b maxLen W ≤ a ^ maxLen :=
    scaledWeight_le_pow_of_kraft hB h_max_pos spec.word toks
      (fun t _ => (h_len t).2) h_kraft
  have hstep : ∀ m, (wordConcatExact W m m).length * b ^ m ≤ a ^ m :=
    fun m => wordConcatExact_weighted_bound a b maxLen ha_pos W hW hweight m m
  let L := 16 * a ^ (maxLen + 3) + 1
  have hL_pos : 1 ≤ L := by omega
  let N := 3 * L
  have hN_ge : 3 ≤ N := by dsimp [N]; omega
  let tails := enumClampedRegs numRegs spec.regWord N (spec.base +> default)
  let concatAll := (List.range (N + maxLen)).flatMap fun m => wordConcatExact W m m
  let covered := concatAll.flatMap fun u => tails.map fun tl => WordRunStack.takeBlank N (u +> tl)
  have htails_len : tails.length ≤ (N + 1) ^ 2 :=
    length_enumClampedRegs_le numRegs h_regs_le spec.regWord N (spec.base +> default)
  have hcovered_le : covered.length ≤ concatAll.length * (N + 1) ^ 2 := by
    apply length_flatMap_le
    intro u _
    rw [List.length_map]
    exact htails_len
  have hconcat_bound : concatAll.length * b ^ (N + maxLen - 1) ≤ a ^ (N + maxLen) := by
    rw [length_range_flatMap_eq]
    exact sumConcatLengths_bound a b hab W hstep (N + maxLen) (by omega)
  have hcov_scaled : covered.length * b ^ (N + maxLen - 1) ≤ (N + 1) ^ 2 * a ^ (N + maxLen) := by
    calc covered.length * b ^ (N + maxLen - 1)
        ≤ (concatAll.length * (N + 1) ^ 2) * b ^ (N + maxLen - 1) :=
          Nat.mul_le_mul_right _ hcovered_le
      _ = (N + 1) ^ 2 * (concatAll.length * b ^ (N + maxLen - 1)) := by ring
      _ ≤ (N + 1) ^ 2 * a ^ (N + maxLen) := Nat.mul_le_mul_left _ hconcat_bound
  have hlin_cube : a ^ (N - 3) * L ^ 3 ≤ (a + 1) ^ N := by
    have hlin := linear_pow_le_succ_pow a L hL_pos
    have hcube : (a ^ (L - 1) * L) ^ 3 ≤ ((a + 1) ^ L) ^ 3 := Nat.pow_le_pow_left hlin 3
    have hL3 : (a ^ (L - 1) * L) ^ 3 = a ^ (N - 3) * L ^ 3 := by
      have hexp : (L - 1) * 3 = N - 3 := by dsimp [N]; omega
      rw [Nat.mul_pow, ← Nat.pow_mul, hexp]
    have hR3 : ((a + 1) ^ L) ^ 3 = (a + 1) ^ N := by
      rw [← Nat.pow_mul]
      dsimp [N]
      rw [Nat.mul_comm]
    rw [hL3, hR3] at hcube
    exact hcube
  have hstrict_lhs : (N + 1) ^ 2 * a ^ (N + maxLen) < a ^ (N - 3) * L ^ 3 := by
    have hN1 : (N + 1) ^ 2 ≤ 16 * L ^ 2 := by
      have hle : N + 1 ≤ 4 * L := by dsimp [N]; omega
      nlinarith
    have ha_split : a ^ (N + maxLen) = a ^ (N - 3) * a ^ (maxLen + 3) := by
      rw [← Nat.pow_add]
      exact congrArg (a ^ ·) (by omega)
    have h16L : 16 * a ^ (maxLen + 3) < L := by dsimp [L]; omega
    have haN3_pos : 0 < a ^ (N - 3) := Nat.pow_pos ha_pos
    have hL2_pos : 0 < L ^ 2 := by nlinarith
    calc (N + 1) ^ 2 * a ^ (N + maxLen)
        ≤ (16 * L ^ 2) * (a ^ (N - 3) * a ^ (maxLen + 3)) := by
          rw [ha_split]
          exact Nat.mul_le_mul_right _ hN1
      _ = (16 * a ^ (maxLen + 3)) * (a ^ (N - 3) * L ^ 2) := by ring
      _ < L * (a ^ (N - 3) * L ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h16L (Nat.mul_pos haN3_pos hL2_pos)
      _ = a ^ (N - 3) * L ^ 3 := by ring
  have hrhs_le : (a + 1) ^ N ≤ B ^ N * b ^ (N + maxLen - 1) := by
    rw [ha_succ, Nat.mul_pow]
    have hbpow : b ^ N ≤ b ^ (N + maxLen - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_left (B ^ N) hbpow
  have hbpow_pos : 0 < b ^ (N + maxLen - 1) := Nat.pow_pos (by omega)
  have hcov_lt_BN : covered.length < B ^ N := by
    have hmul_lt : covered.length * b ^ (N + maxLen - 1) < B ^ N * b ^ (N + maxLen - 1) :=
      lt_of_le_of_lt hcov_scaled (lt_of_lt_of_le hstrict_lhs (le_trans hlin_cube hrhs_le))
    exact (Nat.mul_lt_mul_right hbpow_pos).mp hmul_lt
  have hall_len : covered.length < (allFinWords B N).length := by
    rw [length_allFinWords]
    exact hcov_lt_BN
  rcases exists_mem_not_mem_of_nodup_lt (nodup_allFinWords B N) hall_len with
    ⟨w₀, hw₀_all, hw₀_not_cov⟩
  refine ⟨w₀ +> default, ?_⟩
  intro regs xs heq
  apply hw₀_not_cov
  have hw₀_len : w₀.length = N := length_mem_allFinWords B N w₀ hw₀_all
  have htake_bad : WordRunStack.takeBlank N (w₀ +> default) = w₀ := by
    rw [takeBlank_append_of_le w₀ N default (le_of_eq hw₀_len.symm),
      List.take_of_length_le (le_of_eq hw₀_len)]
  rw [← htake_bad, ← heq, encHalf_eq_concatWords]
  let ws := expandFrameWords spec xs
  have hws_W : ∀ w ∈ ws, w ∈ W := mem_expandFrameWords spec toks h_cover xs
  have hws_len : ∀ w ∈ ws, 1 ≤ w.length ∧ w.length ≤ maxLen :=
    fun w hw => hW w (hws_W w hw)
  rcases takeWordsUpTo_spec h_max_pos ws N hws_len with
    ⟨⟨ws₂, hsplit⟩, hsub, hlen_ws₁, hlt_NM, hor⟩
  let ws₁ := takeWordsUpTo N ws
  let u := concatWords ws₁
  have hu_mem : u ∈ concatAll := by
    simp only [concatAll, List.mem_flatMap, List.mem_range]
    exact ⟨u.length, hlt_NM, mem_wordConcatExact W ws₁ u.length u.length
      (fun w hw => ⟨hws_W w (hsub w hw), (hws_len w (hsub w hw)).1⟩) hlen_ws₁ rfl⟩
  let clampedRegs : Fin numRegs → ℕ := fun i => min (regs i) N
  have htl_mem : encRegs spec clampedRegs ∈ tails :=
    mem_enumClampedRegs numRegs spec.regWord N (spec.base +> default) clampedRegs
      (fun i => Nat.min_le_right _ _)
  rcases hor with heq_ws | hge_N
  · change WordRunStack.takeBlank N (concatWords ws +> encRegs spec regs) ∈ covered
    rw [heq_ws]
    by_cases hle_u : u.length ≤ N
    · have htake_eq : WordRunStack.takeBlank N (u +> encRegs spec regs) =
          WordRunStack.takeBlank N (u +> encRegs spec clampedRegs) := by
        rw [takeBlank_append_of_ge u N _ hle_u, takeBlank_append_of_ge u N _ hle_u]
        have hclamp := takeBlank_encRegsAux_clamp numRegs spec.regWord h_reg_pos regs N
          (spec.base +> default)
        exact congrArg (u ++ ·)
          (takeBlank_congr_of_le (Nat.sub_le N u.length) hclamp)
      rw [htake_eq]
      exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨_, htl_mem, rfl⟩⟩
    · have hgt : N ≤ u.length := by omega
      have htake_eq : WordRunStack.takeBlank N (u +> encRegs spec regs) =
          WordRunStack.takeBlank N (u +> encRegs spec clampedRegs) := by
        rw [takeBlank_append_of_le u N _ hgt, takeBlank_append_of_le u N _ hgt]
      rw [htake_eq]
      exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨_, htl_mem, rfl⟩⟩
  · change WordRunStack.takeBlank N (concatWords ws +> encRegs spec regs) ∈ covered
    rw [hsplit, concatWords_append, WordRunStack.append_assoc_blank]
    have htake_eq : WordRunStack.takeBlank N (u +> (concatWords ws₂ +> encRegs spec regs)) =
        WordRunStack.takeBlank N (u +> encRegs spec clampedRegs) := by
      rw [takeBlank_append_of_le u N _ hge_N, takeBlank_append_of_le u N _ hge_N]
    rw [htake_eq]
    exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨_, htl_mem, rfl⟩⟩

end KraftNonSurjective
theorem stackBitLen_append {Γ Tok : Type*} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) :
    ∀ (u v : List (Tok × ℕ)), stackBitLen spec (u ++ v) = stackBitLen spec u + stackBitLen spec v
  | [], _ => by simp [stackBitLen]
  | _ :: us, v => by
      simp only [List.cons_append, stackBitLen, stackBitLen_append spec us v]
      omega

theorem popsTop_cons {Tok : Type*} (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    PopsTop (f :: rest) rest :=
  ⟨f, rfl⟩

theorem stackBitLen_le_of_preservesOrGrows {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {xs xs' : List (Tok × ℕ)}
    (h : PreservesOrGrows spec xs xs') :
    stackBitLen spec xs ≤ stackBitLen spec xs' := by
  rcases h with ⟨u, pfx, rest, rfl, rfl, hle⟩
  rw [stackBitLen_append, stackBitLen_append]
  omega

theorem preservesOrGrows_of_bitLen_le {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {xs xs' : List (Tok × ℕ)}
    (hle : stackBitLen spec xs ≤ stackBitLen spec xs') :
    PreservesOrGrows spec xs xs' :=
  ⟨xs, xs', [], (List.append_nil xs).symm, (List.append_nil xs').symm, hle⟩

theorem drainsTop_of_bitLen_lt {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {xs xs' : List (Tok × ℕ)}
    (hlt : stackBitLen spec xs' < stackBitLen spec xs) :
    DrainsTop spec xs xs' := by
  intro hp
  have hle := stackBitLen_le_of_preservesOrGrows hp
  omega

theorem anchoredFrames_of_all_nonzero {k numRegs : ℕ} {Tok : Type*}
    (spec : WordStackSpec (Fin (k + 2)) Tok numRegs)
    (h_nz : ∀ t : Tok, ∃ x ∈ spec.word t, x ≠ 0) :
    ∀ xs : List (Tok × ℕ), AnchoredFrames spec xs
  | [] => trivial
  | [(t, _)] => Or.inl (h_nz t)
  | _ :: f₂ :: rest => anchoredFrames_of_all_nonzero spec h_nz (f₂ :: rest)

/-- Pushes `k + 1` copies of a unit-stride (`spec.stride t = 1`, `spec.offset t = 1`) token `t`
    onto `xs`, coalescing with an existing `(t, d)` head frame to preserve `MergedRunFrames`. -/
def pushRun {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

theorem pushRun_ne_nil {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) (xs : List (Tok × ℕ)) :
    pushRun t k xs ≠ [] := by
  cases xs with
  | nil => intro h; nomatch h
  | cons f _ =>
      rcases f with ⟨t', _⟩
      dsimp only [pushRun]
      split_ifs <;> (intro h; nomatch h)

theorem encHalf_pushRun {Γ Tok : Type*} [Inhabited Γ] [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) {t : Tok}
    (hs : spec.stride t = 1) (ho : spec.offset t = 1)
    (regs : Fin numRegs → ℕ) (k : ℕ) (xs : List (Tok × ℕ)) :
    encHalf spec regs (pushRun t k xs) =
      ((spec.word t) ^ (k + 1)) +> encHalf spec regs xs := by
  cases xs with
  | nil => rw [pushRun, encHalf_cons, hs, ho, Nat.one_mul]
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with h
      · subst h
        rw [encHalf_cons, encHalf_cons, hs, ho, Nat.one_mul, Nat.one_mul,
          show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_split,
          WordRunStack.append_assoc_blank]
      · rw [encHalf_cons, hs, ho, Nat.one_mul]

theorem mergedRunFrames_tail {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {f : Tok × ℕ} {rest : List (Tok × ℕ)}
    (h : MergedRunFrames spec (f :: rest)) : MergedRunFrames spec rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2.2

theorem mergedRunFrames_cons_fixed {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} (hs : spec.stride t = 0)
    {xs : List (Tok × ℕ)} (h : MergedRunFrames spec xs) :
    MergedRunFrames spec ((t, 0) :: xs) := by
  cases xs with
  | nil => exact fun _ => rfl
  | cons _ _ => exact ⟨fun _ => rfl, fun h1 => by omega, h⟩

theorem mergedRunFrames_cons_run {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} (hs : 1 ≤ spec.stride t) (d : ℕ)
    {xs : List (Tok × ℕ)} (hne : ∀ t' d' r', xs = (t', d') :: r' → t ≠ t')
    (h : MergedRunFrames spec xs) :
    MergedRunFrames spec ((t, d) :: xs) := by
  cases xs with
  | nil => exact fun h0 => by omega
  | cons f _ =>
      rcases f with ⟨t', d'⟩
      exact ⟨fun h0 => by omega, fun _ => hne t' d' _ rfl, h⟩

theorem mergedRunFrames_pushRun {Γ Tok : Type*} [DecidableEq Tok] {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} (hs : 1 ≤ spec.stride t) (k : ℕ)
    {xs : List (Tok × ℕ)} (h : MergedRunFrames spec xs) :
    MergedRunFrames spec (pushRun t k xs) := by
  cases xs with
  | nil => exact fun h0 => by omega
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with heq
      · subst heq
        cases rest with
        | nil => exact fun h0 => by omega
        | cons _ _ => exact ⟨fun h0 => by omega, h.2.1, h.2.2⟩
      · exact ⟨fun h0 => by omega, fun _ heq' => heq heq'.symm, h⟩

theorem mergedRunFrames_decrement {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} {d d' : ℕ} {rest : List (Tok × ℕ)}
    (hs : 1 ≤ spec.stride t)
    (h : MergedRunFrames spec ((t, d) :: rest)) :
    MergedRunFrames spec ((t, d') :: rest) := by
  cases rest with
  | nil => exact fun h0 => by omega
  | cons _ _ => exact ⟨fun h0 => by omega, h.2.1, h.2.2⟩

theorem anchoredFrames_tail {k numRegs : ℕ} {Tok : Type*}
    {spec : WordStackSpec (Fin (k + 2)) Tok numRegs} {f : Tok × ℕ} {rest : List (Tok × ℕ)}
    (h : AnchoredFrames spec (f :: rest)) : AnchoredFrames spec rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h

theorem anchoredFrames_cons_of_ne_nil {k numRegs : ℕ} {Tok : Type*}
    {spec : WordStackSpec (Fin (k + 2)) Tok numRegs} (f : Tok × ℕ) {xs : List (Tok × ℕ)}
    (hne : xs ≠ []) (h : AnchoredFrames spec xs) : AnchoredFrames spec (f :: xs) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => exact h

theorem anchoredFrames_cons_nonzero {k numRegs : ℕ} {Tok : Type*}
    {spec : WordStackSpec (Fin (k + 2)) Tok numRegs} {t : Tok}
    (hnz : ∃ x ∈ spec.word t, x ≠ 0) (d : ℕ) {xs : List (Tok × ℕ)}
    (h : AnchoredFrames spec xs) : AnchoredFrames spec ((t, d) :: xs) := by
  cases xs with
  | nil => exact Or.inl hnz
  | cons _ _ => exact h

theorem anchoredFrames_pushRun {k numRegs : ℕ} {Tok : Type*} [DecidableEq Tok]
    {spec : WordStackSpec (Fin (k + 2)) Tok numRegs} {t : Tok}
    (hnz : ∃ x ∈ spec.word t, x ≠ 0) (n : ℕ) {xs : List (Tok × ℕ)}
    (h : AnchoredFrames spec xs) : AnchoredFrames spec (pushRun t n xs) := by
  cases xs with
  | nil => exact Or.inl hnz
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with heq
      · subst heq
        exact anchoredFrames_cons_nonzero hnz (d + n + 1) (anchoredFrames_tail h)
      · exact anchoredFrames_cons_nonzero hnz n h

theorem stackBitLen_pushRun_eq {Γ Tok : Type*} [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) {t : Tok}
    (hs : spec.stride t = 1) (ho : spec.offset t = 1)
    (n : ℕ) (xs : List (Tok × ℕ)) :
    stackBitLen spec (pushRun t n xs) =
      (spec.word t).length * (n + 1) + stackBitLen spec xs := by
  cases xs with
  | nil => simp [pushRun, stackBitLen, frameBitLen, hs, ho]
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with heq
      · subst heq
        simp only [stackBitLen, frameBitLen, hs, ho, Nat.one_mul]
        ring
      · simp only [stackBitLen, frameBitLen, hs, ho, Nat.one_mul]

theorem stackBitLen_pushRun_ge {Γ Tok : Type*} [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) {t : Tok}
    (hs : spec.stride t = 1) (ho : spec.offset t = 1)
    (n : ℕ) (xs : List (Tok × ℕ)) :
    stackBitLen spec xs ≤ stackBitLen spec (pushRun t n xs) := by
  rw [stackBitLen_pushRun_eq spec hs ho n xs]
  omega

theorem strictFrameProgress_of_growL {Γ Mode TokL TokR : Type*} {numRegsL numRegsR : ℕ}
    {specL : WordStackSpec Γ TokL numRegsL} {specR : WordStackSpec Γ TokR numRegsR}
    {s s' : WordSysState Mode TokL TokR numRegsL numRegsR} {n : ℕ}
    (hn : 2 ≤ n)
    (hposL : ∀ f : TokL × ℕ, 1 ≤ frameBitLen specL f)
    (hL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (hpopR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n := by
  have hpgL : PreservesOrGrows specL s.L s'.L := preservesOrGrows_of_bitLen_le hL
  refine ⟨by omega, fun hd _ => absurd hpgL hd, fun _ _ => hn, ?_, hpopR⟩
  rintro ⟨f, hf⟩
  have _ := hposL f
  rw [hf, stackBitLen] at hL
  omega

theorem strictFrameProgress_of_growR {Γ Mode TokL TokR : Type*} {numRegsL numRegsR : ℕ}
    {specL : WordStackSpec Γ TokL numRegsL} {specR : WordStackSpec Γ TokR numRegsR}
    {s s' : WordSysState Mode TokL TokR numRegsL numRegsR} {n : ℕ}
    (hn : 2 ≤ n)
    (hposR : ∀ f : TokR × ℕ, 1 ≤ frameBitLen specR f)
    (hR : stackBitLen specR s.R ≤ stackBitLen specR s'.R)
    (hpopL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n) :
    StrictFrameProgress specL specR s s' n := by
  have hpgR : PreservesOrGrows specR s.R s'.R := preservesOrGrows_of_bitLen_le hR
  refine ⟨by omega, fun _ _ => hn, fun hd _ => absurd hpgR hd, hpopL, ?_⟩
  rintro ⟨f, hf⟩
  have _ := hposR f
  rw [hf, stackBitLen] at hR
  omega

theorem walkWordRightRatio {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ)
    (hbody : WordRunStack.checkHeadRight false false M s q pL (pR ++ v ^ b) q
      (pL ++ u ^ a) pR = true) :
    ∀ (k : ℕ) (l r : ListBlank Γ),
      ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r))) [M]⊢^{s * k}
        ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r)) := by
  intro k l r
  rw [← list_pow_mul v b k, ← list_pow_mul u a k]
  exact WordRunStack.walkWordRight s q pL (u ^ a) pR (v ^ b) hbody k l r

/-- Ratio $(a : b)$ leftward word-run transducer walk: scanning `a * k` copies of `u` on the
    left into `b * k` copies of `v` on the right in `s * k` steps, discharged from a single
    `s`-step `WordRunStack.checkHeadRight` check. -/
theorem walkWordLeftRatio {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ)
    (hbody : WordRunStack.checkHeadRight false false M s q (pL ++ u ^ a) pR q pL
      (pR ++ v ^ b) = true) :
    ∀ (k : ℕ) (l r : ListBlank Γ),
      ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r)) [M]⊢^{s * k}
        ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r))) := by
  intro k l r
  rw [← list_pow_mul u a k, ← list_pow_mul v b k]
  exact WordRunStack.walkWordLeft s q pL (u ^ a) pR (v ^ b) hbody k l r

/-- Rewrites a `<{{q}}` configuration with non-empty left window `a :: ls` into `{{q}}>`,
    allowing `checkHeadRight_sound`, `WordRunStack.walkWordRight`, and
    `WordRunStack.walkWordLeft` to discharge
    `<{{q}}` transitions directly. -/
theorem cfg_headLeft_eq_headRight {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (q : Λ) (a : Γ) (ls rs : List Γ) (l r : ListBlank Γ) :
    (((a :: ls) +> l) <{{q}} (rs +> r)) =
      ((ls +> l) {{q}}> ((a :: rs) +> r)) := by
  simp [ListBlank.append]

/-- Rewrites a centered configuration `⟨some q, ⟨c, ls +> l, rs +> r⟩⟩` into `{{q}}>`. -/
theorem cfg_mid_eq_headRight {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (q : Λ) (c : Γ) (ls rs : List Γ) (l r : ListBlank Γ) :
    (⟨some q, ⟨c, ls +> l, rs +> r⟩⟩ : Cfg Γ Λ) = ((ls +> l) {{q}}> ((c :: rs) +> r)) := by
  simp [ListBlank.append]

private theorem lt_pow_of_ge_two {B : ℕ} (hB : 2 ≤ B) : ∀ n : ℕ, n < B ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := lt_pow_of_ge_two hB n
      have hpos : 1 ≤ B ^ n := Nat.pow_pos (by omega)
      calc n + 1
          < B ^ n + B ^ n := by omega
        _ = 2 * B ^ n := by ring
        _ ≤ B * B ^ n := Nat.mul_le_mul_right _ hB
        _ = B ^ (n + 1) := by rw [← Nat.pow_succ']

private theorem append_left_cancel {α : Type*} :
    ∀ (p u v : List α), p ++ u = p ++ v → u = v
  | [], _, _, h => h
  | _ :: p, u, v, h => append_left_cancel p u v (by injection h)

/--
**Kernel Anti-Tautology Theorem 1a' (`encHalf_isNowhereDenseFamily_of_kraft`)**:
Whenever a `WordStackSpec` over `Fin (k + 2)` has `numRegs ≤ 2` non-empty register words and
strict Kraft–McMillan sum `kraftSum (k + 2) maxLen spec.word toks < (k + 2) ^ maxLen`, the
encoded half-tape family `fun s => encHalf spec (getRegs s) (getFrames s)` is constructively
`IsNowhereDenseFamily` (every length-`n` prefix of every valid half-tape extends to an explicit
`bad : ListBlank (Fin (k + 2))` outside the image of `encHalf` across all states).
-/
theorem encHalf_isNowhereDenseFamily_of_kraft {k numRegs : ℕ} {S Tok : Type*}
    (Valid : S → Prop)
    (getRegs : S → (Fin numRegs → ℕ))
    (getFrames : S → List (Tok × ℕ))
    (spec : WordStackSpec (Fin (k + 2)) Tok numRegs)
    (toks : List Tok) (maxLen : ℕ)
    (h_regs_le : numRegs ≤ 2)
    (h_reg_pos : ∀ i : Fin numRegs, 1 ≤ (spec.regWord i).length)
    (h_cover : ∀ t : Tok, t ∈ toks)
    (h_max_pos : 1 ≤ maxLen)
    (h_len : ∀ t : Tok, 1 ≤ (spec.word t).length ∧ (spec.word t).length ≤ maxLen)
    (h_kraft : kraftSum (k + 2) maxLen spec.word toks < (k + 2) ^ maxLen) :
    IsNowhereDenseFamily Valid (fun s => encHalf spec (getRegs s) (getFrames s)) := by
  intro s _ n
  let B := k + 2
  have hB : 2 ≤ B := by omega
  let b := maxLen * B ^ maxLen
  let a := B * b - 1
  have hBM : 2 ≤ B ^ maxLen := by
    rcases Nat.exists_eq_add_of_le' h_max_pos with ⟨m, rfl⟩
    calc 2 ≤ B ^ 1 := by simp [hB]
      _ ≤ B ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb_ge : 2 ≤ b := by dsimp [b]; nlinarith
  have ha_succ : a + 1 = B * b := by
    dsimp [a]
    have hBb : 4 ≤ B * b := by nlinarith
    omega
  have hab : b + 1 ≤ a := by nlinarith
  have ha_pos : 1 ≤ a := by omega
  have hBn_pos : 0 < B ^ n := Nat.pow_pos (by omega)
  have haM3_pos : 1 ≤ a ^ (maxLen + 3) := Nat.pow_pos ha_pos
  let W := toks.map spec.word
  have hW : ∀ w ∈ W, 1 ≤ w.length ∧ w.length ≤ maxLen := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
    exact h_len t
  have hweight : scaledWeight a b maxLen W ≤ a ^ maxLen :=
    scaledWeight_le_pow_of_kraft hB h_max_pos spec.word toks
      (fun t _ => (h_len t).2) h_kraft
  have hstep : ∀ m, (wordConcatExact W m m).length * b ^ m ≤ a ^ m :=
    fun m => wordConcatExact_weighted_bound a b maxLen ha_pos W hW hweight m m
  let L := 16 * B ^ n * a ^ (maxLen + 3) + 1
  have hL_pos : 1 ≤ L := by omega
  let N := 3 * L
  have hN_ge : 3 ≤ N := by dsimp [N]; omega
  have hn_lt_N : n < N := by
    have hn_lt_Bn : n < B ^ n := lt_pow_of_ge_two hB n
    dsimp [N, L]
    nlinarith
  let M := N - n
  have hnM : n + M = N := Nat.add_sub_of_le (Nat.le_of_lt hn_lt_N)
  let tails := enumClampedRegs numRegs spec.regWord N (spec.base +> default)
  let concatAll := (List.range (N + maxLen)).flatMap fun m => wordConcatExact W m m
  let covered := concatAll.flatMap fun u => tails.map fun tl => WordRunStack.takeBlank N (u +> tl)
  have htails_len : tails.length ≤ (N + 1) ^ 2 :=
    length_enumClampedRegs_le numRegs h_regs_le spec.regWord N (spec.base +> default)
  have hcovered_le : covered.length ≤ concatAll.length * (N + 1) ^ 2 := by
    apply length_flatMap_le
    intro u _
    rw [List.length_map]
    exact htails_len
  have hconcat_bound : concatAll.length * b ^ (N + maxLen - 1) ≤ a ^ (N + maxLen) := by
    rw [length_range_flatMap_eq]
    exact sumConcatLengths_bound a b hab W hstep (N + maxLen) (by omega)
  have hcov_scaled : covered.length * b ^ (N + maxLen - 1) ≤ (N + 1) ^ 2 * a ^ (N + maxLen) := by
    calc covered.length * b ^ (N + maxLen - 1)
        ≤ (concatAll.length * (N + 1) ^ 2) * b ^ (N + maxLen - 1) :=
          Nat.mul_le_mul_right _ hcovered_le
      _ = (N + 1) ^ 2 * (concatAll.length * b ^ (N + maxLen - 1)) := by ring
      _ ≤ (N + 1) ^ 2 * a ^ (N + maxLen) := Nat.mul_le_mul_left _ hconcat_bound
  have hlin_cube : a ^ (N - 3) * L ^ 3 ≤ (a + 1) ^ N := by
    have hlin := linear_pow_le_succ_pow a L hL_pos
    have hcube : (a ^ (L - 1) * L) ^ 3 ≤ ((a + 1) ^ L) ^ 3 := Nat.pow_le_pow_left hlin 3
    have hL3 : (a ^ (L - 1) * L) ^ 3 = a ^ (N - 3) * L ^ 3 := by
      have hexp : (L - 1) * 3 = N - 3 := by dsimp [N]; omega
      rw [Nat.mul_pow, ← Nat.pow_mul, hexp]
    have hR3 : ((a + 1) ^ L) ^ 3 = (a + 1) ^ N := by
      rw [← Nat.pow_mul]
      dsimp [N]
      rw [Nat.mul_comm]
    rw [hL3, hR3] at hcube
    exact hcube
  have hstrict_lhs : (N + 1) ^ 2 * B ^ n * a ^ (N + maxLen) < a ^ (N - 3) * L ^ 3 := by
    have hN1 : (N + 1) ^ 2 ≤ 16 * L ^ 2 := by
      have hle : N + 1 ≤ 4 * L := by dsimp [N]; omega
      nlinarith
    have ha_split : a ^ (N + maxLen) = a ^ (N - 3) * a ^ (maxLen + 3) := by
      rw [← Nat.pow_add]
      exact congrArg (a ^ ·) (by omega)
    have h16L : 16 * B ^ n * a ^ (maxLen + 3) < L := by dsimp [L]; omega
    have haN3_pos : 0 < a ^ (N - 3) := Nat.pow_pos ha_pos
    have hL2_pos : 0 < L ^ 2 := by nlinarith
    calc (N + 1) ^ 2 * B ^ n * a ^ (N + maxLen)
        ≤ (16 * L ^ 2) * B ^ n * (a ^ (N - 3) * a ^ (maxLen + 3)) := by
          rw [ha_split]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN1)
      _ = (16 * B ^ n * a ^ (maxLen + 3)) * (a ^ (N - 3) * L ^ 2) := by ring
      _ < L * (a ^ (N - 3) * L ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h16L (Nat.mul_pos haN3_pos hL2_pos)
      _ = a ^ (N - 3) * L ^ 3 := by ring
  have hrhs_le : (a + 1) ^ N ≤ B ^ N * b ^ (N + maxLen - 1) := by
    rw [ha_succ, Nat.mul_pow]
    have hbpow : b ^ N ≤ b ^ (N + maxLen - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_left (B ^ N) hbpow
  have hBN_split : B ^ N = B ^ n * B ^ M := by
    rw [← hnM, Nat.pow_add]
  have hbpow_pos : 0 < b ^ (N + maxLen - 1) := Nat.pow_pos (by omega)
  have hdenom_pos : 0 < B ^ n * b ^ (N + maxLen - 1) := Nat.mul_pos hBn_pos hbpow_pos
  have hcov_lt_BM : covered.length < B ^ M := by
    have h1 : covered.length * (B ^ n * b ^ (N + maxLen - 1)) ≤
        (N + 1) ^ 2 * B ^ n * a ^ (N + maxLen) := by
      calc covered.length * (B ^ n * b ^ (N + maxLen - 1))
          = B ^ n * (covered.length * b ^ (N + maxLen - 1)) := by ring
        _ ≤ B ^ n * ((N + 1) ^ 2 * a ^ (N + maxLen)) := Nat.mul_le_mul_left _ hcov_scaled
        _ = (N + 1) ^ 2 * B ^ n * a ^ (N + maxLen) := by ring
    have h2 : a ^ (N - 3) * L ^ 3 ≤ B ^ M * (B ^ n * b ^ (N + maxLen - 1)) := by
      calc a ^ (N - 3) * L ^ 3
          ≤ (a + 1) ^ N := hlin_cube
        _ ≤ B ^ N * b ^ (N + maxLen - 1) := hrhs_le
        _ = B ^ M * (B ^ n * b ^ (N + maxLen - 1)) := by rw [hBN_split]; ring
    have hmul_lt :
        covered.length * (B ^ n * b ^ (N + maxLen - 1)) <
          B ^ M * (B ^ n * b ^ (N + maxLen - 1)) :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hstrict_lhs h2)
    exact (Nat.mul_lt_mul_right hdenom_pos).mp hmul_lt
  let p := WordRunStack.takeBlank n (encHalf spec (getRegs s) (getFrames s))
  let candidates := (allFinWords B M).map (p ++ ·)
  have hcand_nodup : candidates.Nodup :=
    nodup_map_of_injective (p ++ ·) (fun u v h => append_left_cancel p u v h)
      (nodup_allFinWords B M)
  have hcand_len : covered.length < candidates.length := by
    simp only [candidates, List.length_map, length_allFinWords]
    exact hcov_lt_BM
  rcases exists_mem_not_mem_of_nodup_lt hcand_nodup hcand_len with
    ⟨w₀, hw₀_cand, hw₀_not_cov⟩
  rcases List.mem_map.mp hw₀_cand with ⟨v, hv_all, rfl⟩
  refine ⟨(p ++ v) +> default, ?_, ?_⟩
  · intro i hi
    exact WordRunStack.nth_takeBlank_append_of_lt n
      (encHalf spec (getRegs s) (getFrames s)) v default i hi
  · intro s' _ heq
    apply hw₀_not_cov
    have hpv_len : (p ++ v).length = N := by
      rw [List.length_append, WordRunStack.takeBlank_length,
        length_mem_allFinWords B M v hv_all, hnM]
    have htake_bad : WordRunStack.takeBlank N ((p ++ v) +> default) = p ++ v := by
      rw [takeBlank_append_of_le (p ++ v) N default (le_of_eq hpv_len.symm),
        List.take_of_length_le (le_of_eq hpv_len)]
    dsimp only at heq
    rw [← htake_bad, ← heq, encHalf_eq_concatWords]
    let regs := getRegs s'
    let xs := getFrames s'
    let ws := expandFrameWords spec xs
    have hws_W : ∀ w ∈ ws, w ∈ W := mem_expandFrameWords spec toks h_cover xs
    have hws_len : ∀ w ∈ ws, 1 ≤ w.length ∧ w.length ≤ maxLen :=
      fun w hw => hW w (hws_W w hw)
    rcases takeWordsUpTo_spec h_max_pos ws N hws_len with
      ⟨⟨ws₂, hsplit⟩, hsub, hlen_ws₁, hlt_NM, hor⟩
    let ws₁ := takeWordsUpTo N ws
    let u := concatWords ws₁
    have hu_mem : u ∈ concatAll := by
      simp only [concatAll, List.mem_flatMap, List.mem_range]
      exact ⟨u.length, hlt_NM, mem_wordConcatExact W ws₁ u.length u.length
        (fun w hw => ⟨hws_W w (hsub w hw), (hws_len w (hsub w hw)).1⟩) hlen_ws₁ rfl⟩
    let clampedRegs : Fin numRegs → ℕ := fun i => min (regs i) N
    have htl_mem : encRegs spec clampedRegs ∈ tails :=
      mem_enumClampedRegs numRegs spec.regWord N (spec.base +> default) clampedRegs
        (fun i => Nat.min_le_right _ _)
    rcases hor with heq_ws | hge_N
    · change WordRunStack.takeBlank N (concatWords ws +> encRegs spec regs) ∈ covered
      rw [heq_ws]
      by_cases hle_u : u.length ≤ N
      · have htake_eq : WordRunStack.takeBlank N (u +> encRegs spec regs) =
            WordRunStack.takeBlank N (u +> encRegs spec clampedRegs) := by
          rw [takeBlank_append_of_ge u N _ hle_u, takeBlank_append_of_ge u N _ hle_u]
          have hclamp := takeBlank_encRegsAux_clamp numRegs spec.regWord h_reg_pos regs N
            (spec.base +> default)
          exact congrArg (u ++ ·)
            (takeBlank_congr_of_le (Nat.sub_le N u.length) hclamp)
        rw [htake_eq]
        exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨_, htl_mem, rfl⟩⟩
      · have hgt : N ≤ u.length := by omega
        have htake_eq : WordRunStack.takeBlank N (u +> encRegs spec regs) =
            WordRunStack.takeBlank N (u +> encRegs spec clampedRegs) := by
          rw [takeBlank_append_of_le u N _ hgt, takeBlank_append_of_le u N _ hgt]
        rw [htake_eq]
        exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨_, htl_mem, rfl⟩⟩
    · change WordRunStack.takeBlank N (concatWords ws +> encRegs spec regs) ∈ covered
      rw [hsplit, concatWords_append, WordRunStack.append_assoc_blank]
      have htake_eq : WordRunStack.takeBlank N (u +> (concatWords ws₂ +> encRegs spec regs)) =
          WordRunStack.takeBlank N (u +> encRegs spec clampedRegs) := by
        rw [takeBlank_append_of_le u N _ hge_N, takeBlank_append_of_le u N _ hge_N]
      rw [htake_eq]
      exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨_, htl_mem, rfl⟩⟩


end BusyBeaver.WordRunReduction
