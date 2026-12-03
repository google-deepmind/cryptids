/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.MachineDef

/-!
# Bootloader Simulation Engine & Pure-Kernel `FastBoot` Verifier

Provides three complementary constructive bootstrapping layers, checked purely in the
Lean kernel with zero `sorry`, zero custom axioms, zero `Classical.choice`, and zero
`native_decide`:

1. **Parametric `Boot2CellDirectHW` engine (§1–§3)**: verifies 2-cell MSB-first introspective
   bootloading (`encode2CellChunks`) for arbitrary chunk width `b ≥ 2`, chunk count `K`,
   chunk table `chunks : ℕ → ℕ`, and exit direction (`Boot2CellDirectHW.reaches_booted`).
2. **Pure-kernel run-length accelerated `FastBoot` prover (§4)**: collapses contiguous
   self-loop runs in `zstepFast` / `zstepsFast` with constructive soundness
   (`reaches_of_zstepsFast`) so large concrete bootstraps verify via chunked `decide +kernel`.
3. **Concrete `RecordBoot` theorem (§5)**: proves `recordMachine.Reaches Config.init
   recordBootedZConfig.toConfig` (`recordMachine_boot`) from the all-`false` blank tape.
-/

@[expose] public section

namespace ZfcIndependentTm.Bootloader

open ZfcIndependentTm

/-! ## 1. 2-Cell MSB-First Chunk Encoding Helpers -/

/-- Encode `val` (mod `2^b`) as `b` MSB-first 2-cell pairs (`0 ↦ [true, false]`, `1 ↦ [true,
true]`). -/
def encode2CellMSB : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, val => encode2CellMSB b (val / 2) ++ [true, val % 2 == 1]

/-- Encode the first `r` chunks `chunks 0, ..., chunks (r - 1)` as `b`-pair 2-cell blocks. -/
def encode2CellChunks (b : ℕ) (chunks : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | r + 1 => encode2CellChunks b chunks r ++ encode2CellMSB b (chunks r)

/-- Bit written by state `shw s` (`0 ≤ s < 2*b + 3`): `[true, false]^b ++ [false, true, true]`. -/
def shwWriteBit (b s : ℕ) : Bool :=
  if s < 2 * b then s % 2 == 0
  else if s == 2 * b then false
  else true

theorem encode2CellMSB_length (b val : ℕ) : (encode2CellMSB b val).length = 2 * b := by
  induction b generalizing val with
  | zero => rfl
  | succ b ih =>
    simp only [encode2CellMSB, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem encode2CellChunks_length (b : ℕ) (chunks : ℕ → ℕ) (r : ℕ) :
    (encode2CellChunks b chunks r).length = 2 * r * b := by
  induction r with
  | zero => simp [encode2CellChunks]
  | succ r ih =>
    simp only [encode2CellChunks, List.length_append, encode2CellMSB_length, ih]
    rw [Nat.mul_add, Nat.add_mul]

private theorem replicate_add (m n : ℕ) (x : Bool) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem range_map_shwWriteBit_prefix (b : ℕ) :
    (List.range (2 * b)).map (fun i => i % 2 == 0) = encode2CellMSB b 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h2 : 2 * (b + 1) = 2 * b + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, ih]
    have heven : ((2 * b) % 2 == 0) = true := by simp
    have hodd : ((2 * b + 1) % 2 == 0) = false := by
      have : (2 * b + 1) % 2 = 1 := by omega
      simp [this]
    rw [heven, hodd]
    simp [encode2CellMSB]

private theorem range_map_shwWriteBit (b : ℕ) :
    (List.range (2 * b + 3)).map (shwWriteBit b) =
      encode2CellMSB b 0 ++ [false, true, true] := by
  have h1 : 2 * b + 3 = ((2 * b + 1) + 1) + 1 := by omega
  rw [h1, List.range_succ, List.range_succ, List.range_succ,
    List.map_append, List.map_append, List.map_append,
    List.map_singleton, List.map_singleton, List.map_singleton]
  have hpref : (List.range (2 * b)).map (shwWriteBit b) =
      (List.range (2 * b)).map (fun i => i % 2 == 0) := by
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [shwWriteBit, hi]
  rw [hpref, range_map_shwWriteBit_prefix]
  have hs0 : shwWriteBit b (2 * b) = false := by simp [shwWriteBit]
  have hs1 : shwWriteBit b (2 * b + 1) = true := by
    unfold shwWriteBit
    have hlt : ¬ (2 * b + 1 < 2 * b) := by omega
    have hne : (2 * b + 1 == 2 * b) = false := by simp
    simp [hlt, hne]
  have hs2 : shwWriteBit b (2 * b + 1 + 1) = true := by
    unfold shwWriteBit
    have hlt : ¬ (2 * b + 1 + 1 < 2 * b) := by omega
    have hne : (2 * b + 1 + 1 == 2 * b) = false := by rw [beq_eq_false_iff_ne]; omega
    simp [hlt, hne]
  rw [hs0, hs1, hs2]
  simp [List.append_assoc]

/-! ## 2. Parametric Gadget Lemmas (`Q`-chain, `inc_c`, `shw`) -/

section BootGadgets

variable {N : ℕ} (M : TM N)

/-- `Q`-chain right-scan across `n` explicit `false` cells before `nextCur :: R`. -/
private theorem zsteps_Q_scan_prefix (Q : ℕ → Fin N) (a n : ℕ)
    (hQ : ∀ i < n, M.trans (Q (a + i)) false = Transition.go false .R (Q (a + i + 1)))
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    M.zsteps n ⟨some (Q a), head, Zipper.withRightPrefix L (List.replicate n false) nextCur R⟩ =
      ⟨some (Q (a + n)), head + n, ⟨List.replicate n false ++ L, nextCur, R⟩⟩ := by
  induction n generalizing a L head with
  | zero => simp
  | succ n ih =>
    have h0 : M.trans (Q a) false = Transition.go false .R (Q (a + 1)) := by
      simpa using hQ 0 (by omega)
    have h1 :
        M.zstep ⟨some (Q a), head,
          Zipper.withRightPrefix L (List.replicate (n + 1) false) nextCur R⟩ =
          ⟨some (Q (a + 1)), head + 1,
            Zipper.withRightPrefix (false :: L) (List.replicate n false) nextCur R⟩ := by
      rw [List.replicate_succ]
      cases hrep : List.replicate n false with
      | nil => simp [TM.zstep, h0]
      | cons y ys => simp [TM.zstep, h0]
    have hQ' : ∀ i < n,
      M.trans (Q (a + 1 + i)) false = Transition.go false .R (Q (a + 1 + i + 1)) := by
      intro i hi
      have h := hQ (i + 1) (by omega)
      have heq1 : a + (i + 1) = a + 1 + i := by omega
      rw [heq1] at h
      exact h
    rw [TM.zsteps_succ, h1, ih (a + 1) hQ' (false :: L) (head + 1)]
    have ha : a + 1 + n = a + (n + 1) := by omega
    have hh : head + 1 + (n : ℤ) = head + ((n + 1 : ℕ) : ℤ) := by omega
    have hL : List.replicate n false ++ (false :: L) = List.replicate (n + 1) false ++ L := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    exact ZConfig.ext (by rw [ha]) hh (Zipper.ext hL rfl rfl)

/-- `Q`-chain right-scan across `n` blank cells (`right = []`). -/
private theorem zsteps_Q_scan_blank (Q : ℕ → Fin N) (a n : ℕ)
    (hQ : ∀ i < n, M.trans (Q (a + i)) false = Transition.go false .R (Q (a + i + 1)))
    (L : List Bool) (head : ℤ) :
    M.zsteps n ⟨some (Q a), head, ⟨L, false, []⟩⟩ =
      ⟨some (Q (a + n)), head + n, ⟨List.replicate n false ++ L, false, []⟩⟩ := by
  induction n generalizing a L head with
  | zero => simp
  | succ n ih =>
    have h0 : M.trans (Q a) false = Transition.go false .R (Q (a + 1)) := by
      simpa using hQ 0 (by omega)
    have h1 : M.zstep ⟨some (Q a), head, ⟨L, false, []⟩⟩ =
        ⟨some (Q (a + 1)), head + 1, ⟨false :: L, false, []⟩⟩ := by
      simp [TM.zstep, h0]
    have hQ' : ∀ i < n,
      M.trans (Q (a + 1 + i)) false = Transition.go false .R (Q (a + 1 + i + 1)) := by
      intro i hi
      have h := hQ (i + 1) (by omega)
      have heq1 : a + (i + 1) = a + 1 + i := by omega
      rw [heq1] at h
      exact h
    rw [TM.zsteps_succ, h1, ih (a + 1) hQ' (false :: L) (head + 1)]
    have ha : a + 1 + n = a + (n + 1) := by omega
    have hh : head + 1 + (n : ℤ) = head + ((n + 1 : ℕ) : ℤ) := by omega
    have hL : List.replicate n false ++ (false :: L) = List.replicate (n + 1) false ++ L := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    exact ZConfig.ext (by rw [ha]) hh (Zipper.ext hL rfl rfl)

/-- 2-cell binary increment (`inc_c_val`, `inc_c_hdr`, `r_c_even`, `r_c_odd`):
starting in `inc_c_val` on the rightmost cell (LSB `val`) of `encode2CellMSB b val` with
`val + 1 < 2^b`, increments `[C]` in place to `encode2CellMSB b (val + 1)` and returns right
onto `nextCur :: R` in state `r_c_even` at `head + 1`. -/
private theorem zsteps_inc_c (inc_c_val inc_c_hdr r_c_even r_c_odd : Fin N)
    (hiv1 : M.trans inc_c_val true = Transition.go false .L inc_c_hdr)
    (hiv0 : M.trans inc_c_val false = Transition.go true .R r_c_even)
    (hih1 : M.trans inc_c_hdr true = Transition.go true .L inc_c_val)
    (hre1 : M.trans r_c_even true = Transition.go true .R r_c_odd)
    (hro0 : M.trans r_c_odd false = Transition.go false .R r_c_even)
    (b val : ℕ) (hb : val + 1 < 2 ^ b)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some inc_c_val, head,
        ⟨(encode2CellMSB b val).reverse.tail ++ L,
          (encode2CellMSB b val).reverse.headD false,
          nextCur :: R⟩⟩ =
      ⟨some r_c_even, head + 1,
        ⟨(encode2CellMSB b (val + 1)).reverse ++ L, nextCur, R⟩⟩ := by
  induction b generalizing val L R nextCur head with
  | zero =>
    simp at hb
  | succ b ih =>
    have hrev_val :
        (encode2CellMSB (b + 1) val).reverse =
          (val % 2 == 1) :: true :: (encode2CellMSB b (val / 2)).reverse := by
      simp [encode2CellMSB, List.reverse_append]
    by_cases hmod : val % 2 = 0
    · -- Even: `cur = false` -> 1 step (`0 -> 1, R, r_c_even`)!
      have hdiv : (val + 1) / 2 = val / 2 := by omega
      have hm1 : (val + 1) % 2 = 1 := by omega
      have hrev_nxt :
          (encode2CellMSB (b + 1) (val + 1)).reverse =
            true :: true :: (encode2CellMSB b (val / 2)).reverse := by
        simp [encode2CellMSB, List.reverse_append, hdiv, hm1]
      refine ⟨1, by omega, ?_⟩
      rw [hrev_val, hrev_nxt]
      simp only [hmod, show (0 == 1) = false from rfl, List.tail_cons, List.headD_cons,
        TM.zsteps_one, TM.zstep, hiv0, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
        Dir.delta, List.cons_append]
    · -- Odd: `cur = true` -> carry into `b`-bit prefix via IH!
      have hm1 : val % 2 = 1 := by omega
      have hdiv_lt : val / 2 + 1 < 2 ^ b := by
        have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
        omega
      have hdiv_nxt : (val + 1) / 2 = val / 2 + 1 := by omega
      have hm_nxt : (val + 1) % 2 = 0 := by omega
      have hrev_nxt :
          (encode2CellMSB (b + 1) (val + 1)).reverse =
            false :: true :: (encode2CellMSB b (val / 2 + 1)).reverse := by
        simp [encode2CellMSB, List.reverse_append, hdiv_nxt, hm_nxt]
      -- `b` must be `≥ 1` because `val / 2 + 1 < 2 ^ b`!
      have hb_pos : 1 ≤ b := by
        cases b with
        | zero => simp at hdiv_lt
        | succ _ => omega
      have hpre_ne : (encode2CellMSB b (val / 2)).reverse ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [encode2CellMSB_length] at this
        omega
      have hpre_eq :
          (encode2CellMSB b (val / 2)).reverse =
            (encode2CellMSB b (val / 2)).reverse.headD false ::
              (encode2CellMSB b (val / 2)).reverse.tail := by
        cases h : (encode2CellMSB b (val / 2)).reverse with
        | nil => exact absurd h hpre_ne
        | cons x xs => rfl
      -- Steps 1-2: `inc_c_val` (`1->0,L,inc_c_hdr`) -> `inc_c_hdr` (`1->1,L,inc_c_val`)
      have h12 :
          M.zsteps 2 ⟨some inc_c_val, head,
            ⟨true :: ((encode2CellMSB b (val / 2)).reverse ++ L), true, nextCur :: R⟩⟩ =
          ⟨some inc_c_val, head - 2,
            ⟨(encode2CellMSB b (val / 2)).reverse.tail ++ L,
              (encode2CellMSB b (val / 2)).reverse.headD false,
              true :: false :: nextCur :: R⟩⟩ := by
        rw [hpre_eq]
        simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hiv1, hih1, Zipper.step, Zipper.write,
          Zipper.move, Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta,
            List.cons_append]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      rcases ih (val / 2) hdiv_lt L (false :: nextCur :: R) true (head - 2) with ⟨k', _, hk'⟩
      -- Last 2 steps: `r_c_even` (`1->1,R,r_c_odd`) -> `r_c_odd` (`0->0,R,r_c_even`)
      have h34 :
          M.zsteps 2 ⟨some r_c_even, head - 2 + 1,
            ⟨(encode2CellMSB b (val / 2 + 1)).reverse ++ L, true, false :: nextCur :: R⟩⟩ =
          ⟨some r_c_even, head + 1,
            ⟨false :: true :: ((encode2CellMSB b (val / 2 + 1)).reverse ++ L), nextCur, R⟩⟩ := by
        simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hre1, hro0, Zipper.step, Zipper.write,
          Zipper.move, Zipper.moveRight, List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      refine ⟨2 + (k' + 2), by omega, ?_⟩
      rw [hrev_val, hrev_nxt]
      simp only [hm1, beq_self_eq_true, List.tail_cons, List.headD_cons, List.cons_append]
      rw [TM.zsteps_add, TM.zsteps_add, h12, hk', h34]

/-- Tail loop for `shw s .. shw (2*b + 2)` (`s ≥ 3`, reading `n` `false` cells and transitioning to
`q0`). -/
private theorem zsteps_shw_tail (shw : ℕ → Fin N) (q0 : Fin N) (b s n : ℕ)
    (hsn : s + n = 2 * b + 3) (hn : 0 < n)
    (hshw : ∀ i < n, M.trans (shw (s + i)) false =
      Transition.go (shwWriteBit b (s + i)) .R (if s + i + 1 = 2 * b + 3 then q0 else shw (s + i +
        1)))
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    M.zsteps n ⟨some (shw s), head, Zipper.withRightPrefix L (List.replicate n false) nextCur R⟩ =
      ⟨some q0, head + n,
        ⟨((List.range n).map fun i => shwWriteBit b (s + i)).reverse ++ L, nextCur, R⟩⟩ := by
  induction n generalizing s L head with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hs_last : s + 1 = 2 * b + 3 := by omega
      have h0 : M.trans (shw s) false = Transition.go (shwWriteBit b s) .R q0 := by
        have h := hshw 0 (by omega)
        simpa [hs_last] using h
      simp [TM.zsteps_one, TM.zstep, h0, List.range_succ]
    | succ n' =>
      have hs_not : s ≠ 2 * b + 2 := by omega
      have h0 : M.trans (shw s) false = Transition.go (shwWriteBit b s) .R (shw (s + 1)) := by
        have h := hshw 0 (by omega)
        simpa [hs_not] using h
      have h1 :
          M.zstep ⟨some (shw s), head,
            Zipper.withRightPrefix L (List.replicate (n' + 2) false) nextCur R⟩ =
          ⟨some (shw (s + 1)), head + 1,
            Zipper.withRightPrefix (shwWriteBit b s :: L) (List.replicate (n' +
              1) false) nextCur R⟩ := by
        simp [TM.zstep, h0, List.replicate_succ]
      have hshw' : ∀ i < n' + 1, M.trans (shw (s + 1 + i)) false =
          Transition.go (shwWriteBit b (s + 1 + i)) .R
            (if s + 1 + i + 1 = 2 * b + 3 then q0 else shw (s + 1 + i + 1)) := by
        intro i hi
        have h := hshw (i + 1) (by omega)
        have he1 : s + (i + 1) = s + 1 + i := by omega
        rw [he1] at h
        exact h
      rw [TM.zsteps_succ, h1,
        ih (s + 1) (by omega) (by omega) hshw' (shwWriteBit b s :: L) (head + 1)]
      have hh : head + 1 + ((n' + 1 : ℕ) : ℤ) = head + ((n' + 2 : ℕ) : ℤ) := by omega
      have hmap :
          ((List.range (n' + 1)).map fun i => shwWriteBit b (s + 1 + i)).reverse ++
              (shwWriteBit b s :: L) =
            ((List.range (n' + 2)).map fun i => shwWriteBit b (s + i)).reverse ++ L := by
        have hsplit :
            (List.range (n' + 2)).map (fun i => shwWriteBit b (s + i)) =
              shwWriteBit b s :: (List.range (n' + 1)).map (fun i => shwWriteBit b (s + 1 + i)) :=
                by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
          congr 1
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          have : s + (i + 1) = s + 1 + i := by omega
          rw [this]
        rw [hsplit, List.reverse_cons]
        simp [List.append_assoc]
      exact ZConfig.ext rfl hh (Zipper.ext hmap rfl rfl)

/-- Complete `shw` shift-wall gadget (`2 * b + 3` steps):
from `shw 0` on `false :: false :: true :: (List.replicate (2 * b) false ++ nextCur :: R)`,
writes `encode2CellMSB b 0 ++ [false, true, true]` (`(10)^b ++ 011`) and enters `q0` on `nextCur`.
-/
private theorem zsteps_shw (shw : ℕ → Fin N) (q0 : Fin N) (b : ℕ) (hb : 2 ≤ b)
    (hs0 : M.trans (shw 0) false = Transition.go true .R (shw 1))
    (hs1 : M.trans (shw 1) false = Transition.go false .R (shw 2))
    (hs2 : M.trans (shw 2) true = Transition.go true .R (shw 3))
    (hst : ∀ s, 3 ≤ s → s < 2 * b + 3 →
      M.trans (shw s) false =
        Transition.go (shwWriteBit b s) .R (if s + 1 = 2 * b + 3 then q0 else shw (s + 1)))
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    M.zsteps (2 * b + 3)
      ⟨some (shw 0), head,
        ⟨L, false, false :: true :: (List.replicate (2 * b) false ++ nextCur :: R)⟩⟩ =
      ⟨some q0, head + (2 * b + 3),
        ⟨[true, true, false] ++ (encode2CellMSB b 0).reverse ++ L, nextCur, R⟩⟩ := by
  have h123 :
      M.zsteps 3
        ⟨some (shw 0), head,
          ⟨L, false, false :: true :: (List.replicate (2 * b) false ++ nextCur :: R)⟩⟩ =
      ⟨some (shw 3), head + 3,
        Zipper.withRightPrefix (true :: false :: true :: L)
          (List.replicate (2 * b) false) nextCur R⟩ := by
    have h2b : 2 * b = (2 * b - 1) + 1 := by omega
    rw [h2b, List.replicate_succ]
    simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hs0, hs1, hs2,
      Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
      List.headD_cons, List.tail_cons, Dir.delta, Zipper.withRightPrefix_cons, List.cons_append]
    exact ZConfig.ext rfl (by dsimp only; omega) rfl
  have htail := zsteps_shw_tail M shw q0 b 3 (2 * b) (by omega) (by omega)
    (fun i hi => hst (3 + i) (by omega) (by omega))
    (true :: false :: true :: L) R nextCur (head + 3)
  have hsplit : 2 * b + 3 = 3 + 2 * b := by omega
  rw [hsplit, TM.zsteps_add, h123, htail]
  have hh : head + 3 + ((2 * b : ℕ) : ℤ) = head + (2 * (b : ℤ) + 3) := by omega
  have hL :
      ((List.range (2 * b)).map fun i => shwWriteBit b (3 + i)).reverse ++
          (true :: false :: true :: L) =
        [true, true, false] ++ (encode2CellMSB b 0).reverse ++ L := by
    have hfull := range_map_shwWriteBit b
    have h3 : (List.range (2 * b + 3)).map (shwWriteBit b) =
        true :: false :: true :: (List.range (2 * b)).map (fun i => shwWriteBit b (3 + i)) := by
      have hw0 : shwWriteBit b 0 = true := by
        unfold shwWriteBit
        have hlt : 0 < 2 * b := by omega
        simp [hlt]
      have hw1 : shwWriteBit b 1 = false := by
        unfold shwWriteBit
        have hlt : 1 < 2 * b := by omega
        simp [hlt]
      have hw2 : shwWriteBit b 2 = true := by
        unfold shwWriteBit
        have hlt : 2 < 2 * b := by omega
        simp [hlt]
      have hr : 2 * b + 3 = ((2 * b + 1) + 1) + 1 := by omega
      rw [hr, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, hw0, hw1, hw2]
      congr 3
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      have : i.succ.succ.succ = 3 + i := by omega
      rw [this]
    have hrev : (encode2CellMSB b 0 ++ [false, true, true]).reverse =
        [true, true, false] ++ (encode2CellMSB b 0).reverse := by
      simp [List.reverse_append]
    rw [← hrev, ← hfull, h3]
    simp [List.reverse_cons, List.append_assoc]
  exact ZConfig.ext rfl hh (Zipper.ext hL rfl rfl)

end BootGadgets

/-! ## 3. `Boot2CellDirectHW` Specification & Complete Bootloader Theorem -/

/-- Hardware state table for the 2-cell direct bootloader, supporting any chunk width `b ≥ 2`,
chunk count `K`, ROM chunk table `chunks`, exit direction `exitDir`, and any closed-partition
state-merged quotient via `state_map` (without state distinctness assumptions). -/
structure Boot2CellDirectHW (N : ℕ) : Type where
  b : ℕ
  K : ℕ
  m : ℕ
  chunks : ℕ → ℕ
  init_0 : Fin N
  init_1 : Fin N
  init_2 : Fin N := init_0
  init_3 : Fin N := init_0
  init_4 : Fin N := init_0
  init_5 : Fin N := init_0
  hasSentinelL : Bool := false
  Q : ℕ → Fin N
  harv_check : Fin N
  l_c : Fin N
  l_i : Fin N
  l_i_scan : Fin N
  l_wall1 : Fin N
  l_wall0 : Fin N
  inc_c_val : Fin N
  inc_c_hdr : Fin N
  r_c_even : Fin N
  r_c_odd : Fin N
  r_wall1 : Fin N
  r_wall2 : Fin N
  r_i : Fin N
  r_d : Fin N
  shw : ℕ → Fin N
  clean_i : Fin N
  vmStart : Fin N
  exitDir : Dir := .L

namespace Boot2CellDirectHW

/-- Sub-check for numeric bounds (`2 ≤ b`, `K + 2 ≤ m`, `2^b ≤ m`, `2*b + 4 ≤ m`, `chunks r < 2^b`,
`init_0 = 0`). -/
def checkParams {N : ℕ} [NeZero N] (hw : Boot2CellDirectHW N) : Bool :=
  (2 ≤ hw.b) &&
  (hw.K + 2 ≤ hw.m) &&
  (2 ^ hw.b ≤ hw.m) &&
  (2 * hw.b + 4 ≤ hw.m) &&
  decide (hw.init_0 = 0) &&
  ((List.range hw.K).all fun r => hw.chunks r < 2 ^ hw.b)

/-- Sub-check for `Q_0 .. Q_{m-1}` transitions (strictly respecting `DONT_CARE`s on `Q_j/1`!). -/
def checkQ {N : ℕ} (M : TM N) (hw : Boot2CellDirectHW N) : Bool :=
  let q0Ok := (List.range hw.m).all fun j =>
    let exp := if j + 1 < hw.m then Transition.go false .R (hw.Q (j + 1))
               else Transition.go false .L hw.harv_check
    M.trans (hw.Q j) false == exp
  let q1ChunksOk := (List.range hw.K).all fun r =>
    M.trans (hw.Q (r + 1)) true == Transition.go true .R (hw.Q (hw.m - 1 - hw.chunks r))
  let q1EndOk :=
    M.trans (hw.Q (hw.K + 1)) true == Transition.go false .L hw.clean_i
  q0Ok && q1ChunksOk && q1EndOk

/-- Sub-check for `shw 0 .. shw (2*b + 2)` (strictly respecting all `DONT_CARE`s!). -/
def checkShw {N : ℕ} (M : TM N) (hw : Boot2CellDirectHW N) : Bool :=
  (M.trans (hw.shw 0) false == Transition.go true .R (hw.shw 1)) &&
  (M.trans (hw.shw 1) false == Transition.go false .R (hw.shw 2)) &&
  (M.trans (hw.shw 2) true == Transition.go true .R (hw.shw 3)) &&
  ((List.range (2 * hw.b)).all fun i =>
    let s := 3 + i
    let nxt := if s + 1 == 2 * hw.b + 3 then hw.Q 0 else hw.shw (s + 1)
    M.trans (hw.shw s) false == Transition.go (shwWriteBit hw.b s) .R nxt)

/-- Coordinate shift introduced by `hasSentinelL` (`0` for `Boot_2Cell_Direct`, `4` for
`Boot_2Cell_k1`). -/
def xShift {N : ℕ} (hw : Boot2CellDirectHW N) : ℕ :=
  if hw.hasSentinelL then 4 else 0

/-- Reversed left-sentinel cells `[pos 2, pos 1, pos 0]` (with implicit blank `0` at `pos -1`
forming `01 01`). -/
def sentinelRev {N : ℕ} (hw : Boot2CellDirectHW N) : List Bool :=
  if hw.hasSentinelL then [true, false, true] else []

/-- Sub-check for `init_0..init_1` (`hasSentinelL = false`) or `init_0..init_5` (`hasSentinelL =
true`). -/
def checkInit {N : ℕ} (M : TM N) (hw : Boot2CellDirectHW N) : Bool :=
  if hw.hasSentinelL then
    (M.trans hw.init_0 false == Transition.go true .R hw.init_1) &&
    (M.trans hw.init_1 false == Transition.go false .R hw.init_2) &&
    (M.trans hw.init_2 false == Transition.go true .R hw.init_3) &&
    (M.trans hw.init_3 false == Transition.go false .R hw.init_4) &&
    (M.trans hw.init_4 false == Transition.go true .R hw.init_5) &&
    (M.trans hw.init_5 false == Transition.go true .R (hw.Q (hw.m - 3 - 2 * hw.b)))
  else
    (M.trans hw.init_0 false == Transition.go true .R hw.init_1) &&
    (M.trans hw.init_1 false == Transition.go true .R (hw.Q (hw.m - 3 - 2 * hw.b)))

/-- Sub-check for harvest driver, 2-cell `inc_c`, and `clean_i` (strictly respecting `DONT_CARE`s!).
-/
def checkDriver {N : ℕ} (M : TM N) (hw : Boot2CellDirectHW N) : Bool :=
  (M.trans hw.harv_check false == Transition.go true .L hw.l_c) &&
  (M.trans hw.harv_check true == Transition.go false .R (hw.Q (hw.m - 2 - 2 * hw.b))) &&
  (M.trans hw.l_c false == Transition.go false .L hw.l_c) &&
  (M.trans hw.l_c true == Transition.go true .L hw.l_i) &&
  (M.trans hw.l_i false == Transition.go false .L hw.l_i_scan) &&
  (M.trans hw.l_i true == Transition.go false .L (hw.shw 0)) &&
  (M.trans hw.l_i_scan false == Transition.go false .L hw.l_i_scan) &&
  (M.trans hw.l_i_scan true == Transition.go true .L hw.l_wall1) &&
  (M.trans hw.l_wall1 true == Transition.go true .L hw.l_wall0) &&
  (M.trans hw.l_wall0 false == Transition.go false .L hw.inc_c_val) &&
  (M.trans hw.inc_c_val true == Transition.go false .L hw.inc_c_hdr) &&
  (M.trans hw.inc_c_val false == Transition.go true .R hw.r_c_even) &&
  (M.trans hw.inc_c_hdr true == Transition.go true .L hw.inc_c_val) &&
  (M.trans hw.r_c_even true == Transition.go true .R hw.r_c_odd) &&
  (M.trans hw.r_c_even false == Transition.go false .R hw.r_wall1) &&
  (M.trans hw.r_c_odd false == Transition.go false .R hw.r_c_even) &&
  (M.trans hw.r_wall1 true == Transition.go true .R hw.r_wall2) &&
  (M.trans hw.r_wall2 true == Transition.go true .R hw.r_i) &&
  (M.trans hw.r_i false == Transition.go false .R hw.r_i) &&
  (M.trans hw.r_i true == Transition.go true .R hw.r_d) &&
  (M.trans hw.r_d false == Transition.go false .R hw.r_d) &&
  (M.trans hw.r_d true == Transition.go false .L hw.harv_check) &&
  (M.trans hw.clean_i false == Transition.go false .L hw.clean_i) &&
  (M.trans hw.clean_i true == Transition.go false hw.exitDir hw.vmStart)

/-- Complete decidable kernel check for the 2-cell direct bootloader (any closed-partition
quotient). -/
def checkBoot {N : ℕ} [NeZero N] (M : TM N) (hw : Boot2CellDirectHW N) : Bool :=
  hw.checkParams && hw.checkInit M && hw.checkQ M && hw.checkShw M && hw.checkDriver M

/-- Round `r` (`0 ≤ r ≤ K`) Zipper configuration invariant. -/
def roundZConfig {N : ℕ} (hw : Boot2CellDirectHW N) (r : ℕ) : ZConfig N :=
  ⟨some (hw.Q 0), ((2 * r * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
    ⟨[true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++
        ((encode2CellChunks hw.b hw.chunks r).reverse ++ hw.sentinelRev),
      false,
      List.replicate r false ++ [true]⟩⟩

/-- Final 2-cell ROM + `(10)^b` padding + `01` delimiter (preceded by `01 01` when `hasSentinelL =
true`). -/
def bootedTapeBits {N : ℕ} (hw : Boot2CellDirectHW N) : List Bool :=
  (if hw.hasSentinelL then [false, true, false, true] else []) ++
    encode2CellChunks hw.b hw.chunks hw.K ++ encode2CellMSB hw.b 0 ++ [false, true]

/-- Final booted Zipper configuration at `vmStart`. -/
def bootedZConfig {N : ℕ} (hw : Boot2CellDirectHW N) : ZConfig N :=
  let payloadRev := (encode2CellMSB hw.b 0).reverse ++
    ((encode2CellChunks hw.b hw.chunks hw.K).reverse ++ hw.sentinelRev)
  match hw.exitDir with
  | .L =>
    ⟨some hw.vmStart, ((2 * hw.K * hw.b + 2 * hw.b + hw.xShift : ℕ) : ℤ),
      ⟨false :: payloadRev, true, []⟩⟩
  | .R =>
    ⟨some hw.vmStart, ((2 * hw.K * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
      ⟨false :: true :: false :: payloadRev, false, []⟩⟩

/-- **Main `Boot_2Cell_Direct` / `Boot_2Cell_k1` Correctness Theorem** (zero `sorry`, zero
`native_decide`,
zero `Classical.choice`): if `hw.checkBoot M = true`, then starting from `Config.init`
(state `0`, head `0`, all-`false` tape), `M` reaches `hw.bootedZConfig.toConfig`! -/
theorem reaches_booted {N : ℕ} [NeZero N] (M : TM N) (hw : Boot2CellDirectHW N)
    (hboot : hw.checkBoot M = true) :
    M.Reaches Config.init hw.bootedZConfig.toConfig := by
  -- 1. Unpack `checkParams`, `checkInit`, `checkQ`, `checkShw`, `checkDriver`
  have hparts : hw.checkParams = true ∧ hw.checkInit M = true ∧ hw.checkQ M = true ∧
      hw.checkShw M = true ∧ hw.checkDriver M = true := by
    unfold checkBoot at hboot
    simp only [Bool.and_eq_true] at hboot
    exact ⟨hboot.1.1.1.1, hboot.1.1.1.2, hboot.1.1.2, hboot.1.2, hboot.2⟩
  rcases hparts with ⟨hP, hIn, hQ, hSh, hDr⟩
  have hP' : 2 ≤ hw.b ∧ hw.K + 2 ≤ hw.m ∧ 2 ^ hw.b ≤ hw.m ∧ 2 * hw.b + 4 ≤ hw.m ∧
      hw.init_0 = 0 ∧ ∀ r < hw.K, hw.chunks r < 2 ^ hw.b := by
    unfold checkParams at hP
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hP
    exact ⟨hP.1.1.1.1.1, hP.1.1.1.1.2, hP.1.1.1.2, hP.1.1.2, hP.1.2, hP.2⟩
  rcases hP' with ⟨hb2, hKm, hpowm, hbm, hinit0_eq, hchunks_lt⟩
  have hQ' :
      (∀ j < hw.m, M.trans (hw.Q j) false =
        if j + 1 < hw.m then Transition.go false .R (hw.Q (j + 1))
        else Transition.go false .L hw.harv_check) ∧
      (∀ r < hw.K,
        M.trans (hw.Q (r + 1)) true = Transition.go true .R (hw.Q (hw.m - 1 - hw.chunks r))) ∧
      M.trans (hw.Q (hw.K + 1)) true = Transition.go false .L hw.clean_i := by
    unfold checkQ at hQ
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hQ
    exact ⟨hQ.1.1, hQ.1.2, hQ.2⟩
  rcases hQ' with ⟨hQ0, hQ1c, hQ1end⟩
  have hQ_step : ∀ j,
    j + 1 < hw.m → M.trans (hw.Q j) false = Transition.go false .R (hw.Q (j + 1)) := by
    intro j hj
    have h := hQ0 j (by omega)
    simpa [hj] using h
  have hQ_last : M.trans (hw.Q (hw.m - 1)) false = Transition.go false .L hw.harv_check := by
    have h := hQ0 (hw.m - 1) (by omega)
    have hnot : ¬ (hw.m - 1 + 1 < hw.m) := by omega
    simpa [hnot] using h
  have hSh' :
      M.trans (hw.shw 0) false = Transition.go true .R (hw.shw 1) ∧
      M.trans (hw.shw 1) false = Transition.go false .R (hw.shw 2) ∧
      M.trans (hw.shw 2) true = Transition.go true .R (hw.shw 3) ∧
      (∀ s, 3 ≤ s → s < 2 * hw.b + 3 →
        M.trans (hw.shw s) false =
          Transition.go (shwWriteBit hw.b s) .R (if s + 1 = 2 * hw.b +
            3 then hw.Q 0 else hw.shw (s + 1))) := by
    unfold checkShw at hSh
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hSh
    refine ⟨hSh.1.1.1, hSh.1.1.2, hSh.1.2, fun s hs1 hs2 => ?_⟩
    have h := hSh.2 (s - 3) (by omega)
    have hs : 3 + (s - 3) = s := by omega
    rw [hs] at h
    by_cases hlast : s + 1 = 2 * hw.b + 3 <;> simpa [hlast] using h
  rcases hSh' with ⟨hshw0, hshw1, hshw2, hshwt⟩
  unfold checkDriver at hDr
  simp only [Bool.and_eq_true, beq_iff_eq] at hDr
  rcases hDr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhc0, hhc1⟩, hlc0⟩, hlc1⟩,
    hli0⟩, hli1⟩, hlis0⟩, hlis1⟩, hlw1⟩, hlw0⟩, hiv1⟩, hiv0⟩, hih1⟩,
    hre1⟩, hre0⟩, hro0⟩, hrw1⟩, hrw2⟩, hri0⟩, hri1⟩, hrd0⟩, hrd1⟩, hcl0⟩, hcl1⟩
  -- 2. Phase 1 (`boot_init`): `Config.init` → `roundZConfig 0`
  have hInit : M.Reaches Config.init (hw.roundZConfig 0).toConfig := by
    let Linit := if hw.hasSentinelL then [false, true, false, true] else []
    have hLinit_hd : Linit.headD false = false := by
      cases h : hw.hasSentinelL <;> simp [Linit, h]
    have hLinit_tl : Linit.tail = hw.sentinelRev := by
      cases h : hw.hasSentinelL <;> simp [Linit, sentinelRev, h]
    have h12_ex : ∃ k0, M.zsteps k0 ZConfig.init =
        ⟨some (hw.Q (hw.m - 3 - 2 * hw.b)), 2 + hw.xShift,
          ⟨[true, true] ++ Linit, false, []⟩⟩ := by
      cases hsen : hw.hasSentinelL with
      | false =>
        simp only [checkInit, hsen, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq] at hIn
        rcases hIn with ⟨hinit0, hinit1⟩
        refine ⟨2, ?_⟩
        simp only [ZConfig.init, ← hinit0_eq, xShift, Linit, hsen, Bool.false_eq_true, ↓reduceIte,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hinit0, hinit1,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          Zipper.blank, List.headD_nil, List.tail_nil, Dir.delta]
        rfl
      | true =>
        simp only [checkInit, hsen, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hIn
        rcases hIn with ⟨⟨⟨⟨⟨hinit0, hinit1⟩, hinit2⟩, hinit3⟩, hinit4⟩, hinit5⟩
        refine ⟨6, ?_⟩
        simp only [ZConfig.init, ← hinit0_eq, xShift, Linit, hsen, ↓reduceIte,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hinit0, hinit1, hinit2, hinit3, hinit4, hinit5,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          Zipper.blank, List.headD_nil, List.tail_nil, Dir.delta]
        rfl
    rcases h12_ex with ⟨k0, h12⟩
    have hQscan := zsteps_Q_scan_blank M hw.Q (hw.m - 3 - 2 * hw.b) (2 * hw.b + 2)
      (fun i hi => hQ_step _ (by omega)) ([true, true] ++ Linit) (2 + hw.xShift)
    have hQm_eq : hw.m - 3 - 2 * hw.b + (2 * hw.b + 2) = hw.m - 1 := by omega
    rw [hQm_eq] at hQscan
    have hturn :
        M.zsteps 2 ⟨some (hw.Q (hw.m - 1)), (2 + hw.xShift : ℤ) + ((2 * hw.b + 2 : ℕ) : ℤ),
          ⟨List.replicate (2 * hw.b + 2) false ++ ([true, true] ++ Linit), false, []⟩⟩ =
        ⟨some hw.l_c, 2 * hw.b + 2 + hw.xShift,
          Zipper.withLeftPrefix [true,
            false] (List.replicate (2 * hw.b + 1) false) true (true :: Linit)⟩ := by
      have hrep : List.replicate (2 * hw.b + 2) false ++ ([true, true] ++ Linit) =
          false :: (List.replicate (2 * hw.b + 1) false ++ ([true, true] ++ Linit)) := by
        rw [List.replicate_succ, List.cons_append]
      have hrep2 : List.replicate (2 * hw.b + 1) false ++ ([true, true] ++ Linit) =
          false :: (List.replicate (2 * hw.b) false ++ ([true, true] ++ Linit)) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hrep]
      simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hQ_last, hhc0,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta]
      rw [hrep2]
      simp only [List.headD_cons, List.tail_cons, List.replicate_succ, Zipper.withLeftPrefix_cons,
        List.cons_append, List.nil_append]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hlcScan := TM.zsteps_scanLeft_replicate M hw.l_c false false (2 * hw.b + 1)
      [true, false] (true :: Linit) true (2 * hw.b + 2 + hw.xShift) hlc0
    have hlc2 :
        M.zsteps 2 ⟨some hw.l_c, (2 * hw.b + 2 + hw.xShift : ℤ) - ((2 * hw.b + 1 : ℕ) : ℤ),
          ⟨true :: Linit, true, List.replicate (2 * hw.b + 1) false ++ [true, false]⟩⟩ =
        ⟨some (hw.shw 0), (hw.xShift : ℤ) - 1,
          ⟨hw.sentinelRev, false, false :: true :: (List.replicate (2 * hw.b) false ++
            false :: [true, false])⟩⟩ := by
      simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hlc1, hli1,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta, hLinit_hd, hLinit_tl]
      have hr : List.replicate (2 * hw.b + 1) false ++ [true, false] =
          List.replicate (2 * hw.b) false ++ false :: [true, false] := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hr]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hShw := zsteps_shw M hw.shw (hw.Q 0) hw.b hb2 hshw0 hshw1 hshw2 hshwt
      hw.sentinelRev [true, false] false ((hw.xShift : ℤ) - 1)
    have htot :
        M.zsteps (k0 + ((2 * hw.b + 2) + (2 + ((2 * hw.b + 1) + (2 + (2 * hw.b +
          3)))))) ZConfig.init =
          ⟨some (hw.Q 0), ((2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
            ⟨[true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ hw.sentinelRev,
              false, [true, false]⟩⟩ := by
      rw [TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add,
        h12, hQscan, hturn, hlcScan, hlc2, hShw]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hStrip0 :
        (⟨some (hw.Q 0), ((2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
          ⟨[true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ hw.sentinelRev,
            false, [true, false]⟩⟩ : ZConfig N).toConfig =
        (hw.roundZConfig 0).toConfig := by
      unfold roundZConfig
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, encode2CellChunks, List.reverse_nil,
        List.nil_append, List.replicate_zero, ZConfig.toConfig]
      refine Config.ext rfl rfl ?_
      simpa using Zipper.toTape_append_replicate_false
        ([true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ hw.sentinelRev)
        [true] false 0 1 ((2 * hw.b + 2 + hw.xShift : ℕ) : ℤ)
    rw [← ZConfig.init_toConfig, ← hStrip0]
    exact TM.reaches_of_zsteps htot
  -- 3. Phase 2 (`boot_harvest` + `boot_round`): `roundZConfig r` → `roundZConfig (r + 1)`
  have hHarvest : ∀ (r : ℕ) (Xrev : List Bool) (rem val : ℕ),
      val + rem < 2 ^ hw.b →
      let midPos : ℤ := ((2 * r * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ) + (r + 1 : ℕ)
      M.Reaches
        (⟨some hw.harv_check, midPos + rem,
          ⟨if rem = 0 then List.replicate (r + 1) false ++ [true, true, false] ++
              (encode2CellMSB hw.b val).reverse ++ Xrev
           else List.replicate (rem - 1) false ++ [true] ++ List.replicate (r + 1) false ++
              [true, true, false] ++ (encode2CellMSB hw.b val).reverse ++ Xrev,
            rem == 0, []⟩⟩ : ZConfig N).toConfig
        (⟨some hw.harv_check, midPos,
          ⟨List.replicate (r + 1) false ++ [true, true, false] ++
              (encode2CellMSB hw.b (val + rem)).reverse ++ Xrev,
            true, []⟩⟩ : ZConfig N).toConfig := by
    intro r Xrev rem
    induction rem with
    | zero =>
      intro val _
      simpa using TM.Reaches.refl M _
    | succ rem ih =>
      intro val hlt midPos
      have hval_lt : val + 1 < 2 ^ hw.b := by omega
      -- Base prefix after `middle`
      let Lwall := (encode2CellMSB hw.b val).reverse ++ Xrev
      let Lmid := List.replicate (r + 1) false ++ [true, true, false] ++ Lwall
      -- Step 1: `harv_check` (`0->1,L,l_c`)
      have hS1 :
          M.zstep ⟨some hw.harv_check, midPos + ((rem + 1 : ℕ) : ℤ),
            ⟨List.replicate rem false ++ [true] ++ Lmid, false, []⟩⟩ =
          ⟨some hw.l_c, midPos + rem,
            Zipper.withLeftPrefix [true] (List.replicate rem false) true Lmid⟩ := by
        cases hr : List.replicate rem false with
        | nil =>
          have hrem0 : rem = 0 := by
            have := congrArg List.length hr; simp only [List.length_nil,
            List.length_replicate] at this; exact this
          subst hrem0
          simp only [TM.zstep, hhc0, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
            List.nil_append, List.singleton_append, List.headD_cons, List.tail_cons, Dir.delta,
            Zipper.withLeftPrefix_nil]
          exact ZConfig.ext rfl (by dsimp only; omega) rfl
        | cons a as =>
          have ha : a = false := by
            have : a ∈ List.replicate rem false := by rw [hr]; simp
            exact List.eq_of_mem_replicate this
          subst ha
          simp only [TM.zstep, hhc0, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
            List.cons_append, List.headD_cons, List.tail_cons, Dir.delta,
            Zipper.withLeftPrefix_cons]
          exact ZConfig.ext rfl (by dsimp only; omega)
            (Zipper.ext (by simp [List.append_assoc]) rfl rfl)
      -- Step 2: `l_c` scans left across `rem` zeros onto `middle = true`
      have hS2 :=
        TM.zsteps_scanLeft_replicate M hw.l_c false false rem [true] Lmid true (midPos + rem) hlc0
      -- Step 3 (2 steps): `l_c` on `middle=true` -> `l_i` on `false` -> `l_i_scan` on
      -- `List.replicate r false`
      have hS3 :
          M.zsteps 2 ⟨some hw.l_c, midPos, ⟨Lmid, true, List.replicate rem false ++ [true]⟩⟩ =
          ⟨some hw.l_i_scan, midPos - 2,
            Zipper.withLeftPrefix (false :: true :: (List.replicate rem false ++ [true]))
              (List.replicate r false) true ([true, false] ++ Lwall)⟩ := by
        have hLmid_eq : Lmid = false :: (List.replicate r false ++ true :: [true,
          false] ++ Lwall) := by
          simp [Lmid, List.replicate_succ, List.append_assoc]
        rw [hLmid_eq]
        cases hr : List.replicate r false with
        | nil =>
          simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hlc1, hli0, Zipper.step,
            Zipper.write,
            Zipper.move, Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta,
            List.nil_append, List.cons_append, Zipper.withLeftPrefix_nil]
          exact ZConfig.ext rfl (by dsimp only; omega) rfl
        | cons a as =>
          have ha : a = false := by
            have : a ∈ List.replicate r false := by rw [hr]; simp
            exact List.eq_of_mem_replicate this
          subst ha
          simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hlc1, hli0, Zipper.step,
            Zipper.write,
            Zipper.move, Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta,
            List.cons_append, Zipper.withLeftPrefix_cons, List.append_assoc]
          exact ZConfig.ext rfl (by dsimp only; omega) rfl
      -- Step 4: `l_i_scan` scans left across `r` zeros onto `wall[2] = true`
      have hS4 := TM.zsteps_scanLeft_replicate M hw.l_i_scan false false r
        (false :: true :: (List.replicate rem false ++ [true])) ([true, false] ++ Lwall)
        true (midPos - 2) hlis0
      -- Step 5 (3 steps): `l_i_scan` (`wall[2]`) -> `l_wall1` (`wall[1]`) -> `l_wall0` (`wall[0]`)
      -- -> `inc_c_val`!
      have hc_ne : (encode2CellMSB hw.b val).reverse ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [encode2CellMSB_length] at this
        omega
      have hc_eq :
          (encode2CellMSB hw.b val).reverse =
            (encode2CellMSB hw.b val).reverse.headD false ::
              (encode2CellMSB hw.b val).reverse.tail := by
        cases h : (encode2CellMSB hw.b val).reverse with
        | nil => exact absurd h hc_ne
        | cons x xs => rfl
      let Rwall := true :: true :: List.replicate (r + 1) false ++
        true :: List.replicate rem false ++ [true]
      have hS5 :
          M.zsteps 3 ⟨some hw.l_i_scan, midPos - 2 - r,
            ⟨[true, false] ++ Lwall, true,
              List.replicate r false ++ (false :: true :: (List.replicate rem false ++ [true]))⟩⟩ =
          ⟨some hw.inc_c_val, midPos - 2 - r - 3,
            ⟨(encode2CellMSB hw.b val).reverse.tail ++ Xrev,
              (encode2CellMSB hw.b val).reverse.headD false,
              false :: Rwall⟩⟩ := by
        have hLwall_eq : Lwall = (encode2CellMSB hw.b val).reverse.headD false ::
            ((encode2CellMSB hw.b val).reverse.tail ++ Xrev) := by
          simp only [Lwall]; rw [hc_eq]; rfl
        rw [hLwall_eq]
        simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hlis1, hlw1, hlw0,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
          List.headD_cons, List.tail_cons, Dir.delta, List.cons_append]
        have hR : List.replicate r false ++ (false :: true :: (List.replicate rem false ++
          [true])) =
            List.replicate (r + 1) false ++ true :: List.replicate rem false ++ [true] := by
          rw [List.replicate_succ', List.append_assoc]; simp [List.append_assoc]
        exact ZConfig.ext rfl (by dsimp only; omega)
          (Zipper.ext rfl rfl (by simp [Rwall, hR, List.append_assoc]))
      -- Step 6: `zsteps_inc_c` increments `[C]` from `val` to `val + 1`, returning to `r_c_even` on
      -- `wall[0] = false`!
      rcases zsteps_inc_c M hw.inc_c_val hw.inc_c_hdr hw.r_c_even hw.r_c_odd
          hiv1 hiv0 hih1 hre1 hro0 hw.b val hval_lt Xrev Rwall false (midPos - 2 - r - 3) with
        ⟨kInc, _, hS6⟩
      let Lwall' := (encode2CellMSB hw.b (val + 1)).reverse ++ Xrev
      -- Step 7 (3 steps): `r_c_even` (`wall[0]`) -> `r_wall1` -> `r_wall2` -> `r_i` on
      -- `List.replicate (r + 1) false`!
      have hS7 :
          M.zsteps 3 ⟨some hw.r_c_even, midPos - 2 - r - 3 + 1, ⟨Lwall', false, Rwall⟩⟩ =
          ⟨some hw.r_i, midPos - 2 - r - 3 + 4,
            Zipper.withRightPrefix ([true, true, false] ++ Lwall')
              (List.replicate (r + 1) false) true (List.replicate rem false ++ [true])⟩ := by
        simp only [Rwall, List.replicate_succ, List.cons_append, List.append_assoc,
          TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hre0, hrw1, hrw2,
          Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          List.headD_cons, List.tail_cons, Dir.delta, Zipper.withRightPrefix_cons]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      -- Step 8: `r_i` scans right across `r + 1` zeros onto `middle = true`
      have hS8 := TM.zsteps_scanRight_replicate M hw.r_i false false (r + 1)
        ([true, true, false] ++ Lwall') (List.replicate rem false ++
          [true]) true (midPos - 2 - r - 3 + 4) hri0
      -- Step 9 (1 step): `r_i` on `middle = true` -> `r_d` on `List.replicate rem false`
      let Lmid' := List.replicate (r + 1) false ++ [true, true, false] ++ Lwall'
      have hS9 :
          M.zstep ⟨some hw.r_i, midPos, ⟨Lmid', true, List.replicate rem false ++ [true]⟩⟩ =
          ⟨some hw.r_d, midPos + 1,
            Zipper.withRightPrefix (true :: Lmid') (List.replicate rem false) true []⟩ := by
        cases hr : List.replicate rem false with
        | nil => simp [TM.zstep, hri1]
        | cons a as => simp [TM.zstep, hri1]
      -- Step 10: `r_d` scans right across `rem` zeros onto `d`-marker `true`
      have hS10 := TM.zsteps_scanRight_replicate M hw.r_d false false rem
        (true :: Lmid') [] true (midPos + 1) hrd0
      -- Step 11 (1 step): `r_d` on `true` (`1->0,L,harv_check`)!
      have hS11 :
          M.zstep ⟨some hw.r_d, midPos + 1 + rem,
            ⟨List.replicate rem false ++ (true :: Lmid'), true, []⟩⟩ =
          ⟨some hw.harv_check, midPos + rem,
            ⟨if rem = 0 then Lmid' else List.replicate (rem - 1) false ++ [true] ++ Lmid',
              rem == 0, [false]⟩⟩ := by
        cases rem with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, ↓reduceIte, beq_self_eq_true,
            TM.zstep, hrd1, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
            List.headD_cons, List.tail_cons, Dir.delta]
          exact ZConfig.ext rfl (by dsimp only; omega) rfl
        | succ rem' =>
          have hne : rem' + 1 ≠ 0 := by omega
          have hbeq : (rem' + 1 == 0) = false := by simp
          simp only [hne, ↓reduceIte, hbeq, Nat.add_sub_cancel, List.replicate_succ,
            List.cons_append, TM.zstep, hrd1, Zipper.step, Zipper.write, Zipper.move,
              Zipper.moveLeft,
            List.headD_cons, List.tail_cons, Dir.delta]
          exact ZConfig.ext rfl (by dsimp only; omega)
            (Zipper.ext (by simp [List.append_assoc]) rfl rfl)
      -- Chain steps 1..11 into `M.Reaches` and strip the single trailing `[false]`!
      have hOneStep_z :
          M.zsteps (1 + (rem + (2 + (r + (3 + (kInc + (3 + ((r + 1) + (1 + (rem + 1))))))))))
            ⟨some hw.harv_check, midPos + ((rem + 1 : ℕ) : ℤ),
              ⟨List.replicate rem false ++ [true] ++ Lmid, false, []⟩⟩ =
          ⟨some hw.harv_check, midPos + rem,
            ⟨if rem = 0 then Lmid' else List.replicate (rem - 1) false ++ [true] ++ Lmid',
              rem == 0, [false]⟩⟩ := by
        rw [TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add,
          TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add]
        simp only [TM.zsteps_one]
        rw [hS1, hS2]
        have hh2 : midPos + (rem : ℤ) - (rem : ℤ) = midPos := by omega
        rw [hh2, hS3, hS4, hS5, hS6, hS7, hS8]
        have hh8 : midPos - 2 - (r : ℤ) - 3 + 4 + ((r + 1 : ℕ) : ℤ) = midPos := by omega
        have hL8 : List.replicate (r + 1) false ++ ([true, true, false] ++ Lwall') = Lmid' := by
          simp [Lmid', List.append_assoc]
        rw [hh8, hL8, hS9, hS10, hS11]
      have hStrip :
          (⟨some hw.harv_check, midPos + rem,
            ⟨if rem = 0 then Lmid' else List.replicate (rem - 1) false ++ [true] ++ Lmid',
              rem == 0, [false]⟩⟩ : ZConfig N).toConfig =
          (⟨some hw.harv_check, midPos + rem,
            ⟨if rem = 0 then Lmid' else List.replicate (rem - 1) false ++ [true] ++ Lmid',
              rem == 0, []⟩⟩ : ZConfig N).toConfig := by
        refine Config.ext rfl rfl ?_
        simpa [ZConfig.toConfig] using
          Zipper.toTape_append_replicate_false
            (if rem = 0 then Lmid' else List.replicate (rem - 1) false ++ [true] ++ Lmid')
            [] (rem == 0) 0 1 (midPos + rem)
      have hStepReach :
          M.Reaches
            (⟨some hw.harv_check, midPos + ((rem + 1 : ℕ) : ℤ),
              ⟨List.replicate rem false ++ [true] ++ Lmid, false, []⟩⟩ : ZConfig N).toConfig
            (⟨some hw.harv_check, midPos + rem,
              ⟨if rem = 0 then Lmid' else List.replicate (rem - 1) false ++ [true] ++ Lmid',
                rem == 0, []⟩⟩ : ZConfig N).toConfig := by
        rw [← hStrip]
        exact TM.reaches_of_zsteps hOneStep_z
      have hIH := ih (val + 1) (by omega)
      have hsum : val + 1 + rem = val + (rem + 1) := by omega
      rw [hsum] at hIH
      have hcur_eq : (rem + 1 == 0) = false := by simp
      simp only [hcur_eq, Lmid, Lwall, Lmid', Lwall', List.append_assoc] at hStepReach hIH ⊢
      exact hStepReach.trans hIH
  have hRound : ∀ r < hw.K,
    M.Reaches (hw.roundZConfig r).toConfig (hw.roundZConfig (r + 1)).toConfig := by
    intro r hr
    let c := hw.chunks r
    have hc_lt : c < 2 ^ hw.b := hchunks_lt r hr
    let Xrev := (encode2CellChunks hw.b hw.chunks r).reverse ++ hw.sentinelRev
    let h_r : ℤ := ((2 * r * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ)
    let midPos : ℤ := h_r + (r + 1 : ℕ)
    -- Part A: `Q 0 .. Q (r + 1)` scans `r + 1` zeros to `middle = true`, jumps to `Q (m - 1 - c)`,
    -- scans `c` zeros right, and steps left into `harv_check` at `midPos + c`!
    have hA1 :
        M.zsteps (r + 1) (hw.roundZConfig r) =
          ⟨some (hw.Q (r + 1)), midPos,
            ⟨List.replicate (r + 1) false ++ [true, true,
              false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev,
              true, []⟩⟩ := by
      have h := zsteps_Q_scan_prefix M hw.Q 0 (r + 1) (fun i hi => hQ_step _ (by omega))
        ([true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev) [] true h_r
      have hrew : hw.roundZConfig r =
          ⟨some (hw.Q 0), h_r,
            Zipper.withRightPrefix ([true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev)
              (List.replicate (r + 1) false) true []⟩ := by
        simp [roundZConfig, h_r, Xrev, List.replicate_succ]
      rw [hrew, h]
      simp [midPos, List.append_assoc]
    have hA2 :
        M.zstep ⟨some (hw.Q (r + 1)), midPos,
          ⟨List.replicate (r + 1) false ++ [true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++
            Xrev,
            true, []⟩⟩ =
        ⟨some (hw.Q (hw.m - 1 - c)), midPos + 1,
          ⟨true :: (List.replicate (r + 1) false ++ [true, true,
            false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev),
            false, []⟩⟩ := by
      simp [TM.zstep, hQ1c r hr, c]
    have hA3 := zsteps_Q_scan_blank M hw.Q (hw.m - 1 - c) c
      (fun i hi => hQ_step _ (by omega))
      (true :: (List.replicate (r + 1) false ++ [true, true,
        false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev))
      (midPos + 1)
    have hQm_c : hw.m - 1 - c + c = hw.m - 1 := by omega
    rw [hQm_c] at hA3
    have hA4 :
        M.zstep ⟨some (hw.Q (hw.m - 1)), midPos + 1 + c,
          ⟨List.replicate c false ++ (true :: (List.replicate (r + 1) false ++ [true, true,
            false] ++
              (encode2CellMSB hw.b 0).reverse ++ Xrev)),
            false, []⟩⟩ =
        ⟨some hw.harv_check, midPos + c,
          ⟨if c = 0 then List.replicate (r + 1) false ++ [true, true, false] ++
              (encode2CellMSB hw.b 0).reverse ++ Xrev
           else List.replicate (c - 1) false ++ [true] ++ List.replicate (r + 1) false ++
              [true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev,
            c == 0, [false]⟩⟩ := by
      cases hc : c with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, ↓reduceIte, beq_self_eq_true,
          TM.zstep, hQ_last, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) rfl
      | succ c' =>
        have hne : c' + 1 ≠ 0 := by omega
        have hbeq : (c' + 1 == 0) = false := by simp
        simp only [hne, ↓reduceIte, hbeq, Nat.add_sub_cancel, List.replicate_succ,
          List.cons_append, TM.zstep, hQ_last, Zipper.step, Zipper.write, Zipper.move,
            Zipper.moveLeft,
          List.headD_cons, List.tail_cons, Dir.delta]
        exact ZConfig.ext rfl (by dsimp only; omega) (Zipper.ext (by simp [List.append_assoc])
          rfl rfl)
    have hA_reach :
        M.Reaches (hw.roundZConfig r).toConfig
          (⟨some hw.harv_check, midPos + c,
            ⟨if c = 0 then List.replicate (r + 1) false ++ [true, true, false] ++
                (encode2CellMSB hw.b 0).reverse ++ Xrev
             else List.replicate (c - 1) false ++ [true] ++ List.replicate (r + 1) false ++
                [true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev,
              c == 0, []⟩⟩ : ZConfig N).toConfig := by
      have hz :
          M.zsteps ((r + 1) + (1 + (c + 1))) (hw.roundZConfig r) =
            ⟨some hw.harv_check, midPos + c,
              ⟨if c = 0 then List.replicate (r + 1) false ++ [true, true, false] ++
                  (encode2CellMSB hw.b 0).reverse ++ Xrev
               else List.replicate (c - 1) false ++ [true] ++ List.replicate (r + 1) false ++
                  [true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev,
                c == 0, [false]⟩⟩ := by
        rw [TM.zsteps_add, TM.zsteps_add, TM.zsteps_add]
        simp only [TM.zsteps_one]
        rw [hA1, hA2, hA3, hA4]
      have hst :
          (⟨some hw.harv_check, midPos + c,
            ⟨if c = 0 then List.replicate (r + 1) false ++ [true, true, false] ++
                (encode2CellMSB hw.b 0).reverse ++ Xrev
             else List.replicate (c - 1) false ++ [true] ++ List.replicate (r + 1) false ++
                [true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev,
              c == 0, [false]⟩⟩ : ZConfig N).toConfig =
          (⟨some hw.harv_check, midPos + c,
            ⟨if c = 0 then List.replicate (r + 1) false ++ [true, true, false] ++
                (encode2CellMSB hw.b 0).reverse ++ Xrev
             else List.replicate (c - 1) false ++ [true] ++ List.replicate (r + 1) false ++
                [true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++ Xrev,
              c == 0, []⟩⟩ : ZConfig N).toConfig := by
        refine Config.ext rfl rfl ?_
        simpa [ZConfig.toConfig] using
          Zipper.toTape_append_replicate_false _ [] (c == 0) 0 1 (midPos + c)
      rw [← hst]
      exact TM.reaches_of_zsteps hz
    -- Part B: `hHarvest` increments `[C]` from `0` to `c` and returns to `harv_check` on `middle =
    -- true`!
    have hB_reach := hHarvest r Xrev c 0 (by omega)
    simp only [Nat.zero_add] at hB_reach
    -- Part C: shift `middle` right by `2*b + 1`, scan left to `wall`, run `zsteps_shw` ->
    -- `roundZConfig (r + 1)`!
    let XnextRev := (encode2CellMSB hw.b c).reverse ++ Xrev
    have hC1 :
        M.zstep ⟨some hw.harv_check, midPos,
          ⟨List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev, true, []⟩⟩ =
        ⟨some (hw.Q (hw.m - 2 - 2 * hw.b)), midPos + 1,
          ⟨false :: (List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev), false,
            []⟩⟩ := by
      simp [TM.zstep, hhc1]
    have hC2 := zsteps_Q_scan_blank M hw.Q (hw.m - 2 - 2 * hw.b) (2 * hw.b + 1)
      (fun i hi => hQ_step _ (by omega))
      (false :: (List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev)) (midPos + 1)
    have hQm_sh : hw.m - 2 - 2 * hw.b + (2 * hw.b + 1) = hw.m - 1 := by omega
    rw [hQm_sh] at hC2
    have hC3 :
        M.zsteps 2 ⟨some (hw.Q (hw.m - 1)), midPos + 1 + ((2 * hw.b + 1 : ℕ) : ℤ),
          ⟨List.replicate (2 * hw.b + 1) false ++
              (false :: (List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev)),
            false, []⟩⟩ =
        ⟨some hw.l_c, midPos + 2 * hw.b,
          Zipper.withLeftPrefix [true, false] (List.replicate (2 * hw.b + r + 2) false)
            true ([true, false] ++ XnextRev)⟩ := by
      have hcomb :
          List.replicate (2 * hw.b + 1) false ++
              (false :: (List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev)) =
            false :: (List.replicate (2 * hw.b + r + 2) false ++ true :: [true,
              false] ++ XnextRev) := by
        have hlen_sum : 2 * hw.b + 1 + (1 + (r + 1)) = 1 + (2 * hw.b + r + 2) := by omega
        calc List.replicate (2 * hw.b + 1) false ++
                (false :: (List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev))
            = (List.replicate (2 * hw.b + 1) false ++ List.replicate (1 + (r + 1)) false) ++
                (true :: [true, false] ++ XnextRev) := by
                have h1 : List.replicate (1 + (r + 1)) false = false ::
                  List.replicate (r + 1) false := by
                  rw [show 1 + (r + 1) = (r + 1) + 1 by omega, List.replicate_succ]
                rw [h1]
                simp [List.append_assoc]
          _ = List.replicate (2 * hw.b + 1 + (1 + (r + 1))) false ++
                (true :: [true, false] ++ XnextRev) := by rw [← replicate_add]
          _ = List.replicate (1 + (2 * hw.b + r + 2)) false ++
                (true :: [true, false] ++ XnextRev) := by rw [hlen_sum]
          _ = false :: (List.replicate (2 * hw.b + r + 2) false ++ true :: [true,
            false] ++ XnextRev) := by
                rw [replicate_add]; simp [List.append_assoc]
      have hpos : 2 * hw.b + r + 2 = (2 * hw.b + r + 1) + 1 := by omega
      rw [hcomb]
      simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hQ_last, hhc0,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta]
      rw [hpos, List.replicate_succ]
      simp only [List.headD_cons, List.tail_cons, Zipper.withLeftPrefix_cons,
        List.cons_append, List.append_assoc]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hC4 := TM.zsteps_scanLeft_replicate M hw.l_c false false (2 * hw.b + r + 2)
      [true, false] ([true, false] ++ XnextRev) true (midPos + 2 * hw.b) hlc0
    have hC5 :
        M.zsteps 2 ⟨some hw.l_c, midPos + 2 * hw.b - ((2 * hw.b + r + 2 : ℕ) : ℤ),
          ⟨[true, false] ++ XnextRev, true, List.replicate (2 * hw.b + r + 2) false ++ [true,
            false]⟩⟩ =
        ⟨some (hw.shw 0), h_r - 3,
          ⟨XnextRev, false,
            false :: true :: (List.replicate (2 * hw.b) false ++
              false :: (List.replicate (r + 1) false ++ [true, false]))⟩⟩ := by
      simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hlc1, hli1,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta, List.cons_append]
      have hR : List.replicate (2 * hw.b + r + 2) false ++ [true, false] =
          List.replicate (2 * hw.b) false ++ false :: (List.replicate (r + 1) false ++ [true,
            false]) := by
        have hsum : 2 * hw.b + r + 2 = 2 * hw.b + (1 + (r + 1)) := by omega
        rw [hsum, replicate_add]
        simp [replicate_add, List.append_assoc]
      rw [hR]
      exact ZConfig.ext rfl (by dsimp only [midPos, h_r]; omega) rfl
    have hC6 := zsteps_shw M hw.shw (hw.Q 0) hw.b hb2 hshw0 hshw1 hshw2 hshwt
      XnextRev (List.replicate (r + 1) false ++ [true, false]) false (h_r - 3)
    have hC_z :
        M.zsteps (1 + ((2 * hw.b + 1) + (2 + ((2 * hw.b + r + 2) + (2 + (2 * hw.b + 3))))))
          ⟨some hw.harv_check, midPos,
            ⟨List.replicate (r + 1) false ++ [true, true, false] ++ XnextRev, true, []⟩⟩ =
          ⟨some (hw.Q 0), ((2 * (r + 1) * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
            ⟨[true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++
                ((encode2CellChunks hw.b hw.chunks (r + 1)).reverse ++ hw.sentinelRev),
              false, List.replicate (r + 1) false ++ [true, false]⟩⟩ := by
      rw [TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add, TM.zsteps_add,
        TM.zsteps_one, hC1, hC2, hC3, hC4, hC5, hC6]
      have hh : h_r - 3 + (2 * (hw.b : ℤ) + 3) =
          ((2 * (r + 1) * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ) := by
        dsimp only [h_r]
        have hmul : 2 * (r + 1) * hw.b = 2 * r * hw.b + 2 * hw.b := by
          rw [Nat.mul_add, Nat.add_mul]
        omega
      have hX : XnextRev = (encode2CellChunks hw.b hw.chunks (r + 1)).reverse ++ hw.sentinelRev :=
        by
        simp [XnextRev, Xrev, c, encode2CellChunks, List.reverse_append, List.append_assoc]
      exact ZConfig.ext rfl hh (Zipper.ext (by rw [hX]) rfl rfl)
    have hC_strip :
        (⟨some (hw.Q 0), ((2 * (r + 1) * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
          ⟨[true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++
              ((encode2CellChunks hw.b hw.chunks (r + 1)).reverse ++ hw.sentinelRev),
            false, List.replicate (r + 1) false ++ [true, false]⟩⟩ : ZConfig N).toConfig =
        (hw.roundZConfig (r + 1)).toConfig := by
      unfold roundZConfig
      simp only [ZConfig.toConfig]
      refine Config.ext rfl rfl ?_
      have happ : List.replicate (r + 1) false ++ [true, false] =
          (List.replicate (r + 1) false ++ [true]) ++ List.replicate 1 false := by simp
      rw [happ]
      simpa using Zipper.toTape_append_replicate_false
        ([true, true, false] ++ (encode2CellMSB hw.b 0).reverse ++
          ((encode2CellChunks hw.b hw.chunks (r + 1)).reverse ++ hw.sentinelRev))
        (List.replicate (r + 1) false ++ [true]) false 0 1
        ((2 * (r + 1) * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ)
    have hC_reach :
        M.Reaches
          (⟨some hw.harv_check, midPos,
            ⟨List.replicate (r + 1) false ++ [true, true,
              false] ++ (encode2CellMSB hw.b c).reverse ++ Xrev,
              true, []⟩⟩ : ZConfig N).toConfig
          (hw.roundZConfig (r + 1)).toConfig := by
      rw [← hC_strip]
      have hC_z' := TM.reaches_of_zsteps hC_z
      simpa only [XnextRev, List.append_assoc] using hC_z'
    exact hA_reach.trans (hB_reach.trans hC_reach)
  -- 4. Induction over all `K` rounds: `roundZConfig 0` → `roundZConfig K`
  have hAllRounds : ∀ r ≤ hw.K,
    M.Reaches (hw.roundZConfig 0).toConfig (hw.roundZConfig r).toConfig := by
    intro r
    induction r with
    | zero => intro _; exact TM.Reaches.refl M _
    | succ r ih =>
      intro hr
      exact (ih (by omega)).trans (hRound r (by omega))
  -- 5. Phase 3 (`boot_finish`): `roundZConfig K` → `bootedZConfig`
  have hFinish : M.Reaches (hw.roundZConfig hw.K).toConfig hw.bootedZConfig.toConfig := by
    let h_K : ℤ := ((2 * hw.K * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ)
    let payloadRev := (encode2CellMSB hw.b 0).reverse ++
      ((encode2CellChunks hw.b hw.chunks hw.K).reverse ++ hw.sentinelRev)
    have hF1 :
        M.zsteps (hw.K + 1) (hw.roundZConfig hw.K) =
          ⟨some (hw.Q (hw.K + 1)), h_K + (hw.K + 1 : ℕ),
            ⟨List.replicate (hw.K + 1) false ++ [true, true, false] ++ payloadRev, true, []⟩⟩ := by
      have h := zsteps_Q_scan_prefix M hw.Q 0 (hw.K + 1) (fun i hi => hQ_step _ (by omega))
        ([true, true, false] ++ payloadRev) [] true h_K
      have hrew : hw.roundZConfig hw.K =
          ⟨some (hw.Q 0), h_K,
            Zipper.withRightPrefix ([true, true, false] ++ payloadRev)
              (List.replicate (hw.K + 1) false) true []⟩ := by
        simp [roundZConfig, h_K, payloadRev, List.replicate_succ]
      rw [hrew, h]
      simp [List.append_assoc]
    have hF2 :
        M.zstep ⟨some (hw.Q (hw.K + 1)), h_K + (hw.K + 1 : ℕ),
          ⟨List.replicate (hw.K + 1) false ++ [true, true, false] ++ payloadRev, true, []⟩⟩ =
        ⟨some hw.clean_i, h_K + hw.K,
          Zipper.withLeftPrefix [false] (List.replicate (hw.K + 1) false) true ([true,
            false] ++ payloadRev)⟩ := by
      rw [List.replicate_succ]
      simp only [List.cons_append, List.append_assoc, TM.zstep, hQ1end,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta, Zipper.withLeftPrefix_cons]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    have hF3 := TM.zsteps_scanLeft_replicate M hw.clean_i false false (hw.K + 1)
      [false] ([true, false] ++ payloadRev) true (h_K + hw.K) hcl0
    have hF4_z :
        M.zsteps ((hw.K + 1) + (1 + ((hw.K + 1) + 1))) (hw.roundZConfig hw.K) =
          match hw.exitDir with
          | .L =>
            ⟨some hw.vmStart, ((2 * hw.K * hw.b + 2 * hw.b + hw.xShift : ℕ) : ℤ),
              ⟨false :: payloadRev, true, false :: (List.replicate (hw.K + 1) false ++ [false])⟩⟩
          | .R =>
            ⟨some hw.vmStart, ((2 * hw.K * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
              ⟨false :: true :: false :: payloadRev, false, List.replicate hw.K false ++
                [false]⟩⟩ := by
      rw [TM.zsteps_add, TM.zsteps_add, TM.zsteps_add]
      simp only [TM.zsteps_one]
      rw [hF1, hF2, hF3]
      cases hex : hw.exitDir with
      | L =>
        simp only [TM.zstep, hcl1, hex, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
          List.headD_cons, List.tail_cons, Dir.delta, List.cons_append]
        exact ZConfig.ext rfl (by dsimp only [h_K]; omega) rfl
      | R =>
        simp only [TM.zstep, hcl1, hex, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
          List.replicate_succ, List.cons_append, List.headD_cons, List.tail_cons, Dir.delta,
          List.nil_append]
        exact ZConfig.ext rfl (by dsimp only [h_K]; omega) rfl
    have hStrip :
        (match hw.exitDir with
          | .L =>
            (⟨some hw.vmStart, ((2 * hw.K * hw.b + 2 * hw.b + hw.xShift : ℕ) : ℤ),
              ⟨false :: payloadRev, true, false :: (List.replicate (hw.K + 1) false ++ [false])⟩⟩ :
                ZConfig N)
          | .R =>
            ⟨some hw.vmStart, ((2 * hw.K * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ),
              ⟨false :: true :: false :: payloadRev, false, List.replicate hw.K false ++
                [false]⟩⟩).toConfig =
        hw.bootedZConfig.toConfig := by
      unfold bootedZConfig
      cases hw.exitDir with
      | L =>
        simp only [ZConfig.toConfig]
        refine Config.ext rfl rfl ?_
        have hrep : false :: (List.replicate (hw.K + 1) false ++ [false]) =
            [] ++ List.replicate (hw.K + 3) false := by
          have h1 : List.replicate (hw.K + 1) false ++ [false] = List.replicate (hw.K + 2) false :=
            (List.replicate_succ' (n := hw.K + 1) (a := false)).symm
          rw [h1, List.nil_append]
          rfl
        rw [hrep]
        simpa [payloadRev] using Zipper.toTape_append_replicate_false
          (false :: payloadRev) [] true 0 (hw.K + 3) ((2 * hw.K * hw.b + 2 * hw.b +
            hw.xShift : ℕ) : ℤ)
      | R =>
        simp only [ZConfig.toConfig]
        refine Config.ext rfl rfl ?_
        have hrep : List.replicate hw.K false ++ [false] =
            [] ++ List.replicate (hw.K + 1) false := by
          rw [List.nil_append, ← List.replicate_succ']
        rw [hrep]
        simpa [payloadRev] using Zipper.toTape_append_replicate_false
          (false :: true :: false :: payloadRev) [] false 0 (hw.K + 1)
          ((2 * hw.K * hw.b + 2 * hw.b + 2 + hw.xShift : ℕ) : ℤ)
    rw [← hStrip]
    exact TM.reaches_of_zsteps hF4_z
  exact hInit.trans ((hAllRounds hw.K (Nat.le_refl _)).trans hFinish)

end Boot2CellDirectHW

/-!
## 4. Pure-Kernel Run-Length Accelerated Boot Prover (`zstepsFast`)

When a Turing machine boots from the all-`false` tape by reusing contextual decoder and
arithmetic states (so startup runs for thousands of steps dominated by unary self-loop scans,
such as the 7,334-step boot of `zf_173`), raw `TM.zsteps` is slow in the kernel while
`native_decide` is disallowed. `zstepFast` / `zstepsFast` collapses each contiguous self-loop
scan `(w, L/R, some q)` into a single O(run) list operation inside the kernel with a
constructive `TM.Reaches` soundness theorem (no `native_decide`, `sorry`, or `Classical.choice`).
-/

section FastBoot

/-- Run-length accelerated Zipper step: if `(q, cur)` is a self-loop `(w, d, some q)`, skips
the entire contiguous run of `cur` in direction `d` in one macro-step. -/
def zstepFast {N : ℕ} (M : TM N) (zc : ZConfig N) : ZConfig N :=
  match zc.state with
  | none => zc
  | some q =>
    let c := zc.tape.cur
    let t := M.trans q c
    if decide (t.next = some q) then
      match t.dir with
      | .L =>
        let run := zc.tape.left.takeWhile (· == c)
        let rest := zc.tape.left.dropWhile (· == c)
        let k := run.length + 1
        { state := some q
          head := zc.head - (k : ℤ)
          tape :=
            { left := rest.tail
              cur := rest.headD false
              right := List.replicate k t.write ++ zc.tape.right } }
      | .R =>
        let run := zc.tape.right.takeWhile (· == c)
        let rest := zc.tape.right.dropWhile (· == c)
        let k := run.length + 1
        { state := some q
          head := zc.head + (k : ℤ)
          tape :=
            { left := List.replicate k t.write ++ zc.tape.left
              cur := rest.headD false
              right := rest.tail } }
    else M.zstep zc

/-- Execute `m` run-length accelerated macro-steps on a `ZConfig`. -/
def zstepsFast {N : ℕ} (M : TM N) : ℕ → ZConfig N → ZConfig N
  | 0, zc => zc
  | m + 1, zc => zstepsFast M m (zstepFast M zc)

private theorem all_beq_eq_replicate (c : Bool) {bs : List Bool}
    (h : bs.all (· == c) = true) : bs = List.replicate bs.length c := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with ⟨rfl, hbs⟩
    rw [List.length_cons, List.replicate_succ, ← ih hbs]

private theorem all_takeWhile_beq (c : Bool) (xs : List Bool) :
    (xs.takeWhile (· == c)).all (· == c) = true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : (b == c) = true
    · simp [List.takeWhile, h, ih]
    · simp [List.takeWhile, h]

private theorem takeWhile_append_dropWhile_beq (c : Bool) (xs : List Bool) :
    xs.takeWhile (· == c) ++ xs.dropWhile (· == c) = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : (b == c) = true
    · simp [List.takeWhile, List.dropWhile, h, ih]
    · simp [List.takeWhile, List.dropWhile, h]

private theorem zsteps_selfLoopLeft {N : ℕ} (M : TM N) (q : Fin N) (c w : Bool)
    (hloop : M.trans q c = ⟨w, .L, some q⟩) :
    ∀ (m : ℕ) (rest R : List Bool) (head : ℤ),
      M.zsteps (m + 1) ⟨some q, head, ⟨List.replicate m c ++ rest, c, R⟩⟩ =
        ⟨some q, head - ((m + 1 : ℕ) : ℤ),
          ⟨rest.tail, rest.headD false, List.replicate (m + 1) w ++ R⟩⟩
  | 0, rest, R, head => by
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add,
      TM.zsteps_one, TM.zstep, hloop, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
      Dir.delta, List.replicate_one, List.singleton_append]
    exact ZConfig.ext rfl (by dsimp only; omega) rfl
  | m + 1, rest, R, head => by
    have h1 :
        M.zstep ⟨some q, head, ⟨List.replicate (m + 1) c ++ rest, c, R⟩⟩ =
          ⟨some q, head - 1, ⟨List.replicate m c ++ rest, c, w :: R⟩⟩ := by
      simp only [List.replicate_succ, List.cons_append, TM.zstep, hloop,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
        List.headD_cons, List.tail_cons, Dir.delta]
      exact ZConfig.ext rfl (by dsimp only; omega) rfl
    rw [TM.zsteps_succ, h1, zsteps_selfLoopLeft M q c w hloop m rest (w :: R) (head - 1)]
    refine ZConfig.ext rfl (by dsimp only; omega) (Zipper.ext rfl rfl ?_)
    rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

private theorem zsteps_selfLoopRight {N : ℕ} (M : TM N) (q : Fin N) (c w : Bool)
    (hloop : M.trans q c = ⟨w, .R, some q⟩) :
    ∀ (m : ℕ) (L rest : List Bool) (head : ℤ),
      M.zsteps (m + 1) ⟨some q, head, ⟨L, c, List.replicate m c ++ rest⟩⟩ =
        ⟨some q, head + ((m + 1 : ℕ) : ℤ),
          ⟨List.replicate (m + 1) w ++ L, rest.headD false, rest.tail⟩⟩
  | 0, L, rest, head => by
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add,
      TM.zsteps_one, TM.zstep, hloop, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
      Dir.delta, List.replicate_one, List.singleton_append]
    exact ZConfig.ext rfl (by dsimp only; omega) rfl
  | m + 1, L, rest, head => by
    have h1 :
        M.zstep ⟨some q, head, ⟨L, c, List.replicate (m + 1) c ++ rest⟩⟩ =
          ⟨some q, head + 1, ⟨w :: L, c, List.replicate m c ++ rest⟩⟩ := by
      simp only [List.replicate_succ, List.cons_append, TM.zstep, hloop,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
        List.headD_cons, List.tail_cons, Dir.delta]
    rw [TM.zsteps_succ, h1, zsteps_selfLoopRight M q c w hloop m (w :: L) rest (head + 1)]
    refine ZConfig.ext rfl (by dsimp only; omega) (Zipper.ext ?_ rfl rfl)
    rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

/-- Single accelerated macro-step soundness. -/
theorem zstepFast_reaches {N : ℕ} (M : TM N) (zc : ZConfig N) :
    M.Reaches zc.toConfig (zstepFast M zc).toConfig := by
  rcases zc with ⟨state, head, ⟨L, c, R⟩⟩
  cases state with
  | none => exact TM.Reaches.refl M _
  | some q =>
    unfold zstepFast
    dsimp only
    cases htr : M.trans q c with
    | mk w d nxt =>
      by_cases hloop : decide (nxt = some q) = true
      · rw [ite_eq_left hloop]
        have hnxt : nxt = some q := of_decide_eq_true hloop
        subst hnxt
        cases d with
        | L =>
          dsimp only
          have hrun := zsteps_selfLoopLeft M q c w htr
            (L.takeWhile (· == c)).length (L.dropWhile (· == c)) R head
          rw [← all_beq_eq_replicate c (all_takeWhile_beq c L),
            takeWhile_append_dropWhile_beq c L] at hrun
          exact TM.reaches_of_zsteps hrun
        | R =>
          dsimp only
          have hrun := zsteps_selfLoopRight M q c w htr
            (R.takeWhile (· == c)).length L (R.dropWhile (· == c)) head
          rw [← all_beq_eq_replicate c (all_takeWhile_beq c R),
            takeWhile_append_dropWhile_beq c R] at hrun
          exact TM.reaches_of_zsteps hrun
      · rw [ite_eq_right hloop]
        exact TM.reaches_of_zsteps (k := 1) (by simp [TM.zstep, htr])

/-- Multi-step accelerated soundness (`M.Reaches zc (zstepsFast M m zc)`). -/
theorem zstepsFast_reaches {N : ℕ} (M : TM N) (m : ℕ) (zc : ZConfig N) :
    M.Reaches zc.toConfig (zstepsFast M m zc).toConfig := by
  induction m generalizing zc with
  | zero => exact TM.Reaches.refl M _
  | succ m ih =>
    exact (zstepFast_reaches M zc).trans (ih (zstepFast M zc))

/-- Pure-kernel boot bridge (exact equality, for chaining intermediate checkpoints). -/
theorem reaches_of_zstepsFast {N : ℕ} {M : TM N} {m : ℕ} {z₁ z₂ : ZConfig N}
    (h : zstepsFast M m z₁ = z₂) : M.Reaches z₁.toConfig z₂.toConfig :=
  h ▸ zstepsFast_reaches M m z₁

/-- Pure-kernel boot bridge: if `m` accelerated macro-steps trim-equal `z₂`, then `M` reaches
`z₂.toConfig` from `z₁.toConfig`! -/
theorem reaches_of_zstepsFast_trim {N : ℕ} {M : TM N} {m : ℕ} {z₁ z₂ : ZConfig N}
    (h : (zstepsFast M m z₁).trim = z₂.trim) : M.Reaches z₁.toConfig z₂.toConfig := by
  have heq : (zstepsFast M m z₁).toConfig = z₂.toConfig :=
    (ZConfig.toConfig_eq_iff _ _).mpr h
  rw [← heq]
  exact zstepsFast_reaches M m z₁

end FastBoot

-- BEGIN GENERATED RECORD BOOT

/-! ## 5. Concrete Boot of `recordMachine`

Pure-kernel `zstepsFast` trace: `7334` raw TM steps = `5534` accelerated
macro-steps, checked in `6` chunks of at most `1000` macro-steps by
`decide +kernel` (zero `native_decide`). -/

section RecordBoot

/-- Exact zipper configuration reached by `recordMachine` from the all-`false` tape. -/
def recordBootedZConfig : ZConfig recordNumStates :=
  ⟨some ⟨106, by decide⟩, (-8 : ℤ), ⟨[false, true, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, false],
    true, [false, true, true, true, true, true, true, false]⟩⟩

private def bootCkpt_0 : ZConfig recordNumStates :=
  ⟨some ⟨162, by decide⟩, (-27 : ℤ), ⟨[true, false, true, true, true, true, false, true, false,
    true, false, true, false, true, false, true], true, [true, true, false, false, true, true, true,
    false, false, true, true, true, false, true, false, false, false, true, false, false, true,
    true, true, true, true, true, false]⟩⟩

private def bootCkpt_1 : ZConfig recordNumStates :=
  ⟨some ⟨8, by decide⟩, (-51 : ℤ), ⟨[true, false, true], false, [true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, false, true, true, true, true, true,
    false, false, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, false, false, false, true, false, false, true, true, true, true, true, true,
    false]⟩⟩

private def bootCkpt_2 : ZConfig recordNumStates :=
  ⟨some ⟨3, by decide⟩, (-42 : ℤ), ⟨[true, true, true, true, true, true, true, false, true, true,
    false, true, false, true, false, true, false, true, false, true, true, false, true], true,
    [false, true, true, true, true, true, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, true, false,
    false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private def bootCkpt_3 : ZConfig recordNumStates :=
  ⟨some ⟨4, by decide⟩, (-60 : ℤ), ⟨[false, false, true, false, true, false, true, false, true,
    true, false, true, true], true, [false, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, true, false, false, true, true, true,
    true, true, true, false]⟩⟩

private def bootCkpt_4 : ZConfig recordNumStates :=
  ⟨some ⟨108, by decide⟩, (-14 : ℤ), ⟨[false, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, true, false, true], true, [false, true, true, true, true, true, false,
    true, true, true, true, true, true, false]⟩⟩

private theorem bootSeg_0 : zstepsFast recordMachine 1000 ZConfig.init = bootCkpt_0 := by
  decide +kernel

private theorem bootSeg_1 : zstepsFast recordMachine 1000 bootCkpt_0 = bootCkpt_1 := by
  decide +kernel

private theorem bootSeg_2 : zstepsFast recordMachine 1000 bootCkpt_1 = bootCkpt_2 := by
  decide +kernel

private theorem bootSeg_3 : zstepsFast recordMachine 1000 bootCkpt_2 = bootCkpt_3 := by
  decide +kernel

private theorem bootSeg_4 : zstepsFast recordMachine 1000 bootCkpt_3 = bootCkpt_4 := by
  decide +kernel

private theorem bootSeg_5 : zstepsFast recordMachine 534 bootCkpt_4 = recordBootedZConfig := by
  decide +kernel

/-- **Concrete boot**: from the all-`false` tape in state `0`, `recordMachine` reaches
`recordBootedZConfig`. -/
theorem recordMachine_boot :
    recordMachine.Reaches Config.init recordBootedZConfig.toConfig := by
  rw [← ZConfig.init_toConfig]
  exact (((((reaches_of_zstepsFast bootSeg_0).trans (reaches_of_zstepsFast bootSeg_1)).trans
    (reaches_of_zstepsFast bootSeg_2)).trans (reaches_of_zstepsFast bootSeg_3)).trans
    (reaches_of_zstepsFast bootSeg_4)).trans (reaches_of_zstepsFast bootSeg_5)

end RecordBoot

-- END GENERATED RECORD BOOT

end ZfcIndependentTm.Bootloader
